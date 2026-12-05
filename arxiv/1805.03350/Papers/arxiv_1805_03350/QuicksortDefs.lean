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

public import Papers.arxiv_1805_03350.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolving-Data Randomized Quicksort Definitions and Structural Invariants

This module defines randomized quicksort in the evolving-data comparison model (the initial phase
of **Algorithm 2**, `alg:quick-ins-sort`, in `main.tex`,
`arXiv:1805.03350`), together with its swap-touch counters, `ℝ≥0∞` expectation calculus, support
invariants, and deterministic inversion bound (`quicksortJointPMF_inversions_le`).

## Main definitions

* `Papers.«arxiv-1805.03350».QSResult`: outcome of a randomized quicksort execution (output list,
  random adjacent swap history, final underlying total order, and per-item recursion depths).
* `Papers.«arxiv-1805.03350».applySwaps`: evolution of the underlying total order under a list of
  adjacent swaps.
* `Papers.«arxiv-1805.03350».touchesUpTo` / `touches`: number of random swaps touching an item.
* `Papers.«arxiv-1805.03350».listToPerm`: permutation corresponding to a `List (Fin n)` permuting
  `List.finRange n`.
* `Papers.«arxiv-1805.03350».partitionJointPMF`: single evolving-data quicksort partition step.
* `Papers.«arxiv-1805.03350».quicksortJointPMF`: full randomized quicksort distribution over pivot
  choices and evolving adjacent swaps.

## Main results

* `Papers.«arxiv-1805.03350».quicksortJointPMF_support`: structural invariants on the support of
  `quicksortJointPMF`.
* `Papers.«arxiv-1805.03350».quicksortJointPMF_inversions_le`: if every item is touched at most `M`
  times during quicksort, the output has Kendall tau distance at most `6 * M * n` from `res.l'`.
-/

public section

namespace Papers.arxiv_1805_03350

open scoped ENNReal

/-! ### Outcome Record, Swap Evolution, Touch Counts, and Crossing Sets -/

/-- Outcome of a randomized quicksort execution in the evolving-data model. -/
@[ext]
structure QSResult (n : ℕ) where
  /-- Output list of items produced by quicksort. -/
  out : List (Fin n)
  /-- Sequence of random adjacent swaps in `l'` occurring after each comparison. -/
  swaps : List (Fin (n - 1))
  /-- Underlying total order `l'` at the completion of quicksort. -/
  l' : Equiv.Perm (Fin n)
  /-- Per-item comparison depth (number of recursive partitions where the item is not the pivot). -/
  depth : Fin n → ℕ

/-- Evolve an underlying order `l'` by a list of adjacent swaps. -/
def applySwaps {n : ℕ} (l' : Equiv.Perm (Fin n)) : List (Fin (n - 1)) → Equiv.Perm (Fin n)
  | [] => l'
  | r :: rs => applySwaps (l' * adjSwap r) rs

@[simp]
theorem applySwaps_nil {n : ℕ} (l' : Equiv.Perm (Fin n)) : applySwaps l' [] = l' := by rfl

@[simp]
theorem applySwaps_cons {n : ℕ} (l' : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (rs : List (Fin (n - 1))) :
    applySwaps l' (r :: rs) = applySwaps (l' * adjSwap r) rs := by rfl

theorem applySwaps_append {n : ℕ} (l' : Equiv.Perm (Fin n)) (s₁ s₂ : List (Fin (n - 1))) :
    applySwaps l' (s₁ ++ s₂) = applySwaps (applySwaps l' s₁) s₂ := by
  induction s₁ generalizing l' with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Number of swaps among the first `m` entries of `swaps` that move item `z`. -/
def touchesUpTo {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n) :
    List (Fin (n - 1)) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | r :: rs, m + 1 =>
      (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then 1 else 0) +
        touchesUpTo (l' * adjSwap r) z rs m

/-- Total number of swaps in `swaps` that move item `z`. -/
def touches {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n) (swaps : List (Fin (n - 1))) : ℕ :=
  touchesUpTo l' z swaps swaps.length

@[simp]
theorem touchesUpTo_zero {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (s : List (Fin (n - 1))) : touchesUpTo l' z s 0 = 0 := by
  cases s <;> rfl

@[simp]
theorem touchesUpTo_nil {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n) (m : ℕ) :
    touchesUpTo l' z [] m = 0 := by cases m <;> rfl

theorem touchesUpTo_cons_succ {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (r : Fin (n - 1)) (rs : List (Fin (n - 1))) (m : ℕ) :
    touchesUpTo l' z (r :: rs) (m + 1) =
      (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then 1 else 0) +
        touchesUpTo (l' * adjSwap r) z rs m := by rfl

theorem touches_nil {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n) :
    touches l' z [] = 0 := by rfl

theorem touches_cons {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (r : Fin (n - 1)) (rs : List (Fin (n - 1))) :
    touches l' z (r :: rs) =
      (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then 1 else 0) +
        touches (l' * adjSwap r) z rs := by rfl

theorem touchesUpTo_append {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (s₁ s₂ : List (Fin (n - 1))) (m : ℕ) :
    touchesUpTo l' z (s₁ ++ s₂) m =
      touchesUpTo l' z s₁ m + touchesUpTo (applySwaps l' s₁) z s₂ (m - s₁.length) := by
  induction s₁ generalizing l' m with
  | nil => simp
  | cons r rs ih =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [List.cons_append, List.length_cons, touchesUpTo_cons_succ, applySwaps_cons,
        Nat.succ_sub_succ_eq_sub]
      rw [ih (l' * adjSwap r) m', Nat.add_assoc]

theorem touchesUpTo_eq_touches_of_le {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (s : List (Fin (n - 1))) {m : ℕ} (hm : s.length ≤ m) :
    touchesUpTo l' z s m = touches l' z s := by
  induction s generalizing l' m with
  | nil => simp [touches]
  | cons r rs ih =>
    cases m with
    | zero => simp at hm
    | succ m' =>
      simp only [List.length_cons] at hm
      rw [touchesUpTo_cons_succ, touches_cons, ih (l' * adjSwap r) (by omega)]

theorem touches_take_le {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (s : List (Fin (n - 1))) (k : ℕ) :
    touches l' z (s.take k) ≤ touches l' z s := by
  induction s generalizing l' k with
  | nil => simp [touches]
  | cons r rs ih =>
    cases k with
    | zero => simp [touches]
    | succ k' =>
      simp only [List.take_succ_cons, touches_cons]
      exact Nat.add_le_add_left (ih (l' * adjSwap r) k') _

private lemma adjSwap_symm_eq {n : ℕ} (r : Fin (n - 1)) : (adjSwap r).symm = adjSwap r := by
  have hinv : ∀ x : Fin n, adjSwap r (adjSwap r x) = x := fun x ↦ by
    by_cases h1 : x.val = r.val
    · have hx : x = ⟨r.val, by omega⟩ := Fin.ext h1
      rw [hx, InsState.adjSwap_apply_left, InsState.adjSwap_apply_right]
    · by_cases h2 : x.val = r.val + 1
      · have hx : x = ⟨r.val + 1, by omega⟩ := Fin.ext h2
        rw [hx, InsState.adjSwap_apply_right, InsState.adjSwap_apply_left]
      · rw [InsState.adjSwap_apply_of_ne r h1 h2, InsState.adjSwap_apply_of_ne r h1 h2]
  refine Equiv.ext fun x ↦ ?_
  apply (adjSwap r).injective
  rw [Equiv.apply_symm_apply, hinv]

private lemma mul_adjSwap_symm_val {n : ℕ} (l' : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (z : Fin n) :
    ((l' * adjSwap r).symm z).val = (adjSwap r (l'.symm z)).val := by
  have h : (l' * adjSwap r).symm = adjSwap r * l'.symm := by
    change (l' * adjSwap r)⁻¹ = adjSwap r * l'⁻¹
    rw [mul_inv_rev]
    exact congrArg (· * l'⁻¹) (adjSwap_symm_eq r)
  rw [h, Equiv.Perm.mul_apply]

theorem rank_diff_le_touches {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n)
    (s : List (Fin (n - 1))) :
    (l'.symm z).val ≤ ((applySwaps l' s).symm z).val + touches l' z s ∧
    ((applySwaps l' s).symm z).val ≤ (l'.symm z).val + touches l' z s := by
  induction s generalizing l' with
  | nil => simp [touches]
  | cons r rs ih =>
    rw [applySwaps_cons, touches_cons]
    rcases ih (l' * adjSwap r) with ⟨h1, h2⟩
    have hstep := mul_adjSwap_symm_val l' r z
    by_cases hr1 : (l'.symm z).val = r.val
    · have hfin : l'.symm z = ⟨r.val, by omega⟩ := Fin.ext hr1
      rw [hfin, InsState.adjSwap_apply_left] at hstep
      simp only [hr1, true_or, ↓reduceIte]; dsimp at hstep; omega
    · by_cases hr2 : (l'.symm z).val = r.val + 1
      · have hfin : l'.symm z = ⟨r.val + 1, by omega⟩ := Fin.ext hr2
        rw [hfin, InsState.adjSwap_apply_right] at hstep
        simp only [hr2, or_true, ↓reduceIte]; dsimp at hstep; omega
      · rw [InsState.adjSwap_apply_of_ne r hr1 hr2] at hstep
        simp only [hr1, hr2, or_self, ↓reduceIte]; omega

/-- Set of items that swap directly with `p` during `swaps`. -/
private def crossSet {n : ℕ} (l' : Equiv.Perm (Fin n)) (p : Fin n) :
    List (Fin (n - 1)) → Finset (Fin n)
  | [] => ∅
  | r :: rs =>
      if (l'.symm p).val = r.val then
        insert (l' ⟨r.val + 1, by omega⟩) (crossSet (l' * adjSwap r) p rs)
      else if (l'.symm p).val = r.val + 1 then
        insert (l' ⟨r.val, by omega⟩) (crossSet (l' * adjSwap r) p rs)
      else
        crossSet (l' * adjSwap r) p rs

private lemma card_crossSet_le_touches {n : ℕ} (l' : Equiv.Perm (Fin n)) (p : Fin n)
    (s : List (Fin (n - 1))) :
    (crossSet l' p s).card ≤ touches l' p s := by
  induction s generalizing l' with
  | nil => simp [crossSet, touches]
  | cons r rs ih =>
    rw [touches_cons]
    unfold crossSet
    by_cases h1 : (l'.symm p).val = r.val
    · simp only [h1, true_or, ↓reduceIte]
      have hcard := Finset.card_insert_le (l' ⟨r.val + 1, by omega⟩)
        (crossSet (l' * adjSwap r) p rs)
      have := ih (l' * adjSwap r); omega
    · by_cases h2 : (l'.symm p).val = r.val + 1
      · have hne : r.val + 1 ≠ r.val := by omega
        simp only [h2, hne, or_true, ↓reduceIte]
        have hcard := Finset.card_insert_le (l' ⟨r.val, by omega⟩)
          (crossSet (l' * adjSwap r) p rs)
        have := ih (l' * adjSwap r); omega
      · simp only [h1, h2, or_self, ↓reduceIte, zero_add]
        exact ih (l' * adjSwap r)

private lemma lt_iff_of_notMem_crossSet {n : ℕ} (l' : Equiv.Perm (Fin n)) (p x : Fin n)
    (s : List (Fin (n - 1))) (hx : x ∉ crossSet l' p s) :
    ∀ k ≤ s.length,
      (((applySwaps l' (s.take k)).symm x).val < ((applySwaps l' (s.take k)).symm p).val ↔
        (l'.symm x).val < (l'.symm p).val) := by
  induction s generalizing l' with
  | nil => intro k hk; simp
  | cons r rs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, applySwaps_cons]
      have hnot_tail : x ∉ crossSet (l' * adjSwap r) p rs := by
        unfold crossSet at hx
        split_ifs at hx
        · exact fun h ↦ hx (Finset.mem_insert_of_mem h)
        · exact fun h ↦ hx (Finset.mem_insert_of_mem h)
        · exact hx
      rw [ih (l' * adjSwap r) hnot_tail k' (by omega)]
      rw [mul_adjSwap_symm_val, mul_adjSwap_symm_val]
      have hne_swap : ¬ ((l'.symm p).val = r.val ∧ (l'.symm x).val = r.val + 1) ∧
          ¬ ((l'.symm p).val = r.val + 1 ∧ (l'.symm x).val = r.val) := by
        constructor
        · rintro ⟨hp, hx1⟩
          unfold crossSet at hx
          simp only [hp, ↓reduceIte] at hx
          have hxeq : x = l' ⟨r.val + 1, by omega⟩ := by
            have : l'.symm x = ⟨r.val + 1, by omega⟩ := Fin.ext hx1
            simpa using congrArg l' this
          rw [hxeq] at hx
          exact hx (Finset.mem_insert_self _ _)
        · rintro ⟨hp, hx1⟩
          have hp_ne : r.val + 1 ≠ r.val := by omega
          unfold crossSet at hx
          simp only [hp, hp_ne, ↓reduceIte] at hx
          have hxeq : x = l' ⟨r.val, by omega⟩ := by
            have : l'.symm x = ⟨r.val, by omega⟩ := Fin.ext hx1
            simpa using congrArg l' this
          rw [hxeq] at hx
          exact hx (Finset.mem_insert_self _ _)
      by_cases hxp : x = p
      · subst hxp; simp
      · have hne : (l'.symm x).val ≠ (l'.symm p).val := fun h ↦ hxp (l'.symm.injective (Fin.ext h))
        have hstep : ∀ a : Fin n,
            ((a.val = r.val ∧ (adjSwap r a).val = r.val + 1) ∨
             (a.val = r.val + 1 ∧ (adjSwap r a).val = r.val) ∨
             (a.val ≠ r.val ∧ a.val ≠ r.val + 1 ∧ (adjSwap r a).val = a.val)) := by
          intro a
          by_cases h1 : a.val = r.val
          · left; refine ⟨h1, ?_⟩
            have hfin : a = ⟨r.val, by omega⟩ := Fin.ext h1
            rw [hfin, InsState.adjSwap_apply_left]
          · by_cases h2 : a.val = r.val + 1
            · right; left; refine ⟨h2, ?_⟩
              have hfin : a = ⟨r.val + 1, by omega⟩ := Fin.ext h2
              rw [hfin, InsState.adjSwap_apply_right]
            · right; right; refine ⟨h1, h2, ?_⟩
              rw [InsState.adjSwap_apply_of_ne r h1 h2]
        rcases hstep (l'.symm x) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
          rcases hstep (l'.symm p) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
          omega

/-- Convert any list permuting `List.finRange n` into an `Equiv.Perm (Fin n)`. -/
noncomputable def listToPerm {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) :
    Equiv.Perm (Fin n) := by
  have hlen : L.length = n := by rw [h.length_eq, List.length_finRange]
  have hnodup : L.Nodup := h.nodup_iff.mpr (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i ↦ L[i.val]'(by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem listToPerm_apply {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) (i : Fin n) :
    listToPerm L h i = L[i.val]'(by rw [h.length_eq, List.length_finRange]; exact i.isLt) := by
  rfl

theorem listOfFn_perm_finRange {n : ℕ} (l : Equiv.Perm (Fin n)) :
    (List.ofFn l).Perm (List.finRange n) := by
  rw [List.perm_iff_count]
  intro a
  have hnodup1 : (List.ofFn l).Nodup := List.nodup_ofFn.mpr l.injective
  have hnodup2 : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem1 : a ∈ List.ofFn l := by
    rw [List.mem_ofFn]; exact ⟨l.symm a, by simp⟩
  have hmem2 : a ∈ List.finRange n := List.mem_finRange a
  rw [List.Nodup.count hnodup1, List.Nodup.count hnodup2]
  simp [hmem1, hmem2]

/-! ### `ℝ≥0∞` Expectation Calculus for `PMF` -/

/-- Extended-nonnegative expectation `∑' a, p a * f a` under a `PMF`. -/
noncomputable def pmfExp {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

theorem pmfExp_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    pmfExp (PMF.pure a) f = f a := by
  unfold pmfExp
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

theorem pmfExp_bind {α β : Type*} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    pmfExp (p.bind g) f = pmfExp p (fun a ↦ pmfExp (g a) f) := by
  unfold pmfExp
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [ENNReal.tsum_mul_left]

theorem pmfExp_map {α β : Type*} (p : PMF α) (h : α → β) (f : β → ℝ≥0∞) :
    pmfExp (p.map h) f = pmfExp p (fun a ↦ f (h a)) := by
  rw [PMF.map, pmfExp_bind]
  simp [pmfExp_pure]

theorem pmfExp_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    pmfExp p (fun _ ↦ c) = c := by
  unfold pmfExp
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem pmfExp_mul_left {α : Type*} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    pmfExp p (fun a ↦ c * f a) = c * pmfExp p f := by
  unfold pmfExp
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  ring

theorem pmfExp_add {α : Type*} (p : PMF α) (f g : α → ℝ≥0∞) :
    pmfExp p (fun a ↦ f a + g a) = pmfExp p f + pmfExp p g := by
  unfold pmfExp
  simp_rw [mul_add]
  exact tsum_add

theorem pmfExp_mono_support {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) : pmfExp p f ≤ pmfExp p g := by
  unfold pmfExp
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a (by simpa [PMF.mem_support_iff] using ha)) bot_le

theorem pmfExp_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    pmfExp (Cslib.Probability.PMF.uniformOfFintype α) f =
      (∑ a : α, f a) / (Fintype.card α : ℝ≥0∞) := by
  unfold pmfExp
  rw [tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, div_eq_mul_inv, mul_comm _ (f _)]
  rw [← Finset.sum_mul]

theorem pmfExp_indicator {α : Type*} (p : PMF α) (S : Set α) (c : ℝ≥0∞) :
    pmfExp p (fun a ↦ S.indicator (fun _ ↦ c) a) = c * p.toOuterMeasure S := by
  unfold pmfExp
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ S <;> simp [ha, mul_comm]

theorem pmf_markov {α : Type*} (p : PMF α) (S : Set α) {c : ℝ≥0∞} (f : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, a ∈ S → c ≤ f a) :
    c * p.toOuterMeasure S ≤ pmfExp p f := by
  rw [← pmfExp_indicator]
  refine pmfExp_mono_support p fun a ha ↦ ?_
  by_cases hS : a ∈ S
  · simp [hS, h a ha hS]
  · simp [hS]

theorem pmf_toOuterMeasure_union_le {α : Type*} (p : PMF α) (S T : Set α) :
    p.toOuterMeasure (S ∪ T) ≤ p.toOuterMeasure S + p.toOuterMeasure T := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT]

private lemma tsum_finset_sum_ennreal {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [tsum_add, ih]

theorem pmf_toOuterMeasure_iUnion_fintype_le {α ι : Type*} [Fintype ι] (p : PMF α)
    (S : ι → Set α) :
    p.toOuterMeasure (⋃ i, S i) ≤ ∑ i : ι, p.toOuterMeasure (S i) := by
  rw [PMF.toOuterMeasure_apply]
  simp_rw [PMF.toOuterMeasure_apply]
  rw [← tsum_finset_sum_ennreal]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ ⋃ i, S i
  · simp only [Set.indicator_of_mem ha]
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    calc p a = (S i).indicator p a := (Set.indicator_of_mem hi p).symm
      _ ≤ ∑ j : ι, (S j).indicator p a :=
          Finset.single_le_sum (f := fun j ↦ (S j).indicator p a) (fun _ _ ↦ bot_le)
            (Finset.mem_univ i)
  · simp [ha]

theorem ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ c⁻¹)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at h1

/-! ### Evolving-Data Partition and Randomized Quicksort Distributions -/

/-- Single evolving-data partition pass: compares each item of `rest` against pivot `p` under the
current order `l'`, applying an independent uniform random adjacent swap after each comparison. -/
noncomputable def partitionJointPMF {n : ℕ} (p : Fin n) (rest : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) :
    PMF (List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
  match rest with
  | [] => PMF.pure ([], [], [], l')
  | x :: xs =>
      let b := decide ((l'.symm x).val < (l'.symm p).val)
      let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1))).bind fun r ↦
        (partitionJointPMF p xs hn (l' * adjSwap r)).map fun res ↦
          (if b then x :: res.1 else res.1,
           if b then res.2.1 else x :: res.2.1,
           r :: res.2.2.1,
           res.2.2.2)

theorem partitionJointPMF_support {n : ℕ} {p : Fin n} {rest : List (Fin n)} {hn : 2 ≤ n}
    {l' : Equiv.Perm (Fin n)}
    {part : List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n)}
    (hsupp : part ∈ (partitionJointPMF p rest hn l').support) :
    (part.1 ++ part.2.1).Perm rest ∧
    part.2.2.1.length = rest.length ∧
    part.2.2.2 = applySwaps l' part.2.2.1 ∧
    (∀ x ∈ part.1, ∃ k < part.2.2.1.length,
      ((applySwaps l' (part.2.2.1.take k)).symm x).val <
        ((applySwaps l' (part.2.2.1.take k)).symm p).val) ∧
    (∀ y ∈ part.2.1, y ≠ p → ∃ k < part.2.2.1.length,
      ((applySwaps l' (part.2.2.1.take k)).symm p).val <
        ((applySwaps l' (part.2.2.1.take k)).symm y).val) := by
  induction rest generalizing l' part with
  | nil =>
    simp only [partitionJointPMF, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    subst hsupp; simp
  | cons x xs ih =>
    simp only [partitionJointPMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
      Set.mem_image] at hsupp
    rcases hsupp with ⟨r, _, res, hres, rfl⟩
    rcases ih hres with ⟨hperm, hlen, hl', hL, hR⟩
    refine ⟨?_, by simp [hlen], by simp [hl'], ?_, ?_⟩
    · split_ifs
      · simpa using hperm.cons x
      · exact List.perm_middle.trans (hperm.cons x)
    · intro a ha
      split_ifs at ha with hb
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨0, by simp, of_decide_eq_true hb⟩
        · rcases hL a ha' with ⟨k, hk, hlt⟩
          exact ⟨k + 1, by simp; omega, by simpa using hlt⟩
      · rcases hL a ha with ⟨k, hk, hlt⟩
        exact ⟨k + 1, by simp; omega, by simpa using hlt⟩
    · intro y hy hne
      split_ifs at hy with hb
      · rcases hR y hy hne with ⟨k, hk, hlt⟩
        exact ⟨k + 1, by simp; omega, by simpa using hlt⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · have hnot : ¬ (l'.symm y).val < (l'.symm p).val :=
            of_decide_eq_false (Bool.eq_false_iff.mpr hb)
          have hne_val : (l'.symm y).val ≠ (l'.symm p).val :=
            fun heq ↦ hne (l'.symm.injective (Fin.ext heq))
          exact ⟨0, by simp, by simp only [List.take_zero, applySwaps_nil]; omega⟩
        · rcases hR y hy' hne with ⟨k, hk, hlt⟩
          exact ⟨k + 1, by simp; omega, by simpa using hlt⟩

theorem partitionJointPMF_lengths_le {n : ℕ} {p : Fin n} {rest : List (Fin n)} {hn : 2 ≤ n}
    {l' : Equiv.Perm (Fin n)} (hnodup : rest.Nodup) (hp : p ∉ rest)
    {part : List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n)}
    (hsupp : part ∈ (partitionJointPMF p rest hn l').support) :
    part.1.length ≤
      (rest.filter fun x ↦ decide ((l'.symm x).val < (l'.symm p).val)).length +
        touches l' p part.2.2.1 ∧
    part.2.1.length ≤
      (rest.filter fun x ↦ decide ((l'.symm p).val < (l'.symm x).val)).length +
        touches l' p part.2.2.1 := by
  classical
  rcases partitionJointPMF_support hsupp with ⟨hperm, _, _, hL, hR⟩
  have hnodup_app : (part.1 ++ part.2.1).Nodup := hperm.nodup_iff.mpr hnodup
  have hnodup1 : part.1.Nodup := (List.nodup_append.mp hnodup_app).1
  have hnodup2 : part.2.1.Nodup := (List.nodup_append.mp hnodup_app).2.1
  constructor
  · let L₀ := rest.filter fun x ↦ decide ((l'.symm x).val < (l'.symm p).val)
    have hsub : part.1.toFinset ⊆ L₀.toFinset ∪ crossSet l' p part.2.2.1 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_union, List.mem_toFinset]
      by_cases hcr : x ∈ crossSet l' p part.2.2.1
      · exact Or.inr hcr
      · left
        have hx_rest : x ∈ rest := hperm.subset (List.mem_append_left _ hx)
        rcases hL x hx with ⟨k, hk, hlt⟩
        have hlt0 := (lt_iff_of_notMem_crossSet l' p x part.2.2.1 hcr k (le_of_lt hk)).mp hlt
        exact List.mem_filter.mpr ⟨hx_rest, decide_eq_true hlt0⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup1] at hcard
    have hcard_L0 : L₀.toFinset.card ≤ L₀.length := List.toFinset_card_le L₀
    have hun := Finset.card_union_le L₀.toFinset (crossSet l' p part.2.2.1)
    have hcr := card_crossSet_le_touches l' p part.2.2.1
    dsimp only [L₀] at hcard hcard_L0 hun
    omega
  · let R₀ := rest.filter fun x ↦ decide ((l'.symm p).val < (l'.symm x).val)
    have hsub : part.2.1.toFinset ⊆ R₀.toFinset ∪ crossSet l' p part.2.2.1 := by
      intro y hy
      rw [List.mem_toFinset] at hy
      rw [Finset.mem_union, List.mem_toFinset]
      by_cases hcr : y ∈ crossSet l' p part.2.2.1
      · exact Or.inr hcr
      · left
        have hy_rest : y ∈ rest := hperm.subset (List.mem_append_right _ hy)
        have hne : y ≠ p := fun heq ↦ hp (heq ▸ hy_rest)
        rcases hR y hy hne with ⟨k, hk, hlt⟩
        have hnot_lt : ¬ ((applySwaps l' (part.2.2.1.take k)).symm y).val <
            ((applySwaps l' (part.2.2.1.take k)).symm p).val := by omega
        have hnot_lt0 : ¬ (l'.symm y).val < (l'.symm p).val :=
          mt (lt_iff_of_notMem_crossSet l' p y part.2.2.1 hcr k (le_of_lt hk)).mpr hnot_lt
        have hne_val : (l'.symm y).val ≠ (l'.symm p).val :=
          fun heq ↦ hne (l'.symm.injective (Fin.ext heq))
        exact List.mem_filter.mpr ⟨hy_rest, decide_eq_true (by omega)⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup2] at hcard
    have hcard_R0 : R₀.toFinset.card ≤ R₀.length := List.toFinset_card_le R₀
    have hun := Finset.card_union_le R₀.toFinset (crossSet l' p part.2.2.1)
    have hcr := card_crossSet_le_touches l' p part.2.2.1
    dsimp only [R₀] at hcard hcard_R0 hun
    omega

private lemma card_touch_swaps_le_two {n : ℕ} (l' : Equiv.Perm (Fin n)) (z : Fin n) :
    (Finset.univ.filter fun r : Fin (n - 1) ↦
      (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1).card ≤ 2 := by
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun r : Fin (n - 1) ↦
      (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1
  let S₁ : Finset (Fin (n - 1)) := Finset.univ.filter fun r ↦ (l'.symm z).val = r.val
  let S₂ : Finset (Fin (n - 1)) := Finset.univ.filter fun r ↦ (l'.symm z).val = r.val + 1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro r hr
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  have hc1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have hc2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le S₁ S₂) (by omega))

theorem partitionJointPMF_exp_touches {n : ℕ} (p : Fin n) (rest : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) :
    pmfExp (partitionJointPMF p rest hn l') (fun part ↦ (touches l' p part.2.2.1 : ℝ≥0∞)) ≤
      (2 * rest.length : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
  induction rest generalizing l' with
  | nil => simp [partitionJointPMF, pmfExp_pure, touches]
  | cons x xs ih =>
    unfold partitionJointPMF
    dsimp only
    rw [pmfExp_bind]
    have hinner : ∀ r : Fin (n - 1),
        pmfExp ((partitionJointPMF p xs hn (l' * adjSwap r)).map fun res ↦
          (if decide ((l'.symm x).val < (l'.symm p).val) then x :: res.1 else res.1,
           if decide ((l'.symm x).val < (l'.symm p).val) then res.2.1 else x :: res.2.1,
           r :: res.2.2.1, res.2.2.2)) (fun part ↦ (touches l' p part.2.2.1 : ℝ≥0∞)) ≤
          ((if (l'.symm p).val = r.val ∨ (l'.symm p).val = r.val + 1 then (1 : ℝ≥0∞) else 0) +
            (2 * xs.length : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞)) := by
      intro r
      rw [pmfExp_map]
      simp only [touches_cons, Nat.cast_add]
      have hcast : ∀ res : List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n),
          ((if (l'.symm p).val = r.val ∨ (l'.symm p).val = r.val + 1 then 1 else 0 : ℕ) : ℝ≥0∞) +
            (touches (l' * adjSwap r) p res.2.2.1 : ℝ≥0∞) =
          (if (l'.symm p).val = r.val ∨ (l'.symm p).val = r.val + 1 then (1 : ℝ≥0∞) else 0) +
            (touches (l' * adjSwap r) p res.2.2.1 : ℝ≥0∞) := fun res ↦ by
        split_ifs <;> simp
      simp_rw [hcast]
      rw [pmfExp_add, pmfExp_const]
      exact add_le_add_right (ih (l' * adjSwap r)) _
    let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    have hstep := le_trans
      (pmfExp_mono_support (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1)))
        fun r _ ↦ hinner r)
      (le_of_eq (pmfExp_add _ _ _))
    rw [pmfExp_const] at hstep
    have hunif : pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1)))
        (fun r ↦ if (l'.symm p).val = r.val ∨ (l'.symm p).val = r.val + 1 then (1 : ℝ≥0∞) else 0) ≤
        (2 : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
      rw [pmfExp_uniformOfFintype, Fintype.card_fin]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ENNReal.div_le_div_right (by exact_mod_cast card_touch_swaps_le_two l' p) _
    refine hstep.trans ?_
    have hadd := add_le_add_left hunif ((2 * xs.length : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞))
    refine hadd.trans (le_of_eq ?_)
    rw [← ENNReal.add_div]
    congr 1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Per-step MGF growth factor `1 + 2 * (e - 1) / (n - 1)` for single-item swap touches. -/
noncomputable def touchAlpha (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ))

theorem touchAlpha_eq (n : ℕ) :
    touchAlpha n = ENNReal.ofReal (1 + 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ)) := by rfl

theorem one_le_touchAlpha (n : ℕ) : 1 ≤ touchAlpha n := by
  rw [touchAlpha_eq, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnn : 0 ≤ 2 * (Real.exp 1 - 1) / ((n - 1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith
    positivity
  linarith

private lemma single_swap_touch_mgf {n : ℕ} (hn : 2 ≤ n) (l' : Equiv.Perm (Fin n)) (z : Fin n) :
    let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1)))
      (fun r ↦ ENNReal.ofReal (Real.exp
        (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0))) ≤
      touchAlpha n := by
  dsimp only
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  rw [pmfExp_uniformOfFintype, Fintype.card_fin]
  have hsplit : ∀ r : Fin (n - 1),
      ENNReal.ofReal (Real.exp
        (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0)) =
      1 + if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1
        then ENNReal.ofReal (Real.exp 1 - 1) else 0 := by
    intro r
    split_ifs with h
    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (by linarith [Real.add_one_le_exp (1 : ℝ)])]
      congr 1; ring
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun r : Fin (n - 1) ↦
      (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1).card : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast card_touch_swaps_le_two l' z
  have hnum : ((n - 1 : ℕ) : ℝ≥0∞) +
      ((Finset.univ.filter fun r : Fin (n - 1) ↦
        (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1).card : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp 1 - 1) ≤
      ((n - 1 : ℕ) : ℝ≥0∞) + 2 * ENNReal.ofReal (Real.exp 1 - 1) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hcard bot_le) _
  refine (ENNReal.div_le_div_right hnum _).trans (le_of_eq ?_)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [ENNReal.add_div, ENNReal.div_self (by exact_mod_cast (by omega : n - 1 ≠ 0))
    (ENNReal.natCast_ne_top _)]
  rw [touchAlpha_eq, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos hn1_pos, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast]

theorem partitionJointPMF_touches_mgf {n : ℕ} (p : Fin n) (rest : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) (z : Fin n) (m : ℕ) :
    pmfExp (partitionJointPMF p rest hn l')
      (fun part ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 m : ℝ)) *
        (touchAlpha n) ^ (m - min part.2.2.1.length m)) ≤
      (touchAlpha n) ^ m := by
  induction rest generalizing l' m with
  | nil => simp [partitionJointPMF, pmfExp_pure]
  | cons x xs ih =>
    unfold partitionJointPMF
    dsimp only
    rw [pmfExp_bind]
    cases m with
    | zero =>
      have h1 : ∀ r : Fin (n - 1),
          pmfExp ((partitionJointPMF p xs hn (l' * adjSwap r)).map fun res ↦
            (if decide ((l'.symm x).val < (l'.symm p).val) then x :: res.1 else res.1,
             if decide ((l'.symm x).val < (l'.symm p).val) then res.2.1 else x :: res.2.1,
             r :: res.2.2.1, res.2.2.2))
            (fun part ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 0 : ℝ)) *
              (touchAlpha n) ^ (0 - min part.2.2.1.length 0)) = 1 := by
        intro r; rw [pmfExp_map]; simp [pmfExp_const]
      simp_rw [h1]
      rw [pmfExp_const, pow_zero]
    | succ m' =>
      have hinner : ∀ r : Fin (n - 1),
          pmfExp ((partitionJointPMF p xs hn (l' * adjSwap r)).map fun res ↦
            (if decide ((l'.symm x).val < (l'.symm p).val) then x :: res.1 else res.1,
             if decide ((l'.symm x).val < (l'.symm p).val) then res.2.1 else x :: res.2.1,
             r :: res.2.2.1, res.2.2.2))
            (fun part ↦ ENNReal.ofReal (Real.exp (touchesUpTo l' z part.2.2.1 (m' + 1) : ℝ)) *
              (touchAlpha n) ^ ((m' + 1) - min part.2.2.1.length (m' + 1))) ≤
            ENNReal.ofReal (Real.exp
              (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0)) *
              (touchAlpha n) ^ m' := by
        intro r
        rw [pmfExp_map]
        have hrew : ∀ res : List (Fin n) × List (Fin n) × List (Fin (n - 1)) × Equiv.Perm (Fin n),
            ENNReal.ofReal (Real.exp (touchesUpTo l' z (r :: res.2.2.1) (m' + 1) : ℝ)) *
              (touchAlpha n) ^ ((m' + 1) - min (r :: res.2.2.1).length (m' + 1)) =
            ENNReal.ofReal (Real.exp
              (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0)) *
              (ENNReal.ofReal (Real.exp (touchesUpTo (l' * adjSwap r) z res.2.2.1 m' : ℝ)) *
                (touchAlpha n) ^ (m' - min res.2.2.1.length m')) := by
          intro res
          rw [touchesUpTo_cons_succ, Nat.cast_add, Real.exp_add,
            ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), mul_assoc]
          have hsub : (m' + 1) - min (r :: res.2.2.1).length (m' + 1) =
              m' - min res.2.2.1.length m' := by
            simp only [List.length_cons]
            omega
          rw [hsub]
          congr 2
          split_ifs <;> simp
        simp_rw [hrew]
        rw [pmfExp_mul_left]
        exact mul_le_mul_of_nonneg_left (ih (l' * adjSwap r) m') bot_le
      refine (pmfExp_mono_support _ fun r _ ↦ hinner r).trans ?_
      let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
      have hpull : pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1)))
          (fun r ↦ ENNReal.ofReal (Real.exp
            (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0)) *
            (touchAlpha n) ^ m') =
          (touchAlpha n) ^ m' * pmfExp (Cslib.Probability.PMF.uniformOfFintype (Fin (n - 1)))
            (fun r ↦ ENNReal.ofReal (Real.exp
              (if (l'.symm z).val = r.val ∨ (l'.symm z).val = r.val + 1 then (1 : ℝ) else 0))) := by
        rw [← pmfExp_mul_left]
        congr 1; funext r; ring
      rw [hpull, pow_succ]
      exact mul_le_mul_of_nonneg_left (single_swap_touch_mgf hn l' z) bot_le

/-- Full randomized quicksort in the evolving-data model: samples a uniform pivot at each
recursive call, partitions via `partitionJointPMF`, and recurses on left and right sublists. -/
noncomputable def quicksortJointPMF {n : ℕ} (A : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) : PMF (QSResult n) :=
  if h : A.length ≤ 1 then
    PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
  else
    let _ : Nonempty (Fin A.length) := ⟨⟨0, by omega⟩⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin A.length)).bind fun idx ↦
      let p := A[idx.val]
      let rest := A.eraseIdx idx.val
      (partitionJointPMF p rest hn l').bind fun part ↦
        if hL : part.1.length < A.length then
          if hR : part.2.1.length < A.length then
            (quicksortJointPMF part.1 hn part.2.2.2).bind fun leftRes ↦
              (quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                QSResult.mk (leftRes.out ++ p :: rightRes.out)
                  (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps)
                  rightRes.l'
                  (fun x ↦ (if x ∈ rest then 1 else 0) + leftRes.depth x + rightRes.depth x)
          else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
        else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
termination_by A.length

/-- Unfolding equation for `quicksortJointPMF` when `A.length ≤ 1`. -/
theorem quicksortJointPMF_of_le_one {n : ℕ} {A : List (Fin n)} (h1 : A.length ≤ 1) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) :
    quicksortJointPMF A hn l' = PMF.pure ⟨A, [], l', fun _ ↦ 0⟩ := by
  rw [quicksortJointPMF]; simp only [h1, ↓reduceDIte]

/-- Unfolding equation for `quicksortJointPMF` when `1 < A.length`. -/
theorem quicksortJointPMF_of_gt_one {n : ℕ} {A : List (Fin n)} (h1 : 1 < A.length) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) :
    let _ : Nonempty (Fin A.length) := ⟨⟨0, by omega⟩⟩
    quicksortJointPMF A hn l' =
      (Cslib.Probability.PMF.uniformOfFintype (Fin A.length)).bind fun idx ↦
        let p := A[idx.val]
        let rest := A.eraseIdx idx.val
        (partitionJointPMF p rest hn l').bind fun part ↦
          if hL : part.1.length < A.length then
            if hR : part.2.1.length < A.length then
              (quicksortJointPMF part.1 hn part.2.2.2).bind fun leftRes ↦
                (quicksortJointPMF part.2.1 hn leftRes.l').map fun rightRes ↦
                  QSResult.mk (leftRes.out ++ p :: rightRes.out)
                    (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps)
                    rightRes.l'
                    (fun x ↦ (if x ∈ rest then 1 else 0) + leftRes.depth x + rightRes.depth x)
            else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩
          else PMF.pure ⟨A, [], l', fun _ ↦ 0⟩ := by
  dsimp only
  have hnot : ¬ (A.length ≤ 1) := by omega
  conv_lhs => rw [quicksortJointPMF]
  simp only [hnot, ↓reduceDIte]

/-- Unconditional order-evolution invariant on the support of `quicksortJointPMF`. -/
theorem quicksortJointPMF_support_l' {n : ℕ} (A : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) {res : QSResult n}
    (hsupp : res ∈ (quicksortJointPMF A hn l').support) :
    res.l' = applySwaps l' res.swaps := by
  induction hk : A.length using Nat.strong_induction_on generalizing A l' res with
  | _ k ih =>
    subst hk
    by_cases h1 : A.length ≤ 1
    · rw [quicksortJointPMF_of_le_one h1, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      subst hsupp; rfl
    · rw [quicksortJointPMF_of_gt_one (by omega)] at hsupp
      simp only [PMF.support_bind, Set.mem_iUnion] at hsupp
      rcases hsupp with ⟨idx, _, part, hpart, hres⟩
      split_ifs at hres with hL hR
      · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hres
        rcases hres with ⟨leftRes, hleft, rightRes, hright, rfl⟩
        rcases partitionJointPMF_support hpart with ⟨_, _, hl'p, _, _⟩
        simp only [applySwaps_append]
        rw [ih _ hR _ _ hright rfl, ih _ hL _ _ hleft rfl, hl'p]
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hres; subst hres; rfl

/-- Structural invariants satisfied by every execution in the support of `quicksortJointPMF`. -/
theorem quicksortJointPMF_support {n : ℕ} (A : List (Fin n)) (hn : 2 ≤ n)
    (l' : Equiv.Perm (Fin n)) (hnodup : A.Nodup) {res : QSResult n}
    (hsupp : res ∈ (quicksortJointPMF A hn l').support) :
    res.out.Perm A ∧
    res.l' = applySwaps l' res.swaps ∧
    (∀ x ∉ A, res.depth x = 0) ∧
    res.swaps.length = ∑ x : Fin n, res.depth x ∧
    (∀ x ∈ A, res.depth x ≤ A.length - 1) := by
  induction hk : A.length using Nat.strong_induction_on generalizing A l' res with
  | _ k ih =>
    subst hk
    by_cases h1 : A.length ≤ 1
    · rw [quicksortJointPMF_of_le_one h1, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      subst hsupp
      refine ⟨List.Perm.refl A, rfl, fun _ _ ↦ rfl, by simp, fun _ _ ↦ Nat.zero_le _⟩
    · rw [quicksortJointPMF_of_gt_one (by omega)] at hsupp
      simp only [PMF.support_bind, Set.mem_iUnion] at hsupp
      rcases hsupp with ⟨idx, _, part, hpart, hres⟩
      let p : Fin n := A[idx.val]
      let rest : List (Fin n) := A.eraseIdx idx.val
      rcases partitionJointPMF_support hpart with ⟨hperm_p, hlen_p, hl'_p, _, _⟩
      have hrest_len : rest.length = A.length - 1 := by
        dsimp only [rest]; rw [List.length_eraseIdx_of_lt idx.isLt]
      have hlen_app : part.1.length + part.2.1.length = rest.length := by
        have := hperm_p.length_eq; rw [List.length_append] at this; exact this
      have hL : part.1.length < A.length := by omega
      have hR : part.2.1.length < A.length := by omega
      simp only [hL, hR, ↓reduceDIte] at hres
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hres
      rcases hres with ⟨leftRes, hleft, rightRes, hright, rfl⟩
      have hrest_nodup : rest.Nodup := hnodup.eraseIdx idx.val
      have happ_nodup : (part.1 ++ part.2.1).Nodup := hperm_p.nodup_iff.mpr hrest_nodup
      have hL_nodup : part.1.Nodup := (List.nodup_append.mp happ_nodup).1
      have hR_nodup : part.2.1.Nodup := (List.nodup_append.mp happ_nodup).2.1
      have hdisj : ∀ a ∈ part.1, ∀ b ∈ part.2.1, a ≠ b := (List.nodup_append.mp happ_nodup).2.2
      rcases ih part.1.length hL part.1 part.2.2.2 hL_nodup hleft rfl with
        ⟨hpermL, hl'L, hzeroL, hsumL, hdepL⟩
      rcases ih part.2.1.length hR part.2.1 leftRes.l' hR_nodup hright rfl with
        ⟨hpermR, hl'R, hzeroR, hsumR, hdepR⟩
      have hA_perm : (p :: rest).Perm A := by
        have h1 := List.take_append_drop idx.val A
        have hdrop : A.drop idx.val = p :: A.drop (idx.val + 1) :=
          List.drop_eq_getElem_cons idx.isLt
        have herase : rest = A.take idx.val ++ A.drop (idx.val + 1) :=
          List.eraseIdx_eq_take_drop_succ A idx.val
        rw [herase]
        conv_rhs => rw [← h1, hdrop]
        exact List.perm_middle.symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact List.perm_middle.trans (((hpermL.append hpermR).cons p).trans
          ((hperm_p.cons p).trans hA_perm))
      · simp only [applySwaps_append, hl'R, hl'L, hl'_p]
      · intro x hxA
        have hx_rest : x ∉ A.eraseIdx idx.val :=
          fun hr ↦ hxA (hA_perm.subset (List.mem_cons_of_mem p hr))
        have hx1 : x ∉ part.1 := fun h ↦ hx_rest (hperm_p.subset (List.mem_append_left _ h))
        have hx2 : x ∉ part.2.1 := fun h ↦ hx_rest (hperm_p.subset (List.mem_append_right _ h))
        simp [hx_rest, hzeroL x hx1, hzeroR x hx2]
      · simp only [List.length_append, hlen_p, hsumL, hsumR]
        simp_rw [Finset.sum_add_distrib]
        have hrest_sum : rest.length = ∑ x : Fin n, if x ∈ rest then 1 else 0 := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          have heq : (Finset.univ.filter fun x : Fin n ↦ x ∈ rest) = rest.toFinset := by
            ext x; simp
          rw [heq, List.toFinset_card_of_nodup hrest_nodup]
        rw [hrest_sum]
      · intro x _
        by_cases hx_rest : x ∈ A.eraseIdx idx.val
        · have hx_app : x ∈ part.1 ∨ x ∈ part.2.1 :=
            List.mem_append.mp (hperm_p.symm.subset hx_rest)
          rcases hx_app with hx1 | hx2
          · have hnot2 : x ∉ part.2.1 := fun h2 ↦ hdisj x hx1 x h2 rfl
            have hd1 := hdepL x hx1
            have hd2 := hzeroR x hnot2
            simp only [hx_rest, ↓reduceIte, hd2, add_zero]; omega
          · have hnot1 : x ∉ part.1 := fun h1 ↦ hdisj x h1 x hx2 rfl
            have hd1 := hzeroL x hnot1
            have hd2 := hdepR x hx2
            simp only [hx_rest, ↓reduceIte, hd1, add_zero]; omega
        · have hx1 : x ∉ part.1 := fun h ↦ hx_rest (hperm_p.subset (List.mem_append_left _ h))
          have hx2 : x ∉ part.2.1 := fun h ↦ hx_rest (hperm_p.subset (List.mem_append_right _ h))
          simp [hx_rest, hzeroL x hx1, hzeroR x hx2]

/-! ### Step B: Deterministic Inversion Bound from Bounded Item Touches -/

private lemma getElem_cons_pos {α : Type*} (a : α) (l : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k < (a :: l).length) :
    (a :: l)[k] = l[k - 1]'(by simp only [List.length_cons] at hk; omega) := by
  cases k with
  | zero => omega
  | succ k' => rfl

private lemma quicksortJointPMF_order_disp {n M : ℕ} (A : List (Fin n)) (hn : 2 ≤ n)
    (l' l'_ref : Equiv.Perm (Fin n)) (hnodup : A.Nodup) {res : QSResult n}
    (hsupp : res ∈ (quicksortJointPMF A hn l').support)
    (hdisp : ∀ z : Fin n, ∀ k ≤ res.swaps.length,
      ((applySwaps l' (res.swaps.take k)).symm z).val ≤ (l'_ref.symm z).val + M ∧
      (l'_ref.symm z).val ≤ ((applySwaps l' (res.swaps.take k)).symm z).val + M) :
    ∀ i j (hi : i < res.out.length) (hj : j < res.out.length), i < j →
      (l'_ref.symm res.out[i]).val ≤ (l'_ref.symm res.out[j]).val + 4 * M := by
  induction hk : A.length using Nat.strong_induction_on generalizing A l' res with
  | _ k ih =>
    subst hk
    by_cases h1 : A.length ≤ 1
    · rw [quicksortJointPMF_of_le_one h1, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      subst hsupp; intro i j hi hj hij; dsimp at hi hj; omega
    · rw [quicksortJointPMF_of_gt_one (by omega)] at hsupp
      simp only [PMF.support_bind, Set.mem_iUnion] at hsupp
      rcases hsupp with ⟨idx, _, part, hpart, hres⟩
      let p : Fin n := A[idx.val]
      let rest : List (Fin n) := A.eraseIdx idx.val
      rcases partitionJointPMF_support hpart with ⟨hperm_p, hlen_p, hl'_p, hpartL, hpartR⟩
      have hrest_len : rest.length = A.length - 1 := by
        dsimp only [rest]; rw [List.length_eraseIdx_of_lt idx.isLt]
      have hlen_app : part.1.length + part.2.1.length = rest.length := by
        have := hperm_p.length_eq; rw [List.length_append] at this; exact this
      have hL : part.1.length < A.length := by omega
      have hR : part.2.1.length < A.length := by omega
      simp only [hL, hR, ↓reduceDIte] at hres
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hres
      rcases hres with ⟨leftRes, hleft, rightRes, hright, rfl⟩
      have hrest_nodup : rest.Nodup := hnodup.eraseIdx idx.val
      have happ_nodup : (part.1 ++ part.2.1).Nodup := hperm_p.nodup_iff.mpr hrest_nodup
      have hL_nodup : part.1.Nodup := (List.nodup_append.mp happ_nodup).1
      have hR_nodup : part.2.1.Nodup := (List.nodup_append.mp happ_nodup).2.1
      have hp_not_rest : p ∉ rest := by
        intro hmem
        have herase : rest = A.take idx.val ++ A.drop (idx.val + 1) :=
          List.eraseIdx_eq_take_drop_succ A idx.val
        have hA_eq : A = A.take idx.val ++ p :: A.drop (idx.val + 1) := by
          rw [← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]
        rw [hA_eq] at hnodup
        have hnd := List.nodup_append.mp hnodup
        rw [herase, List.mem_append] at hmem
        rcases hmem with htake | hdrop
        · exact hnd.2.2 p htake p List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hnd.2.1).1 hdrop
      rcases quicksortJointPMF_support part.1 hn part.2.2.2 hL_nodup hleft with
        ⟨hpermL, hl'L, _, _, _⟩
      rcases quicksortJointPMF_support part.2.1 hn leftRes.l' hR_nodup hright with
        ⟨hpermR, _, _, _, _⟩
      have hdisp_part : ∀ z : Fin n, ∀ t ≤ part.2.2.1.length,
          ((applySwaps l' (part.2.2.1.take t)).symm z).val ≤ (l'_ref.symm z).val + M ∧
          (l'_ref.symm z).val ≤ ((applySwaps l' (part.2.2.1.take t)).symm z).val + M := by
        intro z t ht
        have htake : (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps).take t =
            part.2.2.1.take t := by
          rw [List.append_assoc, List.take_append_of_le_length ht]
        have h := hdisp z t (by simp; omega)
        rwa [htake] at h
      have hdisp_L : ∀ z : Fin n, ∀ t ≤ leftRes.swaps.length,
          ((applySwaps part.2.2.2 (leftRes.swaps.take t)).symm z).val ≤ (l'_ref.symm z).val + M ∧
          (l'_ref.symm z).val ≤
            ((applySwaps part.2.2.2 (leftRes.swaps.take t)).symm z).val + M := by
        intro z t ht
        have htake : (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps).take (part.2.2.1.length + t) =
            part.2.2.1 ++ leftRes.swaps.take t := by
          rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
            Nat.add_sub_cancel_left, List.take_append_of_le_length ht]
        have h := hdisp z (part.2.2.1.length + t) (by simp; omega)
        rw [htake, applySwaps_append, ← hl'_p] at h
        exact h
      have hdisp_R : ∀ z : Fin n, ∀ t ≤ rightRes.swaps.length,
          ((applySwaps leftRes.l' (rightRes.swaps.take t)).symm z).val ≤ (l'_ref.symm z).val + M ∧
          (l'_ref.symm z).val ≤
            ((applySwaps leftRes.l' (rightRes.swaps.take t)).symm z).val + M := by
        intro z t ht
        have htake : (part.2.2.1 ++ leftRes.swaps ++ rightRes.swaps).take
              (part.2.2.1.length + leftRes.swaps.length + t) =
            (part.2.2.1 ++ leftRes.swaps) ++ rightRes.swaps.take t := by
          have hlen12 : (part.2.2.1 ++ leftRes.swaps).length =
              part.2.2.1.length + leftRes.swaps.length := List.length_append
          rw [List.take_append, hlen12, List.take_of_length_le (by omega),
            Nat.add_sub_cancel_left]
        have h := hdisp z (part.2.2.1.length + leftRes.swaps.length + t) (by simp; omega)
        rw [htake, applySwaps_append, applySwaps_append, ← hl'_p, ← hl'L] at h
        exact h
      have hleft_vs_p : ∀ x ∈ leftRes.out, (l'_ref.symm x).val ≤ (l'_ref.symm p).val + 2 * M := by
        intro x hx
        rcases hpartL x (hpermL.subset hx) with ⟨t, ht, hlt⟩
        have hdx := (hdisp_part x t (le_of_lt ht)).2
        have hdp := (hdisp_part p t (le_of_lt ht)).1
        dsimp only [p] at hdp ⊢
        omega
      have hp_vs_right : ∀ y ∈ rightRes.out, (l'_ref.symm p).val ≤ (l'_ref.symm y).val + 2 * M := by
        intro y hy
        have hy_p2 : y ∈ part.2.1 := hpermR.subset hy
        have hne : y ≠ p :=
          fun heq ↦ hp_not_rest (hperm_p.subset (List.mem_append_right _ (heq ▸ hy_p2)))
        rcases hpartR y hy_p2 hne with ⟨t, ht, hlt⟩
        have hdp := (hdisp_part p t (le_of_lt ht)).2
        have hdy := (hdisp_part y t (le_of_lt ht)).1
        dsimp only [p] at hdp ⊢
        omega
      have ihL := ih part.1.length hL part.1 part.2.2.2 hL_nodup hleft hdisp_L rfl
      have ihR := ih part.2.1.length hR part.2.1 leftRes.l' hR_nodup hright hdisp_R rfl
      intro i j hi hj hij
      dsimp only at hi hj ⊢
      by_cases hiL : i < leftRes.out.length
      · rw [List.getElem_append_left hiL]
        by_cases hjL : j < leftRes.out.length
        · rw [List.getElem_append_left hjL]
          exact ihL i j hiL hjL hij
        · rw [List.getElem_append_right (by omega)]
          by_cases hj_eq : j = leftRes.out.length
          · have hsub : j - leftRes.out.length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            have h1 := hleft_vs_p leftRes.out[i] (List.getElem_mem hiL)
            dsimp only [p] at h1; omega
          · have hj_sub : j - leftRes.out.length - 1 < rightRes.out.length := by
              simp only [List.length_append, List.length_cons] at hj; omega
            rw [getElem_cons_pos _ _ (by omega)]
            have h1 := hleft_vs_p leftRes.out[i] (List.getElem_mem hiL)
            have h2 := hp_vs_right rightRes.out[j - leftRes.out.length - 1]
              (List.getElem_mem hj_sub)
            omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        by_cases hi_eq : i = leftRes.out.length
        · have hsi : i - leftRes.out.length = 0 := by omega
          have hj_sub : j - leftRes.out.length - 1 < rightRes.out.length := by
            simp only [List.length_append, List.length_cons] at hj; omega
          simp only [hsi, List.getElem_cons_zero]
          rw [getElem_cons_pos _ _ (by omega)]
          have h2 := hp_vs_right rightRes.out[j - leftRes.out.length - 1]
            (List.getElem_mem hj_sub)
          dsimp only [p] at h2; omega
        · rw [getElem_cons_pos _ _ (by omega), getElem_cons_pos _ _ (by omega)]
          simp only [List.length_append, List.length_cons] at hi hj
          exact ihR (i - leftRes.out.length - 1) (j - leftRes.out.length - 1)
            (by omega) (by omega) (by omega)

/-- Deterministic inversion bound (Step B): if every item is touched at most `M` times during
quicksort, then the output list has Kendall tau distance at most `6 * M * n` from `res.l'`. -/
theorem quicksortJointPMF_inversions_le {n M : ℕ} {hn : 2 ≤ n} (l₀ l'₀ : Equiv.Perm (Fin n))
    {res : QSResult n} (hsupp : res ∈ (quicksortJointPMF (List.ofFn l₀) hn l'₀).support)
    (htouch : ∀ z : Fin n, touches l'₀ z res.swaps ≤ M)
    (hperm : res.out.Perm (List.finRange n)) :
    kendallTau (listToPerm res.out hperm) res.l' ≤ 6 * M * n := by
  have hnodup : (List.ofFn l₀).Nodup := List.nodup_ofFn.mpr l₀.injective
  rcases quicksortJointPMF_support (List.ofFn l₀) hn l'₀ hnodup hsupp with ⟨_, hl', _, _, _⟩
  have hdisp : ∀ z : Fin n, ∀ k ≤ res.swaps.length,
      ((applySwaps l'₀ (res.swaps.take k)).symm z).val ≤ (l'₀.symm z).val + M ∧
      (l'₀.symm z).val ≤ ((applySwaps l'₀ (res.swaps.take k)).symm z).val + M := by
    intro z k _
    rcases rank_diff_le_touches l'₀ z (res.swaps.take k) with ⟨h1, h2⟩
    have ht := le_trans (touches_take_le l'₀ z res.swaps k) (htouch z)
    omega
  have hord := quicksortJointPMF_order_disp (List.ofFn l₀) hn l'₀ l'₀ hnodup hsupp hdisp
  have hlen : res.out.length = n := by rw [hperm.length_eq, List.length_finRange]
  let σ : Equiv.Perm (Fin n) := relativePerm (listToPerm res.out hperm) res.l'
  have hgap : ∀ i j : Fin n, (i, j) ∈ inversionSet σ →
      (σ j).val < (σ i).val ∧ (σ i).val ≤ (σ j).val + 6 * M := by
    intro i j hij
    rw [mem_inversionSet] at hij
    refine ⟨hij.2, ?_⟩
    have hi_lt : i.val < res.out.length := by omega
    have hj_lt : j.val < res.out.length := by omega
    have h0 := hord i.val j.val hi_lt hj_lt hij.1
    have hσi : (σ i).val = (res.l'.symm res.out[i.val]).val := by
      simp [σ, relativePerm_apply, listToPerm_apply]
    have hσj : (σ j).val = (res.l'.symm res.out[j.val]).val := by
      simp [σ, relativePerm_apply, listToPerm_apply]
    rw [hσi, hσj, hl']
    have hdi := (rank_diff_le_touches l'₀ res.out[i.val] res.swaps).2
    have hdj := (rank_diff_le_touches l'₀ res.out[j.val] res.swaps).1
    have hti := htouch res.out[i.val]
    have htj := htouch res.out[j.val]
    omega
  have hcard : (inversionSet σ).card ≤ 6 * M * n := by
    have hsub : inversionSet σ ⊆
        Finset.univ.biUnion fun i : Fin n ↦
          (Finset.univ.filter fun j : Fin n ↦ (i, j) ∈ inversionSet σ).image (fun j ↦ (i, j)) := by
      intro p hp
      rcases p with ⟨i, j⟩
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, ?_, rfl⟩⟩
      simpa using hp
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    have hrow : ∀ i : Fin n,
        ((Finset.univ.filter fun j : Fin n ↦ (i, j) ∈ inversionSet σ).image
          (fun j ↦ (i, j))).card ≤ 6 * M := by
      intro i
      refine le_trans Finset.card_image_le ?_
      let T : Finset ℕ := Finset.Ico ((σ i).val - 6 * M) (σ i).val
      have hinj : Set.InjOn (fun j : Fin n ↦ (σ j).val)
          (Finset.univ.filter fun j : Fin n ↦ (i, j) ∈ inversionSet σ : Set (Fin n)) := by
        intro j₁ _ j₂ _ heq
        exact σ.injective (Fin.ext heq)
      have hmaps : Set.MapsTo (fun j : Fin n ↦ (σ j).val)
          (Finset.univ.filter fun j : Fin n ↦ (i, j) ∈ inversionSet σ : Set (Fin n))
          (T : Set ℕ) := by
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hgap i j hj with ⟨h1, h2⟩
        simp only [Finset.mem_coe, T, Finset.mem_Ico]
        omega
      have hle := Finset.card_le_card_of_injOn (fun j : Fin n ↦ (σ j).val) hmaps hinj
      have hT : T.card ≤ 6 * M := by rw [Nat.card_Ico]; omega
      exact hle.trans hT
    calc ∑ i : Fin n,
          ((Finset.univ.filter fun j : Fin n ↦ (i, j) ∈ inversionSet σ).image
            (fun j ↦ (i, j))).card
      _ ≤ ∑ _i : Fin n, 6 * M := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 6 * M * n := by simp [mul_comm]
  have hkt : kendallTau (listToPerm res.out hperm) res.l' = inversions σ := by
    have h1 := InsState.invCount_eq (InsState.init hn (listToPerm res.out hperm) res.l')
    rw [InsState.invCount_eq_kendallTau] at h1
    simp only [InsState.init_l, InsState.init_l'] at h1
    have hperm_eq : (InsState.init hn (listToPerm res.out hperm) res.l').perm = σ := by
      ext x; simp [σ, InsState.perm_apply, relativePerm_apply]
    rwa [hperm_eq] at h1
  rw [hkt, inversions_eq_card_inversionSet]
  exact hcard

end Papers.arxiv_1805_03350
