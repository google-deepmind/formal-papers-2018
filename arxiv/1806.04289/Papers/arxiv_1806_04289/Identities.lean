module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.MainTheorem
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities for `(n - 1)^(n - 1)` and Catalan Index Count

This module proves Corollary 3.15 of Dochtermann and King (`arXiv:1806.04289v4`), establishes that
its indexing set has Catalan cardinality `C_{n-1}`, and proves the equivalent Benjamin–Juhnke
factorial identity.

## Main declarations

- `IsSubdiagonalCountTuple`, `subdiagonalCountTuples`: the indexing set of tuples `k : Fin m → ℕ`
  with `∑_{i ≤ r} k i ≤ r + 1` for all `r : Fin m`.
- `card_subdiagonalCountTuples`: the cardinality of `subdiagonalCountTuples m` equals
  `catalan (m + 1)` (hence `catalan (n - 1)` for `m = n - 2` and `n ≥ 2`).
- `fallingChooseProduct`, `sum_fallingChooseProduct_eq_pow`: Corollary 3.15: for `n ≥ 2`,
  `∑ k ∈ subdiagonalCountTuples (n - 2), ∏ i, (n - ∑_{j < i} k j).choose (k i) = (n - 1)^(n - 1)`.
- `benjaminJuhnkeTerm`, `prod_factorial_dvd_factorial_of_mem_subdiagonalCountTuples`,
  `benjaminJuhnkeTerm_cast_rat`, `sum_benjaminJuhnke_eq_pow`: the Benjamin–Juhnke identity: for
  `n ≥ 2`, `∑ k ∈ subdiagonalCountTuples (n - 2), (n - 1)! / ∏ i, (k i)! = (n - 1)^(n - 1)`.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.4, Corollary 3.15 (`(n - 1)^{n - 1}` binomial-product sum, Catalan term count
    `C_{n-1}`, and Benjamin–Juhnke factorial form): `sum_fallingChooseProduct_eq_pow`,
    `card_subdiagonalCountTuples`, `sum_benjaminJuhnke_eq_pow`, `benjaminJuhnkeTerm_cast_rat`.
-/

public section

namespace Papers.arxiv_1806_04289

open Combinatorics

/-! ### 1. Subdiagonal Count Tuples and Catalan Cardinality -/

/-- A tuple `k : Fin m → ℕ` satisfies the subdiagonal prefix-sum condition
`k_0 + ⋯ + k_r ≤ r + 1` for every `r : Fin m` (corresponding to `k_1 + ⋯ + k_j ≤ j` in 1-based
indexing for `1 ≤ j ≤ m`). -/
@[expose] def IsSubdiagonalCountTuple {m : ℕ} (k : Fin m → ℕ) : Prop :=
  ∀ r : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ r), k i ≤ r.1 + 1

/-- Definitional unfolding of `IsSubdiagonalCountTuple`. -/
lemma isSubdiagonalCountTuple_def {m : ℕ} (k : Fin m → ℕ) :
    IsSubdiagonalCountTuple k =
      ∀ r : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ r), k i ≤ r.1 + 1 := by rfl

/-- Decidability instance for `IsSubdiagonalCountTuple`. -/
instance instDecidableIsSubdiagonalCountTuple {m : ℕ} (k : Fin m → ℕ) :
    Decidable (IsSubdiagonalCountTuple k) := by
  rw [isSubdiagonalCountTuple_def]
  infer_instance

/-- Every entry of a subdiagonal count tuple `k : Fin m → ℕ` is bounded by `m`. -/
lemma apply_le_of_isSubdiagonalCountTuple {m : ℕ} {k : Fin m → ℕ}
    (hk : IsSubdiagonalCountTuple k) (i : Fin m) : k i ≤ m := by
  have h1 : k i ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), k j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have h2 := hk i
  omega

/-- The total sum of a subdiagonal count tuple of length `m` is at most `m`. -/
lemma sum_le_of_isSubdiagonalCountTuple {m : ℕ} {k : Fin m → ℕ}
    (hk : IsSubdiagonalCountTuple k) : ∑ i : Fin m, k i ≤ m := by
  cases m with
  | zero => simp
  | succ m' =>
    have hlast := hk (Fin.last m')
    have hall : Finset.univ.filter (· ≤ Fin.last m') = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [hall, Fin.val_last] at hlast
    exact hlast

/-- The finite set of subdiagonal count tuples `k : Fin m → Fin (m + 1)`. Using `Fin (m + 1)`
values gives a canonical `Finset` with zero loss of generality since every entry of a subdiagonal
tuple is `≤ m`. -/
@[expose] def subdiagonalCountTuples (m : ℕ) : Finset (Fin m → Fin (m + 1)) :=
  Finset.univ.filter fun k ↦ IsSubdiagonalCountTuple (fun i ↦ (k i).1)

/-- Definitional unfolding of `subdiagonalCountTuples`. -/
lemma subdiagonalCountTuples_def (m : ℕ) :
    subdiagonalCountTuples m =
      Finset.univ.filter fun k ↦ IsSubdiagonalCountTuple (fun i ↦ (k i).1) := by rfl

@[simp, grind =]
lemma mem_subdiagonalCountTuples {m : ℕ} {k : Fin m → Fin (m + 1)} :
    k ∈ subdiagonalCountTuples m ↔ IsSubdiagonalCountTuple (fun i ↦ (k i).1) := by
  simp [subdiagonalCountTuples_def]

private def subdiagonalWithSum (m b : ℕ) : Finset (Fin m → Fin (m + 1)) :=
  (subdiagonalCountTuples m).filter fun k ↦ ∑ i : Fin m, (k i).1 = b

private lemma sum_filter_le_castSucc {m : ℕ} (f : Fin (m + 1) → ℕ) (r : Fin m) :
    ∑ i ∈ Finset.univ.filter (· ≤ Fin.castSucc r), f i =
      ∑ i ∈ Finset.univ.filter (· ≤ r), f (Fin.castSucc i) := by
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
      have := (Finset.mem_filter.mp hi).2
      simp only [Fin.le_def, Fin.val_castSucc] at this
      omega⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2
      simpa [Fin.le_def] using this⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨Fin.castSucc j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma choose_le_choose_succ_of_two_mul_lt {a r : ℕ} (h : 2 * r < a) :
    a.choose r ≤ a.choose (r + 1) := by
  have h1 := Nat.choose_succ_right_eq a r
  have hle : r + 1 ≤ a - r := by omega
  have hmul : a.choose r * (r + 1) ≤ a.choose (r + 1) * (r + 1) := by
    rw [h1]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

private lemma card_subdiagonalWithSum_eq :
    ∀ m b : ℕ, b ≤ m →
      (subdiagonalWithSum m b).card =
        if b = 0 then 1 else (m + b).choose b - (m + b).choose (b - 1) := by
  intro m
  induction m with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    have huniq : subdiagonalWithSum 0 0 = {Fin.elim0} := by
      ext k
      simp only [subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples,
        Finset.mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl; exact ⟨fun r ↦ r.elim0, by simp⟩
    rw [huniq, Finset.card_singleton, ite_eq_left rfl]
  | succ m ih =>
    intro b hb
    have hpart :
        subdiagonalWithSum (m + 1) b =
          (Finset.range (min m b + 1)).biUnion fun a ↦
            (subdiagonalWithSum (m + 1) b).filter fun k ↦
              ∑ i : Fin m, (k (Fin.castSucc i)).1 = a := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hk
        set a := ∑ i : Fin m, (k (Fin.castSucc i)).1
        have hsum_all := (Finset.mem_filter.mp hk).2
        rw [Fin.sum_univ_castSucc] at hsum_all
        have hab : a ≤ b := by omega
        have ham : a ≤ m := by
          have hk_sub := mem_subdiagonalCountTuples.mp (Finset.mem_filter.mp hk).1
          have hinit : IsSubdiagonalCountTuple (fun i : Fin m ↦ (k (Fin.castSucc i)).1) := by
            intro r
            have hr := hk_sub (Fin.castSucc r)
            rw [sum_filter_le_castSucc] at hr
            simpa using hr
          exact sum_le_of_isSubdiagonalCountTuple hinit
        exact ⟨a, by omega, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩
        exact hk
    have hdisj : Set.PairwiseDisjoint (Finset.range (min m b + 1) : Set ℕ)
        (fun a ↦ (subdiagonalWithSum (m + 1) b).filter fun k ↦
          ∑ i : Fin m, (k (Fin.castSucc i)).1 = a) := by
      intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun k h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hfiber : ∀ a ∈ Finset.range (min m b + 1),
        ((subdiagonalWithSum (m + 1) b).filter fun k ↦
            ∑ i : Fin m, (k (Fin.castSucc i)).1 = a).card =
          (subdiagonalWithSum m a).card := by
      intro a ha
      have ha_le : a ≤ min m b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ham : a ≤ m := le_trans ha_le (min_le_left _ _)
      have hab : a ≤ b := le_trans ha_le (min_le_right _ _)
      refine Finset.card_bij
        (fun k hk i ↦ ⟨(k (Fin.castSucc i)).1, by
          have hsum_a := (Finset.mem_filter.mp hk).2
          have hle : (k (Fin.castSucc i)).1 ≤ ∑ j : Fin m, (k (Fin.castSucc j)).1 :=
            Finset.single_le_sum (f := fun j : Fin m ↦ (k (Fin.castSucc j)).1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega⟩)
        (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun l hl ↦ ?_)
      · rw [Finset.mem_filter] at hk
        rw [subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples]
        refine ⟨fun r ↦ ?_, hk.2⟩
        have hr := (mem_subdiagonalCountTuples.mp (Finset.mem_filter.mp hk.1).1) (Fin.castSucc r)
        rw [sum_filter_le_castSucc] at hr
        simpa using hr
      · rw [Finset.mem_filter] at hk₁ hk₂
        have hsum1 := (Finset.mem_filter.mp hk₁.1).2
        have hsum2 := (Finset.mem_filter.mp hk₂.1).2
        rw [Fin.sum_univ_castSucc, hk₁.2] at hsum1
        rw [Fin.sum_univ_castSucc, hk₂.2] at hsum2
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact Fin.ext (by omega)
        · exact Fin.ext (by simpa using congrArg Fin.val (congrFun heq j))
      · rw [subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples] at hl
        let k : Fin (m + 1) → Fin (m + 1 + 1) :=
          Fin.snoc (fun i : Fin m ↦ ⟨(l i).1, by have := (l i).2; omega⟩) ⟨b - a, by omega⟩
        refine ⟨k, ?_, ?_⟩
        · rw [Finset.mem_filter, subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples]
          have hsum_init : ∑ i : Fin m, (k (Fin.castSucc i)).1 = a := by simpa [k] using hl.2
          have hsum_all : ∑ i : Fin (m + 1), (k i).1 = b := by
            rw [Fin.sum_univ_castSucc, hsum_init]
            simp only [k, Fin.snoc_last]
            omega
          refine ⟨⟨fun r ↦ ?_, hsum_all⟩, hsum_init⟩
          refine Fin.lastCases ?_ (fun r' ↦ ?_) r
          · have hall : Finset.univ.filter (· ≤ Fin.last m) = Finset.univ := by
              ext i; simp [Fin.le_last]
            rw [hall, hsum_all, Fin.val_last]
            omega
          · rw [sum_filter_le_castSucc, Fin.val_castSucc]
            simpa [k] using hl.1 r'
        · funext i
          exact Fin.ext (by simp [k])
    rw [Finset.sum_congr rfl hfiber]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceIte]
      rw [ih 0 (Nat.zero_le m), ite_eq_left rfl]
    · rw [ite_eq_right hb0]
      have htele : ∀ k : ℕ, k ≤ m →
          ∑ a ∈ Finset.range (k + 1), (subdiagonalWithSum m a).card =
            if k = 0 then 1 else (m + 1 + k).choose k - (m + 1 + k).choose (k - 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [Finset.range_one, Finset.sum_singleton, ih 0 (Nat.zero_le m), ite_eq_left rfl,
            ite_eq_left rfl]
        | succ k ihk =>
          intro hk
          rw [Finset.sum_range_succ, ihk (by omega), ih (k + 1) hk,
            ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k)]
          simp only [Nat.add_sub_cancel]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceIte, zero_add, Nat.choose_one_right, Nat.choose_zero_right]
            omega
          · rw [ite_eq_right hk0]
            have hle1 : (m + 1 + k).choose (k - 1) ≤ (m + 1 + k).choose k := by
              have h1 :=
                choose_le_choose_succ_of_two_mul_lt (a := m + 1 + k) (r := k - 1) (by omega)
              rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at h1
            have hle2 : (m + (k + 1)).choose k ≤ (m + (k + 1)).choose (k + 1) :=
              choose_le_choose_succ_of_two_mul_lt (a := m + (k + 1)) (r := k) (by omega)
            have hpas1 : (m + 1 + (k + 1)).choose (k + 1) =
                (m + 1 + k).choose k + (m + 1 + k).choose (k + 1) := by
              rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, Nat.choose_succ_succ]
            have hpas2 : (m + 1 + (k + 1)).choose k =
                (m + 1 + k).choose (k - 1) + (m + 1 + k).choose k := by
              have hk_eq : (k - 1).succ = k := by omega
              have h := Nat.choose_succ_succ (m + 1 + k) (k - 1)
              rw [hk_eq, show (m + 1 + k).succ = m + 1 + (k + 1) by omega] at h
              exact h
            have hmeq : m + (k + 1) = m + 1 + k := by omega
            rw [hmeq] at hle2 ⊢
            omega
      rw [htele (min m b) (min_le_left _ _)]
      by_cases hbm : b ≤ m
      · rw [min_eq_right hbm, ite_eq_right hb0]
      · have hbeq : b = m + 1 := by omega
        subst hbeq
        rw [min_eq_left (Nat.le_succ m)]
        by_cases hm0 : m = 0
        · subst hm0
          simp
        · rw [ite_eq_right hm0]
          have hsymm : (m + 1 + m).choose (m + 1) = (m + 1 + m).choose m := by
            have h := Nat.choose_symm (n := m + 1 + m) (k := m) (by omega)
            have hsub : m + 1 + m - m = m + 1 := by omega
            rwa [hsub] at h
          have hpas1 : (m + 1 + (m + 1)).choose (m + 1) =
              (m + 1 + m).choose m + (m + 1 + m).choose (m + 1) := by
            rw [show m + 1 + (m + 1) = (m + 1 + m) + 1 by omega, Nat.choose_succ_succ]
          have hpas2 : (m + 1 + (m + 1)).choose m =
              (m + 1 + m).choose (m - 1) + (m + 1 + m).choose m := by
            have hm_eq : (m - 1).succ = m := by omega
            have h := Nat.choose_succ_succ (m + 1 + m) (m - 1)
            rw [hm_eq, show (m + 1 + m).succ = m + 1 + (m + 1) by omega] at h
            exact h
          simp only [Nat.add_sub_cancel]
          rw [hpas1, hpas2, hsymm]
          omega

/-- The number of subdiagonal count tuples of length `m` is the Catalan number `catalan (m + 1)`
(so for `n ≥ 2` and `m = n - 2`, there are `catalan (n - 1)` terms). -/
theorem card_subdiagonalCountTuples (m : ℕ) :
    (subdiagonalCountTuples m).card = catalan (m + 1) := by
  classical
  have hbij : (subdiagonalCountTuples m).card = (subdiagonalWithSum (m + 1) (m + 1)).card := by
    let snocOf (k : Fin m → Fin (m + 1)) (hk : k ∈ subdiagonalCountTuples m) :
        Fin (m + 1) → Fin (m + 1 + 1) :=
      Fin.snoc (fun i : Fin m ↦ (⟨(k i).1, by have := (k i).2; omega⟩ : Fin (m + 1 + 1)))
        ⟨m + 1 - ∑ i : Fin m, (k i).1, by
          have := sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk); omega⟩
    refine Finset.card_bij snocOf (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun l hl ↦ ?_)
    · rw [subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples]
      have hle := sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk)
      have hsum_all : ∑ i : Fin (m + 1), (snocOf k hk i).1 = m + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [snocOf, Fin.snoc_castSucc, Fin.snoc_last]
        omega
      refine ⟨fun r ↦ ?_, hsum_all⟩
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · have hall : Finset.univ.filter (· ≤ Fin.last m) = Finset.univ := by
          ext i; simp [Fin.le_last]
        rw [hall, hsum_all, Fin.val_last]
      · rw [sum_filter_le_castSucc, Fin.val_castSucc]
        simpa [snocOf] using (mem_subdiagonalCountTuples.mp hk) r'
    · funext i
      have hi := congrArg Fin.val (congrFun heq (Fin.castSucc i))
      exact Fin.ext (by simpa [snocOf] using hi)
    · rw [subdiagonalWithSum, Finset.mem_filter, mem_subdiagonalCountTuples] at hl
      have hinit_sub : IsSubdiagonalCountTuple (fun i : Fin m ↦ (l (Fin.castSucc i)).1) := by
        intro r
        have hr := hl.1 (Fin.castSucc r)
        rw [sum_filter_le_castSucc] at hr
        simpa using hr
      have hsum_init_le : ∑ i : Fin m, (l (Fin.castSucc i)).1 ≤ m :=
        sum_le_of_isSubdiagonalCountTuple hinit_sub
      let k : Fin m → Fin (m + 1) := fun i ↦
        ⟨(l (Fin.castSucc i)).1, by
          have hle : (l (Fin.castSucc i)).1 ≤ ∑ j : Fin m, (l (Fin.castSucc j)).1 :=
            Finset.single_le_sum (f := fun j : Fin m ↦ (l (Fin.castSucc j)).1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega⟩
      have hk_mem : k ∈ subdiagonalCountTuples m :=
        mem_subdiagonalCountTuples.mpr hinit_sub
      refine ⟨k, hk_mem, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ Fin.ext (by simp [snocOf, k])) i
      have hsum_all := hl.2
      rw [Fin.sum_univ_castSucc] at hsum_all
      exact Fin.ext (by simp [snocOf, k]; omega)
  rw [hbij, card_subdiagonalWithSum_eq (m + 1) (m + 1) le_rfl,
    ite_eq_right (Nat.succ_ne_zero m)]
  simp only [Nat.add_sub_cancel]
  have hcat := succ_mul_catalan_eq_centralBinom (m + 1)
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  have hrel : (m + 2) * (2 * (m + 1)).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
    have h := Nat.choose_succ_right_eq (2 * (m + 1)) m
    have hsub : 2 * (m + 1) - m = m + 2 := by omega
    rw [hsub] at h
    linarith
  have hle : (2 * (m + 1)).choose m ≤ (2 * (m + 1)).choose (m + 1) :=
    choose_le_choose_succ_of_two_mul_lt (a := 2 * (m + 1)) (r := m) (by omega)
  have h2m : m + 1 + (m + 1) = 2 * (m + 1) := by omega
  rw [h2m]
  have hmul : (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) =
      (m + 2) * catalan (m + 1) := by
    zify [hle]
    zify at hcat hrel
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 2) hmul

/-! ### 2. Corollary 3.15 (Equation (2)) -/

/-- The falling product of binomial coefficients
`∏ i : Fin (n - 2), (n - ∑_{j < i} k j).choose (k i)`. -/
@[expose] def fallingChooseProduct (n : ℕ) (k : Fin (n - 2) → Fin (n - 2 + 1)) : ℕ :=
  ∏ i : Fin (n - 2), (n - ∑ j ∈ Finset.univ.filter (· < i), (k j).1).choose (k i).1

/-- Definitional unfolding of `fallingChooseProduct`. -/
lemma fallingChooseProduct_def (n : ℕ) (k : Fin (n - 2) → Fin (n - 2 + 1)) :
    fallingChooseProduct n k =
      ∏ i : Fin (n - 2), (n - ∑ j ∈ Finset.univ.filter (· < i), (k j).1).choose (k i).1 := by rfl

/-- Given a spherical parking function `x : Fin n → Fin n` (`n ≥ 2`), its high-value multiplicity
tuple `k : Fin (n - 2) → Fin (n - 2 + 1)` where `k i` counts the coordinates `a` with
`(x a).1 = n - 1 - i.1`. -/
def sphericalMultiplicityTuple {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n)
    (hx : IsSphericalParkingFunction x) : Fin (n - 2) → Fin (n - 2 + 1) :=
  fun i ↦
    ⟨(Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card, by
      have hcard := ((isSphericalParkingFunction_iff_card hn x).mp hx).2 (i.1 + 2) (by omega)
        (by omega)
      have hsub :
          (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1) ⊆
            Finset.univ.filter fun a : Fin n ↦ n - (i.1 + 2) + 1 ≤ (x a).1 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        omega
      have hlt := (Finset.card_le_card hsub).trans_lt hcard
      have hi_lt : i.1 < n - 2 := i.2
      omega⟩

private lemma pairwiseDisjoint_filter_sub_eq {m n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Fin n) (T : Finset (Fin m)) (c : ℕ) (hmc : m ≤ c + 1) :
    Set.PairwiseDisjoint (T : Set (Fin m))
      (fun i ↦ S.filter fun a ↦ (x a).1 = c - i.1) := by
  intro i₁ _ i₂ _ hne
  exact Finset.disjoint_left.mpr fun a h1 h2 ↦
    hne (Fin.ext (by
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      have hi1 := i₁.2; have hi2 := i₂.2; omega))

/-- The multiplicity tuple of a spherical parking function lies in `subdiagonalCountTuples (n - 2)`.
-/
theorem sphericalMultiplicityTuple_mem {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n)
    (hx : IsSphericalParkingFunction x) :
    sphericalMultiplicityTuple hn x hx ∈ subdiagonalCountTuples (n - 2) := by
  rw [mem_subdiagonalCountTuples]
  intro r
  have hcard2 := ((isSphericalParkingFunction_iff_card hn x).mp hx).2 (r.1 + 2) (by omega)
    (by omega)
  have hdisj :=
    pairwiseDisjoint_filter_sub_eq Finset.univ x (Finset.univ.filter (· ≤ r)) (n - 1) (by omega)
  have hunion :
      (Finset.univ.filter (· ≤ r)).biUnion
          (fun i : Fin (n - 2) ↦ Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1) =
        Finset.univ.filter fun a : Fin n ↦ n - (r.1 + 2) + 1 ≤ (x a).1 := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hir, hxa⟩
      have hir' : i.1 ≤ r.1 := hir
      omega
    · intro hge
      have hlt : (x a).1 < n := (x a).2
      refine ⟨⟨n - 1 - (x a).1, by omega⟩, ?_, ?_⟩
      · change n - 1 - (x a).1 ≤ r.1
        omega
      · change (x a).1 = n - 1 - (n - 1 - (x a).1)
        omega
  have hsum :
      ∑ i ∈ Finset.univ.filter (· ≤ r), (sphericalMultiplicityTuple hn x hx i).1 =
        (Finset.univ.filter fun a : Fin n ↦ n - (r.1 + 2) + 1 ≤ (x a).1).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
    rfl
  rw [hsum]
  omega

private lemma card_disjoint_finsets_eq_fallingChoose {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (c : Fin m → ℕ),
      ∑ i : Fin m, c i ≤ S.card →
      (Finset.univ.filter fun A : Fin m → Finset (Fin n) ↦
          (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
            (∀ i j, i ≠ j → Disjoint (A i) (A j))).card =
        ∏ i : Fin m, (S.card - ∑ j ∈ Finset.univ.filter (· < i), c j).choose (c i) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S c _
    rw [Fin.prod_univ_zero]
    have huniq :
        (Finset.univ.filter fun A : Fin 0 → Finset (Fin n) ↦
          (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
            (∀ i j, i ≠ j → Disjoint (A i) (A j))) = {Fin.elim0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [huniq, Finset.card_singleton]
  | succ m ih =>
    intro S c hsum
    rw [Fin.prod_univ_succ]
    have hpart :
        (Finset.univ.filter fun A : Fin (m + 1) → Finset (Fin n) ↦
            (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
              (∀ i j, i ≠ j → Disjoint (A i) (A j))) =
          (S.powersetCard (c 0)).biUnion fun B ↦
            (Finset.univ.filter fun A : Fin (m + 1) → Finset (Fin n) ↦
              (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
                (∀ i j, i ≠ j → Disjoint (A i) (A j))).filter fun A ↦ A 0 = B := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ ⟨A 0, ⟨h.1 0, h.2.1 0⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    have hdisj : Set.PairwiseDisjoint ((S.powersetCard (c 0)) : Set (Finset (Fin n)))
        (fun B ↦ (Finset.univ.filter fun A : Fin (m + 1) → Finset (Fin n) ↦
          (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
            (∀ i j, i ≠ j → Disjoint (A i) (A j))).filter fun A ↦ A 0 = B) := by
      intro B₁ _ B₂ _ hne
      exact Finset.disjoint_left.mpr fun A h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hfiber_B : ∀ B ∈ S.powersetCard (c 0),
        ((Finset.univ.filter fun A : Fin (m + 1) → Finset (Fin n) ↦
            (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
              (∀ i j, i ≠ j → Disjoint (A i) (A j))).filter fun A ↦ A 0 = B).card =
          ∏ i : Fin m,
            (S.card - ∑ j ∈ Finset.univ.filter (· < i.succ), c j).choose (c i.succ) := by
      intro B hB
      obtain ⟨hBS, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hSdiff_card : (S \ B).card = S.card - c 0 := by
        rw [Finset.card_sdiff_of_subset hBS, hBcard]
      have hsum_tail : ∑ i : Fin m, c i.succ ≤ (S \ B).card := by
        rw [Fin.sum_univ_succ] at hsum
        omega
      have htail_bij :
          ((Finset.univ.filter fun A : Fin (m + 1) → Finset (Fin n) ↦
              (∀ i, A i ⊆ S) ∧ (∀ i, (A i).card = c i) ∧
                (∀ i j, i ≠ j → Disjoint (A i) (A j))).filter fun A ↦ A 0 = B).card =
            (Finset.univ.filter fun A' : Fin m → Finset (Fin n) ↦
              (∀ i, A' i ⊆ S \ B) ∧ (∀ i, (A' i).card = c i.succ) ∧
                (∀ i j, i ≠ j → Disjoint (A' i) (A' j))).card := by
        refine Finset.card_bij (fun A _ i ↦ A i.succ) (fun A hA ↦ ?_)
          (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_) (fun A' hA' ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter] at hA
          rcases hA with ⟨⟨_, hsub, hcard, hdj⟩, hA0⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i ↦ ?_, fun i ↦ hcard i.succ,
            fun i j hij ↦ hdj i.succ j.succ (fun h ↦ hij (Fin.succ_injective m h))⟩
          intro x hx
          rw [Finset.mem_sdiff]
          refine ⟨hsub i.succ hx, fun hxB ↦ ?_⟩
          have hd := hdj 0 i.succ (Fin.succ_ne_zero i).symm
          rw [hA0, Finset.disjoint_left] at hd
          exact hd hxB hx
        · rw [Finset.mem_filter] at hA₁ hA₂
          funext i
          refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
          exact hA₁.2.trans hA₂.2.symm
        · rw [Finset.mem_filter] at hA'
          rcases hA' with ⟨_, hsub, hcard, hdj⟩
          refine ⟨Fin.cons B A', ?_, by funext i; simp⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, rfl⟩
          · refine Fin.cases hBS (fun j ↦ (hsub j).trans Finset.sdiff_subset) i
          · refine Fin.cases hBcard (fun j ↦ hcard j) i
          · refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
            · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j hij
              rw [Finset.disjoint_right]
              intro x hx
              exact (Finset.mem_sdiff.mp (hsub j' hx)).2
            · refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_) j hij
              · rw [Finset.disjoint_left]
                intro x hx
                exact (Finset.mem_sdiff.mp (hsub i' hx)).2
              · exact hdj i' j' (fun h' ↦ h (congrArg Fin.succ h'))
      rw [htail_bij, ih (S \ B) (fun i ↦ c i.succ) hsum_tail, hSdiff_card]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hlt_eq :
          ∑ j ∈ Finset.univ.filter (· < i.succ), c j =
            c 0 + ∑ j ∈ Finset.univ.filter (· < i), c j.succ := by
        have hfilt :
            Finset.univ.filter (· < i.succ) =
              insert 0 ((Finset.univ.filter (· < i)).image Fin.succ) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          refine Fin.cases ?_ (fun y ↦ ?_) x
          · simp [Fin.succ_pos]
          · simp [Fin.succ_ne_zero]
        rw [hfilt, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦
          Fin.succ_injective m h)]
      rw [hlt_eq, Nat.sub_add_eq]
    rw [Finset.sum_congr rfl hfiber_B, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    have hemp0 : Finset.univ.filter (· < (0 : Fin (m + 1))) = ∅ := by
      ext j; simp
    rw [hemp0, Finset.sum_empty, Nat.sub_zero]

/-- For any `k ∈ subdiagonalCountTuples (n - 2)` (`n ≥ 2`), the number of spherical parking
functions of length `n` with high-value multiplicities `k` equals `fallingChooseProduct n k`. -/
theorem card_filter_multiplicity_eq {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 2) → Fin (n - 2 + 1)) (hk : k ∈ subdiagonalCountTuples (n - 2)) :
    ((sphericalParkingFunctions n).filter fun x ↦
        ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
          (k i).1).card =
      fallingChooseProduct n k := by
  classical
  have hfilter_eq :
      ((sphericalParkingFunctions n).filter fun x ↦
          ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
            (k i).1) =
        (Finset.univ : Finset (Fin n → Fin n)).filter fun x ↦
          (∀ a : Fin n, 1 ≤ (x a).1) ∧
            ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
              (k i).1 := by
    ext x
    simp only [Finset.mem_filter, mem_sphericalParkingFunctions, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hmult⟩
      exact ⟨hx.1, hmult⟩
    · rintro ⟨hpos, hmult⟩
      refine ⟨(isSphericalParkingFunction_iff_card hn x).mpr ⟨hpos, fun r hr1 hrn ↦ ?_⟩, hmult⟩
      by_cases hr1' : r = 1
      · subst hr1'
        have hemp : (Finset.univ.filter fun a : Fin n ↦ n - 1 + 1 ≤ (x a).1) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := (x a).2
          omega
        rw [hemp, Finset.card_empty]
        omega
      · set r' : Fin (n - 2) := ⟨r - 2, by omega⟩
        have hdisj :=
          pairwiseDisjoint_filter_sub_eq Finset.univ x (Finset.univ.filter (· ≤ r')) (n - 1)
            (by omega)
        have hunion :
            (Finset.univ.filter (· ≤ r')).biUnion
                (fun i : Fin (n - 2) ↦ Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1) =
              Finset.univ.filter fun a : Fin n ↦ n - r + 1 ≤ (x a).1 := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hir, hxa⟩
            have hir' : i.1 ≤ r - 2 := hir
            omega
          · intro hge
            have hlt := (x a).2
            refine ⟨⟨n - 1 - (x a).1, by omega⟩, ?_, ?_⟩
            · change n - 1 - (x a).1 ≤ r - 2
              omega
            · change (x a).1 = n - 1 - (n - 1 - (x a).1)
              omega
        rw [← hunion, Finset.card_biUnion hdisj]
        have hsum_eq :
            ∑ i ∈ Finset.univ.filter (· ≤ r'),
                (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
              ∑ i ∈ Finset.univ.filter (· ≤ r'), (k i).1 :=
          Finset.sum_congr rfl fun i _ ↦ hmult i
        rw [hsum_eq]
        have hbd : ∑ i ∈ Finset.univ.filter (· ≤ r'), (k i).1 ≤ r'.1 + 1 :=
          (mem_subdiagonalCountTuples.mp hk) r'
        have hr'val : r'.1 = r - 2 := by rfl
        omega
  rw [hfilter_eq]
  have hsum_k : ∑ i : Fin (n - 2), (k i).1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 := sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk)
    omega
  have hcard_gen := card_disjoint_finsets_eq_fallingChoose (n - 2) Finset.univ (fun i ↦ (k i).1)
    hsum_k
  simp only [Finset.card_univ, Fintype.card_fin] at hcard_gen
  rw [fallingChooseProduct_def, ← hcard_gen]
  refine Finset.card_bij
    (fun x _ i ↦ Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1)
    (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun A hA ↦ ?_)
  · rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun _ ↦ Finset.subset_univ _, hx.2.2, fun i j hij ↦ ?_⟩
    exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
      hij (Fin.ext (by
        have e1 := (Finset.mem_filter.mp ha₁).2
        have e2 := (Finset.mem_filter.mp ha₂).2
        omega))
  · rw [Finset.mem_filter] at hx₁ hx₂
    funext a
    by_cases h1 : (x₁ a).1 = 1
    · have h2 : (x₂ a).1 = 1 := by
        by_contra hne
        have hge2 : 2 ≤ (x₂ a).1 := by have := hx₂.2.1 a; omega
        have hlt := (x₂ a).2
        let i : Fin (n - 2) := ⟨n - 1 - (x₂ a).1, by omega⟩
        have ha2 : a ∈ Finset.univ.filter fun b : Fin n ↦ (x₂ b).1 = n - 1 - i.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [i]; omega⟩
        have ha1 : a ∈ Finset.univ.filter fun b : Fin n ↦ (x₁ b).1 = n - 1 - i.1 :=
          (congrFun heq i).symm ▸ ha2
        have e1 := (Finset.mem_filter.mp ha1).2
        simp only [i] at e1
        omega
      exact Fin.ext (h1.trans h2.symm)
    · have hge2 : 2 ≤ (x₁ a).1 := by have := hx₁.2.1 a; omega
      have hlt := (x₁ a).2
      let i : Fin (n - 2) := ⟨n - 1 - (x₁ a).1, by omega⟩
      have ha1 : a ∈ Finset.univ.filter fun b : Fin n ↦ (x₁ b).1 = n - 1 - i.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [i]; omega⟩
      have ha2 : a ∈ Finset.univ.filter fun b : Fin n ↦ (x₂ b).1 = n - 1 - i.1 :=
        (congrFun heq i) ▸ ha1
      have e2 := (Finset.mem_filter.mp ha2).2
      simp only [i] at e2
      exact Fin.ext (by omega)
  · rw [Finset.mem_filter] at hA
    rcases hA with ⟨_, _, hcard, hdj⟩
    let x : Fin n → Fin n := fun a ↦
      if h : ∃ i : Fin (n - 2), a ∈ A i then
        ⟨n - 1 - (Classical.choose h).1, by omega⟩
      else
        ⟨1, by omega⟩
    have hx_val : ∀ a, (x a).1 =
        if h : ∃ i : Fin (n - 2), a ∈ A i then n - 1 - (Classical.choose h).1 else 1 := fun a ↦ by
      dsimp only [x]
      split_ifs <;> rfl
    have hx_mem : ∀ (i : Fin (n - 2)) (a : Fin n), (x a).1 = n - 1 - i.1 ↔ a ∈ A i := by
      intro i a
      rw [hx_val]
      split_ifs with h
      · set j := Classical.choose h
        have hj : a ∈ A j := Classical.choose_spec h
        have hi_lt : i.1 < n - 2 := i.2
        have hj_lt : j.1 < n - 2 := j.2
        constructor
        · intro heq
          have hji : j = i := Fin.ext (by omega)
          exact hji ▸ hj
        · intro hai
          have hji : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdj j i hne) hj hai
          rw [hji]
      · have hi_lt : i.1 < n - 2 := i.2
        constructor
        · intro heq; omega
        · intro hai; exact (h ⟨i, hai⟩).elim
    have hfilt : ∀ i : Fin (n - 2),
        (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1) = A i := fun i ↦ by
      ext a
      simp [hx_mem]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · rw [hx_val]
      split_ifs with h
      · have := (Classical.choose h).2; omega
      · exact le_rfl
    · rw [hfilt i, hcard i]
    · funext i
      exact hfilt i

/-- For every integer `n ≥ 2`,
`∑ k ∈ subdiagonalCountTuples (n - 2), fallingChooseProduct n k = (n - 1) ^ (n - 1)`. -/
theorem sum_fallingChooseProduct_eq_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ subdiagonalCountTuples (n - 2), fallingChooseProduct n k = (n - 1) ^ (n - 1) := by
  classical
  rw [← card_sphericalParkingFunctions hn]
  have hpart :
      sphericalParkingFunctions n =
        (subdiagonalCountTuples (n - 2)).biUnion fun k ↦
          (sphericalParkingFunctions n).filter fun x ↦
            ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
              (k i).1 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hx' := mem_sphericalParkingFunctions.mp hx
      exact ⟨sphericalMultiplicityTuple hn x hx', sphericalMultiplicityTuple_mem hn x hx', hx,
        fun _ ↦ rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj :
      Set.PairwiseDisjoint
        ((subdiagonalCountTuples (n - 2)) : Set (Fin (n - 2) → Fin (n - 2 + 1)))
        (fun k ↦ (sphericalParkingFunctions n).filter fun x ↦
          ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin n ↦ (x a).1 = n - 1 - i.1).card =
            (k i).1) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne (funext fun i ↦
        Fin.ext (((Finset.mem_filter.mp h1).2 i).symm.trans ((Finset.mem_filter.mp h2).2 i)))
  rw [hpart, Finset.card_biUnion hdisj]
  exact (Finset.sum_congr rfl fun k hk ↦ card_filter_multiplicity_eq hn k hk).symm

/-! ### 3. The Benjamin–Juhnke Identity (Equation (3)) -/

/-- The Benjamin–Juhnke summand `(n - 1)! / ∏ i, (k i)!`. -/
@[expose] def benjaminJuhnkeTerm (n : ℕ) (k : Fin (n - 2) → Fin (n - 2 + 1)) : ℕ :=
  (n - 1).factorial / ∏ i : Fin (n - 2), (k i).1.factorial

/-- Definitional unfolding of `benjaminJuhnkeTerm`. -/
lemma benjaminJuhnkeTerm_def (n : ℕ) (k : Fin (n - 2) → Fin (n - 2 + 1)) :
    benjaminJuhnkeTerm n k = (n - 1).factorial / ∏ i : Fin (n - 2), (k i).1.factorial := by rfl

private lemma sum_choose_factorial_mul_takacsForestCount {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, m.choose d * d.factorial * takacsForestCount m d = m ^ m := by
  have hm_pos : 0 < m := by omega
  refine Nat.eq_of_mul_eq_mul_left hm_pos ?_
  rw [Finset.mul_sum]
  have hreidx :
      ∑ d ∈ Finset.Icc 1 m, m * (m.choose d * d.factorial * takacsForestCount m d) =
        ∑ j ∈ Finset.range m,
          ((m.factorial / j.factorial) * m ^ (j + 1) -
            (if j = 0 then 0 else (m.factorial / (j - 1).factorial) * m ^ j)) := by
    refine Finset.sum_bij (fun d _ ↦ m - d)
      (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hd₁
        have h2 := Finset.mem_Icc.mp hd₂
        omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun d hd ↦ ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
    set j := m - d with hj_def
    have hch_fac : m.choose d * d.factorial = m.factorial / j.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hdm
      rw [← hj_def] at h
      rw [← h, Nat.mul_div_cancel _ (Nat.factorial_pos j)]
    have hmul_t : m * takacsForestCount m d = d * m ^ j :=
      mul_takacsForestCount hd1 hdm
    have hLHS :
        m * (m.choose d * d.factorial * takacsForestCount m d) =
          (m.factorial / j.factorial) * (d * m ^ j) := by
      calc
        m * (m.choose d * d.factorial * takacsForestCount m d)
            = (m.choose d * d.factorial) * (m * takacsForestCount m d) := by ring
        _ = (m.factorial / j.factorial) * (d * m ^ j) := by rw [hch_fac, hmul_t]
    rw [hLHS]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0, Nat.sub_zero]
      have hdm_eq : d = m := by omega
      subst hdm_eq
      simp [hj0]
    · rw [ite_eq_right hj0]
      have hfac_div :
          (m.factorial / j.factorial) * j = m.factorial / (j - 1).factorial := by
        have hj_eq : j = (j - 1) + 1 := by omega
        have hdvd : j.factorial ∣ m.factorial := Nat.factorial_dvd_factorial (by omega)
        have h1 : j.factorial = j * (j - 1).factorial := by
          conv_lhs => rw [hj_eq, Nat.factorial_succ, ← hj_eq]
        refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j - 1)) ?_
        rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
        calc
          (m.factorial / j.factorial) * j * (j - 1).factorial
              = (m.factorial / j.factorial) * (j * (j - 1).factorial) := by ring
          _ = (m.factorial / j.factorial) * j.factorial := by rw [← h1]
          _ = m.factorial := Nat.div_mul_cancel hdvd
      have hdm_eq : d + j = m := by omega
      have hterm1 : (m.factorial / j.factorial) * (d * m ^ j) +
          (m.factorial / (j - 1).factorial) * m ^ j =
          (m.factorial / j.factorial) * m ^ (j + 1) := by
        rw [← hfac_div, pow_succ]
        calc
          (m.factorial / j.factorial) * (d * m ^ j) +
              (m.factorial / j.factorial) * j * m ^ j
              = (m.factorial / j.factorial) * ((d + j) * m ^ j) := by ring
          _ = (m.factorial / j.factorial) * (m * m ^ j) := by rw [hdm_eq]
          _ = (m.factorial / j.factorial) * (m ^ j * m) := by ring
      omega
  rw [hreidx]
  have htele_aux : ∀ t : ℕ, 1 ≤ t → t ≤ m →
      ∑ j ∈ Finset.range t,
          ((m.factorial / j.factorial) * m ^ (j + 1) -
            (if j = 0 then 0 else (m.factorial / (j - 1).factorial) * m ^ j)) =
        (m.factorial / (t - 1).factorial) * m ^ t := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t iht =>
      intro htm
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [Finset.sum_range_succ, iht (by omega) (by omega), ite_eq_right ht0]
        simp only [Nat.add_sub_cancel]
        have hle :
            (m.factorial / (t - 1).factorial) * m ^ t ≤
              (m.factorial / t.factorial) * m ^ (t + 1) := by
          have hfac_div :
              (m.factorial / t.factorial) * t = m.factorial / (t - 1).factorial := by
            have ht_eq : t = (t - 1) + 1 := by omega
            have h1 : t.factorial = t * (t - 1).factorial := by
              conv_lhs => rw [ht_eq, Nat.factorial_succ, ← ht_eq]
            refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (t - 1)) ?_
            rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
            calc
              (m.factorial / t.factorial) * t * (t - 1).factorial
                  = (m.factorial / t.factorial) * (t * (t - 1).factorial) := by ring
              _ = (m.factorial / t.factorial) * t.factorial := by rw [← h1]
              _ = m.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
          rw [← hfac_div, pow_succ]
          have htm' : t ≤ m := by omega
          calc
            (m.factorial / t.factorial) * t * m ^ t
                = (m.factorial / t.factorial) * m ^ t * t := by ring
            _ ≤ (m.factorial / t.factorial) * m ^ t * m := Nat.mul_le_mul_left _ htm'
            _ = (m.factorial / t.factorial) * (m ^ t * m) := by ring
        omega
  rw [htele_aux m hm1 le_rfl]
  have hfac_m : m.factorial / (m - 1).factorial = m := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, Nat.factorial_succ, ← hm_eq]
    rw [Nat.mul_div_cancel _ (Nat.factorial_pos (m - 1))]
  rw [hfac_m]

private lemma card_fun_fiber_mul_prod_factorial :
    ∀ (M N : ℕ) (c : Fin M → ℕ), ∑ i : Fin M, c i = N →
      (Finset.univ.filter fun f : Fin N → Fin M ↦
          ∀ i : Fin M, (Finset.univ.filter fun a : Fin N ↦ f a = i).card = c i).card *
        ∏ i : Fin M, (c i).factorial = N.factorial := by
  classical
  intro M
  induction M with
  | zero =>
    intro N c hsum
    have hN0 : N = 0 := by simpa using hsum.symm
    subst hN0
    rw [Fin.prod_univ_zero, mul_one, Nat.factorial_zero]
    have huniq :
        (Finset.univ.filter fun f : Fin 0 → Fin 0 ↦
          ∀ i : Fin 0, (Finset.univ.filter fun a : Fin 0 ↦ f a = i).card = c i) =
          {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [huniq, Finset.card_singleton]
  | succ M ihM =>
    intro N c hsum
    rw [Fin.prod_univ_succ]
    have hpartB :
        (Finset.univ.filter fun f : Fin N → Fin (M + 1) ↦
            ∀ i : Fin (M + 1), (Finset.univ.filter fun a : Fin N ↦ f a = i).card = c i) =
          ((Finset.univ : Finset (Fin N)).powersetCard (c 0)).biUnion fun B ↦
            (Finset.univ.filter fun f : Fin N → Fin (M + 1) ↦
              ∀ i : Fin (M + 1), (Finset.univ.filter fun a : Fin N ↦ f a = i).card = c i).filter
                fun f ↦ (Finset.univ.filter fun a : Fin N ↦ f a = 0) = B := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun h ↦ ⟨Finset.univ.filter fun a ↦ f a = 0, h 0, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    have hdisjB :
        Set.PairwiseDisjoint
          (((Finset.univ : Finset (Fin N)).powersetCard (c 0)) : Set (Finset (Fin N)))
          (fun B ↦ (Finset.univ.filter fun f : Fin N → Fin (M + 1) ↦
            ∀ i : Fin (M + 1), (Finset.univ.filter fun a : Fin N ↦ f a = i).card = c i).filter
              fun f ↦ (Finset.univ.filter fun a : Fin N ↦ f a = 0) = B) := by
      intro B₁ _ B₂ _ hne
      exact Finset.disjoint_left.mpr fun f h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpartB, Finset.card_biUnion hdisjB]
    have hc0_le : c 0 ≤ N := by rw [Fin.sum_univ_succ] at hsum; omega
    have hsum_tail : ∑ i : Fin M, c i.succ = N - c 0 := by rw [Fin.sum_univ_succ] at hsum; omega
    have hfiberB : ∀ B ∈ (Finset.univ : Finset (Fin N)).powersetCard (c 0),
        ((Finset.univ.filter fun f : Fin N → Fin (M + 1) ↦
            ∀ i : Fin (M + 1), (Finset.univ.filter fun a : Fin N ↦ f a = i).card = c i).filter
              fun f ↦ (Finset.univ.filter fun a : Fin N ↦ f a = 0) = B).card =
          (Finset.univ.filter fun g : Fin (N - c 0) → Fin M ↦
            ∀ i : Fin M, (Finset.univ.filter fun a : Fin (N - c 0) ↦ g a = i).card =
              c i.succ).card := by
      intro B hB
      have hBcard : B.card = c 0 := (Finset.mem_powersetCard.mp hB).2
      have hcompl_card : Fintype.card {a : Fin N // a ∉ B} = N - c 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hBcard]
      let eC : {a : Fin N // a ∉ B} ≃ Fin (N - c 0) := Fintype.equivFinOfCardEq hcompl_card
      refine Finset.card_bij
        (fun f hf a ↦ (f (eC.symm a).1).pred (by
          have hB_eq := (Finset.mem_filter.mp hf).2
          intro h0
          have hmem : (eC.symm a).1 ∈ Finset.univ.filter fun b : Fin N ↦ f b = 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          exact (eC.symm a).2 (hB_eq ▸ hmem)))
        (fun f hf ↦ ?_)
        (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
        (fun g hg ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_filter] at hf
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        rw [← hf.1.2 i.succ]
        refine Finset.card_bij (fun a _ ↦ (eC.symm a).1)
          (fun a ha ↦ ?_)
          (fun _ _ _ _ h ↦ eC.symm.injective (Subtype.ext h))
          (fun a ha ↦ ?_)
        · rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [Fin.succ_pred] using congrArg Fin.succ ha.2
        · rw [Finset.mem_filter] at ha
          have ha_notB : a ∉ B := by
            rw [← hf.2, Finset.mem_filter]
            rintro ⟨_, h0⟩
            exact Fin.succ_ne_zero i (ha.2.symm.trans h0)
          refine ⟨eC ⟨a, ha_notB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simp [ha.2]
      · rw [Finset.mem_filter] at hf₁ hf₂
        funext a
        by_cases haB : a ∈ B
        · have hm1 : a ∈ Finset.univ.filter fun b : Fin N ↦ f₁ b = 0 := hf₁.2.symm ▸ haB
          have hm2 : a ∈ Finset.univ.filter fun b : Fin N ↦ f₂ b = 0 := hf₂.2.symm ▸ haB
          exact (Finset.mem_filter.mp hm1).2.trans (Finset.mem_filter.mp hm2).2.symm
        · have hp := congrFun heq (eC ⟨a, haB⟩)
          simp only [Equiv.symm_apply_apply] at hp
          simpa [Fin.succ_pred] using congrArg Fin.succ hp
      · rw [Finset.mem_filter] at hg
        let f : Fin N → Fin (M + 1) := fun a ↦
          if ha : a ∈ B then 0 else (g (eC ⟨a, ha⟩)).succ
        refine ⟨f, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter]
          have hB_eq : (Finset.univ.filter fun a : Fin N ↦ f a = 0) = B := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
            split_ifs with ha
            · simp [ha]
            · simp [ha, Fin.succ_ne_zero]
          refine ⟨⟨Finset.mem_univ _, fun i ↦ ?_⟩, hB_eq⟩
          refine Fin.cases (by rw [hB_eq, hBcard]) (fun j ↦ ?_) i
          rw [← hg.2 j]
          refine Finset.card_bij
            (fun a ha ↦ eC ⟨a, fun haB ↦ by
              have hfa := (Finset.mem_filter.mp ha).2
              simp only [f, dite_eq_left haB] at hfa
              exact Fin.succ_ne_zero j hfa.symm⟩)
            (fun a ha ↦ ?_)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (eC.injective h))
            (fun a ha ↦ ?_)
          · rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hfa := ha.2
            have ha_notB : a ∉ B := fun haB ↦ by
              simp only [f, dite_eq_left haB] at hfa
              exact Fin.succ_ne_zero j hfa.symm
            simp only [f, dite_eq_right ha_notB] at hfa
            exact Fin.succ_injective M hfa
          · rw [Finset.mem_filter] at ha
            refine ⟨(eC.symm a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            simp [f, (eC.symm a).2, ha.2]
        · funext a
          simp [f, (eC.symm a).2]
    rw [Finset.sum_congr rfl hfiberB, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      N.choose (c 0) *
          (Finset.univ.filter fun g : Fin (N - c 0) → Fin M ↦
            ∀ i : Fin M, (Finset.univ.filter fun a : Fin (N - c 0) ↦ g a = i).card =
              c i.succ).card *
        ((c 0).factorial * ∏ i : Fin M, (c i.succ).factorial)
          = N.choose (c 0) * (c 0).factorial *
              ((Finset.univ.filter fun g : Fin (N - c 0) → Fin M ↦
                ∀ i : Fin M, (Finset.univ.filter fun a : Fin (N - c 0) ↦ g a = i).card =
                  c i.succ).card * ∏ i : Fin M, (c i.succ).factorial) := by ring
      _ = N.choose (c 0) * (c 0).factorial * (N - c 0).factorial := by
            rw [ihM (N - c 0) (fun i ↦ c i.succ) hsum_tail]
      _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hc0_le

/-- Exact divisibility for every summand of the Benjamin–Juhnke identity: for any
`k ∈ subdiagonalCountTuples (n - 2)`, `∏ i, (k i).1!` divides `(n - 1)!`. -/
theorem prod_factorial_dvd_factorial_of_mem_subdiagonalCountTuples {n : ℕ}
    {k : Fin (n - 2) → Fin (n - 2 + 1)} (hk : k ∈ subdiagonalCountTuples (n - 2)) :
    (∏ i : Fin (n - 2), (k i).1.factorial) ∣ (n - 1).factorial := by
  have hsum : ∑ i : Fin (n - 2), (k i).1 ≤ n - 2 :=
    sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk)
  have hmul := card_fun_fiber_mul_prod_factorial (n - 2) (∑ i : Fin (n - 2), (k i).1)
    (fun i ↦ (k i).1) rfl
  have h1 : (∏ i : Fin (n - 2), (k i).1.factorial) ∣ (∑ i : Fin (n - 2), (k i).1).factorial :=
    ⟨_, hmul.symm.trans (mul_comm _ _)⟩
  exact h1.trans (Nat.factorial_dvd_factorial (by omega))

/-- Rational form of `benjaminJuhnkeTerm`: for every `k ∈ subdiagonalCountTuples (n - 2)`,
`(benjaminJuhnkeTerm n k : ℚ) = ((n - 1).factorial : ℚ) / ∏ i, ((k i).1.factorial : ℚ)`. -/
theorem benjaminJuhnkeTerm_cast_rat {n : ℕ}
    {k : Fin (n - 2) → Fin (n - 2 + 1)} (hk : k ∈ subdiagonalCountTuples (n - 2)) :
    (benjaminJuhnkeTerm n k : ℚ) =
      ((n - 1).factorial : ℚ) / ∏ i : Fin (n - 2), ((k i).1.factorial : ℚ) := by
  have hdvd := prod_factorial_dvd_factorial_of_mem_subdiagonalCountTuples hk
  have hpos : 0 < ∏ i : Fin (n - 2), (k i).1.factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  rw [benjaminJuhnkeTerm_def, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hpos.ne')]
  push_cast
  rfl

/-- **Benjamin–Juhnke identity**: for every `n ≥ 2`,
`∑ k ∈ subdiagonalCountTuples (n - 2), benjaminJuhnkeTerm n k = (n - 1) ^ (n - 1)`. -/
theorem sum_benjaminJuhnke_eq_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ subdiagonalCountTuples (n - 2), benjaminJuhnkeTerm n k = (n - 1) ^ (n - 1) := by
  classical
  set m := n - 1 with hm_def
  have hm1 : 1 ≤ m := by omega
  have hsum_k_le : ∀ k ∈ subdiagonalCountTuples (n - 2), ∑ i : Fin (n - 2), (k i).1 ≤ n - 2 :=
    fun _ hk ↦ sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk)
  rw [← sum_choose_factorial_mul_takacsForestCount hm1]
  have hpart_k :
      subdiagonalCountTuples (n - 2) =
        (Finset.Icc 1 m).biUnion fun d ↦
          (subdiagonalCountTuples (n - 2)).filter fun k ↦ ∑ i : Fin (n - 2), (k i).1 = m - d := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hk
      have hle := hsum_k_le k hk
      exact ⟨m - ∑ i : Fin (n - 2), (k i).1, ⟨by omega, by omega⟩, hk, by omega⟩
    · rintro ⟨_, _, hk, _⟩
      exact hk
  have hdisj_k : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
      (fun d ↦ (subdiagonalCountTuples (n - 2)).filter fun k ↦
        ∑ i : Fin (n - 2), (k i).1 = m - d) := by
    intro d₁ hd₁ d₂ hd₂ hne
    exact Finset.disjoint_left.mpr fun k h1 h2 ↦
      hne (by
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have h1' := Finset.mem_Icc.mp hd₁
        have h2' := Finset.mem_Icc.mp hd₂
        omega)
  rw [hpart_k, Finset.sum_biUnion hdisj_k]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
  rw [← sphericalRaisedCount_eq_takacsForestCount m hm1 d hdm, sphericalRaisedCount_def]
  set S0 : Finset (Fin (m + 1)) := initRaisedSet m (m - d)
  have hS0_card : S0.card = m - d := card_initRaisedSet (by omega)
  have hpart_x :
      sphericalRaisedFinset m S0 =
        ((subdiagonalCountTuples (n - 2)).filter fun k ↦
            ∑ i : Fin (n - 2), (k i).1 = m - d).biUnion fun k ↦
          (sphericalRaisedFinset m S0).filter fun x ↦
            ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hx' := mem_sphericalRaisedFinset.mp hx
      let k : Fin (n - 2) → Fin (n - 2 + 1) := fun i ↦
        ⟨(S0.filter fun a ↦ (x a).1 = m - i.1).card, by
          have hle := Finset.card_le_card (Finset.filter_subset (fun a ↦ (x a).1 = m - i.1) S0)
          omega⟩
      have hk_sum : ∑ i : Fin (n - 2), (k i).1 = m - d := by
        have hdj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (n - 2))) : Set (Fin (n - 2)))
            (fun i ↦ S0.filter fun a ↦ (x a).1 = m - i.1) := by
          intro i₁ _ i₂ _ hne
          exact Finset.disjoint_left.mpr fun a h1 h2 ↦
            hne (Fin.ext (by
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              have := (x a).2
              omega))
        have hun : (Finset.univ : Finset (Fin (n - 2))).biUnion
            (fun i ↦ S0.filter fun a ↦ (x a).1 = m - i.1) = S0 := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨_, ha, _⟩; exact ha
          · intro ha
            have hge2 : 2 ≤ (x a).1 := mem_raisedCoordSet.mp (hx'.2.symm ▸ ha)
            have hlt : (x a).1 < m + 1 := (x a).2
            exact ⟨⟨m - (x a).1, by omega⟩, ha, by change (x a).1 = m - (m - (x a).1); omega⟩
        calc ∑ i : Fin (n - 2), (k i).1
            = ((Finset.univ : Finset (Fin (n - 2))).biUnion
                (fun i ↦ S0.filter fun a ↦ (x a).1 = m - i.1)).card :=
              (Finset.card_biUnion hdj).symm
          _ = S0.card := by rw [hun]
          _ = m - d := hS0_card
      have hk_mem : k ∈ subdiagonalCountTuples (n - 2) := by
        rw [mem_subdiagonalCountTuples]
        intro r
        have hcard := ((isSphericalParkingFunction_iff_card (by omega) x).mp hx'.1).2
          (r.1 + 2) (by omega) (by omega)
        have hdj := pairwiseDisjoint_filter_sub_eq S0 x (Finset.univ.filter (· ≤ r)) m (by omega)
        have hun :
            (Finset.univ.filter (· ≤ r)).biUnion
                (fun i : Fin (n - 2) ↦ S0.filter fun a ↦ (x a).1 = m - i.1) =
              Finset.univ.filter fun a : Fin (m + 1) ↦ (m + 1) - (r.1 + 2) + 1 ≤ (x a).1 := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hir, _, hxa⟩
            have hir' : i.1 ≤ r.1 := hir
            omega
          · intro hge
            have hge2 : 2 ≤ (x a).1 := by omega
            have haS0 : a ∈ S0 := hx'.2 ▸ mem_raisedCoordSet.mpr hge2
            have hlt := (x a).2
            exact ⟨⟨m - (x a).1, by omega⟩, by change m - (x a).1 ≤ r.1; omega, haS0,
              by change (x a).1 = m - (m - (x a).1); omega⟩
        have hsum :
            ∑ i ∈ Finset.univ.filter (· ≤ r), (k i).1 =
              (Finset.univ.filter fun a : Fin (m + 1) ↦
                (m + 1) - (r.1 + 2) + 1 ≤ (x a).1).card := by
          rw [← hun, Finset.card_biUnion hdj]
        rw [hsum]
        omega
      exact ⟨k, ⟨hk_mem, hk_sum⟩, hx, fun _ ↦ rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj_x :
      Set.PairwiseDisjoint
        (((subdiagonalCountTuples (n - 2)).filter fun k ↦
            ∑ i : Fin (n - 2), (k i).1 = m - d) : Set (Fin (n - 2) → Fin (n - 2 + 1)))
        (fun k ↦ (sphericalRaisedFinset m S0).filter fun x ↦
          ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne (funext fun i ↦
        Fin.ext (((Finset.mem_filter.mp h1).2 i).symm.trans ((Finset.mem_filter.mp h2).2 i)))
  rw [hpart_x, Finset.card_biUnion hdisj_x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_sub := (Finset.mem_filter.mp hk).1
  have hk_sum := (Finset.mem_filter.mp hk).2
  have hprod_pos : 0 < ∏ i : Fin (n - 2), (k i).1.factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hfiber_mult :
      ((sphericalRaisedFinset m S0).filter fun x ↦
          ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1).card *
        ∏ i : Fin (n - 2), (k i).1.factorial = (m - d).factorial := by
    have hbij :
        ((sphericalRaisedFinset m S0).filter fun x ↦
            ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1).card =
          (Finset.univ.filter fun f : ↥S0 → Fin (n - 2) ↦
            ∀ i : Fin (n - 2), (Finset.univ.filter fun a : ↥S0 ↦ f a = i).card = (k i).1).card := by
      refine Finset.card_bij
        (fun x hx a ↦ ⟨m - (x a.1).1, by
          have hx' := mem_sphericalRaisedFinset.mp (Finset.mem_filter.mp hx).1
          have hge2 : 2 ≤ (x a.1).1 := mem_raisedCoordSet.mp (hx'.2.symm ▸ a.2)
          omega⟩)
        (fun x hx ↦ ?_)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
        (fun f hf ↦ ?_)
      · rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        rw [← hx.2 i]
        refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ?_)
        · rw [Finset.mem_filter] at ha ⊢
          have hx' := mem_sphericalRaisedFinset.mp hx.1
          have hge2 : 2 ≤ (x a.1).1 := mem_raisedCoordSet.mp (hx'.2.symm ▸ a.2)
          have hlt := (x a.1).2
          have heq : m - (x a.1).1 = i.1 := congrArg Fin.val ha.2
          exact ⟨a.2, by omega⟩
        · rw [Finset.mem_filter] at ha
          refine ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, rfl⟩
          change m - (x a).1 = i.1
          omega
      · rw [Finset.mem_filter, mem_sphericalRaisedFinset] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ S0
        · have heq_a : m - (x₁ a).1 = m - (x₂ a).1 := congrArg Fin.val (congrFun heq ⟨a, ha⟩)
          have h1 : 2 ≤ (x₁ a).1 := mem_raisedCoordSet.mp (hx₁.1.2.symm ▸ ha)
          have h2 : 2 ≤ (x₂ a).1 := mem_raisedCoordSet.mp (hx₂.1.2.symm ▸ ha)
          have hl1 := (x₁ a).2
          have hl2 := (x₂ a).2
          exact Fin.ext (by omega)
        · have h1_ge : 1 ≤ (x₁ a).1 := hx₁.1.1.1 a
          have h2_ge : 1 ≤ (x₂ a).1 := hx₂.1.1.1 a
          have h1_lt : ¬ 2 ≤ (x₁ a).1 := by
            have : a ∉ raisedCoordSet x₁ := hx₁.1.2.symm ▸ ha
            simpa [mem_raisedCoordSet] using this
          have h2_lt : ¬ 2 ≤ (x₂ a).1 := by
            have : a ∉ raisedCoordSet x₂ := hx₂.1.2.symm ▸ ha
            simpa [mem_raisedCoordSet] using this
          exact Fin.ext (by omega)
      · rw [Finset.mem_filter] at hf
        let x : Fin (m + 1) → Fin (m + 1) := fun a ↦
          if ha : a ∈ S0 then ⟨m - (f ⟨a, ha⟩).1, by omega⟩ else ⟨1, by omega⟩
        have hx_val : ∀ a, (x a).1 = if ha : a ∈ S0 then m - (f ⟨a, ha⟩).1 else 1 := fun a ↦ by
          dsimp only [x]; split_ifs <;> rfl
        have hS0_x : ∀ i : Fin (n - 2),
            (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1 := fun i ↦ by
          rw [← hf.2 i]
          refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩)
            (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun a ha ↦ ?_)
          · rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
            have hxa := ha.2
            rw [hx_val, dite_eq_left ha.1] at hxa
            have h1 := (f ⟨a, ha.1⟩).2
            have h2 := i.2
            omega
          · rw [Finset.mem_filter] at ha
            refine ⟨a.1, Finset.mem_filter.mpr ⟨a.2, ?_⟩, rfl⟩
            rw [hx_val, dite_eq_left a.2, ha.2]
        have hraised : raisedCoordSet x = S0 := by
          ext a
          rw [mem_raisedCoordSet, hx_val]
          split_ifs with ha
          · have := (f ⟨a, ha⟩).2
            simp only [ha, iff_true]
            omega
          · simp [ha]
        have hsph : IsSphericalParkingFunction x := by
          rw [isSphericalParkingFunction_iff_card (by omega)]
          refine ⟨fun a ↦ ?_, fun r hr1 hrn ↦ ?_⟩
          · rw [hx_val]
            split_ifs with ha
            · have := (f ⟨a, ha⟩).2
              omega
            · exact le_rfl
          · by_cases hr1' : r = 1
            · subst hr1'
              have hemp :
                  (Finset.univ.filter fun a : Fin (m + 1) ↦ (m + 1) - 1 + 1 ≤ (x a).1) = ∅ := by
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false]
                have := (x a).2
                omega
              rw [hemp, Finset.card_empty]
              omega
            · by_cases hrm : r = m
              · subst hrm
                have hsub : (m + 1) - m + 1 = 2 := by omega
                rw [hsub]
                have heq : (Finset.univ.filter fun a : Fin (m + 1) ↦ 2 ≤ (x a).1) = S0 := by
                  simpa [raisedCoordSet_def] using hraised
                rw [heq, hS0_card]
                omega
              · set r' : Fin (n - 2) := ⟨r - 2, by omega⟩
                have hdj :=
                  pairwiseDisjoint_filter_sub_eq S0 x (Finset.univ.filter (· ≤ r')) m (by omega)
                have hun :
                    (Finset.univ.filter (· ≤ r')).biUnion
                        (fun i : Fin (n - 2) ↦ S0.filter fun a ↦ (x a).1 = m - i.1) =
                      Finset.univ.filter fun a : Fin (m + 1) ↦ (m + 1) - r + 1 ≤ (x a).1 := by
                  ext a
                  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨i, hir, _, hxa⟩
                    have hir' : i.1 ≤ r - 2 := hir
                    omega
                  · intro hge
                    have haS0 : a ∈ S0 := hraised ▸ mem_raisedCoordSet.mpr (by omega)
                    have hlt := (x a).2
                    exact ⟨⟨m - (x a).1, by omega⟩, by change m - (x a).1 ≤ r - 2; omega, haS0,
                      by change (x a).1 = m - (m - (x a).1); omega⟩
                rw [← hun, Finset.card_biUnion hdj]
                have hsum_eq :
                    ∑ i ∈ Finset.univ.filter (· ≤ r'),
                        (S0.filter fun a ↦ (x a).1 = m - i.1).card =
                      ∑ i ∈ Finset.univ.filter (· ≤ r'), (k i).1 :=
                  Finset.sum_congr rfl fun i _ ↦ hS0_x i
                rw [hsum_eq]
                have hbd : ∑ i ∈ Finset.univ.filter (· ≤ r'), (k i).1 ≤ r'.1 + 1 :=
                  (mem_subdiagonalCountTuples.mp hk_sub) r'
                have hr'val : r'.1 = r - 2 := by rfl
                omega
        refine ⟨x, Finset.mem_filter.mpr ⟨mem_sphericalRaisedFinset.mpr ⟨hsph, hraised⟩, hS0_x⟩, ?_⟩
        funext a
        apply Fin.ext
        change m - (x a.1).1 = (f a).1
        rw [hx_val, dite_eq_left a.2]
        have hf_lt : (f a).1 < n - 2 := (f a).2
        have ha_eq : (⟨a.1, a.2⟩ : ↥S0) = a := by rfl
        rw [ha_eq]
        omega
    rw [hbij]
    have hcard_S0 : Fintype.card ↥S0 = m - d := by rw [Fintype.card_coe, hS0_card]
    let eS0 : ↥S0 ≃ Fin (m - d) := Fintype.equivFinOfCardEq hcard_S0
    have hbij2 :
        (Finset.univ.filter fun f : ↥S0 → Fin (n - 2) ↦
            ∀ i : Fin (n - 2), (Finset.univ.filter fun a : ↥S0 ↦ f a = i).card = (k i).1).card =
          (Finset.univ.filter fun f : Fin (m - d) → Fin (n - 2) ↦
            ∀ i : Fin (n - 2), (Finset.univ.filter fun a : Fin (m - d) ↦ f a = i).card =
              (k i).1).card := by
      refine Finset.card_bij (fun f _ a ↦ f (eS0.symm a))
        (fun f hf ↦ ?_) (fun f₁ _ f₂ _ heq ↦ ?_) (fun g hg ↦ ?_)
      · rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        rw [← hf.2 i]
        refine Finset.card_bij (fun a _ ↦ eS0.symm a) (fun a ha ↦ by simpa using ha)
          (fun _ _ _ _ h ↦ eS0.symm.injective h)
          (fun a ha ↦ ⟨eS0 a, by simpa using ha, by simp⟩)
      · funext a
        simpa using congrFun heq (eS0 a)
      · rw [Finset.mem_filter] at hg
        refine ⟨fun a ↦ g (eS0 a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
          by funext a; simp⟩
        rw [← hg.2 i]
        refine Finset.card_bij (fun a _ ↦ eS0 a) (fun a ha ↦ by simpa using ha)
          (fun _ _ _ _ h ↦ eS0.injective h)
          (fun a ha ↦ ⟨eS0.symm a, by simpa using ha, by simp⟩)
    rw [hbij2]
    exact card_fun_fiber_mul_prod_factorial (n - 2) (m - d) (fun i ↦ (k i).1) hk_sum
  have hdvd : (∏ i : Fin (n - 2), (k i).1.factorial) ∣ m.factorial := by
    have h1 : (∏ i : Fin (n - 2), (k i).1.factorial) ∣ (m - d).factorial :=
      ⟨_, hfiber_mult.symm.trans (mul_comm _ _)⟩
    exact h1.trans (Nat.factorial_dvd_factorial (by omega))
  refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
  rw [benjaminJuhnkeTerm_def, ← hm_def, Nat.div_mul_cancel hdvd]
  symm
  calc
    m.choose d * d.factorial *
        ((sphericalRaisedFinset m S0).filter fun x ↦
          ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1).card *
      ∏ i : Fin (n - 2), (k i).1.factorial
        = m.choose d * d.factorial *
            (((sphericalRaisedFinset m S0).filter fun x ↦
              ∀ i : Fin (n - 2), (S0.filter fun a ↦ (x a).1 = m - i.1).card = (k i).1).card *
            ∏ i : Fin (n - 2), (k i).1.factorial) := by ring
    _ = m.choose d * d.factorial * (m - d).factorial := by rw [hfiber_mult]
    _ = m.factorial := Nat.choose_mul_factorial_mul_factorial hdm

end Papers.arxiv_1806_04289
