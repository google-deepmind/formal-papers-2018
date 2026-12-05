module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.Defs
public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Group Orbits of Standard Monomials of `M_n^{(k)}`

This module formalizes Theorem 2.4 of Dochtermann and King (`arXiv:1806.04289v4`): for `1 ≤ n`
and `k < n`, the symmetric group `S_n` acts on the standard monomials `stan_n^k` of the
`k`-skeleton ideal `M_n^{(k)}` by permuting coordinates, and the number of orbits equals
`∑_{ℓ=1}^{k+1} (ℓ / (k + 1)) * C(2k - ℓ + 1, k) * C(2(n - k) + ℓ - 2, n - k + ℓ - 1)`.

## Main declarations

- `instMulActionPermStandardMonomialsSkeleton`, `instMulActionPermVectorParkingSkeleton`:
  coordinate-permutation action of `Equiv.Perm (Fin n)` on `stan_n^k` and `PF(u_{n, k})`.
- `orbitQuotientStandardMonomialsEquivMonotone`: bijection between `S_n`-orbits of `stan_n^k` and
  weakly increasing elements of `PF(u_{n, k})`.
- `card_monotoneParkingFunctions_zeroCount`: enumeration of weakly increasing classical parking
  functions of length `k + 1` with `ℓ` zeros via the Catalan triangle `Nat.catalanTriangle`.
- `card_monotoneFin`: stars-and-bars enumeration of weakly increasing sequences `Fin L → Fin M`.
- `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal`,
  `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal_cast_rat`,
  `natCard_orbitQuotient_vectorParking_skeletonWeightVector`,
  `natCard_orbitQuotient_vectorParking_skeletonWeightVector_cast_rat`: Theorem 2.4 in exact `ℕ`
  (Catalan triangle) and literal `ℚ` forms.
- `natCard_orbitQuotient_codimOneSkeletonIdeal`: reduction at `k = n - 2` (`n ≥ 2`) to
  `catalan n + catalan (n - 1)`.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 2.1, Theorem 2.4 (`S_n`-orbits of `stan_n^k`):
    `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal`,
    `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal_cast_rat`,
    `natCard_orbitQuotient_vectorParking_skeletonWeightVector`,
    `natCard_orbitQuotient_vectorParking_skeletonWeightVector_cast_rat`.
  - Section 3.4 (`k = n - 2` orbit count `C_n + C_{n-1}`):
    `natCard_orbitQuotient_codimOneSkeletonIdeal`.
-/

public section

namespace Papers.arxiv_1806_04289

namespace Nat
export PaperLib.Nat (catalanTriangle)
end Nat

open MvPolynomial

/-! ### 1. Monotone Sequences and Stars-and-Bars Enumeration -/

section MonotoneCounting

private lemma monotone_eq_of_card_filter_le_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ t : ℕ, (Finset.univ.filter fun i : Fin n ↦ f i ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ g i ≤ t).card) :
    f = g := by
  funext i
  by_contra hne
  have haux : ∀ {a b : Fin n → ℕ}, Monotone a → Monotone b →
      (∀ t : ℕ, (Finset.univ.filter fun j : Fin n ↦ a j ≤ t).card =
        (Finset.univ.filter fun j : Fin n ↦ b j ≤ t).card) →
      ∀ j : Fin n, a j ≤ b j := by
    intro a b ha hb hc j
    by_contra hlt
    push Not at hlt
    have hsub : Finset.univ.filter (fun u : Fin n ↦ a u ≤ b j) ⊂
        Finset.univ.filter (fun u : Fin n ↦ b u ≤ b j) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨j, ?_, ?_⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        by_contra hbu
        push Not at hbu
        have hju : j ≤ u := le_of_not_ge fun huj ↦ not_lt.mpr (hb huj) hbu
        have hau : a j ≤ a u := ha hju
        omega
      · simp
      · simp [not_le.mpr hlt]
    exact (Finset.card_lt_card hsub).ne (hc (b j))
  exact hne (le_antisymm (haux hf hg hcard i) (haux hg hf (fun t ↦ (hcard t).symm) i))

private lemma comp_tuple_sort_eq_self_of_monotone {n : ℕ} {c : Fin n → ℕ} (hc : Monotone c) :
    (fun i : Fin n ↦ c (Tuple.sort c i)) = c := by
  refine monotone_eq_of_card_filter_le_eq (Tuple.monotone_sort c) hc fun t ↦ ?_
  exact Finset.card_bij (fun i _ ↦ Tuple.sort c i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ (Tuple.sort c).injective h)
    (fun j hj ↦ ⟨(Tuple.sort c).symm j, by simpa using hj, by simp⟩)

private lemma comp_tuple_sort_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    (fun i : Fin n ↦ a (σ.symm (Tuple.sort (fun j ↦ a (σ.symm j)) i))) =
      (fun i : Fin n ↦ a (Tuple.sort a i)) := by
  let b : Fin n → ℕ := fun j ↦ a (σ.symm j)
  refine monotone_eq_of_card_filter_le_eq (Tuple.monotone_sort b) (Tuple.monotone_sort a)
    fun t ↦ ?_
  have h1 : (Finset.univ.filter fun i : Fin n ↦ b (Tuple.sort b i) ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ b i ≤ t).card :=
    Finset.card_bij (fun i _ ↦ Tuple.sort b i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ (Tuple.sort b).injective h)
      (fun j hj ↦ ⟨(Tuple.sort b).symm j, by simpa using hj, by simp⟩)
  have h2 : (Finset.univ.filter fun i : Fin n ↦ b i ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ a i ≤ t).card :=
    Finset.card_bij (fun i _ ↦ σ.symm i)
      (fun i hi ↦ by simpa [b] using hi)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun j hj ↦ ⟨σ j, by simpa [b] using hj, by simp⟩)
  have h3 : (Finset.univ.filter fun i : Fin n ↦ a (Tuple.sort a i) ≤ t).card =
      (Finset.univ.filter fun i : Fin n ↦ a i ≤ t).card :=
    Finset.card_bij (fun i _ ↦ Tuple.sort a i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ (Tuple.sort a).injective h)
      (fun j hj ↦ ⟨(Tuple.sort a).symm j, by simpa using hj, by simp⟩)
  exact h1.trans (h2.trans h3.symm)

private lemma monotone_cons_zero {L : ℕ} {α : Type*} [Preorder α] [Zero α]
    (h0 : ∀ x : α, (0 : α) ≤ x) {w : Fin L → α} (hw : Monotone w) :
    Monotone (Fin.cons (0 : α) w) := by
  intro i j
  refine Fin.cases (fun _ ↦ by simp [h0]) (fun i' ↦ ?_) i
  refine Fin.cases (fun hij ↦ by
    exfalso
    have h := Fin.le_iff_val_le_val.mp hij
    simp at h) (fun j' hij ↦ by
    simpa using hw (Fin.succ_le_succ_iff.mp hij)) j

/-- Stars-and-bars enumeration: for `M ≥ 1`, the number of weakly increasing functions
`Fin L → Fin M` equals `(M + L - 1).choose L`. -/
theorem card_monotoneFin {L M : ℕ} (hM : 1 ≤ M) :
    Nat.card {w : Fin L → Fin M // Monotone w} = (M + L - 1).choose L := by
  classical
  suffices h : ∀ s : ℕ, ∀ L M : ℕ, L + M = s → 1 ≤ M →
      Nat.card {w : Fin L → Fin M // Monotone w} = (M + L - 1).choose L from
    h (L + M) L M rfl hM
  intro s
  induction s with
  | zero => intro L M hs hM; omega
  | succ s ih =>
    intro L M hs hM
    cases L with
    | zero =>
      have hu : Unique {w : Fin 0 → Fin M // Monotone w} :=
        { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
          uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      rw [Nat.card_unique, Nat.choose_zero_right]
    | succ L' =>
      cases M with
      | zero => omega
      | succ M' =>
        cases M' with
        | zero =>
          have hu : Unique {w : Fin (L' + 1) → Fin 1 // Monotone w} :=
            { default := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
              uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ Subsingleton.elim (w i) 0) }
          rw [Nat.card_unique]
          simp
        | succ M'' =>
          let e : {w : Fin (L' + 1) → Fin (M'' + 2) // Monotone w} ≃
              {w : Fin L' → Fin (M'' + 2) // Monotone w} ⊕
                {w : Fin (L' + 1) → Fin (M'' + 1) // Monotone w} :=
            { toFun := fun ⟨w, hw⟩ ↦
                if h0 : (w 0).1 = 0 then
                  Sum.inl ⟨fun i ↦ w i.succ, fun _ _ h ↦ hw (Fin.succ_le_succ_iff.mpr h)⟩
                else
                  Sum.inr ⟨fun i ↦ ⟨(w i).1 - 1, by
                    have hwi := (w i).2; omega⟩, fun i j hij ↦ by
                    have h1 : (w i).1 ≤ (w j).1 := hw hij
                    exact Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h1 1)⟩
              invFun := fun x ↦
                match x with
                | Sum.inl ⟨w, hw⟩ => ⟨Fin.cons 0 w, monotone_cons_zero Fin.zero_le hw⟩
                | Sum.inr ⟨w, hw⟩ =>
                  ⟨fun i ↦ (w i).succ, fun _ _ h ↦ Fin.succ_le_succ_iff.mpr (hw h)⟩
              left_inv := fun ⟨w, hw⟩ ↦ by
                by_cases h0 : (w 0).1 = 0
                · simp only [dite_eq_left h0]
                  apply Subtype.ext; funext i
                  refine Fin.cases ?_ (fun i' ↦ by simp) i
                  exact Fin.ext h0.symm
                · simp only [dite_eq_right h0]
                  apply Subtype.ext; funext i
                  have hge : 1 ≤ (w i).1 := by
                    have hle : (w 0).1 ≤ (w i).1 := hw (Fin.zero_le i)
                    omega
                  exact Fin.ext (by simp; omega)
              right_inv := fun x ↦ by
                rcases x with ⟨a, ha⟩ | ⟨b, hb⟩
                · simp only [Fin.cons_zero, Fin.val_zero, ↓reduceDIte, Fin.cons_succ]
                · simp }
          rw [Nat.card_congr e, Nat.card_sum,
            ih L' (M'' + 2) (by omega) (by omega),
            ih (L' + 1) (M'' + 1) (by omega) (by omega)]
          have h1 : M'' + 2 + L' - 1 = M'' + L' + 1 := by omega
          have h2 : M'' + 1 + (L' + 1) - 1 = M'' + L' + 1 := by omega
          have h3 : M'' + 2 + (L' + 1) - 1 = M'' + L' + 2 := by omega
          rw [h1, h2, h3, ← Nat.choose_succ_succ]

end MonotoneCounting

/-! ### 2. Weakly Increasing Classical Parking Functions by Number of Zeros -/

section MonotoneParkingFunctions

private def BoundedMonoSeq (n k : ℕ) : Type :=
  {e : Fin k → ℕ // Monotone e ∧ ∀ j : Fin k, e j ≤ n - k + j.1}

private lemma finite_boundedMonoSeq (n k : ℕ) : Finite (BoundedMonoSeq n k) := by
  refine Finite.of_injective
    (f := fun x : BoundedMonoSeq n k ↦ fun j : Fin k ↦ (⟨x.1 j, by
      have h1 := x.2.2 j
      have h2 := j.2
      omega⟩ : Fin (n + k + 1))) ?_
  intro a b hab
  apply Subtype.ext; funext j
  exact congrArg Fin.val (congrFun hab j)

private lemma card_boundedMonoSeq :
    ∀ n k : ℕ, k ≤ n → Nat.card (BoundedMonoSeq n k) = Nat.catalanTriangle n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    have hu : Unique (BoundedMonoSeq 0 0) :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨e, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    rw [Nat.card_unique, PaperLib.Nat.catalanTriangle_zero_right]
  | succ n ih =>
    intro k
    induction k with
    | zero =>
      intro _
      have hu : Unique (BoundedMonoSeq (n + 1) 0) :=
        { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
          uniq := fun ⟨e, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      rw [Nat.card_unique, PaperLib.Nat.catalanTriangle_zero_right]
    | succ k' ihk =>
      intro hk
      by_cases hdiag : k' = n
      · subst k'
        let e : BoundedMonoSeq (n + 1) (n + 1) ≃ BoundedMonoSeq (n + 1) n :=
          { toFun := fun ⟨f, hf, hbd⟩ ↦
              ⟨fun j ↦ f j.succ, fun _ _ h ↦ hf (Fin.succ_le_succ_iff.mpr h), fun j ↦ by
                have := hbd j.succ; simp at this ⊢; omega⟩
            invFun := fun ⟨g, hg, hbd⟩ ↦
              ⟨Fin.cons 0 g, monotone_cons_zero Nat.zero_le hg,
                fun j ↦ Fin.cases (by simp) (fun j' ↦ by
                  have := hbd j'; simp at this ⊢; omega) j⟩
            left_inv := fun ⟨f, _, hbd⟩ ↦ by
              apply Subtype.ext; funext j
              refine Fin.cases ?_ (fun j' ↦ by simp) j
              have h0 := hbd 0
              simp at h0
              exact h0.symm
            right_inv := fun ⟨g, _, _⟩ ↦ Subtype.ext (funext fun j ↦ by simp) }
        rw [Nat.card_congr e, ihk (Nat.le_succ n), PaperLib.Nat.catalanTriangle_succ_self]
      · have hle : k' + 1 ≤ n := by omega
        let e : BoundedMonoSeq (n + 1) (k' + 1) ≃
            BoundedMonoSeq (n + 1) k' ⊕ BoundedMonoSeq n (k' + 1) :=
          { toFun := fun ⟨f, hf, hbd⟩ ↦
              if h0 : f 0 = 0 then
                Sum.inl ⟨fun j ↦ f j.succ, fun _ _ h ↦ hf (Fin.succ_le_succ_iff.mpr h),
                  fun j ↦ by have := hbd j.succ; simp at this ⊢; omega⟩
              else
                Sum.inr ⟨fun j ↦ f j - 1, fun _ _ h ↦ Nat.sub_le_sub_right (hf h) 1,
                  fun j ↦ by have := hbd j; change f j - 1 ≤ n - (k' + 1) + j.1; omega⟩
            invFun := fun x ↦
              match x with
              | Sum.inl ⟨g, hg, hbd⟩ =>
                ⟨Fin.cons 0 g, monotone_cons_zero Nat.zero_le hg,
                  fun j ↦ Fin.cases (by simp) (fun j' ↦ by
                    have := hbd j'; simp at this ⊢; omega) j⟩
              | Sum.inr ⟨g, hg, hbd⟩ =>
                ⟨fun j ↦ g j + 1, fun _ _ h ↦ Nat.add_le_add_right (hg h) 1,
                  fun j ↦ by have := hbd j; change g j + 1 ≤ n + 1 - (k' + 1) + j.1; omega⟩
            left_inv := fun ⟨f, hf, _⟩ ↦ by
              by_cases h0 : f 0 = 0
              · simp only [dite_eq_left h0]
                apply Subtype.ext; funext j
                refine Fin.cases ?_ (fun j' ↦ by simp) j
                exact h0.symm
              · simp only [dite_eq_right h0]
                apply Subtype.ext; funext j
                have hge : 1 ≤ f j := by
                  have hle0 : f 0 ≤ f j := hf (Fin.zero_le j)
                  omega
                change f j - 1 + 1 = f j
                omega
            right_inv := fun x ↦ by
              rcases x with ⟨g, hg, hbd⟩ | ⟨g, hg, hbd⟩
              · simp
              · simp }
        have _ : Finite (BoundedMonoSeq (n + 1) k') := finite_boundedMonoSeq (n + 1) k'
        have _ : Finite (BoundedMonoSeq n (k' + 1)) := finite_boundedMonoSeq n (k' + 1)
        rw [Nat.card_congr e, Nat.card_sum, ihk (by omega), ih (k' + 1) hle,
          PaperLib.Nat.catalanTriangle_succ_recurrence (by omega) hle, Nat.add_sub_cancel]

private lemma monotone_eq_zero_iff_lt_card {m : ℕ} {d : Fin m → ℕ} (hd : Monotone d) :
    ∀ i : Fin m, d i = 0 ↔ i.1 < (Finset.univ.filter fun j : Fin m ↦ d j = 0).card := by
  set S := Finset.univ.filter fun j : Fin m ↦ d j = 0
  have hS : S = Finset.univ.filter fun j : Fin m ↦ j.1 < S.card := by
    have hdown : ∀ a b : Fin m, b ∈ S → a ≤ b → a ∈ S := by
      intro a b hb hab
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hle : d a ≤ d b := hd hab
      omega
    have hsub : S ⊆ Finset.univ.filter fun j : Fin m ↦ j.1 < S.card := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : (Finset.univ.filter fun a : Fin m ↦ a ≤ j).card ≤ S.card :=
        Finset.card_le_card fun a ha ↦ hdown a j hj (Finset.mem_filter.mp ha).2
      have hcard_le : (Finset.univ.filter fun a : Fin m ↦ a ≤ j).card = j.1 + 1 := by
        refine (Finset.card_bij (fun (a : Fin m) _ ↦ a.1)
          (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)⟩, rfl⟩)).trans (Finset.card_range _)
      omega
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ j.1 < S.card).card = S.card := by
      have hSc : S.card ≤ m := by simpa using Finset.card_le_univ S
      refine (Finset.card_bij (fun (j : Fin m) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)).trans
        (Finset.card_range _)
    rw [hcard_lt]
  intro i
  have hmem : i ∈ S ↔ i ∈ Finset.univ.filter fun j : Fin m ↦ j.1 < S.card := by
    conv_lhs => rw [hS]
  simpa [S] using hmem

/-- The number of weakly increasing classical parking functions of length `k + 1` having exactly
`ℓ` zeros (`1 ≤ ℓ ≤ k + 1`) equals `Nat.catalanTriangle k (k + 1 - ℓ)`. -/
theorem card_monotoneParkingFunctions_zeroCount {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k + 1) :
    Nat.card {d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
      (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ} =
      Nat.catalanTriangle k (k + 1 - ℓ) := by
  let r := k + 1 - ℓ
  have hrk : r ≤ k := by omega
  let e : {d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
        (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ} ≃
      BoundedMonoSeq k r :=
    { toFun := fun ⟨d, hd, hbd, _⟩ ↦
        ⟨fun j ↦ d ⟨ℓ + j.1, by omega⟩ - 1,
          fun _ _ hij ↦ Nat.sub_le_sub_right (hd (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij ℓ))) 1,
          fun j ↦ by
            have h1 := hbd ⟨ℓ + j.1, by omega⟩
            change d ⟨ℓ + j.1, by omega⟩ - 1 ≤ k - r + j.1
            dsimp only [Fin.val_mk] at h1
            omega⟩
      invFun := fun ⟨f, hf, hbd⟩ ↦
        ⟨fun i ↦ if h : i.1 < ℓ then 0 else f ⟨i.1 - ℓ, by omega⟩ + 1,
          by
            intro a b hab
            by_cases ha : a.1 < ℓ <;> by_cases hb : b.1 < ℓ
            · simp [ha, hb]
            · simp [ha, hb]
            · omega
            · simp only [dite_eq_right ha, dite_eq_right hb]
              exact Nat.add_le_add_right (hf (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hab ℓ))) 1,
          fun i ↦ by
            by_cases hi : i.1 < ℓ
            · simp [hi]
            · simp only [dite_eq_right hi]
              have h1 := hbd ⟨i.1 - ℓ, by omega⟩
              dsimp only [Fin.val_mk] at h1
              omega,
          by
            have hfilt : (Finset.univ.filter fun i : Fin (k + 1) ↦
                (if h : i.1 < ℓ then 0 else f ⟨i.1 - ℓ, by omega⟩ + 1) = 0) =
                Finset.univ.filter fun i : Fin (k + 1) ↦ i.1 < ℓ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i.1 < ℓ <;> simp [hi]
            rw [hfilt]
            refine (Finset.card_bij (fun (i : Fin (k + 1)) _ ↦ i.1)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)).trans
              (Finset.card_range _)⟩
      left_inv := fun ⟨d, hd, _, hcnt⟩ ↦ by
        apply Subtype.ext; funext i
        by_cases hi : i.1 < ℓ
        · simp only [dite_eq_left hi]
          exact ((monotone_eq_zero_iff_lt_card hd i).mpr (hcnt.symm ▸ hi)).symm
        · simp only [dite_eq_right hi]
          have hne : d i ≠ 0 := by
            intro h0
            have hlt := (monotone_eq_zero_iff_lt_card hd i).mp h0
            omega
          have heq : (⟨ℓ + (i.1 - ℓ), by omega⟩ : Fin (k + 1)) = i :=
            Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))
          rw [heq]
          omega
      right_inv := fun ⟨f, _, _⟩ ↦ by
        apply Subtype.ext; funext j
        have hnot : ¬ (ℓ + j.1 < ℓ) := by omega
        simp [hnot] }
  rw [Nat.card_congr e, card_boundedMonoSeq k r hrk]

end MonotoneParkingFunctions

/-! ### 3. Symmetric Group Action and Orbit Decomposition (Theorem 2.4) -/

section SkeletonOrbits

/-- `PF(u_{n, k})` is closed under coordinate permutations. -/
theorem isVectorParkingFunction_skeleton_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {a : Fin n → ℕ} (ha : IsVectorParkingFunction (skeletonWeightVector n k) a) :
    IsVectorParkingFunction (skeletonWeightVector n k) (fun j ↦ a (σ.symm j)) := by
  rw [isVectorParkingFunction_def] at ha ⊢
  intro i
  have heq := congrFun (comp_tuple_sort_perm σ a) i
  rw [heq]
  exact ha i

/-- Coordinate-permutation action of `Equiv.Perm (Fin n)` on `PF(u_{n, k})`. -/
instance instMulActionPermVectorParkingSkeleton (n k : ℕ) :
    MulAction (Equiv.Perm (Fin n))
      {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} where
  smul σ x := ⟨fun j ↦ x.1 (σ.symm j), isVectorParkingFunction_skeleton_perm σ x.2⟩
  one_smul _ := Subtype.ext (funext fun _ ↦ rfl)
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- `stan_n^k` is closed under coordinate permutations. -/
theorem equivMapDomain_mem_standardMonomialExponents_skeleton {R : Type*} [CommSemiring R]
    [Nontrivial R] {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {α : Fin n →₀ ℕ} (hα : α ∈ standardMonomialExponents (skeletonParkingIdeal R n k)) :
    α.equivMapDomain σ ∈ standardMonomialExponents (skeletonParkingIdeal R n k) := by
  rw [mem_standardMonomialExponents_skeletonParkingIdeal_iff_card] at hα ⊢
  intro m hm1 hmk
  have hcard : (Finset.univ.filter fun i : Fin n ↦ n - m + 1 ≤ (α.equivMapDomain σ) i).card =
      (Finset.univ.filter fun i : Fin n ↦ n - m + 1 ≤ α i).card := by
    refine Finset.card_bij (fun i _ ↦ σ.symm i)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.symm.injective h) (fun j hj ↦ ⟨σ j, ?_, by simp⟩)
    · have hi' := (Finset.mem_filter.mp hi).2
      rw [Finsupp.equivMapDomain_apply] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
    · have hj' := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
      exact hj'
  rw [hcard]
  exact hα m hm1 hmk

/-- Coordinate-permutation action of `Equiv.Perm (Fin n)` on `stan_n^k`. -/
noncomputable instance instMulActionPermStandardMonomialsSkeleton (R : Type*) [CommSemiring R]
    [Nontrivial R] (n k : ℕ) :
    MulAction (Equiv.Perm (Fin n))
      (standardMonomialExponents (skeletonParkingIdeal R n k)) where
  smul σ x := ⟨x.1.equivMapDomain σ, equivMapDomain_mem_standardMonomialExponents_skeleton σ x.2⟩
  one_smul x := Subtype.ext (by
    ext i
    change (x.1.equivMapDomain (1 : Equiv.Perm (Fin n))) i = x.1 i
    rw [Finsupp.equivMapDomain_apply]
    rfl)
  mul_smul σ τ x := Subtype.ext (by
    ext i
    change (x.1.equivMapDomain (σ * τ)) i = ((x.1.equivMapDomain τ).equivMapDomain σ) i
    rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
    rfl)

/-- Bijection between `S_n`-orbits of `PF(u_{n, k})` and weakly increasing elements of
`PF(u_{n, k})`. -/
noncomputable def orbitQuotientVectorParkingEquivMonotone (n k : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} ≃
      {c : Fin n → ℕ // Monotone c ∧ IsVectorParkingFunction (skeletonWeightVector n k) c} where
  toFun := Quotient.lift
    (fun x ↦ ⟨fun i ↦ x.1 (Tuple.sort x.1 i), Tuple.monotone_sort x.1, by
      have hperm : (fun i ↦ x.1 (Tuple.sort x.1 i)) =
          (fun i ↦ x.1 ((Tuple.sort x.1).symm.symm i)) := by
        funext i; simp
      rw [hperm]
      exact isVectorParkingFunction_skeleton_perm (Tuple.sort x.1).symm x.2⟩)
    (fun x y hxy ↦ by
      rcases hxy with ⟨σ, rfl⟩
      apply Subtype.ext
      exact comp_tuple_sort_perm σ y.1)
  invFun c := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) ⟨c.1, c.2.2⟩
  left_inv q := by
    refine Quotient.inductionOn q fun x ↦ Quotient.sound ?_
    refine ⟨(Tuple.sort x.1).symm, Subtype.ext ?_⟩
    funext i
    change x.1 ((Tuple.sort x.1).symm.symm i) = x.1 (Tuple.sort x.1 i)
    simp
  right_inv c := Subtype.ext (comp_tuple_sort_eq_self_of_monotone c.2.1)

/-- Bijection between `S_n`-orbits of `stan_n^k` and weakly increasing elements of `PF(u_{n, k})`.
-/
noncomputable def orbitQuotientStandardMonomialsEquivMonotone (R : Type*) [CommSemiring R]
    [Nontrivial R] {n k : ℕ} (hk : k < n) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (standardMonomialExponents (skeletonParkingIdeal R n k)) ≃
      {c : Fin n → ℕ // Monotone c ∧ IsVectorParkingFunction (skeletonWeightVector n k) c} := by
  let e0 : standardMonomialExponents (skeletonParkingIdeal R n k) ≃
      {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨⇑α, by
        rw [isVectorParkingFunction_def]
        have hsort := mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort.mp hα
        intro i
        rw [sum_skeletonWeightVector_le hk]
        by_cases hi : i.1 < n - k
        · rw [ite_eq_left hi]
          have hlast := hsort.2 ⟨n - k - 1, by omega⟩ (by simp; omega)
          have hle : α (Tuple.sort ⇑α i) ≤ α (Tuple.sort ⇑α ⟨n - k - 1, by omega⟩) :=
            Tuple.monotone_sort ⇑α (Fin.mk_le_mk.mpr (by omega))
          dsimp only [Fin.val_mk] at hlast
          omega
        · rw [ite_eq_right hi]
          have hle := hsort.2 i (by omega)
          omega⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm a, by
        rw [mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort]
        rw [isVectorParkingFunction_def] at ha
        have hcoe : (⇑(Finsupp.equivFunOnFinite.symm a) : Fin n → ℕ) = a := rfl
        simp_rw [hcoe]
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · let j := (Tuple.sort a).symm i
          have h := ha j
          rw [sum_skeletonWeightVector_le hk] at h
          have hij : a (Tuple.sort a j) = a i := by simp [j]
          rw [hij] at h
          by_cases hj : j.1 < n - k
          · rw [ite_eq_left hj] at h; omega
          · rw [ite_eq_right hj] at h; have := j.2; omega
        · have h := ha i
          rw [sum_skeletonWeightVector_le hk] at h
          by_cases hlt : i.1 < n - k
          · rw [ite_eq_left hlt] at h; omega
          · rw [ite_eq_right hlt] at h; omega⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  let eqv : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
      (standardMonomialExponents (skeletonParkingIdeal R n k)) ≃
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
      {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} :=
    { toFun := Quotient.lift
        (fun x ↦ Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) (e0 x)) fun x y hxy ↦ by
          rcases hxy with ⟨σ, rfl⟩
          refine Quotient.sound ⟨σ, Subtype.ext ?_⟩
          funext i
          change y.1 (σ.symm i) = (y.1.equivMapDomain σ) i
          exact (Finsupp.equivMapDomain_apply σ y.1 i).symm
      invFun := Quotient.lift
        (fun y ↦ Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) (e0.symm y))
        fun x y hxy ↦ by
          rcases hxy with ⟨σ, rfl⟩
          refine Quotient.sound ⟨σ, Subtype.ext ?_⟩
          ext i
          change ((e0.symm y).1.equivMapDomain σ) i = y.1 (σ.symm i)
          rw [Finsupp.equivMapDomain_apply]
          rfl
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) (e0.symm (e0 x)) =
          Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) x
        rw [e0.symm_apply_apply]
      right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ by
        change Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) (e0 (e0.symm y)) =
          Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) y
        rw [e0.apply_symm_apply] }
  exact eqv.trans (orbitQuotientVectorParkingEquivMonotone n k)

private lemma monotone_isVectorParkingFunction_skeleton_iff {n k : ℕ} (hk : k < n)
    {c : Fin n → ℕ} (hc : Monotone c) :
    IsVectorParkingFunction (skeletonWeightVector n k) c ↔
      (∀ i : Fin n, i.1 < n - k → c i < n - k) ∧ (∀ i : Fin n, n - k ≤ i.1 → c i ≤ i.1) := by
  rw [isVectorParkingFunction_def]
  have hsort : ∀ i : Fin n, c (Tuple.sort c i) = c i := fun i ↦
    congrFun (comp_tuple_sort_eq_self_of_monotone hc) i
  simp_rw [hsort, sum_skeletonWeightVector_le hk]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := h i; rw [ite_eq_left hi] at h1; exact h1
    · have h1 := h i; rw [ite_eq_right (not_lt.mpr hi)] at h1; omega
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.1 < n - k
    · rw [ite_eq_left hi]; exact h1 i hi
    · rw [ite_eq_right hi]; have := h2 i (not_lt.mp hi); omega

private lemma finite_monotonePF (k ℓ : ℕ) :
    Finite {d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
      (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ} := by
  refine Finite.of_injective
    (f := fun x ↦ fun i : Fin (k + 1) ↦ (⟨x.1 i, by have := x.2.2.1 i; omega⟩ : Fin (k + 1))) ?_
  intro a b hab
  apply Subtype.ext; funext i
  exact congrArg Fin.val (congrFun hab i)

private def tailShift {n k : ℕ} (hk : k < n) (c : Fin n → ℕ) : Fin (k + 1) → ℕ :=
  fun i ↦ c ⟨n - k - 1 + i.1, by omega⟩ - (n - k - 1)

private def zeroIdx {n k : ℕ} (hk : k < n) (c : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk c i = 0).card - 1

/-- Decomposition bijection (Proof of Theorem 2.4): weakly increasing elements of `PF(u_{n, k})`
biject with pairs `(d, w)` indexed by `ℓ ∈ {1, …, k + 1}`, where `d` is a weakly increasing
classical parking function of length `k + 1` with `ℓ` zeros and `w` is a weakly increasing
sequence of length `n - k + ℓ - 1` on `Fin (n - k)`. -/
private noncomputable def monotoneSkeletonVectorParkingDecomp {n k : ℕ} (hk : k < n) :
    {c : Fin n → ℕ // Monotone c ∧ IsVectorParkingFunction (skeletonWeightVector n k) c} ≃
      Σ ℓ : Fin (k + 1),
        {d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
          (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ.1 + 1} ×
        {w : Fin (n - k + ℓ.1) → Fin (n - k) // Monotone w} where
  toFun x :=
    have hbd := (monotone_isVectorParkingFunction_skeleton_iff hk x.2.1).mp x.2.2
    have hd_mono : Monotone (tailShift hk x.1) := fun a b hab ↦
      Nat.sub_le_sub_right (x.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left hab (n - k - 1)))) _
    have hd_bd : ∀ i : Fin (k + 1), tailShift hk x.1 i ≤ i.1 := fun i ↦ by
      dsimp only [tailShift]
      by_cases hi : i.1 = 0
      · have h0 := hbd.1 ⟨n - k - 1 + i.1, by omega⟩ (by simp [hi]; omega)
        omega
      · have h1 := hbd.2 ⟨n - k - 1 + i.1, by omega⟩ (by simp; omega)
        dsimp only [Fin.val_mk] at h1
        omega
    have hz_pos : 1 ≤ (Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0).card := by
      have h0 : (0 : Fin (k + 1)) ∈
          Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h00 := hd_bd 0
        simp only [Fin.val_zero] at h00
        omega
      exact Finset.card_pos.mpr ⟨0, h0⟩
    have hz_le : (Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0).card ≤
        k + 1 := by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0)
    let ℓ : Fin (k + 1) := ⟨zeroIdx hk x.1, by dsimp only [zeroIdx]; omega⟩
    let w : Fin (n - k + ℓ.1) → Fin (n - k) := fun j ↦
      ⟨x.1 ⟨j.1, by omega⟩, by
        by_cases hj : j.1 < n - k
        · exact hbd.1 ⟨j.1, by omega⟩ hj
        · let i : Fin (k + 1) := ⟨j.1 - (n - k - 1), by omega⟩
          have hi_lt : i.1 <
              (Finset.univ.filter fun u : Fin (k + 1) ↦ tailShift hk x.1 u = 0).card := by
            have hj2 := j.2; dsimp only [i, ℓ, zeroIdx] at hj2 ⊢; omega
          have hdi : tailShift hk x.1 i = 0 := (monotone_eq_zero_iff_lt_card hd_mono i).mpr hi_lt
          have heq : (⟨n - k - 1 + i.1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ :=
            Fin.ext (by dsimp only [i]; omega)
          dsimp only [tailShift] at hdi
          rw [heq] at hdi
          omega⟩
    have hw_mono : Monotone w := fun a b hab ↦ Fin.mk_le_mk.mpr (x.2.1 (Fin.mk_le_mk.mpr hab))
    ⟨ℓ, ⟨tailShift hk x.1, hd_mono, hd_bd, by dsimp only [ℓ, zeroIdx]; omega⟩, ⟨w, hw_mono⟩⟩
  invFun p :=
    let c : Fin n → ℕ := fun j ↦
      if h : j.1 < n - k + p.1.1 then (p.2.2.1 ⟨j.1, h⟩).1
      else p.2.1.1 ⟨j.1 - (n - k - 1), by omega⟩ + (n - k - 1)
    have hc_mono : Monotone c := by
      intro a b hab
      by_cases ha : a.1 < n - k + p.1.1 <;> by_cases hb : b.1 < n - k + p.1.1
      · simp only [c, dite_eq_left ha, dite_eq_left hb]
        exact p.2.2.2 (Fin.mk_le_mk.mpr hab)
      · simp only [c, dite_eq_left ha, dite_eq_right hb]
        have hwa : (p.2.2.1 ⟨a.1, ha⟩).1 < n - k := (p.2.2.1 ⟨a.1, ha⟩).2
        have hdb_pos : 1 ≤ p.2.1.1 ⟨b.1 - (n - k - 1), by omega⟩ := by
          by_contra h0
          have hdz : p.2.1.1 ⟨b.1 - (n - k - 1), by omega⟩ = 0 := by omega
          have hlt := (monotone_eq_zero_iff_lt_card p.2.1.2.1
            ⟨b.1 - (n - k - 1), by omega⟩).mp hdz
          rw [p.2.1.2.2.2] at hlt
          dsimp only [Fin.val_mk] at hlt
          omega
        omega
      · omega
      · simp only [c, dite_eq_right ha, dite_eq_right hb]
        exact Nat.add_le_add_right
          (p.2.1.2.1 (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hab (n - k - 1)))) _
    have hc_pf : IsVectorParkingFunction (skeletonWeightVector n k) c := by
      rw [monotone_isVectorParkingFunction_skeleton_iff hk hc_mono]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hj' : j.1 < n - k + p.1.1 := by omega
        simp only [c, dite_eq_left hj']
        exact (p.2.2.1 ⟨j.1, hj'⟩).2
      · by_cases hj' : j.1 < n - k + p.1.1
        · simp only [c, dite_eq_left hj']
          have := (p.2.2.1 ⟨j.1, hj'⟩).2; omega
        · simp only [c, dite_eq_right hj']
          have h1 := p.2.1.2.2.1 ⟨j.1 - (n - k - 1), by omega⟩
          dsimp only [Fin.val_mk] at h1
          omega
    ⟨c, hc_mono, hc_pf⟩
  left_inv x := by
    apply Subtype.ext; funext j
    dsimp only
    have hd_mono : Monotone (tailShift hk x.1) := fun a b hab ↦
      Nat.sub_le_sub_right (x.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left hab (n - k - 1)))) _
    have hbd := (monotone_isVectorParkingFunction_skeleton_iff hk x.2.1).mp x.2.2
    have hz_pos : 1 ≤ (Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0).card := by
      have h0 : (0 : Fin (k + 1)) ∈
          Finset.univ.filter fun i : Fin (k + 1) ↦ tailShift hk x.1 i = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt := hbd.1 ⟨n - k - 1, by omega⟩ (by simp; omega)
        have heq : (⟨n - k - 1 + (0 : Fin (k + 1)).1, by omega⟩ : Fin n) =
            ⟨n - k - 1, by omega⟩ := Fin.ext (by simp)
        dsimp only [tailShift]
        rw [heq]; omega
      exact Finset.card_pos.mpr ⟨0, h0⟩
    by_cases hj : j.1 < n - k + zeroIdx hk x.1
    · simp only [dite_eq_left hj]
    · simp only [dite_eq_right hj]
      let i : Fin (k + 1) := ⟨j.1 - (n - k - 1), by omega⟩
      have hi_ge : ¬ i.1 <
          (Finset.univ.filter fun u : Fin (k + 1) ↦ tailShift hk x.1 u = 0).card := by
        dsimp only [i, zeroIdx] at hj ⊢; omega
      have hdi_ne : tailShift hk x.1 i ≠ 0 :=
        fun h0 ↦ hi_ge ((monotone_eq_zero_iff_lt_card hd_mono i).mp h0)
      have heq : (⟨n - k - 1 + i.1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only [i]; omega)
      change tailShift hk x.1 i + (n - k - 1) = x.1 j
      dsimp only [tailShift] at hdi_ne ⊢
      rw [heq] at hdi_ne ⊢
      omega
  right_inv p := by
    rcases p with ⟨ℓ, ⟨d, hd, hdbd, hdcnt⟩, ⟨w, hw⟩⟩
    let c : Fin n → ℕ := fun j ↦
      if h : j.1 < n - k + ℓ.1 then (w ⟨j.1, h⟩).1
      else d ⟨j.1 - (n - k - 1), by omega⟩ + (n - k - 1)
    have hd_eq : tailShift hk c = d := by
      funext i
      dsimp only [tailShift]
      by_cases hi : i.1 < ℓ.1 + 1
      · have hlt : n - k - 1 + i.1 < n - k + ℓ.1 := by omega
        simp only [c, dite_eq_left hlt]
        have hwlt := (w ⟨n - k - 1 + i.1, hlt⟩).2
        have hdi : d i = 0 := (monotone_eq_zero_iff_lt_card hd i).mpr (hdcnt.symm ▸ hi)
        omega
      · have hnot : ¬ (n - k - 1 + i.1 < n - k + ℓ.1) := by omega
        simp only [c, dite_eq_right hnot]
        have heq : (⟨n - k - 1 + i.1 - (n - k - 1), by omega⟩ : Fin (k + 1)) = i :=
          Fin.ext (Nat.add_sub_cancel_left (n - k - 1) i.1)
        rw [heq]
        omega
    have hz_eq : zeroIdx hk c = ℓ.1 := by
      dsimp only [zeroIdx]
      rw [hd_eq, hdcnt]
      omega
    have hℓ_eq : (⟨zeroIdx hk c, by rw [hz_eq]; exact ℓ.2⟩ : Fin (k + 1)) = ℓ := Fin.ext hz_eq
    have hsigma : ∀ (m : Fin (k + 1)) (_ : m = ℓ)
        (d' : {u : Fin (k + 1) → ℕ // Monotone u ∧ (∀ i : Fin (k + 1), u i ≤ i.1) ∧
          (Finset.univ.filter fun i : Fin (k + 1) ↦ u i = 0).card = m.1 + 1})
        (w' : {u : Fin (n - k + m.1) → Fin (n - k) // Monotone u}),
        d'.1 = d → (∀ j : Fin (n - k + m.1), (w'.1 j).1 = c ⟨j.1, by omega⟩) →
        (⟨m, d', w'⟩ : Σ t : Fin (k + 1),
          {u : Fin (k + 1) → ℕ // Monotone u ∧ (∀ i : Fin (k + 1), u i ≤ i.1) ∧
            (Finset.univ.filter fun i : Fin (k + 1) ↦ u i = 0).card = t.1 + 1} ×
          {u : Fin (n - k + t.1) → Fin (n - k) // Monotone u}) =
          ⟨ℓ, ⟨d, hd, hdbd, hdcnt⟩, ⟨w, hw⟩⟩ := by
      rintro m rfl d' w' hd' hw'
      congr 1
      refine Prod.ext (Subtype.ext hd') (Subtype.ext (funext fun j ↦ Fin.ext ?_))
      rw [hw' j]
      simp only [c, dite_eq_left j.2]
    exact hsigma ⟨zeroIdx hk c, by rw [hz_eq]; exact ℓ.2⟩ hℓ_eq _ _ hd_eq (fun _ ↦ rfl)

/-- **Theorem 2.4 (`ℕ` Catalan-triangle form)**: for `1 ≤ n` and `k < n`, the number of
`S_n`-orbits of `PF(u_{n, k})` equals
`∑_{ℓ=1}^{k+1} Nat.catalanTriangle k (k + 1 - ℓ) * (2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1)`.
-/
theorem natCard_orbitQuotient_vectorParking_skeletonWeightVector {n k : ℕ} (hk : k < n) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a}) =
      ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        Nat.catalanTriangle k (k + 1 - ℓ) * (2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1) := by
  have _ : ∀ ℓ : Fin (k + 1),
      Finite ({d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
          (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ.1 + 1} ×
        {w : Fin (n - k + ℓ.1) → Fin (n - k) // Monotone w}) := fun ℓ ↦ by
    have _ := finite_monotonePF k (ℓ.1 + 1)
    infer_instance
  rw [Nat.card_congr (orbitQuotientVectorParkingEquivMonotone n k),
    Nat.card_congr (monotoneSkeletonVectorParkingDecomp hk), Nat.card_sigma]
  have hterm : ∀ ℓ : Fin (k + 1),
      Nat.card ({d : Fin (k + 1) → ℕ // Monotone d ∧ (∀ i : Fin (k + 1), d i ≤ i.1) ∧
          (Finset.univ.filter fun i : Fin (k + 1) ↦ d i = 0).card = ℓ.1 + 1} ×
        {w : Fin (n - k + ℓ.1) → Fin (n - k) // Monotone w}) =
      Nat.catalanTriangle k (k + 1 - (ℓ.1 + 1)) *
        (2 * (n - k) + (ℓ.1 + 1) - 2).choose (n - k + (ℓ.1 + 1) - 1) := by
    intro ℓ
    have _ := finite_monotonePF k (ℓ.1 + 1)
    rw [Nat.card_prod, card_monotoneParkingFunctions_zeroCount (by omega) (by omega),
      card_monotoneFin (by omega)]
    congr 1
    have h1 : n - k + (n - k + ℓ.1) - 1 = 2 * (n - k) + (ℓ.1 + 1) - 2 := by omega
    have h2 : n - k + ℓ.1 = n - k + (ℓ.1 + 1) - 1 := by omega
    rw [h1, ← h2]
  simp_rw [hterm]
  refine Finset.sum_bij (fun (ℓ : Fin (k + 1)) _ ↦ ℓ.1 + 1)
    (fun ℓ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun ℓ hℓ ↦ ⟨⟨ℓ - 1, by
      have := (Finset.mem_Icc.mp hℓ).1; have := (Finset.mem_Icc.mp hℓ).2; omega⟩,
      Finset.mem_univ _, by
      have h1 := (Finset.mem_Icc.mp hℓ).1
      change (ℓ - 1) + 1 = ℓ
      omega⟩)
    (fun _ _ ↦ rfl)

/-- **Theorem 2.4 (`ℚ` literal form for `PF(u_{n, k})`)**: for `1 ≤ n` and `k < n`, the number of
`S_n`-orbits of `PF(u_{n, k})` equals
`∑_{ℓ=1}^{k+1} (ℓ / (k + 1)) * C(2k - ℓ + 1, k) * C(2(n - k) + ℓ - 2, n - k + ℓ - 1)`. -/
theorem natCard_orbitQuotient_vectorParking_skeletonWeightVector_cast_rat {n k : ℕ} (hk : k < n) :
    (Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a}) : ℚ) =
      ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        ((ℓ : ℚ) / (k + 1 : ℚ)) * ((2 * k + 1 - ℓ).choose k : ℚ) *
          ((2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1) : ℚ) := by
  rw [natCard_orbitQuotient_vectorParking_skeletonWeightVector hk]
  push_cast
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have h1 := (Finset.mem_Icc.mp hℓ).1
  have h2 := (Finset.mem_Icc.mp hℓ).2
  rw [PaperLib.Nat.cast_catalanTriangle_eq_rat (by omega : k + 1 - ℓ ≤ k)]
  have hnum : (k : ℚ) - ((k + 1 - ℓ : ℕ) : ℚ) + 1 = (ℓ : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have harg : k + (k + 1 - ℓ) = 2 * k + 1 - ℓ := by omega
  rw [hnum, harg]

/-- **Theorem 2.4 (`ℕ` Catalan-triangle form for `stan_n^k`)**: for any nontrivial commutative
semiring `R` and `k < n`, the number of `S_n`-orbits of standard monomials of `M_n^{(k)}` equals
`∑_{ℓ=1}^{k+1} Nat.catalanTriangle k (k + 1 - ℓ) * (2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1)`.
-/
theorem natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {n k : ℕ} (hk : k < n) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (standardMonomialExponents (skeletonParkingIdeal R n k))) =
      ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        Nat.catalanTriangle k (k + 1 - ℓ) * (2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1) := by
  rw [Nat.card_congr (orbitQuotientStandardMonomialsEquivMonotone R hk),
    ← Nat.card_congr (orbitQuotientVectorParkingEquivMonotone n k),
    natCard_orbitQuotient_vectorParking_skeletonWeightVector hk]

/-- **Theorem 2.4 (`ℚ` literal form for `stan_n^k`)**: for any nontrivial commutative semiring `R`
and `k < n`, the number of `S_n`-orbits of standard monomials of `M_n^{(k)}` equals
`∑_{ℓ=1}^{k+1} (ℓ / (k + 1)) * C(2k - ℓ + 1, k) * C(2(n - k) + ℓ - 2, n - k + ℓ - 1)`. -/
theorem natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal_cast_rat {R : Type*}
    [CommSemiring R] [Nontrivial R] {n k : ℕ} (hk : k < n) :
    (Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (standardMonomialExponents (skeletonParkingIdeal R n k))) : ℚ) =
      ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        ((ℓ : ℚ) / (k + 1 : ℚ)) * ((2 * k + 1 - ℓ).choose k : ℚ) *
          ((2 * (n - k) + ℓ - 2).choose (n - k + ℓ - 1) : ℚ) := by
  rw [Nat.card_congr (orbitQuotientStandardMonomialsEquivMonotone R hk),
    ← Nat.card_congr (orbitQuotientVectorParkingEquivMonotone n k),
    natCard_orbitQuotient_vectorParking_skeletonWeightVector_cast_rat hk]

/-- Specialization of Theorem 2.4 at `k = n - 2` (`n ≥ 2`): the number of `S_n`-orbits of
standard monomials of `M_n^{(n-2)}` equals `catalan n + catalan (n - 1)`. -/
theorem natCard_orbitQuotient_codimOneSkeletonIdeal {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
        (standardMonomialExponents (skeletonParkingIdeal R n (n - 2)))) =
      catalan n + catalan (n - 1) := by
  have hk : n - 2 < n := by omega
  rw [Nat.card_congr (orbitQuotientStandardMonomialsEquivMonotone R hk)]
  let split : {c : Fin n → ℕ // Monotone c ∧
        IsVectorParkingFunction (skeletonWeightVector n (n - 2)) c} ≃
      BoundedMonoSeq n n ⊕ BoundedMonoSeq (n - 1) (n - 1) :=
    { toFun := fun ⟨c, hc, hpf⟩ ↦
        have hbd := (monotone_isVectorParkingFunction_skeleton_iff hk hc).mp hpf
        if h0 : c ⟨0, by omega⟩ = 0 then
          Sum.inl ⟨c, hc, fun j ↦ by
            by_cases hj : j.1 < n - (n - 2)
            · by_cases hj0 : j.1 = 0
              · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [heq, h0]; omega
              · have hlt := hbd.1 j hj; omega
            · have := hbd.2 j (not_lt.mp hj); omega⟩
        else
          Sum.inr ⟨fun j ↦ c ⟨j.1 + 1, by omega⟩ - 1,
            fun _ _ hij ↦ Nat.sub_le_sub_right (hc (Fin.mk_le_mk.mpr (by omega))) 1,
            fun j ↦ by
              by_cases hj : j.1 + 1 < n - (n - 2)
              · have hlt := hbd.1 ⟨j.1 + 1, by omega⟩ hj
                change c ⟨j.1 + 1, by omega⟩ - 1 ≤ n - 1 - (n - 1) + j.1
                omega
              · have hle := hbd.2 ⟨j.1 + 1, by omega⟩ (not_lt.mp hj)
                dsimp only [Fin.val_mk] at hle
                change c ⟨j.1 + 1, by omega⟩ - 1 ≤ n - 1 - (n - 1) + j.1
                omega⟩
      invFun := fun x ↦
        match x with
        | Sum.inl ⟨c, hc, hbd⟩ =>
          ⟨c, hc, (monotone_isVectorParkingFunction_skeleton_iff hk hc).mpr
            ⟨fun i hi ↦ by have := hbd i; omega, fun i _ ↦ by have := hbd i; omega⟩⟩
        | Sum.inr ⟨d, hd, hbd⟩ =>
          have hc_mono : Monotone (fun i : Fin n ↦
              if h : i.1 = 0 then 1 else d ⟨i.1 - 1, by omega⟩ + 1) := by
            intro a b hab
            by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
            · simp [ha, hb]
            · simp [ha, hb]
            · omega
            · simp only [dite_eq_right ha, dite_eq_right hb]
              exact Nat.add_le_add_right (hd (Fin.mk_le_mk.mpr (by omega))) 1
          ⟨fun i ↦ if h : i.1 = 0 then 1 else d ⟨i.1 - 1, by omega⟩ + 1, hc_mono,
            (monotone_isVectorParkingFunction_skeleton_iff hk hc_mono).mpr
              ⟨fun i hi ↦ by
                by_cases hi0 : i.1 = 0
                · simp only [dite_eq_left hi0]; omega
                · simp only [dite_eq_right hi0]
                  have h1 := hbd ⟨i.1 - 1, by omega⟩
                  dsimp only [Fin.val_mk] at h1; omega,
               fun i hi ↦ by
                have hi0 : i.1 ≠ 0 := by omega
                simp only [dite_eq_right hi0]
                have h1 := hbd ⟨i.1 - 1, by omega⟩
                dsimp only [Fin.val_mk] at h1; omega⟩⟩
      left_inv := fun ⟨c, hc, hpf⟩ ↦ by
        have hbd := (monotone_isVectorParkingFunction_skeleton_iff hk hc).mp hpf
        by_cases h0 : c ⟨0, by omega⟩ = 0
        · simp only [dite_eq_left h0]
        · simp only [dite_eq_right h0]
          apply Subtype.ext; funext i
          by_cases hi0 : i.1 = 0
          · simp only [dite_eq_left hi0]
            have hlt := hbd.1 ⟨0, by omega⟩ (by simp; omega)
            have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [heq]; omega
          · simp only [dite_eq_right hi0]
            have hge : 1 ≤ c i := by
              have hle : c ⟨0, by omega⟩ ≤ c i := hc (Fin.mk_le_mk.mpr (Nat.zero_le _))
              omega
            have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))
            rw [heq]; omega
      right_inv := fun x ↦ by
        rcases x with ⟨c, hc, hbd⟩ | ⟨d, hd, hbd⟩
        · have h0 : c ⟨0, by omega⟩ = 0 := by
            have h1 := hbd ⟨0, by omega⟩
            dsimp only [Fin.val_mk] at h1
            omega
          simp [h0]
        · simp }
  have _ := finite_boundedMonoSeq n n
  have _ := finite_boundedMonoSeq (n - 1) (n - 1)
  rw [Nat.card_congr split, Nat.card_sum, card_boundedMonoSeq n n le_rfl,
    card_boundedMonoSeq (n - 1) (n - 1) le_rfl,
    PaperLib.Nat.catalanTriangle_self, PaperLib.Nat.catalanTriangle_self]

end SkeletonOrbits

end Papers.arxiv_1806_04289
