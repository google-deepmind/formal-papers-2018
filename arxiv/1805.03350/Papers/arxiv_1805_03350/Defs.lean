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

public import CslibFrontier.DataStructure.ListUpdate.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Sorting Evolving Data

This module formalizes the evolving-data sorting model, Kendall tau distance (inversion count),
and the repeated insertion-sort algorithm (`Algorithm 1`, `alg:rep-ins-sort` in
`main.tex`, `arXiv:1805.03350`).

## Main definitions

* `Papers.arxiv_1805_03350.inversions`: number of inversions in `σ : Equiv.Perm (Fin n)`.
* `Papers.arxiv_1805_03350.kendallTau`: Kendall tau distance between maintained list `l` and
  underlying order `l'`.
* `Papers.arxiv_1805_03350.adjSwap`: adjacent transposition swapping positions `r` and `r + 1`.
* `Papers.arxiv_1805_03350.InsState`: state of repeated insertion sort (`l`, `l'`, loop indices
  `i`, `j`) with single-step comparison (`compStep`), random adjacent swap (`randomSwap`), combined
  step (`step`), and trajectory (`run`, `runFin`, `insDist`).
* `Papers.arxiv_1805_03350.swapSpacePMF` / `swapProb`: uniform probability space over sequences
  of `T` random adjacent swaps in `l'`.

## Main results

* `kendallTau_eq_listUpdate_inversions`: agreement with `Cslib.DataStructure.ListUpdate.inversions`.
* `inversions_inv`, `inversions_mul_swap_adj_of_lt`, `inversions_mul_swap_adj_of_gt`: exact
  inversion change under adjacent position swaps.
* `inversions_swap_adj_mul_of_lt`, `inversions_swap_adj_mul_of_gt`: exact inversion change under
  adjacent value swaps in `l'`.
* `swapProb_mono`, `swapProb_or_le`, `swapProb_exists_finset_le`: probability calculus on the
  uniform swap space.
-/

public section

namespace Papers.arxiv_1805_03350

open Finset

/-! ### Permutations, Inversions, and Kendall Tau Distance -/

/-- The set of inverted index pairs `(a, b)` with `a < b` and `σ b < σ a`. -/
def inversionSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

/-- The number of inversions of a permutation `σ : Equiv.Perm (Fin n)`. -/
def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (inversionSet σ).card

/-- Relative permutation `σ = l'⁻¹ * l` sending index `x` in `l` to its position in `l'`. -/
def relativePerm {n : ℕ} (l l' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  l'.symm * l

/-- Kendall tau distance between list `l` and underlying total order `l'`. -/
def kendallTau {n : ℕ} (l l' : Equiv.Perm (Fin n)) : ℕ :=
  inversions (relativePerm l l')

/-- Adjacent transposition swapping `r` and `r + 1` in `Fin n`. -/
def adjSwap {n : ℕ} (r : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩

theorem mem_inversionSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ inversionSet σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  simp [inversionSet]

theorem inversions_eq_card_inversionSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversions σ = (inversionSet σ).card := by
  rfl

@[simp]
theorem relativePerm_apply {n : ℕ} (l l' : Equiv.Perm (Fin n)) (x : Fin n) :
    relativePerm l l' x = l'.symm (l x) := by
  rfl

theorem kendallTau_eq_inversions {n : ℕ} (l l' : Equiv.Perm (Fin n)) :
    kendallTau l l' = inversions (l'.symm * l) := by
  rfl

@[simp]
theorem inversions_one (n : ℕ) : inversions (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [inversions, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_inversionSet] at hp
  exact lt_asymm hp.1 hp.2

@[simp]
theorem kendallTau_self {n : ℕ} (l : Equiv.Perm (Fin n)) : kendallTau l l = 0 := by
  rw [kendallTau_eq_inversions]
  have h : l.symm * l = 1 := by ext x; simp
  rw [h, inversions_one]

/-- Agreement of `kendallTau` with `Cslib.DataStructure.ListUpdate.inversions`. -/
theorem kendallTau_eq_listUpdate_inversions {n : ℕ} (l l' : Equiv.Perm (Fin n)) :
    kendallTau l l' =
      Cslib.DataStructure.ListUpdate.inversions (List.ofFn l) (List.ofFn l') := by
  have hidx_val : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n),
      (List.ofFn π).idxOf (π x) = x.val := fun π x ↦ by
    have hnd : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
    have hlen : x.val < (List.ofFn π).length := by simp
    have hget : (List.ofFn π)[x.val]'hlen = π x := by simp
    rw [← hget]
    exact hnd.idxOf_getElem x.val hlen
  have hidx_symm : ∀ (π : Equiv.Perm (Fin n)) (y : Fin n),
      (List.ofFn π).idxOf y = (π.symm y).val := fun π y ↦ by
    simpa using hidx_val π (π.symm y)
  rw [kendallTau, inversions, Cslib.DataStructure.ListUpdate.inversions]
  refine Finset.card_bij (fun p _ ↦ (l p.1, l p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_inversionSet] at hp
    rw [Cslib.DataStructure.ListUpdate.mem_inversionSet]
    rw [hidx_val l p.1, hidx_val l p.2, hidx_symm l' (l p.1), hidx_symm l' (l p.2)]
    exact ⟨hp.1, hp.2⟩
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := l.injective (Prod.mk.inj heq).1
    have h2 : p₁.2 = p₂.2 := l.injective (Prod.mk.inj heq).2
    exact Prod.ext h1 h2
  · intro q hq
    rw [Cslib.DataStructure.ListUpdate.mem_inversionSet] at hq
    refine ⟨(l.symm q.1, l.symm q.2), ?_, by simp⟩
    rw [mem_inversionSet]
    rw [hidx_symm l q.1, hidx_symm l q.2, hidx_symm l' q.1, hidx_symm l' q.2] at hq
    exact ⟨hq.1, by simpa [relativePerm] using hq.2⟩

theorem inversions_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversions σ⁻¹ = inversions σ := by
  rw [inversions, inversions]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_inversionSet] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.2 = p₂.2 := σ⁻¹.injective (Prod.mk.inj h).1
    have h2 : p₁.1 = p₂.1 := σ⁻¹.injective (Prod.mk.inj h).2
    exact Prod.ext h2 h1
  · intro q hq
    rw [mem_inversionSet] at hq
    refine ⟨(σ q.2, σ q.1), ?_, by simp⟩
    rw [mem_inversionSet]
    exact ⟨by simpa using hq.2, by simpa using hq.1⟩

theorem two_mul_inversions_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    2 * inversions σ ≤ n * (n - 1) := by
  have h1 : inversions σ ≤ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
    Finset.card_le_card fun p hp ↦ by
      rw [mem_inversionSet] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
  have h2 : 2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hsym : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
    have hcard_ne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card + n = n * n := by
      have hdisj' : Disjoint
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu' : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em' (p.1 = p.2)
      have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
        trans (Finset.univ : Finset (Fin n)).card
        · refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
              (h.trans (Finset.mem_filter.mp hp₂).2))
          · intro x _
            exact ⟨(x, x), by simp, rfl⟩
        · simp
      have hc := Finset.card_union_of_disjoint hdisj'
      rw [hu', hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
      exact hc.symm
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hsym] at hc
    cases n with
    | zero => simp at hc ⊢
    | succ m =>
      have hmul : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      omega
  omega

theorem inversions_lt_sq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    inversions σ < n * n := by
  have h := two_mul_inversions_le σ
  cases n with
  | zero => omega
  | succ m =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub] at h
    have hlt : (m + 1) * m < (m + 1) * (m + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) hn
    omega

theorem kendallTau_lt_sq {n : ℕ} (hn : 0 < n) (l l' : Equiv.Perm (Fin n)) :
    kendallTau l l' < n * n :=
  inversions_lt_sq hn (relativePerm l l')

/-- Swapping two adjacent positions `r` and `r + 1` in `σ` preserves order of every other pair. -/
private lemma adjSwap_lt_iff {n : ℕ} (r : Fin (n - 1)) {a b : Fin n}
    (hne : ¬ (a = ⟨r.val, by omega⟩ ∧ b = ⟨r.val + 1, by omega⟩))
    (hne' : ¬ (a = ⟨r.val + 1, by omega⟩ ∧ b = ⟨r.val, by omega⟩)) :
    adjSwap r a < adjSwap r b ↔ a < b := by
  let x : Fin n := ⟨r.val, by omega⟩
  let y : Fin n := ⟨r.val + 1, by omega⟩
  change Equiv.swap x y a < Equiv.swap x y b ↔ a < b
  by_cases ha1 : a = x
  · subst ha1
    by_cases hb1 : b = x
    · subst hb1; simp
    · by_cases hb2 : b = y
      · exact absurd ⟨rfl, hb2⟩ hne
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
        have hbx : b.val ≠ r.val := fun h ↦ hb1 (Fin.ext h)
        have hby : b.val ≠ r.val + 1 := fun h ↦ hb2 (Fin.ext h)
        simp only [Fin.lt_def, x, y]; omega
  · by_cases ha2 : a = y
    · subst ha2
      by_cases hb1 : b = x
      · exact absurd ⟨rfl, hb1⟩ hne'
      · by_cases hb2 : b = y
        · subst hb2; simp
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          have hbx : b.val ≠ r.val := fun h ↦ hb1 (Fin.ext h)
          have hby : b.val ≠ r.val + 1 := fun h ↦ hb2 (Fin.ext h)
          simp only [Fin.lt_def, x, y]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      have hax : a.val ≠ r.val := fun h ↦ ha1 (Fin.ext h)
      have hay : a.val ≠ r.val + 1 := fun h ↦ ha2 (Fin.ext h)
      by_cases hb1 : b = x
      · subst hb1
        rw [Equiv.swap_apply_left]
        simp only [Fin.lt_def, x, y]; omega
      · by_cases hb2 : b = y
        · subst hb2
          rw [Equiv.swap_apply_right]
          simp only [Fin.lt_def, x, y]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]

/-- Swapping adjacent positions `(r, r+1)` when inverted decreases `inversions` by 1. -/
theorem inversions_mul_swap_adj_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (hgt : σ ⟨r.val + 1, by omega⟩ < σ ⟨r.val, by omega⟩) :
    inversions (σ * adjSwap r) + 1 = inversions σ := by
  let x : Fin n := ⟨r.val, by omega⟩
  let y : Fin n := ⟨r.val + 1, by omega⟩
  have hxy : x < y := by simp [x, y, Fin.lt_def]
  have hmem : (x, y) ∈ inversionSet σ := by
    rw [mem_inversionSet]; exact ⟨hxy, hgt⟩
  rw [inversions, inversions, ← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (adjSwap r p.1, adjSwap r p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_inversionSet] at hp
    have hnotxy : ¬ (p.1 = x ∧ p.2 = y) := by
      rintro ⟨h1, h2⟩
      have hlt := hp.2
      rw [h1, h2] at hlt
      change σ (Equiv.swap x y y) < σ (Equiv.swap x y x) at hlt
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at hlt
      exact lt_asymm hgt hlt
    have hnotyx : ¬ (p.1 = y ∧ p.2 = x) := by
      rintro ⟨h1, h2⟩
      have := hp.1; rw [h1, h2] at this; exact lt_asymm hxy this
    rw [Finset.mem_erase, mem_inversionSet]
    refine ⟨?_, (adjSwap_lt_iff r hnotxy hnotyx).mpr hp.1, ?_⟩
    · intro hEq
      have h1 : adjSwap r p.1 = x := (Prod.mk.inj hEq).1
      have h2 : adjSwap r p.2 = y := (Prod.mk.inj hEq).2
      have hp1 : p.1 = y := by
        simpa [adjSwap, x, y] using congrArg (adjSwap r) h1
      have hp2 : p.2 = x := by
        simpa [adjSwap, x, y] using congrArg (adjSwap r) h2
      exact hnotyx ⟨hp1, hp2⟩
    · simpa [Equiv.Perm.mul_apply] using hp.2
  · intro p₁ _ p₂ _ h
    have h1 := (adjSwap r).injective (Prod.mk.inj h).1
    have h2 := (adjSwap r).injective (Prod.mk.inj h).2
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_erase, mem_inversionSet] at hq
    have hnotxy : ¬ (q.1 = x ∧ q.2 = y) := fun ⟨h1, h2⟩ ↦ hq.1 (Prod.ext h1 h2)
    have hnotyx : ¬ (q.1 = y ∧ q.2 = x) := fun ⟨h1, h2⟩ ↦
      lt_asymm hxy (h1 ▸ h2 ▸ hq.2.1)
    refine ⟨(adjSwap r q.1, adjSwap r q.2), ?_, ?_⟩
    · rw [mem_inversionSet]
      refine ⟨(adjSwap_lt_iff r hnotxy hnotyx).mpr hq.2.1, ?_⟩
      simp only [Equiv.Perm.mul_apply]
      have hinv : ∀ z : Fin n, adjSwap r (adjSwap r z) = z := fun z ↦
        Equiv.swap_apply_self x y z
      rw [hinv, hinv]
      exact hq.2.2
    · ext <;> simp [adjSwap]

/-- Swapping adjacent positions `(r, r+1)` when they are in order increases `inversions` by 1. -/
theorem inversions_mul_swap_adj_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (hlt : σ ⟨r.val, by omega⟩ < σ ⟨r.val + 1, by omega⟩) :
    inversions (σ * adjSwap r) = inversions σ + 1 := by
  have hmul : (σ * adjSwap r) * adjSwap r = σ := by
    ext z
    simp [adjSwap]
  have hgt : (σ * adjSwap r) ⟨r.val + 1, by omega⟩ < (σ * adjSwap r) ⟨r.val, by omega⟩ := by
    simpa [Equiv.Perm.mul_apply, adjSwap] using hlt
  have h := inversions_mul_swap_adj_of_gt (σ * adjSwap r) r hgt
  rw [hmul] at h
  exact h.symm

/-- Swapping adjacent values `(r, r+1)` in `l'` decreases `inversions` by 1 when currently
inverted. -/
theorem inversions_swap_adj_mul_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (hgt : σ.symm ⟨r.val + 1, by omega⟩ < σ.symm ⟨r.val, by omega⟩) :
    inversions (adjSwap r * σ) + 1 = inversions σ := by
  have h1 := inversions_mul_swap_adj_of_gt σ⁻¹ r (by simpa using hgt)
  have hinv_eq : (adjSwap r * σ)⁻¹ = σ⁻¹ * adjSwap r := by
    rw [mul_inv_rev]
    exact congrArg (σ⁻¹ * ·) (Equiv.symm_swap _ _)
  rw [← inversions_inv (adjSwap r * σ), hinv_eq, h1, inversions_inv]

/-- Swapping adjacent values `(r, r+1)` in `l'` increases `inversions` by 1 when currently
in order. -/
theorem inversions_swap_adj_mul_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (hlt : σ.symm ⟨r.val, by omega⟩ < σ.symm ⟨r.val + 1, by omega⟩) :
    inversions (adjSwap r * σ) = inversions σ + 1 := by
  have h1 := inversions_mul_swap_adj_of_lt σ⁻¹ r (by simpa using hlt)
  have hinv_eq : (adjSwap r * σ)⁻¹ = σ⁻¹ * adjSwap r := by
    rw [mul_inv_rev]
    exact congrArg (σ⁻¹ * ·) (Equiv.symm_swap _ _)
  rw [← inversions_inv (adjSwap r * σ), hinv_eq, h1, inversions_inv]

/-- An adjacent value swap changes `inversions` by at most 1 in either direction. -/
theorem inversions_swap_adj_mul_le_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    inversions (adjSwap r * σ) ≤ inversions σ + 1 := by
  have hne : (⟨r.val, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hgt
  · rw [inversions_swap_adj_mul_of_lt σ r hlt]
  · have := inversions_swap_adj_mul_of_gt σ r hgt; omega

theorem inversions_le_swap_adj_mul_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    inversions σ ≤ inversions (adjSwap r * σ) + 1 := by
  have hne : (⟨r.val, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hgt
  · have := inversions_swap_adj_mul_of_lt σ r hlt; omega
  · have := inversions_swap_adj_mul_of_gt σ r hgt; omega

@[simp]
theorem adjSwap_mul_self {n : ℕ} (r : Fin (n - 1)) : adjSwap r * adjSwap r = 1 := by
  ext x; simp [adjSwap]

@[simp]
theorem adjSwap_symm {n : ℕ} (r : Fin (n - 1)) : (adjSwap r).symm = adjSwap r :=
  Equiv.symm_swap _ _

/-! ### Repeated Insertion Sort State and Evolving-Data Dynamics (`alg:rep-ins-sort`) -/

/-- State of repeated insertion sort (`Algorithm 1`, `alg:rep-ins-sort`) on `n` items:
maintained list `l`, underlying total order `l'`, outer loop index `i ∈ [1, n - 1]`, and
inner active index `j ∈ [1, i]`. -/
@[ext]
structure InsState (n : ℕ) where
  /-- Current maintained permutation `l`. -/
  l : Equiv.Perm (Fin n)
  /-- Current underlying total order `l'`. -/
  l' : Equiv.Perm (Fin n)
  /-- Outer loop index `i` (`1 ≤ i < n`). -/
  i : ℕ
  /-- Inner loop index `j` (`1 ≤ j ≤ i`). -/
  j : ℕ
  /-- Lower bound on `i`. -/
  hi_pos : 1 ≤ i
  /-- Upper bound on `i`. -/
  hi_lt : i < n
  /-- Lower bound on `j`. -/
  hj_pos : 1 ≤ j
  /-- Active index stays at or left of `i`. -/
  hj_le : j ≤ i

namespace InsState

/-- Any `InsState n` witnesses `2 ≤ n`. -/
theorem two_le {n : ℕ} (s : InsState n) : 2 ≤ n := by
  have := s.hi_pos; have := s.hi_lt; omega

/-- Initial state at the start of an insertion-sort round (`i = 1, j = 1`). -/
def init {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) : InsState n where
  l := l
  l' := l'
  i := 1
  j := 1
  hi_pos := le_rfl
  hi_lt := by omega
  hj_pos := le_rfl
  hj_le := le_rfl

/-- Whether the state is at the beginning of a round (`i = 1` and `j = 1`). -/
def atRoundStart {n : ℕ} (s : InsState n) : Prop :=
  s.i = 1 ∧ s.j = 1

/-- Relative permutation `σ = l'⁻¹ * l`. -/
def perm {n : ℕ} (s : InsState n) : Equiv.Perm (Fin n) :=
  relativePerm s.l s.l'

/-- Current Kendall tau distance (number of inversions in `σ`). -/
def invCount {n : ℕ} (s : InsState n) : ℕ :=
  kendallTau s.l s.l'

theorem invCount_eq {n : ℕ} (s : InsState n) : s.invCount = inversions s.perm := by
  rfl

theorem invCount_eq_kendallTau {n : ℕ} (s : InsState n) :
    s.invCount = kendallTau s.l s.l' := by
  rfl

/-- Whether the comparison `l[j] <_{l'} l[j - 1]` evaluates to true (fixing an inversion). -/
def compFixesInv {n : ℕ} (s : InsState n) : Bool :=
  decide (s.perm ⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩ <
    s.perm ⟨s.j - 1, by have := s.hj_le; have := s.hi_lt; omega⟩)

/-- Whether this comparison completes the current insertion-sort round. -/
def compFinishesRound {n : ℕ} (s : InsState n) : Bool :=
  if s.compFixesInv then
    decide (s.j = 1 ∧ s.i + 1 = n)
  else
    decide (s.i + 1 = n)

/-- One comparison step of Algorithm 1 (before the random adjacent swap in `l'`). -/
def compStep {n : ℕ} (s : InsState n) : InsState n :=
  if s.compFixesInv then
    let l₁ := s.l * adjSwap ⟨s.j - 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩
    if h2 : 2 ≤ s.j then
      ⟨l₁, s.l', s.i, s.j - 1, s.hi_pos, s.hi_lt, by omega, by have := s.hj_le; omega⟩
    else if hnext : s.i + 1 < n then
      ⟨l₁, s.l', s.i + 1, s.i + 1, by omega, hnext, by omega, le_rfl⟩
    else
      ⟨l₁, s.l', 1, 1, le_rfl, by have := s.two_le; omega, le_rfl, le_rfl⟩
  else
    if hnext : s.i + 1 < n then
      ⟨s.l, s.l', s.i + 1, s.i + 1, by omega, hnext, by omega, le_rfl⟩
    else
      ⟨s.l, s.l', 1, 1, le_rfl, by have := s.two_le; omega, le_rfl, le_rfl⟩

/-- Apply random adjacent swap `r` in the underlying total order `l'`. -/
def randomSwap {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : InsState n where
  l := s.l
  l' := s.l' * adjSwap r
  i := s.i
  j := s.j
  hi_pos := s.hi_pos
  hi_lt := s.hi_lt
  hj_pos := s.hj_pos
  hj_le := s.hj_le

/-- One full time step of repeated insertion sort in the evolving data model:
perform one comparison step in `l`, followed by one adjacent swap `r` in `l'`. -/
def step {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : InsState n :=
  (s.compStep).randomSwap r

/-- Whether the random swap `r` occurring after `s.compStep` decreases the inversion count
(a *good swap* in `main.tex` Appendix A). -/
def isGoodSwap {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : Bool :=
  decide ((s.compStep).perm.symm ⟨r.val + 1, by omega⟩ <
    (s.compStep).perm.symm ⟨r.val, by omega⟩)

@[simp]
theorem compStep_l' {n : ℕ} (s : InsState n) : s.compStep.l' = s.l' := by
  unfold compStep
  split_ifs <;> rfl

@[simp]
theorem randomSwap_l {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.randomSwap r).l = s.l := by
  rfl

@[simp]
theorem randomSwap_i {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.randomSwap r).i = s.i := by
  rfl

@[simp]
theorem randomSwap_j {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.randomSwap r).j = s.j := by
  rfl

theorem randomSwap_perm {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.randomSwap r).perm = adjSwap r * s.perm := by
  simp only [perm, relativePerm, randomSwap]
  have h : (s.l' * adjSwap r).symm = adjSwap r * s.l'.symm := by
    change (s.l' * adjSwap r)⁻¹ = adjSwap r * s.l'⁻¹
    rw [mul_inv_rev]
    exact congrArg (· * s.l'⁻¹) (Equiv.symm_swap _ _)
  rw [h, mul_assoc]

theorem compStep_invCount_of_fixes {n : ℕ} (s : InsState n) (h : s.compFixesInv = true) :
    s.compStep.invCount + 1 = s.invCount := by
  have hlt : s.perm ⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩ <
      s.perm ⟨s.j - 1, by have := s.hj_le; have := s.hi_lt; omega⟩ := by
    simpa [compFixesInv] using h
  have hperm : s.compStep.perm =
      s.perm * adjSwap ⟨s.j - 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ := by
    unfold compStep
    simp only [h, ↓reduceIte]
    split_ifs <;> simp [perm, relativePerm, mul_assoc]
  rw [invCount_eq, invCount_eq, hperm]
  have hgt : s.perm ⟨(s.j - 1) + 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ <
      s.perm ⟨s.j - 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ := by
    have hjj : s.j - 1 + 1 = s.j := by have := s.hj_pos; omega
    convert hlt using 2
    exact Fin.ext hjj
  exact inversions_mul_swap_adj_of_gt s.perm ⟨s.j - 1, by
    have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ hgt

theorem compStep_invCount_of_not_fixes {n : ℕ} (s : InsState n) (h : s.compFixesInv = false) :
    s.compStep.invCount = s.invCount := by
  have hl : s.compStep.l = s.l := by
    unfold compStep
    rw [h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  simp [invCount, kendallTau, relativePerm, hl]

theorem randomSwap_invCount_of_good {n : ℕ} (s : InsState n) (r : Fin (n - 1))
    (h : s.isGoodSwap r = true) :
    (s.step r).invCount + 1 = s.compStep.invCount := by
  rw [step, invCount_eq, invCount_eq, randomSwap_perm]
  exact inversions_swap_adj_mul_of_gt s.compStep.perm r (by simpa [isGoodSwap] using h)

theorem randomSwap_invCount_of_not_good {n : ℕ} (s : InsState n) (r : Fin (n - 1))
    (h : s.isGoodSwap r = false) :
    (s.step r).invCount = s.compStep.invCount + 1 := by
  rw [step, invCount_eq, invCount_eq, randomSwap_perm]
  have hne : (⟨r.val, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  have hne' : s.compStep.perm.symm ⟨r.val, by omega⟩ ≠
      s.compStep.perm.symm ⟨r.val + 1, by omega⟩ :=
    s.compStep.perm.symm.injective.ne hne
  have hnot : ¬ (s.compStep.perm.symm ⟨r.val + 1, by omega⟩ <
      s.compStep.perm.symm ⟨r.val, by omega⟩) := by
    simpa [isGoodSwap] using h
  have hlt : s.compStep.perm.symm ⟨r.val, by omega⟩ <
      s.compStep.perm.symm ⟨r.val + 1, by omega⟩ :=
    lt_of_le_of_ne (le_of_not_gt hnot) hne'
  exact inversions_swap_adj_mul_of_lt s.compStep.perm r hlt

/-- Exact integer-valued change in inversion count over one full evolving-data step. -/
theorem step_invCount_int {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    ((s.step r).invCount : ℤ) = (s.invCount : ℤ)
      - (if s.compFixesInv then 1 else 0)
      + (if s.isGoodSwap r then -1 else 1) := by
  cases hf : s.compFixesInv <;> cases hg : s.isGoodSwap r
  · have h1 := compStep_invCount_of_not_fixes s hf
    have h2 := randomSwap_invCount_of_not_good s r hg
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h1 := compStep_invCount_of_not_fixes s hf
    have h2 := randomSwap_invCount_of_good s r hg
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h1 := compStep_invCount_of_fixes s hf
    have h2 := randomSwap_invCount_of_not_good s r hg
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h1 := compStep_invCount_of_fixes s hf
    have h2 := randomSwap_invCount_of_good s r hg
    simp only [↓reduceIte]
    omega

/-- Trajectory of `InsState` driven by an infinite sequence of random adjacent swaps `ω`. -/
def run {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) : ℕ → InsState n
  | 0 => s₀
  | t + 1 => (run s₀ ω t).step (ω t)

@[simp]
theorem run_zero {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) :
    s₀.run ω 0 = s₀ := by
  rfl

@[simp]
theorem run_succ {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t : ℕ) :
    s₀.run ω (t + 1) = (s₀.run ω t).step (ω t) := by
  rfl

theorem run_add {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) :
    s₀.run ω (a + b) = (s₀.run ω a).run (fun k ↦ ω (a + k)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, run_succ, ih, run_succ]

theorem run_congr {n : ℕ} (s₀ : InsState n) {ω₁ ω₂ : ℕ → Fin (n - 1)} (t : ℕ)
    (h : ∀ k < t, ω₁ k = ω₂ k) : s₀.run ω₁ t = s₀.run ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih (fun k hk ↦ h k (by omega)), h t (Nat.lt_succ_self t)]

/-- Extend a finite swap sequence `ω : Fin T → Fin (n - 1)` to `ℕ → Fin (n - 1)`. -/
def extendSwaps {n T : ℕ} (hn : 2 ≤ n) (ω : Fin T → Fin (n - 1)) (k : ℕ) : Fin (n - 1) :=
  if hk : k < T then ω ⟨k, hk⟩ else ⟨0, by omega⟩

/-- Trajectory driven by a finite swap sequence `ω : Fin T → Fin (n - 1)`. -/
def runFin {n T : ℕ} (s₀ : InsState n) (ω : Fin T → Fin (n - 1)) (t : ℕ) : InsState n :=
  s₀.run (extendSwaps s₀.two_le ω) t

/-- Number of inversions fixed by insertion sort during steps `t ∈ [a, b)`. -/
def fixedInvCount {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter fun t ↦ (s₀.run ω t).compFixesInv = true).card

/-- Number of good random swaps (decreasing `I`) during steps `t ∈ [a, b)`. -/
def goodSwapCount {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter fun t ↦ (s₀.run ω t).isGoodSwap (ω t) = true).card

/-- Exact telescoping inversion identity over `[a, b)`:
`I_b = I_a - F + (L - G) - G = I_a - F + L - 2G`. -/
theorem invCount_telescope_int {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {a b : ℕ} (hab : a ≤ b) :
    ((s₀.run ω b).invCount : ℤ) = ((s₀.run ω a).invCount : ℤ)
      - (fixedInvCount s₀ ω a b : ℤ)
      + ((b - a : ℕ) : ℤ)
      - 2 * (goodSwapCount s₀ ω a b : ℤ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp [fixedInvCount, goodSwapCount]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [fixedInvCount, goodSwapCount]
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have ih' := ih hab'
      have hstep := step_invCount_int (s₀.run ω b) (ω b)
      have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : b ∉ Finset.Ico a b := by simp
      have hF : fixedInvCount s₀ ω a (b + 1) =
          fixedInvCount s₀ ω a b + if (s₀.run ω b).compFixesInv then 1 else 0 := by
        unfold fixedInvCount
        rw [hIco, Finset.filter_insert]
        split_ifs with hc
        · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1)]
        · simp
      have hG : goodSwapCount s₀ ω a (b + 1) =
          goodSwapCount s₀ ω a b + if (s₀.run ω b).isGoodSwap (ω b) then 1 else 0 := by
        unfold goodSwapCount
        rw [hIco, Finset.filter_insert]
        split_ifs with hc
        · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1)]
        · simp
      rw [run_succ, hstep, ih', hF, hG]
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub]
      cases (s₀.run ω b).compFixesInv <;> cases (s₀.run ω b).isGoodSwap (ω b) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- A round starts at `t_s` and ends at `t_e` if `t_s < t_e`, the state at `t_s` is at a round
start, no step in `[t_s, t_e - 1)` finishes the round, and step `t_e - 1` finishes the round. -/
def IsRound {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t_s t_e : ℕ) : Prop :=
  t_s < t_e ∧
    (s₀.run ω t_s).atRoundStart ∧
    (∀ t, t_s ≤ t → t + 1 < t_e → (s₀.run ω t).compFinishesRound = false) ∧
    (s₀.run ω (t_e - 1)).compFinishesRound = true

theorem compStep_atRoundStart_of_finishes {n : ℕ} (s : InsState n)
    (h : s.compFinishesRound = true) : s.compStep.atRoundStart := by
  unfold compFinishesRound at h
  unfold compStep atRoundStart
  cases hf : s.compFixesInv
  · rw [hf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
    have hnot : ¬ (s.i + 1 < n) := by omega
    simp only [hnot, ↓reduceDIte, and_self]
  · rw [hf] at h
    simp only [↓reduceIte, decide_eq_true_eq] at h ⊢
    have hnot2 : ¬ (2 ≤ s.j) := by omega
    have hnotn : ¬ (s.i + 1 < n) := by omega
    simp only [hnot2, hnotn, ↓reduceDIte, and_self]

theorem step_atRoundStart_of_finishes {n : ℕ} (s : InsState n) (r : Fin (n - 1))
    (h : s.compFinishesRound = true) : (s.step r).atRoundStart :=
  compStep_atRoundStart_of_finishes s h

/-! #### Semantic API Lemmas for `InsState` -/

@[simp]
theorem init_l {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) :
    (init hn l l').l = l := by rfl

@[simp]
theorem init_l' {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) :
    (init hn l l').l' = l' := by rfl

@[simp]
theorem init_i {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) :
    (init hn l l').i = 1 := by rfl

@[simp]
theorem init_j {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) :
    (init hn l l').j = 1 := by rfl

theorem init_atRoundStart {n : ℕ} (hn : 2 ≤ n) (l l' : Equiv.Perm (Fin n)) :
    (init hn l l').atRoundStart := ⟨rfl, rfl⟩

theorem atRoundStart_iff {n : ℕ} (s : InsState n) :
    s.atRoundStart ↔ s.i = 1 ∧ s.j = 1 := Iff.rfl

theorem isRound_iff {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t_s t_e : ℕ) :
    s₀.IsRound ω t_s t_e ↔
      t_s < t_e ∧
        (s₀.run ω t_s).atRoundStart ∧
        (∀ t, t_s ≤ t → t + 1 < t_e → (s₀.run ω t).compFinishesRound = false) ∧
        (s₀.run ω (t_e - 1)).compFinishesRound = true := Iff.rfl

theorem perm_apply {n : ℕ} (s : InsState n) (x : Fin n) :
    s.perm x = s.l'.symm (s.l x) := by rfl

theorem perm_symm_apply {n : ℕ} (s : InsState n) (y : Fin n) :
    s.perm.symm y = s.l.symm (s.l' y) := by
  change (s.l'.symm * s.l).symm y = s.l.symm (s.l' y)
  simp [Equiv.Perm.mul_def]

@[simp]
theorem step_l {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : (s.step r).l = s.compStep.l := by rfl

@[simp]
theorem step_l' {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.step r).l' = s.l' * adjSwap r := by
  change (s.compStep.randomSwap r).l' = s.l' * adjSwap r
  simp [randomSwap, compStep_l']

@[simp]
theorem step_i {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : (s.step r).i = s.compStep.i := by rfl

@[simp]
theorem step_j {n : ℕ} (s : InsState n) (r : Fin (n - 1)) : (s.step r).j = s.compStep.j := by rfl

@[simp]
theorem randomSwap_l' {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    (s.randomSwap r).l' = s.l' * adjSwap r := by rfl

theorem compFixesInv_eq_true_iff {n : ℕ} (s : InsState n) :
    s.compFixesInv = true ↔
      s.perm ⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩ <
        s.perm ⟨s.j - 1, by have := s.hj_le; have := s.hi_lt; omega⟩ := by
  simp [compFixesInv]

theorem compFinishesRound_eq_true_iff {n : ℕ} (s : InsState n) :
    s.compFinishesRound = true ↔
      (s.compFixesInv = true → s.j = 1 ∧ s.i + 1 = n) ∧
      (s.compFixesInv = false → s.i + 1 = n) := by
  unfold compFinishesRound
  cases s.compFixesInv <;> simp

theorem compFinishesRound_eq_false_iff {n : ℕ} (s : InsState n) :
    s.compFinishesRound = false ↔
      (s.compFixesInv = true ∧ (2 ≤ s.j ∨ s.i + 1 < n)) ∨
      (s.compFixesInv = false ∧ s.i + 1 < n) := by
  unfold compFinishesRound
  have := s.hj_pos; have := s.hi_lt
  cases s.compFixesInv <;> simp <;> omega

theorem compStep_l_of_fixes {n : ℕ} (s : InsState n) (h : s.compFixesInv = true) :
    s.compStep.l =
      s.l * adjSwap ⟨s.j - 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ := by
  unfold compStep
  simp only [h, ↓reduceIte]
  split_ifs <;> rfl

theorem compStep_l_of_not_fixes {n : ℕ} (s : InsState n) (h : s.compFixesInv = false) :
    s.compStep.l = s.l := by
  unfold compStep
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

theorem compStep_ij_of_fixes_two_le {n : ℕ} (s : InsState n)
    (hf : s.compFixesInv = true) (h2 : 2 ≤ s.j) :
    s.compStep.i = s.i ∧ s.compStep.j = s.j - 1 := by
  unfold compStep
  simp [hf, h2]

theorem compStep_ij_of_fixes_one_lt {n : ℕ} (s : InsState n)
    (hf : s.compFixesInv = true) (h1 : s.j = 1) (hnext : s.i + 1 < n) :
    s.compStep.i = s.i + 1 ∧ s.compStep.j = s.i + 1 := by
  unfold compStep
  have hnot2 : ¬ (2 ≤ s.j) := by omega
  simp [hf, hnot2, hnext]

theorem compStep_ij_of_not_fixes_lt {n : ℕ} (s : InsState n)
    (hf : s.compFixesInv = false) (hnext : s.i + 1 < n) :
    s.compStep.i = s.i + 1 ∧ s.compStep.j = s.i + 1 := by
  unfold compStep
  simp [hf, hnext]

theorem isGoodSwap_eq_true_iff {n : ℕ} (s : InsState n) (r : Fin (n - 1)) :
    s.isGoodSwap r = true ↔
      s.compStep.perm.symm ⟨r.val + 1, by omega⟩ < s.compStep.perm.symm ⟨r.val, by omega⟩ := by
  simp [isGoodSwap]

theorem extendSwaps_of_lt {n T : ℕ} (hn : 2 ≤ n) (ω : Fin T → Fin (n - 1))
    {k : ℕ} (hk : k < T) : extendSwaps hn ω k = ω ⟨k, hk⟩ := by
  simp [extendSwaps, hk]

theorem runFin_eq {n T : ℕ} (s₀ : InsState n) (ω : Fin T → Fin (n - 1)) (t : ℕ) :
    s₀.runFin ω t = s₀.run (extendSwaps s₀.two_le ω) t := by rfl

theorem fixedInvCount_eq_card {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) :
    s₀.fixedInvCount ω a b =
      ((Finset.Ico a b).filter fun t ↦ (s₀.run ω t).compFixesInv = true).card := by rfl

theorem goodSwapCount_eq_card {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) :
    s₀.goodSwapCount ω a b =
      ((Finset.Ico a b).filter fun t ↦ (s₀.run ω t).isGoodSwap (ω t) = true).card := by rfl

@[simp]
theorem fixedInvCount_self {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a : ℕ) :
    s₀.fixedInvCount ω a a = 0 := by
  simp [fixedInvCount]

theorem fixedInvCount_succ {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {a b : ℕ} (hab : a ≤ b) :
    s₀.fixedInvCount ω a (b + 1) =
      s₀.fixedInvCount ω a b + if (s₀.run ω b).compFixesInv then 1 else 0 := by
  unfold fixedInvCount
  have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : b ∉ Finset.Ico a b := by simp
  rw [hIco, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotmem (Finset.mem_filter.mp hm).1)]
  · simp

theorem fixedInvCount_le {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (a b : ℕ) :
    s₀.fixedInvCount ω a b ≤ b - a := by
  unfold fixedInvCount
  calc ((Finset.Ico a b).filter _).card ≤ (Finset.Ico a b).card := Finset.card_filter_le _ _
    _ = b - a := Nat.card_Ico a b

theorem fixedInvCount_mono_right {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {a b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    s₀.fixedInvCount ω a b₁ ≤ s₀.fixedInvCount ω a b₂ := by
  unfold fixedInvCount
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun x hx ↦ ?_)
  rw [Finset.mem_Ico] at hx ⊢
  omega

theorem adjSwap_apply_of_ne {n : ℕ} (r : Fin (n - 1)) {x : Fin n}
    (h1 : x.val ≠ r.val) (h2 : x.val ≠ r.val + 1) : adjSwap r x = x := by
  unfold adjSwap
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
    (fun h ↦ h2 (congrArg Fin.val h))

theorem adjSwap_apply_left {n : ℕ} (r : Fin (n - 1)) :
    adjSwap r ⟨r.val, by omega⟩ = ⟨r.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

theorem adjSwap_apply_right {n : ℕ} (r : Fin (n - 1)) :
    adjSwap r ⟨r.val + 1, by omega⟩ = ⟨r.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

end InsState

/-! ### Uniform Probability Space Over `T` Random Adjacent Swaps -/

/-- Uniform distribution over sequences of `T` random adjacent swaps in `l'`. -/
noncomputable def swapSpacePMF (n T : ℕ) (hn : 2 ≤ n) : PMF (Fin T → Fin (n - 1)) :=
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin (n - 1))

/-- Distribution of the insertion-sort state after `t` evolving-data steps from `s₀`. -/
noncomputable def insDist {n : ℕ} (s₀ : InsState n) (t : ℕ) : PMF (InsState n) :=
  (swapSpacePMF n t s₀.two_le).map fun ω ↦ s₀.runFin ω t

/-- Real-valued probability of an event `P` under `T` i.i.d. uniform adjacent swaps. -/
noncomputable def swapProb (n T : ℕ) (hn : 2 ≤ n) (P : (Fin T → Fin (n - 1)) → Prop) : ℝ :=
  ((swapSpacePMF n T hn).toOuterMeasure {ω | P ω}).toReal

theorem swapSpacePMF_eq_uniformOfFintype (n T : ℕ) (hn : 2 ≤ n) :
    let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    swapSpacePMF n T hn = Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin (n - 1)) := by rfl

theorem swapProb_eq_toOuterMeasure (n T : ℕ) (hn : 2 ≤ n) (P : (Fin T → Fin (n - 1)) → Prop) :
    swapProb n T hn P = ((swapSpacePMF n T hn).toOuterMeasure {ω | P ω}).toReal := by rfl

theorem insDist_eq {n : ℕ} (s₀ : InsState n) (t : ℕ) :
    insDist s₀ t = (swapSpacePMF n t s₀.two_le).map fun ω ↦ s₀.runFin ω t := by rfl

theorem swapProb_eq_card_div (n T : ℕ) (hn : 2 ≤ n) (P : (Fin T → Fin (n - 1)) → Prop) :
    swapProb n T hn P =
      by classical exact ((Finset.univ.filter P).card : ℝ) / (((n - 1 : ℕ) : ℝ) ^ T) := by
  classical
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  unfold swapProb swapSpacePMF
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Fintype.card (Fin T → Fin (n - 1)) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ T := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard]
  congr 2

theorem swapProb_nonneg (n T : ℕ) (hn : 2 ≤ n) (P : (Fin T → Fin (n - 1)) → Prop) :
    0 ≤ swapProb n T hn P :=
  ENNReal.toReal_nonneg

private lemma swapSpacePMF_toOuterMeasure_le_one (n T : ℕ) (hn : 2 ≤ n)
    (s : Set (Fin T → Fin (n - 1))) :
    (swapSpacePMF n T hn).toOuterMeasure s ≤ 1 := by
  calc (swapSpacePMF n T hn).toOuterMeasure s
    _ ≤ (swapSpacePMF n T hn).toOuterMeasure Set.univ :=
        (swapSpacePMF n T hn).toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simpa using (swapSpacePMF n T hn).tsum_coe

theorem swapProb_le_one (n T : ℕ) (hn : 2 ≤ n) (P : (Fin T → Fin (n - 1)) → Prop) :
    swapProb n T hn P ≤ 1 := by
  unfold swapProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using swapSpacePMF_toOuterMeasure_le_one n T hn {ω | P ω})

theorem swapProb_mono {n T : ℕ} {hn : 2 ≤ n} {P Q : (Fin T → Fin (n - 1)) → Prop}
    (h : ∀ ω, P ω → Q ω) : swapProb n T hn P ≤ swapProb n T hn Q := by
  unfold swapProb
  have hne : (swapSpacePMF n T hn).toOuterMeasure {ω | Q ω} ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (swapSpacePMF_toOuterMeasure_le_one n T hn _) ENNReal.one_lt_top)
  exact ENNReal.toReal_mono hne ((swapSpacePMF n T hn).toOuterMeasure.mono h)

theorem swapProb_or_le {n T : ℕ} {hn : 2 ≤ n} (P Q : (Fin T → Fin (n - 1)) → Prop) :
    swapProb n T hn (fun ω ↦ P ω ∨ Q ω) ≤ swapProb n T hn P + swapProb n T hn Q := by
  unfold swapProb
  let p := swapSpacePMF n T hn
  have h1 : p.toOuterMeasure {ω | P ω} ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (swapSpacePMF_toOuterMeasure_le_one n T hn _) ENNReal.one_lt_top)
  have h2 : p.toOuterMeasure {ω | Q ω} ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (swapSpacePMF_toOuterMeasure_le_one n T hn _) ENNReal.one_lt_top)
  rw [← ENNReal.toReal_add h1 h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun ω ↦ ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [p, hP, hQ]

theorem swapProb_exists_finset_le {n T : ℕ} {hn : 2 ≤ n} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin T → Fin (n - 1)) → Prop) :
    swapProb n T hn (fun ω ↦ ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, swapProb n T hn (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [swapProb_eq_card_div]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc swapProb n T hn (fun ω ↦ ∃ i ∈ insert a s, P i ω)
      _ ≤ swapProb n T hn (fun ω ↦ P a ω ∨ ∃ i ∈ s, P i ω) := by
          refine swapProb_mono fun ω ⟨i, hi, hpi⟩ ↦ ?_
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact Or.inl hpi
          · exact Or.inr ⟨i, his, hpi⟩
      _ ≤ swapProb n T hn (P a) + swapProb n T hn (fun ω ↦ ∃ i ∈ s, P i ω) :=
          swapProb_or_le _ _
      _ ≤ swapProb n T hn (P a) + ∑ i ∈ s, swapProb n T hn (P i) := by gcongr

/-- Extending the swap horizon from `T₁` to `T₂ ≥ T₁` preserves probabilities of events depending
only on the first `T₁` swaps. -/
theorem swapProb_restrict {n T₁ T₂ : ℕ} (hn : 2 ≤ n) (hle : T₁ ≤ T₂)
    (P : (Fin T₁ → Fin (n - 1)) → Prop) :
    swapProb n T₂ hn (fun ω ↦ P fun k ↦ ω ⟨k.val, by omega⟩) = swapProb n T₁ hn P := by
  classical
  rw [swapProb_eq_card_div, swapProb_eq_card_div]
  let e : (Fin T₂ → Fin (n - 1)) ≃
      (Fin T₁ → Fin (n - 1)) × (Fin (T₂ - T₁) → Fin (n - 1)) :=
    { toFun := fun ω ↦ (fun k ↦ ω ⟨k.val, by omega⟩, fun k ↦ ω ⟨T₁ + k.val, by omega⟩)
      invFun := fun p k ↦ if h : k.val < T₁ then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - T₁, by omega⟩
      left_inv := fun ω ↦ by
        funext k
        by_cases h : k.val < T₁
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext k
        · simp [k.isLt]
        · have hnot : ¬ (T₁ + k.val < T₁) := by omega
          simp [hnot] }
  have hcard : (Finset.univ.filter fun ω : Fin T₂ → Fin (n - 1) ↦
      P fun k ↦ ω ⟨k.val, by omega⟩).card =
      (Finset.univ.filter P).card * (n - 1) ^ (T₂ - T₁) := by
    have h1 : (Finset.univ.filter fun ω : Fin T₂ → Fin (n - 1) ↦
        P fun k ↦ ω ⟨k.val, by omega⟩).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (T₂ - T₁) → Fin (n - 1)))).card := by
      refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hω ⊢
        exact ⟨hω, trivial⟩
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun k : Fin T₁ ↦ e.symm p ⟨k.val, by omega⟩) = p.1 := by
          funext k; simp [e, k.isLt]
        rw [heq]
        exact hp.1
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  rw [hcard]
  have hpow : ((n - 1 : ℕ) : ℝ) ^ T₂ =
      ((n - 1 : ℕ) : ℝ) ^ T₁ * ((n - 1 : ℕ) : ℝ) ^ (T₂ - T₁) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hbase : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ (T₂ - T₁) := pow_pos hbase _
  push_cast
  rw [hpow, mul_div_mul_right _ _ (ne_of_gt hpos)]

/-- Conditioning (Markov property) on a prefix of length `a`: if for every prefix `ω₁` of length
`a` the conditional probability over the remaining `b` swaps is at most `p`, then the total
probability over all `a + b` swaps is at most `p`. -/
theorem swapProb_le_of_prefix_cond {n a b : ℕ} (hn : 2 ≤ n)
    (P : (Fin (a + b) → Fin (n - 1)) → Prop) {p : ℝ}
    (hcond : ∀ ω₁ : Fin a → Fin (n - 1),
      swapProb n b hn (fun ω₂ ↦ P fun k ↦
        if hk : k.val < a then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - a, by omega⟩) ≤ p) :
    swapProb n (a + b) hn P ≤ p := by
  classical
  let merge : (Fin a → Fin (n - 1)) × (Fin b → Fin (n - 1)) ≃ (Fin (a + b) → Fin (n - 1)) :=
    { toFun := fun q k ↦ if hk : k.val < a then q.1 ⟨k.val, hk⟩ else q.2 ⟨k.val - a, by omega⟩
      invFun := fun ω ↦ (fun k ↦ ω ⟨k.val, by omega⟩, fun k ↦ ω ⟨a + k.val, by omega⟩)
      left_inv := fun ⟨q₁, q₂⟩ ↦ by
        ext k
        · simp [k.isLt]
        · have hnot : ¬ (a + k.val < a) := by omega
          simp [hnot]
      right_inv := fun ω ↦ by
        funext k
        by_cases hk : k.val < a
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega }
  have hcard : (Finset.univ.filter P).card =
      ∑ ω₁ : Fin a → Fin (n - 1),
        (Finset.univ.filter fun ω₂ : Fin b → Fin (n - 1) ↦ P (merge (ω₁, ω₂))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ω _ ↦ ⟨(merge.symm ω).1, (merge.symm ω).2⟩) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hω ⊢
      simpa using hω
    · intro ω₁ _ ω₂ _ h
      have hpair : merge.symm ω₁ = merge.symm ω₂ := by
        cases h1 : merge.symm ω₁
        cases h2 : merge.symm ω₂
        rw [h1, h2] at h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      exact merge.symm.injective hpair
    · intro ⟨ω₁, ω₂⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      refine ⟨merge (ω₁, ω₂), by simp [hp], ?_⟩
      simp
  rw [swapProb_eq_card_div, hcard, Nat.cast_sum, Finset.sum_div]
  have hbase : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hpos_a : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ a := pow_pos hbase a
  have hpow : ((n - 1 : ℕ) : ℝ) ^ (a + b) =
      ((n - 1 : ℕ) : ℝ) ^ a * ((n - 1 : ℕ) : ℝ) ^ b := pow_add _ a b
  calc ∑ ω₁ : Fin a → Fin (n - 1),
        ((Finset.univ.filter fun ω₂ ↦ P (merge (ω₁, ω₂))).card : ℝ) /
          (((n - 1 : ℕ) : ℝ) ^ (a + b))
    _ = ∑ ω₁ : Fin a → Fin (n - 1),
        (swapProb n b hn fun ω₂ ↦ P (merge (ω₁, ω₂))) / (((n - 1 : ℕ) : ℝ) ^ a) := by
        refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
        rw [swapProb_eq_card_div, hpow, div_div, mul_comm (((n - 1 : ℕ) : ℝ) ^ b)]
    _ ≤ ∑ _ω₁ : Fin a → Fin (n - 1), p / (((n - 1 : ℕ) : ℝ) ^ a) := by
        refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
        exact div_le_div_of_nonneg_right (hcond ω₁) (le_of_lt hpos_a)
    _ = p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact mul_div_cancel₀ p (ne_of_gt hpos_a)

/-- Non-vacuity witness: on `n = 6`, `InsState.init` with a non-trivial permutation has positive
Kendall tau distance and executes concrete evolving-data steps. -/
theorem insState_nonvacuity :
    ∃ (s : InsState 6), s.atRoundStart ∧ 0 < s.invCount ∧ s.invCount < 36 := by
  let l : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 4
  let s : InsState 6 := InsState.init (by omega) l 1
  refine ⟨s, ⟨rfl, rfl⟩, ?_, kendallTau_lt_sq (by omega) l 1⟩
  have hmem : ((0 : Fin 6), (5 : Fin 6)) ∈ inversionSet s.perm := by
    rw [mem_inversionSet]
    refine ⟨by decide, ?_⟩
    change l 5 < l 0
    have hl5 : l 5 = 0 := by decide
    have hl0 : l 0 = 5 := by decide
    rw [hl5, hl0]
    decide
  exact Finset.card_pos.mpr ⟨((0 : Fin 6), (5 : Fin 6)), hmem⟩

end Papers.arxiv_1805_03350
