module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1806_04289.Defs
public import Papers.arxiv_1806_04289.UprootedTrees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (BFS-Burning) and Bijection with Spanning Trees (Lemma 3.5)

This module formalizes Algorithm 2 (breadth-first burning on `K_{n+1}` with root `0`) and Lemma 3.5
of Dochtermann and King (`arXiv:1806.04289v4`): `bfsBurnGraph p` produces a spanning tree of
`K_{n+1}` if and only if `p` is a parking function, and `bfsBurnEquiv` gives the resulting bijection
`parkingFunctions n ≃ {T : SimpleGraph (Fin (n + 1)) // T.IsTree}` with explicit inverse
`bfsBurnInv`.

## Main declarations

- `bfsBurnStep`, `bfsBurnLevel`, `bfsBurnLoop`, `bfsBurnEdges`, `bfsBurnGraph`:
  executable formalization of Algorithm 2 (BFS-burning).
- `IsNatParkingFunction`, `isNatParkingFunction_iff_exists_fin`:
  parking function characterization on `Fin n → ℕ`.
- `bfsBurnGraph_isTree_iff`: `bfsBurnGraph p` is a spanning tree iff `p` is a parking function.
- `bfsBurnInv`, `bfsBurnInv_bfsBurnGraph`, `bfsBurnEquiv`, `bfsBurnGraph_adj_zero_iff`:
  explicit inverse formula, bijection of Lemma 3.5, and root-neighbor characterization.

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 3.1, Algorithm 2 & Lemma 3.5: `bfsBurnGraph`, `bfsBurnGraph_isTree_iff`,
    `bfsBurnInv`, `bfsBurnEquiv`.
-/

public section

namespace Papers.arxiv_1806_04289

open Combinatorics SimpleGraph

/-! ### 1. Algorithm 2 (BFS-Burning) and Level Structure -/

section Algorithm2

/-- One vertex iteration of Algorithm 2's inner loop: burn all `j` with `rem j = 0`, add edges
`{i, j.succ}`, and decrement every `rem j` by `1`. -/
@[expose] def bfsBurnStep {n : ℕ} (i : Fin (n + 1)) (rem : Fin n → ℤ)
    (next : Finset (Fin (n + 1))) (edges : Finset (Sym2 (Fin (n + 1)))) :
    (Fin n → ℤ) × Finset (Fin (n + 1)) × Finset (Sym2 (Fin (n + 1))) :=
  let newlyBurnt : Finset (Fin n) := Finset.univ.filter fun j ↦ rem j = 0
  (fun j ↦ rem j - 1,
   next ∪ newlyBurnt.image Fin.succ,
   edges ∪ newlyBurnt.image fun j ↦ s(i, j.succ))

/-- Process one BFS level `curr` from smallest to largest. -/
@[expose] def bfsBurnLevel {n : ℕ} : List (Fin (n + 1)) → (Fin n → ℤ) →
    Finset (Fin (n + 1)) → Finset (Sym2 (Fin (n + 1))) →
    (Fin n → ℤ) × Finset (Fin (n + 1)) × Finset (Sym2 (Fin (n + 1)))
  | [], rem, next, edges => (rem, next, edges)
  | i :: rest, rem, next, edges =>
    let res := bfsBurnStep i rem next edges
    bfsBurnLevel rest res.1 res.2.1 res.2.2

/-- Fuel-bounded `while current_level ≠ ∅` loop of Algorithm 2. -/
@[expose] def bfsBurnLoop {n : ℕ} : ℕ → (Fin n → ℤ) → List (Fin (n + 1)) →
    Finset (Sym2 (Fin (n + 1))) → Finset (Sym2 (Fin (n + 1)))
  | 0, _, _, edges => edges
  | _ + 1, _, [], edges => edges
  | fuel + 1, rem, curr@(_ :: _), edges =>
    let res := bfsBurnLevel curr rem ∅ edges
    bfsBurnLoop fuel res.1 (res.2.1.sort (· ≤ ·)) res.2.2

/-- The edge set returned by Algorithm 2 (BFS-burning) on input `p : Fin n → ℕ`. -/
@[expose] def bfsBurnEdges {n : ℕ} (p : Fin n → ℕ) : Finset (Sym2 (Fin (n + 1))) :=
  bfsBurnLoop (n + 1) (fun j ↦ (p j : ℤ)) [0] ∅

/-- The simple graph on `Fin (n + 1)` returned by Algorithm 2 (BFS-burning) on `p : Fin n → ℕ`. -/
@[expose] def bfsBurnGraph {n : ℕ} (p : Fin n → ℕ) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromEdgeSet (bfsBurnEdges p : Set (Sym2 (Fin (n + 1))))

/-- Definitional unfolding of `bfsBurnGraph`. -/
lemma bfsBurnGraph_def {n : ℕ} (p : Fin n → ℕ) :
    bfsBurnGraph p = SimpleGraph.fromEdgeSet (bfsBurnEdges p : Set (Sym2 (Fin (n + 1)))) := by
  rfl

private lemma bfsBurnLevel_fst {n : ℕ} :
    ∀ (L : List (Fin (n + 1))) (rem : Fin n → ℤ) (next : Finset (Fin (n + 1)))
      (edges : Finset (Sym2 (Fin (n + 1)))),
      (bfsBurnLevel L rem next edges).1 = fun j ↦ rem j - (L.length : ℤ)
  | [], rem, _, _ => by funext j; simp [bfsBurnLevel]
  | i :: rest, rem, next, edges => by
    simp only [bfsBurnLevel, bfsBurnStep, bfsBurnLevel_fst rest, List.length_cons]
    funext j
    push_cast
    ring

private lemma bfsBurnLevel_next {n : ℕ} :
    ∀ (L : List (Fin (n + 1))) (rem : Fin n → ℤ) (next : Finset (Fin (n + 1)))
      (edges : Finset (Sym2 (Fin (n + 1)))),
      (bfsBurnLevel L rem next edges).2.1 =
        next ∪ (Finset.univ.filter fun j : Fin n ↦ 0 ≤ rem j ∧ rem j < (L.length : ℤ)).image
          Fin.succ
  | [], rem, next, edges => by
    ext v; simp [bfsBurnLevel]
  | i :: rest, rem, next, edges => by
    rw [bfsBurnLevel, bfsBurnLevel_next rest, bfsBurnStep]
    ext v
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image,
      Finset.mem_union, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_cons]
    constructor
    · rintro ((hv | ⟨j, hj, rfl⟩) | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩
    · rintro (hv | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inl (Or.inl hv)
      · by_cases h0 : rem j = 0
        · exact Or.inl (Or.inr ⟨j, h0, rfl⟩)
        · exact Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩

private lemma mem_bfsBurnLevel_edges {n : ℕ} :
    ∀ (L : List (Fin (n + 1))) (rem : Fin n → ℤ) (next : Finset (Fin (n + 1)))
      (edges : Finset (Sym2 (Fin (n + 1)))) (e : Sym2 (Fin (n + 1))),
      e ∈ (bfsBurnLevel L rem next edges).2.2 ↔
        e ∈ edges ∨ ∃ (r : ℕ) (hr : r < L.length) (j : Fin n),
          rem j = (r : ℤ) ∧ e = s(L[r]'hr, j.succ)
  | [], rem, next, edges, e => by
    simp [bfsBurnLevel]
  | i :: rest, rem, next, edges, e => by
    rw [bfsBurnLevel, mem_bfsBurnLevel_edges rest]
    dsimp only [bfsBurnStep]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((he | ⟨j, hj0, rfl⟩) | ⟨r, hr, j, hj, rfl⟩)
      · exact Or.inl he
      · exact Or.inr ⟨0, Nat.succ_pos _, j, by simpa using hj0, rfl⟩
      · exact Or.inr ⟨r + 1, Nat.succ_lt_succ hr, j, by push_cast; omega, rfl⟩
    · rintro (he | ⟨r, hr, j, hj, rfl⟩)
      · exact Or.inl (Or.inl he)
      · cases r with
        | zero => exact Or.inl (Or.inr ⟨j, by simpa using hj, rfl⟩)
        | succ r' =>
          have hr' : r' < rest.length := Nat.lt_of_succ_lt_succ hr
          exact Or.inr ⟨r', hr', j, by push_cast at hj; omega, rfl⟩

private def bfsState {n : ℕ} (p : Fin n → ℕ) : ℕ → ℕ × List (Fin (n + 1))
  | 0 => (0, [0])
  | d + 1 =>
    let st := bfsState p d
    let off' := st.1 + st.2.length
    let nextSet : Finset (Fin (n + 1)) :=
      (Finset.univ.filter fun j : Fin n ↦ st.1 ≤ p j ∧ p j < off').image Fin.succ
    (off', nextSet.sort (· ≤ ·))

private def bfsOff {n : ℕ} (p : Fin n → ℕ) (d : ℕ) : ℕ := (bfsState p d).1
private def bfsQueue {n : ℕ} (p : Fin n → ℕ) (d : ℕ) : List (Fin (n + 1)) := (bfsState p d).2

private lemma bfsOff_zero {n : ℕ} (p : Fin n → ℕ) : bfsOff p 0 = 0 := rfl
private lemma bfsQueue_zero {n : ℕ} (p : Fin n → ℕ) : bfsQueue p 0 = [0] := rfl
private lemma bfsOff_succ {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    bfsOff p (d + 1) = bfsOff p d + (bfsQueue p d).length := rfl
private lemma bfsQueue_succ {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    bfsQueue p (d + 1) =
      ((Finset.univ.filter fun j : Fin n ↦ bfsOff p d ≤ p j ∧ p j < bfsOff p (d + 1)).image
        Fin.succ).sort (· ≤ ·) := rfl

private lemma bfsQueue_length_succ {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    (bfsQueue p (d + 1)).length =
      (Finset.univ.filter fun j : Fin n ↦ bfsOff p d ≤ p j ∧ p j < bfsOff p (d + 1)).card := by
  rw [bfsQueue_succ, Finset.length_sort, Finset.card_image_of_injective _ (Fin.succ_injective n)]

private lemma bfsOff_succ_eq_one_add_card {n : ℕ} (p : Fin n → ℕ) :
    ∀ d : ℕ, bfsOff p (d + 1) = 1 + (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d).card
  | 0 => by simp [bfsOff_succ, bfsOff_zero, bfsQueue_zero]
  | d + 1 => by
    rw [bfsOff_succ, bfsQueue_length_succ]
    conv_lhs => arg 1; rw [bfsOff_succ_eq_one_add_card p d]
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d)
        (Finset.univ.filter fun j : Fin n ↦ bfsOff p d ≤ p j ∧ p j < bfsOff p (d + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2.1
      omega
    have hunion :
        (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d) ∪
          (Finset.univ.filter fun j : Fin n ↦ bfsOff p d ≤ p j ∧ p j < bfsOff p (d + 1)) =
        Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p (d + 1) := by
      have hle : bfsOff p d ≤ bfsOff p (d + 1) := by rw [bfsOff_succ]; omega
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [add_assoc, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma bfsOff_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (bfsOff p) :=
  monotone_nat_of_le_succ fun d ↦ by rw [bfsOff_succ]; omega

private lemma bfsOff_le_succ {n : ℕ} (p : Fin n → ℕ) (d : ℕ) : bfsOff p d ≤ n + 1 := by
  cases d with
  | zero => simp [bfsOff_zero]
  | succ d =>
    rw [bfsOff_succ_eq_one_add_card]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d).card ≤ n := by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d)
    omega

private lemma bfsQueue_nil_of_nil {n : ℕ} (p : Fin n → ℕ) {d : ℕ} (h : bfsQueue p d = []) :
    bfsQueue p (d + 1) = [] := by
  have hoff : bfsOff p (d + 1) = bfsOff p d := by rw [bfsOff_succ, h]; simp
  rw [bfsQueue_succ, hoff]
  have hemp : (Finset.univ.filter fun j : Fin n ↦ bfsOff p d ≤ p j ∧ p j < bfsOff p d) = ∅ := by
    ext j; simp
  rw [hemp, Finset.image_empty, Finset.sort_empty]

private lemma bfsQueue_nil_of_ge {n : ℕ} (p : Fin n → ℕ) {d₁ d₂ : ℕ} (h : bfsQueue p d₁ = [])
    (hle : d₁ ≤ d₂) : bfsQueue p d₂ = [] := by
  induction hle with
  | refl => exact h
  | step _ ih => exact bfsQueue_nil_of_nil p ih

private lemma bfsQueue_eq_nil_at_succ {n : ℕ} (p : Fin n → ℕ) : bfsQueue p (n + 1) = [] := by
  by_contra hne
  have hpos : ∀ d ≤ n + 1, 0 < (bfsQueue p d).length := fun d hd ↦ by
    by_contra h0
    have hnil : bfsQueue p d = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hne (bfsQueue_nil_of_ge p hnil hd)
  have hgrow : ∀ d ≤ n + 2, d ≤ bfsOff p d := fun d hd ↦ by
    induction d with
    | zero => simp [bfsOff_zero]
    | succ d ih =>
      rw [bfsOff_succ]
      have h1 := ih (by omega)
      have h2 := hpos d (by omega)
      omega
  have h1 := hgrow (n + 2) le_rfl
  have h2 := bfsOff_le_succ p (n + 2)
  omega

private lemma mem_bfsBurnLoop_iff {n : ℕ} (p : Fin n → ℕ) :
    ∀ (fuel d : ℕ) (edges : Finset (Sym2 (Fin (n + 1)))) (e : Sym2 (Fin (n + 1))),
      e ∈ bfsBurnLoop fuel (fun j ↦ (p j : ℤ) - (bfsOff p d : ℤ)) (bfsQueue p d) edges ↔
        e ∈ edges ∨ ∃ (t : ℕ) (_ : t < fuel) (r : ℕ) (hr : r < (bfsQueue p (d + t)).length)
          (j : Fin n), p j = bfsOff p (d + t) + r ∧ e = s((bfsQueue p (d + t))[r]'hr, j.succ)
  | 0, d, edges, e => by
    simp [bfsBurnLoop]
  | fuel + 1, d, edges, e => by
    cases hq : bfsQueue p d with
    | nil =>
      simp only [bfsBurnLoop, iff_self_or]
      rintro ⟨t, _, r, hr, _, _, _⟩
      have hnil : bfsQueue p (d + t) = [] := bfsQueue_nil_of_ge p hq (Nat.le_add_right d t)
      rw [hnil] at hr
      simp at hr
    | cons i rest =>
      simp only [bfsBurnLoop]
      have hrem : (bfsBurnLevel (i :: rest) (fun j ↦ (p j : ℤ) - (bfsOff p d : ℤ)) ∅ edges).1 =
          fun j ↦ (p j : ℤ) - (bfsOff p (d + 1) : ℤ) := by
        rw [bfsBurnLevel_fst, bfsOff_succ, hq]
        funext j; push_cast; ring
      have hnext :
          (bfsBurnLevel (i :: rest) (fun j ↦ (p j : ℤ) - (bfsOff p d : ℤ)) ∅ edges).2.1.sort
            (· ≤ ·) = bfsQueue p (d + 1) := by
        rw [bfsBurnLevel_next, Finset.empty_union, bfsQueue_succ, bfsOff_succ, hq]
        congr 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hrem, hnext, mem_bfsBurnLoop_iff p fuel (d + 1), mem_bfsBurnLevel_edges]
      constructor
      · rintro ((he | ⟨r, hr, j, hj, rfl⟩) | ⟨t, ht, r, hr, j, hj, rfl⟩)
        · exact Or.inl he
        · refine Or.inr ⟨0, Nat.succ_pos _, r, by simpa [hq] using hr, j,
            by simp only [Nat.add_zero]; omega, ?_⟩
          simp [hq]
        · have hadd : d + (t + 1) = d + 1 + t := by omega
          refine Or.inr ⟨t + 1, Nat.succ_lt_succ ht, r, by simpa [hadd] using hr, j,
            by simpa [hadd] using hj, ?_⟩
          simp [hadd]
      · rintro (he | ⟨t, ht, r, hr, j, hj, rfl⟩)
        · exact Or.inl (Or.inl he)
        · cases t with
          | zero =>
            refine Or.inl (Or.inr ⟨r, by simpa [hq] using hr, j,
              by simp only [Nat.add_zero] at hj; omega, ?_⟩)
            simp [hq]
          | succ t' =>
            have hadd : d + (t' + 1) = d + 1 + t' := by omega
            refine Or.inr ⟨t', Nat.lt_of_succ_lt_succ ht, r, by simpa [hadd] using hr, j,
              by simpa [hadd] using hj, ?_⟩
            simp [hadd]

private lemma mem_bfsBurnEdges_iff {n : ℕ} (p : Fin n → ℕ) (e : Sym2 (Fin (n + 1))) :
    e ∈ bfsBurnEdges p ↔
      ∃ (d : ℕ) (r : ℕ) (hr : r < (bfsQueue p d).length) (j : Fin n),
        p j = bfsOff p d + r ∧ e = s((bfsQueue p d)[r]'hr, j.succ) := by
  have h0 : (fun j : Fin n ↦ (p j : ℤ)) = fun j ↦ (p j : ℤ) - (bfsOff p 0 : ℤ) := by
    funext j; simp [bfsOff_zero]
  rw [bfsBurnEdges, h0, ← bfsQueue_zero p, mem_bfsBurnLoop_iff]
  simp only [Finset.notMem_empty, false_or, Nat.zero_add]
  constructor
  · rintro ⟨d, _, r, hr, j, hj, rfl⟩
    exact ⟨d, r, hr, j, hj, rfl⟩
  · rintro ⟨d, r, hr, j, hj, rfl⟩
    by_cases hd : d < n + 1
    · exact ⟨d, hd, r, hr, j, hj, rfl⟩
    · exfalso
      have hnil := bfsQueue_nil_of_ge p (bfsQueue_eq_nil_at_succ p) (not_lt.mp hd)
      rw [hnil] at hr
      simp at hr

private lemma mem_bfsQueue_iff {n : ℕ} (p : Fin n → ℕ) (d : ℕ) (v : Fin (n + 1)) :
    v ∈ bfsQueue p d ↔
      (d = 0 ∧ v = 0) ∨
      ∃ (d' : ℕ) (j : Fin n), d = d' + 1 ∧ v = j.succ ∧
        bfsOff p d' ≤ p j ∧ p j < bfsOff p (d' + 1) := by
  cases d with
  | zero => simp [bfsQueue_zero]
  | succ d' =>
    rw [bfsQueue_succ, Finset.mem_sort]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_or,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨d', j, rfl, rfl, h1, h2⟩
    · rintro ⟨_, j, rfl, rfl, h1, h2⟩
      exact ⟨j, ⟨h1, h2⟩, rfl⟩

private lemma bfsQueue_sorted_lt {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    (bfsQueue p d).Pairwise (· < ·) := by
  cases d with
  | zero => simp [bfsQueue_zero]
  | succ d' =>
    rw [bfsQueue_succ]
    have hle := Finset.pairwise_sort
      ((Finset.univ.filter fun j : Fin n ↦ bfsOff p d' ≤ p j ∧ p j < bfsOff p (d' + 1)).image
        Fin.succ) (· ≤ ·)
    have hnd := Finset.sort_nodup
      ((Finset.univ.filter fun j : Fin n ↦ bfsOff p d' ≤ p j ∧ p j < bfsOff p (d' + 1)).image
        Fin.succ) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle a b ha hb hab)
        (List.pairwise_iff_getElem.mp hnd a b ha hb hab)

private lemma bfsQueue_disjoint {n : ℕ} (p : Fin n → ℕ) {d₁ d₂ : ℕ} {v : Fin (n + 1)}
    (h1 : v ∈ bfsQueue p d₁) (h2 : v ∈ bfsQueue p d₂) : d₁ = d₂ := by
  rw [mem_bfsQueue_iff] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨a, j₁, rfl, rfl, ha1, ha2⟩
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, j, _, h0, _, _⟩
    · rfl
    · exact (Fin.succ_ne_zero j h0.symm).elim
  · rcases h2 with ⟨_, h0⟩ | ⟨b, j₂, rfl, hj, hb1, hb2⟩
    · exact (Fin.succ_ne_zero j₁ h0).elim
    · obtain rfl := Fin.succ_injective n hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : bfsOff p (a + 1) ≤ bfsOff p b := bfsOff_mono p (by omega)
        omega
      · have hle : bfsOff p (b + 1) ≤ bfsOff p a := bfsOff_mono p (by omega)
        omega

/-- Natural-number parking function predicate on `Fin n → ℕ`. -/
@[expose] def IsNatParkingFunction {n : ℕ} (p : Fin n → ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → m ≤ (Finset.univ.filter fun j : Fin n ↦ p j < m).card

/-- Definitional unfolding of `IsNatParkingFunction`. -/
lemma isNatParkingFunction_def {n : ℕ} (p : Fin n → ℕ) :
    IsNatParkingFunction p =
      ∀ m : ℕ, 1 ≤ m → m ≤ n → m ≤ (Finset.univ.filter fun j : Fin n ↦ p j < m).card := by
  rfl

/-- Characterization of `IsNatParkingFunction` via `Combinatorics.IsParkingFunction`. -/
theorem isNatParkingFunction_iff_exists_fin {n : ℕ} (p : Fin n → ℕ) :
    IsNatParkingFunction p ↔
      ∃ hp : ∀ j : Fin n, p j < n, IsParkingFunction (fun j : Fin n ↦ (⟨p j, hp j⟩ : Fin n)) := by
  constructor
  · intro h
    have hlt : ∀ j : Fin n, p j < n := by
      cases n with
      | zero => intro j; exact Fin.elim0 j
      | succ n' =>
        have hall := h (n' + 1) (by omega) le_rfl
        have hle : (Finset.univ.filter fun j : Fin (n' + 1) ↦ p j < n' + 1).card ≤
            (Finset.univ : Finset (Fin (n' + 1))).card := Finset.card_le_univ _
        have hcard_univ : (Finset.univ : Finset (Fin (n' + 1))).card = n' + 1 := Fintype.card_fin _
        have heq : (Finset.univ.filter fun j : Fin (n' + 1) ↦ p j < n' + 1) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        intro j
        have hmem : j ∈ Finset.univ.filter fun i : Fin (n' + 1) ↦ p i < n' + 1 := by
          rw [heq]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hmem).2
    refine ⟨hlt, ?_⟩
    rw [isParkingFunction_iff]
    intro m
    have hm := h (m.1 + 1) (by omega) (by omega)
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (⟨p i, hlt i⟩ : Fin n) ≤ m) =
        Finset.univ.filter fun i : Fin n ↦ p i < m.1 + 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [hfilt]
    exact hm
  · rintro ⟨hlt, hpf⟩ m hm1 hmn
    rw [isParkingFunction_iff] at hpf
    have hm := hpf ⟨m - 1, by omega⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (⟨p i, hlt i⟩ : Fin n) ≤ ⟨m - 1, by omega⟩) =
        Finset.univ.filter fun i : Fin n ↦ p i < m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [hfilt] at hm
    dsimp only [Fin.val_mk] at hm
    omega

private lemma bfsOff_eq_succ_iff_isNatParkingFunction {n : ℕ} (p : Fin n → ℕ) :
    bfsOff p (n + 1) = n + 1 ↔ IsNatParkingFunction p := by
  constructor
  · intro hoff m hm1 hmn
    by_contra hlt
    push Not at hlt
    have hle : ∀ d : ℕ, bfsOff p d ≤ m := by
      intro d
      induction d with
      | zero => rw [bfsOff_zero]; omega
      | succ d ih =>
        rw [bfsOff_succ_eq_one_add_card]
        have hsub : (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p d).card ≤
            (Finset.univ.filter fun j : Fin n ↦ p j < m).card :=
          Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 ih⟩
        omega
    have := hle (n + 1)
    omega
  · intro hpf
    have hgrow : ∀ d : ℕ, min (n + 1) d ≤ bfsOff p d := by
      intro d
      induction d with
      | zero => simp [bfsOff_zero]
      | succ d ih =>
        by_cases hfull : n + 1 ≤ bfsOff p d
        · have hle : bfsOff p d ≤ bfsOff p (d + 1) := bfsOff_mono p (Nat.le_succ d)
          omega
        · cases d with
          | zero => simp [bfsOff_succ, bfsOff_zero, bfsQueue_zero]
          | succ d' =>
            have hge1 : 1 ≤ bfsOff p (d' + 1) := by
              have h1 := bfsOff_mono p (Nat.succ_le_succ (Nat.zero_le d'))
              have h0 : bfsOff p 1 = 1 := by simp [bfsOff_succ, bfsOff_zero, bfsQueue_zero]
              omega
            have hle_n : bfsOff p (d' + 1) ≤ n := by omega
            have hcard := hpf (bfsOff p (d' + 1)) hge1 hle_n
            rw [bfsOff_succ_eq_one_add_card]
            omega
    exact le_antisymm (bfsOff_le_succ p (n + 1)) (by simpa using hgrow (n + 1))

private lemma exists_unique_level_of_lt_bfsOff {n : ℕ} (p : Fin n → ℕ) {t : ℕ}
    (ht : t < bfsOff p (n + 1)) :
    ∃ (d r : ℕ), r < (bfsQueue p d).length ∧ t = bfsOff p d + r := by
  have haux : ∀ k : ℕ, t < bfsOff p k →
      ∃ (d r : ℕ), r < (bfsQueue p d).length ∧ t = bfsOff p d + r := by
    intro k
    induction k with
    | zero => intro h; rw [bfsOff_zero] at h; omega
    | succ k ih =>
      intro h
      by_cases hk : t < bfsOff p k
      · exact ih hk
      · have hlen : bfsOff p (k + 1) = bfsOff p k + (bfsQueue p k).length := bfsOff_succ p k
        exact ⟨k, t - bfsOff p k, by omega, by omega⟩
  exact haux (n + 1) ht

private lemma level_unique_of_eq {n : ℕ} (p : Fin n → ℕ) {d₁ d₂ r₁ r₂ : ℕ}
    (hr₁ : r₁ < (bfsQueue p d₁).length) (hr₂ : r₂ < (bfsQueue p d₂).length)
    (heq : bfsOff p d₁ + r₁ = bfsOff p d₂ + r₂) : d₁ = d₂ ∧ r₁ = r₂ := by
  have hd : d₁ = d₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : bfsOff p (d₁ + 1) ≤ bfsOff p d₂ := bfsOff_mono p hlt
      have h2 := bfsOff_succ p d₁
      omega
    · have h1 : bfsOff p (d₂ + 1) ≤ bfsOff p d₁ := bfsOff_mono p hgt
      have h2 := bfsOff_succ p d₂
      omega
  subst hd
  exact ⟨rfl, by omega⟩

private noncomputable def bfsParentMap {n : ℕ} (p : Fin n → ℕ)
    (hpf : IsNatParkingFunction p) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 fun j ↦
    have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
    have hlt : p j < bfsOff p (n + 1) := by
      obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
      have := hlt_n j; omega
    let ex := exists_unique_level_of_lt_bfsOff p hlt
    (bfsQueue p ex.choose)[ex.choose_spec.choose]'(ex.choose_spec.choose_spec.1)

private lemma bfsParentMap_zero {n : ℕ} (p : Fin n → ℕ) (hpf : IsNatParkingFunction p) :
    bfsParentMap p hpf 0 = 0 := by
  simp [bfsParentMap]

private lemma bfsParentMap_succ_eq {n : ℕ} (p : Fin n → ℕ) (hpf : IsNatParkingFunction p)
    {d r : ℕ} (hr : r < (bfsQueue p d).length) (j : Fin n) (hj : p j = bfsOff p d + r) :
    bfsParentMap p hpf j.succ = (bfsQueue p d)[r]'hr := by
  simp only [bfsParentMap, Fin.cases_succ]
  have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
  have hlt : p j < bfsOff p (n + 1) := by
    obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
    have := hlt_n j; omega
  set ex := exists_unique_level_of_lt_bfsOff p hlt
  have hspec := ex.choose_spec.choose_spec
  obtain ⟨hd, hr_eq⟩ := level_unique_of_eq p hspec.1 hr (hspec.2.symm.trans hj)
  have hget : ∀ {d₁ d₂ r₁ r₂ : ℕ} (hd : d₁ = d₂) (hr' : r₁ = r₂)
      (h1 : r₁ < (bfsQueue p d₁).length) (h2 : r₂ < (bfsQueue p d₂).length),
      (bfsQueue p d₁)[r₁]'h1 = (bfsQueue p d₂)[r₂]'h2 := by
    rintro d₁ _ r₁ _ rfl rfl _ _; rfl
  exact hget hd hr_eq hspec.1 hr

private lemma bfsParentMap_mem_prev_queue {n : ℕ} (p : Fin n → ℕ) (hpf : IsNatParkingFunction p)
    {d : ℕ} {v : Fin (n + 1)} (hv : v ∈ bfsQueue p (d + 1)) :
    bfsParentMap p hpf v ∈ bfsQueue p d := by
  rw [mem_bfsQueue_iff] at hv
  rcases hv with ⟨h0, _⟩ | ⟨d', j, hd, rfl, h1, h2⟩
  · omega
  · obtain rfl : d = d' := Nat.succ.inj hd
    have hoff : bfsOff p (d + 1) = bfsOff p d + (bfsQueue p d).length := bfsOff_succ p d
    have hr : p j - bfsOff p d < (bfsQueue p d).length := by omega
    rw [bfsParentMap_succ_eq p hpf hr j (by omega)]
    exact List.getElem_mem hr

private lemma exists_mem_bfsQueue_of_isNatParkingFunction {n : ℕ} (p : Fin n → ℕ)
    (hpf : IsNatParkingFunction p) (v : Fin (n + 1)) :
    ∃ d : ℕ, v ∈ bfsQueue p d := by
  refine Fin.cases ⟨0, by simp [bfsQueue_zero]⟩ (fun j ↦ ?_) v
  have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
  obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
  have hlt : p j < bfsOff p (n + 1) := by have := hlt_n j; omega
  obtain ⟨d, r, hr, heq⟩ := exists_unique_level_of_lt_bfsOff p hlt
  refine ⟨d + 1, (mem_bfsQueue_iff p (d + 1) j.succ).mpr ?_⟩
  right
  refine ⟨d, j, rfl, rfl, by omega, ?_⟩
  rw [bfsOff_succ]; omega

private lemma iterate_bfsParentMap_reaches_zero {n : ℕ} (p : Fin n → ℕ)
    (hpf : IsNatParkingFunction p) (v : Fin (n + 1)) :
    ∃ k : ℕ, (bfsParentMap p hpf)^[k] v = 0 := by
  suffices h : ∀ d : ℕ, ∀ w : Fin (n + 1), w ∈ bfsQueue p d →
      (bfsParentMap p hpf)^[d] w = 0 by
    obtain ⟨d, hd⟩ := exists_mem_bfsQueue_of_isNatParkingFunction p hpf v
    exact ⟨d, h d v hd⟩
  intro d
  induction d with
  | zero =>
    intro w hw
    rw [bfsQueue_zero, List.mem_singleton] at hw
    simp [hw]
  | succ d ih =>
    intro w hw
    rw [Function.iterate_succ_apply]
    exact ih (bfsParentMap p hpf w) (bfsParentMap_mem_prev_queue p hpf hw)

private lemma bfsBurnGraph_eq_graphOfParentMap {n : ℕ} (p : Fin n → ℕ)
    (hpf : IsNatParkingFunction p) :
    bfsBurnGraph p = SimpleGraph.graphOfParentMap (bfsParentMap p hpf) := by
  have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
  obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
  ext u v
  rw [bfsBurnGraph_def, SimpleGraph.fromEdgeSet_adj, SimpleGraph.graphOfParentMap_adj]
  simp only [Finset.mem_coe, mem_bfsBurnEdges_iff]
  constructor
  · rintro ⟨⟨d, r, hr, j, hj, he⟩, huv⟩
    refine ⟨huv, ?_⟩
    have hpar := bfsParentMap_succ_eq p hpf hr j hj
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr hpar
    · exact Or.inl hpar
  · rintro ⟨huv, hpar | hpar⟩
    · refine ⟨?_, huv⟩
      revert huv hpar
      refine Fin.cases (fun huv h0 ↦ ?_) (fun j _ hpar ↦ ?_) u
      · rw [bfsParentMap_zero] at h0; exact (huv h0).elim
      · have hlt : p j < bfsOff p (n + 1) := by have := hlt_n j; omega
        obtain ⟨d, r, hr, heq⟩ := exists_unique_level_of_lt_bfsOff p hlt
        refine ⟨d, r, hr, j, heq, ?_⟩
        rw [← bfsParentMap_succ_eq p hpf hr j heq, hpar, Sym2.eq_swap]
    · refine ⟨?_, huv⟩
      revert huv hpar
      refine Fin.cases (fun huv h0 ↦ ?_) (fun j _ hpar ↦ ?_) v
      · rw [bfsParentMap_zero] at h0; exact (huv h0.symm).elim
      · have hlt : p j < bfsOff p (n + 1) := by have := hlt_n j; omega
        obtain ⟨d, r, hr, heq⟩ := exists_unique_level_of_lt_bfsOff p hlt
        refine ⟨d, r, hr, j, heq, ?_⟩
        rw [← bfsParentMap_succ_eq p hpf hr j heq, hpar]

/-- **Lemma 3.5 (Tree characterization)**: Algorithm 2 (`bfsBurnGraph p`) produces a spanning tree
of `K_{n+1}` if and only if `p : Fin n → ℕ` is a parking function (`IsNatParkingFunction p`). -/
theorem bfsBurnGraph_isTree_iff {n : ℕ} (p : Fin n → ℕ) :
    (bfsBurnGraph p).IsTree ↔ IsNatParkingFunction p := by
  constructor
  · intro hT
    rw [← bfsOff_eq_succ_iff_isNatParkingFunction]
    by_contra hne
    have hlt : bfsOff p (n + 1) < n + 1 := lt_of_le_of_ne (bfsOff_le_succ p (n + 1)) hne
    have hcard_burnt : (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p (n + 1)).card < n := by
      have h1 := bfsOff_succ_eq_one_add_card p (n + 1)
      have h3 : bfsOff p (n + 2) = bfsOff p (n + 1) := by
        rw [bfsOff_succ, bfsQueue_eq_nil_at_succ]; simp
      rw [h3] at h1
      omega
    have hex : ∃ j : Fin n, bfsOff p (n + 1) ≤ p j := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ.filter fun j : Fin n ↦ p j < bfsOff p (n + 1)) = Finset.univ := by
        ext j; simp [hall j]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_burnt
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    have hno_adj : ∀ w : Fin (n + 1), ¬ (bfsBurnGraph p).Adj j₀.succ w := by
      intro w hadj
      rw [bfsBurnGraph_def, SimpleGraph.fromEdgeSet_adj] at hadj
      have hmem := (mem_bfsBurnEdges_iff p _).mp (Finset.mem_coe.mp hadj.1)
      rcases hmem with ⟨d, r, hr, j, hj, he⟩
      have hd_lt : d < n + 1 := by
        by_contra hge
        have hnil := bfsQueue_nil_of_ge p (bfsQueue_eq_nil_at_succ p) (not_lt.mp hge)
        rw [hnil] at hr
        simp at hr
      have hle_off : bfsOff p d + r < bfsOff p (n + 1) := by
        have h1 : bfsOff p (d + 1) ≤ bfsOff p (n + 1) := bfsOff_mono p hd_lt
        have h2 := bfsOff_succ p d
        omega
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hmem_q : j₀.succ ∈ bfsQueue p d := h1 ▸ List.getElem_mem hr
        rw [mem_bfsQueue_iff] at hmem_q
        rcases hmem_q with ⟨_, h0⟩ | ⟨d', j', hd', hj', _, hlt_j'⟩
        · exact Fin.succ_ne_zero j₀ h0
        · obtain rfl := Fin.succ_injective n hj'
          have h3 : bfsOff p (d' + 1) ≤ bfsOff p (n + 1) := bfsOff_mono p (by omega)
          omega
      · obtain rfl := Fin.succ_injective n h1
        omega
    obtain ⟨w⟩ := hT.connected j₀.succ 0
    cases w with
    | cons hadj _ => exact hno_adj _ hadj
  · intro hpf
    rw [bfsBurnGraph_eq_graphOfParentMap p hpf]
    exact SimpleGraph.isTree_graphOfParentMap (bfsParentMap_zero p hpf)
      (iterate_bfsParentMap_reaches_zero p hpf)

/-- Explicit inverse of Algorithm 2 (`Parking.tex:481`): for a tree `T` on `Fin (n + 1)` rooted at
`0` with levels `L_ℓ = {v | T.dist 0 v = ℓ}`, sends `j : Fin n` (vertex `j.succ ∈ L_d`) to
`∑_{ℓ < d - 1} |L_ℓ| + |{m ∈ L_{d - 1} | m < par(j.succ)}|`. -/
noncomputable def bfsBurnInv {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    Fin n → ℕ :=
  let L : ℕ → Finset (Fin (n + 1)) := fun ℓ ↦ Finset.univ.filter fun v ↦ T.dist 0 v = ℓ
  fun j ↦
    let d := T.dist 0 j.succ
    let par := hT.rootParent 0 j.succ
    (Finset.range (d - 1)).sum (fun ℓ ↦ (L ℓ).card) +
      ((L (d - 1)).filter fun m ↦ m < par).card

private lemma bfsBurnGraph_dist_eq_level {n : ℕ} (p : Fin n → ℕ) (hpf : IsNatParkingFunction p) :
    ∀ d : ℕ, ∀ v : Fin (n + 1), v ∈ bfsQueue p d ↔ (bfsBurnGraph p).dist 0 v = d := by
  have hT : (bfsBurnGraph p).IsTree := (bfsBurnGraph_isTree_iff p).mpr hpf
  have hpar_eq : hT.rootParent 0 = bfsParentMap p hpf := by
    have hgr := bfsBurnGraph_eq_graphOfParentMap p hpf
    have h1 := rootParent_graphOfParentMap (0 : Fin (n + 1)) (bfsParentMap p hpf)
      (bfsParentMap_zero p hpf) (iterate_bfsParentMap_reaches_zero p hpf)
    have hcongr : ∀ {T₁ T₂ : SimpleGraph (Fin (n + 1))} (h : T₁ = T₂)
        (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree), hT₁.rootParent 0 = hT₂.rootParent 0 := by
      rintro T₁ _ rfl _ _; rfl
    exact (hcongr hgr hT _).trans h1
  have hfwd : ∀ d : ℕ, ∀ v : Fin (n + 1), v ∈ bfsQueue p d → (bfsBurnGraph p).dist 0 v = d := by
    intro d
    induction d with
    | zero =>
      intro v hv
      rw [bfsQueue_zero, List.mem_singleton] at hv
      subst hv
      exact SimpleGraph.dist_self
    | succ d ih =>
      intro v hv
      have hne0 : v ≠ 0 := by
        intro h0
        have h00 : (0 : Fin (n + 1)) ∈ bfsQueue p 0 := by simp [bfsQueue_zero]
        have := bfsQueue_disjoint p (h0 ▸ hv) h00
        omega
      have hpar_mem : bfsParentMap p hpf v ∈ bfsQueue p d := bfsParentMap_mem_prev_queue p hpf hv
      have hd_par : (bfsBurnGraph p).dist 0 (hT.rootParent 0 v) = d := by
        rw [hpar_eq]; exact ih _ hpar_mem
      have hdist_par := hT.dist_rootParent_add_one (r := 0) hne0
      rw [SimpleGraph.dist_comm (u := v) (v := 0),
        SimpleGraph.dist_comm (u := hT.rootParent 0 v) (v := 0), hd_par] at hdist_par
      exact hdist_par.symm
  intro d v
  refine ⟨hfwd d v, fun hdist ↦ ?_⟩
  obtain ⟨d', hd'⟩ := exists_mem_bfsQueue_of_isNatParkingFunction p hpf v
  have hd'_eq : d' = d := (hfwd d' v hd').symm.trans hdist
  exact hd'_eq ▸ hd'

/-- Left-inverse identity for Algorithm 2: `bfsBurnInv` recovers `p` from `bfsBurnGraph p`. -/
theorem bfsBurnInv_bfsBurnGraph {n : ℕ} (p : Fin n → ℕ) (hpf : IsNatParkingFunction p) :
    bfsBurnInv (bfsBurnGraph p) ((bfsBurnGraph_isTree_iff p).mpr hpf) = p := by
  have hT := (bfsBurnGraph_isTree_iff p).mpr hpf
  have hpar_eq : hT.rootParent 0 = bfsParentMap p hpf := by
    have hgr := bfsBurnGraph_eq_graphOfParentMap p hpf
    have h1 := rootParent_graphOfParentMap (0 : Fin (n + 1)) (bfsParentMap p hpf)
      (bfsParentMap_zero p hpf) (iterate_bfsParentMap_reaches_zero p hpf)
    have hcongr : ∀ {T₁ T₂ : SimpleGraph (Fin (n + 1))} (h : T₁ = T₂)
        (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree), hT₁.rootParent 0 = hT₂.rootParent 0 := by
      rintro T₁ _ rfl _ _; rfl
    exact (hcongr hgr hT _).trans h1
  have hlevel : ∀ ℓ : ℕ,
      (Finset.univ.filter fun v : Fin (n + 1) ↦ (bfsBurnGraph p).dist 0 v = ℓ) =
        (bfsQueue p ℓ).toFinset := by
    intro ℓ; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (bfsBurnGraph_dist_eq_level p hpf ℓ v).symm
  have hcard_level : ∀ ℓ : ℕ,
      (Finset.univ.filter fun v : Fin (n + 1) ↦ (bfsBurnGraph p).dist 0 v = ℓ).card =
        (bfsQueue p ℓ).length := by
    intro ℓ
    rw [hlevel ℓ, List.toFinset_card_of_nodup (bfsQueue_sorted_lt p ℓ).nodup]
  have hsum_off : ∀ d : ℕ,
      (Finset.range d).sum (fun ℓ ↦
        (Finset.univ.filter fun v : Fin (n + 1) ↦ (bfsBurnGraph p).dist 0 v = ℓ).card) =
        bfsOff p d := by
    intro d
    induction d with
    | zero => simp [bfsOff_zero]
    | succ d ih =>
      rw [Finset.sum_range_succ, ih, hcard_level d, bfsOff_succ]
  funext j
  have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
  obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
  have hlt : p j < bfsOff p (n + 1) := by have := hlt_n j; omega
  obtain ⟨d, r, hr, heq⟩ := exists_unique_level_of_lt_bfsOff p hlt
  have hj_mem : j.succ ∈ bfsQueue p (d + 1) := by
    rw [mem_bfsQueue_iff]
    right
    refine ⟨d, j, rfl, rfl, by omega, ?_⟩
    rw [bfsOff_succ]; omega
  have hdist_j : (bfsBurnGraph p).dist 0 j.succ = d + 1 :=
    (bfsBurnGraph_dist_eq_level p hpf (d + 1) j.succ).mp hj_mem
  have hpar_j : hT.rootParent 0 j.succ = (bfsQueue p d)[r]'hr := by
    rw [hpar_eq, bfsParentMap_succ_eq p hpf hr j heq]
  dsimp only [bfsBurnInv]
  rw [hdist_j, Nat.add_sub_cancel, hsum_off d, hpar_j, hlevel d, heq]
  congr 1
  have hpw := bfsQueue_sorted_lt p d
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_bij
    (fun m hm ↦ (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)).choose)
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hidx ↦ ?_) (fun t ht ↦ ?_)
  · set idx := (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)).choose
    have hidx_spec :=
      (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)).choose_spec
    have hlt_m : m < (bfsQueue p d)[r]'hr := (Finset.mem_filter.mp hm).2
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hre | hgt
    · have hm_eq : m = (bfsQueue p d)[r]'hr := by
        rw [← hidx_spec.2]
        congr 1
        exact hre.symm
      exact (lt_irrefl m (hm_eq ▸ hlt_m)).elim
    · have hgt_val : (bfsQueue p d)[r]'hr < m := by
        rw [← hidx_spec.2]
        exact List.pairwise_iff_getElem.mp hpw r idx hr hidx_spec.1 hgt
      exact (lt_asymm hlt_m hgt_val).elim
  · have hs1 :=
      (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm₁).1)).choose_spec
    have hs2 :=
      (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm₂).1)).choose_spec
    rw [← hs1.2, ← hs2.2]
    congr 1
  · have ht_lt : t < r := Finset.mem_range.mp ht
    have ht_len : t < (bfsQueue p d).length := ht_lt.trans hr
    refine ⟨(bfsQueue p d)[t]'ht_len, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem ht_len), ?_⟩
      exact List.pairwise_iff_getElem.mp hpw t r ht_len hr ht_lt
    · have hmem' : (bfsQueue p d)[t]'ht_len ∈
          (bfsQueue p d).toFinset.filter fun m ↦ m < (bfsQueue p d)[r]'hr :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem ht_len),
          List.pairwise_iff_getElem.mp hpw t r ht_len hr ht_lt⟩
      have hspec :=
        (List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hmem').1)).choose_spec
      exact (List.Nodup.getElem_inj_iff hpw.nodup).mp hspec.2

/-- **Lemma 3.5 (BFS-burning bijection)**: Algorithm 2 defines a bijection
`parkingFunctions n ≃ {T : SimpleGraph (Fin (n + 1)) // T.IsTree}`, whose inverse is given by
`bfsBurnInv`. -/
noncomputable def bfsBurnEquiv (n : ℕ) :
    parkingFunctions n ≃ {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := by
  classical
  let f : parkingFunctions n → {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := fun x ↦
    ⟨bfsBurnGraph (fun j ↦ (x.1 j).1),
      (bfsBurnGraph_isTree_iff _).mpr ((isNatParkingFunction_iff_exists_fin _).mpr
        ⟨fun j ↦ (x.1 j).2, by convert mem_parkingFunctions.mp x.2 using 1⟩)⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hT_eq : bfsBurnGraph (fun j ↦ (x.1 j).1) = bfsBurnGraph (fun j ↦ (y.1 j).1) :=
      congrArg Subtype.val hxy
    have hx_pf : IsNatParkingFunction (fun j ↦ (x.1 j).1) :=
      (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun j ↦ (x.1 j).2, by
        convert mem_parkingFunctions.mp x.2 using 1⟩
    have hy_pf : IsNatParkingFunction (fun j ↦ (y.1 j).1) :=
      (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun j ↦ (y.1 j).2, by
        convert mem_parkingFunctions.mp y.2 using 1⟩
    have hinv_congr : ∀ {T₁ T₂ : SimpleGraph (Fin (n + 1))} (h : T₁ = T₂)
        (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree), bfsBurnInv T₁ hT₁ = bfsBurnInv T₂ hT₂ := by
      rintro T₁ _ rfl _ _; rfl
    have heq : (fun j ↦ (x.1 j).1) = (fun j ↦ (y.1 j).1) := by
      rw [← bfsBurnInv_bfsBurnGraph _ hx_pf, ← bfsBurnInv_bfsBurnGraph _ hy_pf]
      exact hinv_congr hT_eq _ _
    apply Subtype.ext; funext j
    exact Fin.ext (congrFun heq j)
  have hcard : Fintype.card (parkingFunctions n) =
      Fintype.card {T : SimpleGraph (Fin (n + 1)) // T.IsTree} := by
    rw [Fintype.card_coe, card_parkingFunctions, ← Nat.card_eq_fintype_card,
      SimpleGraph.natCard_isTree, Nat.card_eq_fintype_card, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ n' => simp
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)

/-- Forward evaluation of `bfsBurnEquiv` is `bfsBurnGraph`. -/
@[simp]
theorem bfsBurnEquiv_apply {n : ℕ} (x : parkingFunctions n) :
    (bfsBurnEquiv n x).1 = bfsBurnGraph (fun j ↦ (x.1 j).1) := by
  rfl

/-- Inverse evaluation of `bfsBurnEquiv` agrees with the explicit formula `bfsBurnInv`. -/
theorem bfsBurnEquiv_symm_apply_val {n : ℕ} (T : {T : SimpleGraph (Fin (n + 1)) // T.IsTree})
    (j : Fin n) :
    (((bfsBurnEquiv n).symm T).1 j).1 = bfsBurnInv T.1 T.2 j := by
  set x := (bfsBurnEquiv n).symm T
  have hx : bfsBurnEquiv n x = T := (bfsBurnEquiv n).apply_symm_apply T
  have hgr : bfsBurnGraph (fun i ↦ (x.1 i).1) = T.1 := congrArg Subtype.val hx
  have hx_pf : IsNatParkingFunction (fun i ↦ (x.1 i).1) :=
    (isNatParkingFunction_iff_exists_fin _).mpr ⟨fun i ↦ (x.1 i).2, by
      convert mem_parkingFunctions.mp x.2 using 1⟩
  have hinv_congr : ∀ {T₁ T₂ : SimpleGraph (Fin (n + 1))} (h : T₁ = T₂)
      (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree), bfsBurnInv T₁ hT₁ j = bfsBurnInv T₂ hT₂ j := by
    rintro T₁ _ rfl _ _; rfl
  rw [← hinv_congr hgr ((bfsBurnGraph_isTree_iff _).mpr hx_pf) T.2]
  exact (congrFun (bfsBurnInv_bfsBurnGraph _ hx_pf) j).symm

/-- In `bfsBurnGraph p` (for a parking function `p`), the neighbors of root `0` are precisely
`j.succ` with `p j = 0`. -/
theorem bfsBurnGraph_adj_zero_iff {n : ℕ} {p : Fin n → ℕ} (hpf : IsNatParkingFunction p)
    (j : Fin n) :
    (bfsBurnGraph p).Adj 0 j.succ ↔ p j = 0 := by
  rw [bfsBurnGraph_eq_graphOfParentMap p hpf, SimpleGraph.graphOfParentMap_adj]
  have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp only [hne, ne_eq, not_false_eq_true, true_and, bfsParentMap_zero, false_or]
  constructor
  · intro hpar
    have hoff : bfsOff p (n + 1) = n + 1 := (bfsOff_eq_succ_iff_isNatParkingFunction p).mpr hpf
    obtain ⟨hlt_n, _⟩ := (isNatParkingFunction_iff_exists_fin p).mp hpf
    have hlt : p j < bfsOff p (n + 1) := by have := hlt_n j; omega
    obtain ⟨d, r, hr, heq⟩ := exists_unique_level_of_lt_bfsOff p hlt
    rw [bfsParentMap_succ_eq p hpf hr j heq] at hpar
    have h0_mem : (0 : Fin (n + 1)) ∈ bfsQueue p d := hpar ▸ List.getElem_mem hr
    have h00 : (0 : Fin (n + 1)) ∈ bfsQueue p 0 := by simp [bfsQueue_zero]
    have hd0 : d = 0 := bfsQueue_disjoint p h0_mem h00
    subst hd0
    have hr0 : r = 0 := by rw [bfsQueue_zero] at hr; simp at hr; omega
    rw [heq, bfsOff_zero, hr0]
  · intro hp0
    have hlt0 : 0 < (bfsQueue p 0).length := by simp [bfsQueue_zero]
    rw [bfsParentMap_succ_eq p hpf hlt0 j (by simp [hp0, bfsOff_zero])]
    simp [bfsQueue_zero]

end Algorithm2

end Papers.arxiv_1806_04289
