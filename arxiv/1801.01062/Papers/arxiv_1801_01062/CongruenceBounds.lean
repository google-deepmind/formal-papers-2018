module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_01062.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Splice Identities, Congruence Covering, and Galois-Conjugate Evaluations for Parallel Addition

Two-block local-conversion splice identities, congruence-class covering modulo $\beta$ and
$\beta - 1$ in $\mathbb{Z}[\beta]$ when $\mathcal{A}[\beta] = \mathbb{Z}[\beta]$, and Galois
conjugate ring-homomorphism evaluations of polynomial and splice relations from Jan Legerský and
Milena Svobodová, *Construction of Algorithms for Parallel Addition* (`arXiv:1801.01062v2`,
Section 2.4), proved under standard Lean axioms.

## Main declarations

- **Finite-support range evaluation and two-block splice identity**:
  `evalSeq_eq_sum_range_of_support_lt`, `exists_constMap_and_splice`.
- **Congruence covering modulo $\beta$ and $\beta - 1$**:
  `coversMod_beta_and_sub_one_of_allowsParallelAddition`.
- **Galois-conjugate polynomial and real-part splice evaluations**:
  `exists_conjEval_of_mem_rootSet`, `real_splice_of_conjEval`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 2.4 (Theorem 2.4)**: `exists_constMap_and_splice`,
  `coversMod_beta_and_sub_one_of_allowsParallelAddition`, `exists_conjEval_of_mem_rootSet`,
  `real_splice_of_conjEval`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

public section

namespace Papers.arxiv_1801_01062

open scoped Pointwise

section SpliceIdentity

/-- If `u : ℤ → ℂ` vanishes outside `[0, M)`, then `Function.support u` is finite and
`evalSeq β u` equals `∑ j ∈ Finset.range M, u j * β ^ j`. -/
theorem evalSeq_eq_sum_range_of_support_lt {β : ℂ} {u : ℤ → ℂ} {M : ℕ}
    (hsupp : ∀ j : ℤ, (j < 0 ∨ (M : ℤ) ≤ j) → u j = 0) :
    (Function.support u).Finite ∧ evalSeq β u = ∑ j ∈ Finset.range M, u j * β ^ j := by
  have hs : Function.support u ⊆ (Finset.Ico (0 : ℤ) M : Set ℤ) := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Ico]; by_contra hnot; exact hj (hsupp j (by omega))
  refine ⟨(Finset.Ico (0 : ℤ) M).finite_toSet.subset hs, ?_⟩
  rw [evalSeq_eq_sum_of_finite_support hs]
  exact (Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨Int.natCast_nonneg i, by
      have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj.1⟩)
    (fun i _ ↦ by simp [zpow_natCast])).symm

private lemma sum_range_eq_of_support_Ico {β : ℂ} {A : Set ℂ} {r t N : ℕ}
    {φ : (ℤ → ℂ) → (ℤ → ℂ)} (hconv : IsDigitSetConversion β (A + A) A φ)
    {φ_loc : (Fin (r + t + 1) → ℂ) → ℂ} (hloc_zero : φ_loc (fun _ ↦ 0) = 0)
    (hloc_eq : ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ j : ℤ,
      φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)))
    {w : ℤ → ℂ} (hw : ∀ j, w j ∈ A + A)
    (hsupp : ∀ j : ℤ, (j < (t : ℤ) ∨ ((t + N : ℕ) : ℤ) ≤ j) → w j = 0) :
    ∑ k ∈ Finset.range N, w ((t + k : ℕ) : ℤ) * β ^ (t + k) =
      ∑ j ∈ Finset.range (N + (r + t)), φ w j * β ^ j := by
  have hw_lt : ∀ j : ℤ, (j < 0 ∨ ((t + N : ℕ) : ℤ) ≤ j) → w j = 0 :=
    fun j hj ↦ hsupp j (by omega)
  have hφ_lt : ∀ j : ℤ, (j < 0 ∨ ((N + (r + t) : ℕ) : ℤ) ≤ j) → φ w j = 0 := fun j hj ↦ by
    rw [hloc_eq w hw j]
    have hwin : (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)) = fun _ ↦ 0 := by
      ext i; exact hsupp _ (by have := i.2; push_cast at hj ⊢; omega)
    rw [hwin, hloc_zero]
  obtain ⟨hw_fin, hw_sum⟩ := evalSeq_eq_sum_range_of_support_lt hw_lt
  obtain ⟨_, hφ_sum⟩ := evalSeq_eq_sum_range_of_support_lt hφ_lt
  have heq : ∑ j ∈ Finset.range (t + N), w j * β ^ j =
      ∑ j ∈ Finset.range (N + (r + t)), φ w j * β ^ j := by
    rw [← hw_sum, ← hφ_sum]; exact (hconv.2.2.2 w hw hw_fin).2
  rw [Finset.sum_range_add] at heq
  have hzero : ∑ j ∈ Finset.range t, w j * β ^ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have := Finset.mem_range.mp hj; rw [hsupp j (Or.inl (by omega)), zero_mul]
  rw [hzero, zero_add] at heq
  exact (Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl).trans heq

private def twoBlockSeq (t K₁ K₂ : ℕ) (b₁ b₂ : ℂ) (j : ℤ) : ℂ :=
  if (t : ℤ) ≤ j ∧ j < ((t + K₁ : ℕ) : ℤ) then b₂
  else if ((t + K₁ : ℕ) : ℤ) ≤ j ∧ j < ((t + K₁ + K₂ : ℕ) : ℤ) then b₁ else 0

private lemma twoBlockSeq_eq_b₂ {t K₁ K₂ : ℕ} {b₁ b₂ : ℂ} {j : ℤ}
    (h1 : (t : ℤ) ≤ j) (h2 : j < ((t + K₁ : ℕ) : ℤ)) :
    twoBlockSeq t K₁ K₂ b₁ b₂ j = b₂ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

private lemma twoBlockSeq_eq_b₁ {t K₁ K₂ : ℕ} {b₁ b₂ : ℂ} {j : ℤ}
    (h1 : ((t + K₁ : ℕ) : ℤ) ≤ j) (h2 : j < ((t + K₁ + K₂ : ℕ) : ℤ)) :
    twoBlockSeq t K₁ K₂ b₁ b₂ j = b₁ :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr h1)).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h)

private lemma twoBlockSeq_eq_zero {t K₁ K₂ : ℕ} {b₁ b₂ : ℂ} {j : ℤ}
    (h : j < (t : ℤ) ∨ ((t + K₁ + K₂ : ℕ) : ℤ) ≤ j) :
    twoBlockSeq t K₁ K₂ b₁ b₂ j = 0 := by
  dsimp only [twoBlockSeq]; split_ifs with h1 h2
  · exfalso; push_cast at h1 h; omega
  · exfalso; push_cast at h2 h; omega
  · rfl

private lemma twoBlockSeq_sum_eq {β : ℂ} {A : Set ℂ} {r t : ℕ}
    {φ : (ℤ → ℂ) → (ℤ → ℂ)} (hconv : IsDigitSetConversion β (A + A) A φ)
    {φ_loc : (Fin (r + t + 1) → ℂ) → ℂ} (hloc_zero : φ_loc (fun _ ↦ 0) = 0)
    (hloc_eq : ∀ w : ℤ → ℂ, (∀ j, w j ∈ A + A) → ∀ j : ℤ,
      φ w j = φ_loc (fun i : Fin (r + t + 1) ↦ w (j + t - i.1)))
    {b₁ b₂ : ℂ} (hb₁ : b₁ ∈ A + A) (hb₂ : b₂ ∈ A + A) (d₁ d₂ : ℕ) :
    (∑ k ∈ Finset.range ((r + t) + d₁), b₂ * β ^ (t + k)) +
        β ^ ((r + t) + d₁) * ∑ k ∈ Finset.range ((r + t) + d₂), b₁ * β ^ (t + k) =
      (∑ j ∈ Finset.range (r + t), φ_loc (fun i ↦ if i.1 ≤ j then b₂ else 0) * β ^ j) +
        (∑ j ∈ Finset.range d₁, φ_loc (fun _ ↦ b₂) * β ^ ((r + t) + j)) +
        β ^ ((r + t) + d₁) * (∑ s ∈ Finset.range (r + t),
          φ_loc (fun i ↦ if i.1 ≤ s then b₁ else b₂) * β ^ s) +
        (∑ j ∈ Finset.range d₂, φ_loc (fun _ ↦ b₁) * β ^ ((r + t) + d₁ + (r + t) + j)) +
        β ^ ((r + t) + d₁ + (r + t) + d₂) * (∑ s ∈ Finset.range (r + t),
          φ_loc (fun i ↦ if s < i.1 then b₁ else 0) * β ^ s) := by
  classical
  let L := r + t; let K₁ := L + d₁; let K₂ := L + d₂
  let w := twoBlockSeq t K₁ K₂ b₁ b₂
  have h0AA : (0 : ℂ) ∈ A + A := hconv.2.1
  have hw_mem : ∀ j, w j ∈ A + A := fun j ↦ by
    dsimp only [w, twoBlockSeq]; split_ifs <;> assumption
  have hw_supp : ∀ j : ℤ, (j < (t : ℤ) ∨ ((t + (K₁ + K₂) : ℕ) : ℤ) ≤ j) → w j = 0 :=
    fun j hj ↦ twoBlockSeq_eq_zero (by push_cast at hj ⊢; omega)
  have hmain := sum_range_eq_of_support_Ico hconv hloc_zero hloc_eq hw_mem hw_supp
  have hlhs : ∑ k ∈ Finset.range (K₁ + K₂), w ((t + k : ℕ) : ℤ) * β ^ (t + k) =
      (∑ k ∈ Finset.range K₁, b₂ * β ^ (t + k)) +
        β ^ K₁ * ∑ k ∈ Finset.range K₂, b₁ * β ^ (t + k) := by
    rw [Finset.sum_range_add, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk; dsimp only [w]
      rw [twoBlockSeq_eq_b₂ (by push_cast; omega) (by push_cast; omega)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk; dsimp only [w]
      rw [twoBlockSeq_eq_b₁ (by push_cast; omega) (by push_cast; omega),
        show t + (K₁ + k) = K₁ + (t + k) by omega, pow_add]; ring
  have hrhs : ∑ j ∈ Finset.range (K₁ + K₂ + (r + t)), φ w j * β ^ j =
      (∑ j ∈ Finset.range L, φ w j * β ^ j) +
        (∑ j ∈ Finset.range d₁, φ w ((L + j : ℕ) : ℤ) * β ^ (L + j)) +
        (∑ s ∈ Finset.range L, φ w ((L + d₁ + s : ℕ) : ℤ) * β ^ (L + d₁ + s)) +
        (∑ j ∈ Finset.range d₂, φ w ((L + d₁ + L + j : ℕ) : ℤ) * β ^ (L + d₁ + L + j)) +
        (∑ s ∈ Finset.range L,
          φ w ((L + d₁ + L + d₂ + s : ℕ) : ℤ) * β ^ (L + d₁ + L + d₂ + s)) := by
    rw [show K₁ + K₂ + (r + t) = L + d₁ + L + d₂ + L by dsimp [L, K₁, K₂]; omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  rw [hlhs, hrhs] at hmain; refine hmain.trans ?_
  have hp1 : ∑ j ∈ Finset.range L, φ w j * β ^ j =
      ∑ j ∈ Finset.range L, φ_loc (fun i ↦ if i.1 ≤ j then b₂ else 0) * β ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj; rw [hloc_eq w hw_mem j]; congr 1; congr 1; ext i
    by_cases hij : i.1 ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact twoBlockSeq_eq_b₂ (by omega) (by dsimp [L, K₁] at hj' ⊢; omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact twoBlockSeq_eq_zero (Or.inl (by omega))
  have hp2 : ∑ j ∈ Finset.range d₁, φ w ((L + j : ℕ) : ℤ) * β ^ (L + j) =
      ∑ j ∈ Finset.range d₁, φ_loc (fun _ ↦ b₂) * β ^ (L + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj; rw [hloc_eq w hw_mem _]; congr 1; congr 1; ext i
    exact twoBlockSeq_eq_b₂ (by have := i.2; dsimp [L]; omega)
      (by dsimp [L, K₁] at hj' ⊢; omega)
  have hp3 : ∑ s ∈ Finset.range L, φ w ((L + d₁ + s : ℕ) : ℤ) * β ^ (L + d₁ + s) =
      β ^ (L + d₁) * ∑ s ∈ Finset.range L,
        φ_loc (fun i ↦ if i.1 ≤ s then b₁ else b₂) * β ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_range.mp hs; rw [hloc_eq w hw_mem _, pow_add]
    have hwin : (fun i : Fin (r + t + 1) ↦ w (((L + d₁ + s : ℕ) : ℤ) + t - i.1)) =
        fun i ↦ if i.1 ≤ s then b₁ else b₂ := by
      ext i; by_cases his : i.1 ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd his h]
        exact twoBlockSeq_eq_b₁ (by dsimp [L, K₁]; omega)
          (by have := i.2; dsimp [L, K₁, K₂] at hs' ⊢; omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h his]
        exact twoBlockSeq_eq_b₂ (by have := i.2; dsimp [L, K₁] at hs' ⊢; omega)
          (by dsimp [L, K₁]; omega)
    rw [hwin]; ring
  have hp4 : ∑ j ∈ Finset.range d₂, φ w ((L + d₁ + L + j : ℕ) : ℤ) * β ^ (L + d₁ + L + j) =
      ∑ j ∈ Finset.range d₂, φ_loc (fun _ ↦ b₁) * β ^ (L + d₁ + L + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj; rw [hloc_eq w hw_mem _]; congr 1; congr 1; ext i
    exact twoBlockSeq_eq_b₁ (by have := i.2; dsimp [L, K₁]; omega)
      (by dsimp [L, K₁, K₂] at hj' ⊢; omega)
  have hp5 : ∑ s ∈ Finset.range L,
        φ w ((L + d₁ + L + d₂ + s : ℕ) : ℤ) * β ^ (L + d₁ + L + d₂ + s) =
      β ^ (L + d₁ + L + d₂) * ∑ s ∈ Finset.range L,
        φ_loc (fun i ↦ if s < i.1 then b₁ else 0) * β ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_range.mp hs; rw [hloc_eq w hw_mem _, pow_add]
    have hwin : (fun i : Fin (r + t + 1) ↦ w (((L + d₁ + L + d₂ + s : ℕ) : ℤ) + t - i.1)) =
        fun i ↦ if s < i.1 then b₁ else 0 := by
      ext i; by_cases hsi : s < i.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsi h]
        exact twoBlockSeq_eq_b₁ (by have := i.2; dsimp [L, K₁, K₂] at hs' ⊢; omega)
          (by dsimp [L, K₁, K₂]; omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi]
        exact twoBlockSeq_eq_zero (Or.inr (by dsimp [L, K₁, K₂]; omega))
    rw [hwin]; ring
  rw [hp1, hp2, hp3, hp4, hp5]

/-- From a parallel addition algorithm on `(β, A)` with local window parameters `(r, t)`, extracts
the constant-window digit map `f : ℂ → ℂ` and transition-window digit map
`c_mid : ℂ → ℂ → ℕ → ℂ` valued in `A`, proving congruence of `b` and `f b` modulo `β - 1` on
`A + A` whenever `A ⊆ ℤ[β]` together with the two-block splice identity whenever `β ≠ 0`. -/
theorem exists_constMap_and_splice {β : ℂ} {A : Set ℂ} (hpar : AllowsParallelAddition β A) :
    ∃ (r t : ℕ) (f : ℂ → ℂ) (c_mid : ℂ → ℂ → ℕ → ℂ),
      (0 : ℂ) ∈ A ∧ (∀ b ∈ A + A, f b ∈ A) ∧
      (∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A, ∀ s, c_mid b₁ b₂ s ∈ A) ∧
      (A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) → ∀ b ∈ A + A,
        ∃ q ∈ Algebra.adjoin ℤ ({β} : Set ℂ), b = f b + (β - 1) * q) ∧
      (β ≠ 0 → ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
        (b₂ - b₁) * β ^ t = f b₂ - f b₁ * β ^ (r + t) +
          (β - 1) * ∑ s ∈ Finset.range (r + t), c_mid b₁ b₂ s * β ^ s) := by
  classical
  obtain ⟨φ, hconv, _, r, t, _, φ_loc, hloc_mem, hloc_eq⟩ := hpar
  have ⟨h0A, h0AA, _, hφ_conv⟩ := hconv
  have hloc_zero : φ_loc (fun _ ↦ 0) = 0 :=
    (isLocalWith_zero_Window h0AA hloc_eq (hφ_conv 0 (fun _ ↦ h0AA) (by simp)).1).1
  let f : ℂ → ℂ := fun b ↦ φ_loc (fun _ ↦ b)
  let c_mid : ℂ → ℂ → ℕ → ℂ := fun b₁ b₂ s ↦ φ_loc (fun i ↦ if i.1 ≤ s then b₁ else b₂)
  have hf_mem : ∀ b ∈ A + A, f b ∈ A := fun b hb ↦ hloc_mem _ fun _ ↦ hb
  have hcmid_mem : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A, ∀ s, c_mid b₁ b₂ s ∈ A :=
    fun b₁ hb₁ b₂ hb₂ s ↦ hloc_mem _ fun _ ↦ by split_ifs <;> assumption
  have hboth : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
      (b₁ * β ^ (t + (r + t) + (r + t)) = f b₁ * β ^ ((r + t) + (r + t)) +
        (β - 1) * β ^ ((r + t) + (r + t)) *
          ∑ s ∈ Finset.range (r + t), φ_loc (fun i ↦ if s < i.1 then b₁ else 0) * β ^ s) ∧
      (β ^ (r + t) * ((b₂ - b₁) * β ^ t) = β ^ (r + t) * (f b₂ - f b₁ * β ^ (r + t) +
        (β - 1) * ∑ s ∈ Finset.range (r + t), c_mid b₁ b₂ s * β ^ s)) := by
    intro b₁ hb₁ b₂ hb₂
    let L := r + t
    have h00 := twoBlockSeq_sum_eq hconv hloc_zero hloc_eq hb₁ hb₂ 0 0
    have h01 := twoBlockSeq_sum_eq hconv hloc_zero hloc_eq hb₁ hb₂ 0 1
    have h10 := twoBlockSeq_sum_eq hconv hloc_zero hloc_eq hb₁ hb₂ 1 0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.range_one,
      Finset.sum_singleton, Finset.sum_range_succ] at h00 h01 h10
    let S₁ := ∑ k ∈ Finset.range L, b₁ * β ^ (t + k)
    let P_top := ∑ s ∈ Finset.range L, φ_loc (fun i ↦ if s < i.1 then b₁ else 0) * β ^ s
    let P_mid := ∑ s ∈ Finset.range L, c_mid b₁ b₂ s * β ^ s
    have heqA : b₁ * β ^ (t + L + L) = f b₁ * β ^ (L + L) + (β - 1) * β ^ (L + L) * P_top := by
      have hdiff : β ^ L * (b₁ * β ^ (t + L)) =
          f b₁ * β ^ (L + L) + β ^ (L + L + 1) * P_top - β ^ (L + L) * P_top := by
        dsimp only [f, P_top, L] at h00 h01 ⊢; linear_combination h01 - h00
      rw [show β ^ L * (b₁ * β ^ (t + L)) = b₁ * β ^ (t + L + L) by
          rw [pow_add β (t + L) L, pow_add β t L]; ring, pow_succ β (L + L)] at hdiff
      linear_combination hdiff
    refine ⟨heqA, ?_⟩
    have hgeom : S₁ * (β - 1) = b₁ * β ^ t * (β ^ L - 1) := by
      have hS₁ : S₁ = b₁ * β ^ t * ∑ k ∈ Finset.range L, β ^ k := by
        dsimp only [S₁]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      rw [hS₁, mul_assoc, geom_sum_mul]
    have hdiffB : b₂ * β ^ (t + L) + (β ^ (L + 1) - β ^ L) * S₁ = f b₂ * β ^ L +
        (β ^ (L + 1) - β ^ L) * P_mid + (β ^ (L + 1 + L) - β ^ (L + L)) * P_top := by
      dsimp only [f, S₁, P_mid, P_top, c_mid, L] at h00 h10 ⊢; linear_combination h10 - h00
    rw [show b₂ * β ^ (t + L) = b₂ * β ^ t * β ^ L by rw [pow_add]; ring, pow_succ β L,
      show L + 1 + L = L + L + 1 by omega, pow_succ β (L + L)] at hdiffB
    rw [show b₁ * β ^ (t + L + L) = b₁ * β ^ t * β ^ L * β ^ L by
        rw [pow_add β (t + L) L, pow_add β t L]; ring, pow_add β L L] at heqA
    dsimp only [L, P_mid] at hdiffB heqA hgeom ⊢
    linear_combination hdiffB - heqA - β ^ (r + t) * hgeom
  refine ⟨r, t, f, c_mid, h0A, hf_mem, hcmid_mem, ?_,
    fun hβ0 b₁ hb₁ b₂ hb₂ ↦ mul_left_cancel₀ (pow_ne_zero (r + t) hβ0) (hboth b₁ hb₁ b₂ hb₂).2⟩
  intro hA_sub b hb
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  have hβR : β ∈ Rℤ := Algebra.self_mem_adjoin_singleton ℤ β
  have hbR : b ∈ Rℤ := by
    rcases hb with ⟨x, hx, y, hy, rfl⟩; exact Rℤ.add_mem (hA_sub hx) (hA_sub hy)
  let L := r + t
  let P_top := ∑ s ∈ Finset.range L, φ_loc (fun i ↦ if s < i.1 then b else 0) * β ^ s
  have hPtopR : P_top ∈ Rℤ := Rℤ.sum_mem fun s _ ↦ Rℤ.mul_mem
    (hA_sub (hloc_mem _ fun _ ↦ by split_ifs; exacts [hb, h0AA])) (Rℤ.pow_mem hβR s)
  let q := -(b * ∑ k ∈ Finset.range (t + L + L), β ^ k) +
    f b * (∑ k ∈ Finset.range (L + L), β ^ k) + β ^ (L + L) * P_top
  refine ⟨q, Rℤ.add_mem (Rℤ.add_mem
    (Rℤ.neg_mem (Rℤ.mul_mem hbR (Rℤ.sum_mem fun k _ ↦ Rℤ.pow_mem hβR k)))
    (Rℤ.mul_mem (hA_sub (hf_mem b hb)) (Rℤ.sum_mem fun k _ ↦ Rℤ.pow_mem hβR k)))
    (Rℤ.mul_mem (Rℤ.pow_mem hβR (L + L)) hPtopR), ?_⟩
  have heqA := (hboth b hb b hb).1
  have hg1 := geom_sum_mul β (t + L + L); have hg2 := geom_sum_mul β (L + L)
  dsimp only [q, L, P_top] at heqA hg1 hg2 ⊢
  linear_combination heqA + b * hg1 - f b * hg2

end SpliceIdentity

section CongruenceCovering

/-- If a numeration system `(β, A)` with `A[β] = ℤ[β]` allows parallel addition, then `A` covers
every congruence class modulo `β` and modulo `β - 1` in `ℤ[β]`. -/
theorem coversMod_beta_and_sub_one_of_allowsParallelAddition {β : ℂ} {A : Set ℂ}
    (hspan : polyRepSet β A = (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (hpar : AllowsParallelAddition β A) :
    CoversMod β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A ∧
      CoversMod (β - 1) (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A := by
  have hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) :=
    fun a ha ↦ hspan ▸ ⟨0, fun _ ↦ a, fun _ _ ↦ ha, by simp⟩
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  have hβR : β ∈ Rℤ := Algebra.self_mem_adjoin_singleton ℤ β
  constructor
  · intro x hx
    have hx' : x ∈ polyRepSet β A := by rw [hspan]; exact hx
    obtain ⟨N, a, ha, rfl⟩ := hx'
    refine ⟨a 0, ha 0 (Nat.zero_le N), ∑ i ∈ Finset.range N, a (i + 1) * β ^ i,
      Rℤ.sum_mem fun i hi ↦ Rℤ.mul_mem
        (hA_sub (ha (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))) (Rℤ.pow_mem hβR i), ?_⟩
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  · obtain ⟨_, _, f, _, _, hf_mem, _, hmod1, _⟩ := exists_constMap_and_splice hpar
    have hind : ∀ (N : ℕ) (a : ℕ → ℂ), (∀ i ≤ N, a i ∈ A) →
        ∃ c ∈ A, ∃ q ∈ Rℤ, ∑ i ∈ Finset.range (N + 1), a i * β ^ i = c + (β - 1) * q := by
      intro N a ha; induction N with
      | zero => exact ⟨a 0, ha 0 le_rfl, 0, Rℤ.zero_mem, by simp⟩
      | succ N ih =>
        obtain ⟨c, hcA, q, hqR, ih_eq⟩ := ih fun i hi ↦ ha i (Nat.le_succ_of_le hi)
        have haN : a (N + 1) ∈ A := ha (N + 1) le_rfl
        have hsumA : c + a (N + 1) ∈ A + A := Set.add_mem_add hcA haN
        obtain ⟨q', hq'R, hcq⟩ := hmod1 hA_sub (c + a (N + 1)) hsumA
        let gN := ∑ k ∈ Finset.range (N + 1), β ^ k
        refine ⟨f (c + a (N + 1)), hf_mem _ hsumA, q + q' + a (N + 1) * gN,
          Rℤ.add_mem (Rℤ.add_mem hqR hq'R)
            (Rℤ.mul_mem (hA_sub haN) (Rℤ.sum_mem fun k _ ↦ Rℤ.pow_mem hβR k)), ?_⟩
        rw [Finset.sum_range_succ, ih_eq]
        have hgeom : gN * (β - 1) = β ^ (N + 1) - 1 := geom_sum_mul β (N + 1)
        linear_combination hcq - a (N + 1) * hgeom
    intro x hx
    have hx' : x ∈ polyRepSet β A := by rw [hspan]; exact hx
    obtain ⟨N, a, ha, rfl⟩ := hx'
    exact hind N a ha

/-- If `β` and `A` lie inside a subring `R ⊆ ℂ` and `(β, A)` allows parallel addition, then every
element `b ∈ A + A` is congruent to some `a ∈ A` modulo `β - 1` inside `R`. -/
theorem exists_mod_sub_one_of_allowsParallelAddition_of_subset {β : ℂ} {R : Subring ℂ} {A : Set ℂ}
    (hβR : β ∈ R) (hA_sub : A ⊆ (R : Set ℂ)) (hpar : AllowsParallelAddition β A) :
    ∀ b ∈ A + A, ∃ a ∈ A, ∃ q ∈ R, b = a + (β - 1) * q := by
  classical
  obtain ⟨φ, hconv, _, r, t, _, φ_loc, hloc_mem, hloc_eq⟩ := hpar
  have ⟨_, h0AA, _, hφ_conv⟩ := hconv
  have hloc_zero : φ_loc (fun _ ↦ 0) = 0 :=
    (isLocalWith_zero_Window h0AA hloc_eq (hφ_conv 0 (fun _ ↦ h0AA) (by simp)).1).1
  intro b hb
  have hbR : b ∈ R := by
    rcases hb with ⟨x, hx, y, hy, rfl⟩; exact R.add_mem (hA_sub hx) (hA_sub hy)
  let L := r + t
  have h00 := twoBlockSeq_sum_eq hconv hloc_zero hloc_eq hb hb 0 0
  have h01 := twoBlockSeq_sum_eq hconv hloc_zero hloc_eq hb hb 0 1
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, Finset.range_one,
    Finset.sum_singleton, Finset.sum_range_succ] at h00 h01
  let P_top := ∑ s ∈ Finset.range L, φ_loc (fun i ↦ if s < i.1 then b else 0) * β ^ s
  have hPtopR : P_top ∈ R := R.sum_mem fun s _ ↦ R.mul_mem
    (hA_sub (hloc_mem _ fun _ ↦ by split_ifs; exacts [hb, h0AA])) (R.pow_mem hβR s)
  let a := φ_loc (fun _ ↦ b)
  have heqA : b * β ^ (t + L + L) = a * β ^ (L + L) + (β - 1) * β ^ (L + L) * P_top := by
    have hdiff : β ^ L * (b * β ^ (t + L)) =
        a * β ^ (L + L) + β ^ (L + L + 1) * P_top - β ^ (L + L) * P_top := by
      dsimp only [a, P_top, L] at h00 h01 ⊢; linear_combination h01 - h00
    rw [show β ^ L * (b * β ^ (t + L)) = b * β ^ (t + L + L) by
        rw [pow_add β (t + L) L, pow_add β t L]; ring, pow_succ β (L + L)] at hdiff
    linear_combination hdiff
  let q := -(b * ∑ k ∈ Finset.range (t + L + L), β ^ k) +
    a * (∑ k ∈ Finset.range (L + L), β ^ k) + β ^ (L + L) * P_top
  refine ⟨a, hloc_mem _ fun _ ↦ hb, q, R.add_mem (R.add_mem
    (R.neg_mem (R.mul_mem hbR (R.sum_mem fun k _ ↦ R.pow_mem hβR k)))
    (R.mul_mem (hA_sub (hloc_mem _ fun _ ↦ hb)) (R.sum_mem fun k _ ↦ R.pow_mem hβR k)))
    (R.mul_mem (R.pow_mem hβR (L + L)) hPtopR), ?_⟩
  have hg1 := geom_sum_mul β (t + L + L); have hg2 := geom_sum_mul β (L + L)
  dsimp only [q, L, P_top] at heqA hg1 hg2 ⊢
  linear_combination heqA + b * hg1 - a * hg2

end CongruenceCovering

section ConjugateEmbeddings

/-- For an algebraic integer `β : ℂ` and any Galois conjugate `γ ∈ (minpoly ℚ β).rootSet ℂ`,
constructs an evaluation map `σ : ℂ → ℂ` extending the ring homomorphism `ℤ[β] →+* ℂ` sending
`β ↦ γ`, fixing integer casts, preserving addition and polynomial combinations on `ℤ[β]`, and
transporting the two-block splice identity from `β` to `γ`. -/
theorem exists_conjEval_of_mem_rootSet {β γ : ℂ} (hβ_int : IsIntegral ℤ β)
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) :
    ∃ σ : ℂ → ℂ,
      (∀ k : ℤ, σ (k : ℂ) = (k : ℂ)) ∧
      (∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℂ), ∀ y ∈ Algebra.adjoin ℤ ({β} : Set ℂ),
        σ (x + y) = σ x + σ y) ∧
      (∀ (N : ℕ) (a : ℕ → ℂ), (∀ i ≤ N, a i ∈ Algebra.adjoin ℤ ({β} : Set ℂ)) →
        σ (∑ i ∈ Finset.range (N + 1), a i * β ^ i) =
          ∑ i ∈ Finset.range (N + 1), σ (a i) * γ ^ i) ∧
      (∀ {A : Set ℂ} {r t : ℕ} {f : ℂ → ℂ} {c_mid : ℂ → ℂ → ℕ → ℂ},
        A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) →
        (∀ b ∈ A + A, f b ∈ A) →
        (∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A, ∀ s, c_mid b₁ b₂ s ∈ A) →
        (∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
          (b₂ - b₁) * β ^ t = f b₂ - f b₁ * β ^ (r + t) +
            (β - 1) * ∑ s ∈ Finset.range (r + t), c_mid b₁ b₂ s * β ^ s) →
        ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
          (σ b₂ - σ b₁) * γ ^ t = σ (f b₂) - σ (f b₁) * γ ^ (r + t) +
            (γ - 1) * ∑ s ∈ Finset.range (r + t), σ (c_mid b₁ b₂ s) * γ ^ s) := by
  classical
  let Rℤ := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : Rℤ := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ_int.tower_top
  have hRK : Rℤ ≤ K.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ β))
  let toK : Rℤ →+* K :=
    { toFun := fun z ↦ ⟨z.1, hRK z.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let xβ : K := toK βs
  have hmin : minpoly ℚ xβ = minpoly ℚ β :=
    (minpoly.algHom_eq K.val Subtype.val_injective xβ).symm
  rw [← hmin, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ xβ] at hγ
  obtain ⟨ψ, rfl⟩ := hγ
  let σ₀ : Rℤ →+* ℂ := ψ.toRingHom.comp toK
  have hσβ : σ₀ βs = ψ xβ := rfl
  let σ : ℂ → ℂ := fun x ↦ if hx : x ∈ Rℤ then σ₀ ⟨x, hx⟩ else 0
  have hσ_eq : ∀ x (hx : x ∈ Rℤ), σ x = σ₀ ⟨x, hx⟩ := fun x hx ↦ by
    dsimp only [σ]; split_ifs; rfl
  refine ⟨σ, fun k ↦ ?_, fun x hx y hy ↦ ?_, fun N a ha ↦ ?_,
    fun {A r t f c_mid} hA_sub hf_mem hcmid_mem hsplice b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · rw [hσ_eq (k : ℂ) (Rℤ.intCast_mem k)]
    have hk : (⟨(k : ℂ), Rℤ.intCast_mem k⟩ : Rℤ) = (k : Rℤ) := Subtype.ext (by simp)
    rw [hk, map_intCast]
  · rw [hσ_eq _ (Rℤ.add_mem hx hy), hσ_eq x hx, hσ_eq y hy, ← map_add]; rfl
  · let b : ℕ → Rℤ := fun i ↦ if hi : i ≤ N then ⟨a i, ha i hi⟩ else 0
    have hsumR : ∑ i ∈ Finset.range (N + 1), a i * β ^ i ∈ Rℤ := Rℤ.sum_mem fun i hi ↦
      Rℤ.mul_mem (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Rℤ.pow_mem βs.2 i)
    have hsub : (⟨∑ i ∈ Finset.range (N + 1), a i * β ^ i, hsumR⟩ : Rℤ) =
        ∑ i ∈ Finset.range (N + 1), b i * βs ^ i := by
      apply Subtype.ext; push_cast [βs]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hb : b i = ⟨a i, ha i hi'⟩ := by dsimp only [b]; split_ifs; rfl
      rw [hb]
    rw [hσ_eq _ hsumR, hsub, map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hb : b i = ⟨a i, ha i hi'⟩ := by dsimp only [b]; split_ifs; rfl
    rw [map_mul, map_pow, hσβ, hb, hσ_eq (a i) (ha i hi')]
  · have hb₁R : b₁ ∈ Rℤ := by
      rcases hb₁ with ⟨x, hx, y, hy, rfl⟩; exact Rℤ.add_mem (hA_sub hx) (hA_sub hy)
    have hb₂R : b₂ ∈ Rℤ := by
      rcases hb₂ with ⟨x, hx, y, hy, rfl⟩; exact Rℤ.add_mem (hA_sub hx) (hA_sub hy)
    have heqR : ((⟨b₂, hb₂R⟩ : Rℤ) - ⟨b₁, hb₁R⟩) * βs ^ t =
        ⟨f b₂, hA_sub (hf_mem b₂ hb₂)⟩ - ⟨f b₁, hA_sub (hf_mem b₁ hb₁)⟩ * βs ^ (r + t) +
          (βs - 1) * ∑ s ∈ Finset.range (r + t),
            ⟨c_mid b₁ b₂ s, hA_sub (hcmid_mem b₁ hb₁ b₂ hb₂ s)⟩ * βs ^ s := by
      apply Subtype.ext; push_cast [βs]; exact hsplice b₁ hb₁ b₂ hb₂
    have h := congrArg σ₀ heqR
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_sum, hσβ] at h
    rw [hσ_eq b₂ hb₂R, hσ_eq b₁ hb₁R, hσ_eq _ (hA_sub (hf_mem b₂ hb₂)),
      hσ_eq _ (hA_sub (hf_mem b₁ hb₁))]
    refine h.trans ?_
    congr 2
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [hσ_eq _ (hA_sub (hcmid_mem b₁ hb₁ b₂ hb₂ s))]

/-- Taking real parts across a complex Galois-conjugate splice identity at a real conjugate
`γ : ℝ` yields the corresponding real splice identity for `x ↦ (σ x).re`. -/
theorem real_splice_of_conjEval {A : Set ℂ} {r t : ℕ} {f : ℂ → ℂ} {c_mid : ℂ → ℂ → ℕ → ℂ}
    {σ : ℂ → ℂ} {γ : ℝ}
    (h : ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
      (σ b₂ - σ b₁) * (γ : ℂ) ^ t = σ (f b₂) - σ (f b₁) * (γ : ℂ) ^ (r + t) +
        ((γ : ℂ) - 1) * ∑ s ∈ Finset.range (r + t), σ (c_mid b₁ b₂ s) * (γ : ℂ) ^ s) :
    ∀ b₁ ∈ A + A, ∀ b₂ ∈ A + A,
      ((σ b₂).re - (σ b₁).re) * γ ^ t = (σ (f b₂)).re - (σ (f b₁)).re * γ ^ (r + t) +
        (γ - 1) * ∑ s ∈ Finset.range (r + t), (σ (c_mid b₁ b₂ s)).re * γ ^ s := by
  intro b₁ hb₁ b₂ hb₂
  have hre := congrArg Complex.re (h b₁ hb₁ b₂ hb₂)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum, mul_zero, sub_zero, zero_mul] at hre
  exact hre

end ConjugateEmbeddings

end Papers.arxiv_1801_01062
