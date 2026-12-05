module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A doubling construction for
   Williamson matrices", arXiv:1803.01480v1, https://arxiv.org/abs/1803.01480. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Williamson

import Mathlib.Tactic.Ring

/-!
# Sequence Operations, Correlation Identities, and Interleaved Symmetry

This module formalizes the three sequence operations of Section 2.2 of
Curtis Bright, *"A doubling construction for Williamson matrices"* (`arXiv:1803.01480v1`),
together with their periodic correlation laws and symmetry characterizations on top of
`Combinatorics.IsBinarySeq`, `Combinatorics.IsSymmetricSeq`, `Combinatorics.periodicCrossCorrNat`,
and `Combinatorics.periodicAutoCorrNat`:

1. **Sequence operations (`cycShift`, `interleave`, `oddShift`, `literalOddShift`)**:
   negation `-A`, cyclic shift `(a_k, a_{k+1}, ..., a_{k-1})` modulo `n`, perfect-shuffle
   interleaving `A ⧰ B = (a_0, b_0, a_1, b_1, ..., a_{n-1}, b_{n-1})`, the repaired odd-order
   shift `oddShift A = cycShift A ((n + 1) / 2)` (equivalently right-shifting by `(n - 1) / 2`),
   and the literal source shift `literalOddShift A = cycShift A ((n - 1) / 2)`.
2. **Correlation identities (Section 2.2 & Section 3 proof)**:
   - `periodicAutoCorrNat (-A) s = periodicAutoCorrNat A s`,
   - `periodicAutoCorrNat (cycShift A r) s = periodicAutoCorrNat A s`,
   - `periodicAutoCorrNat (interleave A B) s` in terms of `periodicAutoCorrNat` (when `Even s`)
     and `periodicCrossCorrNat` (when `Odd s`),
   - `periodicAutoCorrNat (interleave (-X) Y) s = -periodicAutoCorrNat (interleave X Y) s` for
     `Odd s`.
3. **Symmetry characterizations (Section 3 proof)**:
   `IsSymmetricSeq (interleave X Y) ↔ IsSymmetricSeq X ∧ IsReversedSymm Y`, together with
   `isReversedSymm_oddShift` showing that `oddShift Y` satisfies `y_k = y_{n - 1 - k}` whenever
   `n` is odd and `Y` is symmetric.

## Source correspondence

- `williamson-doubling.tex`:
  - Section 2.2 (lines 89–108): `cycShift`, `interleave`, `oddShift`, `literalOddShift`,
    `periodicAutoCorrNat_cycShift`, `periodicAutoCorrNat_oddShift`,
    `periodicAutoCorrNat_interleave_even`, `periodicAutoCorrNat_interleave_odd`,
    `periodicAutoCorrNat_interleave_eq`.
  - Section 3 proof (lines 121–137): `interleave_isBinarySeq`, `IsReversedSymm`,
    `isSymmetricSeq_interleave_iff`, `isReversedSymm_oddShift`,
    `periodicAutoCorrNat_interleave_neg_left_of_odd`.

## Formalization Notes

In Section 2.2 (lines 102–103) of `arXiv:1803.01480v1`, the odd-order shift `A'` is written as
shifting `A` left by `(n - 1) / 2` (`literalOddShift`), which fails to satisfy
`y_k = y_{n - 1 - k}` for non-constant symmetric sequences of odd order `n ≥ 3`. The repaired
operation `oddShift` shifts left by `(n + 1) / 2` (equivalently right by `(n - 1) / 2`).
-/

@[expose] public section

namespace Papers.arxiv_1803_01480

open Matrix Combinatorics PaperLib.Combinatorics

/-! ### 1. Sequence Operations -/

section SequenceOps

variable {n : ℕ} {R : Type*}

/-- Cyclic left shift of a length-`n` sequence `A : Fin n → R` by offset `k : ℕ`:
`(cycShift A k) i = A ((i + k) % n)`. -/
def cycShift (A : Fin n → R) (k : ℕ) : Fin n → R :=
  fun i ↦ A ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Definitional equality for `cycShift`. -/
lemma cycShift_def (A : Fin n → R) (k : ℕ) :
    cycShift A k =
      fun i ↦ A ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ :=
  rfl

/-- Evaluation of `cycShift` at `i : Fin n`. -/
@[simp]
theorem cycShift_apply (A : Fin n → R) (k : ℕ) (i : Fin n) :
    cycShift A k i =
      A ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ :=
  rfl

/-- Cyclic shift by `0` is the identity. -/
@[simp]
theorem cycShift_zero (A : Fin n → R) : cycShift A 0 = A := by
  ext i
  simp [cycShift_apply, Nat.mod_eq_of_lt i.isLt]

/-- Composing two cyclic shifts adds their offsets. -/
theorem cycShift_cycShift (A : Fin n → R) (k₁ k₂ : ℕ) :
    cycShift (cycShift A k₁) k₂ = cycShift A (k₁ + k₂) := by
  ext i
  simp only [cycShift_apply]
  congr 1
  ext
  dsimp only
  calc
    ((i.val + k₂) % n + k₁) % n = (i.val + k₂ + k₁) % n := Nat.mod_add_mod _ _ _
    _ = (i.val + (k₁ + k₂)) % n := by rw [add_assoc, add_comm k₂ k₁]

/-- Cyclic shift commutes with pointwise negation. -/
@[simp]
theorem cycShift_neg [Neg R] (A : Fin n → R) (k : ℕ) :
    cycShift (-A) k = -cycShift A k :=
  rfl

/-- Cyclic shifts preserve the binary (`±1`-valued) property. -/
theorem cycShift_isBinarySeq [One R] [Neg R] {A : Fin n → R} (hA : IsBinarySeq A) (k : ℕ) :
    IsBinarySeq (cycShift A k) := fun i ↦
  hA ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Perfect-shuffle interleaving of two length-`n` sequences `A, B : Fin n → R`, producing
`(a_0, b_0, a_1, b_1, ..., a_{n-1}, b_{n-1}) : Fin (2 * n) → R`. -/
def interleave (A B : Fin n → R) : Fin (2 * n) → R :=
  fun j ↦ if j.val % 2 = 0 then A ⟨j.val / 2, by omega⟩ else B ⟨j.val / 2, by omega⟩

/-- Definitional equality for `interleave`. -/
lemma interleave_def (A B : Fin n → R) :
    interleave A B =
      fun j ↦ if j.val % 2 = 0 then A ⟨j.val / 2, by omega⟩ else B ⟨j.val / 2, by omega⟩ :=
  rfl

/-- Evaluation of `interleave A B` at an even natural index `2 * k`. -/
@[simp]
theorem interleave_two_mul_nat (A B : Fin n → R) (k : ℕ) (hk : 2 * k < 2 * n) :
    interleave A B ⟨2 * k, hk⟩ = A ⟨k, by omega⟩ := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [interleave_def]
  dsimp only
  simp only [hmod, ↓reduceIte, hdiv]

/-- Evaluation of `interleave A B` at an odd natural index `2 * k + 1`. -/
@[simp]
theorem interleave_two_mul_add_one_nat (A B : Fin n → R) (k : ℕ) (hk : 2 * k + 1 < 2 * n) :
    interleave A B ⟨2 * k + 1, hk⟩ = B ⟨k, by omega⟩ := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [interleave_def]
  dsimp only
  simp only [hmod, ↓reduceIte, hdiv]

/-- Evaluation of `interleave A B` at an even index `2 * k`. -/
theorem interleave_two_mul (A B : Fin n → R) (k : Fin n) :
    interleave A B ⟨2 * k.val, by omega⟩ = A k :=
  interleave_two_mul_nat A B k.val (by omega)

/-- Evaluation of `interleave A B` at an odd index `2 * k + 1`. -/
theorem interleave_two_mul_add_one (A B : Fin n → R) (k : Fin n) :
    interleave A B ⟨2 * k.val + 1, by omega⟩ = B k :=
  interleave_two_mul_add_one_nat A B k.val (by omega)

/-- Interleaving preserves the binary (`±1`-valued) property. -/
theorem interleave_isBinarySeq [One R] [Neg R] {A B : Fin n → R}
    (hA : IsBinarySeq A) (hB : IsBinarySeq B) : IsBinarySeq (interleave A B) := by
  intro j
  rw [interleave_def]
  dsimp only
  split_ifs
  · exact hA _
  · exact hB _

/-- Repaired odd-order shift `oddShift A`: cyclic left shift by `(n + 1) / 2` (equivalently
cyclic right shift by `(n - 1) / 2`), mapping `a_0` to the center index `(n - 1) / 2` when `n` is
odd. -/
def oddShift (A : Fin n → R) : Fin n → R :=
  cycShift A ((n + 1) / 2)

/-- Definitional equality for `oddShift`. -/
lemma oddShift_def (A : Fin n → R) : oddShift A = cycShift A ((n + 1) / 2) :=
  rfl

/-- Repaired `oddShift` agrees with cyclic right shift by `(n - 1) / 2` when `n` is odd. -/
theorem oddShift_apply_eq_sub (hn : Odd n) (A : Fin n → R) (k : Fin n) :
    oddShift A k = A (k - ⟨(n - 1) / 2, by rcases hn with ⟨m, rfl⟩; omega⟩) := by
  rcases hn with ⟨m, rfl⟩
  rw [oddShift_def, cycShift_apply]
  congr 1
  have hsub : (⟨(2 * m + 1 - 1) / 2, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hsub]
  ext
  dsimp only
  rw [Fin.val_sub]
  dsimp only
  have hm1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hm1]
  congr 1
  omega

/-- Repaired `oddShift` preserves the binary (`±1`-valued) property. -/
theorem oddShift_isBinarySeq [One R] [Neg R] {A : Fin n → R} (hA : IsBinarySeq A) :
    IsBinarySeq (oddShift A) :=
  cycShift_isBinarySeq hA _

/-- Cyclic left shift by `(n - 1) / 2`, corresponding to the literal offset written in the
source preprint before correcting `(n - 1) / 2` to `(n + 1) / 2`. -/
def literalOddShift (A : Fin n → R) : Fin n → R :=
  cycShift A ((n - 1) / 2)

/-- Definitional equality for `literalOddShift`. -/
lemma literalOddShift_def (A : Fin n → R) : literalOddShift A = cycShift A ((n - 1) / 2) :=
  rfl

end SequenceOps

/-! ### 2. Periodic Autocorrelation Identities -/

section CorrelationIdentities

variable {n : ℕ} {R : Type*}

/-- Periodic autocorrelation is invariant under arbitrary cyclic shifts. -/
theorem periodicAutoCorrNat_cycShift [AddCommMonoid R] [Mul R] (A : Fin n → R) (r s : ℕ) :
    periodicAutoCorrNat (cycShift A r) s = periodicAutoCorrNat A s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [periodicAutoCorrNat_def, periodicCrossCorrNat_def]
  · simp only [periodicAutoCorrNat_def, periodicCrossCorrNat_def, cycShift_apply]
    let r' : ℕ := r % n
    let invOffset : ℕ := n - r'
    let e : Fin n ≃ Fin n :=
      { toFun := fun k ↦ ⟨(k.val + r) % n, Nat.mod_lt _ hn⟩
        invFun := fun u ↦ ⟨(u.val + invOffset) % n, Nat.mod_lt _ hn⟩
        left_inv := fun k ↦ by
          ext
          have hr : r' < n := Nat.mod_lt _ hn
          calc
            ((k.val + r) % n + invOffset) % n
                = (k.val + r + invOffset) % n := Nat.mod_add_mod _ _ _
            _ = (k.val + (r + invOffset)) % n := by rw [add_assoc]
            _ = (k.val % n + (r + invOffset) % n) % n := Nat.add_mod _ _ _
            _ = (k.val % n + (r % n + invOffset % n) % n) % n := by
                  rw [Nat.add_mod r invOffset n]
            _ = (k.val % n + ((r % n) % n + invOffset % n) % n) % n := by
                  rw [Nat.mod_mod]
            _ = (k.val % n + (r' + invOffset) % n) % n := by
                  rw [← Nat.add_mod r' invOffset n]
            _ = (k.val + (r' + invOffset)) % n := (Nat.add_mod _ _ _).symm
            _ = (k.val + n) % n := by congr 1; omega
            _ = k.val % n := Nat.add_mod_right _ _
            _ = k.val := Nat.mod_eq_of_lt k.isLt
        right_inv := fun u ↦ by
          ext
          have hr : r' < n := Nat.mod_lt _ hn
          calc
            ((u.val + invOffset) % n + r) % n
                = (u.val + invOffset + r) % n := Nat.mod_add_mod _ _ _
            _ = (u.val + (r + invOffset)) % n := by congr 1; ac_rfl
            _ = (u.val % n + (r + invOffset) % n) % n := Nat.add_mod _ _ _
            _ = (u.val % n + (r % n + invOffset % n) % n) % n := by
                  rw [Nat.add_mod r invOffset n]
            _ = (u.val % n + ((r % n) % n + invOffset % n) % n) % n := by
                  rw [Nat.mod_mod]
            _ = (u.val % n + (r' + invOffset) % n) % n := by
                  rw [← Nat.add_mod r' invOffset n]
            _ = (u.val + (r' + invOffset)) % n := (Nat.add_mod _ _ _).symm
            _ = (u.val + n) % n := by congr 1; omega
            _ = u.val % n := Nat.add_mod_right _ _
            _ = u.val := Nat.mod_eq_of_lt u.isLt }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    congr 2
    ext
    simp only [e, Equiv.coe_fn_mk]
    calc
      ((k.val + s) % n + r) % n
          = (k.val + s + r) % n := Nat.mod_add_mod _ _ _
      _ = (k.val + r + s) % n := by congr 1; ac_rfl
      _ = ((k.val + r) % n + s) % n := (Nat.mod_add_mod _ _ _).symm

/-- Periodic autocorrelation is invariant under `oddShift`. -/
@[simp]
theorem periodicAutoCorrNat_oddShift [AddCommMonoid R] [Mul R] (A : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat (oddShift A) s = periodicAutoCorrNat A s :=
  periodicAutoCorrNat_cycShift A ((n + 1) / 2) s

private def sumFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
  invFun := fun j ↦
    if _ : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv := fun x ↦ by
    rcases x with k | k
    · simp
    · have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      simp [hdiv]
  right_inv := fun j ↦ by
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      ext
      dsimp only
      omega

private lemma two_mul_mod_two_mul (m n : ℕ) : (2 * m) % (2 * n) = 2 * (m % n) :=
  Nat.mul_mod_mul_left 2 m n

private lemma two_mul_add_one_mod_two_mul {m n : ℕ} (hn : 0 < n) :
    (2 * m + 1) % (2 * n) = 2 * (m % n) + 1 := by
  have h1 : 2 * m + 1 = (2 * n) * (m / n) + (2 * (m % n) + 1) := by
    calc
      2 * m + 1 = 2 * (n * (m / n) + m % n) + 1 := by rw [Nat.div_add_mod]
      _ = (2 * n) * (m / n) + (2 * (m % n) + 1) := by ring
  have hlt : 2 * (m % n) + 1 < 2 * n := by
    have := Nat.mod_lt m hn
    omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Even-shift formula for the periodic autocorrelation of `interleave A B`:
if `Even s`, then
`periodicAutoCorrNat (interleave A B) s =`
`periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2)`. -/
theorem periodicAutoCorrNat_interleave_even [AddCommMonoid R] [Mul R]
    (A B : Fin n → R) {s : ℕ} (hs : Even s) :
    periodicAutoCorrNat (interleave A B) s =
      periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2) := by
  rcases hs with ⟨t, rfl⟩
  have hhalf : (t + t) / 2 = t := by omega
  rw [hhalf]
  simp only [periodicAutoCorrNat_def, periodicCrossCorrNat_def]
  rw [← Equiv.sum_comp (sumFinEquiv n), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, interleave_two_mul_nat]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hidx : ⟨(2 * k.val + (t + t)) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        (⟨2 * ((k.val + t) % n),
          by have := Nat.mod_lt (k.val + t) hn; omega⟩ : Fin (2 * n)) := by
      ext
      dsimp only
      calc
        (2 * k.val + (t + t)) % (2 * n)
            = (2 * (k.val + t)) % (2 * n) := by congr 1; omega
        _ = 2 * ((k.val + t) % n) := two_mul_mod_two_mul _ _
    rw [hidx, interleave_two_mul_nat]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inr, interleave_two_mul_add_one_nat]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hidx : ⟨(2 * k.val + 1 + (t + t)) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        (⟨2 * ((k.val + t) % n) + 1,
          by have := Nat.mod_lt (k.val + t) hn; omega⟩ : Fin (2 * n)) := by
      ext
      dsimp only
      calc
        (2 * k.val + 1 + (t + t)) % (2 * n)
            = (2 * (k.val + t) + 1) % (2 * n) := by congr 1; omega
        _ = 2 * ((k.val + t) % n) + 1 := two_mul_add_one_mod_two_mul hn
    rw [hidx, interleave_two_mul_add_one_nat]

/-- Odd-shift formula for the periodic autocorrelation of `interleave A B`:
if `Odd s`, then
`periodicAutoCorrNat (interleave A B) s =`
`periodicCrossCorrNat A B ((s - 1) / 2) + periodicCrossCorrNat B A ((s + 1) / 2)`. -/
theorem periodicAutoCorrNat_interleave_odd [AddCommMonoid R] [Mul R]
    (A B : Fin n → R) {s : ℕ} (hs : Odd s) :
    periodicAutoCorrNat (interleave A B) s =
      periodicCrossCorrNat A B ((s - 1) / 2) + periodicCrossCorrNat B A ((s + 1) / 2) := by
  rcases hs with ⟨t, rfl⟩
  have hsub : (2 * t + 1 - 1) / 2 = t := by omega
  have hadd : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [hsub, hadd]
  simp only [periodicAutoCorrNat_def, periodicCrossCorrNat_def]
  rw [← Equiv.sum_comp (sumFinEquiv n), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, interleave_two_mul_nat]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hidx : ⟨(2 * k.val + (2 * t + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        (⟨2 * ((k.val + t) % n) + 1,
          by have := Nat.mod_lt (k.val + t) hn; omega⟩ : Fin (2 * n)) := by
      ext
      dsimp only
      calc
        (2 * k.val + (2 * t + 1)) % (2 * n)
            = (2 * (k.val + t) + 1) % (2 * n) := by congr 1; omega
        _ = 2 * ((k.val + t) % n) + 1 := two_mul_add_one_mod_two_mul hn
    rw [hidx, interleave_two_mul_add_one_nat]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inr, interleave_two_mul_add_one_nat]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hidx : ⟨(2 * k.val + 1 + (2 * t + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        (⟨2 * ((k.val + (t + 1)) % n),
          by have := Nat.mod_lt (k.val + (t + 1)) hn; omega⟩ : Fin (2 * n)) := by
      ext
      dsimp only
      calc
        (2 * k.val + 1 + (2 * t + 1)) % (2 * n)
            = (2 * (k.val + (t + 1))) % (2 * n) := by congr 1; omega
        _ = 2 * ((k.val + (t + 1)) % n) := two_mul_mod_two_mul _ _
    rw [hidx, interleave_two_mul_nat]

/-- Combined piecewise formula for `periodicAutoCorrNat (interleave A B) s` across even and odd
shifts `s : ℕ`. -/
theorem periodicAutoCorrNat_interleave_eq [AddCommMonoid R] [Mul R]
    (A B : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat (interleave A B) s =
      if Even s then
        periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2)
      else
        periodicCrossCorrNat A B ((s - 1) / 2) + periodicCrossCorrNat B A ((s + 1) / 2) := by
  by_cases hs : Even s
  · simp [hs, periodicAutoCorrNat_interleave_even A B hs]
  · simp [hs, periodicAutoCorrNat_interleave_odd A B (Nat.not_even_iff_odd.mp hs)]

/-- Negating the left sequence in an interleave negates `periodicAutoCorrNat` at every odd shift
`s`: `periodicAutoCorrNat (interleave (-X) Y) s = -periodicAutoCorrNat (interleave X Y) s`. -/
theorem periodicAutoCorrNat_interleave_neg_left_of_odd [Ring R]
    (X Y : Fin n → R) {s : ℕ} (hs : Odd s) :
    periodicAutoCorrNat (interleave (-X) Y) s = -periodicAutoCorrNat (interleave X Y) s := by
  rw [periodicAutoCorrNat_interleave_odd (-X) Y hs, periodicAutoCorrNat_interleave_odd X Y hs]
  simp only [periodicCrossCorrNat_neg_left, periodicCrossCorrNat_neg_right, neg_add]

end CorrelationIdentities

/-! ### 3. Interleaved Symmetry and Odd-Shift Symmetry -/

section SymmetryCharacterization

variable {n : ℕ} {R : Type*}

/-- Reversal symmetry predicate `y_k = y_{n - 1 - k}` for `k = 0, ..., n - 1`, characterizing the
right input `Y` of a symmetric interleave `X ⧰ Y`. -/
def IsReversedSymm (Y : Fin n → R) : Prop :=
  ∀ k : Fin n, Y k = Y (Fin.rev k)

/-- Definitional equality for `IsReversedSymm`. -/
lemma isReversedSymm_def (Y : Fin n → R) :
    IsReversedSymm Y = (∀ k : Fin n, Y k = Y (Fin.rev k)) :=
  rfl

/-- Unfolding characterization of `IsReversedSymm`. -/
@[simp, grind =]
theorem isReversedSymm_iff {Y : Fin n → R} :
    IsReversedSymm Y ↔ ∀ k : Fin n, Y k = Y (Fin.rev k) :=
  Iff.rfl

/-- Index-level characterization of `IsReversedSymm`: `Y k = Y (n - 1 - k)` for `k < n`. -/
theorem isReversedSymm_iff_sub {Y : Fin n → R} :
    IsReversedSymm Y ↔ ∀ k : ℕ, ∀ (hk : k < n), Y ⟨k, hk⟩ = Y ⟨n - 1 - k, by omega⟩ := by
  rw [isReversedSymm_iff]
  constructor
  · intro h k hk
    have hrev : Fin.rev (⟨k, hk⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := by
      ext
      simp [Fin.rev]
      omega
    rw [← hrev]
    exact h ⟨k, hk⟩
  · intro h k
    have hrev : Fin.rev k = ⟨n - 1 - k.val, by omega⟩ := by
      ext
      simp [Fin.rev]
      omega
    rw [hrev]
    exact h k.val k.isLt

/-- Exact symmetry characterization for perfect-shuffle interleaving:
`interleave X Y` is symmetric (`Combinatorics.IsSymmetricSeq`) if and only if `X` is symmetric
(`x_k = x_{n - k}` for `1 ≤ k < n`) and `Y` satisfies reversal symmetry (`y_k = y_{n - 1 - k}`
for `0 ≤ k < n`). -/
theorem isSymmetricSeq_interleave_iff {X Y : Fin n → R} :
    IsSymmetricSeq (interleave X Y) ↔ IsSymmetricSeq X ∧ IsReversedSymm Y := by
  rw [isSymmetricSeq_iff_sub, isSymmetricSeq_iff_sub, isReversedSymm_iff_sub]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk1 hkn
      have h2 := h (2 * k) (by omega) (by omega)
      have hsub : (⟨2 * n - 2 * k, by omega⟩ : Fin (2 * n)) = ⟨2 * (n - k), by omega⟩ := by
        ext; dsimp only; omega
      rw [hsub, interleave_two_mul_nat, interleave_two_mul_nat] at h2
      exact h2
    · intro k hkn
      have h2 := h (2 * k + 1) (by omega) (by omega)
      have hsub : (⟨2 * n - (2 * k + 1), by omega⟩ : Fin (2 * n)) =
          ⟨2 * (n - 1 - k) + 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hsub, interleave_two_mul_add_one_nat, interleave_two_mul_add_one_nat] at h2
      exact h2
  · rintro ⟨hX, hY⟩ j hj1 hj2n
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      have hsub : (⟨2 * n - (k + k), by omega⟩ : Fin (2 * n)) = ⟨2 * (n - k), by omega⟩ := by
        ext; dsimp only; omega
      have hj : (⟨k + k, hj2n⟩ : Fin (2 * n)) = ⟨2 * k, by omega⟩ := by
        ext; dsimp only; omega
      rw [hj, hsub, interleave_two_mul_nat, interleave_two_mul_nat]
      exact hX k hk1 hkn
    · have hkn : k < n := by omega
      have hsub : (⟨2 * n - (2 * k + 1), by omega⟩ : Fin (2 * n)) =
          ⟨2 * (n - 1 - k) + 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hsub, interleave_two_mul_add_one_nat, interleave_two_mul_add_one_nat]
      exact hY k hkn

/-- Whenever `n` is odd and `Y : Fin n → R` is symmetric, the repaired shift `oddShift Y`
satisfies reversal symmetry `IsReversedSymm (oddShift Y)`. -/
theorem isReversedSymm_oddShift (hn : Odd n) {Y : Fin n → R} (hY : IsSymmetricSeq Y) :
    IsReversedSymm (oddShift Y) := by
  intro k
  rw [oddShift_def, cycShift_apply, cycShift_apply]
  rcases hn with ⟨m, rfl⟩
  let a : Fin (2 * m + 1) :=
    ⟨(k.val + (2 * m + 1 + 1) / 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let b : Fin (2 * m + 1) :=
    ⟨((Fin.rev k).val + (2 * m + 1 + 1) / 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  change Y a = Y b
  have hb_eq : b = -a := by
    have hsum : (a.val + b.val) % (2 * m + 1) = 0 := by
      have hm : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hk : k.val < 2 * m + 1 := k.isLt
      calc
        (a.val + b.val) % (2 * m + 1)
            = ((k.val + (m + 1)) % (2 * m + 1) +
                (2 * m - k.val + (m + 1)) % (2 * m + 1)) % (2 * m + 1) := by
                  simp [a, b, hm, Fin.rev]
        _ = (k.val + (m + 1) + (2 * m - k.val + (m + 1)) % (2 * m + 1)) % (2 * m + 1) :=
              Nat.mod_add_mod _ _ _
        _ = (k.val + (m + 1) + (2 * m - k.val + (m + 1))) % (2 * m + 1) := by
              rw [add_comm (k.val + (m + 1)), Nat.mod_add_mod, add_comm]
        _ = (2 * (2 * m + 1)) % (2 * m + 1) := by congr 1; omega
        _ = 0 := Nat.mul_mod_left 2 (2 * m + 1)
    ext
    by_cases ha0 : a.val = 0
    · have hb0 : b.val = 0 := by
        have hlt : b.val < 2 * m + 1 := b.isLt
        rw [ha0, zero_add, Nat.mod_eq_of_lt hlt] at hsum
        exact hsum
      have ha_zero : a = 0 := Fin.ext ha0
      have hb_zero : b = 0 := Fin.ext hb0
      simp [ha_zero, hb_zero]
    · have ha_ne : a ≠ 0 := fun hz ↦ ha0 (by simp [hz])
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have ha_lt : a.val < 2 * m + 1 := a.isLt
      have hb_lt : b.val < 2 * m + 1 := b.isLt
      have hdvd : (2 * m + 1) ∣ a.val + b.val := Nat.dvd_of_mod_eq_zero hsum
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      have hab : a.val + b.val = 2 * m + 1 := by nlinarith
      simp only [Fin.val_neg, ha_ne, ↓reduceIte]
      exact Nat.eq_sub_of_add_eq' hab
  rw [hb_eq]
  exact (hY.apply_neg a).symm

end SymmetryCharacterization

end Papers.arxiv_1803_01480
