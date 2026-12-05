module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, "A doubling construction for
   Williamson matrices", arXiv:1803.01480v1, https://arxiv.org/abs/1803.01480. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1803_01480.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Doubling Construction for Williamson Sequences and Matrices

This module formalizes Section 3 of Curtis Bright, *"A doubling construction for Williamson
matrices"* (`arXiv:1803.01480v1`) on top of `Combinatorics.IsWilliamsonSeq`, `Matrix.IsWilliamson`,
`Matrix.IsWilliamsonType`, and `Matrix.IsHadamard`:

1. **Main doubling theorem (`isWilliamsonSeq_doubling`, `isWilliamson_doubling`,
   `exists_isHadamard_int_eight_mul_of_isWilliamsonSeq`,
   `exists_isHadamard_real_eight_mul_of_isWilliamsonSeq`)**: if `A, B, C, D` are Williamson
   sequences (or Williamson matrices) of odd order `n`, then
   `interleave A (oddShift B)`, `interleave (-A) (oddShift B)`,
   `interleave C (oddShift D)`, `interleave (-C) (oddShift D)`
   are Williamson sequences (and their circulants are Williamson matrices) of order `2 * n`,
   yielding integral and real Hadamard matrices of order `8 * n`.
2. **Even-order non-iterability remark (lines 140–145)**: for any positive even `n` (over any ring
   with `1 ≠ -1`), there exist symmetric binary (`±1`) sequences admitting no cyclic shift with
   reversal symmetry `y_k = y_{n - 1 - k}`; moreover, doubling the order-`1` Williamson quadruple
   produces an order-`2` sequence `(-1, 1)` admitting no such cyclic shift.
3. **Shift-offset analysis and concrete witnesses**: explicit counterexample at odd order
   `n = 3` (`A = (1, 1, 1)`, `B = C = D = (1, -1, -1)`) demonstrating that the literal shift
   `literalOddShift` (`(n - 1) / 2`) breaks symmetry, exact characterization showing
   `IsReversedSymm (literalOddShift B)` holds for odd-order symmetric `B` iff `B` is constant,
   and non-trivial doubled Williamson witnesses at orders `2`, `6`, and `10` (yielding Hadamard
   matrices of orders `8`, `24`, and `40`).

## Source correspondence

- `williamson-doubling.tex`:
  - Theorem 1 (Section 3, lines 114–138): `isWilliamsonSeq_doubling`, `isWilliamson_doubling`,
    `exists_isHadamard_int_eight_mul_of_isWilliamson`,
    `exists_isHadamard_real_eight_mul_of_isWilliamson`,
    `exists_isHadamard_int_eight_mul_of_isWilliamsonSeq`,
    `exists_isHadamard_real_eight_mul_of_isWilliamsonSeq`.
  - Section 3 Remark (lines 140–145): `not_exists_cycShift_isReversedSymm_of_even`,
    `orderTwo_doubled_no_shift_witness`.

## Formalization Notes

Theorem 1 in Section 3 (lines 114–119) of `arXiv:1803.01480v1` relies on the definition
`A' = cycShift A ((n - 1) / 2)` (`literalOddShift`) from lines 102–103, which fails symmetry on
non-constant odd-order Williamson quadruples such as `n = 3`
(`literalOddShift_counterexample_order_three`, `isReversedSymm_literalOddShift_iff_const`).
Replacing `literalOddShift` by `oddShift` (`cycShift A ((n + 1) / 2)`, equivalently right-shift
by `(n - 1) / 2`) yields the sharp repaired doubling theorem `isWilliamsonSeq_doubling`.
-/

public section

namespace Papers.arxiv_1803_01480

open Matrix Combinatorics PaperLib.Matrix PaperLib.Combinatorics

/-! ### 1. Main Doubling Theorem -/

section DoublingTheorem

/-- **Bright's doubling construction** for Williamson sequences:
if `A, B, C, D : Fin n → R` are Williamson sequences of odd order `n`, then
`interleave A (oddShift B)`, `interleave (-A) (oddShift B)`,
`interleave C (oddShift D)`, `interleave (-C) (oddShift D)`
are Williamson sequences of order `2 * n`. -/
theorem isWilliamsonSeq_doubling {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    {A B C D : Fin n → R} (h : IsWilliamsonSeq A B C D) :
    IsWilliamsonSeq
      (interleave A (oddShift B))
      (interleave (-A) (oddShift B))
      (interleave C (oddShift D))
      (interleave (-C) (oddShift D)) := by
  rcases isWilliamsonSeq_iff.mp h with
    ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
  refine isWilliamsonSeq_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact interleave_isBinarySeq hAe (oddShift_isBinarySeq hBe)
  · exact interleave_isBinarySeq hAe.neg (oddShift_isBinarySeq hBe)
  · exact interleave_isBinarySeq hCe (oddShift_isBinarySeq hDe)
  · exact interleave_isBinarySeq hCe.neg (oddShift_isBinarySeq hDe)
  · exact isSymmetricSeq_interleave_iff.mpr ⟨hAs, isReversedSymm_oddShift hn hBs⟩
  · exact isSymmetricSeq_interleave_iff.mpr
      ⟨IsSymmetricSeq.neg hAs, isReversedSymm_oddShift hn hBs⟩
  · exact isSymmetricSeq_interleave_iff.mpr ⟨hCs, isReversedSymm_oddShift hn hDs⟩
  · exact isSymmetricSeq_interleave_iff.mpr
      ⟨IsSymmetricSeq.neg hCs, isReversedSymm_oddShift hn hDs⟩
  · intro s hs1 hsn
    rcases Nat.even_or_odd s with hsEven | hsOdd
    · rw [periodicAutoCorrNat_interleave_even A (oddShift B) hsEven,
        periodicAutoCorrNat_interleave_even (-A) (oddShift B) hsEven,
        periodicAutoCorrNat_interleave_even C (oddShift D) hsEven,
        periodicAutoCorrNat_interleave_even (-C) (oddShift D) hsEven,
        periodicAutoCorrNat_neg A (s / 2), periodicAutoCorrNat_neg C (s / 2),
        periodicAutoCorrNat_oddShift B (s / 2), periodicAutoCorrNat_oddShift D (s / 2)]
      have hsHalf1 : 1 ≤ s / 2 := by
        rcases hsEven with ⟨t, rfl⟩
        omega
      have hsHalf2 : s / 2 ≤ n / 2 := by omega
      have hsum := hpaf (s / 2) hsHalf1 hsHalf2
      calc
        periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2) +
            (periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2)) +
            (periodicAutoCorrNat C (s / 2) + periodicAutoCorrNat D (s / 2)) +
            (periodicAutoCorrNat C (s / 2) + periodicAutoCorrNat D (s / 2))
            = 2 * (periodicAutoCorrNat A (s / 2) + periodicAutoCorrNat B (s / 2) +
                periodicAutoCorrNat C (s / 2) + periodicAutoCorrNat D (s / 2)) := by ring
        _ = 2 * 0 := by rw [hsum]
        _ = 0 := mul_zero 2
    · rw [periodicAutoCorrNat_interleave_neg_left_of_odd A (oddShift B) hsOdd,
        periodicAutoCorrNat_interleave_neg_left_of_odd C (oddShift D) hsOdd]
      ring

private lemma circulant_row_zero_eq_of_isSymm {R : Type*} {n : ℕ} [NeZero n] {a : Fin n → R}
    (hsym : (Matrix.circulant a).IsSymm) :
    (fun j ↦ Matrix.circulant a 0 j) = a := by
  ext j
  have hsymSeq : IsSymmetricSeq a := isSymmetricSeq_iff_circulant_isSymm.mpr hsym
  rw [Matrix.circulant_apply, zero_sub, hsymSeq.apply_neg j]

/-- Matrix form of the doubling construction: given Williamson matrices `A, B, C, D` of odd order
`n`, interleaving their initial rows with odd-shifted companion rows yields Williamson matrices of
order `2 * n`. -/
theorem isWilliamson_doubling {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    {A B C D : Matrix (Fin n) (Fin n) R} (h : IsWilliamson A B C D) :
    IsWilliamson
      (Matrix.circulant
        (interleave (fun j ↦ A ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j)
          (oddShift (fun j ↦ B ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j))))
      (Matrix.circulant
        (interleave (-(fun j ↦ A ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j))
          (oddShift (fun j ↦ B ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j))))
      (Matrix.circulant
        (interleave (fun j ↦ C ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j)
          (oddShift (fun j ↦ D ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j))))
      (Matrix.circulant
        (interleave (-(fun j ↦ C ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j))
          (oddShift (fun j ↦ D ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j)))) := by
  have : NeZero n := ⟨by rcases hn with ⟨m, rfl⟩; omega⟩
  rcases isWilliamson_iff.mp h with
    ⟨hAs, hBs, hCs, hDs, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩, hAe, hBe, hCe, hDe, hsq⟩
  have ha : (fun j ↦ Matrix.circulant a ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j) = a :=
    circulant_row_zero_eq_of_isSymm hAs
  have hb : (fun j ↦ Matrix.circulant b ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j) = b :=
    circulant_row_zero_eq_of_isSymm hBs
  have hc : (fun j ↦ Matrix.circulant c ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j) = c :=
    circulant_row_zero_eq_of_isSymm hCs
  have hd : (fun j ↦ Matrix.circulant d ⟨0, by rcases hn with ⟨m, rfl⟩; omega⟩ j) = d :=
    circulant_row_zero_eq_of_isSymm hDs
  rw [ha, hb, hc, hd]
  have hW : IsWilliamson (Matrix.circulant a) (Matrix.circulant b)
      (Matrix.circulant c) (Matrix.circulant d) :=
    isWilliamson_iff.mpr ⟨hAs, hBs, hCs, hDs, circulant_isCirculant a, circulant_isCirculant b,
      circulant_isCirculant c, circulant_isCirculant d, hAe, hBe, hCe, hDe, hsq⟩
  have hSeq := isWilliamson_circulant_iff.mp hW
  exact (isWilliamsonSeq_doubling hn hSeq).isWilliamson_circulant

/-- Hadamard matrix corollary of the doubling construction: any odd-order integral Williamson
sequence quadruple of order `n` produces an integral Hadamard matrix of order `8 * n`. -/
theorem exists_isHadamard_int_eight_mul_of_isWilliamsonSeq {n : ℕ} (hn : Odd n)
    {A B C D : Fin n → ℤ} (h : IsWilliamsonSeq A B C D) :
    ∃ H : Matrix (Fin (8 * n)) (Fin (8 * n)) ℤ, H.IsHadamard := by
  rw [show 8 * n = 4 * (2 * n) by omega]
  exact (isWilliamsonSeq_doubling hn h).exists_isHadamard_int

/-- Real Hadamard matrix corollary of the doubling construction: any odd-order integral Williamson
sequence quadruple of order `n` produces a real Hadamard matrix of order `8 * n`. -/
theorem exists_isHadamard_real_eight_mul_of_isWilliamsonSeq {n : ℕ} (hn : Odd n)
    {A B C D : Fin n → ℤ} (h : IsWilliamsonSeq A B C D) :
    ∃ H : Matrix (Fin (8 * n)) (Fin (8 * n)) ℝ, H.IsHadamard := by
  rw [show 8 * n = 4 * (2 * n) by omega]
  exact (isWilliamsonSeq_doubling hn h).exists_isHadamard_real

/-- Integral Hadamard matrix corollary of the matrix doubling construction: any odd-order integral
Williamson matrix quadruple of order `n` produces an integral Hadamard matrix of order `8 * n`. -/
theorem exists_isHadamard_int_eight_mul_of_isWilliamson {n : ℕ} (hn : Odd n)
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsWilliamson A B C D) :
    ∃ H : Matrix (Fin (8 * n)) (Fin (8 * n)) ℤ, H.IsHadamard := by
  rw [show 8 * n = 4 * (2 * n) by omega]
  exact (isWilliamson_doubling hn h).exists_isHadamard_int

/-- Real Hadamard matrix corollary of the matrix doubling construction: any odd-order integral
Williamson matrix quadruple of order `n` produces a real Hadamard matrix of order `8 * n`. -/
theorem exists_isHadamard_real_eight_mul_of_isWilliamson {n : ℕ} (hn : Odd n)
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsWilliamson A B C D) :
    ∃ H : Matrix (Fin (8 * n)) (Fin (8 * n)) ℝ, H.IsHadamard := by
  rw [show 8 * n = 4 * (2 * n) by omega]
  exact (isWilliamson_doubling hn h).exists_isHadamard_real

end DoublingTheorem

/-! ### 2. Non-Iterability for Even Orders -/

section EvenOrderObstruction

private lemma add_mod_right_mod (a r n : ℕ) : (a + r) % n = (a + r % n) % n := by
  calc
    (a + r) % n = (a % n + r % n) % n := Nat.add_mod _ _ _
    _ = (a % n + (r % n) % n) % n := by rw [Nat.mod_mod]
    _ = (a + r % n) % n := (Nat.add_mod _ _ _).symm

/-- **Even-order obstruction**: for every positive even `n` and every ring `R` with `1 ≠ -1`,
there exists a symmetric binary (`±1`-valued) sequence `Y : Fin n → R` such that no cyclic shift
`cycShift Y r` satisfies reversal symmetry `IsReversedSymm`. -/
theorem not_exists_cycShift_isReversedSymm_of_even {R : Type*} [Ring R] (h1 : (1 : R) ≠ -1)
    {n : ℕ} (hnEven : Even n) (hnPos : 0 < n) :
    ∃ Y : Fin n → R, IsBinarySeq Y ∧ IsSymmetricSeq Y ∧
      ∀ r : ℕ, ¬ IsReversedSymm (cycShift Y r) := by
  let Y : Fin n → R := fun k ↦ if k.val = 0 then 1 else -1
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro k
    dsimp [Y]
    split_ifs <;> simp
  · intro k _
    dsimp [Y]
    have : NeZero n := ⟨hnPos.ne'⟩
    have hneg0 : (-k).val = 0 ↔ k.val = 0 := by
      rw [← Fin.val_zero (n := n), ← Fin.ext_iff, neg_eq_zero, Fin.ext_iff, Fin.val_zero]
    by_cases hk0 : k.val = 0
    · simp [hk0, hneg0.mpr hk0]
    · simp [hk0, hneg0.not.mpr hk0]
  · intro r hrev
    let k0 : Fin n := ⟨(n - r % n) % n, Nat.mod_lt _ hnPos⟩
    have hk0_mod : (k0.val + r) % n = 0 := by
      have hr : r % n < n := Nat.mod_lt _ hnPos
      calc
        (k0.val + r) % n
            = ((n - r % n) % n + r) % n := rfl
        _ = (n - r % n + r) % n := Nat.mod_add_mod _ _ _
        _ = (n - r % n + r % n) % n := add_mod_right_mod _ _ _
        _ = n % n := by congr 1; omega
        _ = 0 := Nat.mod_self n
    have hval0 : cycShift Y r k0 = 1 := by
      simp [cycShift_apply, Y, hk0_mod]
    have hval1 : cycShift Y r (Fin.rev k0) = 1 := (hrev k0).symm.trans hval0
    have hrev_mod : ((Fin.rev k0).val + r) % n = 0 := by
      by_contra hne
      have hneg1 : cycShift Y r (Fin.rev k0) = -1 := by
        rw [cycShift_apply]
        dsimp only [Y]
        simp only [hne, ↓reduceIte]
      exact h1 (hval1.symm.trans hneg1)
    have hmod_eq : (Fin.rev k0).val % n = k0.val % n := by
      have hsub1 : ((k0.val + r) % n + (n - r % n)) % n = k0.val := by
        have hr : r % n < n := Nat.mod_lt _ hnPos
        calc
          ((k0.val + r) % n + (n - r % n)) % n
              = (k0.val + r + (n - r % n)) % n := Nat.mod_add_mod _ _ _
          _ = ((k0.val + (n - r % n)) + r) % n := by congr 1; ac_rfl
          _ = ((k0.val + (n - r % n)) + r % n) % n := add_mod_right_mod _ _ _
          _ = (k0.val + n) % n := by congr 1; omega
          _ = k0.val % n := Nat.add_mod_right _ _
          _ = k0.val := Nat.mod_eq_of_lt k0.isLt
      have hsub2 : (((Fin.rev k0).val + r) % n + (n - r % n)) % n = (Fin.rev k0).val := by
        have hr : r % n < n := Nat.mod_lt _ hnPos
        calc
          (((Fin.rev k0).val + r) % n + (n - r % n)) % n
              = ((Fin.rev k0).val + r + (n - r % n)) % n := Nat.mod_add_mod _ _ _
          _ = (((Fin.rev k0).val + (n - r % n)) + r) % n := by congr 1; ac_rfl
          _ = (((Fin.rev k0).val + (n - r % n)) + r % n) % n := add_mod_right_mod _ _ _
          _ = ((Fin.rev k0).val + n) % n := by congr 1; omega
          _ = (Fin.rev k0).val % n := Nat.add_mod_right _ _
          _ = (Fin.rev k0).val := Nat.mod_eq_of_lt (Fin.rev k0).isLt
      rw [Nat.mod_eq_of_lt (Fin.rev k0).isLt, Nat.mod_eq_of_lt k0.isLt, ← hsub2, ← hsub1,
        hk0_mod, hrev_mod]
    rw [Nat.mod_eq_of_lt (Fin.rev k0).isLt, Nat.mod_eq_of_lt k0.isLt] at hmod_eq
    have hrev_val : (Fin.rev k0).val = n - (k0.val + 1) := Fin.val_rev k0
    have hk0_lt : k0.val < n := k0.isLt
    rcases hnEven with ⟨m, rfl⟩
    omega

private lemma isWilliamsonSeq_fin_one_witness :
    IsWilliamsonSeq (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp
  · intro k; simp
  · intro k; simp
  · intro k; simp
  · intro k _; rfl
  · intro k _; rfl
  · intro k _; rfl
  · intro k _; rfl
  · intro s hs1 hs2; omega

/-- Applying the doubling construction at `n = 1` to `((1), (1), (1), (1))` yields a genuine
order-`2` Williamson quadruple whose second sequence `(-1, 1)` admits no cyclic shift satisfying
`IsReversedSymm`, explaining why the construction cannot be iterated. -/
theorem orderTwo_doubled_no_shift_witness :
    let one : Fin 1 → ℤ := fun _ ↦ 1
    let B₂ : Fin 2 → ℤ := interleave (-one) (oddShift one)
    IsWilliamsonSeq (interleave one (oddShift one)) B₂
      (interleave one (oddShift one)) B₂ ∧
      ∀ r : ℕ, ¬ IsReversedSymm (cycShift B₂ r) := by
  intro one B₂
  refine ⟨isWilliamsonSeq_doubling (by decide : Odd 1) isWilliamsonSeq_fin_one_witness, ?_⟩
  intro r hr
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h01 := hr 0
    simp only [cycShift_apply, Fin.val_zero, Fin.rev_zero, Fin.val_last] at h01
    have h0 : B₂ ⟨(0 + r) % 2, Nat.mod_lt _ (by omega)⟩ = -1 := by
      have hidx : (⟨(0 + r) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨2 * 0, by omega⟩ := by
        ext; dsimp only; omega
      dsimp only [B₂]
      rw [hidx, interleave_two_mul_nat]
      rfl
    have h1 : B₂ ⟨(1 + r) % 2, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hidx : (⟨(1 + r) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) =
          ⟨2 * 0 + 1, by omega⟩ := by
        ext; dsimp only; omega
      dsimp only [B₂]
      rw [hidx, interleave_two_mul_add_one_nat, oddShift_def, cycShift_apply]
    rw [h0, h1] at h01
    omega
  · have h01 := hr 0
    simp only [cycShift_apply, Fin.val_zero, Fin.rev_zero, Fin.val_last] at h01
    have h0 : B₂ ⟨(0 + r) % 2, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hidx : (⟨(0 + r) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) =
          ⟨2 * 0 + 1, by omega⟩ := by
        ext; dsimp only; omega
      dsimp only [B₂]
      rw [hidx, interleave_two_mul_add_one_nat, oddShift_def, cycShift_apply]
    have h1 : B₂ ⟨(1 + r) % 2, Nat.mod_lt _ (by omega)⟩ = -1 := by
      have hidx : (⟨(1 + r) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨2 * 0, by omega⟩ := by
        ext; dsimp only; omega
      dsimp only [B₂]
      rw [hidx, interleave_two_mul_nat]
      rfl
    rw [h0, h1] at h01
    omega

end EvenOrderObstruction

/-! ### 3. Source Erratum Counterexample and Concrete Witnesses -/

section ErrataAndWitnesses

private lemma isWilliamsonSeq_fin_three_witness :
    IsWilliamsonSeq
      (![1, 1, 1] : Fin 3 → ℤ)
      ![1, -1, -1]
      ![1, -1, -1]
      ![1, -1, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro s hs1 hs2
    have hs : s = 1 := by omega
    subst hs
    simp [periodicAutoCorrNat_def, periodicCrossCorrNat_def, Fin.sum_univ_three]

/-- **Compiling counterexample to the literal cyclic left shift `literalOddShift` (`(n - 1) / 2`)
at odd order `n = 3`**: the sequences `A = (1, 1, 1)` and `B = C = D = (1, -1, -1)` are genuine
Williamson sequences of odd order `3`, yet `interleave A (literalOddShift B)` fails symmetry
(entry `1` is `-1` while entry `5` is `1`) and therefore the literal output tuple fails
`IsWilliamsonSeq`. -/
theorem literalOddShift_counterexample_order_three :
    let A : Fin 3 → ℤ := ![1, 1, 1]
    let B : Fin 3 → ℤ := ![1, -1, -1]
    IsWilliamsonSeq A B B B ∧
      ¬ IsSymmetricSeq (interleave A (literalOddShift B)) ∧
      ¬ IsWilliamsonSeq
        (interleave A (literalOddShift B))
        (interleave (-A) (literalOddShift B))
        (interleave B (literalOddShift B))
        (interleave (-B) (literalOddShift B)) := by
  intro A B
  refine ⟨isWilliamsonSeq_fin_three_witness, ?_, ?_⟩
  · intro hsym
    have h15 := (isSymmetricSeq_iff_sub.mp hsym) 1 (by omega) (by omega)
    have hlhs : interleave A (literalOddShift B) ⟨1, by omega⟩ = -1 := by
      have hidx : (⟨1, by omega⟩ : Fin 6) = ⟨2 * (0 : Fin 3).val + 1, by omega⟩ := rfl
      rw [hidx, interleave_two_mul_add_one, literalOddShift_def, cycShift_apply]
      decide
    have hrhs : interleave A (literalOddShift B) ⟨6 - 1, by omega⟩ = 1 := by
      have hidx : (⟨6 - 1, by omega⟩ : Fin 6) = ⟨2 * (2 : Fin 3).val + 1, by omega⟩ := rfl
      rw [hidx, interleave_two_mul_add_one, literalOddShift_def, cycShift_apply]
      decide
    rw [hlhs, hrhs] at h15
    omega
  · intro hW
    have hsym := hW.2.2.2.2.1
    have h15 := (isSymmetricSeq_iff_sub.mp hsym) 1 (by omega) (by omega)
    have hlhs : interleave A (literalOddShift B) ⟨1, by omega⟩ = -1 := by
      have hidx : (⟨1, by omega⟩ : Fin 6) = ⟨2 * (0 : Fin 3).val + 1, by omega⟩ := rfl
      rw [hidx, interleave_two_mul_add_one, literalOddShift_def, cycShift_apply]
      decide
    have hrhs : interleave A (literalOddShift B) ⟨6 - 1, by omega⟩ = 1 := by
      have hidx : (⟨6 - 1, by omega⟩ : Fin 6) = ⟨2 * (2 : Fin 3).val + 1, by omega⟩ := rfl
      rw [hidx, interleave_two_mul_add_one, literalOddShift_def, cycShift_apply]
      decide
    rw [hlhs, hrhs] at h15
    omega

/-- Exact diagnosis of the literal shift erratum: for any odd order `n` and any symmetric sequence
`B : Fin n → R`, the literal shift `literalOddShift B = cycShift B ((n - 1) / 2)` satisfies
`IsReversedSymm` if and only if `B` is constant (`∀ j k, B j = B k`). -/
theorem isReversedSymm_literalOddShift_iff_const {R : Type*} {n : ℕ} (hn : Odd n)
    {B : Fin n → R} (hB : IsSymmetricSeq B) :
    IsReversedSymm (literalOddShift B) ↔ ∀ j k : Fin n, B j = B k := by
  rcases hn with ⟨m, rfl⟩
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  constructor
  · intro hrev
    have hstep : ∀ u : Fin (2 * m + 1),
        B u = B ⟨(u.val + 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro u
      let k : Fin (2 * m + 1) := ⟨(u.val + m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hk := hrev k
      rw [literalOddShift_def, hm, cycShift_apply, cycShift_apply] at hk
      have ha : (⟨(k.val + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = u := by
        ext
        dsimp only
        calc
          (k.val + m) % (2 * m + 1)
              = ((u.val + m + 1) % (2 * m + 1) + m) % (2 * m + 1) := rfl
          _ = (u.val + m + 1 + m) % (2 * m + 1) := Nat.mod_add_mod _ _ _
          _ = (u.val + (2 * m + 1)) % (2 * m + 1) := by congr 1; omega
          _ = u.val % (2 * m + 1) := Nat.add_mod_right _ _
          _ = u.val := Nat.mod_eq_of_lt u.isLt
      have hb : (⟨((Fin.rev k).val + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m + 1)) =
          -⟨(u.val + 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
        let c : Fin (2 * m + 1) := ⟨(u.val + 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
        let d : Fin (2 * m + 1) :=
          ⟨((Fin.rev k).val + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
        change d = -c
        have hsum : (c.val + d.val) % (2 * m + 1) = 0 := by
          have hklt : k.val < 2 * m + 1 := k.isLt
          let q := (u.val + m + 1) / (2 * m + 1)
          have hdiv : (2 * m + 1) * q + k.val = u.val + m + 1 :=
            Nat.div_add_mod (u.val + m + 1) (2 * m + 1)
          have hmul : (2 * m + 1) * q + (2 * m + 1) = (2 * m + 1) * (q + 1) := by ring
          calc
            (c.val + d.val) % (2 * m + 1)
                = ((u.val + 2) % (2 * m + 1) +
                    (2 * m - k.val + m) % (2 * m + 1)) % (2 * m + 1) := by
                      simp [c, d, Fin.rev]
            _ = (u.val + 2 + (2 * m - k.val + m) % (2 * m + 1)) % (2 * m + 1) :=
                  Nat.mod_add_mod _ _ _
            _ = (u.val + 2 + (2 * m - k.val + m)) % (2 * m + 1) := by
                  rw [add_comm (u.val + 2), Nat.mod_add_mod, add_comm]
            _ = ((2 * m + 1) * q + (2 * m + 1)) % (2 * m + 1) := by congr 1; omega
            _ = ((2 * m + 1) * (q + 1)) % (2 * m + 1) := by rw [hmul]
            _ = 0 := Nat.mul_mod_right _ _
        ext
        by_cases hc0 : c.val = 0
        · have hd0 : d.val = 0 := by
            have hdlt : d.val < 2 * m + 1 := d.isLt
            rw [hc0, zero_add, Nat.mod_eq_of_lt hdlt] at hsum
            exact hsum
          have hc_zero : c = 0 := Fin.ext hc0
          have hd_zero : d = 0 := Fin.ext hd0
          simp [hc_zero, hd_zero]
        · have hc_ne : c ≠ 0 := fun hz ↦ hc0 (by simp [hz])
          have hc_pos : 0 < c.val := Nat.pos_of_ne_zero hc0
          have hclt : c.val < 2 * m + 1 := c.isLt
          have hdlt : d.val < 2 * m + 1 := d.isLt
          have hdvd : (2 * m + 1) ∣ c.val + d.val := Nat.dvd_of_mod_eq_zero hsum
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by nlinarith
          have hcd : c.val + d.val = 2 * m + 1 := by nlinarith
          simp only [Fin.val_neg, hc_ne, ↓reduceIte]
          exact Nat.eq_sub_of_add_eq' hcd
      rw [ha, hb, hB.apply_neg] at hk
      exact hk
    have hpow : ∀ t : ℕ, B 0 = B ⟨(2 * t) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [ih]
        have h := hstep ⟨(2 * t) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨((2 * t) % (2 * m + 1) + 2) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * m + 1)) =
            ⟨(2 * (t + 1)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
          ext
          dsimp only
          rw [Nat.mod_add_mod, show 2 * t + 2 = 2 * (t + 1) by omega]
        rwa [hidx] at h
    have hconst0 : ∀ k : Fin (2 * m + 1), B k = B 0 := by
      intro k
      have h := hpow ((m + 1) * k.val)
      have hidx : (⟨(2 * ((m + 1) * k.val)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m + 1)) = k := by
        ext
        dsimp only
        calc
          (2 * ((m + 1) * k.val)) % (2 * m + 1)
              = ((2 * m + 1) * k.val + k.val) % (2 * m + 1) := by congr 1; ring
          _ = k.val % (2 * m + 1) := Nat.mul_add_mod _ _ _
          _ = k.val := Nat.mod_eq_of_lt k.isLt
      rw [hidx] at h
      exact h.symm
    intro j k
    exact (hconst0 j).trans (hconst0 k).symm
  · intro hconst k
    rw [literalOddShift_def, cycShift_apply, cycShift_apply]
    exact hconst _ _

/-- Non-trivial order-`5` Williamson sequence quadruple over `ℤ`:
`A = B = (-1, 1, 1, 1, 1)`, `C = (1, -1, 1, 1, -1)`, `D = (1, 1, -1, -1, 1)`. -/
theorem isWilliamsonSeq_fin_five_witness :
    IsWilliamsonSeq
      (![-1, 1, 1, 1, 1] : Fin 5 → ℤ)
      ![-1, 1, 1, 1, 1]
      ![1, -1, 1, 1, -1]
      ![1, 1, -1, -1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro k _; fin_cases k <;> rfl
  · intro s hs1 hs2
    have hs : s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl <;>
      simp [periodicAutoCorrNat_def, periodicCrossCorrNat_def, Fin.sum_univ_five]

/-- Concrete order-`6` doubled Williamson sequences and real order-`24` Hadamard matrix obtained
by doubling the order-`3` Williamson quadruple. -/
theorem exists_williamson_six_and_hadamard_twentyFour :
    (∃ A₂ B₂ C₂ D₂ : Fin 6 → ℤ, IsWilliamsonSeq A₂ B₂ C₂ D₂) ∧
      ∃ H : Matrix (Fin 24) (Fin 24) ℝ, H.IsHadamard := by
  refine ⟨⟨_, _, _, _, isWilliamsonSeq_doubling (by decide : Odd 3)
    isWilliamsonSeq_fin_three_witness⟩, ?_⟩
  exact exists_isHadamard_real_eight_mul_of_isWilliamsonSeq (by decide : Odd 3)
    isWilliamsonSeq_fin_three_witness

/-- Concrete order-`10` doubled Williamson sequences and real order-`40` Hadamard matrix obtained
by doubling the order-`5` Williamson quadruple. -/
theorem exists_williamson_ten_and_hadamard_forty :
    (∃ A₂ B₂ C₂ D₂ : Fin 10 → ℤ, IsWilliamsonSeq A₂ B₂ C₂ D₂) ∧
      ∃ H : Matrix (Fin 40) (Fin 40) ℝ, H.IsHadamard := by
  refine ⟨⟨_, _, _, _, isWilliamsonSeq_doubling (by decide : Odd 5)
    isWilliamsonSeq_fin_five_witness⟩, ?_⟩
  exact exists_isHadamard_real_eight_mul_of_isWilliamsonSeq (by decide : Odd 5)
    isWilliamsonSeq_fin_five_witness

end ErrataAndWitnesses

end Papers.arxiv_1803_01480
