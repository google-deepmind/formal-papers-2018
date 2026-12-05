module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.OctahedronRecurrence
public import Papers.arxiv_1810_03699.Conifold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The $F_0$ Quiver: 4-Color Aztec Diamond Pyramids, Stabilization, and Folding (Section 5)

Formalization of Section 5 (`lines 863–1112`) of Grace Zhang, *"Stable Cluster Variables"*
(`arXiv:1810.03699v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Framed $F_0$ quiver, period-4 blocks, and $C$-matrices (`lines 864–902`)**:
   `f0QuiverMatrix` (`0 → 3 → 1 → 2 → 0`, weight `2`), `modFourMutSeq`, `blockDiagCMatrix`,
   `f0MutatedBlock`, `framedQuiverMatrixAt_f0`, `framedCMatrixAt_f0`, and `f0CMatrixInv`.
2. **4-color Aztec diamond polynomials and EKLP Theorem 5.2 (`lines 903–1026`)**:
   `f0FPoly` (`AD_m^{(4)}`) and `f0OddFPoly`, coupled octahedron recurrences,
   `framedSeedAt_f0_x_inl`, `polyToCoeffField_f0FPoly`, `polyToCoeffField_f0OddFPoly`,
   and `k = 1..4` expansions.
3. **Stabilization, `f0LimitSeries`, parity split, and folding (`lines 949–953`, `1028–1111`)**:
   uniform `f0EvenOddCMatrix m` stabilization to `f0LimitSeries R` (Theorem 5.3, Prop. 5.5),
   literal `f0CMatrixInv (2 * m)` parity split (`4 * q + 2` vs `f0ParitySwap` at `4 * q`) with
   divergence witness `not_tendstoCoeffwise_f0CMatrixInv_even`, and folding `f0Fold` to
   `aztecGenFun2` and `conifoldLimitT R`.

## Source correspondence and formalization notes

`stable_cluster_variables_arxiv.tex`, Section 5 (`lines 863–1112`, Figure 6, Theorem 5.2,
Theorem 5.3, Proposition 5.5). Displayed polynomial coefficients (`lines 910–952`) match directly;
as in Section 3, the literal `C_{2m}⁻¹`-transformed even sequence splits into `4 * q + 2` and
`4 * q` subsequences related by `f0ParitySwap` (`0 ↔ 2`, `1 ↔ 3`), witnessed by
`not_tendstoCoeffwise_f0CMatrixInv_even`.
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

/-! ### 1. The Framed $F_0$ Quiver, Periodic Blocks, and $C$-Matrices -/

/-- Signed adjacency matrix of the $F_0$ quiver on `Fin 4` (`0 → 3 → 1 → 2 → 0`, weight `2`). -/
def f0QuiverMatrix : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
  else if (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2 else 0
theorem f0QuiverMatrix_def : f0QuiverMatrix = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
    else if (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2 else 0 :=
  by rfl
@[simp, grind =] theorem f0QuiverMatrix_apply (i j : Fin 4) : f0QuiverMatrix i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
    else if (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -2 else 0 :=
  by rfl
/-- `f0QuiverMatrix` is skew-symmetric. -/
theorem isSkewSymmetric_f0QuiverMatrix : IsSkewSymmetric f0QuiverMatrix :=
  isSkewSymmetric_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- Periodic mutation sequence `(0, 1, 2, 3, 0, 1, 2, 3, ...)` on `Fin 4`. -/
def modFourMutSeq (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
theorem modFourMutSeq_def (n : ℕ) : modFourMutSeq n = ⟨n % 4, Nat.mod_lt n (by decide)⟩ := by rfl
@[simp, grind =] theorem modFourMutSeq_zero : modFourMutSeq 0 = 0 := by rfl
@[simp, grind =] theorem modFourMutSeq_one : modFourMutSeq 1 = 1 := by rfl
@[simp, grind =] theorem modFourMutSeq_two : modFourMutSeq 2 = 2 := by rfl
@[simp, grind =] theorem modFourMutSeq_three : modFourMutSeq 3 = 3 := by rfl
@[simp, grind =] theorem modFourMutSeq_four_mul (q : ℕ) :
    modFourMutSeq (4 * q) = 0 := by ext; simp [modFourMutSeq_def]
@[simp, grind =] theorem modFourMutSeq_four_mul_add_one (q : ℕ) :
    modFourMutSeq (4 * q + 1) = 1 := by ext; simp [modFourMutSeq_def]
@[simp, grind =] theorem modFourMutSeq_four_mul_add_two (q : ℕ) :
    modFourMutSeq (4 * q + 2) = 2 := by ext; simp [modFourMutSeq_def]
@[simp, grind =] theorem modFourMutSeq_four_mul_add_three (q : ℕ) :
    modFourMutSeq (4 * q + 3) = 3 := by ext; simp [modFourMutSeq_def]

/-- Interleaved `4 × 4` block-diagonal matrix with `A` on `{0, 2}` and `B` on `{1, 3}`. -/
def blockDiagCMatrix (A B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => A 0 0 | 0, 2 => A 0 1 | 2, 0 => A 1 0 | 2, 2 => A 1 1
    | 1, 1 => B 0 0 | 1, 3 => B 0 1 | 3, 1 => B 1 0 | 3, 3 => B 1 1 | _, _ => 0
theorem blockDiagCMatrix_def (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    blockDiagCMatrix A B = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => A 0 0 | 0, 2 => A 0 1 | 2, 0 => A 1 0 | 2, 2 => A 1 1
      | 1, 1 => B 0 0 | 1, 3 => B 0 1 | 3, 1 => B 1 0 | 3, 3 => B 1 1 | _, _ => 0 := by rfl
@[simp, grind =] theorem blockDiagCMatrix_apply (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 4) :
    blockDiagCMatrix A B i j = match i.1, j.1 with
      | 0, 0 => A 0 0 | 0, 2 => A 0 1 | 2, 0 => A 1 0 | 2, 2 => A 1 1
      | 1, 1 => B 0 0 | 1, 3 => B 0 1 | 3, 1 => B 1 0 | 3, 3 => B 1 1 | _, _ => 0 := by rfl
@[simp] theorem blockDiagCMatrix_one : blockDiagCMatrix 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem blockDiagCMatrix_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    blockDiagCMatrix A₁ B₁ * blockDiagCMatrix A₂ B₂ = blockDiagCMatrix (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Parity-phase involution on `Fin 4` swapping `{0 ↔ 2}` and `{1 ↔ 3}`. -/
def f0ParitySwap : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
theorem f0ParitySwap_def : f0ParitySwap = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by rfl
@[simp, grind =] theorem f0ParitySwap_zero : f0ParitySwap 0 = 2 := by decide
@[simp, grind =] theorem f0ParitySwap_one : f0ParitySwap 1 = 3 := by decide
@[simp, grind =] theorem f0ParitySwap_two : f0ParitySwap 2 = 0 := by decide
@[simp, grind =] theorem f0ParitySwap_three : f0ParitySwap 3 = 1 := by decide
@[simp, grind =] theorem f0ParitySwap_f0ParitySwap (i : Fin 4) :
    f0ParitySwap (f0ParitySwap i) = i := by fin_cases i <;> decide
@[simp] theorem f0ParitySwap_symm : f0ParitySwap.symm = f0ParitySwap := by
  ext i; fin_cases i <;> decide

/-- Periodic 4-state mutable upper-left quiver block along `modFourMutSeq`. -/
def f0MutatedBlock (r : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ := match r.1 with
  | 0 => f0QuiverMatrix
  | 1 => Matrix.of ![![0, 0, 2, -2], ![0, 0, 2, -2], ![-2, -2, 0, 4], ![2, 2, -4, 0]]
  | 2 => -f0QuiverMatrix
  | _ => Matrix.of ![![0, 4, -2, -2], ![-4, 0, 2, 2], ![2, -2, 0, 0], ![2, -2, 0, 0]]
theorem f0MutatedBlock_def (r : Fin 4) : f0MutatedBlock r = match r.1 with
  | 0 => f0QuiverMatrix
  | 1 => Matrix.of ![![0, 0, 2, -2], ![0, 0, 2, -2], ![-2, -2, 0, 4], ![2, 2, -4, 0]]
  | 2 => -f0QuiverMatrix
  | _ => Matrix.of ![![0, 4, -2, -2], ![-4, 0, 2, 2], ![2, -2, 0, 0], ![2, -2, 0, 0]] := by rfl
@[simp, grind =] theorem f0MutatedBlock_zero : f0MutatedBlock 0 = f0QuiverMatrix := by rfl
@[simp, grind =] theorem f0MutatedBlock_one : f0MutatedBlock 1 =
    Matrix.of ![![0, 0, 2, -2], ![0, 0, 2, -2], ![-2, -2, 0, 4], ![2, 2, -4, 0]] := by rfl
@[simp, grind =] theorem f0MutatedBlock_two : f0MutatedBlock 2 = -f0QuiverMatrix := by rfl
@[simp, grind =] theorem f0MutatedBlock_three : f0MutatedBlock 3 =
    Matrix.of ![![0, 4, -2, -2], ![-4, 0, 2, 2], ![2, -2, 0, 0], ![2, -2, 0, 0]] := by rfl

/-- Explicit $C$-matrix `C_k` for the $F_0$ quiver along `modFourMutSeq`. -/
def f0CMatrix (k : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  blockDiagCMatrix (kroneckerCMatrix ((k + 1) / 2)) (kroneckerCMatrix (k / 2))
theorem f0CMatrix_def (k : ℕ) : f0CMatrix k =
    blockDiagCMatrix (kroneckerCMatrix ((k + 1) / 2)) (kroneckerCMatrix (k / 2)) := by rfl
/-- Explicit inverse $C$-matrix `C_k⁻¹` for the $F_0$ quiver along `modFourMutSeq`. -/
def f0CMatrixInv (k : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  blockDiagCMatrix (kroneckerCMatrixInv ((k + 1) / 2)) (kroneckerCMatrixInv (k / 2))
theorem f0CMatrixInv_def (k : ℕ) : f0CMatrixInv k =
    blockDiagCMatrix (kroneckerCMatrixInv ((k + 1) / 2)) (kroneckerCMatrixInv (k / 2)) := by rfl
/-- Uniform odd-convention $C$-matrix `blockDiagCMatrix (oddCMatrix m) (oddCMatrix m)`. -/
def f0EvenOddCMatrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  blockDiagCMatrix (oddCMatrix m) (oddCMatrix m)
theorem f0EvenOddCMatrix_def (m : ℕ) :
    f0EvenOddCMatrix m = blockDiagCMatrix (oddCMatrix m) (oddCMatrix m) := by rfl
@[simp] theorem f0CMatrix_mul_inv (k : ℕ) : f0CMatrix k * f0CMatrixInv k = 1 := by
  simp [f0CMatrix_def, f0CMatrixInv_def]
@[simp] theorem f0CMatrixInv_mul (k : ℕ) : f0CMatrixInv k * f0CMatrix k = 1 := by
  simp [f0CMatrix_def, f0CMatrixInv_def]
@[simp] theorem f0EvenOddCMatrix_mul_self (m : ℕ) :
    f0EvenOddCMatrix m * f0EvenOddCMatrix m = 1 := by simp [f0EvenOddCMatrix_def]
theorem f0CMatrixInv_four_mul_add_two (q : ℕ) :
    f0CMatrixInv (4 * q + 2) = f0EvenOddCMatrix (2 * q + 1) := by
  rw [f0CMatrixInv_def, f0EvenOddCMatrix_def, show (4 * q + 2 + 1) / 2 = 2 * q + 1 by omega,
    show (4 * q + 2) / 2 = 2 * q + 1 by omega, kroneckerCMatrixInv_two_mul_add_one]
theorem f0CMatrixInv_four_mul (q : ℕ) :
    f0CMatrixInv (4 * q) = (f0EvenOddCMatrix (2 * q)).submatrix f0ParitySwap id := by
  rw [f0CMatrixInv_def, f0EvenOddCMatrix_def, show (4 * q + 1) / 2 = 2 * q by omega,
    show (4 * q) / 2 = 2 * q by omega, kroneckerCMatrixInv_of_even (even_two_mul q)]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem f0CMatrixInv_two_mul_of_odd {m : ℕ} (hm : Odd m) :
    f0CMatrixInv (2 * m) = f0EvenOddCMatrix m := by
  obtain ⟨q, rfl⟩ := hm
  rw [show 2 * (2 * q + 1) = 4 * q + 2 by ring, f0CMatrixInv_four_mul_add_two]
theorem f0CMatrixInv_two_mul_of_even {m : ℕ} (hm : Even m) :
    f0CMatrixInv (2 * m) = (f0EvenOddCMatrix m).submatrix f0ParitySwap id := by
  obtain ⟨q, rfl⟩ := hm; rw [← two_mul, show 2 * (2 * q) = 4 * q by ring, f0CMatrixInv_four_mul]

/-- Explicit block formula for the `k`-step mutated framed $F_0$ quiver matrix. -/
def f0MutatedMatrix (k : ℕ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
  Matrix.fromBlocks (f0MutatedBlock (modFourMutSeq k)) (-(f0CMatrix k)ᵀ) (f0CMatrix k) 0
theorem f0MutatedMatrix_def (k : ℕ) : f0MutatedMatrix k =
    Matrix.fromBlocks (f0MutatedBlock (modFourMutSeq k)) (-(f0CMatrix k)ᵀ) (f0CMatrix k) 0 :=
  by rfl
@[simp, grind =] theorem f0MutatedMatrix_inl_inl (k : ℕ) (i j : Fin 4) :
    f0MutatedMatrix k (Sum.inl i) (Sum.inl j) = f0MutatedBlock (modFourMutSeq k) i j := by rfl
@[simp, grind =] theorem f0MutatedMatrix_inr_inl (k : ℕ) (i j : Fin 4) :
    f0MutatedMatrix k (Sum.inr i) (Sum.inl j) = f0CMatrix k i j := by rfl
@[simp, grind =] theorem f0MutatedMatrix_inl_inr (k : ℕ) (i j : Fin 4) :
    f0MutatedMatrix k (Sum.inl i) (Sum.inr j) = -f0CMatrix k j i := by rfl
@[simp, grind =] theorem f0MutatedMatrix_inr_inr (k : ℕ) (i j : Fin 4) :
    f0MutatedMatrix k (Sum.inr i) (Sum.inr j) = 0 := by rfl

private def kmE (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![-(2 * (n : ℤ) + 1), 2 * n], ![-(2 * (n : ℤ)), 2 * n - 1]]
private def kmO (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![2 * (n : ℤ) + 1, -(2 * (n : ℤ) + 2)], ![2 * n, -(2 * (n : ℤ) + 1)]]
private lemma km_even (n : ℕ) : kroneckerCMatrix (2 * n) = kmE n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmE, even_two_mul n]
private lemma km_odd (n : ℕ) : kroneckerCMatrix (2 * n + 1) = kmO n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kmO, Nat.not_even_iff_odd.mpr ⟨n, rfl⟩]; ring
private lemma f0CMatrix_4q (q : ℕ) : f0CMatrix (4 * q) = blockDiagCMatrix (kmE q) (kmE q) := by
  rw [f0CMatrix_def, show (4*q+1)/2 = 2*q by omega, show (4*q)/2 = 2*q by omega, km_even]
private lemma f0CMatrix_4q1 (q : ℕ) : f0CMatrix (4 * q + 1) = blockDiagCMatrix (kmO q) (kmE q) := by
  rw [f0CMatrix_def, show (4*q+1+1)/2 = 2*q+1 by omega, show (4*q+1)/2 = 2*q by omega, km_even,
    km_odd]
private lemma f0CMatrix_4q2 (q : ℕ) : f0CMatrix (4 * q + 2) = blockDiagCMatrix (kmO q) (kmO q) := by
  rw [f0CMatrix_def, show (4*q+2+1)/2 = 2*q+1 by omega, show (4*q+2)/2 = 2*q+1 by omega, km_odd]
private lemma f0CMatrix_4q3 (q : ℕ) :
    f0CMatrix (4 * q + 3) = blockDiagCMatrix (kmE (q + 1)) (kmO q) := by
  rw [f0CMatrix_def, show (4*q+3+1)/2 = 2*(q+1) by omega, show (4*q+3)/2 = 2*q+1 by omega, km_even,
    km_odd]
private lemma f0CMatrix_col_nonpos (k : ℕ) (u : Fin 4) : f0CMatrix k u (modFourMutSeq k) ≤ 0 := by
  set q := k / 4; rcases (by omega : k = 4*q ∨ k = 4*q+1 ∨ k = 4*q+2 ∨ k = 4*q+3) with h|h|h|h <;>
    rw [h] <;> fin_cases u <;> simp [f0CMatrix_4q, f0CMatrix_4q1, f0CMatrix_4q2, f0CMatrix_4q3, kmE,
      kmO] <;> omega
private lemma isSkewSymmetric_f0MutatedMatrix (k : ℕ) : IsSkewSymmetric (f0MutatedMatrix k) := by
  have hb : ∀ r : Fin 4, IsSkewSymmetric (f0MutatedBlock r) := fun r ↦
    isSkewSymmetric_iff.mpr fun i j ↦ by fin_cases r <;> fin_cases i <;> fin_cases j <;> decide
  rw [f0MutatedMatrix_def, isSkewSymmetric_def, Matrix.fromBlocks_transpose,
    (hb (modFourMutSeq k)).transpose_eq, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_neg, neg_neg, neg_zero]
private lemma f0MutatedMatrix_step (k : ℕ) :
    matrixMutation (Function.Embedding.refl (Fin 4 ⊕ Fin 4)) (f0MutatedMatrix k)
      (Sum.inl (modFourMutSeq k)) = f0MutatedMatrix (k + 1) := by
  set M := matrixMutation (Function.Embedding.refl (Fin 4 ⊕ Fin 4)) (f0MutatedMatrix k)
    (Sum.inl (modFourMutSeq k))
  have hM := (isSkewSymmetric_f0MutatedMatrix k).matrixMutation (Sum.inl (modFourMutSeq k))
  have hN := isSkewSymmetric_f0MutatedMatrix (k + 1)
  have hmp : ∀ {a b : ℤ}, a ≤ 0 → a⁺ * b⁺ - a⁻ * b⁻ = a * b⁻ := fun {a b} ha ↦ by
    rw [posPart_eq_zero.mpr ha, zero_mul, zero_sub, ← neg_neg a, negPart_neg,
      posPart_eq_self.mpr (neg_nonneg.mpr ha), neg_neg, neg_mul, neg_neg]
  set q := k / 4; have hr : k = 4 * q ∨ k = 4 * q + 1 ∨ k = 4 * q + 2 ∨ k = 4 * q + 3 := by omega
  have hinr : ∀ u v : Fin 4,
      M (Sum.inr u) (Sum.inl v) = f0MutatedMatrix (k + 1) (Sum.inr u) (Sum.inl v) := fun u v ↦ by
    simp only [M, matrixMutation_apply, Function.Embedding.refl_apply, f0MutatedMatrix_inr_inl,
      f0MutatedMatrix_inl_inl, reduceCtorEq, false_or, Sum.inl.injEq]
    split_ifs with hvr <;> [skip; rw [add_sub_assoc, hmp (f0CMatrix_col_nonpos k u)]] <;>
      rcases hr with h | h | h | h <;> rw [h] at hvr ⊢ <;> fin_cases u <;> fin_cases v <;>
      simp [show 4 * q + 3 + 1 = 4 * (q + 1) by ring, f0CMatrix_4q, f0CMatrix_4q1, f0CMatrix_4q2,
        f0CMatrix_4q3, kmE, kmO] at hvr ⊢ <;> ring
  ext (u | u) (v | v)
  · have hb : ∀ r : Fin 4, matrixMutation (Function.Embedding.refl (Fin 4))
        (f0MutatedBlock r) r = f0MutatedBlock (r + 1) := fun r ↦ by
      fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [matrixMutation_apply, f0QuiverMatrix_apply]
    have hq : modFourMutSeq (k + 1) = modFourMutSeq k + 1 := by
      ext; simp [modFourMutSeq_def, Fin.val_add, Nat.add_mod]
    simpa [M, matrixMutation_apply, hq] using
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A u v) (hb (modFourMutSeq k))
  · rw [← neg_inj, ← hM.apply (Sum.inl u) (Sum.inr v), ← hN.apply (Sum.inl u) (Sum.inr v)]
    exact hinr v u
  · exact hinr u v
  · simp only [M, matrixMutation_apply, Function.Embedding.refl_apply, f0MutatedMatrix_inr_inr,
      f0MutatedMatrix_inr_inl, f0MutatedMatrix_inl_inr, reduceCtorEq, or_self, ↓reduceIte, zero_add]
    rw [posPart_eq_zero.mpr (f0CMatrix_col_nonpos k u),
      negPart_eq_zero.mpr (neg_nonneg.mpr (f0CMatrix_col_nonpos k v)), zero_mul, mul_zero, sub_zero]

/-- Exact formula for `framedQuiverMatrixAt modFourMutSeq f0QuiverMatrix k`. -/
theorem framedQuiverMatrixAt_f0 (k : ℕ) :
    framedQuiverMatrixAt modFourMutSeq f0QuiverMatrix k = f0MutatedMatrix k := by
  induction k with
  | zero => ext (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;> simp [f0CMatrix_def]
  | succ k ih => rw [framedQuiverMatrixAt_succ, ih]; exact f0MutatedMatrix_step k
/-- Exact formula for `framedCMatrixAt modFourMutSeq f0QuiverMatrix k`. -/
theorem framedCMatrixAt_f0 (k : ℕ) :
    framedCMatrixAt modFourMutSeq f0QuiverMatrix k = f0CMatrix k := by
  ext i j; rw [framedCMatrixAt_apply, framedQuiverMatrixAt_f0, f0MutatedMatrix_inr_inl]
/-- Specialization of `framedCMatrixAt_f0` at even step `2 * m`. -/
theorem framedCMatrixAt_f0_two_mul (m : ℕ) :
    framedCMatrixAt modFourMutSeq f0QuiverMatrix (2 * m) =
      blockDiagCMatrix (kroneckerCMatrix m) (kroneckerCMatrix m) := by
  rw [framedCMatrixAt_f0, f0CMatrix_def, show (2*m+1)/2 = m by omega, show (2*m)/2 = m by omega]

/-! ### 2. 4-Color $F$-Polynomials, Octahedron Recurrences, and EKLP Theorem 5.2 -/

/-- Sequence of $F_0$ $F$-variables `F_k ∈ CoeffField (Fin 4) R`. -/
noncomputable def f0FVar (R : Type*) [CommRing R] [IsDomain R] : ℕ → CoeffField (Fin 4) R :=
  framedFVar (R := R) modFourMutSeq f0QuiverMatrix
theorem f0FVar_def (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    f0FVar R k = framedFVar (R := R) modFourMutSeq f0QuiverMatrix k := by rfl
@[simp, grind =] theorem f0FVar_zero (R : Type*) [CommRing R] [IsDomain R] :
    f0FVar R 0 = 1 := framedFVar_zero _ _

/-- 4-color Aztec diamond pyramid polynomial `f0FPoly R m` corresponding to `F_{2m}` in the
un-reindexed mutation sequence. -/
noncomputable def f0FPoly (R : Type*) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin 4) R :=
  aztecGenFun4 m (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
theorem f0FPoly_def (R : Type*) [CommSemiring R] (m : ℕ) : f0FPoly R m =
    aztecGenFun4 m (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) :=
  by rfl
/-- Partner 4-color Aztec diamond polynomial `f0OddFPoly R m` governing odd-indexed steps. -/
noncomputable def f0OddFPoly (R : Type*) [CommSemiring R] (m : ℕ) : MvPolynomial (Fin 4) R :=
  aztecGenFun4 m (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 3) (MvPolynomial.X 2)
theorem f0OddFPoly_def (R : Type*) [CommSemiring R] (m : ℕ) : f0OddFPoly R m =
    aztecGenFun4 m (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 3) (MvPolynomial.X 2) :=
  by rfl
@[simp, grind =] theorem f0FPoly_zero (R : Type*) [CommSemiring R] :
    f0FPoly R 0 = 1 := aztecGenFun4_zero _ _ _ _
@[simp, grind =] theorem f0OddFPoly_zero (R : Type*) [CommSemiring R] :
    f0OddFPoly R 0 = 1 := aztecGenFun4_zero _ _ _ _
@[simp, grind =] theorem f0FPoly_one (R : Type*) [CommSemiring R] :
    f0FPoly R 1 = 1 + MvPolynomial.X 1 := aztecGenFun4_one _ _ _ _
@[simp, grind =] theorem f0OddFPoly_one (R : Type*) [CommSemiring R] :
    f0OddFPoly R 1 = 1 + MvPolynomial.X 0 := aztecGenFun4_one _ _ _ _

/-- Coupled 4-color octahedron recurrence for `f0FPoly R` (`1 ≤ m`). -/
theorem f0FPoly_octahedron (R : Type*) [CommSemiring R] {m : ℕ} (hm : 1 ≤ m) :
    f0FPoly R (m + 1) * f0FPoly R (m - 1) = (f0FPoly R m) ^ 2 +
      MvPolynomial.X 1 ^ (m + 1) * MvPolynomial.X 3 ^ m * (f0OddFPoly R m) ^ 2 :=
  aztecGenFun4_octahedron hm (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 3)
/-- Coupled 4-color octahedron recurrence for `f0OddFPoly R` (`1 ≤ m`). -/
theorem f0OddFPoly_octahedron (R : Type*) [CommSemiring R] {m : ℕ} (hm : 1 ≤ m) :
    f0OddFPoly R (m + 1) * f0OddFPoly R (m - 1) = (f0OddFPoly R m) ^ 2 +
      MvPolynomial.X 0 ^ (m + 1) * MvPolynomial.X 2 ^ m * (f0FPoly R m) ^ 2 :=
  aztecGenFun4_octahedron hm (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 3)
    (MvPolynomial.X 2)

private noncomputable def qVec (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d
private noncomputable def aztecExp {m : ℕ} (P : AztecPyramidPartition m) : Fin 4 →₀ ℕ :=
  qVec P.yellowRemovedCount P.whiteRemovedCount P.blueRemovedCount P.blackRemovedCount
private lemma qVec_eq_iff (a b c d : ℕ) (e : Fin 4 →₀ ℕ) :
    qVec a b c d = e ↔ a = e 0 ∧ b = e 1 ∧ c = e 2 ∧ d = e 3 :=
  ⟨fun h ↦ ⟨by simpa [qVec] using congrArg (· 0) h, by simpa [qVec] using congrArg (· 1) h,
      by simpa [qVec] using congrArg (· 2) h, by simpa [qVec] using congrArg (· 3) h⟩,
   fun ⟨h0, h1, h2, h3⟩ ↦ by ext i; fin_cases i <;> simp [qVec, h0, h1, h2, h3]⟩
private lemma qVec_inj (a b c d u v w z : ℕ) :
    qVec a b c d = qVec u v w z ↔ a = u ∧ b = v ∧ c = w ∧ d = z := by
  rw [qVec_eq_iff]; simp [qVec]
private lemma f0FPoly_eq_sum_monomial (R : Type*) [CommSemiring R] (m : ℕ) :
    f0FPoly R m = ∑ P : AztecPyramidPartition m, MvPolynomial.monomial (aztecExp P) (1 : R) := by
  rw [f0FPoly_def, aztecGenFun4_def]; exact Fintype.sum_congr _ _ fun P ↦ by
    simp only [aztecExp, qVec, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul]

/-- Exact coefficient of `f0FPoly R m` at exponent `d : Fin 4 →₀ ℕ`. -/
theorem f0FPoly_coeff_eq_card (R : Type*) [CommSemiring R] (m : ℕ) (d : Fin 4 →₀ ℕ) :
    (f0FPoly R m).coeff d = ((Finset.univ.filter fun P : AztecPyramidPartition m ↦
      P.yellowRemovedCount = d 0 ∧ P.whiteRemovedCount = d 1 ∧
      P.blueRemovedCount = d 2 ∧ P.blackRemovedCount = d 3).card : R) := by
  classical rw [f0FPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [aztecExp, MvPolynomial.coeff_monomial, qVec_eq_iff, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

@[simp, grind =] theorem f0FPoly_coeff_zero (R : Type*) [CommSemiring R] (m : ℕ) :
    (f0FPoly R m).coeff 0 = 1 := by
  rw [f0FPoly_coeff_eq_card, show (Finset.univ.filter fun P : AztecPyramidPartition m ↦
      P.yellowRemovedCount = (0 : Fin 4 →₀ ℕ) 0 ∧ P.whiteRemovedCount = (0 : Fin 4 →₀ ℕ) 1 ∧
      P.blueRemovedCount = (0 : Fin 4 →₀ ℕ) 2 ∧ P.blackRemovedCount = (0 : Fin 4 →₀ ℕ) 3) =
      {AztecPyramidPartition.empty m} from by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.coe_zero,
      Pi.zero_apply, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hw, _, _⟩ ↦ (AztecPyramidPartition.eq_empty_iff_evenRemoved_eq_empty P).mpr
      (Finset.card_eq_zero.mp (by have := P.whiteRemovedCount_add_yellowRemovedCount; omega)),
      fun h ↦ by subst h; simp⟩, Finset.card_singleton, Nat.cast_one]

theorem f0FPoly_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (m : ℕ) :
    f0FPoly R m ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff 0) h; simp at hc

@[simp, grind =] theorem f0OddFPoly_coeff_zero (R : Type*) [CommSemiring R] (m : ℕ) :
    (f0OddFPoly R m).coeff 0 = 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hr : f0OddFPoly R m = MvPolynomial.rename σ (f0FPoly R m) := by
    rw [f0OddFPoly_def, f0FPoly_def, map_aztecGenFun4]; simp only [MvPolynomial.rename_X]
    rw [show σ 0 = 1 by decide, show σ 1 = 0 by decide, show σ 2 = 3 by decide,
      show σ 3 = 2 by decide]
  rw [hr, ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
    MvPolynomial.constantCoeff_eq, f0FPoly_coeff_zero]
theorem f0OddFPoly_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (m : ℕ) :
    f0OddFPoly R m ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff 0) h; simp at hc

private lemma f0_exchange_at (R : Type*) [CommRing R] (k : ℕ)
    (x : Fin 4 ⊕ Fin 4 → CoeffField (Fin 4) R) (hxr : ∀ i, x (Sum.inr i) = frozenY i) :
    let q := k / 4; clusterExchangeBinomial x (f0MutatedMatrix k) (Sum.inl (modFourMutSeq k)) =
      match k % 4 with
      | 0 => x (Sum.inl 2)^2 + frozenY 0^(2*q + 1) * frozenY 2^(2*q) * x (Sum.inl 3)^2
      | 1 => x (Sum.inl 3)^2 + frozenY 1^(2*q + 1) * frozenY 3^(2*q) * x (Sum.inl 2)^2
      | 2 => x (Sum.inl 0)^2 + frozenY 0^(2*q + 2) * frozenY 2^(2*q + 1) * x (Sum.inl 1)^2
      | _ => x (Sum.inl 1)^2 + frozenY 1^(2*q + 2) * frozenY 3^(2*q + 1) * x (Sum.inl 0)^2 := by
  set q := k / 4
  have hpos : ∀ {z : ℤ}, z ≤ 0 → z⁺.toNat = 0 := fun hz ↦ by rw [posPart_eq_zero.mpr hz]; rfl
  have hneg : ∀ {z : ℤ}, z ≤ 0 → z⁻.toNat = (-z).toNat := fun {z} hz ↦ by
    rw [← neg_neg z, negPart_neg, posPart_eq_self.mpr (by omega), neg_neg]
  have hp1 : ((-1 + -(2 * (q : ℤ)))⁺).toNat = 0 := hpos (by omega)
  have hn1 : ((-1 + -(2 * (q : ℤ)))⁻).toNat = 2 * q + 1 := by rw [hneg (by omega)]; omega
  have hp2 : ((-2 + -(2 * (q : ℤ)))⁺).toNat = 0 := hpos (by omega)
  have hn2 : ((-2 + -(2 * (q : ℤ)))⁻).toNat = 2 * q + 2 := by rw [hneg (by omega)]; omega
  have h2q : ((2 * (q : ℤ)).toNat) = 2 * q := by omega
  rcases (by omega : k = 4*q ∨ k = 4*q+1 ∨ k = 4*q+2 ∨ k = 4*q+3) with h | h | h | h <;> rw [h] <;>
    simp [clusterExchangeBinomial_def, clusterPosMonomial_def, clusterNegMonomial_def,
      Fintype.prod_sum_type, Fin.prod_univ_four, hxr, f0CMatrix_4q, f0CMatrix_4q1, f0CMatrix_4q2,
      f0CMatrix_4q3, kmE, kmO, show (4*q)%4 = 0 by omega, show (4*q+1)%4 = 1 by omega,
      show (4*q+2)%4 = 2 by omega, show (4*q+3)%4 = 3 by omega, hp1, hn1, hp2, hn2, h2q] <;> ring

private lemma f0_oct_odd_even (R : Type*) [CommRing R] (q : ℕ) :
    polyToCoeffField (f0OddFPoly R (2 * q + 1)) * polyToCoeffField (f0OddFPoly R (2 * q - 1)) =
      polyToCoeffField (f0OddFPoly R (2 * q)) ^ 2 +
        frozenY 0 ^ (2 * q + 1) * frozenY 2 ^ (2 * q) *
          polyToCoeffField (f0FPoly R (2 * q)) ^ 2 := by
  rcases q with _ | q
  · simp [f0OddFPoly_one]
  · have h := congrArg (polyToCoeffField (K := Fin 4) (R := R))
      (f0OddFPoly_octahedron R (m := 2 * (q + 1)) (by omega))
    simp only [map_mul, map_add, map_pow, polyToCoeffField_X] at h
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega] at h ⊢; rw [h]

private lemma f0_oct_even_even (R : Type*) [CommRing R] (q : ℕ) :
    polyToCoeffField (f0FPoly R (2 * q + 1)) * polyToCoeffField (f0FPoly R (2 * q - 1)) =
      polyToCoeffField (f0FPoly R (2 * q)) ^ 2 +
        frozenY 1 ^ (2 * q + 1) * frozenY 3 ^ (2 * q) *
          polyToCoeffField (f0OddFPoly R (2 * q)) ^ 2 := by
  rcases q with _ | q
  · simp [f0FPoly_one]
  · have h := congrArg (polyToCoeffField (K := Fin 4) (R := R))
      (f0FPoly_octahedron R (m := 2 * (q + 1)) (by omega))
    simp only [map_mul, map_add, map_pow, polyToCoeffField_X] at h
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega] at h ⊢; rw [h]

/-- Simultaneous 4-tuple state evolution formula for all mutable cluster variables of
`framedSeedAt modFourMutSeq f0QuiverMatrix k` (`k = 4 * q + k % 4`). -/
theorem framedSeedAt_f0_x_inl (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    let q := k / 4; let r := k % 4
    (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl 0) =
        (if r = 0 then polyToCoeffField (f0OddFPoly R (2 * q - 1))
          else polyToCoeffField (f0OddFPoly R (2 * q + 1))) ∧
      (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl 1) =
        (if r < 2 then polyToCoeffField (f0FPoly R (2 * q - 1))
          else polyToCoeffField (f0FPoly R (2 * q + 1))) ∧
      (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl 2) =
        (if r < 3 then polyToCoeffField (f0OddFPoly R (2 * q))
          else polyToCoeffField (f0OddFPoly R (2 * q + 2))) ∧
      (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl 3) =
        polyToCoeffField (f0FPoly R (2 * q)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩; set q := k / 4
    have hneF : ∀ n, polyToCoeffField (f0FPoly R n) ≠ (0 : CoeffField (Fin 4) R) := fun n h ↦
      f0FPoly_ne_zero R n (polyToCoeffField_eq_zero_iff.mp h)
    have hneO : ∀ n, polyToCoeffField (f0OddFPoly R n) ≠ (0 : CoeffField (Fin 4) R) := fun n h ↦
      f0OddFPoly_ne_zero R n (polyToCoeffField_eq_zero_iff.mp h)
    have hex := f0_exchange_at R k (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x
      (framedSeedAt_x_inr _ _ _)
    rw [← framedQuiverMatrixAt_f0 k,
      ← framedSeedAt_B (R := R) modFourMutSeq f0QuiverMatrix k] at hex
    have hsame : ∀ v, modFourMutSeq k = v →
        (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl v) ≠ 0 →
        (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix (k + 1)).x (Sum.inl v) *
          (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl v) =
          clusterExchangeBinomial (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x
            (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).B
            (Sum.inl (modFourMutSeq k)) := fun v hv hne ↦ by
      rw [framedSeedAt_succ, ← hv, ClusterSeed.mutate_x_same_mul (by rwa [hv])]
    have hother : ∀ v ≠ modFourMutSeq k,
        (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix (k + 1)).x (Sum.inl v) =
          (framedSeedAt (R := R) modFourMutSeq f0QuiverMatrix k).x (Sum.inl v) := fun v hv ↦ by
      rw [framedSeedAt_succ, ClusterSeed.mutate_x_of_ne _ (by simpa using hv)]
    rcases (by omega : k = 4*q ∨ k = 4*q+1 ∨ k = 4*q+2 ∨ k = 4*q+3) with hk | hk | hk | hk
    · have hm := hsame 0 (by rw [hk, modFourMutSeq_four_mul]); rw [hk] at hex h0 h1 h2 h3 hm hother
      simp only [Nat.mul_mod_right, Nat.mul_div_right q (by decide : 0 < 4), ↓reduceIte,
        show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide] at hex h0 h1 h2
      have hmul := hm (by rw [h0]; exact hneO _)
      rw [h0, hex, h2, h3, ← f0_oct_odd_even] at hmul
      rw [hk]; simp only [show (4*q+1)/4 = q by omega, show (4*q+1)%4 = 1 by omega, Nat.one_ne_zero,
        ↓reduceIte, show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide]
      exact ⟨mul_right_cancel₀ (hneO _) hmul, (hother 1 (by simp)).trans h1,
        (hother 2 (by simp)).trans h2, (hother 3 (by simp)).trans h3⟩
    · have hm := hsame 1 (by rw [hk, modFourMutSeq_four_mul_add_one])
      rw [hk] at hex h0 h1 h2 h3 hm hother
      simp only [show (4*q+1)%4 = 1 by omega, show (4*q+1)/4 = q by omega, Nat.one_ne_zero,
        ↓reduceIte, show (1 : ℕ) < 2 by decide, show (1 : ℕ) < 3 by decide] at hex h0 h1 h2
      have hmul := hm (by rw [h1]; exact hneF _)
      rw [h1, hex, h2, h3, ← f0_oct_even_even] at hmul
      rw [hk]; simp only [show (4*q+1+1)/4 = q by omega, show (4*q+1+1)%4 = 2 by omega,
        OfNat.ofNat_ne_zero, lt_self_iff_false, ↓reduceIte, show (2 : ℕ) < 3 by decide]
      exact ⟨(hother 0 (by simp)).trans h0, mul_right_cancel₀ (hneF _) hmul,
        (hother 2 (by simp)).trans h2, (hother 3 (by simp)).trans h3⟩
    · have hm := hsame 2 (by rw [hk, modFourMutSeq_four_mul_add_two])
      rw [hk] at hex h0 h1 h2 h3 hm hother
      simp only [show (4*q+2)%4 = 2 by omega, show (4*q+2)/4 = q by omega, OfNat.ofNat_ne_zero,
        lt_self_iff_false, ↓reduceIte, show (2 : ℕ) < 3 by decide] at hex h0 h1 h2
      have hrec := congrArg (polyToCoeffField (K := Fin 4) (R := R))
        (f0OddFPoly_octahedron R (m := 2 * q + 1) (by omega))
      simp only [map_mul, map_add, map_pow, polyToCoeffField_X, Nat.add_sub_cancel] at hrec
      have hmul := hm (by rw [h2]; exact hneO _)
      rw [h2, hex, h0, h1, show 2 * q + 2 = 2 * q + 1 + 1 by ring, ← hrec] at hmul
      rw [hk]; simp only [show (4*q+2+1)/4 = q by omega, show (4*q+2+1)%4 = 3 by omega,
        OfNat.ofNat_ne_zero, show ¬ (3 : ℕ) < 2 by decide, lt_self_iff_false, ↓reduceIte]
      exact ⟨(hother 0 (by simp)).trans h0, (hother 1 (by simp)).trans h1,
        by rw [show 2 * q + 2 = 2 * q + 1 + 1 by ring]; exact mul_right_cancel₀ (hneO _) hmul,
        (hother 3 (by simp)).trans h3⟩
    · have hm := hsame 3 (by rw [hk, modFourMutSeq_four_mul_add_three])
      rw [hk] at hex h0 h1 h2 h3 hm hother
      simp only [show (4*q+3)%4 = 3 by omega, show (4*q+3)/4 = q by omega, OfNat.ofNat_ne_zero,
        show ¬ (3 : ℕ) < 2 by decide, lt_self_iff_false, ↓reduceIte] at hex h0 h1 h2
      have hrec := congrArg (polyToCoeffField (K := Fin 4) (R := R))
        (f0FPoly_octahedron R (m := 2 * q + 1) (by omega))
      simp only [map_mul, map_add, map_pow, polyToCoeffField_X, Nat.add_sub_cancel] at hrec
      have hmul := hm (by rw [h3]; exact hneF _)
      rw [h3, hex, h0, h1, show 2 * q + 2 = 2 * q + 1 + 1 by ring, ← hrec] at hmul
      rw [hk]; simp only [show (4*q+3+1)/4 = q+1 by omega, show (4*q+3+1)%4 = 0 by omega,
        ↓reduceIte, show (0 : ℕ) < 2 by decide, show (0 : ℕ) < 3 by decide,
        show 2*(q+1) = 2*q+1+1 by omega]
      exact ⟨(hother 0 (by simp)).trans h0, (hother 1 (by simp)).trans h1,
        (hother 2 (by simp)).trans h2, mul_right_cancel₀ (hneF _) hmul⟩

/-- `f0FPoly R m` evaluates to the even-indexed cluster $F$-variable `f0FVar R (2 * m)` in
`CoeffField (Fin 4) R`. -/
theorem polyToCoeffField_f0FPoly (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    polyToCoeffField (f0FPoly R m) = f0FVar R (2 * m) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [f0FVar_def, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, framedFVar_succ]
    have hx := framedSeedAt_f0_x_inl R (2 * m + 2)
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h2 := hx.2.1; simp only [show 2*(q+q)+2 = 4*q+2 by ring, show (4*q+2)%4 = 2 by omega,
        show (4*q+2)/4 = q by omega, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte] at h2
      rw [show 2*(q+q)+1 = 4*q+1 by ring, modFourMutSeq_four_mul_add_one,
        show 4*q+1+1 = 4*q+2 by ring, show q+q+1 = 2*q+1 by ring]; exact h2.symm
    · have h3 := hx.2.2.2; simp only [show 2*(2*q+1)+2 = 4*(q+1) by ring,
        show 4*(q+1)/4 = q+1 by omega] at h3
      rw [show 2*(2*q+1)+1 = 4*q+3 by ring, modFourMutSeq_four_mul_add_three,
        show 4*q+3+1 = 4*(q+1) by ring, show 2*q+1+1 = 2*(q+1) by ring]; exact h3.symm

/-- Partner identity for odd-indexed $F$-variables: `f0OddFPoly R (m + 1)` evaluates to
`f0FVar R (2 * m + 1)`. -/
theorem polyToCoeffField_f0OddFPoly (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    polyToCoeffField (f0OddFPoly R (m + 1)) = f0FVar R (2 * m + 1) := by
  rw [f0FVar_def, framedFVar_succ]; have hx := framedSeedAt_f0_x_inl R (2 * m + 1)
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h0 := hx.1; simp only [show 2*(q+q)+1 = 4*q+1 by ring, show (4*q+1)%4 = 1 by omega,
      one_ne_zero, ↓reduceIte, show (4*q+1)/4 = q by omega] at h0
    rw [show 2*(q+q) = 4*q by ring, modFourMutSeq_four_mul, show q+q+1 = 2*q+1 by ring]
    exact h0.symm
  · have h2 := hx.2.2.1; simp only [show 2*(2*q+1)+1 = 4*q+3 by ring, show (4*q+3)%4 = 3 by omega,
      lt_self_iff_false, ↓reduceIte, show (4*q+3)/4 = q by omega] at h2
    rw [show 2*(2*q+1) = 4*q+2 by ring, modFourMutSeq_four_mul_add_two,
      show 4*q+2+1 = 4*q+3 by ring, show 2*q+1+1 = 2*q+2 by ring]; exact h2.symm

private noncomputable def quadPoly (R : Type*) [CommSemiring R]
    (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : MvPolynomial (Fin 4) R :=
  (L.map fun t ↦ (t.1 : MvPolynomial (Fin 4) R) * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2.1 * MvPolynomial.X 2 ^ t.2.2.2.1 * MvPolynomial.X 3 ^ t.2.2.2.2).sum
private lemma quadMonomial (R : Type*) [CommSemiring R] (c a b c0 d : ℕ) :
    (c : MvPolynomial (Fin 4) R) * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ c0 * MvPolynomial.X 3 ^ d =
      MvPolynomial.monomial (qVec a b c0 d) (c : R) := by
  simp only [qVec, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial]
private lemma coeff_quadPoly (R : Type*) [CommSemiring R] (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (u v w z : ℕ) : (quadPoly R L).coeff (qVec u v w z) =
      ((L.map fun t ↦ if t.2 = (u, v, w, z) then t.1 else 0).sum : R) := by
  induction L with
  | nil => simp [quadPoly]
  | cons t ts ih =>
    classical
    have hiff : (t.2.1 = u ∧ t.2.2.1 = v ∧ t.2.2.2.1 = w ∧ t.2.2.2.2 = z) ↔
        t.2 = (u, v, w, z) := by simp [Prod.ext_iff]
    simp only [quadPoly, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply] at ih ⊢
    rw [ih, quadMonomial, MvPolynomial.coeff_monomial]; simp only [qVec_inj, hiff]

private lemma polyMatrixTransform_quad {R : Type*} [CommSemiring R] (U M : Matrix (Fin 4) (Fin 4) ℤ)
    (hU : U = M) (L : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
    (hL : ∀ t ∈ L, ∀ i : Fin 4,
      M i 0 * t.2.1.1 + M i 1 * t.2.1.2.1 + M i 2 * t.2.1.2.2.1 + M i 3 * t.2.1.2.2.2 =
        ((if i = 0 then t.2.2.1 else if i = 1 then t.2.2.2.1
          else if i = 2 then t.2.2.2.2.1 else t.2.2.2.2.2 : ℕ) : ℤ)) :
    polyMatrixTransform U (quadPoly R (L.map fun t ↦ (t.1, t.2.1))) =
      quadPoly R (L.map fun t ↦ (t.1, t.2.2)) := by
  rw [hU]
  suffices h : ∀ L' : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)),
      (∀ t ∈ L', ∀ i : Fin 4, M i 0 * t.2.1.1 + M i 1 * t.2.1.2.1 + M i 2 * t.2.1.2.2.1 +
        M i 3 * t.2.1.2.2.2 = ((if i = 0 then t.2.2.1 else if i = 1 then t.2.2.2.1
          else if i = 2 then t.2.2.2.2.1 else t.2.2.2.2.2 : ℕ) : ℤ)) →
      NonnegTransformedSupport M (quadPoly R (L'.map fun t ↦ (t.1, t.2.1))) ∧
        polyMatrixTransform M (quadPoly R (L'.map fun t ↦ (t.1, t.2.1))) =
          quadPoly R (L'.map fun t ↦ (t.1, t.2.2)) from (h L hL).2
  intro L' hL'; induction L' with
  | nil => simp [quadPoly]
  | cons t ts ih =>
    have ht : ∀ i : Fin 4, transformExp M (qVec t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2) i =
        (qVec t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 i : ℤ) := fun i ↦ by
      have hti := hL' t List.mem_cons_self i
      rw [transformExp_apply, Fin.sum_univ_four]; simp only [qVec]; fin_cases i <;> simpa using hti
    have hts := ih fun s hs ↦ hL' s (List.mem_cons_of_mem t hs)
    have hmon := quadMonomial R t.1 t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2
    have he : (transformExp M (qVec t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2)).mapRange Int.toNat
        rfl = qVec t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
      ext i; rw [Finsupp.mapRange_apply, ht i, Int.toNat_natCast]
    have hnn_hd : NonnegTransformedSupport M ((t.1 : MvPolynomial (Fin 4) R) *
        MvPolynomial.X 0 ^ t.2.1.1 * MvPolynomial.X 1 ^ t.2.1.2.1 * MvPolynomial.X 2 ^ t.2.1.2.2.1 *
        MvPolynomial.X 3 ^ t.2.1.2.2.2) := by
      rw [hmon, nonnegTransformedSupport_iff]; intro d hd i
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [ht i]; exact Int.natCast_nonneg _
    simp only [quadPoly, List.map_cons, List.sum_cons] at hts ⊢
    exact ⟨hnn_hd.add hts.1, by
      rw [polyMatrixTransform_add hnn_hd hts.1, hts.2, hmon, polyMatrixTransform_monomial, he,
        ← quadMonomial]⟩

/-- Explicit polynomial expansion of `f0OddFPoly R 2`. -/
theorem f0OddFPoly_two (R : Type*) [CommSemiring R] :
    f0OddFPoly R 2 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2 +
      2 * MvPolynomial.X 0 + 1 := by
  have h := f0OddFPoly_octahedron R (m := 1) le_rfl
  rw [f0OddFPoly_zero, f0OddFPoly_one, f0FPoly_one, mul_one, pow_one] at h; rw [h]; ring

/-- Explicit polynomial expansion of `f0FPoly R 2`. -/
theorem f0FPoly_two (R : Type*) [CommSemiring R] :
    f0FPoly R 2 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 + MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 1 + 1 := by
  have h := f0FPoly_octahedron R (m := 1) le_rfl
  rw [f0FPoly_zero, f0FPoly_one, f0OddFPoly_one, mul_one, pow_one] at h; rw [h]; ring

private lemma kroneckerCMatrixInv_0 : kroneckerCMatrixInv 0 = Matrix.of ![![-1, 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Even.zero]
private lemma kroneckerCMatrixInv_1 : kroneckerCMatrixInv 1 = Matrix.of ![![1, -2], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.not_even_one]
private lemma kroneckerCMatrixInv_2 : kroneckerCMatrixInv 2 = Matrix.of ![![1, -2], ![2, -3]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transformed polynomial `polyMatrixTransform (f0CMatrixInv 1) (f0OddFPoly R 1) = y₀ + 1`. -/
theorem polyMatrixTransform_f0_one (R : Type*) [CommSemiring R] :
    polyMatrixTransform (f0CMatrixInv 1) (f0OddFPoly R 1) = MvPolynomial.X 0 + 1 := by
  let L : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    [(1, (1, 0, 0, 0), (1, 0, 0, 0)), (1, (0, 0, 0, 0), (0, 0, 0, 0))]
  rw [show f0OddFPoly R 1 = quadPoly R (L.map fun t ↦ (t.1, t.2.1)) by
      rw [f0OddFPoly_one]; simp [quadPoly, L]; ring,
    polyMatrixTransform_quad _ (Matrix.of
      ![![1, 0, -2, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [f0CMatrixInv_def, kroneckerCMatrixInv_0, kroneckerCMatrixInv_1]) L (by decide)]
  simp [quadPoly, L]

/-- Transformed polynomial `polyMatrixTransform (f0CMatrixInv 2) (f0FPoly R 1) = y₁ + 1`. -/
theorem polyMatrixTransform_f0_two (R : Type*) [CommSemiring R] :
    polyMatrixTransform (f0CMatrixInv 2) (f0FPoly R 1) = MvPolynomial.X 1 + 1 := by
  let L : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    [(1, (0, 1, 0, 0), (0, 1, 0, 0)), (1, (0, 0, 0, 0), (0, 0, 0, 0))]
  rw [show f0FPoly R 1 = quadPoly R (L.map fun t ↦ (t.1, t.2.1)) by
      rw [f0FPoly_one]; simp [quadPoly, L]; ring,
    polyMatrixTransform_quad _ (Matrix.of
      ![![1, 0, -2, 0], ![0, 1, 0, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [f0CMatrixInv_def, kroneckerCMatrixInv_1]) L (by decide)]
  simp [quadPoly, L]

/-- Transformed polynomial `polyMatrixTransform (f0CMatrixInv 3) (f0OddFPoly R 2)`. -/
theorem polyMatrixTransform_f0_three (R : Type*) [CommSemiring R] :
    polyMatrixTransform (f0CMatrixInv 3) (f0OddFPoly R 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 4 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
        2 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 + 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 + 1 := by
  let L : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    [(1, (2, 2, 1, 0), (0, 2, 1, 0)), (2, (2, 1, 1, 0), (0, 1, 1, 0)),
     (1, (2, 0, 1, 0), (0, 0, 1, 0)), (1, (2, 0, 0, 0), (2, 0, 4, 0)),
     (2, (1, 0, 0, 0), (1, 0, 2, 0)), (1, (0, 0, 0, 0), (0, 0, 0, 0))]
  rw [show f0OddFPoly R 2 = quadPoly R (L.map fun t ↦ (t.1, t.2.1)) by
      rw [f0OddFPoly_two]; simp [quadPoly, L]; ring,
    polyMatrixTransform_quad _ (Matrix.of
      ![![1, 0, -2, 0], ![0, 1, 0, -2], ![2, 0, -3, 0], ![0, 0, 0, -1]])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [f0CMatrixInv_def, kroneckerCMatrixInv_1, kroneckerCMatrixInv_2]) L (by decide)]
  simp [quadPoly, L]; ring

/-- Transformed polynomial `polyMatrixTransform (f0CMatrixInv 4) (f0FPoly R 2)`. -/
theorem polyMatrixTransform_f0_four (R : Type*) [CommSemiring R] :
    polyMatrixTransform (f0CMatrixInv 4) (f0FPoly R 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 4 * MvPolynomial.X 3 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 4 +
        2 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 +
        2 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 3 + 1 := by
  let L : List (ℕ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    [(1, (2, 2, 0, 1), (2, 0, 4, 1)), (2, (1, 2, 0, 1), (1, 0, 2, 1)),
     (1, (0, 2, 0, 1), (0, 0, 0, 1)), (1, (0, 2, 0, 0), (0, 2, 0, 4)),
     (2, (0, 1, 0, 0), (0, 1, 0, 2)), (1, (0, 0, 0, 0), (0, 0, 0, 0))]
  rw [show f0FPoly R 2 = quadPoly R (L.map fun t ↦ (t.1, t.2.1)) by
      rw [f0FPoly_two]; simp [quadPoly, L]; ring,
    polyMatrixTransform_quad _ (Matrix.of
      ![![1, 0, -2, 0], ![0, 1, 0, -2], ![2, 0, -3, 0], ![0, 2, 0, -3]])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [f0CMatrixInv_def, kroneckerCMatrixInv_2]) L (by decide)]
  simp [quadPoly, L]; ring

/-! ### 3. Stabilization, `f0LimitSeries`, Parity Divergence, and Conifold Folding -/

private lemma transformExp_f0EvenOddCMatrix_coord (m : ℕ) (a : Fin 4 →₀ ℕ) :
    transformExp (f0EvenOddCMatrix m) a 0 = (m : ℤ) * a 0 - ((m : ℤ) + 1) * a 2 ∧
      transformExp (f0EvenOddCMatrix m) a 1 = (m : ℤ) * a 1 - ((m : ℤ) + 1) * a 3 ∧
      transformExp (f0EvenOddCMatrix m) a 2 = ((m : ℤ) - 1) * a 0 - (m : ℤ) * a 2 ∧
      transformExp (f0EvenOddCMatrix m) a 3 = ((m : ℤ) - 1) * a 1 - (m : ℤ) * a 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rw [transformExp_apply, Fin.sum_univ_four]; simp [f0EvenOddCMatrix_def, oddCMatrix_apply]; ring)

/-- Transformed coordinate-2 exponent identity for `P : AztecPyramidPartition m`. -/
theorem transformExp_f0EvenOddCMatrix_aztec_two {m : ℕ} (P : AztecPyramidPartition m) :
    transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
        Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
        Finsupp.single 3 P.blackRemovedCount) 2 = (P.remainingYellowOdd : ℤ) + P.heightOdd +
      m * ((P.yellowRemovedCount : ℤ) - P.blueRemovedCount - P.alteredRowsOdd.card) := by
  have hc := P.remainingYellowOdd_add_heightOdd_add_yellowRemovedCount
  rw [(transformExp_f0EvenOddCMatrix_coord m _).2.2.1]; simp; zify at hc; linarith

/-- Transformed coordinate-0 exponent identity for `P : AztecPyramidPartition m`. -/
theorem transformExp_f0EvenOddCMatrix_aztec_zero {m : ℕ} (P : AztecPyramidPartition m) :
    transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
        Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
        Finsupp.single 3 P.blackRemovedCount) 0 =
      transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
          Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
          Finsupp.single 3 P.blackRemovedCount) 2 +
        ((P.yellowRemovedCount : ℤ) - P.blueRemovedCount) := by
  rw [(transformExp_f0EvenOddCMatrix_coord m _).1, (transformExp_f0EvenOddCMatrix_coord m _).2.2.1]
  simp; ring

/-- Transformed coordinate-3 exponent identity for `P : AztecPyramidPartition m`. -/
theorem transformExp_f0EvenOddCMatrix_aztec_three {m : ℕ} (P : AztecPyramidPartition m) :
    transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
        Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
        Finsupp.single 3 P.blackRemovedCount) 3 = (P.remainingWhiteEven : ℤ) + P.heightEven +
      m * ((P.whiteRemovedCount : ℤ) - P.blackRemovedCount - P.alteredRowsEven.card) := by
  have hc := P.remainingWhiteEven_add_heightEven_add_whiteRemovedCount
  rw [(transformExp_f0EvenOddCMatrix_coord m _).2.2.2]; simp; zify at hc; linarith

/-- Transformed coordinate-1 exponent identity for `P : AztecPyramidPartition m`. -/
theorem transformExp_f0EvenOddCMatrix_aztec_one {m : ℕ} (P : AztecPyramidPartition m) :
    transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
        Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
        Finsupp.single 3 P.blackRemovedCount) 1 =
      transformExp (f0EvenOddCMatrix m) (Finsupp.single 0 P.yellowRemovedCount +
          Finsupp.single 1 P.whiteRemovedCount + Finsupp.single 2 P.blueRemovedCount +
          Finsupp.single 3 P.blackRemovedCount) 3 +
        ((P.whiteRemovedCount : ℤ) - P.blackRemovedCount) := by
  rw [(transformExp_f0EvenOddCMatrix_coord m _).2.1,
    (transformExp_f0EvenOddCMatrix_coord m _).2.2.2]; simp; ring

private lemma f0EvenOddCMatrix_nonneg_partition {m : ℕ} (P : AztecPyramidPartition m)
    (i : Fin 4) : 0 ≤ transformExp (f0EvenOddCMatrix m) (aztecExp P) i := by
  have he := P.blackRemovedCount_add_alteredRowsEven_card_le
  have ho := P.blueRemovedCount_add_alteredRowsOdd_card_le
  have h2 : 0 ≤ transformExp (f0EvenOddCMatrix m) (aztecExp P) 2 := by
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_two]
    have := mul_nonneg (Int.natCast_nonneg m)
      (by omega : (0 : ℤ) ≤ P.yellowRemovedCount - P.blueRemovedCount - P.alteredRowsOdd.card)
    linarith
  have h3 : 0 ≤ transformExp (f0EvenOddCMatrix m) (aztecExp P) 3 := by
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_three]
    have := mul_nonneg (Int.natCast_nonneg m)
      (by omega : (0 : ℤ) ≤ P.whiteRemovedCount - P.blackRemovedCount - P.alteredRowsEven.card)
    linarith
  have h0 : 0 ≤ transformExp (f0EvenOddCMatrix m) (aztecExp P) 0 := by
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_zero]; rw [aztecExp, qVec] at h2; omega
  have h1 : 0 ≤ transformExp (f0EvenOddCMatrix m) (aztecExp P) 1 := by
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_one]; rw [aztecExp, qVec] at h3; omega
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

/-- Every monomial exponent in `f0FPoly R m` transforms under `f0EvenOddCMatrix m` to a
nonnegative exponent vector. -/
theorem nonnegTransformedSupport_f0EvenOddCMatrix_f0FPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    NonnegTransformedSupport (f0EvenOddCMatrix m) (f0FPoly R m) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hc : (f0FPoly R m).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  rw [f0FPoly_coeff_eq_card] at hc
  obtain ⟨P, hP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ hc (by rw [h0, Nat.cast_zero]))
  have ha_eq : aztecExp P = a := by
    rcases (Finset.mem_filter.mp hP).2 with ⟨h0, h1, h2, h3⟩
    ext j; fin_cases j <;> simp [aztecExp, qVec, h0, h1, h2, h3]
  rw [← ha_eq]; exact f0EvenOddCMatrix_nonneg_partition P i

/-- Every monomial exponent in `f0FPoly R m` transforms under `f0CMatrixInv (2 * m)` to a
nonnegative exponent vector. -/
theorem nonnegTransformedSupport_f0CMatrixInv_f0FPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    NonnegTransformedSupport (f0CMatrixInv (2 * m)) (f0FPoly R m) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hnn := nonnegTransformedSupport_iff.mp
    (nonnegTransformedSupport_f0EvenOddCMatrix_f0FPoly R m) a ha
  rcases Nat.even_or_odd m with hm | hm
  · rw [f0CMatrixInv_two_mul_of_even hm, show transformExp ((f0EvenOddCMatrix m).submatrix
      f0ParitySwap id) a i = transformExp (f0EvenOddCMatrix m) a (f0ParitySwap i) by
      simp [transformExp_apply]]
    exact hnn (f0ParitySwap i)
  · rw [f0CMatrixInv_two_mul_of_odd hm]; exact hnn i

private lemma polyMatrixTransform_f0EvenOddCMatrix_eq_sum (R : Type*) [CommSemiring R] (m : ℕ) :
    polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m) =
      ∑ P : AztecPyramidPartition m, MvPolynomial.monomial
        ((transformExp (f0EvenOddCMatrix m) (aztecExp P)).mapRange Int.toNat rfl) (1 : R) := by
  rw [f0FPoly_eq_sum_monomial, polyMatrixTransform_sum]
  · exact Fintype.sum_congr _ _ fun P ↦ polyMatrixTransform_monomial _ _ _
  · intro P _; rw [nonnegTransformedSupport_iff]; intro a ha i
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    exact f0EvenOddCMatrix_nonneg_partition P i

/-- Coefficient stabilization: for `d 2 + d 3 + 2 ≤ m`, the `d`-coefficient of
`polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)` coincides with `f0LimitSeries R`. -/
theorem coeff_polyMatrixTransform_f0EvenOddCMatrix_eq (R : Type*) [CommSemiring R]
    (d : Fin 4 →₀ ℕ) {m : ℕ} (hm : d 2 + d 3 + 2 ≤ m) :
    (polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)).coeff d =
      MvPowerSeries.coeff d (f0LimitSeries R) := by
  classical
  rw [polyMatrixTransform_f0EvenOddCMatrix_eq_sum, MvPolynomial.coeff_sum,
    coeff_f0LimitSeries_eq_card_finite R d hm]
  simp_rw [MvPolynomial.coeff_monomial, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 2; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hteq : (transformExp (f0EvenOddCMatrix m) (aztecExp P)).mapRange Int.toNat rfl = d ↔
      ∀ i : Fin 4, transformExp (f0EvenOddCMatrix m) (aztecExp P) i = (d i : ℤ) := by
    rw [Finsupp.ext_iff]; refine forall_congr' fun i ↦ ?_
    rw [Finsupp.mapRange_apply, ← Nat.cast_inj (R := ℤ),
      Int.toNat_of_nonneg (f0EvenOddCMatrix_nonneg_partition P i)]
  rw [hteq]; refine ⟨fun h ↦ ?_, fun ⟨hs, _, h0, h1, h2, h3⟩ ↦ ?_⟩
  · have h2 := h 2; have h3 := h 3; have h0 := h 0; have h1 := h 1
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_two] at h2
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_three] at h3
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_zero,
      transformExp_f0EvenOddCMatrix_aztec_two] at h0
    rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_one,
      transformExp_f0EvenOddCMatrix_aztec_three] at h1
    have he := P.blackRemovedCount_add_alteredRowsEven_card_le
    have ho := P.blueRemovedCount_add_alteredRowsOdd_card_le
    set Δ₁ : ℤ := (P.whiteRemovedCount : ℤ) - P.blackRemovedCount - P.alteredRowsEven.card
    set Δ₂ : ℤ := (P.yellowRemovedCount : ℤ) - P.blueRemovedCount - P.alteredRowsOdd.card
    have hm1 : (m : ℤ) * (Δ₁ + Δ₂) < m := by
      have hnn : (0 : ℤ) ≤
          P.remainingYellowOdd + P.heightOdd + P.remainingWhiteEven + P.heightEven := by positivity
      linarith
    have hm0 : Δ₁ + Δ₂ = 0 := by_contra fun hne ↦ by
      have := le_mul_of_one_le_right (Int.natCast_nonneg m) (by omega : 1 ≤ Δ₁ + Δ₂); linarith
    have hD1 : (m : ℤ) * Δ₁ = 0 := by rw [show Δ₁ = 0 by omega, mul_zero]
    have hD2 : (m : ℤ) * Δ₂ = 0 := by rw [show Δ₂ = 0 by omega, mul_zero]
    have hs : P.IsSimple := (AztecPyramidPartition.isSimple_iff_white_and_yellow P).mpr
      ⟨by omega, by omega⟩
    have hmin : InfAztecPyramidPartition.HasMinTwoWhiteRemoved P := by
      rw [InfAztecPyramidPartition.hasMinTwoWhiteRemoved_iff]; intro r hr
      have hr1 : r.1.1 ≤ P.height := P.height_def ▸
        Finset.single_le_sum (f := fun r : AztecRowIndex m ↦ r.1.1) (fun _ _ ↦ Nat.zero_le _) hr
      have hr2 : (P.rowRestriction r).remainingWhite ≤ P.remainingWhiteInAltered :=
        P.remainingWhiteInAltered_def ▸ Finset.single_le_sum
          (f := fun r : AztecRowIndex m ↦ (P.rowRestriction r).remainingWhite)
          (fun _ _ ↦ Nat.zero_le _) hr
      have hhh := P.heightEven_add_heightOdd; have hrem := (P.rowRestriction r).remainingWhite_def
      have hle := (P.rowRestriction r).whiteRemoved_card_le; have hlt := r.1.2
      have hww : P.remainingWhiteEven + P.remainingYellowOdd = P.remainingWhiteInAltered := by
        simp only [AztecPyramidPartition.remainingWhiteEven_def,
          AztecPyramidPartition.remainingYellowOdd_def,
          AztecPyramidPartition.remainingWhiteInAltered_def,
          AztecPyramidPartition.alteredRowsEven_def, AztecPyramidPartition.alteredRowsOdd_def,
          ← Nat.not_even_iff_odd]
        exact Finset.sum_filter_add_sum_filter_not _ _ _
      omega
    exact ⟨hs, hmin, by omega, by omega, by omega, by omega⟩
  · rcases (AztecPyramidPartition.isSimple_iff_white_and_yellow P).mp hs with ⟨hsw, hsy⟩
    have e2 : transformExp (f0EvenOddCMatrix m) (aztecExp P) 2 = d 2 := by
      rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_two,
        show (P.yellowRemovedCount : ℤ) - P.blueRemovedCount - P.alteredRowsOdd.card = 0 by omega,
        mul_zero, add_zero]; omega
    have e3 : transformExp (f0EvenOddCMatrix m) (aztecExp P) 3 = d 3 := by
      rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_three,
        show (P.whiteRemovedCount : ℤ) - P.blackRemovedCount - P.alteredRowsEven.card = 0 by omega,
        mul_zero, add_zero]; omega
    have e0 : transformExp (f0EvenOddCMatrix m) (aztecExp P) 0 = d 0 := by
      rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_zero, ← qVec, ← aztecExp, e2]; omega
    have e1 : transformExp (f0EvenOddCMatrix m) (aztecExp P) 1 = d 1 := by
      rw [aztecExp, qVec, transformExp_f0EvenOddCMatrix_aztec_one, ← qVec, ← aztecExp, e3]; omega
    intro i; fin_cases i <;> [exact e0; exact e1; exact e2; exact e3]

/-- Under the uniform `f0EvenOddCMatrix m` convention,
`polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)` converges coefficientwise to
`f0LimitSeries R`. -/
theorem tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit (R : Type*) [CommSemiring R] :
    TendstoCoeffwise
      (fun m ↦ (polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)).toMvPowerSeries)
      (f0LimitSeries R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  exact ⟨d 2 + d 3 + 2, fun m hm ↦ by
    rw [MvPolynomial.coeff_coe, coeff_polyMatrixTransform_f0EvenOddCMatrix_eq R d hm]⟩

/-- Odd-`m` literal inverse (`k = 2 * (2 * q + 1) = 4 * q + 2`) subsequence converges
coefficientwise to `f0LimitSeries R`. -/
theorem tendstoCoeffwise_f0CMatrixInv_even_odd_limit (R : Type*) [CommSemiring R] :
    TendstoCoeffwise (fun q ↦ (polyMatrixTransform (f0CMatrixInv (2 * (2 * q + 1)))
      (f0FPoly R (2 * q + 1))).toMvPowerSeries) (f0LimitSeries R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
    (tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit R) d
  exact ⟨N, fun q hq ↦ by
    rw [show 2 * (2 * q + 1) = 4 * q + 2 by ring, f0CMatrixInv_four_mul_add_two]
    exact hN (2 * q + 1) (by omega)⟩

/-- Under `f0CMatrixInv (4 * q)`, `polyMatrixTransform` swaps variables via `f0ParitySwap`. -/
theorem polyMatrixTransform_f0CMatrixInv_four_mul {R : Type*} [CommSemiring R] (q : ℕ)
    (p : MvPolynomial (Fin 4) R) :
    polyMatrixTransform (f0CMatrixInv (4 * q)) p =
      MvPolynomial.rename f0ParitySwap (polyMatrixTransform (f0EvenOddCMatrix (2 * q)) p) := by
  rw [polyMatrixTransform_def, polyMatrixTransform_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [MvPolynomial.rename_monomial]
  refine congrArg (fun e ↦ MvPolynomial.monomial e (p.coeff a)) ?_; ext i
  rw [Finsupp.mapDomain_equiv_apply, f0ParitySwap_symm, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, f0CMatrixInv_four_mul]; simp [transformExp_apply]

/-- Even-`m` literal inverse (`k = 4 * q = 2 * (2 * q)`) subsequence converges coefficientwise to
`MvPowerSeries.rename f0ParitySwap (f0LimitSeries R)`. -/
theorem tendstoCoeffwise_f0CMatrixInv_even_even_limit (R : Type*) [CommSemiring R] :
    TendstoCoeffwise (fun q ↦ (polyMatrixTransform (f0CMatrixInv (4 * q))
      (f0FPoly R (2 * q))).toMvPowerSeries)
      (MvPowerSeries.rename f0ParitySwap (f0LimitSeries R)) := by
  have hev : TendstoCoeffwise (fun q ↦ (polyMatrixTransform (f0EvenOddCMatrix (2 * q))
      (f0FPoly R (2 * q))).toMvPowerSeries) (f0LimitSeries R) := by
    rw [tendstoCoeffwise_iff_eventually_eq]; intro d
    obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
      (tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit R) d
    exact ⟨N, fun q hq ↦ hN (2 * q) (by omega)⟩
  have hren := hev.rename f0ParitySwap
  have hfun : (fun q ↦ MvPowerSeries.rename f0ParitySwap
      (polyMatrixTransform (f0EvenOddCMatrix (2 * q)) (f0FPoly R (2 * q))).toMvPowerSeries) =
      (fun q ↦ (polyMatrixTransform (f0CMatrixInv (4 * q)) (f0FPoly R (2 * q))).toMvPowerSeries) :=
    funext fun q ↦ by rw [MvPowerSeries.rename_coe, ← polyMatrixTransform_f0CMatrixInv_four_mul]
  rwa [hfun] at hren

/-- Over any nontrivial commutative semiring `R`, the un-subsequenced literal `C_{2m}⁻¹`-transformed
even-indexed sequence diverges by parity oscillation (`4 * q` vs `4 * q + 2`) at `y₁`. -/
theorem not_tendstoCoeffwise_f0CMatrixInv_even (R : Type*) [CommSemiring R] [Nontrivial R]
    (g : MvPowerSeries (Fin 4) R) :
    ¬ TendstoCoeffwise
      (fun m ↦ (polyMatrixTransform (f0CMatrixInv (2 * m)) (f0FPoly R m)).toMvPowerSeries) g := by
  let d₀ : Fin 4 →₀ ℕ := Finsupp.single 1 1
  have hd0_val : MvPowerSeries.coeff d₀ (f0LimitSeries R) = (1 : R) := by
    classical rw [← coeff_polyMatrixTransform_f0EvenOddCMatrix_eq R d₀ (m := 2) (by simp [d₀]),
      coeff_polyMatrixTransform (f0EvenOddCMatrix_mul_self 2)
        (nonnegTransformedSupport_f0EvenOddCMatrix_f0FPoly R 2) d₀]
    have hnn : ∀ i : Fin 4, 0 ≤ (f0EvenOddCMatrix 2 *ᵥ fun j ↦ (d₀ j : ℤ)) i := fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, f0EvenOddCMatrix_def,
        oddCMatrix_apply, d₀]
    rw [ite_eq_left hnn]
    have heq : (Finsupp.equivFunOnFinite.symm fun i ↦
          ((f0EvenOddCMatrix 2 *ᵥ fun j ↦ (d₀ j : ℤ)) i).toNat) = qVec 0 2 0 1 := by
      ext i; fin_cases i <;> simp [qVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        f0EvenOddCMatrix_def, oddCMatrix_apply, d₀]
    rw [heq, show f0FPoly R 2 = quadPoly R [(1, (2, 2, 0, 1)), (2, (1, 2, 0, 1)),
        (1, (0, 2, 0, 1)), (1, (0, 2, 0, 0)), (2, (0, 1, 0, 0)), (1, (0, 0, 0, 0))] by
        rw [f0FPoly_two]; simp [quadPoly]; ring, coeff_quadPoly]; norm_num
  have heven : ∀ q ≥ 1, MvPowerSeries.coeff d₀
      ((polyMatrixTransform (f0CMatrixInv (2 * (2 * q))) (f0FPoly R (2 * q))).toMvPowerSeries) =
      0 := fun q _ ↦ by
    classical
    rw [MvPolynomial.coeff_coe, coeff_polyMatrixTransform (f0CMatrix_mul_inv (2 * (2 * q)))
      (nonnegTransformedSupport_f0CMatrixInv_f0FPoly R (2 * q)) d₀]
    split_ifs with hnn
    · exfalso; have h1 := hnn 1; rw [show 2 * (2 * q) = 4 * q by ring, f0CMatrix_4q] at h1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kmE, d₀] at h1; omega
    · rfl
  have hodd : ∀ q ≥ 1, MvPowerSeries.coeff d₀
      ((polyMatrixTransform (f0CMatrixInv (2 * (2 * q + 1)))
        (f0FPoly R (2 * q + 1))).toMvPowerSeries) = 1 := fun q _ ↦ by
    rw [MvPolynomial.coeff_coe, show 2 * (2 * q + 1) = 4 * q + 2 by ring,
      f0CMatrixInv_four_mul_add_two, coeff_polyMatrixTransform_f0EvenOddCMatrix_eq R d₀
        (by simp [d₀]; omega), hd0_val]
  exact not_tendstoCoeffwise_of_even_odd_ne heven hodd zero_ne_one g

/-- Variable-folding map `(y₀, y₁, y₂, y₃) ↦ (y₀, y₀, y₁, y₁)`. -/
def f0Fold : Fin 4 → Fin 2 := fun i ↦ if i = 0 ∨ i = 1 then 0 else 1
theorem f0Fold_def : f0Fold = fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then 0 else 1 := by rfl
@[simp, grind =] theorem f0Fold_apply (i : Fin 4) :
    f0Fold i = if i = 0 ∨ i = 1 then 0 else 1 := by rfl

/-- Folding `f0FPoly R m` under `f0Fold` recovers the 2-color Aztec diamond polynomial
`aztecGenFun2 m (MvPolynomial.X 0) (MvPolynomial.X 1)`. -/
theorem rename_f0FPoly_eq_aztecGenFun2 (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial.rename f0Fold (f0FPoly R m) =
      aztecGenFun2 m (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  rw [f0FPoly_def, map_aztecGenFun4]; simp [aztecGenFun4_fold]

/-- Variable folding commutes with the uniform $C$-matrix transformation:
`rename f0Fold (polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)) =
polyMatrixTransform (oddCMatrix m) (aztecGenFun2 m (X 0) (X 1))`. -/
theorem rename_polyMatrixTransform_f0EvenOddCMatrix (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial.rename f0Fold (polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)) =
      polyMatrixTransform (oddCMatrix m)
        (aztecGenFun2 m (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
  have haz2 : aztecGenFun2 m (MvPolynomial.X 0) (MvPolynomial.X 1) =
      ∑ P : AztecPyramidPartition m, MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) P.evenRemoved.card +
          Finsupp.single (1 : Fin 2) P.oddRemoved.card) (1 : R) := by
    rw [aztecGenFun2_def]
    exact Fintype.sum_congr _ _ fun P ↦ by simp [MvPolynomial.X_pow_eq_monomial]
  have hnn2 : ∀ P : AztecPyramidPartition m, ∀ i : Fin 2, 0 ≤ transformExp (oddCMatrix m)
      (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) i := by
    intro P i; have hc := P.oddRemoved_card_add_alteredRows_card_le
    have hcs := P.remainingWhiteInAltered_add_height_add_evenRemoved_card
    have hle : (P.evenRemoved.card : ℤ) ≤ (m : ℤ) * P.alteredRows.card := by zify at hcs; nlinarith
    have h1 : (0 : ℤ) ≤ (m : ℤ) * ((P.evenRemoved.card : ℤ) - P.oddRemoved.card -
        P.alteredRows.card) := mul_nonneg (Int.natCast_nonneg m) (by omega)
    fin_cases i <;>
      (simp [transformExp_apply, Fin.sum_univ_two, oddCMatrix_apply]; zify at hc; linarith)
  rw [polyMatrixTransform_f0EvenOddCMatrix_eq_sum, haz2, polyMatrixTransform_sum, map_sum]
  · refine Fintype.sum_congr _ _ fun P ↦ ?_
    rw [MvPolynomial.rename_monomial, polyMatrixTransform_monomial]
    refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : R)) (Finsupp.ext ?_)
    rw [Fin.forall_fin_two]
    have hw := P.whiteRemovedCount_add_yellowRemovedCount
    have hb := P.blackRemovedCount_add_blueRemovedCount
    have hm0 : ∀ e : Fin 4 →₀ ℕ, Finsupp.mapDomain f0Fold e 0 = e 0 + e 1 := fun e ↦ by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]; simp
    have hm1 : ∀ e : Fin 4 →₀ ℕ, Finsupp.mapDomain f0Fold e 1 = e 2 + e 3 := fun e ↦ by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four]; simp
    refine ⟨?_, ?_⟩
    · rw [hm0, Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        ← Nat.cast_inj (R := ℤ), Nat.cast_add,
        Int.toNat_of_nonneg (f0EvenOddCMatrix_nonneg_partition P 0),
        Int.toNat_of_nonneg (f0EvenOddCMatrix_nonneg_partition P 1), Int.toNat_of_nonneg (hnn2 P 0),
        (transformExp_f0EvenOddCMatrix_coord m (aztecExp P)).1,
        (transformExp_f0EvenOddCMatrix_coord m (aztecExp P)).2.1, transformExp_apply,
        Fin.sum_univ_two]
      simp [aztecExp, qVec, oddCMatrix_apply, ← hw, ← hb]; ring
    · rw [hm1, Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        ← Nat.cast_inj (R := ℤ), Nat.cast_add,
        Int.toNat_of_nonneg (f0EvenOddCMatrix_nonneg_partition P 2),
        Int.toNat_of_nonneg (f0EvenOddCMatrix_nonneg_partition P 3), Int.toNat_of_nonneg (hnn2 P 1),
        (transformExp_f0EvenOddCMatrix_coord m (aztecExp P)).2.2.1,
        (transformExp_f0EvenOddCMatrix_coord m (aztecExp P)).2.2.2, transformExp_apply,
        Fin.sum_univ_two]
      simp [aztecExp, qVec, oddCMatrix_apply, ← hw, ← hb]; ring
  · intro P _; rw [nonnegTransformedSupport_iff]; intro a ha i
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    exact hnn2 P i

/-- Variable folding sends `f0LimitSeries R` to `conifoldLimitT R`. -/
theorem rename_f0LimitSeries_eq (R : Type*) [CommSemiring R] :
    MvPowerSeries.rename f0Fold (f0LimitSeries R) = conifoldLimitT R := by
  simpa only [f0Fold_def] using rename_f0LimitSeries

/-- Folding `tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit` yields coefficientwise convergence
of `polyMatrixTransform (oddCMatrix m) (aztecGenFun2 m (X 0) (X 1))` to `conifoldLimitT R`. -/
theorem tendstoCoeffwise_folded_f0EvenOddCMatrix_conifoldLimitT (R : Type*) [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (oddCMatrix m)
        (aztecGenFun2 m (MvPolynomial.X 0) (MvPolynomial.X 1))).toMvPowerSeries)
      (conifoldLimitT R) := by
  have h := (tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit R).rename f0Fold
  rw [rename_f0LimitSeries_eq] at h
  simpa only [MvPowerSeries.rename_coe, rename_polyMatrixTransform_f0EvenOddCMatrix] using h

/-- Folding `f0FPoly R m` under `f0Fold` collapses to the conifold $F$-polynomial
`conifoldFPoly R m`. -/
theorem rename_f0FPoly_eq_conifoldFPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial.rename f0Fold (f0FPoly R m) = conifoldFPoly R m := by
  rw [rename_f0FPoly_eq_aztecGenFun2, conifoldFPoly_def]

/-- Folding the transformed $F_0$ polynomial under `f0Fold` collapses to the transformed
conifold polynomial `polyMatrixTransform (oddCMatrix m) (conifoldFPoly R m)`. -/
theorem rename_polyMatrixTransform_f0EvenOddCMatrix_conifold (R : Type*) [CommSemiring R]
    (m : ℕ) :
    MvPolynomial.rename f0Fold (polyMatrixTransform (f0EvenOddCMatrix m) (f0FPoly R m)) =
      polyMatrixTransform (oddCMatrix m) (conifoldFPoly R m) := by
  rw [rename_polyMatrixTransform_f0EvenOddCMatrix, conifoldFPoly_def]

end Papers.arxiv_1810_03699

end
