module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Findlay, "A Dual Construction of the
   Isotropic Landau-Lifshitz Model", arXiv:1811.08770v2 (Physica D 398, 13-22 (2019),
   DOI: https://doi.org/10.1016/j.physd.2019.06.003), https://arxiv.org/abs/1811.08770.
   Original paper copyright (c) 2018 Iain Findlay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Yangian $r$-Matrix, Reflection Algebra, and Transfer-Matrix Commutativity

This file formalizes the Yangian $r$-matrix, the classical Yang-Baxter equation, the classical
reflection algebra, the transport-matrix ODE and FTC derivation of the quadratic Sklyanin
relation, and Poisson commutativity of both periodic and open-boundary transfer matrices for the
isotropic Landau-Lifshitz (Heisenberg magnet) model and its dual construction.

## Main declarations

- `matA`, `matB`, `permMat`, `partialTraceA`: auxiliary tensor-product operators on
  $\mathbb{C}^2 \otimes \mathbb{C}^2$ via `Matrix.kronecker`.
- `e11`, `e12`, `e21`, `e22`: standard $2 \times 2$ matrix units.
- `yangianR`, `embedAB`, `embedBC`, `embedAC`, `yangianR_cYBE`: the Yangian $r$-matrix and
  proof of the classical Yang-Baxter equation.
- `reflectionK`, `SatisfiesClassicalReflection`,
  `reflectionK_satisfiesClassicalReflection`: the general $2 \times 2$
  non-dynamical $K$-matrix and proof that it satisfies the classical reflection equation.
- `IsTransportMatrix`, `constDiagTransport`,
  `isTransportMatrix_constDiag`, `monodromyBracketIntegral`,
  `monodromyBracketIntegral_eq_sklyanin`,
  `trace_comm_yangianR_eq_zero`,
  `trace_monodromyBracketIntegral_eq_zero`: transport-matrix ODE, FTC derivation
  of the quadratic Sklyanin bracket, and periodic transfer-matrix Poisson commutativity.
- `openMonodromy`, `openTransfer`,
  `openMonodromyBracket`, `openMonodromyBracket_eq_reflection`,
  `openTransferBracket_eq_zero`: open-boundary Sklyanin reflection algebra and
  open transfer-matrix Poisson commutativity.

## Source correspondence

Formalizes the $r$-matrix, reflection-equation, Sklyanin-bracket, and transfer-matrix identities
from Iain Findlay, "A Dual Construction of the Isotropic Landau-Lifshitz Model",
`arXiv:1811.08770v2`:
- Eq. (2.1), Eq. (2.2) -> `yangianR`, `yangianR_cYBE`
- Eq. (2.6), Eq. (3.10) -> `monodromyBracketIntegral_eq_sklyanin`
- Eq. (2.8), Eq. (3.12) -> `trace_monodromyBracketIntegral_eq_zero`
- Eq. (2.18), Eq. (2.19) -> `SatisfiesClassicalReflection`, `reflectionK`,
  `reflectionK_satisfiesClassicalReflection`
- Eq. (2.20), Eq. (3.30), Eq. (3.31) ->
  `openMonodromy`, `openTransfer`, `openMonodromyBracket_eq_reflection`,
  `openTransferBracket_eq_zero`
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix.Norms.Operator

namespace Papers.arxiv_1811_08770

/-! ### Auxiliary Tensor Operators and Matrix Units -/

/-- Left tensor-factor embedding $A_a = A \otimes I_2$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def matA (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Right tensor-factor embedding $B_b = I_2 \otimes B$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def matB (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B

/-- The permutation (flip) operator $P$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$, mapping
$u \otimes v \mapsto v \otimes u$. -/
def permMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Partial trace $\mathrm{tr}_a$ over the first tensor factor of
$\mathrm{End}(\mathbb{C}^2 \otimes \mathbb{C}^2)$. -/
def partialTraceA (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin 2, M (k, i) (k, j)

/-- Standard $2 \times 2$ matrix unit $e_{11}$. -/
def e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1

/-- Standard $2 \times 2$ matrix unit $e_{12}$. -/
def e12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- Standard $2 \times 2$ matrix unit $e_{21}$. -/
def e21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- Standard $2 \times 2$ matrix unit $e_{22}$. -/
def e22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1

lemma matA_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matA A = A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
lemma matB_def (B : Matrix (Fin 2) (Fin 2) ℂ) :
    matB B = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B := rfl
lemma permMat_def :
    permMat = Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0 :=
  rfl
lemma partialTraceA_def (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA M = Matrix.of fun i j ↦ ∑ k : Fin 2, M (k, i) (k, j) := rfl
lemma e11_def : e11 = Matrix.single 0 0 (1 : ℂ) := rfl
lemma e12_def : e12 = Matrix.single 0 1 (1 : ℂ) := rfl
lemma e21_def : e21 = Matrix.single 1 0 (1 : ℂ) := rfl
lemma e22_def : e22 = Matrix.single 1 1 (1 : ℂ) := rfl

@[simp, grind =] lemma e11_apply (i j : Fin 2) : e11 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp [e11, Matrix.single_apply, eq_comm]
@[simp, grind =] lemma e12_apply (i j : Fin 2) : e12 i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  simp [e12, Matrix.single_apply, eq_comm]
@[simp, grind =] lemma e21_apply (i j : Fin 2) : e21 i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  simp [e21, Matrix.single_apply, eq_comm]
@[simp, grind =] lemma e22_apply (i j : Fin 2) : e22 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  simp [e22, Matrix.single_apply, eq_comm]

@[simp, grind =]
lemma matA_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i₁ i₂ j₁ j₂ : Fin 2) :
    matA A (i₁, i₂) (j₁, j₂) = A i₁ j₁ * (1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂ := rfl

@[simp, grind =]
lemma matB_apply (B : Matrix (Fin 2) (Fin 2) ℂ) (i₁ i₂ j₁ j₂ : Fin 2) :
    matB B (i₁, i₂) (j₁, j₂) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁ * B i₂ j₂ := rfl

@[simp, grind =]
lemma permMat_apply (i₁ i₂ j₁ j₂ : Fin 2) :
    permMat (i₁, i₂) (j₁, j₂) = if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0 := rfl

@[simp, grind =]
lemma partialTraceA_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2) :
    partialTraceA M i j = ∑ k : Fin 2, M (k, i) (k, j) := rfl

@[simp] lemma matA_zero : matA 0 = 0 := Matrix.zero_kronecker _
@[simp] lemma matB_zero : matB 0 = 0 := Matrix.kronecker_zero _
@[simp] lemma matA_one : matA 1 = 1 := Matrix.one_kronecker_one
@[simp] lemma matB_one : matB 1 = 1 := Matrix.one_kronecker_one
@[simp] lemma matA_add (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matA (A₁ + A₂) = matA A₁ + matA A₂ := Matrix.add_kronecker _ _ _
@[simp] lemma matB_add (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matB (B₁ + B₂) = matB B₁ + matB B₂ := Matrix.kronecker_add _ _ _
@[simp] lemma matA_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : matA (-A) = -matA A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
@[simp] lemma matB_neg (B : Matrix (Fin 2) (Fin 2) ℂ) : matB (-B) = -matB B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
@[simp] lemma matA_sub (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matA (A₁ - A₂) = matA A₁ - matA A₂ := by
  rw [sub_eq_add_neg, matA_add, matA_neg, sub_eq_add_neg]
@[simp] lemma matB_sub (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matB (B₁ - B₂) = matB B₁ - matB B₂ := by
  rw [sub_eq_add_neg, matB_add, matB_neg, sub_eq_add_neg]
@[simp] lemma matA_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matA (c • A) = c • matA A := Matrix.smul_kronecker _ _ _
@[simp] lemma matB_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    matB (c • B) = c • matB B := Matrix.kronecker_smul _ _ _
@[simp] lemma matA_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matA (A₁ * A₂) = matA A₁ * matA A₂ := by
  rw [matA, matA, matA, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
@[simp] lemma matB_mul (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    matB (B₁ * B₂) = matB B₁ * matB B₂ := by
  rw [matB, matB, matB, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Left and right tensor-factor embeddings commute: $A_a B_b = B_b A_a$. -/
theorem matA_mul_matB_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matA A * matB B = matB B * matA A := by
  rw [matA, matB, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The product $A_a B_b$ equals the Kronecker product $A \otimes B$. -/
theorem matA_mul_matB_eq_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matA A * matB B = A ⊗ₖ B := by
  rw [matA, matB, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

@[simp] lemma partialTraceA_zero : partialTraceA 0 = 0 := by ext i j; simp
@[simp] lemma partialTraceA_add (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (M + N) = partialTraceA M + partialTraceA N := by
  ext i j; simp [Finset.sum_add_distrib]
@[simp] lemma partialTraceA_neg (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (-M) = -partialTraceA M := by ext i j; simp
@[simp] lemma partialTraceA_sub (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (M - N) = partialTraceA M - partialTraceA N := by
  rw [sub_eq_add_neg, partialTraceA_add, partialTraceA_neg, sub_eq_add_neg]
@[simp] lemma partialTraceA_smul (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (c • M) = c • partialTraceA M := by
  ext i j; simp [Fin.sum_univ_two, mul_add]

/-- Cyclicity of partial trace with respect to operators on the traced-out first factor:
$\mathrm{tr}_a(A_a M) = \mathrm{tr}_a(M A_a)$. -/
theorem partialTraceA_matA_mul (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (matA A * M) = partialTraceA (M * matA A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Pull-out of operators on the second factor from the left of $\mathrm{tr}_a$. -/
theorem partialTraceA_matB_mul (B : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceA (matB B * M) = B * partialTraceA M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Pull-out of operators on the second factor from the right of $\mathrm{tr}_a$. -/
theorem partialTraceA_mul_matB (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceA (M * matB B) = partialTraceA M * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private lemma mat_unit_check {A B C : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, *]

@[simp] lemma e11_mul_e11 : e11 * e11 = e11 := by refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e11]
@[simp] lemma e11_mul_e12 : e11 * e12 = e12 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e11, e12]
@[simp] lemma e11_mul_e21 : e11 * e21 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e11, e21]
@[simp] lemma e11_mul_e22 : e11 * e22 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e11, e22]
@[simp] lemma e12_mul_e11 : e12 * e11 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e12, e11]
@[simp] lemma e12_mul_e12 : e12 * e12 = 0 := by refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e12]
@[simp] lemma e12_mul_e21 : e12 * e21 = e11 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e12, e21, e11]
@[simp] lemma e12_mul_e22 : e12 * e22 = e12 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e12, e22]
@[simp] lemma e21_mul_e11 : e21 * e11 = e21 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e21, e11]
@[simp] lemma e21_mul_e12 : e21 * e12 = e22 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e21, e12, e22]
@[simp] lemma e21_mul_e21 : e21 * e21 = 0 := by refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e21]
@[simp] lemma e21_mul_e22 : e21 * e22 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e21, e22]
@[simp] lemma e22_mul_e11 : e22 * e11 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e22, e11]
@[simp] lemma e22_mul_e12 : e22 * e12 = 0 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e22, e12]
@[simp] lemma e22_mul_e21 : e22 * e21 = e21 := by
  refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e22, e21]
@[simp] lemma e22_mul_e22 : e22 * e22 = e22 := by refine mat_unit_check ?_ ?_ ?_ ?_ <;> simp [e22]

@[simp] lemma e11_mul_matrix_mul_e11 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e11 * M * e11 = M 0 0 • e11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma e11_mul_matrix_mul_e22 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e11 * M * e22 = M 0 1 • e12 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, e22, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma e22_mul_matrix_mul_e11 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e22 * M * e11 = M 1 0 • e21 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e21, e22, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma e22_mul_matrix_mul_e22 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e22 * M * e22 = M 1 1 • e22 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e22, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma e12_mul_matrix_mul_e11 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e12 * M * e11 = M 1 0 • e11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma e21_mul_matrix_mul_e22 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    e21 * M * e22 = M 0 1 • e22 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e21, e22, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma trace_e11 : e11.trace = 1 := by
  simp [Matrix.trace, Matrix.diag, e11, Fin.sum_univ_two]
@[simp] lemma trace_e22 : e22.trace = 1 := by
  simp [Matrix.trace, Matrix.diag, e22, Fin.sum_univ_two]
@[simp] lemma trace_e12 : e12.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, e12, Fin.sum_univ_two]
@[simp] lemma trace_e21 : e21.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, e21, Fin.sum_univ_two]
@[simp] lemma trace_mul_e11 (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * e11).trace = M 0 0 := by
  simp [Matrix.trace, Matrix.diag, e11, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma trace_mul_e12 (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * e12).trace = M 1 0 := by
  simp [Matrix.trace, Matrix.diag, e12, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma trace_mul_e21 (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * e21).trace = M 0 1 := by
  simp [Matrix.trace, Matrix.diag, e21, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma trace_mul_e22 (M : Matrix (Fin 2) (Fin 2) ℂ) : (M * e22).trace = M 1 1 := by
  simp [Matrix.trace, Matrix.diag, e22, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Yangian $r$-Matrix and the Classical Yang-Baxter Equation -/

/-- The Yangian $r$-matrix $r(\lambda) = \frac{1}{2\lambda} P$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def yangianR (lam : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / (2 * lam)) • permMat

lemma yangianR_def (lam : ℂ) : yangianR lam = (1 / (2 * lam)) • permMat := rfl

@[simp, grind =]
lemma yangianR_apply (lam : ℂ) (i₁ i₂ j₁ j₂ : Fin 2) :
    yangianR lam (i₁, i₂) (j₁, j₂) = (1 / (2 * lam)) * if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0 := rfl

/-- Antisymmetry of the Yangian $r$-matrix: $r(-\lambda) = -r(\lambda)$. -/
@[simp]
theorem yangianR_neg (lam : ℂ) : yangianR (-lam) = -yangianR lam := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [yangianR_apply, Matrix.neg_apply]
  ring

/-- The permutation matrix is an involution: $P^2 = I$. -/
@[simp]
theorem permMat_mul_self : permMat * permMat = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The permutation matrix swaps the two tensor factors: $P M_a = M_b P$. -/
theorem permMat_mul_matA (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permMat * matA M = matB M * permMat := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Equivalently, $P M_b = M_a P$. -/
theorem permMat_mul_matB (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permMat * matB M = matA M * permMat := by
  calc
    permMat * matB M = (permMat * matB M) * (permMat * permMat) := by
      rw [permMat_mul_self, Matrix.mul_one]
    _ = permMat * (matB M * permMat) * permMat := by simp only [Matrix.mul_assoc]
    _ = permMat * (permMat * matA M) * permMat := by rw [← permMat_mul_matA]
    _ = (permMat * permMat) * matA M * permMat := by simp only [Matrix.mul_assoc]
    _ = matA M * permMat := by rw [permMat_mul_self, Matrix.one_mul]

/-- The Yangian $r$-matrix intertwines $M_a$ and $M_b$: $r(\lambda) M_a = M_b r(\lambda)$. -/
theorem yangianR_mul_matA (lam : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    yangianR lam * matA M = matB M * yangianR lam := by
  simp only [yangianR, Matrix.smul_mul, Matrix.mul_smul, permMat_mul_matA]

/-- Equivalently, $r(\lambda) M_b = M_a r(\lambda)$. -/
theorem yangianR_mul_matB (lam : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    yangianR lam * matB M = matA M * yangianR lam := by
  simp only [yangianR, Matrix.smul_mul, Matrix.mul_smul, permMat_mul_matB]

/-- Partial trace of $P M_a$: $\mathrm{tr}_a(P M_a) = M$. -/
@[simp]
theorem partialTraceA_permMat_mul_matA (M : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceA (permMat * matA M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Partial trace of $A_a P B_a$: $\mathrm{tr}_a(A_a P B_a) = B A$. -/
@[simp]
theorem partialTraceA_matA_mul_permMat_mul_matA (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceA (matA A * permMat * matA B) = B * A := by
  calc
    partialTraceA (matA A * permMat * matA B)
        = partialTraceA (matA A * (permMat * matA B)) := by rw [Matrix.mul_assoc]
    _ = partialTraceA ((permMat * matA B) * matA A) := partialTraceA_matA_mul A _
    _ = partialTraceA (permMat * matA (B * A)) := by rw [Matrix.mul_assoc, ← matA_mul]
    _ = B * A := partialTraceA_permMat_mul_matA (B * A)

/-- Partial trace identity for the Yangian $r$-matrix:
$\mathrm{tr}_a(A_a r(\lambda) B_a) = \frac{1}{2\lambda} B A$. -/
theorem partialTraceA_matA_mul_yangianR_mul_matA (lam : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceA (matA A * yangianR lam * matA B) = (1 / (2 * lam)) • (B * A) := by
  simp only [yangianR, Matrix.mul_smul, Matrix.smul_mul, partialTraceA_smul,
    partialTraceA_matA_mul_permMat_mul_matA]

/-- Full trace identity for the flip operator: $\mathrm{tr}_{ab}(X_a Y_b P) = \mathrm{tr}(X Y)$. -/
theorem trace_matA_mul_matB_mul_permMat (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (matA X * matB Y * permMat).trace = (X * Y).trace := by
  have htr : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M.trace = (partialTraceA M).trace := fun M ↦ by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    ring
  rw [htr, Matrix.mul_assoc, partialTraceA_matA_mul]
  have heq : matB Y * permMat * matA X = matB Y * (permMat * matA X) := by
    simp only [Matrix.mul_assoc]
  rw [heq, partialTraceA_matB_mul, partialTraceA_permMat_mul_matA, Matrix.trace_mul_comm]

/-- Embedding of an operator on $V_a \otimes V_b$ into $V_a \otimes V_b \otimes V_c$. -/
def embedAB (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then R (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding of an operator on $V_b \otimes V_c$ into $V_a \otimes V_b \otimes V_c$. -/
def embedBC (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then R (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

/-- Embedding of an operator on $V_a \otimes V_c$ into $V_a \otimes V_b \otimes V_c$. -/
def embedAC (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then R (p.1, p.2.2) (q.1, q.2.2) else 0

lemma embedAB_def (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedAB R = Matrix.of fun p q ↦ if p.2.2 = q.2.2 then R (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl
lemma embedBC_def (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedBC R = Matrix.of fun p q ↦ if p.1 = q.1 then R (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl
lemma embedAC_def (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedAC R = Matrix.of fun p q ↦ if p.2.1 = q.2.1 then R (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

@[simp, grind =]
lemma embedAB_apply (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b c a' b' c' : Fin 2) :
    embedAB R (a, b, c) (a', b', c') = if c = c' then R (a, b) (a', b') else 0 := rfl

@[simp, grind =]
lemma embedBC_apply (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b c a' b' c' : Fin 2) :
    embedBC R (a, b, c) (a', b', c') = if a = a' then R (b, c) (b', c') else 0 := rfl

@[simp, grind =]
lemma embedAC_apply (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b c a' b' c' : Fin 2) :
    embedAC R (a, b, c) (a', b', c') = if b = b' then R (a, c) (a', c') else 0 := rfl

@[simp] lemma embedAB_smul (s : ℂ) (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedAB (s • R) = s • embedAB R := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩; by_cases h : c = c' <;> simp [h]

@[simp] lemma embedBC_smul (s : ℂ) (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedBC (s • R) = s • embedBC R := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩; by_cases h : a = a' <;> simp [h]

@[simp] lemma embedAC_smul (s : ℂ) (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedAC (s • R) = s • embedAC R := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩; by_cases h : b = b' <;> simp [h]

private lemma permMat_embed_comm_eq :
    (embedAB permMat * embedAC permMat - embedAC permMat * embedAB permMat) +
      (embedAB permMat * embedBC permMat - embedBC permMat * embedAB permMat) = 0 ∧
    (embedAB permMat * embedAC permMat - embedAC permMat * embedAB permMat) =
      embedAC permMat * embedBC permMat - embedBC permMat * embedAC permMat := by
  constructor <;>
  · ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, embedAB_apply, embedBC_apply, embedAC_apply,
      permMat_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> norm_num

/-- The Yangian $r$-matrix satisfies the classical Yang-Baxter equation:
$[r_{ab}(\lambda - \mu), r_{ac}(\lambda)] + [r_{ab}(\lambda - \mu), r_{bc}(\mu)]
+ [r_{ac}(\lambda), r_{bc}(\mu)] = 0$. -/
theorem yangianR_cYBE {lam mu : ℂ} (h1 : lam ≠ 0) (h2 : mu ≠ 0) (h3 : lam - mu ≠ 0) :
    (embedAB (yangianR (lam - mu)) * embedAC (yangianR lam) -
      embedAC (yangianR lam) * embedAB (yangianR (lam - mu))) +
    (embedAB (yangianR (lam - mu)) * embedBC (yangianR mu) -
      embedBC (yangianR mu) * embedAB (yangianR (lam - mu))) +
    (embedAC (yangianR lam) * embedBC (yangianR mu) -
      embedBC (yangianR mu) * embedAC (yangianR lam)) = 0 := by
  set C1 := embedAB permMat * embedAC permMat - embedAC permMat * embedAB permMat
  set C2 := embedAB permMat * embedBC permMat - embedBC permMat * embedAB permMat
  set C3 := embedAC permMat * embedBC permMat - embedBC permMat * embedAC permMat
  have hrel := permMat_embed_comm_eq
  have hC2 : C2 = -C1 := eq_neg_of_add_eq_zero_right hrel.1
  have hC3 : C3 = C1 := hrel.2.symm
  have hscale : (1 / (2 * (lam - mu))) * (1 / (2 * lam)) +
      -((1 / (2 * (lam - mu))) * (1 / (2 * mu))) +
      (1 / (2 * lam)) * (1 / (2 * mu)) = 0 := by field_simp; ring
  simp only [yangianR, embedAB_smul, embedBC_smul, embedAC_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rw [mul_comm (1 / (2 * lam)) (1 / (2 * (lam - mu))),
    mul_comm (1 / (2 * mu)) (1 / (2 * (lam - mu))),
    mul_comm (1 / (2 * mu)) (1 / (2 * lam)),
    ← smul_sub, ← smul_sub, ← smul_sub]
  change _ • C1 + _ • C2 + _ • C3 = 0
  rw [hC2, hC3, smul_neg, ← neg_smul, ← add_smul, ← add_smul, hscale, zero_smul]

/-! ### Classical Reflection Equation and General $K$-Matrix -/

/-- The general non-dynamical $2 \times 2$ boundary $K$-matrix
$K(\lambda) = \alpha I_2 + \lambda \begin{pmatrix} \delta & \beta \\ \gamma & -\delta
\end{pmatrix}$. -/
def reflectionK (α β γ δ lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α + lam * δ
    | 0, 1 => lam * β
    | 1, 0 => lam * γ
    | 1, 1 => α - lam * δ

lemma reflectionK_def (α β γ δ lam : ℂ) :
    reflectionK α β γ δ lam =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => α + lam * δ
        | 0, 1 => lam * β
        | 1, 0 => lam * γ
        | 1, 1 => α - lam * δ := rfl

@[simp, grind =] lemma reflectionK_00 (α β γ δ lam : ℂ) :
    reflectionK α β γ δ lam 0 0 = α + lam * δ := rfl
@[simp, grind =] lemma reflectionK_01 (α β γ δ lam : ℂ) :
    reflectionK α β γ δ lam 0 1 = lam * β := rfl
@[simp, grind =] lemma reflectionK_10 (α β γ δ lam : ℂ) :
    reflectionK α β γ δ lam 1 0 = lam * γ := rfl
@[simp, grind =] lemma reflectionK_11 (α β γ δ lam : ℂ) :
    reflectionK α β γ δ lam 1 1 = α - lam * δ := rfl

/-- Predicate stating that a matrix-valued function $K(\lambda)$ satisfies the classical
(non-dynamical) reflection equation for the Yangian $r$-matrix at all non-singular spectral
parameters $\lambda \neq \pm \mu$. -/
def SatisfiesClassicalReflection (K : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ {lam mu : ℂ}, lam - mu ≠ 0 → lam + mu ≠ 0 →
    (yangianR (lam - mu) * (matA (K lam) * matB (K mu)) -
      (matA (K lam) * matB (K mu)) * yangianR (lam - mu)) +
    matA (K lam) * yangianR (lam + mu) * matB (K mu) -
    matB (K mu) * yangianR (lam + mu) * matA (K lam) = 0

@[simp, grind =]
lemma satisfiesClassicalReflection_iff (K : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    SatisfiesClassicalReflection K ↔
      ∀ {lam mu : ℂ}, lam - mu ≠ 0 → lam + mu ≠ 0 →
        (yangianR (lam - mu) * (matA (K lam) * matB (K mu)) -
          (matA (K lam) * matB (K mu)) * yangianR (lam - mu)) +
        matA (K lam) * yangianR (lam + mu) * matB (K mu) -
        matB (K mu) * yangianR (lam + mu) * matA (K lam) = 0 := Iff.rfl

/-- The general non-dynamical $K$-matrix $K(\lambda)$ satisfies the classical reflection
equation for arbitrary complex boundary parameters $\alpha, \beta, \gamma, \delta$. -/
theorem reflectionK_satisfiesClassicalReflection (α β γ δ : ℂ) :
    SatisfiesClassicalReflection (reflectionK α β γ δ) := by
  intro lam mu hsub hadd
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [yangianR, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp <;>
    ring

/-! ### Transport Matrix ODE, Quadratic Sklyanin Relation, and Periodic Commutativity -/

/-- A transport matrix $T(x, y)$ for a matrix-valued connection $L : \mathbb{R} \to
\mathrm{Mat}_2(\mathbb{C})$ satisfies $T(y, y) = I$, the forward ODE
$\partial_x T(x, y) = L(x) T(x, y)$, the backward ODE
$\partial_y T(x, y) = -T(x, y) L(y)$, and the cocycle property $T(x, y) T(y, z) = T(x, z)$. -/
def IsTransportMatrix (L : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ y, T y y = 1) ∧
  (∀ x y, HasDerivAt (fun ξ ↦ T ξ y) (L x * T x y) x) ∧
  (∀ x y, HasDerivAt (fun η ↦ T x η) (-(T x y * L y)) y) ∧
  (∀ x y z, T x y * T y z = T x z)

@[simp, grind =]
lemma isTransportMatrix_iff (L : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsTransportMatrix L T ↔
      (∀ y, T y y = 1) ∧
      (∀ x y, HasDerivAt (fun ξ ↦ T ξ y) (L x * T x y) x) ∧
      (∀ x y, HasDerivAt (fun η ↦ T x η) (-(T x y * L y)) y) ∧
      (∀ x y z, T x y * T y z = T x z) := Iff.rfl

/-- Concrete diagonal transport matrix $\mathrm{diag}(e^{a(x-y)}, e^{-a(x-y)})$ for the constant
traceless connection $L(\xi) = a (e_{11} - e_{22})$. -/
noncomputable def constDiagTransport (a : ℂ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.exp (a * ((x : ℂ) - (y : ℂ)))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (-(a * ((x : ℂ) - (y : ℂ))))

lemma constDiagTransport_def (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Complex.exp (a * ((x : ℂ) - (y : ℂ)))
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => Complex.exp (-(a * ((x : ℂ) - (y : ℂ)))) := rfl

@[simp, grind =] lemma constDiagTransport_00 (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y 0 0 = Complex.exp (a * ((x : ℂ) - (y : ℂ))) := rfl
@[simp, grind =] lemma constDiagTransport_01 (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y 0 1 = 0 := rfl
@[simp, grind =] lemma constDiagTransport_10 (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y 1 0 = 0 := rfl
@[simp, grind =] lemma constDiagTransport_11 (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y 1 1 = Complex.exp (-(a * ((x : ℂ) - (y : ℂ)))) := rfl

private lemma constDiagTransport_eq_smul (a : ℂ) (x y : ℝ) :
    constDiagTransport a x y =
      Complex.exp (a * ((x : ℂ) - (y : ℂ))) • e11 +
      Complex.exp (-(a * ((x : ℂ) - (y : ℂ)))) • e22 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constDiagTransport, e11, e22]

private lemma hasDerivAt_exp_linear_x (c y : ℂ) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Complex.exp (c * ((ξ : ℂ) - y)))
      (c * Complex.exp (c * ((x : ℂ) - y))) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun ξ : ℝ ↦ c * ((ξ : ℂ) - y)) c x := by
    simpa using (h1.sub_const y).const_mul c
  simpa [mul_comm] using h2.cexp

private lemma hasDerivAt_exp_linear_y (c x : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Complex.exp (c * (x - (η : ℂ))))
      (-(c * Complex.exp (c * (x - (y : ℂ))))) y := by
  have h1 : HasDerivAt (fun η : ℝ ↦ (η : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h2 : HasDerivAt (fun η : ℝ ↦ c * (x - (η : ℂ))) (-c) y := by
    simpa using (h1.const_sub x).const_mul c
  simpa [mul_comm, neg_mul] using h2.cexp

/-- Inhabitation witness: `constDiagTransport a` is a genuine non-trivial transport matrix for
the constant traceless connection $L(\xi) = a (e_{11} - e_{22})$. -/
theorem isTransportMatrix_constDiag (a : ℂ) :
    IsTransportMatrix (fun _ ↦ a • (e11 - e22)) (constDiagTransport a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [constDiagTransport]
  · intro x y
    have hfn : (fun ξ : ℝ ↦ constDiagTransport a ξ y) =
        fun ξ : ℝ ↦ Complex.exp (a * ((ξ : ℂ) - (y : ℂ))) • e11 +
          Complex.exp (-a * ((ξ : ℂ) - (y : ℂ))) • e22 := by
      funext ξ; simpa [neg_mul] using constDiagTransport_eq_smul a ξ y
    rw [hfn]
    refine (((hasDerivAt_exp_linear_x a (y : ℂ) x).smul_const e11).add
      ((hasDerivAt_exp_linear_x (-a) (y : ℂ) x).smul_const e22)).congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [constDiagTransport, e11, e22, Matrix.mul_apply, Fin.sum_univ_two, neg_mul]
  · intro x y
    have hfn : (fun η : ℝ ↦ constDiagTransport a x η) =
        fun η : ℝ ↦ Complex.exp (a * ((x : ℂ) - (η : ℂ))) • e11 +
          Complex.exp (-a * ((x : ℂ) - (η : ℂ))) • e22 := by
      funext η; simpa [neg_mul] using constDiagTransport_eq_smul a x η
    rw [hfn]
    refine (((hasDerivAt_exp_linear_y a (x : ℂ) y).smul_const e11).add
      ((hasDerivAt_exp_linear_y (-a) (x : ℂ) y).smul_const e22)).congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [constDiagTransport, e11, e22, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, mul_comm]
  · intro x y z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [constDiagTransport, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;>
      ring_nf

private noncomputable def matACLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := matA
      map_add' := matA_add
      map_smul' := fun r A ↦ by simpa using matA_smul (r : ℂ) A }

private noncomputable def matBCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := matB
      map_add' := matB_add
      map_smul' := fun r B ↦ by simpa using matB_smul (r : ℂ) B }

private lemma hasDerivAt_matA {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ ↦ matA (f ξ)) (matA f') x :=
  matACLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_matB {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ ↦ matB (f ξ)) (matB f') x :=
  matBCLM.hasFDerivAt.comp_hasDerivAt x hf

/-- The integral formula for the Poisson bracket $\{T_a(x, y; \lambda), T_b(x, y; \mu)\}$
arising from an ultra-local linear $r$-matrix algebra
$\{L_a(\xi; \lambda), L_b(\eta; \mu)\} = [r_{ab}(\lambda - \mu), L_a(\xi; \lambda) +
L_b(\eta; \mu)] \delta(\xi - \eta)$. -/
noncomputable def monodromyBracketIntegral
    (L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ℝ) (lam mu : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∫ ξ in y..x,
    (matA (T x ξ lam) * matB (T x ξ mu)) *
      (yangianR (lam - mu) * (matA (L ξ lam) + matB (L ξ mu)) -
        (matA (L ξ lam) + matB (L ξ mu)) * yangianR (lam - mu)) *
      (matA (T ξ y lam) * matB (T ξ y mu))

lemma monodromyBracketIntegral_def
    (L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ℝ) (lam mu : ℂ) :
    monodromyBracketIntegral L T x y lam mu =
      ∫ ξ in y..x,
        (matA (T x ξ lam) * matB (T x ξ mu)) *
          (yangianR (lam - mu) * (matA (L ξ lam) + matB (L ξ mu)) -
            (matA (L ξ lam) + matB (L ξ mu)) * yangianR (lam - mu)) *
          (matA (T ξ y lam) * matB (T ξ y mu)) := rfl

/-- Fundamental-theorem-of-calculus derivation of the quadratic Sklyanin relation from the
ultra-local linear $r$-matrix algebra:
$\{T_a(x, y; \lambda), T_b(x, y; \mu)\} = [r_{ab}(\lambda - \mu), T_a(x, y; \lambda)
T_b(x, y; \mu)]$. -/
theorem monodromyBracketIntegral_eq_sklyanin
    {L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {x y : ℝ} {lam mu : ℂ}
    (hTlam : IsTransportMatrix (fun ξ ↦ L ξ lam) (fun u v ↦ T u v lam))
    (hTmu : IsTransportMatrix (fun ξ ↦ L ξ mu) (fun u v ↦ T u v mu))
    (hLlam : ContinuousOn (fun ξ ↦ L ξ lam) (Set.uIcc y x))
    (hLmu : ContinuousOn (fun ξ ↦ L ξ mu) (Set.uIcc y x)) :
    monodromyBracketIntegral L T x y lam mu =
      yangianR (lam - mu) * (matA (T x y lam) * matB (T x y mu)) -
        (matA (T x y lam) * matB (T x y mu)) * yangianR (lam - mu) := by
  let P : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun ξ ↦ matA (T x ξ lam) * matB (T x ξ mu)
  let Q : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun ξ ↦ matA (T ξ y lam) * matB (T ξ y mu)
  let R := yangianR (lam - mu)
  let F : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun ξ ↦ P ξ * R * Q ξ
  let f : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun ξ ↦ P ξ * (R * (matA (L ξ lam) + matB (L ξ mu)) -
      (matA (L ξ lam) + matB (L ξ mu)) * R) * Q ξ
  have hPderiv : ∀ ξ, HasDerivAt P (-(P ξ * (matA (L ξ lam) + matB (L ξ mu)))) ξ := by
    intro ξ
    refine ((hasDerivAt_matA (hTlam.2.2.1 x ξ)).mul
      (hasDerivAt_matB (hTmu.2.2.1 x ξ))).congr_deriv ?_
    simp only [P, matA_neg, matB_neg, matA_mul, matB_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_add_rev, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (matA (T x ξ lam)) (matA (L ξ lam)),
      matA_mul_matB_comm (L ξ lam) (T x ξ mu), ← Matrix.mul_assoc]
    abel
  have hQderiv : ∀ ξ, HasDerivAt Q ((matA (L ξ lam) + matB (L ξ mu)) * Q ξ) ξ := by
    intro ξ
    refine ((hasDerivAt_matA (hTlam.2.1 ξ y)).mul
      (hasDerivAt_matB (hTmu.2.1 ξ y))).congr_deriv ?_
    simp only [Q, matA_mul, matB_mul, Matrix.add_mul, ← Matrix.mul_assoc]
    rw [matA_mul_matB_comm (T ξ y lam) (L ξ mu)]
  have hFderiv : ∀ ξ, HasDerivAt F (f ξ) ξ := by
    intro ξ
    refine (((hPderiv ξ).mul_const R).mul (hQderiv ξ)).congr_deriv ?_
    simp only [f, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hPcont : ContinuousOn P (Set.uIcc y x) :=
    fun ξ _ ↦ (hPderiv ξ).continuousAt.continuousWithinAt
  have hQcont : ContinuousOn Q (Set.uIcc y x) :=
    fun ξ _ ↦ (hQderiv ξ).continuousAt.continuousWithinAt
  have hLcont : ContinuousOn (fun ξ ↦ matA (L ξ lam) + matB (L ξ mu)) (Set.uIcc y x) :=
    (matACLM.continuous.comp_continuousOn hLlam).add (matBCLM.continuous.comp_continuousOn hLmu)
  have hfcont : ContinuousOn f (Set.uIcc y x) :=
    ((hPcont.mul ((continuousOn_const.mul hLcont).sub (hLcont.mul continuousOn_const))).mul hQcont)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hFderiv ξ) hfcont.intervalIntegrable
  have hFx : F x = R * (matA (T x y lam) * matB (T x y mu)) := by
    simp only [F, P, Q, hTlam.1 x, hTmu.1 x, matA_one, matB_one, Matrix.one_mul]
  have hFy : F y = (matA (T x y lam) * matB (T x y mu)) * R := by
    simp only [F, P, Q, hTlam.1 y, hTmu.1 y, matA_one, matB_one, Matrix.mul_one]
  simpa only [monodromyBracketIntegral, f, P, Q, R, hFx, hFy] using hFTC

/-- The trace of any Sklyanin commutator $[r(\lambda - \mu), T_{1,a} T_{2,b}]$ vanishes,
establishing Poisson commutativity $\{\mathfrak{t}(\lambda), \mathfrak{t}(\mu)\} = 0$ of
periodic transfer matrices. -/
theorem trace_comm_yangianR_eq_zero (lam mu : ℂ) (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (yangianR (lam - mu) * (matA T₁ * matB T₂) -
      (matA T₁ * matB T₂) * yangianR (lam - mu)).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Periodic transfer-matrix Poisson commutativity directly from the monodromy bracket integral:
$\mathrm{tr}_{ab}\{T_a(x, y; \lambda), T_b(x, y; \mu)\} = 0$. -/
theorem trace_monodromyBracketIntegral_eq_zero
    {L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {x y : ℝ} {lam mu : ℂ}
    (hTlam : IsTransportMatrix (fun ξ ↦ L ξ lam) (fun u v ↦ T u v lam))
    (hTmu : IsTransportMatrix (fun ξ ↦ L ξ mu) (fun u v ↦ T u v mu))
    (hLlam : ContinuousOn (fun ξ ↦ L ξ lam) (Set.uIcc y x))
    (hLmu : ContinuousOn (fun ξ ↦ L ξ mu) (Set.uIcc y x)) :
    (monodromyBracketIntegral L T x y lam mu).trace = 0 := by
  rw [monodromyBracketIntegral_eq_sklyanin hTlam hTmu hLlam hLmu]
  exact trace_comm_yangianR_eq_zero lam mu (T x y lam) (T x y mu)

/-! ### Open-Boundary Reflection Algebra and Open Transfer-Matrix Commutativity -/

/-- The open-boundary double-row monodromy matrix
$M(\lambda) = T(\lambda) K_-(\lambda) T(-\lambda)^{-1}$. -/
noncomputable def openMonodromy (T Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  T lam * Kminus lam * (T (-lam))⁻¹

/-- The open-boundary transfer matrix
$\bar{\mathfrak{t}}(\lambda) = \mathrm{tr}(K_+(\lambda) T(\lambda) K_-(\lambda)
T(-\lambda)^{-1})$. -/
noncomputable def openTransfer (T Kplus Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) : ℂ :=
  (Kplus lam * openMonodromy T Kminus lam).trace

lemma openMonodromy_def (T Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    openMonodromy T Kminus lam = T lam * Kminus lam * (T (-lam))⁻¹ := rfl

lemma openTransfer_def (T Kplus Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    openTransfer T Kplus Kminus lam = (Kplus lam * openMonodromy T Kminus lam).trace := rfl

/-- The 4-term Leibniz expansion of $\{M_a(\lambda), M_b(\mu)\}$ for
$M(\lambda) = T(\lambda) K_-(\lambda) T(-\lambda)^{-1}$ under the Sklyanin quadratic bracket
$\{T_a(\alpha), T_b(\beta)\} = [r_{ab}(\alpha - \beta), T_a(\alpha) T_b(\beta)]$ with
non-dynamical $K_-$. -/
noncomputable def openMonodromyBracket (T Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (lam mu : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let Ta := matA (T lam)
  let Tb := matB (T mu)
  let Ka := matA (Kminus lam)
  let Kb := matB (Kminus mu)
  let Tia := matA (T (-lam))⁻¹
  let Tib := matB (T (-mu))⁻¹
  let Rm := yangianR (lam - mu)
  let Rp := yangianR (lam + mu)
  let Rnp := yangianR (-lam - mu)
  let Rnm := yangianR (-lam + mu)
  (Rm * (Ta * Tb) - (Ta * Tb) * Rm) * (Ka * Tia) * (Kb * Tib) +
  (-(Tb * Kb * Tib * (Rp * (Ta * matB (T (-mu))) - (Ta * matB (T (-mu))) * Rp) *
    Tib * Ka * Tia)) +
  (-(Ta * Ka * Tia * (Rnp * (matA (T (-lam)) * Tb) - (matA (T (-lam)) * Tb) * Rnp) *
    Tia * Kb * Tib)) +
  (Ta * Ka * Tb * Kb * Tia * Tib *
    (Rnm * (matA (T (-lam)) * matB (T (-mu))) - (matA (T (-lam)) * matB (T (-mu))) * Rnm) *
    Tia * Tib)

lemma openMonodromyBracket_def (T Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (lam mu : ℂ) :
    openMonodromyBracket T Kminus lam mu =
      (yangianR (lam - mu) * (matA (T lam) * matB (T mu)) -
          (matA (T lam) * matB (T mu)) * yangianR (lam - mu)) *
        (matA (Kminus lam) * matA (T (-lam))⁻¹) * (matB (Kminus mu) * matB (T (-mu))⁻¹) +
      (-(matB (T mu) * matB (Kminus mu) * matB (T (-mu))⁻¹ *
        (yangianR (lam + mu) * (matA (T lam) * matB (T (-mu))) -
          (matA (T lam) * matB (T (-mu))) * yangianR (lam + mu)) *
        matB (T (-mu))⁻¹ * matA (Kminus lam) * matA (T (-lam))⁻¹)) +
      (-(matA (T lam) * matA (Kminus lam) * matA (T (-lam))⁻¹ *
        (yangianR (-lam - mu) * (matA (T (-lam)) * matB (T mu)) -
          (matA (T (-lam)) * matB (T mu)) * yangianR (-lam - mu)) *
        matA (T (-lam))⁻¹ * matB (Kminus mu) * matB (T (-mu))⁻¹)) +
      (matA (T lam) * matA (Kminus lam) * matB (T mu) * matB (Kminus mu) *
        matA (T (-lam))⁻¹ * matB (T (-mu))⁻¹ *
        (yangianR (-lam + mu) * (matA (T (-lam)) * matB (T (-mu))) -
          (matA (T (-lam)) * matB (T (-mu))) * yangianR (-lam + mu)) *
        matA (T (-lam))⁻¹ * matB (T (-mu))⁻¹) := rfl

private lemma matA_inv_mul_self {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det) :
    matA A⁻¹ * matA A = 1 := by rw [← matA_mul, Matrix.nonsing_inv_mul _ hA, matA_one]

private lemma matA_mul_inv_self {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det) :
    matA A * matA A⁻¹ = 1 := by rw [← matA_mul, Matrix.mul_nonsing_inv _ hA, matA_one]

private lemma matB_inv_mul_self {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsUnit B.det) :
    matB B⁻¹ * matB B = 1 := by rw [← matB_mul, Matrix.nonsing_inv_mul _ hB, matB_one]

private lemma matB_mul_inv_self {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsUnit B.det) :
    matB B * matB B⁻¹ = 1 := by rw [← matB_mul, Matrix.mul_nonsing_inv _ hB, matB_one]

private lemma openMonodromyBracket_term1
    (Ta Tb Ka Kb Tia Tib Rm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c1 : Ka * Tb = Tb * Ka) (c2 : Tia * Kb = Kb * Tia) (c3 : Tia * Tb = Tb * Tia) :
    (Rm * (Ta * Tb) - (Ta * Tb) * Rm) * (Ka * Tia) * (Kb * Tib) =
      Rm * ((Ta * Ka * Tia) * (Tb * Kb * Tib)) - Ta * Tb * Rm * (Ka * Kb) * Tia * Tib := by
  have hL : Rm * (Ta * Tb) * (Ka * Tia) * (Kb * Tib) =
      Rm * ((Ta * Ka * Tia) * (Tb * Kb * Tib)) := by
    calc Rm * (Ta * Tb) * (Ka * Tia) * (Kb * Tib)
        = Rm * Ta * (Tb * Ka) * (Tia * Kb) * Tib := by simp only [Matrix.mul_assoc]
      _ = Rm * Ta * Ka * (Tb * (Kb * Tia)) * Tib := by rw [← c1, c2]; simp only [Matrix.mul_assoc]
      _ = Rm * Ta * Ka * (Tb * Tia) * Kb * Tib := by rw [← c2]; simp only [Matrix.mul_assoc]
      _ = Rm * ((Ta * Ka * Tia) * (Tb * Kb * Tib)) := by rw [← c3]; simp only [Matrix.mul_assoc]
  have hR : (Ta * Tb) * Rm * (Ka * Tia) * (Kb * Tib) =
      Ta * Tb * Rm * (Ka * Kb) * Tia * Tib := by
    calc (Ta * Tb) * Rm * (Ka * Tia) * (Kb * Tib)
        = Ta * Tb * Rm * Ka * (Tia * Kb) * Tib := by simp only [Matrix.mul_assoc]
      _ = Ta * Tb * Rm * (Ka * Kb) * Tia * Tib := by rw [c2]; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.sub_mul, hL, hR]

private lemma openMonodromyBracket_term2
    (Ta Tb Tnb Ka Kb Tia Tib Rp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hTibL : Tib * Tnb = 1) (hTibR : Tnb * Tib = 1)
    (c1 : Ta * Tib = Tib * Ta) (c2 : Ka * Tib = Tib * Ka)
    (c3 : Ta * Kb = Kb * Ta) (c4 : Tia * Tib = Tib * Tia) (c5 : Ta * Tb = Tb * Ta) :
    -(Tb * Kb * Tib * (Rp * (Ta * Tnb) - (Ta * Tnb) * Rp) * Tib * Ka * Tia) =
      -(Tb * Kb * Tib * Rp * (Ta * Ka * Tia)) + Ta * Tb * (Kb * Rp * Ka) * Tia * Tib := by
  have hL : Tb * Kb * Tib * (Rp * (Ta * Tnb)) * Tib * Ka * Tia =
      Tb * Kb * Tib * Rp * (Ta * Ka * Tia) := by
    calc Tb * Kb * Tib * (Rp * (Ta * Tnb)) * Tib * Ka * Tia
        = Tb * Kb * Tib * Rp * Ta * (Tnb * Tib) * Ka * Tia := by simp only [Matrix.mul_assoc]
      _ = Tb * Kb * Tib * Rp * (Ta * Ka * Tia) := by
          rw [hTibR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hR : Tb * Kb * Tib * ((Ta * Tnb) * Rp) * Tib * Ka * Tia =
      Ta * Tb * (Kb * Rp * Ka) * Tia * Tib := by
    calc Tb * Kb * Tib * ((Ta * Tnb) * Rp) * Tib * Ka * Tia
        = Tb * Kb * (Tib * Ta) * Tnb * Rp * (Tib * Ka) * Tia := by simp only [Matrix.mul_assoc]
      _ = Tb * (Kb * Ta) * (Tib * Tnb) * Rp * Ka * (Tib * Tia) := by
          rw [← c1, ← c2]; simp only [Matrix.mul_assoc]
      _ = (Tb * Ta) * (Kb * Rp * Ka) * Tia * Tib := by
          rw [← c3, hTibL, ← c4, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Ta * Tb * (Kb * Rp * Ka) * Tia * Tib := by rw [← c5]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, hL, hR,
    neg_sub, sub_eq_add_neg, add_comm]

private lemma openMonodromyBracket_term3
    (Ta Tb Tna Ka Kb Tia Tib Rp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hTiaL : Tia * Tna = 1) (hTiaR : Tna * Tia = 1)
    (c1 : Tna * Tb = Tb * Tna) (c2 : Tia * Kb = Kb * Tia) (c3 : Ka * Tb = Tb * Ka) :
    -(Ta * Ka * Tia * (-Rp * (Tna * Tb) - (Tna * Tb) * (-Rp)) * Tia * Kb * Tib) =
      Ta * Ka * Tia * Rp * (Tb * Kb * Tib) - Ta * Tb * (Ka * Rp * Kb) * Tia * Tib := by
  rw [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
  have hL : Ta * Ka * Tia * (Rp * (Tna * Tb)) * Tia * Kb * Tib =
      Ta * Ka * Tia * Rp * (Tb * Kb * Tib) := by
    calc Ta * Ka * Tia * (Rp * (Tna * Tb)) * Tia * Kb * Tib
        = Ta * Ka * Tia * Rp * (Tna * Tb) * Tia * Kb * Tib := by simp only [Matrix.mul_assoc]
      _ = Ta * Ka * Tia * Rp * Tb * (Tna * Tia) * Kb * Tib := by
          rw [c1]; simp only [Matrix.mul_assoc]
      _ = Ta * Ka * Tia * Rp * (Tb * Kb * Tib) := by
          rw [hTiaR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hR : Ta * Ka * Tia * ((Tna * Tb) * Rp) * Tia * Kb * Tib =
      Ta * Tb * (Ka * Rp * Kb) * Tia * Tib := by
    calc Ta * Ka * Tia * ((Tna * Tb) * Rp) * Tia * Kb * Tib
        = Ta * Ka * (Tia * Tna) * Tb * Rp * (Tia * Kb) * Tib := by simp only [Matrix.mul_assoc]
      _ = Ta * (Ka * Tb) * Rp * Kb * Tia * Tib := by
          rw [hTiaL, c2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Ta * Tb * (Ka * Rp * Kb) * Tia * Tib := by rw [c3]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, hL, hR]
  abel

private lemma openMonodromyBracket_term4
    (Ta Tb Tna Tnb Ka Kb Tia Tib Rm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hTiaL : Tia * Tna = 1) (hTiaR : Tna * Tia = 1)
    (hTibL : Tib * Tnb = 1) (hTibR : Tnb * Tib = 1)
    (c1 : Tia * Kb = Kb * Tia) (c2 : Tia * Tb = Tb * Tia)
    (c3 : Tia * Tnb = Tnb * Tia) (c4 : Ka * Tb = Tb * Ka) (c5 : Tna * Tib = Tib * Tna) :
    Ta * Ka * Tb * Kb * Tia * Tib *
      (-Rm * (Tna * Tnb) - (Tna * Tnb) * (-Rm)) * Tia * Tib =
      -((Ta * Ka * Tia) * (Tb * Kb * Tib) * Rm) + Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib := by
  rw [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
  have hfront : Ta * Ka * Tb * Kb * Tia * Tib = (Ta * Ka * Tia) * (Tb * Kb * Tib) := by
    calc Ta * Ka * Tb * Kb * Tia * Tib
        = Ta * Ka * (Tb * (Kb * Tia)) * Tib := by simp only [Matrix.mul_assoc]
      _ = Ta * Ka * (Tb * Tia) * Kb * Tib := by rw [← c1]; simp only [Matrix.mul_assoc]
      _ = (Ta * Ka * Tia) * (Tb * Kb * Tib) := by rw [← c2]; simp only [Matrix.mul_assoc]
  have hL : Ta * Ka * Tb * Kb * Tia * Tib * (Rm * (Tna * Tnb)) * Tia * Tib =
      (Ta * Ka * Tia) * (Tb * Kb * Tib) * Rm := by
    calc Ta * Ka * Tb * Kb * Tia * Tib * (Rm * (Tna * Tnb)) * Tia * Tib
        = (Ta * Ka * Tia) * (Tb * Kb * Tib) * Rm * Tna * (Tnb * Tia) * Tib := by
          rw [hfront]; simp only [Matrix.mul_assoc]
      _ = (Ta * Ka * Tia) * (Tb * Kb * Tib) * Rm * (Tna * Tia) * (Tnb * Tib) := by
          rw [← c3]; simp only [Matrix.mul_assoc]
      _ = (Ta * Ka * Tia) * (Tb * Kb * Tib) * Rm := by
          rw [hTiaR, hTibR, Matrix.mul_one, Matrix.mul_one]
  have hR : Ta * Ka * Tb * Kb * Tia * Tib * ((Tna * Tnb) * Rm) * Tia * Tib =
      Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib := by
    calc Ta * Ka * Tb * Kb * Tia * Tib * ((Tna * Tnb) * Rm) * Tia * Tib
        = Ta * (Ka * Tb) * Kb * Tia * (Tib * Tna) * Tnb * Rm * Tia * Tib := by
          simp only [Matrix.mul_assoc]
      _ = Ta * Tb * Ka * Kb * (Tia * Tna) * (Tib * Tnb) * Rm * Tia * Tib := by
          rw [c4, ← c5]; simp only [Matrix.mul_assoc]
      _ = Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib := by
          rw [hTiaL, hTibL, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.neg_mul, hL, hR]

/-- Sklyanin reflection algebra for the double-row monodromy matrix
$M(\lambda) = T(\lambda) K_-(\lambda) T(-\lambda)^{-1}$: when $K_-$ satisfies the classical
reflection equation and $T(-\lambda), T(-\mu)$ are invertible,
$\{M_a(\lambda), M_b(\mu)\} = [r_{ab}(\lambda - \mu), M_a(\lambda) M_b(\mu)] +
M_a(\lambda) r_{ab}(\lambda + \mu) M_b(\mu) - M_b(\mu) r_{ab}(\lambda + \mu) M_a(\lambda)$. -/
theorem openMonodromyBracket_eq_reflection
    {T Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {lam mu : ℂ}
    (hKm : SatisfiesClassicalReflection Kminus)
    (hsub : lam - mu ≠ 0) (hadd : lam + mu ≠ 0)
    (hTlam : IsUnit (T (-lam)).det) (hTmu : IsUnit (T (-mu)).det) :
    openMonodromyBracket T Kminus lam mu =
      (yangianR (lam - mu) *
          (matA (openMonodromy T Kminus lam) * matB (openMonodromy T Kminus mu)) -
        (matA (openMonodromy T Kminus lam) * matB (openMonodromy T Kminus mu)) *
          yangianR (lam - mu)) +
      matA (openMonodromy T Kminus lam) * yangianR (lam + mu) *
        matB (openMonodromy T Kminus mu) -
      matB (openMonodromy T Kminus mu) * yangianR (lam + mu) *
        matA (openMonodromy T Kminus lam) := by
  set Ta := matA (T lam); set Tb := matB (T mu)
  set Tna := matA (T (-lam)); set Tnb := matB (T (-mu))
  set Tia := matA (T (-lam))⁻¹; set Tib := matB (T (-mu))⁻¹
  set Ka := matA (Kminus lam); set Kb := matB (Kminus mu)
  set Rm := yangianR (lam - mu); set Rp := yangianR (lam + mu)
  have hRnp : yangianR (-lam - mu) = -Rp := by
    rw [show -lam - mu = -(lam + mu) by ring, yangianR_neg]
  have hRnm : yangianR (-lam + mu) = -Rm := by
    rw [show -lam + mu = -(lam - mu) by ring, yangianR_neg]
  have hMa : matA (openMonodromy T Kminus lam) = Ta * Ka * Tia := by
    simp [openMonodromy, Ta, Ka, Tia]
  have hMb : matB (openMonodromy T Kminus mu) = Tb * Kb * Tib := by
    simp [openMonodromy, Tb, Kb, Tib]
  have ht1 := openMonodromyBracket_term1 Ta Tb Ka Kb Tia Tib Rm
    (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _)
  have ht2 := openMonodromyBracket_term2 Ta Tb Tnb Ka Kb Tia Tib Rp
    (matB_inv_mul_self hTmu) (matB_mul_inv_self hTmu) (matA_mul_matB_comm _ _)
    (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _)
    (matA_mul_matB_comm _ _)
  have ht3 := openMonodromyBracket_term3 Ta Tb Tna Ka Kb Tia Tib Rp
    (matA_inv_mul_self hTlam) (matA_mul_inv_self hTlam)
    (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _)
  have ht4 := openMonodromyBracket_term4 Ta Tb Tna Tnb Ka Kb Tia Tib Rm
    (matA_inv_mul_self hTlam) (matA_mul_inv_self hTlam)
    (matB_inv_mul_self hTmu) (matB_mul_inv_self hTmu) (matA_mul_matB_comm _ _)
    (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _) (matA_mul_matB_comm _ _)
    (matA_mul_matB_comm _ _)
  have hmid : -(Ta * Tb * Rm * (Ka * Kb) * Tia * Tib) + Ta * Tb * (Kb * Rp * Ka) * Tia * Tib +
      (-(Ta * Tb * (Ka * Rp * Kb) * Tia * Tib)) + Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib = 0 := by
    have heq : -(Ta * Tb * Rm * (Ka * Kb) * Tia * Tib) + Ta * Tb * (Kb * Rp * Ka) * Tia * Tib +
        (-(Ta * Tb * (Ka * Rp * Kb) * Tia * Tib)) + Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib =
        -((Ta * Tb) * ((Rm * (Ka * Kb) - (Ka * Kb) * Rm) + Ka * Rp * Kb - Kb * Rp * Ka) *
          (Tia * Tib)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [heq, hKm hsub hadd, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  change (Rm * (Ta * Tb) - (Ta * Tb) * Rm) * (Ka * Tia) * (Kb * Tib) +
      (-(Tb * Kb * Tib * (Rp * (Ta * Tnb) - (Ta * Tnb) * Rp) * Tib * Ka * Tia)) +
      (-(Ta * Ka * Tia * (yangianR (-lam - mu) * (Tna * Tb) -
        (Tna * Tb) * yangianR (-lam - mu)) * Tia * Kb * Tib)) +
      (Ta * Ka * Tb * Kb * Tia * Tib *
        (yangianR (-lam + mu) * (Tna * Tnb) - (Tna * Tnb) * yangianR (-lam + mu)) * Tia * Tib) = _
  rw [hRnp, hRnm, ht1, ht2, ht3, ht4, hMa, hMb]
  set M_a := Ta * Ka * Tia; set M_b := Tb * Kb * Tib
  set m1 := Ta * Tb * Rm * (Ka * Kb) * Tia * Tib; set m2 := Ta * Tb * (Kb * Rp * Ka) * Tia * Tib
  set m3 := Ta * Tb * (Ka * Rp * Kb) * Tia * Tib; set m4 := Ta * Tb * ((Ka * Kb) * Rm) * Tia * Tib
  have hrearr : (Rm * (M_a * M_b) - m1) + (-(M_b * Rp * M_a) + m2) +
      (M_a * Rp * M_b - m3) + (-(M_a * M_b * Rm) + m4) =
      ((Rm * (M_a * M_b) - (M_a * M_b) * Rm) + M_a * Rp * M_b - M_b * Rp * M_a) +
        (-m1 + m2 + -m3 + m4) := by abel
  rw [hrearr, hmid, add_zero]

private lemma trace_open_reflection_duality (lam mu : ℂ)
    (A B X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (matA A * matB B *
      ((yangianR (lam - mu) * (matA X * matB Y) - (matA X * matB Y) * yangianR (lam - mu)) +
        matA X * yangianR (lam + mu) * matB Y - matB Y * yangianR (lam + mu) * matA X)).trace =
    -((yangianR (lam - mu) * (matA A * matB B) - (matA A * matB B) * yangianR (lam - mu) +
        matA A * yangianR (lam + mu) * matB B - matB B * yangianR (lam + mu) * matA A) *
      (matA X * matB Y)).trace := by
  simp only [yangianR, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    matA_apply, matB_apply, permMat_apply, Matrix.one_apply, Fin.isValue, and_true, true_and,
    one_ne_zero, zero_ne_one, and_false, false_and, ↓reduceIte, mul_one, mul_zero, one_mul,
    zero_mul, add_zero, zero_add]
  ring

/-- Open transfer-matrix Poisson commutativity:
$\mathrm{tr}_{ab}(K_{+,a}(\lambda) K_{+,b}(\mu) \{M_a(\lambda), M_b(\mu)\}) = 0$
whenever both boundary matrices $K_+, K_-$ satisfy the classical reflection equation and
$T(-\lambda), T(-\mu)$ are invertible. -/
theorem openTransferBracket_eq_zero
    {T Kplus Kminus : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {lam mu : ℂ}
    (hKp : SatisfiesClassicalReflection Kplus)
    (hKm : SatisfiesClassicalReflection Kminus)
    (hsub : lam - mu ≠ 0) (hadd : lam + mu ≠ 0)
    (hTlam : IsUnit (T (-lam)).det) (hTmu : IsUnit (T (-mu)).det) :
    (matA (Kplus lam) * matB (Kplus mu) * openMonodromyBracket T Kminus lam mu).trace = 0 := by
  rw [openMonodromyBracket_eq_reflection hKm hsub hadd hTlam hTmu,
    trace_open_reflection_duality, hKp hsub hadd, Matrix.zero_mul, Matrix.trace_zero, neg_zero]

end Papers.arxiv_1811_08770
