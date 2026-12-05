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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spin Coordinates, $\mathfrak{sl}_2$ Lax Pair, and Isotropic Landau--Lifshitz Equations

Foundational spin-vector and $\mathfrak{sl}_2(\mathbb{C})$ matrix calculus for
Iain Findlay, *A Dual Construction of the Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2`
(Physica D 398, 13-22 (2019)). Formalizes light-cone coordinates $S_\pm, S_z$, the traceless
matrix `spinMat`, Casimir constraints, the Lax pair `(laxU, laxV)`, auxiliary linear problem
compatibility, equivalences between zero curvature, vector/component Landau--Lifshitz PDEs, and
dual space-evolution PDEs, plus an exact smooth non-constant witness `spinWaveSol`.

## Main declarations

- Spin & $\mathfrak{sl}_2$ algebra: `spinPlus`, `spinMinus`, `spinZ`, `vecOfSpin`, `spinMat`,
  `spinMatOfPMZ`, `spin_casimir_eq`, `spin_tangentCasimir_eq`, `matComm`, `trace_spinMat`,
  `det_spinMat`, `spinMat_mul_spinMat`, `spinMat_sq`, `spinMat_sq_of_casimir`,
  `spinMat_anticomm`, `spinMat_anticomm_zero`, `spinMat_comm`, `matComm_spinMat`,
  `spinMat_mul_spinMat_of_orth`.
- Lax pair & compatibility: `laxU`, `laxV`, `hasDerivAt_matrix_iff_entrywise`,
  `hasDerivAt_matrix_mul`, `hasDerivAt_dotProduct`, `hasDerivAt_spinMat`, `hasDerivAt_laxU`,
  `hasDerivAt_laxV`, `zeroCurvature_mul_eq_zero_of_alp`, `zeroCurvature_eq_zero_of_alp_isUnit`.
- EoMs & duality: `eom_vec_iff_eom_components`, `laxPair_zeroCurvature_eq`,
  `laxPair_zeroCurvature_iff_eom`, `dotProduct_deriv_eq_zero_of_const`,
  `dotProduct_secondDeriv_add_sq_eq_zero_of_const`, `zeroCurvature_iff_eom_pde`,
  `eom_vec_iff_dual_eom_vec`, `eom_pde_iff_dual_eom_pde`, `dual_eom_vec_iff_dual_eom_components`.
- Exact solution witness: `spinWavePhase`, `spinWaveSol`, `spinWaveSol_dotProduct`,
  `spinWaveSol_satisfies_eom`, `spinWaveSol_satisfies_zeroCurvature`,
  `spinWaveSol_satisfies_dual_eom`, `spinWaveSol_nonconstant_x`, `spinWaveSol_nonconstant_t`.

## Source correspondence

- Eq. (1.1), Eq. (1.3): `eom_vec_iff_eom_components`.
- Eq. (1.4), Eq. (1.5), Eq. (1.6): `laxU`, `laxV`,
  `zeroCurvature_mul_eq_zero_of_alp`, `zeroCurvature_eq_zero_of_alp_isUnit`,
  `laxPair_zeroCurvature_iff_eom`, `zeroCurvature_iff_eom_pde`.
- Eq. (2.4), Eq. (3.1), Eq. (3.4), Eq. (3.6):
  `spin_casimir_eq`, `spin_tangentCasimir_eq`.
- Eq. (3.17), Eq. (3.18): `eom_vec_iff_dual_eom_vec`,
  `eom_pde_iff_dual_eom_pde`, `dual_eom_vec_iff_dual_eom_components`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_1811_08770

noncomputable section

/-! ### 1. Spin Coordinates, $\mathfrak{sl}_2$ Embedding, and Casimir Constraints -/

section SpinCoordinates

/-- Raising spin coordinate $S_+ = S_x + \mathrm{i} S_y$ for $S = (S_x, S_y, S_z)^T$. -/
def spinPlus (S : Fin 3 → ℂ) : ℂ := S 0 + Complex.I * S 1
theorem spinPlus_def (S : Fin 3 → ℂ) : spinPlus S = S 0 + Complex.I * S 1 := rfl

/-- Lowering spin coordinate $S_- = S_x - \mathrm{i} S_y$ for $S = (S_x, S_y, S_z)^T$. -/
def spinMinus (S : Fin 3 → ℂ) : ℂ := S 0 - Complex.I * S 1
theorem spinMinus_def (S : Fin 3 → ℂ) : spinMinus S = S 0 - Complex.I * S 1 := rfl

/-- Axial spin coordinate $S_z$ for $S = (S_x, S_y, S_z)^T$. -/
def spinZ (S : Fin 3 → ℂ) : ℂ := S 2
theorem spinZ_def (S : Fin 3 → ℂ) : spinZ S = S 2 := rfl

@[simp, grind =] theorem spinPlus_add (u v : Fin 3 → ℂ) :
    spinPlus (u + v) = spinPlus u + spinPlus v := by dsimp [spinPlus_def]; ring
@[simp, grind =] theorem spinPlus_sub (u v : Fin 3 → ℂ) :
    spinPlus (u - v) = spinPlus u - spinPlus v := by dsimp [spinPlus_def]; ring
@[simp, grind =] theorem spinPlus_neg (u : Fin 3 → ℂ) :
    spinPlus (-u) = -spinPlus u := by dsimp [spinPlus_def]; ring
@[simp, grind =] theorem spinPlus_smul (a : ℂ) (u : Fin 3 → ℂ) :
    spinPlus (a • u) = a * spinPlus u := by dsimp [spinPlus_def]; ring
@[simp, grind =] theorem spinPlus_zero : spinPlus 0 = 0 := by simp [spinPlus_def]

@[simp, grind =] theorem spinMinus_add (u v : Fin 3 → ℂ) :
    spinMinus (u + v) = spinMinus u + spinMinus v := by dsimp [spinMinus_def]; ring
@[simp, grind =] theorem spinMinus_sub (u v : Fin 3 → ℂ) :
    spinMinus (u - v) = spinMinus u - spinMinus v := by dsimp [spinMinus_def]; ring
@[simp, grind =] theorem spinMinus_neg (u : Fin 3 → ℂ) :
    spinMinus (-u) = -spinMinus u := by dsimp [spinMinus_def]; ring
@[simp, grind =] theorem spinMinus_smul (a : ℂ) (u : Fin 3 → ℂ) :
    spinMinus (a • u) = a * spinMinus u := by dsimp [spinMinus_def]; ring
@[simp, grind =] theorem spinMinus_zero : spinMinus 0 = 0 := by simp [spinMinus_def]

@[simp, grind =] theorem spinZ_add (u v : Fin 3 → ℂ) : spinZ (u + v) = spinZ u + spinZ v := rfl
@[simp, grind =] theorem spinZ_sub (u v : Fin 3 → ℂ) : spinZ (u - v) = spinZ u - spinZ v := rfl
@[simp, grind =] theorem spinZ_neg (u : Fin 3 → ℂ) : spinZ (-u) = -spinZ u := rfl
@[simp, grind =] theorem spinZ_smul (a : ℂ) (u : Fin 3 → ℂ) : spinZ (a • u) = a * spinZ u := rfl
@[simp, grind =] theorem spinZ_zero : spinZ 0 = 0 := rfl

/-- Two spin vectors in $\mathbb{C}^3$ are equal iff their $(S_+, S_-, S_z)$ coordinates match. -/
theorem spin_ext {u v : Fin 3 → ℂ} (hp : spinPlus u = spinPlus v)
    (hm : spinMinus u = spinMinus v) (hz : spinZ u = spinZ v) : u = v := by
  simp only [spinPlus_def, spinMinus_def, spinZ_def] at hp hm hz
  ext i; fin_cases i
  · exact mul_left_cancel₀ (by norm_num) (show (2 : ℂ) * u 0 = 2 * v 0 by
      linear_combination hp + hm)
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (show (2 * Complex.I) * u 1 = (2 * Complex.I) * v 1 by linear_combination hp - hm)
  · exact hz

/-- Reconstruct $(S_x, S_y, S_z)^T \in \mathbb{C}^3$ from light-cone $(S_+, S_-, S_z)$. -/
def vecOfSpin (sp sm sz : ℂ) : Fin 3 → ℂ := ![(sp + sm) / 2, (sp - sm) / (2 * Complex.I), sz]
theorem vecOfSpin_def (sp sm sz : ℂ) :
    vecOfSpin sp sm sz = ![(sp + sm) / 2, (sp - sm) / (2 * Complex.I), sz] := rfl
@[simp, grind =] theorem vecOfSpin_zero_idx (sp sm sz : ℂ) :
    vecOfSpin sp sm sz 0 = (sp + sm) / 2 := rfl
@[simp, grind =] theorem vecOfSpin_one_idx (sp sm sz : ℂ) :
    vecOfSpin sp sm sz 1 = (sp - sm) / (2 * Complex.I) := rfl
@[simp, grind =] theorem vecOfSpin_two_idx (sp sm sz : ℂ) : vecOfSpin sp sm sz 2 = sz := rfl

@[simp, grind =] theorem spinPlus_vecOfSpin (sp sm sz : ℂ) :
    spinPlus (vecOfSpin sp sm sz) = sp := by
  simp only [spinPlus_def, vecOfSpin_zero_idx, vecOfSpin_one_idx]
  field_simp [Complex.I_ne_zero]; ring
@[simp, grind =] theorem spinMinus_vecOfSpin (sp sm sz : ℂ) :
    spinMinus (vecOfSpin sp sm sz) = sm := by
  simp only [spinMinus_def, vecOfSpin_zero_idx, vecOfSpin_one_idx]
  field_simp [Complex.I_ne_zero]; ring
@[simp, grind =] theorem spinZ_vecOfSpin (sp sm sz : ℂ) : spinZ (vecOfSpin sp sm sz) = sz := rfl
@[simp, grind =] theorem vecOfSpin_spin (S : Fin 3 → ℂ) :
    vecOfSpin (spinPlus S) (spinMinus S) (spinZ S) = S := by apply spin_ext <;> simp

/-- Traceless $2 \times 2$ $\mathfrak{sl}_2(\mathbb{C})$ spin matrix
$\begin{pmatrix} S_z & S_- \\ S_+ & -S_z \end{pmatrix}$ attached to $S \in \mathbb{C}^3$. -/
def spinMat (S : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![spinZ S, spinMinus S], ![spinPlus S, -spinZ S]]
theorem spinMat_def (S : Fin 3 → ℂ) :
    spinMat S = Matrix.of ![![spinZ S, spinMinus S], ![spinPlus S, -spinZ S]] := rfl
@[simp, grind =] theorem spinMat_00 (S : Fin 3 → ℂ) : spinMat S 0 0 = spinZ S := rfl
@[simp, grind =] theorem spinMat_01 (S : Fin 3 → ℂ) : spinMat S 0 1 = spinMinus S := rfl
@[simp, grind =] theorem spinMat_10 (S : Fin 3 → ℂ) : spinMat S 1 0 = spinPlus S := rfl
@[simp, grind =] theorem spinMat_11 (S : Fin 3 → ℂ) : spinMat S 1 1 = -spinZ S := rfl

private lemma fin2_mat_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

@[simp] theorem spinMat_add (u v : Fin 3 → ℂ) : spinMat (u + v) = spinMat u + spinMat v := by
  apply fin2_mat_ext <;> simp only [Matrix.add_apply, spinMat_00, spinMat_01, spinMat_10,
    spinMat_11, spinPlus_add, spinMinus_add, spinZ_add, neg_add]
@[simp] theorem spinMat_neg (u : Fin 3 → ℂ) : spinMat (-u) = -spinMat u := by
  apply fin2_mat_ext <;> simp
@[simp] theorem spinMat_sub (u v : Fin 3 → ℂ) : spinMat (u - v) = spinMat u - spinMat v := by
  rw [sub_eq_add_neg, spinMat_add, spinMat_neg, sub_eq_add_neg]
@[simp] theorem spinMat_smul (a : ℂ) (u : Fin 3 → ℂ) : spinMat (a • u) = a • spinMat u := by
  apply fin2_mat_ext <;> simp
@[simp] theorem spinMat_zero : spinMat 0 = 0 := by apply fin2_mat_ext <;> simp
@[simp] theorem spinMat_inj {u v : Fin 3 → ℂ} : spinMat u = spinMat v ↔ u = v := by
  refine ⟨fun h ↦ spin_ext ?_ ?_ ?_, fun h ↦ by rw [h]⟩
  · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
  · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h

/-- Traceless $2 \times 2$ $\mathfrak{sl}_2(\mathbb{C})$ matrix constructed directly from
light-cone coordinates $(S_+, S_-, S_z)$. -/
def spinMatOfPMZ (sp sm sz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := spinMat (vecOfSpin sp sm sz)
theorem spinMatOfPMZ_def (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz = spinMat (vecOfSpin sp sm sz) := rfl
theorem spinMatOfPMZ_eq_of (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz = Matrix.of ![![sz, sm], ![sp, -sz]] := by
  apply fin2_mat_ext <;> simp [spinMatOfPMZ_def]
@[simp, grind =] theorem spinMatOfPMZ_00 (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz 0 0 = sz := by simp [spinMatOfPMZ_def]
@[simp, grind =] theorem spinMatOfPMZ_01 (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz 0 1 = sm := by simp [spinMatOfPMZ_def]
@[simp, grind =] theorem spinMatOfPMZ_10 (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz 1 0 = sp := by simp [spinMatOfPMZ_def]
@[simp, grind =] theorem spinMatOfPMZ_11 (sp sm sz : ℂ) :
    spinMatOfPMZ sp sm sz 1 1 = -sz := by simp [spinMatOfPMZ_def]
@[simp] theorem spinMatOfPMZ_spin (S : Fin 3 → ℂ) :
    spinMatOfPMZ (spinPlus S) (spinMinus S) (spinZ S) = spinMat S := by simp [spinMatOfPMZ_def]

/-- **Casimir identity** (Eq. (2.4)): $S_z^2 + S_+ S_- = S_x^2 + S_y^2 + S_z^2$. -/
theorem spin_casimir_eq (S : Fin 3 → ℂ) :
    spinZ S ^ 2 + spinPlus S * spinMinus S = dotProduct S S := by
  simp only [spinZ_def, spinPlus_def, spinMinus_def, vec3_dotProduct]
  linear_combination -S 1 ^ 2 * Complex.I_sq

/-- **Tangent Casimir identity** (Eq. (3.4), Eq. (3.6)):
$2 S_z \Sigma_z + S_+ \Sigma_- + S_- \Sigma_+ = 2 (\vec{S} \cdot \vec{\Sigma})$. -/
theorem spin_tangentCasimir_eq (S sig : Fin 3 → ℂ) :
    2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig =
      2 * dotProduct S sig := by
  simp only [spinZ_def, spinPlus_def, spinMinus_def, vec3_dotProduct]
  linear_combination -2 * S 1 * sig 1 * Complex.I_sq

/-- Matrix commutator $[A, B] = A B - B A$. -/
def matComm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A
theorem matComm_def {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    matComm A B = A * B - B * A := rfl

section MatCommAPI
variable {n : Type*} [Fintype n]

@[simp, grind =] theorem matComm_self (A : Matrix n n ℂ) : matComm A A = 0 := by
  simp [matComm_def]
theorem matComm_antisymm (A B : Matrix n n ℂ) : matComm A B = -matComm B A := by
  simp [matComm_def, neg_sub]
@[simp, grind =] theorem matComm_zero_left (B : Matrix n n ℂ) : matComm 0 B = 0 := by
  simp [matComm_def]
@[simp, grind =] theorem matComm_zero_right (A : Matrix n n ℂ) : matComm A 0 = 0 := by
  simp [matComm_def]
@[simp, grind =] theorem matComm_one_left [DecidableEq n] (B : Matrix n n ℂ) :
    matComm 1 B = 0 := by simp [matComm_def]
@[simp, grind =] theorem matComm_one_right [DecidableEq n] (A : Matrix n n ℂ) :
    matComm A 1 = 0 := by simp [matComm_def]
theorem matComm_add_left (A₁ A₂ B : Matrix n n ℂ) :
    matComm (A₁ + A₂) B = matComm A₁ B + matComm A₂ B := by
  simp only [matComm_def, add_mul, mul_add]; abel
theorem matComm_add_right (A B₁ B₂ : Matrix n n ℂ) :
    matComm A (B₁ + B₂) = matComm A B₁ + matComm A B₂ := by
  simp only [matComm_def, add_mul, mul_add]; abel
theorem matComm_sub_left (A₁ A₂ B : Matrix n n ℂ) :
    matComm (A₁ - A₂) B = matComm A₁ B - matComm A₂ B := by
  simp only [matComm_def, sub_mul, mul_sub]; abel
theorem matComm_sub_right (A B₁ B₂ : Matrix n n ℂ) :
    matComm A (B₁ - B₂) = matComm A B₁ - matComm A B₂ := by
  simp only [matComm_def, sub_mul, mul_sub]; abel
theorem matComm_neg_left (A B : Matrix n n ℂ) : matComm (-A) B = -matComm A B := by
  simp only [matComm_def, neg_mul, mul_neg]; abel
theorem matComm_neg_right (A B : Matrix n n ℂ) : matComm A (-B) = -matComm A B := by
  simp only [matComm_def, neg_mul, mul_neg]; abel
theorem matComm_smul_left (c : ℂ) (A B : Matrix n n ℂ) :
    matComm (c • A) B = c • matComm A B := by
  simp only [matComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem matComm_smul_right (c : ℂ) (A B : Matrix n n ℂ) :
    matComm A (c • B) = c • matComm A B := by
  simp only [matComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem matComm_leibniz (A B C : Matrix n n ℂ) :
    matComm A (B * C) = matComm A B * C + B * matComm A C := by
  simp only [matComm_def, sub_mul, mul_sub, Matrix.mul_assoc]; abel
theorem matComm_jacobi (A B C : Matrix n n ℂ) :
    matComm A (matComm B C) + matComm B (matComm C A) + matComm C (matComm A B) = 0 := by
  simp only [matComm_def, mul_sub, sub_mul, Matrix.mul_assoc]; abel
theorem trace_matComm (A B : Matrix n n ℂ) : (matComm A B).trace = 0 := by
  rw [matComm_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end MatCommAPI

@[simp] theorem trace_spinMat (S : Fin 3 → ℂ) : (spinMat S).trace = 0 := by
  simp [Matrix.trace_fin_two]

@[simp] theorem det_spinMat (S : Fin 3 → ℂ) : (spinMat S).det = -dotProduct S S := by
  rw [Matrix.det_fin_two, spinMat_00, spinMat_11, spinMat_01, spinMat_10, ← spin_casimir_eq]; ring

/-- **Pauli-type product identity**: $S(u) S(v) = (u \cdot v) I_2 + \mathrm{i}\, S(u \times v)$. -/
theorem spinMat_mul_spinMat (u v : Fin 3 → ℂ) :
    spinMat u * spinMat v = (dotProduct u v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.I • spinMat (crossProduct u v) := by
  apply fin2_mat_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, spinMat_00, spinMat_01, spinMat_10,
      spinMat_11, spinPlus_def, spinMinus_def, spinZ_def, vec3_dotProduct, cross_apply,
      cons_val_zero, cons_val_one, cons_val_two] <;>
    · apply Complex.ext <;> simp <;> ring

/-- $S^2 = (\vec{S} \cdot \vec{S}) I_2$. -/
theorem spinMat_sq (S : Fin 3 → ℂ) :
    spinMat S * spinMat S = (dotProduct S S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [spinMat_mul_spinMat]

/-- On the Casimir sphere $\vec{S} \cdot \vec{S} = c^2$, $S^2 = c^2 I_2$. -/
theorem spinMat_sq_of_casimir {S : Fin 3 → ℂ} {c : ℂ} (hS : dotProduct S S = c ^ 2) :
    spinMat S * spinMat S = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [spinMat_sq, hS]

/-- Anticommutator of spin matrices: $S(u) S(v) + S(v) S(u) = 2 (u \cdot v) I_2$. -/
theorem spinMat_anticomm (u v : Fin 3 → ℂ) :
    spinMat u * spinMat v + spinMat v * spinMat u =
      (2 * dotProduct u v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [spinMat_mul_spinMat u v, spinMat_mul_spinMat v u, ← cross_anticomm, spinMat_neg,
    dotProduct_comm v u, smul_neg, two_mul, add_smul]
  abel

/-- Orthogonal spin vectors yield anticommuting spin matrices. -/
theorem spinMat_anticomm_zero {u v : Fin 3 → ℂ} (h : dotProduct u v = 0) :
    spinMat u * spinMat v + spinMat v * spinMat u = 0 := by
  rw [spinMat_anticomm, h, mul_zero, zero_smul]

/-- Commutator of spin matrices: $S(u) S(v) - S(v) S(u) = 2\mathrm{i}\, S(u \times v)$. -/
theorem spinMat_comm (u v : Fin 3 → ℂ) :
    spinMat u * spinMat v - spinMat v * spinMat u =
      (2 * Complex.I) • spinMat (crossProduct u v) := by
  rw [spinMat_mul_spinMat u v, spinMat_mul_spinMat v u, ← cross_anticomm, spinMat_neg,
    dotProduct_comm v u]
  simp only [smul_neg, ← neg_smul]; module

/-- Matrix commutator version of `spinMat_comm`. -/
theorem matComm_spinMat (u v : Fin 3 → ℂ) :
    matComm (spinMat u) (spinMat v) = (2 * Complex.I) • spinMat (crossProduct u v) :=
  spinMat_comm u v

/-- For orthogonal vectors $u \cdot v = 0$, $S(u) S(v) = \mathrm{i}\, S(u \times v)$. -/
theorem spinMat_mul_spinMat_of_orth {u v : Fin 3 → ℂ} (h : dotProduct u v = 0) :
    spinMat u * spinMat v = Complex.I • spinMat (crossProduct u v) := by
  rw [spinMat_mul_spinMat, h, zero_smul, zero_add]

end SpinCoordinates

/-! ### 2. Lax Pair $(U, V)$ and Auxiliary Linear Problem Compatibility -/

section LaxAndCompatibility

/-- Spatial Lax matrix $U(\lambda) = \frac{1}{2\lambda} S$ (Eq. (1.5)). -/
def laxU (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 / (2 * lam)) • spinMat S
theorem laxU_def (S : Fin 3 → ℂ) (lam : ℂ) : laxU S lam = (1 / (2 * lam)) • spinMat S := rfl
@[simp, grind =] theorem laxU_apply (S : Fin 3 → ℂ) (lam : ℂ) (i j : Fin 2) :
    laxU S lam i j = (1 / (2 * lam)) * spinMat S i j := rfl
@[simp] theorem trace_laxU (S : Fin 3 → ℂ) (lam : ℂ) : (laxU S lam).trace = 0 := by
  simp [laxU_def]

/-- Temporal Lax matrix $V(\lambda) = \frac{1}{2\lambda^2} S - \frac{1}{2c^2 \lambda} \Sigma S$
(Eq. (1.5), Eq. (3.1)). -/
def laxV (c : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (2 * lam ^ 2)) • spinMat S - (1 / (2 * c ^ 2 * lam)) • (spinMat sig * spinMat S)
theorem laxV_def (c : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) :
    laxV c S sig lam =
      (1 / (2 * lam ^ 2)) • spinMat S - (1 / (2 * c ^ 2 * lam)) • (spinMat sig * spinMat S) := rfl
@[simp, grind =] theorem laxV_apply (c : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) (i j : Fin 2) :
    laxV c S sig lam i j = (1 / (2 * lam ^ 2)) * spinMat S i j -
      (1 / (2 * c ^ 2 * lam)) * (spinMat sig * spinMat S) i j := rfl

theorem trace_laxV (c : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) :
    (laxV c S sig lam).trace = -(1 / (c ^ 2 * lam)) * dotProduct S sig := by
  rw [laxV_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_spinMat, smul_zero,
    zero_sub, spinMat_mul_spinMat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_spinMat, smul_zero, add_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    smul_eq_mul, smul_eq_mul, dotProduct_comm]
  ring

theorem laxV_of_orth {c : ℂ} {S sig : Fin 3 → ℂ} (h : dotProduct S sig = 0) (lam : ℂ) :
    laxV c S sig lam = (1 / (2 * lam ^ 2)) • spinMat S -
      (Complex.I / (2 * c ^ 2 * lam)) • spinMat (crossProduct sig S) := by
  rw [laxV_def, spinMat_mul_spinMat_of_orth (dotProduct_comm S sig ▸ h), smul_smul]; ring_nf

/-- Entrywise characterization of `HasDerivAt` for curves into complex matrices. -/
theorem hasDerivAt_matrix_iff_entrywise {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℂ}
    {A' : Matrix (Fin m) (Fin n) ℂ} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

/-- Product rule for differentiating the product of two curves of complex square matrices. -/
theorem hasDerivAt_matrix_mul {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' B' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA hB ⊢
  intro i j; simp only [Matrix.mul_apply]
  exact (HasDerivAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)).congr_deriv
    (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

private lemma hasDerivAt_matrix_const_smul {n : ℕ} (c : ℂ) {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ c • A s) (c • A') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA ⊢; exact fun i j ↦ (hA i j).const_mul c

private lemma hasDerivAt_matrix_sub {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' B' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA hB ⊢; exact fun i j ↦ (hA i j).sub (hB i j)

private lemma matrix_deriv_of_hasDerivAt {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℂ} {A' : Matrix (Fin m) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) : deriv A t = A' := by
  simpa [deriv] using
    congrArg (fun L : ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℂ ↦ L 1) hA.hasFDerivAt.fderiv

/-- Product rule for differentiating the dot product of two curves in $\mathbb{C}^3$. -/
theorem hasDerivAt_dotProduct {u v : ℝ → Fin 3 → ℂ} {u' v' : Fin 3 → ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s))
      (dotProduct u' (v t) + dotProduct (u t) v') t := by
  rw [hasDerivAt_pi] at hu hv
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hu i).fun_mul (hv i)

/-- Derivative of $s \mapsto \mathrm{spinMat}(S(s))$. -/
theorem hasDerivAt_spinMat {S : ℝ → Fin 3 → ℂ} {S' : Fin 3 → ℂ} {t : ℝ}
    (hS : HasDerivAt S S' t) : HasDerivAt (fun s ↦ spinMat (S s)) (spinMat S') t := by
  rw [hasDerivAt_pi] at hS; rw [hasDerivAt_matrix_iff_entrywise]
  intro i j; fin_cases i <;> fin_cases j
  · exact hS 2
  · exact (hS 0).sub ((hS 1).const_mul Complex.I)
  · exact (hS 0).add ((hS 1).const_mul Complex.I)
  · exact (hS 2).neg

/-- Derivative of the spatial Lax matrix $s \mapsto U(S(s), \lambda)$. -/
theorem hasDerivAt_laxU {S : ℝ → Fin 3 → ℂ} {S' : Fin 3 → ℂ} {t : ℝ}
    (hS : HasDerivAt S S' t) (lam : ℂ) :
    HasDerivAt (fun s ↦ laxU (S s) lam) (laxU S' lam) t :=
  hasDerivAt_matrix_const_smul (1 / (2 * lam)) (hasDerivAt_spinMat hS)

/-- Derivative of the temporal Lax matrix $s \mapsto V(c, S(s), \Sigma(s), \lambda)$. -/
theorem hasDerivAt_laxV (c lam : ℂ) {S sig : ℝ → Fin 3 → ℂ} {S' sig' : Fin 3 → ℂ} {t : ℝ}
    (hS : HasDerivAt S S' t) (hsig : HasDerivAt sig sig' t) :
    HasDerivAt (fun s ↦ laxV c (S s) (sig s) lam)
      ((1 / (2 * lam ^ 2)) • spinMat S' - (1 / (2 * c ^ 2 * lam)) •
        (spinMat sig' * spinMat (S t) + spinMat (sig t) * spinMat S')) t :=
  hasDerivAt_matrix_sub
    (hasDerivAt_matrix_const_smul (1 / (2 * lam ^ 2)) (hasDerivAt_spinMat hS))
    (hasDerivAt_matrix_const_smul (1 / (2 * c ^ 2 * lam))
      (hasDerivAt_matrix_mul (hasDerivAt_spinMat hsig) (hasDerivAt_spinMat hS)))

/-- **Auxiliary linear problem compatibility** (Eq. (1.4) $\implies$ Eq. (1.6)):
if $\partial_x \Psi = U \Psi$, $\partial_t \Psi = V \Psi$, and the mixed partials of $\Psi$ commute
at $(x, t)$, then $(\partial_t U - \partial_x V + [U, V]) \Psi = 0$ at $(x, t)$. -/
theorem zeroCurvature_mul_eq_zero_of_alp
    (Ψ U V : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ)
    (hΨx : ∀ y s, deriv (fun u ↦ Ψ u s) y = U y s * Ψ y s)
    (hΨt : ∀ y s, deriv (fun τ ↦ Ψ y τ) s = V y s * Ψ y s)
    (hU : DifferentiableAt ℝ (fun s ↦ U x s) t) (hV : DifferentiableAt ℝ (fun y ↦ V y t) x)
    (hΨ_dx : DifferentiableAt ℝ (fun y ↦ Ψ y t) x)
    (hΨ_dt : DifferentiableAt ℝ (fun s ↦ Ψ x s) t)
    (hmixed : deriv (fun s ↦ deriv (fun u ↦ Ψ u s) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ Ψ y τ) t) x) :
    (deriv (fun s ↦ U x s) t - deriv (fun y ↦ V y t) x +
      matComm (U x t) (V x t)) * Ψ x t = 0 := by
  have htx : HasDerivAt (fun s ↦ deriv (fun u ↦ Ψ u s) x)
      (deriv (fun s ↦ U x s) t * Ψ x t + U x t * (V x t * Ψ x t)) t := by
    rw [show (fun s ↦ deriv (fun u ↦ Ψ u s) x) = fun s ↦ U x s * Ψ x s from
        funext fun s ↦ hΨx x s, ← hΨt x t]
    exact hasDerivAt_matrix_mul hU.hasFDerivAt.hasDerivAt hΨ_dt.hasFDerivAt.hasDerivAt
  have hxt : HasDerivAt (fun y ↦ deriv (fun τ ↦ Ψ y τ) t)
      (deriv (fun y ↦ V y t) x * Ψ x t + V x t * (U x t * Ψ x t)) x := by
    rw [show (fun y ↦ deriv (fun τ ↦ Ψ y τ) t) = fun y ↦ V y t * Ψ y t from
        funext fun y ↦ hΨt y t, ← hΨx x t]
    exact hasDerivAt_matrix_mul hV.hasFDerivAt.hasDerivAt hΨ_dx.hasFDerivAt.hasDerivAt
  have heq : deriv (fun s ↦ U x s) t * Ψ x t + U x t * (V x t * Ψ x t) =
      deriv (fun y ↦ V y t) x * Ψ x t + V x t * (U x t * Ψ x t) := by
    rw [← matrix_deriv_of_hasDerivAt htx, ← matrix_deriv_of_hasDerivAt hxt, hmixed]
  rw [matComm_def, add_mul, sub_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    sub_add_sub_comm, heq, sub_self]

/-- **Zero-curvature condition from invertible wave matrix** (Eq. (1.4) $\implies$
Eq. (1.6)): when $\Psi(x, t)$ is invertible, $\partial_t U - \partial_x V + [U, V] = 0$. -/
theorem zeroCurvature_eq_zero_of_alp_isUnit
    (Ψ U V : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ)
    (hΨx : ∀ y s, deriv (fun u ↦ Ψ u s) y = U y s * Ψ y s)
    (hΨt : ∀ y s, deriv (fun τ ↦ Ψ y τ) s = V y s * Ψ y s)
    (hU : DifferentiableAt ℝ (fun s ↦ U x s) t) (hV : DifferentiableAt ℝ (fun y ↦ V y t) x)
    (hΨ_dx : DifferentiableAt ℝ (fun y ↦ Ψ y t) x)
    (hΨ_dt : DifferentiableAt ℝ (fun s ↦ Ψ x s) t)
    (hmixed : deriv (fun s ↦ deriv (fun u ↦ Ψ u s) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ Ψ y τ) t) x)
    (hΨ_unit : IsUnit (Ψ x t)) :
    deriv (fun s ↦ U x s) t - deriv (fun y ↦ V y t) x + matComm (U x t) (V x t) = 0 := by
  have hmul := zeroCurvature_mul_eq_zero_of_alp Ψ U V x t hΨx hΨt hU hV hΨ_dx hΨ_dt hmixed
  have hright := congrArg (· * (↑(hΨ_unit.unit⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)) hmul
  simpa only [Matrix.mul_assoc, hΨ_unit.mul_val_inv, Matrix.mul_one, Matrix.zero_mul] using hright

end LaxAndCompatibility

/-! ### 3. Landau--Lifshitz Equations of Motion, Zero Curvature, and Duality -/

section EquationsOfMotion

private lemma complex_i_cross_components (S A v : Fin 3 → ℂ) :
    v = Complex.I • crossProduct S A ↔
      spinPlus v = spinPlus S * spinZ A - spinPlus A * spinZ S ∧
      spinMinus v = -(spinMinus S * spinZ A - spinMinus A * spinZ S) ∧
      spinZ v = (1 / 2 : ℂ) * (spinPlus A * spinMinus S - spinPlus S * spinMinus A) := by
  constructor
  · rintro rfl
    simp only [spinPlus_def, spinMinus_def, spinZ_def, Pi.smul_apply, smul_eq_mul, cross_apply]
    refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp <;> ring
  · rintro ⟨hp, hm, hz⟩
    apply spin_ext
    · rw [hp]; apply Complex.ext <;> simp [spinPlus_def, spinZ_def, cross_apply] <;> ring
    · rw [hm]; apply Complex.ext <;> simp [spinMinus_def, spinZ_def, cross_apply] <;> ring
    · rw [hz]; apply Complex.ext <;>
        simp [spinPlus_def, spinMinus_def, spinZ_def, cross_apply] <;> ring

/-- **Vector and component EoM equivalence** (Eq. (1.1) $\leftrightarrow$
Eq. (1.3)). -/
theorem eom_vec_iff_eom_components {c : ℂ} (hc : c ≠ 0) (S S_t S_xx : Fin 3 → ℂ) :
    S_t = (Complex.I / c ^ 2) • crossProduct S S_xx ↔
      spinPlus S_t = (1 / c ^ 2) * (spinPlus S * spinZ S_xx - spinPlus S_xx * spinZ S) ∧
      spinMinus S_t = -(1 / c ^ 2) * (spinMinus S * spinZ S_xx - spinMinus S_xx * spinZ S) ∧
      spinZ S_t = (1 / (2 * c ^ 2)) *
        (spinPlus S_xx * spinMinus S - spinPlus S * spinMinus S_xx) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hscale : S_t = (Complex.I / c ^ 2) • crossProduct S S_xx ↔
      c ^ 2 • S_t = Complex.I • crossProduct S S_xx := by
    rw [show (Complex.I / c ^ 2) • crossProduct S S_xx =
      (1 / c ^ 2) • (Complex.I • crossProduct S S_xx) by rw [smul_smul]; ring_nf]
    exact ⟨fun h ↦ by rw [h, smul_smul, mul_one_div_cancel hc2, one_smul],
      fun h ↦ by rw [← h, smul_smul, one_div_mul_cancel hc2, one_smul]⟩
  rw [hscale, complex_i_cross_components S S_xx (c ^ 2 • S_t), spinPlus_smul, spinMinus_smul,
    spinZ_smul]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact ⟨fun h ↦ by calc _ = c ^ 2 * _ / c ^ 2 := (mul_div_cancel_left₀ _ hc2).symm
        _ = _ := by rw [h]; ring,
      fun h ↦ by rw [h]; field_simp [hc2]⟩

/-- Explicit algebraic simplification of $\dot{U} - V' + [U, V]$ along the sphere
constraint and its derivatives. -/
theorem laxPair_zeroCurvature_eq {c : ℂ} (hc : c ≠ 0) (lam : ℂ)
    {S S_x S_xx S_t : Fin 3 → ℂ} (hS : dotProduct S S = c ^ 2) (hSx : dotProduct S S_x = 0)
    (hSxx : dotProduct S S_xx + dotProduct S_x S_x = 0) :
    laxU S_t lam - ((1 / (2 * lam ^ 2)) • spinMat S_x -
        (1 / (2 * c ^ 2 * lam)) • (spinMat S_xx * spinMat S + spinMat S_x * spinMat S_x)) +
        matComm (laxU S lam) (laxV c S S_x lam) =
      (1 / (2 * lam)) • spinMat (S_t - (Complex.I / c ^ 2) • crossProduct S S_xx) := by
  have hSsq := spinMat_sq_of_casimir hS
  have hanti : spinMat S * spinMat S_x = -(spinMat S_x * spinMat S) :=
    eq_neg_of_add_eq_zero_left (spinMat_anticomm_zero hSx)
  have hcomm_part :
      matComm (spinMat S) (spinMat S_x * spinMat S) = (-2 * c ^ 2) • spinMat S_x := by
    rw [matComm_def, ← Matrix.mul_assoc, hanti, Matrix.neg_mul, Matrix.mul_assoc, hSsq,
      Matrix.mul_smul, Matrix.mul_one, ← neg_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1; ring
  have hcommUV :
      matComm (laxU S lam) (laxV c S S_x lam) = (1 / (2 * lam ^ 2)) • spinMat S_x := by
    rw [laxU_def, laxV_def, matComm_smul_left, matComm_sub_right, matComm_smul_right,
      matComm_self, smul_zero, zero_sub, matComm_smul_right, hcomm_part,
      smul_smul, ← neg_smul, smul_smul]
    congr 1; field_simp [hc]
  have hxx_sum :
      spinMat S_xx * spinMat S + spinMat S_x * spinMat S_x =
        (-Complex.I) • spinMat (crossProduct S S_xx) := by
    rw [spinMat_mul_spinMat S_xx S, spinMat_sq S_x, dotProduct_comm S_xx S, add_right_comm,
      ← add_smul, hSxx, zero_smul, zero_add, ← cross_anticomm, spinMat_neg, smul_neg, ← neg_smul]
  rw [hcommUV, hxx_sum, laxU_def, spinMat_sub, spinMat_smul, smul_sub, smul_smul, smul_smul,
    show (1 / (2 * c ^ 2 * lam)) * -Complex.I = -((1 / (2 * lam)) * (Complex.I / c ^ 2)) by ring,
    neg_smul]
  abel

/-- **Pointwise zero-curvature equivalence** (Eq. (1.5), Eq. (1.6) $\leftrightarrow$
Eq. (1.1)). -/
theorem laxPair_zeroCurvature_iff_eom {c lam : ℂ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {S S_x S_xx S_t : Fin 3 → ℂ} (hS : dotProduct S S = c ^ 2) (hSx : dotProduct S S_x = 0)
    (hSxx : dotProduct S S_xx + dotProduct S_x S_x = 0) :
    laxU S_t lam - ((1 / (2 * lam ^ 2)) • spinMat S_x -
        (1 / (2 * c ^ 2 * lam)) • (spinMat S_xx * spinMat S + spinMat S_x * spinMat S_x)) +
        matComm (laxU S lam) (laxV c S S_x lam) = 0 ↔
      S_t = (Complex.I / c ^ 2) • crossProduct S S_xx := by
  rw [laxPair_zeroCurvature_eq hc lam hS hSx hSxx]
  have hne : (1 / (2 * lam) : ℂ) ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) hlam)
  rw [smul_eq_zero, or_iff_right hne, ← spinMat_zero, spinMat_inj, sub_eq_zero]

/-- Differentiating $\gamma(y) \cdot \gamma(y) = c^2$ once gives
$\gamma(x) \cdot \gamma'(x) = 0$. -/
theorem dotProduct_deriv_eq_zero_of_const {γ : ℝ → Fin 3 → ℂ} {c : ℂ} {x : ℝ}
    (hconst : ∀ y, dotProduct (γ y) (γ y) = c ^ 2) (hdiff : DifferentiableAt ℝ γ x) :
    dotProduct (γ x) (deriv γ x) = 0 := by
  have hd := hasDerivAt_dotProduct hdiff.hasDerivAt hdiff.hasDerivAt
  rw [show (fun s ↦ dotProduct (γ s) (γ s)) = fun _ ↦ c ^ 2 from funext hconst] at hd
  have hsum : dotProduct (deriv γ x) (γ x) + dotProduct (γ x) (deriv γ x) = 0 :=
    hd.unique (hasDerivAt_const x (c ^ 2))
  rw [dotProduct_comm (deriv γ x) (γ x), ← two_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

/-- Differentiating $\gamma(y) \cdot \gamma(y) = c^2$ twice gives
$\gamma(x) \cdot \gamma''(x) + \gamma'(x) \cdot \gamma'(x) = 0$. -/
theorem dotProduct_secondDeriv_add_sq_eq_zero_of_const {γ : ℝ → Fin 3 → ℂ} {c : ℂ} {x : ℝ}
    (hconst : ∀ y, dotProduct (γ y) (γ y) = c ^ 2)
    (hdiff : Differentiable ℝ γ) (hdiff2 : DifferentiableAt ℝ (deriv γ) x) :
    dotProduct (γ x) (deriv (deriv γ) x) + dotProduct (deriv γ x) (deriv γ x) = 0 := by
  have hd := hasDerivAt_dotProduct (hdiff x).hasDerivAt hdiff2.hasDerivAt
  rw [show (fun y ↦ dotProduct (γ y) (deriv γ y)) = fun _ ↦ (0 : ℂ) from
    funext fun y ↦ dotProduct_deriv_eq_zero_of_const hconst (hdiff y)] at hd
  have hsum : dotProduct (deriv γ x) (deriv γ x) + dotProduct (γ x) (deriv (deriv γ) x) = 0 :=
    hd.unique (hasDerivAt_const x (0 : ℂ))
  rwa [add_comm] at hsum

/-- **PDE zero-curvature theorem** (Eq. (1.5), Eq. (1.6) $\leftrightarrow$
Eq. (1.1)). -/
theorem zeroCurvature_iff_eom_pde (S : ℝ → ℝ → Fin 3 → ℂ) {c lam : ℂ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (x t : ℝ)
    (hSphere : ∀ y, dotProduct (S y t) (S y t) = c ^ 2)
    (hDiffX : Differentiable ℝ (fun y ↦ S y t))
    (hDiffXX : DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ S u t) y) x)
    (hDiffT : DifferentiableAt ℝ (fun s ↦ S x s) t) :
    deriv (fun s ↦ laxU (S x s) lam) t -
        deriv (fun y ↦ laxV c (S y t) (deriv (fun u ↦ S u t) y) lam) x +
        matComm (laxU (S x t) lam) (laxV c (S x t) (deriv (fun u ↦ S u t) x) lam) = 0 ↔
      deriv (fun s ↦ S x s) t =
        (Complex.I / c ^ 2) • crossProduct (S x t)
          (deriv (fun y ↦ deriv (fun u ↦ S u t) y) x) := by
  have hUt : deriv (fun s ↦ laxU (S x s) lam) t = laxU (deriv (fun s ↦ S x s) t) lam :=
    matrix_deriv_of_hasDerivAt (hasDerivAt_laxU hDiffT.hasDerivAt lam)
  have hVx : deriv (fun y ↦ laxV c (S y t) (deriv (fun u ↦ S u t) y) lam) x =
      (1 / (2 * lam ^ 2)) • spinMat (deriv (fun u ↦ S u t) x) -
        (1 / (2 * c ^ 2 * lam)) •
          (spinMat (deriv (fun y ↦ deriv (fun u ↦ S u t) y) x) * spinMat (S x t) +
            spinMat (deriv (fun u ↦ S u t) x) * spinMat (deriv (fun u ↦ S u t) x)) :=
    matrix_deriv_of_hasDerivAt (hasDerivAt_laxV c lam (hDiffX x).hasDerivAt hDiffXX.hasDerivAt)
  rw [hUt, hVx]
  exact laxPair_zeroCurvature_iff_eom hc hlam (hSphere x)
    (dotProduct_deriv_eq_zero_of_const hSphere (hDiffX x))
    (dotProduct_secondDeriv_add_sq_eq_zero_of_const hSphere hDiffX hDiffXX)

/-- **Vector EoM vs dual space-evolution EoM** (Eq. (1.1) $\leftrightarrow$
Eq. (3.18)). -/
theorem eom_vec_iff_dual_eom_vec {c : ℂ} (hc : c ≠ 0) {S S_x S_xx S_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hSxx : dotProduct S S_xx + dotProduct S_x S_x = 0)
    (hSt : dotProduct S S_t = 0) :
    S_t = (Complex.I / c ^ 2) • crossProduct S S_xx ↔
      S_xx = Complex.I • crossProduct S S_t - (1 / c ^ 2) • (dotProduct S_x S_x • S) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro ht
    have htriple : Complex.I • crossProduct S S_t =
        (Complex.I ^ 2 / c ^ 2) • ((dotProduct S S_xx) • S - (dotProduct S S) • S_xx) := by
      rw [ht, LinearMap.map_smul, smul_smul, cross_cross_eq_smul_sub_smul']; ring_nf
    have hc_cancel : (-1 / c ^ 2 * c ^ 2 : ℂ) = -1 := by field_simp [hc2]
    have hc_coeff : (-1 / c ^ 2 * dotProduct S_x S_x : ℂ) =
        -(1 / c ^ 2 * dotProduct S_x S_x) := by ring
    rw [htriple, Complex.I_sq, hS, eq_neg_of_add_eq_zero_left hSxx]
    simp only [smul_sub, smul_neg, neg_smul, smul_smul]
    rw [hc_cancel, hc_coeff, neg_smul, neg_smul, one_smul, neg_neg]
    abel
  · intro hxx
    have hcross : crossProduct S S_xx = Complex.I • crossProduct S (crossProduct S S_t) := by
      rw [hxx, map_sub, map_smul, map_smul, LinearMap.map_smul, cross_self, smul_zero,
        smul_zero, sub_zero]
    rw [hcross, smul_smul, cross_cross_eq_smul_sub_smul', hSt, hS, zero_smul, zero_sub,
      smul_neg, smul_smul, ← neg_smul,
      show -((Complex.I / c ^ 2 * Complex.I) * c ^ 2) = (1 : ℂ) by
        rw [div_mul_eq_mul_div, Complex.I_mul_I]; field_simp [hc2],
      one_smul]

/-- **PDE equivalence of original and dual Landau--Lifshitz equations** (Eq. (1.1)
$\leftrightarrow$ Eq. (3.18)). -/
theorem eom_pde_iff_dual_eom_pde (S : ℝ → ℝ → Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℝ)
    (hSphere : ∀ y s, dotProduct (S y s) (S y s) = c ^ 2)
    (hDiffX : Differentiable ℝ (fun y ↦ S y t))
    (hDiffXX : DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ S u t) y) x)
    (hDiffT : DifferentiableAt ℝ (fun s ↦ S x s) t) :
    deriv (fun s ↦ S x s) t =
        (Complex.I / c ^ 2) • crossProduct (S x t)
          (deriv (fun y ↦ deriv (fun u ↦ S u t) y) x) ↔
      deriv (fun y ↦ deriv (fun u ↦ S u t) y) x =
        Complex.I • crossProduct (S x t) (deriv (fun s ↦ S x s) t) -
          (1 / c ^ 2) • (dotProduct (deriv (fun u ↦ S u t) x) (deriv (fun u ↦ S u t) x) •
            S x t) :=
  eom_vec_iff_dual_eom_vec hc (hSphere x t)
    (dotProduct_secondDeriv_add_sq_eq_zero_of_const (fun y ↦ hSphere y t) hDiffX hDiffXX)
    (dotProduct_deriv_eq_zero_of_const (γ := fun s ↦ S x s) (fun s ↦ hSphere x s) hDiffT)

/-- **Dual vector and component EoM equivalence** (Eq. (3.18) $\leftrightarrow$
Eq. (3.17)). -/
theorem dual_eom_vec_iff_dual_eom_components {c : ℂ} (hc : c ≠ 0)
    (S S_t sig sig_x : Fin 3 → ℂ) :
    sig_x = Complex.I • crossProduct S S_t - (1 / c ^ 2) • (dotProduct sig sig • S) ↔
      spinPlus sig_x = (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) -
        (1 / c ^ 2) * spinPlus S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) ∧
      spinMinus sig_x = -(spinMinus S * spinZ S_t - spinMinus S_t * spinZ S) -
        (1 / c ^ 2) * spinMinus S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) ∧
      spinZ sig_x = (1 / 2) * (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t) -
        (1 / c ^ 2) * spinZ S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcas : spinPlus sig * spinMinus sig + spinZ sig ^ 2 = dotProduct sig sig := by
    rw [add_comm, spin_casimir_eq]
  rw [hcas, eq_sub_iff_add_eq, complex_i_cross_components S S_t
    (sig_x + (1 / c ^ 2) • (dotProduct sig sig • S))]
  simp only [spinPlus_add, spinMinus_add, spinZ_add, spinPlus_smul, spinMinus_smul, spinZ_smul]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact ⟨fun h ↦ by rw [eq_sub_iff_add_eq, add_comm, ← h]; field_simp [hc2]; ring,
      fun h ↦ by rw [h]; field_simp [hc2]; ring⟩

end EquationsOfMotion

/-! ### 4. Concrete Smooth Non-Constant Exact Solution (Non-Vacuity Witness) -/

section ExactSolution

/-- Phase $\varphi(x, t) = k x - \mathrm{i} \frac{k^2 \cos \theta}{c} t$ for `spinWaveSol`. -/
def spinWavePhase (c k θ : ℂ) (x t : ℝ) : ℂ :=
  k * (x : ℂ) - Complex.I * (k ^ 2 * Complex.cos θ / c) * (t : ℂ)
theorem spinWavePhase_def (c k θ : ℂ) (x t : ℝ) :
    spinWavePhase c k θ x t =
      k * (x : ℂ) - Complex.I * (k ^ 2 * Complex.cos θ / c) * (t : ℂ) := rfl

/-- Exact conical spin-wave solution on the complex sphere $\vec{S} \cdot \vec{S} = c^2$. -/
def spinWaveSol (c k θ : ℂ) (x t : ℝ) : Fin 3 → ℂ :=
  c • ![Complex.sin θ * Complex.cos (spinWavePhase c k θ x t),
    Complex.sin θ * Complex.sin (spinWavePhase c k θ x t), Complex.cos θ]
theorem spinWaveSol_def (c k θ : ℂ) (x t : ℝ) :
    spinWaveSol c k θ x t =
      c • ![Complex.sin θ * Complex.cos (spinWavePhase c k θ x t),
        Complex.sin θ * Complex.sin (spinWavePhase c k θ x t), Complex.cos θ] := rfl
@[simp, grind =] theorem spinWaveSol_apply_zero (c k θ : ℂ) (x t : ℝ) :
    spinWaveSol c k θ x t 0 = c * (Complex.sin θ * Complex.cos (spinWavePhase c k θ x t)) := rfl
@[simp, grind =] theorem spinWaveSol_apply_one (c k θ : ℂ) (x t : ℝ) :
    spinWaveSol c k θ x t 1 = c * (Complex.sin θ * Complex.sin (spinWavePhase c k θ x t)) := rfl
@[simp, grind =] theorem spinWaveSol_apply_two (c k θ : ℂ) (x t : ℝ) :
    spinWaveSol c k θ x t 2 = c * Complex.cos θ := rfl

/-- `spinWaveSol` lies identically on the sphere $\vec{S} \cdot \vec{S} = c^2$. -/
theorem spinWaveSol_dotProduct (c k θ : ℂ) (x t : ℝ) :
    dotProduct (spinWaveSol c k θ x t) (spinWaveSol c k θ x t) = c ^ 2 := by
  simp only [vec3_dotProduct, spinWaveSol_apply_zero, spinWaveSol_apply_one, spinWaveSol_apply_two]
  have h1 := Complex.sin_sq_add_cos_sq (spinWavePhase c k θ x t)
  have h2 := Complex.sin_sq_add_cos_sq θ
  linear_combination c ^ 2 * Complex.sin θ ^ 2 * h1 + c ^ 2 * h2

private lemma hasDerivAt_spinWavePhase_x (c k θ : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ spinWavePhase c k θ y t) k x := by
  have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa only [spinWavePhase_def, mul_one] using (hof.const_mul k).sub_const _

private lemma hasDerivAt_spinWavePhase_t (c k θ : ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ spinWavePhase c k θ x s)
      (-Complex.I * (k ^ 2 * Complex.cos θ / c)) t := by
  have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa only [spinWavePhase_def, mul_one, neg_mul] using
    (hof.const_mul (Complex.I * (k ^ 2 * Complex.cos θ / c))).const_sub (k * (x : ℂ))

private lemma hasDerivAt_trig_comp {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ} (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun u ↦ Complex.cos (φ u)) (-(φ' * Complex.sin (φ s))) s ∧
      HasDerivAt (fun u ↦ Complex.sin (φ u)) (φ' * Complex.cos (φ s)) s :=
  ⟨((Complex.hasDerivAt_cos (φ s)).scomp s hφ).congr_deriv (by simp [smul_eq_mul, mul_neg]),
    ((Complex.hasDerivAt_sin (φ s)).scomp s hφ).congr_deriv (by simp [smul_eq_mul])⟩

private lemma hasDerivAt_spinWaveVec (c θ : ℂ) {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ}
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun u ↦ c • ![Complex.sin θ * Complex.cos (φ u),
        Complex.sin θ * Complex.sin (φ u), Complex.cos θ])
      (c • ![-(φ' * Complex.sin θ * Complex.sin (φ s)),
        φ' * Complex.sin θ * Complex.cos (φ s), 0]) s := by
  rw [hasDerivAt_pi]
  obtain ⟨hcos, hsin⟩ := hasDerivAt_trig_comp hφ
  intro i; fin_cases i <;> dsimp
  · exact ((hcos.const_mul (Complex.sin θ)).const_mul c).congr_deriv (by ring)
  · exact ((hsin.const_mul (Complex.sin θ)).const_mul c).congr_deriv (by ring)
  · simpa only [mul_zero] using hasDerivAt_const s (c * Complex.cos θ)

/-- First spatial derivative of `spinWaveSol`. -/
theorem hasDerivAt_spinWaveSol_x (c k θ : ℂ) (x t : ℝ) :
    HasDerivAt (fun y ↦ spinWaveSol c k θ y t)
      (c • ![-(k * Complex.sin θ * Complex.sin (spinWavePhase c k θ x t)),
        k * Complex.sin θ * Complex.cos (spinWavePhase c k θ x t), 0]) x :=
  hasDerivAt_spinWaveVec c θ (hasDerivAt_spinWavePhase_x c k θ x t)

/-- Second spatial derivative of `spinWaveSol`. -/
theorem hasDerivAt_spinWaveSol_xx (c k θ : ℂ) (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun u ↦ spinWaveSol c k θ u t) y)
      (c • ![-(k ^ 2 * Complex.sin θ * Complex.cos (spinWavePhase c k θ x t)),
        -(k ^ 2 * Complex.sin θ * Complex.sin (spinWavePhase c k θ x t)), 0]) x := by
  have hdx : (fun y ↦ deriv (fun u ↦ spinWaveSol c k θ u t) y) =
      fun y ↦ c • ![-(k * Complex.sin θ * Complex.sin (spinWavePhase c k θ y t)),
        k * Complex.sin θ * Complex.cos (spinWavePhase c k θ y t), 0] :=
    funext fun y ↦ (hasDerivAt_spinWaveSol_x c k θ y t).deriv
  rw [hdx, hasDerivAt_pi]
  obtain ⟨hcos, hsin⟩ := hasDerivAt_trig_comp (hasDerivAt_spinWavePhase_x c k θ x t)
  intro i; fin_cases i <;> dsimp
  · exact (((hsin.const_mul (k * Complex.sin θ)).neg).const_mul c).congr_deriv (by ring)
  · exact ((hcos.const_mul (k * Complex.sin θ)).const_mul c).congr_deriv (by ring)
  · simpa only [mul_zero] using hasDerivAt_const x (0 : ℂ)

/-- Time derivative of `spinWaveSol`. -/
theorem hasDerivAt_spinWaveSol_t (c k θ : ℂ) (x t : ℝ) :
    HasDerivAt (fun s ↦ spinWaveSol c k θ x s)
      (c • ![-((-Complex.I * (k ^ 2 * Complex.cos θ / c)) *
          Complex.sin θ * Complex.sin (spinWavePhase c k θ x t)),
        (-Complex.I * (k ^ 2 * Complex.cos θ / c)) *
          Complex.sin θ * Complex.cos (spinWavePhase c k θ x t), 0]) t :=
  hasDerivAt_spinWaveVec c θ (hasDerivAt_spinWavePhase_t c k θ x t)

/-- `spinWaveSol` is an exact solution of the isotropic Landau--Lifshitz PDE
Eq. (1.1). -/
theorem spinWaveSol_satisfies_eom {c : ℂ} (hc : c ≠ 0) (k θ : ℂ) (x t : ℝ) :
    deriv (fun s ↦ spinWaveSol c k θ x s) t =
      (Complex.I / c ^ 2) • crossProduct (spinWaveSol c k θ x t)
        (deriv (fun y ↦ deriv (fun u ↦ spinWaveSol c k θ u t) y) x) := by
  rw [(hasDerivAt_spinWaveSol_t c k θ x t).deriv, (hasDerivAt_spinWaveSol_xx c k θ x t).deriv]
  ext i
  fin_cases i <;>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, spinWaveSol_apply_zero,
      spinWaveSol_apply_one, spinWaveSol_apply_two] <;>
    dsimp <;>
    · field_simp [hc]; ring

/-- `spinWaveSol` satisfies the zero-curvature condition Eq. (1.6) for every
$\lambda \ne 0$. -/
theorem spinWaveSol_satisfies_zeroCurvature {c lam : ℂ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    (k θ : ℂ) (x t : ℝ) :
    deriv (fun s ↦ laxU (spinWaveSol c k θ x s) lam) t -
        deriv (fun y ↦ laxV c (spinWaveSol c k θ y t)
          (deriv (fun u ↦ spinWaveSol c k θ u t) y) lam) x +
        matComm (laxU (spinWaveSol c k θ x t) lam)
          (laxV c (spinWaveSol c k θ x t) (deriv (fun u ↦ spinWaveSol c k θ u t) x) lam) = 0 :=
  (zeroCurvature_iff_eom_pde (spinWaveSol c k θ) hc hlam x t
    (fun y ↦ spinWaveSol_dotProduct c k θ y t)
    (fun y ↦ (hasDerivAt_spinWaveSol_x c k θ y t).differentiableAt)
    (hasDerivAt_spinWaveSol_xx c k θ x t).differentiableAt
    (hasDerivAt_spinWaveSol_t c k θ x t).differentiableAt).mpr
    (spinWaveSol_satisfies_eom hc k θ x t)

/-- `spinWaveSol` satisfies the dual space-evolution Eq. (3.18). -/
theorem spinWaveSol_satisfies_dual_eom {c : ℂ} (hc : c ≠ 0) (k θ : ℂ) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun u ↦ spinWaveSol c k θ u t) y) x =
      Complex.I • crossProduct (spinWaveSol c k θ x t)
          (deriv (fun s ↦ spinWaveSol c k θ x s) t) -
        (1 / c ^ 2) • (dotProduct (deriv (fun u ↦ spinWaveSol c k θ u t) x)
          (deriv (fun u ↦ spinWaveSol c k θ u t) x) • spinWaveSol c k θ x t) :=
  (eom_pde_iff_dual_eom_pde (spinWaveSol c k θ) hc x t
    (fun y s ↦ spinWaveSol_dotProduct c k θ y s)
    (fun y ↦ (hasDerivAt_spinWaveSol_x c k θ y t).differentiableAt)
    (hasDerivAt_spinWaveSol_xx c k θ x t).differentiableAt
    (hasDerivAt_spinWaveSol_t c k θ x t).differentiableAt).mp
    (spinWaveSol_satisfies_eom hc k θ x t)

private lemma complex_sin_pi_div_three_ne_zero : Complex.sin (Real.pi / 3 : ℝ) ≠ 0 := by
  rw [← Complex.ofReal_sin, Real.sin_pi_div_three]; norm_num

/-- Non-constancy in space for the canonical witness $c = 1, k = 1, \theta = \pi / 3$. -/
theorem spinWaveSol_nonconstant_x :
    spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 0 ≠
      spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) (Real.pi / 2) 0 := by
  intro h
  have h1 := congrArg (fun v : Fin 3 → ℂ ↦ v 1) h
  have h0 : spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 0 1 = 0 := by simp [spinWavePhase_def]
  rw [h0, spinWaveSol_apply_one, spinWavePhase_def] at h1
  simp only [one_mul, Complex.ofReal_zero, mul_zero, sub_zero] at h1
  rw [← Complex.ofReal_sin (Real.pi / 2), Real.sin_pi_div_two, Complex.ofReal_one, mul_one] at h1
  exact complex_sin_pi_div_three_ne_zero h1.symm

/-- Non-constancy in time for the canonical witness $c = 1, k = 1, \theta = \pi / 3$. -/
theorem spinWaveSol_nonconstant_t :
    spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 0 ≠
      spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 2 := by
  intro h
  have h1 := congrArg (fun v : Fin 3 → ℂ ↦ v 1) h
  have h0 : spinWaveSol (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 0 1 = 0 := by simp [spinWavePhase_def]
  have hcos : Complex.cos (Real.pi / 3 : ℝ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
  have hphase2 : spinWavePhase (1 : ℂ) 1 (Real.pi / 3 : ℝ) 0 2 = -Complex.I := by
    simp only [spinWavePhase_def, hcos, Complex.ofReal_zero, mul_zero, zero_sub, one_pow,
      one_mul, div_one, Complex.ofReal_ofNat]
    ring
  have hsinI : Complex.sin (-Complex.I) ≠ 0 := by
    rw [Complex.sin_neg, neg_ne_zero, Complex.sin,
      show Complex.exp (-Complex.I * Complex.I) = ((Real.exp 1 : ℝ) : ℂ) by
        rw [neg_mul, Complex.I_mul_I, neg_neg, ← Complex.ofReal_one, ← Complex.ofReal_exp],
      show Complex.exp (Complex.I * Complex.I) = ((Real.exp (-1) : ℝ) : ℂ) by
        rw [Complex.I_mul_I, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp],
      ← Complex.ofReal_sub]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne')) Complex.I_ne_zero)
      (by norm_num)
  rw [h0, spinWaveSol_apply_one, hphase2, one_mul] at h1
  exact mul_ne_zero complex_sin_pi_div_three_ne_zero hsinI h1.symm

end ExactSolution

end

end Papers.arxiv_1811_08770

end
