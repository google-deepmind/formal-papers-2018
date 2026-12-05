module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Varma, Jelena Kovačević, "Sampling
   Theory for Graph Signals on Product Graphs", arXiv:1809.10049 (v1),
   https://arxiv.org/abs/1809.10049. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_10049.SingleGraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Product-Graph Fourier Transform and Bandlimited Sampling

Formalizes the product-graph constructions, multi-factor Kronecker spectral calculus, multi-index
bandlimited signal sample bounds, and Theorem 2 from Sections II, III-B, and IV-A of Rohan Varma
and Jelena Kovačević, *Sampling Theory for Graph Signals on Product Graphs* (`arXiv:1809.10049v1`).

## Main declarations

- `kroneckerGraphShift`, `cartesianGraphShift`, `strongGraphShift`: two-factor Kronecker,
  Cartesian, and strong product graph shift matrices (`main.tex`, Section II, Figure 1).
- `kroneckerPi`, `kroneckerVecPi`: `J`-fold Kronecker products of matrices and vectors
  (`main.tex`, Section III-B, Eqs. (1)–(6)).
- `kroneckerPi_finTwo`, `kroneckerPi_mul`, `kroneckerPi_one`, `isUnit_kroneckerPi`,
  `kroneckerPi_inv`, `kroneckerPi_diagonal`, `kroneckerPi_eigendecomp`,
  `kroneckerPi_eigenvector_pair`, `rank_kroneckerPi`: algebraic, spectral, and rank properties of
  `J`-fold Kronecker products.
- `IsMultiBandlimited`, `coordProj`, `card_le_prod_card_coordProj`,
  `prod_card_coordProj_le_pow`: multi-index bandlimited signals on product graphs and the sample
  complexity bounds `K ≤ S ≤ K^J` (`main.tex`, Section IV-A).
- `atomSubCols`, `atomSubEigvals`, `productGraphRecovery`, `exists_admissible_atom_sampling`:
  Theorem 2 (Eqs. (13)–(16)), proving rank `∏ j, R_j` of `Ψ * V_S`, invertibility of `W`,
  perfect recovery `Φ *ᵥ (Ψ *ᵥ x) = x`, and sampled product graph shift decomposition
  `A_M = ⨂_j A_M^{(j)}`.

## Source correspondence

- `main.tex` (`arXiv:1809.10049v1`), Sections II, III-B, and IV-A:
  - Section II (Figure 1, `kron.png`, `cartesian.png`): `kroneckerGraphShift`,
    `cartesianGraphShift`, `strongGraphShift`.
  - Section III-B, Eqs. (1)–(6): `kroneckerPi`, `kroneckerVecPi`, `kroneckerPi_eigendecomp`,
    `kroneckerPi_eigenvector_pair`.
  - Section IV-A, Eqs. (10)–(12) (`main.tex:218–238`): `IsMultiBandlimited`, `coordProj`,
    `card_le_prod_card`, `prod_card_coordProj_le_pow`.
  - Theorem 2 (Eqs. (13)–(16), Figure 2, `flow.png`): `productGraphRecovery` and
    `exists_admissible_atom_sampling`.

## Formalization notes

In the proof outline of Theorem 2 (Eq. (15), `main.tex:261`), the authors write `Ψ * V_{(K)}`
where the Kronecker-product factorization `⨂_j Ψ^{(j)} V_{R_j}^{(j)}` of rank `∏_j R_j` is
`Ψ * V_S` over the bounding product frequency set `S = ∏_j R_j` (Eq. (12), `main.tex:233`).
`productGraphRecovery` states and proves the exact rank `∏_j R_j` identity for `Ψ * V_S`. See
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1809_10049

open Matrix
open scoped Kronecker

section TwoFactorProducts

/-- Kronecker product graph shift `A₁ ⊗ₖ A₂` (`main.tex`, Section II, Figure 1(a)). -/
@[expose] def kroneckerGraphShift {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ :=
  A₁ ⊗ₖ A₂

theorem kroneckerGraphShift_def {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    kroneckerGraphShift A₁ A₂ = A₁ ⊗ₖ A₂ :=
  rfl

@[simp]
theorem kroneckerGraphShift_apply {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ)
    (u v : Fin N₁ × Fin N₂) :
    kroneckerGraphShift A₁ A₂ u v = A₁ u.1 v.1 * A₂ u.2 v.2 :=
  rfl

/-- Edge characterization for the Kronecker product (`main.tex`, Figure 1(a)): `(u₁, u₂) ~ (v₁, v₂)`
iff both `u₁ ~ v₁` and `u₂ ~ v₂`. -/
theorem kroneckerGraphShift_ne_zero_iff {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ)
    (u v : Fin N₁ × Fin N₂) :
    kroneckerGraphShift A₁ A₂ u v ≠ 0 ↔ A₁ u.1 v.1 ≠ 0 ∧ A₂ u.2 v.2 ≠ 0 :=
  mul_ne_zero_iff

/-- Cartesian product graph shift `A₁ ⊕ A₂ = A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂`
(`main.tex`, Section II, Figure 1(b)). -/
@[expose] def cartesianGraphShift {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ :=
  A₁ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℝ) + (1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ A₂

theorem cartesianGraphShift_def {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    cartesianGraphShift A₁ A₂ =
      A₁ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℝ) + (1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ A₂ :=
  rfl

@[simp]
theorem cartesianGraphShift_apply {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ)
    (u v : Fin N₁ × Fin N₂) :
    cartesianGraphShift A₁ A₂ u v =
      (if u.2 = v.2 then A₁ u.1 v.1 else 0) + (if u.1 = v.1 then A₂ u.2 v.2 else 0) := by
  simp [cartesianGraphShift, Matrix.one_apply]

/-- Edge characterization for loopless Cartesian products (`main.tex`, Figure 1(b)):
`(u₁, u₂) ~ (v₁, v₂)` iff `(u₁ = v₁ ∧ u₂ ~ v₂)` or `(u₁ ~ v₁ ∧ u₂ = v₂)`. -/
theorem cartesianGraphShift_ne_zero_iff_of_diag_zero {N₁ N₂ : ℕ}
    {A₁ : Matrix (Fin N₁) (Fin N₁) ℝ} {A₂ : Matrix (Fin N₂) (Fin N₂) ℝ}
    (h₁ : ∀ u, A₁ u u = 0) (h₂ : ∀ u, A₂ u u = 0) (u v : Fin N₁ × Fin N₂) :
    cartesianGraphShift A₁ A₂ u v ≠ 0 ↔
      (u.1 = v.1 ∧ A₂ u.2 v.2 ≠ 0) ∨ (A₁ u.1 v.1 ≠ 0 ∧ u.2 = v.2) := by
  simp only [cartesianGraphShift_apply]
  by_cases hu1 : u.1 = v.1 <;> by_cases hu2 : u.2 = v.2
  · simp [hu1, hu2, h₁, h₂]
  · simp [hu1, hu2]
  · simp [hu1, hu2]
  · simp [hu1, hu2]

/-- Strong product graph shift `A₁ ⊠ A₂ = A₁ ⊗ₖ A₂ + cartesianGraphShift A₁ A₂`
(`main.tex`, Section II, line 80). -/
@[expose] def strongGraphShift {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ :=
  A₁ ⊗ₖ A₂ + cartesianGraphShift A₁ A₂

theorem strongGraphShift_def {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ) :
    strongGraphShift A₁ A₂ = A₁ ⊗ₖ A₂ + cartesianGraphShift A₁ A₂ :=
  rfl

@[simp]
theorem strongGraphShift_apply {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (A₂ : Matrix (Fin N₂) (Fin N₂) ℝ)
    (u v : Fin N₁ × Fin N₂) :
    strongGraphShift A₁ A₂ u v =
      A₁ u.1 v.1 * A₂ u.2 v.2 +
        (if u.2 = v.2 then A₁ u.1 v.1 else 0) + (if u.1 = v.1 then A₂ u.2 v.2 else 0) := by
  simp [strongGraphShift_def, cartesianGraphShift_apply, add_assoc]

end TwoFactorProducts

section MultiFactorKronecker

/-- Multi-factor Kronecker product `⨂_{j : Fin J} A j` of rectangular matrices
(`main.tex`, Section III-B, Eq. (1)). -/
@[expose] def kroneckerPi {J : ℕ} {M N : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ) :
    Matrix ((j : Fin J) → Fin (M j)) ((j : Fin J) → Fin (N j)) ℝ :=
  Matrix.of fun i k ↦ ∏ j : Fin J, A j (i j) (k j)

/-- Multi-factor Kronecker product `⨂_{j : Fin J} v j` of vectors (`main.tex`, Eq. (6)). -/
@[expose] def kroneckerVecPi {J : ℕ} {N : Fin J → ℕ}
    (v : (j : Fin J) → Fin (N j) → ℝ) :
    ((j : Fin J) → Fin (N j)) → ℝ :=
  fun i ↦ ∏ j : Fin J, v j (i j)

theorem kroneckerPi_def {J : ℕ} {M N : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ) :
    kroneckerPi A = Matrix.of fun i k ↦ ∏ j : Fin J, A j (i j) (k j) :=
  rfl

@[simp]
theorem kroneckerPi_apply {J : ℕ} {M N : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ)
    (i : (j : Fin J) → Fin (M j)) (k : (j : Fin J) → Fin (N j)) :
    kroneckerPi A i k = ∏ j : Fin J, A j (i j) (k j) :=
  rfl

theorem kroneckerVecPi_def {J : ℕ} {N : Fin J → ℕ}
    (v : (j : Fin J) → Fin (N j) → ℝ) :
    kroneckerVecPi v = fun i ↦ ∏ j : Fin J, v j (i j) :=
  rfl

@[simp]
theorem kroneckerVecPi_apply {J : ℕ} {N : Fin J → ℕ}
    (v : (j : Fin J) → Fin (N j) → ℝ) (i : (j : Fin J) → Fin (N j)) :
    kroneckerVecPi v i = ∏ j : Fin J, v j (i j) :=
  rfl

/-- Bridge from `J = 2` multi-factor Kronecker product `kroneckerPi` to 2-factor `⊗ₖ` via
`finTwoArrowEquiv`. -/
theorem kroneckerPi_finTwo {M N : ℕ} (A : Fin 2 → Matrix (Fin M) (Fin N) ℝ) :
    (kroneckerPi A).submatrix (finTwoArrowEquiv (Fin M)).symm (finTwoArrowEquiv (Fin N)).symm =
      A 0 ⊗ₖ A 1 := by
  ext ⟨i₀, i₁⟩ ⟨k₀, k₁⟩
  simp [kroneckerPi_apply, Fin.prod_univ_two, finTwoArrowEquiv]

/-- Bridge from `J = 2` multi-factor vector Kronecker product `kroneckerVecPi` to coordinatewise
products via `finTwoArrowEquiv`. -/
theorem kroneckerVecPi_finTwo {N : ℕ} (v : Fin 2 → Fin N → ℝ) (i : Fin N × Fin N) :
    kroneckerVecPi v ((finTwoArrowEquiv (Fin N)).symm i) = v 0 i.1 * v 1 i.2 := by
  simp [kroneckerVecPi_apply, Fin.prod_univ_two, finTwoArrowEquiv]

/-- Mixed-product property `(⨂_j A j) * (⨂_j B j) = ⨂_j (A j * B j)` for `J`-fold Kronecker
products (`main.tex`, Section III-B). -/
theorem kroneckerPi_mul {J : ℕ} {M N P : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ)
    (B : (j : Fin J) → Matrix (Fin (N j)) (Fin (P j)) ℝ) :
    kroneckerPi A * kroneckerPi B = kroneckerPi (fun j ↦ A j * B j) := by
  ext i k
  simp only [Matrix.mul_apply, kroneckerPi_apply]
  calc
    ∑ r : (j : Fin J) → Fin (N j),
        (∏ j : Fin J, A j (i j) (r j)) * (∏ j : Fin J, B j (r j) (k j))
      = ∑ r : (j : Fin J) → Fin (N j),
          ∏ j : Fin J, A j (i j) (r j) * B j (r j) (k j) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.prod_mul_distrib.symm
    _ = ∏ j : Fin J, ∑ r : Fin (N j), A j (i j) r * B j r (k j) :=
        (Fintype.prod_sum fun j r ↦ A j (i j) r * B j r (k j)).symm

/-- The `J`-fold Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kroneckerPi_one {J : ℕ} {N : Fin J → ℕ} :
    kroneckerPi (fun j : Fin J ↦ (1 : Matrix (Fin (N j)) (Fin (N j)) ℝ)) = 1 := by
  ext i k
  simp only [kroneckerPi_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : ∃ j : Fin J, i j ≠ k j := by
      by_contra hall; push Not at hall; exact hik (funext hall)
    rcases hne with ⟨j, hj⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun h ↦ absurd h hj))]

/-- If every atom matrix `A j` is invertible, then `kroneckerPi A` is invertible. -/
theorem isUnit_kroneckerPi {J : ℕ} {N : Fin J → ℕ}
    {A : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ} (hA : ∀ j, IsUnit (A j)) :
    IsUnit (kroneckerPi A) := by
  refine ⟨⟨kroneckerPi A, kroneckerPi (fun j ↦ (A j)⁻¹), ?_, ?_⟩, rfl⟩
  · have h1 : (fun j ↦ A j * (A j)⁻¹) = fun j ↦ (1 : Matrix (Fin (N j)) (Fin (N j)) ℝ) :=
      funext fun j ↦ Matrix.mul_nonsing_inv (A j) ((Matrix.isUnit_iff_isUnit_det (A j)).mp (hA j))
    rw [kroneckerPi_mul, h1, kroneckerPi_one]
  · have h1 : (fun j ↦ (A j)⁻¹ * A j) = fun j ↦ (1 : Matrix (Fin (N j)) (Fin (N j)) ℝ) :=
      funext fun j ↦ Matrix.nonsing_inv_mul (A j) ((Matrix.isUnit_iff_isUnit_det (A j)).mp (hA j))
    rw [kroneckerPi_mul, h1, kroneckerPi_one]

/-- Inverse of a `J`-fold Kronecker product (`main.tex`, Eq. (5)):
`(⨂_j A j)⁻¹ = ⨂_j (A j)⁻¹`. -/
theorem kroneckerPi_inv {J : ℕ} {N : Fin J → ℕ}
    {A : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ} (hA : ∀ j, IsUnit (A j)) :
    (kroneckerPi A)⁻¹ = kroneckerPi (fun j ↦ (A j)⁻¹) := by
  have hKdet : IsUnit (kroneckerPi A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kroneckerPi hA)
  have h1 : (fun j ↦ A j * (A j)⁻¹) = fun j ↦ (1 : Matrix (Fin (N j)) (Fin (N j)) ℝ) :=
    funext fun j ↦ Matrix.mul_nonsing_inv (A j) ((Matrix.isUnit_iff_isUnit_det (A j)).mp (hA j))
  have hmul : kroneckerPi A * kroneckerPi (fun j ↦ (A j)⁻¹) = 1 := by
    rw [kroneckerPi_mul, h1, kroneckerPi_one]
  calc
    (kroneckerPi A)⁻¹ = (kroneckerPi A)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = ((kroneckerPi A)⁻¹ * kroneckerPi A) * kroneckerPi (fun j ↦ (A j)⁻¹) := by
        rw [← hmul, Matrix.mul_assoc]
    _ = kroneckerPi (fun j ↦ (A j)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hKdet, Matrix.one_mul]

/-- `J`-fold Kronecker product of diagonal matrices (`main.tex`, Eq. (4)). -/
theorem kroneckerPi_diagonal {J : ℕ} {N : Fin J → ℕ} (d : (j : Fin J) → Fin (N j) → ℝ) :
    kroneckerPi (fun j ↦ Matrix.diagonal (d j)) =
      Matrix.diagonal (fun k : (j : Fin J) → Fin (N j) ↦ ∏ j : Fin J, d j (k j)) := by
  ext i k
  simp only [kroneckerPi_apply, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : ∃ j : Fin J, i j ≠ k j := by
      by_contra hall; push Not at hall; exact hik (funext hall)
    rcases hne with ⟨j, hj⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun h ↦ absurd h hj))]

/-- Product-graph spectral decomposition (`main.tex`, Eqs. (1)–(5)): if each atom graph shift
has eigendecomposition `A j = V j * diagonal (lam j) * (V j)⁻¹`, then
`⨂_j A j = (⨂_j V j) * diagonal (fun k ↦ ∏_j lam j (k j)) * (⨂_j V j)⁻¹` with
`(⨂_j V j)⁻¹ = ⨂_j (V j)⁻¹`. -/
theorem kroneckerPi_eigendecomp {J : ℕ} {N : Fin J → ℕ}
    {A V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {lam : (j : Fin J) → Fin (N j) → ℝ}
    (hspec : ∀ j, IsEigendecomposition (A j) (V j) (lam j)) :
    let V_prod := kroneckerPi V
    let lam_prod : ((j : Fin J) → Fin (N j)) → ℝ := fun k ↦ ∏ j : Fin J, lam j (k j)
    IsUnit V_prod ∧ V_prod⁻¹ = kroneckerPi (fun j ↦ (V j)⁻¹) ∧
      kroneckerPi A = V_prod * Matrix.diagonal lam_prod * V_prod⁻¹ := by
  dsimp only
  have hV : ∀ j, IsUnit (V j) := fun j ↦ (hspec j).1
  have hA : A = fun j ↦ V j * Matrix.diagonal (lam j) * (V j)⁻¹ := funext fun j ↦ (hspec j).2
  refine ⟨isUnit_kroneckerPi hV, kroneckerPi_inv hV, ?_⟩
  rw [hA, ← kroneckerPi_mul, ← kroneckerPi_mul, kroneckerPi_diagonal, kroneckerPi_inv hV]

/-- Action of a `J`-fold Kronecker product matrix on a `J`-fold Kronecker product vector:
`(⨂_j A j) *ᵥ (⨂_j v j) = ⨂_j (A j *ᵥ v j)`. -/
theorem kroneckerPi_mulVec_kroneckerVecPi {J : ℕ} {M N : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ)
    (v : (j : Fin J) → Fin (N j) → ℝ) :
    kroneckerPi A *ᵥ kroneckerVecPi v = kroneckerVecPi (fun j ↦ A j *ᵥ v j) := by
  ext i
  simp only [mulVec, dotProduct, kroneckerPi_apply, kroneckerVecPi_apply]
  calc
    ∑ k : (j : Fin J) → Fin (N j),
        (∏ j : Fin J, A j (i j) (k j)) * (∏ j : Fin J, v j (k j))
      = ∑ k : (j : Fin J) → Fin (N j),
          ∏ j : Fin J, A j (i j) (k j) * v j (k j) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.prod_mul_distrib.symm
    _ = ∏ j : Fin J, ∑ k : Fin (N j), A j (i j) k * v j k :=
        (Fintype.prod_sum fun j k ↦ A j (i j) k * v j k).symm

/-- Tensor eigenvector-eigenvalue pairs (`main.tex`, Eq. (6)): if `v j` is an eigenvector of `A j`
with eigenvalue `lam j` for each `j`, then `⨂_j v j` is an eigenvector of `⨂_j A j` with
eigenvalue `∏_j lam j`. -/
theorem kroneckerPi_eigenvector_pair {J : ℕ} {N : Fin J → ℕ}
    {A : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {v : (j : Fin J) → Fin (N j) → ℝ} {lam : Fin J → ℝ}
    (hv : ∀ j, A j *ᵥ v j = lam j • v j) :
    kroneckerPi A *ᵥ kroneckerVecPi v = (∏ j : Fin J, lam j) • kroneckerVecPi v := by
  rw [kroneckerPi_mulVec_kroneckerVecPi]
  ext i
  simp only [kroneckerVecPi_apply, hv, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Each column of `kroneckerPi V` is the multi-factor vector Kronecker product of the
corresponding atom columns (`main.tex`, Eq. (6)). -/
theorem kroneckerPi_col {J : ℕ} {M N : Fin J → ℕ}
    (V : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ)
    (k : (j : Fin J) → Fin (N j)) :
    (kroneckerPi V).col k = kroneckerVecPi (fun j ↦ (V j).col (k j)) :=
  rfl

private def piFinSuccEquiv {J : ℕ} (α : Fin (J + 1) → Type*) :
    ((j : Fin (J + 1)) → α j) ≃ α 0 × ((j : Fin J) → α j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    ext <;> simp

private theorem kroneckerPi_succ_submatrix {J : ℕ} {M N : Fin (J + 1) → ℕ}
    (A : (j : Fin (J + 1)) → Matrix (Fin (M j)) (Fin (N j)) ℝ) :
    (kroneckerPi A).submatrix
        (piFinSuccEquiv (fun j ↦ Fin (M j))).symm
        (piFinSuccEquiv (fun j ↦ Fin (N j))).symm =
      A 0 ⊗ₖ kroneckerPi (fun j : Fin J ↦ A j.succ) := by
  ext ⟨i₀, i'⟩ ⟨k₀, k'⟩
  simp [kroneckerPi_apply, Fin.prod_univ_succ, piFinSuccEquiv]

private lemma mul_transpose_row_eq_mulVec {r m n : Type*} [Fintype n]
    (M : Matrix r n ℝ) (A : Matrix m n ℝ) (i : r) : (M * Aᵀ) i = A *ᵥ M i := by
  ext k
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

private lemma mul_col_eq_mulVec {p q r : Type*} [Fintype q]
    (B : Matrix p q ℝ) (M : Matrix q r ℝ) (j : r) :
    (fun i ↦ (B * M) i j) = B *ᵥ fun l ↦ M l j := by
  ext i
  simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma mulVec_kronecker_injective_real {m n p q : Type*} [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {B : Matrix p q ℝ}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (A ⊗ₖ B).mulVec := by
  intro w₁ w₂ hw
  let X₁ : Matrix q n ℝ := Matrix.of fun l k ↦ w₁ (k, l)
  let X₂ : Matrix q n ℝ := Matrix.of fun l k ↦ w₂ (k, l)
  have hw₁ : X₁.vec = w₁ := rfl
  have hw₂ : X₂.vec = w₂ := rfl
  rw [← hw₁, ← hw₂, kronecker_mulVec_vec, kronecker_mulVec_vec, vec_inj] at hw
  have hBX : B * X₁ = B * X₂ := Matrix.ext fun i j ↦
    congr_fun (hA (by rw [← mul_transpose_row_eq_mulVec, ← mul_transpose_row_eq_mulVec, hw])) j
  have hX : X₁ = X₂ := Matrix.ext fun l j ↦ by
    have hcol : (fun k ↦ X₁ k j) = fun k ↦ X₂ k j :=
      hB (by rw [← mul_col_eq_mulVec, ← mul_col_eq_mulVec, hBX])
    exact congr_fun hcol l
  exact hw₁.symm.trans ((congr_arg vec hX).trans hw₂)

private lemma mulVec_kronecker_surjective_real {m n p q : Type*} [Fintype n] [Fintype q]
    {A : Matrix m n ℝ} {B : Matrix p q ℝ}
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec) :
    Function.Surjective (A ⊗ₖ B).mulVec := by
  intro z
  let Y : Matrix p m ℝ := Matrix.of fun b a ↦ z (a, b)
  choose u hu using fun j : m ↦ hB (fun i ↦ Y i j)
  let U : Matrix q m ℝ := Matrix.of fun l j ↦ u j l
  have hBU : B * U = Y :=
    Matrix.ext fun i j ↦ congr_fun ((mul_col_eq_mulVec B U j).trans (hu j)) i
  choose x hx using fun l : q ↦ hA (U l)
  let X : Matrix q n ℝ := Matrix.of fun l k ↦ x l k
  have hXA : X * Aᵀ = U :=
    Matrix.ext fun l j ↦ congr_fun ((mul_transpose_row_eq_mulVec X A l).trans (hx l)) j
  exact ⟨X.vec, by rw [kronecker_mulVec_vec, Matrix.mul_assoc, hXA, hBU]; rfl⟩

private lemma exists_rank_factorization_real {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    ∃ (L : Matrix m (Fin A.rank) ℝ) (R : Matrix (Fin A.rank) n ℝ),
      A = L * R ∧ Function.Injective L.mulVec ∧ Function.Surjective R.mulVec := by
  classical
  have hfin : Module.Finite ℝ (LinearMap.range A.mulVecLin) := Module.Finite.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℝ (LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.range A.mulVecLin) rfl
  let L : Matrix m (Fin A.rank) ℝ := Matrix.of fun i k ↦ (b k : m → ℝ) i
  have hcol_mem : ∀ j : n, A.col j ∈ LinearMap.range A.mulVecLin := fun j ↦
    ⟨Pi.single j 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩
  let R : Matrix (Fin A.rank) n ℝ := Matrix.of fun k j ↦ b.repr ⟨A.col j, hcol_mem j⟩ k
  have hL_apply : ∀ c : Fin A.rank → ℝ, L *ᵥ c = (b.equivFun.symm c : m → ℝ) := by
    intro c
    ext i
    simp [L, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hL_inj : Function.Injective L.mulVec := by
    intro c₁ c₂ h
    exact b.equivFun.symm.injective (Subtype.ext (by simpa [hL_apply] using h))
  have hLR : A = L * R := by
    ext i j
    have hvec := congr_fun (hL_apply (b.repr ⟨A.col j, hcol_mem j⟩)) i
    have hsymm : b.equivFun.symm (b.repr ⟨A.col j, hcol_mem j⟩) = ⟨A.col j, hcol_mem j⟩ :=
      b.equivFun.symm_apply_apply ⟨A.col j, hcol_mem j⟩
    rw [hsymm] at hvec
    simpa [Matrix.mul_apply, mulVec, dotProduct, R] using hvec.symm
  have hR_surj : Function.Surjective R.mulVec := by
    intro c
    obtain ⟨x, hx⟩ := (b.equivFun.symm c).2
    refine ⟨x, hL_inj ?_⟩
    rw [mulVec_mulVec, ← hLR, hL_apply]
    exact hx
  exact ⟨L, R, hLR, hL_inj, hR_surj⟩

private theorem rank_kronecker_real {m n p q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨LA, RA, hA, hLA_inj, hRA_surj⟩ := exists_rank_factorization_real A
  obtain ⟨LB, RB, hB, hLB_inj, hRB_surj⟩ := exists_rank_factorization_real B
  have hL_inj : Function.Injective (LA ⊗ₖ LB).mulVecLin :=
    mulVec_kronecker_injective_real hLA_inj hLB_inj
  have hR_surj : LinearMap.range (RA ⊗ₖ RB).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (mulVec_kronecker_surjective_real hRA_surj hRB_surj)
  have hAB : A ⊗ₖ B = (LA ⊗ₖ LB) * (RA ⊗ₖ RB) := by rw [← Matrix.mul_kronecker_mul, ← hA, ← hB]
  rw [hAB, Matrix.rank, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hR_surj,
    ← (LinearEquiv.ofInjective (LA ⊗ₖ LB).mulVecLin hL_inj).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Rank multiplicativity for `J`-fold Kronecker products:
`rank(⨂_j A j) = ∏_j rank(A j)`. -/
theorem rank_kroneckerPi {J : ℕ} {M N : Fin J → ℕ}
    (A : (j : Fin J) → Matrix (Fin (M j)) (Fin (N j)) ℝ) :
    (kroneckerPi A).rank = ∏ j : Fin J, (A j).rank := by
  induction J with
  | zero =>
    have hMN : M = N := Subsingleton.elim M N
    subst hMN
    have h1 : kroneckerPi A = 1 := by
      ext i k
      have hik : i = k := Subsingleton.elim i k
      subst hik
      simp [kroneckerPi_apply]
    rw [h1, Matrix.rank_one, Fintype.card_unique, Finset.univ_eq_empty, Finset.prod_empty]
  | succ J ih =>
    rw [← Matrix.rank_submatrix (kroneckerPi A)
        (piFinSuccEquiv (fun j ↦ Fin (M j))).symm
        (piFinSuccEquiv (fun j ↦ Fin (N j))).symm,
      kroneckerPi_succ_submatrix, rank_kronecker_real, ih, Fin.prod_univ_succ]

end MultiFactorKronecker

section MultiBandlimitedAndSampleBounds

variable {J : ℕ} {N : Fin J → ℕ}

/-- Multi-index bandlimited signal on a product graph (`main.tex`, Section IV-A, lines 231–237):
`x` is `I`-bandlimited with respect to `V = (V j)_j` when its product-graph Fourier transform
`(kroneckerPi V)⁻¹ *ᵥ x` vanishes at every multi-index `k ∉ I`. -/
@[expose] noncomputable def IsMultiBandlimited
    (V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ)
    (I : Finset ((j : Fin J) → Fin (N j)))
    (x : ((j : Fin J) → Fin (N j)) → ℝ) : Prop :=
  ∀ k : (j : Fin J) → Fin (N j), k ∉ I → ((kroneckerPi V)⁻¹ *ᵥ x) k = 0

theorem isMultiBandlimited_iff (V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ)
    (I : Finset ((j : Fin J) → Fin (N j))) (x : ((j : Fin J) → Fin (N j)) → ℝ) :
    IsMultiBandlimited V I x ↔ ∀ k, k ∉ I → ((kroneckerPi V)⁻¹ *ᵥ x) k = 0 :=
  Iff.rfl

theorem isMultiBandlimited_zero (V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ)
    (I : Finset ((j : Fin J) → Fin (N j))) : IsMultiBandlimited V I 0 := by
  intro k _; simp

theorem IsMultiBandlimited.add {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {I : Finset ((j : Fin J) → Fin (N j))} {x y : ((j : Fin J) → Fin (N j)) → ℝ}
    (hx : IsMultiBandlimited V I x) (hy : IsMultiBandlimited V I y) :
    IsMultiBandlimited V I (x + y) := by
  intro k hk; simp [mulVec_add, hx k hk, hy k hk]

theorem IsMultiBandlimited.smul {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {I : Finset ((j : Fin J) → Fin (N j))} (c : ℝ) {x : ((j : Fin J) → Fin (N j)) → ℝ}
    (hx : IsMultiBandlimited V I x) : IsMultiBandlimited V I (c • x) := by
  intro k hk; simp [mulVec_smul, hx k hk]

theorem IsMultiBandlimited.mono {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {I₁ I₂ : Finset ((j : Fin J) → Fin (N j))} (hI : I₁ ⊆ I₂)
    {x : ((j : Fin J) → Fin (N j)) → ℝ} (hx : IsMultiBandlimited V I₁ x) :
    IsMultiBandlimited V I₂ x := by
  intro k hk; exact hx k fun hk₁ ↦ hk (hI hk₁)

/-- Coordinate projection `R_j` of a multi-index frequency support `I` onto the `j`-th graph atom
(`main.tex`, Section IV-A, lines 233–236). -/
@[expose] def coordProj (I : Finset ((j : Fin J) → Fin (N j))) (j : Fin J) :
    Finset (Fin (N j)) :=
  I.image (fun i ↦ i j)

theorem mem_coordProj_of_mem {I : Finset ((j : Fin J) → Fin (N j))}
    {i : (j : Fin J) → Fin (N j)} (hi : i ∈ I) (j : Fin J) : i j ∈ coordProj I j :=
  Finset.mem_image_of_mem (fun f : (j : Fin J) → Fin (N j) ↦ f j) hi

/-- Any multi-index frequency set `I` is contained in the Cartesian box `Fintype.piFinset R`
whenever `R j` contains all `j`-th coordinates of elements of `I` (`main.tex`, Eq. (12)). -/
theorem subset_piFinset_of_forall_mem {I : Finset ((j : Fin J) → Fin (N j))}
    {R : (j : Fin J) → Finset (Fin (N j))} (hR : ∀ i ∈ I, ∀ j : Fin J, i j ∈ R j) :
    I ⊆ Fintype.piFinset R :=
  fun i hi ↦ Fintype.mem_piFinset.mpr (hR i hi)

theorem subset_piFinset_coordProj (I : Finset ((j : Fin J) → Fin (N j))) :
    I ⊆ Fintype.piFinset (coordProj I) :=
  subset_piFinset_of_forall_mem fun _ hi j ↦ mem_coordProj_of_mem hi j

/-- Every `I`-bandlimited signal is also bandlimited on the bounding product box
`Fintype.piFinset R` (`main.tex`, line 237). -/
theorem IsMultiBandlimited.piFinset {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ}
    {I : Finset ((j : Fin J) → Fin (N j))} {R : (j : Fin J) → Finset (Fin (N j))}
    (hR : ∀ i ∈ I, ∀ j : Fin J, i j ∈ R j) {x : ((j : Fin J) → Fin (N j)) → ℝ}
    (hx : IsMultiBandlimited V I x) : IsMultiBandlimited V (Fintype.piFinset R) x :=
  hx.mono (subset_piFinset_of_forall_mem hR)

/-- Lower sample-complexity bound `K ≤ S` (`main.tex`, line 236): for any coordinate cover `R` of
`I`, `I.card ≤ ∏ j, (R j).card`. -/
theorem card_le_prod_card {I : Finset ((j : Fin J) → Fin (N j))}
    {R : (j : Fin J) → Finset (Fin (N j))} (hR : ∀ i ∈ I, ∀ j : Fin J, i j ∈ R j) :
    I.card ≤ ∏ j : Fin J, (R j).card :=
  (Finset.card_le_card (subset_piFinset_of_forall_mem hR)).trans_eq (Fintype.card_piFinset R)

/-- Lower sample-complexity bound `K ≤ S` for the minimal coordinate projection `coordProj I`. -/
theorem card_le_prod_card_coordProj (I : Finset ((j : Fin J) → Fin (N j))) :
    I.card ≤ ∏ j : Fin J, (coordProj I j).card :=
  card_le_prod_card fun _ hi j ↦ mem_coordProj_of_mem hi j

/-- Upper sample-complexity bound `S ≤ K^J` (`main.tex`, line 236): for the minimal coordinate
projection `R_j = coordProj I j`, `∏ j, (R_j).card ≤ I.card ^ J`. -/
theorem prod_card_coordProj_le_pow (I : Finset ((j : Fin J) → Fin (N j))) :
    (∏ j : Fin J, (coordProj I j).card) ≤ I.card ^ J := by
  calc
    (∏ j : Fin J, (coordProj I j).card) ≤ ∏ _j : Fin J, I.card :=
      Finset.prod_le_prod fun j _ ↦ Finset.card_image_le
    _ = I.card ^ J := by rw [Finset.prod_const, Finset.card_fin]

end MultiBandlimitedAndSampleBounds

section Theorem2ProductSampling

/-- Column submatrix `V_{R}` of an atom eigenvector matrix `V` indexed by the elements of `R` in
their canonical `Fin R.card` order (`main.tex`, Eq. (12)). -/
@[expose] noncomputable def atomSubCols {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ)
    (R : Finset (Fin N)) : Matrix (Fin N) (Fin R.card) ℝ :=
  V.submatrix id (fun k : Fin R.card ↦ (R.equivFin.symm k).1)

/-- Eigenvalue restriction `Λ_{R}` of `lam : Fin N → ℝ` onto the canonical `Fin R.card` ordering
of `R`. -/
@[expose] noncomputable def atomSubEigvals {N : ℕ} (lam : Fin N → ℝ)
    (R : Finset (Fin N)) : Fin R.card → ℝ :=
  fun k ↦ lam (R.equivFin.symm k).1

@[simp]
theorem atomSubCols_apply {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (R : Finset (Fin N))
    (i : Fin N) (k : Fin R.card) :
    atomSubCols V R i k = V i (R.equivFin.symm k).1 :=
  rfl

@[simp]
theorem atomSubEigvals_apply {N : ℕ} (lam : Fin N → ℝ) (R : Finset (Fin N)) (k : Fin R.card) :
    atomSubEigvals lam R k = lam (R.equivFin.symm k).1 :=
  rfl

private theorem eq_kroneckerPi_subCols_mulVec {J : ℕ} {N : Fin J → ℕ}
    {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ} (hV : ∀ j, IsUnit (V j))
    {I : Finset ((j : Fin J) → Fin (N j))}
    {R : (j : Fin J) → Finset (Fin (N j))}
    (hR : ∀ i ∈ I, ∀ j : Fin J, i j ∈ R j)
    {x : ((j : Fin J) → Fin (N j)) → ℝ}
    (hx : IsMultiBandlimited V I x) :
    let V_S := kroneckerPi (fun j ↦ atomSubCols (V j) (R j))
    let c : ((j : Fin J) → Fin (R j).card) → ℝ :=
      fun k ↦ ((kroneckerPi V)⁻¹ *ᵥ x) (fun j ↦ ((R j).equivFin.symm (k j)).1)
    x = V_S *ᵥ c := by
  dsimp only
  have hVprod : IsUnit (kroneckerPi V) := isUnit_kroneckerPi hV
  have hVdet : IsUnit (kroneckerPi V).det := (Matrix.isUnit_iff_isUnit_det _).mp hVprod
  let embedR : ((j : Fin J) → Fin (R j).card) → ((j : Fin J) → Fin (N j)) :=
    fun k j ↦ ((R j).equivFin.symm (k j)).1
  have hinj : Function.Injective embedR := by
    intro k₁ k₂ h
    funext j
    have hval : ((R j).equivFin.symm (k₁ j)).1 = ((R j).equivFin.symm (k₂ j)).1 := congrFun h j
    exact (R j).equivFin.symm.injective (Subtype.ext hval)
  ext i
  have hrec : x i = (kroneckerPi V *ᵥ ((kroneckerPi V)⁻¹ *ᵥ x)) i := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, one_mulVec]
  rw [hrec]
  simp only [mulVec, dotProduct, kroneckerPi_apply, atomSubCols_apply]
  symm
  calc
    ∑ k : (j : Fin J) → Fin (R j).card,
        (∏ j : Fin J, V j (i j) (embedR k j)) * ((kroneckerPi V)⁻¹ *ᵥ x) (embedR k)
      = ∑ l ∈ Finset.univ.image embedR,
          (∏ j : Fin J, V j (i j) (l j)) * ((kroneckerPi V)⁻¹ *ᵥ x) l := by
        rw [Finset.sum_image hinj.injOn]
    _ = ∑ l : (j : Fin J) → Fin (N j),
          (∏ j : Fin J, V j (i j) (l j)) * ((kroneckerPi V)⁻¹ *ᵥ x) l := by
        refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
        have hlI : l ∉ I := by
          intro hlmem
          refine hl (Finset.mem_image.mpr ⟨fun j ↦ (R j).equivFin ⟨l j, hR l hlmem j⟩,
            Finset.mem_univ _, ?_⟩)
          funext j
          simp [embedR]
        simp [hx l hlI]

private theorem isUnit_of_rank_eq_fin_card {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    (h : B.rank = K) : IsUnit B := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  dsimp only [Set.finrank]
  rw [← Matrix.rank_eq_finrank_span_cols, h, Fintype.card_fin]

/-- **Theorem 2 (`main.tex:239–270`, Eqs. (13)–(16))**:
Given invertible atom eigenvector matrices `V j` with eigenvalues `lam j`, frequency subsets `R j`,
and atom sampling operators `Ψ j` satisfying `rank(Ψ j * V_{R_j}) = (R j).card`:
1. `Ψ * V_S` has rank `∏ j, (R j).card`.
2. Both `Ψ * V_S` and `W = ⨂_j (Ψ j * V_{R_j})⁻¹` are invertible with `W⁻¹ = Ψ * V_S`.
3. For every `I`-bandlimited signal `x` whose frequency support `I` projects into `R`, the
   Kronecker-composed operators `Ψ = ⨂_j Ψ j` and `Φ = ⨂_j Φ j` achieve exact recovery
   `Φ *ᵥ (Ψ *ᵥ x) = x`.
4. The sampled product graph shift decomposes as the Kronecker product of the sampled atom graph
   shifts: `W⁻¹ * diagonal lam_S * W = ⨂_j A_M^{(j)}`. -/
theorem productGraphRecovery {J : ℕ} {N : Fin J → ℕ}
    {V : (j : Fin J) → Matrix (Fin (N j)) (Fin (N j)) ℝ} (hV : ∀ j, IsUnit (V j))
    (lam : (j : Fin J) → Fin (N j) → ℝ)
    (R : (j : Fin J) → Finset (Fin (N j)))
    (Ψ : (j : Fin J) → Matrix (Fin (R j).card) (Fin (N j)) ℝ)
    (hrank : ∀ j, (Ψ j * atomSubCols (V j) (R j)).rank = (R j).card) :
    let V_R := fun j ↦ atomSubCols (V j) (R j)
    let lam_R := fun j ↦ atomSubEigvals (lam j) (R j)
    let W_atom := fun j ↦ (Ψ j * V_R j)⁻¹
    let Φ_atom := fun j ↦ V_R j * W_atom j
    let AM_atom := fun j ↦ (W_atom j)⁻¹ * Matrix.diagonal (lam_R j) * W_atom j
    let Ψ_prod := kroneckerPi Ψ
    let Φ_prod := kroneckerPi Φ_atom
    let W_prod := kroneckerPi W_atom
    let V_S := kroneckerPi V_R
    let lam_S : ((j : Fin J) → Fin (R j).card) → ℝ := fun k ↦ ∏ j : Fin J, lam_R j (k j)
    (Ψ_prod * V_S).rank = ∏ j : Fin J, (R j).card ∧
      IsUnit (Ψ_prod * V_S) ∧ IsUnit W_prod ∧ W_prod⁻¹ = Ψ_prod * V_S ∧
      (∀ (I : Finset ((j : Fin J) → Fin (N j))),
        (∀ i ∈ I, ∀ j : Fin J, i j ∈ R j) →
        ∀ x : ((j : Fin J) → Fin (N j)) → ℝ, IsMultiBandlimited V I x →
          Φ_prod *ᵥ (Ψ_prod *ᵥ x) = x) ∧
      W_prod⁻¹ * Matrix.diagonal lam_S * W_prod = kroneckerPi AM_atom := by
  dsimp only
  set V_R := fun j ↦ atomSubCols (V j) (R j)
  set lam_R := fun j ↦ atomSubEigvals (lam j) (R j)
  set B_atom := fun j ↦ Ψ j * V_R j
  set W_atom := fun j ↦ (B_atom j)⁻¹
  set Φ_atom := fun j ↦ V_R j * W_atom j
  set AM_atom := fun j ↦ (W_atom j)⁻¹ * Matrix.diagonal (lam_R j) * W_atom j
  set Ψ_prod := kroneckerPi Ψ
  set Φ_prod := kroneckerPi Φ_atom
  set W_prod := kroneckerPi W_atom
  set V_S := kroneckerPi V_R
  set lam_S : ((j : Fin J) → Fin (R j).card) → ℝ := fun k ↦ ∏ j : Fin J, lam_R j (k j)
  have hB : ∀ j, IsUnit (B_atom j) := fun j ↦ isUnit_of_rank_eq_fin_card (B_atom j) (hrank j)
  have hBdet : ∀ j, IsUnit (B_atom j).det := fun j ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hB j)
  have hW : ∀ j, IsUnit (W_atom j) := fun j ↦ (Matrix.isUnit_nonsing_inv_iff).mpr (hB j)
  have hWinv_atom : ∀ j, (W_atom j)⁻¹ = B_atom j :=
    fun j ↦ Matrix.nonsing_inv_nonsing_inv (B_atom j) (hBdet j)
  have hΨV : Ψ_prod * V_S = kroneckerPi B_atom := kroneckerPi_mul Ψ V_R
  have hrank_prod : (Ψ_prod * V_S).rank = ∏ j : Fin J, (R j).card := by
    rw [hΨV, rank_kroneckerPi]
    exact Finset.prod_congr rfl fun j _ ↦ hrank j
  have hΨV_unit : IsUnit (Ψ_prod * V_S) := by
    rw [hΨV]
    exact isUnit_kroneckerPi hB
  have hW_unit : IsUnit W_prod := isUnit_kroneckerPi hW
  have hWdet : IsUnit W_prod.det := (Matrix.isUnit_iff_isUnit_det W_prod).mp hW_unit
  have hWinv : W_prod⁻¹ = Ψ_prod * V_S := by
    rw [kroneckerPi_inv hW, hΨV]
    exact congrArg kroneckerPi (funext hWinv_atom)
  have hΦ : Φ_prod = V_S * W_prod := (kroneckerPi_mul V_R W_atom).symm
  refine ⟨hrank_prod, hΨV_unit, hW_unit, hWinv, ?_, ?_⟩
  · intro I hIR x hx
    have hx_eq := eq_kroneckerPi_subCols_mulVec hV hIR hx
    dsimp only at hx_eq
    set c : ((j : Fin J) → Fin (R j).card) → ℝ :=
      fun k ↦ ((kroneckerPi V)⁻¹ *ᵥ x) (fun j ↦ ((R j).equivFin.symm (k j)).1)
    calc
      Φ_prod *ᵥ (Ψ_prod *ᵥ x)
        = (V_S * W_prod) *ᵥ (Ψ_prod *ᵥ (V_S *ᵥ c)) := by rw [hΦ, ← hx_eq]
      _ = V_S *ᵥ ((W_prod * (Ψ_prod * V_S)) *ᵥ c) := by
          rw [mulVec_mulVec, mulVec_mulVec]
          simp only [Matrix.mul_assoc]
          rw [← mulVec_mulVec]
      _ = V_S *ᵥ ((W_prod * W_prod⁻¹) *ᵥ c) := by rw [← hWinv]
      _ = V_S *ᵥ c := by rw [Matrix.mul_nonsing_inv W_prod hWdet, one_mulVec]
      _ = x := hx_eq.symm
  · calc
      W_prod⁻¹ * Matrix.diagonal lam_S * W_prod
        = kroneckerPi (fun j ↦ (W_atom j)⁻¹) *
            kroneckerPi (fun j ↦ Matrix.diagonal (lam_R j)) *
            kroneckerPi W_atom := by
          rw [kroneckerPi_inv hW, kroneckerPi_diagonal]
      _ = kroneckerPi (fun j ↦ (W_atom j)⁻¹ * Matrix.diagonal (lam_R j)) *
            kroneckerPi W_atom := by rw [kroneckerPi_mul]
      _ = kroneckerPi AM_atom := by rw [kroneckerPi_mul]

/-- Existence of an admissible row-selection sampling matrix `Ψ = samplingMatrix M` for any
frequency subset `R` on a graph atom with invertible eigenvector matrix `V`
(`main.tex`, Section IV-A, line 243). -/
theorem exists_admissible_atom_sampling {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    (R : Finset (Fin N)) :
    ∃ M : Fin R.card → Fin N,
      Function.Injective M ∧ (samplingMatrix M * atomSubCols V R).rank = R.card := by
  have hcol_inj : Function.Injective (fun k : Fin R.card ↦ (R.equivFin.symm k).1) :=
    fun _ _ h ↦ R.equivFin.symm.injective (Subtype.ext h)
  have hcol_li : LinearIndependent ℝ (fun k : Fin R.card ↦ (atomSubCols V R).col k) :=
    ((Matrix.linearIndependent_col_iff_isUnit).mpr hV).comp _ hcol_inj
  have hrank_cols : (atomSubCols V R).rank = R.card := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol_li, Fintype.card_fin]
  have hrank_rows :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (atomSubCols V R).row)) = R.card := by
    have htr : (atomSubCols V R)ᵀ.rank = R.card := by rw [Matrix.rank_transpose, hrank_cols]
    rw [Matrix.rank_eq_finrank_span_cols] at htr
    exact htr
  have hspan_top : Submodule.span ℝ (Set.range (atomSubCols V R).row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hrank_rows)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (atomSubCols V R).row)
  have : Finite s := ((Set.finite_range _).subset hs_sub).to_subtype
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = R.card := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin R.card → ℝ))) = R.card := by
      rw [hs_span, hspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
    rw [finrank_span_set_eq_card (R := ℝ) hs_li] at hfin
    simpa using hfin
  let e : Fin R.card ≃ s := Fintype.equivOfCardEq (by simp [hcard])
  choose idx hidx using fun a : s ↦ hs_sub a.2
  refine ⟨fun k ↦ idx (e k), ?_, ?_⟩
  · intro k₁ k₂ h
    have hrow : (atomSubCols V R).row (idx (e k₁)) = (atomSubCols V R).row (idx (e k₂)) :=
      congrArg _ h
    rw [hidx (e k₁), hidx (e k₂)] at hrow
    exact e.injective (Subtype.ext hrow)
  · have hrows_eq : (fun k : Fin R.card ↦
        (samplingMatrix (fun i ↦ idx (e i)) * atomSubCols V R).row k) =
        (fun a : s ↦ (a : Fin R.card → ℝ)) ∘ e := by
      ext k j
      simp only [Matrix.row, Function.comp_apply, samplingMatrix_mul_apply]
      exact congrFun (hidx (e k)) j
    have hM_li : LinearIndependent ℝ
        (fun k : Fin R.card ↦ (samplingMatrix (fun i ↦ idx (e i)) * atomSubCols V R).row k) := by
      rw [hrows_eq]
      exact hs_li.comp e e.injective
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun k : Fin R.card ↦ (samplingMatrix (fun i ↦ idx (e i)) * atomSubCols V R).row k))) = _
    rw [finrank_span_eq_card hM_li, Fintype.card_fin]

end Theorem2ProductSampling

end Papers.arxiv_1809_10049
