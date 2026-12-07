module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Multilinear.PiezoelectricTensor.SphereMax
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# SPD Conditioning, Index-Block Restriction, and Additive-Schwarz Lemma

Symmetric positive definite (SPD) conditioning identities, index-block restriction and
prolongation operators, principal block submatrices, the index-block Additive-Schwarz
preconditioner, covering criteria for positive definiteness and nonsingularity, singleton
(Jacobi) and global-block specializations, and the variational Additive-Schwarz lemma from
Section 3.1 of Jomo et al., *Robust and parallel scalable iterative solutions for large-scale
finite cell analyses* (`arXiv:1809.00828v2`).

## Main declarations

- **SPD conditioning**: `isGreatest_rayleigh_unitDotSphere`, `isLeast_rayleigh_unitDotSphere`,
  `l2CondNumber_eq_spectralCond`, `spdCondNumber_eq_chain`.
- **Matrix & sum helpers**: `sum_univ_eq_single`, `dotProduct_mulVec_left`,
  `dotProduct_mulVec_right`, `dotProduct_transpose_mulVec_mulVec`.
- **Index-block preconditioner**: `blockRestrict`, `blockSubmatrix`, `blockSchwarzPrecond`,
  `posDef_blockSchwarzPrecond_iff`, `isUnit_blockSchwarzPrecond_iff`,
  `blockSchwarzPrecond_singleton`, `blockSchwarzPrecond_univ`,
  `blockSchwarzPrecond_univ_mul_self`.
- **Additive-Schwarz lemma**: `exists_blockDecomp_of_cov`, `exists_ne_blockDecomp_of_mem_inter`,
  `optimalBlockDecomp`, `sum_optimalBlockDecomp`, `energy_optimalBlockDecomp`,
  `additiveSchwarzLemma_pythagorean`, `additiveSchwarzLemma_isLeast`,
  `additiveSchwarzLemma_eq_sInf`, `existsUnique_blockDecomp_minimizer`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.1 (lines 19–64: `spdCondNumber_eq_chain`, `blockRestrict`,
  `blockSubmatrix`, `blockSchwarzPrecond`, `posDef_blockSchwarzPrecond_iff`,
  `isUnit_blockSchwarzPrecond_iff`, `blockSchwarzPrecond_singleton`, `blockSchwarzPrecond_univ`,
  `exists_blockDecomp_of_cov`, `exists_ne_blockDecomp_of_mem_inter`,
  `additiveSchwarzLemma_isLeast`, `additiveSchwarzLemma_eq_sInf`,
  `existsUnique_blockDecomp_minimizer`).
-/

public section

namespace Papers.arxiv_1809_00828

open scoped Matrix MatrixOrder

/-! ### 1. SPD Condition Number Identity and Unit-Sphere Rayleigh Extrema -/
section SPDConditionNumber
section RayleighExtrema
variable {I : Type*} [Fintype I] [Nonempty I] {A : Matrix I I ℝ}
/-- Maximum attainment of `v ↦ v ⬝ᵥ (A *ᵥ v)` on `PaperLib.Matrix.unitDotSphere I` at `λ_max(A)`. -/
theorem isGreatest_rayleigh_unitDotSphere (hA : A.PosDef) :
    IsGreatest ((fun v : I → ℝ ↦ dotProduct v (A *ᵥ v)) '' PaperLib.Matrix.unitDotSphere I)
      hA.isHermitian.isSymm.maxEigenvalue :=
  PaperLib.Matrix.IsSymm.isGreatest_image_dotProduct_mulVec_unitDotSphere hA.isHermitian.isSymm
/-- Minimum attainment of `u ↦ u ⬝ᵥ (A *ᵥ u)` on `PaperLib.Matrix.unitDotSphere I` at `λ_min(A)`. -/
theorem isLeast_rayleigh_unitDotSphere (hA : A.PosDef) :
    IsLeast ((fun u : I → ℝ ↦ dotProduct u (A *ᵥ u)) '' PaperLib.Matrix.unitDotSphere I)
      hA.isHermitian.isSymm.minEigenvalue :=
  PaperLib.Matrix.IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere hA.isHermitian.isSymm
end RayleighExtrema

section CondNumberChain
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
/-- Equality `A.l2CondNumber = hA.spectralCond` for real SPD `A` on `[Nonempty I]`. -/
theorem l2CondNumber_eq_spectralCond (hA : A.PosDef) : A.l2CondNumber = hA.spectralCond := by
  open scoped Matrix.Norms.L2Operator in
  have hnormA : ‖A‖ = hA.isHermitian.isSymm.maxEigenvalue :=
    hA.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  have hnormAinv : ‖A⁻¹‖ = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ :=
    hA.inv.posSemidef.maxEigenvalue_eq_l2_opNorm.symm.trans hA.maxEigenvalue_inv
  rw [A.l2CondNumber_def, hA.spectralCond_def, hnormA, hnormAinv, div_eq_mul_inv]
/-- **Four-way SPD condition number identity**: `‖A‖₂ ‖A⁻¹‖₂`, `hA.spectralCond`,
`λ_max(A) / λ_min(A)`, and the ratio of unit-sphere Rayleigh extrema all coincide. -/
theorem spdCondNumber_eq_chain (hA : A.PosDef) :
    A.l2CondNumber = hA.spectralCond ∧
      hA.spectralCond =
        hA.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue ∧
      hA.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue =
        sSup ((fun v : I → ℝ ↦ dotProduct v (A *ᵥ v)) '' PaperLib.Matrix.unitDotSphere I) /
          sInf ((fun u : I → ℝ ↦ dotProduct u (A *ᵥ u)) '' PaperLib.Matrix.unitDotSphere I) :=
  ⟨l2CondNumber_eq_spectralCond hA, hA.spectralCond_def, by
    rw [PaperLib.Matrix.IsSymm.sSup_image_dotProduct_mulVec_unitDotSphere hA.isHermitian.isSymm,
      PaperLib.Matrix.IsSymm.sInf_image_dotProduct_mulVec_unitDotSphere hA.isHermitian.isSymm]⟩
end CondNumberChain
end SPDConditionNumber

/-! ### 2. Index-Block Restriction Matrices, Submatrices, and Additive-Schwarz Preconditioner -/
section Helpers
/-- Sum over `Finset.univ` when all terms away from `a : α` vanish. -/
theorem sum_univ_eq_single {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : α → β) (a : α) (h : ∀ b ≠ a, f b = 0) : ∑ x : α, f x = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
/-- Adjointness `(M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y)` for real matrices. -/
theorem dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]
/-- Adjointness `x ⬝ᵥ (M *ᵥ u) = (Mᵀ *ᵥ x) ⬝ᵥ u` for real matrices. -/
theorem dotProduct_mulVec_right {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (x : p → ℝ) (u : q → ℝ) :
    dotProduct x (M *ᵥ u) = dotProduct (Mᵀ *ᵥ x) u := by
  rw [dotProduct_comm, dotProduct_mulVec_left, dotProduct_comm]
/-- Triple-product identity `(Lᵀ *ᵥ u) ⬝ᵥ (M *ᵥ (Rᵀ *ᵥ v)) = u ⬝ᵥ ((L * M * Rᵀ) *ᵥ v)`. -/
theorem dotProduct_transpose_mulVec_mulVec {p₁ p₂ q : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype q] (L : Matrix p₁ q ℝ) (M : Matrix q q ℝ) (R : Matrix p₂ q ℝ)
    (u : p₁ → ℝ) (v : p₂ → ℝ) :
    dotProduct (Lᵀ *ᵥ u) (M *ᵥ (Rᵀ *ᵥ v)) = dotProduct u ((L * M * Rᵀ) *ᵥ v) := by
  rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
end Helpers

section BlockRestrict
section DecidableOnly
variable {I : Type*} [DecidableEq I]
/-- The **index-block restriction matrix** `R_B : Matrix B I ℝ` (`1` on `(i : I) = j`,
else `0`). -/
def blockRestrict (B : Finset I) : Matrix B I ℝ :=
  Matrix.of fun (i : B) (j : I) ↦ if (i : I) = j then 1 else 0
/-- Definitional expansion of `blockRestrict`. -/
theorem blockRestrict_def (B : Finset I) :
    blockRestrict B = Matrix.of fun (i : B) (j : I) ↦ if (i : I) = j then 1 else 0 := by rfl
/-- Entrywise formula for `blockRestrict B`. -/
@[simp, grind =] theorem blockRestrict_apply (B : Finset I) (i : B) (j : I) :
    blockRestrict B i j = if (i : I) = j then 1 else 0 := by rfl
/-- Entrywise action of the prolongation operator `(blockRestrict B)ᵀ *ᵥ w`. -/
@[simp, grind =] theorem transpose_blockRestrict_mulVec_apply
    (B : Finset I) (w : B → ℝ) (j : I) :
    ((blockRestrict B)ᵀ *ᵥ w) j = if hj : j ∈ B then w ⟨j, hj⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockRestrict_apply]
  split_ifs with hj
  · rw [sum_univ_eq_single _ ⟨j, hj⟩ (fun k hk ↦ by
      simp [show (k : I) ≠ j from fun h ↦ hk (Subtype.ext h)])]; simp
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show (k : I) ≠ j from fun h ↦ hj (h ▸ k.2)]
/-- Prolongation `(blockRestrict B)ᵀ.mulVec` is injective for every finite block `B`. -/
theorem transpose_blockRestrict_mulVec_injective (B : Finset I) :
    Function.Injective (blockRestrict B)ᵀ.mulVec := by
  intro w₁ w₂ hw; ext ⟨j, hj⟩; have h := congr_fun hw j
  rw [transpose_blockRestrict_mulVec_apply, transpose_blockRestrict_mulVec_apply] at h
  simpa only [hj, ↓reduceDIte] using h
/-- Prolongation sends local unit vector `Pi.single ⟨k, hk⟩ 1` to `Pi.single k 1`. -/
theorem transpose_blockRestrict_mulVec_single (B : Finset I) {k : I} (hk : k ∈ B) :
    (blockRestrict B)ᵀ *ᵥ Pi.single (⟨k, hk⟩ : B) (1 : ℝ) = Pi.single k (1 : ℝ) := by
  ext j; rw [transpose_blockRestrict_mulVec_apply]
  by_cases hjk : j = k
  · subst hjk; simp [hk]
  · split_ifs with hj
    · rw [Pi.single_eq_of_ne (fun h ↦ hjk (congr_arg Subtype.val h)), Pi.single_eq_of_ne hjk]
    · exact (Pi.single_eq_of_ne (M := fun _ : I ↦ ℝ) hjk 1).symm
/-- Entrywise formula for `(blockRestrict B)ᵀ * M * blockRestrict B`. -/
theorem transpose_blockRestrict_mul_apply (B : Finset I) (M : Matrix B B ℝ) (j k : I) :
    ((blockRestrict B)ᵀ * M * blockRestrict B) j k =
      if hj : j ∈ B then if hk : k ∈ B then M ⟨j, hj⟩ ⟨k, hk⟩ else 0 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockRestrict_apply]
  split_ifs with hj hk
  · rw [sum_univ_eq_single _ ⟨k, hk⟩ (fun u hu ↦ by
      simp [show (u : I) ≠ k from fun h ↦ hu (Subtype.ext h)])]
    simp only [↓reduceIte, mul_one]
    rw [sum_univ_eq_single _ ⟨j, hj⟩ (fun u hu ↦ by
      simp [show (u : I) ≠ j from fun h ↦ hu (Subtype.ext h)])]; simp
  · exact Finset.sum_eq_zero fun u _ ↦ by simp [show (u : I) ≠ k from fun h ↦ hk (h ▸ u.2)]
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0 : ∑ v : B, (if (v : I) = j then (1 : ℝ) else 0) * M v u = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [show (v : I) ≠ j from fun h ↦ hj (h ▸ v.2)]
    rw [h0, zero_mul]
/-- Pairwise `A`-orthogonality between blocks `B₁` and `B₂` of SPD `A` forces `B₁ ∩ B₂ = ∅`. -/
theorem inter_eq_empty_of_forall_apply_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    {B₁ B₂ : Finset I} (horth : ∀ i ∈ B₁, ∀ j ∈ B₂, A i j = 0) : B₁ ∩ B₂ = ∅ := by
  ext k; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  exact fun hk₁ hk₂ ↦ (hA.diag_pos (i := k)).ne' (horth k hk₁ k hk₂)
end DecidableOnly

section FintypeIndex
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Entrywise action of the restriction operator `blockRestrict B *ᵥ v`. -/
@[simp, grind =] theorem blockRestrict_mulVec_apply (B : Finset I) (v : I → ℝ) (i : B) :
    (blockRestrict B *ᵥ v) i = v i.1 := by simp [Matrix.mulVec, dotProduct]
/-- Entrywise restriction of `A` to index blocks `B₁` and `B₂`. -/
theorem blockRestrict_mul_transpose_apply (A : Matrix I I ℝ) (B₁ B₂ : Finset I)
    (i : B₁) (j : B₂) : (blockRestrict B₁ * A * (blockRestrict B₂)ᵀ) i j = A i.1 j.1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockRestrict_apply]
  rw [sum_univ_eq_single _ (j : I) (fun _ h ↦ by simp [Ne.symm h])]
  simp only [↓reduceIte, mul_one]
  rw [sum_univ_eq_single _ (i : I) (fun _ h ↦ by simp [Ne.symm h])]; simp
/-- Orthonormality `blockRestrict B * (blockRestrict B)ᵀ = 1`. -/
@[simp, grind =] theorem blockRestrict_mul_transpose (B : Finset I) :
    blockRestrict B * (blockRestrict B)ᵀ = 1 := by
  ext i j; simpa only [Matrix.mul_one, Matrix.one_apply, Subtype.ext_iff] using
    blockRestrict_mul_transpose_apply (1 : Matrix I I ℝ) B B i j
/-- Prolongation after restriction recovers any vector supported in `B`. -/
theorem transpose_blockRestrict_mulVec_restrict_of_supp {B : Finset I} {v : I → ℝ}
    (hsupp : ∀ i : I, i ∉ B → v i = 0) : (blockRestrict B)ᵀ *ᵥ (blockRestrict B *ᵥ v) = v := by
  ext i; rw [transpose_blockRestrict_mulVec_apply]
  split_ifs with hi
  · rw [blockRestrict_mulVec_apply]
  · exact (hsupp i hi).symm
/-- The **principal block submatrix** `A_B = R_B A R_Bᵀ : Matrix B B ℝ` on `B : Finset I`. -/
noncomputable def blockSubmatrix (A : Matrix I I ℝ) (B : Finset I) : Matrix B B ℝ :=
  blockRestrict B * A * (blockRestrict B)ᵀ
/-- Definitional expansion of `blockSubmatrix`. -/
theorem blockSubmatrix_def (A : Matrix I I ℝ) (B : Finset I) :
    blockSubmatrix A B = blockRestrict B * A * (blockRestrict B)ᵀ := by rfl
/-- Entrywise formula for `blockSubmatrix A B`. -/
@[simp, grind =] theorem blockSubmatrix_apply (A : Matrix I I ℝ) (B : Finset I) (i j : B) :
    blockSubmatrix A B i j = A i.1 j.1 := blockRestrict_mul_transpose_apply A B B i j
/-- Identification of `blockSubmatrix A B` with `A.submatrix Subtype.val Subtype.val`. -/
theorem blockSubmatrix_eq_submatrix (A : Matrix I I ℝ) (B : Finset I) :
    blockSubmatrix A B = A.submatrix Subtype.val Subtype.val := by ext i j; simp
/-- Symmetry inheritance for `blockSubmatrix`. -/
theorem isSymm_blockSubmatrix {A : Matrix I I ℝ} (hA : A.IsSymm) (B : Finset I) :
    (blockSubmatrix A B).IsSymm := by rw [blockSubmatrix_eq_submatrix]; exact hA.submatrix _
/-- Positive-definiteness inheritance for `blockSubmatrix`. -/
theorem posDef_blockSubmatrix {A : Matrix I I ℝ} (hA : A.PosDef) (B : Finset I) :
    (blockSubmatrix A B).PosDef :=
  Matrix.posDef_galerkinLocalMatrix hA (transpose_blockRestrict_mulVec_injective B)
end FintypeIndex
end BlockRestrict

section BlockSchwarzPrecond
variable {I κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
/-- The **index-block Additive-Schwarz preconditioner** `S = ∑ b, R_{ℬ b}ᵀ A_{ℬ b}⁻¹ R_{ℬ b}`. -/
noncomputable def blockSchwarzPrecond (A : Matrix I I ℝ) (ℬ : κ → Finset I) : Matrix I I ℝ :=
  Matrix.additiveSchwarzPrecondInv (fun b ↦ blockRestrict (ℬ b)) (fun b ↦ blockSubmatrix A (ℬ b))
/-- Definitional expansion of `blockSchwarzPrecond`. -/
theorem blockSchwarzPrecond_def (A : Matrix I I ℝ) (ℬ : κ → Finset I) :
    blockSchwarzPrecond A ℬ = Matrix.additiveSchwarzPrecondInv
      (fun b ↦ blockRestrict (ℬ b)) (fun b ↦ blockSubmatrix A (ℬ b)) := by rfl
/-- Explicit block-sum formula `S = ∑ b : κ, R_{ℬ b}ᵀ (R_{ℬ b} A R_{ℬ b}ᵀ)⁻¹ R_{ℬ b}`. -/
theorem blockSchwarzPrecond_eq_sum (A : Matrix I I ℝ) (ℬ : κ → Finset I) :
    blockSchwarzPrecond A ℬ =
      ∑ b : κ, (blockRestrict (ℬ b))ᵀ * (blockSubmatrix A (ℬ b))⁻¹ * blockRestrict (ℬ b) := by
  rw [blockSchwarzPrecond_def, Matrix.additiveSchwarzPrecondInv_def]
/-- Symmetry of `blockSchwarzPrecond` when `A` is symmetric. -/
theorem isSymm_blockSchwarzPrecond {A : Matrix I I ℝ} (hA : A.IsSymm) (ℬ : κ → Finset I) :
    (blockSchwarzPrecond A ℬ).IsSymm := by
  rw [blockSchwarzPrecond_def]
  exact Matrix.isSymm_additiveSchwarzPrecondInv fun b ↦ isSymm_blockSubmatrix hA (ℬ b)
/-- Positive semidefiniteness of `blockSchwarzPrecond` when `A` is positive definite. -/
theorem posSemidef_blockSchwarzPrecond {A : Matrix I I ℝ} (hA : A.PosDef) (ℬ : κ → Finset I) :
    (blockSchwarzPrecond A ℬ).PosSemidef := by
  rw [blockSchwarzPrecond_def]
  exact Matrix.posSemidef_additiveSchwarzPrecondInv _ fun b ↦ posDef_blockSubmatrix hA (ℬ b)
/-- Quadratic-form expansion of `blockSchwarzPrecond` over all blocks `b : κ`. -/
theorem dotProduct_mulVec_blockSchwarzPrecond
    (A : Matrix I I ℝ) (ℬ : κ → Finset I) (x : I → ℝ) :
    dotProduct x (blockSchwarzPrecond A ℬ *ᵥ x) =
      ∑ b : κ, dotProduct (blockRestrict (ℬ b) *ᵥ x)
        ((blockSubmatrix A (ℬ b))⁻¹ *ᵥ (blockRestrict (ℬ b) *ᵥ x)) := by
  rw [blockSchwarzPrecond_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_left]
/-- An uncovered index `i` (`∀ b, i ∉ ℬ b`) lies in the kernel of `blockSchwarzPrecond A ℬ`. -/
theorem blockSchwarzPrecond_mulVec_single_eq_zero_of_forall_notMem (A : Matrix I I ℝ)
    (ℬ : κ → Finset I) {i : I} (hi : ∀ b : κ, i ∉ ℬ b) :
    blockSchwarzPrecond A ℬ *ᵥ Pi.single i (1 : ℝ) = 0 := by
  rw [blockSchwarzPrecond_eq_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hres : blockRestrict (ℬ b) *ᵥ Pi.single i (1 : ℝ) = 0 := by
    ext ⟨j, hj⟩; rw [blockRestrict_mulVec_apply, Pi.zero_apply]
    exact Pi.single_eq_of_ne (M := fun _ : I ↦ ℝ) (fun h : j = i ↦ hi b (h ▸ hj)) 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hres,
    Matrix.mulVec_zero, Matrix.mulVec_zero]
/-- Positive definiteness of `blockSchwarzPrecond A ℬ` under `A.PosDef` and block covering. -/
theorem posDef_blockSchwarzPrecond {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) : (blockSchwarzPrecond A ℬ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockSchwarzPrecond hA.isHermitian.isSymm ℬ))
    fun x hx ↦ ?_
  rw [star_trivial, dotProduct_mulVec_blockSchwarzPrecond]
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx; obtain ⟨b, hib⟩ := hcov i
  have hrx : blockRestrict (ℬ b) *ᵥ x ≠ 0 := fun h0 ↦
    hxi (by simpa only [blockRestrict_mulVec_apply, Pi.zero_apply] using congr_fun h0 ⟨i, hib⟩)
  have hpos_b : 0 < dotProduct (blockRestrict (ℬ b) *ᵥ x)
      ((blockSubmatrix A (ℬ b))⁻¹ *ᵥ (blockRestrict (ℬ b) *ᵥ x)) := by
    simpa only [star_trivial] using
      (posDef_blockSubmatrix hA (ℬ b)).inv.dotProduct_mulVec_pos hrx
  refine Finset.sum_pos' (fun b' _ ↦ ?_) ⟨b, Finset.mem_univ b, hpos_b⟩
  simpa only [star_trivial] using
    (posDef_blockSubmatrix hA (ℬ b')).inv.posSemidef.dotProduct_mulVec_nonneg _
/-- **Covering criterion for positive definiteness**: `S.PosDef ↔ ∀ i : I, ∃ b : κ, i ∈ ℬ b`. -/
theorem posDef_blockSchwarzPrecond_iff {A : Matrix I I ℝ} (hA : A.PosDef) (ℬ : κ → Finset I) :
    (blockSchwarzPrecond A ℬ).PosDef ↔ ∀ i : I, ∃ b : κ, i ∈ ℬ b := by
  refine ⟨fun hpd ↦ ?_, posDef_blockSchwarzPrecond hA⟩
  by_contra hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
  have he_ne : (Pi.single i (1 : ℝ) : I → ℝ) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa using congr_fun h0 i : (1 : ℝ) = 0)
  have hpos := hpd.dotProduct_mulVec_pos he_ne
  rw [blockSchwarzPrecond_mulVec_single_eq_zero_of_forall_notMem A ℬ hi,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos
/-- **Covering criterion for nonsingularity**: `IsUnit S ↔ ∀ i : I, ∃ b : κ, i ∈ ℬ b`. -/
theorem isUnit_blockSchwarzPrecond_iff {A : Matrix I I ℝ} (hA : A.PosDef) (ℬ : κ → Finset I) :
    IsUnit (blockSchwarzPrecond A ℬ) ↔ ∀ i : I, ∃ b : κ, i ∈ ℬ b := by
  refine ⟨fun hunit ↦ ?_, fun hcov ↦ (posDef_blockSchwarzPrecond hA hcov).isUnit⟩
  by_contra hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have heq : blockSchwarzPrecond A ℬ *ᵥ Pi.single i (1 : ℝ) =
      blockSchwarzPrecond A ℬ *ᵥ (0 : I → ℝ) := by
    rw [blockSchwarzPrecond_mulVec_single_eq_zero_of_forall_notMem A ℬ hi, Matrix.mulVec_zero]
  exact one_ne_zero (by simpa using congr_fun (hinj heq) i : (1 : ℝ) = 0)
end BlockSchwarzPrecond

section ExtremeBlockSpecializations
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma inv_matrix_unit_apply (M : Matrix Unit Unit ℝ) : M⁻¹ () () = (M () ())⁻¹ := by
  by_cases h : M () () = 0
  · simp [show M = 0 by ext ⟨⟩ ⟨⟩; exact h]
  · have hinv : M⁻¹ = Matrix.of fun _ _ ↦ (M () ())⁻¹ :=
      Matrix.inv_eq_right_inv (by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ h])
    rw [hinv, Matrix.of_apply]
/-- **Singleton-block (Jacobi) specialization**: blocks `{i}` yield `diag(A_{ii}⁻¹)`. -/
theorem blockSchwarzPrecond_singleton (A : Matrix I I ℝ) :
    blockSchwarzPrecond A (fun i : I ↦ ({i} : Finset I)) =
      Matrix.diagonal (fun i : I ↦ (A i i)⁻¹) := by
  rw [blockSchwarzPrecond_eq_sum]; ext j k; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  have hterm : ∀ i : I, (((blockRestrict ({i} : Finset I))ᵀ *
        (blockSubmatrix A ({i} : Finset I))⁻¹ * blockRestrict ({i} : Finset I)) j k) =
      if j = i ∧ k = i then (A i i)⁻¹ else 0 := fun i ↦ by
    let e : ({i} : Finset I) ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm, fun _ ↦ rfl⟩
    let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A i i
    have hsub : blockSubmatrix A ({i} : Finset I) = M.submatrix e e := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp [M, Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    rw [transpose_blockRestrict_mul_apply]
    rcases eq_or_ne j i with rfl | hji
    · rcases eq_or_ne k j with rfl | hkj
      · have hinv_e : M⁻¹ () () = (A k k)⁻¹ := inv_matrix_unit_apply M
        simpa [hsub, e] using hinv_e
      · simp [Finset.mem_singleton, hkj]
    · simp [Finset.mem_singleton, hji]
  simp_rw [hterm]; rw [sum_univ_eq_single _ j (fun i hij ↦ by simp [hij.symm])]
  by_cases hjk : j = k <;> simp [hjk, eq_comm]
/-- **Single global-block specialization**: a single block `Finset.univ` yields `A⁻¹`. -/
theorem blockSchwarzPrecond_univ (A : Matrix I I ℝ) :
    blockSchwarzPrecond A (fun _ : Unit ↦ (Finset.univ : Finset I)) = A⁻¹ := by
  let e : (Finset.univ : Finset I) ≃ I :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : blockSubmatrix A (Finset.univ : Finset I) = A.submatrix e e := by
    ext i j; simp [e]
  rw [blockSchwarzPrecond_eq_sum, Fintype.sum_unique, hsub, Matrix.inv_submatrix_equiv]
  ext i j; simp [transpose_blockRestrict_mul_apply, e]
/-- For SPD `A`, `blockSchwarzPrecond A (fun _ : Unit ↦ Finset.univ) * A = 1`. -/
theorem blockSchwarzPrecond_univ_mul_self {A : Matrix I I ℝ} (hA : A.PosDef) :
    blockSchwarzPrecond A (fun _ : Unit ↦ (Finset.univ : Finset I)) * A = 1 := by
  rw [blockSchwarzPrecond_univ]
  exact Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
end ExtremeBlockSpecializations

/-! ### 3. The Additive-Schwarz Lemma -/
section BlockDecompExistence
/-- Under block covering `hcov`, every `v : I → ℝ` admits `v = ∑ b, R_{ℬ b}ᵀ *ᵥ vB b`. -/
theorem exists_blockDecomp_of_cov {I κ : Type*} [DecidableEq I] [Fintype κ]
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    ∃ vB : ∀ b : κ, ℬ b → ℝ, (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v := by
  classical
  choose bOf hbOf using hcov
  refine ⟨fun b j ↦ if b = bOf j.1 then v j.1 else 0, ?_⟩
  ext i; rw [Finset.sum_apply, sum_univ_eq_single _ (bOf i)]
  · rw [transpose_blockRestrict_mulVec_apply]; simp [hbOf i]
  · intro b hb; rw [transpose_blockRestrict_mulVec_apply]; split_ifs <;> simp [hb]
/-- **Non-uniqueness under overlap**: when `b₁ ≠ b₂` share `k ∈ ℬ b₁ ∩ ℬ b₂` and `ℬ` covers
`I`, every `v : I → ℝ` admits distinct decompositions `vB₁ ≠ vB₂` both summing to `v`. -/
theorem exists_ne_blockDecomp_of_mem_inter {I κ : Type*} [DecidableEq I] [Fintype κ]
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {b₁ b₂ : κ} (hb : b₁ ≠ b₂)
    {k : I} (hk : k ∈ ℬ b₁ ∩ ℬ b₂) (v : I → ℝ) :
    ∃ vB₁ vB₂ : ∀ b : κ, ℬ b → ℝ, vB₁ ≠ vB₂ ∧
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB₁ b) = v ∧
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB₂ b) = v := by
  classical
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_inter.mp hk
  obtain ⟨vB₁, hvB₁⟩ := exists_blockDecomp_of_cov hcov v
  let δ : ∀ b : κ, ℬ b → ℝ := fun b ↦
    if hkb : k ∈ ℬ b then
      if b = b₁ then Pi.single (⟨k, hkb⟩ : ℬ b) (1 : ℝ)
      else if b = b₂ then -Pi.single (⟨k, hkb⟩ : ℬ b) (1 : ℝ) else 0
    else 0
  have hδ_b₁ : δ b₁ = Pi.single (⟨k, hk₁⟩ : ℬ b₁) (1 : ℝ) := by simp [δ, hk₁]
  have hδ_b₂ : δ b₂ = -Pi.single (⟨k, hk₂⟩ : ℬ b₂) (1 : ℝ) := by simp [δ, hk₂, hb.symm]
  have hsum_δ : (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ δ b) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({b₁, b₂} : Finset κ))]
    · rw [Finset.sum_pair hb, hδ_b₁, hδ_b₂, Matrix.mulVec_neg,
        transpose_blockRestrict_mulVec_single (ℬ b₁) hk₁,
        transpose_blockRestrict_mulVec_single (ℬ b₂) hk₂, add_neg_cancel]
    · intro b _ hnot; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [show δ b = 0 by simp [δ, hnot.1, hnot.2], Matrix.mulVec_zero]
  refine ⟨vB₁, fun b ↦ vB₁ b + δ b, fun h_eq ↦ ?_, hvB₁, ?_⟩
  · have h_at := congr_fun (congr_fun h_eq b₁) ⟨k, hk₁⟩
    rw [Pi.add_apply, hδ_b₁, Pi.single_eq_same] at h_at; linarith
  · simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib, hvB₁, hsum_δ, add_zero]
end BlockDecompExistence

section AdditiveSchwarzLemma
variable {I κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
/-- The **canonical energy-minimizing block decomposition** `A_{ℬ b}⁻¹ R_{ℬ b} S⁻¹ v`. -/
noncomputable def optimalBlockDecomp (A : Matrix I I ℝ) (ℬ : κ → Finset I)
    (v : I → ℝ) (b : κ) : ℬ b → ℝ :=
  (blockSubmatrix A (ℬ b))⁻¹ *ᵥ (blockRestrict (ℬ b) *ᵥ ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v))
/-- Definitional expansion of `optimalBlockDecomp`. -/
theorem optimalBlockDecomp_def (A : Matrix I I ℝ) (ℬ : κ → Finset I) (v : I → ℝ) (b : κ) :
    optimalBlockDecomp A ℬ v b = (blockSubmatrix A (ℬ b))⁻¹ *ᵥ
      (blockRestrict (ℬ b) *ᵥ ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v)) := by rfl
private lemma sum_dotProduct_mulVec_optimalBlockDecomp {A : Matrix I I ℝ} (hA : A.PosDef)
    (ℬ : κ → Finset I) (v : I → ℝ) (w : ∀ b : κ, ℬ b → ℝ) :
    (∑ b : κ, dotProduct (w b) (blockSubmatrix A (ℬ b) *ᵥ optimalBlockDecomp A ℬ v b)) =
      dotProduct (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ w b)
        ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
  rw [sum_dotProduct]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blockSubmatrix hA (ℬ b)).isUnit
  rw [optimalBlockDecomp_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec, dotProduct_mulVec_right]
/-- Under `A.PosDef` and covering `hcov`, `∑ b, R_{ℬ b}ᵀ *ᵥ optimalBlockDecomp A ℬ v b = v`. -/
theorem sum_optimalBlockDecomp {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ optimalBlockDecomp A ℬ v b) = v := by
  have hS_det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blockSchwarzPrecond hA hcov).isUnit
  have hsum : (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ optimalBlockDecomp A ℬ v b) =
      blockSchwarzPrecond A ℬ *ᵥ ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
    conv_rhs => arg 1; rw [blockSchwarzPrecond_eq_sum]
    rw [Matrix.sum_mulVec]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [optimalBlockDecomp_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
  rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
/-- Under `A.PosDef` and covering `hcov`, `optimalBlockDecomp` has energy `v ⬝ᵥ S⁻¹ *ᵥ v`. -/
theorem energy_optimalBlockDecomp {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    (∑ b : κ, dotProduct (optimalBlockDecomp A ℬ v b)
        (blockSubmatrix A (ℬ b) *ᵥ optimalBlockDecomp A ℬ v b)) =
      dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
  rw [sum_dotProduct_mulVec_optimalBlockDecomp hA, sum_optimalBlockDecomp hA hcov v]
/-- **Pythagorean decomposition for the Additive-Schwarz lemma**: for `vB` summing to `v`,
local energy splits into `v ⬝ᵥ (S⁻¹ *ᵥ v)` plus the discrepancy energy of `vB - vB_opt`. -/
theorem additiveSchwarzLemma_pythagorean {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) (vB : ∀ b : κ, ℬ b → ℝ)
    (hvB : (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v) :
    (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) =
      dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) +
        ∑ b : κ, dotProduct (vB b - optimalBlockDecomp A ℬ v b)
          (blockSubmatrix A (ℬ b) *ᵥ (vB b - optimalBlockDecomp A ℬ v b)) := by
  let vOpt := optimalBlockDecomp A ℬ v
  let d : ∀ b : κ, ℬ b → ℝ := fun b ↦ vB b - vOpt b
  have hd_sum : (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ d b) = 0 := by
    simp only [d, vOpt, Matrix.mulVec_sub, Finset.sum_sub_distrib]
    rw [hvB, sum_optimalBlockDecomp hA hcov v, sub_self]
  have hcross : (∑ b : κ, dotProduct (d b) (blockSubmatrix A (ℬ b) *ᵥ vOpt b)) = 0 := by
    rw [sum_dotProduct_mulVec_optimalBlockDecomp hA, hd_sum, zero_dotProduct]
  have hterm : ∀ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b) =
      dotProduct (vOpt b) (blockSubmatrix A (ℬ b) *ᵥ vOpt b) +
        2 * dotProduct (d b) (blockSubmatrix A (ℬ b) *ᵥ vOpt b) +
        dotProduct (d b) (blockSubmatrix A (ℬ b) *ᵥ d b) := fun b ↦ by
    have hv_eq : vB b = vOpt b + d b := (add_sub_cancel (vOpt b) (vB b)).symm
    have hsym : dotProduct (vOpt b) (blockSubmatrix A (ℬ b) *ᵥ d b) =
        dotProduct (d b) (blockSubmatrix A (ℬ b) *ᵥ vOpt b) :=
      (isSymm_blockSubmatrix hA.isHermitian.isSymm (ℬ b)).dotProduct_mulVec_comm
    rw [hv_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]; ring
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [energy_optimalBlockDecomp hA hcov v, hcross]; ring
/-- **The Additive-Schwarz Lemma (`IsLeast` attainment form)**. -/
theorem additiveSchwarzLemma_isLeast {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    IsLeast {t : ℝ | ∃ vB : ∀ b : κ, ℬ b → ℝ, (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        t = ∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)}
      (dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v)) := by
  refine ⟨⟨optimalBlockDecomp A ℬ v, sum_optimalBlockDecomp hA hcov v,
    (energy_optimalBlockDecomp hA hcov v).symm⟩, fun _ ⟨vB, hvB, ht⟩ ↦ ?_⟩
  subst ht; rw [additiveSchwarzLemma_pythagorean hA hcov v vB hvB]
  have hnn : 0 ≤ ∑ b : κ, dotProduct (vB b - optimalBlockDecomp A ℬ v b)
      (blockSubmatrix A (ℬ b) *ᵥ (vB b - optimalBlockDecomp A ℬ v b)) :=
    Finset.sum_nonneg fun b _ ↦ by
      simpa only [star_trivial] using
        (posDef_blockSubmatrix hA (ℬ b)).posSemidef.dotProduct_mulVec_nonneg _
  linarith
/-- **The Additive-Schwarz Lemma (`sInf` identity form)**. -/
theorem additiveSchwarzLemma_eq_sInf {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) =
      sInf {t : ℝ | ∃ vB : ∀ b : κ, ℬ b → ℝ, (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        t = ∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)} :=
  (additiveSchwarzLemma_isLeast hA hcov v).csInf_eq.symm
/-- **Unique minimizer of the Additive-Schwarz variational problem** at `optimalBlockDecomp`. -/
theorem existsUnique_blockDecomp_minimizer {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (v : I → ℝ) :
    ∃! vB : ∀ b : κ, ℬ b → ℝ, (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
      (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) =
        dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
  refine ⟨optimalBlockDecomp A ℬ v,
    ⟨sum_optimalBlockDecomp hA hcov v, energy_optimalBlockDecomp hA hcov v⟩,
    fun vB ⟨hvB, hmin⟩ ↦ ?_⟩
  have hpyth := additiveSchwarzLemma_pythagorean hA hcov v vB hvB
  have hnn : ∀ b ∈ (Finset.univ : Finset κ), 0 ≤ dotProduct (vB b - optimalBlockDecomp A ℬ v b)
      (blockSubmatrix A (ℬ b) *ᵥ (vB b - optimalBlockDecomp A ℬ v b)) := fun b _ ↦ by
    simpa only [star_trivial] using
      (posDef_blockSubmatrix hA (ℬ b)).posSemidef.dotProduct_mulVec_nonneg _
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by linarith)
  funext b; by_contra hne
  have hpos := (posDef_blockSubmatrix hA (ℬ b)).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial, hall b (Finset.mem_univ b)] at hpos; exact lt_irrefl 0 hpos
end AdditiveSchwarzLemma

end Papers.arxiv_1809_00828
