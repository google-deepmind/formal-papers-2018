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

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Papers.arxiv_1809_00828.BlockAdditiveSchwarz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive-Schwarz Eigenvalue Inheritance, Coloring Bounds, and Overlap Blowup

Spectral and Preconditioned Conjugate Gradient (PCG) convergence consequences of the
Additive-Schwarz lemma from Sections 3.1–3.2 of Jomo et al., *Robust and parallel scalable
iterative solutions for large-scale finite cell analyses* (`arXiv:1809.00828v2`):

1. **Single-block small-eigenvalue inheritance**: if a vector `v` is supported in a single
   block `ℬ b₀`, then `v ⬝ᵥ S⁻¹ v ≤ v ⬝ᵥ A v`, so `S⁻¹` inherits small cut-cell eigenvalues
   of `A` associated with modes localized in `ℬ b₀`.
2. **Graph-coloring spectral lower bound and PCG convergence**: an `N_c`-coloring whose
   monochromatic distinct blocks are `A`-orthogonal yields `v ⬝ᵥ A v ≤ N_c * (v ⬝ᵥ S⁻¹ v)`.
   Combined with a `C₀`-stable block decomposition, `S^{1/2} A S^{1/2}` has spectrum inside
   `[C₀⁻¹, N_c]`, giving condition number `≤ C₀ * N_c` and sharp Chebyshev PCG convergence.
3. **Unbounded overlap Rayleigh-quotient blowup**: if index `k` belongs to `n` blocks, the
   uniform `1 / n` decomposition `overlapTestDecomp k ℬ` yields
   `e_k ⬝ᵥ S⁻¹ e_k ≤ A k k / n`, forcing `n / A k k ≤ λ_max(S)` and
   `n ≤ λ_max(S^{1/2} A S^{1/2})`.

## Main declarations

- **Single-block inheritance**: `dotProduct_inv_blockSchwarzPrecond_le_of_supp`,
  `minEigenvalue_inv_blockSchwarzPrecond_mul_le_of_supp`,
  `minEigenvalue_inv_blockSchwarzPrecond_le_of_rayleigh_supp`,
  `minEigenvalue_inv_blockSchwarzPrecond_le_of_eigenvector_supp`.
- **Coloring and PCG bounds**: `dotProduct_le_mul_dotProduct_inv_of_coloring`,
  `rayleigh_equiv_blockSchwarzPrecond_of_coloring`,
  `eigenvalues_pcgPrecondMatrix_blockSchwarz_mem_Icc`,
  `spectralCond_pcgPrecondMatrix_blockSchwarz_le`,
  `energyNorm_pcgIterate_blockSchwarz_sub_le_chebyshev_sharp`,
  `energyNorm_pcgIterate_blockSchwarz_sub_le_chebyshev`.
- **Overlap blowup**: `overlapBlocks`, `overlapTestDecomp`, `sum_overlapTestDecomp`,
  `energy_overlapTestDecomp`, `dotProduct_single_inv_blockSchwarzPrecond_le`,
  `minEigenvalue_inv_blockSchwarzPrecond_le_diag_div_overlap`,
  `overlap_div_diag_le_maxEigenvalue_blockSchwarzPrecond`,
  `overlap_le_maxEigenvalue_pcgPrecondMatrix_blockSchwarz`,
  `starPatchMatrix`, `starPatchBlocks`, `posDef_starPatchMatrix`,
  `exists_overlap_blowup_tight_witness`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  - Section 3.1 (line 63):
    `dotProduct_inv_blockSchwarzPrecond_le_of_supp`,
    `minEigenvalue_inv_blockSchwarzPrecond_le_of_eigenvector_supp`,
    `dotProduct_le_mul_dotProduct_inv_of_coloring`,
    `spectralCond_pcgPrecondMatrix_blockSchwarz_le`,
    `energyNorm_pcgIterate_blockSchwarz_sub_le_chebyshev_sharp`.
  - Section 3.2 (line 71):
    `overlapBlocks`, `overlapTestDecomp`, `sum_overlapTestDecomp`, `energy_overlapTestDecomp`,
    `dotProduct_single_inv_blockSchwarzPrecond_le`,
    `overlap_div_diag_le_maxEigenvalue_blockSchwarzPrecond`,
    `overlap_le_maxEigenvalue_pcgPrecondMatrix_blockSchwarz`.
-/

public section

namespace Papers.arxiv_1809_00828

open scoped InnerProductSpace Matrix MatrixOrder
open Matrix (pcgPrecondMatrix pcgPrecondMatrix_def posDef_pcgPrecondMatrix pcgIterate
  eigenvalues_pcgPrecondMatrix_mem_Icc energyNorm_pcgIterate_sub_le_chebyshev_sharp
  energyNorm_pcgIterate_sub_le_chebyshev)

/-! ### 1. Single-Block Small-Eigenvalue Inheritance -/

section SingleBlockInheritance

variable {I κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ]

/-- If `A.PosDef`, `ℬ` covers `I`, and `v` is supported in a single block `ℬ b₀`, then
`v ⬝ᵥ ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem dotProduct_inv_blockSchwarzPrecond_le_of_supp {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (b₀ : κ) {v : I → ℝ}
    (hsupp : ∀ i : I, i ∉ ℬ b₀ → v i = 0) :
    dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) ≤ dotProduct v (A *ᵥ v) := by
  classical
  let vB : ∀ b : κ, ℬ b → ℝ := fun b j ↦ if b = b₀ then v j.1 else 0
  have hvB_b0 : vB b₀ = blockRestrict (ℬ b₀) *ᵥ v := by
    ext j
    simp [vB]
  have hvB_ne : ∀ b : κ, b ≠ b₀ → vB b = 0 := fun b hb ↦ by
    ext j
    simp [vB, hb]
  have hsum : (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v := by
    rw [sum_univ_eq_single _ b₀ (fun b hb ↦ by rw [hvB_ne b hb, Matrix.mulVec_zero]),
      hvB_b0, transpose_blockRestrict_mulVec_restrict_of_supp hsupp]
  have henergy :
      (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) =
        dotProduct v (A *ᵥ v) := by
    rw [sum_univ_eq_single _ b₀ (fun b hb ↦ by rw [hvB_ne b hb, zero_dotProduct]),
      hvB_b0, blockSubmatrix_def, ← dotProduct_transpose_mulVec_mulVec,
      transpose_blockRestrict_mulVec_restrict_of_supp hsupp]
  exact (additiveSchwarzLemma_isLeast hA hcov v).2 ⟨vB, hsum, henergy.symm⟩

/-- Weighted Rayleigh inheritance: for any `v` supported in `ℬ b₀`,
`λ_min(S⁻¹) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem minEigenvalue_inv_blockSchwarzPrecond_mul_le_of_supp {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (b₀ : κ) {v : I → ℝ}
    (hsupp : ∀ i : I, i ∉ ℬ b₀ → v i = 0) :
    (posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue *
        dotProduct v v ≤
      dotProduct v (A *ᵥ v) :=
  ((posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le
    v).trans (dotProduct_inv_blockSchwarzPrecond_le_of_supp hA hcov b₀ hsupp)

/-- Small-Rayleigh inheritance: if `v ≠ 0` is supported in `ℬ b₀` and
`v ⬝ᵥ (A *ᵥ v) ≤ μ * (v ⬝ᵥ v)`, then `λ_min(S⁻¹) ≤ μ`. -/
theorem minEigenvalue_inv_blockSchwarzPrecond_le_of_rayleigh_supp {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (b₀ : κ)
    {v : I → ℝ} (hv : v ≠ 0) (hsupp : ∀ i : I, i ∉ ℬ b₀ → v i = 0) {μ : ℝ}
    (hray : dotProduct v (A *ᵥ v) ≤ μ * dotProduct v v) :
    (posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue ≤ μ := by
  have hvpos : 0 < dotProduct v v := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv
  exact le_of_mul_le_mul_right
    ((minEigenvalue_inv_blockSchwarzPrecond_mul_le_of_supp hA hcov b₀ hsupp).trans hray) hvpos

/-- Small-eigenvalue inheritance: if an `A`-eigenvector `A *ᵥ v = μ • v` (`v ≠ 0`) is
supported in `ℬ b₀`, then `λ_min(S⁻¹) ≤ μ`. -/
theorem minEigenvalue_inv_blockSchwarzPrecond_le_of_eigenvector_supp {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (b₀ : κ)
    {v : I → ℝ} (hv : v ≠ 0) (hsupp : ∀ i : I, i ∉ ℬ b₀ → v i = 0) {μ : ℝ}
    (heig : A *ᵥ v = μ • v) :
    (posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue ≤ μ :=
  minEigenvalue_inv_blockSchwarzPrecond_le_of_rayleigh_supp hA hcov b₀ hv hsupp (by
    rw [heig, dotProduct_smul, smul_eq_mul])

end SingleBlockInheritance

/-! ### 2. Graph-Coloring Spectral Equivalence and PCG Convergence -/

section ColoringAndPCG

private lemma dotProduct_toLp_toEuclideanLin {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (w : EuclideanSpace ℝ I) :
    RCLike.re ⟪w, M.toEuclideanLin w⟫_ℝ = dotProduct w.ofLp (M *ᵥ w.ofLp) := by
  rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

variable {I κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ]

/-- **Coloring upper bound**: if `A.PosDef`, `ℬ` covers `I`, and `color : κ → Fin N_c`
ensures distinct same-color blocks are `A`-orthogonal, then for every `v : I → ℝ`,
`v ⬝ᵥ (A *ᵥ v) ≤ N_c * (v ⬝ᵥ (S⁻¹ *ᵥ v))`. -/
theorem dotProduct_le_mul_dotProduct_inv_of_coloring {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ} (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    (v : I → ℝ) :
    dotProduct v (A *ᵥ v) ≤ (N_c : ℝ) * dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
  let a : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ dotProduct x (A *ᵥ y))
      (fun x₁ x₂ y ↦ add_dotProduct x₁ x₂ (A *ᵥ y))
      (fun r x y ↦ by rw [smul_dotProduct, smul_eq_mul])
      (fun x y₁ y₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
      (fun r x y ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])
  let R : ∀ b : κ, (ℬ b → ℝ) →ₗ[ℝ] (I → ℝ) := fun b ↦ (blockRestrict (ℬ b))ᵀ.mulVecLin
  have ha_symm : ∀ x y : I → ℝ, a x y = a y x := fun x y ↦
    hA.isHermitian.isSymm.dotProduct_mulVec_comm
  have ha_psd : ∀ x : I → ℝ, 0 ≤ a x x := fun x ↦ by
    simpa only [a, LinearMap.mk₂_apply, star_trivial] using
      hA.posSemidef.dotProduct_mulVec_nonneg x
  have hR_orth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ (w₁ : ℬ b₁ → ℝ) (w₂ : ℬ b₂ → ℝ), a (R b₁ w₁) (R b₂ w₂) = 0 := by
    intro b₁ b₂ hc hne w₁ w₂
    change dotProduct ((blockRestrict (ℬ b₁))ᵀ *ᵥ w₁)
        (A *ᵥ ((blockRestrict (ℬ b₂))ᵀ *ᵥ w₂)) = 0
    rw [dotProduct_transpose_mulVec_mulVec]
    have hM0 : blockRestrict (ℬ b₁) * A * (blockRestrict (ℬ b₂))ᵀ = 0 := by
      ext i j
      rw [blockRestrict_mul_transpose_apply, Matrix.zero_apply]
      exact horth b₁ b₂ hc hne i.1 i.2 j.1 j.2
    rw [hM0, Matrix.zero_mulVec, dotProduct_zero]
  have hcol := Matrix.energy_sum_le_of_coloring ha_symm ha_psd color hR_orth
    (optimalBlockDecomp A ℬ v)
  have hsum : (∑ b : κ, R b (optimalBlockDecomp A ℬ v b)) = v :=
    sum_optimalBlockDecomp hA hcov v
  have hloc : ∀ b : κ,
      a (R b (optimalBlockDecomp A ℬ v b)) (R b (optimalBlockDecomp A ℬ v b)) =
        dotProduct (optimalBlockDecomp A ℬ v b)
          (blockSubmatrix A (ℬ b) *ᵥ optimalBlockDecomp A ℬ v b) := fun b ↦ by
    change dotProduct ((blockRestrict (ℬ b))ᵀ *ᵥ optimalBlockDecomp A ℬ v b)
        (A *ᵥ ((blockRestrict (ℬ b))ᵀ *ᵥ optimalBlockDecomp A ℬ v b)) = _
    rw [dotProduct_transpose_mulVec_mulVec, blockSubmatrix_def]
  rw [hsum] at hcol
  simp_rw [hloc] at hcol
  change dotProduct v (A *ᵥ v) ≤ _ at hcol
  rwa [energy_optimalBlockDecomp hA hcov v] at hcol

/-- **Two-sided spectral equivalence**: under a `C₀`-stable block decomposition and an
`N_c`-coloring with `A`-orthogonal monochromatic blocks,
`C₀⁻¹ * (v ⬝ᵥ S⁻¹ v) ≤ v ⬝ᵥ A v ≤ N_c * (v ⬝ᵥ S⁻¹ v)` for every `v : I → ℝ`. -/
theorem rayleigh_equiv_blockSchwarzPrecond_of_coloring {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ} (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v))
    (v : I → ℝ) :
    C₀⁻¹ * dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) ≤ dotProduct v (A *ᵥ v) ∧
      dotProduct v (A *ᵥ v) ≤ (N_c : ℝ) * dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) := by
  refine ⟨?_, dotProduct_le_mul_dotProduct_inv_of_coloring hA hcov color horth v⟩
  obtain ⟨vB, hvB, hle⟩ := hstab v
  have hS_le : dotProduct v ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ v) ≤ C₀ * dotProduct v (A *ᵥ v) :=
    ((additiveSchwarzLemma_isLeast hA hcov v).2 ⟨vB, hvB, rfl⟩).trans hle
  rw [inv_mul_le_iff₀ hC₀]
  exact hS_le

/-- Eigenvalues of the split-preconditioned operator `S^{1/2} A S^{1/2}` lie in
`[C₀⁻¹, N_c]`. -/
theorem eigenvalues_pcgPrecondMatrix_blockSchwarz_mem_Icc {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ} (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v))
    (i : I) :
    Matrix.IsHermitian.eigenvalues
        (posDef_pcgPrecondMatrix hA (posDef_blockSchwarzPrecond hA hcov)).isHermitian i ∈
      Set.Icc C₀⁻¹ (N_c : ℝ) := by
  refine eigenvalues_pcgPrecondMatrix_mem_Icc hA (posDef_blockSchwarzPrecond hA hcov)
    (fun w ↦ ?_) i
  rw [dotProduct_toLp_toEuclideanLin, dotProduct_toLp_toEuclideanLin]
  exact rayleigh_equiv_blockSchwarzPrecond_of_coloring hA hcov color horth hC₀ hstab w.ofLp

private lemma inv_le_card_colors [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ} (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v)) :
    C₀⁻¹ ≤ (N_c : ℝ) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let e : I → ℝ := Pi.single i₀ (1 : ℝ)
  have he_ne : e ≠ 0 := fun h0 ↦ one_ne_zero (by simpa [e] using congr_fun h0 i₀ : (1 : ℝ) = 0)
  have hS_pos : 0 < dotProduct e ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ e) := by
    simpa only [star_trivial] using
      (posDef_blockSchwarzPrecond hA hcov).inv.dotProduct_mulVec_pos he_ne
  obtain ⟨hlo, hhi⟩ :=
    rayleigh_equiv_blockSchwarzPrecond_of_coloring hA hcov color horth hC₀ hstab e
  exact le_of_mul_le_mul_right (hlo.trans hhi) hS_pos

/-- **Two-sided condition number bound**: `κ₂(S^{1/2} A S^{1/2}) ≤ C₀ * N_c` under a
`C₀`-stable decomposition and `N_c`-coloring with `A`-orthogonal same-color blocks. -/
theorem spectralCond_pcgPrecondMatrix_blockSchwarz_le [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ}
    (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v)) :
    (posDef_pcgPrecondMatrix hA (posDef_blockSchwarzPrecond hA hcov)).spectralCond ≤
      C₀ * (N_c : ℝ) := by
  let hP := posDef_pcgPrecondMatrix hA (posDef_blockSchwarzPrecond hA hcov)
  have heig := eigenvalues_pcgPrecondMatrix_blockSchwarz_mem_Icc hA hcov color horth hC₀ hstab
  have hmin : C₀⁻¹ ≤ hP.isHermitian.isSymm.minEigenvalue := by
    rw [Matrix.IsSymm.minEigenvalue_def]
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact (heig i).1)
  have hmax : hP.isHermitian.isSymm.maxEigenvalue ≤ (N_c : ℝ) := by
    rw [Matrix.IsSymm.maxEigenvalue_def]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact (heig i).2)
  rw [Matrix.PosDef.spectralCond_def]
  have hdiv : hP.isHermitian.isSymm.maxEigenvalue / hP.isHermitian.isSymm.minEigenvalue ≤
      (N_c : ℝ) / C₀⁻¹ :=
    div_le_div₀ (le_trans hP.maxEigenvalue_pos.le hmax) hmax (inv_pos.mpr hC₀) hmin
  simpa only [div_inv_eq_mul, mul_comm C₀ (N_c : ℝ)] using hdiv

/-- **Sharp Chebyshev PCG convergence bound** for `blockSchwarzPrecond A ℬ` under a
`C₀`-stable decomposition and `N_c`-coloring with `A`-orthogonal same-color blocks. -/
theorem energyNorm_pcgIterate_blockSchwarz_sub_le_chebyshev_sharp [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b)
    {N_c : ℕ} (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v))
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ_cond := C₀ * (N_c : ℝ)
    let q := (Real.sqrt κ_cond - 1) / (Real.sqrt κ_cond + 1)
    A.energyNorm (pcgIterate A (blockSchwarzPrecond A ℬ) b x₀ k - x_star) ≤
      (2 * q ^ k / (1 + q ^ (2 * k))) * A.energyNorm (x₀ - x_star) := by
  have hμL : C₀⁻¹ ≤ (N_c : ℝ) := inv_le_card_colors hA hcov color horth hC₀ hstab
  have hray : ∀ w : EuclideanSpace ℝ I,
      C₀⁻¹ * RCLike.re ⟪w, (blockSchwarzPrecond A ℬ)⁻¹.toEuclideanLin w⟫_ℝ ≤
        RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ≤
        (N_c : ℝ) * RCLike.re ⟪w, (blockSchwarzPrecond A ℬ)⁻¹.toEuclideanLin w⟫_ℝ := by
    intro w
    rw [dotProduct_toLp_toEuclideanLin, dotProduct_toLp_toEuclideanLin]
    exact rayleigh_equiv_blockSchwarzPrecond_of_coloring hA hcov color horth hC₀ hstab w.ofLp
  have hpcg := energyNorm_pcgIterate_sub_le_chebyshev_sharp hA
    (posDef_blockSchwarzPrecond hA hcov) (inv_pos.mpr hC₀) hμL hray b x₀ k
  simpa only [div_inv_eq_mul, mul_comm C₀ (N_c : ℝ)] using hpcg

/-- Standard `2 * q ^ k` Chebyshev PCG convergence bound for `blockSchwarzPrecond A ℬ`. -/
theorem energyNorm_pcgIterate_blockSchwarz_sub_le_chebyshev [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) {N_c : ℕ}
    (color : κ → Fin N_c)
    (horth : ∀ b₁ b₂ : κ, color b₁ = color b₂ → b₁ ≠ b₂ →
      ∀ i ∈ ℬ b₁, ∀ j ∈ ℬ b₂, A i j = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : I → ℝ, ∃ vB : ∀ b : κ, ℬ b → ℝ,
      (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ vB b) = v ∧
        (∑ b : κ, dotProduct (vB b) (blockSubmatrix A (ℬ b) *ᵥ vB b)) ≤
          C₀ * dotProduct v (A *ᵥ v))
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let κ_cond := C₀ * (N_c : ℝ)
    let q := (Real.sqrt κ_cond - 1) / (Real.sqrt κ_cond + 1)
    A.energyNorm (pcgIterate A (blockSchwarzPrecond A ℬ) b x₀ k - x_star) ≤
      2 * q ^ k * A.energyNorm (x₀ - x_star) := by
  have hμL : C₀⁻¹ ≤ (N_c : ℝ) := inv_le_card_colors hA hcov color horth hC₀ hstab
  have hray : ∀ w : EuclideanSpace ℝ I,
      C₀⁻¹ * RCLike.re ⟪w, (blockSchwarzPrecond A ℬ)⁻¹.toEuclideanLin w⟫_ℝ ≤
        RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, A.toEuclideanLin w⟫_ℝ ≤
        (N_c : ℝ) * RCLike.re ⟪w, (blockSchwarzPrecond A ℬ)⁻¹.toEuclideanLin w⟫_ℝ := by
    intro w
    rw [dotProduct_toLp_toEuclideanLin, dotProduct_toLp_toEuclideanLin]
    exact rayleigh_equiv_blockSchwarzPrecond_of_coloring hA hcov color horth hC₀ hstab w.ofLp
  have hpcg := energyNorm_pcgIterate_sub_le_chebyshev hA
    (posDef_blockSchwarzPrecond hA hcov) (inv_pos.mpr hC₀) hμL hray b x₀ k
  simpa only [div_inv_eq_mul, mul_comm C₀ (N_c : ℝ)] using hpcg

end ColoringAndPCG

/-! ### 3. Unbounded Overlap Rayleigh-Quotient Blowup -/

section OverlapDefs

variable {I κ : Type*} [DecidableEq I] [Fintype κ]

/-- The finite set of blocks `b : κ` containing basis index `k : I`. -/
def overlapBlocks (k : I) (ℬ : κ → Finset I) : Finset κ := Finset.univ.filter fun b ↦ k ∈ ℬ b

/-- Definitional expansion of `overlapBlocks`. -/
theorem overlapBlocks_def (k : I) (ℬ : κ → Finset I) :
    overlapBlocks k ℬ = Finset.univ.filter fun b ↦ k ∈ ℬ b := by rfl

/-- Membership characterization for `overlapBlocks`. -/
@[simp, grind =] theorem mem_overlapBlocks_iff {k : I} {ℬ : κ → Finset I} {b : κ} :
    b ∈ overlapBlocks k ℬ ↔ k ∈ ℬ b := by simp [overlapBlocks_def]

/-- Under block covering `hcov`, every index `k` belongs to at least one block. -/
theorem overlapBlocks_nonempty_of_cov {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b)
    (k : I) : (overlapBlocks k ℬ).Nonempty :=
  let ⟨b, hb⟩ := hcov k; ⟨b, mem_overlapBlocks_iff.mpr hb⟩

/-- Under block covering `hcov`, the overlap multiplicity `(overlapBlocks k ℬ).card` is
strictly positive. -/
theorem card_overlapBlocks_pos_of_cov {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b)
    (k : I) : 0 < (overlapBlocks k ℬ).card :=
  (overlapBlocks_nonempty_of_cov hcov k).card_pos

/-- Uniform `1 / n` block decomposition of unit vector `e_k = Pi.single k 1` across the
`n = (overlapBlocks k ℬ).card` blocks containing `k` (zero elsewhere). -/
noncomputable def overlapTestDecomp (k : I) (ℬ : κ → Finset I) (b : κ) : ℬ b → ℝ :=
  if hk : k ∈ ℬ b then
    (1 / ((overlapBlocks k ℬ).card : ℝ)) • Pi.single (⟨k, hk⟩ : ℬ b) (1 : ℝ)
  else 0

/-- Definitional expansion of `overlapTestDecomp`. -/
theorem overlapTestDecomp_def (k : I) (ℬ : κ → Finset I) (b : κ) :
    overlapTestDecomp k ℬ b =
      if hk : k ∈ ℬ b then
        (1 / ((overlapBlocks k ℬ).card : ℝ)) • Pi.single (⟨k, hk⟩ : ℬ b) (1 : ℝ)
      else 0 := by rfl

/-- Evaluation of `overlapTestDecomp k ℬ b` on a block `b` containing `k`. -/
theorem overlapTestDecomp_of_mem {k : I} {ℬ : κ → Finset I} {b : κ} (hk : k ∈ ℬ b) :
    overlapTestDecomp k ℬ b =
      (1 / ((overlapBlocks k ℬ).card : ℝ)) • Pi.single (⟨k, hk⟩ : ℬ b) (1 : ℝ) := by
  simp [overlapTestDecomp_def, hk]

/-- Evaluation of `overlapTestDecomp k ℬ b` on a block `b` not containing `k`. -/
theorem overlapTestDecomp_of_notMem {k : I} {ℬ : κ → Finset I} {b : κ} (hk : k ∉ ℬ b) :
    overlapTestDecomp k ℬ b = 0 := by simp [overlapTestDecomp_def, hk]

/-- Prolonging and summing `overlapTestDecomp k ℬ` recovers `Pi.single k (1 : ℝ)` whenever `k`
is covered by at least one block. -/
theorem sum_overlapTestDecomp {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    (∑ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ overlapTestDecomp k ℬ b) = Pi.single k (1 : ℝ) := by
  classical
  have hn : ((overlapBlocks k ℬ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_overlapBlocks_pos_of_cov hcov k).ne'
  have hterm : ∀ b : κ, (blockRestrict (ℬ b))ᵀ *ᵥ overlapTestDecomp k ℬ b =
      if b ∈ overlapBlocks k ℬ then
        (1 / ((overlapBlocks k ℬ).card : ℝ)) • Pi.single k (1 : ℝ) else 0 := fun b ↦ by
    by_cases hk : k ∈ ℬ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (mem_overlapBlocks_iff.mpr hk)).elim),
        overlapTestDecomp_of_mem hk, Matrix.mulVec_smul,
        transpose_blockRestrict_mulVec_single (ℬ b) hk]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk (mem_overlapBlocks_iff.mp h)).elim),
        overlapTestDecomp_of_notMem hk, Matrix.mulVec_zero]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, mul_inv_cancel₀ hn, one_smul]

end OverlapDefs

section OverlapSpectral

variable {I κ : Type*} [Fintype I] [DecidableEq I] [Fintype κ]

/-- Exact local energy of `overlapTestDecomp k ℬ`: `A k k / n`. -/
theorem energy_overlapTestDecomp (A : Matrix I I ℝ) {ℬ : κ → Finset I}
    (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    (∑ b : κ, dotProduct (overlapTestDecomp k ℬ b)
        (blockSubmatrix A (ℬ b) *ᵥ overlapTestDecomp k ℬ b)) =
      A k k / ((overlapBlocks k ℬ).card : ℝ) := by
  classical
  have hn : ((overlapBlocks k ℬ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_overlapBlocks_pos_of_cov hcov k).ne'
  have hterm : ∀ b : κ, dotProduct (overlapTestDecomp k ℬ b)
        (blockSubmatrix A (ℬ b) *ᵥ overlapTestDecomp k ℬ b) =
      if b ∈ overlapBlocks k ℬ then
        (1 / ((overlapBlocks k ℬ).card : ℝ)) ^ 2 * A k k else 0 := fun b ↦ by
    by_cases hk : k ∈ ℬ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (mem_overlapBlocks_iff.mpr hk)).elim),
        overlapTestDecomp_of_mem hk, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, Matrix.mulVec_single]
      simp only [dotProduct, Matrix.col_apply, Pi.smul_apply, MulOpposite.op_one, one_smul,
        blockSubmatrix_apply]
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, one_mul]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk (mem_overlapBlocks_iff.mp h)).elim),
        overlapTestDecomp_of_notMem hk, zero_dotProduct]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hn]

/-- **Rayleigh-quotient upper bound for `S⁻¹` under overlap (`preconditioning.tex:71`)**:
`e_k ⬝ᵥ S⁻¹ e_k ≤ A_{kk} / n`. -/
theorem dotProduct_single_inv_blockSchwarzPrecond_le {A : Matrix I I ℝ} (hA : A.PosDef)
    {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    dotProduct (Pi.single k (1 : ℝ)) ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ Pi.single k (1 : ℝ)) ≤
      A k k / ((overlapBlocks k ℬ).card : ℝ) :=
  (additiveSchwarzLemma_isLeast hA hcov (Pi.single k (1 : ℝ))).2
    ⟨overlapTestDecomp k ℬ, sum_overlapTestDecomp hcov k, (energy_overlapTestDecomp A hcov k).symm⟩

/-- `λ_min(S⁻¹) ≤ A_{kk} / n` for every basis index `k` appearing in `n` blocks. -/
theorem minEigenvalue_inv_blockSchwarzPrecond_le_diag_div_overlap {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    (posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue ≤
      A k k / ((overlapBlocks k ℬ).card : ℝ) := by
  have hunit :=
    PaperLib.Matrix.mem_unitDotSphere_iff.mp (PaperLib.Matrix.single_one_mem_unitDotSphere k)
  have hmin :=
    (posDef_blockSchwarzPrecond hA hcov).inv.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le
      (Pi.single k (1 : ℝ))
  rw [hunit, mul_one] at hmin
  exact hmin.trans (dotProduct_single_inv_blockSchwarzPrecond_le hA hcov k)

/-- **Large eigenvalue of `S` under overlap**: `n / A_{kk} ≤ λ_max(S)`. -/
theorem overlap_div_diag_le_maxEigenvalue_blockSchwarzPrecond {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    ((overlapBlocks k ℬ).card : ℝ) / A k k ≤
      (posDef_blockSchwarzPrecond hA hcov).isHermitian.isSymm.maxEigenvalue := by
  have : Nonempty I := ⟨k⟩; let S := blockSchwarzPrecond A ℬ
  have hS : S.PosDef := posDef_blockSchwarzPrecond hA hcov
  obtain ⟨v, hv1, heig⟩ := hS.inv.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hμ_pos : 0 < hS.inv.isHermitian.isSymm.minEigenvalue := hS.inv.isSymm_minEigenvalue_pos
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have heig_S : S *ᵥ v = (hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ • v := by
    have h1 : S *ᵥ (S⁻¹ *ᵥ v) = S *ᵥ (hS.inv.isHermitian.isSymm.minEigenvalue • v) :=
      congrArg (S *ᵥ ·) heig
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    calc S *ᵥ v = ((hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ *
            hS.inv.isHermitian.isSymm.minEigenvalue) • (S *ᵥ v) := by
          rw [inv_mul_cancel₀ hμ_pos.ne', one_smul]
      _ = (hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ •
            (hS.inv.isHermitian.isSymm.minEigenvalue • (S *ᵥ v)) := (smul_smul _ _ _).symm
      _ = (hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ • v := by rw [← h1]
  have hle_max : (hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ ≤
      hS.isHermitian.isSymm.maxEigenvalue :=
    (hS.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig_S).2
  have hAkk_pos : 0 < A k k := hA.diag_pos (i := k)
  have hn_pos : (0 : ℝ) < (overlapBlocks k ℬ).card := by
    exact_mod_cast card_overlapBlocks_pos_of_cov hcov k
  have hinv_ge : ((overlapBlocks k ℬ).card : ℝ) / A k k ≤
      (hS.inv.isHermitian.isSymm.minEigenvalue)⁻¹ := by
    rw [← one_div, le_div_iff₀ hμ_pos, div_mul_eq_mul_div, div_le_one hAkk_pos, mul_comm]
    exact (le_div_iff₀ hn_pos).mp
      (minEigenvalue_inv_blockSchwarzPrecond_le_diag_div_overlap hA hcov k)
  exact hinv_ge.trans hle_max

/-- **Preconditioned system overlap blowup**: `n ≤ λ_max(S^{1/2} A S^{1/2})` whenever index `k`
belongs to `n = (overlapBlocks k ℬ).card` blocks. -/
theorem overlap_le_maxEigenvalue_pcgPrecondMatrix_blockSchwarz {A : Matrix I I ℝ}
    (hA : A.PosDef) {ℬ : κ → Finset I} (hcov : ∀ i : I, ∃ b : κ, i ∈ ℬ b) (k : I) :
    ((overlapBlocks k ℬ).card : ℝ) ≤
      (posDef_pcgPrecondMatrix hA
        (posDef_blockSchwarzPrecond hA hcov)).isHermitian.isSymm.maxEigenvalue := by
  have : Nonempty I := ⟨k⟩; let S := blockSchwarzPrecond A ℬ
  have hS : S.PosDef := posDef_blockSchwarzPrecond hA hcov; let R := CFC.sqrt S
  have hR_det : IsUnit R.det := by
    rw [hS.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne'.isUnit
  have hR_tr : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hRinv_tr : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_tr]
  have hS_eq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hSinv_eq : R⁻¹ * R⁻¹ = S⁻¹ := (Matrix.inv_eq_right_inv (A := S) <| by
    rw [← hS_eq, show (R * R) * (R⁻¹ * R⁻¹) = R * ((R * R⁻¹) * R⁻¹) by
      simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv R hR_det, Matrix.one_mul,
      Matrix.mul_nonsing_inv R hR_det]).symm
  let ek : I → ℝ := Pi.single k (1 : ℝ); let v : I → ℝ := R⁻¹ *ᵥ ek
  have hv_norm : dotProduct v v = dotProduct ek (S⁻¹ *ᵥ ek) := by
    rw [dotProduct_mulVec_left, hRinv_tr, Matrix.mulVec_mulVec, hSinv_eq]
  have hv_ray : dotProduct v (pcgPrecondMatrix A S *ᵥ v) = dotProduct ek (A *ᵥ ek) := by
    rw [pcgPrecondMatrix_def, dotProduct_mulVec_left, hRinv_tr, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have hmul : R⁻¹ * (R * A * R) * R⁻¹ = (R⁻¹ * R) * A * (R * R⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul, Matrix.mul_nonsing_inv R hR_det,
      Matrix.mul_one]
  have hmax :=
    (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
  have hmax_nonneg : 0 ≤ (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue :=
    (posDef_pcgPrecondMatrix hA hS).maxEigenvalue_pos.le
  have h1 : A k k ≤
      (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue *
        (A k k / ((overlapBlocks k ℬ).card : ℝ)) := by
    calc A k k = dotProduct ek (A *ᵥ ek) := by simp [ek, Matrix.mulVec_single]
      _ = dotProduct v (pcgPrecondMatrix A S *ᵥ v) := hv_ray.symm
      _ ≤ (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue * dotProduct v v := hmax
      _ ≤ (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue *
            (A k k / ((overlapBlocks k ℬ).card : ℝ)) := by
          rw [hv_norm]; exact mul_le_mul_of_nonneg_left
            (dotProduct_single_inv_blockSchwarzPrecond_le hA hcov k) hmax_nonneg
  have hAkk_pos : 0 < A k k := hA.diag_pos (i := k)
  have hn_pos : (0 : ℝ) < (overlapBlocks k ℬ).card := by
    exact_mod_cast card_overlapBlocks_pos_of_cov hcov k
  rw [mul_div_assoc', le_div_iff₀ hn_pos, mul_comm (A k k) _] at h1
  exact le_of_mul_le_mul_right h1 hAkk_pos

/-! #### Tight Multi-DOF Overlap Blowup Witness -/

/-- `(n + 1) × (n + 1)` coupled star-patch SPD stiffness matrix (`A 0 0 = n + 1`,
`A 0 j.succ = A j.succ 0 = -1`, `A i.succ j.succ = δ_{ij}`). -/
@[expose] noncomputable def starPatchMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases ((n : ℝ) + 1) (fun _ ↦ -1) j)
    (fun i' ↦ Fin.cases (-1) (fun j' ↦ if i' = j' then 1 else 0) j) i

/-- Overlapping `2`-DOF star-patch blocks `ℬ b = {0, b.succ}` for `b : Fin n`. -/
@[expose] noncomputable def starPatchBlocks (n : ℕ) (b : Fin n) : Finset (Fin (n + 1)) :=
  {0, b.succ}

private lemma dotProduct_mulVec_starPatchMatrix (n : ℕ) (v : Fin (n + 1) → ℝ) :
    dotProduct v (starPatchMatrix n *ᵥ v) = (v 0) ^ 2 + ∑ j : Fin n, (v 0 - v j.succ) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, starPatchMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, neg_mul, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add, add_mul,
    mul_neg]
  simp_rw [← sq, mul_comm _ (v 0), ← Finset.mul_sum]; ring

/-- Positive definiteness of the `(n + 1) × (n + 1)` star-patch stiffness matrix. -/
theorem posDef_starPatchMatrix (n : ℕ) : (starPatchMatrix n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; rw [Matrix.transpose_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp [starPatchMatrix, eq_comm])
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_starPatchMatrix]
  by_cases hv0 : v 0 = 0
  · obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (hvi hv0).elim
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, by simpa [hv0] using sq_pos_of_ne_zero hvi⟩)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma blockSubmatrix_starPatch_inv (n : ℕ) (hn : 1 ≤ n) (b : Fin n) :
    (blockSubmatrix (starPatchMatrix n) (starPatchBlocks n b))⁻¹ =
      Matrix.of fun u w : starPatchBlocks n b ↦
        if u.1 ≠ 0 ∧ w.1 ≠ 0 then ((n : ℝ) + 1) / (n : ℝ) else (n : ℝ)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let p0 : starPatchBlocks n b := ⟨0, by simp [starPatchBlocks]⟩
  let pb : starPatchBlocks n b := ⟨b.succ, by simp [starPatchBlocks]⟩
  let e : Fin 2 ≃ starPatchBlocks n b :=
    { toFun := fun k ↦ if k = 0 then p0 else pb
      invFun := fun z ↦ if z.1 = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [p0, pb, Fin.succ_ne_zero]
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases (by simpa [starPatchBlocks] using hz : z = 0 ∨ z = b.succ) with rfl | rfl <;>
          simp [p0, pb, Fin.succ_ne_zero] }
  have hp_ne : p0 ≠ pb := fun h ↦ Fin.succ_ne_zero b (congr_arg Subtype.val h).symm
  have hmem : ∀ z : starPatchBlocks n b, z = p0 ∨ z = pb := fun z ↦
    (by simpa [starPatchBlocks] using z.2 : z.1 = 0 ∨ z.1 = b.succ).imp Subtype.ext Subtype.ext
  refine Matrix.inv_eq_right_inv ?_; ext u w
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk, reduceIte, Fin.one_eq_zero_iff, blockSubmatrix_apply,
    Matrix.of_apply]
  rcases hmem u with rfl | rfl <;> rcases hmem w with rfl | rfl <;>
    simp [p0, pb, hp_ne, hp_ne.symm, starPatchMatrix, Fin.succ_ne_zero] <;>
    field_simp [hn_ne] <;> ring

private lemma starPatch_precond_mulVec_apply (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → ℝ) :
    (blockSchwarzPrecond (starPatchMatrix n) (starPatchBlocks n) *ᵥ y) 0 =
        y 0 + (∑ j : Fin n, y j.succ) / n ∧ ∀ j : Fin n,
      (blockSchwarzPrecond (starPatchMatrix n) (starPatchBlocks n) *ᵥ y) j.succ =
        y 0 / n + ((n : ℝ) + 1) / n * y j.succ := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hS : ∀ i j : Fin (n + 1), blockSchwarzPrecond (starPatchMatrix n) (starPatchBlocks n) i j =
      Fin.cases (Fin.cases 1 (fun _ ↦ (n : ℝ)⁻¹) j) (fun i' ↦
        Fin.cases (n : ℝ)⁻¹ (fun j' ↦ if i' = j' then ((n : ℝ) + 1) / n else 0) j) i := by
    intro i j; rw [blockSchwarzPrecond_eq_sum, Matrix.sum_apply]
    have hterm : ∀ b : Fin n, (((blockRestrict (starPatchBlocks n b))ᵀ *
          (blockSubmatrix (starPatchMatrix n) (starPatchBlocks n b))⁻¹ *
          blockRestrict (starPatchBlocks n b)) i j) =
        if i ∈ starPatchBlocks n b ∧ j ∈ starPatchBlocks n b then
          if i ≠ 0 ∧ j ≠ 0 then ((n : ℝ) + 1) / (n : ℝ) else (n : ℝ)⁻¹ else 0 := fun b ↦ by
      rw [transpose_blockRestrict_mul_apply]
      by_cases hi : i ∈ starPatchBlocks n b <;> by_cases hj : j ∈ starPatchBlocks n b <;>
        simp [hi, hj, blockSubmatrix_starPatch_inv n hn b]
    have hmem_s : ∀ (k b : Fin n), k.succ ∈ starPatchBlocks n b ↔ b = k := fun k b ↦ by
      simp [starPatchBlocks, Fin.succ_ne_zero, eq_comm]
    simp_rw [hterm]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [starPatchBlocks, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]
    · rw [Finset.sum_eq_single j' (fun b _ hb ↦ by simp [hmem_s, hb]) (by simp)]
      simp [starPatchBlocks, Fin.succ_ne_zero]
    · rw [Finset.sum_eq_single i' (fun b _ hb ↦ by simp [hmem_s, hb]) (by simp)]
      simp [starPatchBlocks, Fin.succ_ne_zero]
    · by_cases hij : i' = j'
      · subst hij; rw [Finset.sum_eq_single i' (fun b _ hb ↦ by simp [hmem_s, hb]) (by simp)]
        simp [starPatchBlocks, Fin.succ_ne_zero]
      · simp [hmem_s, hij, show ∀ b : Fin n, ¬(b = i' ∧ b = j') from
          fun b h ↦ hij (h.1.symm.trans h.2)]
  refine ⟨?_, fun j ↦ ?_⟩ <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hS,
    Fin.cases_zero, Fin.cases_succ, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  · rw [← Finset.mul_sum, div_eq_inv_mul]
  · ring

private lemma starPatch_precond_rayleigh_diff (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → ℝ) :
    let S := blockSchwarzPrecond (starPatchMatrix n) (starPatchBlocks n)
    let a : ℝ := y 0; let s : ℝ := ∑ j : Fin n, y j.succ; let q : ℝ := ∑ j : Fin n, (y j.succ) ^ 2
    (n : ℝ) * dotProduct y (S *ᵥ y) - dotProduct (S *ᵥ y) (starPatchMatrix n *ᵥ (S *ᵥ y)) =
      (((n : ℝ) - 1) / n) * (a + ((n : ℝ) + 1) * (s / n)) ^ 2 +
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 - n - 1) / (n : ℝ) ^ 2) * (q - s ^ 2 / n) := by
  intro S a s q; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  obtain ⟨hSy0, hSy_succ⟩ := starPatch_precond_mulVec_apply n hn y
  have hySy : dotProduct y (S *ᵥ y) = a ^ 2 + 2 * a * s / n + ((n : ℝ) + 1) / n * q := by
    dsimp only [S]; rw [dotProduct, Fin.sum_univ_succ, hSy0]
    simp_rw [hSy_succ, mul_add, Finset.sum_add_distrib, mul_comm _ (y 0 / n), ← Finset.mul_sum,
      mul_left_comm (y _), ← sq, ← Finset.mul_sum]; dsimp only [a, s, q]; ring
  have hdiff_sq : ∑ j : Fin n, ((S *ᵥ y) 0 - (S *ᵥ y) j.succ) ^ 2 =
      (n : ℝ) * ((n - 1 : ℝ) * a / n + s / n) ^ 2 -
        2 * ((n - 1 : ℝ) * a / n + s / n) * ((n + 1 : ℝ) / n * s) +
        ((n + 1 : ℝ) / n) ^ 2 * q := by
    have hsub : ∀ j : Fin n, (S *ᵥ y) 0 - (S *ᵥ y) j.succ =
        ((n - 1 : ℝ) * a / n + s / n) - ((n : ℝ) + 1) / n * y j.succ := fun j ↦ by
      dsimp only [S, a, s]; rw [hSy0, hSy_succ]; field_simp [hn_ne]; ring
    simp_rw [hsub, sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]; rfl
  rw [dotProduct_mulVec_starPatchMatrix, hdiff_sq, hSy0, hySy]
  dsimp only [a, s, q]; field_simp [hn_ne]; ring

/-- **Tight multi-DOF witness for overlap blowup**: for every `n ≥ 1`, on the `(n + 1)`-DOF
star patch (`I = Fin (n + 1)`) with coupled SPD stiffness matrix
`A 0 0 = n + 1`, `A 0 j.succ = A j.succ 0 = -1`, `A i.succ j.succ = δ_{ij}` and `n` distinct
overlapping blocks `ℬ b = {0, b.succ}`, we have `A 0 ⟨1, ...⟩ ≠ 0`, distinct blocks,
`(overlapBlocks 0 ℬ).card = n`, `e₀ ⬝ᵥ S⁻¹ *ᵥ e₀ = (n + 1) / n = A 0 0 / n`, and
`λ_max(S^{1/2} A S^{1/2}) = n`. -/
theorem exists_overlap_blowup_tight_witness {n : ℕ} (hn : 1 ≤ n) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := starPatchMatrix n
    let ℬ : Fin n → Finset (Fin (n + 1)) := starPatchBlocks n
    have hA : A.PosDef := posDef_starPatchMatrix n
    have hcov : ∀ i : Fin (n + 1), ∃ b : Fin n, i ∈ ℬ b :=
      Fin.cases ⟨⟨0, hn⟩, Finset.mem_insert_self _ _⟩
        (fun b ↦ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    A 0 ⟨1, Nat.succ_lt_succ hn⟩ ≠ 0 ∧ (∀ b₁ b₂ : Fin n, b₁ ≠ b₂ → ℬ b₁ ≠ ℬ b₂) ∧
      (overlapBlocks (0 : Fin (n + 1)) ℬ).card = n ∧
      dotProduct (Pi.single (0 : Fin (n + 1)) (1 : ℝ))
          ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ Pi.single (0 : Fin (n + 1)) (1 : ℝ)) =
        A 0 0 / (n : ℝ) ∧
      (posDef_pcgPrecondMatrix hA
        (posDef_blockSchwarzPrecond hA hcov)).isHermitian.isSymm.maxEigenvalue = (n : ℝ) := by
  intro A ℬ hA hcov; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcoup : A 0 ⟨1, Nat.succ_lt_succ hn⟩ ≠ 0 := by
    change starPatchMatrix n 0 (⟨0, hn⟩ : Fin n).succ ≠ 0; simp [starPatchMatrix]
  have hdist : ∀ b₁ b₂ : Fin n, b₁ ≠ b₂ → ℬ b₁ ≠ ℬ b₂ := fun b₁ b₂ hne hEq ↦ by
    have hb₁ : b₁.succ ∈ ℬ b₂ := by rw [← hEq]; exact Finset.mem_insert_of_mem (by simp)
    simp only [ℬ, starPatchBlocks, Finset.mem_insert, Finset.mem_singleton] at hb₁
    exact hne (hb₁.elim (fun h0 ↦ (Fin.succ_ne_zero b₁ h0).elim) Fin.succ_inj.mp)
  have hcard : (overlapBlocks (0 : Fin (n + 1)) ℬ).card = n := by
    simp [overlapBlocks_def, ℬ, starPatchBlocks]
  have hS : (blockSchwarzPrecond A ℬ).PosDef := posDef_blockSchwarzPrecond hA hcov
  have hS_det : IsUnit (blockSchwarzPrecond A ℬ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  let x₀ : Fin (n + 1) → ℝ := Fin.cases (((n : ℝ) + 1) / n) (fun _ ↦ -(n : ℝ)⁻¹)
  have hSx₀ : blockSchwarzPrecond A ℬ *ᵥ x₀ = Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
    obtain ⟨h0, hs⟩ := starPatch_precond_mulVec_apply n hn x₀; ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [show blockSchwarzPrecond A ℬ = blockSchwarzPrecond _ _ from rfl, h0]
      simp only [x₀, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Pi.single_eq_same]; field_simp [hn_ne]; ring
    · rw [show blockSchwarzPrecond A ℬ = blockSchwarzPrecond _ _ from rfl, hs j]
      simp only [x₀, Fin.cases_zero, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      field_simp [hn_ne]; ring
  have hray : dotProduct (Pi.single (0 : Fin (n + 1)) (1 : ℝ))
      ((blockSchwarzPrecond A ℬ)⁻¹ *ᵥ Pi.single (0 : Fin (n + 1)) (1 : ℝ)) = A 0 0 / (n : ℝ) := by
    nth_rw 2 [← hSx₀]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_succ, x₀, A, starPatchMatrix]
  have hlower : (n : ℝ) ≤
      (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue := by
    simpa only [hcard] using
      overlap_le_maxEigenvalue_pcgPrecondMatrix_blockSchwarz hA hcov (0 : Fin (n + 1))
  have hupper :
      (posDef_pcgPrecondMatrix hA hS).isHermitian.isSymm.maxEigenvalue ≤ (n : ℝ) := by
    let S := blockSchwarzPrecond A ℬ; let R := CFC.sqrt S
    have hR_det : IsUnit R.det := by
      rw [hS.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS.posSemidef.det_nonneg]
      exact (Real.sqrt_pos.mpr hS.det_pos).ne'.isUnit
    have hR_tr : Rᵀ = R := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hS_eq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    refine Matrix.IsSymm.maxEigenvalue_le_of_forall_le_dotProduct _ fun c ↦ ?_
    let y : Fin (n + 1) → ℝ := R⁻¹ *ᵥ c
    have hc_eq : c = R *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR_det, Matrix.one_mulVec]
    have hcc : dotProduct c c = dotProduct y (S *ᵥ y) := by
      rw [hc_eq, dotProduct_mulVec_left, hR_tr, Matrix.mulVec_mulVec, hS_eq]
    have hcPc : dotProduct c (pcgPrecondMatrix A S *ᵥ c) =
        dotProduct (S *ᵥ y) (A *ᵥ (S *ᵥ y)) := by
      rw [pcgPrecondMatrix_def]; change dotProduct c ((R * A * R) *ᵥ c) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_right, hR_tr, hc_eq,
        Matrix.mulVec_mulVec, hS_eq]
    rw [hcc, hcPc]
    have hcs : (∑ j : Fin n, y j.succ) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (y j.succ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ y j.succ)
    have hq_sub : 0 ≤ (∑ j : Fin n, (y j.succ) ^ 2) - (∑ j : Fin n, y j.succ) ^ 2 / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using hcs))
    have hnonneg_diff :
        0 ≤ (n : ℝ) * dotProduct y (S *ᵥ y) - dotProduct (S *ᵥ y) (A *ᵥ (S *ᵥ y)) := by
      rw [show S = blockSchwarzPrecond _ _ from rfl, show A = starPatchMatrix n from rfl,
        starPatch_precond_rayleigh_diff n hn y]
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · simp
      · have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hpoly : 0 ≤ (n : ℝ) ^ 2 - n - 1 := by nlinarith
        exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hn_pos.le) (sq_nonneg _))
          (mul_nonneg (div_nonneg (mul_nonneg (by linarith) hpoly) (sq_nonneg _)) hq_sub)
    linarith
  exact ⟨hcoup, hdist, hcard, hray, le_antisymm hupper hlower⟩

end OverlapSpectral

end Papers.arxiv_1809_00828
