module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 2x2 Structure Tensor Spectral Decomposition and Algebraic Representation

This module formalizes Section 2.3 and Appendix A Part (i) of Tovey et al. (`arXiv:1804.09991v2`):

1. **Spectral decomposition of real symmetric `2 × 2` matrices (`symmTrace`, `symmCoherence`,
   `symmEigenval₁`, `symmEigenval₂`, `symmEigenvec₁`, `symmEigenvec₂`)**:
   explicit eigenvalues `λ₁ ≥ λ₂` with `Σ = λ₁ + λ₂ = tr(M)` (energy) and `Δ = λ₁ - λ₂`
   (coherence), orthonormal eigenvectors `e₁, e₂ ∈ EuclideanSpace ℝ (Fin 2)` using both charts of
   Appendix A, the spectral identity `M = λ₁ e₁ e₁ᵀ + λ₂ e₂ e₂ᵀ`, and the Appendix A
   eigenvector discontinuity witness `M(t) = diag(1 - t, t)` at `t = 1/2`.
2. **Directional diffusion tensor (`directionTensor`) and canonical algebraic representation**:
   `A(c₁, c₂, M) = c₁(Δ, Σ) e₁ e₁ᵀ + c₂(Δ, Σ) e₂ e₂ᵀ` is basis-independent at `Δ = 0` iff
   `c₁(0, Σ) = c₂(0, Σ)` (Appendix A Part (i)), and satisfies the global identity
   `A(c₁, c₂, M) = ((c₁(Δ, Σ) + c₂(Δ, Σ)) / 2) • I + ((c₁(Δ, Σ) - c₂(Δ, Σ)) / Δ) • (M - (Σ/2) I)`
   for every symmetric `2 × 2` matrix `M`.

## Main declarations

* `Papers.arxiv_1804_09991.symmTrace`, `Papers.arxiv_1804_09991.symmCoherence`,
  `Papers.arxiv_1804_09991.symmEigenval₁`, `Papers.arxiv_1804_09991.symmEigenval₂`,
  `Papers.arxiv_1804_09991.symmEigenvec₁`, `Papers.arxiv_1804_09991.symmEigenvec₂`,
  `Papers.arxiv_1804_09991.symmEigenvec₂_def`
* `Papers.arxiv_1804_09991.spectral_decomp_of_isSymm`
* `Papers.arxiv_1804_09991.discontinuousEigenvecFamily`,
  `Papers.arxiv_1804_09991.not_continuousAt_symmEigenvec₁_discontinuousEigenvecFamily`
* `Papers.arxiv_1804_09991.directionTensor`,
  `Papers.arxiv_1804_09991.directionTensor_eq_smul_one_of_coherence_eq_zero`,
  `Papers.arxiv_1804_09991.directionTensor_eq_algebraic`
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Spectral Decomposition of Symmetric 2x2 Matrices -/

section Spectral2x2

/-- Energy `Σ(M) = M₀₀ + M₁₁ = tr(M)` of a `2 × 2` real matrix. -/
def symmTrace (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 + M 1 1

theorem symmTrace_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmTrace M = M 0 0 + M 1 1 := rfl

/-- Squared coherence `Δ(M)² = (M₀₀ - M₁₁)² + 4 M₀₁²`. -/
def symmCoherenceSq (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2

theorem symmCoherenceSq_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmCoherenceSq M = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 := rfl

/-- Coherence `Δ(M) = λ₁(M) - λ₂(M) = √((M₀₀ - M₁₁)² + 4 M₀₁²) ≥ 0`. -/
noncomputable def symmCoherence (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (symmCoherenceSq M)

theorem symmCoherence_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmCoherence M = Real.sqrt (symmCoherenceSq M) := rfl

/-- Principal eigenvalue `λ₁(M) = (Σ(M) + Δ(M)) / 2`. -/
noncomputable def symmEigenval₁ (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (symmTrace M + symmCoherence M) / 2

/-- Secondary eigenvalue `λ₂(M) = (Σ(M) - Δ(M)) / 2`. -/
noncomputable def symmEigenval₂ (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (symmTrace M - symmCoherence M) / 2

lemma symmCoherenceSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ symmCoherenceSq M := by
  dsimp [symmCoherenceSq]
  positivity

theorem symmCoherence_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ symmCoherence M :=
  Real.sqrt_nonneg _

@[simp]
theorem symmCoherence_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmCoherence M ^ 2 = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 :=
  Real.sq_sqrt (symmCoherenceSq_nonneg M)

@[simp]
theorem symmEigenval₁_add_symmEigenval₂ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmEigenval₁ M + symmEigenval₂ M = symmTrace M := by
  dsimp [symmEigenval₁, symmEigenval₂]
  ring

@[simp]
theorem symmEigenval₁_sub_symmEigenval₂ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmEigenval₁ M - symmEigenval₂ M = symmCoherence M := by
  dsimp [symmEigenval₁, symmEigenval₂]
  ring

theorem symmEigenval₂_le_symmEigenval₁ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmEigenval₂ M ≤ symmEigenval₁ M := by
  dsimp [symmEigenval₁, symmEigenval₂]
  linarith [symmCoherence_nonneg M]

theorem symmTrace_nonneg_of_diag_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) : 0 ≤ symmTrace M := by
  dsimp [symmTrace]
  linarith

theorem symmEigenval₂_nonneg_of_posSemidef {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : M 0 1 ^ 2 ≤ M 0 0 * M 1 1) :
    0 ≤ symmEigenval₂ M := by
  dsimp [symmEigenval₂, symmTrace]
  suffices h : symmCoherence M ≤ M 0 0 + M 1 1 by linarith
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  dsimp [symmCoherenceSq]
  nlinarith

/-- `symmCoherence M = 0` iff `M 0 0 = M 1 1` and `M 0 1 = 0`. -/
theorem symmCoherence_eq_zero_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    symmCoherence M = 0 ↔ M 0 0 = M 1 1 ∧ M 0 1 = 0 := by
  rw [symmCoherence, Real.sqrt_eq_zero (symmCoherenceSq_nonneg M)]
  dsimp [symmCoherenceSq]
  constructor
  · intro h
    have h1 : (M 0 0 - M 1 1) ^ 2 = 0 := by nlinarith [sq_nonneg (M 0 1)]
    have h2 : M 0 1 ^ 2 = 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1)]
    exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 h1), sq_eq_zero_iff.1 h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Rank-one outer product `v vᵀ` in `Matrix (Fin 2) (Fin 2) ℝ` for
`v : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vecOuter (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ v i * v j

@[simp]
theorem vecOuter_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    vecOuter v i j = v i * v j :=
  rfl

/-- Unnormalized first eigenvector candidate using the two charts of Appendix A so the
denominator never vanishes when `symmCoherence M ≠ 0`. -/
noncomputable def rawEigenvec₁ (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if symmCoherence M = 0 then
    !₂[1, 0]
  else if 0 ≤ M 0 0 - M 1 1 then
    !₂[symmCoherence M + (M 0 0 - M 1 1), 2 * M 0 1]
  else
    !₂[2 * M 0 1, symmCoherence M - (M 0 0 - M 1 1)]

/-- Normalized principal unit eigenvector `e₁(M)` corresponding to `λ₁(M)`. -/
noncomputable def symmEigenvec₁ (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ‖rawEigenvec₁ M‖⁻¹ • rawEigenvec₁ M

/-- Normalized secondary unit eigenvector `e₂(M) = (-e₁(M)₁, e₁(M)₀)` corresponding to `λ₂(M)`. -/
noncomputable def symmEigenvec₂ (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-symmEigenvec₁ M 1, symmEigenvec₁ M 0]

/-- Definitional unfolding of `symmEigenvec₂`. -/
theorem symmEigenvec₂_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmEigenvec₂ M = !₂[-symmEigenvec₁ M 1, symmEigenvec₁ M 0] := rfl

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma rawEigenvec₁_ne_zero (M : Matrix (Fin 2) (Fin 2) ℝ) : rawEigenvec₁ M ≠ 0 := by
  dsimp [rawEigenvec₁]
  split_ifs with h0 hdiff
  · intro h
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0'
  · have hpos : 0 < symmCoherence M := lt_of_le_of_ne (symmCoherence_nonneg M) (Ne.symm h0)
    intro h
    have h0' : symmCoherence M + (M 0 0 - M 1 1) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    linarith
  · have hpos : 0 < symmCoherence M := lt_of_le_of_ne (symmCoherence_nonneg M) (Ne.symm h0)
    intro h
    have h1' : symmCoherence M - (M 0 0 - M 1 1) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    linarith

/-- `e₁(M)` has unit Euclidean norm. -/
theorem norm_symmEigenvec₁ (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖symmEigenvec₁ M‖ = 1 := by
  rw [symmEigenvec₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (rawEigenvec₁_ne_zero M))]

/-- `e₂(M)` has unit Euclidean norm. -/
theorem norm_symmEigenvec₂ (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖symmEigenvec₂ M‖ = 1 := by
  have h1 : ‖symmEigenvec₁ M‖ ^ 2 = 1 := by rw [norm_symmEigenvec₁]; norm_num
  have h2 : ‖symmEigenvec₂ M‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    rw [norm_sq_fin2] at h1
    simp only [symmEigenvec₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  nlinarith [norm_nonneg (symmEigenvec₂ M)]

/-- `e₁(M)` and `e₂(M)` are orthogonal. -/
theorem inner_symmEigenvec₁_symmEigenvec₂ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    inner ℝ (symmEigenvec₁ M) (symmEigenvec₂ M) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, symmEigenvec₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Completeness of the orthonormal frame: `e₁ e₁ᵀ + e₂ e₂ᵀ = I₂`. -/
theorem vecOuter_symmEigenvec_add (M : Matrix (Fin 2) (Fin 2) ℝ) :
    vecOuter (symmEigenvec₁ M) + vecOuter (symmEigenvec₂ M) = 1 := by
  have h1 : symmEigenvec₁ M 0 ^ 2 + symmEigenvec₁ M 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2, norm_symmEigenvec₁]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, vecOuter_apply, symmEigenvec₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] <;>
    linarith

private lemma rawEigenvec₁_outer_identity (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let v := rawEigenvec₁ M
    symmCoherence M * (v 0 ^ 2 - v 1 ^ 2) = (M 0 0 - M 1 1) * (v 0 ^ 2 + v 1 ^ 2) ∧
      symmCoherence M * (v 0 * v 1) = M 0 1 * (v 0 ^ 2 + v 1 ^ 2) := by
  dsimp only [rawEigenvec₁]
  have hΔsq : symmCoherence M ^ 2 = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 :=
    symmCoherence_sq M
  split_ifs with h0 hdiff
  · obtain ⟨h11, h01⟩ := symmCoherence_eq_zero_iff.1 h0
    simp [h0, h11, h01]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · linear_combination (symmCoherence M + (M 0 0 - M 1 1)) * hΔsq
    · linear_combination (M 0 1) * hΔsq
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · linear_combination ((M 0 0 - M 1 1) - symmCoherence M) * hΔsq
    · linear_combination (M 0 1) * hΔsq

/-- **Spectral decomposition of a real symmetric `2 × 2` matrix**:
`M = λ₁(M) e₁(M) e₁(M)ᵀ + λ₂(M) e₂(M) e₂(M)ᵀ`. -/
theorem spectral_decomp_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M = symmEigenval₁ M • vecOuter (symmEigenvec₁ M) +
      symmEigenval₂ M • vecOuter (symmEigenvec₂ M) := by
  have h10 : M 1 0 = M 0 1 := (hM.apply 1 0).symm
  have hnorm_sq : ‖rawEigenvec₁ M‖ ^ 2 = rawEigenvec₁ M 0 ^ 2 + rawEigenvec₁ M 1 ^ 2 :=
    norm_sq_fin2 _
  have hnorm_pos : 0 < ‖rawEigenvec₁ M‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (rawEigenvec₁_ne_zero M))
  have ⟨hid₁, hid₂⟩ := rawEigenvec₁_outer_identity M
  have he1_0 : symmEigenvec₁ M 0 = ‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 0 := rfl
  have he1_1 : symmEigenvec₁ M 1 = ‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 1 := rfl
  have houter₁ : symmCoherence M * (symmEigenvec₁ M 0 ^ 2 - symmEigenvec₁ M 1 ^ 2) =
      M 0 0 - M 1 1 := by
    rw [he1_0, he1_1]
    have hfac : symmCoherence M *
        ((‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 0) ^ 2 -
          (‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 1) ^ 2) =
        (‖rawEigenvec₁ M‖ ^ 2)⁻¹ *
          (symmCoherence M * (rawEigenvec₁ M 0 ^ 2 - rawEigenvec₁ M 1 ^ 2)) := by ring
    rw [hfac, hid₁, ← hnorm_sq, mul_comm (M 0 0 - M 1 1), inv_mul_cancel_left₀ hnorm_pos.ne']
  have houter₂ : symmCoherence M * (symmEigenvec₁ M 0 * symmEigenvec₁ M 1) = M 0 1 := by
    rw [he1_0, he1_1]
    have hfac : symmCoherence M *
        ((‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 0) * (‖rawEigenvec₁ M‖⁻¹ * rawEigenvec₁ M 1)) =
        (‖rawEigenvec₁ M‖ ^ 2)⁻¹ * (symmCoherence M * (rawEigenvec₁ M 0 * rawEigenvec₁ M 1)) := by
      ring
    rw [hfac, hid₂, ← hnorm_sq, mul_comm (M 0 1), inv_mul_cancel_left₀ hnorm_pos.ne']
  have hunit : symmEigenvec₁ M 0 ^ 2 + symmEigenvec₁ M 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2, norm_symmEigenvec₁]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecOuter_apply, symmEigenvec₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, symmEigenval₁, symmEigenval₂, symmTrace, h10]
  · linear_combination -(1 / 2 : ℝ) * houter₁ - ((M 0 0 + M 1 1) / 2) * hunit
  · linear_combination (-1 : ℝ) * houter₂
  · linear_combination (-1 : ℝ) * houter₂
  · linear_combination (1 / 2 : ℝ) * houter₁ - ((M 0 0 + M 1 1) / 2) * hunit

/-- **Appendix A eigenvector discontinuity witness**: the smooth symmetric matrix path
`M(t) = diag(1 - t, t)` has `Σ(M(t)) = 1`, `Δ(M(t)) = |1 - 2t|`, and principal eigenvector
`e₁(M(t)) = (1, 0)` for `t < 1/2` versus `(0, 1)` for `t > 1/2`, which is discontinuous at `1/2`. -/
def discontinuousEigenvecFamily (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 - t else if i = 1 ∧ j = 1 then t else 0

theorem symmTrace_discontinuousEigenvecFamily (t : ℝ) :
    symmTrace (discontinuousEigenvecFamily t) = 1 := by
  simp [symmTrace, discontinuousEigenvecFamily]

theorem symmCoherence_discontinuousEigenvecFamily (t : ℝ) :
    symmCoherence (discontinuousEigenvecFamily t) = |1 - 2 * t| := by
  have hsub :
      discontinuousEigenvecFamily t 0 0 - discontinuousEigenvecFamily t 1 1 = 1 - 2 * t := by
    simp [discontinuousEigenvecFamily]; ring
  rw [symmCoherence, symmCoherenceSq, hsub]
  have h01 : discontinuousEigenvecFamily t 0 1 = 0 := by simp [discontinuousEigenvecFamily]
  rw [h01]
  simp [Real.sqrt_sq_eq_abs]

theorem not_continuousAt_symmEigenvec₁_discontinuousEigenvecFamily :
    ¬ ContinuousAt (fun t : ℝ ↦ symmEigenvec₁ (discontinuousEigenvecFamily t)) (1 / 2) := by
  intro hcont
  have hcoord :
      ContinuousAt (fun t : ℝ ↦ symmEigenvec₁ (discontinuousEigenvecFamily t) 0) (1 / 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.comp hcont
  have hlt : ∀ t : ℝ, t < 1 / 2 → symmEigenvec₁ (discontinuousEigenvecFamily t) 0 = 1 := by
    intro t ht
    have hpos : 0 < 1 - 2 * t := by linarith
    have hΔ : symmCoherence (discontinuousEigenvecFamily t) = 1 - 2 * t := by
      rw [symmCoherence_discontinuousEigenvecFamily, abs_of_pos hpos]
    have hdiff : 0 ≤ discontinuousEigenvecFamily t 0 0 - discontinuousEigenvecFamily t 1 1 := by
      simp only [discontinuousEigenvecFamily, Matrix.of_apply, and_self, ↓reduceIte, one_ne_zero]
      linarith
    have hraw : rawEigenvec₁ (discontinuousEigenvecFamily t) = !₂[2 * (1 - 2 * t), 0] := by
      rw [rawEigenvec₁, ite_eq_right_iff.2 (fun h ↦ by linarith),
        ite_eq_left_iff.2 (fun h ↦ absurd hdiff h)]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hΔ]
        simp only [discontinuousEigenvecFamily, Matrix.of_apply, and_self, ↓reduceIte, one_ne_zero]
        ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        simp [discontinuousEigenvecFamily]
    have hnorm : ‖rawEigenvec₁ (discontinuousEigenvecFamily t)‖ = 2 * (1 - 2 * t) := by
      have hsq : ‖rawEigenvec₁ (discontinuousEigenvecFamily t)‖ ^ 2 = (2 * (1 - 2 * t)) ^ 2 := by
        rw [norm_sq_fin2, hraw]
        simp
      nlinarith [norm_nonneg (rawEigenvec₁ (discontinuousEigenvecFamily t))]
    rw [symmEigenvec₁, PiLp.smul_apply, smul_eq_mul, hnorm, hraw]
    simp only [Matrix.cons_val_zero]
    exact inv_mul_cancel₀ (by linarith : 2 * (1 - 2 * t) ≠ 0)
  have hgt : ∀ t : ℝ, 1 / 2 < t → symmEigenvec₁ (discontinuousEigenvecFamily t) 0 = 0 := by
    intro t ht
    have hneg : 1 - 2 * t < 0 := by linarith
    have hΔ : symmCoherence (discontinuousEigenvecFamily t) = 2 * t - 1 := by
      rw [symmCoherence_discontinuousEigenvecFamily, abs_of_neg hneg]; ring
    have hdiff : ¬ 0 ≤ discontinuousEigenvecFamily t 0 0 - discontinuousEigenvecFamily t 1 1 := by
      simp only [discontinuousEigenvecFamily, Matrix.of_apply, and_self, ↓reduceIte, one_ne_zero]
      linarith
    have hraw : rawEigenvec₁ (discontinuousEigenvecFamily t) = !₂[0, 2 * (2 * t - 1)] := by
      rw [rawEigenvec₁, ite_eq_right_iff.2 (fun h ↦ by linarith),
        ite_eq_right_iff.2 (fun h ↦ absurd h hdiff)]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        simp [discontinuousEigenvecFamily]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hΔ]
        simp only [discontinuousEigenvecFamily, Matrix.of_apply, and_self, ↓reduceIte, one_ne_zero]
        ring
    rw [symmEigenvec₁, PiLp.smul_apply, smul_eq_mul, hraw]
    simp
  have hlim₁ : Tendsto (fun n : ℕ ↦ symmEigenvec₁ (discontinuousEigenvecFamily
      (1 / 2 - 1 / ((n : ℝ) + 1))) 0) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ (hlt _ ?_).symm
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim₂ : Tendsto (fun n : ℕ ↦ symmEigenvec₁ (discontinuousEigenvecFamily
      (1 / 2 + 1 / ((n : ℝ) + 1))) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ (hgt _ ?_).symm
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have ht₁ : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht₂ : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : (1 : ℝ) = 0 := (tendsto_nhds_unique hlim₁ (hcoord.tendsto.comp ht₁)).trans
    (tendsto_nhds_unique (hcoord.tendsto.comp ht₂) hlim₂)
  norm_num at heq

end Spectral2x2

/-! ### 2. Directional Diffusion Tensor & Canonical Algebraic Form (Section 2.3 & Appendix A) -/

section DirectionTensor

/-- Directional diffusion tensor `A(c₁, c₂, M) = c₁(Δ, Σ) e₁ e₁ᵀ + c₂(Δ, Σ) e₂ e₂ᵀ`
from eq. (2.6) of `arXiv:1804.09991v2`. -/
noncomputable def directionTensor (c₁ c₂ : ℝ → ℝ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  c₁ (symmCoherence M) (symmTrace M) • vecOuter (symmEigenvec₁ M) +
    c₂ (symmCoherence M) (symmTrace M) • vecOuter (symmEigenvec₂ M)

theorem directionTensor_def (c₁ c₂ : ℝ → ℝ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    directionTensor c₁ c₂ M =
      c₁ (symmCoherence M) (symmTrace M) • vecOuter (symmEigenvec₁ M) +
        c₂ (symmCoherence M) (symmTrace M) • vecOuter (symmEigenvec₂ M) := rfl

/-- **Appendix A Part (i) (basis-independence at `Δ = 0`)**: when `symmCoherence M = 0` and
`c₁ 0 (symmTrace M) = c₂ 0 (symmTrace M)`, `directionTensor c₁ c₂ M = c₁ 0 (symmTrace M) • 1`. -/
theorem directionTensor_eq_smul_one_of_coherence_eq_zero {c₁ c₂ : ℝ → ℝ → ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hΔ : symmCoherence M = 0)
    (hc : c₁ 0 (symmTrace M) = c₂ 0 (symmTrace M)) :
    directionTensor c₁ c₂ M = c₁ 0 (symmTrace M) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [directionTensor, hΔ, hc, ← smul_add, vecOuter_symmEigenvec_add]

/-- **Canonical algebraic representation of `directionTensor`**: for every symmetric `2 × 2`
matrix `M` with `c₁ 0 (symmTrace M) = c₂ 0 (symmTrace M)`,
`A(c₁, c₂, M) = ((c₁(Δ, Σ) + c₂(Δ, Σ)) / 2) • I + ((c₁(Δ, Σ) - c₂(Δ, Σ)) / Δ) • (M - (Σ/2) I)`,
eliminating any dependence on discontinuous eigenvectors. -/
theorem directionTensor_eq_algebraic {c₁ c₂ : ℝ → ℝ → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hc0 : c₁ 0 (symmTrace M) = c₂ 0 (symmTrace M)) :
    directionTensor c₁ c₂ M =
      ((c₁ (symmCoherence M) (symmTrace M) + c₂ (symmCoherence M) (symmTrace M)) / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (if symmCoherence M = 0 then 0
       else (c₁ (symmCoherence M) (symmTrace M) - c₂ (symmCoherence M) (symmTrace M)) /
         symmCoherence M) • (M - (symmTrace M / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set trM := symmTrace M
  set cohM := symmCoherence M
  by_cases hΔ : cohM = 0
  · rw [ite_eq_left hΔ, zero_smul, add_zero,
      directionTensor_eq_smul_one_of_coherence_eq_zero hΔ hc0]
    rw [hΔ, ← hc0]
    module
  · rw [ite_eq_right hΔ]
    set P₁ := vecOuter (symmEigenvec₁ M)
    set P₂ := vecOuter (symmEigenvec₂ M)
    have hsum : P₁ + P₂ = 1 := vecOuter_symmEigenvec_add M
    have hMspec : M = symmEigenval₁ M • P₁ + symmEigenval₂ M • P₂ :=
      spectral_decomp_of_isSymm hM
    have hMsub : M - (trM / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (cohM / 2) • (P₁ - P₂) := by
      rw [hMspec, ← hsum]
      change ((trM + cohM) / 2) • P₁ + ((trM - cohM) / 2) • P₂ - (trM / 2) • (P₁ + P₂) =
        (cohM / 2) • (P₁ - P₂)
      module
    rw [hMsub, smul_smul, div_mul_div_cancel₀ hΔ]
    dsimp [directionTensor]
    rw [← hsum]
    change c₁ cohM trM • P₁ + c₂ cohM trM • P₂ =
      ((c₁ cohM trM + c₂ cohM trM) / 2) • (P₁ + P₂) +
      ((c₁ cohM trM - c₂ cohM trM) / 2) • (P₁ - P₂)
    module


end DirectionTensor

end Papers.arxiv_1804_09991
