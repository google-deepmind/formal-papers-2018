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
public import Papers.arxiv_1809_00828.SpectralStabilization

import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Preconditioned Krylov Range Projection and Singular PSD Energy Minimization

Krylov analysis for singular PSD systems (`α = 0`, Remark 2) and SPD systems with singular
threshold-stabilized preconditioners (Remark 3) from Sections 3.2 and 5 of Jomo et al., *Robust
and parallel scalable iterative solutions for large-scale finite cell analyses*
(`arXiv:1809.00828v2`), proved under standard Lean axioms.

## Main declarations

- **Remark 2 (`α = 0` singular PSD)**: `posSemidef_energy_minimization_on_range`,
  `ker_inf_range_eq_bot_of_range_le`, `posSemidef_krylov_solves_on_range`,
  `exists_singular_alpha_zero_krylov_witness`.
- **Remark 3 (metrics, range projection, PCG witness)**: `relPrecondResidual`, `relEnergyError`,
  `relEnergyError_self`, `krylovSubspace_mul_le_range`, `rangeEnergyMinimizer`,
  `rangeEnergyMinimizer_mem_range`, `isLeast_energyNorm_rangeEnergyMinimizer`,
  `existsUnique_rangeEnergyMinimizer`, `rangeEnergyMinimizer_eq_iff_precond_residual_zero`,
  `range_toEuclideanLin_eq_top_of_posDef`, `rangeEnergyMinimizer_eq_self_iff`,
  `precondResidual_rangeEnergyMinimizer_eq_zero`, `relPrecondResidual_rangeEnergyMinimizer_eq_zero`,
  `thresholdPseudoInv_remark3_abs_bounds`, `thresholdPseudoInv_remark3_opNorm_rel_bounds`,
  `thresholdPseudoInv_remark3_rel_bounds`, `exists_computePreconditioner_pcg_kernel_mode_witness`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2, Remark 2 (lines 84–86) and Remark 3 (lines 120–122).
- `numericalresults/numericalresults.tex` (`arXiv:1809.00828v2`):
  Section 5, Eq. (12) and Eq. (13) (lines 11–24).

## Formalization notes

In `preconditioning/preconditioning.tex` (Section 3.2, Remark 3, lines 120–122 of
`arXiv:1809.00828v2`), exact convergence of zero-initialized Krylov for SPD `A` and singular
symmetric PSD `S` holds iff `x_ref ∈ range S` (`b ∈ range (A S)`), rather than `b ∈ range A`
(automatic for SPD `A`). For `S = thresholdPseudoInv A ε`, `x_star` satisfies
`‖b - A x_star‖ ≤ ε λ_max(A) ‖x_ker‖` and `‖x_ref - x_star‖_A ≤ √(ε λ_max(A)) ‖x_ker‖`, while
pure-kernel `b = A x_ref` (`S b = 0`) gives `pcgIterate = 0` and unit relative errors
(`exists_computePreconditioner_pcg_kernel_mode_witness`).
-/

public section

namespace Papers.arxiv_1809_00828

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
open Matrix (pcgIterate pcgIterate_def)

/-! ### 1. Convergence Metrics and Matrix-Euclidean Helpers -/
section MetricsAndHelpers
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Relative preconditioned residual `‖S (b - A x)‖₂ / ‖S b‖₂`. -/
def relPrecondResidual (S A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) : ℝ :=
  ‖S.toEuclideanLin (b - A.toEuclideanLin x)‖ / ‖S.toEuclideanLin b‖
/-- Definitional expansion of `relPrecondResidual`. -/
theorem relPrecondResidual_def (S A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    relPrecondResidual S A b x =
      ‖S.toEuclideanLin (b - A.toEuclideanLin x)‖ / ‖S.toEuclideanLin b‖ := by rfl
/-- Relative error in the `A`-energy norm `‖x_ref - x‖_A / ‖x_ref‖_A`. -/
def relEnergyError (A : Matrix I I ℝ) (x_ref x : EuclideanSpace ℝ I) : ℝ :=
  A.energyNorm (x_ref - x) / A.energyNorm x_ref
/-- Definitional expansion of `relEnergyError`. -/
theorem relEnergyError_def (A : Matrix I I ℝ) (x_ref x : EuclideanSpace ℝ I) :
  relEnergyError A x_ref x = A.energyNorm (x_ref - x) / A.energyNorm x_ref := by rfl
/-- The relative energy error at the exact reference vector vanishes. -/
@[simp, grind =] theorem relEnergyError_self (A : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I)
    (hpos : A.energyNorm x_ref ≠ 0) : relEnergyError A x_ref x_ref = 0 := by
  rw [relEnergyError_def]
  exact (div_eq_iff hpos).mpr (by rw [sub_self, Matrix.energyNorm_zero_right, zero_mul])
private lemma toEuclideanLin_mul_apply (M N : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
private lemma toEuclideanLin_inv_apply {M : Matrix I I ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ I) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul M hdet]; simp,
    by rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M hdet]; simp⟩
private lemma inner_hermitian_apply {M : Matrix I I ℝ} (hM : M.IsHermitian)
    (u v : EuclideanSpace ℝ I) : ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
private lemma inner_sqrt_sqrt {A : Matrix I I ℝ} (hA : A.PosSemidef) (u v : EuclideanSpace ℝ I) :
    ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin v⟫_ℝ =
      ⟪u, A.toEuclideanLin v⟫_ℝ := by
  have hSq : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [← inner_hermitian_apply hSq, ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self A hA.nonneg]
private lemma energyNorm_eq_norm_sqrt {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ I) : A.energyNorm v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have h := inner_sqrt_sqrt hA v v; rw [real_inner_self_eq_norm_sq] at h
  rw [Matrix.energyNorm_def, RCLike.re_to_real, ← h, Real.sqrt_sq (norm_nonneg _)]
/-- **Krylov subspace range containment**: every vector in `K_m(S A, S b)` lies in `range S`. -/
theorem krylovSubspace_mul_le_range (S A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) m ≤
      LinearMap.range S.toEuclideanLin := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, -, rfl⟩; dsimp only
  rcases j with _ | j; · exact ⟨b, rfl⟩
  rw [pow_succ', mul_apply_eq_comp, toEuclideanLin_mul_apply]; exact ⟨_, rfl⟩
end MetricsAndHelpers

/-! ### 2. Remark 2: Singular PSD Systems (`α = 0`) and Energy Minimization on `R(A)` -/
section SingularPSDRemarkTwo
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- **Remark 2 (`α = 0` singular PSD energy minimization and Krylov invariance)**: for symmetric
PSD `A` and `b ∈ range A`: (1) `x_star = A⁺ b ∈ range A` solves `A x_star = b` with minimum norm;
(2) any `x_ref` with `A x_ref = b` globally maximizes `⟪b, x⟫ - (1/2) ⟪x, A x⟫` (minimizing
quadratic energy), with equality iff `A x = b` (`x - x_ref ∈ ker A`); and (3) `K_m(A, b) ≤ range`
`A` and any `S` preserving `range A` keeps `K_m(S A, S b) ≤ range S ⊓ range A`. -/
theorem posSemidef_energy_minimization_on_range {A : Matrix I I ℝ} (hA : A.PosSemidef)
    {b : EuclideanSpace ℝ I} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    let x_star := A.hermitianPseudoInverse.toEuclideanLin b
    x_star ∈ LinearMap.range A.toEuclideanLin ∧ A.toEuclideanLin x_star = b ∧
      (∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
        ‖x_star‖ ≤ ‖x‖ ∧ (‖x_star‖ = ‖x‖ → x = x_star)) ∧
      (∀ x_ref : EuclideanSpace ℝ I, A.toEuclideanLin x_ref = b →
        ∀ x : EuclideanSpace ℝ I,
          ⟪b, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ ≤
            ⟪b, x_ref⟫_ℝ - (1 / 2 : ℝ) * ⟪x_ref, A.toEuclideanLin x_ref⟫_ℝ ∧
          (⟪b, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ =
              ⟪b, x_ref⟫_ℝ - (1 / 2 : ℝ) * ⟪x_ref, A.toEuclideanLin x_ref⟫_ℝ ↔
            A.toEuclideanLin x = b) ∧
          (A.toEuclideanLin x = b ↔ x - x_ref ∈ LinearMap.ker A.toEuclideanLin)) ∧
      (∀ m : ℕ,
        Module.End.krylovSubspace A.toEuclideanLin b m ≤ LinearMap.range A.toEuclideanLin) ∧
      (∀ (S : Matrix I I ℝ) (m : ℕ),
        Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) m ≤
          LinearMap.range S.toEuclideanLin) ∧
      (∀ (S : Matrix I I ℝ),
        (LinearMap.range A.toEuclideanLin).map S.toEuclideanLin ≤
          LinearMap.range A.toEuclideanLin →
        ∀ m : ℕ,
          Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) m ≤
            LinearMap.range S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin) := by
  intro x_star; obtain ⟨x₀, hx₀⟩ := hb
  have hmem : x_star ∈ LinearMap.range A.toEuclideanLin := by
    have hp := Matrix.hermitianPseudoInverse_mul_self_mul A
    rw [(Matrix.commute_hermitianPseudoInverse A).symm.eq] at hp
    exact ⟨(A.hermitianPseudoInverse * A.hermitianPseudoInverse).toEuclideanLin b,
      by rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hp]⟩
  have hsol : A.toEuclideanLin x_star = b := by
    dsimp only [x_star]; rw [← hx₀, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_hermitianPseudoInverse_mul hA.isHermitian]
  have hmin_norm : ∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
      ‖x_star‖ ≤ ‖x‖ ∧ (‖x_star‖ = ‖x‖ → x = x_star) := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hmem
    have horth : ⟪x_star, x - x_star⟫_ℝ = 0 := by
      have h0 : ⟪A.toEuclideanLin y, x - x_star⟫_ℝ = 0 := by
        rw [← inner_hermitian_apply hA.isHermitian, map_sub, hsol, hx, sub_self, inner_zero_right]
      rwa [hy] at h0
    have hsq : ‖x‖ ^ 2 = ‖x_star‖ ^ 2 + ‖x - x_star‖ ^ 2 := by
      rw [sq]; conv_lhs => rw [show x = x_star + (x - x_star) by abel]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    exact ⟨(abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖x - x_star‖]) (norm_nonneg x)).2,
      fun heq ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq] at hsq; linarith)))⟩
  have henergy : ∀ x_ref : EuclideanSpace ℝ I, A.toEuclideanLin x_ref = b →
      ∀ x : EuclideanSpace ℝ I, ⟪b, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ ≤
          ⟪b, x_ref⟫_ℝ - (1 / 2 : ℝ) * ⟪x_ref, A.toEuclideanLin x_ref⟫_ℝ ∧
        (⟪b, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ =
            ⟪b, x_ref⟫_ℝ - (1 / 2 : ℝ) * ⟪x_ref, A.toEuclideanLin x_ref⟫_ℝ ↔
          A.toEuclideanLin x = b) ∧
        (A.toEuclideanLin x = b ↔ x - x_ref ∈ LinearMap.ker A.toEuclideanLin) :=
    fun x_ref hx x ↦ by
      have hdiff : (⟪b, x_ref⟫_ℝ - (1 / 2 : ℝ) * ⟪x_ref, A.toEuclideanLin x_ref⟫_ℝ) -
          (⟪b, x⟫_ℝ - (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ) =
          (1 / 2 : ℝ) * ‖(CFC.sqrt A).toEuclideanLin (x - x_ref)‖ ^ 2 := by
        have hsqrt := inner_sqrt_sqrt hA (x - x_ref) (x - x_ref)
        rw [real_inner_self_eq_norm_sq] at hsqrt
        rw [hsqrt, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
          show ⟪x_ref, A.toEuclideanLin x⟫_ℝ = ⟪x, b⟫_ℝ by
            rw [real_inner_comm, ← inner_hermitian_apply hA.isHermitian, hx],
          hx, real_inner_comm x b, real_inner_comm x_ref b]; ring
      have hker_eq : ‖(CFC.sqrt A).toEuclideanLin (x - x_ref)‖ = 0 ↔
          A.toEuclideanLin x = b :=
        ⟨fun hn ↦ sub_eq_zero.mp <| by
          have h0 := congr_arg (CFC.sqrt A).toEuclideanLin (norm_eq_zero.mp hn)
          rwa [map_zero, ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self A hA.nonneg,
            map_sub, hx] at h0,
        fun hAx ↦ norm_eq_zero.mpr <| inner_self_eq_zero.mp <| by
          rw [inner_sqrt_sqrt hA, map_sub, hAx, hx, sub_self, inner_zero_right]⟩
      exact ⟨by linarith [sq_nonneg ‖(CFC.sqrt A).toEuclideanLin (x - x_ref)‖],
        ⟨fun heq ↦ hker_eq.mp (sq_eq_zero_iff.mp (by linarith)),
         fun hAx ↦ by rw [hker_eq.mpr hAx] at hdiff; linarith⟩,
        by rw [LinearMap.mem_ker, map_sub, hx, sub_eq_zero]⟩
  have hkrylov_A : ∀ m : ℕ, Module.End.krylovSubspace A.toEuclideanLin b m ≤
      LinearMap.range A.toEuclideanLin := fun m ↦ by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, -, rfl⟩; dsimp only
    rcases j with _ | j; · exact ⟨x₀, hx₀⟩
    rw [pow_succ', mul_apply_eq_comp]; exact ⟨_, rfl⟩
  have hkrylov_SA : ∀ (S : Matrix I I ℝ),
      (LinearMap.range A.toEuclideanLin).map S.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin →
      ∀ m : ℕ, Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) m ≤
        LinearMap.range S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin := fun S hpres m ↦ by
    refine le_inf (krylovSubspace_mul_le_range S A b m) ?_
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, -, rfl⟩; dsimp only
    rcases j with _ | j; · exact hpres (Submodule.mem_map_of_mem ⟨x₀, hx₀⟩)
    rw [pow_succ', mul_apply_eq_comp, toEuclideanLin_mul_apply]
    exact hpres (Submodule.mem_map_of_mem ⟨_, rfl⟩)
  exact ⟨hmem, hsol, hmin_norm, henergy, hkrylov_A, fun S m ↦ krylovSubspace_mul_le_range S A b m,
    hkrylov_SA⟩
/-- For symmetric `S`, `range A ≤ range S` implies `ker S ⊓ range A = ⊥`. -/
theorem ker_inf_range_eq_bot_of_range_le {A S : Matrix I I ℝ} (hS : S.IsSymm)
    (hsub : LinearMap.range A.toEuclideanLin ≤ LinearMap.range S.toEuclideanLin) :
    LinearMap.ker S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx_ker, hx_ran⟩; obtain ⟨y, hy⟩ := hsub hx_ran
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hx_ker; rw [Submodule.mem_bot]
  have h0 : ⟪S.toEuclideanLin y, x⟫_ℝ = 0 := by
    rw [← inner_hermitian_apply (Matrix.isHermitian_iff_isSymm.mpr hS), hx_ker, inner_zero_right]
  exact inner_self_eq_zero.mp (hy ▸ h0)
/-- **Preconditioned Krylov solvability for singular PSD `A` (`α = 0`, Kaasschieter 1988)**:
for PSD `A`, PSD `S`, `b ∈ range A`, and `ker S ⊓ range A = ⊥`, there exists an exact solution
`x ∈ K_{card I}(S A, S b)` with `A x = b` and `A.hermitianRangeProj x = A⁺ b`. -/
theorem posSemidef_krylov_solves_on_range {A S : Matrix I I ℝ} (hA : A.PosSemidef)
    (hS : S.PosSemidef) {b : EuclideanSpace ℝ I} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (hker : LinearMap.ker S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin = ⊥) :
    ∃ x ∈ Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) (Fintype.card I),
      A.toEuclideanLin x = b ∧
        A.hermitianRangeProj.toEuclideanLin x = A.hermitianPseudoInverse.toEuclideanLin b := by
  obtain ⟨x_ref, hx_ref⟩ := hb; let Sq := CFC.sqrt A; let M := Sq * S * Sq
  have hSq_herm : Sq.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSq_mul : Sq * Sq = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSq_herm.isSymm.eq,
      hS.isHermitian.isSymm.eq, ← Matrix.mul_assoc]
  let w_ref := Sq.toEuclideanLin x_ref
  have hw_range : w_ref ∈ LinearMap.range M.toEuclideanLin := by
    let u := w_ref - M.hermitianRangeProj.toEuclideanLin w_ref
    have hMu : M.toEuclideanLin u = 0 := ext_inner_left ℝ fun z ↦ by
      rw [inner_hermitian_apply hM_herm, real_inner_comm, inner_zero_right]
      simp [u, Matrix.toEuclideanLin_hermitianRangeProj hM_herm]
    have hSSqu : S.toEuclideanLin (Sq.toEuclideanLin u) = 0 := by
      have h0 : ⟪(CFC.sqrt S).toEuclideanLin (Sq.toEuclideanLin u),
          (CFC.sqrt S).toEuclideanLin (Sq.toEuclideanLin u)⟫_ℝ = 0 := by
        rw [inner_sqrt_sqrt hS, ← inner_hermitian_apply hSq_herm, ← toEuclideanLin_mul_apply,
          ← toEuclideanLin_mul_apply]; change ⟪u, M.toEuclideanLin u⟫_ℝ = 0
        rw [hMu, inner_zero_right]
      rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg, toEuclideanLin_mul_apply,
        inner_self_eq_zero.mp h0, map_zero]
    have hSqu0 : Sq.toEuclideanLin u = 0 := (Submodule.mem_bot ℝ).mp <| hker ▸
      Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hSSqu,
        hA.range_toEuclideanLin_sqrt ▸ ⟨u, rfl⟩⟩
    obtain ⟨y, hy⟩ : u ∈ LinearMap.range Sq.toEuclideanLin :=
      ⟨x_ref - (S * Sq * M.hermitianPseudoInverse).toEuclideanLin w_ref, by
        simp only [u, w_ref, map_sub, Matrix.hermitianRangeProj_def, M,
          ← toEuclideanLin_mul_apply, Matrix.mul_assoc]⟩
    have h0 : ⟪Sq.toEuclideanLin y, u⟫_ℝ = 0 := by
      rw [← inner_hermitian_apply hSq_herm, hSqu0, inner_zero_right]
    rw [hy] at h0; rw [sub_eq_zero.mp (inner_self_eq_zero.mp h0), Matrix.hermitianRangeProj_def,
      toEuclideanLin_mul_apply]; exact ⟨_, rfl⟩
  let V_M := LinearMap.range M.toEuclideanLin
  let f_res : Module.End ℝ V_M :=
    M.toEuclideanLin.restrict fun (x : EuclideanSpace ℝ I) _ ↦ ⟨x, rfl⟩
  have hf_inj : Function.Injective f_res := (LinearMap.ker_eq_bot).mp <| by
    rw [eq_bot_iff]; rintro ⟨x, ⟨z, hz⟩⟩ hx; rw [Submodule.mem_bot]; apply Subtype.ext
    have h1 : ⟪M.toEuclideanLin z, x⟫_ℝ = 0 := by
      rw [← inner_hermitian_apply hM_herm]
      change ⟪z, (f_res ⟨x, ⟨z, hz⟩⟩ : EuclideanSpace ℝ I)⟫_ℝ = 0
      rw [LinearMap.mem_ker.mp hx]; simp
    rw [hz] at h1; exact inner_self_eq_zero.mp h1
  let e : V_M ≃ₗ[ℝ] V_M :=
    LinearEquiv.ofBijective f_res ⟨hf_inj, LinearMap.surjective_of_injective hf_inj⟩
  have hy_mem :
      e.symm ⟨w_ref, hw_range⟩ ∈ f_res.krylovSubspace ⟨w_ref, hw_range⟩ (Fintype.card I) :=
    Module.End.krylovSubspace_mono f_res ⟨w_ref, hw_range⟩ ((Submodule.finrank_le _).trans <|
      (Submodule.finrank_le V_M).trans (by rw [finrank_euclideanSpace]))
      (Module.End.symm_apply_mem_krylovSubspace_finrank e ⟨w_ref, hw_range⟩)
  let L : V_M →ₗ[ℝ] EuclideanSpace ℝ I := S.toEuclideanLin ∘ₗ Sq.toEuclideanLin ∘ₗ V_M.subtype
  have hpow : ∀ j : ℕ, L ((f_res ^ j) ⟨w_ref, hw_range⟩) =
      ((S * A).toEuclideanLin ^ j) (S.toEuclideanLin b) := fun j ↦ by
    induction j with
    | zero => simp [L, w_ref, ← hx_ref, ← hSq_mul]
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      simp only [L, LinearMap.comp_apply, Submodule.coe_subtype]
      change S.toEuclideanLin (Sq.toEuclideanLin (M.toEuclideanLin _)) = _
      simp only [M, ← hSq_mul, toEuclideanLin_mul_apply, Submodule.coe_subtype]
  have hmap_le : (f_res.krylovSubspace ⟨w_ref, hw_range⟩ (Fintype.card I)).map L ≤
      Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) (Fintype.card I) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Module.End.krylovSubspace_def,
      Submodule.span_le]; rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨j, hj, (hpow j).symm⟩
  let x := L (e.symm ⟨w_ref, hw_range⟩)
  have hAx : A.toEuclideanLin x = b := by
    have hfe : M.toEuclideanLin (e.symm ⟨w_ref, hw_range⟩ : EuclideanSpace ℝ I) = w_ref :=
      congr_arg Subtype.val (e.apply_symm_apply ⟨w_ref, hw_range⟩)
    calc A.toEuclideanLin x = Sq.toEuclideanLin
          (M.toEuclideanLin (e.symm ⟨w_ref, hw_range⟩ : EuclideanSpace ℝ I)) := by
          simp only [x, L, LinearMap.comp_apply, Submodule.coe_subtype, M, ← hSq_mul,
            toEuclideanLin_mul_apply]
      _ = b := by rw [hfe]; dsimp only [w_ref]; rw [← toEuclideanLin_mul_apply, hSq_mul, hx_ref]
  refine ⟨x, hmap_le (Submodule.mem_map_of_mem hy_mem), hAx, ?_⟩
  rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse A).eq,
    toEuclideanLin_mul_apply, hAx]
/-- **Concrete singular `α = 0` cut-cell witness**: rank-1 PSD matrix `[[1, 1], [1, 1]]` modeling
linearly dependent basis functions at `α = 0` with `¬ IsUnit A`, consistent RHS `b = A x_ref`,
and `S = thresholdPseudoInv A (1/2)`, showing Krylov iterates remain in `range S ⊓ range A` and
recover the exact minimum-norm solution `A⁺ b` in 1 step. -/
theorem exists_singular_alpha_zero_krylov_witness :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (x_ref : EuclideanSpace ℝ (Fin 2)),
      let b := A.toEuclideanLin x_ref
      A.PosSemidef ∧ ¬ IsUnit A ∧ A ≠ 0 ∧ A 0 1 ≠ 0 ∧ S ≠ 0 ∧
        S = thresholdPseudoInv A (1 / 2) ∧ x_ref ≠ 0 ∧ b ≠ 0 ∧
        S.toEuclideanLin b ≠ 0 ∧ x_ref ∉ LinearMap.range A.toEuclideanLin ∧
        b ∈ LinearMap.range A.toEuclideanLin ∧ S.PosSemidef ∧
        LinearMap.ker S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin = ⊥ ∧
        (LinearMap.range A.toEuclideanLin).map S.toEuclideanLin ≤
          LinearMap.range A.toEuclideanLin ∧
        (∀ m : ℕ, Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) m ≤
          LinearMap.range S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin) ∧
        (∃ x ∈ Module.End.krylovSubspace (S * A).toEuclideanLin (S.toEuclideanLin b) 1,
          A.toEuclideanLin x = b ∧ x = A.hermitianPseudoInverse.toEuclideanLin b ∧
          x ≠ 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  let S := thresholdPseudoInv A (1 / 2)
  let x_ref : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b := A.toEuclideanLin x_ref
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_psd : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun v ↦ by
      rw [star_trivial]; simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (v 0 + v 1)]
  let u1 : Fin 2 → ℝ := ![1, 1]; let u0 : Fin 2 → ℝ := ![1, -1]
  have heig1 : A *ᵥ u1 = (2 : ℝ) • u1 := by
    ext i; fin_cases i <;> (simp [A, u1, Matrix.mulVec, dotProduct]; ring)
  have heig0 : A *ᵥ u0 = (0 : ℝ) • u0 := by
    ext i; fin_cases i <;> simp [A, u0, Matrix.mulVec, dotProduct]
  have hτ : spectralThreshold A (1 / 2) = 1 := by
    have hle : hA_symm.maxEigenvalue ≤ 2 :=
      hA_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (c 0 - c 1)]
    have hge : 2 ≤ hA_symm.maxEigenvalue := (hA_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (fun h0 ↦ by have h := congr_fun h0 0; norm_num [u1] at h) heig1).2
    rw [spectralThreshold_of_isSymm hA_symm, le_antisymm hle hge]; norm_num
  have hS_eq : S = (1 / 4 : ℝ) • A := by
    have hS1 : S *ᵥ u1 = (1 / 2 : ℝ) • u1 := by
      rw [show S = thresholdPseudoInv A (1 / 2) from rfl,
        thresholdPseudoInv_mulVec_of_mulVec_eq_smul hA_symm _ heig1, hτ]; norm_num
    have hS0 : S *ᵥ u0 = 0 := by
      rw [show S = thresholdPseudoInv A (1 / 2) from rfl,
        thresholdPseudoInv_mulVec_of_mulVec_eq_smul hA_symm _ heig0, hτ]; simp
    have hv (v : Fin 2 → ℝ) : S *ᵥ v = ((1 / 4 : ℝ) • A) *ᵥ v := by
      rw [show v = ((v 0 + v 1) / 2) • u1 + ((v 0 - v 1) / 2) • u0 by
          ext i; fin_cases i <;> (simp [u1, u0]; ring),
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hS1, hS0, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, heig1,
        heig0]; simp [smul_smul]; norm_num
    ext i j; have h := congr_fun (hv (Pi.single j 1)) i
    fin_cases j <;> simpa [Matrix.mulVec, dotProduct] using h
  have hpres : (LinearMap.range A.toEuclideanLin).map S.toEuclideanLin ≤
      LinearMap.range A.toEuclideanLin := fun _ ⟨_, ⟨y, rfl⟩, hy⟩ ↦ by
    rw [← hy, hS_eq, ← toEuclideanLin_mul_apply, Matrix.smul_mul]
    exact ⟨((1 / 4 : ℝ) • A).toEuclideanLin y, by simp⟩
  have hb_eq : b = WithLp.toLp 2 u1 := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;> simp [b, A, x_ref, u1, Matrix.toLpLin_apply]
  have hSb_sol : A.toEuclideanLin (S.toEuclideanLin b) = b := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;>
      simp [hS_eq, hb_eq, A, u1, Matrix.toLpLin_apply, dotProduct] <;> norm_num
  have hSb_pinv : S.toEuclideanLin b = A.hermitianPseudoInverse.toEuclideanLin b := by
    have h1 : A.toEuclideanLin b = (2 : ℝ) • b :=
      WithLp.ofLp_injective 2 (by rw [hb_eq]; simpa [Matrix.toLpLin_apply] using heig1)
    rw [Matrix.hermitianPseudoInverse_def,
      hA_psd.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ h1]
    apply WithLp.ofLp_injective 2; ext i; rw [hb_eq, hS_eq]
    fin_cases i <;> simp [A, u1, Matrix.toLpLin_apply] <;> norm_num
  have hA_ne : A ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [A] using congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2))
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hS_ne : S ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
    rw [hS_eq] at h0; simp [A] at h0
  have hx_ref_ne : x_ref ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [x_ref] using congr_fun (congr_arg WithLp.ofLp h) (0 : Fin 2))
  have hb_ne : b ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [hb_eq, u1] using congr_fun (congr_arg WithLp.ofLp h) (0 : Fin 2))
  have hSb_ne : S.toEuclideanLin b ≠ 0 := fun h ↦ hb_ne (by simpa [h] using hSb_sol.symm)
  have hx_ref_not_mem : x_ref ∉ LinearMap.range A.toEuclideanLin := by
    rintro ⟨y, hy⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp hy) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hy) 1
    simp [A, x_ref, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith
  have hS_psd := posSemidef_thresholdPseudoInv_of_posSemidef hA_psd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hker : LinearMap.ker S.toEuclideanLin ⊓ LinearMap.range A.toEuclideanLin = ⊥ := by
    refine ker_inf_range_eq_bot_of_range_le hS_psd.isHermitian.isSymm ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨(4 : ℝ) • y, WithLp.ofLp_injective 2 <| by
      ext i
      rw [map_smul, hS_eq]
      simp only [WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring⟩
  exact ⟨A, S, x_ref, hA_psd,
    fun hu ↦ ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero (by simp [A, Matrix.det_fin_two]),
    hA_ne, hA01, hS_ne, rfl, hx_ref_ne, hb_ne, hSb_ne, hx_ref_not_mem, ⟨x_ref, rfl⟩,
    hS_psd, hker, hpres,
    (posSemidef_energy_minimization_on_range hA_psd ⟨x_ref, rfl⟩).2.2.2.2.2.2 S hpres,
    ⟨S.toEuclideanLin b, Module.End.mem_krylovSubspace_self (le_refl 1), hSb_sol, hSb_pinv,
      hSb_ne⟩⟩
end SingularPSDRemarkTwo

/-! ### 3. Remark 3: Range-Projected Energy Minimization and Coupled PCG Sharpness -/
section KrylovProjectionAnalysis
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Unique `A`-energy-norm projection `x_star ∈ range S` of `x_ref` onto `range S`. -/
def rangeEnergyMinimizer (A S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  (CFC.sqrt A)⁻¹.toEuclideanLin
    (((LinearMap.range S.toEuclideanLin).map (CFC.sqrt A).toEuclideanLin).starProjection
      ((CFC.sqrt A).toEuclideanLin x_ref))
/-- Definitional expansion of `rangeEnergyMinimizer`. -/
theorem rangeEnergyMinimizer_def (A S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    rangeEnergyMinimizer A S x_ref = (CFC.sqrt A)⁻¹.toEuclideanLin
      (((LinearMap.range S.toEuclideanLin).map (CFC.sqrt A).toEuclideanLin).starProjection
        ((CFC.sqrt A).toEuclideanLin x_ref)) := by rfl
/-- When `A` is SPD, `rangeEnergyMinimizer A S x_ref` belongs to `range S`. -/
theorem rangeEnergyMinimizer_mem_range {A : Matrix I I ℝ} (hA : A.PosDef) (S : Matrix I I ℝ)
    (x_ref : EuclideanSpace ℝ I) :
    rangeEnergyMinimizer A S x_ref ∈ LinearMap.range S.toEuclideanLin := by
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem
      ((LinearMap.range S.toEuclideanLin).map (CFC.sqrt A).toEuclideanLin)
      ((CFC.sqrt A).toEuclideanLin x_ref)) with ⟨u, hu, hu_eq⟩
  rwa [rangeEnergyMinimizer_def, ← hu_eq,
    (toEuclideanLin_inv_apply (hA.isStrictlyPositive.isUnit_cfcSqrt A) u).1]
private lemma orth_rangeEnergyMinimizer {A : Matrix I I ℝ} (hA : A.PosDef) (S : Matrix I I ℝ)
    (x_ref : EuclideanSpace ℝ I) {w : EuclideanSpace ℝ I}
    (hw : w ∈ LinearMap.range S.toEuclideanLin) :
    ⟪(CFC.sqrt A).toEuclideanLin (x_ref - rangeEnergyMinimizer A S x_ref),
      (CFC.sqrt A).toEuclideanLin w⟫_ℝ = 0 := by
  rw [map_sub, rangeEnergyMinimizer_def,
    (toEuclideanLin_inv_apply (hA.isStrictlyPositive.isUnit_cfcSqrt A) _).2]
  simpa using Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_map_of_mem hw)
private lemma sq_energyNorm_sub_eq_add_sq_rangeEnergyMinimizer {A : Matrix I I ℝ} (hA : A.PosDef)
    (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) {x : EuclideanSpace ℝ I}
    (hx : x ∈ LinearMap.range S.toEuclideanLin) :
    A.energyNorm (x_ref - x) ^ 2 = A.energyNorm (x_ref - rangeEnergyMinimizer A S x_ref) ^ 2 +
      A.energyNorm (rangeEnergyMinimizer A S x_ref - x) ^ 2 := by
  have horth := orth_rangeEnergyMinimizer hA S x_ref
    (Submodule.sub_mem _ (rangeEnergyMinimizer_mem_range hA S x_ref) hx)
  rw [energyNorm_eq_norm_sqrt hA.posSemidef, energyNorm_eq_norm_sqrt hA.posSemidef,
    energyNorm_eq_norm_sqrt hA.posSemidef, show (CFC.sqrt A).toEuclideanLin (x_ref - x) =
      (CFC.sqrt A).toEuclideanLin (x_ref - rangeEnergyMinimizer A S x_ref) +
        (CFC.sqrt A).toEuclideanLin (rangeEnergyMinimizer A S x_ref - x) by
          rw [← map_add]; congr 1; abel,
    sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
/-- `IsLeast` attainment of the `A`-energy distance from `x_ref` to `range S`. -/
theorem isLeast_energyNorm_rangeEnergyMinimizer {A : Matrix I I ℝ} (hA : A.PosDef)
    (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    IsLeast ((fun x ↦ A.energyNorm (x_ref - x)) ''
      (LinearMap.range S.toEuclideanLin : Set (EuclideanSpace ℝ I)))
      (A.energyNorm (x_ref - rangeEnergyMinimizer A S x_ref)) := by
  refine ⟨⟨rangeEnergyMinimizer A S x_ref, rangeEnergyMinimizer_mem_range hA S x_ref, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le_of_sq_le_sq' (by
    rw [sq_energyNorm_sub_eq_add_sq_rangeEnergyMinimizer hA S x_ref hx]
    exact le_add_of_nonneg_right (sq_nonneg _)) (A.energyNorm_nonneg _)).2
/-- `rangeEnergyMinimizer A S x_ref` is the **unique** `A`-energy-norm minimizer in `range S`. -/
theorem existsUnique_rangeEnergyMinimizer {A : Matrix I I ℝ} (hA : A.PosDef)
    (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    ∃! x_star : EuclideanSpace ℝ I, x_star ∈ LinearMap.range S.toEuclideanLin ∧
      ∀ x ∈ LinearMap.range S.toEuclideanLin,
        A.energyNorm (x_ref - x_star) ≤ A.energyNorm (x_ref - x) := by
  refine ⟨rangeEnergyMinimizer A S x_ref, ⟨rangeEnergyMinimizer_mem_range hA S x_ref, fun x hx ↦
    (isLeast_energyNorm_rangeEnergyMinimizer hA S x_ref).2 ⟨x, hx, rfl⟩⟩, fun x ⟨hx, hmin⟩ ↦ ?_⟩
  have hle : A.energyNorm (x_ref - x) ^ 2 ≤
      A.energyNorm (x_ref - rangeEnergyMinimizer A S x_ref) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (A.energyNorm_nonneg _), abs_of_nonneg (A.energyNorm_nonneg _)]
    exact hmin _ (rangeEnergyMinimizer_mem_range hA S x_ref)
  rw [sq_energyNorm_sub_eq_add_sq_rangeEnergyMinimizer hA S x_ref hx] at hle
  exact (sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hA).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))).symm
/-- **Preconditioned-residual characterization**: for SPD `A`, symmetric `S`, and `x ∈ range S`,
`x = rangeEnergyMinimizer A S x_ref ↔ S (A x_ref - A x) = 0`. -/
theorem rangeEnergyMinimizer_eq_iff_precond_residual_zero {A S : Matrix I I ℝ} (hA : A.PosDef)
    (hS : S.IsSymm) (x_ref : EuclideanSpace ℝ I) {x : EuclideanSpace ℝ I}
    (hx : x ∈ LinearMap.range S.toEuclideanLin) :
    x = rangeEnergyMinimizer A S x_ref ↔
      S.toEuclideanLin (A.toEuclideanLin x_ref - A.toEuclideanLin x) = 0 := by
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hstar_orth : ∀ z : EuclideanSpace ℝ I, ⟪S.toEuclideanLin z,
      A.toEuclideanLin x_ref - A.toEuclideanLin (rangeEnergyMinimizer A S x_ref)⟫_ℝ = 0 := by
    intro z; have h0 := orth_rangeEnergyMinimizer hA S x_ref ⟨z, rfl⟩
    rwa [inner_sqrt_sqrt hA.posSemidef, real_inner_comm, ← inner_hermitian_apply hA.isHermitian,
      map_sub] at h0
  refine ⟨fun h ↦ ?_, fun hres ↦ ?_⟩
  · subst h; exact ext_inner_left ℝ fun z ↦ by
      rw [inner_hermitian_apply hS_herm, hstar_orth z, inner_zero_right]
  · rcases Submodule.sub_mem _ hx (rangeEnergyMinimizer_mem_range hA S x_ref) with ⟨z, hz⟩
    have hres_orth : ⟪S.toEuclideanLin z, A.toEuclideanLin x_ref - A.toEuclideanLin x⟫_ℝ = 0 := by
      rw [← inner_hermitian_apply hS_herm, hres, inner_zero_right]
    have hdiff := sub_eq_zero.mpr ((hstar_orth z).trans hres_orth.symm)
    rw [← inner_sub_right, hz, show A.toEuclideanLin x_ref -
        A.toEuclideanLin (rangeEnergyMinimizer A S x_ref) -
        (A.toEuclideanLin x_ref - A.toEuclideanLin x) =
        A.toEuclideanLin (x - rangeEnergyMinimizer A S x_ref) by simp only [map_sub]; abel] at hdiff
    exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hA).mp
      (by rw [Matrix.energyNorm_def, hdiff, RCLike.zero_re, Real.sqrt_zero]))
/-- **Surjectivity of SPD `A`**: `LinearMap.range A.toEuclideanLin = ⊤`. -/
theorem range_toEuclideanLin_eq_top_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    LinearMap.range A.toEuclideanLin = ⊤ := LinearMap.range_eq_top.mpr fun b ↦
  ⟨A⁻¹.toEuclideanLin b, (toEuclideanLin_inv_apply hA.isUnit b).2⟩
/-- **Exact solvability equivalence**:
`x_star = x_ref ↔ x_ref ∈ range S ↔ A x_ref ∈ range (A S)`. -/
theorem rangeEnergyMinimizer_eq_self_iff {A : Matrix I I ℝ} (hA : A.PosDef)
    (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    (rangeEnergyMinimizer A S x_ref = x_ref ↔ x_ref ∈ LinearMap.range S.toEuclideanLin) ∧
      (x_ref ∈ LinearMap.range S.toEuclideanLin ↔
        A.toEuclideanLin x_ref ∈ LinearMap.range (A * S).toEuclideanLin) := by
  refine ⟨⟨fun h ↦ h ▸ rangeEnergyMinimizer_mem_range hA S x_ref, fun hmem ↦ ?_⟩,
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [toEuclideanLin_mul_apply, hz]⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩⟩
  · exact (existsUnique_rangeEnergyMinimizer hA S x_ref).unique
      ⟨rangeEnergyMinimizer_mem_range hA S x_ref, fun x hx ↦
        (isLeast_energyNorm_rangeEnergyMinimizer hA S x_ref).2 ⟨x, hx, rfl⟩⟩
      ⟨hmem, fun x _ ↦ by simp [A.energyNorm_nonneg]⟩
  · rw [toEuclideanLin_mul_apply] at hz; have h := congr_arg A⁻¹.toEuclideanLin hz
    rwa [(toEuclideanLin_inv_apply hA.isUnit _).1, (toEuclideanLin_inv_apply hA.isUnit _).1] at h
/-- **Exact vanishing of the preconditioned residual at `rangeEnergyMinimizer`**. -/
theorem precondResidual_rangeEnergyMinimizer_eq_zero {A S : Matrix I I ℝ} (hA : A.PosDef)
    (hS : S.IsSymm) (x_ref : EuclideanSpace ℝ I) : S.toEuclideanLin
      (A.toEuclideanLin x_ref - A.toEuclideanLin (rangeEnergyMinimizer A S x_ref)) = 0 :=
  (rangeEnergyMinimizer_eq_iff_precond_residual_zero hA hS x_ref
    (rangeEnergyMinimizer_mem_range hA S x_ref)).mp rfl
/-- **Vanishing of the relative preconditioned residual at `rangeEnergyMinimizer`**. -/
theorem relPrecondResidual_rangeEnergyMinimizer_eq_zero {A S : Matrix I I ℝ} (hA : A.PosDef)
    (hS : S.PosSemidef) {x_ref : EuclideanSpace ℝ I}
    (hSb : S.toEuclideanLin (A.toEuclideanLin x_ref) ≠ 0) :
    0 < ‖S.toEuclideanLin (A.toEuclideanLin x_ref)‖ ∧
      relPrecondResidual S A (A.toEuclideanLin x_ref) (rangeEnergyMinimizer A S x_ref) = 0 :=
  ⟨norm_pos_iff.mpr hSb, by rw [relPrecondResidual_def, precondResidual_rangeEnergyMinimizer_eq_zero
    hA hS.isHermitian.isSymm x_ref, norm_zero, zero_div]⟩
private lemma rangeProj_ker_eq_zero (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    S.hermitianRangeProj.toEuclideanLin
      (x_ref - S.hermitianRangeProj.toEuclideanLin x_ref) = 0 := by
  rw [map_sub, ← toEuclideanLin_mul_apply, Matrix.hermitianRangeProj_mul_self S, sub_self]
private lemma norm_ker_le_norm (S : Matrix I I ℝ) (x_ref : EuclideanSpace ℝ I) :
    ‖x_ref - S.hermitianRangeProj.toEuclideanLin x_ref‖ ≤ ‖x_ref‖ := by
  let x_keep := S.hermitianRangeProj.toEuclideanLin x_ref; let x_ker := x_ref - x_keep
  have horth : ⟪x_keep, x_ker⟫_ℝ = 0 := by
    change ⟪S.hermitianRangeProj.toEuclideanLin x_ref, x_ker⟫_ℝ = 0
    rw [← inner_hermitian_apply (Matrix.isHermitian_hermitianRangeProj S),
      rangeProj_ker_eq_zero S x_ref, inner_zero_right]
  have hsq : ‖x_ker‖ ^ 2 ≤ ‖x_ref‖ ^ 2 := by
    rw [show x_ref = x_keep + x_ker by simp [x_ker], sq ‖x_keep + x_ker‖,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x_ref)).2
/-- **Absolute Residual and Energy Bounds for `thresholdPseudoInv`**: for SPD `A`, `0 < ε`, and
`S = thresholdPseudoInv A ε`, `x_star = x_keep`, `‖b - A x_star‖₂ ≤ ε λ_max(A) ‖x_ker‖₂`, and
`‖x_ref - x_star‖_A ≤ √(ε λ_max(A)) ‖x_ker‖₂`. -/
theorem thresholdPseudoInv_remark3_abs_bounds {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ}
    (hε : 0 < ε) (x_ref : EuclideanSpace ℝ I) :
    let S := thresholdPseudoInv A ε; let P_keep := S.hermitianRangeProj
    let x_keep := P_keep.toEuclideanLin x_ref; let x_ker := x_ref - x_keep
    let b := A.toEuclideanLin x_ref; let x_star := rangeEnergyMinimizer A S x_ref
    x_star = x_keep ∧
      ‖b - A.toEuclideanLin x_star‖ ≤ ε * hA.isHermitian.isSymm.maxEigenvalue * ‖x_ker‖ ∧
      A.energyNorm (x_ref - x_star) ≤
        Real.sqrt (ε * hA.isHermitian.isSymm.maxEigenvalue) * ‖x_ker‖ := by
  intro S P_keep x_keep x_ker b x_star; let τ := spectralThreshold A ε
  have hx_keep_mem : x_keep ∈ LinearMap.range S.toEuclideanLin :=
    ⟨S.hermitianPseudoInverse.toEuclideanLin x_ref, by
      dsimp only [x_keep, P_keep]
      rw [Matrix.hermitianRangeProj_def, toEuclideanLin_mul_apply]⟩
  have hres_eq : A.toEuclideanLin x_ref - A.toEuclideanLin x_keep =
      (A * (1 - P_keep)).toEuclideanLin x_ker := by
    rw [← map_sub A.toEuclideanLin, toEuclideanLin_mul_apply]; congr 1
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
      show (1 : Matrix I I ℝ).toEuclideanLin x_ker = x_ker by simp,
      show P_keep.toEuclideanLin x_ker = 0 from rangeProj_ker_eq_zero S x_ref, sub_zero]
  have hx_star_eq : x_star = x_keep := ((rangeEnergyMinimizer_eq_iff_precond_residual_zero hA
    (isSymm_thresholdPseudoInv hA.isHermitian.isSymm ε) x_ref hx_keep_mem).mpr <| by
      rw [hres_eq, ← toEuclideanLin_mul_apply,
        thresholdPseudoInv_mul_mul_one_sub_hermitianRangeProj hA ε]
      simp [Matrix.toEuclideanLin]).symm
  have hnorm_res : ‖b - A.toEuclideanLin x_keep‖ ≤ τ * ‖x_ker‖ := by
    change ‖A.toEuclideanLin x_ref - A.toEuclideanLin x_keep‖ ≤ τ * ‖x_ker‖; rw [hres_eq]
    exact ((A * (1 - P_keep)).l2_opNorm_mulVec x_ker).trans (mul_le_mul_of_nonneg_right
      (l2_opNorm_mul_one_sub_hermitianRangeProj_le hA hε.le) (norm_nonneg _))
  have henergy : A.energyNorm x_ker ≤ Real.sqrt τ * ‖x_ker‖ := by
    have hcs : ⟪x_ker, A.toEuclideanLin x_ker⟫_ℝ ≤ τ * ‖x_ker‖ ^ 2 := calc
      ⟪x_ker, A.toEuclideanLin x_ker⟫_ℝ ≤ ‖x_ker‖ * ‖A.toEuclideanLin x_ker‖ :=
        real_inner_le_norm _ _
      _ = ‖x_ker‖ * ‖b - A.toEuclideanLin x_keep‖ := by congr 2; simp [b, x_ker]
      _ ≤ ‖x_ker‖ * (τ * ‖x_ker‖) := mul_le_mul_of_nonneg_left hnorm_res (norm_nonneg _)
      _ = τ * ‖x_ker‖ ^ 2 := by ring
    rw [Matrix.energyNorm_def, RCLike.re_to_real, ← Real.sqrt_sq (norm_nonneg x_ker),
      ← Real.sqrt_mul (spectralThreshold_nonneg_of_posSemidef hA.posSemidef hε.le)]
    exact Real.sqrt_le_sqrt hcs
  have hτ_eq := spectralThreshold_of_isSymm hA.isHermitian.isSymm ε
  exact ⟨hx_star_eq, by rwa [hx_star_eq, ← hτ_eq], by rwa [hx_star_eq, ← hτ_eq]⟩
/-- **Unconditional Operator-Norm Relative Residual and Energy Bounds**: on `[Nonempty I]`, for
SPD `A`, `0 < ε`, and any `x_ref ≠ 0`, `‖b - A x_star‖ / (‖A‖ * ‖x_ref‖) ≤ ε` and
`‖x_ref - x_star‖_A / (√‖A‖ * ‖x_ref‖) ≤ √ε` with positive denominators. -/
theorem thresholdPseudoInv_remark3_opNorm_rel_bounds [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) {x_ref : EuclideanSpace ℝ I} (hx_ref : x_ref ≠ 0) :
    let S := thresholdPseudoInv A ε; let b := A.toEuclideanLin x_ref
    let x_star := rangeEnergyMinimizer A S x_ref
    0 < ‖A‖ * ‖x_ref‖ ∧ 0 < Real.sqrt ‖A‖ * ‖x_ref‖ ∧
      ‖b - A.toEuclideanLin x_star‖ / (‖A‖ * ‖x_ref‖) ≤ ε ∧
      A.energyNorm (x_ref - x_star) / (Real.sqrt ‖A‖ * ‖x_ref‖) ≤ Real.sqrt ε := by
  intro S b x_star; have ⟨_, hres_abs, hen_abs⟩ := thresholdPseudoInv_remark3_abs_bounds hA hε x_ref
  have hmax_eq : hA.isHermitian.isSymm.maxEigenvalue = ‖A‖ :=
    hA.posSemidef.maxEigenvalue_eq_l2_opNorm
  have hden1 : 0 < ‖A‖ * ‖x_ref‖ :=
    mul_pos (hmax_eq ▸ hA.maxEigenvalue_pos) (norm_pos_iff.mpr hx_ref)
  have hden2 : 0 < Real.sqrt ‖A‖ * ‖x_ref‖ :=
    mul_pos (Real.sqrt_pos.mpr (hmax_eq ▸ hA.maxEigenvalue_pos)) (norm_pos_iff.mpr hx_ref)
  have hker_le := norm_ker_le_norm S x_ref
  refine ⟨hden1, hden2, (div_le_iff₀ hden1).mpr ?_, (div_le_iff₀ hden2).mpr ?_⟩
  · rw [hmax_eq] at hres_abs; rw [← mul_assoc]
    exact hres_abs.trans (mul_le_mul_of_nonneg_left hker_le (by positivity))
  · rw [hmax_eq, Real.sqrt_mul hε.le, mul_assoc] at hen_abs
    exact hen_abs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hker_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
/-- **Multi-Eigenvalue Kept-Mode Relative Residual and Energy Bounds**: for arbitrary SPD `A`,
`0 < ε`, and `x_ref` with `x_keep ≠ 0`, `λ_max(A) ‖x_ker‖ ≤ ‖A x_keep‖` implies `0 < ‖b‖` and
`‖b - A x_star‖ / ‖b‖ ≤ ε`, while `√λ_max(A) ‖x_ker‖ ≤ ‖x_keep‖_A` implies `0 < ‖x_ref‖_A` and
`relEnergyError A x_ref x_star ≤ √ε`. -/
theorem thresholdPseudoInv_remark3_rel_bounds {A : Matrix I I ℝ} (hA : A.PosDef) {ε : ℝ}
    (hε : 0 < ε) {x_ref : EuclideanSpace ℝ I}
    (hx_keep_ne : (thresholdPseudoInv A ε).hermitianRangeProj.toEuclideanLin x_ref ≠ 0) :
    let S := thresholdPseudoInv A ε; let x_keep := S.hermitianRangeProj.toEuclideanLin x_ref
    let x_ker := x_ref - x_keep; let b := A.toEuclideanLin x_ref
    let x_star := rangeEnergyMinimizer A S x_ref
    (hA.isHermitian.isSymm.maxEigenvalue * ‖x_ker‖ ≤ ‖A.toEuclideanLin x_keep‖ →
        0 < ‖b‖ ∧ ‖b - A.toEuclideanLin x_star‖ / ‖b‖ ≤ ε) ∧
      (Real.sqrt hA.isHermitian.isSymm.maxEigenvalue * ‖x_ker‖ ≤ A.energyNorm x_keep →
        0 < A.energyNorm x_ref ∧ relEnergyError A x_ref x_star ≤ Real.sqrt ε) := by
  intro S x_keep x_ker b x_star; let P_keep := S.hermitianRangeProj
  have ⟨_, hres_abs, hen_abs⟩ := thresholdPseudoInv_remark3_abs_bounds hA hε x_ref
  have hPA_comm : P_keep * A = A * P_keep := commute_hermitianRangeProj_thresholdPseudoInv hA ε
  have horth_P : ∀ u, ⟪P_keep.toEuclideanLin u, A.toEuclideanLin x_ker⟫_ℝ = 0 := fun u ↦ by
    rw [← inner_hermitian_apply (Matrix.isHermitian_hermitianRangeProj S),
      ← toEuclideanLin_mul_apply, hPA_comm, toEuclideanLin_mul_apply,
      rangeProj_ker_eq_zero S x_ref, map_zero, inner_zero_right]
  have hdecomp : x_ref = x_keep + x_ker := by simp [x_ker]
  have hb_ge : ‖A.toEuclideanLin x_keep‖ ≤ ‖b‖ := by
    have horth_b : ⟪A.toEuclideanLin x_keep, A.toEuclideanLin x_ker⟫_ℝ = 0 := by
      change ⟪A.toEuclideanLin (P_keep.toEuclideanLin x_ref), _⟫_ℝ = 0
      rw [← toEuclideanLin_mul_apply, ← hPA_comm, toEuclideanLin_mul_apply]; exact horth_P b
    have hsq : ‖A.toEuclideanLin x_keep‖ ^ 2 ≤ ‖b‖ ^ 2 := by
      rw [show b = A.toEuclideanLin (x_keep + x_ker) by rw [← hdecomp], map_add, sq ‖_ + _‖,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_b, ← sq, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg b)).2
  have hen_ge : A.energyNorm x_keep ≤ A.energyNorm x_ref := by
    have horth_en : ⟪(CFC.sqrt A).toEuclideanLin x_keep, (CFC.sqrt A).toEuclideanLin x_ker⟫_ℝ = 0 :=
      by rw [inner_sqrt_sqrt hA.posSemidef]; exact horth_P x_ref
    have hsq : A.energyNorm x_keep ^ 2 ≤ A.energyNorm x_ref ^ 2 := by
      rw [energyNorm_eq_norm_sqrt hA.posSemidef, energyNorm_eq_norm_sqrt hA.posSemidef, hdecomp,
        map_add, sq ‖_ + _‖, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_en,
        ← sq, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (A.energyNorm_nonneg _)).2
  refine ⟨fun hdom_res ↦ ?_, fun hdom_en ↦ ?_⟩
  · have hAx_ne : A.toEuclideanLin x_keep ≠ 0 := fun h0 ↦ hx_keep_ne <| by
      simpa [h0] using ((toEuclideanLin_inv_apply hA.isUnit x_keep).1).symm
    have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (norm_pos_iff.mpr hAx_ne) hb_ge
    rw [mul_assoc] at hres_abs; exact ⟨hb_pos, (div_le_iff₀ hb_pos).mpr
      (hres_abs.trans (mul_le_mul_of_nonneg_left (hdom_res.trans hb_ge) hε.le))⟩
  · have hen_pos : 0 < A.energyNorm x_ref := lt_of_lt_of_le (lt_of_le_of_ne (A.energyNorm_nonneg _)
      (Ne.symm ((Matrix.energyNorm_eq_zero_iff hA).not.mpr hx_keep_ne))) hen_ge
    refine ⟨hen_pos, ?_⟩
    rw [relEnergyError_def, div_le_iff₀ hen_pos, Real.sqrt_mul hε.le, mul_assoc] at *
    exact hen_abs.trans (mul_le_mul_of_nonneg_left (hdom_en.trans hen_ge) (Real.sqrt_nonneg _))
/-- **Coupled Non-Diagonal SPD Witness for `computePreconditioner` and `pcgIterate`**: for any
`0 < ε < 1`, there exist a coupled non-diagonal SPD `2 × 2` matrix `A` (`A 0 1 ≠ 0`), single
global block `blocks`, and `x_ref` such that `stabilizedBlockSum` has positive diagonal entries
`1 / 2` (leaving `S = computePreconditioner A Finset.univ blocks ε` unaltered by the diagonal
fallback and singular), `b = A x_ref ∈ range A` satisfies `S b = 0` and
`rangeEnergyMinimizer A S x_ref = 0`, and every zero-initialized PCG iterate satisfies
`pcgIterate A S b 0 m = 0` with relative residual `1 > ε` and relative energy error `1 > √ε`. -/
theorem exists_computePreconditioner_pcg_kernel_mode_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (blocks : Fin 1 → Finset (Fin 2))
      (x_ref : EuclideanSpace ℝ (Fin 2)),
      let S := computePreconditioner A Finset.univ blocks ε
      let b := A.toEuclideanLin x_ref
      A.PosDef ∧ A 0 1 ≠ 0 ∧
        stabilizedBlockSum A Finset.univ blocks ε 0 0 = 1 / 2 ∧
        stabilizedBlockSum A Finset.univ blocks ε 1 1 = 1 / 2 ∧
        0 < stabilizedBlockSum A Finset.univ blocks ε 0 0 ∧
        0 < stabilizedBlockSum A Finset.univ blocks ε 1 1 ∧
        S = stabilizedBlockSum A Finset.univ blocks ε ∧ ¬ IsUnit S ∧
        b ∈ LinearMap.range A.toEuclideanLin ∧ S.toEuclideanLin b = 0 ∧
        rangeEnergyMinimizer A S x_ref = 0 ∧ 0 < ‖b‖ ∧ 0 < A.energyNorm x_ref ∧
        ∀ m : ℕ, pcgIterate A S b 0 m = 0 ∧
          ε < ‖b - A.toEuclideanLin (pcgIterate A S b 0 m)‖ / ‖b‖ ∧
          Real.sqrt ε < relEnergyError A x_ref (pcgIterate A S b 0 m) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 + ε) / 2, (-1 + ε) / 2], ![(-1 + ε) / 2, (1 + ε) / 2]]
  let U : Finset (Fin 2) := Finset.univ
  let p₀ : U := ⟨0, Finset.mem_univ 0⟩; let p₁ : U := ⟨1, Finset.mem_univ 1⟩
  have : Nonempty U := ⟨p₀⟩; let blocks : Fin 1 → Finset (Fin 2) := fun _ ↦ U
  let x_ref : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])) fun v hv ↦ by
    have hq : dotProduct v (A *ᵥ v) = ((v 0 - v 1) ^ 2 + ε * (v 0 + v 1) ^ 2) / 2 := by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [star_trivial, hq]
    rcases eq_or_ne (v 0) (v 1) with heq | hne
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [← heq, h0])
      have hpos := sq_pos_of_ne_zero (show v 0 + v 1 ≠ 0 by intro h; apply hv0; linarith)
      nlinarith [sq_nonneg (v 0 - v 1), mul_pos hε0 hpos]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), mul_nonneg hε0.le (sq_nonneg (v 0 + v 1))]
  let M_B := blockSubmatrix A U; have hMB : M_B.PosDef := posDef_blockSubmatrix hA U
  let eU : Fin 2 ≃ U :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hsum_U : ∀ f : U → ℝ, ∑ p : U, f p = f p₀ + f p₁ := fun f ↦
    (Fintype.sum_equiv eU _ f fun _ ↦ rfl).symm.trans (Fin.sum_univ_two _)
  let u_neg : U → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  let u_pos : U → ℝ := fun _ ↦ 1
  have heig_neg : M_B *ᵥ u_neg = (1 : ℝ) • u_neg := by
    ext ⟨i, _⟩; rw [Matrix.mulVec, dotProduct, hsum_U]
    fin_cases i <;> (simp [M_B, u_neg, p₀, p₁, A]; ring)
  have heig_pos : M_B *ᵥ u_pos = ε • u_pos := by
    ext ⟨i, _⟩; rw [Matrix.mulVec, dotProduct, hsum_U]
    fin_cases i <;> (simp [M_B, u_pos, p₀, p₁, A]; ring)
  have hτ : spectralThreshold M_B ε = ε := by
    have hle : hMB.isHermitian.isSymm.maxEigenvalue ≤ 1 :=
      hMB.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
        simp only [dotProduct, Matrix.mulVec, hsum_U, M_B, blockSubmatrix_apply, p₀, p₁, A,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (c p₀ + c p₁)]
    have hge : 1 ≤ hMB.isHermitian.isSymm.maxEigenvalue :=
      (hMB.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
        (fun h0 ↦ by have h := congr_fun h0 p₀; norm_num [u_neg, p₀] at h) heig_neg).2
    rw [spectralThreshold_of_isSymm hMB.isHermitian.isSymm, le_antisymm hle hge, mul_one]
  have hp_ne : p₀ ≠ p₁ := by decide
  have h1 : thresholdPseudoInv M_B ε *ᵥ u_neg = u_neg := by
    rw [thresholdPseudoInv_mulVec_of_mulVec_eq_smul hMB.isHermitian.isSymm ε heig_neg, hτ,
      ite_eq_left_iff.mpr fun h ↦ absurd hε1 h]; simp
  have h2 : thresholdPseudoInv M_B ε *ᵥ u_pos = 0 := by
    rw [thresholdPseudoInv_mulVec_of_mulVec_eq_smul hMB.isHermitian.isSymm ε heig_pos, hτ]; simp
  have hcol0 : thresholdPseudoInv M_B ε *ᵥ Pi.single p₀ 1 = (1 / 2 : ℝ) • u_neg := by
    have hq : Pi.single p₀ (1 : ℝ) = (1 / 2 : ℝ) • u_pos + (1 / 2 : ℝ) • u_neg := by
      ext ⟨i, _⟩; fin_cases i <;> simp [u_pos, u_neg, p₀]; norm_num
    rw [hq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, h1, smul_zero, zero_add]
  have hcol1 : thresholdPseudoInv M_B ε *ᵥ Pi.single p₁ 1 = (-1 / 2 : ℝ) • u_neg := by
    have hq : Pi.single p₁ (1 : ℝ) = (1 / 2 : ℝ) • u_pos + (-1 / 2 : ℝ) • u_neg := by
      ext ⟨i, _⟩; fin_cases i <;> simp [u_pos, u_neg, p₁] <;> norm_num
    rw [hq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, h1, smul_zero, zero_add]
  have hM0 (p : U) : thresholdPseudoInv M_B ε p p₀ = (1 / 2 : ℝ) * u_neg p := by
    have hc := congr_fun hcol0 p; rw [Matrix.mulVec, dotProduct, hsum_U] at hc
    rwa [Pi.single_eq_same, Pi.single_eq_of_ne hp_ne.symm, mul_one, mul_zero, add_zero] at hc
  have hM1 (p : U) : thresholdPseudoInv M_B ε p p₁ = (-1 / 2 : ℝ) * u_neg p := by
    have hc := congr_fun hcol1 p; rw [Matrix.mulVec, dotProduct, hsum_U] at hc
    rwa [Pi.single_eq_of_ne hp_ne, Pi.single_eq_same, mul_zero, mul_one, zero_add] at hc
  have hS0_entry : ∀ i j : Fin 2, stabilizedBlockSum A Finset.univ blocks ε i j =
      if i = j then 1 / 2 else -1 / 2 := fun i j ↦ by
    rw [stabilizedBlockSum_def, Fin.sum_univ_one, transpose_blockRestrict_mul_apply]
    change (if hi : i ∈ U then if hj : j ∈ U then thresholdPseudoInv M_B ε ⟨i, hi⟩ ⟨j, hj⟩
      else 0 else 0) = _
    simp only [U, Finset.mem_univ, ↓reduceDIte]
    fin_cases i <;> fin_cases j
    · exact (hM0 p₀).trans (by simp [u_neg, p₀])
    · exact (hM1 p₀).trans (by simp [u_neg, p₀])
    · exact (hM0 p₁).trans (by simp [u_neg, p₁]; norm_num)
    · exact (hM1 p₁).trans (by simp [u_neg, p₁]; norm_num)
  let S := computePreconditioner A Finset.univ blocks ε
  have hS_eq : S = stabilizedBlockSum A Finset.univ blocks ε := by
    rw [show S = computePreconditioner A Finset.univ blocks ε from rfl, computePreconditioner_def]
    suffices h0 : (Matrix.diagonal fun l : Fin 2 ↦
        if stabilizedBlockSum A Finset.univ blocks ε l l = 0 then (A l l)⁻¹ else 0) = 0 by
      dsimp only; rw [h0, add_zero]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, hS0_entry]; norm_num
    · simp [hij]
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_computePreconditioner hA.isHermitian.isSymm
        (fun l ↦ (hA.diag_pos (i := l)).ne') Finset.univ blocks ε).1)
    fun v ↦ by
      rw [star_trivial, hS_eq]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hS0_entry,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; linarith [sq_nonneg (v 0 - v 1)]
  let b := A.toEuclideanLin x_ref
  have hb_eq : b = ε • x_ref := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;> (simp [b, A, x_ref, Matrix.toLpLin_apply]; ring)
  have hSx_ref : S.toEuclideanLin x_ref = 0 := WithLp.ofLp_injective 2 <| by
    ext i; change (S *ᵥ x_ref.ofLp) i = 0; rw [hS_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hS0_entry, hS0_entry]; fin_cases i <;> (simp [x_ref]; norm_num)
  have hSb : S.toEuclideanLin b = 0 := by rw [hb_eq, map_smul, hSx_ref, smul_zero]
  have hx_ne : x_ref ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x_ref] using congr_fun (congr_arg WithLp.ofLp h0) 0)
  have hS_not_unit : ¬ IsUnit S := fun hu ↦ hx_ne <| by
    have h := (toEuclideanLin_inv_apply hu x_ref).1; rwa [hSx_ref, map_zero, eq_comm] at h
  have hx_star : rangeEnergyMinimizer A S x_ref = 0 :=
    ((rangeEnergyMinimizer_eq_iff_precond_residual_zero hA
      (isSymm_computePreconditioner hA.isHermitian.isSymm
        (fun l ↦ (hA.diag_pos (i := l)).ne') Finset.univ blocks ε).1
      x_ref (Submodule.zero_mem _)).mpr
        (by rw [map_zero, sub_zero]; exact hSb)).symm
  have hSb_sqrt : (CFC.sqrt S).toEuclideanLin b = 0 :=
    inner_self_eq_zero.mp (by rw [inner_sqrt_sqrt hS_psd b b, hSb, inner_zero_right])
  have hpcg_zero : ∀ m : ℕ, pcgIterate A S b 0 m = 0 := fun m ↦ by
    rw [pcgIterate_def, hSb_sqrt, map_zero, Matrix.cgIterate_def]; simp
  have hb_pos : 0 < ‖b‖ := by
    rw [hb_eq, norm_smul, Real.norm_of_nonneg hε0.le]; exact mul_pos hε0 (norm_pos_iff.mpr hx_ne)
  have hen_pos : 0 < A.energyNorm x_ref := lt_of_le_of_ne (A.energyNorm_nonneg _)
    (Ne.symm ((Matrix.energyNorm_eq_zero_iff hA).not.mpr hx_ne))
  refine ⟨A, blocks, x_ref, hA, by simp [A]; linarith, hS0_entry 0 0, hS0_entry 1 1,
    by rw [hS0_entry]; norm_num, by rw [hS0_entry]; norm_num, hS_eq, hS_not_unit, ⟨x_ref, rfl⟩,
    hSb, hx_star, hb_pos, hen_pos, fun m ↦ ⟨hpcg_zero m, ?_, ?_⟩⟩
  · rw [hpcg_zero m, map_zero, sub_zero, div_self hb_pos.ne']; exact hε1
  · rw [relEnergyError_def, hpcg_zero m, sub_zero, div_self hen_pos.ne', ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hε0.le hε1
end KrylovProjectionAnalysis

end

end Papers.arxiv_1809_00828
