module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Exponential Decay, Jordan Blocks, and 2×2 Block Reduction

This module develops the general matrix-exponential and block-spectral decay machinery used in
Section 7, Appendix B, and Appendix C of Aaron Defazio, *On the Curved Geometry of Accelerated
Optimization* (`arXiv:1812.04634`, NeurIPS 2019 camera-ready), under standard Lean axioms:

1. **Matrix exponential decay (Lemma 2, `lem:ode-exp`)**: proves `linearODE_eq_exp_mulVec` and
   `linearODE_eq_exp_mulVec_real` (`u(t) - u* = exp(t • A) (u(0) - u*)`), the spectral
   operator-norm bound `‖exp(t • A)‖ ≤ ‖U‖ * ‖U⁻¹‖ * exp(-t * ρ)` for non-normal diagonalizable
   matrices, the unit-prefactor decay bound in the `U`-transformed norm, and `lemma_ode_exp_decay`.
2. **Zero-discriminant `2 × 2` Jordan block exponential decay**: shows that when the discriminant
   vanishes, `T - ν • 1` is nilpotent of index `≤ 2` and `exp(t • T) = exp(t * ν) • (1 + t • N)`,
   yielding `norm_exp_smul_le_of_disc_zero` whenever `ν ≤ -(ρ + ε)` with `ε > 0`.
3. **Orthogonal and `2 × 2` block-diagonal reduction**: conjugates `2 × 2` block matrices by
   `diag(U, U)` and interleaves coordinates via `blockInterleaveEquiv`, proves
   `norm_blockDiagonal'_le`, `exp_smul_blockDiagonal'`, `fin_two_charpoly_eq_zero`,
   `fin_two_eigenvalue_re_le`, and `decay_exists_const_of_block_twoByTwo_general`.
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

namespace Papers.arxiv_1812_04634

open scoped Matrix Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Matrix Exponential Decay for Linear ODEs (Lemma 2) -/

section MatrixExpDecay

private noncomputable def mulVecBilinCLM (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    Matrix m m 𝕜 →L[ℝ] (m → 𝕜) →L[ℝ] (m → 𝕜) :=
  let f : Matrix m m 𝕜 →ₗ[ℝ] (m → 𝕜) →ₗ[ℝ] (m → 𝕜) :=
    LinearMap.mk₂ ℝ (fun A v ↦ A *ᵥ v) Matrix.add_mulVec
      (fun r A v ↦ by
        change (r • A) *ᵥ v = r • (A *ᵥ v)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.smul_mulVec,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)])
      Matrix.mulVec_add
      (fun r A v ↦ by
        change A *ᵥ (r • v) = r • (A *ᵥ v)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.mulVec_smul,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  LinearMap.mkContinuousOfExistsBound₂ f <| by
    refine ⟨Fintype.card m, fun A v ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hnorm : ‖(A *ᵥ v) i‖ ≤ ∑ j : m, ‖A i j‖ * ‖v j‖ := by
      simpa [Matrix.mulVec, dotProduct] using
        norm_sum_le (Finset.univ : Finset m) (fun j ↦ A i j * v j)
    have hbound : ∑ j : m, ‖A i j‖ * ‖v j‖ ≤ ∑ _j : m, ‖A‖ * ‖v‖ :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul (Matrix.norm_apply_le_l2_opNorm A i j) (norm_le_pi_norm v j)
          (norm_nonneg _) (norm_nonneg _)
    calc
      ‖f A v i‖ = ‖(A *ᵥ v) i‖ := rfl
      _ ≤ ∑ j : m, ‖A i j‖ * ‖v j‖ := hnorm
      _ ≤ ∑ _j : m, ‖A‖ * ‖v‖ := hbound
      _ = (Fintype.card m : ℝ) * ‖A‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma linearODE_eq_exp_mulVec_rclike {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix m m 𝕜) (u : ℝ → (m → 𝕜)) (uStar : m → 𝕜)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) (t : ℝ) :
    u t - uStar = NormedSpace.exp (t • A) *ᵥ (u 0 - uStar) := by
  let φ : ℝ → (m → 𝕜) := fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (u s - uStar)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hexp0 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (NormedSpace.exp ((t - s) • A) * A) (t - s) :=
      hasDerivAt_exp_smul_const A (t - s)
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      simpa [Function.comp_def, neg_one_smul] using hexp0.scomp s hsub
    have hu' : HasDerivAt (fun r : ℝ ↦ u r - uStar) (A *ᵥ (u s - uStar)) s :=
      (hu s).sub_const uStar
    have hclm := (mulVecBilinCLM 𝕜 m).hasFDerivAt.comp_hasDerivAt s hexp
    have hprod := hclm.clm_apply hu'
    have hzero : mulVecBilinCLM 𝕜 m (-(NormedSpace.exp ((t - s) • A) * A)) (u s - uStar) +
        mulVecBilinCLM 𝕜 m (NormedSpace.exp ((t - s) • A)) (A *ᵥ (u s - uStar)) = 0 := by
      change -(NormedSpace.exp ((t - s) • A) * A) *ᵥ (u s - uStar) +
        NormedSpace.exp ((t - s) • A) *ᵥ (A *ᵥ (u s - uStar)) = 0
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
    change HasDerivAt (fun r : ℝ ↦ mulVecBilinCLM 𝕜 m (NormedSpace.exp ((t - r) • A))
      (u r - uStar)) 0 s
    exact hzero ▸ hprod
  have hdiff : Differentiable ℝ φ := fun s ↦ (hφ_deriv s).differentiableAt
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero hdiff (fun s ↦ (hφ_deriv s).deriv) t 0
  simpa [φ] using hconst

/-- Closed-form solution of an autonomous inhomogeneous linear ODE `u' = A *ᵥ (u - u*)` over `ℂ`:
`u(t) - u* = NormedSpace.exp (t • A) *ᵥ (u(0) - u*)`. -/
theorem linearODE_eq_exp_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u : ℝ → (m → ℂ)) (uStar : m → ℂ)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) (t : ℝ) :
    u t - uStar = NormedSpace.exp (t • A) *ᵥ (u 0 - uStar) :=
  linearODE_eq_exp_mulVec_rclike A u uStar hu t

/-- Closed-form solution of an autonomous inhomogeneous linear ODE `u' = A *ᵥ (u - u*)` over `ℝ`:
`u(t) - u* = NormedSpace.exp (t • A) *ᵥ (u(0) - u*)`. -/
theorem linearODE_eq_exp_mulVec_real {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (u : ℝ → (m → ℝ)) (uStar : m → ℝ)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) (t : ℝ) :
    u t - uStar = NormedSpace.exp (t • A) *ᵥ (u 0 - uStar) :=
  linearODE_eq_exp_mulVec_rclike A u uStar hu t

private lemma norm_diagonal_exp_le {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℂ) (ρ : ℝ) (hd : ∀ j, (d j).re ≤ -ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.diagonal (NormedSpace.exp (t • d))‖ ≤ Real.exp (-t * ρ) := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  intro j
  have hj : (NormedSpace.exp (t • d)) j = Complex.exp ((t : ℂ) * d j) := by
    simp [Pi.coe_exp, Complex.real_smul, Complex.exp_eq_exp_ℂ]
  rw [hj, Complex.norm_exp]
  have hre : ((t : ℂ) * d j).re ≤ -t * ρ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hd j]
  exact Real.exp_le_exp.mpr hre

private lemma inv_mul_exp_smul_eq_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (U : (Matrix m m ℂ)ˣ) (d : m → ℂ)
    (hdiag : (↑U⁻¹ : Matrix m m ℂ) * A * (U : Matrix m m ℂ) = Matrix.diagonal d) (t : ℝ) :
    (↑U⁻¹ : Matrix m m ℂ) * NormedSpace.exp (t • A) =
      Matrix.diagonal (NormedSpace.exp (t • d)) * (↑U⁻¹ : Matrix m m ℂ) := by
  have hconj : (↑U⁻¹ : Matrix m m ℂ) * (t • A) * (U : Matrix m m ℂ) =
      Matrix.diagonal (t • d) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hdiag, ← Matrix.diagonal_smul]
  have hexp_conj := Matrix.exp_units_conj' U (t • A)
  rw [hconj, Matrix.exp_diagonal] at hexp_conj
  calc
    (↑U⁻¹ : Matrix m m ℂ) * NormedSpace.exp (t • A) =
        ((↑U⁻¹ : _) * NormedSpace.exp (t • A) * (U : _)) * (↑U⁻¹ : _) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = Matrix.diagonal (NormedSpace.exp (t • d)) * (↑U⁻¹ : Matrix m m ℂ) := by rw [← hexp_conj]

/-- Spectral operator-norm bound for a diagonalizable complex matrix `A` satisfying
`(↑U⁻¹) * A * U = diagonal d` with `∀ j, (d j).re ≤ -ρ`: for every `t ≥ 0`,
`‖NormedSpace.exp (t • A)‖ ≤ ‖(U : Matrix m m ℂ)‖ * ‖(↑U⁻¹ : Matrix m m ℂ)‖ * Real.exp (-t * ρ)`. -/
theorem norm_exp_smul_le_of_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (U : (Matrix m m ℂ)ˣ) (d : m → ℂ) (ρ : ℝ)
    (hdiag : (↑U⁻¹ : Matrix m m ℂ) * A * (U : Matrix m m ℂ) = Matrix.diagonal d)
    (hd : ∀ j, (d j).re ≤ -ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤
      ‖(U : Matrix m m ℂ)‖ * ‖(↑U⁻¹ : Matrix m m ℂ)‖ * Real.exp (-t * ρ) := by
  let Umat : Matrix m m ℂ := U
  let Uinv : Matrix m m ℂ := ↑U⁻¹
  have hexpA : NormedSpace.exp (t • A) =
      Umat * Matrix.diagonal (NormedSpace.exp (t • d)) * Uinv := by
    calc
      NormedSpace.exp (t • A) = Umat * (Uinv * NormedSpace.exp (t • A)) := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      _ = Umat * Matrix.diagonal (NormedSpace.exp (t • d)) * Uinv := by
        rw [inv_mul_exp_smul_eq_diagonal A U d hdiag t, Matrix.mul_assoc]
  have hdiag_norm : ‖Matrix.diagonal (NormedSpace.exp (t • d))‖ ≤ Real.exp (-t * ρ) :=
    norm_diagonal_exp_le d ρ hd ht
  calc
    ‖NormedSpace.exp (t • A)‖ =
        ‖Umat * Matrix.diagonal (NormedSpace.exp (t • d)) * Uinv‖ := by rw [hexpA]
    _ ≤ ‖Umat * Matrix.diagonal (NormedSpace.exp (t • d))‖ * ‖Uinv‖ := norm_mul_le _ _
    _ ≤ (‖Umat‖ * ‖Matrix.diagonal (NormedSpace.exp (t • d))‖) * ‖Uinv‖ := by
      gcongr; exact norm_mul_le _ _
    _ ≤ (‖Umat‖ * Real.exp (-t * ρ)) * ‖Uinv‖ := by gcongr
    _ = ‖Umat‖ * ‖Uinv‖ * Real.exp (-t * ρ) := by ring

/-- In the eigenvector-transformed Euclidean norm `v ↦ ‖WithLp.toLp 2 ((↑U⁻¹) *ᵥ v)‖`, any
solution to `u' = A *ᵥ (u - u*)` decays with unit prefactor `1`:
`‖WithLp.toLp 2 ((↑U⁻¹) *ᵥ (u t - u*))‖ ≤`
`  Real.exp (-t * ρ) * ‖WithLp.toLp 2 ((↑U⁻¹) *ᵥ (u 0 - u*))‖`. -/
theorem norm_transformed_sub_le_of_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (U : (Matrix m m ℂ)ˣ) (d : m → ℂ) (ρ : ℝ)
    (hdiag : (↑U⁻¹ : Matrix m m ℂ) * A * (U : Matrix m m ℂ) = Matrix.diagonal d)
    (hd : ∀ j, (d j).re ≤ -ρ) (u : ℝ → (m → ℂ)) (uStar : m → ℂ)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ (u t - uStar))‖ ≤
      Real.exp (-t * ρ) * ‖WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ (u 0 - uStar))‖ := by
  have hvec : (↑U⁻¹ : Matrix m m ℂ) *ᵥ (u t - uStar) =
      Matrix.diagonal (NormedSpace.exp (t • d)) *ᵥ ((↑U⁻¹ : Matrix m m ℂ) *ᵥ (u 0 - uStar)) := by
    rw [linearODE_eq_exp_mulVec A u uStar hu t, Matrix.mulVec_mulVec,
      inv_mul_exp_smul_eq_diagonal A U d hdiag t, ← Matrix.mulVec_mulVec]
  let w : EuclideanSpace ℂ m := WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ (u 0 - uStar))
  have hmul_le := Matrix.l2_opNorm_mulVec (Matrix.diagonal (NormedSpace.exp (t • d))) w
  have hw_eq : (EuclideanSpace.equiv m ℂ).symm
      (Matrix.diagonal (NormedSpace.exp (t • d)) *ᵥ w) =
      WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ (u t - uStar)) := by rw [hvec]; rfl
  rw [hw_eq] at hmul_le
  exact hmul_le.trans (mul_le_mul_of_nonneg_right (norm_diagonal_exp_le d ρ hd ht) (norm_nonneg w))

/-- **Lemma 2 (`lem:ode-exp`), complex form**: for a diagonalizable matrix
`A : Matrix m m ℂ` with `(↑U⁻¹) * A * U = diagonal d` and `∀ j, (d j).re ≤ -ρ`, any solution to
`u' = A *ᵥ (u - u*)` satisfies
`‖WithLp.toLp 2 (u t - u*)‖ ≤ ‖U‖ * ‖U⁻¹‖ * Real.exp (-t * ρ) * ‖WithLp.toLp 2 (u 0 - u*)‖`
for all `t ≥ 0`. -/
theorem lemma_ode_exp_decay_complex {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (U : (Matrix m m ℂ)ˣ) (d : m → ℂ) (ρ : ℝ)
    (hdiag : (↑U⁻¹ : Matrix m m ℂ) * A * (U : Matrix m m ℂ) = Matrix.diagonal d)
    (hd : ∀ j, (d j).re ≤ -ρ) (u : ℝ → (m → ℂ)) (uStar : m → ℂ)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (u t - uStar)‖ ≤
      ‖(U : Matrix m m ℂ)‖ * ‖(↑U⁻¹ : Matrix m m ℂ)‖ * Real.exp (-t * ρ) *
        ‖WithLp.toLp 2 (u 0 - uStar)‖ := by
  rw [linearODE_eq_exp_mulVec A u uStar hu t]
  let w : EuclideanSpace ℂ m := WithLp.toLp 2 (u 0 - uStar)
  have hmul_le := Matrix.l2_opNorm_mulVec (NormedSpace.exp (t • A)) w
  have hw_eq : (EuclideanSpace.equiv m ℂ).symm (NormedSpace.exp (t • A) *ᵥ w) =
      WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ (u 0 - uStar)) := rfl
  rw [hw_eq] at hmul_le
  exact hmul_le.trans
    (mul_le_mul_of_nonneg_right (norm_exp_smul_le_of_conj_diagonal A U d ρ hdiag hd ht)
      (norm_nonneg w))

/-- Continuous real-linear embedding `(m → ℝ) →L[ℝ] (m → ℂ)` lifting real vectors to complex
vectors. -/
@[expose] noncomputable def liftRealVecCLM (m : Type*) : (m → ℝ) →L[ℝ] (m → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- Definitional unfolding of `liftRealVecCLM`. -/
theorem liftRealVecCLM_def (m : Type*) :
    liftRealVecCLM m =
      ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) :=
  rfl

/-- Coordinate evaluation of `liftRealVecCLM`. -/
@[simp]
theorem liftRealVecCLM_apply {m : Type*} (v : m → ℝ) (i : m) :
    liftRealVecCLM m v i = (v i : ℂ) :=
  rfl

private lemma norm_toLp_liftRealVec {m : Type*} [Fintype m] (v : m → ℝ) :
    ‖WithLp.toLp 2 (liftRealVecCLM m v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, liftRealVecCLM_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Lemma 2 (`lem:ode-exp`), real ODE form**: if `A : Matrix m m ℝ` is diagonalizable
over `ℂ` via `(↑U⁻¹) * A.map Complex.ofReal * U = diagonal d` with `∀ j, (d j).re ≤ -ρ`, then for
`C = ‖(U : Matrix m m ℂ)‖ * ‖(↑U⁻¹ : Matrix m m ℂ)‖`, every solution `u : ℝ → (m → ℝ)` to
`u' = A *ᵥ (u - u*)` satisfies
`‖WithLp.toLp 2 (u t - u*)‖ ≤ C * Real.exp (-t * ρ) * ‖WithLp.toLp 2 (u 0 - u*)‖`
for all `t ≥ 0`, and decays with unit prefactor `1` in the `U`-transformed Euclidean norm. -/
theorem lemma_ode_exp_decay {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (U : (Matrix m m ℂ)ˣ) (d : m → ℂ) (ρ : ℝ)
    (hdiag : (↑U⁻¹ : Matrix m m ℂ) * A.map Complex.ofReal * (U : Matrix m m ℂ) =
      Matrix.diagonal d)
    (hd : ∀ j, (d j).re ≤ -ρ) (u : ℝ → (m → ℝ)) (uStar : m → ℝ)
    (hu : ∀ t : ℝ, HasDerivAt u (A *ᵥ (u t - uStar)) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (u t - uStar)‖ ≤
        ‖(U : Matrix m m ℂ)‖ * ‖(↑U⁻¹ : Matrix m m ℂ)‖ * Real.exp (-t * ρ) *
          ‖WithLp.toLp 2 (u 0 - uStar)‖ ∧
      ‖WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ liftRealVecCLM m (u t - uStar))‖ ≤
        Real.exp (-t * ρ) *
          ‖WithLp.toLp 2 ((↑U⁻¹ : Matrix m m ℂ) *ᵥ liftRealVecCLM m (u 0 - uStar))‖ := by
  let uℂ : ℝ → (m → ℂ) := fun s ↦ liftRealVecCLM m (u s)
  let uStarℂ : m → ℂ := liftRealVecCLM m uStar
  have huℂ : ∀ s : ℝ, HasDerivAt uℂ ((A.map Complex.ofReal) *ᵥ (uℂ s - uStarℂ)) s := by
    intro s
    have h1 := (liftRealVecCLM m).hasFDerivAt.comp_hasDerivAt s (hu s)
    have h2 : liftRealVecCLM m (A *ᵥ (u s - uStar)) =
        (A.map Complex.ofReal) *ᵥ (uℂ s - uStarℂ) := by
      ext i; simp [uℂ, uStarℂ, liftRealVecCLM_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    simpa [uℂ, Function.comp_def, h2] using h1
  have hsub : ∀ s : ℝ, uℂ s - uStarℂ = liftRealVecCLM m (u s - uStar) := by
    intro s; ext i; simp [uℂ, uStarℂ, liftRealVecCLM_apply]
  have h1 := lemma_ode_exp_decay_complex (A.map Complex.ofReal) U d ρ hdiag hd uℂ uStarℂ huℂ ht
  have h2 := norm_transformed_sub_le_of_conj_diagonal (A.map Complex.ofReal) U d ρ hdiag hd
    uℂ uStarℂ huℂ ht
  rw [hsub t, hsub 0, norm_toLp_liftRealVec, norm_toLp_liftRealVec] at h1
  rw [hsub t, hsub 0] at h2
  exact ⟨h1, h2⟩

end MatrixExpDecay

/-! ### 2. Zero-Discriminant `2 × 2` Jordan Block Exponential Decay -/

section JordanTwoByTwo

/-- When the characteristic discriminant of `T : Matrix (Fin 2) (Fin 2) ℝ` vanishes, setting
`ν = (T 0 0 + T 1 1) / 2` and `N = T - ν • 1` yields `N * N = 0` and
`Commute (ν • 1) N`. -/
theorem fin_two_nilpotent_of_disc_zero (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0) :
    let ν : ℝ := (T 0 0 + T 1 1) / 2
    let N : Matrix (Fin 2) (Fin 2) ℝ := T - ν • 1
    N * N = 0 ∧ Commute (ν • (1 : Matrix (Fin 2) (Fin 2) ℝ)) N := by
  intro ν N
  refine ⟨?_, (Commute.one_left N).smul_left ν⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [N, ν, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
      smul_eq_mul, mul_one, mul_zero, sub_zero, Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · linear_combination hdisc / 4
  · ring
  · ring
  · linear_combination hdisc / 4

/-- Closed-form matrix exponential for a zero-discriminant real `2 × 2` matrix `T`:
`NormedSpace.exp (t • T) = Real.exp (t * ν) • (1 + t • N)` where `ν = (T 0 0 + T 1 1) / 2` and
`N = T - ν • 1`. -/
theorem exp_smul_fin_two_of_disc_zero (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0) (t : ℝ) :
    let ν : ℝ := (T 0 0 + T 1 1) / 2
    let N : Matrix (Fin 2) (Fin 2) ℝ := T - ν • 1
    NormedSpace.exp (t • T) = Real.exp (t * ν) • (1 + t • N) := by
  intro ν N
  obtain ⟨hNN, _⟩ := fin_two_nilpotent_of_disc_zero T hdisc
  have hT : T = ν • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
    simp only [N]
    abel
  have htT : t • T = (t * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N := by
    rw [hT, smul_add, smul_smul]
  have hcomm : Commute ((t * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • N) :=
    ((Commute.one_left _).smul_left _).smul_right _
  have hexp_scalar : NormedSpace.exp ((t * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (t * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdiag : (t * ν) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ t * ν) := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    · simp [hij]
  have hpow2 : (t • N) ^ 2 = 0 := by
    rw [sq, Matrix.mul_smul, Matrix.smul_mul, hNN, smul_zero, smul_zero]
  have hpow_ge : ∀ k : ℕ, 2 ≤ k → (t • N) ^ k = 0 := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [pow_add, hpow2]
  have hexp_nil : NormedSpace.exp (t • N) = 1 + t • N := by
    rw [NormedSpace.exp_eq_tsum_rat]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    · intro k hk
      have hk2 : 2 ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
      rw [hpow_ge k hk2, smul_zero]
  rw [htT, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar, hexp_nil, smul_mul_assoc, one_mul]

/-- Exponential decay bound for a zero-discriminant `2 × 2` Jordan block: if
`ν = (T 0 0 + T 1 1) / 2 ≤ -(ρ + ε)` with `0 < ε`, then there exists `C ≥ 1` such that
`‖NormedSpace.exp (t • T)‖ ≤ C * Real.exp (-t * ρ)` for all `t ≥ 0`. -/
theorem norm_exp_smul_le_of_disc_zero (T : Matrix (Fin 2) (Fin 2) ℝ) {ρ ε : ℝ}
    (hdisc : (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0)
    (hε : 0 < ε) (hν : (T 0 0 + T 1 1) / 2 ≤ -(ρ + ε)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • T)‖ ≤ C * Real.exp (-t * ρ) := by
  let ν : ℝ := (T 0 0 + T 1 1) / 2
  let N : Matrix (Fin 2) (Fin 2) ℝ := T - ν • 1
  let C : ℝ := max (‖N‖ / ε) 1
  refine ⟨C, le_max_right _ _, fun t ht ↦ ?_⟩
  have hNC : ‖N‖ ≤ C * ε := (div_le_iff₀ hε).mp (le_max_left _ _)
  have h1C : 1 ≤ C := le_max_right _ _
  have hnorm_sum : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N‖ ≤ 1 + t * ‖N‖ := by
    calc ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N‖
      _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖t • N‖ := norm_add_le _ _
      _ ≤ 1 + ‖t • N‖ := add_le_add_left Matrix.l2_opNorm_one_le _
      _ = 1 + t * ‖N‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  have hpoly_exp : 1 + t * ‖N‖ ≤ C * Real.exp (ε * t) := by
    have h1 : 1 + t * ‖N‖ ≤ C * (1 + ε * t) := by
      have ht_mul : t * ‖N‖ ≤ t * (C * ε) := mul_le_mul_of_nonneg_left hNC ht
      linarith
    have h2 : 1 + ε * t ≤ Real.exp (ε * t) := by linarith [Real.add_one_le_exp (ε * t)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hexp_pos : 0 < Real.exp (t * ν) := Real.exp_pos _
  have hexp_le : Real.exp (t * ν) * Real.exp (ε * t) ≤ Real.exp (-t * ρ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc t * ν + ε * t = t * (ν + ε) := by ring
      _ ≤ t * (-ρ) := mul_le_mul_of_nonneg_left (by have hν' : ν ≤ -(ρ + ε) := hν; linarith) ht
      _ = -t * ρ := by ring
  calc ‖NormedSpace.exp (t • T)‖
    _ = ‖Real.exp (t * ν) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N)‖ := by
      rw [exp_smul_fin_two_of_disc_zero T hdisc t]
    _ = Real.exp (t * ν) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N‖ := by
      rw [norm_smul, Real.norm_of_nonneg hexp_pos.le]
    _ ≤ Real.exp (t * ν) * (C * Real.exp (ε * t)) :=
      mul_le_mul_of_nonneg_left (hnorm_sum.trans hpoly_exp) hexp_pos.le
    _ = C * (Real.exp (t * ν) * Real.exp (ε * t)) := by ring
    _ ≤ C * Real.exp (-t * ρ) := mul_le_mul_of_nonneg_left hexp_le (by linarith)

end JordanTwoByTwo

/-! ### 3. Orthogonal Eigen-Decomposition and `2 × 2` Block Reduction -/

section BlockReduction

/-- Right orthogonality identity `Q * Qᵀ = 1` for a real unitary matrix `Q`. -/
theorem unitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) :
    Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

/-- Left orthogonality identity `Qᵀ * Q = 1` for a real unitary matrix `Q`. -/
theorem unitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) :
    Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

/-- Orthogonal diagonalization `Uᵀ * H * U = diagonal hH.eigenvalues` of a real symmetric
matrix `H`. -/
theorem conj_eigenvectorUnitary_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ * H *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      Matrix.diagonal hH.eigenvalues := by
  simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hH.conjStarAlgAut_star_eigenvectorUnitary

/-- Orthogonal diagonalization `Uᵀ * H⁻¹ * U = diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)` when
all eigenvalues of `H` are strictly positive. -/
theorem conj_eigenvectorUnitary_inv_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hpos : ∀ i, 0 < hH.eigenvalues i) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ * H⁻¹ *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) := by
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU := hH.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose_self hU
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hU
  have hH_eq : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    calc H = (U * Uᵀ) * H * (U * Uᵀ) := by rw [hUU, one_mul, mul_one]
      _ = U * (Uᵀ * H * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
        rw [conj_eigenvectorUnitary_eq_diagonal hH]
  have hHinv : H⁻¹ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
    apply Matrix.inv_eq_right_inv
    calc H * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ)
      _ = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ) := by rw [← hH_eq]
      _ = U * (Matrix.diagonal hH.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hH.eigenvalues *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * Uᵀ := by rw [hUtU, mul_one]
      _ = U * 1 * Uᵀ := by
        congr 2; rw [Matrix.diagonal_mul_diagonal]
        ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp [mul_inv_cancel₀ (hpos i).ne']
        · simp [hij]
      _ = 1 := by rw [mul_one, hUU]
  calc Uᵀ * H⁻¹ * U
    _ = Uᵀ * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ) * U := by rw [hHinv]
    _ = (Uᵀ * U) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * (Uᵀ * U) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) := by rw [hUtU, one_mul, mul_one]

/-- Interleaving equivalence `(Σ _ : Fin n, Fin 2) ≃ (Fin n ⊕ Fin n)` pairing coordinate `i`
of the primal block `Sum.inl i` and the dual/momentum block `Sum.inr i`. -/
@[expose] def blockInterleaveEquiv (n : ℕ) : (Σ _ : Fin n, Fin 2) ≃ (Fin n ⊕ Fin n) where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun s := match s with
    | Sum.inl i => ⟨i, 0⟩
    | Sum.inr i => ⟨i, 1⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases j <;> rfl
  right_inv s := by rcases s with i | i <;> rfl

private lemma fromBlocks_diagonal_submatrix_blockInterleaveEquiv (n : ℕ)
    (a₁₁ a₁₂ a₂₁ a₂₂ : Fin n → ℝ) :
    (Matrix.fromBlocks (Matrix.diagonal a₁₁) (Matrix.diagonal a₁₂)
        (Matrix.diagonal a₂₁) (Matrix.diagonal a₂₂)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦
        Matrix.of ![![a₁₁ i, a₁₂ i], ![a₂₁ i, a₂₂ i]] := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.submatrix_apply, blockInterleaveEquiv, Equiv.coe_fn_mk]
  rcases eq_or_ne i₁ i₂ with rfl | hi
  · fin_cases j₁ <;> fin_cases j₂ <;> simp [Matrix.blockDiagonal'_apply]
  · fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi, hi]

/-- Block-orthogonal matrix unit `diag(U, U)` in `(Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ`
formed from the eigenvector unitary `U` of a symmetric matrix `H`. -/
noncomputable def blockOrthogonalUnit {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ :=
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let hU := hH.eigenvectorUnitary.2
  ⟨Matrix.fromBlocks U 0 0 U, Matrix.fromBlocks Uᵀ 0 0 Uᵀ,
    by
      rw [Matrix.fromBlocks_multiply]
      simp [U, unitary_mul_transpose_self hU, Matrix.fromBlocks_one],
    by
      rw [Matrix.fromBlocks_multiply]
      simp [U, unitary_transpose_mul_self hU, Matrix.fromBlocks_one]⟩

/-- Conjugating a `2 × 2` block matrix `fromBlocks B₁₁ B₁₂ B₂₁ B₂₂` by `blockOrthogonalUnit hH`
and interleaving coordinates produces a block-diagonal matrix of `2 × 2` real blocks whenever each
`B_rs` is diagonalized by `U = hH.eigenvectorUnitary`. -/
theorem conj_blockOrthogonalUnit_fromBlocks {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℝ)
    (a₁₁ a₁₂ a₂₁ a₂₂ : Fin n → ℝ)
    (h₁₁ : ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * B₁₁ *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal a₁₁)
    (h₁₂ : ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * B₁₂ *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal a₁₂)
    (h₂₁ : ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * B₂₁ *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal a₂₁)
    (h₂₂ : ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * B₂₂ *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal a₂₂) :
    ((↑(blockOrthogonalUnit hH)⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *
        (blockOrthogonalUnit hH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦
        Matrix.of ![![a₁₁ i, a₁₂ i], ![a₂₁ i, a₂₂ i]] := by
  have hconj :
      (↑(blockOrthogonalUnit hH)⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *
        (blockOrthogonalUnit hH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      Matrix.fromBlocks (Matrix.diagonal a₁₁) (Matrix.diagonal a₁₂)
        (Matrix.diagonal a₂₁) (Matrix.diagonal a₂₂) := by
    simp only [blockOrthogonalUnit, Units.inv_mk, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, h₁₁, h₁₂, h₂₁, h₂₂]
  rw [hconj, fromBlocks_diagonal_submatrix_blockInterleaveEquiv]

/-- Characteristic equation `ν ^ 2 - (a + d) * ν + (a * d - b * c) = 0` for any complex
eigenvalue `ν` of a real `2 × 2` matrix `T`. -/
theorem fin_two_charpoly_eq_zero (T : Matrix (Fin 2) (Fin 2) ℝ) (ν : ℂ)
    (hν : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (T.map Complex.ofReal) *ᵥ v = ν • v) :
    ν ^ 2 - ((T 0 0 + T 1 1 : ℝ) : ℂ) * ν +
      ((T 0 0 * T 1 1 - T 0 1 * T 1 0 : ℝ) : ℂ) = 0 := by
  obtain ⟨v, hv0, hv⟩ := hν
  set a : ℂ := (T 0 0 : ℂ); set b : ℂ := (T 0 1 : ℂ)
  set c : ℂ := (T 1 0 : ℂ); set d : ℂ := (T 1 1 : ℂ)
  have h0' : (ν - a) * v 0 = b * v 1 := by
    have hv0' : a * v 0 + b * v 1 = ν * v 0 := by
      simpa [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    linear_combination -hv0'
  have h1' : (ν - d) * v 1 = c * v 0 := by
    have hv1' : c * v 0 + d * v 1 = ν * v 1 := by
      simpa [c, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    linear_combination -hv1'
  have hpoly0 : (ν ^ 2 - (a + d) * ν + (a * d - b * c)) * v 0 = 0 := by
    linear_combination (ν - d) * h0' + b * h1'
  have hpoly1 : (ν ^ 2 - (a + d) * ν + (a * d - b * c)) * v 1 = 0 := by
    linear_combination (ν - a) * h1' + c * h0'
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv0; ext i; fin_cases i <;> simp [h.1, h.2]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  rcases hv_or with hv0' | hv1'
  · exact (mul_eq_zero.mp hpoly0).resolve_right hv0'
  · exact (mul_eq_zero.mp hpoly1).resolve_right hv1'

/-- Sharp real-part bound for any complex eigenvalue `ν` of a real `2 × 2` matrix `T`:
- if the discriminant `Δ = (a + d)^2 - 4(ad - bc) ≤ 0`, then `ν.re = (a + d) / 2`;
- if `0 ≤ Δ`, then `ν.re ≤ ((a + d) + Real.sqrt Δ) / 2`. -/
theorem fin_two_eigenvalue_re_le (T : Matrix (Fin 2) (Fin 2) ℝ) (ν : ℂ)
    (hν : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (T.map Complex.ofReal) *ᵥ v = ν • v) :
    let tr : ℝ := T 0 0 + T 1 1
    let det : ℝ := T 0 0 * T 1 1 - T 0 1 * T 1 0
    let disc : ℝ := tr ^ 2 - 4 * det
    (disc ≤ 0 → ν.re = tr / 2) ∧ (0 ≤ disc → ν.re ≤ (tr + Real.sqrt disc) / 2) := by
  intro tr det disc
  have hchar := fin_two_charpoly_eq_zero T ν hν
  set w : ℂ := 2 * ν - (tr : ℂ)
  have hw_sq : w ^ 2 = (disc : ℂ) := by
    simp only [w, disc, tr, det, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hchar
    linear_combination 4 * hchar
  have hw_re : w.re = 2 * ν.re - tr := by simp [w]
  refine ⟨fun hdisc ↦ ?_, fun hdisc ↦ ?_⟩
  · have hsq : w ^ 2 = (Complex.I * (Real.sqrt (-disc) : ℂ)) ^ 2 := by
      rw [hw_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hdisc)]
      simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hw | hw
    · have h0 : w.re = 0 := by simp [hw]
      linarith
    · have h0 : w.re = 0 := by simp [hw]
      linarith
  · have hsq : w ^ 2 = ((Real.sqrt disc : ℂ)) ^ 2 := by
      rw [hw_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdisc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hw | hw
    · have hre : w.re = Real.sqrt disc := by simp [hw]
      linarith
    · have hre : w.re = -Real.sqrt disc := by simp [hw]
      linarith [Real.sqrt_nonneg disc]

/-- A real `2 × 2` matrix with nonzero characteristic discriminant is diagonalizable over `ℂ`. -/
theorem fin_two_isDiagonalizable_of_disc_ne_zero (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) ≠ 0) :
    (T.map Complex.ofReal).IsDiagonalizable := by
  rw [PaperLib.Matrix.isDiagonalizable_fin_two_iff (by norm_num : (2 : ℂ) ≠ 0)]
  right
  have hdisc' : (T 0 0 - T 1 1) ^ 2 + 4 * T 0 1 * T 1 0 ≠ 0 := by convert hdisc using 1; ring
  have hcast : (((T 0 0 - T 1 1) ^ 2 + 4 * T 0 1 * T 1 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdisc'
  simpa using hcast

/-- Spectral operator-norm bound for a block-diagonal real matrix: if `0 ≤ C` and every block `B i`
satisfies `‖B i‖ ≤ C`, then `‖Matrix.blockDiagonal' B‖ ≤ C`. -/
theorem norm_blockDiagonal'_le {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i : ι, Matrix (m i) (m i) ℝ) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i, ‖B i‖ ≤ C) :
    ‖Matrix.blockDiagonal' B‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hmul : ∀ (i : ι) (j : m i),
      (Matrix.blockDiagonal' B *ᵥ x.ofLp) ⟨i, j⟩ = (B i *ᵥ fun k : m i ↦ x ⟨i, k⟩) j := by
    intro i j
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Fintype.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply]
    · intro i' hi'
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne B j k hi'.symm, zero_mul]
  have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (Matrix.blockDiagonal' B)) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hlhs : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (Matrix.blockDiagonal' B)) x‖ ^ 2 =
        ∑ i : ι, ‖WithLp.toLp 2 (B i *ᵥ fun k : m i ↦ x ⟨i, k⟩)‖ ^ 2 := by
      change ‖WithLp.toLp (2 : ENNReal) (Matrix.blockDiagonal' B *ᵥ x.ofLp)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [hmul i j]
    have hblock_le : ∀ i : ι,
        ‖WithLp.toLp (2 : ENNReal) (B i *ᵥ fun k : m i ↦ x ⟨i, k⟩)‖ ^ 2 ≤
          C ^ 2 * ∑ k : m i, ‖x ⟨i, k⟩‖ ^ 2 := fun i ↦ by
      let xi : EuclideanSpace ℝ (m i) := WithLp.toLp 2 (fun k : m i ↦ x ⟨i, k⟩)
      have h2 := (Matrix.l2_opNorm_mulVec (B i) xi).trans
        (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg xi))
      have hsq_i := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg xi))).mpr h2
      rwa [mul_pow, EuclideanSpace.norm_sq_eq xi] at hsq_i
    calc
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.blockDiagonal' B)) x‖ ^ 2 =
          ∑ i : ι, ‖WithLp.toLp 2 (B i *ᵥ fun k : m i ↦ x ⟨i, k⟩)‖ ^ 2 := hlhs
      _ ≤ ∑ i : ι, C ^ 2 * ∑ k : m i, ‖x ⟨i, k⟩‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hblock_le i
      _ = C ^ 2 * ∑ i : ι, ∑ k : m i, ‖x ⟨i, k⟩‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = C ^ 2 * ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_sigma]
      _ = (C * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hsq

/-- Matrix exponential commutes with scalar multiplication and `Matrix.blockDiagonal'`:
`NormedSpace.exp (t • Matrix.blockDiagonal' T) =`
`  Matrix.blockDiagonal' fun i ↦ NormedSpace.exp (t • T i)`. -/
theorem exp_smul_blockDiagonal' {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (T : ∀ i : ι, Matrix (m i) (m i) ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.blockDiagonal' T) =
      Matrix.blockDiagonal' fun i ↦ NormedSpace.exp (t • T i) := by
  have hsmul : t • Matrix.blockDiagonal' T = Matrix.blockDiagonal' (fun i ↦ t • T i) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h : i₁ = i₂
    · subst h; simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  rw [hsmul, Matrix.exp_blockDiagonal']
  congr 1; funext i
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hcast : ∀ (k : ℕ) (M : Matrix (m i) (m i) ℝ),
      (k.factorial : ℚ)⁻¹ • M = (k.factorial : ℝ)⁻¹ • M := by
    intro k M; ext a b; simp [Rat.smul_def]
  have hs : Summable fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (fun j : ι ↦ t • T j) ^ k :=
    Pi.summable.mpr fun j ↦ by
      have hj := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • T j)
      simpa only [Pi.pow_apply, Pi.smul_apply] using
        hj.congr fun k ↦ by ext a b; simp [Rat.smul_def]
  exact ((hs.hasSum.map (Pi.evalAddMonoidHom (fun j ↦ Matrix (m j) (m j) ℝ) i)
    (continuous_apply i)).tsum_eq.symm).trans
    (tsum_congr fun k ↦ hcast k ((t • T i) ^ k))

private lemma exp_continuous_realRingHom {A B : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℝ B]
    (φ : A →+* B) (hcont : Continuous φ)
    (hsmul : ∀ (r : ℝ) (x : A), φ (r • x) = r • φ x) (x : A) :
    φ (NormedSpace.exp x) = NormedSpace.exp (φ x) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hx := NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  exact (hx.hasSum.map φ.toAddMonoidHom hcont).tsum_eq.symm.trans
    (tsum_congr fun k ↦ by change φ ((k.factorial : ℝ)⁻¹ • x ^ k) = _; rw [hsmul, map_pow])

private lemma exp_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) :=
  exp_continuous_realRingHom Complex.ofRealHom.mapMatrix
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)))
    (fun r M ↦ by ext i j; simp [Complex.real_smul]) A

private lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  let ψ : Matrix α α ℝ →+* Matrix β β ℝ := (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toRingHom
  have hcont : Continuous ψ := by
    change Continuous fun (M : Matrix α α ℝ) (i j : β) ↦ M (e i) (e j)
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp (continuous_apply (e i))
  exact (exp_continuous_realRingHom ψ hcont (fun r M ↦ by ext i j; rfl) A).symm

private lemma l2_opNorm_le_map_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    ‖A‖ ≤ ‖A.map Complex.ofReal‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xℂ : EuclideanSpace ℂ m := WithLp.toLp 2 (liftRealVecCLM m x.ofLp)
  have hxnorm : ‖xℂ‖ = ‖x‖ := by simpa [xℂ] using norm_toLp_liftRealVec x.ofLp
  have hmul : liftRealVecCLM m (A *ᵥ x.ofLp) = (A.map Complex.ofReal) *ᵥ xℂ.ofLp := by
    ext i; simp [xℂ, liftRealVecCLM_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
  have hvec_norm :
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ =
        ‖WithLp.toLp 2 ((A.map Complex.ofReal) *ᵥ xℂ.ofLp)‖ := by
    change ‖WithLp.toLp (2 : ENNReal) (A *ᵥ x.ofLp)‖ = _
    rw [← norm_toLp_liftRealVec (A *ᵥ x.ofLp), hmul]
  have hbound := Matrix.l2_opNorm_mulVec (A.map Complex.ofReal) xℂ
  have hEq : (EuclideanSpace.equiv m ℂ).symm ((A.map Complex.ofReal) *ᵥ xℂ.ofLp) =
      WithLp.toLp 2 ((A.map Complex.ofReal) *ᵥ xℂ.ofLp) := rfl
  rw [hEq] at hbound; rw [hvec_norm, ← hxnorm]; exact hbound

private lemma l2_opNorm_submatrix_equiv_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ α := WithLp.toLp 2 (fun a : α ↦ x (e.symm a))
  have hynorm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, y]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hmul : ∀ b : β, (A.submatrix e e *ᵥ x.ofLp) b = (A *ᵥ y.ofLp) (e b) := fun b ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e (fun c ↦ A (e b) (e c) * x.ofLp c)
      (fun d ↦ A (e b) d * y.ofLp d) fun c ↦ by simp [y]
  have hvec_norm :
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A.submatrix e e)) x‖ =
        ‖WithLp.toLp 2 (A *ᵥ y.ofLp)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp (2 : ENNReal) (A.submatrix e e *ᵥ x.ofLp)‖ ^ 2 = _
    simp only [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e _ _ fun b ↦ by simp [hmul b]
  have hbound := Matrix.l2_opNorm_mulVec A y
  have hEq : (EuclideanSpace.equiv α ℝ).symm (A *ᵥ y.ofLp) = WithLp.toLp 2 (A *ᵥ y.ofLp) := rfl
  rw [hEq] at hbound; rw [hvec_norm, ← hynorm]; exact hbound

private lemma eigenvalue_of_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) (P : (Matrix m m ℂ)ˣ) (d : m → ℂ)
    (hP : (↑P⁻¹ : Matrix m m ℂ) * B * (P : Matrix m m ℂ) = Matrix.diagonal d) (j : m) :
    ∃ v : m → ℂ, v ≠ 0 ∧ B *ᵥ v = d j • v := by
  let v : m → ℂ := (P : Matrix m m ℂ) *ᵥ Pi.single j 1
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h1 : (↑P⁻¹ : Matrix m m ℂ) *ᵥ v = Pi.single j (1 : ℂ) := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1; simpa using congrFun h1 j
  · have hBP : B * (P : Matrix m m ℂ) = (P : Matrix m m ℂ) * Matrix.diagonal d := by
      calc B * (P : Matrix m m ℂ)
        _ = (P : Matrix m m ℂ) * ((↑P⁻¹ : Matrix m m ℂ) * B * (P : Matrix m m ℂ)) := by
          simp [Matrix.mul_assoc]
        _ = (P : Matrix m m ℂ) * Matrix.diagonal d := by rw [hP]
    have hdiag_single : Matrix.diagonal d *ᵥ (Pi.single j 1 : m → ℂ) = d j • Pi.single j 1 := by
      ext k; rcases eq_or_ne k j with rfl | hkj <;> simp [Matrix.mulVec_diagonal, *]
    calc B *ᵥ v
      _ = (B * (P : Matrix m m ℂ)) *ᵥ Pi.single j 1 := by dsimp [v]; rw [Matrix.mulVec_mulVec]
      _ = (P : Matrix m m ℂ) *ᵥ (Matrix.diagonal d *ᵥ Pi.single j 1) := by
        rw [hBP, Matrix.mulVec_mulVec]
      _ = d j • v := by rw [hdiag_single, Matrix.mulVec_smul]

/-- Mixed diagonalizable / zero-discriminant Jordan-block exponential decay theorem: if `W`
conjugates `M` to the interleaved block-diagonal matrix `blockDiagonal' T`, and each `2 × 2`
block `T i` is either diagonalizable over `ℂ` with eigenvalue real parts `≤ -ρ` or has
vanishing discriminant with `(T i 0 0 + T i 1 1) / 2 ≤ -(ρ + ε)` (`0 < ε`), then there exists
`C ≥ 1` such that every solution `u` to `u' = M *ᵥ (u - u*)` satisfies
`‖WithLp.toLp 2 (u t - u*)‖ ≤ C * Real.exp (-t * ρ) * ‖WithLp.toLp 2 (u 0 - u*)‖` for `t ≥ 0`.
-/
theorem decay_exists_const_of_block_twoByTwo_general {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (W : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ)
    (T : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ)
    (hW : ((↑W⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
        (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) = Matrix.blockDiagonal' T)
    (hT : ∀ i : Fin n,
      (((T i).map Complex.ofReal).IsDiagonalizable ∧
        ∀ ν : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ((T i).map Complex.ofReal) *ᵥ v = ν • v) →
          ν.re ≤ -ρ) ∨
      ((T i 0 0 + T i 1 1) ^ 2 - 4 * (T i 0 0 * T i 1 1 - T i 0 1 * T i 1 0) = 0 ∧
        ∃ ε > 0, (T i 0 0 + T i 1 1) / 2 ≤ -(ρ + ε))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (M *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C * Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ := by
  have hblock : ∀ i : Fin n, ∃ Ci : ℝ, 1 ≤ Ci ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • T i)‖ ≤ Ci * Real.exp (-t * ρ) := by
    intro i
    rcases hT i with ⟨hdiag, heig⟩ | ⟨hdisc, ε, hε, hν⟩
    · obtain ⟨P, d, hP⟩ := (PaperLib.Matrix.isDiagonalizable_iff _).mp hdiag
      have hd : ∀ j : Fin 2, (d j).re ≤ -ρ := fun j ↦
        heig (d j) (eigenvalue_of_conj_diagonal _ P d hP j)
      let Pmat : Matrix (Fin 2) (Fin 2) ℂ := P
      let Pinv : Matrix (Fin 2) (Fin 2) ℂ := ↑P⁻¹
      refine ⟨‖Pmat‖ * ‖Pinv‖, ?_, fun t ht ↦ ?_⟩
      · calc (1 : ℝ) = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by simp
          _ = ‖Pmat * Pinv‖ := by simp [Pmat, Pinv]
          _ ≤ ‖Pmat‖ * ‖Pinv‖ := norm_mul_le _ _
      · have hnorm_le := l2_opNorm_le_map_ofReal (NormedSpace.exp (t • T i))
        have hmap : (NormedSpace.exp (t • T i)).map Complex.ofReal =
            NormedSpace.exp (t • (T i).map Complex.ofReal) := by
          rw [exp_map_ofReal]; congr 1; ext a b; simp [Complex.real_smul]
        rw [hmap] at hnorm_le
        exact hnorm_le.trans (norm_exp_smul_le_of_conj_diagonal _ P d ρ hP hd ht)
    · exact norm_exp_smul_le_of_disc_zero (T i) hdisc hε hν
  choose Ci hCi1 hCibound using hblock
  let Cblock : ℝ := 1 + ∑ i : Fin n, Ci i
  have hCblock_pos : 1 ≤ Cblock := by
    have hsum : 0 ≤ ∑ i : Fin n, Ci i :=
      Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hCi1 i)
    dsimp only [Cblock]
    linarith
  have hCblock_ge : ∀ i : Fin n, Ci i ≤ Cblock := fun i ↦ by
    have hle : Ci i ≤ ∑ j : Fin n, Ci j :=
      Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hCi1 j)) (Finset.mem_univ i)
    dsimp only [Cblock]
    linarith
  let Wmat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := W
  let Winv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := ↑W⁻¹
  let C : ℝ := max 1 (‖Wmat‖ * ‖Winv‖ * Cblock)
  refine ⟨C, le_max_left _ _, fun u uStar hu t ht ↦ ?_⟩
  let Bconj : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Winv * M * Wmat
  have hBconj_eq : Bconj = (Matrix.blockDiagonal' T).submatrix
      (blockInterleaveEquiv n).symm (blockInterleaveEquiv n).symm := by
    dsimp [Bconj, Wmat, Winv]; rw [← hW]; ext a b; simp [Matrix.submatrix_apply]
  have hexp_M : NormedSpace.exp (t • M) = Wmat * NormedSpace.exp (t • Bconj) * Winv := by
    have hconj_t : Winv * (t • M) * Wmat = t • Bconj := by
      simp only [Bconj, Wmat, Winv]; rw [Matrix.mul_smul, Matrix.smul_mul]
    have hexp_conj := Matrix.exp_units_conj' W (t • M)
    rw [show (↑W⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * (t • M) *
      (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = t • Bconj from hconj_t] at hexp_conj
    calc NormedSpace.exp (t • M)
      _ = Wmat * (Winv * NormedSpace.exp (t • M) * Wmat) * Winv := by
        simp [Wmat, Winv, Matrix.mul_assoc]
      _ = Wmat * NormedSpace.exp (t • Bconj) * Winv := by rw [hexp_conj]
  have hexp_Bconj : NormedSpace.exp (t • Bconj) =
      (Matrix.blockDiagonal' fun i : Fin n ↦ NormedSpace.exp (t • T i)).submatrix
        (blockInterleaveEquiv n).symm (blockInterleaveEquiv n).symm := by
    have hsmul : t • Bconj = (t • Matrix.blockDiagonal' T).submatrix
        (blockInterleaveEquiv n).symm (blockInterleaveEquiv n).symm := by rw [hBconj_eq]; rfl
    rw [hsmul, exp_submatrix_equiv, exp_smul_blockDiagonal']
  have hnorm_Bconj : ‖NormedSpace.exp (t • Bconj)‖ ≤ Cblock * Real.exp (-t * ρ) := by
    rw [hexp_Bconj]
    refine (l2_opNorm_submatrix_equiv_le _ _).trans ?_
    refine norm_blockDiagonal'_le _ (mul_nonneg (by linarith) (Real.exp_nonneg _)) fun i ↦ ?_
    exact (hCibound i t ht).trans (mul_le_mul_of_nonneg_right (hCblock_ge i) (Real.exp_nonneg _))
  have hnorm_M : ‖NormedSpace.exp (t • M)‖ ≤ C * Real.exp (-t * ρ) := by
    have hle1 : ‖NormedSpace.exp (t • M)‖ ≤ ‖Wmat‖ * ‖NormedSpace.exp (t • Bconj)‖ * ‖Winv‖ := by
      rw [hexp_M]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hle2 : ‖Wmat‖ * ‖NormedSpace.exp (t • Bconj)‖ * ‖Winv‖ ≤
        (‖Wmat‖ * ‖Winv‖ * Cblock) * Real.exp (-t * ρ) := by
      calc ‖Wmat‖ * ‖NormedSpace.exp (t • Bconj)‖ * ‖Winv‖
        _ ≤ ‖Wmat‖ * (Cblock * Real.exp (-t * ρ)) * ‖Winv‖ := by gcongr
        _ = (‖Wmat‖ * ‖Winv‖ * Cblock) * Real.exp (-t * ρ) := by ring
    exact hle1.trans (hle2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  rw [linearODE_eq_exp_mulVec_real M u uStar hu t]
  let w : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (u 0 - uStar)
  have hmul_le := Matrix.l2_opNorm_mulVec (NormedSpace.exp (t • M)) w
  have hw_eq : (EuclideanSpace.equiv (Fin n ⊕ Fin n) ℝ).symm
      (NormedSpace.exp (t • M) *ᵥ w) =
      WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ (u 0 - uStar)) := rfl
  rw [hw_eq] at hmul_le
  exact hmul_le.trans (mul_le_mul_of_nonneg_right hnorm_M (norm_nonneg w))

/-- Exponential decay prefactor existence when every `2 × 2` block `T i` is diagonalizable over
`ℂ` with eigenvalue real parts `≤ -ρ`. -/
theorem decay_exists_const_of_block_twoByTwo {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (W : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ)
    (T : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ)
    (hW : ((↑W⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
        (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) = Matrix.blockDiagonal' T)
    (hT_diag : ∀ i, ((T i).map Complex.ofReal).IsDiagonalizable)
    (hT_eig : ∀ i (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ((T i).map Complex.ofReal) *ᵥ v = ν • v) → ν.re ≤ -ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (M *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C * Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ :=
  decay_exists_const_of_block_twoByTwo_general M W T ρ hW
    (fun i ↦ Or.inl ⟨hT_diag i, hT_eig i⟩)

/-- Complex diagonalizability of `M` when `W` conjugates `M` to the interleaved `2 × 2`
block-diagonal matrix `blockDiagonal' T` and each block `T i` is diagonalizable over `ℂ`. -/
theorem isDiagonalizable_of_block_twoByTwo {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (W : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ)
    (T : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hW : ((↑W⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
        (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) = Matrix.blockDiagonal' T)
    (hT_diag : ∀ i, ((T i).map Complex.ofReal).IsDiagonalizable) :
    (M.map Complex.ofReal).IsDiagonalizable := by
  let Wℂ : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ :=
    Units.map (Complex.ofRealHom.mapMatrix.toMonoidHom) W
  have hWℂ : ((↑Wℂ⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) * M.map Complex.ofReal *
      (Wℂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦ (T i).map Complex.ofReal := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) hW
    ext p q; by_cases hpq : p.fst = q.fst <;>
      simpa [Wℂ, Matrix.submatrix_apply, Matrix.mul_apply, Complex.ofReal_sum,
        Matrix.blockDiagonal'_apply, hpq] using congrFun (congrFun h1 p) q
  rw [← PaperLib.Matrix.isDiagonalizable_conj_iff (M.map Complex.ofReal) Wℂ,
    ← PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff _ (blockInterleaveEquiv n),
    hWℂ, PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]
  exact hT_diag

end BlockReduction

end Papers.arxiv_1812_04634
