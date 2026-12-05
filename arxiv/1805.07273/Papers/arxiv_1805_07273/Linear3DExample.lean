module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1805_07273.Decomposition
public import Papers.arxiv_1805_07273.LinearSystems
public import Papers.arxiv_1805_07273.RiccatiOptimality

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Three-Dimensional Linear System Benchmark (Section IV.B)

This module formalizes Section IV.B (Eqs. (28)–(30)) of R. D. Brackston, A. Wynn, and
M. P. H. Stumpf, *Construction of quasi-potentials for stochastic dynamical systems: an
optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136, 2018):

1. Defines the `3 × 3` drift matrix `example3DA` (`A`) and the two-decimal gradient and curl
   matrices `example3DAg` (`A_g`) and `example3DAc` (`A_c`).
2. Verifies exact additive decomposition `example3DA = example3DAg + example3DAc`, symmetry of
   `example3DAg`, non-symmetry and non-antisymmetry of `example3DAc`, Hurwitz stability of
   `example3DA` via `isHurwitzStable_fin_three_iff_entries`, negative definiteness of
   `example3DAg`, and purely real negative eigenvalues of `example3DAg`.
3. Establishes existence of an exact orthogonal decomposition and Lyapunov quasi-potential for
   `example3DA` via `gramianRiccatiSol example3DA`, and computes its exact rational entries,
   proving off-diagonal fill-in (`P₊ 0 1 ≠ 0` despite `A 0 1 = A 1 0 = 0`).

## Main declarations

* `Papers.arxiv_1805_07273.example3DA`, `Papers.arxiv_1805_07273.example3DAg`,
  `Papers.arxiv_1805_07273.example3DAc`.
* `Papers.arxiv_1805_07273.example3DA_eq_add`,
  `Papers.arxiv_1805_07273.isHurwitzStable_example3DA`,
  `Papers.arxiv_1805_07273.neg_example3DAg_posDef`,
  `Papers.arxiv_1805_07273.example3DAg_eigval_neg`,
  `Papers.arxiv_1805_07273.exists_orthogonal_example3DA`,
  `Papers.arxiv_1805_07273.example3DA_orthogonal_posDef_entry_ne_zero`.

## Source correspondence

* Section IV.B (Eqs. (28)–(30)): `Papers.arxiv_1805_07273.example3DA`,
  `Papers.arxiv_1805_07273.example3DAg`, `Papers.arxiv_1805_07273.example3DAc`,
  `Papers.arxiv_1805_07273.example3DA_eq_add`,
  `Papers.arxiv_1805_07273.isHurwitzStable_example3DA`,
  `Papers.arxiv_1805_07273.neg_example3DAg_posDef`,
  `Papers.arxiv_1805_07273.example3DAg_eigval_neg`,
  `Papers.arxiv_1805_07273.exists_orthogonal_example3DA`,
  `Papers.arxiv_1805_07273.example3DA_orthogonal_posDef_entry_ne_zero`.
-/

public section

open Matrix
open scoped Matrix

noncomputable section

namespace Papers.arxiv_1805_07273

section Example3D

/-- Benchmark `3 × 3` linear drift matrix `A` with zero `(0, 1)` and `(1, 0)` entries. -/
def example3DA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -5 | 0, 1 => 0 | 0, 2 => 1 / 5
    | 1, 0 => 0 | 1, 1 => -(3 / 2) | 1, 2 => 3
    | 2, 0 => 1 / 2 | 2, 1 => -5 | 2, 2 => -1

/-- Definitional unfolding of `Papers.arxiv_1805_07273.example3DA`. -/
theorem example3DA_def :
    example3DA = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -5 | 0, 1 => 0 | 0, 2 => 1 / 5
      | 1, 0 => 0 | 1, 1 => -(3 / 2) | 1, 2 => 3
      | 2, 0 => 1 / 2 | 2, 1 => -5 | 2, 2 => -1 := by rfl

/-- Two-decimal symmetric gradient matrix `A_g` paired with `example3DA`. -/
def example3DAg : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(501 / 100) | 0, 1 => 14 / 100 | 0, 2 => 18 / 100
    | 1, 0 => 14 / 100 | 1, 1 => -(155 / 100) | 1, 2 => -(2 / 100)
    | 2, 0 => 18 / 100 | 2, 1 => -(2 / 100) | 2, 2 => -(94 / 100)

/-- Definitional unfolding of `Papers.arxiv_1805_07273.example3DAg`. -/
theorem example3DAg_def :
    example3DAg = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -(501 / 100) | 0, 1 => 14 / 100 | 0, 2 => 18 / 100
      | 1, 0 => 14 / 100 | 1, 1 => -(155 / 100) | 1, 2 => -(2 / 100)
      | 2, 0 => 18 / 100 | 2, 1 => -(2 / 100) | 2, 2 => -(94 / 100) := by rfl

/-- Two-decimal curl matrix `A_c` paired with `example3DA`. -/
def example3DAc : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 100 | 0, 1 => -(14 / 100) | 0, 2 => 2 / 100
    | 1, 0 => -(14 / 100) | 1, 1 => 5 / 100 | 1, 2 => 302 / 100
    | 2, 0 => 32 / 100 | 2, 1 => -(498 / 100) | 2, 2 => -(6 / 100)

/-- Definitional unfolding of `Papers.arxiv_1805_07273.example3DAc`. -/
theorem example3DAc_def :
    example3DAc = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 100 | 0, 1 => -(14 / 100) | 0, 2 => 2 / 100
      | 1, 0 => -(14 / 100) | 1, 1 => 5 / 100 | 1, 2 => 302 / 100
      | 2, 0 => 32 / 100 | 2, 1 => -(498 / 100) | 2, 2 => -(6 / 100) := by rfl

/-- Exact additive decomposition `example3DA = example3DAg + example3DAc`, together with symmetry
of `example3DAg`, non-symmetry of `example3DAc`, and non-antisymmetry of `example3DAc` (`(0, 2)`
and `(2, 0)` entries). -/
theorem example3DA_eq_add :
    example3DA = example3DAg + example3DAc ∧ example3DAg.IsSymm ∧
      ¬ example3DAc.IsSymm ∧ example3DAc 0 2 + example3DAc 2 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, example3DA_def, example3DAg_def, example3DAc_def,
        Matrix.of_apply] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.transpose_apply, example3DAg_def, Matrix.of_apply]
  · intro hsym
    have h02 := hsym.apply 0 2
    simp only [example3DAc_def, Matrix.of_apply] at h02
    norm_num at h02
  · simp only [example3DAc_def, Matrix.of_apply]
    norm_num

/-- `example3DA` is Hurwitz stable (verified via the `3 × 3` Routh–Hurwitz criterion). -/
theorem isHurwitzStable_example3DA : example3DA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  have htr : example3DA.trace = -(15 / 2) := by
    rw [Matrix.trace_fin_three]
    simp only [example3DA_def, Matrix.of_apply]
    norm_num
  have hm : (example3DA 0 0 * example3DA 1 1 - example3DA 0 1 * example3DA 1 0) +
      (example3DA 0 0 * example3DA 2 2 - example3DA 0 2 * example3DA 2 0) +
      (example3DA 1 1 * example3DA 2 2 - example3DA 1 2 * example3DA 2 1) = 289 / 10 := by
    simp only [example3DA_def, Matrix.of_apply]
    norm_num
  have hdet : example3DA.det = -(1647 / 20) := by
    rw [Matrix.det_fin_three]
    simp only [example3DA_def, Matrix.of_apply]
    norm_num
  rw [htr, hm, hdet]
  norm_num

/-- `-example3DAg` is positive definite (Sylvester completing-the-square verification). -/
theorem neg_example3DAg_posDef : (-example3DAg).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, example3DAg_def,
        Matrix.of_apply, star_trivial]
  · have hquad : star x ⬝ᵥ ((-example3DAg) *ᵥ x) =
        (501 / 100 : ℝ) * x 0 ^ 2 + (155 / 100 : ℝ) * x 1 ^ 2 + (94 / 100 : ℝ) * x 2 ^ 2 -
          (28 / 100 : ℝ) * x 0 * x 1 - (36 / 100 : ℝ) * x 0 * x 2 +
          (4 / 100 : ℝ) * x 1 * x 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.neg_apply, example3DAg_def, Matrix.of_apply]
      ring
    have hdecomp :
        (501 / 100 : ℝ) * x 0 ^ 2 + (155 / 100 : ℝ) * x 1 ^ 2 + (94 / 100 : ℝ) * x 2 ^ 2 -
          (28 / 100 : ℝ) * x 0 * x 1 - (36 / 100 : ℝ) * x 0 * x 2 +
          (4 / 100 : ℝ) * x 1 * x 2 =
        (501 / 100 : ℝ) * (x 0 - (14 / 501 : ℝ) * x 1 - (18 / 501 : ℝ) * x 2) ^ 2 +
          (1 / 5 : ℝ) * x 1 ^ 2 + (1 / 5 : ℝ) * x 2 ^ 2 +
          ((67439 / 50100 : ℝ) * x 1 ^ 2 + (5 / 167 : ℝ) * x 1 * x 2 +
            (245 / 334 : ℝ) * x 2 ^ 2) := by
      ring
    have hrem : 0 ≤ (67439 / 50100 : ℝ) * x 1 ^ 2 + (5 / 167 : ℝ) * x 1 * x 2 +
        (245 / 334 : ℝ) * x 2 ^ 2 := by
      nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 1 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hsum_pos : (501 / 100 : ℝ) * (x 0 - (14 / 501 : ℝ) * x 1 - (18 / 501 : ℝ) * x 2) ^ 2 +
        (1 / 5 : ℝ) * x 1 ^ 2 + (1 / 5 : ℝ) * x 2 ^ 2 > 0 := by
      by_cases h12 : x 1 = 0 ∧ x 2 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact h12.1
          · exact h12.2
        have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
        rw [h12.1, h12.2]
        nlinarith
      · have h12pos : 0 < (1 / 5 : ℝ) * x 1 ^ 2 + (1 / 5 : ℝ) * x 2 ^ 2 := by
          by_cases h1 : x 1 = 0
          · have h2 : x 2 ≠ 0 := fun h ↦ h12 ⟨h1, h⟩
            have h2sq : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
            rw [h1]
            nlinarith
          · have h1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
            nlinarith [sq_nonneg (x 2)]
        have hsq0 : 0 ≤ (501 / 100 : ℝ) *
            (x 0 - (14 / 501 : ℝ) * x 1 - (18 / 501 : ℝ) * x 2) ^ 2 := by positivity
        linarith
    linarith

/-- Every complex eigenpair `(z, v)` (`v ≠ 0`) of `example3DAg` has purely real, strictly
negative eigenvalue (`z.im = 0` and `z.re < 0`). -/
theorem example3DAg_eigval_neg {z : ℂ} {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (heig : (example3DAg.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.im = 0 ∧ z.re < 0 := by
  have hsym : example3DAg.IsSymm := example3DA_eq_add.2.1
  have him : z.im = 0 := isHermitian_real_eigval_re hsym hv heig
  refine ⟨him, ?_⟩
  let P : Matrix (Fin 3) (Fin 3) ℝ := -example3DAg
  let PC : Matrix (Fin 3) (Fin 3) ℂ := P.map (algebraMap ℝ ℂ)
  have hP_pd : P.PosDef := neg_example3DAg_posDef
  have hquad_pos : 0 < (star v ⬝ᵥ (PC *ᵥ v)).re := by
    let x : Fin 3 → ℝ := fun i ↦ (v i).re
    let y : Fin 3 → ℝ := fun i ↦ (v i).im
    have hv_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
    have hre : (star v ⬝ᵥ (PC *ᵥ v)).re = x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, PC, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      calc ∑ i : Fin 3, (starRingEnd ℂ (v i) * ∑ j : Fin 3, (P i j : ℂ) * v j).re
          = ∑ i : Fin 3, ∑ j : Fin 3, (x i * P i j * x j + y i * P i j * y j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Complex.re_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, x, y]
              ring
        _ = (∑ i : Fin 3, x i * ∑ j : Fin 3, P i j * x j) +
              (∑ i : Fin 3, y i * ∑ j : Fin 3, P i j * y j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hre]
    rcases hv_ne with hx | hy
    · have h1 : 0 < x ⬝ᵥ (P *ᵥ x) := by
        simpa [star_trivial] using hP_pd.dotProduct_mulVec_pos hx
      have h2 : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by
        simpa [star_trivial] using hP_pd.posSemidef.dotProduct_mulVec_nonneg y
      linarith
    · have h1 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
        simpa [star_trivial] using hP_pd.posSemidef.dotProduct_mulVec_nonneg x
      have h2 : 0 < y ⬝ᵥ (P *ᵥ y) := by
        simpa [star_trivial] using hP_pd.dotProduct_mulVec_pos hy
      linarith
  have hPC_eig : PC *ᵥ v = -(z • v) := by
    have hneg : PC = -(example3DAg.map (algebraMap ℝ ℂ)) := by
      ext i j
      simp [PC, P]
    rw [hneg, Matrix.neg_mulVec, heig]
  have hdot_eq : (star v ⬝ᵥ (PC *ᵥ v)).re = -z.re * (star v ⬝ᵥ v).re := by
    have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun i _ ↦ by ring
    rw [hPC_eig, dotProduct_neg, dotProduct_smul, smul_eq_mul, Complex.neg_re, Complex.mul_re,
      hnorm_im, mul_zero, sub_zero]
    ring
  have hnorm_nn : 0 ≤ (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin 3, Complex.normSq (v i) := by
      simp [dotProduct, Complex.normSq_apply]
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)
  rw [hdot_eq] at hquad_pos
  nlinarith

/-- For `example3DA`, `P₊ = gramianRiccatiSol example3DA` provides an exact positive-definite
orthogonal decomposition and Lyapunov potential `U(x) = (1 / 2) xᵀ P₊ x`, and every complex
eigenvalue of the corresponding remainder matrix `example3DA + P₊` has zero real part. -/
theorem exists_orthogonal_example3DA :
    let P := gramianRiccatiSol example3DA
    P.PosDef ∧
      IsOrthogonal (linearDrift example3DA) (quadPotential P) ∧
      IsLyapunovPotential (linearDrift example3DA) (quadPotential P) ∧
      ∀ (z : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        ((example3DA + P).map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re = 0 := by
  intro P
  have hPD : P.PosDef := gramianRiccatiSol_posDef isHurwitzStable_example3DA
  obtain ⟨horth, hlyap⟩ := isOrthogonal_gramianRiccatiSol isHurwitzStable_example3DA
  have hPsym : P.IsSymm := gramianRiccatiSol_isSymm isHurwitzStable_example3DA
  have hAnti : ((-P) * (example3DA + P))ᵀ = -((-P) * (example3DA + P)) := by
    have hPanti := (isOrthogonal_linear_quadPotential_iff_antisymm example3DA hPsym).mp horth
    calc ((-P) * (example3DA + P))ᵀ
        = -(P * (example3DA + P))ᵀ := by rw [Matrix.neg_mul, Matrix.transpose_neg]
      _ = -(-(P * (example3DA + P))) := by rw [hPanti]
      _ = -((-P) * (example3DA + P)) := by rw [Matrix.neg_mul]
  refine ⟨hPD, horth, hlyap, fun z v hv heig ↦ ?_⟩
  exact eigval_re_eq_zero_of_isOrthogonal_posDef (A_g := -P) (by simpa using hPD) hAnti hv heig

/-- **Exact rational solution and off-diagonal fill-in**: `example3DA` has zero `(0, 1)` and
`(1, 0)` entries, yet its unique positive-definite orthogonal quadratic potential matrix
`P₊ = gramianRiccatiSol example3DA` satisfies `P₊ 0 1 = -(1117521285 / 8209069561) ≠ 0`, so every
positive-definite orthogonal quadratic potential for `example3DA` has a nonzero `x₁ x₂` cross
term. -/
theorem example3DA_orthogonal_posDef_entry_ne_zero :
    example3DA 0 1 = 0 ∧ example3DA 1 0 = 0 ∧
      gramianRiccatiSol example3DA 0 1 = -(1117521285 / 8209069561 : ℝ) ∧
      ∀ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef →
        IsOrthogonal (linearDrift example3DA) (quadPotential P) →
          P 0 1 = -(1117521285 / 8209069561 : ℝ) ∧ P 0 1 ≠ 0 := by
  let W₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1486931 / 14757120 | 0, 1 => 3181 / 368928 | 0, 2 => 56095 / 2951424
      | 1, 0 => 3181 / 368928 | 1, 1 => 477539 / 1475712 | 1, 2 => -(14365 / 2951424)
      | 2, 0 => 56095 / 2951424 | 2, 1 => -(14365 / 2951424) | 2, 2 => 450167 / 843264
  let P₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 41109282510 / 8209069561
      | 0, 1 => -(1117521285 / 8209069561)
      | 0, 2 => -(1473788550 / 8209069561)
      | 1, 0 => -(1117521285 / 8209069561)
      | 1, 1 => 25432264383 / 16418139122
      | 1, 2 => 155722905 / 8209069561
      | 2, 0 => -(1473788550 / 8209069561)
      | 2, 1 => 155722905 / 8209069561
      | 2, 2 => 7742607006 / 8209069561
  have hlyap : example3DA * W₀ + W₀ * example3DAᵀ = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply,
        example3DA_def, W₀, Matrix.of_apply] <;>
      norm_num
  have hW_eq : infiniteControllabilityGramian example3DA (1 : Matrix (Fin 3) (Fin 3) ℝ) = W₀ :=
    (isHurwitzStable_example3DA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      (by simpa using hlyap)).symm
  have hmul : W₀ * ((2 : ℝ) • P₀) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        Matrix.one_apply, W₀, P₀, Matrix.of_apply] <;>
      norm_num
  have hW_inv : W₀⁻¹ = (2 : ℝ) • P₀ := Matrix.inv_eq_right_inv hmul
  have hP_eq : gramianRiccatiSol example3DA = P₀ := by
    rw [gramianRiccatiSol_def, hW_eq, hW_inv, smul_smul]
    norm_num
  have h01 : gramianRiccatiSol example3DA 0 1 = -(1117521285 / 8209069561 : ℝ) := by
    rw [hP_eq]
    simp [P₀]
  refine ⟨by simp [example3DA_def], by simp [example3DA_def], h01, fun P hP_pd horth ↦ ?_⟩
  have hP_ric : P = gramianRiccatiSol example3DA :=
    gramianRiccatiSol_eq_of_isOrthogonal_posDef isHurwitzStable_example3DA hP_pd horth
  have hP01 : P 0 1 = -(1117521285 / 8209069561 : ℝ) := by
    rw [hP_ric, h01]
  exact ⟨hP01, by rw [hP01]; norm_num⟩

end Example3D

end Papers.arxiv_1805_07273
