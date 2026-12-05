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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1805_07273.Decomposition
public import Papers.arxiv_1805_07273.LinearSystems

import PaperLib.Analysis.ODE.Observability
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Gramian Riccati Solution and Trace-Maximization Optimality for Linear Systems

This module formalizes Section III.C.3 (Footnote 3), the third part of Section IV.A
(Eqs. (26)–(27)), and Appendix A (Lemma 1, Eq. (A1); Remark 1, Eq. (A4)) of R. D. Brackston,
A. Wynn, and M. P. H. Stumpf, *Construction of quasi-potentials for stochastic dynamical systems:
an optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136, 2018):

1. **Gramian Riccati solution and normal-matrix simplification (Section IV.A, Eqs. (26)–(27))**:
   for any Hurwitz-stable `A`, defines
   `gramianRiccatiSol A := (1 / 2 : ℝ) • (infiniteControllabilityGramian A 1)⁻¹`, proves
   `(gramianRiccatiSol A).PosDef`, `2 • P₊^2 + P₊ * A + Aᵀ * P₊ = 0`, global orthogonality,
   normal-matrix simplification `gramianRiccatiSol A = -(1 / 2) • (A + Aᵀ)` and sparsity
   preservation, and uniqueness among positive-definite orthogonal quadratic potentials. Also
   documents the sign discrepancy in the paper's `A_g` formula (`(1/2) W⁻¹` vs `-(1/2) W⁻¹`).
2. **Trace-maximization Riccati optimality (Appendix A, Lemma 1, Eq. (A1) & Remark 1, Eq. (A4))**:
   for every Hurwitz-stable `A` and symmetric `P` satisfying `xᵀ P (A + P) x ≤ 0`
   (`IsRiccatiOptFeasible A P`), proves `(gramianRiccatiSol A - P).PosSemidef` directly in Lean
   (via Hurwitz stability of `B := -(A + 2 • P₊)`, `CFC.sqrt` factorization, and
   `infiniteControllabilityGramian` uniqueness), hence `P.trace ≤ (gramianRiccatiSol A).trace`,
   any trace-maximizing `P` coincides with `gramianRiccatiSol A`, and the diagonal-bound Remark 1
   estimate `∑ ε_i ≤ (1 / 2) P.trace ≤ P.trace`.

## Main declarations

* `Papers.arxiv_1805_07273.gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.posDef_infiniteControllabilityGramian_one`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_posDef`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_riccati_eq`,
  `Papers.arxiv_1805_07273.isOrthogonal_gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_sign_counterexample`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_normal`,
  `Papers.arxiv_1805_07273.quadPotential_gramianRiccatiSol_of_normal`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_off_diag_zero_of_normal`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_isOrthogonal_posDef`.
* `Papers.arxiv_1805_07273.IsRiccatiOptFeasible`,
  `Papers.arxiv_1805_07273.isRiccatiOptFeasible_iff_dotProduct`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_sub_posSemidef`,
  `Papers.arxiv_1805_07273.trace_le_trace_gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.riccatiOpt_eq_gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.riccatiRealOpt_trace_bound`.

## Source correspondence

* Section III.C.3 (Footnote 3) & Section IV.A (Eqs. (26)–(27)):
  `Papers.arxiv_1805_07273.gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_riccati_eq`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_normal`,
  `Papers.arxiv_1805_07273.quadPotential_gramianRiccatiSol_of_normal`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_off_diag_zero_of_normal`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_isOrthogonal_posDef`.
* Appendix A (Lemma 1, Eq. (A1); Remark 1, Eq. (A4)):
  `Papers.arxiv_1805_07273.IsRiccatiOptFeasible`,
  `Papers.arxiv_1805_07273.isRiccatiOptFeasible_iff_dotProduct`,
  `Papers.arxiv_1805_07273.gramianRiccatiSol_sub_posSemidef`,
  `Papers.arxiv_1805_07273.trace_le_trace_gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.riccatiOpt_eq_gramianRiccatiSol`,
  `Papers.arxiv_1805_07273.riccatiRealOpt_trace_bound`.

## Formalization notes

* Section IV.A writes `A_g = (1 / 2) W⁻¹` (`W = ∫₀^∞ e^{At} e^{Aᵀ t} dt`) in Eq. (26) and
  `A_g = (1 / 2)(A + A^*) x` in Eq. (27); the sign compatible with `U(x) = -(1 / 2) xᵀ A_g x ≥ 0`
  and `A x = -∇ U + A_c x` is `A_g = -(1 / 2) W⁻¹` (reducing to `(1 / 2)(A + A^*)` without `x`
  when `A` is normal; see `Papers.arxiv_1805_07273.gramianRiccatiSol_sign_counterexample`).
-/

public section

open Filter Matrix MatrixOrder Topology
open scoped InnerProductSpace Matrix ComplexOrder

noncomputable section

namespace Papers.arxiv_1805_07273

/-! ### 1. Gramian Riccati Solution and Normal Simplification -/

section GramianRiccati

/-- Canonical Gramian Riccati matrix `P₊ := (1 / 2) • W⁻¹`, where
`W = infiniteControllabilityGramian A 1 = ∫₀^∞ e^{t A} e^{t Aᵀ} dt`.
For `U(x) = (1 / 2) xᵀ P₊ x = -(1 / 2) xᵀ (-P₊) x`, this gives `A_g = -P₊ = -(1 / 2) W⁻¹`. -/
def gramianRiccatiSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Definitional unfolding of `Papers.arxiv_1805_07273.gramianRiccatiSol`. -/
theorem gramianRiccatiSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    gramianRiccatiSol A =
      (1 / 2 : ℝ) • (infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
  rfl

private lemma isControllable_one_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsControllable (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  simpa using Matrix.mulVec_mem_reachableSubmodule A (1 : Matrix (Fin n) (Fin n) ℝ) x

/-- For any Hurwitz-stable matrix `A`, `W = infiniteControllabilityGramian A 1` is positive
definite. -/
theorem posDef_infiniteControllabilityGramian_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHurwitzStable) :
    (infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  hA.posDef_infiniteControllabilityGramian (isControllable_one_matrix A)

/-- For any Hurwitz-stable `A`, `gramianRiccatiSol A` is positive definite (and symmetric). -/
theorem gramianRiccatiSol_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    (gramianRiccatiSol A).PosDef := by
  rw [gramianRiccatiSol_def]
  exact (posDef_infiniteControllabilityGramian_one hA).inv.smul (by norm_num)

/-- Symmetry of `gramianRiccatiSol A` for Hurwitz-stable `A`. -/
theorem gramianRiccatiSol_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    (gramianRiccatiSol A).IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using (gramianRiccatiSol_posDef hA).1

/-- For any Hurwitz-stable `A`, `P₊ = gramianRiccatiSol A` solves the continuous algebraic
Riccati equation `2 P₊² + P₊ A + Aᵀ P₊ = 0`. -/
theorem gramianRiccatiSol_riccati_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    (2 : ℝ) • (gramianRiccatiSol A) ^ 2 + gramianRiccatiSol A * A +
      Aᵀ * gramianRiccatiSol A = 0 := by
  let W : Matrix (Fin n) (Fin n) ℝ :=
    infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ)
  have hW_pd : W.PosDef := posDef_infiniteControllabilityGramian_one hA
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit
  have hlyap : A * W + W * Aᵀ = -1 := by
    simpa [W] using
      hA.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix (Fin n) (Fin n) ℝ)
  have hW_ric : W⁻¹ * A + Aᵀ * W⁻¹ = -(W⁻¹ * W⁻¹) := by
    have hleft := congrArg (fun M ↦ W⁻¹ * M * W⁻¹) hlyap
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one] at hleft
    rw [Matrix.mul_nonsing_inv _ hW_det, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul] at hleft
    exact hleft
  rw [gramianRiccatiSol_def, smul_pow, pow_two W⁻¹, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : (2 : ℝ) * ((1 / 2 : ℝ) ^ 2) = 1 / 2 := by norm_num
  rw [h2, ← smul_add, ← smul_add, add_assoc]
  change (1 / 2 : ℝ) • (W⁻¹ * W⁻¹ + (W⁻¹ * A + Aᵀ * W⁻¹)) = 0
  rw [hW_ric, add_neg_cancel, smul_zero]

/-- For any Hurwitz-stable `A`, the potential `U(x) = (1 / 2) xᵀ (gramianRiccatiSol A) x`
is a globally orthogonal Lyapunov quasi-potential for `linearDrift A`. -/
theorem isOrthogonal_gramianRiccatiSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) :
    IsOrthogonal (linearDrift A) (quadPotential (gramianRiccatiSol A)) ∧
      IsLyapunovPotential (linearDrift A) (quadPotential (gramianRiccatiSol A)) := by
  have horth : IsOrthogonal (linearDrift A) (quadPotential (gramianRiccatiSol A)) :=
    (isOrthogonal_linear_quadPotential_iff A (gramianRiccatiSol_isSymm hA)).mpr
      (gramianRiccatiSol_riccati_eq hA)
  refine ⟨horth, horth.isSubOrthogonal.isLyapunovPotential fun x ↦ ?_⟩
  simp only [quadPotential_apply]
  have hq : 0 ≤ (fun i ↦ x i) ⬝ᵥ (gramianRiccatiSol A *ᵥ fun i ↦ x i) := by
    simpa [star_trivial] using (gramianRiccatiSol_posDef hA).posSemidef.dotProduct_mulVec_nonneg _
  positivity

/-- Sign-convention counterexample: for `n = 1` and `A = -1`, `W = (1 / 2) • 1` gives
`gramianRiccatiSol A = 1` (`A_g = -1`), whereas choosing `A_g = +(1 / 2) • W⁻¹` in
`U(x) = -(1 / 2) xᵀ A_g x` yields `U(x1) < 0` and positive curl inner product at `x1 = ![1]`. -/
theorem gramianRiccatiSol_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let W : Matrix (Fin 1) (Fin 1) ℝ :=
      infiniteControllabilityGramian A (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let x1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
    W = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      gramianRiccatiSol A = 1 ∧
      quadPotential (-((1 / 2 : ℝ) • W⁻¹)) x1 < 0 ∧
      0 < ⟪gradient (quadPotential (-((1 / 2 : ℝ) • W⁻¹))) x1,
        curlComponent (linearDrift A) (quadPotential (-((1 / 2 : ℝ) • W⁻¹))) x1⟫_ℝ := by
  intro A W x1
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hW_eq : W = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine (hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_).symm
    simp only [A, Matrix.neg_mul, Matrix.one_mul, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.mul_neg, Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    simp
    norm_num
  have hP_eq : gramianRiccatiSol A = 1 := by
    rw [gramianRiccatiSol_def]
    change (1 / 2 : ℝ) • W⁻¹ = 1
    rw [hW_eq]
    have hinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    rw [hinv, smul_smul]
    norm_num
  refine ⟨hW_eq, hP_eq, ?_, ?_⟩
  · have hP : -((1 / 2 : ℝ) • W⁻¹) = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← gramianRiccatiSol_def A, hP_eq]
    rw [hP]
    simp [quadPotential_apply, x1, dotProduct, Matrix.mulVec]
  · have hP : -((1 / 2 : ℝ) • W⁻¹) = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← gramianRiccatiSol_def A, hP_eq]
    rw [hP, inner_gradient_quadPotential_curlComponent A Matrix.isSymm_one.neg]
    simp [A, x1, dotProduct, Matrix.mulVec, pow_two]
    norm_num

/-- **Normal-matrix simplification**: if `A` is Hurwitz stable and normal (`A * Aᵀ = Aᵀ * A`),
then `-(A + Aᵀ)` is positive definite, `infiniteControllabilityGramian A 1 = (-(A + Aᵀ))⁻¹`, and
`gramianRiccatiSol A = -(1 / 2 : ℝ) • (A + Aᵀ)` (equivalently `A_g = (1 / 2) • (A + Aᵀ)`). -/
theorem gramianRiccatiSol_eq_of_normal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hnorm : A * Aᵀ = Aᵀ * A) :
    (-(A + Aᵀ)).PosDef ∧
      infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ) = (-(A + Aᵀ))⁻¹ ∧
      gramianRiccatiSol A = -(1 / 2 : ℝ) • (A + Aᵀ) := by
  have hS_symm : (-(A + Aᵀ)).IsSymm := by
    simp [Matrix.IsSymm, add_comm]
  have hS_herm : (-(A + Aᵀ)).IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using hS_symm
  have hS_pd : (-(A + Aᵀ)).PosDef := by
    rw [hS_herm.posDef_iff_eigenvalues_pos]
    intro i
    let lam : ℝ := hS_herm.eigenvalues i
    let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
    let SC : Matrix (Fin n) (Fin n) ℂ := (-(A + Aᵀ)).map (algebraMap ℝ ℂ)
    let E : Submodule ℂ (Fin n → ℂ) :=
      Module.End.eigenspace (Matrix.toLin' SC) (lam : ℂ)
    let w₀ : Fin n → ℂ := fun j ↦ (hS_herm.eigenvectorBasis i j : ℂ)
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hbn := hS_herm.eigenvectorBasis.orthonormal.ne_zero i
      apply hbn
      ext j
      exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
    have hw₀_mem : w₀ ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      have hmv : (-(A + Aᵀ)) *ᵥ (⇑(hS_herm.eigenvectorBasis i)) =
          lam • (⇑(hS_herm.eigenvectorBasis i)) :=
        hS_herm.mulVec_eigenvectorBasis i
      ext j
      have hmj := congrFun hmv j
      have hmjC := congrArg (algebraMap ℝ ℂ) hmj
      simpa [SC, w₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul] using hmjC
    have hcomm : AC * SC = SC * AC := by
      have hr : A * (-(A + Aᵀ)) = -(A + Aᵀ) * A := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, hnorm]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hr]
    have hE_inv : ∀ w ∈ E, (Matrix.toLin' AC) w ∈ E := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      calc Matrix.toLin' SC (Matrix.toLin' AC w)
          = (SC * AC) *ᵥ w := by simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
        _ = (AC * SC) *ᵥ w := by rw [hcomm]
        _ = Matrix.toLin' AC (Matrix.toLin' SC w) := by
              simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
        _ = Matrix.toLin' AC ((lam : ℂ) • w) := by rw [hw]
        _ = (lam : ℂ) • Matrix.toLin' AC w := map_smul _ _ _
    let φ : Module.End ℂ E := (Matrix.toLin' AC).restrict hE_inv
    have : Nontrivial E := ⟨⟨⟨w₀, hw₀_mem⟩, 0, fun h ↦
      hw₀_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue φ
    obtain ⟨vE, hvE_eig, hvE_ne⟩ := hz.exists_hasEigenvector
    let v : Fin n → ℂ := vE.1
    have hv_ne : v ≠ 0 := by
      intro h0
      exact hvE_ne (Subtype.ext h0)
    have hv_A : AC *ᵥ v = z • v := by
      have hvE_eq : φ vE = z • vE := Module.End.mem_genEigenspace_one.mp hvE_eig
      have hval := congrArg Subtype.val hvE_eq
      simpa [φ, v, Matrix.toLin'_apply] using hval
    have hv_S : SC *ᵥ v = (lam : ℂ) • v := by
      have hmem := Module.End.mem_eigenspace_iff.mp vE.2
      simpa [v, Matrix.toLin'_apply] using hmem
    have hz_neg : z.re < 0 :=
      (isHurwitzStable_iff_forall_eigenvector A).mp hA z v hv_ne hv_A
    have hSC_eq : -SC = AC + ACᴴ := by
      ext a b
      simp [SC, AC, Matrix.conjTranspose_apply, RCLike.star_def]
    have h1 : (star v ⬝ᵥ ((-SC) *ᵥ v)).re = -(lam * (star v ⬝ᵥ v).re) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, hv_S, dotProduct_smul, smul_eq_mul,
        Complex.neg_re, Complex.re_ofReal_mul]
    have h2 : (star v ⬝ᵥ ((AC + ACᴴ) *ᵥ v)).re = 2 * z.re * (star v ⬝ᵥ v).re := by
      have hAdot : star v ⬝ᵥ (AC *ᵥ v) = z * (star v ⬝ᵥ v) := by
        rw [hv_A, dotProduct_smul, smul_eq_mul]
      have hAHdot : star v ⬝ᵥ (ACᴴ *ᵥ v) = star (z * (star v ⬝ᵥ v)) := by
        calc star v ⬝ᵥ (ACᴴ *ᵥ v)
            = (star v ᵥ* ACᴴ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
          _ = star (AC *ᵥ v) ⬝ᵥ v := by rw [Matrix.star_mulVec]
          _ = star (star v ⬝ᵥ (AC *ᵥ v)) := by
                rw [star_dotProduct, dotProduct_comm]
          _ = star (z * (star v ⬝ᵥ v)) := by rw [hAdot]
      have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun j _ ↦ by ring
      rw [Matrix.add_mulVec, dotProduct_add, hAdot, hAHdot, Complex.add_re]
      have hstar_re : (star (z * (star v ⬝ᵥ v))).re = (z * (star v ⬝ᵥ v)).re := by
        simp [RCLike.star_def]
      rw [hstar_re, Complex.mul_re, hnorm_im, mul_zero, sub_zero]
      ring
    rw [hSC_eq] at h1
    rw [h1] at h2
    have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
      have hsum : (star v ⬝ᵥ v).re = ∑ j : Fin n, Complex.normSq (v j) := by
        simp [dotProduct, Complex.normSq_apply]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
      have hj₀_pos : 0 < Complex.normSq (v j₀) := Complex.normSq_pos.mpr hj₀
      have hle : Complex.normSq (v j₀) ≤ ∑ j : Fin n, Complex.normSq (v j) :=
        Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v j)) (Finset.mem_univ j₀)
      linarith
    have hlam_eq : lam = -2 * z.re := by
      have hdiff : (lam + 2 * z.re) * (star v ⬝ᵥ v).re = 0 := by linarith
      have h0 := (mul_eq_zero.mp hdiff).resolve_right hnorm_pos.ne'
      linarith
    change 0 < lam
    linarith
  have hS_unit : IsUnit (-(A + Aᵀ)) := hS_pd.isUnit
  have hS_det : IsUnit (-(A + Aᵀ)).det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hlyap : A * (-(A + Aᵀ))⁻¹ + (-(A + Aᵀ))⁻¹ * Aᵀ = -1 := by
    let S : Matrix (Fin n) (Fin n) ℝ := -(A + Aᵀ)
    have hcomm_inv : A * S⁻¹ = S⁻¹ * A := by
      have hr : A * S = S * A := by
        simp only [S]
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, hnorm]
      calc A * S⁻¹
          = S⁻¹ * S * A * S⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
        _ = S⁻¹ * (S * A) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ * (A * S) * S⁻¹ := by rw [← hr]
        _ = S⁻¹ * (A * (S * S⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ * A := by rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
    have hS_inv : S⁻¹ * (A + Aᵀ) = -1 := by
      calc S⁻¹ * (A + Aᵀ)
          = S⁻¹ * (-S) := by simp [S]
        _ = -(S⁻¹ * S) := Matrix.mul_neg _ _
        _ = -1 := by rw [Matrix.nonsing_inv_mul _ hS_det]
    change A * S⁻¹ + S⁻¹ * Aᵀ = -1
    rw [hcomm_inv, ← Matrix.mul_add, hS_inv]
  have hW_eq :
      infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ) = (-(A + Aᵀ))⁻¹ := by
    refine (hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_).symm
    simpa using hlyap
  refine ⟨hS_pd, hW_eq, ?_⟩
  rw [gramianRiccatiSol_def, hW_eq]
  let : Invertible (-(A + Aᵀ)) := hS_unit.invertible
  rw [Matrix.inv_inv_of_invertible, smul_neg, neg_smul]

/-- **Normal-matrix potential identity**: for a Hurwitz-stable normal matrix `A`, the quadratic
potential of `gramianRiccatiSol A` equals `U(x) = -(1 / 2) ⟪x, linearDrift A x⟫`. -/
theorem quadPotential_gramianRiccatiSol_of_normal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hnorm : A * Aᵀ = Aᵀ * A) (x : EuclideanSpace ℝ (Fin n)) :
    quadPotential (gramianRiccatiSol A) x = -(1 / 2 : ℝ) * ⟪x, linearDrift A x⟫_ℝ := by
  obtain ⟨-, -, hP⟩ := gramianRiccatiSol_eq_of_normal hA hnorm
  rw [quadPotential_apply, hP]
  let xv : Fin n → ℝ := fun i ↦ x i
  have hsym_dot : xv ⬝ᵥ (Aᵀ *ᵥ xv) = xv ⬝ᵥ (A *ᵥ xv) := by
    calc xv ⬝ᵥ (Aᵀ *ᵥ xv)
        = (xv ᵥ* Aᵀ) ⬝ᵥ xv := Matrix.dotProduct_mulVec _ _ _
      _ = (A *ᵥ xv) ⬝ᵥ xv := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = xv ⬝ᵥ (A *ᵥ xv) := dotProduct_comm _ _
  have hinner : ⟪x, linearDrift A x⟫_ℝ = xv ⬝ᵥ (A *ᵥ xv) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * linearDrift A x i = xv i * (A *ᵥ xv) i
    rw [linearDrift_apply]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hsym_dot,
    hinner, smul_eq_mul]
  ring

/-- **Sparsity preservation for normal systems**: if `A` is Hurwitz stable and normal
(`A * Aᵀ = Aᵀ * A`), and both `A i j = 0` and `A j i = 0`, then `gramianRiccatiSol A i j = 0`. -/
theorem gramianRiccatiSol_off_diag_zero_of_normal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hnorm : A * Aᵀ = Aᵀ * A) {i j : Fin n}
    (hij : A i j = 0) (hji : A j i = 0) :
    gramianRiccatiSol A i j = 0 := by
  obtain ⟨-, -, hP⟩ := gramianRiccatiSol_eq_of_normal hA hnorm
  rw [hP]
  simp [hij, hji]

/-- **Uniqueness of positive-definite orthogonal quadratic potentials**: for any Hurwitz-stable
`A`, if `P.PosDef` gives an orthogonal `(linearDrift A, quadPotential P)`, then
`P = gramianRiccatiSol A`. -/
theorem gramianRiccatiSol_eq_of_isOrthogonal_posDef {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hP_pd : P.PosDef)
    (horth : IsOrthogonal (linearDrift A) (quadPotential P)) :
    P = gramianRiccatiSol A := by
  have hP_sym : P.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hP_pd.1
  have hric : (2 : ℝ) • P ^ 2 + P * A + Aᵀ * P = 0 :=
    (isOrthogonal_linear_quadPotential_iff A hP_sym).mp horth
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pd.isUnit
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hlyap : A * ((1 / 2 : ℝ) • P⁻¹) + ((1 / 2 : ℝ) • P⁻¹) * Aᵀ = -1 := by
    have hconj := congrArg (fun M ↦ P⁻¹ * M * P⁻¹) hric
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
      Matrix.zero_mul, pow_two, Matrix.mul_assoc] at hconj
    rw [← Matrix.mul_assoc P⁻¹ P (P * P⁻¹), hPP', Matrix.one_mul, hPP,
      ← Matrix.mul_assoc P⁻¹ P (A * P⁻¹), hPP', Matrix.one_mul, Matrix.mul_one] at hconj
    have hinv_lyap : P⁻¹ * Aᵀ + A * P⁻¹ = -((2 : ℝ) • 1) := by
      apply eq_neg_of_add_eq_zero_left
      calc (P⁻¹ * Aᵀ + A * P⁻¹) + (2 : ℝ) • 1
          = (2 : ℝ) • 1 + A * P⁻¹ + P⁻¹ * Aᵀ := by abel
        _ = 0 := hconj
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, add_comm (A * P⁻¹) (P⁻¹ * Aᵀ), hinv_lyap,
      smul_neg, smul_smul]
    norm_num
  have hW_eq : (1 / 2 : ℝ) • P⁻¹ =
      infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ) :=
    hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq (by simpa using hlyap)
  rw [gramianRiccatiSol_def, ← hW_eq]
  let : Invertible P := hP_pd.isUnit.invertible
  let : Invertible ((1 / 2 : ℝ) • P⁻¹) :=
    ((hP_pd.inv).smul (by norm_num : (0 : ℝ) < 1 / 2)).isUnit.invertible
  have hmul : ((1 / 2 : ℝ) • P⁻¹) * ((2 : ℝ) • P) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.inv_mul_of_invertible]
    norm_num
  have hinv_eq : ((1 / 2 : ℝ) • P⁻¹)⁻¹ = (2 : ℝ) • P :=
    Matrix.inv_eq_right_inv hmul
  rw [hinv_eq, smul_smul]
  norm_num

end GramianRiccati

/-! ### 2. Trace Maximization Riccati Optimality -/

section RiccatiOptimality

/-- Feasibility predicate for the continuous Riccati trace-maximization program: `P` is symmetric
(`P.IsSymm`) and `-(P * A + Aᵀ * P + 2 • P ^ 2) ⪰ 0`, matching `xᵀ P (A + P) x ≤ 0` everywhere
(equivalently `P.IsSymm ∧ IsSubOrthogonal (linearDrift A) (quadPotential P)`). -/
def IsRiccatiOptFeasible {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ (-(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)).PosSemidef

/-- Definitional unfolding of `Papers.arxiv_1805_07273.IsRiccatiOptFeasible`. -/
theorem isRiccatiOptFeasible_def {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiOptFeasible A P =
      (P.IsSymm ∧ (-(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)).PosSemidef) := by rfl

/-- Equivalence between `Papers.arxiv_1805_07273.IsRiccatiOptFeasible A P` and symmetry of `P`
together with sub-orthogonality of `(linearDrift A, quadPotential P)`. -/
@[simp, grind =]
theorem isRiccatiOptFeasible_iff {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} :
    IsRiccatiOptFeasible A P ↔
      P.IsSymm ∧ IsSubOrthogonal (linearDrift A) (quadPotential P) := by
  rw [isRiccatiOptFeasible_def]
  constructor
  · rintro ⟨hPsym, hpsd⟩
    exact ⟨hPsym, (isSubOrthogonal_linear_quadPotential_iff A hPsym).mpr hpsd⟩
  · rintro ⟨hPsym, hsub⟩
    exact ⟨hPsym, (isSubOrthogonal_linear_quadPotential_iff A hPsym).mp hsub⟩

/-- Quadratic-form characterization of `IsRiccatiOptFeasible`: `P` is feasible for `A` if and only
if `P` is symmetric and `vᵀ P (A + P) v ≤ 0` for every `v : Fin n → ℝ`. -/
theorem isRiccatiOptFeasible_iff_dotProduct {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ} :
    IsRiccatiOptFeasible A P ↔
      P.IsSymm ∧ ∀ v : Fin n → ℝ, v ⬝ᵥ ((P * (A + P)) *ᵥ v) ≤ 0 := by
  have hquad : ∀ (_hPsym : P.IsSymm) (v : Fin n → ℝ),
      (1 / 2 : ℝ) * (v ⬝ᵥ ((P * A + Aᵀ * P + (2 : ℝ) • P ^ 2) *ᵥ v)) =
        v ⬝ᵥ ((P * (A + P)) *ᵥ v) := by
    intro hPsym v
    have htr : v ⬝ᵥ ((P * (A + P)) *ᵥ v) = v ⬝ᵥ (((P * (A + P))ᵀ) *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hsym_eq : (P * (A + P)) + (P * (A + P))ᵀ = P * A + Aᵀ * P + (2 : ℝ) • P ^ 2 := by
      rw [Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        hPsym.eq, two_smul, pow_two]
      abel_nf
    rw [← hsym_eq, Matrix.add_mulVec, dotProduct_add, ← htr]
    ring
  rw [isRiccatiOptFeasible_iff, isSubOrthogonal_iff]
  constructor
  · rintro ⟨hPsym, hsub⟩
    refine ⟨hPsym, fun v ↦ ?_⟩
    have hx := hsub ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
    rw [inner_gradient_quadPotential_curlComponent A hPsym] at hx
    have hv : (fun i ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm v) i) = v := rfl
    rw [hv, hquad hPsym v] at hx
    exact hx
  · rintro ⟨hPsym, hdot⟩
    refine ⟨hPsym, fun x ↦ ?_⟩
    rw [inner_gradient_quadPotential_curlComponent A hPsym, hquad hPsym]
    exact hdot (fun i ↦ x i)

private lemma posSemidef_of_lyapunov_sub_neg {n : ℕ} {M Q : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHurwitzStable) (hR : (-(M * Q + Q * Mᵀ)).PosSemidef) : Q.PosSemidef := by
  let R : Matrix (Fin n) (Fin n) ℝ := -(M * Q + Q * Mᵀ)
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt R
  have hR_nn : 0 ≤ R := Matrix.PosSemidef.nonneg hR
  have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg R).posSemidef
  have hS_symm : S.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hS_psd.1
  have hSS : S * Sᵀ = R := by
    rw [hS_symm.eq]
    exact CFC.sqrt_mul_sqrt_self R hR_nn
  have hlyap : M * Q + Q * Mᵀ = -(S * Sᵀ) := by
    rw [hSS]
    simp [R]
  have hQ_eq : Q = infiniteControllabilityGramian M S :=
    hM.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap
  rw [hQ_eq]
  exact posSemidef_infiniteControllabilityGramian M S

/-- **Loewner upper-bound inequality**: if `A` is Hurwitz stable and `IsRiccatiOptFeasible A P`,
then `gramianRiccatiSol A - P` is positive semidefinite (`P₊ ⪰ P`). -/
theorem gramianRiccatiSol_sub_posSemidef {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hP : IsRiccatiOptFeasible A P) :
    (gramianRiccatiSol A - P).PosSemidef := by
  rw [isRiccatiOptFeasible_def] at hP
  rcases hP with ⟨hP_symm, hC_psd⟩
  let Pplus : Matrix (Fin n) (Fin n) ℝ := gramianRiccatiSol A
  let W : Matrix (Fin n) (Fin n) ℝ :=
    infiniteControllabilityGramian A (1 : Matrix (Fin n) (Fin n) ℝ)
  let B : Matrix (Fin n) (Fin n) ℝ := -(A + (2 : ℝ) • Pplus)
  let Δ : Matrix (Fin n) (Fin n) ℝ := Pplus - P
  let C : Matrix (Fin n) (Fin n) ℝ := -(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)
  have hW_pd : W.PosDef := posDef_infiniteControllabilityGramian_one hA
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit
  have hPplus_symm : Pplus.IsSymm := gramianRiccatiSol_isSymm hA
  have hlyap : A * W + W * Aᵀ = -1 := by
    simpa [W] using
      hA.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix (Fin n) (Fin n) ℝ)
  have hW_mul_Pplus : W * ((2 : ℝ) • Pplus) = 1 := by
    dsimp [Pplus]
    rw [gramianRiccatiSol_def, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
    norm_num
    exact Matrix.mul_nonsing_inv W hW_det
  have hconj_eq : W * Bᵀ = A * W := by
    have hB_tr : Bᵀ = -(Aᵀ + (2 : ℝ) • Pplus) := by
      rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul, hPplus_symm.eq]
    have hWA : W * Aᵀ = -(A * W + 1) := by
      apply eq_neg_of_add_eq_zero_left
      calc W * Aᵀ + (A * W + 1)
          = (A * W + W * Aᵀ) + 1 := by abel
        _ = -1 + 1 := by rw [hlyap]
        _ = 0 := neg_add_cancel 1
    rw [hB_tr, Matrix.mul_neg, Matrix.mul_add, hW_mul_Pplus, hWA]
    abel
  let uW : (Matrix (Fin n) (Fin n) ℝ)ˣ := hW_pd.isUnit.unit
  have huW : uW.val = W := rfl
  have hBT_conj : Bᵀ = uW.val⁻¹ * A * uW.val := by
    have hmul_inv : uW.val⁻¹ * uW.val = 1 := by simp
    calc Bᵀ = 1 * Bᵀ := (Matrix.one_mul _).symm
      _ = (uW.val⁻¹ * uW.val) * Bᵀ := by rw [hmul_inv]
      _ = uW.val⁻¹ * (W * Bᵀ) := by rw [Matrix.mul_assoc, huW]
      _ = uW.val⁻¹ * (A * W) := by rw [hconj_eq]
      _ = uW.val⁻¹ * A * uW.val := by rw [← Matrix.mul_assoc, huW]
  have hchar : Bᵀ.charpoly = A.charpoly := by
    rw [hBT_conj]
    exact Matrix.charpoly_units_conj' uW A
  have hBT_hurwitz : Bᵀ.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_def, hchar, ← Matrix.isHurwitzStable_def]
    exact hA
  have hΔ_symm : Δ.IsSymm := hPplus_symm.sub hP_symm
  have hric_Pplus : (2 : ℝ) • Pplus ^ 2 + Pplus * A + Aᵀ * Pplus = 0 :=
    gramianRiccatiSol_riccati_eq hA
  have hlyap_Δ : Bᵀ * Δ + Δ * B = -((2 : ℝ) • Δ ^ 2 + C) := by
    have hB_tr : Bᵀ = -(Aᵀ + (2 : ℝ) • Pplus) := by
      rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul, hPplus_symm.eq]
    have h4 : (4 : ℝ) • Pplus ^ 2 = (2 : ℝ) • Pplus ^ 2 + (2 : ℝ) • Pplus ^ 2 := by
      rw [← add_smul]
      norm_num
    have h1 : Bᵀ * Δ + Δ * B = -(Aᵀ * Pplus + Pplus * A + (4 : ℝ) • Pplus ^ 2) +
        (Aᵀ * P + P * A) + (2 : ℝ) • (Pplus * P + P * Pplus) := by
      rw [h4, pow_two]
      simp only [B, hB_tr, Δ, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]
      abel
    have hric4 : Aᵀ * Pplus + Pplus * A + (4 : ℝ) • Pplus ^ 2 = (2 : ℝ) • Pplus ^ 2 := by
      rw [h4]
      calc Aᵀ * Pplus + Pplus * A + ((2 : ℝ) • Pplus ^ 2 + (2 : ℝ) • Pplus ^ 2)
          = ((2 : ℝ) • Pplus ^ 2 + Pplus * A + Aᵀ * Pplus) + (2 : ℝ) • Pplus ^ 2 := by abel
        _ = (2 : ℝ) • Pplus ^ 2 := by rw [hric_Pplus, zero_add]
    have h2 : -((2 : ℝ) • Δ ^ 2 + C) = -((2 : ℝ) • Pplus ^ 2) +
        (2 : ℝ) • (Pplus * P + P * Pplus) + (P * A + Aᵀ * P) := by
      simp only [Δ, C, pow_two, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_add,
        neg_add, neg_sub, neg_neg]
      abel
    rw [h1, hric4, h2]
    abel
  have hRHS_psd : ((2 : ℝ) • Δ ^ 2 + C).PosSemidef := by
    have hΔ_sq_psd : ((2 : ℝ) • Δ ^ 2).PosSemidef := by
      have hsq : (Δ ^ 2).PosSemidef := by
        rw [pow_two]
        simpa [hΔ_symm.eq] using Matrix.posSemidef_conjTranspose_mul_self Δ
      exact hsq.smul (by norm_num)
    exact hΔ_sq_psd.add hC_psd
  have hΔ_lyap : -(Bᵀ * Δ + Δ * (Bᵀ)ᵀ) = (2 : ℝ) • Δ ^ 2 + C := by
    rw [Matrix.transpose_transpose, hlyap_Δ, neg_neg]
  exact posSemidef_of_lyapunov_sub_neg hBT_hurwitz (by rwa [hΔ_lyap])

/-- **Trace upper bound and feasibility of `gramianRiccatiSol A`**: if `A` is Hurwitz stable and
`IsRiccatiOptFeasible A P`, then `gramianRiccatiSol A` is feasible and
`P.trace ≤ (gramianRiccatiSol A).trace`. -/
theorem trace_le_trace_gramianRiccatiSol {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hP : IsRiccatiOptFeasible A P) :
    IsRiccatiOptFeasible A (gramianRiccatiSol A) ∧ P.trace ≤ (gramianRiccatiSol A).trace := by
  have hfeas : IsRiccatiOptFeasible A (gramianRiccatiSol A) :=
    isRiccatiOptFeasible_iff.mpr
      ⟨gramianRiccatiSol_isSymm hA, (isOrthogonal_gramianRiccatiSol hA).1.isSubOrthogonal⟩
  have htr : 0 ≤ (gramianRiccatiSol A - P).trace :=
    (gramianRiccatiSol_sub_posSemidef hA hP).trace_nonneg
  rw [Matrix.trace_sub] at htr
  exact ⟨hfeas, by linarith⟩

/-- **Trace-maximization Riccati optimality**: if `A` is Hurwitz stable and `Phat` solves
the trace-maximization program over `IsRiccatiOptFeasible A` (`P.trace ≤ Phat.trace` for every
feasible `P`), then `Phat = gramianRiccatiSol A`, `(2 : ℝ) • Phat ^ 2 + Phat * A + Aᵀ * Phat = 0`,
and `IsOrthogonal (linearDrift A) (quadPotential Phat)`. -/
theorem riccatiOpt_eq_gramianRiccatiSol {n : ℕ} {A Phat : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hPhat : IsRiccatiOptFeasible A Phat)
    (hmax : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsRiccatiOptFeasible A P → P.trace ≤ Phat.trace) :
    Phat = gramianRiccatiSol A ∧
      (2 : ℝ) • Phat ^ 2 + Phat * A + Aᵀ * Phat = 0 ∧
      IsOrthogonal (linearDrift A) (quadPotential Phat) := by
  let Pplus : Matrix (Fin n) (Fin n) ℝ := gramianRiccatiSol A
  have hPplus_feas : IsRiccatiOptFeasible A Pplus :=
    (trace_le_trace_gramianRiccatiSol hA hPhat).1
  have htr_le : Pplus.trace ≤ Phat.trace := hmax Pplus hPplus_feas
  have hΔ_psd : (Pplus - Phat).PosSemidef := gramianRiccatiSol_sub_posSemidef hA hPhat
  have hΔ_tr_nn : 0 ≤ (Pplus - Phat).trace := hΔ_psd.trace_nonneg
  have hΔ_tr_le : (Pplus - Phat).trace ≤ 0 := by
    rw [Matrix.trace_sub]
    linarith
  have hΔ_tr_zero : (Pplus - Phat).trace = 0 := le_antisymm hΔ_tr_le hΔ_tr_nn
  have hΔ_zero : Pplus - Phat = 0 := hΔ_psd.trace_eq_zero_iff.mp hΔ_tr_zero
  have hPhat_eq : Phat = Pplus := (sub_eq_zero.mp hΔ_zero).symm
  refine ⟨hPhat_eq, ?_, ?_⟩
  · rw [hPhat_eq]
    exact gramianRiccatiSol_riccati_eq hA
  · rw [hPhat_eq]
    exact (isOrthogonal_gramianRiccatiSol hA).1

/-- **Diagonal lower-bound trace estimate**: for any Hurwitz-stable `A`,
`IsRiccatiOptFeasible A P`, constant `c₀ : ℝ`, and `ε : Fin n → ℝ` satisfying
`∑ i, ε i * x i ^ 2 ≤ quadPotential P x + c₀` for all `x`, we have
`P.PosSemidef`, `∑ i, ε i ≤ (1 / 2) * P.trace`, and hence `∑ i, ε i ≤ P.trace`. -/
theorem riccatiRealOpt_trace_bound {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hP : IsRiccatiOptFeasible A P)
    (c₀ : ℝ) (ε : Fin n → ℝ)
    (hle : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, ε i * x i ^ 2 ≤ quadPotential P x + c₀) :
    P.PosSemidef ∧ ∑ i : Fin n, ε i ≤ (1 / 2 : ℝ) * P.trace ∧ ∑ i : Fin n, ε i ≤ P.trace := by
  rw [isRiccatiOptFeasible_def] at hP
  rcases hP with ⟨hP_symm, hC_psd⟩
  let C : Matrix (Fin n) (Fin n) ℝ := -(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)
  have hAT_hurwitz : Aᵀ.IsHurwitzStable := hA.transpose
  have hlyap_P : -(Aᵀ * P + P * (Aᵀ)ᵀ) = (2 : ℝ) • P ^ 2 + C := by
    rw [Matrix.transpose_transpose]
    simp only [C]
    abel_nf
  have hRHS_psd : ((2 : ℝ) • P ^ 2 + C).PosSemidef := by
    have hP_sq_psd : ((2 : ℝ) • P ^ 2).PosSemidef := by
      have hsq : (P ^ 2).PosSemidef := by
        rw [pow_two]
        simpa [hP_symm.eq] using Matrix.posSemidef_conjTranspose_mul_self P
      exact hsq.smul (by norm_num)
    exact hP_sq_psd.add hC_psd
  have hP_psd : P.PosSemidef :=
    posSemidef_of_lyapunov_sub_neg hAT_hurwitz (by rwa [hlyap_P])
  have hε_le : ∀ i : Fin n, ε i ≤ (1 / 2 : ℝ) * P i i := by
    intro i
    by_contra hlt
    push Not at hlt
    let δ : ℝ := ε i - (1 / 2 : ℝ) * P i i
    have hδ : 0 < δ := sub_pos.mpr hlt
    let t : ℝ := Real.sqrt ((|c₀| + 1) / δ)
    have ht_sq : t ^ 2 = (|c₀| + 1) / δ := Real.sq_sqrt (by positivity)
    let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (t • Pi.single i 1)
    have hx_coord : ∀ j : Fin n, x j = if j = i then t else 0 := fun j ↦ by
      change (t • Pi.single i (1 : ℝ)) j = _
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    have hlhs : ∑ j : Fin n, ε j * x j ^ 2 = ε i * t ^ 2 := by
      calc ∑ j : Fin n, ε j * x j ^ 2
          = ∑ j : Fin n, (if j = i then ε i * t ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hx_coord j]
              split_ifs with hji
              · subst hji; rfl
              · simp
        _ = ε i * t ^ 2 := by simp
    have hrhs : quadPotential P x = (1 / 2 : ℝ) * P i i * t ^ 2 := by
      rw [quadPotential_apply]
      have hvec : (P *ᵥ fun j ↦ x j) = fun r ↦ P r i * t := by
        ext r
        simp only [Matrix.mulVec, dotProduct, hx_coord]
        calc ∑ j : Fin n, P r j * (if j = i then t else 0)
            = ∑ j : Fin n, (if j = i then P r i * t else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                split_ifs with hji
                · subst hji; rfl
                · simp
          _ = P r i * t := by simp
      have hdot : (fun j ↦ x j) ⬝ᵥ (P *ᵥ fun j ↦ x j) = P i i * t ^ 2 := by
        rw [dotProduct, hvec]
        calc ∑ j : Fin n, x j * (P j i * t)
            = ∑ j : Fin n, (if j = i then P i i * t ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hx_coord j]
                split_ifs with hji
                · subst hji; ring
                · simp
          _ = P i i * t ^ 2 := by simp
      rw [hdot]
      ring
    have hxt := hle x
    rw [hlhs, hrhs] at hxt
    have hdiff : δ * t ^ 2 = |c₀| + 1 := by
      rw [ht_sq]
      field_simp [hδ.ne']
    have hle_abs : c₀ ≤ |c₀| := le_abs_self c₀
    linarith [show δ * t ^ 2 = ε i * t ^ 2 - (1 / 2 : ℝ) * P i i * t ^ 2 by dsimp [δ]; ring]
  have hsum_half : ∑ i : Fin n, ε i ≤ (1 / 2 : ℝ) * P.trace := by
    rw [Matrix.trace, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hε_le i
  have htr_nn : 0 ≤ P.trace := hP_psd.trace_nonneg
  exact ⟨hP_psd, hsum_half, by linarith⟩

end RiccatiOptimality

end Papers.arxiv_1805_07273
