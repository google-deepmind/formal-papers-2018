module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.NumericalAnalysis.Collocation.LegendreIndefiniteIntegration

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Interpolatory Collocation Matrices, Spectral Operational Calculus, and Weighted Bounds

This module formalizes Section 3 of Frank Stenger, *Indefinite Integration Operators Identities
and their Approximations* (`arXiv:1809.05607v2`), under standard Lean axioms.

Given distinct collocation nodes $x_1 < \dots < x_n$ in $(a, b)$ and a positive weight $w$ on
$(a, b)$, we connect the weighted Lagrange indefinite integration matrices
`Collocation.indefIntMatrixPos` ($A^+$) and `Collocation.indefIntMatrixNeg` ($A^-$) with the
Riesz–Dunford holomorphic matrix calculus `Matrix.holoCalc` / `Matrix.analyticCalc`:
1. Nodal evaluation `nodalEval` ($V$), Lagrange row `lagrangeRow` ($L(x)$), interpolant
   `lagrangeInterp`, cardinal identity $V L = I$, and collocated weighted indefinite integrals
   `collocIndefIntPos` / `collocIndefIntNeg` with exact polynomial reproduction for degree $< n$.
2. Half-plane localization of $\sigma(\pm i M)$ and $\sigma(\pm i M^{-1})$ under
   `Collocation.HasPositiveRealSpectrum M`, operational approximations `matrixOpApproxPos` and
   `matrixOpApproxNeg`, agreement with `Matrix.analyticCalc`, and nodal intertwining.
3. Diagonalizable evaluation $F(\pm i M_{\mathbb{C}}^{-1}) = X\,\mathrm{diag}(F(\pm i /
   \lambda_j))\,X^{-1}$ and affine scaling $C^\pm = \frac{b - a}{2} A^\pm$ from $(-1, 1)$ to
   $(a, b)$ preserving eigenvectors and `Collocation.HasPositiveRealSpectrum`.
4. Conditional operational well-definedness under `Collocation.StengerEigenvalueConjecture`,
   unconditional well-definedness for arbitrary positive weights in ranks $n = 1, 2$ and for
   Gauss–Legendre nodes in ranks $n = 1, 2, 3$ (with a rank-$3$ monic Legendre non-vacuity
   witness), and all-order Gauss–Legendre nonsingularity and closed half-plane localization.
5. Unit-interval weighted inner product `weightedInnerUnit`, its $2 / (b - a)$ affine pullback,
   the $(b - a)^2 / 4$ iterated-integral scaling, the sharp $(b - a)^2 / 8$ simplex bound, and
   the outer $(b - a)^2 / 2$ bound on weighted $L^1$ and $\mathbf{H}_w$.

## Main declarations

- `nodalEval`, `lagrangeRow`, `lagrangeInterp`, `lagrangeRow_nodal_matrix`,
  `nodalEval_dotProduct_lagrangeRow`, `collocIndefIntPos`, `collocIndefIntNeg`,
  `collocIndefIntPos_eval_poly`, `collocIndefIntNeg_eval_poly`.
- `spectrum_I_smul_subset_upperHalfPlane`, `spectrum_I_smul_inv_subset_upperHalfPlane`,
  `spectrum_neg_I_smul_subset_lowerHalfPlane`, `spectrum_neg_I_smul_inv_subset_lowerHalfPlane`,
  `matrixOpApproxPos`, `matrixOpApproxNeg`, `matrixOpApproxPos_eq_analyticCalc`,
  `matrixOpApproxNeg_eq_analyticCalc`, `nodalEval_lagrangeRow_matrixOpApproxPos`,
  `nodalEval_lagrangeRow_matrixOpApproxNeg`.
- `matrixOpApproxPos_eq_of_diagonalizable`, `matrixOpApproxPos_mulVec_nodalEval_of_diagonalizable`,
  `matrixOpApproxNeg_eq_of_diagonalizable`, `matrixOpApproxNeg_mulVec_nodalEval_of_diagonalizable`,
  `counterexample_eq_3_6_missing_outer_function`, `hasPositiveRealSpectrum_smul_iff`,
  `hasPositiveRealSpectrum_indefIntMatrixPos_affine_iff`,
  `hasPositiveRealSpectrum_indefIntMatrixNeg_affine_iff`,
  `indefIntMatrixPos_affine_diagonalizable`, `indefIntMatrixNeg_affine_diagonalizable`,
  `counterexample_remark_3_2_affine_omission`.
- `wellDefined_matrixOpApprox_of_stengerConjecture`,
  `spectrum_inv_indefIntMatrix_rank_one`, `matrixOpApproxPos_eq_analyticCalc_rank_one`,
  `matrixOpApproxNeg_eq_analyticCalc_rank_one`, `spectrum_inv_indefIntMatrix_rank_two`,
  `matrixOpApproxPos_eq_analyticCalc_rank_two`, `matrixOpApproxNeg_eq_analyticCalc_rank_two`,
  `hasPositiveRealSpectrum_legendre_of_le_three`, `spectrum_inv_legendre_of_le_three`,
  `matrixOpApproxPos_legendre_eq_analyticCalc_of_le_three`,
  `matrixOpApproxNeg_legendre_eq_analyticCalc_of_le_three`,
  `legendre_rank_three_nonvacuity_witness`, `spectrum_I_smul_inv_legendre_indefIntMatrixPos`,
  `spectrum_neg_I_smul_inv_legendre_indefIntMatrixNeg`.
- `weightedInnerUnit`, `weightedInnerUnit_eq_affine_pullback`,
  `counterexample_eq_3_8_jacobian_factor`, `weighted_indefInt_pullback_eq`,
  `norm_weighted_indefInt_pullback_eq`, `norm_weighted_indefInt_pullback_le_div_eight`,
  `norm_weighted_indefInt_pullback_le_div_two`,
  `weighted_indefInt_pullback_bounds_of_sq_integrable`,
  `counterexample_eq_3_9_intermediate_equality`.

## Source correspondence

- Section 3, Definition 3.1, Equations (3.1)–(3.5) & Footnote 2: `nodalEval` through
  `nodalEval_lagrangeRow_matrixOpApproxNeg`.
- Section 3, Remark 3.2(i)–(ii) & Equation (3.6): `matrixOpApproxPos_eq_of_diagonalizable` through
  `counterexample_remark_3_2_affine_omission`.
- Section 3, Conjecture (`arXiv:1809.05607v2`, lines 732–747):
  `wellDefined_matrixOpApprox_of_stengerConjecture` through
  `spectrum_neg_I_smul_inv_legendre_indefIntMatrixNeg`.
- Section 3, Equations (3.7)–(3.8) & Theorem 3.3, Equation (3.9): `weightedInnerUnit` through
  `counterexample_eq_3_9_intermediate_equality`.

## Formalization notes

1. **Omitted outer function $\widehat{f^+}$ in Equation (3.6) (`arXiv:1809.05607v2`, line 716)**:
   Equation (3.6) prints $X\,\mathrm{diag}(i/\lambda_1, \dots, i/\lambda_n)\,X^{-1} V g$ in place
   of $X\,\mathrm{diag}(\widehat{f^+}(i/\lambda_1), \dots, \widehat{f^+}(i/\lambda_n))\,X^{-1} V g$
   (`counterexample_eq_3_6_missing_outer_function`,
   `matrixOpApproxPos_mulVec_nodalEval_of_diagonalizable`).
2. **Omitted matrix and eigenvalue factor in Remark 3.2(ii) (`arXiv:1809.05607v2`, lines
   724–728)**:
   Affine rescaling from $(-1, 1)$ to $(a, b)$ replaces $A^\mp$ by $C^\mp = \frac{b - a}{2} A^\mp$
   and eigenvalues $\lambda_j$ by $\frac{b - a}{2} \lambda_j$, rather than $\frac{b - a}{2}$ alone
   (`indefIntMatrixPos_affine_diagonalizable`, `indefIntMatrixNeg_affine_diagonalizable`,
   `counterexample_remark_3_2_affine_omission`).
3. **Reciprocal Jacobian factor in Equation (3.8) (`arXiv:1809.05607v2`, lines 760–768)**:
   Pulling back $f, g, w$ on $(-1, 1)$ to $F, G, W$ on $(a, b)$ gives $dx = \frac{2}{b - a}\,dy$
   rather than $\frac{b - a}{2}\,dy$ (`counterexample_eq_3_8_jacobian_factor`,
   `weightedInnerUnit_eq_affine_pullback`).
4. **Intermediate equality and simplex constant in Equation (3.9) (`arXiv:1809.05607v2`,
   lines 780–789)**:
   The affine pullback from $(a, b)$ to $(-1, 1)$ carries factor $\frac{(b - a)^2}{4}$ (retaining
   $w(\eta)\,w(\xi)$) rather than $\frac{(b - a)^2}{2}$, and simplex integration yields the sharp
   constant $\frac{(b - a)^2}{8}$, implying the stated outer $\frac{(b - a)^2}{2}$ bound
   (`counterexample_eq_3_9_intermediate_equality`, `norm_weighted_indefInt_pullback_eq`,
   `norm_weighted_indefInt_pullback_le_div_eight`, `norm_weighted_indefInt_pullback_le_div_two`).
-/

@[expose] public section

open Finset MeasureTheory Matrix PaperLib Polynomial
open scoped BigOperators

namespace Papers.arxiv_1809_05607

/-! ### 1. Nodal Evaluation, Lagrange Interpolation, and Collocated Indefinite Integration -/

section CollocationOperators

/-- Nodal evaluation operator $V f = (f(x_1), \dots, f(x_n))^T$ sampling `f : ℝ → ℂ` at real
collocation nodes `x : Fin n → ℝ`. -/
def nodalEval {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) : Fin n → ℂ := fun j ↦ f (x j)

theorem nodalEval_def {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) :
    nodalEval x f = fun j ↦ f (x j) := rfl

@[simp, grind =]
theorem nodalEval_apply {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) (j : Fin n) :
    nodalEval x f j = f (x j) := rfl

/-- Complex-cast Lagrange basis row vector $L(t) = (\ell_1(t), \dots, \ell_n(t))$ associated with
nodes `x : Fin n → ℝ`, evaluated at `t : ℝ`. -/
noncomputable def lagrangeRow {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Fin n → ℂ :=
  fun k ↦ Complex.ofReal ((Lagrange.basis Finset.univ x k).eval t)

theorem lagrangeRow_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    lagrangeRow x t = fun k ↦ Complex.ofReal ((Lagrange.basis Finset.univ x k).eval t) := rfl

@[simp, grind =]
theorem lagrangeRow_apply {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    lagrangeRow x t k = Complex.ofReal ((Lagrange.basis Finset.univ x k).eval t) := rfl

/-- Lagrange polynomial interpolant $(L(t) \cdot V f) = \sum_{k=1}^n \ell_k(t) f(x_k)$ of
`f : ℝ → ℂ` at real nodes `x : Fin n → ℝ`. -/
noncomputable def lagrangeInterp {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  dotProduct (lagrangeRow x t) (nodalEval x f)

theorem lagrangeInterp_def {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    lagrangeInterp x f t = dotProduct (lagrangeRow x t) (nodalEval x f) := rfl

@[simp, grind =]
theorem lagrangeInterp_apply {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    lagrangeInterp x f t =
      ∑ k : Fin n, Complex.ofReal ((Lagrange.basis Finset.univ x k).eval t) * f (x k) := by
  simp [lagrangeInterp_def, dotProduct]

/-- **Cardinal matrix identity $V L = I$**: for pairwise distinct nodes `x`, the matrix whose
`(j, k)` entry is `lagrangeRow x (x j) k` equals the `n × n` identity matrix. -/
theorem lagrangeRow_nodal_matrix {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    Matrix.of (fun j k ↦ lagrangeRow x (x j) k) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  simp only [Matrix.of_apply, lagrangeRow_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)]; simp
  · rw [Lagrange.eval_basis_of_ne (Ne.symm hjk) (Finset.mem_univ j)]; simp [hjk]

/-- **Vector cardinal identity $V(L(\cdot) v) = v$**: sampling `t ↦ dotProduct (lagrangeRow x t) v`
at injective nodes `x` recovers `v`. -/
@[simp]
theorem nodalEval_dotProduct_lagrangeRow {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (v : Fin n → ℂ) :
    nodalEval x (fun t ↦ dotProduct (lagrangeRow x t) v) = v := by
  ext j
  have hmat := congrFun (congrArg (· *ᵥ v) (lagrangeRow_nodal_matrix hx)) j
  rw [Matrix.one_mulVec] at hmat
  simpa [Matrix.mulVec, dotProduct] using hmat

/-- Nodal interpolation property $V(L(\cdot) V f) = V f$ for pairwise distinct nodes `x`. -/
@[simp]
theorem nodalEval_lagrangeInterp {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (f : ℝ → ℂ) :
    nodalEval x (lagrangeInterp x f) = nodalEval x f :=
  nodalEval_dotProduct_lagrangeRow hx (nodalEval x f)

/-- Forward interpolatory weighted indefinite integration approximation
$(\mathcal{J}_n^+ w f)(t) = L(t) A^+ V f$ anchored at the left endpoint `a`. -/
noncomputable def collocIndefIntPos {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  dotProduct (lagrangeRow x t) ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal *ᵥ
    nodalEval x f)

theorem collocIndefIntPos_def {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (f : ℝ → ℂ) (t : ℝ) :
    collocIndefIntPos a x w f t =
      dotProduct (lagrangeRow x t) ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal *ᵥ
        nodalEval x f) := rfl

/-- Backward interpolatory weighted indefinite integration approximation
$(\mathcal{J}_n^- w f)(t) = L(t) A^- V f$ anchored at the right endpoint `b`. -/
noncomputable def collocIndefIntNeg {n : ℕ} (b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  dotProduct (lagrangeRow x t) ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal *ᵥ
    nodalEval x f)

theorem collocIndefIntNeg_def {n : ℕ} (b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (f : ℝ → ℂ) (t : ℝ) :
    collocIndefIntNeg b x w f t =
      dotProduct (lagrangeRow x t) ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal *ᵥ
        nodalEval x f) := rfl

/-- Evaluating `collocIndefIntPos a x w f` at node `x j` yields `(A^+_{\mathbb{C}} V f) j` when
`x` is injective. -/
@[simp]
theorem collocIndefIntPos_node {n : ℕ} (a : ℝ) {x : Fin n → ℝ} (hx : Function.Injective x)
    (w : ℝ → ℝ) (f : ℝ → ℂ) (j : Fin n) :
    collocIndefIntPos a x w f (x j) =
      ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal *ᵥ nodalEval x f) j :=
  congrFun (nodalEval_dotProduct_lagrangeRow hx _) j

/-- Evaluating `collocIndefIntNeg b x w f` at node `x j` yields `(A^-_{\mathbb{C}} V f) j` when
`x` is injective. -/
@[simp]
theorem collocIndefIntNeg_node {n : ℕ} (b : ℝ) {x : Fin n → ℝ} (hx : Function.Injective x)
    (w : ℝ → ℝ) (f : ℝ → ℂ) (j : Fin n) :
    collocIndefIntNeg b x w f (x j) =
      ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal *ᵥ nodalEval x f) j :=
  congrFun (nodalEval_dotProduct_lagrangeRow hx _) j

private lemma map_lagrangeBasis_ofReal {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (Lagrange.basis Finset.univ x k).map (algebraMap ℝ ℂ) =
      Lagrange.basis Finset.univ (fun j ↦ (x j : ℂ)) k := by
  rw [Lagrange.basis, Lagrange.basis, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [Lagrange.basisDivisor]

private lemma sum_lagrangeBasis_mul_poly_eval {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {P : ℂ[X]} (hP : P.natDegree < n) (s : ℝ) :
    ∑ k : Fin n, Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s) * P.eval (x k : ℂ) =
      P.eval (s : ℂ) := by
  have hxC : Set.InjOn (fun j : Fin n ↦ (x j : ℂ)) (Finset.univ : Finset (Fin n)) :=
    fun i _ j _ hij ↦ hx (Complex.ofReal_injective hij)
  have hdeg : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
  have hinterp := congrArg (Polynomial.eval (s : ℂ)) (Lagrange.eq_interpolate hxC hdeg).symm
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  rw [← hinterp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, ← map_lagrangeBasis_ofReal]
  congr 1
  change (algebraMap ℝ ℂ) ((Lagrange.basis Finset.univ x k).eval s) =
    ((Lagrange.basis Finset.univ x k).map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) s)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma sum_integral_basis_mul_poly_eval {n : ℕ} {c d : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume c d)
    {P : ℂ[X]} (hP : P.natDegree < n) :
    ∑ k : Fin n,
        Complex.ofReal (∫ s in c..d, (Lagrange.basis Finset.univ x k).eval s * w s) *
          P.eval (x k : ℂ) =
      ∫ s in c..d, P.eval (s : ℂ) * (w s : ℂ) := by
  have hint : ∀ k : Fin n, IntervalIntegrable
      (fun s ↦ Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s * w s) *
        P.eval (x k : ℂ)) volume c d := fun k ↦ by
    have hg := hw.continuousOn_mul (Lagrange.basis Finset.univ x k).continuous.continuousOn
    have hgC : IntervalIntegrable
        (fun s ↦ Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s * w s)) volume c d :=
      ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩
    exact hgC.mul_const _
  have hterm : ∀ k : Fin n,
      Complex.ofReal (∫ s in c..d, (Lagrange.basis Finset.univ x k).eval s * w s) *
          P.eval (x k : ℂ) =
        ∫ s in c..d, Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s * w s) *
          P.eval (x k : ℂ) := fun k ↦ by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    ∑ k : Fin n, Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s * w s) * P.eval (x k : ℂ)
        = (∑ k : Fin n,
            Complex.ofReal ((Lagrange.basis Finset.univ x k).eval s) * P.eval (x k : ℂ)) *
          (w s : ℂ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul]; ring
    _ = P.eval (s : ℂ) * (w s : ℂ) := by rw [sum_lagrangeBasis_mul_poly_eval hx hP s]

/-- **Forward nodal polynomial exactness**: for injective nodes `x` and `w` interval integrable on
`a..(x j)`, `collocIndefIntPos` reproduces `∫ s in a..(x j), P.eval (s : ℂ) * (w s : ℂ)` at `x j`
for every complex polynomial `P` with `P.natDegree < n`. -/
theorem collocIndefIntPos_eval_poly {n : ℕ} {a : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume a (x j)) {P : ℂ[X]} (hP : P.natDegree < n) :
    collocIndefIntPos a x w (fun t ↦ P.eval (t : ℂ)) (x j) =
      ∫ s in a..(x j), P.eval (s : ℂ) * (w s : ℂ) := by
  rw [collocIndefIntPos_node a hx w _ j]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Collocation.indefIntMatrixPos_apply,
    nodalEval_apply]
  exact sum_integral_basis_mul_poly_eval hx hw hP

/-- **Backward nodal polynomial exactness**: for injective nodes `x` and `w` interval integrable on
`(x j)..b`, `collocIndefIntNeg` reproduces `∫ s in (x j)..b, P.eval (s : ℂ) * (w s : ℂ)` at `x j`
for every complex polynomial `P` with `P.natDegree < n`. -/
theorem collocIndefIntNeg_eval_poly {n : ℕ} {b : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume (x j) b) {P : ℂ[X]} (hP : P.natDegree < n) :
    collocIndefIntNeg b x w (fun t ↦ P.eval (t : ℂ)) (x j) =
      ∫ s in (x j)..b, P.eval (s : ℂ) * (w s : ℂ) := by
  rw [collocIndefIntNeg_node b hx w _ j]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Collocation.indefIntMatrixNeg_apply,
    nodalEval_apply]
  exact sum_integral_basis_mul_poly_eval hx hw hP

/-- Specialization of `collocIndefIntPos_eval_poly` to the constant function `1` when `1 ≤ n`. -/
theorem collocIndefIntPos_const_one {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume a (x j)) :
    collocIndefIntPos a x w (fun _ ↦ 1) (x j) = ∫ s in a..(x j), (w s : ℂ) := by
  have hdeg : (1 : ℂ[X]).natDegree < n := by simpa using Nat.pos_of_ne_zero (by omega)
  simpa using collocIndefIntPos_eval_poly hx j hw (P := 1) hdeg

/-- Specialization of `collocIndefIntNeg_eval_poly` to the constant function `1` when `1 ≤ n`. -/
theorem collocIndefIntNeg_const_one {n : ℕ} (hn : 1 ≤ n) {b : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume (x j) b) :
    collocIndefIntNeg b x w (fun _ ↦ 1) (x j) = ∫ s in (x j)..b, (w s : ℂ) := by
  have hdeg : (1 : ℂ[X]).natDegree < n := by simpa using Nat.pos_of_ne_zero (by omega)
  simpa using collocIndefIntNeg_eval_poly hx j hw (P := 1) hdeg

end CollocationOperators

/-! ### 2. Half-Plane Spectral Localization and Matrix Operational Approximations -/

section MatrixOperationalCalculus

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isOpen_lowerHalfPlane : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt Complex.continuous_im continuous_const

private lemma im_I_div_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (Complex.I / z).im := by
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [div_eq_mul_inv, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hne)

private lemma im_neg_I_div_neg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ((-Complex.I) / z).im < 0 := by
  have h := im_I_div_pos_of_re_pos hz
  rw [neg_div, Complex.neg_im]; linarith

private lemma re_I_div_eq {w : ℂ} : (Complex.I / w).re = w.im / Complex.normSq w := by
  rw [div_eq_mul_inv, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.inv_im]; ring

private lemma re_neg_I_div_eq {w : ℂ} : ((-Complex.I) / w).re = -w.im / Complex.normSq w := by
  rw [neg_div, Complex.neg_re, re_I_div_eq, neg_div]

private lemma mem_spectrum_inv_smul_iff {n : ℕ} {MC : Matrix (Fin n) (Fin n) ℂ}
    (hunit : IsUnit MC) {c : ℂ} (hc : c ≠ 0) {w : ℂ}
    (hw : w ∈ spectrum ℂ (c • MC⁻¹)) :
    w ≠ 0 ∧ c / w ∈ spectrum ℂ MC := by
  have hdet : IsUnit MC.det := (Matrix.isUnit_iff_isUnit_det MC).mp hunit
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hw
  obtain ⟨v, hv, hwv⟩ := hw
  rw [Matrix.smul_mulVec] at hwv
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_smul, smul_eq_zero] at hwv
    rcases hwv with hc0 | hinv
    · exact hc hc0
    · refine hv ?_
      calc v = (MC * MC⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv MC hdet, Matrix.one_mulVec]
        _ = MC *ᵥ (MC⁻¹ *ᵥ v) := (Matrix.mulVec_mulVec v MC MC⁻¹).symm
        _ = 0 := by rw [hinv, Matrix.mulVec_zero]
  have heig : MC *ᵥ v = (c / w) • v := by
    have hmul : MC *ᵥ (c • (MC⁻¹ *ᵥ v)) = MC *ᵥ (w • v) := congrArg (MC *ᵥ ·) hwv
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv MC hdet, Matrix.one_mulVec] at hmul
    have hdiv := congrArg (w⁻¹ • ·) hmul
    simpa [smul_smul, inv_mul_cancel₀ hw_ne, div_eq_mul_inv, mul_comm] using hdiv.symm
  exact ⟨hw_ne, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩⟩

/-- If `M` has strictly positive real spectrum, every complex eigenvalue of `i M_{\mathbb{C}}`
lies in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem spectrum_I_smul_subset_upperHalfPlane {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M) :
    spectrum ℂ (Complex.I • M.map Complex.ofReal) ⊆ {z : ℂ | 0 < z.im} := by
  intro w hw
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hw
  obtain ⟨v, hv, hwv⟩ := hw
  rw [Matrix.smul_mulVec] at hwv
  have heig : M.map Complex.ofReal *ᵥ v = ((-Complex.I) * w) • v := by
    simpa [smul_smul] using congrArg ((-Complex.I) • ·) hwv
  have hre := (Collocation.hasPositiveRealSpectrum_iff_forall_eigenvector M).mp hM
    ((-Complex.I) * w) v hv heig
  simpa [Complex.mul_re] using hre

/-- If `M` has strictly positive real spectrum, every complex eigenvalue of `-i M_{\mathbb{C}}`
lies in the open lower half-plane `{z : ℂ | z.im < 0}`. -/
theorem spectrum_neg_I_smul_subset_lowerHalfPlane {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M) :
    spectrum ℂ ((-Complex.I) • M.map Complex.ofReal) ⊆ {z : ℂ | z.im < 0} := by
  intro w hw
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hw
  obtain ⟨v, hv, hwv⟩ := hw
  rw [Matrix.smul_mulVec] at hwv
  have heig : M.map Complex.ofReal *ᵥ v = (Complex.I * w) • v := by
    simpa [smul_smul] using congrArg (Complex.I • ·) hwv
  have hre := (Collocation.hasPositiveRealSpectrum_iff_forall_eigenvector M).mp hM
    (Complex.I * w) v hv heig
  rw [Set.mem_ofPred_eq]
  have hneg : 0 < -w.im := by simpa [Complex.mul_re] using hre
  linarith

/-- If `M` has strictly positive real spectrum, every complex eigenvalue of
`i (M_{\mathbb{C}})⁻¹` lies in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem spectrum_I_smul_inv_subset_upperHalfPlane {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M) :
    spectrum ℂ (Complex.I • (M.map Complex.ofReal)⁻¹) ⊆ {z : ℂ | 0 < z.im} := by
  have hunit : IsUnit (M.map Complex.ofReal) := (Collocation.isUnit_of_hasPositiveRealSpectrum hM).1
  intro w hw
  obtain ⟨hw_ne, hmem⟩ := mem_spectrum_inv_smul_iff hunit Complex.I_ne_zero hw
  have hre : 0 < (Complex.I / w).re := hM (Complex.I / w) hmem
  rw [re_I_div_eq] at hre
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hw_ne)).mp hre

/-- If `M` has strictly positive real spectrum, every complex eigenvalue of
`-i (M_{\mathbb{C}})⁻¹` lies in the open lower half-plane `{z : ℂ | z.im < 0}`. -/
theorem spectrum_neg_I_smul_inv_subset_lowerHalfPlane {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M) :
    spectrum ℂ ((-Complex.I) • (M.map Complex.ofReal)⁻¹) ⊆ {z : ℂ | z.im < 0} := by
  have hunit : IsUnit (M.map Complex.ofReal) := (Collocation.isUnit_of_hasPositiveRealSpectrum hM).1
  intro w hw
  obtain ⟨hw_ne, hmem⟩ := mem_spectrum_inv_smul_iff hunit (neg_ne_zero.mpr Complex.I_ne_zero) hw
  have hre : 0 < ((-Complex.I) / w).re := hM ((-Complex.I) / w) hmem
  rw [re_neg_I_div_eq] at hre
  have hneg : 0 < -w.im := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hw_ne)).mp hre
  rw [Set.mem_ofPred_eq]; linarith

/-- Forward matrix operational approximation $F(i (M_{\mathbb{C}})^{-1})$ defined via the
Riesz–Dunford holomorphic functional calculus on `{z : ℂ | 0 < z.im}`. -/
noncomputable def matrixOpApproxPos {n : ℕ} (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.holoCalc {z : ℂ | 0 < z.im} F (Complex.I • (M.map Complex.ofReal)⁻¹)

theorem matrixOpApproxPos_def {n : ℕ} (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpApproxPos F M =
      Matrix.holoCalc {z : ℂ | 0 < z.im} F (Complex.I • (M.map Complex.ofReal)⁻¹) := rfl

/-- Backward matrix operational approximation $F(-i (M_{\mathbb{C}})^{-1})$ defined via the
Riesz–Dunford holomorphic functional calculus on `{z : ℂ | z.im < 0}`. -/
noncomputable def matrixOpApproxNeg {n : ℕ} (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.holoCalc {z : ℂ | z.im < 0} F ((-Complex.I) • (M.map Complex.ofReal)⁻¹)

theorem matrixOpApproxNeg_def {n : ℕ} (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixOpApproxNeg F M =
      Matrix.holoCalc {z : ℂ | z.im < 0} F ((-Complex.I) • (M.map Complex.ofReal)⁻¹) := rfl

/-- Whenever `M` has strictly positive real spectrum and `F` is holomorphic on
`{z : ℂ | 0 < z.im}`, `matrixOpApproxPos F M` agrees with
`Matrix.analyticCalc F (Complex.I • (M.map Complex.ofReal)⁻¹)`. -/
theorem matrixOpApproxPos_eq_analyticCalc {n : ℕ} {F : ℂ → ℂ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) :
    matrixOpApproxPos F M = Matrix.analyticCalc F (Complex.I • (M.map Complex.ofReal)⁻¹) :=
  (Matrix.analyticCalc_eq_holoCalc isOpen_upperHalfPlane
    (spectrum_I_smul_inv_subset_upperHalfPlane hM) hF).symm

/-- Whenever `M` has strictly positive real spectrum and `F` is holomorphic on
`{z : ℂ | z.im < 0}`, `matrixOpApproxNeg F M` agrees with
`Matrix.analyticCalc F ((-Complex.I) • (M.map Complex.ofReal)⁻¹)`. -/
theorem matrixOpApproxNeg_eq_analyticCalc {n : ℕ} {F : ℂ → ℂ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Collocation.HasPositiveRealSpectrum M)
    (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) :
    matrixOpApproxNeg F M = Matrix.analyticCalc F ((-Complex.I) • (M.map Complex.ofReal)⁻¹) :=
  (Matrix.analyticCalc_eq_holoCalc isOpen_lowerHalfPlane
    (spectrum_neg_I_smul_inv_subset_lowerHalfPlane hM) hF).symm

/-- **Forward nodal intertwining identity**: for injective nodes `x`, sampling the Lagrange
interpolant of `matrixOpApproxPos F M *ᵥ nodalEval x g` at `x` recovers
`matrixOpApproxPos F M *ᵥ nodalEval x g`. -/
theorem nodalEval_lagrangeRow_matrixOpApproxPos {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℂ) :
    nodalEval x (fun t ↦ dotProduct (lagrangeRow x t) (matrixOpApproxPos F M *ᵥ nodalEval x g)) =
      matrixOpApproxPos F M *ᵥ nodalEval x g :=
  nodalEval_dotProduct_lagrangeRow hx (matrixOpApproxPos F M *ᵥ nodalEval x g)

/-- **Backward nodal intertwining identity**: for injective nodes `x`, sampling the Lagrange
interpolant of `matrixOpApproxNeg F M *ᵥ nodalEval x g` at `x` recovers
`matrixOpApproxNeg F M *ᵥ nodalEval x g`. -/
theorem nodalEval_lagrangeRow_matrixOpApproxNeg {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (F : ℂ → ℂ) (M : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℂ) :
    nodalEval x (fun t ↦ dotProduct (lagrangeRow x t) (matrixOpApproxNeg F M *ᵥ nodalEval x g)) =
      matrixOpApproxNeg F M *ᵥ nodalEval x g :=
  nodalEval_dotProduct_lagrangeRow hx (matrixOpApproxNeg F M *ᵥ nodalEval x g)

end MatrixOperationalCalculus

/-! ### 3. Diagonalizable Spectral Evaluation and Affine Interval Scaling -/

section DiagonalizableAndScaling

private lemma smul_diagonal_eq {n : ℕ} (c : ℂ) (d : Fin n → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun j ↦ c * d j) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma smul_inv_eq_of_diagonalizable {n : ℕ} {MC P : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (c : ℂ) (hP : IsUnit P.det)
    (hMC : MC = P * Matrix.diagonal lam * P⁻¹) (hlam : ∀ j, lam j ≠ 0) :
    c • MC⁻¹ = P * Matrix.diagonal (fun j ↦ c / lam j) * P⁻¹ := by
  have hinv : MC⁻¹ = P * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      MC * (P * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * P⁻¹)
          = P * Matrix.diagonal lam * (P⁻¹ * P) *
              Matrix.diagonal (fun j ↦ (lam j)⁻¹) * P⁻¹ := by
            rw [hMC]; simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * P⁻¹ := by
            rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * 1 * P⁻¹ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun j ↦ lam j * (lam j)⁻¹) = fun _ ↦ (1 : ℂ) :=
              funext fun j ↦ mul_inv_cancel₀ (hlam j)
            rw [hdiag, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
  rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_eq]
  simp only [div_eq_mul_inv]

/-- **Forward diagonalizable evaluation formula**: if `M_{\mathbb{C}} = X * diagonal lam * X⁻¹`
with `IsUnit X.det`, `∀ j, 0 < (lam j).re`, and `F` holomorphic on `{z : ℂ | 0 < z.im}`, then
`matrixOpApproxPos F M = X * diagonal (fun j ↦ F (Complex.I / lam j)) * X⁻¹`. -/
theorem matrixOpApproxPos_eq_of_diagonalizable {n : ℕ} {F : ℂ → ℂ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X.det) (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, 0 < (lam j).re) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) :
    matrixOpApproxPos F M = X * Matrix.diagonal (fun j ↦ F (Complex.I / lam j)) * X⁻¹ := by
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j h0 ↦ by have := hlam j; simp [h0] at this
  exact Matrix.holoCalc_eq_of_diagonalizable isOpen_upperHalfPlane hX
    (smul_inv_eq_of_diagonalizable Complex.I hX hM hlam_ne)
    (fun j ↦ im_I_div_pos_of_re_pos (hlam j)) hF

/-- Nodal vector action of `matrixOpApproxPos` for a diagonalizable matrix `M`. -/
theorem matrixOpApproxPos_mulVec_nodalEval_of_diagonalizable {n : ℕ} {F : ℂ → ℂ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X.det) (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹)
    (hlam : ∀ j, 0 < (lam j).re) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (x : Fin n → ℝ) (g : ℝ → ℂ) :
    matrixOpApproxPos F M *ᵥ nodalEval x g =
      (X * Matrix.diagonal (fun j ↦ F (Complex.I / lam j)) * X⁻¹) *ᵥ nodalEval x g := by
  rw [matrixOpApproxPos_eq_of_diagonalizable hX hM hlam hF]

/-- **Backward diagonalizable evaluation formula**: if `M_{\mathbb{C}} = Y * diagonal lam * Y⁻¹`
with `IsUnit Y.det`, `∀ j, 0 < (lam j).re`, and `F` holomorphic on `{z : ℂ | z.im < 0}`, then
`matrixOpApproxNeg F M = Y * diagonal (fun j ↦ F (-Complex.I / lam j)) * Y⁻¹`. -/
theorem matrixOpApproxNeg_eq_of_diagonalizable {n : ℕ} {F : ℂ → ℂ}
    {M : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hY : IsUnit Y.det) (hM : M.map Complex.ofReal = Y * Matrix.diagonal lam * Y⁻¹)
    (hlam : ∀ j, 0 < (lam j).re) (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) :
    matrixOpApproxNeg F M = Y * Matrix.diagonal (fun j ↦ F (-Complex.I / lam j)) * Y⁻¹ := by
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j h0 ↦ by have := hlam j; simp [h0] at this
  exact Matrix.holoCalc_eq_of_diagonalizable isOpen_lowerHalfPlane hY
    (smul_inv_eq_of_diagonalizable (-Complex.I) hY hM hlam_ne)
    (fun j ↦ im_neg_I_div_neg_of_re_pos (hlam j)) hF

/-- Nodal vector action of `matrixOpApproxNeg` for a diagonalizable matrix `M`. -/
theorem matrixOpApproxNeg_mulVec_nodalEval_of_diagonalizable {n : ℕ} {F : ℂ → ℂ}
    {M : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hY : IsUnit Y.det) (hM : M.map Complex.ofReal = Y * Matrix.diagonal lam * Y⁻¹)
    (hlam : ∀ j, 0 < (lam j).re) (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0})
    (x : Fin n → ℝ) (g : ℝ → ℂ) :
    matrixOpApproxNeg F M *ᵥ nodalEval x g =
      (Y * Matrix.diagonal (fun j ↦ F (-Complex.I / lam j)) * Y⁻¹) *ᵥ nodalEval x g := by
  rw [matrixOpApproxNeg_eq_of_diagonalizable hY hM hlam hF]

/-- **Counterexample to the omitted outer function in the diagonalizable evaluation formula**:
on `(-1, 1)` at `x = ![0]` with `w = 1`, `A⁺ = ![![1]]` (`λ_0 = 1 > 0`); for
`F(z) = (1 - i z)⁻¹` and `g = 1`, `matrixOpApproxPos F A⁺ *ᵥ nodalEval x g = ![1 / 2]`, whereas
omitting `F` on the diagonal gives `![i] ≠ ![1 / 2]`. -/
theorem counterexample_eq_3_6_missing_outer_function :
    let x : Fin 1 → ℝ := ![0]
    let A : Matrix (Fin 1) (Fin 1) ℝ := Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1)
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let lam : Fin 1 → ℂ := ![1]
    let F : ℂ → ℂ := fun z ↦ (1 - Complex.I * z)⁻¹
    let g : ℝ → ℂ := fun _ ↦ 1
    IsUnit P.det ∧ A.map Complex.ofReal = P * Matrix.diagonal lam * P⁻¹ ∧
      (∀ j, 0 < (lam j).re) ∧ DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      matrixOpApproxPos F A *ᵥ nodalEval x g = ![(1 / 2 : ℂ)] ∧
      (P * Matrix.diagonal (fun j ↦ Complex.I / lam j) * P⁻¹) *ᵥ nodalEval x g = ![Complex.I] ∧
      matrixOpApproxPos F A *ᵥ nodalEval x g ≠
        (P * Matrix.diagonal (fun j ↦ Complex.I / lam j) * P⁻¹) *ᵥ nodalEval x g := by
  intro x A P lam F g
  have hP : IsUnit P.det := by simp [P]
  have hPinv : P⁻¹ = 1 := Matrix.inv_eq_right_inv (by simp [P])
  have hA00 : A 0 0 = 1 := by
    dsimp only [A]; rw [Collocation.indefIntMatrixPos_apply]
    have hbas : Lagrange.basis Finset.univ x 0 = 1 := by
      simp [Lagrange.basis_singleton (0 : Fin 1) (v := x)]
    rw [hbas]; simp [x]
  have hAdiag : A.map Complex.ofReal = P * Matrix.diagonal lam * P⁻¹ := by
    rw [hPinv]; ext i j; fin_cases i; fin_cases j; simp [P, lam, hA00]
  have hlam : ∀ j : Fin 1, 0 < (lam j).re := fun j ↦ by fin_cases j; simp [lam]
  have hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    refine (differentiableOn_const (1 : ℂ) |>.sub
      (differentiableOn_id.const_mul Complex.I)).inv fun z hz h0 ↦ ?_
    have h0' : (1 : ℂ) - Complex.I * z = 0 := h0
    have hre : (1 - Complex.I * z).re = 1 + z.im := by simp [Complex.mul_re]
    have hre0 : (1 - Complex.I * z).re = 0 := by rw [h0']; simp
    have hz_pos : 0 < z.im := hz; linarith
  have heval : matrixOpApproxPos F A *ᵥ nodalEval x g = ![(1 / 2 : ℂ)] := by
    rw [matrixOpApproxPos_mulVec_nodalEval_of_diagonalizable hP hAdiag hlam hF, hPinv]
    ext i; fin_cases i
    simp only [P, lam, F, g, Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, div_one,
      nodalEval_apply, mul_one]
    have hI2 : (1 - Complex.I * Complex.I : ℂ) = 2 := by rw [Complex.I_mul_I]; norm_num
    rw [hI2]; ring
  have hlit :
      (P * Matrix.diagonal (fun j ↦ Complex.I / lam j) * P⁻¹) *ᵥ nodalEval x g = ![Complex.I] := by
    rw [hPinv]; ext i; fin_cases i; simp [P, lam, g, Matrix.mulVec, dotProduct]
  have hne : matrixOpApproxPos F A *ᵥ nodalEval x g ≠
      (P * Matrix.diagonal (fun j ↦ Complex.I / lam j) * P⁻¹) *ᵥ nodalEval x g := by
    rw [heval, hlit]; intro heq; have him := congrArg Complex.im (congrFun heq 0); norm_num at him
  exact ⟨hP, hAdiag, hlam, hF, heval, hlit, hne⟩

/-- Scaling a real square matrix by `c > 0` preserves `Collocation.HasPositiveRealSpectrum`. -/
theorem hasPositiveRealSpectrum_smul_iff {n : ℕ} {c : ℝ} (hc : 0 < c)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Collocation.HasPositiveRealSpectrum (c • M) ↔ Collocation.HasPositiveRealSpectrum M := by
  simp only [Collocation.hasPositiveRealSpectrum_iff_forall_eigenvector]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmap : ∀ u : Fin n → ℂ, (c • M).map Complex.ofReal *ᵥ u =
      (c : ℂ) • (M.map Complex.ofReal *ᵥ u) := fun u ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.smul_apply, Finset.mul_sum, mul_assoc]
  constructor
  · intro h z v hv hmv
    have hmv' : (c • M).map Complex.ofReal *ᵥ v = ((c : ℂ) * z) • v := by
      rw [hmap, hmv, smul_smul]
    have hcz := h ((c : ℂ) * z) v hv hmv'
    have hre : ((c : ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
    rw [hre] at hcz; exact pos_of_mul_pos_right hcz hc.le
  · intro h z v hv hmv
    rw [hmap] at hmv
    have hmv' : M.map Complex.ofReal *ᵥ v = (z / (c : ℂ)) • v := by
      ext i; have hi := congrFun hmv i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc (M.map Complex.ofReal *ᵥ v) i
          = (c : ℂ)⁻¹ * ((c : ℂ) * (M.map Complex.ofReal *ᵥ v) i) := by
            rw [inv_mul_cancel_left₀ hc_ne]
        _ = (z / (c : ℂ)) * v i := by rw [hi]; ring
    have hzc := h (z / (c : ℂ)) v hv hmv'
    have hre := congrArg Complex.re (mul_div_cancel₀ z hc_ne).symm
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [hre]; exact mul_pos hc hzc

/-- Under the affine map `u ↦ (a + b) / 2 + ((b - a) / 2) * u` (`a < b`) and pullback weight
`W y = w ((2 * y - (a + b)) / (b - a))`, `Collocation.HasPositiveRealSpectrum` for the forward
indefinite integration matrix on `(a, b)` is equivalent to that on `(-1, 1)`. -/
theorem hasPositiveRealSpectrum_indefIntMatrixPos_affine_iff {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) (w : ℝ → ℝ) :
    Collocation.HasPositiveRealSpectrum
        (Collocation.indefIntMatrixPos a (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
          (fun y ↦ w ((2 * y - (a + b)) / (b - a)))) ↔
      Collocation.HasPositiveRealSpectrum (Collocation.indefIntMatrixPos (-1) x w) := by
  rw [Collocation.indefIntMatrixPos_affine hab x w]
  exact hasPositiveRealSpectrum_smul_iff (by linarith) _

/-- Under the affine map `u ↦ (a + b) / 2 + ((b - a) / 2) * u` (`a < b`) and pullback weight
`W y = w ((2 * y - (a + b)) / (b - a))`, `Collocation.HasPositiveRealSpectrum` for the backward
indefinite integration matrix on `(a, b)` is equivalent to that on `(-1, 1)`. -/
theorem hasPositiveRealSpectrum_indefIntMatrixNeg_affine_iff {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) (w : ℝ → ℝ) :
    Collocation.HasPositiveRealSpectrum
        (Collocation.indefIntMatrixNeg b (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
          (fun y ↦ w ((2 * y - (a + b)) / (b - a)))) ↔
      Collocation.HasPositiveRealSpectrum (Collocation.indefIntMatrixNeg 1 x w) := by
  rw [Collocation.indefIntMatrixNeg_affine hab x w]
  exact hasPositiveRealSpectrum_smul_iff (by linarith) _

/-- **Affine interval scaling of forward diagonalization**: if `A⁺` on `(-1, 1)` diagonalizes as
`X * diagonal lam * X⁻¹`, then `C⁺` on `(a, b)` (`a < b`) satisfies `C⁺ = ((b - a) / 2) • A⁺` and
diagonalizes with `X` and scaled eigenvalues `(((b - a) / 2 : ℝ) : ℂ) * lam j`. -/
theorem indefIntMatrixPos_affine_diagonalizable {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) (w : ℝ → ℝ) {X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hA : (Collocation.indefIntMatrixPos (-1) x w).map Complex.ofReal =
      X * Matrix.diagonal lam * X⁻¹) :
    let C := Collocation.indefIntMatrixPos a (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
      (fun y ↦ w ((2 * y - (a + b)) / (b - a)))
    C = ((b - a) / 2) • Collocation.indefIntMatrixPos (-1) x w ∧
      C.map Complex.ofReal =
        X * Matrix.diagonal (fun j ↦ (((b - a) / 2 : ℝ) : ℂ) * lam j) * X⁻¹ := by
  intro C
  have hC : C = ((b - a) / 2) • Collocation.indefIntMatrixPos (-1) x w :=
    Collocation.indefIntMatrixPos_affine hab x w
  refine ⟨hC, ?_⟩
  have hmap : C.map Complex.ofReal =
      (((b - a) / 2 : ℝ) : ℂ) • (Collocation.indefIntMatrixPos (-1) x w).map Complex.ofReal := by
    rw [hC]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hmap, hA, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_eq]

/-- **Affine interval scaling of backward diagonalization**: if `A⁻` on `(-1, 1)` diagonalizes as
`Y * diagonal lam * Y⁻¹`, then `C⁻` on `(a, b)` (`a < b`) satisfies `C⁻ = ((b - a) / 2) • A⁻` and
diagonalizes with `Y` and scaled eigenvalues `(((b - a) / 2 : ℝ) : ℂ) * lam j`. -/
theorem indefIntMatrixNeg_affine_diagonalizable {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) (w : ℝ → ℝ) {Y : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hA : (Collocation.indefIntMatrixNeg 1 x w).map Complex.ofReal =
      Y * Matrix.diagonal lam * Y⁻¹) :
    let C := Collocation.indefIntMatrixNeg b (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
      (fun y ↦ w ((2 * y - (a + b)) / (b - a)))
    C = ((b - a) / 2) • Collocation.indefIntMatrixNeg 1 x w ∧
      C.map Complex.ofReal =
        Y * Matrix.diagonal (fun j ↦ (((b - a) / 2 : ℝ) : ℂ) * lam j) * Y⁻¹ := by
  intro C
  have hC : C = ((b - a) / 2) • Collocation.indefIntMatrixNeg 1 x w :=
    Collocation.indefIntMatrixNeg_affine hab x w
  refine ⟨hC, ?_⟩
  have hmap : C.map Complex.ofReal =
      (((b - a) / 2 : ℝ) : ℂ) • (Collocation.indefIntMatrixNeg 1 x w).map Complex.ofReal := by
    rw [hC]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hmap, hA, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_eq]

/-- Specialization of `indefIntMatrixPos_affine_diagonalizable` to the unit weight `w ≡ 1`. -/
theorem indefIntMatrixPos_affine_const_one_diagonalizable {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) {X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hA : (Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1)).map Complex.ofReal =
      X * Matrix.diagonal lam * X⁻¹) :
    let C := Collocation.indefIntMatrixPos a (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
      (fun _ ↦ 1)
    C = ((b - a) / 2) • Collocation.indefIntMatrixPos (-1) x (fun _ ↦ 1) ∧
      C.map Complex.ofReal =
        X * Matrix.diagonal (fun j ↦ (((b - a) / 2 : ℝ) : ℂ) * lam j) * X⁻¹ :=
  indefIntMatrixPos_affine_diagonalizable hab x (fun _ ↦ 1) hA

/-- Specialization of `indefIntMatrixNeg_affine_diagonalizable` to the unit weight `w ≡ 1`. -/
theorem indefIntMatrixNeg_affine_const_one_diagonalizable {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin n → ℝ) {Y : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hA : (Collocation.indefIntMatrixNeg 1 x (fun _ ↦ 1)).map Complex.ofReal =
      Y * Matrix.diagonal lam * Y⁻¹) :
    let C := Collocation.indefIntMatrixNeg b (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
      (fun _ ↦ 1)
    C = ((b - a) / 2) • Collocation.indefIntMatrixNeg 1 x (fun _ ↦ 1) ∧
      C.map Complex.ofReal =
        Y * Matrix.diagonal (fun j ↦ (((b - a) / 2 : ℝ) : ℂ) * lam j) * Y⁻¹ :=
  indefIntMatrixNeg_affine_diagonalizable hab x (fun _ ↦ 1) hA

/-- **Counterexample to the omitted matrix/eigenvalue factor in Remark 3.2(ii)**: on `(-1, 1)` at
`x = ![1 / 2]` with `w = 1`, mapping onto `(a, b) = (0, 4)` sends `x 0` to `ξ 0 = 3` and gives
`C⁺ = ![![3]]`, `C⁻ = ![![1]]` (`(b - a) / 2 = 2`), so neither `C⁺`, `C⁻`, nor their eigenvalues
equal `(b - a) / 2 = 2`. -/
theorem counterexample_remark_3_2_affine_omission :
    let a : ℝ := 0; let b : ℝ := 4
    let x : Fin 1 → ℝ := ![1 / 2]
    let ξ : Fin 1 → ℝ := fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j
    let Cp := Collocation.indefIntMatrixPos a ξ (fun _ ↦ 1)
    let Cm := Collocation.indefIntMatrixNeg b ξ (fun _ ↦ 1)
    x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ ξ = ![3] ∧
      Cp 0 0 = 3 ∧ Cm 0 0 = 1 ∧
      Cp 0 0 ≠ (b - a) / 2 ∧ Cm 0 0 ≠ (b - a) / 2 ∧
      (((b - a) / 2 : ℝ) : ℂ) ∉ spectrum ℂ (Cp.map Complex.ofReal) ∧
      (((b - a) / 2 : ℝ) : ℂ) ∉ spectrum ℂ (Cm.map Complex.ofReal) := by
  intro a b x ξ Cp Cm
  have hx : x 0 ∈ Set.Ioo (-1 : ℝ) 1 := by simp [x]; norm_num
  have hξ : ξ = ![3] := by ext j; fin_cases j; simp [ξ, a, b, x]; norm_num
  have hbas : Lagrange.basis Finset.univ ξ 0 = 1 := by
    simp [Lagrange.basis_singleton (0 : Fin 1) (v := ξ)]
  have hCp : Cp 0 0 = 3 := by
    dsimp [Cp]; rw [hbas, hξ]; simp [a]
  have hCm : Cm 0 0 = 1 := by
    dsimp [Cm]; rw [hbas, hξ]; simp [b]; norm_num
  have hspecP : (((b - a) / 2 : ℝ) : ℂ) ∉ spectrum ℂ (Cp.map Complex.ofReal) := by
    intro hmem
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmem
    obtain ⟨v, hv, hmv⟩ := hmem
    have h0 := congrFun hmv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
      Matrix.map_apply, hCp, Pi.smul_apply, smul_eq_mul, a, b] at h0
    norm_num at h0
    have hv0 : v 0 = 0 := by linear_combination h0
    exact hv (funext fun j ↦ by fin_cases j; exact hv0)
  have hspecM : (((b - a) / 2 : ℝ) : ℂ) ∉ spectrum ℂ (Cm.map Complex.ofReal) := by
    intro hmem
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmem
    obtain ⟨v, hv, hmv⟩ := hmem
    have h0 := congrFun hmv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
      Matrix.map_apply, hCm, Pi.smul_apply, smul_eq_mul, a, b] at h0
    norm_num at h0
    have hv0 : v 0 = 0 := by linear_combination -h0
    exact hv (funext fun j ↦ by fin_cases j; exact hv0)
  refine ⟨hx, hξ, hCp, hCm, by rw [hCp]; dsimp [a, b]; norm_num,
    by rw [hCm]; dsimp [a, b]; norm_num, hspecP, hspecM⟩

end DiagonalizableAndScaling

/-! ### 4. Stenger's Eigenvalue Conjecture and Unconditional Well-Definedness Bridges -/

section ConjectureAndUnconditionalBridges

/-- **Conditional operational well-definedness under Stenger's Eigenvalue Conjecture** for any
`n ≥ 1`, bounded interval `(a, b)`, a.e. positive finite-moment weight `w`, and zeros `x` of any
`w`-orthogonal monic polynomial `P n` in `(a, b)`. -/
theorem wellDefined_matrixOpApprox_of_stengerConjecture
    (hConj : Collocation.StengerEigenvalueConjecture) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_mom : ∀ m : ℕ, IntegrableOn (fun t ↦ t ^ m * w t) (Set.Ioo a b) volume)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (horth : Polynomial.IsMonicOrthogonalOn (Set.Ioo a b) w P h)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b)
    (hx_zero : ∀ j, (P n).eval (x j) = 0) :
    let Apos := Collocation.indefIntMatrixPos a x w
    let Aneg := Collocation.indefIntMatrixNeg b x w
    Collocation.HasPositiveRealSpectrum Apos ∧ Collocation.HasPositiveRealSpectrum Aneg ∧
      IsUnit Apos ∧ IsUnit Aneg ∧
      spectrum ℂ (Complex.I • (Apos.map Complex.ofReal)⁻¹) ⊆ {z : ℂ | 0 < z.im} ∧
      spectrum ℂ ((-Complex.I) • (Aneg.map Complex.ofReal)⁻¹) ⊆ {z : ℂ | z.im < 0} ∧
      (∀ F, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} → matrixOpApproxPos F Apos =
        Matrix.analyticCalc F (Complex.I • (Apos.map Complex.ofReal)⁻¹)) ∧
      (∀ F, DifferentiableOn ℂ F {z : ℂ | z.im < 0} → matrixOpApproxNeg F Aneg =
        Matrix.analyticCalc F ((-Complex.I) • (Aneg.map Complex.ofReal)⁻¹)) := by
  intro Apos Aneg
  obtain ⟨hpos, hneg⟩ := hConj n hn a b hab w hw_pos hw_mom P h horth x hx_mono hx_mem hx_zero
  exact ⟨hpos, hneg, (Collocation.isUnit_of_hasPositiveRealSpectrum hpos).2,
    (Collocation.isUnit_of_hasPositiveRealSpectrum hneg).2,
    spectrum_I_smul_inv_subset_upperHalfPlane hpos,
    spectrum_neg_I_smul_inv_subset_lowerHalfPlane hneg,
    fun _ hF ↦ matrixOpApproxPos_eq_analyticCalc hpos hF,
    fun _ hF ↦ matrixOpApproxNeg_eq_analyticCalc hneg hF⟩

/-- **Unconditional half-plane spectral localization in rank `n = 1`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)` and any interior node `x 0 ∈ (a, b)`. -/
theorem spectrum_inv_indefIntMatrix_rank_one {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume) {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioo a b) :
    spectrum ℂ (Complex.I • ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal)⁻¹) ⊆
        {z : ℂ | 0 < z.im} ∧
      spectrum ℂ ((-Complex.I) • ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal)⁻¹) ⊆
        {z : ℂ | z.im < 0} :=
  ⟨spectrum_I_smul_inv_subset_upperHalfPlane
      (Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_one hw_pos hw_int hx),
   spectrum_neg_I_smul_inv_subset_lowerHalfPlane
      (Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_one hw_pos hw_int hx)⟩

/-- **Unconditional forward operational evaluation in rank `n = 1`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)`. -/
theorem matrixOpApproxPos_eq_analyticCalc_rank_one {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume) {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioo a b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) :
    matrixOpApproxPos F (Collocation.indefIntMatrixPos a x w) =
      Matrix.analyticCalc F
        (Complex.I • ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal)⁻¹) :=
  matrixOpApproxPos_eq_analyticCalc
    (Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_one hw_pos hw_int hx) hF

/-- **Unconditional backward operational evaluation in rank `n = 1`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)`. -/
theorem matrixOpApproxNeg_eq_analyticCalc_rank_one {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume) {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioo a b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) :
    matrixOpApproxNeg F (Collocation.indefIntMatrixNeg b x w) =
      Matrix.analyticCalc F
        ((-Complex.I) • ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal)⁻¹) :=
  matrixOpApproxNeg_eq_analyticCalc
    (Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_one hw_pos hw_int hx) hF

/-- **Unconditional half-plane spectral localization in rank `n = 2`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)` and any strictly increasing interior nodes `x`. -/
theorem spectrum_inv_indefIntMatrix_rank_two {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 2 → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b) :
    spectrum ℂ (Complex.I • ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal)⁻¹) ⊆
        {z : ℂ | 0 < z.im} ∧
      spectrum ℂ ((-Complex.I) • ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal)⁻¹) ⊆
        {z : ℂ | z.im < 0} :=
  ⟨spectrum_I_smul_inv_subset_upperHalfPlane
      (Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_two hw_pos hw_int hx_mono hx_mem),
   spectrum_neg_I_smul_inv_subset_lowerHalfPlane
      (Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_two hw_pos hw_int hx_mono hx_mem)⟩

/-- **Unconditional forward operational evaluation in rank `n = 2`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)`. -/
theorem matrixOpApproxPos_eq_analyticCalc_rank_two {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 2 → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) :
    matrixOpApproxPos F (Collocation.indefIntMatrixPos a x w) =
      Matrix.analyticCalc F
        (Complex.I • ((Collocation.indefIntMatrixPos a x w).map Complex.ofReal)⁻¹) :=
  matrixOpApproxPos_eq_analyticCalc
    (Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_two hw_pos hw_int hx_mono hx_mem) hF

/-- **Unconditional backward operational evaluation in rank `n = 2`** for arbitrary a.e. positive
integrable weights `w` on `(a, b)`. -/
theorem matrixOpApproxNeg_eq_analyticCalc_rank_two {a b : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 2 → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) :
    matrixOpApproxNeg F (Collocation.indefIntMatrixNeg b x w) =
      Matrix.analyticCalc F
        ((-Complex.I) • ((Collocation.indefIntMatrixNeg b x w).map Complex.ofReal)⁻¹) :=
  matrixOpApproxNeg_eq_analyticCalc
    (Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_two hw_pos hw_int hx_mono hx_mem) hF

private lemma legendre_spectrum_neg_eq_pos (n : ℕ) :
    spectrum ℂ ((Collocation.indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n)
        (fun _ ↦ 1)).map Complex.ofReal) =
      spectrum ℂ ((Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n)
        (fun _ ↦ 1)).map Complex.ofReal) := by
  refine Collocation.spectrum_indefIntMatrixNeg_eq (w := fun _ : ℝ ↦ (1 : ℝ)) (fun k ↦ ?_)
    (fun _ _ _ ↦ rfl)
  have h := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0) n (Fin.rev k)
  simpa [Fin.rev_rev] using h

/-- **Unconditional Gauss–Legendre strict spectral positivity in ranks `1 ≤ n ≤ 3`**: both `A⁺`
and `A⁻` at the Gauss–Legendre nodes `Polynomial.jacobiZero 0 0 n` on `(-1, 1)` have strictly
positive real spectra for `n = 1, 2, 3`. -/
theorem hasPositiveRealSpectrum_legendre_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    Collocation.HasPositiveRealSpectrum
        (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) ∧
      Collocation.HasPositiveRealSpectrum
        (Collocation.indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) := by
  have hpos : Collocation.HasPositiveRealSpectrum
      (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) := by
    have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · exact Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_one
    · exact Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_two
    · exact Collocation.hasPositiveRealSpectrum_legendre_indefIntMatrixPos_three
  refine ⟨hpos, ?_⟩
  rw [Collocation.hasPositiveRealSpectrum_iff]
  change ∀ z ∈ spectrum ℂ ((Collocation.indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n)
    (fun _ ↦ 1)).map Complex.ofReal), 0 < z.re
  rw [legendre_spectrum_neg_eq_pos n]; exact hpos

/-- **Unconditional Gauss–Legendre open half-plane localization in ranks `1 ≤ n ≤ 3`**. -/
theorem spectrum_inv_legendre_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    spectrum ℂ (Complex.I • ((Collocation.indefIntMatrixPos (-1)
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹) ⊆ {z : ℂ | 0 < z.im} ∧
      spectrum ℂ ((-Complex.I) • ((Collocation.indefIntMatrixNeg 1
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹) ⊆ {z : ℂ | z.im < 0} :=
  ⟨spectrum_I_smul_inv_subset_upperHalfPlane
      (hasPositiveRealSpectrum_legendre_of_le_three hn1 hn3).1,
   spectrum_neg_I_smul_inv_subset_lowerHalfPlane
      (hasPositiveRealSpectrum_legendre_of_le_three hn1 hn3).2⟩

/-- **Unconditional Gauss–Legendre forward operational evaluation in ranks `1 ≤ n ≤ 3`**. -/
theorem matrixOpApproxPos_legendre_eq_analyticCalc_of_le_three {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) :
    matrixOpApproxPos F
        (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) =
      Matrix.analyticCalc F (Complex.I • ((Collocation.indefIntMatrixPos (-1)
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹) :=
  matrixOpApproxPos_eq_analyticCalc (hasPositiveRealSpectrum_legendre_of_le_three hn1 hn3).1 hF

/-- **Unconditional Gauss–Legendre backward operational evaluation in ranks `1 ≤ n ≤ 3`**. -/
theorem matrixOpApproxNeg_legendre_eq_analyticCalc_of_le_three {n : ℕ}
    (hn1 : 1 ≤ n) (hn3 : n ≤ 3) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) :
    matrixOpApproxNeg F
        (Collocation.indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)) =
      Matrix.analyticCalc F ((-Complex.I) • ((Collocation.indefIntMatrixNeg 1
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹) :=
  matrixOpApproxNeg_eq_analyticCalc (hasPositiveRealSpectrum_legendre_of_le_three hn1 hn3).2 hF

private noncomputable def monicLegendre (n : ℕ) : ℝ[X] :=
  Polynomial.C (Polynomial.jacobiPoly ℝ 0 0 n).leadingCoeff⁻¹ * Polynomial.jacobiPoly ℝ 0 0 n

private noncomputable def monicLegendreNormSq (n : ℕ) : ℝ :=
  ((Polynomial.jacobiPoly ℝ 0 0 n).leadingCoeff⁻¹) ^ 2 * Polynomial.jacobiNormSq 0 0 n

private lemma isMonicOrthogonalOn_monicLegendre :
    Polynomial.IsMonicOrthogonalOn (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1)
      monicLegendre monicLegendreNormSq := by
  have hne : ∀ n, Polynomial.jacobiPoly ℝ 0 0 n ≠ 0 := fun n ↦
    Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num : (-1 : ℝ) < 0) 0 n
  have hlc_ne : ∀ n, (Polynomial.jacobiPoly ℝ 0 0 n).leadingCoeff ≠ 0 := fun n ↦
    Polynomial.leadingCoeff_ne_zero.mpr (hne n)
  have hmonic : ∀ n, (monicLegendre n).Monic := fun n ↦ by
    rw [monicLegendre, Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (hlc_ne n)
  have hdeg : ∀ n, (monicLegendre n).natDegree = n := fun n ↦ by
    rw [monicLegendre, Polynomial.natDegree_C_mul (inv_ne_zero (hlc_ne n))]
    exact Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (-1 : ℝ) < 0) n
  have hortho_lt : ∀ a b : ℕ, a < b →
      ∫ x in (-1 : ℝ)..1, (monicLegendre a).eval x * (monicLegendre b).eval x * 1 = 0 := by
    intro a b hab
    simp only [monicLegendre, Polynomial.eval_mul, Polynomial.eval_C, mul_one]
    have hpull : (fun x ↦ (Polynomial.jacobiPoly ℝ 0 0 a).leadingCoeff⁻¹ *
          (Polynomial.jacobiPoly ℝ 0 0 a).eval x *
          ((Polynomial.jacobiPoly ℝ 0 0 b).leadingCoeff⁻¹ *
            (Polynomial.jacobiPoly ℝ 0 0 b).eval x)) =
        fun x ↦ ((Polynomial.jacobiPoly ℝ 0 0 a).leadingCoeff⁻¹ *
            (Polynomial.jacobiPoly ℝ 0 0 b).leadingCoeff⁻¹) *
          ((1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
            (Polynomial.jacobiPoly ℝ 0 0 a).eval x *
            (Polynomial.jacobiPoly ℝ 0 0 b).eval x) := by
      ext x; simp; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    have ha_deg : (Polynomial.jacobiPoly ℝ 0 0 a).degree < (b : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr ((Polynomial.natDegree_jacobiPoly_le ℝ 0 0 a).trans_lt hab))
    rw [Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by norm_num) (by norm_num) b ha_deg,
      mul_zero]
  refine
    { monic := hmonic
      natDegree := hdeg
      integrable := fun m n ↦
        (((monicLegendre m).continuous.mul (monicLegendre n).continuous).mul
          continuous_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      integrable_mul_x := fun m n ↦
        (((continuous_id.mul (monicLegendre m).continuous).mul (monicLegendre n).continuous).mul
          continuous_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      normSq_pos := fun n ↦
        mul_pos (sq_pos_of_ne_zero (inv_ne_zero (hlc_ne n)))
          (Polynomial.jacobiNormSq_pos (by norm_num) (by norm_num) n)
      ortho := fun m n ↦ ?_ }
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · simp only [hmn.ne, ↓reduceIte]; exact hortho_lt m n hmn
  · simp only [↓reduceIte, monicLegendre, monicLegendreNormSq, Polynomial.jacobiNormSq_def,
      Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_one]
    have hpull : (fun x ↦ (Polynomial.jacobiPoly ℝ 0 0 m).leadingCoeff⁻¹ *
          (Polynomial.jacobiPoly ℝ 0 0 m).eval x *
          ((Polynomial.jacobiPoly ℝ 0 0 m).leadingCoeff⁻¹ *
            (Polynomial.jacobiPoly ℝ 0 0 m).eval x)) =
        fun x ↦ ((Polynomial.jacobiPoly ℝ 0 0 m).leadingCoeff⁻¹) ^ 2 *
          ((Polynomial.jacobiPoly ℝ 0 0 m).eval x) ^ 2 := by ext x; ring
    rw [hpull, intervalIntegral.integral_const_mul]
  · simp only [hnm.ne', ↓reduceIte]
    have hcomm : (fun x ↦ (monicLegendre m).eval x * (monicLegendre n).eval x * 1) =
        fun x ↦ (monicLegendre n).eval x * (monicLegendre m).eval x * 1 := by ext x; ring
    rw [hcomm]; exact hortho_lt n m hnm

/-- **Rank-`3` Gauss–Legendre joint non-vacuity witness**: exhibits a genuine monic orthogonal
polynomial system `(P, h)` on `(-1, 1)` with weight `w = 1` whose degree-`3` zeros are
`Polynomial.jacobiZero 0 0 3`, jointly satisfying all hypotheses of
`wellDefined_matrixOpApprox_of_stengerConjecture` and unconditionally enjoying strict right
half-plane spectra and nonzero operational evaluations. -/
theorem legendre_rank_three_nonvacuity_witness :
    ∃ (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
      let w : ℝ → ℝ := fun _ ↦ 1
      let x : Fin 3 → ℝ := Polynomial.jacobiZero 0 0 3
      let Apos := Collocation.indefIntMatrixPos (-1) x w
      let Aneg := Collocation.indefIntMatrixNeg 1 x w
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 < w t) ∧
      (∀ m : ℕ, IntegrableOn (fun t ↦ t ^ m * w t) (Set.Ioo (-1 : ℝ) 1) volume) ∧
      Polynomial.IsMonicOrthogonalOn (Set.Ioo (-1 : ℝ) 1) w P h ∧
      StrictMono x ∧ (∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) ∧ (∀ j, (P 3).eval (x j) = 0) ∧
      Collocation.HasPositiveRealSpectrum Apos ∧ Collocation.HasPositiveRealSpectrum Aneg ∧
      matrixOpApproxPos id Apos = Complex.I • (Apos.map Complex.ofReal)⁻¹ ∧
      matrixOpApproxPos id Apos ≠ 0 := by
  refine ⟨monicLegendre, monicLegendreNormSq, ?_⟩
  dsimp only
  obtain ⟨hpos, hneg⟩ := hasPositiveRealSpectrum_legendre_of_le_three (n := 3) (by omega) le_rfl
  have hspec_pos := (spectrum_inv_legendre_of_le_three (n := 3) (by omega) le_rfl).1
  let AC : Matrix (Fin 3) (Fin 3) ℂ :=
    (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 3) (fun _ ↦ 1)).map
      Complex.ofReal
  have hid : matrixOpApproxPos id
      (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 3) (fun _ ↦ 1)) =
      Complex.I • AC⁻¹ := Matrix.holoCalc_id isOpen_upperHalfPlane hspec_pos
  have hne0 : matrixOpApproxPos id
      (Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 3) (fun _ ↦ 1)) ≠ 0 := by
    rw [hid]; intro h0; rw [smul_eq_zero] at h0
    rcases h0 with hI | hinv
    · exact Complex.I_ne_zero hI
    · have hunitC : IsUnit AC := (Collocation.isUnit_of_hasPositiveRealSpectrum hpos).1
      have hdet : IsUnit AC.det := (Matrix.isUnit_iff_isUnit_det AC).mp hunitC
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
        rw [← Matrix.mul_nonsing_inv AC hdet, hinv, Matrix.mul_zero]
      exact one_ne_zero (congrFun (congrFun h1 0) 0)
  refine ⟨Filter.Eventually.of_forall fun _ ↦ zero_lt_one,
    fun m ↦ ((continuous_pow m).mul continuous_const).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self,
    isMonicOrthogonalOn_monicLegendre,
    Polynomial.strictMono_jacobiZero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) 3,
    Polynomial.jacobiZero_mem_Ioo (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) 3,
    fun j ↦ by
      simp [monicLegendre, Polynomial.eval_jacobiZero (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (-1 : ℝ) < 0) 3 j],
    hpos, hneg, hid, hne0⟩

/-- **All-order Gauss–Legendre closed upper half-plane localization and nonvanishing**:
for every `n : ℕ`, every `μ` in the spectrum of
`Complex.I • ((Collocation.indefIntMatrixPos (-1) (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map
Complex.ofReal)⁻¹` satisfies `0 ≤ μ.im` and `μ ≠ 0`. -/
theorem spectrum_I_smul_inv_legendre_indefIntMatrixPos (n : ℕ) :
    ∀ μ ∈ spectrum ℂ (Complex.I • ((Collocation.indefIntMatrixPos (-1)
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹),
      0 ≤ μ.im ∧ μ ≠ 0 := by
  have hunit := (Collocation.isUnit_legendre_indefIntMatrixPos n).1
  have hre_nonneg := (Collocation.re_nonneg_mem_spectrum_legendre_indefIntMatrixPos n).1
  intro μ hμ
  obtain ⟨hμ_ne, hmem⟩ := mem_spectrum_inv_smul_iff hunit Complex.I_ne_zero hμ
  have hre := hre_nonneg (Complex.I / μ) hmem
  rw [re_I_div_eq] at hre
  have hnsq : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ_ne
  have him : 0 ≤ μ.im / Complex.normSq μ * Complex.normSq μ := mul_nonneg hre hnsq.le
  rw [div_mul_cancel₀ _ hnsq.ne'] at him
  exact ⟨him, hμ_ne⟩

/-- **All-order Gauss–Legendre closed lower half-plane localization and nonvanishing**:
for every `n : ℕ`, every `μ` in the spectrum of
`(-Complex.I) • ((Collocation.indefIntMatrixNeg 1 (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map
Complex.ofReal)⁻¹` satisfies `μ.im ≤ 0` and `μ ≠ 0`. -/
theorem spectrum_neg_I_smul_inv_legendre_indefIntMatrixNeg (n : ℕ) :
    ∀ μ ∈ spectrum ℂ ((-Complex.I) • ((Collocation.indefIntMatrixNeg 1
        (Polynomial.jacobiZero 0 0 n) (fun _ ↦ 1)).map Complex.ofReal)⁻¹),
      μ.im ≤ 0 ∧ μ ≠ 0 := by
  have hunit := (Collocation.isUnit_legendre_indefIntMatrixNeg n).1
  have hspec := legendre_spectrum_neg_eq_pos n
  have hre_nonneg := (Collocation.re_nonneg_mem_spectrum_legendre_indefIntMatrixPos n).1
  intro μ hμ
  obtain ⟨hμ_ne, hmem⟩ :=
    mem_spectrum_inv_smul_iff hunit (neg_ne_zero.mpr Complex.I_ne_zero) hμ
  rw [hspec] at hmem
  have hre := hre_nonneg ((-Complex.I) / μ) hmem
  rw [re_neg_I_div_eq] at hre
  have hnsq : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ_ne
  have hneg_im : 0 ≤ -μ.im / Complex.normSq μ * Complex.normSq μ := mul_nonneg hre hnsq.le
  rw [div_mul_cancel₀ _ hnsq.ne'] at hneg_im
  exact ⟨by linarith, hμ_ne⟩

end ConjectureAndUnconditionalBridges

/-! ### 5. Weighted Inner Product on `(-1, 1)`, Affine Pullback, and Simplex Bounds -/

section WeightedInnerAndSimplexBounds

/-- Weighted inner product $(f, g) = \int_{-1}^1 w(x)\,\overline{f(x)}\,g(x)\,dx$ on `(-1, 1)` for
real weight `w : ℝ → ℝ` and complex-valued functions `f, g : ℝ → ℂ`. -/
noncomputable def weightedInnerUnit (w : ℝ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, (w x : ℂ) * star (f x) * g x

theorem weightedInnerUnit_def (w : ℝ → ℝ) (f g : ℝ → ℂ) :
    weightedInnerUnit w f g = ∫ x in (-1 : ℝ)..1, (w x : ℂ) * star (f x) * g x := rfl

/-- **Exact affine pullback identity for `weightedInnerUnit`**: for `a < b` and pullbacks
`W y = w ((2 * y - (a + b)) / (b - a))`, `F y = f ((2 * y - (a + b)) / (b - a))`, and
`G y = g ((2 * y - (a + b)) / (b - a))`, one has
`weightedInnerUnit w f g = ((2 / (b - a) : ℝ) : ℂ) * ∫ y in a..b, (W y : ℂ) * star (F y) * G y`. -/
theorem weightedInnerUnit_eq_affine_pullback {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (f g : ℝ → ℂ) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    let G : ℝ → ℂ := fun y ↦ g ((2 * y - (a + b)) / (b - a))
    weightedInnerUnit w f g =
      ((2 / (b - a) : ℝ) : ℂ) * ∫ y in a..b, (W y : ℂ) * star (F y) * G y := by
  intro W F G
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun y ↦ (W y : ℂ) * star (F y) * G y) h m (a := -1) (b := 1)
  have hma : m + h * (-1) = a := by dsimp [m, h]; ring
  have hmb : m + h * 1 = b := by dsimp [m, h]; ring
  have harg : ∀ η : ℝ, (2 * (m + h * η) - (a + b)) / (b - a) = η := fun η ↦ by
    dsimp [m, h]; field_simp [hba_ne]; ring
  have hint_eq : (∫ η in (-1 : ℝ)..1,
      (W (m + h * η) : ℂ) * star (F (m + h * η)) * G (m + h * η)) = weightedInnerUnit w f g := by
    rw [weightedInnerUnit_def]
    exact intervalIntegral.integral_congr fun η _ ↦ by simp only [W, F, G, harg]
  rw [hma, hmb, hint_eq, Complex.real_smul] at hcomp
  rw [← hcomp, ← mul_assoc]
  have hcancel : (2 / (b - a) : ℝ) * h = 1 := by dsimp [h]; field_simp [hba_ne]
  have hcancelC : ((2 / (b - a) : ℝ) : ℂ) * (h : ℂ) = 1 := by exact_mod_cast hcancel
  rw [hcancelC, one_mul]

/-- **Counterexample to the `(b - a) / 2` Jacobian factor**: on `(a, b) = (0, 4)` with `w = 1` and
`f = g = 1`, `weightedInnerUnit w f f = 2`, whereas multiplying the `(0, 4)` integral by
`(b - a) / 2` gives `8 ≠ 2`. -/
theorem counterexample_eq_3_8_jacobian_factor :
    let a : ℝ := 0; let b : ℝ := 4; let w : ℝ → ℝ := fun _ ↦ 1; let f : ℝ → ℂ := fun _ ↦ 1
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    weightedInnerUnit w f f = 2 ∧
      (((b - a) / 2 : ℝ) : ℂ) * (∫ y in a..b, (W y : ℂ) * star (F y) * F y) = 8 ∧
      weightedInnerUnit w f f ≠
        (((b - a) / 2 : ℝ) : ℂ) * (∫ y in a..b, (W y : ℂ) * star (F y) * F y) := by
  intro a b w f W F
  have h1 : weightedInnerUnit w f f = 2 := by simp [weightedInnerUnit_def, w, f]; norm_num
  have h2 : (((b - a) / 2 : ℝ) : ℂ) * (∫ y in a..b, (W y : ℂ) * star (F y) * F y) = 8 := by
    simp [a, b, W, F, w, f]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Fubini simplex identity on `(-1, 1)`**: for any real integrable function `h` on `(-1, 1)`,
`x ↦ h x * ∫ t in (-1)..x, h t` is interval integrable on `(-1, 1)` and its integral equals
`(1 / 2) * (∫ x in (-1)..1, h x) ^ 2`. -/
private lemma integral_mul_indefInt_unit {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioo (-1 : ℝ) 1) volume) :
    IntervalIntegrable (fun x ↦ h x * ∫ t in (-1 : ℝ)..x, h t) volume (-1) 1 ∧
      ∫ x in (-1 : ℝ)..1, h x * (∫ t in (-1 : ℝ)..x, h t) =
        (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, h x) ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hh_μ : Integrable h μ := hh
  have hprod : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2) (μ.prod μ) := hh_μ.mul_prod hh_μ
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ h p.1 * h p.2
  let K' : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ h p.1 * h p.2
  have hK_int : Integrable K (μ.prod μ) :=
    hprod.indicator (measurableSet_le measurable_snd measurable_fst)
  have hK'_int : Integrable K' (μ.prod μ) :=
    hprod.indicator (measurableSet_le measurable_fst measurable_snd)
  have hswap_eq : ∫ p, K' p ∂(μ.prod μ) = ∫ p, K p ∂(μ.prod μ) := by
    have hK'_eq : K' = fun p ↦ K p.swap := by ext ⟨x, y⟩; simp [K, K', Set.indicator, mul_comm]
    rw [hK'_eq, MeasureTheory.integral_prod_swap K]
  have hm_ne : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    Set.compl_ofPred (fun p : ℝ × ℝ ↦ p.1 = p.2) ▸
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hm_ne]; refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Filter.eventually_iff, mem_ae_iff,
      (Set.ext fun y ↦ by simp [eq_comm] : {y : ℝ | x ≠ y}ᶜ = {x})]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)
  have hsum_ae : (fun p ↦ K p + K' p) =ᵐ[μ.prod μ] fun p ↦ h p.1 * h p.2 := by
    filter_upwards [hdiag] with p hne; dsimp [K, K', Set.indicator]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [not_le.mpr hlt, hlt.le]
    · simp [not_le.mpr hgt, hgt.le]
  have h2K : 2 * ∫ p, K p ∂(μ.prod μ) = (∫ x in (-1 : ℝ)..1, h x) ^ 2 := by
    have hadd : ∫ p, (K p + K' p) ∂(μ.prod μ) =
        ∫ p, (h p.1 * h p.2) ∂(μ.prod μ) := integral_congr_ae hsum_ae
    rw [integral_add hK_int hK'_int, hswap_eq, MeasureTheory.integral_prod_mul h h] at hadd
    have hunit : ∫ x, h x ∂μ = ∫ x in (-1 : ℝ)..1, h x := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hunit] at hadd; linarith [sq (∫ x in (-1 : ℝ)..1, h x)]
  have hslice_ae : (fun x ↦ ∫ t, K (x, t) ∂μ) =ᵐ[μ] fun x ↦ h x * ∫ t in (-1 : ℝ)..x, h t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hind : (fun t ↦ K (x, t)) = (Set.Iic x).indicator fun t ↦ h x * h t := by
      ext t; simp [K, Set.indicator]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hset : Set.Iic x ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨htx, h1, _⟩ ↦ ⟨h1, htx⟩, fun ⟨h1, htx⟩ ↦ ⟨htx, h1, htx.trans_lt hx.2⟩⟩
    rw [hset, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx.1.le]
  have hrhs_ivl : IntervalIntegrable (fun x ↦ h x * ∫ t in (-1 : ℝ)..x, h t) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (hK_int.integral_prod_left.congr hslice_ae)
  have hfub : ∫ p, K p ∂(μ.prod μ) = ∫ x in (-1 : ℝ)..1, h x * (∫ t in (-1 : ℝ)..x, h t) := by
    rw [MeasureTheory.integral_prod K hK_int, integral_congr_ae hslice_ae,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact ⟨hrhs_ivl, by linarith⟩

/-- **Exact complex affine change-of-variables identity** for the weighted iterated integral on
`(a, b)` (`a < b`). -/
theorem weighted_indefInt_pullback_eq {a b : ℝ} (hab : a < b) (w : ℝ → ℝ) (f : ℝ → ℂ) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    (∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)) =
      (((b - a) ^ 2 / 4 : ℝ) : ℂ) *
        ∫ η in (-1 : ℝ)..1, (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ) := by
  intro W F
  set m : ℝ := (a + b) / 2; set h : ℝ := (b - a) / 2
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hma : m + h * (-1) = a := by dsimp [m, h]; ring
  have hmb : m + h * 1 = b := by dsimp [m, h]; ring
  have harg : ∀ u : ℝ, (2 * (m + h * u) - (a + b)) / (b - a) = u := fun u ↦ by
    dsimp [m, h]; field_simp [hba_ne]; ring
  have hinner : ∀ η : ℝ, (∫ t in a..(m + h * η), (W t : ℂ) * F t) =
      (h : ℂ) * ∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ := fun η ↦ by
    have hc := intervalIntegral.smul_integral_comp_add_mul
      (fun t ↦ (W t : ℂ) * F t) h m (a := -1) (b := η)
    rw [hma, Complex.real_smul] at hc; rw [← hc]; congr 1
    exact intervalIntegral.integral_congr fun ξ _ ↦ by simp only [W, F, harg]
  have houter := intervalIntegral.smul_integral_comp_add_mul
    (fun y ↦ (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)) h m (a := -1) (b := 1)
  rw [hma, hmb, Complex.real_smul] at houter; rw [← houter]
  have hpull : (∫ η in (-1 : ℝ)..1,
        (W (m + h * η) : ℂ) * star (F (m + h * η)) * (∫ t in a..(m + h * η), (W t : ℂ) * F t)) =
      (h : ℂ) * ∫ η in (-1 : ℝ)..1,
        (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun η _ ↦ by simp only [W, F, harg, hinner]; ring
  rw [hpull, ← mul_assoc]; congr 1; dsimp [h]; push_cast; ring

/-- **Exact norm affine change-of-variables identity** for the weighted iterated integral on
`(a, b)` (`a < b`). -/
theorem norm_weighted_indefInt_pullback_eq {a b : ℝ} (hab : a < b) (w : ℝ → ℝ) (f : ℝ → ℂ) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ =
      (b - a) ^ 2 / 4 *
        ‖∫ η in (-1 : ℝ)..1, (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ)‖ := by
  intro W F
  rw [weighted_indefInt_pullback_eq hab w f, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (b - a) ^ 2 / 4)]

/-- **Sharp `(b - a) ^ 2 / 8` simplex upper bound** for the weighted iterated integral on `(a, b)`
when `w` is a.e. nonnegative on `(-1, 1)` and `x ↦ (w x : ℂ) * f x` is integrable on `(-1, 1)`. -/
theorem norm_weighted_indefInt_pullback_le_div_eight {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ} {f : ℝ → ℂ}
    (hw_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 ≤ w x)
    (hwf : IntegrableOn (fun x ↦ (w x : ℂ) * f x) (Set.Ioo (-1 : ℝ) 1) volume) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ ≤
      (b - a) ^ 2 / 8 * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 := by
  intro W F; rw [norm_weighted_indefInt_pullback_eq hab w f]
  have hw_vol : ∀ᵐ x ∂volume, x ∈ Set.Ioc (-1 : ℝ) 1 → 0 ≤ w x :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc hw_nn)
  have hnorm_ae_Ioo : (fun x ↦ ‖(w x : ℂ) * f x‖) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ w x * ‖f x‖ := by
    filter_upwards [hw_nn] with x hx; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  obtain ⟨hdom_ivl, hsimplex⟩ := integral_mul_indefInt_unit (hwf.norm.congr hnorm_ae_Ioo)
  have hunit_bound :
      ‖∫ η in (-1 : ℝ)..1, (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ)‖ ≤
        (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 := by
    rw [← hsimplex]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1) ?_ hdom_ivl
    filter_upwards [hw_vol] with η hη_nn hη_mem
    have hinner_le : ‖∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ‖ ≤ ∫ ξ in (-1 : ℝ)..η, w ξ * ‖f ξ‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun ξ ↦ (w ξ : ℂ) * f ξ) hη_mem.1.le
      have hsub : Set.uIoc (-1 : ℝ) η ⊆ Set.Ioc (-1 : ℝ) 1 := by
        rw [Set.uIoc_of_le hη_mem.1.le]; exact Set.Ioc_subset_Ioc_right hη_mem.2
      have hae_sub : ∀ᵐ ξ ∂volume, ξ ∈ Set.uIoc (-1 : ℝ) η →
          ‖(w ξ : ℂ) * f ξ‖ = w ξ * ‖f ξ‖ := by
        filter_upwards [hw_vol] with ξ hξ hmem
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hξ (hsub hmem))]
      rwa [intervalIntegral.integral_congr_ae hae_sub] at h1
    calc ‖(w η : ℂ) * star (f η) * ∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ‖
        = (w η * ‖f η‖) * ‖∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nn hη_mem), norm_star]
      _ ≤ (w η * ‖f η‖) * ∫ ξ in (-1 : ℝ)..η, w ξ * ‖f ξ‖ :=
          mul_le_mul_of_nonneg_left hinner_le (mul_nonneg (hη_nn hη_mem) (norm_nonneg _))
  calc (b - a) ^ 2 / 4 *
        ‖∫ η in (-1 : ℝ)..1, (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ)‖
      ≤ (b - a) ^ 2 / 4 * ((1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hunit_bound (by positivity)
    _ = (b - a) ^ 2 / 8 * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 := by ring

/-- **Outer `(b - a) ^ 2 / 2` upper bound** for the weighted iterated integral on `(a, b)` when `w`
is a.e. nonnegative on `(-1, 1)` and `x ↦ (w x : ℂ) * f x` is integrable on `(-1, 1)`. -/
theorem norm_weighted_indefInt_pullback_le_div_two {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ} {f : ℝ → ℂ}
    (hw_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 ≤ w x)
    (hwf : IntegrableOn (fun x ↦ (w x : ℂ) * f x) (Set.Ioo (-1 : ℝ) 1) volume) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ ≤
      (b - a) ^ 2 / 2 * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 := by
  intro W F
  have h8 := norm_weighted_indefInt_pullback_le_div_eight hab hw_nn hwf
  nlinarith [sq_nonneg (b - a), sq_nonneg (∫ x in (-1 : ℝ)..1, w x * ‖f x‖)]

/-- **Weighted Hilbert space ($\mathbf{H}_w$) simplex bounds**: if `a < b`, `w` is a.e. nonnegative
and integrable on `(-1, 1)`, and `f` is measurable on `(-1, 1)` with
`∫_{(-1, 1)} w(x) ‖f(x)‖^2 dx < ∞`, then `x ↦ w x * ‖f x‖` is integrable on `(-1, 1)` and the
exact `(b - a) ^ 2 / 4` scaling, sharp `(b - a) ^ 2 / 8` bound, and outer `(b - a) ^ 2 / 2` bound
all hold. -/
theorem weighted_indefInt_pullback_bounds_of_sq_integrable {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ} {f : ℝ → ℂ}
    (hw_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 ≤ w x)
    (hw_int : IntegrableOn w (Set.Ioo (-1 : ℝ) 1) volume)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hf_sq : IntegrableOn (fun x ↦ w x * ‖f x‖ ^ 2) (Set.Ioo (-1 : ℝ) 1) volume) :
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    IntegrableOn (fun x ↦ w x * ‖f x‖) (Set.Ioo (-1 : ℝ) 1) volume ∧
      ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ =
        (b - a) ^ 2 / 4 *
          ‖∫ η in (-1 : ℝ)..1, (w η : ℂ) * star (f η) * (∫ ξ in (-1 : ℝ)..η, (w ξ : ℂ) * f ξ)‖ ∧
      ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ ≤
        (b - a) ^ 2 / 8 * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 ∧
      ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ ≤
        (b - a) ^ 2 / 2 * (∫ x in (-1 : ℝ)..1, w x * ‖f x‖) ^ 2 := by
  intro W F
  have hwf : IntegrableOn (fun x ↦ (w x : ℂ) * f x) (Set.Ioo (-1 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * (w x + w x * ‖f x‖ ^ 2))
        (Set.Ioo (-1 : ℝ) 1) volume := (hw_int.add hf_sq).const_mul (1 / 2)
    have hw_meas : AEStronglyMeasurable (fun x ↦ (w x : ℂ))
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hw_int.aestronglyMeasurable
    refine hdom.mono' (hw_meas.mul hf_meas) ?_
    filter_upwards [hw_nn] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    nlinarith [sq_nonneg (‖f x‖ - 1)]
  have hh_int : IntegrableOn (fun x ↦ w x * ‖f x‖) (Set.Ioo (-1 : ℝ) 1) volume := by
    refine hwf.norm.congr ?_
    filter_upwards [hw_nn] with x hx; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact ⟨hh_int, norm_weighted_indefInt_pullback_eq hab w f,
    norm_weighted_indefInt_pullback_le_div_eight hab hw_nn hwf,
    norm_weighted_indefInt_pullback_le_div_two hab hw_nn hwf⟩

/-- **Counterexample to the `(b - a) ^ 2 / 2` intermediate equality**: on `(a, b) = (-1, 1)` with
`w = 1` and `f = 1`, the left-hand side
`‖∫ y in -1..1, (W y : ℂ) * star (F y) * (∫ t in -1..y, (W t : ℂ) * F t)‖` equals `2`, whereas
`(b - a) ^ 2 / 2 * ‖∫ η in -1..1, star (f η) * (∫ ξ in -1..η, f ξ)‖` equals `4 ≠ 2`. -/
theorem counterexample_eq_3_9_intermediate_equality :
    let a : ℝ := -1; let b : ℝ := 1; let w : ℝ → ℝ := fun _ ↦ 1; let f : ℝ → ℂ := fun _ ↦ 1
    let W : ℝ → ℝ := fun y ↦ w ((2 * y - (a + b)) / (b - a))
    let F : ℝ → ℂ := fun y ↦ f ((2 * y - (a + b)) / (b - a))
    ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ = 2 ∧
      (b - a) ^ 2 / 2 * ‖∫ η in (-1 : ℝ)..1, star (f η) * (∫ ξ in (-1 : ℝ)..η, f ξ)‖ = 4 ∧
      ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ ≠
        (b - a) ^ 2 / 2 * ‖∫ η in (-1 : ℝ)..1, star (f η) * (∫ ξ in (-1 : ℝ)..η, f ξ)‖ := by
  intro a b w f W F
  have hunit : ∫ η in (-1 : ℝ)..1, (∫ ξ in (-1 : ℝ)..η, (1 : ℂ)) = 2 := by
    have hinner : (fun η : ℝ ↦ ∫ ξ in (-1 : ℝ)..η, (1 : ℂ)) = fun η : ℝ ↦ ((η + 1 : ℝ) : ℂ) := by
      ext η; simp [sub_neg_eq_add]
    rw [hinner, intervalIntegral.integral_ofReal]
    have hderiv : ∀ η ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2 / 2) (η + 1) η := fun η _ ↦
      ((((hasDerivAt_id η).add_const (1 : ℝ)).pow 2).div_const 2).congr_deriv
        (by simp only [id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.add continuous_const).intervalIntegrable (-1) 1)]; norm_num
  have hlhs : ‖∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)‖ = 2 := by
    have heq : (∫ y in a..b, (W y : ℂ) * star (F y) * (∫ t in a..y, (W t : ℂ) * F t)) =
        ∫ η in (-1 : ℝ)..1, (∫ ξ in (-1 : ℝ)..η, (1 : ℂ)) := by simp [a, b, W, F, w, f]
    rw [heq, hunit]; norm_num
  have hrhs : (b - a) ^ 2 / 2 *
      ‖∫ η in (-1 : ℝ)..1, star (f η) * (∫ ξ in (-1 : ℝ)..η, f ξ)‖ = 4 := by
    have heq : (∫ η in (-1 : ℝ)..1, star (f η) * (∫ ξ in (-1 : ℝ)..η, f ξ)) =
        ∫ η in (-1 : ℝ)..1, (∫ ξ in (-1 : ℝ)..η, (1 : ℂ)) := by simp [f]
    rw [heq, hunit]; dsimp [a, b]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end WeightedInnerAndSimplexBounds

end Papers.arxiv_1809_05607
