module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v1),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.SplineQuasiInterp
public import Papers.arxiv_1807_03563.ModifiedMoments

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Matrix.Mul

/-!
# Spline Quasi-Interpolation Quadrature Schemes (`arXiv:1807.03563v1`)

Formalization of Sections 4.2, 4.3, and 4.4 (`Quadrature.tex:88–259`) of Falini, Giannelli,
Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with hierarchical B-splines based on
quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`), proved under standard Lean axioms:

1. **Section 4.2 (`Quadrature.tex:88–144`) — Hermite & Nodal Spline Quasi-Interpolation**:
   * Quadratic ($p = 2$) Hermite quasi-interpolation coefficients `hermiteQuadraticQICoeff` and
     spline operator `hermiteQuadraticQI` on the uniform open knot vector
     `Quadrature.uniformOpenKnotVector n 2 a b`, together with exact degree-`≤ 2` polynomial
     reproduction (`hermiteQuadraticQI_eval_poly`).
   * Nodal finite-difference quadrature `\eqref{Q1}` (`nodalSplineQuad`), the definite B-spline
     integral formula `\eqref{eqn:integBspline}` (`bsplineIntegral_eq`), $O(|\boldsymbol{\tau}|^
     {p+1})$ error bound (`nodalSplineQuad_error_le`), and even-$p$ $O(|\boldsymbol{\tau}|^{p+2})$
     superconvergence (`nodalSplineQuad_error_le_of_even`).
   * **Remark 1 (`\label{rmk:QI}`, `Quadrature.tex:142–144`)**: scaling identity
     `iteratedDeriv_comp_sub_div` showing that `iteratedDeriv (p + 1)` of a dilated cardinal
     function $t \mapsto b_0((t - a) / h)$ scales as $h^{-(p + 1)}$, explaining the loss of
     accuracy when applying `\eqref{Q1}` directly to $B_i^{\mathcal{H}} g$ as $h_{\ell_i} \to 0$.
2. **Section 4.3 (`Quadrature.tex:148–190`) — Regular Quadrature with a B-Spline Factor**:
   * Regular B-spline-weighted integral $I_B[g] = \int_{c_1}^{c_2} B(s)\,g(s)\,ds$
     (`regularBsplineIntegral`, `\eqref{intreg}`), local product-space quadrature weights
     $\mathbf{w}^{(i)} = \hat{C}^{(p)} G^{(p,d)} \mathbf{K}^{(d+p)}$ (`regularQuadWeights`), and
     rule `\eqref{Q2}` (`regularBsplineQuad`).
   * Exact spline-product quadrature identity `regularBsplineQuad_eq_integral_mul_quasiInterp`:
     $\mathcal{I}^Q_B[g] = \int_{c_1}^{c_2} B(s)\,\sigma_g(s)\,ds$, plus exactness for
     polynomials of degree `≤ p` (`regularBsplineQuad_eval_poly`).
   * Tensor-product double quadrature `doubleRegularQuad` (`\eqref{eqn:IK1}`) and outer
     right-hand side quadratures `rhsIndirectQuad`, `rhsDoubleLayerQuad` for $\boldsymbol{\beta}_1$
     and $\boldsymbol{\beta}_2$ (`Quadrature.tex:189–194`).
3. **Section 4.4 (`Quadrature.tex:197–256`) — Singular Quadrature with a B-Spline Factor**:
   * Singular B-spline-weighted integral
     $I_{w^s}[g] = \int_{c_1}^{c_2} K_2(s, t)\,B(t)\,g(t)\,dt$ (`singularBsplineIntegral`,
     `\eqref{singint}`), modified-moment weight vector
     $\boldsymbol{\eta}^{(i)}(s) = \hat{C}^{(p)} G^{(p,d)} \boldsymbol{\mu}^{(i)}(s)$
     (`singularQuadWeights`), and rule `\eqref{Q3}` (`singularBsplineQuad`).
   * Exact spline-product representation `singularBsplineQuad_eq_integral_mul_quasiInterp`:
     $\mathcal{I}^Q_{w^s}[g] = \int_{c_1}^{c_2} K_2(s, t)\,B(t)\,\sigma_g(t)\,dt$, plus exactness
     for polynomials of degree `≤ p` (`singularBsplineQuad_eval_poly`).
   * Compact algebraic matrix assembly identity for $I_{K_2}^{(i,j)}$ (`doubleSingularQuad`,
     `doubleSingularQuad_eq_matrix_form`, `Quadrature.tex:247–253`).

## Main declarations

* `Papers.«arxiv-1807.03563».hermiteQuadraticQICoeff`,
  `Papers.«arxiv-1807.03563».hermiteQuadraticQI`,
  `Papers.«arxiv-1807.03563».hermiteQuadraticQI_eval_poly`,
  `Papers.«arxiv-1807.03563».bsplineIntegral_eq`,
  `Papers.«arxiv-1807.03563».iteratedDeriv_comp_sub_div`
* `Papers.«arxiv-1807.03563».regularBsplineIntegral`,
  `Papers.«arxiv-1807.03563».regularQuadWeights`,
  `Papers.«arxiv-1807.03563».regularBsplineQuad`,
  `Papers.«arxiv-1807.03563».regularBsplineQuad_eq_integral_mul_quasiInterp`,
  `Papers.«arxiv-1807.03563».regularBsplineQuad_eval_poly`,
  `Papers.«arxiv-1807.03563».doubleRegularQuad`
* `Papers.«arxiv-1807.03563».singularBsplineIntegral`,
  `Papers.«arxiv-1807.03563».singularQuadWeights`,
  `Papers.«arxiv-1807.03563».singularBsplineQuad`,
  `Papers.«arxiv-1807.03563».singularBsplineQuad_eq_integral_mul_quasiInterp`,
  `Papers.«arxiv-1807.03563».singularBsplineQuad_eval_poly`,
  `Papers.«arxiv-1807.03563».doubleSingularQuad`,
  `Papers.«arxiv-1807.03563».doubleSingularQuad_eq_matrix_form`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v1`, lines 88–259):
  quadratic Hermite QI functionals, `\eqref{Q1}`, `\eqref{eqn:integBspline}`, Remark 1
  (`\label{rmk:QI}`), `\eqref{intreg}`, `\eqref{Q2}`, `\eqref{eqn:IK1}`, `\eqref{singint}`,
  `\eqref{Q3}`, and compact singular double-integral matrix assembly (`Quadrature.tex:247–253`).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-1807.03563/Errata.lean` for:
* the printed step-size factor $(\tau_{j+1} - \tau_j)/4$ in `Quadrature.tex:106` (repaired here
  to $(\tau_{j+2} - \tau_{j+1})/4$);
* the printed basis dimension $n + p + 1$ in `Quadrature.tex:123, 137, 168` (`n + p` in
  `Quadrature.splineQuasiInterpMatrix`, `regularQuadWeights`, `singularQuadWeights`);
* the pullback notation $u_D \circ \mathbf{F}^{-1}$ in `Quadrature.tex:189` ($u_D \circ
  \mathbf{F}$ in `rhsIndirectQuad`); and
* the open-curve monomial moment exponent typo in `\eqref{eqn:momentsValues}`
  (`ModifiedMoments.lean`).
-/

public section

open Filter Finset Matrix MeasureTheory Polynomial
open scoped BigOperators Interval Matrix Real

namespace Papers.arxiv_1807_03563

/-! ### 1. Section 4.2: Quadratic Hermite Quasi-Interpolation & Nodal Rule `\eqref{Q1}` -/

/-- Quadratic ($p = 2$) Hermite quasi-interpolation coefficient functional $\lambda_j(g)$ on the
uniform open knot vector `Quadrature.uniformOpenKnotVector n 2 a b` (`Quadrature.tex:105–108`,
using the repaired step width $(\tau_{j+2} - \tau_{j+1})/4$): $\lambda_{-2} = g(\tau_0)$
(`m = 0`), $\lambda_{n-1} = g(\tau_n)$ (`m = n + 1`), and for $j \in \{-1, \dots, n - 2\}$
(indexed by `m = j + 2 ∈ {1, ..., n}` with `τL = τ_{j+1} = expandedKnot (m + 1)` and
`τR = τ_{j+2} = expandedKnot (m + 2)`),
$\lambda_j(g) = \frac{1}{2}(g(\tau_{j+1}) + g(\tau_{j+2})) -
\frac{\tau_{j+2} - \tau_{j+1}}{4}(g'(\tau_{j+2}) - g'(\tau_{j+1}))$. -/
noncomputable def hermiteQuadraticQICoeff (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ)
    (m : Fin (n + 2)) : ℝ :=
  if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
  else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
  else
    let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
    let τL := Ξ.expandedKnot (m.val + 1)
    let τR := Ξ.expandedKnot (m.val + 2)
    (1 / 2 : ℝ) * (g τL + g τR) - ((τR - τL) / 4) * (g' τR - g' τL)

theorem hermiteQuadraticQICoeff_def (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) :
    hermiteQuadraticQICoeff n a b g g' = fun m : Fin (n + 2) ↦
      if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
      else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
      else
        let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
        let τL := Ξ.expandedKnot (m.val + 1)
        let τR := Ξ.expandedKnot (m.val + 2)
        (1 / 2 : ℝ) * (g τL + g τR) - ((τR - τL) / 4) * (g' τR - g' τL) := by rfl

@[simp, grind =]
theorem hermiteQuadraticQICoeff_apply (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) (m : Fin (n + 2)) :
    hermiteQuadraticQICoeff n a b g g' m =
      if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
      else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
      else
        let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
        let τL := Ξ.expandedKnot (m.val + 1)
        let τR := Ξ.expandedKnot (m.val + 2)
        (1 / 2 : ℝ) * (g τL + g τR) - ((τR - τL) / 4) * (g' τR - g' τL) := by rfl

/-- Quadratic Hermite spline quasi-interpolant $\sigma_g = \sum_{m=0}^{n+1} \lambda_m(g)\,
B_{m, 2}^{(\boldsymbol{\tau})}$ (`Quadrature.tex:100–108`). -/
noncomputable def hermiteQuadraticQI (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + 2), hermiteQuadraticQICoeff n a b g g' m *
    BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x

theorem hermiteQuadraticQI_def (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) :
    hermiteQuadraticQI n a b g g' = fun x ↦
      ∑ m : Fin (n + 2), hermiteQuadraticQICoeff n a b g g' m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x := by rfl

@[simp, grind =]
theorem hermiteQuadraticQI_apply (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) (x : ℝ) :
    hermiteQuadraticQI n a b g g' x =
      ∑ m : Fin (n + 2), hermiteQuadraticQICoeff n a b g g' m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x := by rfl

private lemma eval_taylor_deg_le_two {P : ℝ[X]} (hP : P.natDegree ≤ 2) (τ z : ℝ) :
    P.eval z = P.eval τ + P.derivative.eval τ * (z - τ) +
      ((derivative (derivative P)).eval τ / 2) * (z - τ) ^ 2 := by
  let R : ℝ[X] := P - (C (P.eval τ) + C (P.derivative.eval τ) * (X - C τ) +
    C ((derivative (derivative P)).eval τ / 2) * (X - C τ) ^ 2)
  have hRdeg : R.natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le hP ?_)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp [natDegree_pow])
  have hR0 : R.eval τ = 0 := by simp [R]
  have hR1 : R.derivative.eval τ = 0 := by
    simp [R, derivative_sub, derivative_add, derivative_mul, derivative_pow]
  have hR2 : R.derivative.derivative.eval τ = 0 := by
    simp [R, derivative_sub, derivative_add, derivative_mul, derivative_pow]
  let S : ℝ[X] := R.comp (X + C τ)
  have hS_deg : S.natDegree ≤ 2 :=
    natDegree_comp_le.trans (by simpa [natDegree_X_add_C] using hRdeg)
  have hS0 : S.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp [S]
    rw [eval_comp, eval_add, eval_X, eval_C, zero_add, hR0]
  have hS1 : S.coeff 1 = 0 := by
    have h : S.derivative.eval 0 = S.coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rw [← h]; simp [S, derivative_comp, hR1]
  have hS2 : S.coeff 2 = 0 := by
    have h : S.derivative.derivative.eval 0 = 2 * S.coeff 2 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative]; norm_num; ring
    have hval : S.derivative.derivative.eval 0 = 0 := by
      simp [S, derivative_comp, hR2]
    linarith
  have hS_zero : S = 0 := by
    ext k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k by omega) with rfl | rfl | rfl | hk
    · simp [hS0]
    · simp [hS1]
    · simp [hS2]
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hS_deg hk)]
  have hR_zero : R = 0 := by
    have hx : R = S.comp (X - C τ) := by
      dsimp [S]; rw [comp_assoc]; simp
    rw [hx, hS_zero, zero_comp]
  have hev := congrArg (eval z) hR_zero
  simp only [R, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
  exact sub_eq_zero.mp hev

private lemma eval_taylor_deg_le_one {Q : ℝ[X]} (hQ : Q.natDegree ≤ 1) (τ z : ℝ) :
    Q.eval z = Q.eval τ + Q.derivative.eval τ * (z - τ) := by
  have hQ2 : Q.natDegree ≤ 2 := hQ.trans (by decide)
  have h2 : Q.derivative.derivative = 0 :=
    iterate_derivative_eq_zero (show Q.natDegree < 2 by omega)
  have h := eval_taylor_deg_le_two hQ2 τ z
  rw [h2, eval_zero, zero_div, zero_mul, add_zero] at h
  exact h

private lemma deBoorFixDual_two_eval_midpoint (k : ℕ → ℝ) (m : ℕ) (P : ℝ[X])
    (hP : P.natDegree ≤ 2) :
    BSpline.deBoorFixDual k 2 m ((k (m + 1) + k (m + 2)) / 2) P =
      (1 / 2 : ℝ) * (P.eval (k (m + 1)) + P.eval (k (m + 2))) -
        ((k (m + 2) - k (m + 1)) / 4) * (P.derivative.eval (k (m + 2)) -
          P.derivative.eval (k (m + 1))) := by
  set α := k (m + 1)
  set β := k (m + 2)
  set τ := (α + β) / 2
  have hm : BSpline.marsdenPoly k 2 m = (C α - X) * (C β - X) := by
    rw [BSpline.marsdenPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  have hm0 : (BSpline.marsdenPoly k 2 m).eval τ = -((β - α) ^ 2 / 4) := by
    rw [hm, eval_mul, eval_sub, eval_sub, eval_C, eval_C, eval_X]
    dsimp only [τ]; ring
  have hm1 : (derivative (BSpline.marsdenPoly k 2 m)).eval τ = 0 := by
    rw [hm, derivative_mul, derivative_sub, derivative_C, derivative_X,
      derivative_sub, derivative_C, derivative_X]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, eval_one]
    dsimp only [τ]; ring
  have hm2 : (derivative (derivative (BSpline.marsdenPoly k 2 m))).eval τ = 2 := by
    rw [hm, derivative_mul, derivative_sub, derivative_C, derivative_X,
      derivative_sub, derivative_C, derivative_X, zero_sub, neg_mul, mul_neg, one_mul, mul_one,
      derivative_add, derivative_neg, derivative_neg, derivative_sub, derivative_C, derivative_X]
    simp only [eval_add, eval_neg, eval_sub, eval_zero, eval_one]
    norm_num
  rw [BSpline.deBoorFixDual_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl,
    Function.iterate_zero, Function.iterate_succ_apply',
    id_eq, hm0, hm1, hm2, show Nat.factorial 2 = 2 by decide]
  have hdeg1 : P.derivative.natDegree ≤ 1 := by
    have := Polynomial.natDegree_derivative_le (p := P); omega
  rw [eval_taylor_deg_le_two hP τ α, eval_taylor_deg_le_two hP τ β,
    eval_taylor_deg_le_one hdeg1 τ α, eval_taylor_deg_le_one hdeg1 τ β]
  dsimp only [τ]; ring

private lemma iterate_derivative_X_pow_eval_zero (r ν : ℕ) :
    (derivative^[ν] (X ^ r : ℝ[X])).eval 0 = if ν = r then (r.factorial : ℝ) else 0 := by
  have hpow : derivative^[ν] (X ^ r : ℝ[X]) = C (r.descFactorial ν : ℝ) * X ^ (r - ν) := by
    induction ν with
    | zero => simp
    | succ ν ihv =>
      rw [Function.iterate_succ_apply', ihv, derivative_C_mul, derivative_X_pow]
      rcases le_or_gt r ν with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rw [Nat.descFactorial_succ, show r - ν - 1 = r - (ν + 1) by omega]
        push_cast; simp only [C_mul]; ring
  rw [hpow, eval_mul, eval_C, eval_pow, eval_X]
  rcases lt_trichotomy ν r with hlt | rfl | hgt
  · simp [show r - ν ≠ 0 by omega, hlt.ne]
  · simp [Nat.descFactorial_self]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, hgt.ne']

private lemma iterate_derivative_C_sub_X_pow_eval_zero (x : ℝ) (m : ℕ) :
    (derivative^[m] ((C x - X) ^ 2)).eval 0 =
      (-1 : ℝ) ^ m * (Nat.descFactorial 2 m : ℝ) * x ^ (2 - m) := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 2 < m by omega) with rfl | rfl | rfl | hm
  · simp
  · simp only [Function.iterate_one, derivative_pow, derivative_sub, derivative_C, derivative_X,
      zero_sub, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_neg, eval_one,
      Nat.cast_ofNat, pow_one, Nat.descFactorial_one]; ring
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, derivative_pow,
      derivative_sub, derivative_C, derivative_X, zero_sub, derivative_mul,
      derivative_neg, derivative_one, eval_add, eval_mul, eval_C, eval_zero, eval_neg, eval_one]
    norm_num [Nat.descFactorial_self]
  · have hlin : (C x - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hdeg : ((C x - X) ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_right 2 hlin)
    have hz : derivative^[m] ((C x - X) ^ 2 : ℝ[X]) = 0 :=
      iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hm)
    rw [hz, eval_zero, Nat.descFactorial_eq_zero_iff_lt.mpr hm]
    simp

/-- Exact quadratic ($p = 2$) polynomial reproduction of `hermiteQuadraticQI` on `[a, b]`
(`Quadrature.tex:105–110`): for every polynomial `P` of degree `≤ 2` with `1 ≤ n` and `a < b`,
$\sigma_P(x) = P(x)$ for all $x \in [a, b]$. -/
theorem hermiteQuadraticQI_eval_poly {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    hermiteQuadraticQI n a b (fun t ↦ P.eval t) (fun t ↦ P.derivative.eval t) x = P.eval x := by
  let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
  have hΞ : Ξ.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector hab
  have hk_mono : Monotone Ξ.expandedKnot := Ξ.expandedKnot_monotone hΞ.isAdmissible
  have hdeg : Ξ.degree = 2 := Quadrature.uniformOpenKnotVector_degree n 2 a b
  have hnum : Ξ.numBasis = n + 2 := Quadrature.numBasis_uniformOpenKnotVector hn 2 a b
  have h2n : 2 ≤ n + 1 := by omega
  have hlt : Ξ.expandedKnot 2 < Ξ.expandedKnot ((n + 1) + 1) := by
    have hfk := hΞ.expandedKnot_eq_firstKnot_of_le (idx := 2) (by rw [hdeg])
    have hlk := hΞ.expandedKnot_eq_lastKnot_of_ge (idx := n + 1 + 1) (by rw [hnum])
    rw [hfk, hlk, Quadrature.firstKnot_uniformOpenKnotVector,
      Quadrature.lastKnot_uniformOpenKnotVector]
    exact hab
  have hclamp : ∀ r ∈ Finset.Icc 1 2,
      Ξ.expandedKnot ((n + 1) + r) = Ξ.expandedKnot ((n + 1) + 1) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    have h1 := hΞ.expandedKnot_eq_lastKnot_of_ge (idx := n + 1 + r) (by rw [hnum]; omega)
    have h2 := hΞ.expandedKnot_eq_lastKnot_of_ge (idx := n + 1 + 1) (by rw [hnum])
    rw [h1, h2]
  have hx_mem : x ∈ Set.Icc (Ξ.expandedKnot 2) (Ξ.expandedKnot ((n + 1) + 1)) := by
    have hfk := hΞ.expandedKnot_eq_firstKnot_of_le (idx := 2) (by rw [hdeg])
    have hlk := hΞ.expandedKnot_eq_lastKnot_of_ge (idx := n + 1 + 1) (by rw [hnum])
    rw [hfk, hlk, Quadrature.firstKnot_uniformOpenKnotVector,
      Quadrature.lastKnot_uniformOpenKnotVector]
    exact hx
  have hcoeff : ∀ m : Fin (n + 2),
      hermiteQuadraticQICoeff n a b (fun t ↦ P.eval t) (fun t ↦ P.derivative.eval t) m =
        BSpline.deBoorFixDual Ξ.expandedKnot 2 m.val
          ((Ξ.expandedKnot (m.val + 1) + Ξ.expandedKnot (m.val + 2)) / 2) P := fun m ↦ by
    rw [hermiteQuadraticQICoeff_apply]
    split_ifs with hm0 hmlast
    · have hk1 : Ξ.expandedKnot 1 = a := by
        rw [hΞ.expandedKnot_eq_firstKnot_of_le (by rw [hdeg]; omega),
          Quadrature.firstKnot_uniformOpenKnotVector]
      have hk2 : Ξ.expandedKnot 2 = a := by
        rw [hΞ.expandedKnot_eq_firstKnot_of_le (by rw [hdeg]),
          Quadrature.firstKnot_uniformOpenKnotVector]
      rw [deBoorFixDual_two_eval_midpoint Ξ.expandedKnot m.val P hP, hm0, zero_add, hk1, hk2,
        Quadrature.uniformBreakpoint_zero]; ring
    · have hk1 : Ξ.expandedKnot (m.val + 1) = b := by
        rw [hΞ.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega),
          Quadrature.lastKnot_uniformOpenKnotVector]
      have hk2 : Ξ.expandedKnot (m.val + 2) = b := by
        rw [hΞ.expandedKnot_eq_lastKnot_of_ge (by rw [hnum]; omega),
          Quadrature.lastKnot_uniformOpenKnotVector]
      rw [deBoorFixDual_two_eval_midpoint Ξ.expandedKnot m.val P hP, hk1, hk2,
        Quadrature.uniformBreakpoint_last hn]; ring
    · exact (deBoorFixDual_two_eval_midpoint Ξ.expandedKnot m.val P hP).symm
  have hmars : ∑ m : Fin (n + 2),
      BSpline.clampedBasis Ξ.expandedKnot 2 (n + 1) m.val x •
        BSpline.marsdenPoly Ξ.expandedKnot 2 m.val = (C x - X) ^ 2 := by
    refine Polynomial.funext fun y ↦ ?_
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_pow, eval_sub, eval_C, eval_X]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      BSpline.clampedBasis Ξ.expandedKnot 2 (n + 1) m x *
        (BSpline.marsdenPoly Ξ.expandedKnot 2 m).eval y) (n + 2)]
    simpa [mul_comm] using
      BSpline.sum_marsdenPoly_mul_clampedBasis hk_mono h2n hlt hclamp hx_mem y
  have hmonom : ∀ r ≤ 2, ∑ m : Fin (n + 2),
      BSpline.deBoorFixDual Ξ.expandedKnot 2 m.val
        ((Ξ.expandedKnot (m.val + 1) + Ξ.expandedKnot (m.val + 2)) / 2) (X ^ r) *
        BSpline.clampedBasisFun Ξ m.val x = x ^ r := by
    intro r hr
    have hdual_indep : ∀ (m : ℕ) (τ : ℝ),
        BSpline.deBoorFixDual Ξ.expandedKnot 2 m τ (X ^ r) =
          ((-1 : ℝ) ^ (2 - r) * (r.factorial : ℝ) / (2 : ℝ)) *
            (derivative^[2 - r] (BSpline.marsdenPoly Ξ.expandedKnot 2 m)).eval 0 := fun m τ ↦ by
      have hm_deg : (BSpline.marsdenPoly Ξ.expandedKnot 2 m).natDegree ≤ 2 := by
        rw [BSpline.marsdenPoly_def]
        exact (natDegree_prod_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦
            (natDegree_sub_le _ _).trans (by simp)).trans_eq (by simp))
      have h0 : BSpline.deBoorFixDual Ξ.expandedKnot 2 m τ (X ^ r) =
          BSpline.deBoorFixDual Ξ.expandedKnot 2 m 0 (X ^ r) := by
        let Ψ := BSpline.marsdenPoly Ξ.expandedKnot 2 m
        let c : ℕ → ℝ := fun ν ↦ (-1 : ℝ) ^ (2 - ν) / (2 : ℝ)
        let Φ : ℝ[X] := ∑ ν ∈ Finset.range 3, c ν • (derivative^[2 - ν] Ψ * derivative^[ν] (X ^ r))
        have heval : ∀ z : ℝ, BSpline.deBoorFixDual Ξ.expandedKnot 2 m z (X ^ r) = Φ.eval z :=
          fun z ↦ by
            simp only [BSpline.deBoorFixDual_def, Φ, c, Ψ, eval_finsetSum, eval_smul, eval_mul,
              smul_eq_mul, mul_assoc]
            rfl
        rw [heval τ, heval 0]
        have hd : derivative Φ = 0 := by
          simp only [Φ, derivative_sum, derivative_smul, derivative_mul, smul_add,
            Finset.sum_add_distrib]
          have hm3 : derivative (derivative^[2] Ψ) = 0 := by
            simpa [Function.iterate_succ_apply'] using
              iterate_derivative_eq_zero (Nat.lt_succ_of_le hm_deg)
          have hr3 : derivative (derivative^[2] (X ^ r : ℝ[X])) = 0 := by
            have hr_deg : (X ^ r : ℝ[X]).natDegree ≤ 2 := by simpa using hr
            simpa [Function.iterate_succ_apply'] using
              iterate_derivative_eq_zero (Nat.lt_succ_of_le hr_deg)
          have hA : (∑ ν ∈ Finset.range 3,
                c ν • (derivative (derivative^[2 - ν] Ψ) * derivative^[ν] (X ^ r))) =
              ∑ ν ∈ Finset.range 2,
                c (ν + 1) • (derivative^[2 - ν] Ψ * derivative^[ν + 1] (X ^ r)) := by
            rw [Finset.sum_range_succ', Nat.sub_zero, hm3, zero_mul, smul_zero, add_zero]
            refine Finset.sum_congr rfl fun ν hν ↦ ?_
            have := Finset.mem_range.mp hν
            rw [← Function.iterate_succ_apply' derivative (2 - (ν + 1)) Ψ,
              show (2 - (ν + 1)).succ = 2 - ν by omega]
          have hB : (∑ ν ∈ Finset.range 3,
                c ν • (derivative^[2 - ν] Ψ * derivative (derivative^[ν] (X ^ r)))) =
              ∑ ν ∈ Finset.range 2, c ν • (derivative^[2 - ν] Ψ * derivative^[ν + 1] (X ^ r)) := by
            rw [Finset.sum_range_succ, hr3, mul_zero, smul_zero, add_zero]
            exact Finset.sum_congr rfl fun ν _ ↦ by
              rw [← Function.iterate_succ_apply' derivative ν (X ^ r)]
          rw [hA, hB, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun ν hν ↦ ?_
          have := Finset.mem_range.mp hν
          have hc : c (ν + 1) + c ν = 0 := by
            dsimp [c]; rw [show 2 - ν = (2 - (ν + 1)) + 1 by omega, pow_succ]; ring
          rw [← add_smul, hc, zero_smul]
        rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)]; simp
      rw [h0, BSpline.deBoorFixDual_def, Finset.sum_eq_single r
        (fun ν _ hν ↦ by simp [iterate_derivative_X_pow_eval_zero, hν])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot)]
      simp only [iterate_derivative_X_pow_eval_zero, ↓reduceIte, show Nat.factorial 2 = 2 by decide]
      ring
    have hsum_eval : ∑ m : Fin (n + 2),
        BSpline.clampedBasis Ξ.expandedKnot 2 (n + 1) m.val x *
          (derivative^[2 - r] (BSpline.marsdenPoly Ξ.expandedKnot 2 m.val)).eval 0 =
        (derivative^[2 - r] ((C x - X) ^ 2)).eval 0 := by
      have hder : ∀ (q : ℕ) (S : Finset (Fin (n + 2))) (f : Fin (n + 2) → ℝ[X]),
          derivative^[q] (∑ i ∈ S, f i) = ∑ i ∈ S, derivative^[q] (f i) := fun q S f ↦ by
        induction S using Finset.induction_on with
        | empty =>
          clear hmars
          induction q with
          | zero => simp
          | succ q _ => simp [Function.iterate_succ_apply']
        | insert a S ha ih =>
          have hadd : ∀ (k : ℕ) (A B : ℝ[X]),
              derivative^[k] (A + B) = derivative^[k] A + derivative^[k] B := fun k A B ↦ by
            induction k with | zero => rfl | succ k ihk => simp [Function.iterate_succ_apply', ihk]
          rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
      have hsmul_d : ∀ (q : ℕ) (c : ℝ) (Q : ℝ[X]),
          derivative^[q] (c • Q) = c • derivative^[q] Q := fun q c Q ↦ by
        induction q with | zero => rfl | succ q ihq => simp [Function.iterate_succ_apply', ihq]
      have hd := congrArg (fun Q : ℝ[X] ↦ (derivative^[2 - r] Q).eval 0) hmars
      rw [hder, eval_finsetSum] at hd
      simp_rw [hsmul_d, eval_smul, smul_eq_mul] at hd
      exact hd
    have hc_sub : (derivative^[2 - r] ((C x - X) ^ 2)).eval 0 =
        (-1 : ℝ) ^ (2 - r) * (Nat.descFactorial 2 (2 - r) : ℝ) * x ^ r := by
      simpa [Nat.sub_sub_self hr] using iterate_derivative_C_sub_X_pow_eval_zero x (2 - r)
    simp_rw [BSpline.clampedBasisFun_apply, hnum, show (n + 2 - 1 : ℕ) = n + 1 by omega, hdeg,
      fun m : Fin (n + 2) ↦ hdual_indep m.val
        ((Ξ.expandedKnot (m.val + 1) + Ξ.expandedKnot (m.val + 2)) / 2)]
    rw [show ∑ m : Fin (n + 2),
        ((-1 : ℝ) ^ (2 - r) * (r.factorial : ℝ) / (2 : ℝ)) *
          (derivative^[2 - r] (BSpline.marsdenPoly Ξ.expandedKnot 2 m.val)).eval 0 *
          BSpline.clampedBasis Ξ.expandedKnot 2 (n + 1) m.val x =
      ((-1 : ℝ) ^ (2 - r) * (r.factorial : ℝ) / (2 : ℝ)) *
        ∑ m : Fin (n + 2), BSpline.clampedBasis Ξ.expandedKnot 2 (n + 1) m.val x *
          (derivative^[2 - r] (BSpline.marsdenPoly Ξ.expandedKnot 2 m.val)).eval 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_eval, hc_sub]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · norm_num [Nat.descFactorial]
    · norm_num [Nat.descFactorial]; ring
    · norm_num [Nat.descFactorial]
  rw [hermiteQuadraticQI_apply]
  have hP_decomp : P = ∑ r ∈ Finset.range 3, P.coeff r • X ^ r := by
    conv_lhs => rw [as_sum_range' P 3 (Nat.lt_succ_of_le hP)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  have hsum_coeff : ∀ m : Fin (n + 2),
      hermiteQuadraticQICoeff n a b (fun t ↦ P.eval t) (fun t ↦ P.derivative.eval t) m =
        ∑ r ∈ Finset.range 3, P.coeff r *
          BSpline.deBoorFixDual Ξ.expandedKnot 2 m.val
            ((Ξ.expandedKnot (m.val + 1) + Ξ.expandedKnot (m.val + 2)) / 2) (X ^ r) := fun m ↦ by
    rw [hcoeff m]
    conv_lhs => rw [hP_decomp]
    rw [BSpline.deBoorFixDual_sum]
    exact Finset.sum_congr rfl fun r _ ↦ BSpline.deBoorFixDual_smul _ _ _ _ _ _
  simp_rw [hsum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [hP_decomp, eval_finsetSum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [eval_smul, eval_pow, eval_X, smul_eq_mul]
  rw [← hmonom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **B-spline definite integral formula `\eqref{eqn:integBspline}`** (`Quadrature.tex:134`):
$\int_{k_i}^{k_{i+d+1}} B_{i,d}(s)\,ds = \frac{k_{i+d+1} - k_i}{d + 1}$ for any monotone knot
sequence $k$. -/
theorem bsplineIntegral_eq {k : ℕ → ℝ} (hk : Monotone k) (d i : ℕ) :
    ∫ s in k i..k (i + d + 1), BSpline.basis k d i s =
      (k (i + d + 1) - k i) / ((d + 1 : ℕ) : ℝ) :=
  BSpline.integral_basis_eq hk d i

/-- Nodal finite-difference spline quasi-interpolation quadrature `\eqref{Q1}`
(`Quadrature.tex:117`): matches `Quadrature.splineQuasiInterpQuad n p a b g`. -/
noncomputable def nodalSplineQuad (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  Quadrature.splineQuasiInterpQuad n p a b g

theorem nodalSplineQuad_def (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuad n p a b g = Quadrature.splineQuasiInterpQuad n p a b g := by rfl

@[simp, grind =]
theorem nodalSplineQuad_apply (n p : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    nodalSplineQuad n p a b g = Quadrature.splineQuasiInterpQuad n p a b g := by rfl

/-- Quadrature error bound of order $O(|\boldsymbol{\tau}|^{p+1})$ for `\eqref{Q1}` on
$g \in C^{p+1}[a, b]$ (`Quadrature.tex:140`). -/
theorem nodalSplineQuad_error_le {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n) {a b B : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 1) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - nodalSplineQuad n p a b g| ≤
      Quadrature.splineQuasiInterpErrorConst n p * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 1) * B :=
  Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_contDiffOn hn hpn hab hg hB

/-- Even-$p$ superconvergence of order $O(|\boldsymbol{\tau}|^{p+2})$ for `\eqref{Q1}` on
$g \in C^{p+2}[a, b]$ (`Quadrature.tex:140`). -/
theorem nodalSplineQuad_error_le_of_even {n p : ℕ} (hp : Even p) (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b B : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 2) g (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (p + 2) g (Set.Icc a b) t‖ ≤ B) :
    |(∫ x in a..b, g x) - nodalSplineQuad n p a b g| ≤
      ((1 + (Quadrature.splineQuasiInterpUnitRule n p).weightNorm) * (n : ℝ) ^ (p + 2) /
        ((p + 2).factorial : ℝ)) * (b - a) * ((b - a) / (n : ℝ)) ^ (p + 2) * B :=
  Quadrature.abs_integral_sub_splineQuasiInterpQuad_le_of_even_of_contDiffOn hp hn hpn hab hg hB

/-- **Remark 1 (`\label{rmk:QI}`, `Quadrature.tex:142–144`)**: for any $C^{k}$ reference profile
$b_0 : \mathbb{R} \to \mathbb{R}$, translation $a$, and scale $h > 0$,
$D^{k}[t \mapsto b_0((t - a) / h)](t) = h^{-k} D^{k} b_0((t - a) / h)$, demonstrating that
$\|D^{p+1}(B_i^{\mathcal{H}} g)\|_{L^\infty(\overline{D}_i)}$ scales like $h_{\ell_i}^{-(p+1)}$ as
$h_{\ell_i} \to 0$. -/
theorem iteratedDeriv_comp_sub_div {k : ℕ} {b₀ : ℝ → ℝ} (hb₀ : ContDiff ℝ k b₀)
    (a h t : ℝ) :
    iteratedDeriv k (fun s ↦ b₀ ((s - a) / h)) t =
      h ^ (-(k : ℤ)) * iteratedDeriv k b₀ ((t - a) / h) := by
  have hfun : (fun s : ℝ ↦ b₀ ((s - a) / h)) =
      fun s ↦ (fun u : ℝ ↦ b₀ (h⁻¹ * u)) (s - a) := by
    ext s; rw [div_eq_inv_mul]
  rw [hfun]
  have h1 := congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun u : ℝ ↦ b₀ (h⁻¹ * u))
    (s := a)) t
  have h2 := congrFun (iteratedDeriv_comp_const_mul hb₀ h⁻¹) (t - a)
  rw [h1, h2, ← div_eq_inv_mul, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]

/-- Product scaling consequence for Remark 1 (`\label{rmk:QI}`): taking absolute values in
`iteratedDeriv_comp_sub_div` gives $h^{-k} |D^k b_0((t - a)/h)|$ for $h > 0$. -/
theorem abs_iteratedDeriv_comp_sub_div {k : ℕ} {b₀ : ℝ → ℝ} (hb₀ : ContDiff ℝ k b₀)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |iteratedDeriv k (fun s ↦ b₀ ((s - a) / h)) t| =
      h⁻¹ ^ k * |iteratedDeriv k b₀ ((t - a) / h)| := by
  rw [iteratedDeriv_comp_sub_div hb₀ a h t, _root_.zpow_neg, _root_.zpow_natCast, ← inv_pow,
    abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) k)]

/-! ### 2. Section 4.3: Regular Quadrature with a B-Spline Factor `\eqref{Q2}` -/

/-- Regular B-spline-weighted integral $I_B[g] := \int_{c_1}^{c_2} B(s) \, g(s) \, ds$
(`\eqref{intreg}`, `Quadrature.tex:10`). -/
noncomputable def regularBsplineIntegral (B g : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  ∫ s in c₁..c₂, B s * g s

theorem regularBsplineIntegral_def (B g : ℝ → ℝ) (c₁ c₂ : ℝ) :
    regularBsplineIntegral B g c₁ c₂ = ∫ s in c₁..c₂, B s * g s := by rfl

@[simp, grind =]
theorem regularBsplineIntegral_apply (B g : ℝ → ℝ) (c₁ c₂ : ℝ) :
    regularBsplineIntegral B g c₁ c₂ = ∫ s in c₁..c₂, B s * g s := by rfl

theorem uniformOpenKnotVector_numBasis_ge (n p : ℕ) (c₁ c₂ : ℝ) :
    n + p ≤ (Quadrature.uniformOpenKnotVector n p c₁ c₂).numBasis := by
  cases n with
  | zero =>
    rw [BSpline.KnotVector.numBasis_def, BSpline.KnotVector.totalKnots_def,
      Quadrature.uniformOpenKnotVector_degree]
    have hlast : (0 : Fin ((Quadrature.uniformOpenKnotVector 0 p c₁ c₂).numIntervals + 1)) ≠
        Fin.last _ := by
      rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last,
        Quadrature.uniformOpenKnotVector_numIntervals]
      norm_num
    have hpair : ∑ i ∈ ({0, Fin.last _} :
          Finset (Fin ((Quadrature.uniformOpenKnotVector 0 p c₁ c₂).numIntervals + 1))),
        (Quadrature.uniformOpenKnotVector 0 p c₁ c₂).mult i ≤
        ∑ i, (Quadrature.uniformOpenKnotVector 0 p c₁ c₂).mult i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hlast, Quadrature.uniformOpenKnotVector_mult,
      Quadrature.uniformOpenKnotVector_mult] at hpair
    simp only [Fin.val_zero, Fin.val_last, Quadrature.uniformOpenKnotVector_numIntervals,
      Nat.zero_max, true_or, or_true, ↓reduceIte] at hpair
    omega
  | succ k =>
    rw [Quadrature.numBasis_uniformOpenKnotVector (by omega) p c₁ c₂]

/-- Local product-space regular quadrature weight vector
$\mathbf{w}^{(i)} := \hat{C}^{(p)} G^{(p,d)} \mathbf{K}^{(d+p)}$ (`Quadrature.tex:165`), built from
`Quadrature.splineQuasiInterpMatrix n p`, `BSpline.productMatrixOn`, and
`BSpline.bsplineIntegralVector` on a product clamped knot vector `Ξ_prod`. -/
noncomputable def regularQuadWeights (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B : ℝ → ℝ) : Fin (n + 1) → ℝ :=
  let Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
  let C_hat := Quadrature.splineQuasiInterpMatrix n p
  let G : Matrix (Fin (n + p)) (Fin Ξ_prod.numBasis) ℝ :=
    Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁ Ξ_prod B
      ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r
  let K_prod : Fin Ξ_prod.numBasis → ℝ := fun r ↦ BSpline.bsplineIntegralVector Ξ_prod r.val
  C_hat *ᵥ (G *ᵥ K_prod)

theorem regularQuadWeights_def (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B : ℝ → ℝ) :
    regularQuadWeights n p c₁ c₂ Ξ_prod B =
      let Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
      let C_hat := Quadrature.splineQuasiInterpMatrix n p
      let G : Matrix (Fin (n + p)) (Fin Ξ_prod.numBasis) ℝ :=
        Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁ Ξ_prod B
          ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r
      let K_prod : Fin Ξ_prod.numBasis → ℝ := fun r ↦ BSpline.bsplineIntegralVector Ξ_prod r.val
      C_hat *ᵥ (G *ᵥ K_prod) := by rfl

@[simp, grind =]
theorem regularQuadWeights_apply (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B : ℝ → ℝ) (k : Fin (n + 1)) :
    regularQuadWeights n p c₁ c₂ Ξ_prod B k =
      ∑ m : Fin (n + p), Quadrature.splineQuasiInterpMatrix n p k m *
        ∑ r : Fin Ξ_prod.numBasis,
          BSpline.productMatrixOn (Quadrature.uniformOpenKnotVector n p c₁ c₂) Ξ_prod B
            ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r *
            BSpline.bsplineIntegralVector Ξ_prod r.val := by
  simp only [regularQuadWeights_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum]

/-- Regular B-spline-weighted quadrature rule `\eqref{Q2}` (`Quadrature.tex:161`):
$\mathcal{I}^Q_B[g] := (\mathbf{w}^{(i)})^\top \mathbf{g}^{(i)}$. -/
noncomputable def regularBsplineQuad (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) : ℝ :=
  dotProduct (regularQuadWeights n p c₁ c₂ Ξ_prod B)
    (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k))

theorem regularBsplineQuad_def (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) :
    regularBsplineQuad n p c₁ c₂ Ξ_prod B g =
      dotProduct (regularQuadWeights n p c₁ c₂ Ξ_prod B)
        (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k)) := by rfl

@[simp, grind =]
theorem regularBsplineQuad_apply (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) :
    regularBsplineQuad n p c₁ c₂ Ξ_prod B g =
      dotProduct (regularQuadWeights n p c₁ c₂ Ξ_prod B)
        (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k)) := by rfl

/-- Canonical product knot vector `BSpline.unionProductKnotVector` pairing the uniform QI grid
`uniformOpenKnotVector n p c₁ c₂` with a B-spline grid `Ξ_B`. -/
noncomputable def bsplineProductKnotVector (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_B : BSpline.KnotVector) :
    BSpline.KnotVector :=
  BSpline.unionProductKnotVector (Quadrature.uniformOpenKnotVector n p c₁ c₂) Ξ_B

theorem bsplineProductKnotVector_def (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_B : BSpline.KnotVector) :
    bsplineProductKnotVector n p c₁ c₂ Ξ_B =
      BSpline.unionProductKnotVector (Quadrature.uniformOpenKnotVector n p c₁ c₂) Ξ_B := by rfl

/-- **Fundamental representation of `\eqref{Q2}`** (`Quadrature.tex:156–166`):
when `B` lies in `BSpline.splineSpace Ξ_B` on `[c₁, c₂]` (`Ξ_B.IsClampedGrid`, `Ξ_B.firstKnot = c₁`,
`Ξ_B.lastKnot = c₂`), the quadrature rule `regularBsplineQuad` equals the exact integral of
`B * σ_g` over `[c₁, c₂]`. -/
theorem regularBsplineQuad_eq_integral_mul_quasiInterp {n p : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B) (g : ℝ → ℝ) :
    regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g =
      regularBsplineIntegral B (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g) c₁ c₂ := by
  rw [bsplineProductKnotVector_def]
  set Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
  set Ξ_prod := BSpline.unionProductKnotVector Ξ₁ Ξ_B
  have hΞ₁ : Ξ₁.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector hc
  have hfirst : Ξ₁.firstKnot = Ξ_B.firstKnot :=
    (Quadrature.firstKnot_uniformOpenKnotVector n p c₁ c₂).trans hf.symm
  have hlast : Ξ₁.lastKnot = Ξ_B.lastKnot :=
    (Quadrature.lastKnot_uniformOpenKnotVector n p c₁ c₂).trans hl.symm
  have hnum : Ξ₁.numBasis = n + p := Quadrature.numBasis_uniformOpenKnotVector hn p c₁ c₂
  let lam : Fin Ξ₁.numBasis → ℝ := fun j ↦
    Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g (j.cast hnum)
  have hqi_eq : ∀ s : ℝ, Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g s =
      ∑ j : Fin Ξ₁.numBasis, lam j * BSpline.clampedBasisFun Ξ₁ j.val s := fun s ↦ by
    rw [Quadrature.nodalSplineQuasiInterp_apply, ← Equiv.sum_comp (finCongr hnum).symm]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  have hprod_id := BSpline.integral_sum_mul_unionProductMatrix_eq_dotProduct
    hΞ₁ hΞ_B hfirst hlast hB lam
  rw [Quadrature.firstKnot_uniformOpenKnotVector, Quadrature.lastKnot_uniformOpenKnotVector]
    at hprod_id
  have hint_lhs :
      regularBsplineIntegral B (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g) c₁ c₂ =
        (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) ⬝ᵥ
          (fun r : Fin Ξ_prod.numBasis ↦ BSpline.bsplineIntegralVector Ξ_prod r.val) := by
    rw [regularBsplineIntegral_apply]
    have hfun : (fun s ↦ B s * Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g s) =
        fun s ↦ (∑ j : Fin Ξ₁.numBasis, lam j * BSpline.clampedBasisFun Ξ₁ j.val s) * B s := by
      ext s; rw [hqi_eq s, mul_comm]
    rw [hfun]
    exact hprod_id
  rw [hint_lhs, regularBsplineQuad_apply]
  symm
  change ∑ r : Fin Ξ_prod.numBasis,
      (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
        BSpline.bsplineIntegralVector Ξ_prod r.val =
    ∑ k : Fin (n + 1), regularQuadWeights n p c₁ c₂ Ξ_prod B k *
      g (Quadrature.uniformBreakpoint n c₁ c₂ k)
  have hmat : ∀ r : Fin Ξ_prod.numBasis,
      (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r =
        ∑ k : Fin (n + 1), g (Quadrature.uniformBreakpoint n c₁ c₂ k) *
          ∑ m : Fin (n + p), Quadrature.splineQuasiInterpMatrix n p k m *
            BSpline.productMatrixOn Ξ₁ Ξ_prod B
              ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r := by
    intro r
    rw [Matrix.vecMul_apply]
    change ∑ j : Fin Ξ₁.numBasis, lam j * BSpline.unionProductMatrix Ξ₁ Ξ_B B j r = _
    rw [← Equiv.sum_comp (finCongr hnum).symm]
    have hcast : ∀ m : Fin (n + p),
        lam ((finCongr hnum).symm m) *
          BSpline.unionProductMatrix Ξ₁ Ξ_B B ((finCongr hnum).symm m) r =
        (∑ k : Fin (n + 1), g (Quadrature.uniformBreakpoint n c₁ c₂ k) *
          Quadrature.splineQuasiInterpMatrix n p k m) *
          BSpline.productMatrixOn Ξ₁ Ξ_prod B
            ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r :=
      fun m ↦ by
        dsimp only [lam]
        rw [Quadrature.nodalSplineQuasiInterpCoeff_apply]
        exact congrArg₂ (· * ·) rfl
          (BSpline.unionProductMatrix_apply Ξ₁ Ξ_B B ((finCongr hnum).symm m) r)
    rw [Finset.sum_congr rfl fun m _ ↦ hcast m]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [regularQuadWeights_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Degree-`p` polynomial exactness of `\eqref{Q2}`**: when `1 ≤ n`, `p ≤ n`, `c₁ < c₂`, and
`B ∈ BSpline.splineSpace Ξ_B` on `[c₁, c₂]`, `regularBsplineQuad` integrates `B * P.eval`
exactly for every polynomial `P` of degree `≤ p`. -/
theorem regularBsplineQuad_eval_poly {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B) {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ P.eval t) =
      regularBsplineIntegral B (fun t ↦ P.eval t) c₁ c₂ := by
  rw [regularBsplineQuad_eq_integral_mul_quasiInterp hn hc hΞ_B hf hl hB]
  rw [regularBsplineIntegral_apply, regularBsplineIntegral_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hc.le] at hs
  rw [Quadrature.nodalSplineQuasiInterp_eval_poly hn hpn hc hP hs]

/-- Tensor-product regular double quadrature `\eqref{eqn:IK1}` (`Quadrature.tex:179–186`) for
computing $I_{K_1}^{(i,j)}$ using weights $\mathbf{w}^{(i)}, \mathbf{w}^{(j)}$, Jacobian speed $J$,
and regular kernel $K_1$. -/
noncomputable def doubleRegularQuad (n p : ℕ) (c₁ d₁ c₂ d₂ : ℝ)
    (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi Bj : ℝ → ℝ)
    (J : ℝ → ℝ) (K₁ : ℝ → ℝ → ℝ) : ℝ :=
  let wi := regularQuadWeights n p c₁ d₁ Ξ_prod₁ Bi
  let wj := regularQuadWeights n p c₂ d₂ Ξ_prod₂ Bj
  let Ji : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun k ↦ J (Quadrature.uniformBreakpoint n c₁ d₁ k))
  let Jj : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun l ↦ J (Quadrature.uniformBreakpoint n c₂ d₂ l))
  let Kmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k l ↦
      K₁ (Quadrature.uniformBreakpoint n c₁ d₁ k) (Quadrature.uniformBreakpoint n c₂ d₂ l)
  dotProduct wi ((Ji * Kmat * Jj) *ᵥ wj)

theorem doubleRegularQuad_def (n p : ℕ) (c₁ d₁ c₂ d₂ : ℝ)
    (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi Bj : ℝ → ℝ) (J : ℝ → ℝ) (K₁ : ℝ → ℝ → ℝ) :
    doubleRegularQuad n p c₁ d₁ c₂ d₂ Ξ_prod₁ Ξ_prod₂ Bi Bj J K₁ =
      let wi := regularQuadWeights n p c₁ d₁ Ξ_prod₁ Bi
      let wj := regularQuadWeights n p c₂ d₂ Ξ_prod₂ Bj
      let Ji := Matrix.diagonal (fun k ↦ J (Quadrature.uniformBreakpoint n c₁ d₁ k))
      let Jj := Matrix.diagonal (fun l ↦ J (Quadrature.uniformBreakpoint n c₂ d₂ l))
      let Kmat := Matrix.of fun k l ↦
        K₁ (Quadrature.uniformBreakpoint n c₁ d₁ k) (Quadrature.uniformBreakpoint n c₂ d₂ l)
      dotProduct wi ((Ji * Kmat * Jj) *ᵥ wj) := by rfl

/-- Quadrature approximation `\eqref{Q2}` to the indirect right-hand side entry
$\beta_1^{(i)} = \int_{c_1}^{c_2} B_i(s) \, J(s) \, u_D(s) \, ds$ (`Quadrature.tex:189`). -/
noncomputable def rhsIndirectQuad (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B J uD : ℝ → ℝ) : ℝ :=
  regularBsplineQuad n p c₁ c₂ Ξ_prod B (fun s ↦ J s * uD s)

theorem rhsIndirectQuad_def (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B J uD : ℝ → ℝ) :
    rhsIndirectQuad n p c₁ c₂ Ξ_prod B J uD =
      regularBsplineQuad n p c₁ c₂ Ξ_prod B (fun s ↦ J s * uD s) := by rfl

/-- Tensor-product quadrature approximation to the direct double-layer right-hand side entry
$\beta_2^{(i)}$ (`Quadrature.tex:189–194`) via `doubleRegularQuad` with $B_j \equiv 1$. -/
noncomputable def rhsDoubleLayerQuad (n p : ℕ) (c₁ d₁ a b : ℝ)
    (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi : ℝ → ℝ)
    (J uD : ℝ → ℝ) (WKernel : ℝ → ℝ → ℝ) : ℝ :=
  doubleRegularQuad n p c₁ d₁ a b Ξ_prod₁ Ξ_prod₂ Bi (fun _ ↦ 1) J
    (fun s t ↦ WKernel s t * uD t)

theorem rhsDoubleLayerQuad_def (n p : ℕ) (c₁ d₁ a b : ℝ)
    (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi : ℝ → ℝ)
    (J uD : ℝ → ℝ) (WKernel : ℝ → ℝ → ℝ) :
    rhsDoubleLayerQuad n p c₁ d₁ a b Ξ_prod₁ Ξ_prod₂ Bi J uD WKernel =
      doubleRegularQuad n p c₁ d₁ a b Ξ_prod₁ Ξ_prod₂ Bi (fun _ ↦ 1) J
        (fun s t ↦ WKernel s t * uD t) := by rfl

/-! ### 3. Section 4.4: Singular Quadrature with a B-Spline Factor `\eqref{Q3}` -/

/-- Singular B-spline-weighted integral
$I_{w^s}[g] := \int_{c_1}^{c_2} K_2(s, t) \, B(t) \, g(t) \, dt$ (`\eqref{singint}`,
`Quadrature.tex:14, 197–205`). -/
noncomputable def singularBsplineIntegral (isClosed : Bool) (a b : ℝ)
    (B g : ℝ → ℝ) (c₁ c₂ s : ℝ) : ℝ :=
  ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * B t * g t

theorem singularBsplineIntegral_def (isClosed : Bool) (a b : ℝ)
    (B g : ℝ → ℝ) (c₁ c₂ s : ℝ) :
    singularBsplineIntegral isClosed a b B g c₁ c₂ s =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * B t * g t := by rfl

@[simp, grind =]
theorem singularBsplineIntegral_apply (isClosed : Bool) (a b : ℝ)
    (B g : ℝ → ℝ) (c₁ c₂ s : ℝ) :
    singularBsplineIntegral isClosed a b B g c₁ c₂ s =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * B t * g t := by rfl

/-- Singular quadrature weight vector
$\boldsymbol{\eta}^{(i)}(s) := \hat{C}^{(p)} G^{(p,d)} \boldsymbol{\mu}^{(i)}(s)$
(`Quadrature.tex:239`), pairing `Quadrature.splineQuasiInterpMatrix n p`,
`BSpline.productMatrixOn`, and `modifiedMoment`. -/
noncomputable def singularQuadWeights (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B : ℝ → ℝ) (s : ℝ) : Fin (n + 1) → ℝ :=
  let Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
  let C_hat := Quadrature.splineQuasiInterpMatrix n p
  let G : Matrix (Fin (n + p)) (Fin Ξ_prod.numBasis) ℝ :=
    Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁ Ξ_prod B
      ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r
  let mu : Fin Ξ_prod.numBasis → ℝ := fun r ↦
    modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val s
  C_hat *ᵥ (G *ᵥ mu)

theorem singularQuadWeights_def (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B : ℝ → ℝ) (s : ℝ) :
    singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s =
      let Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
      let C_hat := Quadrature.splineQuasiInterpMatrix n p
      let G : Matrix (Fin (n + p)) (Fin Ξ_prod.numBasis) ℝ :=
        Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁ Ξ_prod B
          ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r
      let mu : Fin Ξ_prod.numBasis → ℝ := fun r ↦
        modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val s
      C_hat *ᵥ (G *ᵥ mu) := by rfl

@[simp, grind =]
theorem singularQuadWeights_apply (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B : ℝ → ℝ) (s : ℝ) (k : Fin (n + 1)) :
    singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s k =
      ∑ m : Fin (n + p), Quadrature.splineQuasiInterpMatrix n p k m *
        ∑ r : Fin Ξ_prod.numBasis,
          BSpline.productMatrixOn (Quadrature.uniformOpenKnotVector n p c₁ c₂) Ξ_prod B
            ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r *
            modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val s := by
  simp only [singularQuadWeights_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum]

/-- Singular B-spline-weighted quadrature rule `\eqref{Q3}` (`Quadrature.tex:235`):
$\mathcal{I}^Q_{w^s}[g] := \boldsymbol{\eta}^{(i)}(s)^\top \mathbf{g}^{(i)}$. -/
noncomputable def singularBsplineQuad (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) : ℝ :=
  dotProduct (singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s)
    (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k))

theorem singularBsplineQuad_def (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) :
    singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s =
      dotProduct (singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s)
        (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k)) := by rfl

@[simp, grind =]
theorem singularBsplineQuad_apply (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) :
    singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s =
      dotProduct (singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s)
        (fun k : Fin (n + 1) ↦ g (Quadrature.uniformBreakpoint n c₁ c₂ k)) := by rfl

private lemma intervalIntegrable_singularSplitKernel_mul_clampedBasisFun
    (isClosed : Bool) {a b : ℝ} (hab : isClosed = true → a < b)
    (Ξ : BSpline.KnotVector) (hΞ : Ξ.IsClampedGrid) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) :
    IntervalIntegrable
      (fun t ↦ singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ r t)
      volume c₁ c₂ := by
  have hk := intervalIntegrable_singularSplitKernel_mul_pow_mul_basis isClosed hab
    (Ξ.expandedKnot_monotone hΞ.isAdmissible) c₁ c₂ Ξ.degree r 0 s
  set x_end := Ξ.expandedKnot (Ξ.numBasis - 1 + 1)
  have hnull : volume ({x_end} : Set ℝ) = 0 := (Set.finite_singleton x_end).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ≠ x_end := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    exact fun heq ↦ ht (Set.mem_singleton_iff.mpr heq)
  refine hk.congr_ae ?_
  filter_upwards [hae.filter_mono ae_restrict_le] with t ht
  rw [pow_zero, mul_one, BSpline.clampedBasisFun_apply,
    BSpline.clampedBasis_eq_basis_of_ne _ _ _ _ ht]

/-- **Fundamental representation of `\eqref{Q3}`** (`Quadrature.tex:202–241`):
when `B ∈ BSpline.splineSpace Ξ_B` on `[c₁, c₂]`, `singularBsplineQuad` equals the exact singular
integral of $K_2(s, \cdot) \, B(\cdot) \, \sigma_g(\cdot)$ over $[c_1, c_2]$. -/
theorem singularBsplineQuad_eq_integral_mul_quasiInterp (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {n p : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B) (g : ℝ → ℝ) (s : ℝ) :
    singularBsplineQuad isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g s =
      singularBsplineIntegral isClosed a b B (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g)
        c₁ c₂ s := by
  rw [bsplineProductKnotVector_def]
  set Ξ₁ := Quadrature.uniformOpenKnotVector n p c₁ c₂
  set Ξ_prod := BSpline.unionProductKnotVector Ξ₁ Ξ_B
  have hΞ₁ : Ξ₁.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector hc
  have hfirst : Ξ₁.firstKnot = Ξ_B.firstKnot :=
    (Quadrature.firstKnot_uniformOpenKnotVector n p c₁ c₂).trans hf.symm
  have hlast : Ξ₁.lastKnot = Ξ_B.lastKnot :=
    (Quadrature.lastKnot_uniformOpenKnotVector n p c₁ c₂).trans hl.symm
  have hprod : Ξ_prod.IsClampedGrid :=
    BSpline.isClampedGrid_unionProductKnotVector hΞ₁ hΞ_B hfirst hlast
  have hnum : Ξ₁.numBasis = n + p := Quadrature.numBasis_uniformOpenKnotVector hn p c₁ c₂
  let lam : Fin Ξ₁.numBasis → ℝ := fun j ↦
    Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g (j.cast hnum)
  have hmem_prod : ∀ j : Fin Ξ₁.numBasis,
      (fun t ↦ BSpline.clampedBasisFun Ξ₁ j.val t * B t) ∈ BSpline.splineSpace Ξ_prod := fun j ↦
    BSpline.mul_mem_unionProductSplineSpace hΞ₁ hΞ_B hfirst hlast
      (BSpline.clampedBasisFun_mem_splineSpace Ξ₁ j) hB
  have hqi_eq : ∀ t : ℝ, Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t =
      ∑ j : Fin Ξ₁.numBasis, lam j * BSpline.clampedBasisFun Ξ₁ j.val t := fun t ↦ by
    rw [Quadrature.nodalSplineQuasiInterp_apply, ← Equiv.sum_comp (finCongr hnum).symm]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  have hexp : ∀ t : ℝ, B t * Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t =
      ∑ r : Fin Ξ_prod.numBasis,
        (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
          BSpline.clampedBasisFun Ξ_prod r.val t := fun t ↦ by
    rw [mul_comm, hqi_eq t]
    have hsum := BSpline.sum_mul_clampedBasisFun_mul_eq_vecMul_productMatrixOn hprod hmem_prod lam t
    rw [Finset.sum_mul, hsum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.vecMul_apply]
    rfl
  have hint : ∀ r : Fin Ξ_prod.numBasis,
      IntervalIntegrable
        (fun t ↦ (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
          (singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ_prod r.val t))
        volume c₁ c₂ := fun r ↦
    (intervalIntegrable_singularSplitKernel_mul_clampedBasisFun isClosed hab Ξ_prod hprod c₁ c₂
      r.val s).const_mul _
  have hint_lhs :
      singularBsplineIntegral isClosed a b B (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g)
        c₁ c₂ s =
        ∑ r : Fin Ξ_prod.numBasis,
          (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
            modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val s := by
    rw [singularBsplineIntegral_apply]
    have hfun : (fun t ↦ singularSplitKernel isClosed a b s t * B t *
          Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t) =
        fun t ↦ ∑ r : Fin Ξ_prod.numBasis,
          (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
            (singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ_prod r.val t) := by
      ext t
      rw [mul_assoc, hexp t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun r _ ↦ hint r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, modifiedMoment_def]
  rw [hint_lhs, singularBsplineQuad_apply]
  symm
  change ∑ r : Fin Ξ_prod.numBasis,
      (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r *
        modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val s =
    ∑ k : Fin (n + 1), singularQuadWeights isClosed a b n p c₁ c₂ Ξ_prod B s k *
      g (Quadrature.uniformBreakpoint n c₁ c₂ k)
  have hmat : ∀ r : Fin Ξ_prod.numBasis,
      (lam ᵥ* BSpline.unionProductMatrix Ξ₁ Ξ_B B) r =
        ∑ k : Fin (n + 1), g (Quadrature.uniformBreakpoint n c₁ c₂ k) *
          ∑ m : Fin (n + p), Quadrature.splineQuasiInterpMatrix n p k m *
            BSpline.productMatrixOn Ξ₁ Ξ_prod B
              ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r := by
    intro r
    rw [Matrix.vecMul_apply]
    change ∑ j : Fin Ξ₁.numBasis, lam j * BSpline.unionProductMatrix Ξ₁ Ξ_B B j r = _
    rw [← Equiv.sum_comp (finCongr hnum).symm]
    have hcast : ∀ m : Fin (n + p),
        lam ((finCongr hnum).symm m) *
          BSpline.unionProductMatrix Ξ₁ Ξ_B B ((finCongr hnum).symm m) r =
        (∑ k : Fin (n + 1), g (Quadrature.uniformBreakpoint n c₁ c₂ k) *
          Quadrature.splineQuasiInterpMatrix n p k m) *
          BSpline.productMatrixOn Ξ₁ Ξ_prod B
            ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₁ c₂)⟩ r :=
      fun m ↦ by
        dsimp only [lam]
        rw [Quadrature.nodalSplineQuasiInterpCoeff_apply]
        exact congrArg₂ (· * ·) rfl
          (BSpline.unionProductMatrix_apply Ξ₁ Ξ_B B ((finCongr hnum).symm m) r)
    rw [Finset.sum_congr rfl fun m _ ↦ hcast m]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [singularQuadWeights_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Degree-`p` polynomial exactness of `\eqref{Q3}`**: when `1 ≤ n`, `p ≤ n`, `c₁ < c₂`, and
`B ∈ BSpline.splineSpace Ξ_B` on `[c₁, c₂]`, `singularBsplineQuad` integrates
$K_2(s, \cdot) \, B(\cdot) \, P(\cdot)$ exactly for every polynomial `P` of degree `≤ p`. -/
theorem singularBsplineQuad_eval_poly (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B) {P : ℝ[X]} (hP : P.natDegree ≤ p)
    (s : ℝ) :
    singularBsplineQuad isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B)
        B (fun t ↦ P.eval t) s =
      singularBsplineIntegral isClosed a b B (fun t ↦ P.eval t) c₁ c₂ s := by
  rw [singularBsplineQuad_eq_integral_mul_quasiInterp isClosed hab hn hc hΞ_B hf hl hB]
  rw [singularBsplineIntegral_apply, singularBsplineIntegral_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hc.le] at ht
  rw [Quadrature.nodalSplineQuasiInterp_eval_poly hn hpn hc hP ht]

/-- Compact algebraic double quadrature for $I_{K_2}^{(i,j)}$ (`Quadrature.tex:247–253`):
$\mathbf{w}^{(i)\top} J^{(i)} M^{(i,j)} (G^{(p,d)})^\top (\hat{C}^{(p)})^\top J^{(j)} \mathbf{e}$.
-/
noncomputable def doubleSingularQuad (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ d₁ c₂ d₂ : ℝ) (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi Bj : ℝ → ℝ)
    (J : ℝ → ℝ) : ℝ :=
  let wi := regularQuadWeights n p c₁ d₁ Ξ_prod₁ Bi
  let τi : Fin (n + 1) → ℝ := fun k ↦ Quadrature.uniformBreakpoint n c₁ d₁ k
  let Ji : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal (fun k ↦ J (τi k))
  let Mij := modifiedMomentMatrix isClosed a b Ξ_prod₂ c₂ d₂ τi
  let Ξ₁j := Quadrature.uniformOpenKnotVector n p c₂ d₂
  let C_hat := Quadrature.splineQuasiInterpMatrix n p
  let G : Matrix (Fin (n + p)) (Fin Ξ_prod₂.numBasis) ℝ :=
    Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁j Ξ_prod₂ Bj
      ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₂ d₂)⟩ r
  let Jj : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun l ↦ J (Quadrature.uniformBreakpoint n c₂ d₂ l))
  let e : Fin (n + 1) → ℝ := Function.const _ 1
  dotProduct wi (Ji *ᵥ (Mij *ᵥ (Gᵀ *ᵥ (C_hatᵀ *ᵥ (Jj *ᵥ e)))))

theorem doubleSingularQuad_def (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ d₁ c₂ d₂ : ℝ) (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi Bj : ℝ → ℝ) (J : ℝ → ℝ) :
    doubleSingularQuad isClosed a b n p c₁ d₁ c₂ d₂ Ξ_prod₁ Ξ_prod₂ Bi Bj J =
      let wi := regularQuadWeights n p c₁ d₁ Ξ_prod₁ Bi
      let τi : Fin (n + 1) → ℝ := fun k ↦ Quadrature.uniformBreakpoint n c₁ d₁ k
      let Ji := Matrix.diagonal (fun k ↦ J (τi k))
      let Mij := modifiedMomentMatrix isClosed a b Ξ_prod₂ c₂ d₂ τi
      let Ξ₁j := Quadrature.uniformOpenKnotVector n p c₂ d₂
      let C_hat := Quadrature.splineQuasiInterpMatrix n p
      let G : Matrix (Fin (n + p)) (Fin Ξ_prod₂.numBasis) ℝ :=
        Matrix.of fun m r ↦ BSpline.productMatrixOn Ξ₁j Ξ_prod₂ Bj
          ⟨m.val, lt_of_lt_of_le m.isLt (uniformOpenKnotVector_numBasis_ge n p c₂ d₂)⟩ r
      let Jj := Matrix.diagonal (fun l ↦ J (Quadrature.uniformBreakpoint n c₂ d₂ l))
      let e : Fin (n + 1) → ℝ := Function.const _ 1
      dotProduct wi (Ji *ᵥ (Mij *ᵥ (Gᵀ *ᵥ (C_hatᵀ *ᵥ (Jj *ᵥ e))))) := by rfl

/-- **Outer–inner quadrature equivalence for $I_{K_2}^{(i,j)}$** (`Quadrature.tex:247–253`):
applying outer regular quadrature `\eqref{Q2}` to
$s \mapsto J(s) \, \mathcal{I}^Q_{w_j^s}[J]$ equals the compact algebraic matrix-vector form
`doubleSingularQuad`. -/
theorem doubleSingularQuad_eq_matrix_form (isClosed : Bool) (a b : ℝ) (n p : ℕ)
    (c₁ d₁ c₂ d₂ : ℝ) (Ξ_prod₁ Ξ_prod₂ : BSpline.KnotVector) (Bi Bj : ℝ → ℝ)
    (J : ℝ → ℝ) :
    regularBsplineQuad n p c₁ d₁ Ξ_prod₁ Bi
        (fun s ↦ J s * singularBsplineQuad isClosed a b n p c₂ d₂ Ξ_prod₂ Bj J s) =
      doubleSingularQuad isClosed a b n p c₁ d₁ c₂ d₂ Ξ_prod₁ Ξ_prod₂ Bi Bj J := by
  rw [regularBsplineQuad_apply, doubleSingularQuad_def]
  refine congrArg (dotProduct _) ?_
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, singularBsplineQuad_apply,
    singularQuadWeights_apply, Matrix.transpose_apply, Matrix.of_apply,
    modifiedMomentMatrix_apply, Function.const_apply, mul_one]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end Papers.arxiv_1807_03563
