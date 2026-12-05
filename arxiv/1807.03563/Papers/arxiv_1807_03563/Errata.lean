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

public import Papers.arxiv_1807_03563.Discretization
public import Papers.arxiv_1807_03563.Examples
public import Papers.arxiv_1807_03563.ModifiedMoments
public import Papers.arxiv_1807_03563.QuadratureSuperconvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

/-!
# Formal Errata and Sharp Repairs for `arXiv:1807.03563v1`

Genuine-carrier counterexamples and sharp repaired theorems for the seven compiled mathematical
discrepancies in Falini, Giannelli, Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with
hierarchical B-splines based on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`):

1. **Erratum 1 (`BIE.tex:72`, `ErrorEstimator.tex:7`) — Logarithmic capacity condition for $V$**:
   * The compiled text states without geometric qualification on $\Gamma$ that
     $V : H^{-1/2}(\Gamma) \to H^{1/2}(\Gamma)$ is an elliptic isomorphism on smooth bounded
     curves.
   * On the unit circle $\Gamma = S^1$ ($\mathrm{cap}(S^1) = 1$), the constant density
     $\phi \equiv 1$ has $\|\phi\|_{L^2(S^1)}^2 = 2\pi > 0$ yet $V 1 \equiv 0$ on
     $\overline{B_1(0)}$ and $\mathcal{A}(1, 1) = 0$
     (`symmBilinearForm_unitCircle_const_one_eq_zero`, `unitCircle_const_one_not_coercive`).
   * On the circle of radius $R = 2$ ($\mathrm{cap}(\Gamma) = 2 > 1$),
     $\mathcal{A}(1, 1) = -8\pi \log 2 < 0$ (`symmBilinearForm_circle_two_const_one_neg`).
   * Sharp repair (`symmBilinearForm_pos_of_diam_lt_one`): $\mathrm{diam}(\Gamma) < 1$ ensures
     $\mathcal{A}(\phi, \phi) > 0$ for every nonzero continuous density $\phi \ge 0$.

2. **Erratum 2 (`Igabem.tex:49–54`, `\eqref{sistlin}` vs `\eqref{Gmatrix}`) — Sign of $A$**:
   * Compiled prose (`Igabem.tex:49`) refers to $A$ (`\eqref{Gmatrix}`, using
     $U(x,y) = \log\|x-y\|$) rather than $-\frac{1}{2\pi} A$ (`\eqref{sistlin}`) as positive
     definite.
   * On $[0, 1/2] \times \{0\}$ ($\mathrm{diam} = 1/2 < 1$), both the two-panel piecewise-constant
     BEM matrix `BoundaryElement.twoPanelLogMatrix` and the hierarchical IgA-BEM matrix
     `igaLogMatrix` (quadratic B-splines on `halfUnitKnot`) satisfy
     $\mathbf{e}^\top A \mathbf{e} < 0$ for the all-ones vector $\mathbf{e} \ne 0$, so neither $A$
     is positive semidefinite or positive definite
     (`twoPanelLogMatrix_not_posSemidef_and_galerkin_posDef`,
     `igaLogMatrix_halfUnit_not_posSemidef`), whereas `igaGalerkinMatrix = -(1/(2π)) • igaLogMatrix`
     is positive definite under coercivity (`Discretization.igaGalerkinMatrix_posDef`).

3. **Erratum 3 (`Quadrature.tex:217`, `\eqref{eqn:momentsValues}`) — Summation exponent $k+1$**:
   * The printed right-hand side of `\eqref{eqn:momentsValues}` writes outer exponent $k + 1$
     inside the inner $j$-summation (`printedMomentsValuesFormula`) instead of $j + 1$.
   * At $k = 1$, $[c_1, c_2] = [0, 1]$, and $s = 1/2 \in [0, 1]$, the printed formula evaluates to
     `0`, whereas `monomialLogIntegral false 0 1 0 1 1 (1 / 2) = -(Real.log 2 + 1) / 2 < 0`
     (`printedMomentsValuesFormula_ne_monomialLogIntegral`), repaired by
     `ModifiedMoments.monomialLogIntegral_open_eq_sum`.

4. **Erratum 4 (`Examples.tex:252` & `Examples.tex:368, 384`) — L-shaped domain parametrization
   and singularity sign**:
   * (a) `Examples.tex:252` prints a 14-knot truncated vector `lshapeTruncKnotVec` ending at `0`
     instead of the 27-knot extended vector `lshapeKnot` required for 23 cubic control points on
     $[-1, 1]$ (`bsplineCurve_lshapeTruncKnot_eq_zero_of_pos`, `bsplineCurve_lshapeKnot_closed`).
   * (b) `Examples.tex:368, 384` places the pole of $u(\mathbf{x}) = \frac{1}{2}\log\|\mathbf{x} +
     \boldsymbol{\delta}\|_2^2$ at $\mathbf{x} = \boldsymbol{\delta} = -\frac{1}{250}(1, 1)^\top$
     (which lies in the third-quadrant interior $(-1, 0)^2$, where $u$ is harmonic and smooth),
     whereas the true pole is at $\mathbf{x} = -\boldsymbol{\delta} = \frac{1}{250}(1, 1)^\top$
     (`lshapeExactSol_smooth_at_lshapeShift`, `not_continuousAt_lshapeExactSol_neg_lshapeShift`,
     `harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift`).

5. **Erratum 5 (`Quadrature.tex:106`) — Quadratic ($p = 2$) Hermite QI step-size factor**:
   * `Quadrature.tex:106` prints $(\tau_{j+1} - \tau_j) / 4$ for $j = -1, \dots, n - 2$, which
     vanishes at $j = -1$ because $\tau_{-1} = \tau_0 = a$, breaking quadratic polynomial
     reproduction (`printedHermiteQuadraticQICoeff_neg_one_ne`,
     `printedHermiteQuadraticQI_two_sq_ne`).
   * Sharp repair (`QuasiInterpQuadrature.hermiteQuadraticQI_eval_poly`): using
     $(\tau_{j+2} - \tau_{j+1}) / 4$ recovers exactness for all polynomials of degree $\le 2$.

6. **Erratum 6 (`Quadrature.tex:123, 137, 168, 189`) — Spline dimension $n + p$ and RHS
   pullback $u_D \circ \mathbf{F}$**:
   * (a) On `n + 2 * p + 1` knots (`Quadrature.tex:92`), $S_{\boldsymbol{\tau}}$ has dimension
     `n + p` rather than `n + p + 1` (`uniformOpenKnotVector_numBasis_eq_and_ne_succ`).
   * (b) `Quadrature.tex:189` writes $g = J \cdot (u_D \circ \mathbf{F}^{-1})$ instead of the
     parameter pullback $g = J \cdot (u_D \circ \mathbf{F})$ matching `\eqref{Kt}` (`Igabem.tex:58`)
     (`igaRhsIndirectVec_pullback_eq`, `slit_pullback_vs_inverse_ne`).

7. **Erratum 7 (`Quadrature.tex:350–352`) — Even-$p$ order-upgrade remark**:
   * `Quadrature.tex:350–352` states unconditionally that for even $p$ with uniform nodes, both
     `\eqref{Q2}` and `\eqref{Q3}` gain one convergence order. The gain fails for nonsymmetric
     boundary B-splines (`quadrature_even_superconv_q2_counterexample`) and for nonsymmetric
     singularity locations $s \ne (c_1 + c_2)/2$
     (`quadrature_even_superconv_q3_endpoint_counterexample`, exhibiting exact $O(h^{p+2})$ scaling
     without order upgrade at $s = 0$), and holds under reflection symmetry
     (`regularQuadError_even_of_symm_repaired`,
     `singularQuadError_even_midpoint_of_symm_repaired`).

## Main declarations

* `Papers.«arxiv-1807.03563».symmBilinearForm_unitCircle_const_one_eq_zero`,
  `Papers.«arxiv-1807.03563».unitCircle_const_one_not_coercive`,
  `Papers.«arxiv-1807.03563».symmBilinearForm_circle_two_const_one_neg`,
  `Papers.«arxiv-1807.03563».symmBilinearForm_pos_of_diam_lt_one`
* `Papers.«arxiv-1807.03563».halfUnitKnot`, `Papers.«arxiv-1807.03563».halfUnitSubdomain`,
  `Papers.«arxiv-1807.03563».twoPanelLogMatrix_not_posSemidef_and_galerkin_posDef`,
  `Papers.«arxiv-1807.03563».dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_neg`,
  `Papers.«arxiv-1807.03563».igaLogMatrix_halfUnit_not_posSemidef`,
  `Papers.«arxiv-1807.03563».dotProduct_igaGalerkinMatrix_mulVec_halfUnit_allOnes_pos`
* `Papers.«arxiv-1807.03563».printedMomentsValuesFormula`,
  `Papers.«arxiv-1807.03563».printedMomentsValuesFormula_ne_monomialLogIntegral`,
  `Papers.«arxiv-1807.03563».monomialLogIntegral_open_repaired`
* `Papers.«arxiv-1807.03563».lshapeTruncKnotVec`,
  `Papers.«arxiv-1807.03563».lshapeTruncKnot`,
  `Papers.«arxiv-1807.03563».bsplineCurve_lshapeTruncKnot_eq_zero_of_pos`,
  `Papers.«arxiv-1807.03563».bsplineCurve_lshapeKnot_closed`,
  `Papers.«arxiv-1807.03563».lshapeExactSol_smooth_at_lshapeShift`,
  `Papers.«arxiv-1807.03563».not_continuousAt_lshapeExactSol_neg_lshapeShift`,
  `Papers.«arxiv-1807.03563».harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift`
* `Papers.«arxiv-1807.03563».printedHermiteQuadraticQICoeff`,
  `Papers.«arxiv-1807.03563».printedHermiteQuadraticQI`,
  `Papers.«arxiv-1807.03563».printedHermiteQuadraticQICoeff_neg_one_ne`,
  `Papers.«arxiv-1807.03563».printedHermiteQuadraticQI_two_sq_ne`
* `Papers.«arxiv-1807.03563».uniformOpenKnotVector_numBasis_eq_and_ne_succ`,
  `Papers.«arxiv-1807.03563».igaRhsIndirectVec_pullback_eq`,
  `Papers.«arxiv-1807.03563».slit_pullback_vs_inverse_ne`
* `Papers.«arxiv-1807.03563».quadrature_even_superconv_q2_counterexample`,
  `Papers.«arxiv-1807.03563».quadrature_even_superconv_q3_endpoint_counterexample`,
  `Papers.«arxiv-1807.03563».regularQuadError_even_of_symm_repaired`,
  `Papers.«arxiv-1807.03563».singularQuadError_even_midpoint_of_symm_repaired`
-/

public section

open Filter Finset MeasureTheory Topology
open scoped BigOperators Interval Real Matrix

namespace Papers.arxiv_1807_03563

/-! ### 1. Erratum 1: Logarithmic Capacity Condition for Ellipticity of $V$ (`BIE.tex:72`) -/

/-- Counterexample on the unit circle $S^1$ ($\mathrm{cap}(S^1) = 1$, `BIE.tex:72`,
`ErrorEstimator.tex:7`): `circleCurve 0 1` is a smooth closed curve on $[0, 2\pi]$, yet the nonzero
constant density $\phi \equiv 1$ ($\|\phi\|_{L^2(S^1)}^2 = 2\pi > 0$) produces vanishing
single-layer potential on $\overline{B_1(0)}$ and zero bilinear energy $\mathcal{A}(1, 1) = 0$. -/
theorem symmBilinearForm_unitCircle_const_one_eq_zero :
    BoundaryElement.IsClosedCurve (BoundaryElement.circleCurve 0 1) 0 (2 * Real.pi) ∧
      BoundaryElement.boundaryL2Inner (BoundaryElement.circleCurveDeriv 1) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) = 2 * Real.pi ∧
      0 < BoundaryElement.boundaryL2Inner (BoundaryElement.circleCurveDeriv 1) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        BoundaryElement.singleLayerPotentialParam (BoundaryElement.circleCurve 0 1)
          (BoundaryElement.circleCurveDeriv 1) 0 (2 * Real.pi) (fun _ ↦ 1) x = 0) ∧
      symmBilinearForm (BoundaryElement.circleCurve 0 1) (BoundaryElement.circleCurveDeriv 1) 0
        (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  have hunit := BoundaryElement.singleLayerFormParam_unitCircle_const_one
  refine ⟨BoundaryElement.isClosedCurve_circleCurve 0 one_pos, hunit.2.1, hunit.2.2,
    fun x hx ↦ BoundaryElement.singleLayerPotentialParam_unitCircle_const_one hx, ?_⟩
  rw [symmBilinearForm_apply]
  exact hunit.1

/-- Non-coercivity on the unit circle $S^1$: no positive constant $c > 0$ satisfies
$c\,\|1\|_{L^2(S^1)}^2 \le \mathcal{A}(1, 1)$. -/
theorem unitCircle_const_one_not_coercive :
    ¬ ∃ c : ℝ, 0 < c ∧
      c * BoundaryElement.boundaryL2Inner (BoundaryElement.circleCurveDeriv 1) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) ≤
      symmBilinearForm (BoundaryElement.circleCurve 0 1) (BoundaryElement.circleCurveDeriv 1) 0
        (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨c, hc, hle⟩
  have hunit := symmBilinearForm_unitCircle_const_one_eq_zero
  rw [hunit.2.1, hunit.2.2.2.2] at hle
  have hpos : 0 < c * (2 * Real.pi) := mul_pos hc (by positivity)
  linarith

/-- Counterexample on the circle of radius $R = 2$ ($\mathrm{cap}(\Gamma) = 2 > 1$):
$\mathcal{A}(1, 1) = -8\pi \log 2 < 0$, refuting positive definiteness without the capacity
bound. -/
theorem symmBilinearForm_circle_two_const_one_neg :
    BoundaryElement.IsClosedCurve (BoundaryElement.circleCurve 0 2) 0 (2 * Real.pi) ∧
      symmBilinearForm (BoundaryElement.circleCurve 0 2) (BoundaryElement.circleCurveDeriv 2) 0
        (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) = -8 * Real.pi * Real.log 2 ∧
      symmBilinearForm (BoundaryElement.circleCurve 0 2) (BoundaryElement.circleCurveDeriv 2) 0
        (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) < 0 := by
  have htwo := BoundaryElement.singleLayerFormParam_circleCurve_two_const_one
  refine ⟨BoundaryElement.isClosedCurve_circleCurve 0 (by norm_num), ?_, ?_⟩
  · rw [symmBilinearForm_apply]; exact htwo.1
  · rw [symmBilinearForm_apply]; exact htwo.2

/-- Negative energy $\mathcal{A}(1, 1) < 0$ on every circle of radius $R > 1$. -/
theorem symmBilinearForm_circle_const_one_neg {R : ℝ} (hR : 1 < R) :
    symmBilinearForm (BoundaryElement.circleCurve 0 R) (BoundaryElement.circleCurveDeriv R) 0
      (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) < 0 := by
  rw [symmBilinearForm_apply]
  exact BoundaryElement.singleLayerFormParam_circleCurve_const_one_neg 0 hR

/-- **Sharp repair for Erratum 1 (`BIE.tex:72`)**: on any regular injective boundary curve of
Euclidean diameter strictly less than `1` (which guarantees logarithmic capacity $< 1$), Symm's
bilinear form satisfies $\mathcal{A}(\phi, \phi) > 0$ for every nontrivial continuous nonnegative
density $\phi$. -/
theorem symmBilinearForm_pos_of_diam_lt_one {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b) (hF_inj : Set.InjOn F (Set.Ioo a b))
    (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    (hFD_ne : ∀ t ∈ Set.Icc a b, FDeriv t ≠ 0) (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hφ_nontriv : ∃ t₀ ∈ Set.Icc a b, φ t₀ ≠ 0)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖F s - F t‖ < 1)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ φ p.1 * BoundaryElement.singleLayerKernel (F p.1) (F p.2) * φ p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    0 < symmBilinearForm F FDeriv a b φ φ := by
  rw [symmBilinearForm_apply]
  exact BoundaryElement.singleLayerFormParam_pos_of_diam_lt_one_self hab hF_inj hFD_cont hFD_ne
    hφ_cont hφ_nonneg hφ_nontriv hdiam hint

/-! ### 2. Erratum 2: Sign of Raw Log-Kernel Matrix $A$ vs $-\frac{1}{2\pi} A$ (`Igabem.tex:49–54`)
-/

/-- Two-panel BEM counterexample on $[0, 1/2] \times \{0\}$ (`Igabem.tex:49–54`): the raw
logarithmic matrix $A$ (`BoundaryElement.twoPanelLogMatrix`) satisfies $c^\top A c < 0$ for every
$c \ne 0$, so neither `PosSemidef` nor `PosDef` holds for $A$, whereas $-\frac{1}{2\pi} A$
(`BoundaryElement.twoPanelSingleLayerMatrix`) is symmetric positive definite (`Matrix.PosDef`). -/
theorem twoPanelLogMatrix_not_posSemidef_and_galerkin_posDef :
    ¬ BoundaryElement.twoPanelLogMatrix.PosSemidef ∧
      ¬ BoundaryElement.twoPanelLogMatrix.PosDef ∧
      (∀ c : Fin 2 → ℝ, c ≠ 0 → c ⬝ᵥ (BoundaryElement.twoPanelLogMatrix *ᵥ c) < 0) ∧
      BoundaryElement.twoPanelSingleLayerMatrix.PosDef :=
  ⟨BoundaryElement.not_posSemidef_twoPanelLogMatrix,
   fun hpd ↦ BoundaryElement.not_posSemidef_twoPanelLogMatrix hpd.posSemidef,
   fun _ hc ↦ BoundaryElement.dotProduct_mulVec_twoPanelLogMatrix_neg hc,
   BoundaryElement.twoPanelSingleLayerMatrix_posDef⟩

/-- Clamped uniform quadratic knot sequence on $[0, 1/2]$ (`d = 2`, `m₀ = 7`, `4` basis functions)
used for the hierarchical IgA-BEM counterexample to `Igabem.tex:49`. -/
noncomputable def halfUnitKnot (j : ℕ) : ℝ := BSpline.clampedUniformKnot 3 2 0 (1 / 2) j

theorem halfUnitKnot_def (j : ℕ) :
    halfUnitKnot j = BSpline.clampedUniformKnot 3 2 0 (1 / 2) j := by rfl

@[simp, grind =] theorem halfUnitKnot_apply (j : ℕ) :
    halfUnitKnot j = BSpline.clampedUniformKnot 3 2 0 (1 / 2) j := by rfl

/-- Single-level nested subdomain hierarchy (`M = 1`) covering $[0, 1/2]$. -/
noncomputable def halfUnitSubdomain (ℓ : ℕ) : Set ℝ := if ℓ = 0 then Set.Icc 0 (1 / 2) else ∅

theorem halfUnitSubdomain_def (ℓ : ℕ) :
    halfUnitSubdomain ℓ = if ℓ = 0 then Set.Icc 0 (1 / 2) else ∅ := by rfl

@[simp, grind =] theorem halfUnitSubdomain_apply (ℓ : ℕ) :
    halfUnitSubdomain ℓ = if ℓ = 0 then Set.Icc 0 (1 / 2) else ∅ := by rfl

private lemma isSimpleOpenKnot_halfUnitKnot :
    BSpline.IsSimpleOpenKnot halfUnitKnot 2 7 0 (1 / 2) := by
  refine ⟨by decide, by norm_num, BSpline.monotone_clampedUniformKnot 3 2 (by norm_num),
    fun j hj ↦ BSpline.clampedUniformKnot_of_le 3 2 0 (1 / 2) hj, ?_,
    fun j hj ↦ BSpline.clampedUniformKnot_of_ge (by decide) 0 (1 / 2) hj⟩
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  have hcases (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 4) : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
    rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
    first | omega | (norm_num [halfUnitKnot, BSpline.clampedUniformKnot_def])

private lemma isNestedSubdomainHierarchy_halfUnit :
    BSpline.IsNestedSubdomainHierarchy halfUnitKnot 2 7 1 0 (1 / 2) halfUnitSubdomain := by
  refine ⟨le_rfl, by simp [halfUnitSubdomain], by simp [halfUnitSubdomain], fun ℓ ↦ ?_,
    fun ℓ hℓ ↦ ?_⟩
  · rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp [halfUnitSubdomain_apply]
    · simp [halfUnitSubdomain_apply]
  · have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [halfUnitSubdomain_apply]⟩

private lemma activeHierarchicalBasis_halfUnit :
    BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain =
      {(0, 0), (0, 1), (0, 2), (0, 3)} := by
  ext ⟨ℓ, j⟩
  rw [BSpline.mem_activeHierarchicalBasis]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hℓ, hj, _, _⟩
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    rw [BSpline.iteratedNumKnots_zero, BSpline.numBasis_def] at hj
    omega
  · have hk0 := isSimpleOpenKnot_halfUnitKnot
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨by decide, by decide, ?_, ?_⟩ <;>
      simp only [BSpline.iteratedBisectKnot_zero, halfUnitSubdomain_apply, ↓reduceIte] <;>
      (try rw [Set.Icc_subset_Icc_iff (hk0.monotone (by decide))])
    · exact ⟨(hk0.mem_Icc 0).1, (hk0.mem_Icc 3).2⟩
    · intro h; exact Set.notMem_empty _ (h ⟨le_rfl, hk0.monotone (by decide)⟩)
    · exact ⟨(hk0.mem_Icc 1).1, (hk0.mem_Icc 4).2⟩
    · intro h; exact Set.notMem_empty _ (h ⟨le_rfl, hk0.monotone (by decide)⟩)
    · exact ⟨(hk0.mem_Icc 2).1, (hk0.mem_Icc 5).2⟩
    · intro h; exact Set.notMem_empty _ (h ⟨le_rfl, hk0.monotone (by decide)⟩)
    · exact ⟨(hk0.mem_Icc 3).1, (hk0.mem_Icc 6).2⟩
    · intro h; exact Set.notMem_empty _ (h ⟨le_rfl, hk0.monotone (by decide)⟩)

private lemma hierarchicalCombo_halfUnit_allOnes {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain (fun _ ↦ 1) s = 1 := by
  rw [hierarchicalCombo_apply]
  have hsum_set :
      (∑ j : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain,
        (1 : ℝ) * BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2 s) =
      ∑ j ∈ Finset.range 4, BSpline.basis halfUnitKnot 2 j s := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain)
        (fun idx ↦ (1 : ℝ) * BSpline.hierarchicalBasis halfUnitKnot 2 7 idx.1 idx.2 s),
      activeHierarchicalBasis_halfUnit,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [one_mul, BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply,
      BSpline.iteratedBisectKnot_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    ring
  rw [hsum_set]
  have hk2 : halfUnitKnot 2 = 0 := isSimpleOpenKnot_halfUnitKnot.left_clamped le_rfl
  have hk4 : halfUnitKnot 4 = 1 / 2 := isSimpleOpenKnot_halfUnitKnot.right_clamped le_rfl
  exact BSpline.sum_basis_eq_one isSimpleOpenKnot_halfUnitKnot.monotone (by decide)
    ⟨hk2.symm ▸ hs.1, hk4.symm ▸ hs.2⟩

private lemma measurable_bsplineBasis_errata (t : ℕ → ℝ) :
    ∀ q r : ℕ, Measurable (BSpline.basis t q r)
  | 0, r => by
    rw [BSpline.basis_zero_def]
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio)
      measurable_const measurable_const
  | q + 1, r => by
    have h1 := measurable_bsplineBasis_errata t q r
    have h2 := measurable_bsplineBasis_errata t q (r + 1)
    have heq : BSpline.basis t (q + 1) r = fun τ ↦
        (if t (r + q + 1) = t r then 0
         else ((τ - t r) / (t (r + q + 1) - t r)) * BSpline.basis t q r τ) +
        (if t (r + q + 2) = t (r + 1) then 0
         else ((t (r + q + 2) - τ) / (t (r + q + 2) - t (r + 1))) *
           BSpline.basis t q (r + 1) τ) := by
      ext τ; exact BSpline.basis_succ_apply t q r τ
    rw [heq]
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact measurable_const
      · exact ((measurable_id.sub measurable_const).div measurable_const).mul h1
    · split_ifs
      · exact measurable_const
      · exact ((measurable_const.sub measurable_id).div measurable_const).mul h2

private lemma integrableOn_log_abs_sub_halfUnit :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 (1 / 2)) (volume.prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
    Real.measurable_log.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  rw [IntegrableOn, ← Measure.prod_restrict,
    MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun s ↦ ?_
    have hi : IntervalIntegrable (fun t ↦ Real.log |s - t|) volume 0 (1 / 2) := by
      have hk := intervalIntegrable_singularSplitKernel false (a := 0) (b := 1 / 2) (by simp)
        s 0 (1 / 2)
      exact hk.congr fun t _ ↦ by simp
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi
  · have hnorm : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (∫ t in Set.Ioc (0 : ℝ) (1 / 2), ‖Real.log |s - t|‖) =
          -(logPowPrimitive 0 (1 / 2 - s) - logPowPrimitive 0 (0 - s)) := fun s hs ↦ by
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) (1 / 2), ‖Real.log |s - t|‖) =
          ∫ t in Set.Ioc (0 : ℝ) (1 / 2), -Real.log |s - t| := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hle : |s - t| ≤ 1 := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        have hnonpos : Real.log |s - t| ≤ 0 := Real.log_nonpos (abs_nonneg _) hle
        rw [Real.norm_of_nonpos hnonpos]
      rw [hcongr, integral_neg, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hopen := monomialLogIntegral_open_eq_sum 0 (1 / 2) 0 (1 / 2) 0 s
      rw [zero_add, Finset.sum_range_one] at hopen
      simp only [monomialLogIntegral_def, singularSplitKernel_apply, distSplit_false,
        openDistSplit_apply, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero,
        one_mul, mul_one] at hopen
      rw [hopen]
    have hcont : Continuous fun s : ℝ ↦
        -(logPowPrimitive 0 (1 / 2 - s) - logPowPrimitive 0 (0 - s)) := by
      have h0 : Continuous (logPowPrimitive 0) := by
        have heq : logPowPrimitive 0 = fun z : ℝ ↦ z * Real.log z - z := by
          ext z
          rw [logPowPrimitive_def, Real.log_abs]
          simp only [zero_add, pow_one, Nat.cast_zero, div_one]
          ring
        rw [heq]
        exact Continuous.sub Real.continuous_mul_log continuous_id
      exact ((h0.comp (continuous_const.sub continuous_id)).sub
        (h0.comp (continuous_const.sub continuous_id))).neg
    have hint_cont : IntegrableOn (fun s : ℝ ↦
        -(logPowPrimitive 0 (1 / 2 - s) - logPowPrimitive 0 (0 - s)))
        (Set.Ioc 0 (1 / 2)) volume :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact IntegrableOn.congr_fun hint_cont (fun s hs ↦ (hnorm s hs).symm) measurableSet_Ioc

private lemma halfUnit_fst_eq_zero :
    ∀ idx ∈ BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain,
      idx.1 = 0 := by
  intro idx hmem
  rw [activeHierarchicalBasis_halfUnit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> rfl

private lemma halfUnit_integrability (j : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1
    halfUnitSubdomain) :
    (∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2),
      IntervalIntegrable (fun t ↦
        BoundaryElement.singleLayerKernel (BoundaryElement.slitSegmentCurve s)
          (BoundaryElement.slitSegmentCurve t) *
        BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) t) volume 0 (1 / 2)) ∧
    (∀ i : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain,
      IntervalIntegrable (fun s ↦
        BSpline.hierarchicalBasis halfUnitKnot 2 7 i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam BoundaryElement.slitSegmentCurve
          (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
          (BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2)
          (BoundaryElement.slitSegmentCurve s) *
        BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) s) volume 0 (1 / 2)) := by
  have hk_mono := isSimpleOpenKnot_halfUnitKnot.monotone
  have hmeas_b : ∀ q : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain,
      Measurable (BSpline.hierarchicalBasis halfUnitKnot 2 7 q.val.1 q.val.2) := fun q ↦ by
    have hq : q.val.1 = 0 := halfUnit_fst_eq_zero q.val q.property
    simp only [BSpline.hierarchicalBasis_def, BSpline.basisAtLevel_def, hq,
      BSpline.iteratedBisectKnot_zero]
    exact measurable_bsplineBasis_errata halfUnitKnot 2 q.val.2
  have hbound_b : ∀ q : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain,
      ∀ t : ℝ, ‖BSpline.hierarchicalBasis halfUnitKnot 2 7 q.val.1 q.val.2 t‖ ≤ 1 := fun q t ↦ by
    have hq : q.val.1 = 0 := halfUnit_fst_eq_zero q.val q.property
    simp only [BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply, hq,
      BSpline.iteratedBisectKnot_zero]
    rw [Real.norm_of_nonneg (BSpline.basis_nonneg hk_mono 2 q.val.2 t)]
    exact BSpline.basis_le_one hk_mono 2 q.val.2 t
  constructor
  · intro s _
    have hlog_int : IntervalIntegrable (fun t ↦ -(1 / (2 * Real.pi)) * Real.log |s - t|)
        volume 0 (1 / 2) := by
      have hk := (intervalIntegrable_singularSplitKernel false (a := 0) (b := 1 / 2) (by simp)
        s 0 (1 / 2)).const_mul (-(1 / (2 * Real.pi)))
      exact hk.congr fun t _ ↦ by simp
    have hcongr : (fun t ↦ BoundaryElement.singleLayerKernel (BoundaryElement.slitSegmentCurve s)
          (BoundaryElement.slitSegmentCurve t) *
        BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) t) =
        fun t ↦ (-(1 / (2 * Real.pi)) * Real.log |s - t|) *
          BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2 t := by
      ext t
      rw [BoundaryElement.singleLayerKernel_def, BoundaryElement.norm_slitSegmentCurve_sub,
        BoundaryElement.curveSpeed_const_one_zero, mul_one]
    rw [hcongr]
    exact ⟨Integrable.mono hlog_int.1
        (hlog_int.1.aestronglyMeasurable.mul (hmeas_b j).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbound_b j t)),
      Integrable.mono hlog_int.2
        (hlog_int.2.aestronglyMeasurable.mul (hmeas_b j).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbound_b j t))⟩
  · intro i
    have hprod_base : IntegrableOn (fun p : ℝ × ℝ ↦
        (-(1 / (2 * Real.pi)) * Real.log |p.1 - p.2|) *
          BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2 p.2)
        (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 (1 / 2)) (volume.prod volume) := by
      have hlog_smul : IntegrableOn (fun p : ℝ × ℝ ↦ -(1 / (2 * Real.pi)) * Real.log |p.1 - p.2|)
          (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 (1 / 2)) (volume.prod volume) :=
        integrableOn_log_abs_sub_halfUnit.const_mul (-(1 / (2 * Real.pi)))
      exact Integrable.mono hlog_smul
        (hlog_smul.aestronglyMeasurable.mul ((hmeas_b j).comp measurable_snd).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbound_b j p.2))
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod_base
    have hint_s : IntegrableOn (fun s ↦
        BoundaryElement.singleLayerPotentialParam BoundaryElement.slitSegmentCurve
          (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
          (BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2)
          (BoundaryElement.slitSegmentCurve s)) (Set.Ioc 0 (1 / 2)) volume := by
      have hleft := hprod_base.integral_prod_left
      refine IntegrableOn.congr_fun hleft (fun s _ ↦ ?_) measurableSet_Ioc
      rw [BoundaryElement.singleLayerPotentialParam_def,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [BoundaryElement.singleLayerKernel_def, BoundaryElement.norm_slitSegmentCurve_sub,
        BoundaryElement.curveSpeed_const_one_zero, mul_one]
    have hint_mul : IntegrableOn (fun s ↦
        BSpline.hierarchicalBasis halfUnitKnot 2 7 i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam BoundaryElement.slitSegmentCurve
          (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
          (BSpline.hierarchicalBasis halfUnitKnot 2 7 j.val.1 j.val.2)
          (BoundaryElement.slitSegmentCurve s) *
        BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) s)
        (Set.Ioc 0 (1 / 2)) volume := by
      refine Integrable.mono hint_s
        (((hmeas_b i).aestronglyMeasurable.mul hint_s.aestronglyMeasurable).mul
          aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [BoundaryElement.curveSpeed_const_one_zero, mul_one, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbound_b i s)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_mul

private lemma logKernelEntry_halfUnit_const_one_neg :
    BoundaryElement.logKernelEntry BoundaryElement.slitSegmentCurve
      (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) < 0 := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ (1 : ℝ) *
      BoundaryElement.singleLayerKernel (BoundaryElement.slitSegmentCurve p.1)
        (BoundaryElement.slitSegmentCurve p.2) * (1 : ℝ) *
      BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) p.1 *
      BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) p.2)
      (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 (1 / 2)) (volume.prod volume) := by
    have hsm : IntegrableOn (fun p : ℝ × ℝ ↦ -(1 / (2 * Real.pi)) * Real.log |p.1 - p.2|)
        (Set.Ioc 0 (1 / 2) ×ˢ Set.Ioc 0 (1 / 2)) (volume.prod volume) :=
      integrableOn_log_abs_sub_halfUnit.const_mul (-(1 / (2 * Real.pi)))
    refine IntegrableOn.congr_fun hsm (fun p _ ↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
    simp only [BoundaryElement.singleLayerKernel_def, BoundaryElement.norm_slitSegmentCurve_sub,
      BoundaryElement.curveSpeed_const_one_zero, one_mul, mul_one]
  refine BoundaryElement.logKernelEntry_neg_of_diam_lt_one (by norm_num)
    ?_ continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    ⟨0, ⟨le_rfl, by norm_num⟩, by rw [BoundaryElement.curveSpeed_const_one_zero]; norm_num⟩
    ⟨0, ⟨le_rfl, by norm_num⟩, by rw [BoundaryElement.curveSpeed_const_one_zero]; norm_num⟩
    (fun s hs t ht ↦ by
      rw [BoundaryElement.norm_slitSegmentCurve_sub, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    hint
  intro s _ t _ h
  simpa [BoundaryElement.slitSegmentCurve_apply_zero] using
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

private lemma dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_eq :
    let e : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain → ℝ :=
      fun _ ↦ 1
    e ⬝ᵥ (igaLogMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
      0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain *ᵥ e) =
    BoundaryElement.logKernelEntry BoundaryElement.slitSegmentCurve
      (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro e
  have hin : ∀ j, ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), _ := fun j ↦ (halfUnit_integrability j).1
  have hout : ∀ i j, _ := fun i j ↦ (halfUnit_integrability j).2 i
  rw [dotProduct_igaLogMatrix_mulVec BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
    0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain e hin hout,
    symmBilinearForm_apply, BoundaryElement.singleLayerFormParam_eq_neg_logKernelEntry]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [(show -(2 * Real.pi) * (-(1 / (2 * Real.pi)) * BoundaryElement.logKernelEntry
      BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
      (hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain e)
      (hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain e)) =
    BoundaryElement.logKernelEntry BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
      0 (1 / 2) (hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain e)
      (hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain e) by field_simp [hpi])]
  have hnull : volume ({1 / 2} : Set ℝ) = 0 :=
    (Set.finite_singleton (1 / 2 : ℝ)).measure_zero volume
  have hpot_ae : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..(1 / 2), Real.log ‖BoundaryElement.slitSegmentCurve s -
          BoundaryElement.slitSegmentCurve t‖ *
        hierarchicalCombo halfUnitKnot 2 7 1 halfUnitSubdomain e t *
        BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) t) =
      ∫ t in (0 : ℝ)..(1 / 2), Real.log ‖BoundaryElement.slitSegmentCurve s -
          BoundaryElement.slitSegmentCurve t‖ *
        (1 : ℝ) * BoundaryElement.curveSpeed (fun _ ↦ !₂[(1 : ℝ), 0]) t := fun s ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
    have hlt : t < 1 / 2 := lt_of_le_of_ne hmem.2 (fun heq ↦ ht (Set.mem_singleton_iff.mpr heq))
    rw [hierarchicalCombo_halfUnit_allOnes ⟨hmem.1.le, hlt⟩]
  rw [BoundaryElement.logKernelEntry_def, BoundaryElement.logKernelEntry_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hmem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
  have hlt : s < 1 / 2 := lt_of_le_of_ne hmem.2 (fun heq ↦ hs (Set.mem_singleton_iff.mpr heq))
  rw [hpot_ae s, hierarchicalCombo_halfUnit_allOnes ⟨hmem.1.le, hlt⟩]

/-- **Hierarchical IgA-BEM counterexample (`Igabem.tex:49–54`)**: on the segment
$[0, 1/2] \times \{0\}$ ($\mathrm{diam} = 1/2 < 1$) with quadratic B-spline basis
`activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain`, the all-ones vector
$\mathbf{e} \ne 0$ satisfies $\mathbf{e}^\top A \mathbf{e} < 0$. -/
theorem dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_neg :
    let e : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain → ℝ :=
      fun _ ↦ 1
    e ≠ 0 ∧ e ⬝ᵥ (igaLogMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
      0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain *ᵥ e) < 0 := by
  intro e
  have hmem : (0, 0) ∈ BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain := by
    rw [activeHierarchicalBasis_halfUnit]; simp
  refine ⟨fun he0 ↦ by have h1 := congrFun he0 ⟨(0, 0), hmem⟩; norm_num [e] at h1, ?_⟩
  rw [dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_eq]
  exact logKernelEntry_halfUnit_const_one_neg

/-- The raw logarithmic matrix `igaLogMatrix` (`\eqref{Gmatrix}`) on $[0, 1/2] \times \{0\}$ is
neither positive semidefinite nor positive definite. -/
theorem igaLogMatrix_halfUnit_not_posSemidef :
    ¬ (igaLogMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
        0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain).PosSemidef ∧
      ¬ (igaLogMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
        0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain).PosDef := by
  have hneg := dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_neg
  have hnot_psd : ¬ (igaLogMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
      0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain).PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
    simp only [star_trivial] at hnn
    linarith [hneg.2]
  exact ⟨hnot_psd, fun hpd ↦ hnot_psd hpd.posSemidef⟩

/-- Positivity of the rescaled Galerkin matrix `igaGalerkinMatrix = -(1 / (2 * π)) • igaLogMatrix`
on the all-ones vector $\mathbf{e}$, together with full `PosDef` under coercivity (`Igabem.tex:43,
49`). -/
theorem dotProduct_igaGalerkinMatrix_mulVec_halfUnit_allOnes_pos :
    let e : BSpline.activeHierarchicalBasis halfUnitKnot 2 7 1 halfUnitSubdomain → ℝ :=
      fun _ ↦ 1
    0 < e ⬝ᵥ (igaGalerkinMatrix BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0])
      0 (1 / 2) halfUnitKnot 2 7 1 halfUnitSubdomain *ᵥ e) := by
  intro e
  rw [igaGalerkinMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_neg.2

/-- **Sharp repair for Erratum 2 (`Igabem.tex:43, 49`)**: under coercivity of $\mathcal{A}$ on
$S_{\mathcal{H}}$, `igaGalerkinMatrix` ($-\frac{1}{2\pi} A$) is symmetric positive definite while
`-igaLogMatrix` is symmetric positive definite. -/
theorem igaGalerkinMatrix_posDef_repaired
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {k₀ : ℕ → ℝ} {d m₀ M : ℕ}
    {Ω : ℕ → Set ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    (hint : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntegrableOn (fun p : ℝ × ℝ ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 p.1 *
        BoundaryElement.singleLayerKernel (F p.1) (F p.2) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
        (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume))
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hcoer : ∀ ψ ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω,
      (∃ s ∈ Set.Ioo a b, ψ s ≠ 0) → 0 < symmBilinearForm F FDeriv a b ψ ψ) :
    (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef ∧
      (-igaLogMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef :=
  ⟨igaGalerkinMatrix_posDef hk₀ hΩ hint hin hout hcoer,
   neg_igaLogMatrix_posDef hk₀ hΩ hint hin hout hcoer⟩

/-! ### 3. Erratum 3: Open-Curve Monomial Moment Formula (`Quadrature.tex:217`) -/

/-- The formula printed on `\eqref{eqn:momentsValues}` (`Quadrature.tex:217`), using the outer
degree $k + 1$ (`logPowPrimitive k`) instead of the summation index $j + 1$
(`logPowPrimitive j`). -/
noncomputable def printedMomentsValuesFormula (c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * s ^ (k - j) *
      (logPowPrimitive k (c₂ - s) - logPowPrimitive k (c₁ - s))

theorem printedMomentsValuesFormula_def (c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    printedMomentsValuesFormula c₁ c₂ k s =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * s ^ (k - j) *
          (logPowPrimitive k (c₂ - s) - logPowPrimitive k (c₁ - s)) := by rfl

@[simp, grind =] theorem printedMomentsValuesFormula_apply (c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    printedMomentsValuesFormula c₁ c₂ k s =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * s ^ (k - j) *
          (logPowPrimitive k (c₂ - s) - logPowPrimitive k (c₁ - s)) := by rfl

/-- At $k = 1$, $[c_1, c_2] = [0, 1]$, and $s = 1/2 \in [0, 1]$, the printed formula evaluates to
`0` because `logPowPrimitive 1` is an even function. -/
theorem printedMomentsValuesFormula_zero_one_one_half :
    printedMomentsValuesFormula 0 1 1 (1 / 2) = 0 := by
  rw [printedMomentsValuesFormula_def]
  have hdiff : logPowPrimitive 1 (1 - (1 / 2 : ℝ)) - logPowPrimitive 1 (0 - (1 / 2 : ℝ)) = 0 := by
    simp only [logPowPrimitive_def]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
      abs_neg]
    ring
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hdiff, mul_zero]

/-- Exact analytical value of the open-curve monomial moment `monomialLogIntegral false 0 1 0 1 1
(1 / 2)` at $s = 1/2 \in [0, 1]$: $-\frac{\log 2 + 1}{2} < 0$. -/
theorem monomialLogIntegral_open_zero_one_one_half :
    monomialLogIntegral false 0 1 0 1 1 (1 / 2) = -(Real.log 2 + 1) / 2 ∧
      monomialLogIntegral false 0 1 0 1 1 (1 / 2) < 0 := by
  have heq : monomialLogIntegral false 0 1 0 1 1 (1 / 2) = -(Real.log 2 + 1) / 2 := by
    rw [monomialLogIntegral_open_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      pow_one, pow_zero, one_mul, mul_one]
    have hd1 : logPowPrimitive 1 (1 - (1 / 2 : ℝ)) - logPowPrimitive 1 (0 - (1 / 2 : ℝ)) = 0 := by
      simp only [logPowPrimitive_def]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
        abs_neg]
      ring
    have hd0 : logPowPrimitive 0 (1 - (1 / 2 : ℝ)) - logPowPrimitive 0 (0 - (1 / 2 : ℝ)) =
        -(Real.log 2 + 1) := by
      simp only [logPowPrimitive_def]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
      norm_num; ring
    rw [hd1, hd0]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨heq, by rw [heq]; linarith⟩

/-- **Counterexample to printed `\eqref{eqn:momentsValues}` (`Quadrature.tex:217`)**: at $k = 1$,
$[c_1, c_2] = [0, 1]$, and $s = 1/2 \in [0, 1]$, `printedMomentsValuesFormula 0 1 1 (1 / 2)`
differs from `monomialLogIntegral false 0 1 0 1 1 (1 / 2)`. -/
theorem printedMomentsValuesFormula_ne_monomialLogIntegral :
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      printedMomentsValuesFormula 0 1 1 (1 / 2) ≠
        monomialLogIntegral false 0 1 0 1 1 (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [printedMomentsValuesFormula_zero_one_one_half]
  exact monomialLogIntegral_open_zero_one_one_half.2.ne'

/-- **Sharp repair for Erratum 3 (`Quadrature.tex:217`)**: the exact open-curve monomial moment
uses the inner summation exponent $j + 1$ (`logPowPrimitive j`) in every summand. -/
theorem monomialLogIntegral_open_repaired (a b c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    monomialLogIntegral false a b c₁ c₂ k s =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * s ^ (k - j) *
          (logPowPrimitive j (c₂ - s) - logPowPrimitive j (c₁ - s)) :=
  monomialLogIntegral_open_eq_sum a b c₁ c₂ k s

/-! ### 4. Erratum 4: L-Shaped Domain Knot Vector & Pole Sign (`Examples.tex:252, 368, 384`) -/

/-- The 14-knot vector printed in `Examples.tex:252`, `(-13/10, -12/10, ..., -1/10, 0)`, missing
the positive knots `1/10, ..., 13/10`. -/
noncomputable def lshapeTruncKnotVec (j : Fin 14) : ℝ := (-13 + (j.val : ℝ)) / 10

theorem lshapeTruncKnotVec_def (j : Fin 14) :
    lshapeTruncKnotVec j = (-13 + (j.val : ℝ)) / 10 := by rfl

@[simp, grind =] theorem lshapeTruncKnotVec_apply (j : Fin 14) :
    lshapeTruncKnotVec j = (-13 + (j.val : ℝ)) / 10 := by rfl

/-- Monotone extension of the 14 printed entries clamped/padded at `0` for `j ≥ 14`. -/
noncomputable def lshapeTruncKnot (j : ℕ) : ℝ :=
  if j ≤ 13 then (-13 + (j : ℝ)) / 10 else 0

theorem lshapeTruncKnot_def (j : ℕ) :
    lshapeTruncKnot j = if j ≤ 13 then (-13 + (j : ℝ)) / 10 else 0 := by rfl

@[simp, grind =] theorem lshapeTruncKnot_apply (j : ℕ) :
    lshapeTruncKnot j = if j ≤ 13 then (-13 + (j : ℝ)) / 10 else 0 := by rfl

private lemma monotone_lshapeTruncKnot : Monotone lshapeTruncKnot := by
  intro a b hab
  simp only [lshapeTruncKnot_apply]
  split_ifs with ha hb hb
  · have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  · have : (a : ℝ) ≤ 13 := Nat.cast_le.mpr ha
    linarith
  · omega
  · exact le_rfl

/-- Knot-count and parameter-domain deficit of the printed 14-knot vector `lshapeTruncKnotVec`
(`Examples.tex:252`): 14 knots support only `10` cubic B-splines (fewer than `23`), terminate at
`0 < 1`, and fail to reach the right parameter endpoint `1`. -/
theorem lshapeTruncKnotVec_insufficient :
    (14 : ℕ) < 23 + 3 + 1 ∧ 14 - 3 - 1 = 10 ∧
      lshapeTruncKnotVec ⟨13, by decide⟩ = 0 ∧ lshapeTruncKnotVec ⟨13, by decide⟩ < 1 ∧
      lshapeTruncKnot 23 = 0 ∧ lshapeTruncKnot 23 ≠ 1 := by
  norm_num [lshapeTruncKnotVec_apply, lshapeTruncKnot_apply]

/-- **Counterexample for Erratum 4(a) (`Examples.tex:252`)**: if `lshapeTruncKnot` (or any
monotone knot sequence satisfying `t j ≤ 0` everywhere) is used, the cubic B-spline curve vanishes
identically on `(0, 1]` and fails to close between `s = -1` and `s = 1`. -/
theorem bsplineCurve_lshapeTruncKnot_eq_zero_of_pos :
    (∀ t : ℕ → ℝ, Monotone t → (∀ j : ℕ, t j ≤ 0) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, bsplineCurve t 3 23 lshapeCtrl s = 0) ∧
      0 < (bsplineCurve lshapeTruncKnot 3 23 lshapeCtrl (-1)) 1 ∧
      bsplineCurve lshapeTruncKnot 3 23 lshapeCtrl (-1) ≠
        bsplineCurve lshapeTruncKnot 3 23 lshapeCtrl 1 := by
  have hzero : ∀ t : ℕ → ℝ, Monotone t → (∀ j : ℕ, t j ≤ 0) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, bsplineCurve t 3 23 lshapeCtrl s = 0 := by
    intro t ht hle s hs
    rw [bsplineCurve_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [BSpline.basis_eq_zero_of_le ht ((hle (i.val + 3 + 1)).trans hs.1.le), zero_smul]
  have hpos_neg1 : 0 < (bsplineCurve lshapeTruncKnot 3 23 lshapeCtrl (-1)) 1 := by
    rw [bsplineCurve_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hnonneg : ∀ i : Fin 23,
        0 ≤ (BSpline.basis lshapeTruncKnot 3 i.val (-1) • lshapeCtrl i).ofLp 1 := fun i ↦ by
      rw [PiLp.smul_apply, smul_eq_mul]
      have hb_nn := BSpline.basis_nonneg monotone_lshapeTruncKnot 3 i.val (-1)
      rcases lt_or_ge i.val 4 with hi4 | hi4
      · have hy : 0 ≤ (lshapeCtrl i) 1 := by
          have hi' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases hi' with h | h | h | h
          · rw [show i = ⟨0, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨1, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨2, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨3, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
        exact mul_nonneg hb_nn hy
      · have hk_lt : (-1 : ℝ) < lshapeTruncKnot i.val := by
          have hk4 : lshapeTruncKnot 4 = -9 / 10 := by norm_num [lshapeTruncKnot_apply]
          have hle4 := monotone_lshapeTruncKnot hi4
          linarith
        rw [BSpline.basis_eq_zero_of_lt monotone_lshapeTruncKnot hk_lt, zero_mul]
    have hpos1 :
        0 < (BSpline.basis lshapeTruncKnot 3 1 (-1) • lshapeCtrl ⟨1, by decide⟩).ofLp 1 := by
      rw [PiLp.smul_apply, smul_eq_mul]
      have h1 : (-1 : ℝ) ∈ Set.Ioo (lshapeTruncKnot 1) (lshapeTruncKnot (1 + 3 + 1)) := by
        norm_num [lshapeTruncKnot_apply]
      have hb_pos := BSpline.basis_pos_on_Ioo_of_monotone monotone_lshapeTruncKnot h1
      have hy1 : 0 < (lshapeCtrl ⟨1, by decide⟩) 1 := by
        norm_num [lshapeCtrl_def, lshapeCtrlY_def]
      exact mul_pos hb_pos hy1
    exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨⟨1, by decide⟩, Finset.mem_univ _, hpos1⟩
  have h1_zero : bsplineCurve lshapeTruncKnot 3 23 lshapeCtrl 1 = 0 := by
    refine hzero lshapeTruncKnot monotone_lshapeTruncKnot (fun j ↦ ?_) 1 ⟨zero_lt_one, le_rfl⟩
    simp only [lshapeTruncKnot_apply]
    split_ifs with h
    · have : (j : ℝ) ≤ 13 := Nat.cast_le.mpr h; linarith
    · exact le_rfl
  refine ⟨hzero, hpos_neg1, fun heq ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  rw [h1_zero] at hcoord
  simp only [PiLp.zero_apply] at hcoord
  linarith

/-- **Sharp repair for Erratum 4(a) (`Examples.tex:252`)**: the 27-knot sequence `lshapeKnot`
(`(-13/10, ..., 13/10)`) satisfies `BSpline.IsPeriodicCompatKnot lshapeKnot 3 23`, maps
`[-1, 1]` via `[lshapeKnot 3, lshapeKnot 23]`, and closes smoothly with matching nondegenerate
endpoints `bsplineCurve lshapeKnot 3 23 lshapeCtrl (-1) = bsplineCurve ... 1`. -/
theorem bsplineCurve_lshapeKnot_closed :
    BSpline.IsPeriodicCompatKnot lshapeKnot 3 23 ∧
      lshapeKnot 3 = -1 ∧ lshapeKnot 23 = 1 ∧
      bsplineCurve lshapeKnot 3 23 lshapeCtrl (-1) =
        bsplineCurve lshapeKnot 3 23 lshapeCtrl 1 ∧
      0 < (bsplineCurve lshapeKnot 3 23 lshapeCtrl 1) 1 := by
  have hk_mono : Monotone lshapeKnot := isPeriodicCompatKnot_lshapeKnot.monotone
  have hclosed := bsplineCurve_lshape_endpoints
  have hpos_neg1 : 0 < (bsplineCurve lshapeKnot 3 23 lshapeCtrl (-1)) 1 := by
    rw [bsplineCurve_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hnonneg : ∀ i : Fin 23,
        0 ≤ (BSpline.basis lshapeKnot 3 i.val (-1) • lshapeCtrl i).ofLp 1 := fun i ↦ by
      rw [PiLp.smul_apply, smul_eq_mul]
      have hb_nn := BSpline.basis_nonneg hk_mono 3 i.val (-1)
      rcases lt_or_ge i.val 4 with hi4 | hi4
      · have hy : 0 ≤ (lshapeCtrl i) 1 := by
          have hi' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases hi' with h | h | h | h
          · rw [show i = ⟨0, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨1, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨2, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
          · rw [show i = ⟨3, by decide⟩ from Fin.ext h]
            norm_num [lshapeCtrl_def, lshapeCtrlY_def]
        exact mul_nonneg hb_nn hy
      · have hk_lt : (-1 : ℝ) < lshapeKnot i.val := by
          have hk4 : lshapeKnot 4 = -9 / 10 := by norm_num [lshapeKnot_apply]
          linarith [hk_mono hi4]
        rw [BSpline.basis_eq_zero_of_lt hk_mono hk_lt, zero_mul]
    have hpos1 : 0 < (BSpline.basis lshapeKnot 3 1 (-1) • lshapeCtrl ⟨1, by decide⟩).ofLp 1 := by
      rw [PiLp.smul_apply, smul_eq_mul]
      have h1 : (-1 : ℝ) ∈ Set.Ioo (lshapeKnot 1) (lshapeKnot (1 + 3 + 1)) := by
        norm_num [lshapeKnot_apply]
      have hb_pos := BSpline.basis_pos_on_Ioo_of_monotone hk_mono h1
      have hy1 : 0 < (lshapeCtrl ⟨1, by decide⟩) 1 := by
        norm_num [lshapeCtrl_def, lshapeCtrlY_def]
      exact mul_pos hb_pos hy1
    exact Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨⟨1, by decide⟩, Finset.mem_univ _, hpos1⟩
  exact ⟨isPeriodicCompatKnot_lshapeKnot, lshapeKnot_three, lshapeKnot_twentyThree, hclosed,
    hclosed ▸ hpos_neg1⟩

private noncomputable def toComplexLI : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  { toFun := BoundaryElement.toComplex
    invFun := fun z ↦ !₂[z.re, z.im]
    left_inv := fun x ↦ by
      ext i; fin_cases i <;> simp [BoundaryElement.toComplex_re, BoundaryElement.toComplex_im]
    right_inv := fun z ↦ by
      apply Complex.ext <;> simp [BoundaryElement.toComplex_re, BoundaryElement.toComplex_im]
    map_add' := BoundaryElement.toComplex_add
    map_smul' := BoundaryElement.toComplex_smul
    norm_map' := BoundaryElement.norm_toComplex }

private lemma lshapeExactSol_eq_planarNewtonianKernel (x : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactSol x = -(2 * Real.pi) *
      TauCeti.planarNewtonianKernel (toComplexLI x - toComplexLI (-lshapeShift)) := by
  rw [lshapeExactSol_apply, TauCeti.planarNewtonianKernel_def, map_neg, sub_neg_eq_add,
    ← map_add, toComplexLI.norm_map]
  by_cases hx : x + lshapeShift = 0
  · simp [hx]
  · have hpos : 0 < ‖x + lshapeShift‖ := norm_pos_iff.mpr hx
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rw [Real.log_pow, Nat.cast_ofNat]
    field_simp [hpi]

/-- Geometric location of $\boldsymbol{\delta} = (-1/250, -1/250)^\top$: it lies strictly inside
the third-quadrant square $(-1, 0)^2 \subset \Omega$, with
$\|\boldsymbol{\delta} + \boldsymbol{\delta}\| = \sqrt{2} / 125 \ne 0$. -/
theorem lshapeShift_mem_third_quadrant :
    lshapeShift 0 ∈ Set.Ioo (-1 : ℝ) 0 ∧ lshapeShift 1 ∈ Set.Ioo (-1 : ℝ) 0 ∧
      ‖lshapeShift + lshapeShift‖ = Real.sqrt 2 / 125 ∧ lshapeShift + lshapeShift ≠ 0 := by
  have hnorm : ‖lshapeShift + lshapeShift‖ = Real.sqrt 2 / 125 := by
    have hsq : ‖lshapeShift + lshapeShift‖ ^ 2 = (Real.sqrt 2 / 125) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.add_apply, lshapeShift_apply_zero, lshapeShift_apply_one]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (lshapeShift + lshapeShift), Real.sqrt_nonneg 2]
  have hne : lshapeShift + lshapeShift ≠ 0 := by
    intro h0
    have h0' : (lshapeShift + lshapeShift) 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [lshapeShift_apply_zero] at h0'
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hnorm, hne⟩

/-- **Sharp repair for Erratum 4(b) (`Examples.tex:368, 384`)**: `lshapeExactSol` is harmonic and
continuous on the entire punctured plane $\mathbb{R}^2 \setminus \{-\boldsymbol{\delta}\}$
(excluding $-\boldsymbol{\delta} = (1/250, 1/250)^\top$ rather than $\boldsymbol{\delta}$). -/
theorem harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift :
    InnerProductSpace.HarmonicOnNhd lshapeExactSol
        ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn lshapeExactSol ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hharm : InnerProductSpace.HarmonicOnNhd lshapeExactSol
      ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (z - toComplexLI (-lshapeShift))) ∘ toComplexLI
    have heq : lshapeExactSol = (-(2 * Real.pi) : ℝ) • g := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, g, Function.comp_apply]
      exact lshapeExactSol_eq_planarNewtonianKernel x
    rw [heq]
    have hg : InnerProductSpace.HarmonicOnNhd g
        ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hc : InnerProductSpace.HarmonicOnNhd
          (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (z - toComplexLI (-lshapeShift)))
          ({toComplexLI (-lshapeShift)}ᶜ : Set ℂ) :=
        TauCeti.harmonicOnNhd_planarNewtonianKernel_sub (toComplexLI (-lshapeShift))
      have hpre : toComplexLI ⁻¹' ({toComplexLI (-lshapeShift)}ᶜ : Set ℂ) =
          ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact not_congr toComplexLI.injective.eq_iff
      have hcomp := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff toComplexLI).mpr hc
      rw [hpre] at hcomp
      exact hcomp
    exact hg.const_smul (c := -(2 * Real.pi))
  exact ⟨hharm, hharm.continuousOn⟩

/-- **Counterexample for Erratum 4(b) (`Examples.tex:368, 384`)**: at $\mathbf{x} =
\boldsymbol{\delta}$, `lshapeExactSol` is continuous, differentiable, and harmonic (and the flux
denominator `‖x + lshapeShift‖ ^ 2` is nonzero). -/
theorem lshapeExactSol_smooth_at_lshapeShift :
    ContinuousAt lshapeExactSol lshapeShift ∧
      DifferentiableAt ℝ lshapeExactSol lshapeShift ∧
      InnerProductSpace.HarmonicAt lshapeExactSol lshapeShift ∧
      ‖lshapeShift + lshapeShift‖ ^ 2 ≠ 0 := by
  have hmem : lshapeShift ∈ ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [lshapeShift_apply_zero] at h0
  have hharmOn := harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift.1
  have hnhds : ({-lshapeShift}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 lshapeShift :=
    isOpen_compl_singleton.mem_nhds hmem
  have hcont : ContinuousAt lshapeExactSol lshapeShift :=
    harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift.2.continuousAt hnhds
  have hdiff : DifferentiableAt ℝ lshapeExactSol lshapeShift :=
    (hharmOn.contDiffOn.differentiableOn (by norm_num)).differentiableAt hnhds
  have hne_zero : lshapeShift + lshapeShift ≠ 0 := lshapeShift_mem_third_quadrant.2.2.2
  exact ⟨hcont, hdiff, hharmOn lshapeShift hmem, pow_ne_zero 2 (norm_ne_zero_iff.mpr hne_zero)⟩

/-- True singularity location (`Examples.tex:368, 384`): $\mathbf{x} = -\boldsymbol{\delta} =
(1/250, 1/250)^\top$ lies in the first-quadrant re-entrant exterior $(0, 1)^2$, satisfies
$-\boldsymbol{\delta} + \boldsymbol{\delta} = 0$, and `lshapeExactSol` is discontinuous at
$-\boldsymbol{\delta}$. -/
theorem not_continuousAt_lshapeExactSol_neg_lshapeShift :
    (-lshapeShift) 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ (-lshapeShift) 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (-lshapeShift) + lshapeShift = 0 ∧ ¬ ContinuousAt lshapeExactSol (-lshapeShift) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, neg_add_cancel lshapeShift, ?_⟩
  intro hcont
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let path : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ -lshapeShift + r • e₀
  have hpath_cont : ContinuousAt path 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hpath0 : path 0 = -lshapeShift := by simp [path]
  have hcomp : Tendsto (fun r ↦ lshapeExactSol (path r)) (𝓝 (0 : ℝ))
      (𝓝 (lshapeExactSol (-lshapeShift))) :=
    hcont.tendsto.comp (hpath0 ▸ hpath_cont.tendsto)
  have htend_gt : Tendsto (fun r ↦ lshapeExactSol (path r)) (𝓝[>] (0 : ℝ))
      (𝓝 (lshapeExactSol (-lshapeShift))) :=
    hcomp.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r) (𝓝[>] (0 : ℝ))
      (𝓝 (lshapeExactSol (-lshapeShift))) := by
    refine htend_gt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hnorm_e₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [e₀]
      nlinarith [norm_nonneg e₀]
    have hnorm : ‖path r + lshapeShift‖ = r := by
      have hsum : path r + lshapeShift = r • e₀ := by
        dsimp only [path]; abel
      rw [hsum, norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm_e₀, mul_one]
    rw [lshapeExactSol_apply, hnorm, Real.log_pow, Nat.cast_ofNat]; ring
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog

/-! ### 5. Erratum 5: Quadratic ($p = 2$) Hermite QI Step-Size Factor (`Quadrature.tex:106`) -/

/-- The quadratic ($p = 2$) Hermite quasi-interpolation coefficient literally printed in
`Quadrature.tex:106`, using $(\tau_{j+1} - \tau_j) / 4$ (`(τL - τPrev) / 4`) instead of
$(\tau_{j+2} - \tau_{j+1}) / 4$ (`(τR - τL) / 4`) for $j \in \{-1, \dots, n - 2\}$
(`m = j + 2 ∈ {1, ..., n}`). -/
noncomputable def printedHermiteQuadraticQICoeff (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ)
    (m : Fin (n + 2)) : ℝ :=
  if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
  else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
  else
    let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
    let τPrev := Ξ.expandedKnot m.val
    let τL := Ξ.expandedKnot (m.val + 1)
    let τR := Ξ.expandedKnot (m.val + 2)
    (1 / 2 : ℝ) * (g τL + g τR) - ((τL - τPrev) / 4) * (g' τR - g' τL)

theorem printedHermiteQuadraticQICoeff_def (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) :
    printedHermiteQuadraticQICoeff n a b g g' = fun m : Fin (n + 2) ↦
      if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
      else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
      else
        let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
        let τPrev := Ξ.expandedKnot m.val
        let τL := Ξ.expandedKnot (m.val + 1)
        let τR := Ξ.expandedKnot (m.val + 2)
        (1 / 2 : ℝ) * (g τL + g τR) - ((τL - τPrev) / 4) * (g' τR - g' τL) := by rfl

@[simp, grind =]
theorem printedHermiteQuadraticQICoeff_apply (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ)
    (m : Fin (n + 2)) :
    printedHermiteQuadraticQICoeff n a b g g' m =
      if m.val = 0 then g (Quadrature.uniformBreakpoint n a b 0)
      else if m.val = n + 1 then g (Quadrature.uniformBreakpoint n a b (Fin.last n))
      else
        let Ξ := Quadrature.uniformOpenKnotVector n 2 a b
        let τPrev := Ξ.expandedKnot m.val
        let τL := Ξ.expandedKnot (m.val + 1)
        let τR := Ξ.expandedKnot (m.val + 2)
        (1 / 2 : ℝ) * (g τL + g τR) - ((τL - τPrev) / 4) * (g' τR - g' τL) := by rfl

/-- The quadratic ($p = 2$) Hermite quasi-interpolant formed with the literal printed
coefficients `printedHermiteQuadraticQICoeff` from `Quadrature.tex:106`. -/
noncomputable def printedHermiteQuadraticQI (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + 2), printedHermiteQuadraticQICoeff n a b g g' m *
    BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x

theorem printedHermiteQuadraticQI_def (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) :
    printedHermiteQuadraticQI n a b g g' = fun x ↦
      ∑ m : Fin (n + 2), printedHermiteQuadraticQICoeff n a b g g' m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x := by rfl

@[simp, grind =]
theorem printedHermiteQuadraticQI_apply (n : ℕ) (a b : ℝ) (g g' : ℝ → ℝ) (x : ℝ) :
    printedHermiteQuadraticQI n a b g g' x =
      ∑ m : Fin (n + 2), printedHermiteQuadraticQICoeff n a b g g' m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n 2 a b) m.val x := by rfl

private lemma expandedKnot_uniformOpenKnotVector_two_two (q : ℕ) (hq : q ≤ 6) :
    (Quadrature.uniformOpenKnotVector 2 2 0 1).expandedKnot q =
      if q ≤ 2 then 0 else if q = 3 then 1 / 2 else 1 := by
  rw [Quadrature.expandedKnot_uniformOpenKnotVector (by decide)]
  interval_cases q <;> norm_num

/-- **Coefficient counterexample for Erratum 5 (`Quadrature.tex:106`)**: for `n = 2` on `[0, 1]`
and $g(t) = t^2$, the boundary-adjacent index $j = -1$ (`m = 1`) has $\tau_0 - \tau_{-1} = 0$,
yielding printed coefficient `1 / 8 ≠ 0`, whereas the true de Boor–Fix coefficient
`hermiteQuadraticQICoeff` equals `0`. -/
theorem printedHermiteQuadraticQICoeff_neg_one_ne :
    printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨1, by decide⟩ = 1 / 8 ∧
      hermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨1, by decide⟩ = 0 ∧
      printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨1, by decide⟩ ≠
        hermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨1, by decide⟩ := by
  have hk1 := expandedKnot_uniformOpenKnotVector_two_two 1 (by decide)
  have hk2 := expandedKnot_uniformOpenKnotVector_two_two 2 (by decide)
  have hk3 := expandedKnot_uniformOpenKnotVector_two_two 3 (by decide)
  norm_num at hk1 hk2 hk3
  have hp : printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
      ⟨1, by decide⟩ = 1 / 8 := by
    rw [printedHermiteQuadraticQICoeff_apply]
    norm_num [hk1, hk2, hk3]
  have hr : hermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
      ⟨1, by decide⟩ = 0 := by
    rw [hermiteQuadraticQICoeff_apply]
    norm_num [hk2, hk3]
  exact ⟨hp, hr, by rw [hp, hr]; norm_num⟩

/-- **Counterexample and sharp repair for Erratum 5 (`Quadrature.tex:106`)**: for `n = 2` on
`[0, 1]` and $g(t) = t^2$, the literal printed `Quadrature.tex:106` operator fails quadratic
polynomial reproduction at $x = 1 / 2$ (`5 / 16 ≠ 1 / 4`), whereas `hermiteQuadraticQI` reproduces
$x^2$ everywhere on $[0, 1]$ (`QuasiInterpQuadrature.hermiteQuadraticQI_eval_poly`). -/
theorem printedHermiteQuadraticQI_two_sq_ne :
    printedHermiteQuadraticQI 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (1 / 2) = 5 / 16 ∧
      printedHermiteQuadraticQI 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (1 / 2) ≠
        (1 / 2 : ℝ) ^ 2 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        hermiteQuadraticQI 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) x = x ^ 2 := by
  set Ξ := Quadrature.uniformOpenKnotVector 2 2 0 1
  have hΞ : Ξ.IsClampedGrid := Quadrature.isClampedGrid_uniformOpenKnotVector zero_lt_one
  have hk : ∀ q ≤ 6, Ξ.expandedKnot q = if q ≤ 2 then 0 else if q = 3 then 1 / 2 else 1 :=
    expandedKnot_uniformOpenKnotVector_two_two
  have hk0 : Ξ.expandedKnot 0 = 0 := by simpa using hk 0 (by decide)
  have hk1 : Ξ.expandedKnot 1 = 0 := by simpa using hk 1 (by decide)
  have hk2 : Ξ.expandedKnot 2 = 0 := by simpa using hk 2 (by decide)
  have hk3 : Ξ.expandedKnot 3 = 1 / 2 := by simpa using hk 3 (by decide)
  have hk4 : Ξ.expandedKnot 4 = 1 := by simpa using hk 4 (by decide)
  have hk5 : Ξ.expandedKnot 5 = 1 := by simpa using hk 5 (by decide)
  have hk6 : Ξ.expandedKnot 6 = 1 := by simpa using hk 6 (by decide)
  have hlt : (1 / 2 : ℝ) < Ξ.lastKnot := by
    rw [Quadrature.lastKnot_uniformOpenKnotVector]; norm_num
  have hb0 : BSpline.clampedBasisFun Ξ 0 (1 / 2) = 0 := by
    rw [BSpline.clampedBasisFun_eq_basis_of_lt hΞ 0 hlt, Quadrature.uniformOpenKnotVector_degree]
    simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, hk0, hk1, hk2, hk3]
    norm_num
  have hb1 : BSpline.clampedBasisFun Ξ 1 (1 / 2) = 1 / 2 := by
    rw [BSpline.clampedBasisFun_eq_basis_of_lt hΞ 1 hlt, Quadrature.uniformOpenKnotVector_degree]
    simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, hk1, hk2, hk3, hk4]
    norm_num
  have hb2 : BSpline.clampedBasisFun Ξ 2 (1 / 2) = 1 / 2 := by
    rw [BSpline.clampedBasisFun_eq_basis_of_lt hΞ 2 hlt, Quadrature.uniformOpenKnotVector_degree]
    simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, hk2, hk3, hk4, hk5]
    norm_num
  have hb3 : BSpline.clampedBasisFun Ξ 3 (1 / 2) = 0 := by
    rw [BSpline.clampedBasisFun_eq_basis_of_lt hΞ 3 hlt, Quadrature.uniformOpenKnotVector_degree]
    simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, hk3, hk4, hk5, hk6]
    norm_num
  have hc0 : printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
      ⟨0, by decide⟩ = 0 := by
    rw [printedHermiteQuadraticQICoeff_apply]
    simp [Quadrature.uniformBreakpoint_apply]
  have hc1 := printedHermiteQuadraticQICoeff_neg_one_ne.1
  have hc2 : printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
      ⟨2, by decide⟩ = 1 / 2 := by
    rw [printedHermiteQuadraticQICoeff_apply]
    dsimp only [Ξ] at hk2 hk3 hk4
    norm_num [hk2, hk3, hk4]
  have hc3 : printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
      ⟨3, by decide⟩ = 1 := by
    rw [printedHermiteQuadraticQICoeff_apply]
    simp [Quadrature.uniformBreakpoint_apply]
  have heval :
      printedHermiteQuadraticQI 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (1 / 2) = 5 / 16 := by
    rw [printedHermiteQuadraticQI_apply, Fin.sum_univ_four]
    change printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨0, by decide⟩ *
          BSpline.clampedBasisFun Ξ 0 (1 / 2) +
        printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨1, by decide⟩ *
          BSpline.clampedBasisFun Ξ 1 (1 / 2) +
        printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨2, by decide⟩ *
          BSpline.clampedBasisFun Ξ 2 (1 / 2) +
        printedHermiteQuadraticQICoeff 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) ⟨3, by decide⟩ *
          BSpline.clampedBasisFun Ξ 3 (1 / 2) = 5 / 16
    rw [hc0, hc1, hc2, hc3, hb0, hb1, hb2, hb3]
    norm_num
  have hrep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      hermiteQuadraticQI 2 0 1 (fun t ↦ t ^ 2) (fun t ↦ 2 * t) x = x ^ 2 := fun x hx ↦ by
    have hP : ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by simp
    have h := hermiteQuadraticQI_eval_poly (n := 2) (by decide) zero_lt_one hP hx
    have hder : (Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℝ)) = 2 * Polynomial.X := by
      simp; ring
    simpa [hder] using h
  exact ⟨heval, by rw [heval]; norm_num, hrep⟩

/-! ### 6. Erratum 6: Spline Space Dimension `n + p` & RHS Pullback (`Quadrature.tex:123–189`) -/

/-- **Dimension discrepancy for `Quadrature.tex:123, 137, 168`**: on the uniform open knot vector
`Quadrature.uniformOpenKnotVector n p a b` (`1 ≤ n`, `a < b`) with `n + 2 * p + 1` total knots
(`Quadrature.tex:92`), the spline space $S_{\boldsymbol{\tau}}$ has dimension `n + p`
(`≠ n + p + 1`). -/
theorem uniformOpenKnotVector_numBasis_eq_and_ne_succ {n p : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) :
    let Ξ := Quadrature.uniformOpenKnotVector n p a b
    Ξ.totalKnots = n + 2 * p + 1 ∧
      Ξ.numBasis = n + p ∧
      Ξ.numBasis ≠ n + p + 1 ∧
      Module.finrank ℝ (BSpline.splineSpace Ξ) = n + p ∧
      Module.finrank ℝ (BSpline.splineSpace Ξ) ≠ n + p + 1 := by
  intro Ξ
  have htot := Quadrature.totalKnots_uniformOpenKnotVector hn p a b
  have hnum := Quadrature.numBasis_uniformOpenKnotVector hn p a b
  have hfr : Module.finrank ℝ (BSpline.splineSpace Ξ) = n + p :=
    (BSpline.finrank_splineSpace (Quadrature.isClampedGrid_uniformOpenKnotVector hab)).trans hnum
  refine ⟨htot, hnum, by dsimp only [Ξ]; rw [hnum]; omega, hfr, ?_⟩
  rw [hfr]; omega

/-- **Pullback identity for the indirect RHS vector (`Igabem.tex:58` vs `Quadrature.tex:189`)**:
for a physical Dirichlet datum $u_D : \mathbb{R}^2 \to \mathbb{R}$, the Galerkin RHS entry
`igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω (uD ∘ F) i` equals the parametric integral
$\int_a^b B_i^{\mathcal{H}}(s)\,J(s)\,(u_D \circ \mathbf{F})(s)\,ds$, matching `rhsIndirectQuad`
with $g = J \cdot (u_D \circ \mathbf{F})$ rather than $u_D \circ \mathbf{F}^{-1}$. -/
theorem igaRhsIndirectVec_pullback_eq
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (uD : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω (uD ∘ F) i =
      ∫ s in a..b, BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        (BoundaryElement.curveSpeed FDeriv s * (uD ∘ F) s) := by
  rw [igaRhsIndirectVec_apply, BoundaryElement.boundaryL2Inner_def]
  refine intervalIntegral.integral_congr fun s _ ↦ by
    dsimp only [Function.comp_apply]
    rw [BoundaryElement.curveSpeed_def]; ring

/-- **Pullback vs inverse counterexample (`Quadrature.tex:189` vs `Igabem.tex:58`)**: on the slit
parametrization `F := slitLinearCurve` ($s \in [0, 1] \mapsto (2s - 1, 0)$ onto `slitArcSet`) with
inverse `Finv x = (x 0 + 1) / 2` and physical datum $u_D(x) = x_0$, pulling back along `F` gives
$J(0)(u_D \circ \mathbf{F})(0) = -2$ and $\int_0^1 J(s)(u_D \circ \mathbf{F})(s)\,ds = 0$, whereas
applying `Finv` gives $1 \ne -2$ at $s = 0$ and $3 / 2 \ne 0$ over $[0, 1]$. -/
theorem slit_pullback_vs_inverse_ne :
    let F := slitLinearCurve
    let FDeriv := slitLinearDeriv
    let Finv : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 + 1) / 2
    let uD : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    (∀ s : ℝ, Finv (F s) = s) ∧
      (∀ x ∈ slitArcSet, F (Finv x) = x) ∧
      (BoundaryElement.curveSpeed FDeriv 0 * uD (F 0) = -2 ∧
        BoundaryElement.curveSpeed FDeriv 0 * Finv (BoundaryElement.slitSegmentCurve 0) = 1 ∧
        BoundaryElement.curveSpeed FDeriv 0 * uD (F 0) ≠
          BoundaryElement.curveSpeed FDeriv 0 * Finv (BoundaryElement.slitSegmentCurve 0)) ∧
      ((∫ s in (0 : ℝ)..1, BoundaryElement.curveSpeed FDeriv s * (uD ∘ F) s) = 0 ∧
        (∫ s in (0 : ℝ)..1, BoundaryElement.curveSpeed FDeriv s *
          Finv (BoundaryElement.slitSegmentCurve s)) = 3 / 2 ∧
        (∫ s in (0 : ℝ)..1, BoundaryElement.curveSpeed FDeriv s * (uD ∘ F) s) ≠
          (∫ s in (0 : ℝ)..1, BoundaryElement.curveSpeed FDeriv s *
            Finv (BoundaryElement.slitSegmentCurve s))) := by
  intro F FDeriv Finv uD
  have hleft : ∀ s : ℝ, Finv (F s) = s := fun s ↦ by
    dsimp [Finv, F]; simp only [slitLinearCurve_apply_zero]; ring
  have hright : ∀ x ∈ slitArcSet, F (Finv x) = x := fun x hx ↦ by
    rw [mem_slitArcSet_iff] at hx
    ext i
    fin_cases i
    · dsimp [F, Finv]; rw [slitLinearCurve_apply_zero]; ring
    · dsimp [F]; rw [slitLinearCurve_apply_one]; exact hx.2.symm
  have hspeed : ∀ s : ℝ, BoundaryElement.curveSpeed FDeriv s = 2 := fun s ↦ by
    simpa [FDeriv] using curveSpeed_slitLinearDeriv s
  have hpt1 : BoundaryElement.curveSpeed FDeriv 0 * uD (F 0) = -2 := by
    rw [hspeed 0]; dsimp [uD, F]; norm_num [slitLinearCurve_apply_zero]
  have hpt2 : BoundaryElement.curveSpeed FDeriv 0 * Finv (BoundaryElement.slitSegmentCurve 0) =
      1 := by
    rw [hspeed 0]; dsimp [Finv]; norm_num [BoundaryElement.slitSegmentCurve_apply_zero]
  have hint1 : (∫ s in (0 : ℝ)..1, BoundaryElement.curveSpeed FDeriv s * (uD ∘ F) s) = 0 := by
    have heq : (fun s : ℝ ↦ BoundaryElement.curveSpeed FDeriv s * (uD ∘ F) s) =
        fun s : ℝ ↦ 4 * s - 2 := funext fun s ↦ by
      rw [hspeed s]; dsimp [uD, F]; rw [slitLinearCurve_apply_zero]; ring
    rw [heq, intervalIntegral.integral_sub (f := fun s : ℝ ↦ 4 * s) (g := fun _ : ℝ ↦ (2 : ℝ))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  have hint2 : (∫ s in (0 : ℝ)..1,
      BoundaryElement.curveSpeed FDeriv s * Finv (BoundaryElement.slitSegmentCurve s)) =
      3 / 2 := by
    have heq : (fun s : ℝ ↦
        BoundaryElement.curveSpeed FDeriv s * Finv (BoundaryElement.slitSegmentCurve s)) =
        fun s : ℝ ↦ s + 1 := funext fun s ↦ by
      rw [hspeed s]; dsimp [Finv]; ring
    rw [heq, intervalIntegral.integral_add (f := fun s : ℝ ↦ s) (g := fun _ : ℝ ↦ (1 : ℝ))
      (continuous_id.intervalIntegrable 0 1) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  exact ⟨hleft, hright, ⟨hpt1, hpt2, by rw [hpt1, hpt2]; norm_num⟩,
    ⟨hint1, hint2, by rw [hint1, hint2]; norm_num⟩⟩

/-! ### 7. Erratum 7: Unqualified Even-`p` Superconvergence Remark (`Quadrature.tex:350–352`) -/

/-- **Counterexample to the unqualified `\eqref{Q2}` order upgrade (`Quadrature.tex:350–352`)**:
for even $p = 2, n = 2$ on $[0, 1]$, the nonsymmetric clamped left-boundary quadratic B-spline
$B(t) = (1 - t)^2$ yields nonzero quadrature error `1 / 120` on $t \mapsto (t - 1/2)^3$ (`deg = 3`).
-/
theorem quadrature_even_superconv_q2_counterexample :
    let Ξ_B := Quadrature.uniformOpenKnotVector 1 2 0 1
    let Ξ_prod := bsplineProductKnotVector 2 2 0 1 Ξ_B
    let B := BSpline.clampedBasisFun Ξ_B 0
    regularQuadError 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) = 1 / 120 ∧
      regularQuadError 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) ≠ 0 :=
  boundary_regularQuadError_two_two_cube_ne_zero

/-- **Counterexample to the unqualified `\eqref{Q3}` order upgrade (`Quadrature.tex:350–352`)**:
even with symmetric $B \equiv 1$ (`d = 0`), $p = 2, n = 2$, placing $s = 0$ at an endpoint gives
`-1 / 48 ≠ 0` on $[0, 1]$ and exact `-h ^ 4 / 48 = Θ(h^{p+2})` scaling for every $h > 0$. -/
theorem quadrature_even_superconv_q3_endpoint_counterexample :
    (let Ξ_B := Quadrature.uniformOpenKnotVector 1 0 0 1
     let Ξ_prod := bsplineProductKnotVector 2 2 0 1 Ξ_B
     let B := BSpline.clampedBasisFun Ξ_B 0
     singularQuadError false 0 1 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) 0 = -1 / 48 ∧
       singularQuadError false 0 1 2 2 0 1 Ξ_prod B (fun t ↦ (t - 1 / 2) ^ 3) 0 ≠ 0) ∧
    (∀ {h : ℝ}, 0 < h →
      let Ξ_B := Quadrature.uniformOpenKnotVector 1 0 0 h
      let Ξ_prod := bsplineProductKnotVector 2 2 0 h Ξ_B
      let B := BSpline.clampedBasisFun Ξ_B 0
      singularQuadError false 0 h 2 2 0 h Ξ_prod B (fun t ↦ (t - h / 2) ^ 3) 0 = -h ^ 4 / 48 ∧
        singularQuadError false 0 h 2 2 0 h Ξ_prod B (fun t ↦ (t - h / 2) ^ 3) 0 ≠ 0) :=
  ⟨singularQuadError_open_zero_one_cube_ne_zero,
   fun hh ↦ singularQuadError_open_endpoint_scaling hh⟩

/-- **Sharp repair for `\eqref{Q2}` in Erratum 7 (`Quadrature.tex:350–352`)**: for `Even p`
and any reflection-symmetric interior uniform hierarchical B-spline `d + i`, `regularQuadError`
achieves upgraded $O(h_{\ell_i}^{p+3})$ accuracy for $g \in C^{p+2}$. -/
theorem regularQuadError_even_of_symm_repaired {k₀ : ℕ → ℝ} {d m₀ n p : ℕ} (hp : Even p)
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1)),
      ‖iteratedDerivWithin (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))) t‖ ≤ B_g) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ (d + i)
    let c₂ := kℓ (2 * d + i + 1)
    let Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ (d + i)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
    let B := localHierarchicalSpline k₀ d m₀ ℓ (d + i)
    let h := dyadicCellSize h₀ ℓ
    let C_even := (1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
      |Quadrature.splineQuasiInterpMatrix n p r m|) * (d + 1 : ℝ) ^ (p + 2) /
      (((p + 1).factorial : ℕ) : ℝ)
    |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤ C_even * h ^ (p + 3) * B_g :=
  abs_regularQuadError_le_of_even_of_symm hp hn hpn hk₀ hh₀ hunif hi hg hBg

/-- **Sharp repair for `\eqref{Q3}` in Erratum 7 (`Quadrature.tex:350–352`)**: for `Even p`,
`h_ℓ ≤ 1 / 2`, any symmetric interior uniform hierarchical B-spline `d + i`, and symmetric source
point `s = (c₁ + c₂)/2`, `singularQuadError` achieves upgraded
$O(h_{\ell_i}^{p+3}|\log h_{\ell_i}|)$ accuracy for $g \in C^{p+2}$. -/
theorem singularQuadError_even_midpoint_of_symm_repaired (isClosed : Bool) {k₀ : ℕ → ℝ}
    {d m₀ n p : ℕ} (hp : Even p) (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    (hh_small : dyadicCellSize h₀ ℓ ≤ 1 / 2)
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1)),
      ‖iteratedDerivWithin (p + 2) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (d + i))
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (2 * d + i + 1))) t‖ ≤ B_g) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ (d + i)
    let c₂ := kℓ (2 * d + i + 1)
    let Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ (d + i)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
    let B := localHierarchicalSpline k₀ d m₀ ℓ (d + i)
    let h := dyadicCellSize h₀ ℓ
    let C_even_sing :=
      ((1 + ∑ m : Fin (n + p), ∑ r : Fin (n + 1),
        |Quadrature.splineQuasiInterpMatrix n p r m|) * (d + 1 : ℝ) ^ (p + 2) /
        (((p + 1).factorial : ℕ) : ℝ)) *
      (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a)))
    |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g ((c₁ + c₂) / 2)| ≤
      C_even_sing * h ^ (p + 3) * |Real.log h| * B_g :=
  abs_singularQuadError_le_midpoint_of_even_of_symm isClosed hp hn hpn hk₀ hh₀ hunif hi
    hh_small hg hBg

end Papers.arxiv_1807_03563
