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

public import PaperLib.NumericalAnalysis.Approximation.HierarchicalSpline
public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.Closure
public import PaperLib.NumericalAnalysis.BoundaryElement.LinearDoerflerMarking
public import PaperLib.NumericalAnalysis.BoundaryElement.SingleLayerPotential
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Adaptive Hierarchical IgA-BEM (`arXiv:1807.03563v1`)

Foundational definitions and canonical bridges for Sections 2 and 3.1–3.2 of Falini, Giannelli,
Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with hierarchical B-splines based on
quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`):

1. **Section 2 (`BIE.tex`)**:
   * Exterior open-arc and interior bounded-domain Dirichlet Laplace boundary value problems
     (`IsExteriorArcDirichletSolution`, `IsInteriorDirichletSolution`, `\eqref{BVPsegment}`,
     `\eqref{BVP_esse}`) on `InnerProductSpace.HarmonicOnNhd`.
   * Planar logarithmic kernel $U(x, y) = \log\|x - y\|_2$ (`logKernel`), its outward normal
     derivative $\frac{\partial U}{\partial n_y}(x, y) = \frac{\langle y - x, n_y \rangle}
     {\|x - y\|_2^2}$ (`normalDerivLogKernel`), and exact bridges to
     `BoundaryElement.singleLayerKernel` and `BoundaryElement.doubleLayerKernel`.
   * Interior Green representation potential (`greenRepresentationParam`, `\eqref{repformula}`),
     double-layer boundary operator (`doubleLayerPotentialParam`), indirect and direct Symm
     boundary integral equation right-hand sides (`symmRhsIndirect`, `symmRhsDirect`,
     `\eqref{prima_BIE}`, `\eqref{seconda_BIE}`, `\eqref{Symmeq}`), and the weak variational
     bilinear form $\mathcal{A}$ and linear functional $\mathcal{F}$ (`symmBilinearForm`,
     `symmLinearForm`, `\eqref{weakpb}`).
2. **Sections 3.1–3.2 (`Cagd.tex`, `Hierarchical.tex`)**:
   * Spline dimension identity $N = d + 1 + \sum_{i=2}^{L-1} m_i$ on open knot vectors
     (`numBasis_eq_degree_add_one_add_sum_interior`), parametric planar B-spline curves in B-form
     $\mathbf{F}(s) = \sum_i \mathbf{d}_i B_{i,d}(s)$ (`bsplineCurve`, `clampedBsplineCurve`),
     affine invariance (`bsplineCurve_affine`), strong convex hull
     (`clampedBsplineCurve_mem_convexHull_active`), first and last control-point interpolation
     (`clampedBsplineCurve_firstKnot`, `clampedBsplineCurve_lastKnot`), and periodic closed-curve
     endpoint compatibility (`bsplineCurve_periodic_endpoints`).
   * Dyadic hierarchical spline space definitions, uniform-level cell size $h_\ell = h_0 / 2^\ell$
     (`dyadicCellSize`), cardinal dilation-translation representation
     (`hierarchicalBasis_uniform_interior_eq_cardinal`), and lifted physical hierarchical basis
     functions $B_i^{\mathcal{H}} \circ \mathbf{F}^{-1}$ (`liftedHierarchicalBasis`).

## Main declarations

* `Papers.«arxiv-1807.03563».IsExteriorArcDirichletSolution`,
  `Papers.«arxiv-1807.03563».IsInteriorDirichletSolution`
* `Papers.«arxiv-1807.03563».logKernel`, `Papers.«arxiv-1807.03563».normalDerivLogKernel`
* `Papers.«arxiv-1807.03563».doubleLayerPotentialParam`,
  `Papers.«arxiv-1807.03563».greenRepresentationParam`
* `Papers.«arxiv-1807.03563».symmRhsIndirect`, `Papers.«arxiv-1807.03563».symmRhsDirect`,
  `Papers.«arxiv-1807.03563».symmBilinearForm`, `Papers.«arxiv-1807.03563».symmLinearForm`
* `Papers.«arxiv-1807.03563».bsplineCurve`, `Papers.«arxiv-1807.03563».clampedBsplineCurve`,
  `Papers.«arxiv-1807.03563».numBasis_eq_degree_add_one_add_sum_interior`,
  `Papers.«arxiv-1807.03563».bsplineCurve_affine`,
  `Papers.«arxiv-1807.03563».clampedBsplineCurve_mem_convexHull_active`,
  `Papers.«arxiv-1807.03563».clampedBsplineCurve_firstKnot`,
  `Papers.«arxiv-1807.03563».clampedBsplineCurve_lastKnot`,
  `Papers.«arxiv-1807.03563».bsplineCurve_periodic_endpoints`
* `Papers.«arxiv-1807.03563».dyadicCellSize`,
  `Papers.«arxiv-1807.03563».hierarchicalBasis_uniform_interior_eq_cardinal`,
  `Papers.«arxiv-1807.03563».liftedHierarchicalBasis`

## Source correspondence

* `BIE.tex` (`arXiv:1807.03563v1`, lines 14–90):
  `\eqref{BVPsegment}`, `\eqref{BVP_esse}`, `\eqref{repformula}`, `\eqref{prima_BIE}`,
  `\eqref{seconda_BIE}`, `\eqref{Symmeq}`, `\eqref{weakpb}`.
* `Cagd.tex` (`arXiv:1807.03563v1`, lines 5–62):
  `\eqref{thetadef}`, B-spline recursion, B-form curve, affine invariance, strong convex hull,
  open and periodic knot vectors.
* `Hierarchical.tex` (`arXiv:1807.03563v1`, lines 20–76):
  nested subdomains $\hat{\Gamma}^\ell$, active hierarchical mesh $\hat{\mathcal{Q}}$,
  hierarchical basis $\mathcal{H}$, cardinal scaling, and dyadic cell spacing $h_\ell$.
-/

public section

open Finset MeasureTheory
open scoped BigOperators Interval Real

namespace Papers.arxiv_1807_03563

/-! ### 1. Planar Logarithmic Kernel and Boundary Integral Formulation (`BIE.tex`) -/

/-- Classical solution of the exterior open-arc Dirichlet Laplace boundary value problem
`\eqref{BVPsegment}` (`BIE.tex:16–23`; adopting global continuity and exterior harmonicity
rather than $L^2(\mathbb{R}^2)$ membership so logarithmic crack potentials qualify):
$\Delta u = 0$ in $\Omega = \mathbb{R}^2 \setminus \Gamma$, continuous on $\mathbb{R}^2$, with
$u = u_D$ on $\Gamma$. -/
def IsExteriorArcDirichletSolution
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u Γᶜ ∧ Continuous u ∧ Set.EqOn u uD Γ

theorem isExteriorArcDirichletSolution_def
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsExteriorArcDirichletSolution Γ u uD =
      (InnerProductSpace.HarmonicOnNhd u Γᶜ ∧ Continuous u ∧ Set.EqOn u uD Γ) := by rfl

@[simp, grind =]
theorem isExteriorArcDirichletSolution_iff
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsExteriorArcDirichletSolution Γ u uD ↔
      InnerProductSpace.HarmonicOnNhd u Γᶜ ∧ Continuous u ∧ Set.EqOn u uD Γ := Iff.rfl

/-- Classical solution of the interior Dirichlet Laplace boundary value problem `\eqref{BVP_esse}`
(`BIE.tex:28–33`): $\Delta u = 0$ in $\Omega$, continuous on $\Omega \cup \Gamma$, with $u = u_D$
on $\Gamma$. -/
def IsInteriorDirichletSolution
    (Ω Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u Ω ∧ ContinuousOn u (Ω ∪ Γ) ∧ Set.EqOn u uD Γ

theorem isInteriorDirichletSolution_def
    (Ω Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsInteriorDirichletSolution Ω Γ u uD =
      (InnerProductSpace.HarmonicOnNhd u Ω ∧ ContinuousOn u (Ω ∪ Γ) ∧ Set.EqOn u uD Γ) := by rfl

@[simp, grind =]
theorem isInteriorDirichletSolution_iff
    (Ω Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (u uD : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsInteriorDirichletSolution Ω Γ u uD ↔
      InnerProductSpace.HarmonicOnNhd u Ω ∧ ContinuousOn u (Ω ∪ Γ) ∧ Set.EqOn u uD Γ := Iff.rfl

/-- Logarithmic kernel $U(x, y) := \log\|x - y\|_2$ (`BIE.tex:47`), with totalized value `0` on the
diagonal $x = y$ (`Real.log 0 = 0`). -/
noncomputable def logKernel (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log ‖x - y‖

theorem logKernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    logKernel x y = Real.log ‖x - y‖ := by rfl

@[simp, grind =]
theorem logKernel_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    logKernel x y = Real.log ‖x - y‖ := by rfl

theorem logKernel_self (x : EuclideanSpace ℝ (Fin 2)) : logKernel x x = 0 := by
  simp

theorem logKernel_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    logKernel x y = logKernel y x := by
  rw [logKernel_def, logKernel_def, norm_sub_rev]

/-- Fundamental solution identity $-\frac{1}{2\pi} U(x, y) = G(x, y)$ connecting `logKernel` to
`BoundaryElement.singleLayerKernel` (`BIE.tex:45–47`). -/
theorem neg_one_div_two_pi_mul_logKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    -(1 / (2 * Real.pi)) * logKernel x y = BoundaryElement.singleLayerKernel x y := by
  rw [logKernel_def, BoundaryElement.singleLayerKernel_def]

/-- Outward normal derivative $\frac{\partial U}{\partial n_y}(x, y) =
\frac{\langle y - x, n_y \rangle}{\|x - y\|_2^2}$ of $y \mapsto \log\|x - y\|_2$ (`BIE.tex:41,64`),
assigned `0` on the diagonal $x = y$. -/
noncomputable def normalDerivLogKernel (x y ny : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (y - x) ny / ‖x - y‖ ^ 2

theorem normalDerivLogKernel_def (x y ny : EuclideanSpace ℝ (Fin 2)) :
    normalDerivLogKernel x y ny = inner ℝ (y - x) ny / ‖x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem normalDerivLogKernel_apply (x y ny : EuclideanSpace ℝ (Fin 2)) :
    normalDerivLogKernel x y ny = inner ℝ (y - x) ny / ‖x - y‖ ^ 2 := by rfl

theorem normalDerivLogKernel_self (x ny : EuclideanSpace ℝ (Fin 2)) :
    normalDerivLogKernel x x ny = 0 := by
  simp

/-- Exact relation $\frac{1}{2\pi}\frac{\partial U}{\partial n_y}(x, y) =
-K(x, y, n_y)$ with `BoundaryElement.doubleLayerKernel` (`BIE.tex:40–42`). -/
theorem one_div_two_pi_mul_normalDerivLogKernel (x y ny : EuclideanSpace ℝ (Fin 2)) :
    (1 / (2 * Real.pi)) * normalDerivLogKernel x y ny =
      -BoundaryElement.doubleLayerKernel x y ny := by
  rw [normalDerivLogKernel_def, BoundaryElement.doubleLayerKernel_def, ← neg_sub x y,
    inner_neg_left, neg_div]
  ring

/-- Fréchet directional derivative verification: for $x \ne y$, `normalDerivLogKernel x y ny` is
the directional derivative of $w \mapsto \log\|x - w\|_2$ at $y$ along $n_y$. -/
theorem hasFDerivAt_logKernel_right {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasFDerivAt (fun w ↦ logKernel x w)
      ((‖x - y‖ ^ 2)⁻¹ • innerSL ℝ (y - x)) y := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hnorm : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hdiff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
    (hasFDerivAt_id y).sub_const x
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x)) y := by
    have hinner := hdiff.inner ℝ hdiff
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (w - x) (w - x)) =
        fun w ↦ ‖w - x‖ ^ 2 := by
      ext w; exact real_inner_self_eq_norm_sq (w - x)
    rw [heq] at hinner
    refine hinner.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
      real_inner_comm v (y - x), smul_eq_mul]
    ring
  have hlog : (fun w ↦ logKernel x w) =
      fun w ↦ (1 / 2 : ℝ) * Real.log (‖w - x‖ ^ 2) := by
    ext w
    by_cases hw : w = x
    · subst hw; simp
    · have hwn : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      rw [logKernel_def, norm_sub_rev, Real.log_pow, Nat.cast_ofNat]
      ring
  rw [hlog]
  have hcomp := (Real.hasDerivAt_log (sq_pos_of_ne_zero hnorm).ne').comp_hasFDerivAt y hsq
  have hmul : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.log (‖w - x‖ ^ 2)) _ y :=
    hcomp.const_mul (1 / 2 : ℝ)
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, norm_sub_rev]
  field_simp [hnorm]

/-- Directional derivative evaluation of `hasFDerivAt_logKernel_right` along `ny`. -/
theorem hasFDerivAt_logKernel_right_apply {x y : EuclideanSpace ℝ (Fin 2)}
    (ny : EuclideanSpace ℝ (Fin 2)) :
    ((‖x - y‖ ^ 2)⁻¹ • innerSL ℝ (y - x)) ny = normalDerivLogKernel x y ny := by
  rw [normalDerivLogKernel_def, smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

/-- Parametrized double-layer boundary integral operator
$(W u_D)(x) := \frac{1}{2\pi}\int_a^b \frac{\partial U}{\partial n_y}(x, F(t)) u_D(t) \|F'(t)\|\,dt$
appearing in `\eqref{repformula}` and `\eqref{seconda_BIE}` (`BIE.tex:40–42, 63–65`). -/
noncomputable def doubleLayerPotentialParam
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in a..b,
      normalDerivLogKernel x (F t) (BoundaryElement.outerUnitNormalParam FDeriv t) *
        uD t * BoundaryElement.curveSpeed FDeriv t

theorem doubleLayerPotentialParam_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPotentialParam F FDeriv a b uD x =
      (1 / (2 * Real.pi)) *
        ∫ t in a..b,
          normalDerivLogKernel x (F t) (BoundaryElement.outerUnitNormalParam FDeriv t) *
            uD t * BoundaryElement.curveSpeed FDeriv t := by rfl

@[simp, grind =]
theorem doubleLayerPotentialParam_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPotentialParam F FDeriv a b uD x =
      (1 / (2 * Real.pi)) *
        ∫ t in a..b,
          normalDerivLogKernel x (F t) (BoundaryElement.outerUnitNormalParam FDeriv t) *
            uD t * BoundaryElement.curveSpeed FDeriv t := by rfl

/-- Interior Green representation formula `\eqref{repformula}` (`BIE.tex:38–43`):
$u(x) = (V\phi)(x) + (W u_D)(x)$ for $x \in \Omega$. -/
noncomputable def greenRepresentationParam
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  BoundaryElement.singleLayerPotentialParam F FDeriv a b φ x +
    doubleLayerPotentialParam F FDeriv a b uD x

theorem greenRepresentationParam_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    greenRepresentationParam F FDeriv a b φ uD x =
      BoundaryElement.singleLayerPotentialParam F FDeriv a b φ x +
        doubleLayerPotentialParam F FDeriv a b uD x := by rfl

@[simp, grind =]
theorem greenRepresentationParam_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ uD : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    greenRepresentationParam F FDeriv a b φ uD x =
      BoundaryElement.singleLayerPotentialParam F FDeriv a b φ x +
        doubleLayerPotentialParam F FDeriv a b uD x := by rfl

/-- Right-hand side $f(s) = u_D(s)$ of Symm's equation `\eqref{Symmeq}` in the indirect exterior
formulation `\eqref{prima_BIE}` (`BIE.tex:53–56, 76`), expressed in parametric coordinates
$u_D = u_{D,\mathrm{phys}} \circ F$. -/
def symmRhsIndirect (uD : ℝ → ℝ) (s : ℝ) : ℝ := uD s

theorem symmRhsIndirect_def (uD : ℝ → ℝ) (s : ℝ) : symmRhsIndirect uD s = uD s := by rfl

@[simp, grind =]
theorem symmRhsIndirect_apply (uD : ℝ → ℝ) (s : ℝ) : symmRhsIndirect uD s = uD s := by rfl

/-- Right-hand side $f(s) = \frac{1}{2} u_D(s) - (W u_D)(F(s))$ of Symm's equation `\eqref{Symmeq}`
in the direct interior formulation `\eqref{seconda_BIE}` (`BIE.tex:60–66, 76`). -/
noncomputable def symmRhsDirect
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * uD s - doubleLayerPotentialParam F FDeriv a b uD (F s)

theorem symmRhsDirect_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ) (s : ℝ) :
    symmRhsDirect F FDeriv a b uD s =
      (1 / 2 : ℝ) * uD s - doubleLayerPotentialParam F FDeriv a b uD (F s) := by rfl

@[simp, grind =]
theorem symmRhsDirect_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (uD : ℝ → ℝ) (s : ℝ) :
    symmRhsDirect F FDeriv a b uD s =
      (1 / 2 : ℝ) * uD s - doubleLayerPotentialParam F FDeriv a b uD (F s) := by rfl

/-- Symm's variational bilinear form $\mathcal{A}(\phi, \psi) := \int_\Gamma \psi(x)(V\phi)(x)\,
d\gamma_x$ (`BIE.tex:83,87`), matching `BoundaryElement.singleLayerFormParam`. -/
noncomputable def symmBilinearForm
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ ψ : ℝ → ℝ) : ℝ :=
  BoundaryElement.singleLayerFormParam F FDeriv a b φ ψ

theorem symmBilinearForm_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ ψ : ℝ → ℝ) :
    symmBilinearForm F FDeriv a b φ ψ =
      BoundaryElement.singleLayerFormParam F FDeriv a b φ ψ := by rfl

@[simp, grind =]
theorem symmBilinearForm_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ ψ : ℝ → ℝ) :
    symmBilinearForm F FDeriv a b φ ψ =
      BoundaryElement.singleLayerFormParam F FDeriv a b φ ψ := by rfl

/-- Symm's variational right-hand side functional $\mathcal{F}(\psi) := \int_\Gamma \psi(x) f(x)\,
d\gamma_x$ (`BIE.tex:83,89`), matching `BoundaryElement.boundaryL2Inner`. -/
noncomputable def symmLinearForm
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f ψ : ℝ → ℝ) : ℝ :=
  BoundaryElement.boundaryL2Inner FDeriv a b ψ f

theorem symmLinearForm_def
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f ψ : ℝ → ℝ) :
    symmLinearForm FDeriv a b f ψ = BoundaryElement.boundaryL2Inner FDeriv a b ψ f := by rfl

@[simp, grind =]
theorem symmLinearForm_apply
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (f ψ : ℝ → ℝ) :
    symmLinearForm FDeriv a b f ψ = BoundaryElement.boundaryL2Inner FDeriv a b ψ f := by rfl

/-! ### 2. B-Spline Curves, Dimension, and Hierarchical Basis (`Cagd.tex`, `Hierarchical.tex`) -/

/-- Spline dimension formula $N = d + 1 + \sum_{i=1}^{m-1} m_i$ (`Cagd.tex:9`) for any clamped
knot grid $\Xi$ (`\theta_1 < \dots < \theta_L` with $L = m + 1$). -/
theorem numBasis_eq_degree_add_one_add_sum_interior
    {Ξ : BSpline.KnotVector} (h : Ξ.IsClampedGrid) :
    Ξ.numBasis = Ξ.degree + 1 +
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Ξ.numIntervals + 1) ↦ 0 < i.val ∧ i.val < Ξ.numIntervals),
        Ξ.mult i := by
  have htot := h.totalKnots_eq_numBasis_add
  have hm0 := h.mult_zero
  have hml := h.mult_last
  have hne : (0 : Fin (Ξ.numIntervals + 1)) ≠ Fin.last Ξ.numIntervals := by
    intro heq
    have := congrArg Fin.val heq
    exact Nat.ne_of_lt h.isAdmissible.numIntervals_pos this
  have hsplit : Ξ.totalKnots = Ξ.mult 0 + Ξ.mult (Fin.last Ξ.numIntervals) +
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Ξ.numIntervals + 1) ↦ 0 < i.val ∧ i.val < Ξ.numIntervals),
        Ξ.mult i := by
    rw [BSpline.KnotVector.totalKnots_def]
    have huniv : (Finset.univ : Finset (Fin (Ξ.numIntervals + 1))) =
        insert 0 (insert (Fin.last Ξ.numIntervals)
          (Finset.univ.filter
            (fun i : Fin (Ξ.numIntervals + 1) ↦ 0 < i.val ∧ i.val < Ξ.numIntervals))) := by
      ext i
      simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · left; exact Fin.ext hi0
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
        · right; right; exact ⟨hipos, hilt⟩
        · right; left; exact Fin.ext hieq
    conv_lhs => rw [huniv]
    rw [sum_insert (by simp [hne]), sum_insert (by simp [Fin.val_last])]
    omega
  omega

/-- Planar parametric B-spline curve $\mathbf{F}(s) = \sum_{i=0}^{N-1} B_{i,d}(s)\,\mathbf{d}_i$ in
B-form on a general knot sequence $t : \mathbb{N} \to \mathbb{R}$ (`Cagd.tex:49`). -/
noncomputable def bsplineCurve (t : ℕ → ℝ) (d N : ℕ)
    (ctrl : Fin N → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin N, BSpline.basis t d i.val s • ctrl i

theorem bsplineCurve_def (t : ℕ → ℝ) (d N : ℕ)
    (ctrl : Fin N → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    bsplineCurve t d N ctrl s = ∑ i : Fin N, BSpline.basis t d i.val s • ctrl i := by rfl

@[simp, grind =]
theorem bsplineCurve_apply (t : ℕ → ℝ) (d N : ℕ)
    (ctrl : Fin N → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    bsplineCurve t d N ctrl s = ∑ i : Fin N, BSpline.basis t d i.val s • ctrl i := by rfl

/-- Planar parametric B-spline curve in B-form on a clamped `BSpline.KnotVector` $\Xi$, continuous
up to the right endpoint via `BSpline.clampedBasisFun` (`Cagd.tex:49,55–57`). -/
noncomputable def clampedBsplineCurve (Ξ : BSpline.KnotVector)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin Ξ.numBasis, BSpline.clampedBasisFun Ξ i.val s • ctrl i

theorem clampedBsplineCurve_def (Ξ : BSpline.KnotVector)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    clampedBsplineCurve Ξ ctrl s =
      ∑ i : Fin Ξ.numBasis, BSpline.clampedBasisFun Ξ i.val s • ctrl i := by rfl

@[simp, grind =]
theorem clampedBsplineCurve_apply (Ξ : BSpline.KnotVector)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    clampedBsplineCurve Ξ ctrl s =
      ∑ i : Fin Ξ.numBasis, BSpline.clampedBasisFun Ξ i.val s • ctrl i := by rfl

/-- Affine invariance of planar B-spline curves (`Cagd.tex:52`): whenever $\sum_{i=0}^{N-1}
B_{i,d}(s) = 1$ (i.e., $s \in [t_d, t_N)$ on a monotone knot sequence with $d < N$), transforming
all control points by $p \mapsto L(p) + v_0$ transforms $\mathbf{F}(s)$ by the same affine map. -/
theorem bsplineCurve_affine {t : ℕ → ℝ} (ht : Monotone t) {d N : ℕ} (hdN : d < N)
    (ctrl : Fin N → EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ Set.Ico (t d) (t N)) :
    bsplineCurve t d N (fun i ↦ L (ctrl i) + v₀) s =
      L (bsplineCurve t d N ctrl s) + v₀ := by
  have hpu : ∑ i : Fin N, BSpline.basis t d i.val s = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.basis t d i s) N]
    have hN : N = (N - 1) + 1 := by omega
    have hs' : s ∈ Set.Ico (t d) (t ((N - 1) + 1)) := by rwa [← hN]
    rw [hN]
    exact BSpline.sum_basis_eq_one ht (by omega) hs'
  simp only [bsplineCurve_apply, smul_add, sum_add_distrib, map_sum, map_smul, ← sum_smul, hpu,
    one_smul]

/-- Strong convex hull property (`Cagd.tex:53`): on any active span $[t_q, t_{q+1})$ ($d \le q < N$)
of a clamped grid $\Xi$, $\mathbf{F}(s)$ lies in the convex hull of the at most $d + 1$ consecutive
control points $\{d_{q-d}, \dots, d_q\}$. -/
theorem clampedBsplineCurve_mem_convexHull_active
    {Ξ : BSpline.KnotVector} (h : Ξ.IsClampedGrid)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) {q : ℕ}
    (hdq : Ξ.degree ≤ q) (hq : q < Ξ.numBasis)
    {s : ℝ} (hs : s ∈ Set.Ico (Ξ.expandedKnot q) (Ξ.expandedKnot (q + 1))) :
    clampedBsplineCurve Ξ ctrl s ∈
      convexHull ℝ
        ((Finset.univ.filter
            (fun i : Fin Ξ.numBasis ↦ i.val ∈ BSpline.activeSpanIndices Ξ.degree q)).image
          ctrl : Set (EuclideanSpace ℝ (Fin 2))) := by
  set S : Finset (Fin Ξ.numBasis) :=
    Finset.univ.filter (fun i : Fin Ξ.numBasis ↦ i.val ∈ BSpline.activeSpanIndices Ξ.degree q)
  have hmono := Ξ.expandedKnot_monotone h.isAdmissible
  have hs_lt_b : s < Ξ.lastKnot :=
    lt_of_lt_of_le hs.2
      ((hmono (Nat.succ_le_of_lt hq)).trans_eq (h.expandedKnot_eq_lastKnot_of_ge le_rfl))
  have hs_ge_a : Ξ.firstKnot ≤ s :=
    (h.expandedKnot_eq_firstKnot_of_le le_rfl).symm.trans_le ((hmono hdq).trans hs.1)
  have hclamped : ∀ i : Fin Ξ.numBasis,
      BSpline.clampedBasisFun Ξ i.val s = BSpline.basis Ξ.expandedKnot Ξ.degree i.val s :=
    fun i ↦ BSpline.clampedBasisFun_eq_basis_of_lt h i.val hs_lt_b
  have hzero : ∀ i : Fin Ξ.numBasis, i ∉ S → BSpline.clampedBasisFun Ξ i.val s = 0 := by
    intro i hi
    rw [hclamped]
    by_contra hne
    exact hi (mem_filter.mpr ⟨mem_univ _,
      BSpline.mem_activeSpanIndices_of_basis_ne_zero hmono hs hne⟩)
  have hsum : ∑ i ∈ S, BSpline.clampedBasisFun Ξ i.val s = 1 := by
    rw [sum_subset (subset_univ S) (fun i _ hi ↦ hzero i hi),
      Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.clampedBasisFun Ξ i s) Ξ.numBasis]
    have hlast := h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)
    have hfirst := h.expandedKnot_eq_firstKnot_of_le (idx := Ξ.degree) le_rfl
    have heq_sum : ∑ i ∈ range Ξ.numBasis, BSpline.clampedBasisFun Ξ i s =
        ∑ i ∈ range ((Ξ.numBasis - 1) + 1),
          BSpline.basis Ξ.expandedKnot Ξ.degree i s := by
      have hN := h.numBasis_pos
      rw [show Ξ.numBasis = (Ξ.numBasis - 1) + 1 by omega]
      exact sum_congr rfl fun i _ ↦ BSpline.clampedBasisFun_eq_basis_of_lt h i hs_lt_b
    rw [heq_sum]
    exact BSpline.sum_basis_eq_one hmono (by have := h.degree_add_one_le_numBasis; omega)
      ⟨hfirst.symm ▸ hs_ge_a, hlast.symm ▸ hs_lt_b⟩
  have hnonneg : ∀ i ∈ S, 0 ≤ BSpline.clampedBasisFun Ξ i.val s := by
    intro i _
    rw [hclamped]
    exact BSpline.basis_nonneg hmono Ξ.degree i.val s
  have hcurve : clampedBsplineCurve Ξ ctrl s =
      ∑ i ∈ S, BSpline.clampedBasisFun Ξ i.val s • ctrl i := by
    rw [clampedBsplineCurve_def, sum_subset (subset_univ S)]
    intro i _ hi
    rw [hzero i hi, zero_smul]
  have hcm := S.centerMass_mem_convexHull hnonneg (by linarith)
    (fun i hi ↦ mem_coe.mpr (mem_image_of_mem ctrl hi))
  rw [Finset.centerMass, hsum, inv_one, one_smul] at hcm
  rw [hcurve]
  simpa using hcm

/-- Endpoint interpolation on clamped B-spline curves (`Cagd.tex:55–56`): at the right endpoint
$b = \Xi.\mathrm{lastKnot}$, $\mathbf{F}(b) = \mathbf{d}_{N-1}$. -/
theorem clampedBsplineCurve_lastKnot
    {Ξ : BSpline.KnotVector} (h : Ξ.IsClampedGrid)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) :
    clampedBsplineCurve Ξ ctrl Ξ.lastKnot =
      ctrl ⟨Ξ.numBasis - 1, Nat.sub_lt h.numBasis_pos Nat.one_pos⟩ := by
  rw [clampedBsplineCurve_def]
  let lastIdx : Fin Ξ.numBasis := ⟨Ξ.numBasis - 1, Nat.sub_lt h.numBasis_pos Nat.one_pos⟩
  rw [Finset.sum_eq_single lastIdx]
  · rw [BSpline.clampedBasisFun_lastKnot h lastIdx.val]
    simp [lastIdx]
  · intro i _ hne
    have hval : i.val ≠ Ξ.numBasis - 1 := fun hv ↦ hne (Fin.ext hv)
    rw [BSpline.clampedBasisFun_lastKnot h i.val]
    simp [hval]
  · intro hmem; exact False.elim (hmem (mem_univ _))

private lemma basis_eq_zero_of_le_knot_lt {t : ℕ → ℝ} (ht : Monotone t) :
    ∀ p j : ℕ, ∀ {x : ℝ}, 1 ≤ p → x ≤ t j → x < t (j + p) → BSpline.basis t p j x = 0 := by
  intro p
  induction p with
  | zero => intro _ _ hp; omega
  | succ p ih =>
    intro j x _ hx1 hx2
    rcases lt_or_eq_of_le hx1 with hx_lt | rfl
    · exact BSpline.basis_eq_zero_of_lt ht hx_lt
    · rw [BSpline.basis_succ_apply]
      have hterm1 : (if t (j + p + 1) = t j then 0
          else (t j - t j) / (t (j + p + 1) - t j) * BSpline.basis t p j (t j)) = 0 := by
        split_ifs <;> simp
      rw [hterm1, zero_add]
      rcases eq_or_ne p 0 with rfl | hp_ne
      · rw [BSpline.basis_eq_zero_of_lt ht (by simpa using hx2), mul_zero, ite_self]
      · rw [ih (j + 1) (x := t j) (Nat.pos_of_ne_zero hp_ne) (ht (Nat.le_succ j))
          (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx2), mul_zero, ite_self]

/-- Endpoint interpolation on clamped B-spline curves (`Cagd.tex:55–56`): at the left endpoint
$a = \Xi.\mathrm{firstKnot}$, $\mathbf{F}(a) = \mathbf{d}_0$. -/
theorem clampedBsplineCurve_firstKnot
    {Ξ : BSpline.KnotVector} (h : Ξ.IsClampedGrid)
    (ctrl : Fin Ξ.numBasis → EuclideanSpace ℝ (Fin 2)) :
    clampedBsplineCurve Ξ ctrl Ξ.firstKnot = ctrl ⟨0, h.numBasis_pos⟩ := by
  have hmono := Ξ.expandedKnot_monotone h.isAdmissible
  have hab := h.firstKnot_lt_lastKnot
  have h0_eq : Ξ.expandedKnot 0 = Ξ.firstKnot :=
    h.expandedKnot_eq_firstKnot_of_le (Nat.zero_le _)
  have h0_lt : Ξ.firstKnot < Ξ.expandedKnot (Ξ.degree + 1) := by
    simpa [h0_eq] using h.expandedKnot_lt_add_succ h.numBasis_pos
  have hzero : ∀ i : Fin Ξ.numBasis, i.val ≠ 0 → BSpline.clampedBasisFun Ξ i.val Ξ.firstKnot = 0 :=
    fun i hne ↦ by
      rw [BSpline.clampedBasisFun_eq_basis_of_lt h i.val hab]
      have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hne
      rcases eq_or_ne Ξ.degree 0 with hd0 | hd_ne
      · rw [hd0] at h0_lt ⊢
        exact BSpline.basis_eq_zero_of_lt hmono (h0_lt.trans_le (hmono hi1))
      · exact basis_eq_zero_of_le_knot_lt hmono Ξ.degree i.val (Nat.pos_of_ne_zero hd_ne)
          (h0_eq.symm.trans_le (hmono (Nat.zero_le _)))
          (h0_lt.trans_le (hmono (by omega)))
  have hpu : ∑ i : Fin Ξ.numBasis, BSpline.clampedBasisFun Ξ i.val Ξ.firstKnot = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.clampedBasisFun Ξ i Ξ.firstKnot) Ξ.numBasis]
    have hN := h.numBasis_pos
    have heq : ∑ i ∈ range Ξ.numBasis, BSpline.clampedBasisFun Ξ i Ξ.firstKnot =
        ∑ i ∈ range ((Ξ.numBasis - 1) + 1),
          BSpline.basis Ξ.expandedKnot Ξ.degree i Ξ.firstKnot := by
      rw [show Ξ.numBasis = (Ξ.numBasis - 1) + 1 by omega]
      exact sum_congr rfl fun i _ ↦ BSpline.clampedBasisFun_eq_basis_of_lt h i hab
    rw [heq]
    have hfirst := h.expandedKnot_eq_firstKnot_of_le (idx := Ξ.degree) le_rfl
    have hlast := h.expandedKnot_eq_lastKnot_of_ge (idx := (Ξ.numBasis - 1) + 1) (by omega)
    exact BSpline.sum_basis_eq_one hmono (by have := h.degree_add_one_le_numBasis; omega)
      ⟨hfirst.le, hlast.symm ▸ hab⟩
  let firstIdx : Fin Ξ.numBasis := ⟨0, h.numBasis_pos⟩
  have hval0 : BSpline.clampedBasisFun Ξ 0 Ξ.firstKnot = 1 := by
    have hsingle : ∑ i : Fin Ξ.numBasis, BSpline.clampedBasisFun Ξ i.val Ξ.firstKnot =
        BSpline.clampedBasisFun Ξ firstIdx.val Ξ.firstKnot :=
      Finset.sum_eq_single firstIdx
        (fun i _ hne ↦ hzero i fun hv ↦ hne (Fin.ext hv))
        (fun hmem ↦ False.elim (hmem (mem_univ _)))
    simpa [firstIdx] using hsingle.symm.trans hpu
  rw [clampedBsplineCurve_def, Finset.sum_eq_single firstIdx]
  · change BSpline.clampedBasisFun Ξ 0 Ξ.firstKnot • ctrl firstIdx = ctrl firstIdx
    rw [hval0, one_smul]
  · intro i _ hne
    rw [hzero i (fun hv ↦ hne (Fin.ext hv)), zero_smul]
  · intro hmem; exact False.elim (hmem (mem_univ _))

/-- Closed-curve endpoint compatibility (`Cagd.tex:58–62`): on a periodic-compatible knot vector
$t$ with $1 \le d$, $2 d \le N$, $t_d < t_{2 d}$, and matching first/last $d$ control points
($\mathbf{d}_i = \mathbf{d}_{N - d + i}$ for $i < d$), the B-spline curve closes continuously
($\mathbf{F}(t_d) = \mathbf{F}(t_N)$). -/
theorem bsplineCurve_periodic_endpoints
    {t : ℕ → ℝ} {d N : ℕ} (ht : BSpline.IsPeriodicCompatKnot t d N)
    (hd : 1 ≤ d) (h2d : 2 * d ≤ N) (htd : t d < t (2 * d))
    (ctrl : Fin N → EuclideanSpace ℝ (Fin 2))
    (hctrl : ∀ (i : ℕ) (hi : i < d),
      ctrl ⟨i, by omega⟩ = ctrl ⟨N - d + i, by omega⟩) :
    bsplineCurve t d N ctrl (t d) = bsplineCurve t d N ctrl (t N) := by
  let extCtrl : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ if hj : j < N then ctrl ⟨j, hj⟩ else 0
  have hext : ∀ i < d, extCtrl i = extCtrl (N - d + i) := fun i hi ↦ by
    have hiN : i < N := by omega
    have hiN' : N - d + i < N := by omega
    simp only [extCtrl, dite_eq_left hiN, dite_eq_left hiN']
    exact hctrl i hi
  have hend := (BSpline.periodic_closed_curve_endpoints ht hd h2d htd extCtrl hext).1
  have hsum_eq : ∀ s : ℝ, bsplineCurve t d N ctrl s =
      ∑ j ∈ Finset.range N, BSpline.basis t d j s • extCtrl j := fun s ↦ by
    rw [bsplineCurve_def,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ BSpline.basis t d j s • extCtrl j) N]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [extCtrl, i.isLt]
  rw [hsum_eq (t d), hsum_eq (t N), hend]

/-- Uniform cell spacing $h_\ell := h_0 / 2^\ell$ at dyadic refinement level $\ell \in \mathbb{N}$
(`Hierarchical.tex:33`, `Quadrature.tex:270`). -/
noncomputable def dyadicCellSize (h₀ : ℝ) (ℓ : ℕ) : ℝ := h₀ / (2 : ℝ) ^ ℓ

theorem dyadicCellSize_def (h₀ : ℝ) (ℓ : ℕ) : dyadicCellSize h₀ ℓ = h₀ / (2 : ℝ) ^ ℓ := by rfl

@[simp, grind =]
theorem dyadicCellSize_apply (h₀ : ℝ) (ℓ : ℕ) : dyadicCellSize h₀ ℓ = h₀ / (2 : ℝ) ^ ℓ := by rfl

theorem dyadicCellSize_zero (h₀ : ℝ) : dyadicCellSize h₀ 0 = h₀ := by simp

theorem dyadicCellSize_pos {h₀ : ℝ} (hh₀ : 0 < h₀) (ℓ : ℕ) : 0 < dyadicCellSize h₀ ℓ :=
  div_pos hh₀ (by positivity)

/-- Cardinal dilation-translation identity for hierarchical B-splines (`Hierarchical.tex:74`):
every interior level-$\ell$ hierarchical B-spline $B^{\mathcal{H}}_{\ell, d + i}$ on a uniform
simple open knot sequence with coarse spacing $h_0 > 0$ equals the cardinal reference B-spline
evaluated at $(x - a) / h_\ell - i$. -/
theorem hierarchicalBasis_uniform_interior_eq_cardinal
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ i : ℕ} (hi : i + d + 1 ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ))
    (x : ℝ) :
    BSpline.hierarchicalBasis k₀ d m₀ ℓ (d + i) x =
      BSpline.basis (fun j : ℕ ↦ (j : ℝ)) d 0 ((x - a) / dyadicCellSize h₀ ℓ - (i : ℝ)) := by
  rw [BSpline.hierarchicalBasis_apply,
    BSpline.basisAtLevel_uniform_interior_eq_cardinal hk₀ hh₀ hunif hi x, dyadicCellSize_def]
  congr 1
  have h2 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hh : h₀ ≠ 0 := hh₀.ne'
  field_simp

/-- Isoparametrically lifted hierarchical B-spline basis function
$(B^{\mathcal{H}} \circ F^{-1})(x)$ generating $S_{\mathcal{H}}$ (`Igabem.tex:30–33`). -/
noncomputable def liftedHierarchicalBasis {Γ : Type*}
    (k₀ : ℕ → ℝ) (d m₀ : ℕ) (Finv : Γ → ℝ) (idx : ℕ × ℕ) (x : Γ) : ℝ :=
  BSpline.hierarchicalBasis k₀ d m₀ idx.1 idx.2 (Finv x)

theorem liftedHierarchicalBasis_def {Γ : Type*}
    (k₀ : ℕ → ℝ) (d m₀ : ℕ) (Finv : Γ → ℝ) (idx : ℕ × ℕ) (x : Γ) :
    liftedHierarchicalBasis k₀ d m₀ Finv idx x =
      BSpline.hierarchicalBasis k₀ d m₀ idx.1 idx.2 (Finv x) := by rfl

@[simp, grind =]
theorem liftedHierarchicalBasis_apply {Γ : Type*}
    (k₀ : ℕ → ℝ) (d m₀ : ℕ) (Finv : Γ → ℝ) (idx : ℕ × ℕ) (x : Γ) :
    liftedHierarchicalBasis k₀ d m₀ Finv idx x =
      BSpline.hierarchicalBasis k₀ d m₀ idx.1 idx.2 (Finv x) := by rfl

end Papers.arxiv_1807_03563
