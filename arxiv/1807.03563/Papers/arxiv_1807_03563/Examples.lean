module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v2),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.Defs
public import Papers.arxiv_1807_03563.Discretization
public import Papers.arxiv_1807_03563.ModifiedMoments

import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Benchmark Boundary Value Problems and B-Spline Geometries (`arXiv:1807.03563v2`)

Formalizes the three Laplace boundary value benchmarks, exact B-spline boundary geometries,
analytical potentials, normal boundary fluxes, singularity structures, and energy identities in
Section 5 (`Examples.tex:1–425`), proved under standard Lean axioms:

1. **Subsection 5.1 — Crack problem on a slit (`Examples.tex:7–89`)**: slit $\Gamma = [-1, 1]
   \times \{0\}$ (`slitArcSet`), clamped uniform quadratic knot vector `slitKnotVector` ($d = 2,
   N = 7$) and control points `slitCtrl`, exact linear parametrization $\mathbf{F}(s) = (2s - 1, 0)$
   on $[0, 1]$ (`clampedBsplineCurve_slit_eq`), constant speed $J \equiv 2$
   (`curveSpeed_slitLinearDeriv`), constant geometric kernel $K_1 \equiv \log 2$
   (`geomSplitKernel_slitLinearCurve`), reduction of Eq. (18) to `modifiedMoment`
   (`slit_innerIntegralK2_eq_two_mul_modifiedMoment`,
   `splitDoubleIntegralK2_slit_eq_four_mul_modifiedMoment`), Symm equation $(V\phi)(x_1, 0) =
   -x_1/2$ (`slitCrack_symm_eq`), squared energy norm $\vertiii{\phi}^2 = \pi/4$
   (`symmBilinearForm_slitCrackDensity`), non-$L^2$ pole (`not_integrableOn_slitCrackDensity_sq`),
   and exterior harmonic potential (`slitExteriorPotential`,
   `isExteriorArcDirichletSolution_slitExteriorPotential`).
2. **Subsection 5.2 — Pac-Man-like domain (`Examples.tex:107–208`)**: cubic B-spline boundary
   ($d = 3, N = 15$) on `pacmanKnot` and `pacmanCtrl`, periodic closure
   (`isPeriodicCompatKnot_pacmanKnot`, `bsplineCurve_pacman_endpoints`), throat vertex
   $\mathbf{F}(-1/4) = (-3/1600, 0)$ (`bsplineCurve_pacman_neg_quarter`), exact harmonic potential
   `pacmanExactSol` with polar identity (`pacmanExactSol_polar`), global continuity, harmonicity off
   $[0, \infty) \times \{0\}$ (`harmonicOnNhd_pacmanExactSol`,
   `isInteriorDirichletSolution_pacmanExactSol`), and normal flux (`pacmanExactFlux`,
   `fderiv_pacmanExactSol_polar`).
3. **Subsection 5.3 — Smooth L-shaped domain (`Examples.tex:248–410`)**: cubic B-spline boundary
   ($d = 3, N = 23$) on the 27-knot sequence `lshapeKnot` and `lshapeCtrl`, periodic closure
   (`isPeriodicCompatKnot_lshapeKnot`, `bsplineCurve_lshape_endpoints`), re-entrant corner
   $\mathbf{F}(9/10) = (1/300, 1/300)$ (`bsplineCurve_lshape_nine_tenths`), shifted logarithmic
   potential `lshapeExactSol` with $\boldsymbol{\delta} = -\frac{1}{250}(1, 1)^\top$
   (`lshapeShift`), harmonicity off $\{-\boldsymbol{\delta}\}$ (`harmonicOnNhd_lshapeExactSol`,
   `isInteriorDirichletSolution_lshapeExactSol`), and normal flux (`lshapeExactFlux`,
   `fderiv_lshapeExactSol_apply`).

## Main declarations

* `Papers.«arxiv-1807.03563».slitArcSet`, `Papers.«arxiv-1807.03563».slitKnotVector`,
  `Papers.«arxiv-1807.03563».slitCtrl`, `Papers.«arxiv-1807.03563».clampedBsplineCurve_slit_eq`,
  `Papers.«arxiv-1807.03563».slit_innerIntegralK2_eq_two_mul_modifiedMoment`,
  `Papers.«arxiv-1807.03563».isSymmVariationalSolution_slitCrackDensity`,
  `Papers.«arxiv-1807.03563».symmBilinearForm_slitCrackDensity`,
  `Papers.«arxiv-1807.03563».not_integrableOn_slitCrackDensity_sq`,
  `Papers.«arxiv-1807.03563».slitExteriorPotential`,
  `Papers.«arxiv-1807.03563».isExteriorArcDirichletSolution_slitExteriorPotential`,
  `Papers.«arxiv-1807.03563».tendsto_slitExteriorPotential_cocompact`
* `Papers.«arxiv-1807.03563».pacmanKnot`, `Papers.«arxiv-1807.03563».pacmanCtrl`,
  `Papers.«arxiv-1807.03563».bsplineCurve_pacman_endpoints`,
  `Papers.«arxiv-1807.03563».bsplineCurve_pacman_neg_quarter`,
  `Papers.«arxiv-1807.03563».pacmanExactSol`, `Papers.«arxiv-1807.03563».pacmanExactFlux`,
  `Papers.«arxiv-1807.03563».harmonicOnNhd_pacmanExactSol`,
  `Papers.«arxiv-1807.03563».fderiv_pacmanExactSol_polar`
* `Papers.«arxiv-1807.03563».lshapeKnot`, `Papers.«arxiv-1807.03563».lshapeCtrl`,
  `Papers.«arxiv-1807.03563».bsplineCurve_lshape_endpoints`,
  `Papers.«arxiv-1807.03563».bsplineCurve_lshape_nine_tenths`,
  `Papers.«arxiv-1807.03563».lshapeShift`, `Papers.«arxiv-1807.03563».lshapeExactSol`,
  `Papers.«arxiv-1807.03563».lshapeExactFlux`,
  `Papers.«arxiv-1807.03563».harmonicOnNhd_lshapeExactSol`,
  `Papers.«arxiv-1807.03563».fderiv_lshapeExactSol_apply`

## Source correspondence

* `Examples.tex` (`arXiv:1807.03563v2`, lines 7–89, 107–208,
  248–410): Subsections 5.1, 5.2, and 5.3.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped BigOperators Interval Real

namespace Papers.arxiv_1807_03563

/-! ### 0. Internal Planar–Complex and B-Spline Helpers -/

private noncomputable def toComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun := BoundaryElement.toComplex
  invFun z := !₂[z.re, z.im]
  map_add' := BoundaryElement.toComplex_add
  map_smul' := BoundaryElement.toComplex_smul
  left_inv x := by ext i; fin_cases i <;> simp [BoundaryElement.toComplex_def]
  right_inv z := by apply Complex.ext <;> simp [BoundaryElement.toComplex_def]
  norm_map' := BoundaryElement.norm_toComplex

private lemma toComplexLIE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLIE x = BoundaryElement.toComplex x := rfl

private lemma harmonicAt_of_complex {g : ℂ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : InnerProductSpace.HarmonicAt g (BoundaryElement.toComplex x)) :
    InnerProductSpace.HarmonicAt (fun y ↦ g (BoundaryElement.toComplex y)) x :=
  (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff toComplexLIE).mpr hg

private lemma sq_re_eq_norm_sq_add_re_sq (w : ℂ) :
    w.re ^ 2 = (‖w ^ 2‖ + (w ^ 2).re) / 2 := by
  have hn : ‖w ^ 2‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [norm_pow, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w), Complex.normSq_apply]
    ring
  have hr : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  linarith

private lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu; rw [Complex.zero_cpow (by norm_num), zero_pow two_ne_zero]
  · rw [Complex.cpow_def_of_ne_zero hu, sq, ← Complex.exp_add]
    rw [show Complex.log u * (1 / 2 : ℂ) + Complex.log u * (1 / 2 : ℂ) = Complex.log u by ring,
      Complex.exp_log hu]

private lemma bsplineCurve_cubic_span {t : ℕ → ℝ} (ht : Monotone t) {N q : ℕ}
    (hq3 : 3 ≤ q) (hqN : q < N) (ctrl : Fin N → EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s ∈ Set.Ico (t q) (t (q + 1))) :
    bsplineCurve t 3 N ctrl s =
      BSpline.basis t 3 (q - 3) s • ctrl ⟨q - 3, by omega⟩ +
      BSpline.basis t 3 (q - 2) s • ctrl ⟨q - 2, by omega⟩ +
      BSpline.basis t 3 (q - 1) s • ctrl ⟨q - 1, by omega⟩ +
      BSpline.basis t 3 q s • ctrl ⟨q, hqN⟩ := by
  let i0 : Fin N := ⟨q - 3, by omega⟩
  let i1 : Fin N := ⟨q - 2, by omega⟩
  let i2 : Fin N := ⟨q - 1, by omega⟩
  let i3 : Fin N := ⟨q, hqN⟩
  let S : Finset (Fin N) := {i0, i1, i2, i3}
  rw [bsplineCurve_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_insert (by simp [i0, i1, i2, i3, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [i1, i2, i3, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [i2, i3, Fin.ext_iff]; omega), Finset.sum_singleton]
    abel
  · intro i _ hi
    have hzero : BSpline.basis t 3 i.val s = 0 := by
      by_contra hne
      have hact := BSpline.mem_activeSpanIndices_of_basis_ne_zero ht hs hne
      rw [BSpline.mem_activeSpanIndices] at hact
      exact hi (by simp only [S, mem_insert, mem_singleton, i0, i1, i2, i3, Fin.ext_iff]; omega)
    rw [hzero, zero_smul]

/-! ### 1. Subsection 5.1 — Crack Problem on a Slit (`Examples.tex:7–89`) -/

/-- Physical slit crack $\Gamma := [-1, 1] \times \{0\} \subset \mathbb{R}^2$
(`Examples.tex:10`). -/
def slitArcSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0}

theorem slitArcSet_def : slitArcSet = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} := by rfl

@[grind =]
theorem mem_slitArcSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ slitArcSet ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0 := Iff.rfl

/-- `slitArcSet` is the image of $[-1, 1]$ under `BoundaryElement.slitSegmentCurve`. -/
theorem image_slitSegmentCurve_eq_slitArcSet :
    BoundaryElement.slitSegmentCurve '' Set.Icc (-1 : ℝ) 1 = slitArcSet := by
  ext x; simp only [Set.mem_image, mem_slitArcSet_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨by simpa using ht, by simp⟩, fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, ?_⟩⟩
  ext i; fin_cases i <;> simp [BoundaryElement.slitSegmentCurve_def, hx1]

/-- Clamped uniform quadratic knot vector $T = (0, 0, 0, 1/5, 2/5, 3/5, 4/5, 1, 1, 1)$
(`Examples.tex:39–40`, $d = 2$, $N = 7$, 5 uniform intervals on $[0, 1]$). -/
noncomputable def slitKnotVector : BSpline.KnotVector where
  numIntervals := 5
  knot i := (i.val : ℝ) / 5
  mult i := if i.val = 0 ∨ i.val = 5 then 3 else 1
  degree := 2

theorem slitKnotVector_def :
    slitKnotVector =
      { numIntervals := 5, knot := fun i ↦ (i.val : ℝ) / 5,
        mult := fun i ↦ if i.val = 0 ∨ i.val = 5 then 3 else 1, degree := 2 } := by rfl

@[simp, grind =] theorem slitKnotVector_degree : slitKnotVector.degree = 2 := by rfl
@[simp, grind =] theorem slitKnotVector_numIntervals : slitKnotVector.numIntervals = 5 := by rfl
@[simp, grind =] theorem slitKnotVector_firstKnot : slitKnotVector.firstKnot = 0 := by
  simp [BSpline.KnotVector.firstKnot_def, slitKnotVector_def]
@[simp, grind =] theorem slitKnotVector_lastKnot : slitKnotVector.lastKnot = 1 := by
  norm_num [BSpline.KnotVector.lastKnot_def, slitKnotVector_def, Fin.val_last]
@[simp, grind =] theorem slitKnotVector_totalKnots : slitKnotVector.totalKnots = 10 := by decide
@[simp, grind =] theorem slitKnotVector_numBasis : slitKnotVector.numBasis = 7 := by decide

/-- `slitKnotVector` is an open (hence clamped) quadratic knot grid on $[0, 1]$. -/
theorem isOpen_slitKnotVector : slitKnotVector.IsOpen := by
  rw [BSpline.KnotVector.isOpen_iff, BSpline.KnotVector.isAdmissible_iff]
  refine ⟨⟨by decide, ?_, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩, by decide, by decide, ?_⟩
  · intro i j hij
    change (i.val : ℝ) / 5 < (j.val : ℝ) / 5
    linarith [show (i.val : ℝ) < (j.val : ℝ) from Nat.cast_lt.mpr hij]
  · intro i hi0 hi5
    fin_cases i
    · exact absurd hi0 (by decide)
    · decide
    · decide
    · decide
    · decide
    · exact absurd hi5 (by decide)

/-- `slitKnotVector` satisfies `BSpline.KnotVector.IsClampedGrid`. -/
theorem isClampedGrid_slitKnotVector : slitKnotVector.IsClampedGrid :=
  isOpen_slitKnotVector.isClampedGrid

/-- First coordinates $(-1, -4/5, -2/5, 0, 2/5, 4/5, 1)$ of the 7 slit control points
(`Examples.tex:77`). -/
noncomputable def slitCtrlX : Fin 7 → ℝ := ![-1, -4 / 5, -2 / 5, 0, 2 / 5, 4 / 5, 1]

theorem slitCtrlX_def : slitCtrlX = ![-1, -4 / 5, -2 / 5, 0, 2 / 5, 4 / 5, 1] := by rfl

/-- The 7 planar control points $D$ of the slit crack geometry (`Examples.tex:77`). -/
noncomputable def slitCtrl (i : Fin slitKnotVector.numBasis) : EuclideanSpace ℝ (Fin 2) :=
  !₂[slitCtrlX (i.cast slitKnotVector_numBasis), 0]

theorem slitCtrl_def (i : Fin slitKnotVector.numBasis) :
    slitCtrl i = !₂[slitCtrlX (i.cast slitKnotVector_numBasis), 0] := by rfl

@[simp, grind =] theorem slitCtrl_apply_zero (i : Fin slitKnotVector.numBasis) :
    slitCtrl i 0 = slitCtrlX (i.cast slitKnotVector_numBasis) := by rfl
@[simp, grind =] theorem slitCtrl_apply_one (i : Fin slitKnotVector.numBasis) :
    slitCtrl i 1 = 0 := by rfl

/-- Exact linear slit parametrization $\mathbf{F}(s) = (2s - 1, 0)$ on $[0, 1]$
(`Examples.tex:85`). -/
noncomputable def slitLinearCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2 * s - 1, 0]

theorem slitLinearCurve_def (s : ℝ) : slitLinearCurve s = !₂[2 * s - 1, 0] := by rfl
@[simp, grind =] theorem slitLinearCurve_apply_zero (s : ℝ) :
    slitLinearCurve s 0 = 2 * s - 1 := by rfl
@[simp, grind =] theorem slitLinearCurve_apply_one (s : ℝ) : slitLinearCurve s 1 = 0 := by rfl

/-- Constant velocity vector $\mathbf{F}'(s) = (2, 0)$ of `slitLinearCurve` (`Examples.tex:85`). -/
noncomputable def slitLinearDeriv (_ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]

theorem slitLinearDeriv_def (s : ℝ) : slitLinearDeriv s = !₂[2, 0] := by rfl
@[simp, grind =] theorem slitLinearDeriv_apply_zero (s : ℝ) : slitLinearDeriv s 0 = 2 := by rfl
@[simp, grind =] theorem slitLinearDeriv_apply_one (s : ℝ) : slitLinearDeriv s 1 = 0 := by rfl

private lemma slitKnotVector_knot_apply (i : Fin (slitKnotVector.numIntervals + 1)) :
    slitKnotVector.knot i = (i.val : ℝ) / 5 := by rfl

private lemma slitKnotVector_expandedKnot_values :
    slitKnotVector.expandedKnot 0 = 0 ∧ slitKnotVector.expandedKnot 1 = 0 ∧
    slitKnotVector.expandedKnot 2 = 0 ∧ slitKnotVector.expandedKnot 3 = 1 / 5 ∧
    slitKnotVector.expandedKnot 4 = 2 / 5 ∧ slitKnotVector.expandedKnot 5 = 3 / 5 ∧
    slitKnotVector.expandedKnot 6 = 4 / 5 ∧ slitKnotVector.expandedKnot 7 = 1 ∧
    slitKnotVector.expandedKnot 8 = 1 ∧ slitKnotVector.expandedKnot 9 = 1 :=
  ⟨(slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨0, by decide⟩) (idx := 0)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨0, by decide⟩) (idx := 1)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨0, by decide⟩) (idx := 2)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨1, by decide⟩) (idx := 3)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨2, by decide⟩) (idx := 4)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨3, by decide⟩) (idx := 5)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨4, by decide⟩) (idx := 6)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨5, by decide⟩) (idx := 7)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨5, by decide⟩) (idx := 8)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply]),
   (slitKnotVector.expandedKnot_eq_of_mem_block (i := ⟨5, by decide⟩) (idx := 9)
      (by decide) (by decide)).trans (by norm_num [slitKnotVector_knot_apply])⟩

private lemma slitCtrlX_eq_greville (i : Fin 7) :
    slitCtrlX i = 2 * ((slitKnotVector.expandedKnot (i.val + 1) +
      slitKnotVector.expandedKnot (i.val + 2)) / 2) - 1 := by
  rcases slitKnotVector_expandedKnot_values with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  fin_cases i <;> norm_num [slitCtrlX_def, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Exact linear B-spline parametrization (`Examples.tex:77–85`): because the 7 control points
align with the Greville abscissae $\xi_i = (t_{i+1} + t_{i+2}) / 2$ via $d_{i, 1} = 2\xi_i - 1$,
`clampedBsplineCurve slitKnotVector slitCtrl s = !₂[2 * s - 1, 0]` holds for all $s \in [0, 1]$. -/
theorem clampedBsplineCurve_slit_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clampedBsplineCurve slitKnotVector slitCtrl s = !₂[2 * s - 1, 0] := by
  have hmono := slitKnotVector.expandedKnot_monotone isClampedGrid_slitKnotVector.isAdmissible
  rcases slitKnotVector_expandedKnot_values with ⟨_, _, h2, _, _, _, _, h7, h8, _⟩
  have hs' : s ∈ Set.Icc (slitKnotVector.expandedKnot 2) (slitKnotVector.expandedKnot 7) := by
    simpa [h2, h7] using hs
  have hclamp : ∀ r ∈ Finset.Icc 1 2,
      slitKnotVector.expandedKnot (6 + r) = slitKnotVector.expandedKnot 7 := fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    interval_cases r <;> simp [h7, h8]
  have hm0 := BSpline.sum_marsdenPoly_mul_clampedBasis hmono (p := 2) (n := 6) (by decide)
    (by linarith) hclamp hs' 0
  have hm1 := BSpline.sum_marsdenPoly_mul_clampedBasis hmono (p := 2) (n := 6) (by decide)
    (by linarith) hclamp hs' 1
  have hdiff : ∑ i ∈ Finset.range 7,
      ((BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 0 -
        (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 1) *
        BSpline.clampedBasis slitKnotVector.expandedKnot 2 6 i s = 2 * s - 1 := by
    have hsub : (∑ i ∈ Finset.range 7,
        (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 0 *
          BSpline.clampedBasis slitKnotVector.expandedKnot 2 6 i s) -
        (∑ i ∈ Finset.range 7,
          (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 1 *
            BSpline.clampedBasis slitKnotVector.expandedKnot 2 6 i s) =
        (s - 0) ^ 2 - (s - 1) ^ 2 := by rw [hm0, hm1]
    rw [← Finset.sum_sub_distrib] at hsub
    calc ∑ i ∈ Finset.range 7,
          ((BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 0 -
            (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i).eval 1) *
            BSpline.clampedBasis slitKnotVector.expandedKnot 2 6 i s
        = (s - 0) ^ 2 - (s - 1) ^ 2 := by
            rw [← hsub]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
      _ = 2 * s - 1 := by ring
  have hmarsden_coeff : ∀ i : Fin 7,
      (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i.val).eval 0 -
        (BSpline.marsdenPoly slitKnotVector.expandedKnot 2 i.val).eval 1 = slitCtrlX i := fun i ↦ by
    rw [slitCtrlX_eq_greville i, BSpline.marsdenPoly_eval, BSpline.marsdenPoly_eval,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    ring
  ext coord; fin_cases coord
  · change (clampedBsplineCurve slitKnotVector slitCtrl s) 0 = 2 * s - 1
    rw [clampedBsplineCurve_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, slitCtrl_apply_zero,
      BSpline.clampedBasisFun_apply, slitKnotVector_degree]
    have hN : slitKnotVector.numBasis = 7 := slitKnotVector_numBasis
    have hN1 : slitKnotVector.numBasis - 1 = 6 := by rw [hN]
    rw [hN1]; rw [← Fin.sum_univ_eq_sum_range] at hdiff; rw [← hdiff]
    refine Fintype.sum_equiv (Fin.castOrderIso hN).toEquiv _ _ fun i ↦ ?_
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    rw [← hmarsden_coeff (i.cast hN), Fin.val_cast]; ring
  · change (clampedBsplineCurve slitKnotVector slitCtrl s) 1 = 0
    rw [clampedBsplineCurve_apply, WithLp.ofLp_sum, Finset.sum_apply]; simp [slitCtrl_apply_one]

/-- Derivative `HasDerivAt slitLinearCurve (slitLinearDeriv s) s` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_slitLinearCurve (s : ℝ) : HasDerivAt slitLinearCurve (slitLinearDeriv s) s := by
  have hfun : slitLinearCurve = fun t ↦ (2 * t - 1) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    funext t; ext i; fin_cases i <;> simp [slitLinearCurve_def]
  have hd : slitLinearDeriv s = (2 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [slitLinearDeriv_def]
  rw [hfun, hd]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1
  exact hlin.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))

/-- Constant parametric speed $J(s) = 2$ on the slit parametrization (`Examples.tex:85`). -/
theorem curveSpeed_slitLinearDeriv (s : ℝ) : BoundaryElement.curveSpeed slitLinearDeriv s = 2 := by
  have hsq : BoundaryElement.curveSpeed slitLinearDeriv s ^ 2 = (2 : ℝ) ^ 2 := by
    rw [BoundaryElement.curveSpeed_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [slitLinearDeriv_def]
  nlinarith [BoundaryElement.curveSpeed_nonneg slitLinearDeriv s]

/-- Identically constant geometric split kernel $K_1(s, t) = \log 2$ on the linearly parametrized
slit (`Examples.tex:85`). -/
theorem geomSplitKernel_slitLinearCurve (s t : ℝ) :
    geomSplitKernel false slitLinearCurve slitLinearDeriv 0 1 s t = Real.log 2 := by
  by_cases hst : s = t
  · subst hst; rw [geomSplitKernel_self, curveSpeed_slitLinearDeriv]
  · rw [geomSplitKernel_false_of_ne slitLinearCurve slitLinearDeriv 0 1 hst,
      rawGeomSplitKernel_def, distSplit_false, openDistSplit_def]
    have hnorm : ‖slitLinearCurve s - slitLinearCurve t‖ ^ 2 = 4 * (s - t) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (slitLinearCurve s 0 - slitLinearCurve t 0) ^ 2 +
          (slitLinearCurve s 1 - slitLinearCurve t 1) ^ 2 = 4 * (s - t) ^ 2
      simp only [slitLinearCurve_apply_zero, slitLinearCurve_apply_one]; ring
    have hden : (s - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hst)
    rw [hnorm, sq_abs, show 4 * (s - t) ^ 2 / (s - t) ^ 2 = (2 : ℝ) ^ 2 by field_simp [hden]; ring,
      Real.log_pow, Nat.cast_ofNat]
    ring

/-- Reduction of the inner singular integral of Eq. (18) to $2 \, \mu_r^{(i)}(s)$ under the
constant slit speed $J \equiv 2$ (`Examples.tex:85`). -/
theorem slit_innerIntegralK2_eq_two_mul_modifiedMoment
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) :
    (∫ t in c₁..c₂,
      singularSplitKernel false 0 1 s t * BSpline.clampedBasisFun Ξ_prod r t *
        BoundaryElement.curveSpeed slitLinearDeriv t) =
      2 * modifiedMoment false 0 1 Ξ_prod c₁ c₂ r s := by
  simp only [curveSpeed_slitLinearDeriv, modifiedMoment_def]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Reduction of the singular double integral $I_{K_2}^{(i,j)}$ (Eq. (18)) to a constant
multiple of `modifiedMoment` on the slit (`Examples.tex:85`). -/
theorem splitDoubleIntegralK2_slit_eq_four_mul_modifiedMoment
    (Ξ_prod : BSpline.KnotVector) (Bi : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) (r : ℕ) :
    splitDoubleIntegralK2 false slitLinearDeriv 0 1 Bi (BSpline.clampedBasisFun Ξ_prod r)
        c₁ d₁ c₂ d₂ =
      4 * ∫ s in c₁..d₁, Bi s * modifiedMoment false 0 1 Ξ_prod c₂ d₂ r s := by
  rw [splitDoubleIntegralK2_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [slit_innerIntegralK2_eq_two_mul_modifiedMoment, curveSpeed_slitLinearDeriv]; ring

/-- Exact Symm integral equation $(V\phi)(x_1, 0) = -x_1 / 2$ for the crack density
$\phi(x_1) = -x_1 / \sqrt{1 - x_1^2}$ on $[-1, 1]$ (`Examples.tex:10–11`). -/
theorem slitCrack_symm_eq {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1) :
    BoundaryElement.singleLayerPotentialParam BoundaryElement.slitSegmentCurve
        (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1 BoundaryElement.slitCrackDensity !₂[x₁, 0] =
      -x₁ / 2 :=
  BoundaryElement.singleLayerPotentialParam_slitCrackDensity hx₁

/-- Non-vacuity witness for `IsSymmVariationalSolution`: the slit crack density
$\phi(x_1) = -x_1 / \sqrt{1 - x_1^2}$ solves Symm's variational formulation Eq. (7) on
$\Gamma = [-1, 1] \times \{0\}$ with right-hand side $f(x_1, 0) = -x_1 / 2$
(`Examples.tex:10–11`, `BIE.tex:79–84`). -/
theorem isSymmVariationalSolution_slitCrackDensity :
    IsSymmVariationalSolution BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1
      (fun s ↦ -s / 2) BoundaryElement.slitCrackDensity := by
  rw [isSymmVariationalSolution_iff]
  intro ψ _
  rw [symmBilinearForm_def, symmLinearForm_def,
    BoundaryElement.singleLayerFormParam_eq_boundaryL2Inner,
    BoundaryElement.boundaryL2Inner_def, BoundaryElement.boundaryL2Inner_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  rw [BoundaryElement.slitSegmentCurve_def, slitCrack_symm_eq hs]

/-- Exact squared energy norm $\vertiii{\phi}^2 = \langle V\phi, \phi \rangle_{L^2(\Gamma)} =
\pi / 4$ for the slit crack solution (`Examples.tex:13–15`). -/
theorem symmBilinearForm_slitCrackDensity :
    symmBilinearForm BoundaryElement.slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1
        BoundaryElement.slitCrackDensity BoundaryElement.slitCrackDensity = Real.pi / 4 := by
  rw [symmBilinearForm_def]; exact BoundaryElement.singleLayerFormParam_slitCrackDensity

/-- Endpoint pole singularity $\phi \notin L^2(-1, 1)$ (`Examples.tex:11`): the squared slit crack
density $t \mapsto \phi(t)^2 = t^2 / (1 - t^2)$ is not integrable on $(-1, 1)$. -/
theorem not_integrableOn_slitCrackDensity_sq :
    ¬ IntegrableOn (fun t ↦ BoundaryElement.slitCrackDensity t ^ 2)
        (Set.Ioo (-1 : ℝ) 1) volume := by
  intro hint
  set C : ℝ := ∫ t in Set.Ioo (1 / 2 : ℝ) 1, BoundaryElement.slitCrackDensity t ^ 2
  have hint_half : IntegrableOn (fun t ↦ BoundaryElement.slitCrackDensity t ^ 2)
      (Set.Ioo (1 / 2 : ℝ) 1) volume :=
    hint.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  let δ : ℝ := min (1 / 4 : ℝ) (Real.exp (-(8 * |C| + 1)) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_exp : δ ≤ Real.exp (-(8 * |C| + 1)) / 2 := min_le_right _ _
  have hab : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have hsub : Set.Ioc (1 / 2 : ℝ) (1 - δ) ⊆ Set.Ioo (1 / 2 : ℝ) 1 := fun _ ht ↦
    ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have hupper : ∫ t in (1 / 2 : ℝ)..(1 - δ), BoundaryElement.slitCrackDensity t ^ 2 ≤ C := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hint_half
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  have hpoint : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (1 - δ),
      (1 / 8 : ℝ) * (1 - t)⁻¹ ≤ BoundaryElement.slitCrackDensity t ^ 2 := fun t ht ↦ by
    have ht_lt : t < 1 := by linarith [ht.2]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt]
    rw [BoundaryElement.slitCrackDensity_def, div_pow, neg_sq, Real.sq_sqrt h1mt2.le,
      show (1 / 8 : ℝ) * (1 - t)⁻¹ = 1 / (8 * (1 - t)) by field_simp [h1mt.ne'],
      div_le_div_iff₀ (by positivity) h1mt2]
    have h1pt_le : 1 + t ≤ 8 * t ^ 2 := by nlinarith [ht.1]
    calc 1 * (1 - t ^ 2) = (1 - t) * (1 + t) := by ring
      _ ≤ (1 - t) * (8 * t ^ 2) := mul_le_mul_of_nonneg_left h1pt_le h1mt.le
      _ = t ^ 2 * (8 * (1 - t)) := by ring
  have hint_sub : IntervalIntegrable (fun t ↦ BoundaryElement.slitCrackDensity t ^ 2)
      volume (1 / 2 : ℝ) (1 - δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint_half.mono_set hsub)
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (1 / 8 : ℝ) * (1 - t)⁻¹)
      volume (1 / 2 : ℝ) (1 - δ) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
      fun _ ht ↦ by linarith [ht.2])
  have hmono_int := intervalIntegral.integral_mono_on hab hint_inv hint_sub hpoint
  have hftc : ∫ t in (1 / 2 : ℝ)..(1 - δ), (1 / 8 : ℝ) * (1 - t)⁻¹ =
      -(1 / 8 : ℝ) * Real.log (2 * δ) := by
    have hprim : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) (1 - δ),
        HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * Real.log (1 - s))
          ((1 / 8 : ℝ) * (1 - t)⁻¹) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((Real.hasDerivAt_log hne).comp t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).const_mul
        (-(1 / 8 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_inv,
      show (1 : ℝ) - (1 - δ) = δ by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      show -(1 / 8 : ℝ) * Real.log δ - -(1 / 8 : ℝ) * Real.log (1 / 2) =
        -(1 / 8 : ℝ) * (Real.log δ - Real.log (1 / 2)) by ring,
      ← Real.log_div hδ_pos.ne' (by norm_num), show δ / (1 / 2 : ℝ) = 2 * δ by ring]
  have hlog_le : Real.log (2 * δ) ≤ -(8 * |C| + 1) :=
    (Real.log_le_log (by positivity) (by linarith)).trans_eq (Real.log_exp _)
  linarith [le_abs_self C]

/-- Exact exterior harmonic potential $u(x) := -\frac{1}{2} \left(x_1 -
\mathrm{Re}(z (1 - z^{-2})^{1/2})\right)$ ($z = x_1 + i x_2$) solving the exterior slit crack
Dirichlet problem with boundary datum $f(x_1, 0) = -x_1 / 2$ (`Examples.tex:10`). -/
noncomputable def slitExteriorPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) *
    (x 0 - (BoundaryElement.toComplex x *
      (1 - (BoundaryElement.toComplex x ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re)

theorem slitExteriorPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    slitExteriorPotential x =
      -(1 / 2 : ℝ) * (x 0 - (BoundaryElement.toComplex x *
        (1 - (BoundaryElement.toComplex x ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re) := by rfl

@[simp, grind =]
theorem slitExteriorPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    slitExteriorPotential x =
      -(1 / 2 : ℝ) * (x 0 - (BoundaryElement.toComplex x *
        (1 - (BoundaryElement.toComplex x ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re) := by rfl

private lemma slitSqrtTerm_re_sq (z : ℂ) :
    ((z * (1 - (z ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re) ^ 2 = (‖z ^ 2 - 1‖ + (z ^ 2 - 1).re) / 2 := by
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [sq_re_eq_norm_sq_add_re_sq]
    have hsq : (z * (1 - (z ^ 2)⁻¹) ^ (1 / 2 : ℂ)) ^ 2 = z ^ 2 - 1 := by
      rw [mul_pow, cpow_half_sq]; field_simp [pow_ne_zero 2 hz]
    rw [hsq]

private lemma one_sub_inv_sq_mem_slitPlane {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ slitArcSet) :
    (1 : ℂ) - (BoundaryElement.toComplex x ^ 2)⁻¹ ∈ Complex.slitPlane ∧
      BoundaryElement.toComplex x ≠ 0 := by
  set z := BoundaryElement.toComplex x
  have hz0 : z ≠ 0 := fun h0 ↦ hx
    ⟨⟨by linarith [show x 0 = 0 by simpa [z] using congrArg Complex.re h0],
      by linarith [show x 0 = 0 by simpa [z] using congrArg Complex.re h0]⟩,
     by simpa [z] using congrArg Complex.im h0⟩
  refine ⟨?_, hz0⟩
  rw [Complex.slitPlane_eq_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases hx1 : x 1 = 0
  · left
    have hx0_out : ¬ (x 0 ∈ Set.Icc (-1 : ℝ) 1) := fun hmem ↦ hx ⟨hmem, hx1⟩
    have hx0_sq : 1 < x 0 ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx0_out
      rcases hx0_out with hlt | hgt <;> nlinarith
    have hz_eq : z = (x 0 : ℂ) := by apply Complex.ext <;> simp [z, hx1]
    rw [hz_eq, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.ofReal_re]
    linarith [inv_lt_one_of_one_lt₀ hx0_sq]
  · by_cases hx0 : x 0 = 0
    · left
      have hz_eq : z = (x 1 : ℂ) * Complex.I := by apply Complex.ext <;> simp [z, hx0]
      have hz2 : z ^ 2 = -((x 1 ^ 2 : ℝ) : ℂ) := by
        rw [hz_eq, mul_pow, Complex.I_sq]; push_cast; ring
      rw [hz2, inv_neg, sub_neg_eq_add, ← Complex.ofReal_inv, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_re]
      linarith [inv_pos.mpr (sq_pos_of_ne_zero hx1)]
    · right
      have hz2_im : (z ^ 2).im = 2 * x 0 * x 1 := by
        rw [sq, Complex.mul_im]
        simp only [z, BoundaryElement.toComplex_re, BoundaryElement.toComplex_im]; ring
      rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero, Complex.inv_im, div_ne_zero_iff]
      exact ⟨neg_ne_zero.mpr (hz2_im ▸ mul_ne_zero (mul_ne_zero two_ne_zero hx0) hx1),
        ne_of_gt (Complex.normSq_pos.mpr (pow_ne_zero 2 hz0))⟩

private lemma analyticAt_slitComplexPotential {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ slitArcSet) :
    AnalyticAt ℂ (fun z : ℂ ↦ -(1 / 2 : ℂ) * (z - z * (1 - (z ^ 2)⁻¹) ^ (1 / 2 : ℂ)))
      (BoundaryElement.toComplex x) := by
  rcases one_sub_inv_sq_mem_slitPlane hx with ⟨hslit, hz0⟩
  have hbase : AnalyticAt ℂ (fun z : ℂ ↦ 1 - (z ^ 2)⁻¹) (BoundaryElement.toComplex x) :=
    analyticAt_const.sub ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0))
  exact analyticAt_const.mul (analyticAt_id.sub (analyticAt_id.mul
    (hbase.cpow analyticAt_const hslit)))

/-- Exact solution of the exterior open-arc Dirichlet problem Eq. (1) on
$\mathbb{R}^2 \setminus \Gamma$ with $u_D(x) = -x_1 / 2$ on $\Gamma = [-1, 1] \times \{0\}$
(`Examples.tex:10`, `BIE.tex:16–21`). -/
theorem isExteriorArcDirichletSolution_slitExteriorPotential :
    IsExteriorArcDirichletSolution slitArcSet slitExteriorPotential (fun x ↦ -x 0 / 2) := by
  rw [isExteriorArcDirichletSolution_iff]
  have heq_re : slitExteriorPotential = fun y ↦
      ((-(1 / 2 : ℂ) * (BoundaryElement.toComplex y - BoundaryElement.toComplex y *
        (1 - (BoundaryElement.toComplex y ^ 2)⁻¹) ^ (1 / 2 : ℂ)))).re := by
    ext y
    simp only [slitExteriorPotential_apply, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, neg_zero, zero_div,
      zero_mul, sub_zero, Complex.sub_re, BoundaryElement.toComplex_re]
  have heqOn : Set.EqOn slitExteriorPotential (fun x ↦ -x 0 / 2) slitArcSet := fun x hx ↦ by
    have hz_eq : BoundaryElement.toComplex x = (x 0 : ℂ) := by apply Complex.ext <;> simp [hx.2]
    have hsq0 : ((BoundaryElement.toComplex x *
        (1 - (BoundaryElement.toComplex x ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re) ^ 2 = 0 := by
      rw [slitSqrtTerm_re_sq, hz_eq, show (x 0 : ℂ) ^ 2 - 1 = ((x 0 ^ 2 - 1 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith [hx.1.1, hx.1.2]), Complex.ofReal_re]
      ring
    rw [slitExteriorPotential_apply, sq_eq_zero_iff.mp hsq0]; ring
  have hharm : InnerProductSpace.HarmonicOnNhd slitExteriorPotential slitArcSetᶜ := fun x hx ↦ by
    rw [heq_re]; exact harmonicAt_of_complex (analyticAt_slitComplexPotential hx).harmonicAt_re
  refine ⟨hharm, continuous_iff_continuousAt.mpr fun x ↦ ?_, heqOn⟩
  by_cases hx : x ∈ slitArcSet
  · set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      (BoundaryElement.toComplex y * (1 - (BoundaryElement.toComplex y ^ 2)⁻¹) ^ (1 / 2 : ℂ)).re
    have hgx : g x = 0 := by
      have h := heqOn hx; simp only [slitExteriorPotential_apply] at h
      change -(1 / 2 : ℝ) * (x 0 - g x) = -x 0 / 2 at h; linarith
    have hg_cont : ContinuousAt g x := by
      rw [ContinuousAt, hgx]
      set H : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
        Real.sqrt ((‖toComplexLIE y ^ 2 - 1‖ + (toComplexLIE y ^ 2 - 1).re) / 2)
      have hH_cont : Continuous H := by fun_prop
      have hHx : H x = 0 := by
        have hsq := slitSqrtTerm_re_sq (BoundaryElement.toComplex x)
        change g x ^ 2 = _ at hsq; rw [hgx, zero_pow two_ne_zero] at hsq
        dsimp only [H, toComplexLIE_apply]; rw [← hsq, Real.sqrt_zero]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (hHx ▸ hH_cont.continuousAt.tendsto))
      rw [Real.norm_eq_abs]
      have hsq := slitSqrtTerm_re_sq (BoundaryElement.toComplex y)
      change g y ^ 2 = _ at hsq
      refine (Real.sqrt_sq_eq_abs (g y)).symm.trans_le ?_
      dsimp only [H, toComplexLIE_apply]; rw [← hsq]
    exact continuousAt_const.mul
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.sub hg_cont)
  · exact (hharm x hx).1.continuousAt

/-- Decay at infinity of `slitExteriorPotential`: `|slitExteriorPotential x| ≤ (1/2) ‖x‖⁻¹`
for `2 ≤ ‖x‖`, hence `slitExteriorPotential x → 0` along `Filter.cocompact` (`BIE.tex:16–23`,
`Examples.tex:10`). -/
theorem tendsto_slitExteriorPotential_cocompact :
    Filter.Tendsto slitExteriorPotential (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hnorm_top : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖⁻¹)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hnorm_top)
  filter_upwards [(tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 : ℝ))] with x hx
  set z : ℂ := BoundaryElement.toComplex x
  set u : ℂ := 1 - (z ^ 2)⁻¹
  set w : ℂ := u ^ (1 / 2 : ℂ)
  have hz_norm : 2 ≤ ‖z‖ := by simpa [z, BoundaryElement.norm_toComplex] using hx
  have hz_pos : 0 < ‖z‖ := by linarith
  have hu_re : 0 < u.re := by
    have hinv_le : ‖(z ^ 2)⁻¹‖ ≤ (1 / 4 : ℝ) := by
      rw [norm_inv, norm_pow]
      have hsq : (4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
      exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)
    have hre_le : ((z ^ 2)⁻¹).re ≤ 1 / 4 := (Complex.re_le_norm _).trans hinv_le
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_re
  have hw_re_pos : 0 < w.re := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hu0]
    have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
    have hexp : Complex.log u * (1 / 2 : ℂ) =
        ↑(Real.log ‖u‖ / 2) + ↑(u.arg / 2) * Complex.I := by
      rw [Complex.log, show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num]
      push_cast; ring
    rw [hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    have hcos : 0 < Real.cos (u.arg / 2) := by
      refine Real.cos_pos_of_mem_Ioo ?_
      rcases abs_lt.mp harg with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    positivity
  have h1w_norm : 1 ≤ ‖1 + w‖ := by
    have h1 : (1 : ℝ) ≤ (1 + w).re := by
      rw [Complex.add_re, Complex.one_re]; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hprod : (1 - w) * (1 + w) = (z ^ 2)⁻¹ := by
    have hsq : w ^ 2 = u := cpow_half_sq u
    calc (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
      _ = 1 - u := by rw [hsq]
      _ = (z ^ 2)⁻¹ := by dsimp only [u]; ring
  have h1subw : ‖1 - w‖ ≤ ‖z‖⁻¹ ^ 2 := by
    have hnm : ‖1 - w‖ * ‖1 + w‖ = ‖z‖⁻¹ ^ 2 := by
      rw [← norm_mul, hprod, norm_inv, norm_pow, inv_pow]
    have hle : ‖1 - w‖ * 1 ≤ ‖1 - w‖ * ‖1 + w‖ :=
      mul_le_mul_of_nonneg_left h1w_norm (norm_nonneg _)
    linarith
  have hpot : slitExteriorPotential x = -(1 / 2 : ℝ) * (z * (1 - w)).re := by
    rw [slitExteriorPotential_apply]
    have hre : (z * (1 - w)).re = x 0 - (z * w).re := by
      rw [mul_sub, mul_one, Complex.sub_re]
      simp [z]
    rw [hre]
  rw [Real.norm_eq_abs, hpot, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |(z * (1 - w)).re|
      ≤ (1 / 2 : ℝ) * ‖z * (1 - w)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = (1 / 2 : ℝ) * (‖z‖ * ‖1 - w‖) := by rw [norm_mul]
    _ ≤ (1 / 2 : ℝ) * (‖z‖ * ‖z‖⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1subw (norm_nonneg _)) (by norm_num)
    _ = (1 / 2 : ℝ) * ‖x‖⁻¹ := by
        have hmul : ‖z‖ * ‖z‖⁻¹ ^ 2 = ‖z‖⁻¹ := by field_simp [hz_pos.ne']
        have hzn : ‖z‖ = ‖x‖ := by dsimp only [z]; exact BoundaryElement.norm_toComplex x
        rw [hmul, hzn]

/-! ### 2. Subsection 5.2 — Pac-Man-Like Domain (`Examples.tex:107–208`) -/

/-- Uniform extended cubic knot sequence $T_j = (-9 + j) / 6$ ($j = 0, \dots, 18$, matching
$(-9/6, -8/6, \dots, 8/6, 9/6)$) for the Pac-Man-like boundary (`Examples.tex:110–113`). -/
noncomputable def pacmanKnot (j : ℕ) : ℝ := (-9 + (j : ℝ)) / 6

theorem pacmanKnot_def (j : ℕ) : pacmanKnot j = (-9 + (j : ℝ)) / 6 := by rfl
@[simp, grind =] theorem pacmanKnot_apply (j : ℕ) : pacmanKnot j = (-9 + (j : ℝ)) / 6 := by rfl
theorem pacmanKnot_three : pacmanKnot 3 = -1 := by norm_num [pacmanKnot_def]
theorem pacmanKnot_fifteen : pacmanKnot 15 = 1 := by norm_num [pacmanKnot_def]

/-- First coordinates of the 15 cubic control points of the Pac-Man-like domain
(`Examples.tex:184`). -/
noncomputable def pacmanCtrlX : Fin 15 → ℝ :=
  ![-1, -1 / 3, 2 / 5, 7 / 8, 7 / 8, -1 / 25, -1 / 25, 7 / 8, 7 / 8, 2 / 5, -1 / 3, -1, -1,
    -1 / 3, 2 / 5]

theorem pacmanCtrlX_def :
    pacmanCtrlX = ![-1, -1 / 3, 2 / 5, 7 / 8, 7 / 8, -1 / 25, -1 / 25, 7 / 8, 7 / 8, 2 / 5,
      -1 / 3, -1, -1, -1 / 3, 2 / 5] := by rfl

/-- Second coordinates of the 15 cubic control points of the Pac-Man-like domain
(`Examples.tex:185`). -/
noncomputable def pacmanCtrlY : Fin 15 → ℝ :=
  ![-1 / 2, -1, -1, -1 / 2, -1 / 2, 0, 0, 1 / 2, 1 / 2, 1, 1, 1 / 2, -1 / 2, -1, -1]

theorem pacmanCtrlY_def :
    pacmanCtrlY = ![-1 / 2, -1, -1, -1 / 2, -1 / 2, 0, 0, 1 / 2, 1 / 2, 1, 1, 1 / 2, -1 / 2,
      -1, -1] := by rfl

/-- Planar control points $D \in (\mathbb{R}^2)^{15}$ of the Pac-Man-like domain
(`Examples.tex:182–187`). -/
noncomputable def pacmanCtrl (i : Fin 15) : EuclideanSpace ℝ (Fin 2) :=
  !₂[pacmanCtrlX i, pacmanCtrlY i]

theorem pacmanCtrl_def (i : Fin 15) : pacmanCtrl i = !₂[pacmanCtrlX i, pacmanCtrlY i] := by rfl
@[simp, grind =] theorem pacmanCtrl_apply_zero (i : Fin 15) :
    pacmanCtrl i 0 = pacmanCtrlX i := by rfl
@[simp, grind =] theorem pacmanCtrl_apply_one (i : Fin 15) :
    pacmanCtrl i 1 = pacmanCtrlY i := by rfl

/-- Periodic knot compatibility `BSpline.IsPeriodicCompatKnot pacmanKnot 3 15`
(`Examples.tex:110–113`). -/
theorem isPeriodicCompatKnot_pacmanKnot : BSpline.IsPeriodicCompatKnot pacmanKnot 3 15 := by
  rw [BSpline.isPeriodicCompatKnot_iff]
  refine ⟨by decide, fun a b hab ↦ ?_, by norm_num [pacmanKnot_def], fun i _ ↦ ?_⟩
  · simp only [pacmanKnot_apply]; linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  · simp only [pacmanKnot_apply]; push_cast; ring

/-- Closed-curve continuity $\mathbf{F}(-1) = \mathbf{F}(1)$ of the Pac-Man-like B-spline boundary
(`Examples.tex:109–188`). -/
theorem bsplineCurve_pacman_endpoints :
    bsplineCurve pacmanKnot 3 15 pacmanCtrl (-1) = bsplineCurve pacmanKnot 3 15 pacmanCtrl 1 := by
  rw [← pacmanKnot_three, ← pacmanKnot_fifteen]
  refine bsplineCurve_periodic_endpoints isPeriodicCompatKnot_pacmanKnot (by decide) (by decide)
    (by norm_num [pacmanKnot_def]) pacmanCtrl fun i hi ↦ ?_
  interval_cases i <;>
    (ext coord; fin_cases coord <;> norm_num [pacmanCtrl_def, pacmanCtrlX_def, pacmanCtrlY_def])

private lemma pacman_basis_values_neg_quarter :
    BSpline.basis pacmanKnot 3 4 (-1 / 4 : ℝ) = 1 / 48 ∧
    BSpline.basis pacmanKnot 3 5 (-1 / 4 : ℝ) = 23 / 48 ∧
    BSpline.basis pacmanKnot 3 6 (-1 / 4 : ℝ) = 23 / 48 ∧
    BSpline.basis pacmanKnot 3 7 (-1 / 4 : ℝ) = 1 / 48 := by
  simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, pacmanKnot_apply]; norm_num

/-- Exact throat evaluation $\mathbf{F}(-1/4) = (-3/1600, 0)$ (`Examples.tex:203`), confirming
that at $s = -1/4$ the smooth Pac-Man-like boundary passes within distance $3/1600$ to the left of
the singular origin $(0, 0)$ without intersecting $(0, 0)$. -/
theorem bsplineCurve_pacman_neg_quarter :
    bsplineCurve pacmanKnot 3 15 pacmanCtrl (-1 / 4 : ℝ) = !₂[-3 / 1600, 0] := by
  have hspan : (-1 / 4 : ℝ) ∈ Set.Ico (pacmanKnot 7) (pacmanKnot 8) := by norm_num [pacmanKnot_def]
  rw [bsplineCurve_cubic_span isPeriodicCompatKnot_pacmanKnot.monotone (q := 7)
    (by decide) (by decide) pacmanCtrl hspan]
  rcases pacman_basis_values_neg_quarter with ⟨hb4, hb5, hb6, hb7⟩
  change BSpline.basis pacmanKnot 3 4 (-1 / 4 : ℝ) • pacmanCtrl 4 +
      BSpline.basis pacmanKnot 3 5 (-1 / 4 : ℝ) • pacmanCtrl 5 +
      BSpline.basis pacmanKnot 3 6 (-1 / 4 : ℝ) • pacmanCtrl 6 +
      BSpline.basis pacmanKnot 3 7 (-1 / 4 : ℝ) • pacmanCtrl 7 = !₂[-3 / 1600, 0]
  rw [hb4, hb5, hb6, hb7]
  ext coord; fin_cases coord <;> norm_num [pacmanCtrl_def, pacmanCtrlX_def, pacmanCtrlY_def]

/-- Exact Pac-Man Laplace potential $u(x) := \sqrt{(\|x\|_2 - x_1) / 2}$ (`Examples.tex:192`),
globally continuous on $\mathbb{R}^2$ and harmonic outside $[0, \infty) \times \{0\}$. -/
noncomputable def pacmanExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((‖x‖ - x 0) / 2)

theorem pacmanExactSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    pacmanExactSol x = Real.sqrt ((‖x‖ - x 0) / 2) := by rfl
@[simp, grind =] theorem pacmanExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    pacmanExactSol x = Real.sqrt ((‖x‖ - x 0) / 2) := by rfl

/-- Exact normal boundary flux $\phi(r, \vartheta) := \frac{1}{2} r^{-1/2} (-\sin(\vartheta/2) n_1
+ \cos(\vartheta/2) n_2)$ of `pacmanExactSol` (`Examples.tex:197–201`). -/
noncomputable def pacmanExactFlux (r ϑ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ) * (-Real.sin (ϑ / 2) * n 0 + Real.cos (ϑ / 2) * n 1)

theorem pacmanExactFlux_def (r ϑ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    pacmanExactFlux r ϑ n =
      (1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ) * (-Real.sin (ϑ / 2) * n 0 + Real.cos (ϑ / 2) * n 1) := by rfl
@[simp, grind =] theorem pacmanExactFlux_apply (r ϑ : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    pacmanExactFlux r ϑ n =
      (1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ) * (-Real.sin (ϑ / 2) * n 0 + Real.cos (ϑ / 2) * n 1) := by rfl

private lemma norm_polar_vec {r : ℝ} (hr : 0 ≤ r) (ϑ : ℝ) :
    ‖(!₂[r * Real.cos ϑ, r * Real.sin ϑ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq : ‖(!₂[r * Real.cos ϑ, r * Real.sin ϑ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (r * Real.cos ϑ) ^ 2 + (r * Real.sin ϑ) ^ 2
        = r ^ 2 * (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (!₂[r * Real.cos ϑ, r * Real.sin ϑ] : EuclideanSpace ℝ (Fin 2))]

/-- Polar representation
$u(r \cos\vartheta, r \sin\vartheta) = -r^{1/2} \cos\frac{\vartheta + \pi}{2}$ for $r \ge 0$ and
$\vartheta \in [0, 2\pi]$ (`Examples.tex:191–194`). -/
theorem pacmanExactSol_polar {r ϑ : ℝ} (hr : 0 ≤ r) (hϑ : ϑ ∈ Set.Icc 0 (2 * Real.pi)) :
    pacmanExactSol !₂[r * Real.cos ϑ, r * Real.sin ϑ] =
      -r ^ (1 / 2 : ℝ) * Real.cos ((ϑ + Real.pi) / 2) := by
  rw [pacmanExactSol_def, norm_polar_vec hr ϑ]; simp only [Matrix.cons_val_zero]
  have hhalf : (1 - Real.cos ϑ) / 2 = Real.sin (ϑ / 2) ^ 2 := by
    have h := Real.cos_two_mul (ϑ / 2)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at h; linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
  have hsin_nn : 0 ≤ Real.sin (ϑ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hϑ.1], by linarith [hϑ.2]⟩
  have hcos_shift : Real.cos ((ϑ + Real.pi) / 2) = -Real.sin (ϑ / 2) := by
    rw [show (ϑ + Real.pi) / 2 = ϑ / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  rw [show (r - r * Real.cos ϑ) / 2 = r * ((1 - Real.cos ϑ) / 2) by ring, hhalf,
    Real.sqrt_mul hr, Real.sqrt_sq hsin_nn, Real.sqrt_eq_rpow, hcos_shift]
  ring

/-- Global continuity of `pacmanExactSol` on $\mathbb{R}^2$. -/
theorem continuous_pacmanExactSol : Continuous pacmanExactSol := by
  rw [show pacmanExactSol = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ((‖x‖ - EuclideanSpace.proj (0 : Fin 2) x) / 2) by rfl]
  fun_prop

private lemma neg_toComplex_mem_slitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (0 ≤ x 0 ∧ x 1 = 0)) : -BoundaryElement.toComplex x ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases hx1 : x 1 = 0
  · left; simp [lt_of_not_ge fun hge ↦ hx ⟨hge, hx1⟩]
  · right; simp [hx1]

/-- Off the positive real half-axis $[0, \infty) \times \{0\}$, `pacmanExactSol x` coincides with
the real part of the principal complex square root $(-z)^{1/2}$. -/
theorem pacmanExactSol_eq_re_cpow {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (0 ≤ x 0 ∧ x 1 = 0)) :
    pacmanExactSol x = ((-BoundaryElement.toComplex x) ^ (1 / 2 : ℂ)).re := by
  set u := -BoundaryElement.toComplex x
  have hslit : u ∈ Complex.slitPlane := neg_toComplex_mem_slitPlane hx
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hsq : ((u ^ (1 / 2 : ℂ)).re) ^ 2 = (‖x‖ - x 0) / 2 := by
    rw [sq_re_eq_norm_sq_add_re_sq, cpow_half_sq]
    simp only [u, norm_neg, BoundaryElement.norm_toComplex, Complex.neg_re,
      BoundaryElement.toComplex_re]
    ring
  have hre_nonneg : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_re,
      show (Complex.log u * (1 / 2 : ℂ)).im = Complex.arg u / 2 by
        simp [Complex.mul_im, Complex.log_im]; ring]
    have harg_ne_pi : Complex.arg u ≠ Real.pi := fun hpi ↦ by
      rw [Complex.arg_eq_pi_iff] at hpi; rw [Complex.slitPlane_eq_union] at hslit
      rcases hslit with h1 | h2
      · linarith [hpi.1, Set.mem_ofPred.mp h1]
      · exact (Set.mem_ofPred.mp h2) hpi.2
    have harg_lt : Complex.arg u < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi u) harg_ne_pi
    have harg_gt : -Real.pi < Complex.arg u := Complex.neg_pi_lt_arg u
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  rw [pacmanExactSol_def, ← hsq, Real.sqrt_sq hre_nonneg]

/-- Harmonicity of `pacmanExactSol` on $\mathbb{R}^2 \setminus ([0, \infty) \times \{0\})$
(`Examples.tex:191–194`). -/
theorem harmonicOnNhd_pacmanExactSol :
    InnerProductSpace.HarmonicOnNhd pacmanExactSol
      {x : EuclideanSpace ℝ (Fin 2) | ¬ (0 ≤ x 0 ∧ x 1 = 0)} := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ¬ (0 ≤ x 0 ∧ x 1 = 0)} :=
    ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).isOpen_compl
  intro x hx
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ (-z) ^ (1 / 2 : ℂ)) (BoundaryElement.toComplex x) :=
    analyticAt_id.neg.cpow analyticAt_const (neg_toComplex_mem_slitPlane hx)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr (harmonicAt_of_complex hana.harmonicAt_re)
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact pacmanExactSol_eq_re_cpow hy

/-- `pacmanExactSol` solves the interior Dirichlet Laplace problem Eq. (2) on any
Pac-Man-like domain $\Omega$ with boundary $\Gamma$ avoiding $[0, \infty) \times \{0\}$
(`Examples.tex:191–203`). -/
theorem isInteriorDirichletSolution_pacmanExactSol
    {Ω Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∪ Γ ⊆ {x | ¬ (0 ≤ x 0 ∧ x 1 = 0)}) :
    IsInteriorDirichletSolution Ω Γ pacmanExactSol pacmanExactSol :=
  (isInteriorDirichletSolution_iff Ω Γ pacmanExactSol pacmanExactSol).mpr
    ⟨harmonicOnNhd_pacmanExactSol.mono (Set.subset_union_left.trans hΩ),
      continuous_pacmanExactSol.continuousOn, Set.eqOn_refl _ _⟩

private lemma hasFDerivAt_euclidean_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    dsimp only [id_eq] at hinner
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y y) = fun y ↦ ‖y‖ ^ 2 by
      ext y; exact real_inner_self_eq_norm_sq y] at hinner
    refine hinner.congr_fderiv (by ext v; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_apply, innerSL_apply_apply, real_inner_comm v x, smul_eq_mul]; ring)
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm]
  refine ((Real.hasDerivAt_sqrt (sq_pos_of_pos hnx).ne').comp_hasFDerivAt x hsq).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hnx.le]
  field_simp [hnx.ne']

/-- Exact Fréchet directional derivative of `pacmanExactSol` at $(r \cos\vartheta, r \sin\vartheta)$
along $n \in \mathbb{R}^2$ for $r > 0$ and $\vartheta \in (0, 2\pi)$, matching Eq. (5)
flux formula (`Examples.tex:197–201`). -/
theorem fderiv_pacmanExactSol_polar {r ϑ : ℝ} (hr : 0 < r)
    (hϑ : ϑ ∈ Set.Ioo 0 (2 * Real.pi)) (n : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ pacmanExactSol !₂[r * Real.cos ϑ, r * Real.sin ϑ]) n = pacmanExactFlux r ϑ n := by
  set x : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos ϑ, r * Real.sin ϑ]
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hnx : ‖x‖ = r := norm_polar_vec hr.le ϑ
  have hx_ne : x ≠ 0 := fun h0 ↦ hr.ne' (by simpa [h0] using hnx.symm)
  have hsin_pos : 0 < Real.sin (ϑ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2])
  have hcos2 : Real.cos ϑ = 1 - 2 * Real.sin (ϑ / 2) ^ 2 := by
    have h := Real.cos_two_mul (ϑ / 2)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at h; linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
  have hsin2 : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    have h := Real.sin_two_mul (ϑ / 2); rwa [show 2 * (ϑ / 2) = ϑ by ring] at h
  have hval : (‖x‖ - x 0) / 2 = r * Real.sin (ϑ / 2) ^ 2 := by
    rw [hnx, show x 0 = r * Real.cos ϑ from rfl, hcos2]; ring
  have hval_pos : 0 < (‖x‖ - x 0) / 2 := by rw [hval]; positivity
  have he0_inner : ∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ y = y 0 := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (innerSL ℝ e₀) x :=
    (innerSL ℝ e₀).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (he0_inner y).symm)
  have hinner_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ - y 0) / 2)
      ((1 / 2 : ℝ) • (‖x‖⁻¹ • innerSL ℝ x - innerSL ℝ e₀)) x :=
    (((hasFDerivAt_euclidean_norm hx_ne).sub hp0).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hcomp := (Real.hasDerivAt_sqrt hval_pos.ne').comp_hasFDerivAt x hinner_fd
  change HasFDerivAt pacmanExactSol _ x at hcomp
  rw [hcomp.fderiv]
  simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, he0_inner]
  rw [hval, Real.sqrt_mul hr.le, Real.sqrt_sq hsin_pos.le, hnx]
  have hix : inner ℝ x n = r * Real.cos ϑ * n 0 + r * Real.sin ϑ * n 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change n 0 * star (r * Real.cos ϑ) + n 1 * star (r * Real.sin ϑ) = _
    simp only [star_trivial]; ring
  have hrpow : r ^ (-1 / 2 : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  rw [hix, pacmanExactFlux_def, hrpow, hcos2, hsin2]
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hr.ne', hsr, hsin_pos.ne']; ring

/-! ### 3. Subsection 5.3 — Smooth L-Shaped Domain (`Examples.tex:248–410`) -/

/-- Uniform extended cubic knot sequence $T_j = (-13 + j) / 10$ ($j = 0, \dots, 26$, matching
$(-13/10, -12/10, \dots, 12/10, 13/10)$) for the smooth L-shaped domain
(`Examples.tex:250–259`). -/
noncomputable def lshapeKnot (j : ℕ) : ℝ := (-13 + (j : ℝ)) / 10

theorem lshapeKnot_def (j : ℕ) : lshapeKnot j = (-13 + (j : ℝ)) / 10 := by rfl
@[simp, grind =] theorem lshapeKnot_apply (j : ℕ) : lshapeKnot j = (-13 + (j : ℝ)) / 10 := by rfl
theorem lshapeKnot_three : lshapeKnot 3 = -1 := by norm_num [lshapeKnot_def]
theorem lshapeKnot_twentyThree : lshapeKnot 23 = 1 := by norm_num [lshapeKnot_def]

/-- Corner-smoothing parameter $\varepsilon := 1 / 50$ of the L-shaped domain
(`Examples.tex:366`). -/
noncomputable def lshapeEps : ℝ := 1 / 50

theorem lshapeEps_def : lshapeEps = 1 / 50 := by rfl
@[simp, grind =] theorem lshapeEps_eq : lshapeEps = 1 / 50 := by rfl

/-- Complementary corner-smoothing parameter $\bar\varepsilon := 49 / 50$ of the L-shaped domain
(`Examples.tex:366`). -/
noncomputable def lshapeEpsBar : ℝ := 49 / 50

theorem lshapeEpsBar_def : lshapeEpsBar = 49 / 50 := by rfl
@[simp, grind =] theorem lshapeEpsBar_eq : lshapeEpsBar = 49 / 50 := by rfl

/-- First coordinates of the 23 cubic control points of the smooth L-shaped domain
(`Examples.tex:359`). -/
noncomputable def lshapeCtrlX : Fin 23 → ℝ :=
  ![0, 0, 0, 0, -lshapeEps, -lshapeEpsBar, -1, -1, -1, -1, -1, -lshapeEpsBar, 0, lshapeEpsBar, 1,
    1, 1, 1, lshapeEpsBar, lshapeEps, 0, 0, 0]

theorem lshapeCtrlX_def :
    lshapeCtrlX = ![0, 0, 0, 0, -lshapeEps, -lshapeEpsBar, -1, -1, -1, -1, -1, -lshapeEpsBar, 0,
      lshapeEpsBar, 1, 1, 1, 1, lshapeEpsBar, lshapeEps, 0, 0, 0] := by rfl

/-- Second coordinates of the 23 cubic control points of the smooth L-shaped domain
(`Examples.tex:361`). -/
noncomputable def lshapeCtrlY : Fin 23 → ℝ :=
  ![0, lshapeEps, lshapeEpsBar, 1, 1, 1, 1, lshapeEpsBar, 0, -lshapeEpsBar, -1, -1, -1, -1, -1,
    -lshapeEpsBar, -lshapeEps, 0, 0, 0, 0, lshapeEps, lshapeEpsBar]

theorem lshapeCtrlY_def :
    lshapeCtrlY = ![0, lshapeEps, lshapeEpsBar, 1, 1, 1, 1, lshapeEpsBar, 0, -lshapeEpsBar, -1, -1,
      -1, -1, -1, -lshapeEpsBar, -lshapeEps, 0, 0, 0, 0, lshapeEps, lshapeEpsBar] := by rfl

/-- Planar control points $D \in (\mathbb{R}^2)^{23}$ of the smooth L-shaped domain
(`Examples.tex:357–366`). -/
noncomputable def lshapeCtrl (i : Fin 23) : EuclideanSpace ℝ (Fin 2) :=
  !₂[lshapeCtrlX i, lshapeCtrlY i]

theorem lshapeCtrl_def (i : Fin 23) : lshapeCtrl i = !₂[lshapeCtrlX i, lshapeCtrlY i] := by rfl
@[simp, grind =] theorem lshapeCtrl_apply_zero (i : Fin 23) :
    lshapeCtrl i 0 = lshapeCtrlX i := by rfl
@[simp, grind =] theorem lshapeCtrl_apply_one (i : Fin 23) :
    lshapeCtrl i 1 = lshapeCtrlY i := by rfl

/-- Periodic knot compatibility `BSpline.IsPeriodicCompatKnot lshapeKnot 3 23`
(`Examples.tex:250–259`). -/
theorem isPeriodicCompatKnot_lshapeKnot : BSpline.IsPeriodicCompatKnot lshapeKnot 3 23 := by
  rw [BSpline.isPeriodicCompatKnot_iff]
  refine ⟨by decide, fun a b hab ↦ ?_, by norm_num [lshapeKnot_def], fun i _ ↦ ?_⟩
  · simp only [lshapeKnot_apply]; linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  · simp only [lshapeKnot_apply]; push_cast; ring

/-- Closed-curve continuity $\mathbf{F}(-1) = \mathbf{F}(1)$ of the smooth L-shaped B-spline
boundary (`Examples.tex:250–366`). -/
theorem bsplineCurve_lshape_endpoints :
    bsplineCurve lshapeKnot 3 23 lshapeCtrl (-1) = bsplineCurve lshapeKnot 3 23 lshapeCtrl 1 := by
  rw [← lshapeKnot_three, ← lshapeKnot_twentyThree]
  refine bsplineCurve_periodic_endpoints isPeriodicCompatKnot_lshapeKnot (by decide) (by decide)
    (by norm_num [lshapeKnot_def]) lshapeCtrl fun i hi ↦ ?_
  interval_cases i <;>
    (ext coord; fin_cases coord <;> norm_num [lshapeCtrl_def, lshapeCtrlX_def, lshapeCtrlY_def])

private lemma lshape_basis_values_nine_tenths :
    BSpline.basis lshapeKnot 3 19 (9 / 10 : ℝ) = 1 / 6 ∧
    BSpline.basis lshapeKnot 3 20 (9 / 10 : ℝ) = 2 / 3 ∧
    BSpline.basis lshapeKnot 3 21 (9 / 10 : ℝ) = 1 / 6 ∧
    BSpline.basis lshapeKnot 3 22 (9 / 10 : ℝ) = 0 := by
  simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, lshapeKnot_apply]; norm_num

/-- Exact re-entrant corner evaluation $\mathbf{F}(9/10) = (1/300, 1/300)$ (`Examples.tex:384,
409`), explaining the sharp peak of $\phi$ near $s = 9/10$ adjacent to the pole
$(1/250, 1/250)$. -/
theorem bsplineCurve_lshape_nine_tenths :
    bsplineCurve lshapeKnot 3 23 lshapeCtrl (9 / 10 : ℝ) = !₂[1 / 300, 1 / 300] := by
  have hspan : (9 / 10 : ℝ) ∈ Set.Ico (lshapeKnot 22) (lshapeKnot 23) := by
    norm_num [lshapeKnot_def]
  rw [bsplineCurve_cubic_span isPeriodicCompatKnot_lshapeKnot.monotone (q := 22)
    (by decide) (by decide) lshapeCtrl hspan]
  rcases lshape_basis_values_nine_tenths with ⟨hb19, hb20, hb21, hb22⟩
  change BSpline.basis lshapeKnot 3 19 (9 / 10 : ℝ) • lshapeCtrl 19 +
      BSpline.basis lshapeKnot 3 20 (9 / 10 : ℝ) • lshapeCtrl 20 +
      BSpline.basis lshapeKnot 3 21 (9 / 10 : ℝ) • lshapeCtrl 21 +
      BSpline.basis lshapeKnot 3 22 (9 / 10 : ℝ) • lshapeCtrl 22 = !₂[1 / 300, 1 / 300]
  rw [hb19, hb20, hb21, hb22]
  ext coord; fin_cases coord <;> norm_num [lshapeCtrl_def, lshapeCtrlX_def, lshapeCtrlY_def]

/-- Shift vector $\boldsymbol{\delta} := -\frac{1}{250}(1, 1)^\top$ placing the logarithmic pole
$-\boldsymbol{\delta} = (1/250, 1/250)$ just outside the re-entrant corner (`Examples.tex:384`). -/
noncomputable def lshapeShift : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 250, -1 / 250]

theorem lshapeShift_def : lshapeShift = !₂[-1 / 250, -1 / 250] := by rfl
@[simp, grind =] theorem lshapeShift_apply_zero : lshapeShift 0 = -1 / 250 := by rfl
@[simp, grind =] theorem lshapeShift_apply_one : lshapeShift 1 = -1 / 250 := by rfl

/-- Exact coordinate offset $-\boldsymbol{\delta} - \mathbf{F}(9/10) = (1/1500, 1/1500)$ between
the logarithmic singularity $-\boldsymbol{\delta}$ and the re-entrant corner vertex
(`Examples.tex:384`). -/
theorem neg_lshapeShift_sub_bsplineCurve_nine_tenths :
    -lshapeShift - bsplineCurve lshapeKnot 3 23 lshapeCtrl (9 / 10 : ℝ) =
      !₂[1 / 1500, 1 / 1500] := by
  rw [bsplineCurve_lshape_nine_tenths]; ext coord; fin_cases coord <;> norm_num [lshapeShift_def]

/-- Exact Laplace solution $u(\mathbf{x}) := \frac{1}{2} \log\|\mathbf{x} +
\boldsymbol{\delta}\|_2^2$ on the smooth L-shaped domain (`Examples.tex:371`). -/
noncomputable def lshapeExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Real.log (‖x + lshapeShift‖ ^ 2)

theorem lshapeExactSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactSol x = (1 / 2 : ℝ) * Real.log (‖x + lshapeShift‖ ^ 2) := by rfl
@[simp, grind =] theorem lshapeExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactSol x = (1 / 2 : ℝ) * Real.log (‖x + lshapeShift‖ ^ 2) := by rfl

/-- Exact normal boundary flux $\phi(\mathbf{x}) := \frac{(\mathbf{x} + \boldsymbol{\delta})^\top
\mathbf{n}(\mathbf{x})}{\|\mathbf{x} + \boldsymbol{\delta}\|_2^2}$ (`Examples.tex:382`). -/
noncomputable def lshapeExactFlux (x n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (x + lshapeShift) n / ‖x + lshapeShift‖ ^ 2

theorem lshapeExactFlux_def (x n : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactFlux x n = inner ℝ (x + lshapeShift) n / ‖x + lshapeShift‖ ^ 2 := by rfl
@[simp, grind =] theorem lshapeExactFlux_apply (x n : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactFlux x n = inner ℝ (x + lshapeShift) n / ‖x + lshapeShift‖ ^ 2 := by rfl

/-- Exact bridge identifying `lshapeExactSol x` with `logKernel x (-lshapeShift)`
(`Examples.tex:371`, `BIE.tex:47`). -/
theorem lshapeExactSol_eq_logKernel (x : EuclideanSpace ℝ (Fin 2)) :
    lshapeExactSol x = logKernel x (-lshapeShift) := by
  rw [lshapeExactSol_def, logKernel_def, sub_neg_eq_add]
  by_cases hx : x + lshapeShift = 0
  · simp [hx]
  · rw [Real.log_pow, Nat.cast_ofNat]; ring

/-- Harmonicity of `lshapeExactSol` on $\mathbb{R}^2 \setminus \{-\boldsymbol{\delta}\}$
(`Examples.tex:368–372`). -/
theorem harmonicOnNhd_lshapeExactSol :
    InnerProductSpace.HarmonicOnNhd lshapeExactSol {-lshapeShift}ᶜ := by
  intro x hx
  have hsum_ne : x + lshapeShift ≠ 0 := fun h0 ↦ hx (eq_neg_of_add_eq_zero_left h0)
  have hz_ne : BoundaryElement.toComplex x + BoundaryElement.toComplex lshapeShift ≠ 0 := by
    rw [← BoundaryElement.toComplex_add]
    exact fun h0 ↦ hsum_ne (BoundaryElement.toComplex_injective
      (h0.trans BoundaryElement.toComplex_zero.symm))
  have hana : AnalyticAt ℂ (fun w : ℂ ↦ w + BoundaryElement.toComplex lshapeShift)
      (BoundaryElement.toComplex x) := analyticAt_id.add analyticAt_const
  have hharm := harmonicAt_of_complex (hana.harmonicAt_log_norm hz_ne)
  have heq : lshapeExactSol = fun y ↦
      Real.log ‖BoundaryElement.toComplex y + BoundaryElement.toComplex lshapeShift‖ := by
    ext y; rw [lshapeExactSol_eq_logKernel, logKernel_def, sub_neg_eq_add,
      ← BoundaryElement.toComplex_add, BoundaryElement.norm_toComplex]
  rwa [heq]

/-- `lshapeExactSol` solves the interior Dirichlet Laplace problem Eq. (2) on any
domain $\Omega$ with boundary $\Gamma$ avoiding the pole $-\boldsymbol{\delta}$
(`Examples.tex:368–384`). -/
theorem isInteriorDirichletSolution_lshapeExactSol
    {Ω Γ : Set (EuclideanSpace ℝ (Fin 2))} (hpole : -lshapeShift ∉ Ω ∪ Γ) :
    IsInteriorDirichletSolution Ω Γ lshapeExactSol lshapeExactSol := by
  have hsub : Ω ∪ Γ ⊆ {-lshapeShift}ᶜ := fun _ hy heq ↦
    hpole (Set.mem_singleton_iff.mp heq ▸ hy)
  exact (isInteriorDirichletSolution_iff Ω Γ lshapeExactSol lshapeExactSol).mpr
    ⟨harmonicOnNhd_lshapeExactSol.mono (Set.subset_union_left.trans hsub),
      (harmonicOnNhd_lshapeExactSol.mono hsub).continuousOn, Set.eqOn_refl _ _⟩

/-- Fréchet derivative of `lshapeExactSol` away from $-\boldsymbol{\delta}$
(`Examples.tex:371–382`). -/
theorem hasFDerivAt_lshapeExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ -lshapeShift) :
    HasFDerivAt lshapeExactSol
      ((‖x + lshapeShift‖ ^ 2)⁻¹ • innerSL ℝ (x + lshapeShift)) x := by
  have hfun : lshapeExactSol = fun y ↦ logKernel (-lshapeShift) y := by
    ext y; rw [lshapeExactSol_eq_logKernel, logKernel_comm]
  rw [hfun]
  refine (hasFDerivAt_logKernel_right hx.symm).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_neg_eq_add,
    ← neg_sub x (-lshapeShift), norm_neg, sub_neg_eq_add]

/-- Exact Fréchet directional derivative `(fderiv ℝ lshapeExactSol x) n = lshapeExactFlux x n` for
all $x \ne -\boldsymbol{\delta}$ (`Examples.tex:382`). -/
theorem fderiv_lshapeExactSol_apply {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ -lshapeShift)
    (n : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ lshapeExactSol x) n = lshapeExactFlux x n := by
  rw [(hasFDerivAt_lshapeExactSol hx).fderiv, lshapeExactFlux_def,
    smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

end Papers.arxiv_1807_03563
