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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1807_03563.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parametric Kernel Splitting and Double-Layer Regularity (`arXiv:1807.03563v2`)

Formalizes the parametric logarithmic kernel splitting for open and closed boundary curves and the
double-layer kernel regularity on $C^2$ open and closed curves:

1. **Parametric kernel splitting (`Quadrature.tex`, Section 4.1)**:
   * Parametric distance splitting $\delta(s, t)$ for open curves (`openDistSplit`) and closed
     curves (`closedDistSplit`, unified as `distSplit`), together with the three-factor product and
     logarithmic sum decompositions.
   * Singular logarithmic factor $K_2(s, t) = \log \delta(s, t)$ (`singularSplitKernel`), raw
     off-diagonal geometric factor `rawGeomSplitKernel`, and continuously extended geometric kernel
     $K_1(s, t)$ (`geomSplitKernel`) evaluating cleanly to $\log J(s)$ on $s = t$ and to
     $\log(J(s)/2)$ at $|s - t| = b - a$ for closed curves.
   * Exact off-diagonal additive splitting
     $U(\mathbf{F}(s), \mathbf{F}(t)) = K_1(s, t) + K_2(s, t)$, diagonal limit
     $\lim_{t \to s} K_1(s, t) = \log J(s)$, closed-curve endpoint-period limits
     $\lim_{s - t \to \pm(b - a)} K_1(s, t) = \log(J(a)/2)$, joint continuity of `geomSplitKernel`
     on $[a, b]^2$, and Galerkin double-integral splitting
     $I^{(i,j)} = I_{K_1}^{(i,j)} + I_{K_2}^{(i,j)}$.
2. **Double-layer regularity on $C^2$ curves (`Quadrature.tex:191–194`)**:
   * Continuous diagonal and closed-curve periodic-seam extension `beta2ExtendedKernel` of the
     normal-derivative kernel $\frac{\partial U}{\partial n_y}(\mathbf{F}(s), \mathbf{F}(t))$
     across $s = t$ (and $|s - t| = b - a$ for closed curves) with limiting value
     $-\langle \mathbf{F}''(s), \mathbf{n}(s) \rangle / (2 \|\mathbf{F}'(s)\|^2)$, plus joint
     continuity `continuousOn_beta2ExtendedKernel_open`, `continuousOn_beta2ExtendedKernel_closed`,
     and `continuousOn_beta2ExtendedKernel` on $[a, b]^2$.

## Main declarations

* `Papers.«arxiv-1807.03563».openDistSplit`, `Papers.«arxiv-1807.03563».closedDistSplit`,
  `Papers.«arxiv-1807.03563».distSplit`
* `Papers.«arxiv-1807.03563».singularSplitKernel`, `Papers.«arxiv-1807.03563».rawGeomSplitKernel`,
  `Papers.«arxiv-1807.03563».geomSplitKernel`
* `Papers.«arxiv-1807.03563».localDoubleIntegral`,
  `Papers.«arxiv-1807.03563».splitDoubleIntegralK1`,
  `Papers.«arxiv-1807.03563».splitDoubleIntegralK2`
* `Papers.«arxiv-1807.03563».beta2ExtendedKernel`,
  `Papers.«arxiv-1807.03563».continuousOn_beta2ExtendedKernel_open`,
  `Papers.«arxiv-1807.03563».continuousOn_beta2ExtendedKernel_closed`,
  `Papers.«arxiv-1807.03563».continuousOn_beta2ExtendedKernel`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v2`, lines 38–86):
  Eq. (17), kernel splitting $U(\mathbf{F}(s), \mathbf{F}(t)) = K_1(s, t) + K_2(s, t)$,
  $\delta(s, t)$, diagonal and period limits, and Eq. (18).
* `Quadrature.tex` (`arXiv:1807.03563v2`, lines 191–194):
  regularity of $\boldsymbol{\beta}_2$ entries for $\mathbf{F} \in C^2[a, b]$ (open and closed).
-/

public section

open Filter Finset MeasureTheory Topology
open scoped BigOperators ContDiff Interval Real

namespace Papers.arxiv_1807_03563

/-! ### 1. Parametric Distance Splitting $\delta(s, t)$ (`Quadrature.tex:66–73, 221`) -/

/-- Parametric distance factor $\delta(s, t) := |s - t|$ for an open boundary curve. -/
def openDistSplit (s t : ℝ) : ℝ := |s - t|

theorem openDistSplit_def (s t : ℝ) : openDistSplit s t = |s - t| := by rfl

@[simp, grind =]
theorem openDistSplit_apply (s t : ℝ) : openDistSplit s t = |s - t| := by rfl

/-- Parametric distance factor $\delta(s, t) := |s - t| \, |(s - t)^2 - (b - a)^2| / (b - a)^2$
for a closed boundary curve parametrized on $[a, b]$. -/
noncomputable def closedDistSplit (a b s t : ℝ) : ℝ :=
  |s - t| * |(s - t) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2

theorem closedDistSplit_def (a b s t : ℝ) :
    closedDistSplit a b s t = |s - t| * |(s - t) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 := by rfl

@[simp, grind =]
theorem closedDistSplit_apply (a b s t : ℝ) :
    closedDistSplit a b s t = |s - t| * |(s - t) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 := by rfl

/-- Equivalent negative-integer power representation $\delta(s, t) = |s - t| \, |(s - t)^2 -
\gamma^2| \, \gamma^{-2}$ with $\gamma = b - a$. -/
theorem closedDistSplit_eq_zpow (a b s t : ℝ) :
    closedDistSplit a b s t = |s - t| * |(s - t) ^ 2 - (b - a) ^ 2| * (b - a) ^ (-2 : ℤ) := by
  rw [closedDistSplit_def, div_eq_mul_inv, zpow_neg, zpow_ofNat]

/-- Unified parametric distance splitting $\delta(s, t)$ dispatching between open (`false`) and
closed (`true`) boundary curves on $[a, b]$. -/
noncomputable def distSplit (isClosed : Bool) (a b s t : ℝ) : ℝ :=
  if isClosed then closedDistSplit a b s t else openDistSplit s t

theorem distSplit_def (isClosed : Bool) (a b s t : ℝ) :
    distSplit isClosed a b s t =
      if isClosed then closedDistSplit a b s t else openDistSplit s t := by rfl

@[simp, grind =]
theorem distSplit_false (a b s t : ℝ) : distSplit false a b s t = openDistSplit s t := by rfl

@[simp, grind =]
theorem distSplit_true (a b s t : ℝ) : distSplit true a b s t = closedDistSplit a b s t := by rfl

/-- Translation invariance of $\delta(s, t)$ under simultaneous shift $(s, t) \mapsto
(s + \xi, t + \xi)$. -/
theorem distSplit_add_right (isClosed : Bool) (a b s t ξ : ℝ) :
    distSplit isClosed a b (s + ξ) (t + ξ) = distSplit isClosed a b s t := by
  cases isClosed <;> simp [add_sub_add_right_eq_sub]

/-- Three-factor product decomposition $\delta(s, t) = |s - t| \cdot \frac{|(s - t) + \gamma|}
{\gamma} \cdot \frac{|(s - t) - \gamma|}{\gamma}$ with $\gamma = b - a$. -/
theorem closedDistSplit_eq_mul_factors (a b s t : ℝ) :
    closedDistSplit a b s t =
      |s - t| * (|(s - t) + (b - a)| / (b - a)) * (|(s - t) - (b - a)| / (b - a)) := by
  rw [closedDistSplit_def, show (s - t) ^ 2 - (b - a) ^ 2 =
      ((s - t) + (b - a)) * ((s - t) - (b - a)) by ring, abs_mul,
    mul_assoc |s - t|, div_mul_div_comm, ← sq, mul_div_assoc]

/-- Strict positivity of `closedDistSplit a b s t` away from $s = t$ and $|s - t| = b - a$ when
$a < b$. -/
theorem closedDistSplit_pos {a b s t : ℝ} (hab : a < b) (hst : s ≠ t)
    (hper : |s - t| ≠ b - a) : 0 < closedDistSplit a b s t := by
  rw [closedDistSplit_def]
  have hγ : 0 < b - a := sub_pos.mpr hab
  have h2 : (s - t) ^ 2 - (b - a) ^ 2 ≠ 0 := fun heq ↦ hper <|
    (sq_eq_sq₀ (abs_nonneg _) hγ.le).mp (by rw [sq_abs]; linarith)
  exact div_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hst)) (abs_pos.mpr h2)) (sq_pos_of_pos hγ)

/-- Logarithmic three-term sum decomposition of $\log \delta(s, t)$ for closed curves ($a < b$,
$s \ne t$, $|s - t| \ne b - a$). -/
theorem log_closedDistSplit {a b s t : ℝ} (hab : a < b) (hst : s ≠ t)
    (hper : |s - t| ≠ b - a) :
    Real.log (closedDistSplit a b s t) =
      Real.log |s - t| + Real.log (|(s - t) + (b - a)| / (b - a)) +
        Real.log (|(s - t) - (b - a)| / (b - a)) := by
  have hγ : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  have hp : 0 < |(s - t) + (b - a)| / (b - a) := div_pos (abs_pos.mpr fun heq ↦
    hper (by rw [show s - t = -(b - a) by linarith, abs_neg, abs_of_pos hγ])) hγ
  have hm : 0 < |(s - t) - (b - a)| / (b - a) := div_pos (abs_pos.mpr fun heq ↦
    hper (by rw [show s - t = b - a by linarith, abs_of_pos hγ])) hγ
  rw [closedDistSplit_eq_mul_factors, Real.log_mul (mul_pos h1 hp).ne' hm.ne',
    Real.log_mul h1.ne' hp.ne']

/-! ### 2. Split Kernels $K_1, K_2$, Limits, Continuity, and Double-Integral Splitting -/

/-- Singular logarithmic split kernel $K_2(s, t) := \log \delta(s, t)$. -/
noncomputable def singularSplitKernel (isClosed : Bool) (a b s t : ℝ) : ℝ :=
  Real.log (distSplit isClosed a b s t)

theorem singularSplitKernel_def (isClosed : Bool) (a b s t : ℝ) :
    singularSplitKernel isClosed a b s t = Real.log (distSplit isClosed a b s t) := by rfl

@[simp, grind =]
theorem singularSplitKernel_apply (isClosed : Bool) (a b s t : ℝ) :
    singularSplitKernel isClosed a b s t = Real.log (distSplit isClosed a b s t) := by rfl

/-- Translation invariance of $K_2(s, t)$ under $(s, t) \mapsto (s + \xi, t + \xi)$. -/
theorem singularSplitKernel_add_right (isClosed : Bool) (a b s t ξ : ℝ) :
    singularSplitKernel isClosed a b (s + ξ) (t + ξ) = singularSplitKernel isClosed a b s t := by
  rw [singularSplitKernel_def, singularSplitKernel_def, distSplit_add_right]

/-- Raw off-diagonal geometric split kernel $\frac{1}{2} \log(\|\mathbf{F}(s) - \mathbf{F}(t)\|^2
/ \delta(s, t)^2)$. -/
noncomputable def rawGeomSplitKernel (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (‖F s - F t‖ ^ 2 / (distSplit isClosed a b s t) ^ 2)

theorem rawGeomSplitKernel_def (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) :
    rawGeomSplitKernel isClosed F a b s t =
      (1 / 2 : ℝ) * Real.log (‖F s - F t‖ ^ 2 / (distSplit isClosed a b s t) ^ 2) := by rfl

@[simp, grind =]
theorem rawGeomSplitKernel_apply (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) :
    rawGeomSplitKernel isClosed F a b s t =
      (1 / 2 : ℝ) * Real.log (‖F s - F t‖ ^ 2 / (distSplit isClosed a b s t) ^ 2) := by rfl

/-- Continuously extended geometric split kernel $K_1(s, t)$, equal to $\log J(s)$ on the diagonal
$s = t$, to $\log(J(s)/2)$ on the closed-curve endpoint period $|s - t| = b - a$, and to
`rawGeomSplitKernel` elsewhere. -/
noncomputable def geomSplitKernel (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) : ℝ :=
  if s = t then Real.log (BoundaryElement.curveSpeed FDeriv s)
  else if isClosed ∧ |s - t| = b - a then Real.log (BoundaryElement.curveSpeed FDeriv s / 2)
  else rawGeomSplitKernel isClosed F a b s t

theorem geomSplitKernel_def (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) :
    geomSplitKernel isClosed F FDeriv a b s t =
      if s = t then Real.log (BoundaryElement.curveSpeed FDeriv s)
      else if isClosed ∧ |s - t| = b - a then Real.log (BoundaryElement.curveSpeed FDeriv s / 2)
      else rawGeomSplitKernel isClosed F a b s t := by rfl

@[simp, grind =]
theorem geomSplitKernel_self (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s : ℝ) :
    geomSplitKernel isClosed F FDeriv a b s s = Real.log (BoundaryElement.curveSpeed FDeriv s) := by
  simp [geomSplitKernel_def]

theorem geomSplitKernel_false_of_ne (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    {s t : ℝ} (hst : s ≠ t) :
    geomSplitKernel false F FDeriv a b s t = rawGeomSplitKernel false F a b s t := by
  simp [geomSplitKernel_def, hst]

theorem geomSplitKernel_true_of_period (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) {a b s t : ℝ}
    (hst : s ≠ t) (hper : |s - t| = b - a) :
    geomSplitKernel true F FDeriv a b s t =
      Real.log (BoundaryElement.curveSpeed FDeriv s / 2) := by
  simp [geomSplitKernel_def, hst, hper]

theorem geomSplitKernel_true_of_ne (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) {a b s t : ℝ}
    (hst : s ≠ t) (hper : |s - t| ≠ b - a) :
    geomSplitKernel true F FDeriv a b s t = rawGeomSplitKernel true F a b s t := by
  simp [geomSplitKernel_def, hst, hper]

/-- Symmetry $K_1(s, t) = K_1(t, s)$ on $[a, b]^2$ for closed curves with $F'(a) = F'(b)$. -/
theorem geomSplitKernel_true_comm_on_Icc
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s t : ℝ}
    (hdab : FDeriv a = FDeriv b)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    geomSplitKernel true F FDeriv a b s t = geomSplitKernel true F FDeriv a b t s := by
  by_cases hst : s = t
  · rw [hst]
  · have hts : t ≠ s := Ne.symm hst
    by_cases hper : |s - t| = b - a
    · have hper' : |t - s| = b - a := by rwa [abs_sub_comm]
      rw [geomSplitKernel_true_of_period F FDeriv hst hper,
        geomSplitKernel_true_of_period F FDeriv hts hper',
        BoundaryElement.curveSpeed_def, BoundaryElement.curveSpeed_def]
      rcases le_or_gt (s - t) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hper
        rw [show s = a by linarith [hs.1, ht.2], show t = b by linarith [hs.1, ht.2], hdab]
      · rw [abs_of_pos hgt] at hper
        rw [show s = b by linarith [hs.2, ht.1], show t = a by linarith [hs.2, ht.1], hdab]
    · have hper' : |t - s| ≠ b - a := by rwa [abs_sub_comm]
      rw [geomSplitKernel_true_of_ne F FDeriv hst hper,
        geomSplitKernel_true_of_ne F FDeriv hts hper',
        rawGeomSplitKernel_def, rawGeomSplitKernel_def, distSplit_true, distSplit_true,
        closedDistSplit_def, closedDistSplit_def, norm_sub_rev, abs_sub_comm,
        show (t - s) ^ 2 = (s - t) ^ 2 by ring]

private lemma half_log_sq_div_sq_add_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1 / 2 : ℝ) * Real.log (x ^ 2 / y ^ 2) + Real.log y = Real.log x := by
  have hhalf : (1 / 2 : ℝ) * Real.log (x ^ 2 / y ^ 2) = Real.log (x / y) := by
    rw [← div_pow, Real.log_pow, Nat.cast_ofNat]; ring
  rw [hhalf, Real.log_div hx.ne' hy.ne', sub_add_cancel]

/-- Off-diagonal additive kernel splitting $U(\mathbf{F}(s), \mathbf{F}(t)) = K_1(s, t) + K_2(s, t)$
for open boundary curves. -/
theorem logKernel_eq_add_splitKernel_open
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) {s t : ℝ}
    (hF : F s ≠ F t) (hst : s ≠ t) :
    logKernel (F s) (F t) =
      geomSplitKernel false F FDeriv a b s t + singularSplitKernel false a b s t := by
  rw [logKernel_def, geomSplitKernel_false_of_ne F FDeriv a b hst, rawGeomSplitKernel_def,
    singularSplitKernel_def, distSplit_false, openDistSplit_def]
  exact (half_log_sq_div_sq_add_log (norm_pos_iff.mpr (sub_ne_zero.mpr hF))
    (abs_pos.mpr (sub_ne_zero.mpr hst))).symm

/-- Off-diagonal additive kernel splitting $U(\mathbf{F}(s), \mathbf{F}(t)) = K_1(s, t) + K_2(s, t)$
for closed boundary curves ($a < b$, $s \ne t$, $|s - t| \ne b - a$). -/
theorem logKernel_eq_add_splitKernel_closed
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) {a b s t : ℝ}
    (hab : a < b) (hF : F s ≠ F t) (hst : s ≠ t) (hper : |s - t| ≠ b - a) :
    logKernel (F s) (F t) =
      geomSplitKernel true F FDeriv a b s t + singularSplitKernel true a b s t := by
  rw [logKernel_def, geomSplitKernel_true_of_ne F FDeriv hst hper, rawGeomSplitKernel_def,
    singularSplitKernel_def, distSplit_true]
  exact (half_log_sq_div_sq_add_log (norm_pos_iff.mpr (sub_ne_zero.mpr hF))
    (closedDistSplit_pos hab hst hper)).symm

private lemma tendsto_rawGeom_of_ratio (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) {α : Type*} {l : Filter α}
    (φ : α → ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (hratio : Tendsto (fun p ↦ ‖F (φ p).1 - F (φ p).2‖ /
      distSplit isClosed a b (φ p).1 (φ p).2) l (𝓝 L)) :
    Tendsto (fun p ↦ rawGeomSplitKernel isClosed F a b (φ p).1 (φ p).2) l (𝓝 (Real.log L)) := by
  have hlog := ((Real.continuousAt_log (sq_pos_of_pos hL).ne').tendsto.comp
    (hratio.pow 2)).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * Real.log (L ^ 2) = Real.log L by
    rw [Real.log_pow, Nat.cast_ofNat]; ring] at hlog
  exact hlog.congr fun p ↦ by simp only [Function.comp_apply, rawGeomSplitKernel_def, div_pow]

/-- Diagonal limit $\lim_{t \to s} K_1(s, t) = \log J(s)$ for both open (`isClosed = false`) and
closed (`isClosed = true`, with $a < b$) boundary curves at any regular differentiable point $s$. -/
theorem tendsto_rawGeomSplitKernel_diag (isClosed : Bool)
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s : ℝ}
    (hab : isClosed = true → a < b)
    (hderiv : HasDerivAt F (FDeriv s) s) (hreg : FDeriv s ≠ 0) :
    Tendsto (fun t ↦ rawGeomSplitKernel isClosed F a b s t)
      (𝓝[≠] s) (𝓝 (Real.log (BoundaryElement.curveSpeed FDeriv s))) := by
  have hslope : Tendsto (fun t ↦ ‖F s - F t‖ / |s - t|) (𝓝[≠] s)
      (𝓝 (BoundaryElement.curveSpeed FDeriv s)) := by
    rw [BoundaryElement.curveSpeed_def]
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).norm.congr fun t ↦ ?_
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, norm_sub_rev, abs_sub_comm,
      inv_mul_eq_div]
  have hpos : 0 < BoundaryElement.curveSpeed FDeriv s :=
    (BoundaryElement.curveSpeed_pos_iff FDeriv s).mpr hreg
  cases isClosed with
  | false =>
    exact tendsto_rawGeom_of_ratio false F a b (fun t ↦ (s, t)) hpos (by simpa using hslope)
  | true =>
    have hγ : b - a ≠ 0 := (sub_pos.mpr (hab rfl)).ne'
    have hfac : Tendsto (fun t : ℝ ↦ |(s - t) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2) (𝓝[≠] s)
        (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ |(s - t) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 := by fun_prop
      have hv : |(s - s) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 = 1 := by
        rw [sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, abs_sq, div_self (pow_ne_zero 2 hγ)]
      exact hv ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto s)
    have hd := Filter.Tendsto.div hslope hfac one_ne_zero
    rw [div_one] at hd
    have hquot : Tendsto (fun t ↦ ‖F s - F t‖ / closedDistSplit a b s t) (𝓝[≠] s)
        (𝓝 (BoundaryElement.curveSpeed FDeriv s)) :=
      hd.congr fun t ↦ by
        simp only [Pi.div_apply, closedDistSplit_def, div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
    exact tendsto_rawGeom_of_ratio true F a b (fun t ↦ (s, t)) hpos (by simpa using hquot)

/-- One-variable continuity of $t \mapsto K_1(s, t)$ at the diagonal $t = s$. -/
theorem continuousAt_geomSplitKernel_diag (isClosed : Bool)
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s : ℝ}
    (hab : isClosed = true → a < b)
    (hderiv : HasDerivAt F (FDeriv s) s) (hreg : FDeriv s ≠ 0) :
    ContinuousAt (fun t ↦ geomSplitKernel isClosed F FDeriv a b s t) s := by
  rw [continuousAt_iff_punctured_nhds, geomSplitKernel_self]
  refine (tendsto_rawGeomSplitKernel_diag isClosed hab hderiv hreg).congr' ?_
  cases isClosed with
  | false =>
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (geomSplitKernel_false_of_ne F FDeriv a b (Ne.symm ht)).symm
  | true =>
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s (sub_pos.mpr (hab rfl)))] with t ht hdist
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hdist
    exact (geomSplitKernel_true_of_ne F FDeriv (Ne.symm ht) hdist.ne).symm

private lemma tendsto_norm_div_of_sub_smul {α : Type*} {l : Filter α}
    {A : α → EuclideanSpace ℝ (Fin 2)} {c : α → ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ᶠ p in l, c p ≠ 0)
    (h : Tendsto (fun p ↦ ‖A p - (c p) • w‖ / |c p|) l (𝓝 0)) :
    Tendsto (fun p ↦ ‖A p‖ / |c p|) l (𝓝 ‖w‖) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, hc] with p hp hcp
  have hpos : 0 < |c p| := abs_pos.mpr hcp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)] at hp
  rw [Real.dist_eq]
  have hlin : ‖(c p) • w‖ / |c p| = ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_div_cancel_left₀ _ hpos.ne']
  calc |‖A p‖ / |c p| - ‖w‖|
      = |‖A p‖ - ‖(c p) • w‖| / |c p| := by rw [← hlin, ← sub_div, abs_div, abs_of_pos hpos]
    _ ≤ ‖A p - (c p) • w‖ / |c p| :=
        div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hpos.le
    _ < ε := hp

private lemma closed_period_ratio_tendsto_right
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hFab : F a = F b)
    (hda : HasDerivWithinAt F (FDeriv a) (Set.Icc a b) a)
    (hdb : HasDerivWithinAt F (FDeriv b) (Set.Icc a b) b)
    (hdab : FDeriv a = FDeriv b) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖F p.1 - F p.2‖ / closedDistSplit a b p.1 p.2)
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a}] (b, a))
      (𝓝 (BoundaryElement.curveSpeed FDeriv a / 2)) := by
  set S : Set (ℝ × ℝ) := {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a}
  set w := FDeriv a
  have hdb' : HasDerivWithinAt F w (Set.Icc a b) b := hdab ▸ hdb
  have huv_pos_on : ∀ p ∈ S, 0 < b - p.1 + (p.2 - a) := fun p hpS ↦ by
    have hu : 0 ≤ b - p.1 := sub_nonneg.mpr hpS.1.1.2
    have hv : 0 ≤ p.2 - a := sub_nonneg.mpr hpS.1.2.1
    by_contra hle
    exact hpS.2.2 (by rw [show p.1 - p.2 = b - a by linarith, abs_of_pos (sub_pos.mpr hab)])
  have hnorm_diff : Tendsto (fun p : ℝ × ℝ ↦
      ‖(F p.1 - F p.2) - (-(b - p.1 + (p.2 - a))) • w‖ / |-(b - p.1 + (p.2 - a))|)
      (𝓝[S] (b, a)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ha_lim : ∀ᶠ t in 𝓝[Set.Icc a b] a, ‖F t - F a - (t - a) • w‖ ≤ (ε / 3) * ‖t - a‖ :=
      hda.hasFDerivWithinAt.isLittleO.def (by positivity)
    have hb_lim : ∀ᶠ s in 𝓝[Set.Icc a b] b, ‖F s - F b - (s - b) • w‖ ≤ (ε / 3) * ‖s - b‖ :=
      hdb'.hasFDerivWithinAt.isLittleO.def (by positivity)
    rw [eventually_nhdsWithin_iff] at ha_lim hb_lim ⊢
    filter_upwards [(continuous_fst.tendsto (b, a)).eventually hb_lim,
      (continuous_snd.tendsto (b, a)).eventually ha_lim] with p hp1 hp2 hpS
    have huv_pos := huv_pos_on p hpS
    have hu : 0 ≤ b - p.1 := sub_nonneg.mpr hpS.1.1.2
    have hv : 0 ≤ p.2 - a := sub_nonneg.mpr hpS.1.2.1
    have h1 := hp1 hpS.1.1
    have h2 := hp2 hpS.1.2
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hu] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg hv] at h2
    have hdecomp : (F p.1 - F p.2) - (-(b - p.1 + (p.2 - a))) • w =
        (F p.1 - F b - (p.1 - b) • w) - (F p.2 - F a - (p.2 - a) • w) := by
      rw [hFab, show -(b - p.1 + (p.2 - a)) = (p.1 - b) - (p.2 - a) by ring, sub_smul]; abel
    have htri : ‖(F p.1 - F p.2) - (-(b - p.1 + (p.2 - a))) • w‖ ≤
        (2 * ε / 3) * (b - p.1 + (p.2 - a)) := by
      rw [hdecomp]
      calc ‖(F p.1 - F b - (p.1 - b) • w) - (F p.2 - F a - (p.2 - a) • w)‖
          ≤ ‖F p.1 - F b - (p.1 - b) • w‖ + ‖F p.2 - F a - (p.2 - a) • w‖ := norm_sub_le _ _
        _ ≤ (ε / 3) * (b - p.1) + (ε / 3) * (p.2 - a) := add_le_add h1 h2
        _ ≤ (2 * ε / 3) * (b - p.1 + (p.2 - a)) := by nlinarith
    rw [abs_neg, abs_of_pos huv_pos, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (norm_nonneg _) huv_pos.le)]
    calc ‖(F p.1 - F p.2) - (-(b - p.1 + (p.2 - a))) • w‖ / (b - p.1 + (p.2 - a))
        ≤ ((2 * ε / 3) * (b - p.1 + (p.2 - a))) / (b - p.1 + (p.2 - a)) :=
          div_le_div_of_nonneg_right htri huv_pos.le
      _ = 2 * ε / 3 := mul_div_cancel_right₀ _ huv_pos.ne'
      _ < ε := by linarith
  have hnum := tendsto_norm_div_of_sub_smul
    (eventually_nhdsWithin_of_forall fun p hp ↦ neg_ne_zero.mpr (huv_pos_on p hp).ne') hnorm_diff
  have hγ : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hden : Tendsto (fun p : ℝ × ℝ ↦
      (|p.1 - p.2| / (b - a)) * (|(p.1 - p.2) + (b - a)| / (b - a))) (𝓝[S] (b, a)) (𝓝 2) := by
    have hc : Continuous fun p : ℝ × ℝ ↦
        (|p.1 - p.2| / (b - a)) * (|(p.1 - p.2) + (b - a)| / (b - a)) := by fun_prop
    have hv : (|b - a| / (b - a)) * (|(b - a) + (b - a)| / (b - a)) = 2 := by
      have hpos : 0 < b - a := sub_pos.mpr hab
      rw [abs_of_pos hpos, div_self hγ, one_mul, ← two_mul, abs_of_pos (by positivity),
        mul_div_cancel_right₀ _ hγ]
    exact hv ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (b, a))
  rw [BoundaryElement.curveSpeed_def]
  refine (Filter.Tendsto.div hnum hden two_ne_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hpS
  have huv_pos := huv_pos_on p hpS
  have habs_m : |(p.1 - p.2) - (b - a)| = b - p.1 + (p.2 - a) := by
    rw [show (p.1 - p.2) - (b - a) = -(b - p.1 + (p.2 - a)) by ring, abs_neg, abs_of_pos huv_pos]
  simp only [Pi.div_apply, abs_neg, abs_of_pos huv_pos, closedDistSplit_eq_mul_factors, habs_m,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Closed-curve endpoint-period limit $\lim_{(s, t) \to (b, a)} K_1(s, t) = \log(J(a)/2)$ within
$[a, b]^2 \setminus \{s = t \text{ or } |s - t| = b - a\}$. -/
theorem tendsto_rawGeomSplitKernel_period_right
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hFab : F a = F b)
    (hda : HasDerivWithinAt F (FDeriv a) (Set.Icc a b) a)
    (hdb : HasDerivWithinAt F (FDeriv b) (Set.Icc a b) b)
    (hdab : FDeriv a = FDeriv b) (hreg : FDeriv a ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ rawGeomSplitKernel true F a b p.1 p.2)
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a}] (b, a))
      (𝓝 (Real.log (BoundaryElement.curveSpeed FDeriv a / 2))) :=
  tendsto_rawGeom_of_ratio true F a b id
    (half_pos ((BoundaryElement.curveSpeed_pos_iff FDeriv a).mpr hreg))
    (by simpa using closed_period_ratio_tendsto_right hab hFab hda hdb hdab)

/-- Closed-curve endpoint-period limit $\lim_{(s, t) \to (a, b)} K_1(s, t) = \log(J(a)/2)$ within
$[a, b]^2 \setminus \{s = t \text{ or } |s - t| = b - a\}$. -/
theorem tendsto_rawGeomSplitKernel_period_left
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hFab : F a = F b)
    (hda : HasDerivWithinAt F (FDeriv a) (Set.Icc a b) a)
    (hdb : HasDerivWithinAt F (FDeriv b) (Set.Icc a b) b)
    (hdab : FDeriv a = FDeriv b) (hreg : FDeriv a ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ rawGeomSplitKernel true F a b p.1 p.2)
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a}] (a, b))
      (𝓝 (Real.log (BoundaryElement.curveSpeed FDeriv a / 2))) := by
  set S : Set (ℝ × ℝ) := {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a}
  have hswap : Tendsto Prod.swap (𝓝[S] (a, b)) (𝓝[S] (b, a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_swap.tendsto (a, b))
    · refine ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, ?_⟩
      rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm]
      exact hp.2.2
  refine ((tendsto_rawGeomSplitKernel_period_right hab hFab hda hdb hdab hreg).comp hswap).congr
    fun p ↦ ?_
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, rawGeomSplitKernel_def,
    distSplit_true, closedDistSplit_def, norm_sub_rev, abs_sub_comm,
    show (p.2 - p.1) ^ 2 = (p.1 - p.2) ^ 2 by ring]

private lemma chord_ratio_tendsto_2d
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc a b)
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt F (FDeriv τ) (Set.Icc a b) τ)
    (hcont : ContinuousOn FDeriv (Set.Icc a b)) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖F p.1 - F p.2‖ / |p.1 - p.2|)
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}] (s₀, s₀))
      (𝓝 ‖FDeriv s₀‖) := by
  refine tendsto_norm_div_of_sub_smul
    (eventually_nhdsWithin_of_forall fun p hp ↦ sub_ne_zero.mpr hp.2) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.continuousWithinAt_iff.mp (hcont s₀ hs₀) (ε / 2) (half_pos hε) with ⟨δ, hδ, hball⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (s₀, s₀) hδ)] with p hpS hpball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpball
  set seg := Set.uIcc p.2 p.1
  have hseg_sub : seg ⊆ Set.Icc a b := Set.uIcc_subset_Icc hpS.1.2 hpS.1.1
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ F τ - τ • FDeriv s₀
  have hg_deriv : ∀ τ ∈ seg, HasDerivWithinAt g (FDeriv τ - FDeriv s₀) seg τ := fun τ hτ ↦
    ((hderiv τ (hseg_sub hτ)).mono hseg_sub).sub
      (by simpa using (hasDerivWithinAt_id τ seg).smul_const (FDeriv s₀))
  have hg_bound : ∀ τ ∈ seg, ‖FDeriv τ - FDeriv s₀‖ ≤ ε / 2 := fun τ hτ ↦ by
    have hτ_dist : dist τ s₀ < δ := by
      rw [Real.dist_eq]
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hpball.1).1, (abs_lt.mp hpball.2).1],
          by linarith [(abs_lt.mp hpball.1).2, (abs_lt.mp hpball.2).2]⟩
    exact (hball (hseg_sub hτ) hτ_dist).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_uIcc p.2 p.1) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show g p.1 - g p.2 = (F p.1 - F p.2) - (p.1 - p.2) • FDeriv s₀ by
    simp only [g, sub_smul]; abel, Real.norm_eq_abs] at hmvt
  have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hpS.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  calc ‖(F p.1 - F p.2) - (p.1 - p.2) • FDeriv s₀‖ / |p.1 - p.2|
      ≤ ((ε / 2) * |p.1 - p.2|) / |p.1 - p.2| := div_le_div_of_nonneg_right hmvt hpos.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hpos.ne'
    _ < ε := half_lt_self hε

private lemma continuousWithinAt_of_off_diag {K : ℝ → ℝ → ℝ} {a b s₀ : ℝ}
    (hoff : Tendsto (Function.uncurry K)
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}] (s₀, s₀)) (𝓝 (K s₀ s₀)))
    (hdiag : ContinuousWithinAt (fun s ↦ K s s) (Set.Icc a b) s₀) :
    ContinuousWithinAt (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b) (s₀, s₀) := by
  set D := Set.Icc a b ×ˢ Set.Icc a b
  set Off := {p ∈ D | p.1 ≠ p.2}
  set Diag := {p ∈ D | p.1 = p.2}
  have hunion : D = Off ∪ Diag := by
    ext p; simp only [Off, Diag, Set.mem_union, Set.mem_sep_iff]; tauto
  have hfst : Tendsto Prod.fst (𝓝[Diag] (s₀, s₀)) (𝓝[Set.Icc a b] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_fst.tendsto (s₀, s₀)), eventually_nhdsWithin_of_forall fun _ hp ↦ hp.1.1⟩
  have hdiag' : Tendsto (Function.uncurry K) (𝓝[Diag] (s₀, s₀)) (𝓝 (K s₀ s₀)) := by
    refine (hdiag.tendsto.comp hfst).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [Function.uncurry, hp.2]
  rw [ContinuousWithinAt, Function.uncurry_apply_pair, hunion, nhdsWithin_union]
  exact Filter.Tendsto.sup hoff hdiag'

private lemma continuousWithinAt_geomSplitKernel_diag_2d (isClosed : Bool)
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₀ : ℝ}
    (hab : a < b) (hs₀ : s₀ ∈ Set.Icc a b)
    (hderiv : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt F (FDeriv τ) (Set.Icc a b) τ)
    (hcont : ContinuousOn FDeriv (Set.Icc a b))
    (hreg : FDeriv s₀ ≠ 0) :
    ContinuousWithinAt (Function.uncurry (geomSplitKernel isClosed F FDeriv a b))
      (Set.Icc a b ×ˢ Set.Icc a b) (s₀, s₀) := by
  set Off := {p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}
  have hpos : 0 < BoundaryElement.curveSpeed FDeriv s₀ :=
    (BoundaryElement.curveSpeed_pos_iff FDeriv s₀).mpr hreg
  have hdiag_fn : ContinuousWithinAt
      (fun s ↦ geomSplitKernel isClosed F FDeriv a b s s) (Set.Icc a b) s₀ := by
    have hc : ContinuousWithinAt (fun s ↦ Real.log ‖FDeriv s‖) (Set.Icc a b) s₀ :=
      (hcont s₀ hs₀).norm.log (norm_ne_zero_iff.mpr hreg)
    exact hc.congr (fun s _ ↦ by simp) (by simp)
  refine continuousWithinAt_of_off_diag ?_ hdiag_fn
  rw [geomSplitKernel_self]
  have hchord := chord_ratio_tendsto_2d hs₀ hderiv hcont
  cases isClosed with
  | false =>
    have hchord' : Tendsto (fun p : ℝ × ℝ ↦ ‖F p.1 - F p.2‖ / distSplit false a b p.1 p.2)
        (𝓝[Off] (s₀, s₀)) (𝓝 (BoundaryElement.curveSpeed FDeriv s₀)) := by
      rw [BoundaryElement.curveSpeed_def]; exact hchord
    refine (tendsto_rawGeom_of_ratio false F a b id hpos hchord').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (geomSplitKernel_false_of_ne F FDeriv a b hp.2).symm
  | true =>
    have hγ : 0 < b - a := sub_pos.mpr hab
    have hfac : Tendsto (fun p : ℝ × ℝ ↦ |(p.1 - p.2) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2)
        (𝓝[Off] (s₀, s₀)) (𝓝 1) := by
      have hc : Continuous fun p : ℝ × ℝ ↦
          |(p.1 - p.2) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 := by fun_prop
      have hv : |(s₀ - s₀) ^ 2 - (b - a) ^ 2| / (b - a) ^ 2 = 1 := by
        rw [sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, abs_sq,
          div_self (pow_ne_zero 2 hγ.ne')]
      exact hv ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (s₀, s₀))
    have hd := Filter.Tendsto.div hchord hfac one_ne_zero
    rw [div_one, ← BoundaryElement.curveSpeed_def] at hd
    have hquot : Tendsto (fun p : ℝ × ℝ ↦ ‖F p.1 - F p.2‖ / distSplit true a b p.1 p.2)
        (𝓝[Off] (s₀, s₀)) (𝓝 (BoundaryElement.curveSpeed FDeriv s₀)) :=
      hd.congr fun p ↦ by
        simp only [Pi.div_apply, distSplit_true, closedDistSplit_def, div_eq_mul_inv, mul_inv_rev,
          inv_inv]
        ring
    refine (tendsto_rawGeom_of_ratio true F a b id hpos hquot).congr' ?_
    have hball : Metric.ball (s₀, s₀) ((b - a) / 3) ∈ 𝓝 (s₀, s₀) :=
      Metric.ball_mem_nhds (s₀, s₀) (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with p hp hpball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpball
    have hper : |p.1 - p.2| ≠ b - a :=
      (calc |p.1 - p.2| = |(p.1 - s₀) - (p.2 - s₀)| := by ring_nf
        _ ≤ |p.1 - s₀| + |p.2 - s₀| := abs_sub _ _
        _ < (b - a) / 3 + (b - a) / 3 := add_lt_add hpball.1 hpball.2
        _ < b - a := by linarith).ne
    exact (geomSplitKernel_true_of_ne F FDeriv hp.2 hper).symm

private lemma continuousWithinAt_rawGeomSplitKernel (isClosed : Bool)
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₀ t₀ : ℝ}
    (hFc : ContinuousOn F (Set.Icc a b))
    (hp₀ : (s₀, t₀) ∈ Set.Icc a b ×ˢ Set.Icc a b)
    (hFs : F s₀ ≠ F t₀) (hd_ne : distSplit isClosed a b s₀ t₀ ≠ 0) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ rawGeomSplitKernel isClosed F a b p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc a b) (s₀, t₀) := by
  set D := Set.Icc a b ×ˢ Set.Icc a b
  have hcF1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p.1) D (s₀, t₀) :=
    (hFc s₀ hp₀.1).comp continuous_fst.continuousWithinAt (fun _ (hp : _ ∈ D) ↦ hp.1)
  have hcF2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p.2) D (s₀, t₀) :=
    (hFc t₀ hp₀.2).comp continuous_snd.continuousWithinAt (fun _ (hp : _ ∈ D) ↦ hp.2)
  have hcd : Continuous (fun p : ℝ × ℝ ↦ (distSplit isClosed a b p.1 p.2) ^ 2) := by
    cases isClosed <;> simp only [distSplit_false, distSplit_true, openDistSplit_def,
      closedDistSplit_def] <;> fun_prop
  have hquot := ((hcF1.sub hcF2).norm.pow 2).div hcd.continuousWithinAt (pow_ne_zero 2 hd_ne)
  have hpos : ‖F s₀ - F t₀‖ ^ 2 / (distSplit isClosed a b s₀ t₀) ^ 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hFs))) (pow_ne_zero 2 hd_ne)
  exact (hquot.log hpos).const_mul (1 / 2 : ℝ)

/-- Joint continuity of the extended geometric split kernel `geomSplitKernel false` on
$[a, b] \times [a, b]$ for any regular $C^1$ open curve. -/
theorem continuousOn_geomSplitKernel_open
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : BoundaryElement.IsOpenCurve F a b)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt F (FDeriv s) (Set.Icc a b) s)
    (hcont : ContinuousOn FDeriv (Set.Icc a b))
    (hreg : ∀ s ∈ Set.Icc a b, FDeriv s ≠ 0) :
    ContinuousOn (Function.uncurry (geomSplitKernel false F FDeriv a b))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  intro ⟨s₀, t₀⟩ hp₀
  by_cases hst : s₀ = t₀
  · rw [hst]
    exact continuousWithinAt_geomSplitKernel_diag_2d false hF.lt hp₀.2 hderiv hcont (hreg t₀ hp₀.2)
  · have hFs : F s₀ ≠ F t₀ := fun heq ↦ hst (hF.injOn_Icc hp₀.1 hp₀.2 heq)
    have hraw := continuousWithinAt_rawGeomSplitKernel false hF.continuousOn hp₀ hFs
      (by simp [sub_ne_zero, hst])
    have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    refine hraw.congr_of_eventuallyEq ?_ (geomSplitKernel_false_of_ne F FDeriv a b hst)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hst)] with p hp
    exact geomSplitKernel_false_of_ne F FDeriv a b hp

private lemma continuousWithinAt_geomSplitKernel_corner_right
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : BoundaryElement.IsClosedCurve F a b)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt F (FDeriv s) (Set.Icc a b) s)
    (hreg : ∀ s ∈ Set.Icc a b, FDeriv s ≠ 0)
    (hdab : FDeriv a = FDeriv b) :
    ContinuousWithinAt (Function.uncurry (geomSplitKernel true F FDeriv a b))
      (Set.Icc a b ×ˢ Set.Icc a b) (b, a) := by
  have haIcc : a ∈ Set.Icc a b := ⟨le_rfl, hF.lt.le⟩
  have hbIcc : b ∈ Set.Icc a b := ⟨hF.lt.le, le_rfl⟩
  have hba : b ≠ a := hF.lt.ne'
  have hper0 : |b - a| = b - a := abs_of_pos (sub_pos.mpr hF.lt)
  have hval_eq : BoundaryElement.curveSpeed FDeriv b = BoundaryElement.curveSpeed FDeriv a := by
    rw [BoundaryElement.curveSpeed_def, BoundaryElement.curveSpeed_def, hdab]
  rw [ContinuousWithinAt, Function.uncurry_apply_pair,
    geomSplitKernel_true_of_period F FDeriv hba hper0, hval_eq]
  have hlim := tendsto_rawGeomSplitKernel_period_right hF.lt hF.endpoints_eq
    (hderiv a haIcc) (hderiv b hbIcc) hdab (hreg a haIcc)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨δ₁, hδ₁, hclose⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (b, a)
    (lt_min hδ₁ (div_pos (sub_pos.mpr hF.lt) (by norm_num : (0 : ℝ) < 3)))] with p hp hpD
  rw [Metric.mem_ball] at hp
  by_cases hp_eq : p = (b, a)
  · rw [hp_eq, Function.uncurry_apply_pair, geomSplitKernel_true_of_period F FDeriv hba hper0,
      hval_eq, dist_self]
    exact hε
  · have hlt_max := lt_of_lt_of_le hp (min_le_right _ _)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hlt_max
    have hpos_diff : 0 < p.1 - p.2 := by
      linarith [(abs_lt.mp hlt_max.1).1, (abs_lt.mp hlt_max.2).2, hF.lt]
    have hp_ne : p.1 ≠ p.2 := sub_ne_zero.mp hpos_diff.ne'
    have hp_per : |p.1 - p.2| ≠ b - a := by
      rw [abs_of_pos hpos_diff]
      intro heq; apply hp_eq; ext <;> linarith [hpD.1.2, hpD.2.1]
    rw [Function.uncurry, geomSplitKernel_true_of_ne F FDeriv hp_ne hp_per]
    exact hclose ⟨hpD, hp_ne, hp_per⟩ (lt_of_lt_of_le hp (min_le_left _ _))

/-- Joint continuity of the extended geometric split kernel `geomSplitKernel true` on
$[a, b] \times [a, b]$ for any regular $C^1$ closed curve with $F'(a) = F'(b)$. -/
theorem continuousOn_geomSplitKernel_closed
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : BoundaryElement.IsClosedCurve F a b)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt F (FDeriv s) (Set.Icc a b) s)
    (hcont : ContinuousOn FDeriv (Set.Icc a b))
    (hreg : ∀ s ∈ Set.Icc a b, FDeriv s ≠ 0)
    (hdab : FDeriv a = FDeriv b) :
    ContinuousOn (Function.uncurry (geomSplitKernel true F FDeriv a b))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  set D := Set.Icc a b ×ˢ Set.Icc a b
  intro ⟨s₀, t₀⟩ hp₀
  by_cases hst : s₀ = t₀
  · rw [hst]
    exact continuousWithinAt_geomSplitKernel_diag_2d true hF.lt hp₀.2 hderiv hcont (hreg t₀ hp₀.2)
  · by_cases hper : |s₀ - t₀| = b - a
    · rcases le_or_gt (s₀ - t₀) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hper
        have hs₀ : s₀ = a := by linarith [hp₀.1.1, hp₀.2.2]
        have ht₀ : t₀ = b := by linarith [hp₀.1.1, hp₀.2.2]
        rw [hs₀, ht₀]
        have hc_right := continuousWithinAt_geomSplitKernel_corner_right hF hderiv hreg hdab
        have hmap : Set.MapsTo Prod.swap D D := fun _ hp ↦ ⟨hp.2, hp.1⟩
        have hcomp := ContinuousWithinAt.comp (f := Prod.swap) (x := (a, b))
          hc_right continuous_swap.continuousWithinAt hmap
        refine hcomp.congr (fun p hp ↦ ?_) ?_
        · exact geomSplitKernel_true_comm_on_Icc hdab hp.1 hp.2
        · exact geomSplitKernel_true_comm_on_Icc hdab ⟨le_rfl, hF.lt.le⟩ ⟨hF.lt.le, le_rfl⟩
      · rw [abs_of_pos hgt] at hper
        have hs₀ : s₀ = b := by linarith [hp₀.1.2, hp₀.2.1]
        have ht₀ : t₀ = a := by linarith [hp₀.1.2, hp₀.2.1]
        rw [hs₀, ht₀]
        exact continuousWithinAt_geomSplitKernel_corner_right hF hderiv hreg hdab
    · have hFs : F s₀ ≠ F t₀ := by
        intro heq
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · rcases lt_or_eq_of_le hp₀.2.2 with htb | htb
          · exact hst (hF.injOn_Ico ⟨hp₀.1.1, hlt.trans htb⟩ ⟨hp₀.2.1, htb⟩ heq)
          · dsimp only at htb
            rw [htb] at heq hlt hper
            have hsa : s₀ = a := hF.injOn_Ico ⟨hp₀.1.1, hlt⟩ ⟨le_rfl, hF.lt⟩
              (heq.trans hF.endpoints_eq.symm)
            exact hper (by rw [hsa, abs_sub_comm, abs_of_pos (sub_pos.mpr hF.lt)])
        · rcases lt_or_eq_of_le hp₀.1.2 with hsb | hsb
          · exact hst (hF.injOn_Ico ⟨hp₀.1.1, hsb⟩ ⟨hp₀.2.1, hgt.trans hsb⟩ heq)
          · dsimp only at hsb
            rw [hsb] at heq hgt hper
            have hta : t₀ = a := hF.injOn_Ico ⟨hp₀.2.1, hgt⟩ ⟨le_rfl, hF.lt⟩
              (heq.symm.trans hF.endpoints_eq.symm)
            exact hper (by rw [hta, abs_of_pos (sub_pos.mpr hF.lt)])
      have hraw := continuousWithinAt_rawGeomSplitKernel true hF.continuousOn hp₀ hFs
        (by rw [distSplit_true]; exact (closedDistSplit_pos hF.lt hst hper).ne')
      have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a} :=
        (isOpen_ne_fun continuous_fst continuous_snd).inter
          (isOpen_ne_fun (continuous_fst.sub continuous_snd).abs continuous_const)
      refine hraw.congr_of_eventuallyEq ?_ (geomSplitKernel_true_of_ne F FDeriv hst hper)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hst, hper⟩)] with p hp
      exact geomSplitKernel_true_of_ne F FDeriv hp.1 hp.2

/-- Parametric local double integral $I^{(i,j)} := \int_{c_1}^{d_1} B_i(s) J(s) \int_{c_2}^{d_2}
U(\mathbf{F}(s), \mathbf{F}(t)) B_j(t) J(t) \, dt \, ds$. -/
noncomputable def localDoubleIntegral
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (Bi Bj : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) : ℝ :=
  ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
    (∫ t in c₂..d₂, logKernel (F s) (F t) * Bj t * BoundaryElement.curveSpeed FDeriv t)

theorem localDoubleIntegral_def
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (Bi Bj : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) :
    localDoubleIntegral F FDeriv Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂,
          logKernel (F s) (F t) * Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

@[simp, grind =]
theorem localDoubleIntegral_apply
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (Bi Bj : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) :
    localDoubleIntegral F FDeriv Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂,
          logKernel (F s) (F t) * Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

/-- Geometric split double integral $I_{K_1}^{(i,j)} := \int_{c_1}^{d_1} B_i(s) J(s)
\int_{c_2}^{d_2} K_1(s, t) B_j(t) J(t) \, dt \, ds$. -/
noncomputable def splitDoubleIntegralK1 (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ)
    (c₁ d₁ c₂ d₂ : ℝ) : ℝ :=
  ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
    (∫ t in c₂..d₂,
      geomSplitKernel isClosed F FDeriv a b s t * Bj t * BoundaryElement.curveSpeed FDeriv t)

theorem splitDoubleIntegralK1_def (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ)
    (c₁ d₁ c₂ d₂ : ℝ) :
    splitDoubleIntegralK1 isClosed F FDeriv a b Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, geomSplitKernel isClosed F FDeriv a b s t *
          Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

@[simp, grind =]
theorem splitDoubleIntegralK1_apply (isClosed : Bool)
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ)
    (c₁ d₁ c₂ d₂ : ℝ) :
    splitDoubleIntegralK1 isClosed F FDeriv a b Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, geomSplitKernel isClosed F FDeriv a b s t *
          Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

/-- Singular split double integral $I_{K_2}^{(i,j)} := \int_{c_1}^{d_1} B_i(s) J(s)
\int_{c_2}^{d_2} K_2(s, t) B_j(t) J(t) \, dt \, ds$. -/
noncomputable def splitDoubleIntegralK2 (isClosed : Bool)
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ)
    (c₁ d₁ c₂ d₂ : ℝ) : ℝ :=
  ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
    (∫ t in c₂..d₂,
      singularSplitKernel isClosed a b s t * Bj t * BoundaryElement.curveSpeed FDeriv t)

theorem splitDoubleIntegralK2_def (isClosed : Bool)
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) :
    splitDoubleIntegralK2 isClosed FDeriv a b Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, singularSplitKernel isClosed a b s t *
          Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

@[simp, grind =]
theorem splitDoubleIntegralK2_apply (isClosed : Bool)
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (Bi Bj : ℝ → ℝ) (c₁ d₁ c₂ d₂ : ℝ) :
    splitDoubleIntegralK2 isClosed FDeriv a b Bi Bj c₁ d₁ c₂ d₂ =
      ∫ s in c₁..d₁, Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, singularSplitKernel isClosed a b s t *
          Bj t * BoundaryElement.curveSpeed FDeriv t) := by rfl

private lemma ae_ne_and_period_ne (a b s : ℝ) :
    ∀ᵐ t ∂volume, s ≠ t ∧ |s - t| ≠ b - a := by
  let E : Finset ℝ := {s, s - (b - a), s + (b - a)}
  have hnull : volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  refine ⟨fun hst ↦ ht (by simp [E, hst.symm]), fun hper ↦ ht ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hper with h1 | h2
  · simp [E, show t = s - (b - a) by linarith]
  · simp [E, show t = s + (b - a) by linarith]

/-- Double-integral splitting $I^{(i,j)} = I_{K_1}^{(i,j)} + I_{K_2}^{(i,j)}$ for open curves
(`isClosed = false`) and closed curves (`isClosed = true`) under `IntervalIntegrable` hypotheses
on the split inner and outer integrands. -/
theorem localDoubleIntegral_eq_add_splitDoubleIntegral (isClosed : Bool)
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {Bi Bj : ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (hab : isClosed = true → a < b)
    (hF_ne : ∀ s ∈ Set.uIoc c₁ d₁, ∀ t ∈ Set.uIoc c₂ d₂,
      s ≠ t → (isClosed = true → |s - t| ≠ b - a) → F s ≠ F t)
    (hinner1 : ∀ s ∈ Set.uIoc c₁ d₁,
      IntervalIntegrable
        (fun t ↦ geomSplitKernel isClosed F FDeriv a b s t * Bj t *
          BoundaryElement.curveSpeed FDeriv t) volume c₂ d₂)
    (hinner2 : ∀ s ∈ Set.uIoc c₁ d₁,
      IntervalIntegrable
        (fun t ↦ singularSplitKernel isClosed a b s t * Bj t *
          BoundaryElement.curveSpeed FDeriv t) volume c₂ d₂)
    (houter1 : IntervalIntegrable
      (fun s ↦ Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, geomSplitKernel isClosed F FDeriv a b s t * Bj t *
          BoundaryElement.curveSpeed FDeriv t)) volume c₁ d₁)
    (houter2 : IntervalIntegrable
      (fun s ↦ Bi s * BoundaryElement.curveSpeed FDeriv s *
        (∫ t in c₂..d₂, singularSplitKernel isClosed a b s t * Bj t *
          BoundaryElement.curveSpeed FDeriv t)) volume c₁ d₁) :
    localDoubleIntegral F FDeriv Bi Bj c₁ d₁ c₂ d₂ =
      splitDoubleIntegralK1 isClosed F FDeriv a b Bi Bj c₁ d₁ c₂ d₂ +
        splitDoubleIntegralK2 isClosed FDeriv a b Bi Bj c₁ d₁ c₂ d₂ := by
  rw [localDoubleIntegral_def, splitDoubleIntegralK1_def, splitDoubleIntegralK2_def,
    ← intervalIntegral.integral_add houter1 houter2]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [← mul_add, ← intervalIntegral.integral_add (hinner1 s hs) (hinner2 s hs)]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_and_period_ne a b s] with t ⟨hst, hper⟩ ht
  have hFs : F s ≠ F t := hF_ne s hs t ht hst (fun _ ↦ hper)
  cases isClosed with
  | false => rw [logKernel_eq_add_splitKernel_open F FDeriv a b hFs hst]; ring
  | true => rw [logKernel_eq_add_splitKernel_closed F FDeriv (hab rfl) hFs hst hper]; ring

/-! ### 3. Regularity of the $\beta_2$ Normal-Derivative Kernel (`Quadrature.tex:191–194`) -/

/-- Continuously extended normal-derivative kernel for $\boldsymbol{\beta}_2$ on $[a, b]^2$,
agreeing off-diagonally with $\frac{\partial U}{\partial n_y}(\mathbf{F}(s), \mathbf{F}(t))$ and
taking the curvature limit $-\frac{\langle \mathbf{F}''(s), \mathbf{n}(s) \rangle}
{2 \|\mathbf{F}'(s)\|^2}$ on the diagonal $s = t$ and, for closed curves (`isClosed = true`), at
the periodic seam corners $|s - t| = b - a$. -/
noncomputable def beta2ExtendedKernel (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) : ℝ :=
  let F' := derivWithin F (Set.Icc a b)
  let F'' := iteratedDerivWithin 2 F (Set.Icc a b)
  if s = t ∨ (isClosed ∧ |s - t| = b - a) then
    -inner ℝ (F'' s) (BoundaryElement.outerUnitNormalParam F' s) / (2 * ‖F' s‖ ^ 2)
  else normalDerivLogKernel (F s) (F t) (BoundaryElement.outerUnitNormalParam F' t)

theorem beta2ExtendedKernel_def (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s t : ℝ) :
    beta2ExtendedKernel isClosed F a b s t =
      let F' := derivWithin F (Set.Icc a b)
      let F'' := iteratedDerivWithin 2 F (Set.Icc a b)
      if s = t ∨ (isClosed ∧ |s - t| = b - a) then
        -inner ℝ (F'' s) (BoundaryElement.outerUnitNormalParam F' s) / (2 * ‖F' s‖ ^ 2)
      else
        normalDerivLogKernel (F s) (F t) (BoundaryElement.outerUnitNormalParam F' t) := by rfl

@[simp, grind =]
theorem beta2ExtendedKernel_self (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b s : ℝ) :
    beta2ExtendedKernel isClosed F a b s s =
      -inner ℝ (iteratedDerivWithin 2 F (Set.Icc a b) s)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) s) /
        (2 * ‖derivWithin F (Set.Icc a b) s‖ ^ 2) := by
  simp [beta2ExtendedKernel_def]

theorem beta2ExtendedKernel_true_of_period
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) {a b s t : ℝ} (hper : |s - t| = b - a) :
    beta2ExtendedKernel true F a b s t =
      -inner ℝ (iteratedDerivWithin 2 F (Set.Icc a b) s)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) s) /
        (2 * ‖derivWithin F (Set.Icc a b) s‖ ^ 2) := by
  simp [beta2ExtendedKernel_def, hper]

theorem beta2ExtendedKernel_false_of_ne (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    {s t : ℝ} (hst : s ≠ t) :
    beta2ExtendedKernel false F a b s t =
      normalDerivLogKernel (F s) (F t)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) t) := by
  simp [beta2ExtendedKernel_def, hst]

theorem beta2ExtendedKernel_true_of_ne (F : ℝ → EuclideanSpace ℝ (Fin 2)) {a b s t : ℝ}
    (hst : s ≠ t) (hper : |s - t| ≠ b - a) :
    beta2ExtendedKernel true F a b s t =
      normalDerivLogKernel (F s) (F t)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) t) := by
  simp [beta2ExtendedKernel_def, hst, hper]

theorem beta2ExtendedKernel_of_ne (isClosed : Bool)
    (F : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) {s t : ℝ}
    (hst : s ≠ t) (hper : isClosed = true → |s - t| ≠ b - a) :
    beta2ExtendedKernel isClosed F a b s t =
      normalDerivLogKernel (F s) (F t)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) t) := by
  cases isClosed <;> simp_all [beta2ExtendedKernel_def]

private lemma continuousOn_outerUnitNormalParam
    {F' : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hc : ContinuousOn F' I) (hreg : ∀ t ∈ I, F' t ≠ 0) :
    ContinuousOn (BoundaryElement.outerUnitNormalParam F') I := by
  have hrot : Continuous BoundaryElement.clockwiseRot2D :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).neg)
  exact fun τ hτ ↦ ((hc τ hτ).norm.inv₀ (norm_ne_zero_iff.mpr (hreg τ hτ))).smul
    (hrot.continuousAt.comp_continuousWithinAt (hc τ hτ))

private lemma tendsto_normalDerivLogKernel_diag_of_deriv
    {G G' G'' : ℝ → EuclideanSpace ℝ (Fin 2)} {u v s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc u v)
    (hdG : ∀ τ ∈ Set.Icc u v, HasDerivWithinAt G (G' τ) (Set.Icc u v) τ)
    (hdG' : ∀ τ ∈ Set.Icc u v, HasDerivWithinAt G' (G'' τ) (Set.Icc u v) τ)
    (hC0_G' : ContinuousOn G' (Set.Icc u v))
    (hC0_G'' : ContinuousOn G'' (Set.Icc u v))
    (hreg : ∀ τ ∈ Set.Icc u v, G' τ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ normalDerivLogKernel (G p.1) (G p.2)
        (BoundaryElement.outerUnitNormalParam G' p.2))
      (𝓝[{p ∈ Set.Icc u v ×ˢ Set.Icc u v | p.1 ≠ p.2}] (s₀, s₀))
      (𝓝 (-inner ℝ (G'' s₀) (BoundaryElement.outerUnitNormalParam G' s₀) /
        (2 * ‖G' s₀‖ ^ 2))) := by
  set I := Set.Icc u v; set Off := {p ∈ I ×ˢ I | p.1 ≠ p.2}
  set ν := BoundaryElement.outerUnitNormalParam G'
  have hrem : Tendsto (fun p : ℝ × ℝ ↦
      (inner ℝ (G p.2 - G p.1) (ν p.2) +
        ((1 / 2 : ℝ) * (p.1 - p.2) ^ 2) * inner ℝ (G'' s₀) (ν p.2)) / (p.1 - p.2) ^ 2)
      (𝓝[Off] (s₀, s₀)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    rcases Metric.continuousWithinAt_iff.mp (hC0_G'' s₀ hs₀) (ε / 2) (half_pos hε) with
      ⟨δ, hδ, hball⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (s₀, s₀) hδ)] with p hpOff hpball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpball
    set s := p.1; set t := p.2; set seg := Set.uIcc t s
    have hseg_I : seg ⊆ I := Set.uIcc_subset_Icc hpOff.1.2 hpOff.1.1
    have hseg_ball : ∀ τ ∈ seg, dist τ s₀ < δ := fun τ hτ ↦ by
      rw [Real.dist_eq]
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hpball.1).1, (abs_lt.mp hpball.2).1],
          by linarith [(abs_lt.mp hpball.1).2, (abs_lt.mp hpball.2).2]⟩
    let R' : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ G' τ - G' t - (τ - t) • G'' s₀
    let R : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun τ ↦ G τ - G t - (τ - t) • G' t - ((1 / 2 : ℝ) * (τ - t) ^ 2) • G'' s₀
    have hR'_bound : ∀ τ ∈ seg, ‖R' τ‖ ≤ (ε / 2) * |s - t| := fun τ hτ ↦ by
      set sub := Set.uIcc t τ; have hsub_seg : sub ⊆ seg := Set.uIcc_subset_uIcc_left hτ
      have hsub_I : sub ⊆ I := hsub_seg.trans hseg_I
      have hdR' : ∀ q ∈ sub, HasDerivWithinAt R' (G'' q - G'' s₀) sub q := fun q hq_sub ↦
        (((hdG' q (hsub_I hq_sub)).mono hsub_I).sub_const (G' t)).sub
          (by simpa using ((hasDerivWithinAt_id q sub).sub_const t).smul_const (G'' s₀))
      have hbR' : ∀ q ∈ sub, ‖G'' q - G'' s₀‖ ≤ ε / 2 := fun q hq_sub ↦
        (hball (hsub_I hq_sub) (hseg_ball q (hsub_seg hq_sub))).le
      have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdR' hbR'
        (convex_uIcc t τ) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [show R' t = 0 by simp [R'], sub_zero, Real.norm_eq_abs] at hm1
      have hτ_le : |τ - t| ≤ |s - t| := by
        rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      exact hm1.trans (mul_le_mul_of_nonneg_left hτ_le (half_pos hε).le)
    have hdR : ∀ τ ∈ seg, HasDerivWithinAt R (R' τ) seg τ := fun τ hτ ↦ by
      have h1 := (hdG τ (hseg_I hτ)).mono hseg_I
      have h2 : HasDerivWithinAt (fun q : ℝ ↦ (q - t) • G' t) (G' t) seg τ := by
        simpa using ((hasDerivWithinAt_id τ seg).sub_const t).smul_const (G' t)
      have h3_sc : HasDerivWithinAt (fun q : ℝ ↦ (1 / 2 : ℝ) * (q - t) ^ 2) (τ - t) seg τ :=
        ((((hasDerivWithinAt_id τ seg).sub_const t).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
          (by dsimp only [id_eq]; ring)
      exact ((h1.sub_const (G t)).sub h2).sub (h3_sc.smul_const (G'' s₀))
    have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdR hR'_bound
      (convex_uIcc t s) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show R t = 0 by simp [R], sub_zero, Real.norm_eq_abs] at hm2
    have hsq_pos : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hpOff.2)
    have hinner_eq : inner ℝ (G t - G s) (ν t) +
        ((1 / 2 : ℝ) * (s - t) ^ 2) * inner ℝ (G'' s₀) (ν t) = -inner ℝ (R s) (ν t) := by
      have horth : inner ℝ (G' t) (ν t) = 0 := BoundaryElement.inner_outerUnitNormalParam_self G' t
      simp only [R, inner_sub_left, inner_smul_left, RCLike.conj_to_real, horth, mul_zero,
        sub_zero]; ring
    have hnum_le : |inner ℝ (G t - G s) (ν t) +
        ((1 / 2 : ℝ) * (s - t) ^ 2) * inner ℝ (G'' s₀) (ν t)| ≤ (ε / 2) * (s - t) ^ 2 := by
      rw [hinner_eq, abs_neg]
      calc |inner ℝ (R s) (ν t)| ≤ ‖R s‖ * ‖ν t‖ := abs_real_inner_le_norm _ _
        _ = ‖R s‖ := by rw [BoundaryElement.norm_outerUnitNormalParam (hreg t hpOff.1.2), mul_one]
        _ ≤ ((ε / 2) * |s - t|) * |s - t| := hm2
        _ = (ε / 2) * (s - t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsq_pos]
    calc |inner ℝ (G t - G s) (ν t) +
          ((1 / 2 : ℝ) * (s - t) ^ 2) * inner ℝ (G'' s₀) (ν t)| / (s - t) ^ 2
        ≤ ((ε / 2) * (s - t) ^ 2) / (s - t) ^ 2 := div_le_div_of_nonneg_right hnum_le hsq_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hsq_pos.ne'
      _ < ε := half_lt_self hε
  have hν_cont := continuousOn_outerUnitNormalParam hC0_G' hreg
  have hsnd : Tendsto Prod.snd (𝓝[Off] (s₀, s₀)) (𝓝[I] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_snd.tendsto (s₀, s₀)), eventually_nhdsWithin_of_forall fun _ hp ↦ hp.1.2⟩
  have hterm2 : Tendsto (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * inner ℝ (G'' s₀) (ν p.2))
      (𝓝[Off] (s₀, s₀)) (𝓝 (-(1 / 2 : ℝ) * inner ℝ (G'' s₀) (ν s₀))) :=
    (((continuous_const.inner continuous_id).tendsto (ν s₀)).comp
      ((hν_cont s₀ hs₀).tendsto.comp hsnd)).const_mul _
  have hnum_lim : Tendsto (fun p : ℝ × ℝ ↦ inner ℝ (G p.2 - G p.1) (ν p.2) / (p.1 - p.2) ^ 2)
      (𝓝[Off] (s₀, s₀)) (𝓝 (-(1 / 2 : ℝ) * inner ℝ (G'' s₀) (ν s₀))) := by
    have hsum := hrem.add hterm2; rw [zero_add] at hsum; refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hpOff
    have hsq_ne : (p.1 - p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hpOff.2)
    rw [add_div, mul_assoc (1 / 2 : ℝ), mul_comm ((p.1 - p.2) ^ 2), ← mul_assoc,
      mul_div_cancel_right₀ _ hsq_ne]; ring
  have hden_lim : Tendsto (fun p : ℝ × ℝ ↦ ‖G p.1 - G p.2‖ ^ 2 / (p.1 - p.2) ^ 2)
      (𝓝[Off] (s₀, s₀)) (𝓝 (‖G' s₀‖ ^ 2)) :=
    ((chord_ratio_tendsto_2d hs₀ hdG hC0_G').pow 2).congr fun p ↦ by rw [div_pow, sq_abs]
  have hquot := Filter.Tendsto.div hnum_lim hden_lim
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg s₀ hs₀)))
  rw [show (-(1 / 2 : ℝ) * inner ℝ (G'' s₀) (ν s₀)) / ‖G' s₀‖ ^ 2 =
      -inner ℝ (G'' s₀) (ν s₀) / (2 * ‖G' s₀‖ ^ 2) by ring] at hquot
  refine hquot.congr' ?_; filter_upwards [self_mem_nhdsWithin] with p hpOff
  have hsq_ne : (p.1 - p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hpOff.2)
  dsimp only [Pi.div_apply]; rw [normalDerivLogKernel_def, div_div_div_cancel_right₀ hsq_ne]

private lemma c2_deriv_Icc {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b)) :
    ContinuousOn (derivWithin F (Set.Icc a b)) (Set.Icc a b) ∧
      ContinuousOn (iteratedDerivWithin 2 F (Set.Icc a b)) (Set.Icc a b) ∧
      (∀ τ ∈ Set.Icc a b,
        HasDerivWithinAt F (derivWithin F (Set.Icc a b) τ) (Set.Icc a b) τ) ∧
      (∀ τ ∈ Set.Icc a b, HasDerivWithinAt (derivWithin F (Set.Icc a b))
        (iteratedDerivWithin 2 F (Set.Icc a b) τ) (Set.Icc a b) τ) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hC1 : ContDiffOn ℝ 1 (derivWithin F (Set.Icc a b)) (Set.Icc a b) :=
    hC2.derivWithin hu (by norm_num)
  have hF'' : iteratedDerivWithin 2 F (Set.Icc a b) =
      derivWithin (derivWithin F (Set.Icc a b)) (Set.Icc a b) := by
    change iteratedDerivWithin (1 + 1) F (Set.Icc a b) = _
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  refine ⟨hC1.continuousOn, ?_,
      fun τ hτ ↦ (hC2.differentiableOn (by norm_num) τ hτ).hasDerivWithinAt,
      fun τ hτ ↦ by rw [hF'']; exact (hC1.differentiableOn (by norm_num) τ hτ).hasDerivWithinAt⟩
  rw [hF'']; exact (hC1.derivWithin hu (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn

/-- Diagonal limit of the normal-derivative kernel $\frac{\partial U}{\partial n_y}(\mathbf{F}(s),
\mathbf{F}(t))$ as $(s, t) \to (s_0, s_0)$ in $[a, b]^2 \setminus \{s = t\}$ for any regular
$C^2$ curve on $[a, b]$. -/
theorem tendsto_normalDerivLogKernel_diag_2d
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₀ : ℝ}
    (hab : a < b) (hs₀ : s₀ ∈ Set.Icc a b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ normalDerivLogKernel (F p.1) (F p.2)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2))
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p.1 ≠ p.2}] (s₀, s₀))
      (𝓝 (-inner ℝ (iteratedDerivWithin 2 F (Set.Icc a b) s₀)
          (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) s₀) /
        (2 * ‖derivWithin F (Set.Icc a b) s₀‖ ^ 2))) := by
  obtain ⟨hc1, hc2, hdF, hdF'⟩ := c2_deriv_Icc hab hC2
  exact tendsto_normalDerivLogKernel_diag_of_deriv hs₀ hdF hdF' hc1 hc2 hreg

private lemma hasDerivWithinAt_piecewise_Icc
    {H₁ H₂ H₁' H₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {u w v : ℝ}
    (huw : u < w) (hwv : w < v)
    (hd1 : ∀ τ ∈ Set.Icc u w, HasDerivWithinAt H₁ (H₁' τ) (Set.Icc u w) τ)
    (hd2 : ∀ τ ∈ Set.Icc w v, HasDerivWithinAt H₂ (H₂' τ) (Set.Icc w v) τ)
    (heq0 : H₁ w = H₂ w) (heq1 : H₁' w = H₂' w) :
    let H := fun τ ↦ if τ ≤ w then H₁ τ else H₂ τ
    let H' := fun τ ↦ if τ ≤ w then H₁' τ else H₂' τ
    ∀ τ ∈ Set.Icc u v, HasDerivWithinAt H (H' τ) (Set.Icc u v) τ := by
  intro H H' τ hτ
  have hL : ∀ x ∈ Set.Icc u w, H x = H₁ x := fun x hx ↦ by simp [H, hx.2]
  have hR : ∀ x ∈ Set.Icc w v, H x = H₂ x := fun x hx ↦ by
    by_cases hxw : x ≤ w
    · simp [H, le_antisymm hxw hx.1, heq0]
    · simp [H, hxw]
  rcases lt_trichotomy τ w with hlt | hweq | hgt
  · have hsub : HasDerivWithinAt H (H' τ) (Set.Icc u w) τ := by
      have hval : H' τ = H₁' τ := by simp [H', hlt.le]
      rw [hval]; exact (hd1 τ ⟨hτ.1, hlt.le⟩).congr hL (hL τ ⟨hτ.1, hlt.le⟩)
    exact hsub.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio w, isOpen_Iio, hlt, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)
  · rw [hweq]
    have hval : H' w = H₁' w := by simp [H']
    have h1 : HasDerivWithinAt H (H' w) (Set.Icc u w) w := by
      rw [hval]; exact (hd1 w ⟨huw.le, le_rfl⟩).congr hL (hL w ⟨huw.le, le_rfl⟩)
    have h2 : HasDerivWithinAt H (H' w) (Set.Icc w v) w := by
      rw [hval, heq1]; exact (hd2 w ⟨le_rfl, hwv.le⟩).congr hR (hR w ⟨le_rfl, hwv.le⟩)
    simpa only [Set.Icc_union_Icc_eq_Icc huw.le hwv.le] using h1.union h2
  · have hsub : HasDerivWithinAt H (H' τ) (Set.Icc w v) τ := by
      have hval : H' τ = H₂' τ := by simp [H', not_le.mpr hgt]
      rw [hval]; exact (hd2 τ ⟨hgt.le, hτ.2⟩).congr hR (hR τ ⟨hgt.le, hτ.2⟩)
    exact hsub.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi w, isOpen_Ioi, hgt, fun x hx ↦ ⟨hx.1.le, hx.2.2⟩⟩)

private lemma continuousOn_piecewise_Icc
    {H₁ H₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {u w v : ℝ}
    (huw : u < w) (hwv : w < v)
    (hc1 : ContinuousOn H₁ (Set.Icc u w)) (hc2 : ContinuousOn H₂ (Set.Icc w v))
    (heq : H₁ w = H₂ w) :
    ContinuousOn (fun τ ↦ if τ ≤ w then H₁ τ else H₂ τ) (Set.Icc u v) := by
  let H := fun τ ↦ if τ ≤ w then H₁ τ else H₂ τ
  have hcL : ContinuousOn H (Set.Icc u w) := hc1.congr fun x hx ↦ by simp [H, hx.2]
  have hcR : ContinuousOn H (Set.Icc w v) := hc2.congr fun x hx ↦ by
    by_cases hxw : x ≤ w
    · simp [H, le_antisymm hxw hx.1, heq]
    · simp [H, hxw]
  rw [← Set.Icc_union_Icc_eq_Icc huw.le hwv.le]
  exact hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc

private lemma tendsto_normalDerivLogKernel_glued_diag
    {G₁ G₁' G₁'' G₂ G₂' G₂'' : ℝ → EuclideanSpace ℝ (Fin 2)} {u w v : ℝ}
    (huw : u < w) (hwv : w < v)
    (hd1 : ∀ τ ∈ Set.Icc u w, HasDerivWithinAt G₁ (G₁' τ) (Set.Icc u w) τ)
    (hd1' : ∀ τ ∈ Set.Icc u w, HasDerivWithinAt G₁' (G₁'' τ) (Set.Icc u w) τ)
    (hc1' : ContinuousOn G₁' (Set.Icc u w)) (hc1'' : ContinuousOn G₁'' (Set.Icc u w))
    (hreg1 : ∀ τ ∈ Set.Icc u w, G₁' τ ≠ 0)
    (hd2 : ∀ τ ∈ Set.Icc w v, HasDerivWithinAt G₂ (G₂' τ) (Set.Icc w v) τ)
    (hd2' : ∀ τ ∈ Set.Icc w v, HasDerivWithinAt G₂' (G₂'' τ) (Set.Icc w v) τ)
    (hc2' : ContinuousOn G₂' (Set.Icc w v)) (hc2'' : ContinuousOn G₂'' (Set.Icc w v))
    (hreg2 : ∀ τ ∈ Set.Icc w v, G₂' τ ≠ 0)
    (heq0 : G₁ w = G₂ w) (heq1 : G₁' w = G₂' w) (heq2 : G₁'' w = G₂'' w) :
    let G := fun τ ↦ if τ ≤ w then G₁ τ else G₂ τ
    let G' := fun τ ↦ if τ ≤ w then G₁' τ else G₂' τ
    Tendsto (fun p : ℝ × ℝ ↦ normalDerivLogKernel (G p.1) (G p.2)
        (BoundaryElement.outerUnitNormalParam G' p.2))
      (𝓝[{p ∈ Set.Icc u v ×ˢ Set.Icc u v | p.1 ≠ p.2}] (w, w))
      (𝓝 (-inner ℝ (G₁'' w) (BoundaryElement.outerUnitNormalParam G₁' w) /
        (2 * ‖G₁' w‖ ^ 2))) := by
  intro G G'
  have hdG := hasDerivWithinAt_piecewise_Icc huw hwv hd1 hd2 heq0 heq1
  have hdG' := hasDerivWithinAt_piecewise_Icc huw hwv hd1' hd2' heq1 heq2
  have hcG' := continuousOn_piecewise_Icc huw hwv hc1' hc2' heq1
  have hcG'' := continuousOn_piecewise_Icc huw hwv hc1'' hc2'' heq2
  have hregG : ∀ τ ∈ Set.Icc u v, G' τ ≠ 0 := fun τ hτ ↦ by
    dsimp only [G']; split_ifs with hτw
    · exact hreg1 τ ⟨hτ.1, hτw⟩
    · exact hreg2 τ ⟨le_of_not_ge hτw, hτ.2⟩
  have hdiag := tendsto_normalDerivLogKernel_diag_of_deriv
    (⟨huw.le, hwv.le⟩ : w ∈ Set.Icc u v) hdG hdG' hcG' hcG'' hregG
  rw [show BoundaryElement.outerUnitNormalParam (fun τ ↦ if τ ≤ w then G₁' τ else G₂' τ) w =
      BoundaryElement.outerUnitNormalParam G₁' w by
    rw [BoundaryElement.outerUnitNormalParam_def, BoundaryElement.outerUnitNormalParam_def]
    simp] at hdiag
  simpa only [le_refl, ↓reduceIte] using hdiag

private lemma shift_hasDerivWithinAt {G G' : ℝ → EuclideanSpace ℝ (Fin 2)} {c u v : ℝ}
    (hc : ∀ τ ∈ Set.Icc u v, HasDerivWithinAt G (G' τ) (Set.Icc u v) τ)
    (I' : Set ℝ) (hmap : Set.MapsTo (fun τ : ℝ ↦ τ + c) I' (Set.Icc u v)) :
    ∀ τ ∈ I', HasDerivWithinAt (fun x ↦ G (x + c)) (G' (τ + c)) I' τ := fun τ hτ ↦ by
  have hs : HasDerivWithinAt (fun x : ℝ ↦ x + c) 1 I' τ := by
    simpa using (hasDerivWithinAt_id τ I').add_const c
  convert (hc (τ + c) (hmap hτ)).scomp τ hs hmap using 1
  · rfl
  · rw [one_smul]

/-- Periodic seam limit of the normal-derivative kernel at `(b, a)` for a closed $C^2$ curve
with matching endpoint derivatives $F'(a) = F'(b)$ and $F''(a) = F''(b)$. -/
theorem tendsto_normalDerivLogKernel_period_right
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hFab : F a = F b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0)
    (hd1 : derivWithin F (Set.Icc a b) a = derivWithin F (Set.Icc a b) b)
    (hd2 : iteratedDerivWithin 2 F (Set.Icc a b) a =
      iteratedDerivWithin 2 F (Set.Icc a b) b) :
    Tendsto (fun p : ℝ × ℝ ↦ normalDerivLogKernel (F p.1) (F p.2)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2))
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p ≠ (b, a)}] (b, a))
      (𝓝 (-inner ℝ (iteratedDerivWithin 2 F (Set.Icc a b) b)
          (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) b) /
        (2 * ‖derivWithin F (Set.Icc a b) b‖ ^ 2))) := by
  let I := Set.Icc a b; let γ := b - a; let F' := derivWithin F I
  obtain ⟨hc1, hc2, hdF, hdF'⟩ := c2_deriv_Icc hab hC2
  let I₂ := Set.Icc b (b + γ)
  have hmap : Set.MapsTo (fun τ : ℝ ↦ τ + -γ) I₂ I := fun τ hτ ↦
    ⟨by change a ≤ τ + -(b - a); linarith [hτ.1], by change τ + -(b - a) ≤ b; linarith [hτ.2]⟩
  have hglued := tendsto_normalDerivLogKernel_glued_diag hab
    (by change b < b + (b - a); linarith : b < b + γ)
    hdF hdF' hc1 hc2 hreg (shift_hasDerivWithinAt hdF I₂ hmap)
    (shift_hasDerivWithinAt hdF' I₂ hmap) (hc1.comp (continuousOn_id.add continuousOn_const) hmap)
    (hc2.comp (continuousOn_id.add continuousOn_const) hmap)
    (fun τ hτ ↦ hreg (τ + -γ) (hmap hτ)) (by simp [γ, hFab]) (by simp [γ, hd1]) (by simp [γ, hd2])
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + γ)
  have hφ_map : Tendsto φ (𝓝[{p ∈ I ×ˢ I | p ≠ (b, a)}] (b, a))
      (𝓝[{q ∈ Set.Icc a (b + γ) ×ˢ Set.Icc a (b + γ) | q.1 ≠ q.2}] (b, b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds ((by simp [φ, γ] : φ (b, a) = (b, b)) ▸
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto (b, a))
    · refine ⟨⟨⟨hp.1.1.1, by change p.1 ≤ b + (b - a); linarith [hp.1.1.2]⟩,
        ⟨by change a ≤ p.2 + (b - a); linarith [hp.1.2.1],
          by change p.2 + (b - a) ≤ b + (b - a); linarith [hp.1.2.2]⟩⟩, fun heq ↦ hp.2 ?_⟩
      change p.1 = p.2 + (b - a) at heq
      exact Prod.ext (by linarith [hp.1.1.2, hp.1.2.1]) (by linarith [hp.1.1.2, hp.1.2.1])
  refine (hglued.comp hφ_map).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hG1 : (if p.1 ≤ b then F p.1 else F (p.1 + -γ)) = F p.1 := by simp [hp.1.1.2]
  have hG2' : (if p.2 + γ ≤ b then F' (p.2 + γ) else F' (p.2 + γ + -γ)) = F' p.2 ∧
      (if p.2 + γ ≤ b then F (p.2 + γ) else F (p.2 + γ + -γ)) = F p.2 := by
    by_cases hle : p.2 + γ ≤ b
    · have hp2 : p.2 = a := by change p.2 + (b - a) ≤ b at hle; linarith [hp.1.2.1]
      have hab' : a + γ = b := by change a + (b - a) = b; ring
      simp [hp2, hab', F', I, hd1.symm, hFab]
    · simp [hle]
  dsimp only [Function.comp_apply, φ]
  rw [hG1, hG2'.2, BoundaryElement.outerUnitNormalParam_def, hG2'.1,
    ← BoundaryElement.outerUnitNormalParam_def]

/-- Periodic seam limit of the normal-derivative kernel at `(a, b)` for a closed $C^2$ curve
with matching endpoint derivatives $F'(a) = F'(b)$ and $F''(a) = F''(b)$. -/
theorem tendsto_normalDerivLogKernel_period_left
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hFab : F a = F b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0)
    (hd1 : derivWithin F (Set.Icc a b) a = derivWithin F (Set.Icc a b) b)
    (hd2 : iteratedDerivWithin 2 F (Set.Icc a b) a =
      iteratedDerivWithin 2 F (Set.Icc a b) b) :
    Tendsto (fun p : ℝ × ℝ ↦ normalDerivLogKernel (F p.1) (F p.2)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2))
      (𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p ≠ (a, b)}] (a, b))
      (𝓝 (-inner ℝ (iteratedDerivWithin 2 F (Set.Icc a b) a)
          (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) a) /
        (2 * ‖derivWithin F (Set.Icc a b) a‖ ^ 2))) := by
  let I := Set.Icc a b; let γ := b - a
  let F' := derivWithin F I; let F'' := iteratedDerivWithin 2 F I
  obtain ⟨hc1, hc2, hdF, hdF'⟩ := c2_deriv_Icc hab hC2
  let I₁ := Set.Icc (a - γ) a
  have hmap : Set.MapsTo (fun τ : ℝ ↦ τ + γ) I₁ I := fun τ hτ ↦
    ⟨by change a ≤ τ + (b - a); linarith [hτ.1], by change τ + (b - a) ≤ b; linarith [hτ.2]⟩
  have hglued := tendsto_normalDerivLogKernel_glued_diag
    (by change a - (b - a) < a; linarith : a - γ < a) hab
    (shift_hasDerivWithinAt hdF I₁ hmap) (shift_hasDerivWithinAt hdF' I₁ hmap)
    (hc1.comp (continuousOn_id.add continuousOn_const) hmap)
    (hc2.comp (continuousOn_id.add continuousOn_const) hmap)
    (fun τ hτ ↦ hreg (τ + γ) (hmap hτ)) hdF hdF' hc1 hc2 hreg
    (by simp [γ, hFab]) (by simp [γ, hd1]) (by simp [γ, hd2])
  have hlim_eq : -inner ℝ (F'' (a + γ)) (BoundaryElement.outerUnitNormalParam
        (fun x ↦ F' (x + γ)) a) / (2 * ‖F' (a + γ)‖ ^ 2) =
      -inner ℝ (F'' a) (BoundaryElement.outerUnitNormalParam F' a) / (2 * ‖F' a‖ ^ 2) := by
    rw [BoundaryElement.outerUnitNormalParam_def, BoundaryElement.outerUnitNormalParam_def]
    simp [F', F'', I, γ, hd1, hd2]
  rw [hlim_eq] at hglued
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - γ)
  have hφ_map : Tendsto φ (𝓝[{p ∈ I ×ˢ I | p ≠ (a, b)}] (a, b))
      (𝓝[{q ∈ Set.Icc (a - γ) b ×ˢ Set.Icc (a - γ) b | q.1 ≠ q.2}] (a, a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun p hp ↦ ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds ((by simp [φ, γ] : φ (a, b) = (a, a)) ▸
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto (a, b))
    · refine ⟨⟨⟨by change a - (b - a) ≤ p.1; linarith [hp.1.1.1], hp.1.1.2⟩,
        ⟨by change a - (b - a) ≤ p.2 - (b - a); linarith [hp.1.2.1],
          by change p.2 - (b - a) ≤ b; linarith [hp.1.2.2]⟩⟩, fun heq ↦ hp.2 ?_⟩
      change p.1 = p.2 - (b - a) at heq
      exact Prod.ext (by linarith [hp.1.1.2, hp.1.1.1, hp.1.2.2])
        (by linarith [hp.1.1.1, hp.1.2.2])
  refine (hglued.comp hφ_map).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hG1 : (if p.1 ≤ a then F (p.1 + γ) else F p.1) = F p.1 := by
    by_cases hle : p.1 ≤ a
    · simp [le_antisymm hle hp.1.1.1, show a + γ = b by change a + (b - a) = b; ring, hFab]
    · simp [hle]
  have h2_le : p.2 - γ ≤ a := by change p.2 - (b - a) ≤ a; linarith [hp.1.2.2]
  dsimp only [Function.comp_apply, φ]
  rw [hG1, show (if p.2 - γ ≤ a then F (p.2 - γ + γ) else F (p.2 - γ)) = F p.2 by simp [h2_le],
    BoundaryElement.outerUnitNormalParam_def,
    show (if p.2 - γ ≤ a then F' (p.2 - γ + γ) else F' (p.2 - γ)) = F' p.2 by simp [h2_le],
    ← BoundaryElement.outerUnitNormalParam_def]

private lemma continuousWithinAt_beta2ExtendedKernel_diag
    (isClosed : Bool) {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0) :
    ContinuousWithinAt (Function.uncurry (beta2ExtendedKernel isClosed F a b))
      (Set.Icc a b ×ˢ Set.Icc a b) (t₀, t₀) := by
  set I := Set.Icc a b; set D := I ×ˢ I
  set F' := derivWithin F I; set F'' := iteratedDerivWithin 2 F I
  set ν := BoundaryElement.outerUnitNormalParam F'
  obtain ⟨hc1, hc2, _, _⟩ := c2_deriv_Icc hab hC2
  have hν_cont := continuousOn_outerUnitNormalParam hc1 hreg
  have hoff : Tendsto (Function.uncurry (beta2ExtendedKernel isClosed F a b))
      (𝓝[{p ∈ D | p.1 ≠ p.2}] (t₀, t₀)) (𝓝 (beta2ExtendedKernel isClosed F a b t₀ t₀)) := by
    rw [beta2ExtendedKernel_self]
    refine (tendsto_normalDerivLogKernel_diag_2d hab ht₀ hC2 hreg).congr' ?_
    cases isClosed
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (beta2ExtendedKernel_false_of_ne F a b hp.2).symm
    · have hball : Metric.ball ((t₀, t₀) : ℝ × ℝ) ((b - a) / 3) ∈ 𝓝 (t₀, t₀) :=
        Metric.ball_mem_nhds (t₀, t₀) (by linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with p hp hpball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpball
      have hper : |p.1 - p.2| ≠ b - a :=
        (calc |p.1 - p.2| = |(p.1 - t₀) - (p.2 - t₀)| := by ring_nf
          _ ≤ |p.1 - t₀| + |p.2 - t₀| := abs_sub _ _
          _ < (b - a) / 3 + (b - a) / 3 := add_lt_add hpball.1 hpball.2
          _ < b - a := by linarith).ne
      exact (beta2ExtendedKernel_true_of_ne F hp.2 hper).symm
  refine continuousWithinAt_of_off_diag hoff <| ((((hc2 t₀ ht₀).inner (hν_cont t₀ ht₀)).neg).div
    (continuousWithinAt_const.mul ((hc1 t₀ ht₀).norm.pow 2))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t₀ ht₀))))).congr
    (fun s _ ↦ beta2ExtendedKernel_self isClosed F a b s)
    (beta2ExtendedKernel_self isClosed F a b t₀)

private lemma continuousWithinAt_of_punctured_point
    {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (hpunct : Tendsto f (𝓝[{p ∈ D | p ≠ p₀}] p₀) (𝓝 (f p₀))) :
    ContinuousWithinAt f D p₀ := by
  have hD : D = {p ∈ D | p ≠ p₀} ∪ ({p₀} ∩ D) := by ext p; simp; tauto
  rw [ContinuousWithinAt, hD, nhdsWithin_union]
  exact hpunct.sup (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun p hp ↦ hp.1.symm ▸ rfl))

private lemma continuousWithinAt_offDiag_normalDeriv
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s₀ t₀ : ℝ} (hcF : ContinuousOn F (Set.Icc a b))
    (hν_cont : ContinuousOn (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)))
      (Set.Icc a b)) (hs₀ : s₀ ∈ Set.Icc a b) (ht₀ : t₀ ∈ Set.Icc a b) (hFs : F s₀ ≠ F t₀) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ normalDerivLogKernel (F p.1) (F p.2)
        (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2))
      (Set.Icc a b ×ˢ Set.Icc a b) (s₀, t₀) :=
  let D := Set.Icc a b ×ˢ Set.Icc a b
  have hcF1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p.1) D (s₀, t₀) :=
    (hcF s₀ hs₀).comp continuous_fst.continuousWithinAt (fun _ (hp : _ ∈ D) ↦ hp.1)
  have hcF2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p.2) D (s₀, t₀) :=
    (hcF t₀ ht₀).comp continuous_snd.continuousWithinAt (fun _ (hp : _ ∈ D) ↦ hp.2)
  have hcν2 : ContinuousWithinAt
      (fun p : ℝ × ℝ ↦ BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2)
      D (s₀, t₀) := ContinuousWithinAt.comp (f := Prod.snd) (x := (s₀, t₀))
    (hν_cont t₀ ht₀) continuous_snd.continuousWithinAt (fun _ (hp : _ ∈ D) ↦ hp.2)
  (((hcF2.sub hcF1).inner hcν2).div ((hcF1.sub hcF2).norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hFs)))).congr
    (fun _ _ ↦ by simp) (by simp)

/-- Joint continuity on $[a, b] \times [a, b]$ of the continuously extended $\boldsymbol{\beta}_2$
normal-derivative kernel `beta2ExtendedKernel false` for any regular $C^2$ open curve
$\mathbf{F}$. -/
theorem continuousOn_beta2ExtendedKernel_open
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : BoundaryElement.IsOpenCurve F a b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0) :
    ContinuousOn (Function.uncurry (beta2ExtendedKernel false F a b))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨hc1, _, _, _⟩ := c2_deriv_Icc hF.lt hC2
  have hν_cont := continuousOn_outerUnitNormalParam hc1 hreg
  intro ⟨s₀, t₀⟩ hp₀
  by_cases hst : s₀ = t₀
  · rw [hst]; exact continuousWithinAt_beta2ExtendedKernel_diag false hF.lt hp₀.2 hC2 hreg
  · have hFs : F s₀ ≠ F t₀ := fun heq ↦ hst (hF.injOn_Icc hp₀.1 hp₀.2 heq)
    refine (continuousWithinAt_offDiag_normalDeriv hF.continuousOn hν_cont hp₀.1 hp₀.2
      hFs).congr_of_eventuallyEq ?_ (beta2ExtendedKernel_false_of_ne F a b hst)
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hst)] with p hp
    exact beta2ExtendedKernel_false_of_ne F a b hp

/-- Joint continuity on $[a, b] \times [a, b]$ of the continuously extended $\boldsymbol{\beta}_2$
normal-derivative kernel `beta2ExtendedKernel true` for any regular $C^2$ closed curve
$\mathbf{F}$ with matching endpoint derivatives $F'(a) = F'(b)$ and $F''(a) = F''(b)$
(`Quadrature.tex:191–194`). -/
theorem continuousOn_beta2ExtendedKernel_closed
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : BoundaryElement.IsClosedCurve F a b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0)
    (hd1 : derivWithin F (Set.Icc a b) a = derivWithin F (Set.Icc a b) b)
    (hd2 : iteratedDerivWithin 2 F (Set.Icc a b) a =
      iteratedDerivWithin 2 F (Set.Icc a b) b) :
    ContinuousOn (Function.uncurry (beta2ExtendedKernel true F a b))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨hc1, _, _, _⟩ := c2_deriv_Icc hF.lt hC2
  have hν_cont := continuousOn_outerUnitNormalParam hc1 hreg
  intro ⟨s₀, t₀⟩ hp₀
  by_cases hst : s₀ = t₀
  · rw [hst]; exact continuousWithinAt_beta2ExtendedKernel_diag true hF.lt hp₀.2 hC2 hreg
  · by_cases hper : |s₀ - t₀| = b - a
    · have hball_fn : ∀ {x₀ y₀ : ℝ}, x₀ ∈ Set.Icc a b → y₀ ∈ Set.Icc a b →
          |x₀ - y₀| = b - a →
          ∀ᶠ p in 𝓝[{p ∈ Set.Icc a b ×ˢ Set.Icc a b | p ≠ (x₀, y₀)}] (x₀, y₀),
            beta2ExtendedKernel true F a b p.1 p.2 =
              normalDerivLogKernel (F p.1) (F p.2)
                (BoundaryElement.outerUnitNormalParam (derivWithin F (Set.Icc a b)) p.2) := by
        intro x₀ y₀ hx₀ hy₀ hxy
        have hball : Metric.ball ((x₀, y₀) : ℝ × ℝ) ((b - a) / 3) ∈ 𝓝 (x₀, y₀) :=
          Metric.ball_mem_nhds ((x₀, y₀) : ℝ × ℝ) (by linarith [hF.lt])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with p hp hpball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpball
        have hp_ne : p.1 ≠ p.2 := fun heq ↦ by
          have h1 := abs_lt.mp hpball.1; have h2 := abs_lt.mp hpball.2
          rcases le_or_gt (x₀ - y₀) 0 with h | h
          · rw [abs_of_nonpos h] at hxy; linarith [h1.1, h2.2, hF.lt]
          · rw [abs_of_pos h] at hxy; linarith [h1.2, h2.1, hF.lt]
        have hp_per : |p.1 - p.2| ≠ b - a := fun heq ↦ hp.2 <| by
          rcases le_or_gt (x₀ - y₀) 0 with h1 | h1 <;> rcases le_or_gt (p.1 - p.2) 0 with h2 | h2
          · rw [abs_of_nonpos h1] at hxy; rw [abs_of_nonpos h2] at heq
            ext <;> linarith [hx₀.1, hy₀.2, hp.1.1.1, hp.1.2.2]
          · rw [abs_of_nonpos h1] at hxy; rw [abs_of_pos h2] at heq
            linarith [(abs_lt.mp hpball.1).2, (abs_lt.mp hpball.2).1, hx₀.1, hy₀.2,
              hp.1.1.2, hp.1.2.1, hF.lt]
          · rw [abs_of_pos h1] at hxy; rw [abs_of_nonpos h2] at heq
            linarith [(abs_lt.mp hpball.1).1, (abs_lt.mp hpball.2).2, hx₀.2, hy₀.1,
              hp.1.1.1, hp.1.2.2, hF.lt]
          · rw [abs_of_pos h1] at hxy; rw [abs_of_pos h2] at heq
            ext <;> linarith [hx₀.2, hy₀.1, hp.1.1.2, hp.1.2.1]
        exact beta2ExtendedKernel_true_of_ne F hp_ne hp_per
      rcases le_or_gt (s₀ - t₀) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hper
        have hper_ab : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hF.lt)]
        rw [show s₀ = a by linarith [hp₀.1.1, hp₀.2.2],
          show t₀ = b by linarith [hp₀.1.1, hp₀.2.2] ]
        refine continuousWithinAt_of_punctured_point ?_
        rw [Function.uncurry_apply_pair, beta2ExtendedKernel_true_of_period F hper_ab]
        exact (tendsto_normalDerivLogKernel_period_left hF.lt hF.endpoints_eq hC2 hreg hd1
          hd2).congr'
          ((hball_fn ⟨le_rfl, hF.lt.le⟩ ⟨hF.lt.le, le_rfl⟩ hper_ab).mono fun _ h ↦ h.symm)
      · rw [abs_of_pos hgt] at hper
        have hper_ba : |b - a| = b - a := abs_of_pos (sub_pos.mpr hF.lt)
        rw [show s₀ = b by linarith [hp₀.1.2, hp₀.2.1],
          show t₀ = a by linarith [hp₀.1.2, hp₀.2.1] ]
        refine continuousWithinAt_of_punctured_point ?_
        rw [Function.uncurry_apply_pair, beta2ExtendedKernel_true_of_period F hper_ba]
        exact (tendsto_normalDerivLogKernel_period_right hF.lt hF.endpoints_eq hC2 hreg hd1
          hd2).congr'
          ((hball_fn ⟨hF.lt.le, le_rfl⟩ ⟨le_rfl, hF.lt.le⟩ hper_ba).mono fun _ h ↦ h.symm)
    · have hFs : F s₀ ≠ F t₀ := fun heq ↦ by
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · rcases lt_or_eq_of_le hp₀.2.2 with htb | htb
          · exact hst (hF.injOn_Ico ⟨hp₀.1.1, hlt.trans htb⟩ ⟨hp₀.2.1, htb⟩ heq)
          · dsimp only at htb; rw [htb] at heq hlt hper
            have hsa : s₀ = a := hF.injOn_Ico ⟨hp₀.1.1, hlt⟩ ⟨le_rfl, hF.lt⟩
              (heq.trans hF.endpoints_eq.symm)
            exact hper (by rw [hsa, abs_sub_comm, abs_of_pos (sub_pos.mpr hF.lt)])
        · rcases lt_or_eq_of_le hp₀.1.2 with hsb | hsb
          · exact hst (hF.injOn_Ico ⟨hp₀.1.1, hsb⟩ ⟨hp₀.2.1, hgt.trans hsb⟩ heq)
          · dsimp only at hsb; rw [hsb] at heq hgt hper
            have hta : t₀ = a := hF.injOn_Ico ⟨hp₀.2.1, hgt⟩ ⟨le_rfl, hF.lt⟩
              (heq.symm.trans hF.endpoints_eq.symm)
            exact hper (by rw [hta, abs_of_pos (sub_pos.mpr hF.lt)])
      have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2 ∧ |p.1 - p.2| ≠ b - a} :=
        (isOpen_ne_fun continuous_fst continuous_snd).inter
          (isOpen_ne_fun (continuous_fst.sub continuous_snd).abs continuous_const)
      refine (continuousWithinAt_offDiag_normalDeriv hF.continuousOn hν_cont hp₀.1 hp₀.2
        hFs).congr_of_eventuallyEq ?_ (beta2ExtendedKernel_true_of_ne F hst hper)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hst, hper⟩)] with p hp
      exact beta2ExtendedKernel_true_of_ne F hp.1 hp.2

/-- Unified joint continuity on $[a, b] \times [a, b]$ of the continuously extended
$\boldsymbol{\beta}_2$ normal-derivative kernel `beta2ExtendedKernel` for any regular $C^2$ open
(`isClosed = false`) or periodic closed (`isClosed = true`) boundary curve $\mathbf{F}$
(`Quadrature.tex:191–194`). -/
theorem continuousOn_beta2ExtendedKernel (isClosed : Bool)
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : if isClosed then BoundaryElement.IsClosedCurve F a b
      else BoundaryElement.IsOpenCurve F a b)
    (hC2 : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin F (Set.Icc a b) t ≠ 0)
    (hseam : isClosed = true →
      derivWithin F (Set.Icc a b) a = derivWithin F (Set.Icc a b) b ∧
      iteratedDerivWithin 2 F (Set.Icc a b) a = iteratedDerivWithin 2 F (Set.Icc a b) b) :
    ContinuousOn (Function.uncurry (beta2ExtendedKernel isClosed F a b))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  cases isClosed
  · exact continuousOn_beta2ExtendedKernel_open hF hC2 hreg
  · exact continuousOn_beta2ExtendedKernel_closed hF hC2 hreg (hseam rfl).1 (hseam rfl).2

end Papers.arxiv_1807_03563
