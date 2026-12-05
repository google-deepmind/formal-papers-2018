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

public import Papers.arxiv_1807_03563.QuasiInterpQuadrature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Clamped Spaces, Error Functionals & Kernel Smoothness (`arXiv:1807.03563v1`)

Foundational definitions and structural lemmas supporting Section 4.5 (`Quadrature.tex:257–352`)
of Falini, Giannelli, Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with hierarchical
B-splines based on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`), proved under
standard Lean axioms:

1. **Quadrature Error Functionals (`\eqref{errquad}`, `Quadrature.tex:271–274`)**:
   * Regular and singular B-spline quadrature errors `regularQuadError` ($e(h_{\ell_i})$) and
     `singularQuadError` ($E(h_{\ell_i}, s)$), and $L^\infty$ derivative norm `linfDerivNormOn`.
2. **Smoothness Away from Singularities (`Quadrature.tex:257–259`)**:
   * When $s$ stays away from $[c_1, c_2]$ (and from periodic endpoint images $|s - t| = b - a$ on
     closed curves), $t \mapsto K_2(s, t)$ is $C^\infty$ on $[c_1, c_2]$
     (`contDiffOn_singularSplitKernel_open`, `contDiffOn_singularSplitKernel_closed`), so
     `singularBsplineIntegral` reduces to `regularBsplineIntegral` on $K_2(s, \cdot) g$
     (`singularBsplineIntegral_eq_regular`), enabling regular quadrature `\eqref{Q2}` on regular
     inner integrals to avoid ill-conditioned modified moments.
3. **Uniform Hierarchical Clamping & Integral Representation (`Quadrature.tex:152–166, 290–308`)**:
   * Clamped local representation `localHierarchicalSpline` of any level-$\ell$ uniform
     hierarchical B-spline inside `BSpline.splineSpace (localHierarchicalKnotVector ...)`, with
     $h_\ell \le c_2 - c_1 \le (d + 1)\,h_\ell$ (`support_endpoints_sub_dyadicCellSize`) and
     $\int_{c_1}^{c_2} B_i^{\mathcal{H}} \le h_\ell$ (`integral_localHierarchicalSpline_le`).
   * Measurability, uniform spline bounds, `IntervalIntegrable` helpers, and integral error
     representations `regularQuadError_eq_integral_sub_quasiInterp` and
     `singularQuadError_eq_integral_sub_quasiInterp`.

## Main declarations

* `Papers.«arxiv-1807.03563».regularQuadError`,
  `Papers.«arxiv-1807.03563».singularQuadError`,
  `Papers.«arxiv-1807.03563».linfDerivNormOn`
* `Papers.«arxiv-1807.03563».singularBsplineIntegral_eq_regular`,
  `Papers.«arxiv-1807.03563».contDiffOn_singularSplitKernel_open`,
  `Papers.«arxiv-1807.03563».contDiffOn_singularSplitKernel_closed`,
  `Papers.«arxiv-1807.03563».contDiffOn_singularSplitKernel_mul`
* `Papers.«arxiv-1807.03563».localHierarchicalKnotVector`,
  `Papers.«arxiv-1807.03563».localHierarchicalSpline`,
  `Papers.«arxiv-1807.03563».localHierarchicalSpline_mem_splineSpace`,
  `Papers.«arxiv-1807.03563».support_endpoints_sub_dyadicCellSize`,
  `Papers.«arxiv-1807.03563».integral_localHierarchicalSpline_le`
* `Papers.«arxiv-1807.03563».regularQuadError_eq_integral_sub_quasiInterp`,
  `Papers.«arxiv-1807.03563».singularQuadError_eq_integral_sub_quasiInterp`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v1`, lines 152–166,
  257–308): Remark (`Quadrature.tex:257–259`), `\eqref{errquad}`, and support/integral setup of
  Proposition 1 (`\label{prn1}`).
-/

public section

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators ContDiff Interval Real Topology

namespace Papers.arxiv_1807_03563

/-! ### 1. Quadrature Error Functionals `\eqref{errquad}` and Regularity Away from Singularities -/

/-- Regular B-spline-weighted quadrature error $e := I_B[g] - \mathcal{I}^Q_B[g]$
(`\eqref{errquad}`, `Quadrature.tex:272`). -/
noncomputable def regularQuadError (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) : ℝ :=
  regularBsplineIntegral B g c₁ c₂ - regularBsplineQuad n p c₁ c₂ Ξ_prod B g

theorem regularQuadError_def (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) :
    regularQuadError n p c₁ c₂ Ξ_prod B g =
      regularBsplineIntegral B g c₁ c₂ - regularBsplineQuad n p c₁ c₂ Ξ_prod B g := by rfl

@[simp, grind =]
theorem regularQuadError_apply (n p : ℕ) (c₁ c₂ : ℝ) (Ξ_prod : BSpline.KnotVector)
    (B g : ℝ → ℝ) :
    regularQuadError n p c₁ c₂ Ξ_prod B g =
      regularBsplineIntegral B g c₁ c₂ - regularBsplineQuad n p c₁ c₂ Ξ_prod B g := by rfl

/-- Singular B-spline-weighted quadrature error $E(\cdot, s) := I_{w^s}[g] -
\mathcal{I}^Q_{w^s}[g]$ (`\eqref{errquad}`, `Quadrature.tex:273`). -/
noncomputable def singularQuadError (isClosed : Bool) (a b : ℝ) (n p : ℕ) (c₁ c₂ : ℝ)
    (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) : ℝ :=
  singularBsplineIntegral isClosed a b B g c₁ c₂ s -
    singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s

theorem singularQuadError_def (isClosed : Bool) (a b : ℝ) (n p : ℕ) (c₁ c₂ : ℝ)
    (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) :
    singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s =
      singularBsplineIntegral isClosed a b B g c₁ c₂ s -
        singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s := by rfl

@[simp, grind =]
theorem singularQuadError_apply (isClosed : Bool) (a b : ℝ) (n p : ℕ) (c₁ c₂ : ℝ)
    (Ξ_prod : BSpline.KnotVector) (B g : ℝ → ℝ) (s : ℝ) :
    singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s =
      singularBsplineIntegral isClosed a b B g c₁ c₂ s -
        singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s := by rfl

/-- Supremum $L^\infty$ norm $\|D^k g\|_{L^\infty(D)}$ of the `k`-th within-derivative of `g` on a
set `D ⊆ ℝ`. -/
noncomputable def linfDerivNormOn (g : ℝ → ℝ) (k : ℕ) (D : Set ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖iteratedDerivWithin k g D t‖) '' D)

theorem linfDerivNormOn_def (g : ℝ → ℝ) (k : ℕ) (D : Set ℝ) :
    linfDerivNormOn g k D = sSup ((fun t : ℝ ↦ ‖iteratedDerivWithin k g D t‖) '' D) := by rfl

@[simp, grind =]
theorem linfDerivNormOn_apply (g : ℝ → ℝ) (k : ℕ) (D : Set ℝ) :
    linfDerivNormOn g k D = sSup ((fun t : ℝ ↦ ‖iteratedDerivWithin k g D t‖) '' D) := by rfl

theorem norm_iteratedDerivWithin_le_linfDerivNormOn {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {k : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc c₁ c₂))
    {t : ℝ} (ht : t ∈ Set.Icc c₁ c₂) :
    ‖iteratedDerivWithin k g (Set.Icc c₁ c₂) t‖ ≤ linfDerivNormOn g k (Set.Icc c₁ c₂) := by
  rw [linfDerivNormOn_apply]
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖iteratedDerivWithin k g (Set.Icc c₁ c₂) x‖)
      (Set.Icc c₁ c₂) :=
    (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hc)).norm
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove (Set.mem_image_of_mem _ ht)

/-- Rewriting `singularBsplineIntegral` as `regularBsplineIntegral` with integrand
$t \mapsto K_2(s, t) \, g(t)$ (`Quadrature.tex:257–259`). -/
theorem singularBsplineIntegral_eq_regular (isClosed : Bool) (a b : ℝ) (B g : ℝ → ℝ)
    (c₁ c₂ s : ℝ) :
    singularBsplineIntegral isClosed a b B g c₁ c₂ s =
      regularBsplineIntegral B (fun t ↦ singularSplitKernel isClosed a b s t * g t) c₁ c₂ := by
  rw [singularBsplineIntegral_apply, regularBsplineIntegral_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ by ring

/-- **Smoothness of open-curve $K_2$ away from $s$ (`Quadrature.tex:257–259`)**: when
$s \notin [c_1, c_2]$, $t \mapsto K_2(s, t)$ is $C^\infty$ on $[c_1, c_2]$. -/
theorem contDiffOn_singularSplitKernel_open {a b c₁ c₂ s : ℝ} (hs : s ∉ Set.Icc c₁ c₂) :
    ContDiffOn ℝ ⊤ (fun t ↦ singularSplitKernel false a b s t) (Set.Icc c₁ c₂) := by
  have hfn : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((s - t) ^ 2))
      (Set.Icc c₁ c₂) := by
    refine contDiffOn_const.mul (ContDiffOn.log ?_ fun t ht ↦ ?_)
    · exact ((contDiff_const.sub contDiff_id).pow 2).contDiffOn
    · have hne : s - t ≠ 0 := sub_ne_zero.mpr fun heq ↦ hs (heq ▸ ht)
      exact pow_ne_zero 2 hne
  refine hfn.congr fun t _ ↦ ?_
  simp only [singularSplitKernel_apply, distSplit_false, openDistSplit_apply]
  rw [← sq_abs (s - t), Real.log_pow, Nat.cast_ofNat]
  ring

/-- **Smoothness of closed-curve $K_2$ away from singularities (`Quadrature.tex:257–259`)**: when
$a < b$ and $s \ne t$ and $|s - t| \ne b - a$ on $[c_1, c_2]$, $t \mapsto K_2(s, t)$ is
$C^\infty$ on $[c_1, c_2]$. -/
theorem contDiffOn_singularSplitKernel_closed {a b c₁ c₂ s : ℝ} (hab : a < b)
    (hs : ∀ t ∈ Set.Icc c₁ c₂, s ≠ t ∧ |s - t| ≠ b - a) :
    ContDiffOn ℝ ⊤ (fun t ↦ singularSplitKernel true a b s t) (Set.Icc c₁ c₂) := by
  let γ := b - a
  let φ : ℝ → ℝ := fun t ↦ ((s - t) ^ 2 * ((s - t) ^ 2 - γ ^ 2) ^ 2) / γ ^ 4
  have hfn : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (φ t)) (Set.Icc c₁ c₂) := by
    refine contDiffOn_const.mul (ContDiffOn.log ?_ fun t ht ↦ ?_)
    · exact ((((contDiff_const.sub contDiff_id).pow 2).mul
        ((((contDiff_const.sub contDiff_id).pow 2).sub
          contDiff_const).pow 2)).div_const _).contDiffOn
    · have hpos := closedDistSplit_pos hab (hs t ht).1 (hs t ht).2
      have hsq : φ t = (closedDistSplit a b s t) ^ 2 := by
        simp only [φ, γ, closedDistSplit_apply, div_pow, mul_pow, sq_abs]; ring
      rw [hsq]
      exact pow_ne_zero 2 hpos.ne'
  refine hfn.congr fun t _ ↦ ?_
  have hsq : φ t = (closedDistSplit a b s t) ^ 2 := by
    simp only [φ, γ, closedDistSplit_apply, div_pow, mul_pow, sq_abs]; ring
  simp only [singularSplitKernel_apply, distSplit_true]
  rw [hsq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Regularity reduction for `\eqref{Q2}` on regular inner integrals (`Quadrature.tex:257–259`):
whenever $K_2(s, \cdot)$ avoids singularities on $[c_1, c_2]$ and $g \in C^{p+1}[c_1, c_2]$, the
product $t \mapsto K_2(s, t) \, g(t)$ lies in $C^{p+1}[c_1, c_2]$. -/
theorem contDiffOn_singularSplitKernel_mul (isClosed : Bool) {a b c₁ c₂ s : ℝ}
    (hab : isClosed = true → a < b)
    (hs : ∀ t ∈ Set.Icc c₁ c₂, s ≠ t ∧ (isClosed = true → |s - t| ≠ b - a))
    {p : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc c₁ c₂)) :
    ContDiffOn ℝ (p + 1) (fun t ↦ singularSplitKernel isClosed a b s t * g t) (Set.Icc c₁ c₂) := by
  have hk : ContDiffOn ℝ ⊤ (fun t ↦ singularSplitKernel isClosed a b s t) (Set.Icc c₁ c₂) := by
    cases isClosed with
    | false => exact contDiffOn_singularSplitKernel_open fun hmem ↦ (hs s hmem).1 rfl
    | true => exact contDiffOn_singularSplitKernel_closed (hab rfl) fun t ht ↦
        ⟨(hs t ht).1, (hs t ht).2 rfl⟩
  exact (hk.of_le le_top).mul hg

/-! ### 2. Level-`ℓ` Uniform Hierarchical Basis Clamping onto `BSpline.splineSpace` -/

/-- Number of uniform spans in the local support of the `(ℓ, j)` hierarchical B-spline of degree
`d` starting from `m₀` coarse knots (`1 ≤ K ≤ d + 1`). -/
def localHierarchicalNumIntervals (d m₀ ℓ j : ℕ) : ℕ :=
  min (j + 1) (BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ)) - (j - d)

theorem localHierarchicalNumIntervals_def (d m₀ ℓ j : ℕ) :
    localHierarchicalNumIntervals d m₀ ℓ j =
      min (j + 1) (BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ)) - (j - d) := by rfl

/-- Local clamped uniform open knot vector on the support `[kℓ j, kℓ (j + d + 1)]` of the `(ℓ, j)`
level-`ℓ` hierarchical B-spline (`Quadrature.tex:152–166`). -/
noncomputable def localHierarchicalKnotVector (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) : BSpline.KnotVector :=
  let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  Quadrature.uniformOpenKnotVector (localHierarchicalNumIntervals d m₀ ℓ j) d
    (kℓ j) (kℓ (j + d + 1))

theorem localHierarchicalKnotVector_def (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) :
    localHierarchicalKnotVector k₀ d m₀ ℓ j =
      let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
      Quadrature.uniformOpenKnotVector (localHierarchicalNumIntervals d m₀ ℓ j) d
        (kℓ j) (kℓ (j + d + 1)) := by rfl

/-- Local clamped B-spline representative of `BSpline.hierarchicalBasis k₀ d m₀ ℓ j` on
`localHierarchicalKnotVector k₀ d m₀ ℓ j`. -/
noncomputable def localHierarchicalSpline (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) (x : ℝ) : ℝ :=
  BSpline.clampedBasisFun (localHierarchicalKnotVector k₀ d m₀ ℓ j) (min j d) x

theorem localHierarchicalSpline_def (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) :
    localHierarchicalSpline k₀ d m₀ ℓ j =
      BSpline.clampedBasisFun (localHierarchicalKnotVector k₀ d m₀ ℓ j) (min j d) := by rfl

theorem one_le_localHierarchicalNumIntervals {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (ℓ : ℕ) {j : ℕ}
    (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    1 ≤ localHierarchicalNumIntervals d m₀ ℓ j ∧
      localHierarchicalNumIntervals d m₀ ℓ j ≤ d + 1 := by
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hs := BSpline.numSpans_iteratedNumKnots_pos hk₀.two_mul_le ℓ
  rw [BSpline.numBasis_def] at hj
  rw [BSpline.numSpans_def] at hs
  rw [localHierarchicalNumIntervals_def, BSpline.numSpans_def]
  omega

/-- Closed-form uniform knot value at level `ℓ` for every knot index `q : ℕ`, covering the left
clamped region, the uniform interior spans, and the right clamped region simultaneously. -/
theorem iteratedBisectKnot_uniform_eq {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    (ℓ q : ℕ) :
    BSpline.iteratedBisectKnot k₀ d m₀ ℓ q =
      a + ((min (q - d) (BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ)) : ℕ) : ℝ) *
        dyadicCellSize h₀ ℓ := by
  set mℓ := BSpline.iteratedNumKnots d m₀ ℓ
  set S := BSpline.numSpans d mℓ
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  have hS : S = mℓ - 2 * d - 1 := BSpline.numSpans_def d mℓ
  rcases le_or_gt q d with hqd | hqd
  · rw [hkℓ.left_clamped hqd, show q - d = 0 by omega, Nat.zero_min, Nat.cast_zero, zero_mul,
      add_zero]
  · rcases le_or_gt q (d + S) with hqS | hqS
    · have hmin : min (q - d) S = q - d := Nat.min_eq_left (by omega)
      have hqeq : q = d + (q - d) := by omega
      have hc_le : q - d ≤ BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ) := by
        dsimp only [S, mℓ] at hqS; omega
      rw [hmin]
      conv_lhs => rw [hqeq]
      rw [BSpline.iteratedBisectKnot_uniform hk₀ hunif ℓ hc_le, dyadicCellSize_def]
    · have hmin : min (q - d) S = S := Nat.min_eq_right (by omega)
      have hrc1 : mℓ - d - 1 ≤ q := by omega
      have hrc2 : mℓ - d - 1 ≤ d + S := by omega
      have h1 := hkℓ.right_clamped hrc1
      have h2 := hkℓ.right_clamped hrc2
      rw [hmin, h1, ← h2, BSpline.iteratedBisectKnot_uniform hk₀ hunif ℓ le_rfl,
        dyadicCellSize_def]

/-- Support endpoints and dyadic cell-width bounds $h_\ell \le c_2 - c_1 \le (d + 1)\,h_\ell$
for a level-`ℓ` hierarchical B-spline (`Quadrature.tex:303, 307`). -/
theorem support_endpoints_sub_dyadicCellSize {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let h := dyadicCellSize h₀ ℓ
    let K := localHierarchicalNumIntervals d m₀ ℓ j
    kℓ (j + d + 1) - kℓ j = (K : ℝ) * h ∧
      h ≤ kℓ (j + d + 1) - kℓ j ∧ kℓ (j + d + 1) - kℓ j ≤ (d + 1 : ℝ) * h ∧
      kℓ j < kℓ (j + d + 1) ∧ Set.Icc (kℓ j) (kℓ (j + d + 1)) ⊆ Set.Icc a b := by
  set mℓ := BSpline.iteratedNumKnots d m₀ ℓ
  set S := BSpline.numSpans d mℓ
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set h := dyadicCellSize h₀ ℓ
  set K := localHierarchicalNumIntervals d m₀ ℓ j
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hS_eq : S = mℓ - 2 * d - 1 := BSpline.numSpans_def d mℓ
  have hj' : j < mℓ - d - 1 := by rwa [BSpline.numBasis_def] at hj
  have hlow : j - d < S := by omega
  have hK := one_le_localHierarchicalNumIntervals hk₀ ℓ hj
  have h1 : kℓ j = a + ((j - d : ℕ) : ℝ) * h := by
    dsimp only [kℓ, h, S]
    rw [iteratedBisectKnot_uniform_eq hk₀ hunif ℓ j, Nat.min_eq_left hlow.le]
  have h2 : kℓ (j + d + 1) = a + ((min (j + 1) S : ℕ) : ℝ) * h := by
    dsimp only [kℓ, h, S]
    rw [iteratedBisectKnot_uniform_eq hk₀ hunif ℓ (j + d + 1),
      show j + d + 1 - d = j + 1 by omega]
  have hsub : kℓ (j + d + 1) - kℓ j = (K : ℝ) * h := by
    dsimp only [K]
    rw [h1, h2, localHierarchicalNumIntervals_def]
    have hle : j - d ≤ min (j + 1) S := by omega
    dsimp only [S, mℓ] at hle ⊢
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← Nat.cast_sub hle]
  have hh_pos : 0 < h := dyadicCellSize_pos hh₀ ℓ
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK.1
  have hKd : (K : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast hK.2
  have hsub_ge : h ≤ kℓ (j + d + 1) - kℓ j := by rw [hsub]; nlinarith
  have hsub_le : kℓ (j + d + 1) - kℓ j ≤ (d + 1 : ℝ) * h := by rw [hsub]; nlinarith
  have hlt : kℓ j < kℓ (j + d + 1) := hkℓ.knot_lt_add_succ hj'
  have hIcc : Set.Icc (kℓ j) (kℓ (j + d + 1)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hkℓ.mem_Icc j).1 (hkℓ.mem_Icc (j + d + 1)).2
  exact ⟨hsub, hsub_ge, hsub_le, hlt, hIcc⟩

theorem isClampedGrid_localHierarchicalKnotVector {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) {ℓ j : ℕ}
    (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    (localHierarchicalKnotVector k₀ d m₀ ℓ j).IsClampedGrid := by
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  rw [BSpline.numBasis_def] at hj
  exact Quadrature.isClampedGrid_uniformOpenKnotVector (hkℓ.knot_lt_add_succ hj)

theorem firstKnot_localHierarchicalKnotVector (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) :
    (localHierarchicalKnotVector k₀ d m₀ ℓ j).firstKnot =
      BSpline.iteratedBisectKnot k₀ d m₀ ℓ j :=
  Quadrature.firstKnot_uniformOpenKnotVector _ _ _ _

theorem lastKnot_localHierarchicalKnotVector (k₀ : ℕ → ℝ) (d m₀ ℓ j : ℕ) :
    (localHierarchicalKnotVector k₀ d m₀ ℓ j).lastKnot =
      BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1) :=
  Quadrature.lastKnot_uniformOpenKnotVector _ _ _ _

theorem localHierarchicalSpline_mem_splineSpace {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) {ℓ j : ℕ}
    (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    localHierarchicalSpline k₀ d m₀ ℓ j ∈
      BSpline.splineSpace (localHierarchicalKnotVector k₀ d m₀ ℓ j) := by
  have hK := one_le_localHierarchicalNumIntervals hk₀ ℓ hj
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hj' : j < BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ) + d := by
    rw [BSpline.numBasis_def] at hj; rw [BSpline.numSpans_def]; omega
  have hi_lt : min j d < (localHierarchicalKnotVector k₀ d m₀ ℓ j).numBasis := by
    rw [localHierarchicalKnotVector_def, Quadrature.numBasis_uniformOpenKnotVector hK.1,
      localHierarchicalNumIntervals_def]
    omega
  exact BSpline.clampedBasisFun_mem_splineSpace _ ⟨min j d, hi_lt⟩

theorem localHierarchicalSpline_eq_hierarchicalBasis_of_lt {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    {x : ℝ} (hx : x < BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) :
    localHierarchicalSpline k₀ d m₀ ℓ j x = BSpline.hierarchicalBasis k₀ d m₀ ℓ j x := by
  set Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ j
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set S := BSpline.numSpans d (BSpline.iteratedNumKnots d m₀ ℓ)
  set K := localHierarchicalNumIntervals d m₀ ℓ j
  have hK := one_le_localHierarchicalNumIntervals hk₀ ℓ hj
  have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hlast : Ξ_B.lastKnot = kℓ (j + d + 1) := lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
  have hS_pos : 0 < S := BSpline.numSpans_iteratedNumKnots_pos hk₀.two_mul_le ℓ
  have hj' : j < S + d := by
    rw [BSpline.numBasis_def] at hj; dsimp only [S]; rw [BSpline.numSpans_def]; omega
  have hlow : j - d < S := by omega
  have hknots : ∀ q, min j d ≤ q → q ≤ min j d + d + 1 →
      Ξ_B.expandedKnot q = kℓ (j + (q - min j d)) := by
    intro q hq1 hq2
    dsimp only [Ξ_B, localHierarchicalKnotVector, kℓ, K, S]
    dsimp only [K] at hK_ne
    have hsub1 : kℓ (j + d + 1) - kℓ j = (K : ℝ) * dyadicCellSize h₀ ℓ := hsub.1
    dsimp only [kℓ, K] at hsub1
    rw [Quadrature.expandedKnot_uniformOpenKnotVector hK.1 d _ _ q, hsub1, ← mul_assoc,
      div_mul_cancel₀ _ hK_ne,
      iteratedBisectKnot_uniform_eq hk₀ hunif ℓ j,
      iteratedBisectKnot_uniform_eq hk₀ hunif ℓ (j + (q - min j d)),
      Nat.min_eq_left hlow.le, add_assoc, ← add_mul, ← Nat.cast_add]
    have hidx : (j - d) + min (localHierarchicalNumIntervals d m₀ ℓ j) (q - d) =
        min ((j + (q - min j d)) - d) S := by
      dsimp only [S]; rw [localHierarchicalNumIntervals_def]; omega
    rw [hidx]
  have hshift : BSpline.basis Ξ_B.expandedKnot d (min j d) x = BSpline.basis kℓ d j x := by
    rw [← Nat.zero_add (min j d), ← BSpline.basis_shift_knots Ξ_B.expandedKnot d (min j d) 0 x,
      ← Nat.zero_add j, ← BSpline.basis_shift_knots kℓ d j 0 x]
    refine BSpline.basis_congr_knots d 0 x fun r _ hr2 ↦ ?_
    have hq := hknots (r + min j d) (by omega) (by omega)
    simpa [Nat.add_comm r j, Nat.add_sub_cancel] using hq
  have hdeg : Ξ_B.degree = d := Quadrature.uniformOpenKnotVector_degree _ _ _ _
  rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_eq_basis_of_lt hcl (min j d)
      (hlast.symm ▸ hx), hdeg, hshift, BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply]

theorem localHierarchicalSpline_eq_hierarchicalBasis_of_ne {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    {x : ℝ} (hx : x ≠ BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) :
    localHierarchicalSpline k₀ d m₀ ℓ j x = BSpline.hierarchicalBasis k₀ d m₀ ℓ j x := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact localHierarchicalSpline_eq_hierarchicalBasis_of_lt hk₀ hh₀ hunif hj hlt
  · have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
    have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
    have hnot : x ∉ (localHierarchicalKnotVector k₀ d m₀ ℓ j).paramInterval := by
      rw [BSpline.KnotVector.paramInterval_def, lastKnot_localHierarchicalKnotVector]
      rintro ⟨_, hle⟩; linarith
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_eq_zero_of_notMem hcl _ hnot,
      BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply,
      BSpline.basis_eq_zero_of_le hkℓ.monotone hgt.le]

theorem localHierarchicalSpline_eq_hierarchicalBasis {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    (hd : 1 ≤ d) {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ) - 1) :
    localHierarchicalSpline k₀ d m₀ ℓ j = BSpline.hierarchicalBasis k₀ d m₀ ℓ j := by
  ext x
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  by_cases hx : x = kℓ (j + d + 1)
  · subst hx
    have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
    have hj_lt : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ) := by omega
    have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj_lt
    have hK := one_le_localHierarchicalNumIntervals hk₀ ℓ hj_lt
    have hm := BSpline.two_mul_le_iteratedNumKnots hk₀.two_mul_le ℓ
    have hnum : (localHierarchicalKnotVector k₀ d m₀ ℓ j).numBasis =
        localHierarchicalNumIntervals d m₀ ℓ j + d :=
      Quadrature.numBasis_uniformOpenKnotVector hK.1 _ _ _
    have hne_last : min j d ≠ (localHierarchicalKnotVector k₀ d m₀ ℓ j).numBasis - 1 := by
      rw [hnum, localHierarchicalNumIntervals_def]
      rw [BSpline.numBasis_def] at hj
      rw [BSpline.numSpans_def]
      omega
    have hlast : (localHierarchicalKnotVector k₀ d m₀ ℓ j).lastKnot = kℓ (j + d + 1) :=
      lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
    rw [localHierarchicalSpline_def, ← hlast, BSpline.clampedBasisFun_lastKnot hcl,
      ite_eq_right (fun h ↦ absurd h hne_last), BSpline.hierarchicalBasis_apply,
      BSpline.basisAtLevel_apply, hlast, BSpline.basis_eq_zero_of_le hkℓ.monotone le_rfl]
  · exact localHierarchicalSpline_eq_hierarchicalBasis_of_ne hk₀ hh₀ hunif (by omega) hx

private lemma localHierarchicalSpline_ae_eq_hierarchicalBasis {k₀ : ℕ → ℝ} {d m₀ : ℕ}
    {a b h₀ : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    ∀ᵐ t ∂volume, localHierarchicalSpline k₀ d m₀ ℓ j t =
      BSpline.hierarchicalBasis k₀ d m₀ ℓ j t := by
  have hnull : volume ({BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)} : Set ℝ) = 0 :=
    (Set.finite_singleton _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  exact localHierarchicalSpline_eq_hierarchicalBasis_of_ne hk₀ hh₀ hunif hj
    (fun heq ↦ ht (Set.mem_singleton_iff.mpr heq))

theorem regularBsplineIntegral_localHierarchicalSpline {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) (g : ℝ → ℝ) :
    regularBsplineIntegral (localHierarchicalSpline k₀ d m₀ ℓ j) g
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) =
      regularBsplineIntegral (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) g
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) := by
  rw [regularBsplineIntegral_apply, regularBsplineIntegral_apply]
  exact intervalIntegral.integral_congr_ae
    ((localHierarchicalSpline_ae_eq_hierarchicalBasis hk₀ hh₀ hunif hj).mono fun t ht _ ↦ by
      rw [ht])

theorem singularBsplineIntegral_localHierarchicalSpline (isClosed : Bool)
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    (g : ℝ → ℝ) (s : ℝ) :
    singularBsplineIntegral isClosed a b (localHierarchicalSpline k₀ d m₀ ℓ j) g
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) s =
      singularBsplineIntegral isClosed a b (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) g
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)) s := by
  rw [singularBsplineIntegral_apply, singularBsplineIntegral_apply]
  exact intervalIntegral.integral_congr_ae
    ((localHierarchicalSpline_ae_eq_hierarchicalBasis hk₀ hh₀ hunif hj).mono fun t ht _ ↦ by
      rw [ht])

/-- Exact B-spline integral bound $\int_{c_1}^{c_2} B_i^{\mathcal{H}}(t)\,dt \le h_{\ell_i}$
(`Quadrature.tex:307`). -/
theorem integral_localHierarchicalSpline_le {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b h₀ : ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    ∫ t in (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)..
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)),
        localHierarchicalSpline k₀ d m₀ ℓ j t ≤ dyadicCellSize h₀ ℓ := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hae : (∫ t in kℓ j..kℓ (j + d + 1), localHierarchicalSpline k₀ d m₀ ℓ j t) =
      ∫ t in kℓ j..kℓ (j + d + 1), BSpline.basis kℓ d j t :=
    intervalIntegral.integral_congr_ae
      ((localHierarchicalSpline_ae_eq_hierarchicalBasis hk₀ hh₀ hunif hj).mono fun t ht _ ↦ by
        rw [ht, BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply])
  rw [hae, BSpline.integral_basis_eq hkℓ.monotone d j]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hd_pos]
  simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hsub.2.2.1

/-! ### 3. Measurability, Spline Integrability, and Error Representations -/

theorem measurable_bsplineBasis (t : ℕ → ℝ) :
    ∀ q r : ℕ, Measurable (BSpline.basis t q r)
  | 0, r => by
    rw [BSpline.basis_zero_def]
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio)
      measurable_const measurable_const
  | q + 1, r => by
    have h1 := measurable_bsplineBasis t q r
    have h2 := measurable_bsplineBasis t q (r + 1)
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

theorem measurable_clampedBasisFun (Ξ : BSpline.KnotVector) (i : ℕ) :
    Measurable (BSpline.clampedBasisFun Ξ i) := by
  have heq : BSpline.clampedBasisFun Ξ i = fun x ↦
      if x = Ξ.expandedKnot (Ξ.numBasis - 1 + 1) ∧
          Ξ.expandedKnot Ξ.degree < Ξ.expandedKnot (Ξ.numBasis - 1 + 1)
      then (if i = Ξ.numBasis - 1 then 1 else 0)
      else BSpline.basis Ξ.expandedKnot Ξ.degree i x := by
    ext x; rw [BSpline.clampedBasisFun_apply, BSpline.clampedBasis_def]
  rw [heq]
  by_cases hlt : Ξ.expandedKnot Ξ.degree < Ξ.expandedKnot (Ξ.numBasis - 1 + 1)
  · simp_rw [and_iff_left hlt]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_bsplineBasis _ _ _)
  · have heq' : (fun x ↦
        if x = Ξ.expandedKnot (Ξ.numBasis - 1 + 1) ∧
            Ξ.expandedKnot Ξ.degree < Ξ.expandedKnot (Ξ.numBasis - 1 + 1)
        then (if i = Ξ.numBasis - 1 then 1 else 0)
        else BSpline.basis Ξ.expandedKnot Ξ.degree i x) =
        BSpline.basis Ξ.expandedKnot Ξ.degree i :=
      funext fun x ↦ ite_eq_right fun h ↦ absurd h.2 hlt
    rw [heq']
    exact measurable_bsplineBasis _ _ _

theorem measurable_of_mem_splineSpace {Ξ : BSpline.KnotVector} {B : ℝ → ℝ}
    (hB : B ∈ BSpline.splineSpace Ξ) : Measurable B := by
  rw [BSpline.mem_splineSpace_iff] at hB
  obtain ⟨coeff, rfl⟩ := hB
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_clampedBasisFun Ξ i.val)

theorem exists_bound_of_mem_splineSpace {Ξ : BSpline.KnotVector} (hΞ : Ξ.IsClampedGrid)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ) :
    ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ t : ℝ, |B t| ≤ M_B := by
  rw [BSpline.mem_splineSpace_iff] at hB
  obtain ⟨coeff, rfl⟩ := hB
  refine ⟨∑ i : Fin Ξ.numBasis, |coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun t ↦ ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hm := Ξ.expandedKnot_monotone hΞ.isAdmissible
  rw [abs_mul, BSpline.clampedBasisFun_apply,
    abs_of_nonneg (BSpline.clampedBasis_nonneg hm _ _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (BSpline.clampedBasis_le_one hm _ _ _ _)

theorem intervalIntegrable_of_mem_splineSpace {Ξ : BSpline.KnotVector} (hΞ : Ξ.IsClampedGrid)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ) :
    IntervalIntegrable B volume Ξ.firstKnot Ξ.lastKnot := by
  rw [BSpline.mem_splineSpace_iff] at hB
  obtain ⟨coeff, rfl⟩ := hB
  have heq : (fun t ↦ ∑ i : Fin Ξ.numBasis, coeff i * BSpline.clampedBasisFun Ξ i.val t) =
      ∑ i : Fin Ξ.numBasis, fun t ↦ coeff i * BSpline.clampedBasisFun Ξ i.val t := by
    ext t; simp
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    (BSpline.intervalIntegrable_clampedBasisFun hΞ i).const_mul _

theorem measurable_nodalSplineQuasiInterp (n p : ℕ) (c₁ c₂ : ℝ) (g : ℝ → ℝ) :
    Measurable (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g) := by
  have hfn : Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g = fun t ↦ ∑ m : Fin (n + p),
      Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n p c₁ c₂) m.val t := by
    ext t; exact Quadrature.nodalSplineQuasiInterp_apply n p c₁ c₂ g t
  rw [hfn]
  exact Finset.measurable_sum _ fun m _ ↦
    measurable_const.mul (measurable_clampedBasisFun _ _)

theorem exists_bound_nodalSplineQuasiInterp (n p : ℕ) {c₁ c₂ : ℝ} (hc : c₁ < c₂) (g : ℝ → ℝ) :
    ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ t : ℝ, |Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t| ≤ M_q := by
  refine ⟨∑ m : Fin (n + p), |Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g m|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun t ↦ ?_⟩
  rw [Quadrature.nodalSplineQuasiInterp_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hk₁ := (Quadrature.isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hc).isAdmissible
  have hm₁ := (Quadrature.uniformOpenKnotVector n p c₁ c₂).expandedKnot_monotone hk₁
  rw [abs_mul, BSpline.clampedBasisFun_apply,
    abs_of_nonneg (BSpline.clampedBasis_nonneg hm₁ _ _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (BSpline.clampedBasis_le_one hm₁ _ _ _ _)

theorem intervalIntegrable_nodalSplineQuasiInterp {n p : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (g : ℝ → ℝ) :
    IntervalIntegrable (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g) volume c₁ c₂ := by
  have hfn : Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g = ∑ m : Fin (n + p), fun t ↦
      Quadrature.nodalSplineQuasiInterpCoeff n p c₁ c₂ g m *
        BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n p c₁ c₂) m.val t := by
    ext t; simp only [Quadrature.nodalSplineQuasiInterp_apply, Finset.sum_apply]
  rw [hfn]
  refine IntervalIntegrable.sum Finset.univ fun m _ ↦ ?_
  have hΞ := Quadrature.isClampedGrid_uniformOpenKnotVector (n := n) (p := p) hc
  have hnum := Quadrature.numBasis_uniformOpenKnotVector hn p c₁ c₂
  have hf := Quadrature.firstKnot_uniformOpenKnotVector n p c₁ c₂
  have hl := Quadrature.lastKnot_uniformOpenKnotVector n p c₁ c₂
  have hb : IntervalIntegrable
      (BSpline.clampedBasisFun (Quadrature.uniformOpenKnotVector n p c₁ c₂) m.val)
      volume c₁ c₂ := by
    simpa only [hf, hl, Fin.val_cast] using
      BSpline.intervalIntegrable_clampedBasisFun hΞ (m.cast hnum.symm)
  exact hb.const_mul _

theorem intervalIntegrable_mul_of_abs_le {B f : ℝ → ℝ} {c₁ c₂ M : ℝ} (hM : 0 ≤ M)
    (hf : IntervalIntegrable f volume c₁ c₂) (hB_meas : Measurable B)
    (hB_bd : ∀ t : ℝ, |B t| ≤ M) :
    IntervalIntegrable (fun t ↦ B t * f t) volume c₁ c₂ := by
  refine (hf.const_mul M).mono_fun
    (hB_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable_restrict_uIoc) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t _ ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hB_bd t) (abs_nonneg _)

theorem intervalIntegrable_singularSplitKernel_mul_of_bound (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {Ξ_B : BSpline.KnotVector} (hΞ_B : Ξ_B.IsClampedGrid)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B) {c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ι c₁ c₂)))
    {C : ℝ} (hC : 0 ≤ C) (hf_bd : ∀ t ∈ Set.uIcc c₁ c₂, |f t| ≤ C) (s : ℝ) :
    IntervalIntegrable (fun t ↦ singularSplitKernel isClosed a b s t * B t * f t)
      volume c₁ c₂ := by
  have hk_int := intervalIntegrable_singularSplitKernel isClosed hab s c₁ c₂
  have hB_meas := measurable_of_mem_splineSpace hB
  obtain ⟨M_B, hMB_nn, hMB⟩ := exists_bound_of_mem_splineSpace hΞ_B hB
  refine (hk_int.const_mul (M_B * C)).mono_fun
    ((hk_int.aestronglyMeasurable_restrict_uIoc.mul hB_meas.aestronglyMeasurable).mul hf_meas) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ ?_)
  have ht_uicc : t ∈ Set.uIcc c₁ c₂ := Set.uIoc_subset_uIcc ht
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg hMB_nn hC), mul_comm (M_B * C)]
  calc |singularSplitKernel isClosed a b s t| * |B t| * |f t|
      ≤ |singularSplitKernel isClosed a b s t| * M_B * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hMB t) (abs_nonneg _)) (hf_bd t ht_uicc)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMB_nn)
    _ = |singularSplitKernel isClosed a b s t| * (M_B * C) := by ring

theorem regularQuadError_eq_integral_sub_quasiInterp {n p : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {Ξ_B : BSpline.KnotVector}
    (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁) (hl : Ξ_B.lastKnot = c₂)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc c₁ c₂)) :
    regularQuadError n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g =
      ∫ t in c₁..c₂, B t * (g t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t) := by
  have hB_meas := measurable_of_mem_splineSpace hB
  obtain ⟨M_B, hMB_nn, hMB⟩ := exists_bound_of_mem_splineSpace hΞ_B hB
  have h1 : IntervalIntegrable (fun t ↦ B t * g t) volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le hMB_nn (hg.intervalIntegrable_of_Icc hc.le) hB_meas hMB
  have h2 : IntervalIntegrable
      (fun t ↦ B t * Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t) volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le hMB_nn
      (intervalIntegrable_nodalSplineQuasiInterp hn hc g) hB_meas hMB
  rw [regularQuadError_apply,
    regularBsplineQuad_eq_integral_mul_quasiInterp hn hc hΞ_B hf hl hB g,
    regularBsplineIntegral_apply, regularBsplineIntegral_apply,
    ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

theorem singularQuadError_eq_integral_sub_quasiInterp (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {n p : ℕ} (hn : 1 ≤ n) {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {Ξ_B : BSpline.KnotVector} (hΞ_B : Ξ_B.IsClampedGrid) (hf : Ξ_B.firstKnot = c₁)
    (hl : Ξ_B.lastKnot = c₂) {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc c₁ c₂)) (s : ℝ) :
    singularQuadError isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g s =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * B t *
        (g t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι c₁ c₂)) :=
    (hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hc.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  obtain ⟨C_g, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M_g : ℝ := max 0 C_g
  have hMg_nn : 0 ≤ M_g := le_max_left _ _
  have hMg_bd : ∀ t ∈ Set.uIcc c₁ c₂, |g t| ≤ M_g := fun t ht ↦ by
    rw [Set.uIcc_of_le hc.le] at ht
    have hgt := hCg t ht
    rw [Real.norm_eq_abs] at hgt
    exact le_max_of_le_right hgt
  obtain ⟨M_q, hMq_nn, hMq_bd⟩ := exists_bound_nodalSplineQuasiInterp n p hc g
  have hqi_meas : AEStronglyMeasurable (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g)
      (volume.restrict (Ι c₁ c₂)) :=
    (measurable_nodalSplineQuasiInterp n p c₁ c₂ g).aestronglyMeasurable
  have h1 := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB hg_meas
    hMg_nn hMg_bd s
  have h2 := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB hqi_meas
    hMq_nn (fun t _ ↦ hMq_bd t) s
  rw [singularQuadError_apply,
    singularBsplineQuad_eq_integral_mul_quasiInterp isClosed hab hn hc hΞ_B hf hl hB g s,
    singularBsplineIntegral_apply, singularBsplineIntegral_apply,
    ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

theorem regularQuadError_sub_poly {n p : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {Ξ_B : BSpline.KnotVector} (hΞ_B : Ξ_B.IsClampedGrid)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc c₁ c₂)) {T : Polynomial ℝ}
    (hT_exact : regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
        (fun t ↦ T.eval t) =
      regularBsplineIntegral B (fun t ↦ T.eval t) c₁ c₂) :
    regularQuadError n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g =
      regularQuadError n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
        (fun t ↦ g t - T.eval t) := by
  have hB_meas := measurable_of_mem_splineSpace hB
  obtain ⟨M_B, hMB_nn, hMB⟩ := exists_bound_of_mem_splineSpace hΞ_B hB
  have hT_cont : Continuous fun x : ℝ ↦ T.eval x :=
    Polynomial.induction_on' T (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have h1 : IntervalIntegrable (fun t ↦ B t * g t) volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le hMB_nn (hg.intervalIntegrable_of_Icc hc) hB_meas hMB
  have h2 : IntervalIntegrable (fun t ↦ B t * T.eval t) volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le hMB_nn (hT_cont.intervalIntegrable c₁ c₂) hB_meas hMB
  have hquad_sub : regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
      (fun t ↦ g t - T.eval t) =
      regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g -
        regularBsplineQuad n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
          (fun t ↦ T.eval t) := by
    simp only [regularBsplineQuad_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hint_sub : regularBsplineIntegral B (fun t ↦ g t - T.eval t) c₁ c₂ =
      regularBsplineIntegral B g c₁ c₂ - regularBsplineIntegral B (fun t ↦ T.eval t) c₁ c₂ := by
    simp only [regularBsplineIntegral_apply]
    rw [show (fun t ↦ B t * (g t - T.eval t)) = fun t ↦ B t * g t - B t * T.eval t by
      ext t; ring, intervalIntegral.integral_sub h1 h2]
  rw [regularQuadError_apply, regularQuadError_apply, hint_sub, hquad_sub, hT_exact]
  ring

/-- Polynomial subtraction lemma for `singularQuadError`: if `\eqref{Q3}` integrates $K_2(s, \cdot)
B \cdot T$ exactly, then `singularQuadError` on $g$ equals `singularQuadError` on $g - T$. -/
theorem singularQuadError_sub_poly (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {n p : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {Ξ_B : BSpline.KnotVector} (hΞ_B : Ξ_B.IsClampedGrid)
    {B : ℝ → ℝ} (hB : B ∈ BSpline.splineSpace Ξ_B)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc c₁ c₂)) {T : Polynomial ℝ} (s : ℝ)
    (hT_exact : singularBsplineQuad isClosed a b n p c₁ c₂
          (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ T.eval t) s =
        singularBsplineIntegral isClosed a b B (fun t ↦ T.eval t) c₁ c₂ s) :
    singularQuadError isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g s =
      singularQuadError isClosed a b n p c₁ c₂ (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B
        (fun t ↦ g t - T.eval t) s := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι c₁ c₂)) :=
    (hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hc]; exact Set.Ioc_subset_Icc_self) le_rfl)
  obtain ⟨C_g, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M_g : ℝ := max 0 C_g
  have hMg_nn : 0 ≤ M_g := le_max_left _ _
  have hMg_bd : ∀ t ∈ Set.uIcc c₁ c₂, |g t| ≤ M_g := fun t ht ↦ by
    rw [Set.uIcc_of_le hc] at ht
    have hgt := hCg t ht
    rw [Real.norm_eq_abs] at hgt
    exact le_max_of_le_right hgt
  have hT_cont : Continuous fun x : ℝ ↦ T.eval x :=
    Polynomial.induction_on' T (fun p₁ p₂ _ _ ↦ by simp only [eval_add]; fun_prop)
      fun _ _ ↦ by simp only [eval_monomial]; fun_prop
  have hT_meas : AEStronglyMeasurable (fun x : ℝ ↦ T.eval x) (volume.restrict (Ι c₁ c₂)) :=
    (hT_cont.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hc]; exact Set.Ioc_subset_Icc_self) le_rfl)
  obtain ⟨C_T, hCT⟩ := isCompact_Icc.exists_bound_of_continuousOn hT_cont.continuousOn
  let M_T : ℝ := max 0 C_T
  have hMT_nn : 0 ≤ M_T := le_max_left _ _
  have hMT_bd : ∀ t ∈ Set.uIcc c₁ c₂, |T.eval t| ≤ M_T := fun t ht ↦ by
    rw [Set.uIcc_of_le hc] at ht
    have hTt := hCT t ht
    rw [Real.norm_eq_abs] at hTt
    exact le_max_of_le_right hTt
  have h1 := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB hg_meas
    hMg_nn hMg_bd s
  have h2 := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hΞ_B hB hT_meas
    hMT_nn hMT_bd s
  have hquad_sub : singularBsplineQuad isClosed a b n p c₁ c₂
        (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ g t - T.eval t) s =
      singularBsplineQuad isClosed a b n p c₁ c₂
          (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B g s -
        singularBsplineQuad isClosed a b n p c₁ c₂
          (bsplineProductKnotVector n p c₁ c₂ Ξ_B) B (fun t ↦ T.eval t) s := by
    simp only [singularBsplineQuad_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hint_sub : singularBsplineIntegral isClosed a b B (fun t ↦ g t - T.eval t) c₁ c₂ s =
      singularBsplineIntegral isClosed a b B g c₁ c₂ s -
        singularBsplineIntegral isClosed a b B (fun t ↦ T.eval t) c₁ c₂ s := by
    simp only [singularBsplineIntegral_apply]
    rw [show (fun t ↦ singularSplitKernel isClosed a b s t * B t * (g t - T.eval t)) =
        fun t ↦ singularSplitKernel isClosed a b s t * B t * g t -
          singularSplitKernel isClosed a b s t * B t * T.eval t by ext t; ring,
      intervalIntegral.integral_sub h1 h2]
  rw [singularQuadError_apply, singularQuadError_apply, hint_sub, hquad_sub, hT_exact]
  ring

end Papers.arxiv_1807_03563
