module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Pinaki Ranjan Ghosh,
   "Rectifying curves on a smooth surface immersed in the euclidean space", arXiv:1808.03270
   (v1), https://arxiv.org/abs/1808.03270. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1808_03270.SurfacePatch
public import Papers.arxiv_1808_03270.IsometryMatrix

import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Isometry Invariance of Rectifying Curves and Normal Position Components

This module formalizes Section 4 of Absos Ali Shaikh and Pinaki Ranjan Ghosh,
*"Rectifying curves on a smooth surface immersed in the euclidean space"* (`arXiv:1808.03270v1`),
under standard Lean axioms:

1. **Invariance of rectifying curves and rectifying coordinates (Theorem 4.1 and Note)**:
   - `Papers.arxiv_1808_03270.isometry_image_unitSpeed`: unit-speed preservation for coordinate
     curves under surface isometries.
   - `Papers.arxiv_1808_03270.isometry_image_position_eq_tangent_add_cross`: position-vector
     decomposition of $\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ under the differential-frame
     condition of Theorem 4.1.
   - `Papers.arxiv_1808_03270.rectifyingCurve_of_isometry` and
     `Papers.arxiv_1808_03270.rectifyingCurve_of_isometry_matrixField`: sufficient
     differential-frame condition under which an isometry maps a rectifying curve on $S$ to a
     rectifying curve on $\bar{S}$.
   - `Papers.arxiv_1808_03270.rectifyingCoords_of_isometry`: invariance of the tangential
     rectifying coordinate $\lambda(s)$ and the binormal-to-curvature ratio $\mu(s) / k(s)$
     when $\bar{\gamma}$ is a Frenet curve.
2. **Metric-derivative inner-product identities**:
   - `Papers.arxiv_1808_03270.inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq` and its
     six component corollaries: equality of the Christoffel inner products
     $\langle \partial_a \partial_b \bar{\varphi}, \partial_c \bar{\varphi} \rangle =
     \langle \partial_a \partial_b \varphi, \partial_c \varphi \rangle$ under equality of first
     fundamental forms on an open patch domain $U$.
3. **Repaired normal-component invariance (Theorem 4.2) and counterexample witness**:
   - `Papers.arxiv_1808_03270.normal_component_invariant_of_rectifying_ratio_eq` and
     `Papers.arxiv_1808_03270.normal_component_invariant_of_rectifying_isometry`: invariance of
     $\langle \gamma(s), \vec{N} \rangle$ and $\langle \gamma(s), \vec{N}_{\mathrm{unit}} \rangle$
     under surface isometries satisfying $\bar{\mu}(s)/\bar{k}(s) = \mu(s)/k(s)$ (or the
     Theorem 4.1 rectifying-isometry condition with $\bar{\gamma}$ a Frenet curve).
   - `Papers.arxiv_1808_03270.exists_rectifyingIsometry_normal_component_invariant` and
     `Papers.arxiv_1808_03270.exists_counterexample_unrepaired_thm2`: positive non-vacuity
     witness and counterexample showing that the ratio hypothesis is necessary.

## Main declarations

- `Papers.arxiv_1808_03270.isometry_image_unitSpeed`
- `Papers.arxiv_1808_03270.isometry_image_position_eq_tangent_add_cross`
- `Papers.arxiv_1808_03270.rectifyingCurve_of_isometry`
- `Papers.arxiv_1808_03270.rectifyingCoords_of_isometry`
- `Papers.arxiv_1808_03270.rectifyingCurve_of_isometry_matrixField`
- `Papers.arxiv_1808_03270.inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq`
- `Papers.arxiv_1808_03270.normal_component_invariant_of_rectifying_ratio_eq`
- `Papers.arxiv_1808_03270.normal_component_invariant_of_rectifying_isometry`
- `Papers.arxiv_1808_03270.exists_rectifyingIsometry_normal_component_invariant`
- `Papers.arxiv_1808_03270.exists_counterexample_unrepaired_thm2`

## Source correspondence

Corresponds to Section 4 of Absos Ali Shaikh and Pinaki Ranjan Ghosh, *Rectifying curves on a
smooth surface immersed in the euclidean space* (`arXiv:1808.03270v1`):
- Theorem 4.1 (compiled equation `(4)`): `isometry_image_unitSpeed`,
  `isometry_image_position_eq_tangent_add_cross`, `rectifyingCurve_of_isometry`,
  `rectifyingCurve_of_isometry_matrixField`.
- `Note` following Theorem 4.1 (`main.tex`, lines 223–225): `rectifyingCoords_of_isometry`.
- Compiled equations `(12)`, `(13)`, `(15)`, `(16)`, `(19)`, `(21)` (within `(10)`–`(21)`):
  `inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq`,
  `inner_paramSecondDeriv_zero_zero_paramTangent_zero`,
  `inner_paramSecondDeriv_zero_one_paramTangent_zero`,
  `inner_paramSecondDeriv_zero_one_paramTangent_one`,
  `inner_paramSecondDeriv_one_one_paramTangent_one`,
  `inner_paramSecondDeriv_zero_zero_paramTangent_one`,
  `inner_paramSecondDeriv_one_one_paramTangent_zero`.
- Theorem 4.2 (repaired):
  `normal_component_invariant_of_rectifying_ratio_eq`,
  `normal_component_invariant_of_rectifying_isometry`,
  `exists_counterexample_unrepaired_thm2`.

## Formalization notes

- **Section 4, Note following Theorem 4.1 and Theorem 4.2**: Theorem 4.1's differential-frame
  condition (compiled equation `(4)`) does not guarantee $\bar{k}(s) > 0$ (e.g., an isometric cone
  mapped to a shifted plane sends a Frenet rectifying curve satisfying `(4)` to a straight line
  with $\bar{k} \equiv 0$). Consistent with the Section 2 standing assumption $\vec{t}'(s) \neq 0$,
  `rectifyingCoords_of_isometry` and `normal_component_invariant_of_rectifying_isometry` explicitly
  require `hbar_frenet : InnerProductGeometry.IsFrenetCurveOn barGamma I`.
- **Section 4, Theorem 4.2 (`arXiv:1808.03270v1`)**: The literal statement omits the hypothesis
  that the rectifying-isometry condition of Theorem 4.1 (or the ratio equality
  $\bar{\mu}(s)/\bar{k}(s) = \mu(s)/k(s)$ from the preceding `Note`) holds, whereas the abstract
  specifies *"under such an isometry"*. In the proof, compiled equation `(3)` for $\bar{\gamma}(s)$
  carries the prefactor $\bar{\mu}(s)/\bar{k}(s)$, whereas `(3)` for $\gamma(s)$ carries
  $\mu(s)/k(s)$. For an arbitrary surface isometry carrying a rectifying curve $\gamma$ to another
  rectifying curve $\bar{\gamma}$, these ratios need not agree
  (`exists_counterexample_unrepaired_thm2` on circular cylinders of radii $1$ and $2$ gives
  $2 \neq 1$ at $s = 0$). Adding either `hratio`
  (`normal_component_invariant_of_rectifying_ratio_eq`) or Theorem 4.1's condition plus
  `hbar_frenet` (`normal_component_invariant_of_rectifying_isometry`) repairs the theorem.
  See `README.md` (`## Formalization Notes`) for full details.
-/

@[expose] public section

open Function Matrix Set WithLp
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1808_03270

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Invariance of rectifying curves and coordinates under isometry -/

section RectifyingIsometryInvariance

/-- A surface isometry on $U$ preserves unit speed along any differentiable coordinate curve
$s \mapsto (u(s), v(s))$ taking values in $U$. -/
theorem isometry_image_unitSpeed {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ}
    {I : Set ℝ} (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hu : ∀ s ∈ I, DifferentiableAt ℝ u s) (hv : ∀ s ∈ I, DifferentiableAt ℝ v s)
    (hunit : ∀ s ∈ I, ‖deriv (fun t ↦ φ (coordCurve u v t)) s‖ = 1) :
    ∀ s ∈ I, ‖deriv (fun t ↦ barPhi (coordCurve u v t)) s‖ = 1 := by
  intro s hs
  have hc : DifferentiableAt ℝ (coordCurve u v) s :=
    differentiableAt_coordCurve (hu s hs) (hv s hs)
  rw [← hunit s hs]
  exact hiso (coordCurve u v) s (hU s hs) hc

private lemma isometry_image_position_eq_tangent_add_cross_aux
    {φ barPhi : ℝ² → ℝ³} {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²}
    {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ2 : ∀ p ∈ U, ContDiffAt ℝ 2 φ p) (hbar2 : ∀ p ∈ U, ContDiffAt ℝ 2 barPhi p)
    (hM_tan : ∀ p ∈ U, ∀ j : Fin 2,
      toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p j)) =
        ParametricSurface.paramTangent barPhi p j)
    (hM_nc : ∀ p ∈ U,
      toLp 2 (M p *ᵥ ofLp (ParametricSurface.normalCross φ p)) =
        ParametricSurface.normalCross barPhi p)
    (hM_cross : ∀ p ∈ U, ∀ a b c : Fin 2,
      InnerProductGeometry.cross3
          (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p c)))
          (toLp 2 (matrixPartialDeriv M a p *ᵥ
            ofLp (ParametricSurface.paramTangent φ p b))) =
        InnerProductGeometry.cross3
          (ParametricSurface.paramTangent barPhi p c)
          (ParametricSurface.paramSecondDeriv barPhi p a b) -
        toLp 2 (M p *ᵥ ofLp
          (InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ p c)
            (ParametricSurface.paramSecondDeriv φ p a b))))
    (hunit_bar : ∀ s ∈ I, ‖deriv (fun t ↦ barPhi (coordCurve u v t)) s‖ = 1)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barPhi (coordCurve u v s) =
        InnerProductGeometry.rectifyingTangentCoord γ s •
            InnerProductGeometry.curveTangent barGamma s +
          (InnerProductGeometry.rectifyingBinormalCoord γ s /
              InnerProductGeometry.frenetCurvature γ s) •
            InnerProductGeometry.cross3 (deriv barGamma s) (deriv (deriv barGamma) s) := by
  intro s hs
  dsimp only
  set p := coordCurve u v s
  have hp : p ∈ U := hU s hs
  set γ := fun t ↦ φ (coordCurve u v t)
  set barGamma := fun t ↦ barPhi (coordCurve u v t)
  let L : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun x ↦ toLp 2 (M p *ᵥ ofLp x)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hL_tan : ∀ j : Fin 2,
      L (ParametricSurface.paramTangent φ p j) = ParametricSurface.paramTangent barPhi p j :=
    hM_tan p hp
  have hL_nc : L (ParametricSurface.normalCross φ p) = ParametricSurface.normalCross barPhi p :=
    hM_nc p hp
  have hγ_eq := rectifyingCurve_comp_surfacePatch_eq
    (hφ2 p hp) (hu s hs) (hv s hs) hfrenet hrect hs
  have hLγ : L (γ s) =
      InnerProductGeometry.rectifyingTangentCoord γ s •
          (deriv u s • ParametricSurface.paramTangent barPhi p 0 +
            deriv v s • ParametricSurface.paramTangent barPhi p 1) +
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) •
              ParametricSurface.normalCross barPhi p +
            deriv u s ^ 3 •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 0)
                (ParametricSurface.paramSecondDeriv φ p 0 0)) +
            (2 * deriv u s ^ 2 * deriv v s) •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 0)
                (ParametricSurface.paramSecondDeriv φ p 0 1)) +
            (deriv u s * deriv v s ^ 2) •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 0)
                (ParametricSurface.paramSecondDeriv φ p 1 1)) +
            (deriv u s ^ 2 * deriv v s) •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 1)
                (ParametricSurface.paramSecondDeriv φ p 0 0)) +
            (2 * deriv u s * deriv v s ^ 2) •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 1)
                (ParametricSurface.paramSecondDeriv φ p 0 1)) +
            deriv v s ^ 3 •
              L (InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ p 1)
                (ParametricSurface.paramSecondDeriv φ p 1 1))) := by
    conv_lhs => rw [show γ s = φ (coordCurve u v s) from rfl, hγ_eq]
    simp only [map_add, map_smul]
    rw [hL_tan 0, hL_tan 1, hL_nc]
  have hbar_sub := eq_add_of_sub_eq' (hcond s hs)
  change barGamma s = L (γ s) + _ at hbar_sub
  rw [hLγ, hM_cross p hp 0 0 0, hM_cross p hp 0 1 0, hM_cross p hp 1 1 0,
    hM_cross p hp 0 0 1, hM_cross p hp 0 1 1, hM_cross p hp 1 1 1] at hbar_sub
  have ht_bar : InnerProductGeometry.curveTangent barGamma s =
      deriv u s • ParametricSurface.paramTangent barPhi p 0 +
        deriv v s • ParametricSurface.paramTangent barPhi p 1 := by
    rw [InnerProductGeometry.curveTangent_def, hunit_bar s hs, inv_one, one_smul]
    exact deriv_comp_surfacePatch ((hbar2 p hp).of_le one_le_two)
      ((hu s hs).differentiableAt (by norm_num)) ((hv s hs).differentiableAt (by norm_num))
  have hcross_bar := cross3_deriv_secondDeriv_comp_surfacePatch (hbar2 p hp) (hu s hs) (hv s hs)
  change barGamma s = _
  rw [hbar_sub, ht_bar, hcross_bar]
  module

/-- **Position-vector decomposition of the isometric image curve.** Under a surface isometry
between regular surface patches $\varphi, \bar{\varphi} : U \to \mathbb{R}^3$ satisfying the
differential-frame relation with $F_* = \mathrm{isometryFrameMatrix}\,\varphi\,\bar{\varphi}$, the
image curve $\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ decomposes in the tangent and
velocity-acceleration cross-product directions with the rectifying coefficients of $\gamma$. -/
theorem isometry_image_position_eq_tangent_add_cross
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let M := isometryFrameMatrix φ barPhi
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barPhi (coordCurve u v s) =
        InnerProductGeometry.rectifyingTangentCoord γ s •
            InnerProductGeometry.curveTangent barGamma s +
          (InnerProductGeometry.rectifyingBinormalCoord γ s /
              InnerProductGeometry.frenetCurvature γ s) •
            InnerProductGeometry.cross3 (deriv barGamma s) (deriv (deriv barGamma) s) := by
  have hI : ∀ p ∈ U,
      ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p :=
    (isSurfaceIsometryOn_iff_firstFundForm_eq hφ.isOpen
      (hφ.contDiffOn.of_le (by norm_num))
      (hbar.contDiffOn.of_le (by norm_num))).mp hiso
  have hunit_bar : ∀ s ∈ I, ‖deriv (fun t ↦ barPhi (coordCurve u v t)) s‖ = 1 :=
    isometry_image_unitSpeed hiso hU
      (fun s hs ↦ (hu s hs).differentiableAt (by norm_num))
      (fun s hs ↦ (hv s hs).differentiableAt (by norm_num))
      (fun s hs ↦ hfrenet.norm_deriv hs)
  exact isometry_image_position_eq_tangent_add_cross_aux
    (fun p hp ↦ hφ.contDiffAt_of_le (by norm_num) hp)
    (fun p hp ↦ hbar.contDiffAt_of_le (by norm_num) hp)
    (fun p hp j ↦ isometryFrameMatrix_mulVec_paramTangent (hφ.normalCross_ne_zero hp) j)
    (fun p hp ↦ isometryFrameMatrix_mulVec_normalCross (hφ.normalCross_ne_zero hp))
    (fun p hp a b c ↦ isometryFrameMatrix_cross3_mulVec_matrixPartialDeriv_eq hφ.isOpen hp
      (hφ.contDiffAt_of_le (by norm_num) hp) (hbar.contDiffAt_of_le (by norm_num) hp)
      (fun q hq ↦ hφ.normalCross_ne_zero hq) (hI p hp) a b c)
    hunit_bar hu hv hU hfrenet hrect hcond

/-- **Sufficient condition for isometry invariance of rectifying curves.** If
$\varphi, \bar{\varphi} : U \to \mathbb{R}^3$ are regular surface patches isometric on $U$,
$\gamma(s) = \varphi(u(s), v(s))$ is a unit-speed Frenet rectifying curve on $I$, and the
differential-frame condition holds with
$F_* = \mathrm{isometryFrameMatrix}\,\varphi\,\bar{\varphi}$, then
$\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ is a rectifying curve on $I$. -/
theorem rectifyingCurve_of_isometry {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ}
    {I : Set ℝ} (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let M := isometryFrameMatrix φ barPhi
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ barPhi (coordCurve u v t)) I := by
  have hunit_bar := isometry_image_unitSpeed hiso hU
    (fun s hs ↦ (hu s hs).differentiableAt (by norm_num))
    (fun s hs ↦ (hv s hs).differentiableAt (by norm_num))
    (fun s hs ↦ hfrenet.norm_deriv hs)
  have hpos := isometry_image_position_eq_tangent_add_cross
    hφ hbar hiso hu hv hU hfrenet hrect hcond
  intro s hs
  set γ := fun t ↦ φ (coordCurve u v t)
  set barGamma := fun t ↦ barPhi (coordCurve u v t)
  refine ⟨InnerProductGeometry.rectifyingTangentCoord γ s,
    (InnerProductGeometry.rectifyingBinormalCoord γ s /
      InnerProductGeometry.frenetCurvature γ s) *
      InnerProductGeometry.frenetCurvature barGamma s, ?_⟩
  have hs_eq := hpos s hs
  dsimp only at hs_eq
  rw [InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed (hunit_bar s hs), smul_smul] at hs_eq
  exact hs_eq

/-- **Invariance of rectifying coordinates and binormal-to-curvature ratio.** Under the hypotheses
of `rectifyingCurve_of_isometry`, when $\bar{\gamma}$ is also a unit-speed Frenet curve on $I$,
the tangential rectifying coordinate $\lambda(s)$ and the ratio $\mu(s) / \kappa(s)$ coincide for
$\bar{\gamma}$ and $\gamma$ at every $s \in I$. -/
theorem rectifyingCoords_of_isometry {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ}
    {I : Set ℝ} (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hbar_frenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ barPhi (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let M := isometryFrameMatrix φ barPhi
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      InnerProductGeometry.rectifyingTangentCoord barGamma s =
          InnerProductGeometry.rectifyingTangentCoord γ s ∧
        InnerProductGeometry.rectifyingBinormalCoord barGamma s /
            InnerProductGeometry.frenetCurvature barGamma s =
          InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s := by
  intro s hs
  dsimp only
  set γ := fun t ↦ φ (coordCurve u v t)
  set barGamma := fun t ↦ barPhi (coordCurve u v t)
  have hpos := isometry_image_position_eq_tangent_add_cross
    hφ hbar hiso hu hv hU hfrenet hrect hcond s hs
  dsimp only at hpos
  rw [InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed (hbar_frenet.norm_deriv hs),
    smul_smul] at hpos
  obtain ⟨hlam, hmu⟩ :=
    InnerProductGeometry.eq_rectifyingTangentCoord_smul_add_rectifyingBinormalCoord
      (hbar_frenet.deriv_ne_zero hs) (hbar_frenet.curveNormalAccel_ne_zero hs) hpos
  refine ⟨hlam.symm, ?_⟩
  have hκ_ne : InnerProductGeometry.frenetCurvature barGamma s ≠ 0 :=
    (hbar_frenet.frenetCurvature_pos hs).ne'
  exact (eq_div_of_mul_eq hκ_ne hmu).symm

/-- **Matrix-field version of rectifying-curve invariance under isometry.** For any $C^1$
matrix field $M : \mathbb{R}^2 \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$ on $U$ taking values in
$\mathrm{SO}(3)$ and mapping $\partial_j \varphi(p)$ to $\partial_j \bar{\varphi}(p)$ on $U$
(which coincides with `isometryFrameMatrix φ barPhi` on $U$), the differential-frame condition
implies that $\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ is a rectifying curve on $I$. -/
theorem rectifyingCurve_of_isometry_matrixField {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hM : ContDiffOn ℝ 1 M U)
    (hMorth : ∀ p ∈ U, (M p)ᵀ * M p = 1) (hMdet : ∀ p ∈ U, (M p).det = 1)
    (hmap : ∀ p ∈ U, ∀ j : Fin 2,
      toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p j)) =
        ParametricSurface.paramTangent barPhi p j)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ barPhi (coordCurve u v t)) I := by
  have hM_nc : ∀ p ∈ U,
      toLp 2 (M p *ᵥ ofLp (ParametricSurface.normalCross φ p)) =
        ParametricSurface.normalCross barPhi p := by
    intro p hp
    rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
      mulVec_cross3_of_orth_det_one (hMorth p hp) (hMdet p hp),
      hmap p hp 0, hmap p hp 1, InnerProductGeometry.cross3_def,
      ← ParametricSurface.normalCross_def]
  have hI : ∀ p ∈ U,
      ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p := by
    intro p hp
    ext i j
    rw [ParametricSurface.firstFundForm_apply, ParametricSurface.firstFundForm_apply,
      ← hmap p hp i, ← hmap p hp j, inner_mulVec_of_orth (hMorth p hp)]
  have hiso : IsSurfaceIsometryOn φ barPhi U :=
    (isSurfaceIsometryOn_iff_firstFundForm_eq hφ.isOpen
      (hφ.contDiffOn.of_le (by norm_num))
      (hbar.contDiffOn.of_le (by norm_num))).mpr hI
  have hunit_bar := isometry_image_unitSpeed hiso hU
    (fun s hs ↦ (hu s hs).differentiableAt (by norm_num))
    (fun s hs ↦ (hv s hs).differentiableAt (by norm_num))
    (fun s hs ↦ hfrenet.norm_deriv hs)
  have hpos := isometry_image_position_eq_tangent_add_cross_aux
    (fun p hp ↦ hφ.contDiffAt_of_le (by norm_num) hp)
    (fun p hp ↦ hbar.contDiffAt_of_le (by norm_num) hp)
    hmap hM_nc
    (fun p hp a b c ↦ cross3_mulVec_matrixPartialDeriv_eq hφ.isOpen hp hM
      (hMorth p hp) (hMdet p hp) (hφ.contDiffAt_of_le (by norm_num) hp) hmap a b c)
    hunit_bar hu hv hU hfrenet hrect hcond
  intro s hs
  set γ := fun t ↦ φ (coordCurve u v t)
  set barGamma := fun t ↦ barPhi (coordCurve u v t)
  refine ⟨InnerProductGeometry.rectifyingTangentCoord γ s,
    (InnerProductGeometry.rectifyingBinormalCoord γ s /
      InnerProductGeometry.frenetCurvature γ s) *
      InnerProductGeometry.frenetCurvature barGamma s, ?_⟩
  have hs_eq := hpos s hs
  dsimp only at hs_eq
  rw [InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed (hunit_bar s hs), smul_smul] at hs_eq
  exact hs_eq

end RectifyingIsometryInvariance

/-! ### Metric-derivative inner-product identities -/

section MetricDerivativeIdentities

open PaperLib

private lemma christoffelFirst_eq_koszul {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (a b c : Fin 2) :
    ParametricSurface.christoffelFirst σ p a b c =
      (1 / 2 : ℝ) *
        (Curvilinear.partialDeriv a (fun q ↦ ParametricSurface.firstFundForm σ q b c) p +
          Curvilinear.partialDeriv b (fun q ↦ ParametricSurface.firstFundForm σ q a c) p -
          Curvilinear.partialDeriv c (fun q ↦ ParametricSurface.firstFundForm σ q a b) p) := by
  rw [ParametricSurface.partialDeriv_firstFundForm_eq hσ a b c,
    ParametricSurface.partialDeriv_firstFundForm_eq hσ b a c,
    ParametricSurface.partialDeriv_firstFundForm_eq hσ c a b,
    ParametricSurface.christoffelFirst_comm hσ b a c,
    ParametricSurface.christoffelFirst_comm hσ c a b,
    ParametricSurface.christoffelFirst_comm hσ c b a]
  ring

/-- **Intrinsic invariance of Christoffel inner products.** If two $C^2$ surface parametrizations
$\varphi, \bar{\varphi} : \mathbb{R}^2 \to \mathbb{R}^3$ have equal first fundamental forms on an
open set $U \subseteq \mathbb{R}^2$, then for every $p \in U$ and $a, b, c \in \mathrm{Fin}\,2$,
$\langle \partial_a \partial_b \bar{\varphi}(p), \partial_c \bar{\varphi}(p) \rangle =
\langle \partial_a \partial_b \varphi(p), \partial_c \varphi(p) \rangle$. -/
theorem inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) (a b c : Fin 2) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p a b, ParametricSurface.paramTangent barPhi p c⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p a b, ParametricSurface.paramTangent φ p c⟫ := by
  have hpd : ∀ k i j : Fin 2,
      Curvilinear.partialDeriv k (fun q ↦ ParametricSurface.firstFundForm barPhi q i j) p =
        Curvilinear.partialDeriv k (fun q ↦ ParametricSurface.firstFundForm φ q i j) p := by
    intro k i j
    refine Curvilinear.partialDeriv_congr_eventuallyEq ?_ k
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [hI q hq]
  rw [← ParametricSurface.christoffelFirst_def, ← ParametricSurface.christoffelFirst_def,
    christoffelFirst_eq_koszul (hbar.contDiffAt (hU.mem_nhds hp)) a b c,
    christoffelFirst_eq_koszul (hφ.contDiffAt (hU.mem_nhds hp)) a b c,
    hpd a b c, hpd b a c, hpd c a b]

/-- Equality $\langle \bar{\varphi}_{uu}, \bar{\varphi}_u \rangle =
\langle \varphi_{uu}, \varphi_u \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_zero_zero_paramTangent_zero
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 0 0, ParametricSurface.paramTangent barPhi p 0⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 0 0, ParametricSurface.paramTangent φ p 0⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 0 0 0

/-- Equality $\langle \bar{\varphi}_{uv}, \bar{\varphi}_u \rangle =
\langle \varphi_{uv}, \varphi_u \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_zero_one_paramTangent_zero
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 0 1, ParametricSurface.paramTangent barPhi p 0⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 0 1, ParametricSurface.paramTangent φ p 0⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 0 1 0

/-- Equality $\langle \bar{\varphi}_{uv}, \bar{\varphi}_v \rangle =
\langle \varphi_{uv}, \varphi_v \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_zero_one_paramTangent_one
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 0 1, ParametricSurface.paramTangent barPhi p 1⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 0 1, ParametricSurface.paramTangent φ p 1⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 0 1 1

/-- Equality $\langle \bar{\varphi}_{vv}, \bar{\varphi}_v \rangle =
\langle \varphi_{vv}, \varphi_v \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_one_one_paramTangent_one
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 1 1, ParametricSurface.paramTangent barPhi p 1⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 1 1, ParametricSurface.paramTangent φ p 1⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 1 1 1

/-- Equality $\langle \bar{\varphi}_{uu}, \bar{\varphi}_v \rangle =
\langle \varphi_{uu}, \varphi_v \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_zero_zero_paramTangent_one
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 0 0, ParametricSurface.paramTangent barPhi p 1⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 0 0, ParametricSurface.paramTangent φ p 1⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 0 0 1

/-- Equality $\langle \bar{\varphi}_{vv}, \bar{\varphi}_u \rangle =
\langle \varphi_{vv}, \varphi_u \rangle$ under equality of first fundamental forms on $U$. -/
theorem inner_paramSecondDeriv_one_one_paramTangent_zero
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hbar : ContDiffOn ℝ 2 barPhi U)
    (hI : ∀ q ∈ U, ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q)
    {p : ℝ²} (hp : p ∈ U) :
    ⟪ParametricSurface.paramSecondDeriv barPhi p 1 1, ParametricSurface.paramTangent barPhi p 0⟫ =
      ⟪ParametricSurface.paramSecondDeriv φ p 1 1, ParametricSurface.paramTangent φ p 0⟫ :=
  inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hU hφ hbar hI hp 1 1 0

end MetricDerivativeIdentities

/-! ### Repaired normal-component invariance and sharpness witnesses -/

section NormalComponentInvariance

/-- **Repaired normal-component invariance (ratio form).** Let $\varphi, \bar{\varphi} : U \to
\mathbb{R}^3$ be regular surface patches isometric on $U$, and let $\gamma(s) = \varphi(u(s), v(s))$
and $\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ be unit-speed Frenet rectifying curves on $I$
satisfying $\bar{\mu}(s) / \bar{\kappa}(s) = \mu(s) / \kappa(s)$ for all $s \in I$. Then the
components of the position vector along both the unnormalized normal cross product
$\vec{N} = \partial_u \varphi \times \partial_v \varphi$ and the unit normal
$\vec{N}_{\mathrm{unit}}$ are invariant at every $s \in I$. -/
theorem normal_component_invariant_of_rectifying_ratio_eq
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hbar_frenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ barPhi (coordCurve u v t)) I)
    (hbar_rect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ barPhi (coordCurve u v t)) I)
    (hratio : ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      InnerProductGeometry.rectifyingBinormalCoord barGamma s /
          InnerProductGeometry.frenetCurvature barGamma s =
        InnerProductGeometry.rectifyingBinormalCoord γ s /
          InnerProductGeometry.frenetCurvature γ s) :
    ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      ⟪barGamma s, ParametricSurface.normalCross barPhi (coordCurve u v s)⟫ =
          ⟪γ s, ParametricSurface.normalCross φ (coordCurve u v s)⟫ ∧
        ⟪barGamma s, ParametricSurface.unitNormal barPhi (coordCurve u v s)⟫ =
          ⟪γ s, ParametricSurface.unitNormal φ (coordCurve u v s)⟫ := by
  have hI : ∀ q ∈ U,
      ParametricSurface.firstFundForm barPhi q = ParametricSurface.firstFundForm φ q :=
    (isSurfaceIsometryOn_iff_firstFundForm_eq hφ.isOpen
      (hφ.contDiffOn.of_le (by norm_num))
      (hbar.contDiffOn.of_le (by norm_num))).mp hiso
  intro s hs
  dsimp only
  have hp : coordCurve u v s ∈ U := hU s hs
  have hφ2 : ContDiffAt ℝ 2 φ (coordCurve u v s) := hφ.contDiffAt_of_le (by norm_num) hp
  have hbar2 : ContDiffAt ℝ 2 barPhi (coordCurve u v s) := hbar.contDiffAt_of_le (by norm_num) hp
  have hII := inner_paramSecondDeriv_paramTangent_eq_of_firstFundForm_eq hφ.isOpen
    (hφ.contDiffOn.of_le (by norm_num)) (hbar.contDiffOn.of_le (by norm_num)) hI hp
  constructor
  · rw [inner_rectifyingCurve_normalCross hbar2 (hu s hs) (hv s hs) hbar_frenet hbar_rect hs,
      inner_rectifyingCurve_normalCross hφ2 (hu s hs) (hv s hs) hfrenet hrect hs,
      hI _ hp, hII 0 0 1, hII 0 0 0, hII 0 1 1, hII 0 1 0, hII 1 1 1, hII 1 1 0,
      hratio s hs]
  · rw [inner_rectifyingCurve_unitNormal hbar2 (hu s hs) (hv s hs) hbar_frenet hbar_rect hs,
      inner_rectifyingCurve_unitNormal hφ2 (hu s hs) (hv s hs) hfrenet hrect hs,
      hI _ hp, hII 0 0 1, hII 0 0 0, hII 0 1 1, hII 0 1 0, hII 1 1 1, hII 1 1 0,
      div_mul_eq_div_div, div_mul_eq_div_div, hratio s hs]

/-- **Repaired normal-component invariance (rectifying-isometry form).** Under a surface isometry
between regular surface patches $\varphi, \bar{\varphi} : U \to \mathbb{R}^3$ satisfying the
differential-frame condition for a unit-speed Frenet rectifying curve $\gamma(s) =
\varphi(u(s), v(s))$ whose image $\bar{\gamma}(s) = \bar{\varphi}(u(s), v(s))$ is a Frenet curve
on $I$, the surface-normal components of the position vector agree at every $s \in I$. -/
theorem normal_component_invariant_of_rectifying_isometry
    {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ : IsRegularSurfacePatchOn φ U) (hbar : IsRegularSurfacePatchOn barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U)
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hU : ∀ s ∈ I, coordCurve u v s ∈ U)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hbar_frenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ barPhi (coordCurve u v t)) I)
    (hcond : ∀ s ∈ I,
      let p := coordCurve u v s
      let M := isometryFrameMatrix φ barPhi
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent φ p 1))))) :
    ∀ s ∈ I,
      let γ := fun t ↦ φ (coordCurve u v t)
      let barGamma := fun t ↦ barPhi (coordCurve u v t)
      ⟪barGamma s, ParametricSurface.normalCross barPhi (coordCurve u v s)⟫ =
          ⟪γ s, ParametricSurface.normalCross φ (coordCurve u v s)⟫ ∧
        ⟪barGamma s, ParametricSurface.unitNormal barPhi (coordCurve u v s)⟫ =
          ⟪γ s, ParametricSurface.unitNormal φ (coordCurve u v s)⟫ :=
  normal_component_invariant_of_rectifying_ratio_eq hφ hbar hiso hu hv hU hfrenet hrect
    hbar_frenet (rectifyingCurve_of_isometry hφ hbar hiso hu hv hU hfrenet hrect hcond)
    fun s hs ↦ (rectifyingCoords_of_isometry hφ hbar hiso hu hv hU hfrenet hrect
      hbar_frenet hcond s hs).2

end NormalComponentInvariance

/-! ### Positive non-vacuity witness and counterexample to unrepaired normal invariance -/

section Witnesses

private def cylPatchR (R : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![R * Real.cos (p 0 / R), R * Real.sin (p 0 / R), p 1]

private def rotCylPatch (p : ℝ²) : ℝ³ :=
  toLp 2 ![-Real.sin (p 0), Real.cos (p 0), p 1]

private lemma contDiff_cylPatchR (R : ℝ) : ContDiff ℝ 3 (cylPatchR R) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hθ : ContDiff ℝ 3 (fun p : ℝ² ↦ P0 p / R) := P0.contDiff.div_const R
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp hθ)
  · exact contDiff_const.mul (Real.contDiff_sin.comp hθ)
  · exact P1.contDiff

private lemma contDiff_rotCylPatch : ContDiff ℝ 3 rotCylPatch := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact (Real.contDiff_sin.comp P0.contDiff).neg
  · exact Real.contDiff_cos.comp P0.contDiff
  · exact P1.contDiff

private lemma fderiv_cylPatchR {R : ℝ} (hR : R ≠ 0) (p : ℝ²) :
    fderiv ℝ (cylPatchR R) p =
      (-Real.sin (p 0 / R) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (Real.cos (p 0 / R) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : cylPatchR R =
      fun q ↦ (R * Real.cos (P0 q / R)) • e0 + (R * Real.sin (P0 q / R)) • e1 + P1 q • e2 := by
    funext q; ext k; fin_cases k <;> simp [cylPatchR, P0, P1, e0, e1, e2]
  have hθ : HasFDerivAt (fun q : ℝ² ↦ P0 q / R) (R⁻¹ • P0) p := by
    simpa [div_eq_inv_mul] using (P0.hasFDerivAt (x := p)).const_mul R⁻¹
  have hmul : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
  have h0 : HasFDerivAt (fun q : ℝ² ↦ R * Real.cos (P0 q / R))
      (-Real.sin (p 0 / R) • P0) p := by
    refine (((Real.hasDerivAt_cos (p 0 / R)).comp_hasFDerivAt p hθ).const_mul R).congr_fderiv ?_
    ext v
    change R * (-Real.sin (p 0 / R) * (R⁻¹ * P0 v)) = (-Real.sin (p 0 / R)) * P0 v
    linear_combination -Real.sin (p 0 / R) * P0 v * hmul
  have h1 : HasFDerivAt (fun q : ℝ² ↦ R * Real.sin (P0 q / R))
      (Real.cos (p 0 / R) • P0) p := by
    refine (((Real.hasDerivAt_sin (p 0 / R)).comp_hasFDerivAt p hθ).const_mul R).congr_fderiv ?_
    ext v
    change R * (Real.cos (p 0 / R) * (R⁻¹ * P0 v)) = Real.cos (p 0 / R) * P0 v
    linear_combination Real.cos (p 0 / R) * P0 v * hmul
  have h2 := (P1.hasFDerivAt (x := p)).smul_const e2
  rw [hfun]
  exact (((h0.smul_const e0).fun_add (h1.smul_const e1)).fun_add h2).fderiv

private lemma fderiv_rotCylPatch (p : ℝ²) :
    fderiv ℝ rotCylPatch p =
      (-Real.cos (p 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (-Real.sin (p 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : rotCylPatch =
      fun q ↦ (-Real.sin (P0 q)) • e0 + Real.cos (P0 q) • e1 + P1 q • e2 := by
    funext q; ext k; fin_cases k <;> simp [rotCylPatch, P0, P1, e0, e1, e2]
  have h0 : HasFDerivAt (fun q : ℝ² ↦ (-Real.sin (P0 q)) • e0)
      ((-Real.cos (p 0) • P0).smulRight e0) p := by
    refine (((Real.hasDerivAt_sin (P0 p)).comp_hasFDerivAt p
      (P0.hasFDerivAt (x := p))).neg.smul_const e0).congr_fderiv ?_
    ext v k
    simp [P0]
  have h1 : HasFDerivAt (fun q : ℝ² ↦ Real.cos (P0 q) • e1)
      ((-Real.sin (p 0) • P0).smulRight e1) p := by
    refine (((Real.hasDerivAt_cos (P0 p)).comp_hasFDerivAt p
      (P0.hasFDerivAt (x := p))).smul_const e1).congr_fderiv ?_
    ext v k
    simp [P0]
  have h2 := (P1.hasFDerivAt (x := p)).smul_const e2
  rw [hfun]
  exact ((h0.fun_add h1).fun_add h2).fderiv

private lemma firstFundForm_cylPatchR {R : ℝ} (hR : R ≠ 0) (p : ℝ²) :
    ParametricSurface.firstFundForm (cylPatchR R) p = 1 := by
  have hT0 : ParametricSurface.paramTangent (cylPatchR R) p 0 =
      toLp 2 ![-Real.sin (p 0 / R), Real.cos (p 0 / R), 0] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_cylPatchR hR]
    fin_cases k <;> simp
  have hT1 : ParametricSurface.paramTangent (cylPatchR R) p 1 = toLp 2 ![0, 0, 1] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_cylPatchR hR]
    fin_cases k <;> simp
  ext i j
  rw [ParametricSurface.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]
     try rw [hT0]
     try rw [hT1]
     rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
     simp)
  linear_combination Real.sin_sq_add_cos_sq (p 0 / R)

private lemma firstFundForm_rotCylPatch (p : ℝ²) :
    ParametricSurface.firstFundForm rotCylPatch p = 1 := by
  have hT0 : ParametricSurface.paramTangent rotCylPatch p 0 =
      toLp 2 ![-Real.cos (p 0), -Real.sin (p 0), 0] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_rotCylPatch]
    fin_cases k <;> simp
  have hT1 : ParametricSurface.paramTangent rotCylPatch p 1 = toLp 2 ![0, 0, 1] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_rotCylPatch]
    fin_cases k <;> simp
  ext i j
  rw [ParametricSurface.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]
     try rw [hT0]
     try rw [hT1]
     rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
     simp)
  linear_combination Real.cos_sq_add_sin_sq (p 0)

private lemma isRegularSurfacePatchOn_cylPatchR {R : ℝ} (hR : R ≠ 0) :
    IsRegularSurfacePatchOn (cylPatchR R) univ := by
  refine ⟨isOpen_univ, (contDiff_cylPatchR R).contDiffOn, fun p _ ↦ ?_⟩
  rw [← ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero,
    firstFundForm_cylPatchR hR]
  exact Matrix.PosDef.one

private lemma isRegularSurfacePatchOn_rotCylPatch :
    IsRegularSurfacePatchOn rotCylPatch univ := by
  refine ⟨isOpen_univ, contDiff_rotCylPatch.contDiffOn, fun p _ ↦ ?_⟩
  rw [← ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero, firstFundForm_rotCylPatch]
  exact Matrix.PosDef.one

/-- **Positive non-vacuity witness for rectifying-isometry invariance.** Exhibits regular surface
patches $\varphi, \bar{\varphi}$ on $\mathbb{R}^2$ (the unit circular cylinder and its $90^\circ$
rotation around the third axis, so $F_* \neq I$), an isometry between them, and $C^3$ coordinate
functions $(u, v)$ on $\mathbb{R}$ satisfying every hypothesis of `rectifyingCurve_of_isometry`,
`rectifyingCoords_of_isometry`, and `normal_component_invariant_of_rectifying_isometry`. -/
theorem exists_rectifyingIsometry_normal_component_invariant :
    ∃ (φ barPhi : ℝ² → ℝ³) (u v : ℝ → ℝ),
      IsRegularSurfacePatchOn φ univ ∧
        IsRegularSurfacePatchOn barPhi univ ∧
        IsSurfaceIsometryOn φ barPhi univ ∧
        ContDiff ℝ 3 u ∧
        ContDiff ℝ 3 v ∧
        InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsFrenetCurveOn (fun t ↦ barPhi (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ barPhi (coordCurve u v t)) univ ∧
        (∀ p : ℝ², isometryFrameMatrix φ barPhi p ≠ 1) ∧
        (∀ s : ℝ,
          ⟪barPhi (coordCurve u v s), ParametricSurface.normalCross barPhi (coordCurve u v s)⟫ =
              ⟪φ (coordCurve u v s), ParametricSurface.normalCross φ (coordCurve u v s)⟫ ∧
            ⟪barPhi (coordCurve u v s), ParametricSurface.unitNormal barPhi (coordCurve u v s)⟫ =
              ⟪φ (coordCurve u v s), ParametricSurface.unitNormal φ (coordCurve u v s)⟫) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  let u : ℝ → ℝ := fun s ↦ √2 * Real.arsinh (s / √2)
  let v : ℝ → ℝ := fun s ↦ √(s ^ 2 + 2)
  have hRorth : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRdet : R.det = 1 := by simp [R, Matrix.det_fin_three]
  have hrot_eq : ∀ p : ℝ², rotCylPatch p = toLp 2 (R *ᵥ ofLp (cylPatchR 1 p)) := by
    intro p; ext k; fin_cases k <;> simp [rotCylPatch, cylPatchR, R, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hmap : ∀ p : ℝ², ∀ j : Fin 2,
      toLp 2 (R *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p j)) =
        ParametricSurface.paramTangent rotCylPatch p j := by
    intro p j
    ext k
    rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
      fderiv_cylPatchR one_ne_zero, fderiv_rotCylPatch]
    fin_cases j <;> fin_cases k <;>
      simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM_eq : ∀ p : ℝ², isometryFrameMatrix (cylPatchR 1) rotCylPatch p = R := by
    intro p
    refine (eq_isometryFrameMatrix_of_mulVec
      ((isRegularSurfacePatchOn_cylPatchR one_ne_zero).normalCross_ne_zero (mem_univ p))
      (hmap p 0) (hmap p 1) ?_).symm
    rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
      mulVec_cross3_of_orth_det_one hRorth hRdet, hmap p 0, hmap p 1,
      InnerProductGeometry.cross3_def, ← ParametricSurface.normalCross_def]
  have hpd_zero : ∀ i : Fin 2, ∀ p : ℝ²,
      matrixPartialDeriv (isometryFrameMatrix (cylPatchR 1) rotCylPatch) i p = 0 := by
    intro i p
    have hconst : isometryFrameMatrix (cylPatchR 1) rotCylPatch = Function.const ℝ² R :=
      funext hM_eq
    rw [matrixPartialDeriv_def, hconst, fderiv_const]
    simp
  have hiso : IsSurfaceIsometryOn (cylPatchR 1) rotCylPatch univ := by
    rw [isSurfaceIsometryOn_iff_firstFundForm_eq isOpen_univ
      ((contDiff_cylPatchR 1).contDiffOn.of_le (by norm_num))
      (contDiff_rotCylPatch.contDiffOn.of_le (by norm_num))]
    intro p _
    rw [firstFundForm_rotCylPatch, firstFundForm_cylPatchR one_ne_zero]
  have hcomp1 : (fun t ↦ cylPatchR 1 (coordCurve u v t)) =
      InnerProductGeometry.cylindricalRectifyingCurve 1 := by
    ext t i
    rw [InnerProductGeometry.cylindricalRectifyingCurve_def]
    fin_cases i <;> simp [cylPatchR, u, v]
  have hfrenet1 : InnerProductGeometry.IsFrenetCurveOn
      (fun t ↦ cylPatchR 1 (coordCurve u v t)) univ := by
    rw [hcomp1]
    exact InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve one_ne_zero
  have hrect1 : InnerProductGeometry.IsRectifyingCurveOn
      (fun t ↦ cylPatchR 1 (coordCurve u v t)) univ := by
    rw [hcomp1]
    exact InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve one_ne_zero
  have hu3 : ContDiff ℝ 3 u :=
    contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const √2))
  have hv3 : ContDiff ℝ 3 v :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity
  have hcond : ∀ s ∈ (univ : Set ℝ),
      let p := coordCurve u v s
      let M := isometryFrameMatrix (cylPatchR 1) rotCylPatch
      let γ := fun t ↦ cylPatchR 1 (coordCurve u v t)
      let barGamma := fun t ↦ rotCylPatch (coordCurve u v t)
      barGamma s - toLp 2 (M p *ᵥ ofLp (γ s)) =
        (InnerProductGeometry.rectifyingBinormalCoord γ s /
            InnerProductGeometry.frenetCurvature γ s) •
          (deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 0))) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 0)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1))) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 0)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1))) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 0))) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1)))
                (toLp 2 (matrixPartialDeriv M 0 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1))) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1)))
                (toLp 2 (matrixPartialDeriv M 1 p *ᵥ
                  ofLp (ParametricSurface.paramTangent (cylPatchR 1) p 1)))) := by
    intro s _
    dsimp only
    rw [hM_eq, ← hrot_eq, sub_self, hpd_zero 0, hpd_zero 1]
    simp
  have hbar_rect := rectifyingCurve_of_isometry (isRegularSurfacePatchOn_cylPatchR one_ne_zero)
    isRegularSurfacePatchOn_rotCylPatch hiso
    (fun s _ ↦ hu3.contDiffAt.of_le (by norm_num))
    (fun s _ ↦ hv3.contDiffAt.of_le (by norm_num))
    (fun s _ ↦ mem_univ _) hfrenet1 hrect1 hcond
  have hbar_frenet : InnerProductGeometry.IsFrenetCurveOn
      (fun t ↦ rotCylPatch (coordCurve u v t)) univ := by
    have hfun : (fun t ↦ rotCylPatch (coordCurve u v t)) =
        fun t ↦ toLp 2 (R *ᵥ ofLp (cylPatchR 1 (coordCurve u v t))) :=
      funext fun t ↦ hrot_eq (coordCurve u v t)
    let Riso : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      { toFun := fun x ↦ toLp 2 (R *ᵥ ofLp x)
        invFun := fun x ↦ toLp 2 (Rᵀ *ᵥ ofLp x)
        left_inv := fun x ↦ by
          ext i; simp [Matrix.mulVec_mulVec, hRorth]
        right_inv := fun x ↦ by
          ext i; simp [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hRorth]
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
        norm_map' := fun x ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          change inner ℝ (toLp 2 (R *ᵥ ofLp x)) (toLp 2 (R *ᵥ ofLp x)) = inner ℝ x x
          exact inner_mulVec_of_orth hRorth x x }
    have hderiv_eq : ∀ t : ℝ,
        deriv (fun s ↦ Riso (cylPatchR 1 (coordCurve u v s))) t =
          Riso (deriv (fun s ↦ cylPatchR 1 (coordCurve u v s)) t) := by
      intro t
      have hd := (hu3.differentiable (by decide)).differentiableAt (x := t)
      have hd' := (hv3.differentiable (by decide)).differentiableAt (x := t)
      have hdiff : DifferentiableAt ℝ (fun s ↦ cylPatchR 1 (coordCurve u v s)) t :=
        ((contDiff_cylPatchR 1).differentiable (by decide)).differentiableAt.comp t
          (differentiableAt_coordCurve hd hd')
      exact (Riso.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
    have hderiv2_eq : ∀ t : ℝ,
        deriv (deriv (fun s ↦ Riso (cylPatchR 1 (coordCurve u v s)))) t =
          Riso (deriv (deriv (fun s ↦ cylPatchR 1 (coordCurve u v s))) t) := by
      intro t
      rw [funext hderiv_eq]
      have hdiff1 : DifferentiableAt ℝ (deriv (fun s ↦ cylPatchR 1 (coordCurve u v s))) t := by
        have h2 : ContDiffAt ℝ 2 (fun s ↦ cylPatchR 1 (coordCurve u v s)) t :=
          ((contDiff_cylPatchR 1).contDiffAt.of_le (by norm_num)).comp t
            (contDiffAt_coordCurve (hu3.contDiffAt.of_le (by norm_num))
              (hv3.contDiffAt.of_le (by norm_num)))
        exact (h2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (Riso.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff1.hasDerivAt).deriv
    intro s hs
    have hf := hfrenet1 s hs
    rw [hfun]
    change ‖deriv (fun t ↦ Riso (cylPatchR 1 (coordCurve u v t))) s‖ = 1 ∧
      InnerProductGeometry.curveNormalAccel (fun t ↦ Riso (cylPatchR 1 (coordCurve u v t))) s ≠ 0
    rw [hderiv_eq s, Riso.norm_map, hf.1]
    refine ⟨rfl, ?_⟩
    have hacc_eq :
        InnerProductGeometry.curveNormalAccel (fun t ↦ Riso (cylPatchR 1 (coordCurve u v t))) s =
          Riso (InnerProductGeometry.curveNormalAccel
            (fun t ↦ cylPatchR 1 (coordCurve u v t)) s) := by
      rw [InnerProductGeometry.curveNormalAccel_def, InnerProductGeometry.curveNormalAccel_def,
        hderiv_eq s, hderiv2_eq s, Riso.norm_map, Riso.inner_map_map, map_sub, map_smul, map_smul]
    rw [hacc_eq]
    exact fun h ↦ hf.2 (Riso.injective (h.trans (map_zero Riso).symm))
  have hinv := normal_component_invariant_of_rectifying_isometry
    (isRegularSurfacePatchOn_cylPatchR one_ne_zero) isRegularSurfacePatchOn_rotCylPatch hiso
    (fun s _ ↦ hu3.contDiffAt.of_le (by norm_num))
    (fun s _ ↦ hv3.contDiffAt.of_le (by norm_num))
    (fun s _ ↦ mem_univ _) hfrenet1 hrect1 hbar_frenet hcond
  refine ⟨cylPatchR 1, rotCylPatch, u, v, isRegularSurfacePatchOn_cylPatchR one_ne_zero,
    isRegularSurfacePatchOn_rotCylPatch, hiso, hu3, hv3, hfrenet1, hrect1, hbar_frenet,
    hbar_rect, fun p h ↦ ?_, fun s ↦ hinv s (mem_univ s)⟩
  rw [hM_eq p] at h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  simp [R] at h00

/-- **Counterexample to unrepaired normal-component invariance.** Exhibits two regular surface
patches $\varphi$ (the unit circular cylinder) and $\bar{\varphi}$ (the circular cylinder of
radius $2$) that are isometric on $\mathbb{R}^2$, together with $C^3$ coordinate functions $(u, v)$
such that both $\gamma = \varphi \circ (u, v)$ and $\bar{\gamma} = \bar{\varphi} \circ (u, v)$
are unit-speed Frenet rectifying curves on $\mathbb{R}$, yet their surface-normal position
components differ at $s = 0$ ($2 \neq 1$). -/
theorem exists_counterexample_unrepaired_thm2 :
    ∃ (φ barPhi : ℝ² → ℝ³) (u v : ℝ → ℝ),
      IsRegularSurfacePatchOn φ univ ∧
        IsRegularSurfacePatchOn barPhi univ ∧
        IsSurfaceIsometryOn φ barPhi univ ∧
        ContDiff ℝ 3 u ∧
        ContDiff ℝ 3 v ∧
        InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsFrenetCurveOn (fun t ↦ barPhi (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ barPhi (coordCurve u v t)) univ ∧
        ⟪barPhi (coordCurve u v 0), ParametricSurface.normalCross barPhi (coordCurve u v 0)⟫ ≠
          ⟪φ (coordCurve u v 0), ParametricSurface.normalCross φ (coordCurve u v 0)⟫ ∧
        ⟪barPhi (coordCurve u v 0), ParametricSurface.unitNormal barPhi (coordCurve u v 0)⟫ ≠
          ⟪φ (coordCurve u v 0), ParametricSurface.unitNormal φ (coordCurve u v 0)⟫ := by
  let u : ℝ → ℝ := fun s ↦ √2 * Real.arsinh (s / √2)
  let v : ℝ → ℝ := fun s ↦ √(s ^ 2 + 2)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hiso : IsSurfaceIsometryOn (cylPatchR 1) (cylPatchR 2) univ := by
    rw [isSurfaceIsometryOn_iff_firstFundForm_eq isOpen_univ
      ((contDiff_cylPatchR 1).contDiffOn.of_le (by norm_num))
      ((contDiff_cylPatchR 2).contDiffOn.of_le (by norm_num))]
    intro p _
    rw [firstFundForm_cylPatchR h2, firstFundForm_cylPatchR one_ne_zero]
  have hcomp : ∀ R : ℝ, (fun t ↦ cylPatchR R (coordCurve u v t)) =
      InnerProductGeometry.cylindricalRectifyingCurve R := by
    intro R
    ext t i
    rw [InnerProductGeometry.cylindricalRectifyingCurve_def]
    fin_cases i <;> simp [cylPatchR, u, v]
  have hnc_val : ∀ {R : ℝ}, R ≠ 0 →
      ParametricSurface.normalCross (cylPatchR R) (coordCurve u v 0) = toLp 2 ![1, 0, 0] := by
    intro R hR
    have h0 : ParametricSurface.paramTangent (cylPatchR R) (coordCurve u v 0) 0 =
        toLp 2 ![0, 1, 0] := by
      ext k
      rw [ParametricSurface.paramTangent_def, fderiv_cylPatchR hR]
      fin_cases k <;> simp [u]
    have h1 : ParametricSurface.paramTangent (cylPatchR R) (coordCurve u v 0) 1 =
        toLp 2 ![0, 0, 1] := by
      ext k
      rw [ParametricSurface.paramTangent_def, fderiv_cylPatchR hR]
      fin_cases k <;> simp [u]
    rw [ParametricSurface.normalCross_def, h0, h1]
    ext k
    fin_cases k <;> simp [cross_apply]
  have hunit_val : ∀ {R : ℝ}, R ≠ 0 →
      ParametricSurface.unitNormal (cylPatchR R) (coordCurve u v 0) = toLp 2 ![1, 0, 0] := by
    intro R hR
    rw [ParametricSurface.unitNormal_def, hnc_val hR]
    have hnorm : ‖(toLp 2 ![1, 0, 0] : ℝ³)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    rw [hnorm, inv_one, one_smul]
  have hinner_nc : ∀ {R : ℝ}, R ≠ 0 →
      ⟪cylPatchR R (coordCurve u v 0),
        ParametricSurface.normalCross (cylPatchR R) (coordCurve u v 0)⟫ = R := by
    intro R hR
    rw [hnc_val hR, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ofLp_toLp, Matrix.vec3_dotProduct]
    simp [cylPatchR, u]
  have hinner_unit : ∀ {R : ℝ}, R ≠ 0 →
      ⟪cylPatchR R (coordCurve u v 0),
        ParametricSurface.unitNormal (cylPatchR R) (coordCurve u v 0)⟫ = R := by
    intro R hR
    rw [hunit_val hR, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ofLp_toLp, Matrix.vec3_dotProduct]
    simp [cylPatchR, u]
  refine ⟨cylPatchR 1, cylPatchR 2, u, v, isRegularSurfacePatchOn_cylPatchR one_ne_zero,
    isRegularSurfacePatchOn_cylPatchR h2, hiso,
    contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const √2)),
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp 1]
    exact InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve one_ne_zero
  · rw [hcomp 1]
    exact InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve one_ne_zero
  · rw [hcomp 2]
    exact InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve h2
  · rw [hcomp 2]
    exact InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve h2
  · rw [hinner_nc h2, hinner_nc one_ne_zero]
    norm_num
  · rw [hinner_unit h2, hinner_unit one_ne_zero]
    norm_num

end Witnesses

end Papers.arxiv_1808_03270

end
