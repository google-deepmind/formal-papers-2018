module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debabrata Chakraborty, Yadab Chandra
   Mandal, Shyamal Kumar Hui, "Some remarks on Yamabe solitons", arXiv:1803.05204v1,
   https://arxiv.org/abs/1803.05204. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_05204.Evolution
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Counterexamples to Section 2 Scalar Curvature Evolution in `arXiv:1803.05204v1`

This module constructs a concrete, non-degenerate Riemannian counterexample refuting the literal
statements of Lemma 2.1(iv) (Eq. `(2.4)`, line 68) and Eq. `(2.5)` (line 110) in
`main.tex` (`arXiv:1803.05204v1`):

On `ℝ³` with the conformally rescaled metric `g = (1 + ‖x‖²)⁻¹ g_Eucl` (`TauCeti.WithMetric`),
the scalar curvature is `R(x) = 2 + 10 / (1 + ‖x‖²)` and `V(x) = 10 x` is a Yamabe soliton with
constant `c = 2`. At `x = 0`, `V(0) = 0` gives `V(R)(0) = ⟪grad R(0), V(0)⟫ = 0`, whereas
`2(1 - n) ΔR(0) = 240 ≠ 0` and `(1 - n) ΔR(0) = 120 ≠ 0`.

## Main declarations

- `Papers.arxiv_1803_05204.solMetricFactor`
- `Papers.arxiv_1803_05204.solMetric`
- `Papers.arxiv_1803_05204.solRadialField`
- `Papers.arxiv_1803_05204.isYamabeSoliton_solRadialField`
- `Papers.arxiv_1803_05204.not_lemma_2_1_iv_eq_scalarCurvature_evolution`
- `Papers.arxiv_1803_05204.not_eq_2_5_inner_mgradient_eq`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, lines 68, 99–101, 110).

## Formalization notes

Disproves Lemma 2.1(iv), Eq. `(2.4)`, and Eq. `(2.5)`; see `Papers/arxiv_1803_05204/README.md`
and `Papers/arxiv_1803_05204/Evolution.lean` for the repaired identities.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Laplacian Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_1803_05204

section Lemma21AndEq25Counterexample

/-- Smooth positive conformal factor `f(x) = (1 + ‖x‖²)⁻¹` on `ℝ³`. -/
def solMetricFactor (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

/-- Definitional unfolding of `solMetricFactor`. -/
theorem solMetricFactor_def (x : EuclideanSpace ℝ (Fin 3)) :
    solMetricFactor x = (1 + ‖x‖ ^ 2)⁻¹ := rfl

/-- Positivity of `solMetricFactor`. -/
theorem solMetricFactor_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < solMetricFactor x := by
  unfold solMetricFactor
  positivity

/-- Smoothness of `solMetricFactor` on `ℝ³`. -/
theorem contMDiff_solMetricFactor :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ solMetricFactor := by
  have hden : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖x‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (hden.inv fun x ↦ by positivity).contMDiff

/-- Conformally rescaled smooth metric `g = (1 + ‖x‖²)⁻¹ g_Eucl` on `ℝ³`. -/
def solMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
    solMetricFactor contMDiff_solMetricFactor solMetricFactor_pos

/-- Definitional unfolding of `solMetric`. -/
theorem solMetric_def :
    solMetric =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top).rescale
        solMetricFactor contMDiff_solMetricFactor solMetricFactor_pos := rfl

/-- Hausdorff instance for `WithMetric solMetric`. -/
instance instT2SpaceWithMetricSolMetric : T2Space (WithMetric solMetric) :=
  (WithMetric.homeomorph solMetric).symm.t2Space

/-- Exact scalar curvature `R^{solMetric}(x) = 2 + 10 / (1 + ‖x‖²)` on `ℝ³`. -/
theorem solMetric_scalarCurvature (x : EuclideanSpace ℝ (Fin 3)) :
    solMetric.scalarCurvature x = 2 + 10 / (1 + ‖x‖ ^ 2) := by
  let g0 := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE
    (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ -(1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)
  have hfφ : ∀ y : EuclideanSpace ℝ (Fin 3), solMetricFactor y = Real.exp (2 * φ y) := by
    intro y
    have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [solMetricFactor, show 2 * φ y = -Real.log (1 + ‖y‖ ^ 2) by simp only [φ]; ring,
      Real.exp_neg, Real.exp_log hy]
  have hlog : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.log (1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun y ↦ by positivity
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul hlog
  have hgrad_at : DifferentiableAt ℝ (∇ φ) x :=
    ((hφ.gradient_right (m := 1) (by simp)).differentiable (by simp)) x
  have hm := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))) (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  have hscal0 : g0.scalarCurvature x = 0 := by
    rw [ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
        (by rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
      scalarCurvature_leviCivitaConnection_model_space]
  have hΔ : (by
      let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
        ⟨g0.toRiemannianMetric⟩
      exact laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x) = Δ φ x :=
    laplaceBeltrami_eq_laplacian_of_eq (inst := ⟨g0.toRiemannianMetric⟩) hm hgrad_at
  have hG : (by
      let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z) :=
        ⟨g0.toRiemannianMetric⟩
      exact ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x‖) = ‖∇ φ x‖ :=
    norm_mgradient_eq_norm_gradient_of_eq (inst := ⟨g0.toRiemannianMetric⟩) hm φ x
  have hρ_at : ContDiffAt ℝ 2 (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s)) (‖x‖ ^ 2) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by
      have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      dsimp only [id_eq]
      linarith))
  have hq_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlap_q : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = 6 := by
    rw [laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hgrad_q : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
      ext v
      simp
    exact hg.gradient
  have hderiv1 : deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s)) (‖x‖ ^ 2) =
      -(1 / 2 : ℝ) * (1 + ‖x‖ ^ 2)⁻¹ := by
    have hx1 : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s))
        (-(1 / 2 : ℝ) * (1 + ‖x‖ ^ 2)⁻¹) (‖x‖ ^ 2) := by
      simpa using ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1 |>.log hx1).const_mul (-(1 / 2 : ℝ))
    exact hd.deriv
  have hderiv2 : deriv (deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s))) (‖x‖ ^ 2) =
      (1 / 2 : ℝ) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    have hev : deriv (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s)) =ᶠ[𝓝 (‖x‖ ^ 2)]
        fun s : ℝ ↦ -(1 / 2 : ℝ) * (1 + s)⁻¹ := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < ‖x‖ ^ 2 by
        have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
        linarith)] with s hs
      have hs1 : 1 + s ≠ 0 := by linarith
      have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + t))
          (-(1 / 2 : ℝ) * (1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add 1 |>.log hs1).const_mul (-(1 / 2 : ℝ))
      exact hd.deriv
    rw [hev.deriv_eq]
    have hx1 : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hd2 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (1 + s)⁻¹)
        ((1 / 2 : ℝ) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) (‖x‖ ^ 2) := by
      have hinv := ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1).inv hx1
      refine (hinv.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      simp only [id_eq]
      ring
    exact hd2.deriv
  have hΔ_val : Δ φ x = 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 - 3 / (1 + ‖x‖ ^ 2) := by
    have hcomp := ContDiffAt.laplacian_comp (E := EuclideanSpace ℝ (Fin 3)) hρ_at hq_at
    change Δ φ x = _ at hcomp
    rw [hcomp, hderiv1, hderiv2, hlap_q, hgrad_q, norm_smul, Real.norm_two]
    ring
  have hG_val : ‖∇ φ x‖ ^ 2 = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by
    have hg : HasGradientAt φ (-(1 + ‖x‖ ^ 2)⁻¹ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2)
          (2 • innerSL ℝ x) x := by
        simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
      have hx1 : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
      have h2 := (h1.log hx1).const_mul (-(1 / 2 : ℝ))
      refine h2.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, innerSL_apply_apply]
      ring
    rw [hg.gradient, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity)]
    have hne : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp
  rw [solMetric, g0.scalarCurvature_rescale contMDiff_solMetricFactor solMetricFactor_pos hfφ x,
    hscal0, hΔ, hG, hΔ_val, hG_val, finrank_euclideanSpace_fin, solMetricFactor]
  have hne : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Scalar curvature of `WithMetric solMetric` equals `2 + 10 / (1 + ‖x.ofWithMetric‖²)`. -/
theorem scalarCurvature_withMetric_solMetric (x : WithMetric solMetric) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (WithMetric solMetric)).scalarCurvature
        x =
      2 + 10 / (1 + ‖x.ofWithMetric‖ ^ 2) := by
  let _ : RiemannianBundle
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    ⟨solMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    Bundle.instIsContMDiffRiemannianBundle solMetric
  have hiso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric.ofWithMetric : WithMetric solMetric → EuclideanSpace ℝ (Fin 3)) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun y v w ↦ by
        rw [WithMetric.inner_def]
        rfl }
  have hmap := (hiso.scalarCurvature_map x).symm
  rw [← solMetric.scalarCurvature_def x.ofWithMetric, solMetric_scalarCurvature] at hmap
  exact hmap

/-- The radial vector field `V(x) = 10 x` on `(ℝ³, solMetric)`. -/
def solRadialField (x : WithMetric solMetric) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm ((10 : ℝ) • x.ofWithMetric)

/-- Definitional unfolding of `solRadialField`. -/
theorem solRadialField_def (x : WithMetric solMetric) :
    solRadialField x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm ((10 : ℝ) • x.ofWithMetric) :=
  rfl

/-- Smoothness of `solRadialField` on `WithMetric solMetric`. -/
theorem contMDiff_solRadialField :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞
      (T% (solRadialField : ∀ x : WithMetric solMetric,
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)) := by
  let V0 : ∀ y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (10 : ℝ) • y
  have hV0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% V0) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact (contDiff_const (c := (10 : ℝ))).smul contDiff_id
  have hmp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞
      (T% (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (WithMetric.ofWithMetric : WithMetric solMetric → EuclideanSpace ℝ (Fin 3)) V0)) :=
    hV0.mpullback_vectorField
      (WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (g := solMetric) (k := ∞))
      (fun x ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
      (by simp)
  have heq : mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      WithMetric.ofWithMetric V0 = solRadialField := by
    funext x
    rw [mpullback_apply, WithMetric.mfderiv_ofWithMetric]
    change (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).inverse (V0 x.ofWithMetric) = _
    rw [ContinuousLinearMap.inverse_id]
    rfl
  rwa [heq] at hmp

private lemma solRadialField_lie_identity (f r iaw ibu iuw : ℝ) (hf : f = (1 + r ^ 2)⁻¹) :
    f * (iaw + ibu) + iuw * (-20 * r ^ 2 * f ^ 2) =
      f * (iaw - 10 * iuw) + f * (ibu - 10 * iuw) +
        2 * (2 + 10 / (1 + r ^ 2) - 2) * (f * iuw) := by
  have hne : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  rw [hf]
  field_simp
  ring

private lemma solMetric_inner_eq (W₁ W₂ : Π y : WithMetric solMetric,
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) (y : WithMetric solMetric) :
    inner ℝ (W₁ y) (W₂ y) =
      solMetricFactor y.ofWithMetric *
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W₁ y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W₂ y)) := by
  rw [WithMetric.inner_def, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  dsimp only [solMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma solMetric_push_mdiffAt
    (W : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% W))
    (x : WithMetric solMetric) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y : WithMetric solMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W y)) x := by
  have hcomp := (WithMetric.contMDiff_ofWithMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (g := solMetric) (k := ∞) x)
  exact TauCeti.mdifferentiableAt_mvfderiv_apply
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞) hcomp (by simp)
    (hW.mdifferentiableAt (by simp))

private lemma solRadialField_push_deriv
    (W : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (x : WithMetric solMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : WithMetric solMetric ↦
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (solRadialField y))
        x (W x) =
      (10 : ℝ) • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (W x) := by
  have hV_eq : (fun y : WithMetric solMetric ↦
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (solRadialField y)) =
      ((10 : ℝ) • (WithMetric.ofWithMetric : WithMetric solMetric →
        EuclideanSpace ℝ (Fin 3))) := by
    funext y
    rw [mvfderiv_apply_eq_mfderiv_apply, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [hV_eq, TauCeti.mvfderiv_const_smul_field (WithMetric.ofWithMetric : WithMetric solMetric →
    EuclideanSpace ℝ (Fin 3)) x (10 : ℝ), smul_apply]

private lemma solMetricFactor_deriv_solRadialField (x : WithMetric solMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : WithMetric solMetric ↦ solMetricFactor y.ofWithMetric) x (solRadialField x) =
      -20 * ‖x.ofWithMetric‖ ^ 2 * solMetricFactor x.ofWithMetric ^ 2 := by
  have hcomp : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (solMetricFactor ∘ WithMetric.ofWithMetric) x (solRadialField x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solMetricFactor x.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          WithMetric.ofWithMetric x (solRadialField x)) :=
    WithMetric.mvfderiv_comp_ofWithMetric_apply solMetricFactor x (solRadialField x)
  have hx1 : (1 : ℝ) + ‖x.ofWithMetric‖ ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((1 + ‖x.ofWithMetric‖ ^ 2) ^ 2)⁻¹)
      (1 + ‖x.ofWithMetric‖ ^ 2) :=
    hasDerivAt_inv hx1
  have hden2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ x.ofWithMetric) x.ofWithMetric := by
    simpa using (hasStrictFDerivAt_norm_sq x.ofWithMetric).hasFDerivAt.const_add 1
  have hfd : HasFDerivAt solMetricFactor
      ((-((1 + ‖x.ofWithMetric‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x.ofWithMetric))
      x.ofWithMetric :=
    hden.comp_hasFDerivAt x.ofWithMetric hden2
  have hmfv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        WithMetric.ofWithMetric x (solRadialField x) =
      ((10 : ℝ) • x.ofWithMetric :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x.ofWithMetric) := by
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hfd_apply :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solMetricFactor x.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          WithMetric.ofWithMetric x (solRadialField x)) =
        fderiv ℝ solMetricFactor x.ofWithMetric ((10 : ℝ) • x.ofWithMetric) := by
    rw [hmfv]
    exact TauCeti.mvfderiv_eq_fderiv_apply solMetricFactor x.ofWithMetric
      ((10 : ℝ) • x.ofWithMetric)
  rw [show (fun y : WithMetric solMetric ↦ solMetricFactor y.ofWithMetric) =
      solMetricFactor ∘ WithMetric.ofWithMetric from rfl, hcomp, hfd_apply, hfd.fderiv,
    smul_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, solMetricFactor]
  field_simp
  ring

private lemma solMetric_inner_mdiffAt
    (W₁ W₂ : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (hW₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% W₁))
    (hW₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% W₂))
    (x : WithMetric solMetric) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
      (fun y : WithMetric solMetric ↦
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W₁ y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W₂ y))) x := by
  let F := EuclideanSpace ℝ (Fin 3)
  have hW₁' := solMetric_push_mdiffAt W₁ hW₁ x
  have hW₂' := solMetric_push_mdiffAt W₂ hW₂ x
  have hinnerF : DifferentiableAt ℝ (fun p : F × F ↦ inner ℝ p.1 p.2)
      (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₁ x),
        mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₂ x)) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := F).hasFDerivAt _).differentiableAt
  have hcompF : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ)
      ((fun p : F × F ↦ inner ℝ p.1 p.2) ∘ fun y : WithMetric solMetric ↦
        (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₁ y),
          mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₂ y))) x
      ((fderiv ℝ (fun p : F × F ↦ inner ℝ p.1 p.2)
          (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₁ x),
            mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₂ x))).comp
        ((mvfderiv 𝓘(ℝ, F) (fun y ↦ mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₁ y)) x).prod
          (mvfderiv 𝓘(ℝ, F) (fun y ↦ mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₂ y)) x))) :=
    hinnerF.hasFDerivAt.hasMFDerivAt.comp x (hW₁'.hasMFDerivAt.prodMk hW₂'.hasMFDerivAt)
  exact hcompF.mdifferentiableAt

private lemma solMetric_mvfderiv_inner_solRadialField
    (Y Z : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (hY : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% Z))
    (x : WithMetric solMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : WithMetric solMetric ↦ inner ℝ (Y y) (Z y)) x (solRadialField x) =
      solMetricFactor x.ofWithMetric *
          (inner ℝ
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun y : WithMetric solMetric ↦
                mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Y y))
              x (solRadialField x))
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Z x)) +
          inner ℝ
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Y x))
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
              (fun y : WithMetric solMetric ↦
                mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Z y))
              x (solRadialField x))) +
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Y x))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Z x)) *
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun y : WithMetric solMetric ↦ solMetricFactor y.ofWithMetric) x
          (solRadialField x) := by
  have hY' := solMetric_push_mdiffAt Y hY x
  have hZ' := solMetric_push_mdiffAt Z hZ x
  have hf_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ)
      (fun y : WithMetric solMetric ↦ solMetricFactor y.ofWithMetric) x :=
    (contMDiff_solMetricFactor.comp
      (WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (g := solMetric) (k := ∞))).mdifferentiableAt (by simp)
  have hin_md := solMetric_inner_mdiffAt Y Z hY hZ x
  have hfun_eq : (fun y : WithMetric solMetric ↦ inner ℝ (Y y) (Z y)) =
      fun y ↦ solMetricFactor y.ofWithMetric *
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Y y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Z y)) :=
    funext fun y ↦ solMetric_inner_eq Y Z y
  rw [hfun_eq, mvfderiv_fun_mul hf_md hin_md, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, mvfderiv_inner_apply hY' hZ']

private lemma solMetric_push_mlieBracket_solRadialField
    (W : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% W))
    (x : WithMetric solMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField W x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun y : WithMetric solMetric ↦
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (W y))
          x (solRadialField x) -
        (10 : ℝ) • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (W x) := by
  rw [mvfderiv_mlieBracket
      ((WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (g := solMetric) (k := ∞)).contMDiffAt (x := x))
      (by simp) (contMDiff_solRadialField.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)),
    solRadialField_push_deriv W x]

private lemma solRadialField_conformal_pointwise
    (Y Z : Π y : WithMetric solMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
    (hY : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% Z))
    (x : WithMetric solMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : WithMetric solMetric ↦ inner ℝ (Y y) (Z y)) x (solRadialField x) =
      inner ℝ (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField Y x) (Z x) +
        inner ℝ (Y x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField Z x) +
        2 * ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (WithMetric solMetric)).scalarCurvature x - 2) * inner ℝ (Y x) (Z x) := by
  set f := solMetricFactor x.ofWithMetric
  set r := ‖x.ofWithMetric‖
  set A := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y : WithMetric solMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Y y))
      x (solRadialField x)
  set B := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y : WithMetric solMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric y (Z y))
      x (solRadialField x)
  set U := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Y x)
  set W := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) WithMetric.ofWithMetric x (Z x)
  have hlhs : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun y : WithMetric solMetric ↦ inner ℝ (Y y) (Z y)) x (solRadialField x) =
      f * (inner ℝ A W + inner ℝ B U) +
        inner ℝ U W * (-20 * r ^ 2 * f ^ 2) := by
    have h1 := solMetric_mvfderiv_inner_solRadialField Y Z hY hZ x
    have h2 := solMetricFactor_deriv_solRadialField x
    rw [h1, h2]
    change f * (inner ℝ A W + inner ℝ U B) + inner ℝ U W * (-20 * r ^ 2 * f ^ 2) = _
    rw [real_inner_comm U B]
  have hb1 : inner ℝ (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField Y x) (Z x) =
      f * (inner ℝ A W - 10 * inner ℝ U W) := by
    rw [solMetric_inner_eq, solMetric_push_mlieBracket_solRadialField Y hY x,
      inner_sub_left, real_inner_smul_left]
  have hb2 : inner ℝ (Y x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField Z x) =
      f * (inner ℝ B U - 10 * inner ℝ U W) := by
    rw [solMetric_inner_eq, solMetric_push_mlieBracket_solRadialField Z hZ x,
      inner_sub_right, real_inner_smul_right, real_inner_comm U B]
  have hterm3 :
      2 * ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (WithMetric solMetric)).scalarCurvature x - 2) * inner ℝ (Y x) (Z x) =
        2 * (2 + 10 / (1 + r ^ 2) - 2) * (f * inner ℝ U W) := by
    rw [scalarCurvature_withMetric_solMetric x, solMetric_inner_eq Y Z x]
  rw [hlhs, hb1, hb2, hterm3]
  exact solRadialField_lie_identity f r (inner ℝ A W) (inner ℝ B U) (inner ℝ U W) rfl

/-- `solRadialField` is a Yamabe soliton with soliton constant `c = 2` on
`(ℝ³, solMetric)`. -/
theorem isYamabeSoliton_solRadialField :
    IsYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 solRadialField := by
  rw [isYamabeSoliton_iff, isConformalKillingFieldWith_iff]
  exact ⟨contMDiff_solRadialField, fun Y Z hY hZ x ↦
    solRadialField_conformal_pointwise Y Z hY hZ x⟩

/-- **Counterexample to the unperturbed scalar-curvature evolution formula**: it is false in
general that `V(R)(x) = 2 (1 - n) ΔR(x)` for a Yamabe soliton. On `(ℝ³, solMetric)` with
`V(x) = 10 x` and `c = 2`, at `x = 0` we have `V(R)(0) = 0` whereas `2 (1 - 3) ΔR(0) = 240 ≠ 0`.
-/
theorem not_lemma_2_1_iv_eq_scalarCurvature_evolution :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        (M : Type) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        (c : ℝ) (V : Π x : M, TangentSpace I x),
        IsYamabeSoliton I c V →
          ∀ x : M, mvfderiv I (leviCivitaConnection I M).scalarCurvature x (V x) =
            2 * (1 - (Module.finrank ℝ E : ℝ)) *
              laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  intro h
  let x₀ : WithMetric solMetric := WithMetric.toWithMetric solMetric 0
  have h0 := h (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (WithMetric solMetric) 2 solRadialField
    isYamabeSoliton_solRadialField x₀
  have htrue := isYamabeSoliton_solRadialField.mvfderiv_scalarCurvature_eq x₀
  have hV0 : solRadialField x₀ = 0 := by
    simp [solRadialField, x₀]
  have hR0 : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric solMetric)).scalarCurvature x₀ = 12 := by
    rw [scalarCurvature_withMetric_solMetric]
    have hx0 : x₀.ofWithMetric = 0 := rfl
    rw [hx0]
    norm_num
  set hlap := laplaceBeltrami (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric solMetric)).scalarCurvature x₀
  rw [hV0, map_zero] at h0 htrue
  rw [hR0, finrank_euclideanSpace_fin] at htrue
  rw [finrank_euclideanSpace_fin] at h0
  push_cast at h0 htrue
  linarith

/-- **Counterexample to the unperturbed gradient-soliton identity**: it is false in general that
`⟪grad R(x), V(x)⟫ = (1 - n) ΔR(x)` for a Yamabe soliton. On `(ℝ³, solMetric)` with `V(x) = 10 x`
and `c = 2`, at `x = 0` we have `⟪grad R(0), V(0)⟫ = 0` whereas `(1 - 3) ΔR(0) = 120 ≠ 0`. -/
theorem not_eq_2_5_inner_mgradient_eq :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        (M : Type) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        (c : ℝ) (V : Π x : M, TangentSpace I x),
        IsYamabeSoliton I c V →
          ∀ x : M,
            inner ℝ (mgradient I (leviCivitaConnection I M).scalarCurvature x) (V x) =
              (1 - (Module.finrank ℝ E : ℝ)) *
                laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  intro h
  let x₀ : WithMetric solMetric := WithMetric.toWithMetric solMetric 0
  have h0 := h (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (WithMetric solMetric) 2 solRadialField
    isYamabeSoliton_solRadialField x₀
  have htrue := isYamabeSoliton_solRadialField.inner_mgradient_scalarCurvature_eq x₀
  have hV0 : solRadialField x₀ = 0 := by
    simp [solRadialField, x₀]
  have hR0 : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric solMetric)).scalarCurvature x₀ = 12 := by
    rw [scalarCurvature_withMetric_solMetric]
    have hx0 : x₀.ofWithMetric = 0 := rfl
    rw [hx0]
    norm_num
  set hlap := laplaceBeltrami (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric solMetric)).scalarCurvature x₀
  rw [hV0, inner_zero_right] at h0 htrue
  rw [hR0, finrank_euclideanSpace_fin] at htrue
  rw [finrank_euclideanSpace_fin] at h0
  push_cast at h0 htrue
  linarith

end Lemma21AndEq25Counterexample

end Papers.arxiv_1803_05204

end
