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

public import Papers.arxiv_1803_05204.Commutator
public import Papers.arxiv_1803_05204.GeodesicVectorField
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Section 3–4 Counterexamples and Surface Soliton Example in `arXiv:1803.05204v1`

This module formalizes counterexamples to the proof reduction in Section 3 and Remark 1, and a
concrete surface example for Remark 2 in `main.tex`
(`arXiv:1803.05204v1`):

1. **Theorem 3.1 proof step (`c₁ < c₂`, line 155)**:
   On any nonempty compact boundaryless Riemannian manifold of positive dimension, two Yamabe
   solitons sharing the metric `g` satisfy `c₁ = c₂`, so `c₁ < c₂` cannot hold.
2. **Remark 1 (line 168)**:
   On the round `3`-sphere `S³`, `V₁ = grad(x₀)` (`c₁ = 6 + x₀`) and
   `V₂ = grad(x₁) + sphereThreeRotField 0 1` (`c₂ = 6 + x₁`) are distinct non-zero almost Yamabe
   solitons whose Lie bracket `[V₁, V₂]` is not a Killing vector field.
3. **Remark 2 (line 208, Hamilton's cigar soliton)**:
   On `ℝ²` with Hamilton's cigar soliton metric `g = (1 + ‖x‖²)⁻¹ g_Eucl` (`WithMetric
   cigarMetric`), the scalar curvature is `R(x) = 4 / (1 + ‖x‖²)`, `cigarField(x) = -2 x` is a
   steady Ricci soliton (`IsRicciSoliton ... cigarField 0`), `((-2 : ℝ) • cigarField)(x) = 4 x`
   is a steady Yamabe soliton (`IsYamabeSoliton ... 0 ((-2 : ℝ) • cigarField)`), and both are
   geodesic vector fields (`□ = 0`).

## Main declarations

- `Papers.arxiv_1803_05204.not_theorem_3_1_wlog_lt_of_compactSpace`
- `Papers.arxiv_1803_05204.not_remark_1_almostYamabeSoliton_mlieBracket_isKillingField`
- `Papers.arxiv_1803_05204.cigarMetricFactor`
- `Papers.arxiv_1803_05204.cigarMetric`
- `Papers.arxiv_1803_05204.cigarField`
- `Papers.arxiv_1803_05204.isRicciSoliton_cigarField`
- `Papers.arxiv_1803_05204.isGeodesicVectorField_cigarField`
- `Papers.arxiv_1803_05204.isYamabeSoliton_neg_two_smul_cigarField`
- `Papers.arxiv_1803_05204.isGeodesicVectorField_neg_two_smul_cigarField`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, lines 155, 168, 208).

## Formalization notes

Formalizes counterexamples to Theorem 3.1's `c₁ < c₂` reduction and Remark 1, together with
Hamilton's cigar soliton illustrating Remark 2; see `Papers/arxiv_1803_05204/README.md`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Laplacian Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_1803_05204

section Theorem31WlogAndRemark1Counterexamples

/-- **Impossibility of distinct ordered soliton constants on compact manifolds**: any two Yamabe
solitons sharing a metric on a nonempty compact boundaryless Riemannian manifold of positive
dimension have equal soliton constants, so `c₁ < c₂` cannot hold. -/
theorem not_theorem_3_1_wlog_lt_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [CompactSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c₁ c₂ : ℝ} {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : IsYamabeSoliton I c₁ V₁) (hV₂ : IsYamabeSoliton I c₂ V₂)
    (hdim : 0 < Module.finrank ℝ E) : ¬ c₁ < c₂ := by
  have heq : c₁ = c₂ := hV₁.solitonConstant_eq_of_compactSpace hV₂ hdim
  linarith

local instance instFactFinrankFinFourRemark :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma isConformalKillingFieldWith_mgradient_sphereThreeHeight (i : Fin 4) :
    IsConformalKillingFieldWith (𝓡 3) (fun p ↦ -sphereThreeHeight i p)
      (mgradient (𝓡 3) (sphereThreeHeight i)) := by
  rw [isConformalKillingFieldWith_mgradient_iff (contMDiff_sphereThreeHeight i)]
  intro p u v
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ inner ℝ e x
  have hF : ContDiffAt ℝ 2 F (p : EuclideanSpace ℝ (Fin 4)) :=
    (innerSL ℝ e).contDiff.contDiffAt
  have hcomp : sphereThreeHeight i = F ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) := rfl
  rw [hcomp, hessian_comp_coe_sphere hF u v]
  have hfderiv : fderiv ℝ F = fun _ ↦ innerSL ℝ e := by
    funext x
    exact (innerSL ℝ e).hasFDerivAt.fderiv
  have hfderiv2 : fderiv ℝ (fderiv ℝ F) (p : EuclideanSpace ℝ (Fin 4)) = 0 := by
    rw [hfderiv]
    exact fderiv_const_apply (innerSL ℝ e)
  rw [hfderiv2, hfderiv]
  simp only [zero_apply, zero_sub, innerSL_apply_apply]
  change -(inner ℝ u v * sphereThreeHeight i p) = -sphereThreeHeight i p * inner ℝ u v
  ring

/-- **Almost Yamabe soliton commutator counterexample on `S³`**: `V₁ = grad(x₀)` and
`V₂ = grad(x₁) + rot_{0,1}` are distinct non-zero almost Yamabe solitons on the compact `3`-sphere
`S³` (with distinct soliton functions `6 + x₀` and `6 + x₁`), yet `[V₁, V₂]` is not a Killing
vector field. -/
theorem not_remark_1_almostYamabeSoliton_mlieBracket_isKillingField :
    ∃ (c₁ c₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
      (V₁ V₂ : Π p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) p),
      IsAlmostYamabeSoliton (𝓡 3) c₁ V₁ ∧ IsAlmostYamabeSoliton (𝓡 3) c₂ V₂ ∧
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧ c₁ ≠ c₂ ∧
        ¬ IsKillingField (𝓡 3) (mlieBracket (𝓡 3) V₁ V₂) := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let c₁ : S3 → ℝ := fun p ↦ 6 + sphereThreeHeight 0 p
  let c₂ : S3 → ℝ := fun p ↦ 6 + sphereThreeHeight 1 p
  let V₁ : Π p : S3, TangentSpace (𝓡 3) p := mgradient (𝓡 3) (sphereThreeHeight 0)
  let V₂ : Π p : S3, TangentSpace (𝓡 3) p :=
    mgradient (𝓡 3) (sphereThreeHeight 1) + sphereThreeRotField 0 1
  have hR (p : S3) :
      (leviCivitaConnection (𝓡 3) S3).scalarCurvature p = 6 := by
    rw [scalarCurvature_sphere]
    norm_num
  have hc₁ : IsAlmostYamabeSoliton (𝓡 3) c₁ V₁ := by
    rw [isAlmostYamabeSoliton_iff]
    refine (isConformalKillingFieldWith_mgradient_sphereThreeHeight 0).congr fun p ↦ ?_
    rw [hR p]
    dsimp only [c₁]
    ring
  have hc₂ : IsAlmostYamabeSoliton (𝓡 3) c₂ V₂ := by
    rw [isAlmostYamabeSoliton_iff]
    have hadd := (isConformalKillingFieldWith_mgradient_sphereThreeHeight 1).add
      (isKillingField_sphereThreeRotField 0 1).isConformalKillingFieldWith_zero
    refine hadd.congr fun p ↦ ?_
    rw [hR p]
    dsimp only [c₂]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    ring
  let p₁ : S3 := ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by dsimp only [S3]; simp⟩
  have hV₁p₁ :
      mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁ (V₁ p₁) =
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    change mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁
        (mgradient (𝓡 3) (sphereThreeHeight 0) p₁) = _
    have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) p₁
    have hsph : mgradient (𝓡 3) (sphereThreeHeight 0) p₁ =
        mgradient (𝓡 3) (fun q : S3 ↦
          inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) p₁ := rfl
    rw [hsph, hgrad]
    dsimp only [p₁]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hV₂p₁ :
      mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁ (V₂ p₁) =
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    have hm1 : mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁
        (mgradient (𝓡 3) (sphereThreeHeight 1) p₁) = 0 := by
      have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
        (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) p₁
      have hsph : mgradient (𝓡 3) (sphereThreeHeight 1) p₁ =
          mgradient (𝓡 3) (fun q : S3 ↦
            inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
              (q : EuclideanSpace ℝ (Fin 4))) p₁ := rfl
      rw [hsph, hgrad]
      dsimp only [p₁]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hm2 := mvfderiv_coe_sphereThreeRotField 0 1 p₁
    change mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁
        (mgradient (𝓡 3) (sphereThreeHeight 1) p₁ + sphereThreeRotField 0 1 p₁) = _
    rw [map_add, hm1, zero_add, hm2]
    simp [p₁]
  refine ⟨c₁, c₂, V₁, V₂, hc₁, hc₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁) (congrFun h p₁)
    rw [hV₁p₁, Pi.zero_apply, map_zero] at hp
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
    simp at h0
  · intro h
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₁) (congrFun h p₁)
    rw [hV₂p₁, Pi.zero_apply, map_zero] at hp
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
    simp at h0
  · intro h
    let p₂ : S3 := ⟨EuclideanSpace.single (2 : Fin 4) (1 : ℝ), by dsimp only [S3]; simp⟩
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂) (congrFun h p₂)
    have h1 : mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂ (V₁ p₂) =
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      change mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂
          (mgradient (𝓡 3) (sphereThreeHeight 0) p₂) = _
      have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) p₂
      have hsph : mgradient (𝓡 3) (sphereThreeHeight 0) p₂ =
          mgradient (𝓡 3) (fun q : S3 ↦
            inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
              (q : EuclideanSpace ℝ (Fin 4))) p₂ := rfl
      rw [hsph, hgrad]
      dsimp only [p₂]
      rw [EuclideanSpace.inner_single_left]
      simp
    have h2 : mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂ (V₂ p₂) =
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      have hm1 : mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂
          (mgradient (𝓡 3) (sphereThreeHeight 1) p₂) =
            EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
        have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
          (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) p₂
        have hsph : mgradient (𝓡 3) (sphereThreeHeight 1) p₂ =
            mgradient (𝓡 3) (fun q : S3 ↦
              inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
                (q : EuclideanSpace ℝ (Fin 4))) p₂ := rfl
        rw [hsph, hgrad]
        dsimp only [p₂]
        rw [EuclideanSpace.inner_single_left]
        simp
      have hm2 := mvfderiv_coe_sphereThreeRotField 0 1 p₂
      change mvfderiv (𝓡 3) ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) p₂
          (mgradient (𝓡 3) (sphereThreeHeight 1) p₂ + sphereThreeRotField 0 1 p₂) = _
      rw [map_add, hm1, hm2]
      simp [p₂]
    rw [h1, h2] at hp
    have hcomp := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
    simp at hcomp
  · intro h
    have hp := congrFun h p₁
    have hc1 : c₁ p₁ = 6 := by
      dsimp only [c₁]
      rw [sphereThreeHeight_def]
      simp only [p₁, EuclideanSpace.inner_single_left]
      norm_num
    have hc2 : c₂ p₁ = 7 := by
      dsimp only [c₂]
      rw [sphereThreeHeight_def]
      simp only [p₁, EuclideanSpace.inner_single_left]
      norm_num
    rw [hc1, hc2] at hp
    norm_num at hp
  · intro hK
    have hck1 := isConformalKillingFieldWith_mgradient_sphereThreeHeight 0
    have hck2 := (isConformalKillingFieldWith_mgradient_sphereThreeHeight 1).add
      (isKillingField_sphereThreeRotField 0 1).isConformalKillingFieldWith_zero
    have hck2' : IsConformalKillingFieldWith (𝓡 3) (fun p ↦ -sphereThreeHeight 1 p) V₂ :=
      hck2.congr fun p ↦ by simp
    have hσ1 : MDifferentiable (𝓡 3) 𝓘(ℝ) (fun p : S3 ↦ -sphereThreeHeight 0 p) :=
      ((contMDiff_sphereThreeHeight 0).neg).mdifferentiable (by simp)
    have hσ2 : MDifferentiable (𝓡 3) 𝓘(ℝ) (fun p : S3 ↦ -sphereThreeHeight 1 p) :=
      ((contMDiff_sphereThreeHeight 1).neg).mdifferentiable (by simp)
    have hbr := hck1.mlieBracket hck2' hσ1 hσ2
    have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp [finrank_euclideanSpace]
    have heq := hbr.conformalFactor_unique hK.isConformalKillingFieldWith_zero hdim
    have hp := congrFun heq p₁
    have hd1 : mvfderiv (𝓡 3) (fun p : S3 ↦ -sphereThreeHeight 1 p) p₁ (V₁ p₁) = 0 := by
      rw [mvfderiv_fun_neg (I := 𝓡 3) (g := sphereThreeHeight 1) (x := p₁), neg_apply,
        ← inner_mgradient, inner_tangentSpace_sphere, hV₁p₁]
      have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
        (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) p₁
      have hsph : mgradient (𝓡 3) (sphereThreeHeight 1) p₁ =
          mgradient (𝓡 3) (fun q : S3 ↦
            inner ℝ (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
              (q : EuclideanSpace ℝ (Fin 4))) p₁ := rfl
      rw [hsph, hgrad]
      dsimp only [p₁]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hd0 : mvfderiv (𝓡 3) (fun p : S3 ↦ -sphereThreeHeight 0 p) p₁ (V₂ p₁) = -1 := by
      rw [mvfderiv_fun_neg (I := 𝓡 3) (g := sphereThreeHeight 0) (x := p₁), neg_apply,
        ← inner_mgradient, inner_tangentSpace_sphere, hV₂p₁]
      have hgrad := mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) p₁
      have hsph : mgradient (𝓡 3) (sphereThreeHeight 0) p₁ =
          mgradient (𝓡 3) (fun q : S3 ↦
            inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
              (q : EuclideanSpace ℝ (Fin 4))) p₁ := rfl
      rw [hsph, hgrad]
      dsimp only [p₁]
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [hd1, hd0] at hp
    norm_num at hp

end Theorem31WlogAndRemark1Counterexamples

section Remark2CigarExample

/-- Smooth positive conformal factor `f(x) = (1 + ‖x‖²)⁻¹` on `ℝ²` for Hamilton's cigar
soliton. -/
def cigarMetricFactor (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

/-- Definitional unfolding of `cigarMetricFactor`. -/
theorem cigarMetricFactor_def (x : EuclideanSpace ℝ (Fin 2)) :
    cigarMetricFactor x = (1 + ‖x‖ ^ 2)⁻¹ := rfl

/-- Positivity of `cigarMetricFactor`. -/
theorem cigarMetricFactor_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < cigarMetricFactor x := by
  unfold cigarMetricFactor
  positivity

/-- Smoothness of `cigarMetricFactor` on `ℝ²`. -/
theorem contMDiff_cigarMetricFactor :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ cigarMetricFactor := by
  have hden : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (hden.inv fun x ↦ by positivity).contMDiff

/-- Hamilton's cigar metric `g = (1 + ‖x‖²)⁻¹ g_Eucl` on `ℝ²`. -/
def cigarMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top).rescale
    cigarMetricFactor contMDiff_cigarMetricFactor cigarMetricFactor_pos

/-- Definitional unfolding of `cigarMetric`. -/
theorem cigarMetric_def :
    cigarMetric =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE le_top).rescale
        cigarMetricFactor contMDiff_cigarMetricFactor cigarMetricFactor_pos := rfl

/-- Hausdorff instance for `WithMetric cigarMetric`. -/
instance instT2SpaceWithMetricCigarMetric : T2Space (WithMetric cigarMetric) :=
  (WithMetric.homeomorph cigarMetric).symm.t2Space

/-- Exact scalar curvature `R^{cigar}(x) = 4 / (1 + ‖x‖²)` on `ℝ²`. -/
theorem cigarMetric_scalarCurvature (x : EuclideanSpace ℝ (Fin 2)) :
    cigarMetric.scalarCurvature x = 4 / (1 + ‖x‖ ^ 2) := by
  let g0 := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).ofLE
    (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)
  have hfφ : ∀ y : EuclideanSpace ℝ (Fin 2), cigarMetricFactor y = Real.exp (2 * φ y) := by
    intro y
    have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [cigarMetricFactor, show 2 * φ y = -Real.log (1 + ‖y‖ ^ 2) by simp only [φ]; ring,
      Real.exp_neg, Real.exp_log hy]
  have hlog : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun y ↦ by positivity
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul hlog
  have hgrad_at : DifferentiableAt ℝ (∇ φ) x :=
    ((hφ.gradient_right (m := 1) (by simp)).differentiable (by simp)) x
  have hm := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))) (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  have hscal0 : g0.scalarCurvature x = 0 := by
    rw [ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
        (by rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
      scalarCurvature_leviCivitaConnection_model_space]
  have hΔ : (by
      let _ : RiemannianBundle
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) :=
        ⟨g0.toRiemannianMetric⟩
      exact laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x) = Δ φ x :=
    laplaceBeltrami_eq_laplacian_of_eq (inst := ⟨g0.toRiemannianMetric⟩) hm hgrad_at
  have hρ_at : ContDiffAt ℝ 2 (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s)) (‖x‖ ^ 2) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by
      have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      dsimp only [id_eq]
      linarith))
  have hq_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlap_q : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
    rw [laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hgrad_q : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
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
  have hΔ_val : Δ φ x = 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 - 2 / (1 + ‖x‖ ^ 2) := by
    have hcomp := ContDiffAt.laplacian_comp (E := EuclideanSpace ℝ (Fin 2)) hρ_at hq_at
    change Δ φ x = _ at hcomp
    rw [hcomp, hderiv1, hderiv2, hlap_q, hgrad_q, norm_smul, Real.norm_two]
    ring
  rw [cigarMetric,
    g0.scalarCurvature_rescale contMDiff_cigarMetricFactor cigarMetricFactor_pos hfφ x,
    hscal0, hΔ, hΔ_val, finrank_euclideanSpace_fin, cigarMetricFactor]
  have hne : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Scalar curvature of `WithMetric cigarMetric` equals `4 / (1 + ‖x.ofWithMetric‖²)`. -/
theorem scalarCurvature_withMetric_cigarMetric (x : WithMetric cigarMetric) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (WithMetric cigarMetric)).scalarCurvature
        x =
      4 / (1 + ‖x.ofWithMetric‖ ^ 2) := by
  let _ : RiemannianBundle
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :=
    ⟨cigarMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :=
    Bundle.instIsContMDiffRiemannianBundle cigarMetric
  have hiso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (WithMetric.ofWithMetric : WithMetric cigarMetric → EuclideanSpace ℝ (Fin 2)) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun y v w ↦ by
        rw [WithMetric.inner_def]
        rfl }
  have hmap := (hiso.scalarCurvature_map x).symm
  rw [← cigarMetric.scalarCurvature_def x.ofWithMetric, cigarMetric_scalarCurvature] at hmap
  exact hmap

/-- The radial steady Ricci soliton vector field `V(x) = -2 x` on `(ℝ², cigarMetric)`. -/
def cigarField (x : WithMetric cigarMetric) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm ((-2 : ℝ) • x.ofWithMetric)

/-- Definitional unfolding of `cigarField`. -/
theorem cigarField_def (x : WithMetric cigarMetric) :
    cigarField x =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm ((-2 : ℝ) • x.ofWithMetric) :=
  rfl

/-- Smoothness of `cigarField` on `WithMetric cigarMetric`. -/
theorem contMDiff_cigarField :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (cigarField : ∀ x : WithMetric cigarMetric,
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)) := by
  let V0 : ∀ y : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
    fun y ↦ (-2 : ℝ) • y
  have hV0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% V0) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact (contDiff_const (c := (-2 : ℝ))).smul contDiff_id
  have hmp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (WithMetric.ofWithMetric : WithMetric cigarMetric → EuclideanSpace ℝ (Fin 2)) V0)) :=
    hV0.mpullback_vectorField
      (WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (g := cigarMetric) (k := ∞))
      (fun x ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
      (by simp)
  have heq : mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      WithMetric.ofWithMetric V0 = cigarField := by
    funext x
    rw [mpullback_apply, WithMetric.mfderiv_ofWithMetric]
    change (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).inverse (V0 x.ofWithMetric) = _
    rw [ContinuousLinearMap.inverse_id]
    rfl
  rwa [heq] at hmp

private lemma cigarField_lie_identity (f r iaw ibu iuw : ℝ) (hf : f = (1 + r ^ 2)⁻¹) :
    f * (iaw + ibu) + iuw * (4 * r ^ 2 * f ^ 2) =
      f * (iaw + 2 * iuw) + f * (ibu + 2 * iuw) +
        2 * (-(4 / (1 + r ^ 2) / 2)) * (f * iuw) := by
  have hne : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  rw [hf]
  field_simp
  ring

private lemma cigarMetric_inner_eq (W₁ W₂ : Π y : WithMetric cigarMetric,
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) (y : WithMetric cigarMetric) :
    inner ℝ (W₁ y) (W₂ y) =
      cigarMetricFactor y.ofWithMetric *
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W₁ y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W₂ y)) := by
  rw [WithMetric.inner_def, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  dsimp only [cigarMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma cigarMetric_push_mdiffAt
    (W : Π y : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% W))
    (x : WithMetric cigarMetric) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : WithMetric cigarMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W y)) x := by
  have hcomp := (WithMetric.contMDiff_ofWithMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (g := cigarMetric) (k := ∞) x)
  exact TauCeti.mdifferentiableAt_mvfderiv_apply
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞) hcomp (by simp)
    (hW.mdifferentiableAt (by simp))

private lemma cigarField_push_deriv
    (W : Π y : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (x : WithMetric cigarMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric cigarMetric ↦
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (cigarField y))
        x (W x) =
      (-2 : ℝ) • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (W x) := by
  have hV_eq : (fun y : WithMetric cigarMetric ↦
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (cigarField y)) =
      ((-2 : ℝ) • (WithMetric.ofWithMetric : WithMetric cigarMetric →
        EuclideanSpace ℝ (Fin 2))) := by
    funext y
    rw [mvfderiv_apply_eq_mfderiv_apply, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [hV_eq, TauCeti.mvfderiv_const_smul_field (WithMetric.ofWithMetric : WithMetric cigarMetric →
    EuclideanSpace ℝ (Fin 2)) x (-2 : ℝ), smul_apply]

private lemma cigarMetricFactor_deriv_cigarField (x : WithMetric cigarMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric cigarMetric ↦ cigarMetricFactor y.ofWithMetric) x (cigarField x) =
      4 * ‖x.ofWithMetric‖ ^ 2 * cigarMetricFactor x.ofWithMetric ^ 2 := by
  have hcomp : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (cigarMetricFactor ∘ WithMetric.ofWithMetric) x (cigarField x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarMetricFactor x.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          WithMetric.ofWithMetric x (cigarField x)) :=
    WithMetric.mvfderiv_comp_ofWithMetric_apply cigarMetricFactor x (cigarField x)
  have hx1 : (1 : ℝ) + ‖x.ofWithMetric‖ ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((1 + ‖x.ofWithMetric‖ ^ 2) ^ 2)⁻¹)
      (1 + ‖x.ofWithMetric‖ ^ 2) :=
    hasDerivAt_inv hx1
  have hden2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ x.ofWithMetric) x.ofWithMetric := by
    simpa using (hasStrictFDerivAt_norm_sq x.ofWithMetric).hasFDerivAt.const_add 1
  have hfd : HasFDerivAt cigarMetricFactor
      ((-((1 + ‖x.ofWithMetric‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x.ofWithMetric))
      x.ofWithMetric :=
    hden.comp_hasFDerivAt x.ofWithMetric hden2
  have hmfv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        WithMetric.ofWithMetric x (cigarField x) =
      ((-2 : ℝ) • x.ofWithMetric :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x.ofWithMetric) := by
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hfd_apply :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarMetricFactor x.ofWithMetric
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          WithMetric.ofWithMetric x (cigarField x)) =
        fderiv ℝ cigarMetricFactor x.ofWithMetric ((-2 : ℝ) • x.ofWithMetric) := by
    rw [hmfv]
    exact TauCeti.mvfderiv_eq_fderiv_apply cigarMetricFactor x.ofWithMetric
      ((-2 : ℝ) • x.ofWithMetric)
  rw [show (fun y : WithMetric cigarMetric ↦ cigarMetricFactor y.ofWithMetric) =
      cigarMetricFactor ∘ WithMetric.ofWithMetric from rfl, hcomp, hfd_apply, hfd.fderiv,
    smul_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, cigarMetricFactor]
  field_simp
  ring

private lemma cigarMetric_inner_mdiffAt
    (W₁ W₂ : Π y : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (hW₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% W₁))
    (hW₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% W₂))
    (x : WithMetric cigarMetric) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
      (fun y : WithMetric cigarMetric ↦
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W₁ y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W₂ y))) x := by
  let F := EuclideanSpace ℝ (Fin 2)
  have hW₁' := cigarMetric_push_mdiffAt W₁ hW₁ x
  have hW₂' := cigarMetric_push_mdiffAt W₂ hW₂ x
  have hinnerF : DifferentiableAt ℝ (fun p : F × F ↦ inner ℝ p.1 p.2)
      (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₁ x),
        mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₂ x)) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := F).hasFDerivAt _).differentiableAt
  have hcompF : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ)
      ((fun p : F × F ↦ inner ℝ p.1 p.2) ∘ fun y : WithMetric cigarMetric ↦
        (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₁ y),
          mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₂ y))) x
      ((fderiv ℝ (fun p : F × F ↦ inner ℝ p.1 p.2)
          (mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₁ x),
            mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric x (W₂ x))).comp
        ((mvfderiv 𝓘(ℝ, F) (fun y ↦ mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₁ y)) x).prod
          (mvfderiv 𝓘(ℝ, F) (fun y ↦ mvfderiv 𝓘(ℝ, F) WithMetric.ofWithMetric y (W₂ y)) x))) :=
    hinnerF.hasFDerivAt.hasMFDerivAt.comp x (hW₁'.hasMFDerivAt.prodMk hW₂'.hasMFDerivAt)
  exact hcompF.mdifferentiableAt

private lemma cigarMetric_mvfderiv_inner_cigarField
    (Y Z : Π y : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (hY : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% Y))
    (hZ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% Z))
    (x : WithMetric cigarMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric cigarMetric ↦ inner ℝ (Y y) (Z y)) x (cigarField x) =
      cigarMetricFactor x.ofWithMetric *
          (inner ℝ
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (fun y : WithMetric cigarMetric ↦
                mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Y y))
              x (cigarField x))
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Z x)) +
          inner ℝ
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Y x))
            (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (fun y : WithMetric cigarMetric ↦
                mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Z y))
              x (cigarField x))) +
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Y x))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Z x)) *
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y : WithMetric cigarMetric ↦ cigarMetricFactor y.ofWithMetric) x
          (cigarField x) := by
  have hY' := cigarMetric_push_mdiffAt Y hY x
  have hZ' := cigarMetric_push_mdiffAt Z hZ x
  have hf_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
      (fun y : WithMetric cigarMetric ↦ cigarMetricFactor y.ofWithMetric) x :=
    (contMDiff_cigarMetricFactor.comp
      (WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (g := cigarMetric) (k := ∞))).mdifferentiableAt (by simp)
  have hin_md := cigarMetric_inner_mdiffAt Y Z hY hZ x
  have hfun_eq : (fun y : WithMetric cigarMetric ↦ inner ℝ (Y y) (Z y)) =
      fun y ↦ cigarMetricFactor y.ofWithMetric *
        inner ℝ
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Y y))
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Z y)) :=
    funext fun y ↦ cigarMetric_inner_eq Y Z y
  rw [hfun_eq, mvfderiv_fun_mul hf_md hin_md, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, mvfderiv_inner_apply hY' hZ']

private lemma cigarMetric_push_mlieBracket_cigarField
    (W : Π y : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% W))
    (x : WithMetric cigarMetric) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarField W x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun y : WithMetric cigarMetric ↦
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (W y))
          x (cigarField x) -
        (-2 : ℝ) • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (W x) := by
  rw [mvfderiv_mlieBracket
      ((WithMetric.contMDiff_ofWithMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (g := cigarMetric) (k := ∞)).contMDiffAt (x := x))
      (by simp) (contMDiff_cigarField.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)),
    cigarField_push_deriv W x]

/-- `cigarField` is conformal Killing with factor `-R / 2` on `(ℝ², cigarMetric)`. -/
theorem isConformalKillingFieldWith_cigarField :
    IsConformalKillingFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : WithMetric cigarMetric ↦
        -(leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (WithMetric cigarMetric)).scalarCurvature x / 2)
      cigarField := by
  rw [isConformalKillingFieldWith_iff]
  refine ⟨contMDiff_cigarField, fun Y Z hY hZ x ↦ ?_⟩
  set f := cigarMetricFactor x.ofWithMetric
  set r := ‖x.ofWithMetric‖
  set A := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : WithMetric cigarMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Y y))
      x (cigarField x)
  set B := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : WithMetric cigarMetric ↦
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric y (Z y))
      x (cigarField x)
  set U := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Y x)
  set W := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) WithMetric.ofWithMetric x (Z x)
  have hlhs : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric cigarMetric ↦ inner ℝ (Y y) (Z y)) x (cigarField x) =
      f * (inner ℝ A W + inner ℝ B U) +
        inner ℝ U W * (4 * r ^ 2 * f ^ 2) := by
    have h1 := cigarMetric_mvfderiv_inner_cigarField Y Z hY hZ x
    have h2 := cigarMetricFactor_deriv_cigarField x
    rw [h1, h2]
    change f * (inner ℝ A W + inner ℝ U B) + inner ℝ U W * (4 * r ^ 2 * f ^ 2) = _
    rw [real_inner_comm U B]
  have hb1 : inner ℝ (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarField Y x) (Z x) =
      f * (inner ℝ A W + 2 * inner ℝ U W) := by
    rw [cigarMetric_inner_eq, cigarMetric_push_mlieBracket_cigarField Y hY x,
      inner_sub_left, real_inner_smul_left]
    ring
  have hb2 : inner ℝ (Y x) (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarField Z x) =
      f * (inner ℝ B U + 2 * inner ℝ U W) := by
    rw [cigarMetric_inner_eq, cigarMetric_push_mlieBracket_cigarField Z hZ x,
      inner_sub_right, real_inner_smul_right, real_inner_comm U B]
    ring
  have hterm3 :
      2 * (-(leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (WithMetric cigarMetric)).scalarCurvature x / 2) * inner ℝ (Y x) (Z x) =
        2 * (-(4 / (1 + r ^ 2) / 2)) * (f * inner ℝ U W) := by
    rw [scalarCurvature_withMetric_cigarMetric x, cigarMetric_inner_eq Y Z x]
    change 2 * (-(4 / (1 + r ^ 2)) / 2) * (f * inner ℝ U W) = _
    ring
  rw [hlhs, hb1, hb2, hterm3]
  exact cigarField_lie_identity f r (inner ℝ A W) (inner ℝ B U) (inner ℝ U W) rfl

/-- `cigarField` is a steady Ricci soliton (`λ = 0`) on `(ℝ², cigarMetric)`. -/
theorem isRicciSoliton_cigarField :
    IsRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarField 0 := by
  rw [isRicciSoliton_iff]
  refine ⟨contMDiff_cigarField, fun x u v ↦ ?_⟩
  have hlie := (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1
    isConformalKillingFieldWith_cigarField).2 x u v
  have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two
    (M := WithMetric cigarMetric) finrank_euclideanSpace_fin x u v
  linarith

/-- `cigarField` is unconditionally a geodesic vector field (`□ V = 0`) on `(ℝ², cigarMetric)`. -/
theorem isGeodesicVectorField_cigarField :
    IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) cigarField :=
  isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two
    finrank_euclideanSpace_fin isRicciSoliton_cigarField

/-- Under the surface equivalence `V ↦ (-2 : ℝ) • V`, `(-2 : ℝ) • cigarField` is a steady
(`c = 0`) Yamabe soliton on Hamilton's cigar `(ℝ², cigarMetric)`. -/
theorem isYamabeSoliton_neg_two_smul_cigarField :
    IsYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 ((-2 : ℝ) • cigarField) := by
  have h := (isRicciSoliton_iff_isYamabeSoliton_neg_two_smul
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) finrank_euclideanSpace_fin (lam := 0)
    (V := cigarField)).1 isRicciSoliton_cigarField
  simpa using h

/-- `(-2 : ℝ) • cigarField` is unconditionally a geodesic vector field (`□ V = 0`) on
`(ℝ², cigarMetric)`. -/
theorem isGeodesicVectorField_neg_two_smul_cigarField :
    IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • cigarField) :=
  isYamabeSoliton_neg_two_smul_cigarField.isGeodesicVectorField_of_finrank_eq_two
    finrank_euclideanSpace_fin

end Remark2CigarExample

end Papers.arxiv_1803_05204

end
