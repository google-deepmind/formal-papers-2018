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

public import Papers.arxiv_1803_05204.Defs
public import PaperLib.Geometry.DifferentialGeometry.BochnerKilling

import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Commutator of Yamabe Soliton Vector Fields

This module formalizes Section 3 of `arXiv:1803.05204v1` on compact boundaryless Riemannian
manifolds:

1. On a nonempty compact boundaryless Riemannian manifold of positive dimension, any two
   Yamabe solitons `(g, V₁, c₁)` and `(g, V₂, c₂)` sharing the metric `g` must have equal
   soliton constants `c₁ = c₂`.
2. On any compact boundaryless Riemannian manifold, the Lie bracket `[V₁, V₂]` of two Yamabe
   soliton vector fields sharing the metric `g` is a Killing vector field.
3. Non-vacuity witnesses on the round `3`-sphere `S³` for distinct non-zero Yamabe solitons
   and for the compact lower bound.

## Main declarations

- `Papers.arxiv_1803_05204.IsYamabeSoliton.isKillingField_mlieBracket_of_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.solitonConstant_eq_of_compactSpace`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.isKillingField_mlieBracket_of_compactSpace`
- `Papers.arxiv_1803_05204.sphereThreeHeight`
- `Papers.arxiv_1803_05204.sphereThreeRotField`
- `Papers.arxiv_1803_05204.isKillingField_sphereThreeRotField`
- `Papers.arxiv_1803_05204.isYamabeSoliton_sphereThreeRotField`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, Section 3, Theorem 3.1,
  lines 145–167): `IsYamabeSoliton.isKillingField_mlieBracket_of_eq`,
  `IsYamabeSoliton.isKillingField_mlieBracket_of_compactSpace`.

## Formalization notes

Theorem 3.1 relies on the paper's standing compactness assumption (Section 1, line 40) to force
`c₁ = c₂`; its proof assumes `c₁ < c₂` (impossible on nonempty compact boundaryless positive-dim
manifolds) and omits `X(R)` in `£_X ((R - c₂) g)`, while Remark 1 (line 168) fails for almost
Yamabe solitons on `S³`. See `Papers/arxiv_1803_05204/README.md` and
`Papers/arxiv_1803_05204/RemarkErrata.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_1803_05204

section CommutatorEqualConstant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any smooth Riemannian manifold (not necessarily compact), if two Yamabe solitons
`(g, V₁, c)` and `(g, V₂, c)` share the metric `g` and have equal soliton constant `c`, then
`V₁ - V₂` is a Killing field preserving `R`, and `[V₁, V₂]` is a Killing vector field. -/
theorem IsYamabeSoliton.isKillingField_mlieBracket_of_eq
    {c : ℝ} {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : IsYamabeSoliton I c V₁) (hV₂ : IsYamabeSoliton I c V₂) :
    IsKillingField I (mlieBracket I V₁ V₂) := by
  have hX_kill : IsKillingField I (V₁ - V₂) := by
    rw [← isConformalKillingFieldWith_zero_iff]
    exact (hV₁.isConformalKillingFieldWith.sub hV₂.isConformalKillingFieldWith).congr
      fun x ↦ by simp only [Pi.sub_apply, Pi.zero_apply]; ring
  have hX_conf : IsConformalKillingFieldWith I 0 (V₁ - V₂) :=
    hX_kill.isConformalKillingFieldWith_zero
  have hR_md : MDifferentiable I 𝓘(ℝ)
      (fun x : M ↦ (leviCivitaConnection I M).scalarCurvature x - c) :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature.sub contMDiff_const).mdifferentiable
      (by simp)
  have hbr_conf : IsConformalKillingFieldWith I
      (fun x ↦ mvfderiv I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) x
          ((V₁ - V₂) x) -
        mvfderiv I (0 : M → ℝ) x (V₂ x))
      (mlieBracket I (V₁ - V₂) V₂) :=
    hX_conf.mlieBracket hV₂.isConformalKillingFieldWith mdifferentiable_const hR_md
  have hXR (x : M) :
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x ((V₁ - V₂) x) = 0 := by
    have hL := hX_conf.laplaceBeltrami_conformalFactor_eq x
    have h0 : (0 : M → ℝ) = fun _ ↦ 0 := rfl
    rw [h0, laplaceBeltrami_const] at hL
    simp only [mul_zero, zero_mul, add_zero] at hL
    linarith
  have hbr_zero : IsKillingField I (mlieBracket I (V₁ - V₂) V₂) := by
    rw [← isConformalKillingFieldWith_zero_iff]
    refine hbr_conf.congr fun x ↦ ?_
    have hR : MDiffAt (leviCivitaConnection I M).scalarCurvature x :=
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiable (by simp)) x
    rw [mvfderiv_fun_sub hR mdifferentiableAt_const, mvfderiv_const, sub_apply, zero_apply,
      sub_zero, hXR x]
    change (0 : ℝ) - mvfderiv I (fun _ : M ↦ (0 : ℝ)) x (V₂ x) = 0
    rw [mvfderiv_const, zero_apply, sub_zero]
  have heq : mlieBracket I V₁ V₂ = mlieBracket I (V₁ - V₂) V₂ := by
    funext x
    have hV1 : V₁ = (V₁ - V₂) + V₂ := by funext y; simp
    conv_lhs => rw [hV1]
    rw [mlieBracket_add_left (hX_kill.contMDiff.mdifferentiable (by simp) x)
        (hV₂.contMDiff.mdifferentiable (by simp) x),
      mlieBracket_self]
    simp only [Pi.zero_apply, add_zero]
  rwa [heq]

end CommutatorEqualConstant

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a nonempty compact boundaryless Riemannian manifold of positive dimension, any two Yamabe
solitons `(g, V₁, c₁)` and `(g, V₂, c₂)` with the same metric have equal soliton constants
`c₁ = c₂`, because `V₁ - V₂` is homothetic with constant `c₂ - c₁`. -/
theorem IsYamabeSoliton.solitonConstant_eq_of_compactSpace [Nonempty M]
    {c₁ c₂ : ℝ} {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : IsYamabeSoliton I c₁ V₁) (hV₂ : IsYamabeSoliton I c₂ V₂)
    (hdim : 0 < Module.finrank ℝ E) : c₁ = c₂ := by
  have hsub : IsHomotheticFieldWith I (c₂ - c₁) (V₁ - V₂) :=
    isHomotheticFieldWith_iff.2
      ((hV₁.isConformalKillingFieldWith.sub hV₂.isConformalKillingFieldWith).congr fun x ↦ by
        simp only [Pi.sub_apply]; ring)
  have hc : c₂ - c₁ = 0 := hsub.eq_zero_of_compactSpace hdim
  linarith

/-- On a compact boundaryless Riemannian manifold, the Lie bracket `[V₁, V₂]` of two Yamabe
soliton vector fields sharing the metric `g` is a Killing vector field. -/
theorem IsYamabeSoliton.isKillingField_mlieBracket_of_compactSpace
    {c₁ c₂ : ℝ} {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : IsYamabeSoliton I c₁ V₁) (hV₂ : IsYamabeSoliton I c₂ V₂) :
    IsKillingField I (mlieBracket I V₁ V₂) := by
  by_cases hne : Nonempty M
  · by_cases hdim : 0 < Module.finrank ℝ E
    · have hc : c₁ = c₂ := hV₁.solitonConstant_eq_of_compactSpace hV₂ hdim
      rw [hc] at hV₁
      exact hV₁.isKillingField_mlieBracket_of_eq hV₂
    · have hzero : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
      refine ⟨contMDiff_mlieBracket hV₁.contMDiff hV₂.contMDiff, fun Y Z _ _ x ↦ ?_⟩
      have hsub : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hzero])
      rw [hsub.elim (mlieBracket I V₁ V₂ x) 0,
        hsub.elim (mlieBracket I (mlieBracket I V₁ V₂) Y x) 0,
        hsub.elim (mlieBracket I (mlieBracket I V₁ V₂) Z x) 0]
      simp only [map_zero, inner_zero_left, inner_zero_right, add_zero]
  · rw [not_nonempty_iff] at hne
    exact ⟨contMDiff_mlieBracket hV₁.contMDiff hV₂.contMDiff, fun _ _ _ _ x ↦ hne.elim x⟩

end Commutator

section SphereThreeWitnesses

local instance instFactFinrankFinFour :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Coordinate height function `p ↦ p_i` on the unit round `3`-sphere `S³`. -/
def sphereThreeHeight (i : Fin 4) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  inner ℝ (EuclideanSpace.single i (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4))

/-- Definitional unfolding of `sphereThreeHeight`. -/
theorem sphereThreeHeight_def (i : Fin 4) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereThreeHeight i p =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4)) := rfl

/-- Smoothness of `sphereThreeHeight i` on `S³`. -/
theorem contMDiff_sphereThreeHeight (i : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (sphereThreeHeight i) :=
  ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.comp
    contMDiff_coe_sphere).of_le le_top

private lemma mvfderiv_coe_mgradient_sphereThreeHeight (i : Fin 4)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (mgradient (𝓡 3) (sphereThreeHeight i) p) =
      EuclideanSpace.single i (1 : ℝ) -
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4)) •
          (p : EuclideanSpace ℝ (Fin 4)) :=
  mvfderiv_coe_mgradient_inner_coe_sphere (EuclideanSpace.single i (1 : ℝ)) p

/-- Planar rotation Killing vector field on the unit round `3`-sphere `S³` in the `(i, j)`
coordinate plane: `p ↦ p_j grad(x_i) - p_i grad(x_j)`. -/
def sphereThreeRotField (i j : Fin 4) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) p :=
  (p : EuclideanSpace ℝ (Fin 4)) j • mgradient (𝓡 3) (sphereThreeHeight i) p -
    (p : EuclideanSpace ℝ (Fin 4)) i • mgradient (𝓡 3) (sphereThreeHeight j) p

/-- Definitional unfolding of `sphereThreeRotField`. -/
theorem sphereThreeRotField_def (i j : Fin 4)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereThreeRotField i j p =
      (p : EuclideanSpace ℝ (Fin 4)) j • mgradient (𝓡 3) (sphereThreeHeight i) p -
        (p : EuclideanSpace ℝ (Fin 4)) i • mgradient (𝓡 3) (sphereThreeHeight j) p := rfl

/-- Ambient derivative of the planar rotation field `sphereThreeRotField i j` on `S³`. -/
theorem mvfderiv_coe_sphereThreeRotField (i j : Fin 4)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (sphereThreeRotField i j p) =
      (p : EuclideanSpace ℝ (Fin 4)) j • EuclideanSpace.single i (1 : ℝ) -
        (p : EuclideanSpace ℝ (Fin 4)) i • EuclideanSpace.single j (1 : ℝ) := by
  have hi : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4)) =
      (p : EuclideanSpace ℝ (Fin 4)) i := by
    simp [EuclideanSpace.inner_single_left]
  have hj : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4)) =
      (p : EuclideanSpace ℝ (Fin 4)) j := by
    simp [EuclideanSpace.inner_single_left]
  rw [sphereThreeRotField, map_sub, map_smul, map_smul,
    mvfderiv_coe_mgradient_sphereThreeHeight i p, mvfderiv_coe_mgradient_sphereThreeHeight j p,
    hi, hj]
  module

/-- Smoothness of `sphereThreeRotField i j` on `S³`. -/
theorem contMDiff_sphereThreeRotField (i j : Fin 4) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (⟨p, sphereThreeRotField i j p⟩ :
          TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (p : EuclideanSpace ℝ (Fin 4)) j) := by
    convert contMDiff_sphereThreeHeight j using 1
    ext p; simp [sphereThreeHeight, EuclideanSpace.inner_single_left]
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (p : EuclideanSpace ℝ (Fin 4)) i) := by
    convert contMDiff_sphereThreeHeight i using 1
    ext p; simp [sphereThreeHeight, EuclideanSpace.inner_single_left]
  have hg1 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p ↦ (⟨p, mgradient (𝓡 3) (sphereThreeHeight i) p⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    contMDiff_mgradient (I := 𝓡 3) (contMDiff_sphereThreeHeight i)
  have hg2 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p ↦ (⟨p, mgradient (𝓡 3) (sphereThreeHeight j) p⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    contMDiff_mgradient (I := 𝓡 3) (contMDiff_sphereThreeHeight j)
  exact (h1.smul_section hg1).sub_section (h2.smul_section hg2)

/-- Every planar rotation field `sphereThreeRotField i j` on `S³` is a Killing vector field. -/
theorem isKillingField_sphereThreeRotField (i j : Fin 4) :
    IsKillingField (𝓡 3) (sphereThreeRotField i j) := by
  have hcov :=
    isMetricCompatible_leviCivitaConnection (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (𝓡 3)
  have htor :=
    torsion_leviCivitaConnection_eq_zero (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (𝓡 3)
  rw [hcov.isKillingField_iff_inner_self htor]
  refine ⟨contMDiff_sphereThreeRotField i j, fun p u ↦ ?_⟩
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) ∞ u
  set ι : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := (↑)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ)) -
      (EuclideanSpace.proj i).smulRight (EuclideanSpace.single j (1 : ℝ))
  have h_eqL : (fun y ↦ mvfderiv (𝓡 3) ι y (sphereThreeRotField i j y)) = L ∘ ι := by
    funext y
    rw [Function.comp_apply, mvfderiv_coe_sphereThreeRotField]
    simp only [L, sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
    rfl
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ι p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hmv : mvfderiv (𝓡 3) (fun y ↦ mvfderiv (𝓡 3) ι y (sphereThreeRotField i j y)) p (U p) =
      L (mvfderiv (𝓡 3) ι p (U p)) := by
    rw [h_eqL, L.mvfderiv_comp_apply hι]
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere
      (hU.mdifferentiable (by simp) p)
      ((contMDiff_sphereThreeRotField i j).mdifferentiable (by simp) p),
    hmv]
  set v := mvfderiv (𝓡 3) ι p (U p)
  simp only [L, sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  ring

/-- On `S³` (`R ≡ 6`), every planar rotation Killing field is a Yamabe soliton with soliton
constant `c = 6`. -/
theorem isYamabeSoliton_sphereThreeRotField (i j : Fin 4) :
    IsYamabeSoliton (𝓡 3) 6 (sphereThreeRotField i j) := by
  rw [isYamabeSoliton_iff]
  refine (isKillingField_sphereThreeRotField i j).isConformalKillingFieldWith_zero.congr fun p ↦ ?_
  have hR :
      (leviCivitaConnection (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature p = 6 := by
    rw [scalarCurvature_sphere]
    norm_num
  rw [hR]; norm_num

/-- Non-vacuity witness: `sphereThreeRotField 0 1` and `sphereThreeRotField 1 2` are distinct
non-zero Yamabe solitons on `S³` (`c = 6`), whose commutator is Killing. -/
theorem exists_distinct_nontrivial_yamabeSoliton_sphereThree :
    ∃ (c₁ c₂ : ℝ) (V₁ V₂ : Π p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) p),
      IsYamabeSoliton (𝓡 3) c₁ V₁ ∧ IsYamabeSoliton (𝓡 3) c₂ V₂ ∧
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧ IsKillingField (𝓡 3) (mlieBracket (𝓡 3) V₁ V₂) := by
  refine ⟨6, 6, sphereThreeRotField 0 1, sphereThreeRotField 1 2,
    isYamabeSoliton_sphereThreeRotField 0 1, isYamabeSoliton_sphereThreeRotField 1 2,
    ?_, ?_, ?_,
    (isYamabeSoliton_sphereThreeRotField 0 1).isKillingField_mlieBracket_of_compactSpace
      (isYamabeSoliton_sphereThreeRotField 1 2)⟩
  · intro h
    let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : _ → EuclideanSpace ℝ (Fin 4)) p) (congrFun h p)
    rw [mvfderiv_coe_sphereThreeRotField] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
    simp [p] at h0
  · intro h
    let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : _ → EuclideanSpace ℝ (Fin 4)) p) (congrFun h p)
    rw [mvfderiv_coe_sphereThreeRotField] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 1
    simp [p] at h1
  · intro h
    let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    have hp := congrArg (mvfderiv (𝓡 3) ((↑) : _ → EuclideanSpace ℝ (Fin 4)) p) (congrFun h p)
    rw [mvfderiv_coe_sphereThreeRotField, mvfderiv_coe_sphereThreeRotField] at hp
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
    simp [p] at h0

end SphereThreeWitnesses

end Papers.arxiv_1803_05204

end
