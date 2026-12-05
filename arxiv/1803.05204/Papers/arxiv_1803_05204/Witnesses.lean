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
public import Papers.arxiv_1803_05204.ErrataCounterexamples
public import Papers.arxiv_1803_05204.Evolution
public import Papers.arxiv_1803_05204.GeodesicVectorField
public import Papers.arxiv_1803_05204.RemarkErrata

import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected

/-!
# Intended-Domain Witnesses for `arXiv:1803.05204v1`

This module provides non-degenerate intended-domain Riemannian witnesses verifying joint
consistency of the hypotheses and separating positive and negative cases of Theorems 2.1, 4.1,
and Remark 2 in `main.tex` (`arXiv:1803.05204v1`):

1. On the round `3`-sphere `S³`, `sphereThreeRotField 0 1` (`c = 6`) is a nonzero expanding
   Yamabe soliton satisfying Theorem 2.1 (`6 ≤ c`) and Theorem 4.1 (`IsGeodesicVectorField`).
2. On `(ℝ³, solMetric)` (`g = (1 + ‖x‖²)⁻¹ g_Eucl`), `solRadialField` (`c = 2`) is a Yamabe
   soliton with non-constant scalar curvature, hence is not a geodesic vector field.
3. On the round `2`-sphere `S²`, planar rotation is a nonzero Yamabe soliton (`c = 2`), a
   shrinking Ricci soliton (`λ = 1`), and a geodesic vector field with `Ric = (R / 2) g`.
4. On `(ℝ², cigarMetric)`, Hamilton's cigar field `cigarField` is a nonzero steady Ricci soliton
   (`λ = 0`), `(-2 : ℝ) • cigarField` is a nonzero steady Yamabe soliton (`c = 0`), and both are
   geodesic vector fields (`□ = 0`).

## Main declarations

- `Papers.arxiv_1803_05204.exists_expanding_geodesic_yamabeSoliton_sphereThree`
- `Papers.arxiv_1803_05204.not_isGeodesicVectorField_solRadialField`
- `Papers.arxiv_1803_05204.exists_yamabeSoliton_geodesic_sphereTwo`
- `Papers.arxiv_1803_05204.exists_cigar_steady_ricci_and_yamabeSoliton`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, Theorems 2.1, 4.1, and
  Remark 2, lines 105–107, 180–182, 208).

## Formalization notes

Jointly inhabits the positive theorems on `S³`, `(ℝ³, solMetric)`, `S²`, and Hamilton's cigar
soliton `(ℝ², cigarMetric)`; see `Papers/arxiv_1803_05204/README.md`.
-/

@[expose] public section

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_1803_05204

section IntendedDomainWitnesses

/-- Non-vacuity witness for the compact soliton-constant lower bound and geodesic-vector-field
characterization on the round `3`-sphere `S³`: `sphereThreeRotField 0 1` is a nonzero expanding
Yamabe soliton with `6 ≤ c`, `IsExpandingSoliton c`, and is a geodesic vector field. -/
theorem exists_expanding_geodesic_yamabeSoliton_sphereThree :
    ∃ (c : ℝ) (V : Π p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) p),
      IsYamabeSoliton (𝓡 3) c V ∧ V ≠ 0 ∧ (6 : ℝ) ≤ c ∧ IsExpandingSoliton c ∧
        IsGeodesicVectorField (𝓡 3) V := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace
      ((TauCeti.isConnected_sphere_of_one_le (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        (by norm_num)).isPreconnected)
  have hS : IsYamabeSoliton (𝓡 3) 6 (sphereThreeRotField 0 1) :=
    isYamabeSoliton_sphereThreeRotField 0 1
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hR : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (6 : ℝ) ≤ (leviCivitaConnection (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature p := fun p ↦ by
    rw [scalarCurvature_sphere]
    norm_num
  have hbd := hS.le_solitonConstant_and_isExpanding_of_compactSpace hdim (by norm_num) hR
  have hgeo : IsGeodesicVectorField (𝓡 3) (sphereThreeRotField 0 1) :=
    (hS.isGeodesicVectorField_iff_const_scalarCurvature_of_three_le
      (by rw [finrank_euclideanSpace_fin])).2 ⟨6, fun p ↦ by rw [scalarCurvature_sphere]; norm_num⟩
  refine ⟨6, sphereThreeRotField 0 1, hS, ?_, hbd.1, hbd.2, hgeo⟩
  intro h
  let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hp := congrArg (mvfderiv (𝓡 3) ((↑) : _ → EuclideanSpace ℝ (Fin 4)) p) (congrFun h p)
  rw [mvfderiv_coe_sphereThreeRotField] at hp
  simp only [Pi.zero_apply, map_zero] at hp
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) hp) 0
  simp [p] at h0

/-- Non-vacuity witness for a non-geodesic Yamabe soliton on `(ℝ³, solMetric)`: `solRadialField`
is an expanding Yamabe soliton (`c = 2`) on a connected `3`-manifold with non-constant scalar
curvature (`R(0) = 12 ≠ 7 = R(e₀)`), hence is not a geodesic vector field. -/
theorem not_isGeodesicVectorField_solRadialField :
    ¬ IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) solRadialField := by
  intro hG
  let _ : PreconnectedSpace (WithMetric solMetric) :=
    (WithMetric.homeomorph solMetric).symm.surjective.denseRange.preconnectedSpace
      (WithMetric.homeomorph solMetric).symm.continuous
  have hR :=
    (isYamabeSoliton_solRadialField.isGeodesicVectorField_iff_const_scalarCurvature_of_three_le
      (by rw [finrank_euclideanSpace_fin])).1 hG
  obtain ⟨C, hC⟩ := hR
  let x₀ : WithMetric solMetric := WithMetric.toWithMetric solMetric 0
  let x₁ : WithMetric solMetric := WithMetric.toWithMetric solMetric (EuclideanSpace.single 0 1)
  have h0 := hC x₀
  have h1 := hC x₁
  rw [scalarCurvature_withMetric_solMetric] at h0 h1
  have hx0 : x₀.ofWithMetric = 0 := rfl
  have hx1 : x₁.ofWithMetric = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
  rw [hx0, norm_zero, zero_pow two_ne_zero] at h0
  rw [hx1] at h1
  have hn1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [hn1, one_pow] at h1
  linarith

/-- Non-vacuity witness on the round `2`-sphere `S²`: the planar rotation Killing field
`p ↦ p₁ grad(x₀) - p₀ grad(x₁)` is a nonzero Yamabe soliton (`c = 2`, `R ≡ 2`), a shrinking
Ricci soliton (`λ = 1`), and unconditionally a geodesic vector field with `Ric = (R / 2) g`. -/
theorem exists_yamabeSoliton_geodesic_sphereTwo :
    ∃ (c lam : ℝ) (V : Π p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p),
      IsYamabeSoliton (𝓡 2) c V ∧ IsRicciSoliton (𝓡 2) V lam ∧ V ≠ 0 ∧
        IsGeodesicVectorField (𝓡 2) V ∧
        ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : TangentSpace (𝓡 2) p),
          (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor
              p u v =
            ((leviCivitaConnection (𝓡 2)
                (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).scalarCurvature p / 2) *
              inner ℝ u v := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let h0 : S2 → ℝ := fun p ↦
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 3))
  let h1 : S2 → ℝ := fun p ↦
    inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 3))
  have hh0 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h0 :=
    ((innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiff.contMDiff.comp
      contMDiff_coe_sphere).of_le le_top
  have hh1 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h1 :=
    ((innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).contDiff.contMDiff.comp
      contMDiff_coe_sphere).of_le le_top
  let rot : Π p : S2, TangentSpace (𝓡 2) p := fun p ↦
    (p : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) • mgradient (𝓡 2) h0 p -
      (p : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) • mgradient (𝓡 2) h1 p
  have hrot_amb (p : S2) :
      mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) p (rot p) =
        (p : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
          (p : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    have hi : h0 p = (p : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) := by
      simp [h0, EuclideanSpace.inner_single_left]
    have hj : h1 p = (p : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) := by
      simp [h1, EuclideanSpace.inner_single_left]
    dsimp only [rot]
    rw [map_sub, map_smul, map_smul,
      mvfderiv_coe_mgradient_inner_coe_sphere (n := 2) (EuclideanSpace.single 0 1) p,
      mvfderiv_coe_mgradient_inner_coe_sphere (n := 2) (EuclideanSpace.single 1 1) p]
    change _ = _
    rw [show inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 3)) =
        (p : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3) from hi,
      show inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 3)) =
        (p : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3) from hj]
    module
  have hrot_cmd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun p : S2 ↦ (⟨p, rot p⟩ : TangentBundle (𝓡 2) S2)) := by
    have hc1 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        (fun p : S2 ↦ (p : EuclideanSpace ℝ (Fin 3)) (1 : Fin 3)) := by
      convert hh1 using 1
      ext p; simp [h1, EuclideanSpace.inner_single_left]
    have hc0 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        (fun p : S2 ↦ (p : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3)) := by
      convert hh0 using 1
      ext p; simp [h0, EuclideanSpace.inner_single_left]
    exact (hc1.smul_section (contMDiff_mgradient (I := 𝓡 2) hh0)).sub_section
      (hc0.smul_section (contMDiff_mgradient (I := 𝓡 2) hh1))
  have hkill : IsKillingField (𝓡 2) rot := by
    have hcov := isMetricCompatible_leviCivitaConnection (M := S2) (𝓡 2)
    have htor := torsion_leviCivitaConnection_eq_zero (M := S2) (𝓡 2)
    rw [hcov.isKillingField_iff_inner_self htor]
    refine ⟨hrot_cmd, fun p u ↦ ?_⟩
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)) ∞ u
    set ι : S2 → EuclideanSpace ℝ (Fin 3) := (↑)
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) -
        (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have h_eqL : (fun y ↦ mvfderiv (𝓡 2) ι y (rot y)) = L ∘ ι := by
      funext y
      rw [Function.comp_apply, hrot_amb]
      simp only [L, sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
    have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p :=
      (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
    have hmv : mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) ι y (rot y)) p (U p) =
        L (mvfderiv (𝓡 2) ι p (U p)) := by
      rw [h_eqL, L.mvfderiv_comp_apply hι]
    rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere
        (hU.mdifferentiable (by simp) p) (hrot_cmd.mdifferentiable (by simp) p), hmv]
    set v := mvfderiv (𝓡 2) ι p (U p)
    simp only [L, sub_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    ring
  have hR (p : S2) : (leviCivitaConnection (𝓡 2) S2).scalarCurvature p = 2 := by
    rw [scalarCurvature_sphere]
    norm_num
  have hS : IsYamabeSoliton (𝓡 2) 2 rot := by
    rw [isYamabeSoliton_iff]
    refine hkill.isConformalKillingFieldWith_zero.congr fun p ↦ ?_
    rw [hR p]; norm_num
  have hRicS : IsRicciSoliton (𝓡 2) rot 1 := by
    rw [isRicciSoliton_iff]
    refine ⟨hrot_cmd, fun p u v ↦ ?_⟩
    have hlie := (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1
      hkill.isConformalKillingFieldWith_zero).2 p u v
    simp only [Pi.zero_apply, mul_zero, zero_mul] at hlie
    have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two
      (M := S2) finrank_euclideanSpace_fin p u v
    rw [hR p] at hric
    linarith
  have hgeo : IsGeodesicVectorField (𝓡 2) rot :=
    hS.isGeodesicVectorField_of_finrank_eq_two (by rw [finrank_euclideanSpace_fin])
  have hne : rot ≠ 0 := by
    intro h
    let p : S2 := ⟨EuclideanSpace.single 1 1, by dsimp only [S2]; simp⟩
    have hp := congrArg (mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) p) (congrFun h p)
    rw [hrot_amb] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    have h0c := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) hp) 0
    simp [p] at h0c
  exact ⟨2, 1, rot, hS, hRicS, hne, hgeo, fun p u v ↦
    ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two
      (by rw [finrank_euclideanSpace_fin]) p u v⟩

/-- Non-vacuity witness on `(ℝ², cigarMetric)`: `cigarField` is a nonzero steady Ricci soliton
(`λ = 0`), `(-2 : ℝ) • cigarField` is a nonzero steady Yamabe soliton (`c = 0`), and both are
geodesic vector fields (`□ = 0`). -/
theorem exists_cigar_steady_ricci_and_yamabeSoliton :
    ∃ V : Π x : WithMetric cigarMetric, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V 0 ∧
        IsYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 ((-2 : ℝ) • V) ∧
        V ≠ 0 ∧ (-2 : ℝ) • V ≠ 0 ∧
        IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V ∧
        IsGeodesicVectorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • V) := by
  have hne : cigarField ≠ 0 := by
    intro h
    let x₁ : WithMetric cigarMetric :=
      WithMetric.toWithMetric cigarMetric (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hx := congrFun h x₁
    have hval := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₁) hx
    rw [cigarField_def, ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at hval
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hval) 0
    have hx1 : x₁.ofWithMetric = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl
    simp [hx1] at h0
  refine ⟨cigarField, isRicciSoliton_cigarField, isYamabeSoliton_neg_two_smul_cigarField,
    hne, fun h ↦ hne ?_, isGeodesicVectorField_cigarField,
    isGeodesicVectorField_neg_two_smul_cigarField⟩
  simpa [smul_smul] using congrArg (fun W ↦ (-(1 / 2 : ℝ)) • W) h

end IntendedDomainWitnesses

end Papers.arxiv_1803_05204

end
