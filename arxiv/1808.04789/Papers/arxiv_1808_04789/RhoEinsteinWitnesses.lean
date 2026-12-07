module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   "Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete
   Riemannian manifold", arXiv:1808.04789v2, https://arxiv.org/abs/1808.04789. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature
public import PaperLib.Geometry.Riemannian.GeodesicConvexFunction
public import PaperLib.Geometry.Riemannian.ObataRigidityExtra
public import Papers.arxiv_1808_04789.Definitions
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Papers.arxiv_1808_04789.RhoEinstein
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Sphere.Connected

/-!
# Non-Vacuity Witnesses for Section 4 (`RhoEinstein`)

Concrete intended-domain non-vacuity witnesses for the Section 4 theorems of `arXiv:1808.04789v2`
formalized in `Papers.arxiv_1808_04789.RhoEinstein`:

1. `unitTwoSphere_yano_conformal_witness` (`S²`): coordinate height `h(x) = x 0`,
   `σ = -h ≠ 0`, `X = ∇h`, witnessing Yano's Theorems 3 and 5 for `n = 2`.
2. `unitThreeSphere_yano_conformal_witness` (`S³`): same setup for `n = 3`.
3. `unitThreeSphere_expanding_convex_rhoEinstein_witness` (`S³`): `f = 0`, `ρ = 1`, `λ = -4 < 0`,
   `Scal = 6 > 0`, witnessing Proposition 8 in the `IsExpanding` case.
4. `euclideanThree_steady_convex_harmonic_rhoEinstein_witness` (`ℝ³`): non-constant linear
   potential `f(x) = x 0`, `ρ = 1`, `λ = 0`, `Scal = 0`, witnessing both Proposition 8 and
   Proposition 9 with non-constant `f`.

## Main declarations (in `Papers.arxiv_1808_04789`)

* `unitTwoSphere_yano_conformal_witness`
* `unitThreeSphere_yano_conformal_witness`
* `unitThreeSphere_expanding_convex_rhoEinstein_witness`
* `euclideanThree_steady_convex_harmonic_rhoEinstein_witness`

## Source correspondence

* `arXiv:1808.04789v2`, Section 4 (Theorems 3 and 5, Propositions 8 and 9).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1808_04789

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

section NonVacuityWitnesses

private theorem sphere_coordZero_conformal_setup {n : ℕ} :
    let h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) 0
    let σ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun x ↦ -h x
    let X : (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x :=
      mgradient (𝓡 n) h
    (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (leviCivitaConnection (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).scalarCurvature
          x =
        (leviCivitaConnection (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).scalarCurvature
          y) ∧
      IsConformalKillingFieldWith (𝓡 n) σ X ∧
      σ ≠ 0 ∧
      (∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x⦄,
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% U) → ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% V) →
          ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            lieDerivRicci (𝓡 n) X U V x = (2 * ((n : ℝ) - 1) * σ x) * ⟪U x, V x⟫_ℝ) := by
  intro h σ X
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hh_eq : h = L ∘ Subtype.val := rfl
  have hh_cd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h :=
    (L.contDiff (n := ∞)).contMDiff.comp contMDiff_coe_sphere
  have hhess (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u v : TangentSpace (𝓡 n) x) :
      hessian (𝓡 n) h x u v = σ x * ⟪u, v⟫_ℝ := by
    rw [hh_eq, TauCeti.hessian_comp_coe_sphere (n := n) (L.contDiff (n := 2)).contDiffAt]
    have hD2 : fderiv ℝ (fderiv ℝ L) (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [show (fderiv ℝ L : EuclideanSpace ℝ (Fin (n + 1)) → _) = fun _ ↦ L from
        funext fun _ ↦ L.fderiv, fderiv_const_apply]
    rw [hD2, zero_apply, zero_apply, zero_sub, L.fderiv]
    change -(⟪u, v⟫_ℝ * h x) = σ x * ⟪u, v⟫_ℝ
    dsimp only [σ]
    ring
  have hconf : IsConformalKillingFieldWith (𝓡 n) σ X :=
    (isConformalKillingFieldWith_mgradient_iff hh_cd).mpr hhess
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by
    have hp : σ p₀ = 0 := congrFun h0 p₀
    have hval : σ p₀ = -1 := by
      change -((p₀ : EuclideanSpace ℝ (Fin (n + 1))) 0) = -1
      simp [p₀, b]
    linarith
  have hscal : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (leviCivitaConnection (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).scalarCurvature
          x =
        (leviCivitaConnection (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).scalarCurvature
          y := fun x y ↦ by
    rw [TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) x,
      TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) y]
  have hL : ∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x⦄,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% U) → ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% V) →
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          lieDerivRicci (𝓡 n) X U V x = (2 * ((n : ℝ) - 1) * σ x) * ⟪U x, V x⟫_ℝ :=
    fun U V hU hV x ↦ by
      have hric : ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (u v : TangentSpace (𝓡 n) y),
          (leviCivitaConnection (𝓡 n)
            (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).ricciTensor y u v =
            ((n : ℝ) - 1) * ⟪u, v⟫_ℝ :=
        TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
      rw [lieDerivRicci_eq_smul_lieDerivMetric_of_ricciTensor_eq_smul (𝓡 n) hric
          hconf.contMDiff hU hV x,
        (isConformalKillingFieldWith_iff_lieDerivMetric_eq.mp hconf).2 x (U x) (V x)]
      ring
  exact ⟨hscal, hconf, hσ_ne, hL⟩

private theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_cast {k n₀ : ℕ}
    (hk : k = n₀) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (h : ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry I (𝓡 k) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) r hr)))) :
    ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry I (𝓡 n₀) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n₀ + 1))) (n := n₀) r hr))) := by
  subst hk
  exact h

/-- **Non-vacuity witness on `S²`**: with `h(x) = x 0`, `σ = -h ≠ 0`, and `X = ∇h`, the unit
two-sphere satisfies all hypotheses and conclusions of Yano's conformal theorems (Theorems 3 and
5). -/
theorem unitTwoSphere_yano_conformal_witness :
    let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
    let σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦ -h x
    let X : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x :=
      mgradient (𝓡 2) h
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).scalarCurvature x =
          (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).scalarCurvature
            y) ∧
      IsConformalKillingFieldWith (𝓡 2) σ X ∧
      σ ≠ 0 ∧
      (∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x⦄,
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% U) → ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) →
          ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            lieDerivRicci (𝓡 2) X U V x = (2 * σ x) * ⟪U x, V x⟫_ℝ) ∧
      ∫ x, σ x ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 ∧
      ∃ (r : ℝ) (hr : 0 < r),
        Nonempty (TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr))) := by
  intro h σ X
  obtain ⟨hscal, hconf, hσ_ne, hL⟩ := sphere_coordZero_conformal_setup (n := 2)
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hL2 : ∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x⦄,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% U) → ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) →
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          lieDerivRicci (𝓡 2) X U V x = (2 * σ x) * ⟪U x, V x⟫_ℝ := fun U V hU hV x ↦ by
    rw [hL hU hV x]
    change (2 * ((2 : ℝ) - 1) * σ x) * ⟪U x, V x⟫_ℝ = (2 * σ x) * ⟪U x, V x⟫_ℝ
    ring
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  have hint :
      ∫ x, σ x ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
    integral_conformalFactor_eq_zero_of_compactSpace (by omega) hconf
  have hisom := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq
    hdim hscal hconf hσ_ne hL2
  have hisom' : ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr))) :=
    exists_riemannianIsometry_sphereRoundMetricOfRadius_cast finrank_euclideanSpace_fin hisom
  exact ⟨hdim, hscal, hconf, hσ_ne, hL2, hint, hisom'⟩

/-- **Non-vacuity witness on `S³`**: with `h(x) = x 0`, `σ = -h ≠ 0`, and `X = ∇h`, the unit
three-sphere satisfies all hypotheses and conclusions of Yano's conformal theorems (Theorems 3
and 5) in dimension `n = 3`. -/
theorem unitThreeSphere_yano_conformal_witness :
    let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 4)) 0
    let σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun x ↦ -h x
    let X : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x :=
      mgradient (𝓡 3) h
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature x =
          (leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature
            y) ∧
      IsConformalKillingFieldWith (𝓡 3) σ X ∧
      σ ≠ 0 ∧
      (∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x⦄,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% U) → ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% V) →
          ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            lieDerivRicci (𝓡 3) X U V x = (4 * σ x) * ⟪U x, V x⟫_ℝ) ∧
      ∫ x, σ x ∂TauCeti.riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 ∧
      ∃ (r : ℝ) (hr : 0 < r),
        Nonempty (TauCeti.RiemannianIsometry (𝓡 3) (𝓡 3)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
            (E := EuclideanSpace ℝ (Fin 4)) (n := 3) r hr))) := by
  intro h σ X
  obtain ⟨hscal, hconf, hσ_ne, hL⟩ := sphere_coordZero_conformal_setup (n := 3)
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
  have hL3 : ∀ ⦃U V : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x⦄,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% U) → ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% V) →
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          lieDerivRicci (𝓡 3) X U V x = (4 * σ x) * ⟪U x, V x⟫_ℝ := fun U V hU hV x ↦ by
    rw [hL hU hV x]
    change (2 * ((3 : ℝ) - 1) * σ x) * ⟪U x, V x⟫_ℝ = (4 * σ x) * ⟪U x, V x⟫_ℝ
    ring
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  have hint :
      ∫ x, σ x ∂TauCeti.riemannianVolume (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 :=
    integral_conformalFactor_eq_zero_of_compactSpace (by omega) hconf
  have hisom := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq
    (by omega) hscal hconf hσ_ne hL3
  have hisom' : ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry (𝓡 3) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin 4)) (n := 3) r hr))) :=
    exists_riemannianIsometry_sphereRoundMetricOfRadius_cast finrank_euclideanSpace_fin hisom
  exact ⟨hdim, hscal, hconf, hσ_ne, hL3, hint, hisom'⟩

/-- **Non-vacuity witness on `S³` (`IsExpanding`)**: with `f = 0`, `ρ = 1`, `λ = -4 < 0`, the unit
three-sphere has `Scal = 6 > 0` and satisfies all hypotheses and conclusions of the scalar
curvature nonnegativity proposition (Proposition 8) in the expanding case. -/
theorem unitThreeSphere_expanding_convex_rhoEinstein_witness :
    IsGradientRhoEinsteinSoliton (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 1 (-4) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) 2 (0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) ∧
      IsExpanding (-4) ∧
      1 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * 1 ∧
      IsGeodesicallyConvex (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature x =
            6 ∧
          0 ≤ (leviCivitaConnection (𝓡 3)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature x := by
  have hscal (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (leviCivitaConnection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature x =
        6 := by
    rw [TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) x]
    norm_num
  have hsol : IsGradientRhoEinsteinSoliton (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 1 (-4) := by
    rw [isGradientRhoEinsteinSoliton_iff]
    refine ⟨one_ne_zero, fun x v w ↦ ?_⟩
    rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) x v w,
      hessian_zero, hscal x]
    ring
  have hrho : 1 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact ⟨hsol, contMDiff_const, isExpanding_iff.mpr (by norm_num), hrho,
    isGeodesicallyConvex_zero (𝓡 3) _, fun x ↦ ⟨hscal x, by rw [hscal x]; norm_num⟩⟩

/-- **Non-vacuity witness on `ℝ³` (`IsSteady` with non-constant `f`)**: with `f(x) = x 0`, `ρ = 1`,
`λ = 0`, `EuclideanSpace ℝ (Fin 3)` is a steady gradient `ρ`-Einstein soliton with non-constant
geodesically convex harmonic potential `f` and vanishing scalar curvature, witnessing both
Proposition 8 and Proposition 9. -/
theorem euclideanThree_steady_convex_harmonic_rhoEinstein_witness :
    let V := EuclideanSpace ℝ (Fin 3)
    let f : V → ℝ := fun x ↦ x 0
    (∃ x y : V, f x ≠ f y) ∧
      IsGradientRhoEinsteinSoliton 𝓘(ℝ, V) V f 1 0 ∧
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 f ∧
      IsSteady 0 ∧
      1 < (Module.finrank ℝ V : ℝ) * 1 ∧
      IsGeodesicallyConvex 𝓘(ℝ, V) V f ∧
      IsHarmonicFunction 𝓘(ℝ, V) V f ∧
      ∀ x : V, (leviCivitaConnection 𝓘(ℝ, V) V).scalarCurvature x = 0 := by
  intro V f
  let L : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hf_eq : f = L := rfl
  have hf_cd : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 f := hf_eq ▸ (L.contDiff (n := 2)).contMDiff
  have hhess (x : V) (v w : TangentSpace 𝓘(ℝ, V) x) : hessian 𝓘(ℝ, V) f x v w = 0 := by
    have hgrad : gradient f = fun _ : V ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      funext y
      refine ext_inner_right ℝ fun z ↦ ?_
      rw [inner_gradient_left, hf_eq, L.hasFDerivAt.fderiv, real_inner_comm]
      change z 0 = ⟪z, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hessian_eq_iteratedFDeriv_model_space (by rw [hgrad]; exact differentiableAt_const _)]
    have hD2 : iteratedFDeriv ℝ 2 f x = 0 := by
      have h1 : fderiv ℝ f = fun _ ↦ L := funext fun _ ↦ by rw [hf_eq, L.fderiv]
      ext m
      rw [iteratedFDeriv_two_apply, h1, fderiv_const_apply]
      simp
    rw [hD2]
    simp
  have hsol : IsGradientRhoEinsteinSoliton 𝓘(ℝ, V) V f 1 0 := by
    rw [isGradientRhoEinsteinSoliton_iff]
    refine ⟨one_ne_zero, fun x v w ↦ ?_⟩
    rw [ricciTensor_leviCivitaConnection_model_space, hhess x v w,
      scalarCurvature_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, add_zero, mul_zero, zero_mul]
  have hconv : IsGeodesicallyConvex 𝓘(ℝ, V) V f :=
    isGeodesicallyConvex_of_hessian_self_nonneg hf_cd fun x v ↦ by rw [hhess x v v]
  have hharm : IsHarmonicFunction 𝓘(ℝ, V) V f := by
    rw [isHarmonicFunction_iff]
    refine ⟨hf_cd, fun x ↦ ?_⟩
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, V) f x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, V) x))]
    exact Finset.sum_eq_zero fun i _ ↦ hhess x _ _
  have hrho : 1 < (Module.finrank ℝ V : ℝ) * 1 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hnc : ∃ x y : V, f x ≠ f y := ⟨0, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [f]⟩
  exact ⟨hnc, hsol, hf_cd, isSteady_iff.mpr rfl, hrho, hconv, hharm,
    fun x ↦ scalarCurvature_leviCivitaConnection_model_space x⟩

end NonVacuityWitnesses

end Papers.arxiv_1808_04789

end
