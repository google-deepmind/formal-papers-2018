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

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Soliton Equations, Differential Operators, and Hodge–de Rham Potentials

Foundational definitions and calculus identities from Sections 1–3 of Absos Ali Shaikh and
Chandan Kumar Mondal, *Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton
in a complete Riemannian manifold* (`arXiv:1808.04789v2`), built directly on canonical carriers
(`TauCeti.Manifold.lieDerivMetric`, `TauCeti.Manifold.lieDerivRicci`,
`TauCeti.Manifold.IsRicciSoliton`, `TauCeti.Manifold.IsGradientRicciSoliton`, and
`TauCeti.Manifold.IsGeodesicallyConvex`).

## Main declarations

* `Papers.arxiv_1808_04789.lieDerivMetric_mgradient_eq_two_mul_hessian_of_two`,
  `Papers.arxiv_1808_04789.hasDerivAt_inner_curveVelocity_eq_half_lieDerivMetric`,
  `Papers.arxiv_1808_04789.lieDerivRicci_eq_smul_lieDerivMetric_of_ricciTensor_eq_smul`:
  `C²` gradient Lie derivative bridge, geodesic velocity derivative identity, and Einstein
  simplification of `TauCeti.Manifold.lieDerivRicci`.
* `Papers.arxiv_1808_04789.IsAlmostRicciSoliton`,
  `Papers.arxiv_1808_04789.IsGeneralizedQuasiEinstein`,
  `Papers.arxiv_1808_04789.IsAlmostEtaRicciSoliton`,
  `Papers.arxiv_1808_04789.IsGradientAlmostEtaRicciSoliton`,
  `Papers.arxiv_1808_04789.IsGradientEinsteinSoliton`,
  `Papers.arxiv_1808_04789.IsGradientRhoEinsteinSoliton`,
  `Papers.arxiv_1808_04789.IsExpanding`, `Papers.arxiv_1808_04789.IsSteady`,
  `Papers.arxiv_1808_04789.IsShrinking`:
  soliton equations and classifications from Section 1 (`Eq. (3)`, `Eq. (4)`,
  Definitions 1.1–1.3), complementing `TauCeti.Manifold.IsRicciSoliton` (`Eq. (1)`) and
  `TauCeti.Manifold.IsGradientRicciSoliton` (`Eq. (2)`).
* `Papers.arxiv_1808_04789.IsHarmonicFunction`,
  `Papers.arxiv_1808_04789.IsSubharmonicFunction`,
  `Papers.arxiv_1808_04789.IsSuperharmonicFunction`,
  `Papers.arxiv_1808_04789.IsHodgeDeRhamDecomposition`:
  harmonic/subharmonic/superharmonic functions (Definition 2.1) and Hodge–de Rham vector field
  decomposition `X = ∇h + Y` with `div Y = 0` (Section 3).
* `Papers.arxiv_1808_04789.gaussianShrinkingRicciSoliton_euclideanThree`:
  non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* `arXiv:1808.04789v2`:
  * Section 1 (`Eqs. (1)–(4)`, Definitions 1.1–1.3):
    `TauCeti.Manifold.IsRicciSoliton`, `TauCeti.Manifold.IsGradientRicciSoliton`,
    `IsAlmostRicciSoliton`, `IsGeneralizedQuasiEinstein`, `IsAlmostEtaRicciSoliton`,
    `IsGradientAlmostEtaRicciSoliton`, `IsGradientEinsteinSoliton`,
    `IsGradientRhoEinsteinSoliton`, `IsExpanding`, `IsSteady`, `IsShrinking`.
  * Section 2 (Preliminaries, Definition 2.1): `TauCeti.Manifold.lieDerivMetric`,
    `IsHarmonicFunction`, `IsSubharmonicFunction`, `IsSuperharmonicFunction`.
  * Section 3 (Hodge–de Rham potential): `IsHodgeDeRhamDecomposition`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for compiled source discrepancies (including
Definition 2.2's tangent-vector argument typo formalized in
`Papers.arxiv_1808_04789.ErrataCounterexamples`).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1808_04789

section MetricAndRicciLieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a `C²` function `f`, `(ℒ_{∇f} g)(v, w) = 2 Hess f(v, w)`. -/
theorem lieDerivMetric_mgradient_eq_two_mul_hessian_of_two {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) (v w : TangentSpace I x) :
    lieDerivMetric I (mgradient I f) x v w = 2 * hessian I f x v w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [lieDerivMetric_apply, ← hessian_def, real_inner_comm, ← hessian_def,
    hessian_symm x (hf x) w v]
  ring

/-- Along a smooth all-time geodesic `γ : ℝ → M`, the derivative of `⟪X(γ(t)), γ'(t)⟫` equals
`(1 / 2) (ℒ_X g)(γ'(t), γ'(t))`. -/
theorem hasDerivAt_inner_curveVelocity_eq_half_lieDerivMetric
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ univ) (t : ℝ) :
    HasDerivAt (fun s ↦ ⟪X (γ s), curveVelocity I γ s⟫_ℝ)
      ((1 / 2 : ℝ) * lieDerivMetric I X (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t := hγ.contMDiffOn.contMDiffAt Filter.univ_mem
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_c2.mdifferentiableAt (by simp)
  have hX_md : MDiffAt (T% X) (γ t) := (hX (γ t)).mdifferentiableAt (by simp)
  have hX_along : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s ↦ TotalSpace.mk' E (γ s) (X (γ s))) t := hX_md.comp t hγ_md
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hderiv := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    (γ := γ) hγ_md (differentiableAt_sectionCoord γ (fun s ↦ X (γ s)) hX_along hbase)
    (differentiableAt_sectionCoord_curveVelocity γ hγ.contMDiffOn isOpen_univ (mem_univ t))
  have hDX : alongCurve (leviCivitaConnection I M) γ (fun s ↦ X (γ s)) t =
      (leviCivitaConnection I M) X (γ t) (curveVelocity I γ t) := by
    rw [← alongCurveWithin_univ, ← curveVelocityWithin_univ]
    exact alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ X
      uniqueDiffWithinAt_univ hγ_md.mdifferentiableWithinAt hX_md
  have hDV : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← alongCurveWithin_univ, ← curveVelocityWithin_univ, ← accelerationWithin_def]
    exact hγ.accelerationWithin_eq_zero t (mem_univ t)
  rw [hDX, hDV, inner_zero_right, add_zero] at hderiv
  have hhalf : ⟪(leviCivitaConnection I M) X (γ t) (curveVelocity I γ t),
      curveVelocity I γ t⟫_ℝ =
      (1 / 2 : ℝ) * lieDerivMetric I X (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t) := by
    rw [lieDerivMetric_apply, real_inner_comm (curveVelocity I γ t)]
    ring
  rwa [hhalf] at hderiv

/-- If `Ric = c g` identically on `M` for a constant `c : ℝ`, then `ℒ_X Ric = c ℒ_X g` for
smooth vector fields `X, U, V`. -/
theorem lieDerivRicci_eq_smul_lieDerivMetric_of_ricciTensor_eq_smul
    [T2Space M] {c : ℝ}
    (hRic : ∀ (y : M) (u₁ u₂ : TangentSpace I y),
      (leviCivitaConnection I M).ricciTensor y u₁ u₂ = c * ⟪u₁, u₂⟫_ℝ)
    {X U V : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    lieDerivRicci I X U V x = c * lieDerivMetric I X x (U x) (V x) := by
  have hfun : (fun y ↦ (leviCivitaConnection I M).ricciTensor y (U y) (V y)) =
      fun y ↦ c * ⟪U y, V y⟫_ℝ := funext fun y ↦ hRic y (U y) (V y)
  have hUV_cd : CMDiff ∞ fun y ↦ ⟪U y, V y⟫_ℝ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) hU hV
  have hUV_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪U y, V y⟫_ℝ) x :=
    (hUV_cd x).mdifferentiableAt (by simp)
  have hd : mvfderiv I (fun y ↦ c * ⟪U y, V y⟫_ℝ) x (X x) =
      c * mvfderiv I (fun y ↦ ⟪U y, V y⟫_ℝ) x (X x) := by
    rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := c)) hUV_md, mvfderiv_const, smul_zero,
      add_zero]
    simp only [smul_apply, smul_eq_mul]
  rw [lieDerivRicci_def, hfun, hd, hRic, hRic, lieDerivMetric_eq_mvfderiv_inner hX hU hV x]
  ring

end MetricAndRicciLieDerivative

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An **almost Ricci soliton** (Section 1): `Ric + (1 / 2) ℒ_X g = λ g` for a scalar function
`λ : M → ℝ`. -/
def IsAlmostRicciSoliton (X : (x : M) → TangentSpace I x) (lam : M → ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w +
      (1 / 2 : ℝ) * lieDerivMetric I X x v w = lam x * ⟪v, w⟫_ℝ

/-- Definitional unfolding of `IsAlmostRicciSoliton`. -/
theorem isAlmostRicciSoliton_def (X : (x : M) → TangentSpace I x) (lam : M → ℝ) :
    IsAlmostRicciSoliton I M X lam =
      (∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w +
          (1 / 2 : ℝ) * lieDerivMetric I X x v w = lam x * ⟪v, w⟫_ℝ) := by
  rw [IsAlmostRicciSoliton]

@[simp, grind =]
theorem isAlmostRicciSoliton_iff {X : (x : M) → TangentSpace I x} {lam : M → ℝ} :
    IsAlmostRicciSoliton I M X lam ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w +
          (1 / 2 : ℝ) * lieDerivMetric I X x v w = lam x * ⟪v, w⟫_ℝ := by
  rw [IsAlmostRicciSoliton]

/-- A **generalized quasi-Einstein manifold** (Section 1, Catino):
`Ric + Hess f = λ g + μ df ⊗ df` in dimension `n ≥ 2`. -/
def IsGeneralizedQuasiEinstein (f lam mu : M → ℝ) : Prop :=
  2 ≤ Module.finrank ℝ E ∧
    ∀ (x : M) (v w : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
        lam x * ⟪v, w⟫_ℝ + mu x * (mvfderiv I f x v * mvfderiv I f x w)

/-- Definitional unfolding of `IsGeneralizedQuasiEinstein`. -/
theorem isGeneralizedQuasiEinstein_def (f lam mu : M → ℝ) :
    IsGeneralizedQuasiEinstein I M f lam mu =
      (2 ≤ Module.finrank ℝ E ∧
        ∀ (x : M) (v w : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
            lam x * ⟪v, w⟫_ℝ + mu x * (mvfderiv I f x v * mvfderiv I f x w)) := by
  rw [IsGeneralizedQuasiEinstein]

@[simp, grind =]
theorem isGeneralizedQuasiEinstein_iff {f lam mu : M → ℝ} :
    IsGeneralizedQuasiEinstein I M f lam mu ↔
      2 ≤ Module.finrank ℝ E ∧
        ∀ (x : M) (v w : TangentSpace I x),
          (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
            lam x * ⟪v, w⟫_ℝ + mu x * (mvfderiv I f x v * mvfderiv I f x w) := by
  rw [IsGeneralizedQuasiEinstein]

/-- An **almost `η`-Ricci soliton** (Definition 1.1, Eq. (3)):
`Ric + (1 / 2) ℒ_X g = λ g + μ (η ⊗ η)`, where `λ, μ : M → ℝ` and `η` is a 1-form on `M`. -/
def IsAlmostEtaRicciSoliton (X : (x : M) → TangentSpace I x) (lam mu : M → ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w +
      (1 / 2 : ℝ) * lieDerivMetric I X x v w =
      lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w)

/-- Definitional unfolding of `IsAlmostEtaRicciSoliton`. -/
theorem isAlmostEtaRicciSoliton_def (X : (x : M) → TangentSpace I x) (lam mu : M → ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsAlmostEtaRicciSoliton I M X lam mu eta =
      (∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w +
          (1 / 2 : ℝ) * lieDerivMetric I X x v w =
          lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w)) := by
  rw [IsAlmostEtaRicciSoliton]

@[simp, grind =]
theorem isAlmostEtaRicciSoliton_iff {X : (x : M) → TangentSpace I x} {lam mu : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsAlmostEtaRicciSoliton I M X lam mu eta ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w +
          (1 / 2 : ℝ) * lieDerivMetric I X x v w =
          lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w) := by
  rw [IsAlmostEtaRicciSoliton]

/-- Bridge from canonical `TauCeti.Manifold.IsRicciSoliton` (Eq. (1)) to
`IsAlmostRicciSoliton`. -/
theorem isRicciSoliton_iff_contMDiff_and_isAlmostRicciSoliton
    {X : (x : M) → TangentSpace I x} {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I X lam ↔
      CMDiff ∞ (T% X) ∧ IsAlmostRicciSoliton I M X (fun _ ↦ lam) := by
  rw [TauCeti.Manifold.isRicciSoliton_iff, isAlmostRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x v w ↦ ?_
  rw [add_comm]

/-- Specialization of `IsAlmostEtaRicciSoliton` with `μ = 0` recovers `IsAlmostRicciSoliton`. -/
theorem isAlmostEtaRicciSoliton_zero_iff {X : (x : M) → TangentSpace I x} {lam : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsAlmostEtaRicciSoliton I M X lam (fun _ ↦ 0) eta ↔
      IsAlmostRicciSoliton I M X lam := by
  simp

/-- A **gradient almost `η`-Ricci soliton** (Eq. (4), Section 1):
`Ric + Hess f = λ g + μ (η ⊗ η)`. -/
def IsGradientAlmostEtaRicciSoliton (f : M → ℝ) (lam mu : M → ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
      lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w)

/-- Definitional unfolding of `IsGradientAlmostEtaRicciSoliton`. -/
theorem isGradientAlmostEtaRicciSoliton_def (f : M → ℝ) (lam mu : M → ℝ)
    (eta : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsGradientAlmostEtaRicciSoliton I M f lam mu eta =
      (∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
          lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w)) := by
  rw [IsGradientAlmostEtaRicciSoliton]

@[simp, grind =]
theorem isGradientAlmostEtaRicciSoliton_iff {f : M → ℝ} {lam mu : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsGradientAlmostEtaRicciSoliton I M f lam mu eta ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
          lam x * ⟪v, w⟫_ℝ + mu x * (eta x v * eta x w) := by
  rw [IsGradientAlmostEtaRicciSoliton]

/-- Bridge from canonical `TauCeti.Manifold.IsGradientRicciSoliton` (Eq. (2)) to
`IsGradientAlmostEtaRicciSoliton` with `μ = 0`. -/
theorem isGradientRicciSoliton_iff_contMDiff_and_isGradientAlmostEtaRicciSoliton
    {f : M → ℝ} {lam : ℝ} :
    TauCeti.Manifold.IsGradientRicciSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsGradientAlmostEtaRicciSoliton I M f (fun _ ↦ lam) (fun _ ↦ 0) (fun _ ↦ 0) := by
  simp [TauCeti.Manifold.isGradientRicciSoliton_iff, isGradientAlmostEtaRicciSoliton_iff]

/-- Every `C²` gradient almost `η`-Ricci soliton with potential `f` is an almost `η`-Ricci soliton
with vector field `X = ∇f`. -/
theorem IsGradientAlmostEtaRicciSoliton.isAlmostEtaRicciSoliton {f : M → ℝ}
    {lam mu : M → ℝ} {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsGradientAlmostEtaRicciSoliton I M f lam mu eta) (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    IsAlmostEtaRicciSoliton I M (mgradient I f) lam mu eta := by
  intro x v w
  rw [lieDerivMetric_mgradient_eq_two_mul_hessian_of_two I hf x v w]
  have h1 := h x v w
  linarith

/-- A **gradient Einstein soliton** (Definition 1.2):
`Ric - (1 / 2) R g + Hess f = λ g` for a function `f : M → ℝ` and constant `λ : ℝ`. -/
def IsGradientEinsteinSoliton (f : M → ℝ) (lam : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w -
      (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ +
      hessian I f x v w = lam * ⟪v, w⟫_ℝ

/-- Definitional unfolding of `IsGradientEinsteinSoliton`. -/
theorem isGradientEinsteinSoliton_def (f : M → ℝ) (lam : ℝ) :
    IsGradientEinsteinSoliton I M f lam =
      (∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w -
          (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ +
          hessian I f x v w = lam * ⟪v, w⟫_ℝ) := by
  rw [IsGradientEinsteinSoliton]

@[simp, grind =]
theorem isGradientEinsteinSoliton_iff {f : M → ℝ} {lam : ℝ} :
    IsGradientEinsteinSoliton I M f lam ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w -
          (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ +
          hessian I f x v w = lam * ⟪v, w⟫_ℝ := by
  rw [IsGradientEinsteinSoliton]

/-- A **gradient `ρ`-Einstein soliton** (Definition 1.3):
`Ric + Hess f = λ g + ρ R g` for a nonzero real constant `ρ ≠ 0`, potential `f : M → ℝ`, and
constant `λ : ℝ`. -/
def IsGradientRhoEinsteinSoliton (f : M → ℝ) (rho lam : ℝ) : Prop :=
  rho ≠ 0 ∧ ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
      lam * ⟪v, w⟫_ℝ + rho * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ

/-- Definitional unfolding of `IsGradientRhoEinsteinSoliton`. -/
theorem isGradientRhoEinsteinSoliton_def (f : M → ℝ) (rho lam : ℝ) :
    IsGradientRhoEinsteinSoliton I M f rho lam =
      (rho ≠ 0 ∧ ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
          lam * ⟪v, w⟫_ℝ + rho * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ) := by
  rw [IsGradientRhoEinsteinSoliton]

@[simp, grind =]
theorem isGradientRhoEinsteinSoliton_iff {f : M → ℝ} {rho lam : ℝ} :
    IsGradientRhoEinsteinSoliton I M f rho lam ↔
      rho ≠ 0 ∧ ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w =
          lam * ⟪v, w⟫_ℝ + rho * (leviCivitaConnection I M).scalarCurvature x * ⟪v, w⟫_ℝ := by
  rw [IsGradientRhoEinsteinSoliton]

/-- A gradient Einstein soliton is a gradient `ρ`-Einstein soliton with `ρ = 1 / 2`. -/
theorem isGradientEinsteinSoliton_iff_isGradientRhoEinsteinSoliton_half
    {f : M → ℝ} {lam : ℝ} :
    IsGradientEinsteinSoliton I M f lam ↔ IsGradientRhoEinsteinSoliton I M f (1 / 2) lam := by
  rw [isGradientEinsteinSoliton_iff, isGradientRhoEinsteinSoliton_iff]
  refine ⟨fun h ↦ ⟨by norm_num, fun x v w ↦ by linarith [h x v w]⟩,
    fun ⟨_, h⟩ x v w ↦ by linarith [h x v w]⟩

/-- A gradient `ρ`-Einstein soliton with constant `λ` is **expanding** when `λ < 0`
(Definition 1.3). -/
def IsExpanding (lam : ℝ) : Prop := lam < 0

/-- Definitional unfolding of `IsExpanding`. -/
theorem isExpanding_def (lam : ℝ) : IsExpanding lam = (lam < 0) := by
  rw [IsExpanding]

@[simp, grind =]
theorem isExpanding_iff {lam : ℝ} : IsExpanding lam ↔ lam < 0 := by
  rw [IsExpanding]

/-- A gradient `ρ`-Einstein soliton with constant `λ` is **steady** when `λ = 0`
(Definition 1.3). -/
def IsSteady (lam : ℝ) : Prop := lam = 0

/-- Definitional unfolding of `IsSteady`. -/
theorem isSteady_def (lam : ℝ) : IsSteady lam = (lam = 0) := by
  rw [IsSteady]

@[simp, grind =]
theorem isSteady_iff {lam : ℝ} : IsSteady lam ↔ lam = 0 := by
  rw [IsSteady]

/-- A gradient `ρ`-Einstein soliton with constant `λ` is **shrinking** when `0 < λ`
(Definition 1.3). -/
def IsShrinking (lam : ℝ) : Prop := 0 < lam

/-- Definitional unfolding of `IsShrinking`. -/
theorem isShrinking_def (lam : ℝ) : IsShrinking lam = (0 < lam) := by
  rw [IsShrinking]

@[simp, grind =]
theorem isShrinking_iff {lam : ℝ} : IsShrinking lam ↔ 0 < lam := by
  rw [IsShrinking]

/-- Every soliton constant `λ : ℝ` is expanding (`λ < 0`), steady (`λ = 0`), or shrinking
(`0 < λ`). -/
theorem isExpanding_or_isSteady_or_isShrinking (lam : ℝ) :
    IsExpanding lam ∨ IsSteady lam ∨ IsShrinking lam := by
  rcases lt_trichotomy lam 0 with hlt | heq | hgt
  · exact Or.inl (isExpanding_iff.mpr hlt)
  · exact Or.inr (Or.inl (isSteady_iff.mpr heq))
  · exact Or.inr (Or.inr (isShrinking_iff.mpr hgt))

end SolitonDefinitions

section FunctionAndHodgeDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A `C²` function `u : M → ℝ` is **harmonic** if `Δu = 0` everywhere (Definition 2.1). -/
def IsHarmonicFunction (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0

/-- Definitional unfolding of `IsHarmonicFunction`. -/
theorem isHarmonicFunction_def (u : M → ℝ) :
    IsHarmonicFunction I M u = (ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0) := by
  rw [IsHarmonicFunction]

@[simp, grind =]
theorem isHarmonicFunction_iff {u : M → ℝ} :
    IsHarmonicFunction I M u ↔ ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x = 0 := by
  rw [IsHarmonicFunction]

/-- A `C²` function `u : M → ℝ` is **subharmonic** if `Δu ≥ 0` everywhere (Definition 2.1). -/
def IsSubharmonicFunction (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, 0 ≤ laplaceBeltrami I u x

/-- Definitional unfolding of `IsSubharmonicFunction`. -/
theorem isSubharmonicFunction_def (u : M → ℝ) :
    IsSubharmonicFunction I M u =
      (ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, 0 ≤ laplaceBeltrami I u x) := by
  rw [IsSubharmonicFunction]

@[simp, grind =]
theorem isSubharmonicFunction_iff {u : M → ℝ} :
    IsSubharmonicFunction I M u ↔
      ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, 0 ≤ laplaceBeltrami I u x := by
  rw [IsSubharmonicFunction]

/-- A `C²` function `u : M → ℝ` is **superharmonic** if `Δu ≤ 0` everywhere (Definition 2.1). -/
def IsSuperharmonicFunction (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x ≤ 0

/-- Definitional unfolding of `IsSuperharmonicFunction`. -/
theorem isSuperharmonicFunction_def (u : M → ℝ) :
    IsSuperharmonicFunction I M u =
      (ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x ≤ 0) := by
  rw [IsSuperharmonicFunction]

@[simp, grind =]
theorem isSuperharmonicFunction_iff {u : M → ℝ} :
    IsSuperharmonicFunction I M u ↔
      ContMDiff I 𝓘(ℝ) 2 u ∧ ∀ x : M, laplaceBeltrami I u x ≤ 0 := by
  rw [IsSuperharmonicFunction]

/-- A **Hodge–de Rham decomposition** `X = ∇h + Y` with `div Y = 0` and Hodge–de Rham potential `h`
(Section 3). -/
def IsHodgeDeRhamDecomposition (X : (x : M) → TangentSpace I x)
    (h : M → ℝ) (Y : (x : M) → TangentSpace I x) : Prop :=
  X = mgradient I h + Y ∧ ∀ x : M, divergence I Y x = 0

/-- Definitional unfolding of `IsHodgeDeRhamDecomposition`. -/
theorem isHodgeDeRhamDecomposition_def (X : (x : M) → TangentSpace I x)
    (h : M → ℝ) (Y : (x : M) → TangentSpace I x) :
    IsHodgeDeRhamDecomposition I M X h Y =
      (X = mgradient I h + Y ∧ ∀ x : M, divergence I Y x = 0) := by
  rw [IsHodgeDeRhamDecomposition]

@[simp, grind =]
theorem isHodgeDeRhamDecomposition_iff {X : (x : M) → TangentSpace I x}
    {h : M → ℝ} {Y : (x : M) → TangentSpace I x} :
    IsHodgeDeRhamDecomposition I M X h Y ↔
      X = mgradient I h + Y ∧ ∀ x : M, divergence I Y x = 0 := by
  rw [IsHodgeDeRhamDecomposition]

end FunctionAndHodgeDefinitions

section NonVacuityWitness

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`**: the Gaussian shrinking potential
`f(x) = (1 / 4) ‖x‖²` satisfies `Ric + Hess f = (1 / 2) g` (so `f` is a shrinking gradient Ricci
soliton, a shrinking gradient almost `η`-Ricci soliton with `η = 0`, `λ = 1/2`, `μ = 0`, and a
generalized quasi-Einstein manifold), while `f = 0` with `ρ = 1`, `λ = 0` is a steady gradient
`ρ`-Einstein soliton. -/
theorem gaussianShrinkingRicciSoliton_euclideanThree :
    let V := EuclideanSpace ℝ (Fin 3)
    let f : V → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
    TauCeti.Manifold.IsGradientRicciSoliton 𝓘(ℝ, V) f (1 / 2) ∧
      IsGradientAlmostEtaRicciSoliton 𝓘(ℝ, V) V f (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsGeneralizedQuasiEinstein 𝓘(ℝ, V) V f (fun _ ↦ 1 / 2) (fun _ ↦ 0) ∧
      IsGradientRhoEinsteinSoliton 𝓘(ℝ, V) V 0 1 0 ∧
      IsShrinking (1 / 2) ∧ IsSteady 0 := by
  intro V f
  have hf_eq : f = fun x : V ↦ ((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2 := by
    ext x
    norm_num [f]
  have hgrs : TauCeti.Manifold.IsGradientRicciSoliton 𝓘(ℝ, V) f (1 / 2) := by
    rw [hf_eq]
    exact TauCeti.Manifold.isGradientRicciSoliton_gaussian_euclideanSpace 3 (1 / 2)
  have hpt : ∀ (x : V) (v w : TangentSpace 𝓘(ℝ, V) x),
      (leviCivitaConnection 𝓘(ℝ, V) V).ricciTensor x v w + hessian 𝓘(ℝ, V) f x v w =
        (1 / 2 : ℝ) * ⟪v, w⟫_ℝ := fun x v w ↦ by
    have h := hgrs.bakryEmeryRicci_eq x v w
    rwa [bakryEmeryRicci_apply] at h
  refine ⟨hgrs, ?_, ⟨by rw [finrank_euclideanSpace_fin]; norm_num, ?_⟩, ⟨one_ne_zero, ?_⟩, ?_,
    rfl⟩
  · intro x v w
    simpa using hpt x v w
  · intro x v w
    simpa using hpt x v w
  · intro x v w
    rw [ricciTensor_leviCivitaConnection_model_space, hessian_zero, scalarCurvature_apply,
      ricciTensor_leviCivitaConnection_model_space]
    simp
  · rw [isShrinking_iff]
    norm_num

end NonVacuityWitness

end Papers.arxiv_1808_04789

end
