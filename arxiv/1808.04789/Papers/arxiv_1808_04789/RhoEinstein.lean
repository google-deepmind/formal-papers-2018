module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   "Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete
   Riemannian manifold", arXiv:1808.04789v1, https://arxiv.org/abs/1808.04789. Original paper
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

import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gradient $\rho$-Einstein Solitons and Conformal Rigidity

Formalizes Section 4 of Absos Ali Shaikh and Chandan Kumar Mondal, *Some results on
$\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete Riemannian manifold*
(`arXiv:1808.04789v1`):

1. **Conformal factor integral vanishing** (`integral_conformalFactor_eq_zero_of_compactSpace`,
   Theorem 5): on a compact boundaryless Riemannian manifold of positive dimension, the
   conformal factor $\sigma$ of any conformal Killing vector field integrates to zero.
2. **Yano's conformal sphere theorem**
   (`exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq`, Theorem 3):
   a compact connected boundaryless Riemannian manifold (`n ≥ 2`) of constant scalar curvature
   admitting a non-trivial conformal Killing vector field (`σ ≠ 0`) with $\mathcal{L}_X \mathrm{Ric}
   = \alpha g$ is globally smoothly isometric to a round sphere.
3. **Compact gradient $\rho$-Einstein solitons with conformal gradient**
   (`exists_isometry_sphereRoundMetricOfRadius_of_isGradientRhoEinsteinSoliton`,
   Theorem 4, and `conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton`): on a compact
   connected boundaryless manifold of dimension `n ≥ 3`, if `∇f` is conformal with factor `σ`,
   Schur's lemma forces `Ric = c g`, constant scalar curvature, and `σ = 0`; the repaired
   Theorem 6 (`not_isExpanding_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`,
   `isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`) and
   Proposition 10 (`rho_gt_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`) follow.
4. **Laplacian identity and scalar curvature bounds**
   (`laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton`, Lemma 7 / `Eq. (10)`;
   `scalarCurvature_nonneg_of_isGradientRhoEinsteinSoliton_of_isGeodesicallyConvex`,
   Proposition 8; and
   `scalarCurvature_eq_zero_of_isGradientRhoEinsteinSoliton_of_isHarmonicFunction`,
   Proposition 9):
   $\Delta f = -(1 - n\rho) R + n\lambda$, nonnegative scalar curvature for expanding/steady
   geodesically convex potentials with $n\rho > 1$, and vanishing scalar curvature for steady
   harmonic potentials with $n\rho > 1$.

Concrete non-vacuity witnesses on $S^2$, $S^3$, and $\mathbb{R}^3$ live in
`Papers.arxiv_1808_04789.RhoEinsteinWitnesses`.

## Main declarations (in `Papers.arxiv_1808_04789`)

* `integral_conformalFactor_eq_zero_of_compactSpace`
* `ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_eq_two`
* `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq`
* `exists_isometry_sphereRoundMetricOfRadius_of_isGradientRhoEinsteinSoliton`
* `conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton`
* `isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`
* `not_isExpanding_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`
* `rho_gt_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`
* `laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton`
* `scalarCurvature_nonneg_of_isGradientRhoEinsteinSoliton_of_isGeodesicallyConvex`
* `scalarCurvature_eq_zero_of_isGradientRhoEinsteinSoliton_of_isHarmonicFunction`

## Source correspondence

* `arXiv:1808.04789v1`, Section 4:
  * Theorem 3: `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq`.
  * Theorem 4: `exists_isometry_sphereRoundMetricOfRadius_of_isGradientRhoEinsteinSoliton`.
  * Theorem 5: `integral_conformalFactor_eq_zero_of_compactSpace`.
  * Theorem 6 (repaired with non-triviality `σ ≠ 0`):
    `not_isExpanding_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`,
    `isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`.
  * Lemma 7 (`Eq. (10)`): `laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton`.
  * Proposition 8:
    `scalarCurvature_nonneg_of_isGradientRhoEinsteinSoliton_of_isGeodesicallyConvex`.
  * Proposition 9:
    `scalarCurvature_eq_zero_of_isGradientRhoEinsteinSoliton_of_isHarmonicFunction`.
  * Proposition 10: `rho_gt_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 3) regarding Theorem 6 (which omits non-triviality
`σ ≠ 0` of the conformal vector field) and note that in dimension `n ≥ 3`,
`conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton` shows `σ = 0` on compact connected
boundaryless gradient `ρ`-Einstein solitons.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1808_04789

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

section ConformalIntegralAndYano

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Yano's conformal factor integral vanishing (Theorem 5)**: on a compact boundaryless
Riemannian manifold of positive dimension, the conformal factor `σ` of any conformal Killing vector
field `X` has zero Riemannian volume integral (`∫ x, σ x ∂riemannianVolume I M = 0`). -/
theorem integral_conformalFactor_eq_zero_of_compactSpace [I.Boundaryless] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) {σ : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hX : IsConformalKillingFieldWith I σ X) :
    ∫ x, σ x ∂TauCeti.riemannianVolume I M = 0 := by
  have hXc : HasCompactSupport (β := E) X :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hdiv0 : ∫ x, divergence I X x ∂TauCeti.riemannianVolume I M = 0 :=
    integral_divergence_eq_zero (hX.contMDiff.of_le (by simp)) hXc
  have hfun : (fun x ↦ divergence I X x) = fun x ↦ (Module.finrank ℝ E : ℝ) * σ x :=
    funext hX.divergence_eq
  rw [hfun, integral_const_mul] at hdiv0
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  exact (mul_eq_zero.mp hdiv0).resolve_left hn

/-- On a smooth Riemannian surface (`Module.finrank ℝ E = 2`), the Ricci tensor satisfies
`Ric(u, v) = (Scal / 2) * ⟪u, v⟫` everywhere. -/
theorem ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2) * ⟪u, v⟫_ℝ := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hx : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hcurv := cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov hx
  have hric := cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x
    (cov.scalarCurvature x / 2) hcurv
  have hval := congrArg (fun B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ ↦ B u v) hric
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hx] at hval
  linarith

private theorem conformalFactor_eq_zero_of_const_of_compactSpace
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) {σ : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hX : IsConformalKillingFieldWith I σ X) (hconst : ∀ x y : M, σ x = σ y) :
    σ = 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hint := integral_conformalFactor_eq_zero_of_compactSpace hdim hX
  have hfun : σ = fun _ ↦ σ x₀ := funext fun x ↦ hconst x x₀
  rw [hfun, integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def] at hint
  have hvol : 0 < TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_pos
  have hσ0 : σ x₀ = 0 := (mul_eq_zero.mp hint).resolve_left hvol.ne'
  ext x
  rw [hconst x x₀, hσ0, Pi.zero_apply]

/-- **Yano's conformal sphere rigidity theorem (Theorem 3)**: if `(M, g)` is a compact
connected boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) of constant scalar curvature
admitting a non-trivial conformal Killing vector field `X` with conformal factor `σ ≠ 0` such that
`ℒ_X Ric = α g`, then `(M, g)` is globally smoothly isometric to a round `n`-sphere. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hscal : ∀ x y : M,
      (leviCivitaConnection I M).scalarCurvature x =
        (leviCivitaConnection I M).scalarCurvature y)
    {σ : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hX : IsConformalKillingFieldWith I σ X) (hσ_ne : σ ≠ 0) {α : M → ℝ}
    (hL : ∀ ⦃U V : (x : M) → TangentSpace I x⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ x : M,
        lieDerivRicci I X U V x = α x * ⟪U x, V x⟫_ℝ) :
    ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
          r hr))) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have _ : T3Space M := inferInstance
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  obtain ⟨x₀⟩ := ‹Nonempty M›
  set n := Module.finrank ℝ E
  set R₀ := (leviCivitaConnection I M).scalarCurvature x₀
  have hdim_pos : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdim_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  have hscal_eq : (leviCivitaConnection I M).scalarCurvature = fun _ ↦ R₀ :=
    funext fun x ↦ hscal x x₀
  have hσ_cd : ContMDiff I 𝓘(ℝ) ∞ σ := hX.contMDiff_conformalFactor hdim_pos
  have hσ_lap : ∀ x : M, laplaceBeltrami I σ x = -(R₀ / ((n : ℝ) - 1)) * σ x := fun x ↦ by
    have hL_eq := hX.laplaceBeltrami_conformalFactor_eq x
    rw [hscal_eq, mvfderiv_const, zero_apply, mul_zero, zero_add] at hL_eq
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    have h1 : laplaceBeltrami I σ x = -(R₀ * σ x) / ((n : ℝ) - 1) := by
      field_simp [hn1_ne]
      linarith
    rw [h1]
    ring
  have hσ_nc : ∃ x y : M, σ x ≠ σ y := by
    by_contra hcon
    push Not at hcon
    exact hσ_ne (conformalFactor_eq_zero_of_const_of_compactSpace hdim_pos hX hcon)
  have hR₀_pos : 0 < R₀ := by
    have hσ_supp : HasCompactSupport σ :=
      isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
    have henergy := integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      (hσ_cd.of_le (by simp)) hσ_supp hσ_lap
    obtain ⟨p, hp⟩ : ∃ p : M, σ p ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hσ_ne (funext h0)
    have hlint : 0 < ∫⁻ x, ENNReal.ofReal (σ x ^ 2) ∂TauCeti.riemannianVolume I M :=
      TauCeti.lintegral_riemannianVolume_pos (hσ_cd.continuous.pow 2) ⟨p, sq_pos_of_ne_zero hp⟩
    have hfin : IsFiniteMeasure (TauCeti.riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
    have hint : Integrable (fun x ↦ σ x ^ 2) (TauCeti.riemannianVolume I M) :=
      (hσ_cd.continuous.pow 2).integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    have hofReal : ENNReal.ofReal (∫ x, σ x ^ 2 ∂TauCeti.riemannianVolume I M) =
        ∫⁻ x, ENNReal.ofReal (σ x ^ 2) ∂TauCeti.riemannianVolume I M :=
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg (σ x))
    have hsq_pos : 0 < ∫ x, σ x ^ 2 ∂TauCeti.riemannianVolume I M := by
      rw [← ENNReal.ofReal_pos, hofReal]
      exact hlint
    have hgrad_nn : 0 ≤ ∫ x, ‖mgradient I σ x‖ ^ 2 ∂TauCeti.riemannianVolume I M :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hdiv_nn : 0 ≤ R₀ / ((n : ℝ) - 1) := by
      nlinarith
    have hR₀_nn : 0 ≤ R₀ := by
      rw [le_div_iff₀ hn1_pos, zero_mul] at hdiv_nn
      exact hdiv_nn
    have hR₀_ne : R₀ ≠ 0 := by
      intro h0
      have hΔ0 : ∀ x : M, laplaceBeltrami I σ x = 0 := fun x ↦ by
        rw [hσ_lap x, h0, zero_div, neg_zero, zero_mul]
      have hconst : ∀ x y : M, σ x = σ y :=
        apply_eq_of_laplaceBeltrami_eq_zero (hσ_cd.of_le (by simp)) hΔ0
      exact hσ_ne (conformalFactor_eq_zero_of_const_of_compactSpace hdim_pos hX hconst)
    exact lt_of_le_of_ne hR₀_nn hR₀_ne.symm
  rcases eq_or_lt_of_le hdim with hn2 | hn3
  · have hk : 0 < R₀ / 2 := half_pos hR₀_pos
    refine ⟨1 / Real.sqrt (R₀ / 2), one_div_pos.mpr (Real.sqrt_pos.mpr hk), ?_⟩
    have hRic : ∀ (x : M) (v : TangentSpace I x),
        ((n : ℝ) - 1) * (R₀ / 2) * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
      intro x v
      rw [ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_eq_two hn2.symm, hscal_eq,
        real_inner_self_eq_norm_sq, hn2.symm]
      norm_num
    have heig : ∀ x : M, laplaceBeltrami I σ x = -(n : ℝ) * (R₀ / 2) * σ x := fun x ↦ by
      rw [hσ_lap x, hn2.symm]
      push_cast
      ring
    exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq
      hdim hk hRic hσ_cd hσ_nc heig
  · set k : ℝ := R₀ / ((n : ℝ) * ((n : ℝ) - 1))
    have hk : 0 < k := div_pos hR₀_pos (mul_pos hn_pos hn1_pos)
    refine ⟨1 / Real.sqrt k, one_div_pos.mpr (Real.sqrt_pos.mpr hk), ?_⟩
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hα : ∀ x : M, α x = (2 * R₀ / (n : ℝ)) * σ x := fun x ↦ by
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      choose F_ext hF_ext hF_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
      have hterm (i) : α x = -((n : ℝ) - 2) * hessian I σ x (b i) (b i) -
          laplaceBeltrami I σ x := by
        have h1 := hL (hF_ext i) (hF_ext i) x
        have h2 := hX.lieDerivRicci_eq (hF_ext i) (hF_ext i) x
        rw [hF_eq i, b.inner_eq_one, mul_one] at h1 h2
        exact h1.symm.trans h2
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace,
        nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← laplaceBeltrami_eq_sum_hessian I σ x b] at hsum
      have hΔ := hσ_lap x
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
      field_simp [hn_ne, hn1_ne] at hsum hΔ ⊢
      linarith
    have hhess : ∀ (x : M) (u v : TangentSpace I x),
        hessian I σ x u v = -k * σ x * ⟪u, v⟫_ℝ := fun x u v ↦ by
      obtain ⟨U, hU, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
      obtain ⟨V, hV, hv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
      have h1 := hL hU hV x
      have h2 := hX.lieDerivRicci_eq hU hV x
      change lieDerivRicci I X U V x =
        -((n : ℝ) - 2) * hessian I σ x (U x) (V x) - laplaceBeltrami I σ x * ⟪U x, V x⟫_ℝ at h2
      rw [hu, hv] at h1 h2
      have hcomb := h1.symm.trans h2
      rw [hα x, hσ_lap x] at hcomb
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
      have hmul : ((n : ℝ) - 2) * hessian I σ x u v =
          ((n : ℝ) - 2) * (-k * σ x * ⟪u, v⟫_ℝ) := by
        dsimp only [k]
        field_simp [hn_ne, hn1_ne] at hcomb
        have hstep : (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * hessian I σ x u v) =
            -((n : ℝ) - 2) * (R₀ * σ x * ⟪u, v⟫_ℝ) := by
          linear_combination hcomb
        have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn_ne hn1_ne
        calc
          ((n : ℝ) - 2) * hessian I σ x u v
              = ((n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - 2) * hessian I σ x u v)) /
                  ((n : ℝ) * ((n : ℝ) - 1)) := (mul_div_cancel_left₀ _ hden).symm
          _ = (-((n : ℝ) - 2) * (R₀ * σ x * ⟪u, v⟫_ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              rw [hstep]
          _ = ((n : ℝ) - 2) * (-(R₀ / ((n : ℝ) * ((n : ℝ) - 1))) * σ x * ⟪u, v⟫_ℝ) := by
              ring
      exact mul_left_cancel₀ hn2_ne hmul
    exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq
      hdim hk hσ_cd hσ_nc hhess

end ConformalIntegralAndYano

section GradientRhoEinsteinSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem ricciTensor_eq_smul_and_scalarCurvature_const_of_isGradientRhoEinsteinSoliton
    [ConnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) :
    (∃ c : ℝ, ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v = c * ⟪u, v⟫_ℝ) ∧
      (∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
        (leviCivitaConnection I M).scalarCurvature y) ∧
      (∀ x y : M, σ x = σ y) := by
  set cov := leviCivitaConnection I M
  have hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I f x u v = σ x * ⟪u, v⟫_ℝ :=
    (isConformalKillingFieldWith_mgradient_iff hf).mp hconf
  have hsol' := hsol
  rw [isGradientRhoEinsteinSoliton_iff] at hsol'
  let a : M → ℝ := fun x ↦ rho * cov.scalarCurvature x + lam - σ x
  have ha : ∀ y : M, cov.ricciTensor y = a y • innerₗ (TangentSpace I y) := fun y ↦ by
    ext u v
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, a]
    linarith [hsol'.2 y u v, hhess y u v]
  have hne2 : Module.finrank ℝ E ≠ 2 := by omega
  have hconst_a : ∀ x y : M, a x = a y :=
    CovariantDerivative.eq_of_ricciTensor_eq_smul_inner
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) hne2 ha
  have hscal_eq (x : M) : cov.scalarCurvature x = (Module.finrank ℝ E : ℝ) * a x := by
    rw [cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner x (a x) (ha x),
      TauCeti.finrank_tangentSpace]
  have hconst_scal : ∀ x y : M, cov.scalarCurvature x = cov.scalarCurvature y := fun x y ↦ by
    rw [hscal_eq x, hscal_eq y, hconst_a x y]
  have hconst_σ : ∀ x y : M, σ x = σ y := fun x y ↦ by
    have h1 := hconst_a x y
    have h2 := hconst_scal x y
    dsimp only [a] at h1
    rw [h2] at h1
    linarith
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  refine ⟨⟨a x₀, fun x u v ↦ ?_⟩, hconst_scal, hconst_σ⟩
  have hric_x := congrArg (fun B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ ↦ B u v) (ha x)
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul] at hric_x
  rwa [hconst_a x x₀] at hric_x

/-- **Main sphere rigidity theorem (Theorem 4)**: on a compact connected boundaryless smooth
Riemannian `n`-manifold (`3 ≤ n`), if `(M, g)` is a gradient `ρ`-Einstein soliton with potential `f`
such that `∇f` is a non-trivial conformal vector field (`σ ≠ 0`), then `(M, g)` is globally
smoothly isometric to a round `n`-sphere. (Note that
`conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton` shows `σ = 0` in this setting, so `hσ_ne`
is vacuous; the proof follows Section 4 via Schur's lemma and Theorem 3.) -/
theorem exists_isometry_sphereRoundMetricOfRadius_of_isGradientRhoEinsteinSoliton
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) (hσ_ne : σ ≠ 0) :
    ∃ (r : ℝ) (hr : 0 < r),
      Nonempty (TauCeti.RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
          r hr))) := by
  obtain ⟨⟨c, hc⟩, hconst_scal, -⟩ :=
    ricciTensor_eq_smul_and_scalarCurvature_const_of_isGradientRhoEinsteinSoliton hdim hf hsol hconf
  have hL : ∀ ⦃U V : (x : M) → TangentSpace I x⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ x : M,
        lieDerivRicci I (mgradient I f) U V x = (2 * c * σ x) * ⟪U x, V x⟫_ℝ :=
    fun U V hU hV x ↦ by
      rw [lieDerivRicci_eq_smul_lieDerivMetric_of_ricciTensor_eq_smul I hc hconf.contMDiff hU hV x,
        (isConformalKillingFieldWith_iff_lieDerivMetric_eq.mp hconf).2 x (U x) (V x)]
      ring
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_lieDerivRicci_eq
    (by omega) hconst_scal hconf hσ_ne hL

/-- On a compact connected boundaryless smooth Riemannian manifold of dimension `n ≥ 3`, any
gradient `ρ`-Einstein soliton potential `f` whose gradient `∇f` is conformal with factor `σ` has
vanishing conformal factor `σ x = 0` everywhere (i.e., `∇f` is Killing). -/
theorem conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) :
    ∀ x : M, σ x = 0 := by
  obtain ⟨-, -, hconst_σ⟩ :=
    ricciTensor_eq_smul_and_scalarCurvature_const_of_isGradientRhoEinsteinSoliton hdim hf hsol hconf
  exact congrFun (conformalFactor_eq_zero_of_const_of_compactSpace (by omega) hconf hconst_σ)

private theorem scalarCurvature_pos_of_isometry_sphere {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (Φ : TauCeti.RiemannianIsometry I (𝓡 n) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr)))
    (x₀ : M) :
    0 < (leviCivitaConnection I M).scalarCurvature x₀ := by
  let gS := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr
  let _ : T2Space (TauCeti.WithMetric gS) := (TauCeti.WithMetric.homeomorph gS).symm.t2Space
  let _ : RiemannianBundle (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      TangentSpace (𝓡 n) y) := ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gS
  let Ψ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) (TauCeti.WithMetric gS)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    { toDiffeomorph := TauCeti.WithMetric.diffeomorph gS ∞
      inner_mfderiv' := fun y v w ↦ by
        rw [TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.inner_def]
        rfl }
  have hmap1 := Φ.isLocalRiemannianIsometry.scalarCurvature_map x₀
  have hmap2 := Ψ.isLocalRiemannianIsometry.scalarCurvature_map (Φ x₀)
  have hR_sph : (leviCivitaConnection (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).scalarCurvature (Ψ (Φ x₀)) =
      (n : ℝ) * ((n : ℝ) - 1) / r ^ 2 := by
    rw [← ContMDiffRiemannianMetric.scalarCurvature_def]
    exact TauCeti.scalarCurvature_sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) hr (Ψ (Φ x₀))
  have hpos_num : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [← hmap1, ← hmap2, hR_sph]
  exact div_pos hpos_num (pow_pos hr 2)

/-- **Repaired non-expanding theorem (Theorem 6)**: on a compact connected boundaryless
smooth Riemannian `n`-manifold (`3 ≤ n`), a gradient `ρ`-Einstein soliton with `ρ ≤ 0` whose
potential gradient `∇f` is a non-trivial conformal vector field (`σ ≠ 0`) is shrinking (`0 < λ`),
and in particular shrinking or steady. -/
theorem isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ}
    (hrho_le : rho ≤ 0) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) (hσ_ne : σ ≠ 0) :
    IsShrinking lam ∨ IsSteady lam := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨r, hr, ⟨Φ⟩⟩ :=
    exists_isometry_sphereRoundMetricOfRadius_of_isGradientRhoEinsteinSoliton
      hdim hf hsol hconf hσ_ne
  obtain ⟨-, hconst_scal, -⟩ :=
    ricciTensor_eq_smul_and_scalarCurvature_const_of_isGradientRhoEinsteinSoliton hdim hf hsol hconf
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  set n := Module.finrank ℝ E
  set R₀ := (leviCivitaConnection I M).scalarCurvature x₀
  have hR₀_pos : 0 < R₀ := scalarCurvature_pos_of_isometry_sphere hdim hr Φ x₀
  have hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I f x u v = σ x * ⟪u, v⟫_ℝ :=
    (isConformalKillingFieldWith_mgradient_iff hf).mp hconf
  have hsol' := hsol
  rw [isGradientRhoEinsteinSoliton_iff] at hsol'
  have htrace (x : M) : (1 - (n : ℝ) * rho) * R₀ = (n : ℝ) * (lam - σ x) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsol'.2 x (b i) (b i)
    simp only [hhess, b.inner_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul,
      ← (leviCivitaConnection I M).scalarCurvature_eq_sum x b, hconst_scal x x₀] at hsum
    change R₀ + (n : ℝ) * σ x = (n : ℝ) * lam + (n : ℝ) * (rho * R₀) at hsum
    linarith
  have hint : ∫ x, (1 - (n : ℝ) * rho) * R₀ ∂TauCeti.riemannianVolume I M =
      ∫ x, (n : ℝ) * (lam - σ x) ∂TauCeti.riemannianVolume I M :=
    integral_congr_ae (Filter.Eventually.of_forall htrace)
  have hfin : IsFiniteMeasure (TauCeti.riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hσ_int : Integrable σ (TauCeti.riemannianVolume I M) :=
    (hconf.contMDiff_conformalFactor (by omega)).continuous.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have hσ0 := integral_conformalFactor_eq_zero_of_compactSpace (by omega) hconf
  rw [integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def,
    integral_const_mul, integral_sub (integrable_const lam) hσ_int, hσ0, sub_zero,
    integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def] at hint
  have hvol : 0 < TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_pos
  have hbal : (1 - (n : ℝ) * rho) * R₀ = (n : ℝ) * lam := by
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  have hfac_pos : 0 < 1 - (n : ℝ) * rho := by nlinarith
  have hlam_pos : 0 < lam := by nlinarith
  exact Or.inl (isShrinking_iff.mpr hlam_pos)

/-- **Repaired non-expanding theorem (Theorem 6)**: a compact connected boundaryless
gradient `ρ`-Einstein soliton (`3 ≤ dim`) with `ρ ≤ 0` and non-trivial conformal potential gradient
`∇f` (`σ ≠ 0`) cannot be expanding (`¬ IsExpanding lam`). -/
theorem not_isExpanding_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ}
    (hrho_le : rho ≤ 0) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) (hσ_ne : σ ≠ 0) :
    ¬ IsExpanding lam := by
  have h := isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal
    hdim hrho_le hf hsol hconf hσ_ne
  rw [isExpanding_iff]
  rcases h with hs | hst
  · rw [isShrinking_iff] at hs; linarith
  · rw [isSteady_iff] at hst; linarith

/-- **Parameter bound (Proposition 10)**: on a compact connected boundaryless smooth Riemannian
`n`-manifold (`3 ≤ n`), a gradient `ρ`-Einstein soliton with conformal potential gradient `∇f`
(`σ ≠ 0`) satisfies `(1 - n λ) / n < ρ`. (Proved via
`conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton` showing `σ = 0` contradicts `hσ_ne`;
note that the paper's intermediate claim `R > 0 → n λ > 1 - n ρ` preceding Proposition 10 fails
algebraically when `1 - n ρ > 0` and `n λ ≤ 1 - n ρ`.) -/
theorem rho_gt_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {f : M → ℝ} {rho lam : ℝ} {σ : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hconf : IsConformalKillingFieldWith I σ (mgradient I f)) (hσ_ne : σ ≠ 0) :
    (1 - (Module.finrank ℝ E : ℝ) * lam) / (Module.finrank ℝ E : ℝ) < rho :=
  False.elim (hσ_ne (funext
    (conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton hdim hf hsol hconf)))

/-- **Laplacian identity for a gradient `ρ`-Einstein soliton (Lemma 7, Eq. (10))**:
`Δf = -(1 - n ρ) R + n λ` everywhere on `M`. -/
theorem laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton
    {f : M → ℝ} {rho lam : ℝ}
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam) (x : M) :
    laplaceBeltrami I f x =
      -(1 - (Module.finrank ℝ E : ℝ) * rho) * (leviCivitaConnection I M).scalarCurvature x +
        (Module.finrank ℝ E : ℝ) * lam := by
  have hsol' := hsol
  rw [isGradientRhoEinsteinSoliton_iff] at hsol'
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsol'.2 x (b i) (b i)
  simp only [b.inner_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul,
    ← (leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    ← laplaceBeltrami_eq_sum_hessian I f x b] at hsum
  linarith

/-- **Nonnegative scalar curvature (Proposition 8)**: on a boundaryless smooth Riemannian
manifold, if `(M, g, f, ρ, λ)` is an expanding or steady gradient `ρ`-Einstein soliton with
`1 < n ρ` and `f` is `C²` and geodesically convex, then the scalar curvature of `M` is everywhere
nonnegative. -/
theorem scalarCurvature_nonneg_of_isGradientRhoEinsteinSoliton_of_isGeodesicallyConvex
    [I.Boundaryless] {f : M → ℝ} {rho lam : ℝ}
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hl : IsExpanding lam ∨ IsSteady lam)
    (hrho : 1 < (Module.finrank ℝ E : ℝ) * rho)
    (hconv : IsGeodesicallyConvex I M f) (x : M) :
    0 ≤ (leviCivitaConnection I M).scalarCurvature x := by
  have hΔ : 0 ≤ laplaceBeltrami I f x :=
    TauCeti.Manifold.laplaceBeltrami_nonneg_of_isGeodesicallyConvex hf hconv x
  have heq := laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton hsol x
  have hlam_le : lam ≤ 0 := by
    rcases hl with hexp | hst
    · rw [isExpanding_iff] at hexp; exact hexp.le
    · rw [isSteady_iff] at hst; exact hst.le
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hnlam : (Module.finrank ℝ E : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_nn hlam_le
  have hmul : 0 ≤ ((Module.finrank ℝ E : ℝ) * rho - 1) *
      (leviCivitaConnection I M).scalarCurvature x := by
    linarith
  nlinarith

/-- **Vanishing scalar curvature for steady harmonic potentials (Proposition 9)**: if
`(M, g, f, ρ, λ)` is a steady gradient `ρ`-Einstein soliton with `1 < n ρ` and `f` is harmonic,
then the scalar curvature of `M` vanishes identically. -/
theorem scalarCurvature_eq_zero_of_isGradientRhoEinsteinSoliton_of_isHarmonicFunction
    {f : M → ℝ} {rho lam : ℝ}
    (hsol : IsGradientRhoEinsteinSoliton I M f rho lam)
    (hl : IsSteady lam)
    (hrho : 1 < (Module.finrank ℝ E : ℝ) * rho)
    (hharm : IsHarmonicFunction I M f) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 0 := by
  have hharm' := hharm
  rw [isHarmonicFunction_iff] at hharm'
  have hΔ : laplaceBeltrami I f x = 0 := hharm'.2 x
  have hlam : lam = 0 := isSteady_iff.mp hl
  have heq := laplaceBeltrami_eq_of_isGradientRhoEinsteinSoliton hsol x
  rw [hΔ, hlam, mul_zero, add_zero] at heq
  have hne : -(1 - (Module.finrank ℝ E : ℝ) * rho) ≠ 0 := by linarith
  exact (mul_eq_zero.mp heq.symm).resolve_left hne

end GradientRhoEinsteinSoliton

end Papers.arxiv_1808_04789

end
