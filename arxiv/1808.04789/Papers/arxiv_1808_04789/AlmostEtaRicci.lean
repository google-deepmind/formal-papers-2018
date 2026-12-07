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

public import PaperLib.Geometry.Riemannian.AmbroseCompactness
public import Papers.arxiv_1808_04789.Definitions

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Almost $\eta$-Ricci Solitons: Hodge–de Rham Potentials and Compactness

Formalizes Section 3 of Absos Ali Shaikh and Chandan Kumar Mondal, *Some results on
$\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete Riemannian manifold*
(`arXiv:1808.04789v2`):

1. Scalar curvature trace identities for almost $\eta$-Ricci solitons (`Eq. (3)`) and
   gradient almost $\eta$-Ricci solitons (`Eq. (4)`).
2. **Theorem 1**
   (`exists_add_const_of_isAlmostEtaRicciSoliton_of_isGradientAlmostEtaRicciSoliton`):
   on a compact connected boundaryless Riemannian manifold, if $(M, g, X, \lambda, \mu, \eta)$
   is an almost $\eta$-Ricci soliton with Hodge–de Rham decomposition $X = \nabla h + Y$
   ($\mathrm{div}(Y) = 0$) and $(M, g)$ is also a gradient almost $\eta$-Ricci soliton with
   potential $f$ for the same $(\lambda, \mu, \eta)$, then $\Delta(f - h) = 0$ and $f = h + c$
   for a constant $c \in \mathbb{R}$.
3. **Theorem 2** (`compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_lambda` and
   `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto`):
   compactness criteria for complete Riemannian manifolds satisfying `Eq. (6)`
   ($\mathrm{Ric} + \frac{1}{2}\mathcal{L}_X g \geq \lambda g + \mu\,\eta \otimes \eta$) with
   bounded $\|X\|$, via Ambrose's compactness theorem
   (`PaperLib.Geometry.Riemannian.AmbroseCompactness`).
4. Non-vacuity witness `unitTwoSphere_almostEtaRicci_witness` on the round two-sphere $S^2$.

## Main declarations (in `Papers.arxiv_1808_04789`)

* `scalarCurvature_add_divergence_eq_of_isAlmostEtaRicciSoliton`,
  `scalarCurvature_add_laplaceBeltrami_eq_of_isGradientAlmostEtaRicciSoliton`:
  trace identities for almost $\eta$-Ricci and gradient almost $\eta$-Ricci solitons.
* `laplaceBeltrami_sub_eq_zero_of_soliton_potentials`,
  `exists_add_const_of_isAlmostEtaRicciSoliton_of_isGradientAlmostEtaRicciSoliton`:
  Theorem 1 (equality up to a constant of the soliton potential $f$ and Hodge–de Rham potential
  $h$).
* `integral_ricciTensor_ge_of_lieDerivativeMetric_ge`:
  cumulative Ricci curvature lower bound along all-time unit-speed geodesics (`Eq. (6)`).
* `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_lambda`:
  Theorem 2, condition (ii) ($\lambda > c > 0$ and $\mu \geq 0$).
* `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto`:
  Theorem 2, repaired condition (i) ($\lambda \geq 0$, $\mu > c > 0$, and divergent integral of
  $\eta(\gamma')^2$ along unit-speed geodesics; see `README.md` `## Formalization Notes`).
* `unitTwoSphere_almostEtaRicci_witness`:
  compact $S^2$ non-vacuity witness for Theorem 1 and Theorem 2(ii).

## Source correspondence

* `arXiv:1808.04789v2`, Section 3:
  * Theorem 1:
    `laplaceBeltrami_sub_eq_zero_of_soliton_potentials`,
    `exists_add_const_of_isAlmostEtaRicciSoliton_of_isGradientAlmostEtaRicciSoliton`.
  * Theorem 2 (`Eq. (6)`):
    `integral_ricciTensor_ge_of_lieDerivativeMetric_ge`,
    `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_lambda`,
    `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 2) regarding Theorem 2(i) when $\eta(\gamma')$ is
not square-divergent along rays; the counterexample is formalized in
`Papers.arxiv_1808_04789.ErrataCounterexamples`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_1808_04789

section TraceAndTheorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Trace identity for an almost `η`-Ricci soliton (Eq. (3)): in any orthonormal basis `b`
at `x`, `R(x) + div X(x) = n λ(x) + μ(x) ∑ i, η(x)(b i)²`. -/
theorem scalarCurvature_add_divergence_eq_of_isAlmostEtaRicciSoliton
    {X : (x : M) → TangentSpace I x} {lam mu : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsAlmostEtaRicciSoliton I M X lam mu eta) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x + divergence I X x =
      Fintype.card ι * lam x + mu x * ∑ i, (eta x (b i)) ^ 2 := by
  rw [isAlmostEtaRicciSoliton_iff] at hsol
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsol x (b i) (b i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lieDerivMetric_eq_two_mul_divergence X x b] at hsum
  simp only [b.inner_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← sq] at hsum
  linarith

/-- Trace identity for a gradient almost `η`-Ricci soliton (Eq. (4)): in any orthonormal
basis `b` at `x`, `R(x) + Δf(x) = n λ(x) + μ(x) ∑ i, η(x)(b i)²`. -/
theorem scalarCurvature_add_laplaceBeltrami_eq_of_isGradientAlmostEtaRicciSoliton
    {f : M → ℝ} {lam mu : M → ℝ} {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hsol : IsGradientAlmostEtaRicciSoliton I M f lam mu eta) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x + laplaceBeltrami I f x =
      Fintype.card ι * lam x + mu x * ∑ i, (eta x (b i)) ^ 2 := by
  rw [isGradientAlmostEtaRicciSoliton_iff] at hsol
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    laplaceBeltrami_eq_sum_hessian I f x b]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsol x (b i) (b i)
  simp only [b.inner_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← sq] at hsum
  exact hsum

/-- On a compact boundaryless Riemannian manifold, if `(X, λ, μ, η)` is an almost `η`-Ricci
soliton with Hodge–de Rham decomposition `X = ∇h + Y` (`div Y = 0`) and `f` is a gradient almost
`η`-Ricci soliton potential for the same `(λ, μ, η)`, then `Δ(f - h) = 0`. -/
theorem laplaceBeltrami_sub_eq_zero_of_soliton_potentials
    {X : (x : M) → TangentSpace I x} {lam mu : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hsolX : IsAlmostEtaRicciSoliton I M X lam mu eta)
    {h : M → ℝ} {Y : (x : M) → TangentSpace I x}
    (hh : ContMDiff I 𝓘(ℝ) 2 h) (hY : ContMDiff I I.tangent 1 (T% Y))
    (hdecomp : IsHodgeDeRhamDecomposition I M X h Y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsolf : IsGradientAlmostEtaRicciSoliton I M f lam mu eta) (x : M) :
    laplaceBeltrami I (f - h) x = 0 := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  rw [isHodgeDeRhamDecomposition_iff] at hdecomp
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h1 := scalarCurvature_add_divergence_eq_of_isAlmostEtaRicciSoliton hsolX x b
  have h2 := scalarCurvature_add_laplaceBeltrami_eq_of_isGradientAlmostEtaRicciSoliton hsolf x b
  have hdivX : divergence I X x = laplaceBeltrami I h x := by
    rw [hdecomp.1, divergence_add I (mgradient I h) Y x
      (mdifferentiable_mgradient (I := I) hh x)
      ((hY x).mdifferentiableAt (by simp)),
      hdecomp.2 x, add_zero, laplaceBeltrami_def]
  rw [hdivX] at h1
  have hΔeq : laplaceBeltrami I f x = laplaceBeltrami I h x := by linarith
  have hsub : f - h = f + (-1 : ℝ) • h := by
    ext y
    simp [sub_eq_add_neg]
  have hsmul_eq : (fun _ : M ↦ (0 : ℝ)) - h = (-1 : ℝ) • h := by
    ext y
    simp
  have hsmul : ContMDiff I 𝓘(ℝ) 2 ((-1 : ℝ) • h) :=
    hsmul_eq ▸ (contMDiff_const (c := (0 : ℝ))).sub hh
  rw [hsub, laplaceBeltrami_add I hf hsmul x, laplaceBeltrami_smul I (-1 : ℝ) hh x, hΔeq]
  ring

/-- **Theorem 1 (Section 3)**: on a compact connected
boundaryless Riemannian manifold `(M, g)`, if `(X, λ, μ, η)` is an almost `η`-Ricci soliton
with Hodge–de Rham decomposition `X = ∇h + Y` (`div Y = 0`) and `f` is a gradient almost `η`-Ricci
soliton potential for `(λ, μ, η)`, then `f` equals `h` up to a constant
(`∃ c : ℝ, ∀ x, f x = h x + c`). -/
theorem exists_add_const_of_isAlmostEtaRicciSoliton_of_isGradientAlmostEtaRicciSoliton
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    {X : (x : M) → TangentSpace I x} {lam mu : M → ℝ}
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hsolX : IsAlmostEtaRicciSoliton I M X lam mu eta)
    {h : M → ℝ} {Y : (x : M) → TangentSpace I x}
    (hh : ContMDiff I 𝓘(ℝ) 2 h) (hY : ContMDiff I I.tangent 1 (T% Y))
    (hdecomp : IsHodgeDeRhamDecomposition I M X h Y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsolf : IsGradientAlmostEtaRicciSoliton I M f lam mu eta) :
    ∃ c : ℝ, ∀ x : M, f x = h x + c := by
  rcases isEmpty_or_nonempty M with hempty | hne
  · exact ⟨0, fun x ↦ IsEmpty.elim hempty x⟩
  · obtain ⟨p⟩ := hne
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    have hΔ := laplaceBeltrami_sub_eq_zero_of_soliton_potentials hsolX hh hY hdecomp hf hsolf
    refine ⟨f p - h p, fun x ↦ ?_⟩
    have hconst := TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero (hf.sub hh) hΔ x p
    linarith

end TraceAndTheorem1

section GeodesicIntegralAndTheorem2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Geodesic Ricci integral lower bound (Theorem 2, Eq. (6), Section 3)**: if
`Ric(v, v) + (1 / 2) (ℒ_X g)(v, v) ≥ λ ‖v‖² + μ η(v)²` and `‖X‖ ≤ B`, then along every all-time
unit-speed geodesic `γ : ℝ → M` and every `T ≥ 0`,
`∫ t in 0..T, λ(γ t) + ∫ t in 0..T, μ(γ t) η(γ t)(γ'(t))² - 2 B ≤ ∫ t in 0..T, Ric(γ'(t), γ'(t))`.
-/
theorem integral_ricciTensor_ge_of_lieDerivativeMetric_ge
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    {B : ℝ} (hXB : ∀ x : M, ‖X x‖ ≤ B)
    {lam mu : M → ℝ} (hlam : Continuous lam) (hmu : Continuous mu)
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (heta : Continuous (fun p : TangentBundle I M ↦ eta p.1 p.2))
    (hineq : ∀ (x : M) (v : TangentSpace I x),
      lam x * ‖v‖ ^ 2 + mu x * (eta x v) ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v +
          (1 / 2 : ℝ) * lieDerivMetric I X x v v)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ univ) (hunit : ‖curveVelocity I γ 0‖ = 1)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, lam (γ t)) +
      (∫ t in (0 : ℝ)..T, mu (γ t) * (eta (γ t) (curveVelocity I γ t)) ^ 2) - 2 * B ≤
      ∫ t in (0 : ℝ)..T,
        (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.contMDiffOn_infty.continuousOn
  have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) univ :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦ by
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
  have hV_cont : Continuous (fun t ↦ (⟨γ t, curveVelocity I γ t⟩ : TangentBundle I M)) :=
    continuousOn_univ.mp hvel_on.continuousOn
  have hunit_t : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    rw [← curveVelocityWithin_univ] at hunit ⊢
    exact (hγ.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ t) (mem_univ 0)).trans
      hunit
  have hric_cont : Continuous (fun t ↦
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) :=
    TauCeti.Manifold.continuous_ricciTensor_curveVelocity_of_isGeodesicCurveOn_univ hγ
  have hlie_cont : Continuous (fun t ↦
      (1 / 2 : ℝ) * lieDerivMetric I X (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
    have hcov_hom := contMDiffOn_leviCivitaConnection (I := I) (M := M) (n := (0 : ℕ∞ω))
      (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp) (by simpa using hX.contMDiffOn)
    have hcov_curve : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
        (fun t ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
          (γ t) (leviCivitaConnection I M X (γ t))) univ :=
      hcov_hom.comp (hγ.contMDiffOn_infty.of_le (by simp)) (mapsTo_univ _ _)
    have hcov_vel : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t)
        (leviCivitaConnection I M X (γ t) (curveVelocity I γ t))) univ :=
      (hcov_curve.clm_bundle_apply (hvel_on.of_le (by simp))).continuousOn
    have h1 : Continuous (fun t ↦ ⟪(leviCivitaConnection I M) X (γ t) (curveVelocity I γ t),
        curveVelocity I γ t⟫_ℝ) :=
      continuousOn_univ.mp (ContinuousOn.inner_bundle (E := fun x : M ↦ TangentSpace I x) (F := E)
        hcov_vel hvel_on.continuousOn)
    refine h1.congr fun t ↦ ?_
    rw [lieDerivMetric_apply, real_inner_comm (curveVelocity I γ t)]
    ring
  have hlam_int : IntervalIntegrable (fun t ↦ lam (γ t)) volume 0 T :=
    (hlam.comp hγ_cont).intervalIntegrable 0 T
  have heta_cont : Continuous (fun t ↦ eta (γ t) (curveVelocity I γ t)) := heta.comp hV_cont
  have hmu_int : IntervalIntegrable (fun t ↦ mu (γ t) * (eta (γ t) (curveVelocity I γ t)) ^ 2)
      volume 0 T :=
    ((hmu.comp hγ_cont).mul (heta_cont.pow 2)).intervalIntegrable 0 T
  have hric_int : IntervalIntegrable (fun t ↦
      (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
      volume 0 T :=
    hric_cont.intervalIntegrable 0 T
  have hlie_int : IntervalIntegrable (fun t ↦
      (1 / 2 : ℝ) * lieDerivMetric I X (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
      volume 0 T :=
    hlie_cont.intervalIntegrable 0 T
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      lam (γ t) + mu (γ t) * (eta (γ t) (curveVelocity I γ t)) ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) +
        (1 / 2 : ℝ) * lieDerivMetric I X (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := fun t _ ↦ by
    have h := hineq (γ t) (curveVelocity I γ t)
    rw [hunit_t t, one_pow, mul_one] at h
    exact h
  have hint_mono := intervalIntegral.integral_mono_on hT (hlam_int.add hmu_int)
    (hric_int.add hlie_int) hpt
  rw [intervalIntegral.integral_add hlam_int hmu_int,
    intervalIntegral.integral_add hric_int hlie_int] at hint_mono
  have hftc : ∫ t in (0 : ℝ)..T,
      (1 / 2 : ℝ) * lieDerivMetric I X (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
      ⟪X (γ T), curveVelocity I γ T⟫_ℝ - ⟪X (γ 0), curveVelocity I γ 0⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_inner_curveVelocity_eq_half_lieDerivMetric I hX hγ t) hlie_int
  have hbT : ⟪X (γ T), curveVelocity I γ T⟫_ℝ ≤ B := by
    calc ⟪X (γ T), curveVelocity I γ T⟫_ℝ
        ≤ |⟪X (γ T), curveVelocity I γ T⟫_ℝ| := le_abs_self _
      _ ≤ ‖X (γ T)‖ * ‖curveVelocity I γ T‖ := abs_real_inner_le_norm _ _
      _ = ‖X (γ T)‖ := by rw [hunit_t T, mul_one]
      _ ≤ B := hXB (γ T)
  have hb0 : -B ≤ ⟪X (γ 0), curveVelocity I γ 0⟫_ℝ := by
    have hneg : -⟪X (γ 0), curveVelocity I γ 0⟫_ℝ ≤ B := by
      calc -⟪X (γ 0), curveVelocity I γ 0⟫_ℝ
          ≤ |⟪X (γ 0), curveVelocity I γ 0⟫_ℝ| := neg_le_abs _
        _ ≤ ‖X (γ 0)‖ * ‖curveVelocity I γ 0‖ := abs_real_inner_le_norm _ _
        _ = ‖X (γ 0)‖ := by rw [hunit_t 0, mul_one]
        _ ≤ B := hXB (γ 0)
    linarith
  linarith

/-- **Theorem 2, condition (ii) (Eq. (6), Section 3)**: if
`(M, g)` is a nonempty complete boundaryless Riemannian manifold satisfying
`Ric + (1 / 2) ℒ_X g ≥ λ g + μ (η ⊗ η)` with `‖X‖ ≤ B`, `λ > c > 0`, and `μ ≥ 0` for a
constant `c > 0`, then `M` is compact. -/
theorem compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_lambda
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    {B : ℝ} (hXB : ∀ x : M, ‖X x‖ ≤ B)
    {lam mu : M → ℝ} (hlam : Continuous lam) (hmu : Continuous mu)
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (heta : Continuous (fun p : TangentBundle I M ↦ eta p.1 p.2))
    (hineq : ∀ (x : M) (v : TangentSpace I x),
      lam x * ‖v‖ ^ 2 + mu x * (eta x v) ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v +
          (1 / 2 : ℝ) * lieDerivMetric I X x v v)
    {c : ℝ} (hc : 0 < c) (hlam_gt : ∀ x : M, c < lam x) (hmu_nn : ∀ x : M, 0 ≤ mu x) :
    CompactSpace M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  refine
    TauCeti.Manifold.compactSpace_of_completeSpace_of_forall_geodesic_tendsto_integral_ricciTensor
      (I := I) (p := p) fun γ hγ _ hunit ↦ ?_
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.contMDiffOn_infty.continuousOn
  refine tendsto_atTop_mono' atTop (f₁ := fun T : ℝ ↦ c * T - 2 * B) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hbound := integral_ricciTensor_ge_of_lieDerivativeMetric_ge hX hXB hlam hmu heta hineq
      hγ hunit hT
    have hlam_int : c * T ≤ ∫ t in (0 : ℝ)..T, lam (γ t) := by
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 T :=
        continuous_const.intervalIntegrable 0 T
      have hlam_g_int : IntervalIntegrable (fun t ↦ lam (γ t)) volume 0 T :=
        (hlam.comp hγ_cont).intervalIntegrable 0 T
      have h1 := intervalIntegral.integral_mono_on hT hc_int hlam_g_int
        (fun t _ ↦ (hlam_gt (γ t)).le)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T c] using h1
    have hmu_int : 0 ≤ ∫ t in (0 : ℝ)..T, mu (γ t) * (eta (γ t) (curveVelocity I γ t)) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ mul_nonneg (hmu_nn (γ t)) (sq_nonneg _)
    linarith
  · exact (tendsto_atTop_add_const_right atTop (-2 * B)
      (tendsto_id.const_mul_atTop hc)).congr fun T ↦ by dsimp only [id_eq]; ring

/-- **Theorem 2, repaired condition (i) (Eq. (6), Section 3)**:
if `(M, g)` is a nonempty complete boundaryless Riemannian manifold satisfying
`Ric + (1 / 2) ℒ_X g ≥ λ g + μ (η ⊗ η)` with `‖X‖ ≤ B`, `λ ≥ 0`, `μ > c > 0`, and
`∫_0^T η(γ'(t))² dt → +∞` along every all-time unit-speed geodesic `γ`, then `M` is compact.
(See `README.md` `## Formalization Notes`, Item 2, for why the square-integral divergence of
`η(γ')` is required when `λ` may vanish.) -/
theorem compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    {B : ℝ} (hXB : ∀ x : M, ‖X x‖ ≤ B)
    {lam mu : M → ℝ} (hlam : Continuous lam) (hmu : Continuous mu)
    {eta : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (heta : Continuous (fun p : TangentBundle I M ↦ eta p.1 p.2))
    (hineq : ∀ (x : M) (v : TangentSpace I x),
      lam x * ‖v‖ ^ 2 + mu x * (eta x v) ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v +
          (1 / 2 : ℝ) * lieDerivMetric I X x v v)
    {c : ℝ} (hc : 0 < c) (hlam_nn : ∀ x : M, 0 ≤ lam x) (hmu_gt : ∀ x : M, c < mu x)
    (heta_div : ∀ γ : ℝ → M, IsGeodesicCurveOn I γ univ → ‖curveVelocity I γ 0‖ = 1 →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (eta (γ t) (curveVelocity I γ t)) ^ 2)
        atTop atTop) :
    CompactSpace M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  refine
    TauCeti.Manifold.compactSpace_of_completeSpace_of_forall_geodesic_tendsto_integral_ricciTensor
      (I := I) (p := p) fun γ hγ _ hunit ↦ ?_
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.contMDiffOn_infty.continuousOn
  have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) univ :=
    hγ.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦ by
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
  have heta_cont : Continuous (fun t ↦ eta (γ t) (curveVelocity I γ t)) :=
    heta.comp (continuousOn_univ.mp hvel_on.continuousOn)
  refine tendsto_atTop_mono' atTop
    (f₁ := fun T : ℝ ↦ c * (∫ t in (0 : ℝ)..T, (eta (γ t) (curveVelocity I γ t)) ^ 2) - 2 * B)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hbound := integral_ricciTensor_ge_of_lieDerivativeMetric_ge hX hXB hlam hmu heta hineq
      hγ hunit hT
    have hlam_int : 0 ≤ ∫ t in (0 : ℝ)..T, lam (γ t) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ hlam_nn (γ t)
    have heta_sq_int : IntervalIntegrable (fun t ↦ (eta (γ t) (curveVelocity I γ t)) ^ 2)
        volume 0 T := (heta_cont.pow 2).intervalIntegrable 0 T
    have hmu_int : c * (∫ t in (0 : ℝ)..T, (eta (γ t) (curveVelocity I γ t)) ^ 2) ≤
        ∫ t in (0 : ℝ)..T, mu (γ t) * (eta (γ t) (curveVelocity I γ t)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT (heta_sq_int.const_mul c)
        (((hmu.comp hγ_cont).mul (heta_cont.pow 2)).intervalIntegrable 0 T) fun t _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hmu_gt (γ t)).le (sq_nonneg _)
    linarith
  · exact (tendsto_atTop_add_const_right atTop (-2 * B)
      ((heta_div γ hγ hunit).const_mul_atTop hc)).congr fun T ↦ by ring

end GeodesicIntegralAndTheorem2

section CompactWitness

/-- **Non-vacuity witness on the round two-sphere `S²`**: taking `h(x) = (1 / 2) (x 0)²`,
`f(x) = h(x) + 1`, `X = ∇h`, `Y = 0`, `λ(x) = 1 - (x 0)²`, `μ = 1`, and `η = d(x 0)`, the compact
connected manifold `S²` simultaneously realizes a non-trivial almost `η`-Ricci soliton with
Hodge–de Rham potential `h`, a gradient almost `η`-Ricci soliton with potential `f = h + 1`, and
the compactness criterion of Theorem 2(ii). -/
theorem unitTwoSphere_almostEtaRicci_witness :
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
    let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * u x ^ 2
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦ h x + 1
    let lam : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦ 1 - u x ^ 2
    let mu : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun _ ↦ 1
    let eta : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
      fun x ↦ mfderiv (𝓡 2) 𝓘(ℝ) u x
    let X : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x :=
      mgradient (𝓡 2) h
    IsHodgeDeRhamDecomposition (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) X h 0 ∧
      IsAlmostEtaRicciSoliton (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) X lam mu eta ∧
      IsGradientAlmostEtaRicciSoliton (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        f lam mu eta ∧
      (∃ c : ℝ, c ≠ 0 ∧ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f x = h x + c) ∧
      (∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, eta x ≠ 0) ∧
      (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x),
        (1 / 2 : ℝ) * ‖v‖ ^ 2 + 0 * (0 : ℝ) ^ 2 ≤
          (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor
              x v v +
            (1 / 2 : ℝ) * lieDerivMetric (𝓡 2)
              (0 : (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) y)
              x v v) := by
  intro u h f lam mu eta X
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (1 / 2 : ℝ) * (L y * L y)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_const.mul (L.contDiff.mul L.contDiff)
  have hF_deriv (y : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt F (L y • L) y := by
    have hmul := (L.hasFDerivAt (x := y)).mul (L.hasFDerivAt (x := y))
    have hcm := hmul.const_mul (1 / 2 : ℝ)
    refine hcm.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hF_fderiv : fderiv ℝ F = fun y ↦ L y • L := funext fun y ↦ (hF_deriv y).fderiv
  have hDF_fderiv (y : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (fderiv ℝ F) y = L.smulRight L := by
    rw [hF_fderiv]
    exact (L.hasFDerivAt.smul_const L).fderiv
  have hu_eq : u = L ∘ Subtype.val := rfl
  have hh_eq : h = F ∘ Subtype.val := funext fun x ↦ by
    change (1 / 2 : ℝ) * ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 =
      (1 / 2 : ℝ) * ((x : EuclideanSpace ℝ (Fin 3)) 0 * (x : EuclideanSpace ℝ (Fin 3)) 0)
    rw [sq]
  have hh_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ h := by
    rw [hh_eq]
    exact hF_cd.contMDiff.comp contMDiff_coe_sphere
  have hη_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x) :
      eta x v = L (mvfderiv (𝓡 2) Subtype.val x v) := by
    dsimp [eta]
    rw [hu_eq]
    have hι_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x :=
      (contMDiff_coe_sphere (n := 2) (m := 1) x).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp x (L.differentiableAt.mdifferentiableAt) hι_md
    change (mfderiv (𝓡 2) 𝓘(ℝ) (L ∘ Subtype.val) x) v = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hhess_h (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x) :
      hessian (𝓡 2) h x v w = eta x v * eta x w - u x ^ 2 * ⟪v, w⟫_ℝ := by
    rw [hh_eq, TauCeti.hessian_comp_coe_sphere (n := 2) (hF_cd.contDiffAt.of_le (by simp)),
      hDF_fderiv, (hF_deriv (x : EuclideanSpace ℝ (Fin 3))).fderiv,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hη_eq x v, hη_eq x w]
    change L (mvfderiv (𝓡 2) Subtype.val x v) * L (mvfderiv (𝓡 2) Subtype.val x w) -
        ⟪v, w⟫_ℝ * (L (x : EuclideanSpace ℝ (Fin 3)) * L (x : EuclideanSpace ℝ (Fin 3))) = _
    have hLx : L (x : EuclideanSpace ℝ (Fin 3)) = u x := rfl
    rw [hLx]
    ring
  have hhess_f (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x) :
      hessian (𝓡 2) f x v w = hessian (𝓡 2) h x v w := by
    have hf_split : f = h + fun _ ↦ (1 : ℝ) := rfl
    rw [hf_split, hessian_add (I := 𝓡 2) (hh_cd.of_le (by simp))
      (contMDiff_const (c := (1 : ℝ))) x v w, hessian_const, add_zero]
  have hsol_f : IsGradientAlmostEtaRicciSoliton (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) f lam mu eta := by
    rw [isGradientAlmostEtaRicciSoliton_iff]
    intro x v w
    rw [hhess_f, hhess_h,
      TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x v w]
    dsimp [lam, mu]
    ring
  have hsol_X : IsAlmostEtaRicciSoliton (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) X lam mu eta := by
    rw [isAlmostEtaRicciSoliton_iff]
    intro x v w
    dsimp [X]
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian_of_two (𝓡 2) (hh_cd.of_le (by simp)) x v w,
      hhess_h, TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x v w]
    dsimp [lam, mu]
    ring
  have hdecomp : IsHodgeDeRhamDecomposition (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) X h 0 := by
    rw [isHodgeDeRhamDecomposition_iff]
    refine ⟨by ext x; simp [X], fun x ↦ ?_⟩
    rw [divergence_zero]
  have hne : ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, eta x ≠ 0 := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let p₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨b 1, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 1)⟩
    have hp₁_orth : ⟪(b 0 : EuclideanSpace ℝ (Fin 3)), (p₁ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
      simpa [p₁, b] using b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
    let v₁ : TangentSpace (𝓡 2) p₁ := (TauCeti.sphereTangentEquiv (n := 2) p₁).symm
      ⟨b 0, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hp₁_orth⟩
    refine ⟨p₁, fun h0 ↦ ?_⟩
    have hval := congrArg (fun L' : TangentSpace (𝓡 2) p₁ →L[ℝ] ℝ ↦ L' v₁) h0
    rw [hη_eq p₁ v₁] at hval
    have hm : mvfderiv (𝓡 2) Subtype.val p₁ v₁ = b 0 := by
      change (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p₁) v₁ = b 0
      rw [← TauCeti.coe_sphereTangentEquiv_apply (n := 2) p₁ v₁]
      change ((TauCeti.sphereTangentEquiv (n := 2) p₁) v₁ : EuclideanSpace ℝ (Fin 3)) = b 0
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hLb : L (b 0) = 1 := by
      change (EuclideanSpace.basisFun (Fin 3) ℝ 0 : EuclideanSpace ℝ (Fin 3)) 0 = 1
      simp
    rw [hm, hLb] at hval
    norm_num at hval
  refine ⟨hdecomp, hsol_X, hsol_f, ⟨1, one_ne_zero, fun x ↦ rfl⟩, hne, fun x v ↦ ?_⟩
  rw [lieDerivMetric_zero, zero_apply, zero_apply, mul_zero, add_zero,
    TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x v v,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖v‖]

end CompactWitness

end Papers.arxiv_1808_04789

end
