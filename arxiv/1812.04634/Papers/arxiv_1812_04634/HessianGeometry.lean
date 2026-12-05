module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Geometry.Manifold.AffineConnection.Exponential
public import PaperLib.Geometry.AffineDifferentialGeometry.DuallyFlat
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import PaperLib.Optimization.Convex.NormedConvexDuality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Hessian Manifold Geometry, Dually Flat Connections, and Bregman Proximal Geodesics

Formalization of Sections 2–4 of Aaron Defazio, *On the Curved Geometry of Accelerated
Optimization* (`arXiv:1812.04634`, NeurIPS 2019 camera-ready), under standard Lean axioms, built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* **Section 2**: `IsAffineGeodesicBetween`, `euclideanConnection`,
  `christoffelMap_euclideanConnection`, `isAffineGeodesicOn_euclideanConnection_iff`,
  `isAffineGeodesicBetween_euclideanConnection`.
* **Section 3.1–3.2**: `hessianMetricBilin_bregmanDivergence`,
  `hessianMetricForm_bregmanDivergence`, `hessianMetricForm_ge_mul_norm_sq_of_strongConvexOn`,
  `nondegenerate_hessianMetricBilin_of_strongConvexOn`,
  `hessianMetricForm_eq_inner_fderiv_hessianDualCoord`, `hessianMetricForm_biorthogonal`,
  `hessianMatrix`, `hessianMatrix_transpose`, `hessianMetricForm_eq_dotProduct_mulVec`.
* **Section 3.3**: `hessianCubicForm_swap_first_second`, `hessianCubicForm_swap_second_third`,
  `two_mul_christoffelFirstKind_hessianMetricBilin`, `dualChristoffel_eq_two_mul_leviCivita`,
  `dualHessianConnection`, `christoffelMap_dualHessianConnection`,
  `apply_dualChristoffel_eq_hessianCubicForm`, `repr_dualChristoffel_eq_two_mul_leviCivita`,
  `repr_dualChristoffel_eq_sum_inv_mul_hessian`, `dualGeodesic`, `dualGeodesicEndpoint`,
  `hasDerivAt_dualGeodesic`, `hasDerivAt_dualGeodesic_zero`,
  `isAffineGeodesicBetween_dualGeodesic`, `isAffineGeodesicBetween_dualGeodesic_of_strongConvexOn`.
* **Section 4**: `IsBregmanProxStep`, `isBregmanProxStep_iff_isMinOn_bregmanProxObj`,
  `isBregmanProxStep_iff_variational`, `isBregmanProxStep_iff_grad_eq`,
  `isMirrorDescentStep_iff_grad_eq`, `isEuclideanProxStep_iff_grad_eq`,
  `eq_gradient_fenchelConjugate_sub_of_isBregmanProxStep`,
  `hasDerivAt_hessianDualCoord_dualGeodesic_of_isBregmanProxStep`.

## Source correspondence

Read against `curved_geom2019.tex` (`arXiv:1812.04634`, NeurIPS 2019 camera-ready):
lines 147–171 (Section 2), lines 172–246 (Section 3, Eq. (1)), lines 322–365 (Section 3.3,
Eq. (2)), and lines 376–414 (Section 4, Eq. (3)).

## Formalization notes

* Section 3.3, Eq. (2) (`eq:exp_geo`, line 352): the source prints `y = ∇φ^*(∇φ(x) + H(x^k) v)`
  with a stray iterate superscript `k` on `x^k`; `dualGeodesicEndpoint` uses
  `fderiv ℝ (gradient φ) x` matching the context of a single point `x` and initial velocity `v`.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter InnerProductSpace Manifold Module Set Topology
open scoped BigOperators ContDiff Gradient Manifold Matrix

namespace Papers.arxiv_1812_04634

/-! ### Section 2: Affine Connections and the Geodesic ODE -/

section AffineConnections

/-- A curve `γ : ℝ → M` is an affine geodesic between `x` and `y` for a covariant derivative
`cov` if `TauCeti.Manifold.IsAffineGeodesicOn cov γ (Set.Icc 0 1)` holds with `γ 0 = x` and
`γ 1 = y`. -/
def IsAffineGeodesicBetween
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (x y : M) : Prop :=
  PaperLib.Manifold.IsAffineGeodesicOn cov γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y

/-- Definitional unfolding of `IsAffineGeodesicBetween`. -/
theorem isAffineGeodesicBetween_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (γ : ℝ → M) (x y : M) :
    IsAffineGeodesicBetween cov γ x y ↔
      PaperLib.Manifold.IsAffineGeodesicOn cov γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- `simp`-normal unfolding of `IsAffineGeodesicBetween`. -/
@[simp, grind =]
theorem isAffineGeodesicBetween_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (γ : ℝ → M) (x y : M) :
    IsAffineGeodesicBetween cov γ x y ↔
      PaperLib.Manifold.IsAffineGeodesicOn cov γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- The flat Euclidean connection on a finite-dimensional real inner product space `E`, given by
`CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E`. -/
def euclideanConnection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E

/-- Definitional unfolding of `euclideanConnection`. -/
theorem euclideanConnection_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    euclideanConnection E = CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E := by
  rw [euclideanConnection]

/-- Pointwise evaluation of `euclideanConnection`. -/
@[simp, grind =]
theorem euclideanConnection_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (σ : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) :
    euclideanConnection E σ x = CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E σ x := by
  rw [euclideanConnection_def]

/-- All Christoffel symbols of `euclideanConnection E` vanish in any basis `b` of `E`. -/
@[simp]
theorem christoffelMap_euclideanConnection {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (b : Module.Basis ι ℝ E)
    (x : E) :
    TauCeti.Manifold.christoffelMap b
      ((euclideanConnection E).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x = 0 := by
  ext v u
  rw [TauCeti.Manifold.christoffelMap_model_space, euclideanConnection_def,
    TauCeti.Manifold.leviCivitaConnection_const_model_space]; rfl

/-- On any `UniqueDiffOn` parameter set `s`, a curve `γ : ℝ → E` is an affine geodesic for
`euclideanConnection E` iff it is `C²` on `s` and `derivWithin (derivWithin γ s) s r = 0` for
all `r ∈ s`. -/
theorem isAffineGeodesicOn_euclideanConnection_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    PaperLib.Manifold.IsAffineGeodesicOn (euclideanConnection E) γ s ↔
      ContDiffOn ℝ 2 γ s ∧ ∀ r ∈ s, derivWithin (derivWithin γ s) s r = 0 := by
  rw [PaperLib.Manifold.isAffineGeodesicOn_iff_chart hs, contMDiffOn_iff_contDiffOn]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    euclideanConnection_def, TauCeti.Manifold.christoffelMap_leviCivita_model_space, zero_apply,
    add_zero]

/-- Straight lines `t ↦ (1 - t) • x + t • y` are affine geodesics between `x` and `y` under the
flat Euclidean connection `euclideanConnection E`. -/
theorem isAffineGeodesicBetween_euclideanConnection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x y : E) :
    IsAffineGeodesicBetween (euclideanConnection E) (fun t ↦ (1 - t) • x + t • y) x y := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hline : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h := (((hasDerivAt_id t).const_sub 1).smul_const x).add ((hasDerivAt_id t).smul_const y)
    rwa [show (-1 : ℝ) • x + (1 : ℝ) • y = y - x by simp [sub_eq_add_neg, add_comm]] at h
  have hC2 : ContDiff ℝ 2 γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hIcc : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨(isAffineGeodesicOn_euclideanConnection_iff hIcc).2 ⟨hC2.contDiffOn, fun r hr ↦ ?_⟩,
    by simp, by simp⟩
  have hEq : EqOn (derivWithin γ (Set.Icc (0 : ℝ) 1)) (fun _ ↦ y - x) (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hline s).hasDerivWithinAt.derivWithin (hIcc s hs)
  rw [derivWithin_congr hEq (hEq hr), derivWithin_fun_const]; rfl

end AffineConnections

/-! ### Section 3.1–3.2: Hessian Metric, Strong Convexity, and Biorthogonal Coordinates -/

section HessianStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Hessian of the Bregman divergence**: for fixed `y : E`, if `φ` is differentiable on a
neighborhood of `x`, then `TauCeti.Manifold.hessianMetricBilin (fun z ↦ bregmanDivergence φ z y) x`
equals `TauCeti.Manifold.hessianMetricBilin φ x`. -/
theorem hessianMetricBilin_bregmanDivergence_of_eventually {φ : E → ℝ} {x : E} (y : E)
    (hφ : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ z) :
    TauCeti.Manifold.hessianMetricBilin (fun z ↦ bregmanDivergence φ z y) x =
      TauCeti.Manifold.hessianMetricBilin φ x := by
  have heq : fderiv ℝ (fun z ↦ bregmanDivergence φ z y) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ φ z - fderiv ℝ φ y := by
    filter_upwards [hφ] with z hz
    rw [show (fun w ↦ bregmanDivergence φ w y) =
        fun w ↦ φ w - fderiv ℝ φ y w + (fderiv ℝ φ y y - φ y) from funext fun w ↦ by
      rw [bregmanDivergence_def, map_sub]; ring]
    exact ((hz.hasFDerivAt.sub (fderiv ℝ φ y).hasFDerivAt).add_const _).fderiv
  rw [TauCeti.Manifold.hessianMetricBilin_def, TauCeti.Manifold.hessianMetricBilin_def,
    heq.fderiv_eq, fderiv_sub_const]

/-- **Hessian of the Bregman divergence (`C^2` form)**: for fixed `y : E` and `ContDiffAt ℝ 2 φ x`,
`∇²_x B_φ(x, y) = ∇²φ(x)`. -/
theorem hessianMetricBilin_bregmanDivergence {φ : E → ℝ} {x : E} (y : E)
    (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.Manifold.hessianMetricBilin (fun z ↦ bregmanDivergence φ z y) x =
      TauCeti.Manifold.hessianMetricBilin φ x :=
  hessianMetricBilin_bregmanDivergence_of_eventually y
    ((hφ.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt (by decide))

/-- Evaluation form of `hessianMetricBilin_bregmanDivergence`: for `ContDiffAt ℝ 2 φ x`,
`hessianMetricForm (fun z ↦ bregmanDivergence φ z y) x u v = hessianMetricForm φ x u v`. -/
theorem hessianMetricForm_bregmanDivergence {φ : E → ℝ} {x : E} (y : E)
    (hφ : ContDiffAt ℝ 2 φ x) (u v : E) :
    TauCeti.Manifold.hessianMetricForm (fun z ↦ bregmanDivergence φ z y) x u v =
      TauCeti.Manifold.hessianMetricForm φ x u v := by
  rw [← TauCeti.Manifold.hessianMetricBilin_apply, ← TauCeti.Manifold.hessianMetricBilin_apply,
    hessianMetricBilin_bregmanDivergence y hφ]

/-- An `m`-strongly convex `C^2` potential satisfies `m * ‖v‖ ^ 2 ≤ hessianMetricForm φ x v v`. -/
theorem hessianMetricForm_ge_mul_norm_sq_of_strongConvexOn {φ : E → ℝ} {m : ℝ} {x : E}
    (hφ_sc : StrongConvexOn Set.univ m φ) (hφ : ContDiffAt ℝ 2 φ x) (v : E) :
    m * ‖v‖ ^ 2 ≤ TauCeti.Manifold.hessianMetricForm φ x v v := by
  have hd_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ φ z :=
    (hφ.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt (by decide)
  have hf : HasFDerivAt (fun z ↦ (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ φ z))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hd_comp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v)
      (TauCeti.Manifold.hessianMetricForm φ x v v) 0 := by
    rw [TauCeti.Manifold.hessianMetricForm_def]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt (fun z ↦ (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ φ z))
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd_comp.hasDerivWithinAt
  have hcont : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hslope ?_
  filter_upwards [hcont.eventually hd_ev, self_mem_nhdsWithin] with t hdt (ht : 0 < t)
  have h1 := hφ_sc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ (x + t • v))
    hd_ev.self_of_nhds.hasFDerivAt.hasFDerivWithinAt
  have h2 := hφ_sc.add_add_le_of_hasFDerivWithinAt (mem_univ (x + t • v)) (mem_univ x)
    hdt.hasFDerivAt.hasFDerivWithinAt
  rw [show (x + t • v) - x = t • v by abel, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg ht.le, mul_pow] at h1
  rw [show x - (x + t • v) = (-t) • v by module, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonpos (neg_nonpos.mpr ht.le), neg_neg, mul_pow] at h2
  have hcomb : m * t ^ 2 * ‖v‖ ^ 2 ≤ t * (fderiv ℝ φ (x + t • v) v - fderiv ℝ φ x v) := by
    linarith
  simp only [slope_def_field, sub_zero, zero_smul, add_zero]; rw [le_div_iff₀ ht]; nlinarith

/-- Positive definiteness of the Hessian metric for an `m`-strongly convex `C^2` potential
(`m > 0`). -/
theorem hessianMetricForm_pos_of_strongConvexOn {φ : E → ℝ} {m : ℝ} {x : E}
    (hm : 0 < m) (hφ_sc : StrongConvexOn Set.univ m φ) (hφ : ContDiffAt ℝ 2 φ x)
    {v : E} (hv : v ≠ 0) : 0 < TauCeti.Manifold.hessianMetricForm φ x v v :=
  (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    (hessianMetricForm_ge_mul_norm_sq_of_strongConvexOn hφ_sc hφ v)

/-- Nondegeneracy of `TauCeti.Manifold.hessianMetricBilin φ x` for an `m`-strongly convex `C^2`
potential (`m > 0`). -/
theorem nondegenerate_hessianMetricBilin_of_strongConvexOn {φ : E → ℝ} {m : ℝ} {x : E}
    (hm : 0 < m) (hφ_sc : StrongConvexOn Set.univ m φ) (hφ : ContDiffAt ℝ 2 φ x) :
    (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.Nondegenerate := by
  have hsep : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.SeparatingLeft :=
    fun v hv ↦ by_contra fun hv0 ↦ by
      have hpos := hessianMetricForm_pos_of_strongConvexOn hm hφ_sc hφ hv0
      have h0 : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm v v = 0 := hv v
      rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.Manifold.hessianMetricBilin_apply] at h0
      linarith
  have hsymm : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.IsSymm :=
    ContinuousLinearMap.isSymm_toBilinForm_iff.2 fun u v ↦ by
      rw [TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricBilin_apply]
      exact TauCeti.Manifold.hessianMetricForm_comm hφ u v
  exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).2 hsep

/-- Dual tangent-coordinate representation `g_x(v₁, v₂) = ⟪v₁, D(η)(x) v₂⟫`: for
`ContDiffAt ℝ 2 φ x`, `hessianMetricForm φ x v₁ v₂ = ⟪v₁, fderiv ℝ (hessianDualCoord φ) x v₂⟫`.
-/
theorem hessianMetricForm_eq_inner_fderiv_hessianDualCoord [CompleteSpace E] {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (v₁ v₂ : E) :
    TauCeti.Manifold.hessianMetricForm φ x v₁ v₂ =
      ⟪v₁, fderiv ℝ (TauCeti.Manifold.hessianDualCoord φ) x v₂⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (TauCeti.Manifold.hessianDualCoord φ) x := by
    rw [funext (TauCeti.Manifold.hessianDualCoord_def φ)]
    exact (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.Manifold.hessianMetricForm_comm hφ v₁ v₂,
    TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt hdiff.hasFDerivAt, real_inner_comm]

/-- **Biorthogonality of dual tangent coordinates (Eq. (1), `eq:coc-tangent`)**: when
`TauCeti.Manifold.hessianDualCoord φ` has invertible derivative `L : E ≃L[ℝ] E` at `x` and `φ` is
`C^2` at `x`, `hessianMetricForm φ x v₁ (L.symm u₂) = ⟪v₁, u₂⟫_ℝ`. -/
theorem hessianMetricForm_biorthogonal [CompleteSpace E] {φ : E → ℝ} {L : E ≃L[ℝ] E} {x : E}
    (hL : HasFDerivAt (TauCeti.Manifold.hessianDualCoord φ) (L : E →L[ℝ] E) x)
    (hφ : ContDiffAt ℝ 2 φ x) (v₁ u₂ : E) :
    TauCeti.Manifold.hessianMetricForm φ x v₁ (L.symm u₂) = ⟪v₁, u₂⟫_ℝ :=
  TauCeti.Manifold.hessianMetricForm_apply_symm hL hφ v₁ u₂

/-- Basis matrix representation `H_{ij}(x) = g_φ(x)(b i, b j)` of the Hessian bilinear form in a
basis `b : Module.Basis ι ℝ E`. -/
def hessianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (φ : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix₂ b b (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (φ : E → ℝ) (x : E) :
    hessianMatrix b φ x =
      LinearMap.toMatrix₂ b b (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm := by
  rw [hessianMatrix]

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (φ : E → ℝ) (x : E) (i j : ι) :
    hessianMatrix b φ x i j = TauCeti.Manifold.hessianMetricForm φ x (b i) (b j) := by
  rw [hessianMatrix_def, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.Manifold.hessianMetricBilin_apply]

/-- Symmetry of the Hessian matrix when `φ` is `C^2` at `x`. -/
theorem hessianMatrix_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    (hessianMatrix b φ x)ᵀ = hessianMatrix b φ x := by
  ext i j; simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact TauCeti.Manifold.hessianMetricForm_comm hφ (b j) (b i)

/-- Matrix quadratic-form evaluation `g_φ(x)(u, v) = (b.repr u) ⬝ᵥ (H(x) *ᵥ (b.repr v))`. -/
theorem hessianMetricForm_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (φ : E → ℝ) (x u v : E) :
    TauCeti.Manifold.hessianMetricForm φ x u v =
      dotProduct (b.repr u) ((hessianMatrix b φ x) *ᵥ (b.repr v)) := by
  calc
    TauCeti.Manifold.hessianMetricForm φ x u v
        = TauCeti.Manifold.hessianMetricBilin φ x (∑ i, b.repr u i • b i)
            (∑ j, b.repr v j • b j) := by
          rw [← TauCeti.Manifold.hessianMetricBilin_apply, b.sum_repr, b.sum_repr]
    _ = ∑ j, b.repr v j * ∑ i, b.repr u i *
          TauCeti.Manifold.hessianMetricForm φ x (b i) (b j) := by
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, TauCeti.Manifold.hessianMetricBilin_apply]
    _ = ∑ i, b.repr u i * ∑ j, TauCeti.Manifold.hessianMetricForm φ x (b i) (b j) *
          b.repr v j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = dotProduct (b.repr u) ((hessianMatrix b φ x) *ᵥ (b.repr v)) := by
          simp only [dotProduct, Matrix.mulVec, hessianMatrix_apply]

end HessianStructure

/-! ### Section 3.3: Dual Flat Connections, `Γ^{(D)} = 2 Γ^{(R)}`, and Dual Geodesics -/

section CubicFormSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry of `TauCeti.Manifold.hessianCubicForm` in its first two arguments for `C^3`
potentials. -/
theorem hessianCubicForm_swap_first_second {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (u v w : E) :
    TauCeti.Manifold.hessianCubicForm φ x u v w =
      TauCeti.Manifold.hessianCubicForm φ x v u w := by
  have hsymm := (hφ.fderiv_right (m := 2) (by decide)).isSymmSndFDerivAt (by simp)
  rw [TauCeti.Manifold.hessianCubicForm_def, TauCeti.Manifold.hessianCubicForm_def]
  exact DFunLike.congr_fun (hsymm.eq u v) w

/-- Symmetry of `TauCeti.Manifold.hessianCubicForm` in its last two arguments for `C^3`
potentials. -/
theorem hessianCubicForm_swap_second_third {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (u v w : E) :
    TauCeti.Manifold.hessianCubicForm φ x u v w =
      TauCeti.Manifold.hessianCubicForm φ x u w v := by
  have hsymm : ∀ᶠ y in 𝓝 x, ∀ a b : E,
      TauCeti.Manifold.hessianMetricBilin φ y a b =
        TauCeti.Manifold.hessianMetricBilin φ y b a :=
    (hφ.eventually (by decide)).mono fun y hy a b ↦ by
      rw [TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricBilin_apply]
      exact TauCeti.Manifold.hessianMetricForm_comm (hy.of_le (by decide)) a b
  rw [TauCeti.Manifold.hessianCubicForm_def, TauCeti.Manifold.hessianCubicForm_def,
    ← funext (TauCeti.Manifold.hessianMetricBilin_def φ)]
  exact TauCeti.fderiv_apply_apply_comm hsymm u v w

/-- **Koszul identity for `C^3` Hessian metrics**:
`2 * christoffelFirstKind (hessianMetricBilin φ) x u v w = hessianCubicForm φ x u v w`. -/
theorem two_mul_christoffelFirstKind_hessianMetricBilin {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 3 φ x) (u v w : E) :
    2 * TauCeti.Manifold.christoffelFirstKind (TauCeti.Manifold.hessianMetricBilin φ) x u v w =
      TauCeti.Manifold.hessianCubicForm φ x u v w := by
  have hc (a b c : E) : fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) x a b c =
      TauCeti.Manifold.hessianCubicForm φ x a b c := by
    rw [TauCeti.Manifold.hessianCubicForm_def, funext (TauCeti.Manifold.hessianMetricBilin_def φ)]
  rw [TauCeti.Manifold.christoffelFirstKind_apply, hc u v w, hc v u w, hc w u v,
    hessianCubicForm_swap_first_second hφ v u w, hessianCubicForm_swap_first_second hφ w u v,
    hessianCubicForm_swap_second_third hφ u w v]
  ring

/-- **Dual Christoffel identity `Γ^{(D)} = 2 Γ^{(R)}`** (coordinate-free): for a `C^3` potential
`φ`, raising the index of `fderiv ℝ (hessianMetricBilin φ) x u v` gives
`2 • christoffelSecondKind (hessianMetricBilin φ) x u v`. -/
theorem dualChristoffel_eq_two_mul_leviCivita {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (u v : E) :
    (TauCeti.Manifold.hessianMetricBilin φ x).inverse
        (fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) x u v) =
      (2 : ℝ) • TauCeti.Manifold.christoffelSecondKind
        (TauCeti.Manifold.hessianMetricBilin φ) x u v := by
  rw [TauCeti.Manifold.christoffelSecondKind_apply, ← map_smul]; congr 1; ext w
  rw [smul_apply, smul_eq_mul, two_mul_christoffelFirstKind_hessianMetricBilin hφ u v w,
    TauCeti.Manifold.hessianCubicForm_def, funext (TauCeti.Manifold.hessianMetricBilin_def φ)]

private lemma hasDerivAt_dual_line (a b : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • b + (1 - s) • a) (b - a) t := by
  have h := ((hasDerivAt_id t).smul_const b).add (((hasDerivAt_id t).const_sub 1).smul_const a)
  rwa [show (1 : ℝ) • b + (-1 : ℝ) • a = b - a by simp [sub_eq_add_neg]] at h

end CubicFormSymmetry

section DualConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dual flat connection `∇^{(D)} = ∇^{(E)} + 2 Γ^{(R)}` on `E`, built canonically from
`CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E` and `CovariantDerivative.addOneForm` with
twice `TauCeti.Manifold.christoffelSecondKind (TauCeti.Manifold.hessianMetricBilin φ)`. -/
def dualHessianConnection (φ : E → ℝ) :
    CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
  (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).addOneForm
    (fun x ↦ (2 : ℝ) •
      TauCeti.Manifold.christoffelSecondKind (TauCeti.Manifold.hessianMetricBilin φ) x)

/-- Definitional unfolding of `dualHessianConnection`. -/
theorem dualHessianConnection_def (φ : E → ℝ) :
    dualHessianConnection φ =
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).addOneForm
        (fun x ↦ (2 : ℝ) •
          TauCeti.Manifold.christoffelSecondKind (TauCeti.Manifold.hessianMetricBilin φ) x) := by
  rw [dualHessianConnection]

/-- Pointwise evaluation of `dualHessianConnection`. -/
@[simp, grind =]
theorem dualHessianConnection_apply (φ : E → ℝ) (σ : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    dualHessianConnection φ σ x v =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E σ x v +
        (NormedSpace.fromTangentSpace x).symm
          ((2 : ℝ) • TauCeti.Manifold.christoffelSecondKind
            (TauCeti.Manifold.hessianMetricBilin φ) x
            (NormedSpace.fromTangentSpace x (σ x)) (NormedSpace.fromTangentSpace x v)) := by
  rw [dualHessianConnection_def]
  let A : Π y : E, TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ]
      TangentSpace 𝓘(ℝ, E) y :=
    fun y ↦ (2 : ℝ) • TauCeti.Manifold.christoffelSecondKind
      (TauCeti.Manifold.hessianMetricBilin φ) y
  change ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).addOneForm A σ x) v = _
  rw [CovariantDerivative.addOneForm_apply, add_apply]; rfl

/-- The Christoffel map of `dualHessianConnection φ` in any basis `b` equals
`2 • christoffelSecondKind (hessianMetricBilin φ) x`. -/
theorem christoffelMap_dualHessianConnection {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (φ : E → ℝ) (x v u : E) :
    TauCeti.Manifold.christoffelMap b
      ((dualHessianConnection φ).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x v u =
      (2 : ℝ) • TauCeti.Manifold.christoffelSecondKind
        (TauCeti.Manifold.hessianMetricBilin φ) x v u := by
  rw [TauCeti.Manifold.christoffelMap_model_space]
  let C : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ v
  change (dualHessianConnection φ C x ((NormedSpace.fromTangentSpace x).symm u) : E) = _
  rw [dualHessianConnection_apply,
    show CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E C x = 0 from
      TauCeti.Manifold.leviCivitaConnection_const_model_space v x,
    zero_apply, zero_add]; rfl

/-- **Metric pairing of the dual Christoffel map**: when `hessianMetricBilin φ x` is nondegenerate
and `φ` is `C^3` at `x`, `g_φ(x)(Γ^{(D)}_x(v, u), w) = hessianCubicForm φ x v u w`. -/
theorem apply_dualChristoffel_eq_hessianCubicForm {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (hnd : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.Nondegenerate) (v u w : E) :
    TauCeti.Manifold.hessianMetricForm φ x
        (TauCeti.Manifold.christoffelMap b
          ((dualHessianConnection φ).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x v u) w =
      TauCeti.Manifold.hessianCubicForm φ x v u w := by
  rw [christoffelMap_dualHessianConnection, ← TauCeti.Manifold.hessianMetricBilin_apply,
    map_smul, smul_apply, smul_eq_mul, TauCeti.Manifold.apply_christoffelSecondKind hnd,
    two_mul_christoffelFirstKind_hessianMetricBilin hφ]

/-- **Basis relation `Γ^{(D)k}_{ij}(x) = 2 Γ^{(R)k}_{ij}(x)`** in any finite basis `b`. -/
theorem repr_dualChristoffel_eq_two_mul_leviCivita {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (φ : E → ℝ) (x : E) (i j k : ι) :
    b.repr
        (TauCeti.Manifold.christoffelMap b
          ((dualHessianConnection φ).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x (b i) (b j)) k =
      2 * b.repr (TauCeti.Manifold.christoffelSecondKind
        (TauCeti.Manifold.hessianMetricBilin φ) x (b i) (b j)) k := by
  rw [christoffelMap_dualHessianConnection, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- **Explicit Hessian-inverse formula `Γ^{(D)k}_{ij}(x) = [H(x)⁻¹ (∇H(x))_i]_{kj}`** in any
basis `b` via `TauCeti.Manifold.repr_christoffelSecondKind`. -/
theorem repr_dualChristoffel_eq_sum_inv_mul_hessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 3 φ x)
    (hnd : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.Nondegenerate) (i j k : ι) :
    b.repr
        (TauCeti.Manifold.christoffelMap b
          ((dualHessianConnection φ).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x (b i) (b j)) k =
      ∑ l : ι, (hessianMatrix b φ x)⁻¹ k l *
        fderiv ℝ (fun z ↦ hessianMatrix b φ z l j) x (b i) := by
  have hsymm : (TauCeti.Manifold.hessianMetricBilin φ x).toBilinForm.IsSymm :=
    ContinuousLinearMap.isSymm_toBilinForm_iff.2 fun u v ↦ by
      rw [TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricBilin_apply]
      exact TauCeti.Manifold.hessianMetricForm_comm (hφ.of_le (by decide)) u v
  have hbm := funext (TauCeti.Manifold.hessianMetricBilin_def φ)
  have hd2 : DifferentiableAt ℝ (TauCeti.Manifold.hessianMetricBilin φ) x := by
    rw [hbm]
    exact ((hφ.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1)
      (by decide)).differentiableAt one_ne_zero
  rw [repr_dualChristoffel_eq_two_mul_leviCivita,
    TauCeti.Manifold.repr_christoffelSecondKind hsymm hnd b i j k,
    ← mul_assoc, show (2 : ℝ) * (2⁻¹ : ℝ) = 1 by norm_num, one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hessianMatrix_def]; congr 1
  have hc (a c d : E) : fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) x a c d =
      TauCeti.Manifold.hessianCubicForm φ x a c d := by
    rw [TauCeti.Manifold.hessianCubicForm_def, hbm]
  have h2 := (hc (b j) (b i) (b l)).trans (hessianCubicForm_swap_first_second hφ (b j) (b i) (b l))
  have h3 : fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) x (b l) (b i) (b j) =
      TauCeti.Manifold.hessianCubicForm φ x (b i) (b j) (b l) := by
    rw [hc, hessianCubicForm_swap_first_second hφ (b l) (b i) (b j),
      hessianCubicForm_swap_second_third hφ (b i) (b l) (b j)]
  have h4 : fderiv ℝ (fun z ↦ hessianMatrix b φ z l j) x (b i) =
      TauCeti.Manifold.hessianCubicForm φ x (b i) (b j) (b l) := by
    rw [show (fun z ↦ hessianMatrix b φ z l j) =
      fun z ↦ TauCeti.Manifold.hessianMetricBilin φ z (b l) (b j) from funext fun z ↦ by
        rw [hessianMatrix_apply, TauCeti.Manifold.hessianMetricBilin_apply],
      TauCeti.fderiv_clm_apply_const_apply₂ hd2 (b l) (b j) (b i)]
    exact (hc _ _ _).trans (hessianCubicForm_swap_second_third hφ (b i) (b l) (b j))
  rw [hc (b i) (b j) (b l), h2, h3, h4]; ring

end DualConnection

section DualGeodesics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The dual-connection geodesic between `x` and `y` in primal coordinates:
`γ(t) = ∇φ*(t ∇φ(y) + (1 - t) ∇φ(x))`. -/
def dualGeodesic (φ φStar : E → ℝ) (x y : E) (t : ℝ) : E :=
  gradient φStar (t • gradient φ y + (1 - t) • gradient φ x)

/-- Definitional unfolding of `dualGeodesic`. -/
theorem dualGeodesic_def (φ φStar : E → ℝ) (x y : E) (t : ℝ) :
    dualGeodesic φ φStar x y t =
      gradient φStar (t • gradient φ y + (1 - t) • gradient φ x) := by rw [dualGeodesic]

/-- Pointwise evaluation of `dualGeodesic`. -/
@[simp, grind =]
theorem dualGeodesic_apply (φ φStar : E → ℝ) (x y : E) (t : ℝ) :
    dualGeodesic φ φStar x y t =
      gradient φStar (t • gradient φ y + (1 - t) • gradient φ x) := by rw [dualGeodesic_def]

/-- The dual geodesic endpoint `y = ∇φ*(∇φ(x) + D(∇φ)(x) v)` determined by initial position `x`
and initial primal velocity `v`. -/
def dualGeodesicEndpoint (φ φStar : E → ℝ) (x v : E) : E :=
  gradient φStar (gradient φ x + fderiv ℝ (gradient φ) x v)

/-- Definitional unfolding of `dualGeodesicEndpoint`. -/
theorem dualGeodesicEndpoint_def (φ φStar : E → ℝ) (x v : E) :
    dualGeodesicEndpoint φ φStar x v =
      gradient φStar (gradient φ x + fderiv ℝ (gradient φ) x v) := by rw [dualGeodesicEndpoint]

/-- Pointwise evaluation of `dualGeodesicEndpoint`. -/
@[simp, grind =]
theorem dualGeodesicEndpoint_apply (φ φStar : E → ℝ) (x v : E) :
    dualGeodesicEndpoint φ φStar x v =
      gradient φStar (gradient φ x + fderiv ℝ (gradient φ) x v) := by
  rw [dualGeodesicEndpoint_def]

/-- At `t = 0`, `dualGeodesic φ φStar x y 0 = x`. -/
theorem dualGeodesic_zero {φ φStar : E → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    {x y : E} (hφ_diff : DifferentiableAt ℝ φ x)
    (hφStar_diff : DifferentiableAt ℝ φStar (gradient φ x)) :
    dualGeodesic φ φStar x y 0 = x := by
  rw [dualGeodesic_apply, show (0 : ℝ) • gradient φ y + (1 - (0 : ℝ)) • gradient φ x =
    gradient φ x by simp]
  exact TauCeti.gradient_fenchelConjugate_comp_gradient hφ_conv hφStar hφ_diff hφStar_diff

/-- At `t = 1`, `dualGeodesic φ φStar x y 1 = y`. -/
theorem dualGeodesic_one {φ φStar : E → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    {x y : E} (hφ_diff : DifferentiableAt ℝ φ y)
    (hφStar_diff : DifferentiableAt ℝ φStar (gradient φ y)) :
    dualGeodesic φ φStar x y 1 = y := by
  rw [dualGeodesic_apply, show (1 : ℝ) • gradient φ y + (1 - (1 : ℝ)) • gradient φ x =
    gradient φ y by simp]
  exact TauCeti.gradient_fenchelConjugate_comp_gradient hφ_conv hφStar hφ_diff hφStar_diff

/-- In dual coordinates `η = ∇φ`, the dual geodesic is a straight line:
`gradient φ (dualGeodesic φ φStar x y t) = t • gradient φ y + (1 - t) • gradient φ x`. -/
theorem gradient_dualGeodesic {φ φStar : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    (x y : E) (t : ℝ)
    (hφStar_diff : DifferentiableAt ℝ φStar (t • gradient φ y + (1 - t) • gradient φ x))
    (hφ_diff : DifferentiableAt ℝ φ (dualGeodesic φ φStar x y t)) :
    gradient φ (dualGeodesic φ φStar x y t) = t • gradient φ y + (1 - t) • gradient φ x :=
  TauCeti.gradient_comp_gradient_fenchelConjugate hφ_conv hφ_lsc hφStar hφStar_diff hφ_diff

/-- Derivative of `dualGeodesic φ φStar x y` at any `t : ℝ`. -/
theorem hasDerivAt_dualGeodesic {φ φStar : E → ℝ} {Hinv : E →L[ℝ] E} {x y : E} {t : ℝ}
    (hgrad : HasFDerivAt (gradient φStar) Hinv (t • gradient φ y + (1 - t) • gradient φ x)) :
    HasDerivAt (dualGeodesic φ φStar x y) (Hinv (gradient φ y - gradient φ x)) t := by
  rw [show dualGeodesic φ φStar x y =
    fun s ↦ gradient φStar (s • gradient φ y + (1 - s) • gradient φ x) from
      funext (dualGeodesic_apply φ φStar x y)]
  exact hgrad.comp_hasDerivAt t (hasDerivAt_dual_line (gradient φ x) (gradient φ y) t)

/-- At `t = 0`, the dual geodesic to `y = dualGeodesicEndpoint φ φStar x v` has initial velocity
`v` when `φ` is `C^2` at `x` and `φStar` is differentiable near `gradient φ x`. -/
theorem hasDerivAt_dualGeodesic_zero {φ φStar : E → ℝ} {Hinv : E →L[ℝ] E} {x v : E}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    (hφ_c2 : ContDiffAt ℝ 2 φ x)
    (hφStar_ev : ∀ᶠ θ in 𝓝 (gradient φ x), DifferentiableAt ℝ φStar θ)
    (hφStar_diff : DifferentiableAt ℝ φStar (gradient φ x + fderiv ℝ (gradient φ) x v))
    (hφ_diff : DifferentiableAt ℝ φ (dualGeodesicEndpoint φ φStar x v))
    (hgrad : HasFDerivAt (gradient φStar) Hinv (gradient φ x)) :
    HasDerivAt (dualGeodesic φ φStar x (dualGeodesicEndpoint φ φStar x v)) v 0 := by
  have hcomp_id : gradient φStar ∘ gradient φ =ᶠ[𝓝 x] id := by
    filter_upwards [(hφ_c2.eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt (by decide),
      (hφ_c2.gradient_right (m := 1) le_rfl).continuousAt.preimage_mem_nhds hφStar_ev] with z
      hz hzs
    exact TauCeti.gradient_fenchelConjugate_comp_gradient hφ_conv hφStar hz hzs
  have hd_gradφ := (hφ_c2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hid : Hinv.comp (fderiv ℝ (gradient φ) x) = ContinuousLinearMap.id ℝ E :=
    (hgrad.comp x hd_gradφ.hasFDerivAt).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hcomp_id)
  have hderiv := hasDerivAt_dualGeodesic (by simpa using hgrad :
    HasFDerivAt (gradient φStar) Hinv
      ((0 : ℝ) • gradient φ (dualGeodesicEndpoint φ φStar x v) +
        (1 - (0 : ℝ)) • gradient φ x))
  have hy := TauCeti.gradient_comp_gradient_fenchelConjugate hφ_conv hφ_lsc hφStar
    hφStar_diff hφ_diff
  rw [← dualGeodesicEndpoint_apply] at hy
  rwa [hy, add_sub_cancel_left, show Hinv (fderiv ℝ (gradient φ) x v) = v by
    simpa using DFunLike.congr_fun hid v] at hderiv

/-- **Dual geodesics satisfy the dual-connection geodesic ODE (coordinate-free)**: for a convex,
lower semicontinuous `C^3` potential `φ` with pointwise nondegenerate Hessian bilinear form whose
Legendre conjugate `φStar` is differentiable and has `C^2` gradient, the dual geodesic
`t ↦ ∇φ*(t ∇φ(y) + (1 - t) ∇φ(x))` is an affine geodesic between `x` and `y` with respect to
`dualHessianConnection φ`. -/
theorem isAffineGeodesicBetween_dualGeodesic [FiniteDimensional ℝ E] {φ φStar : E → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_c3 : ContDiff ℝ 3 φ) (hφStar_c2 : ContDiff ℝ 2 (gradient φStar))
    (hφStar_conj : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    (hφStar_diff : Differentiable ℝ φStar)
    (hnd : ∀ z : E, (TauCeti.Manifold.hessianMetricBilin φ z).toBilinForm.Nondegenerate)
    (x y : E) :
    IsAffineGeodesicBetween (dualHessianConnection φ) (dualGeodesic φ φStar x y) x y := by
  have hφ_diff : Differentiable ℝ φ := hφ_c3.differentiable (by decide)
  let γ : ℝ → E := dualGeodesic φ φStar x y
  have hγ_c2 : ContDiff ℝ 2 γ := by
    rw [show γ = fun s ↦ gradient φStar (s • gradient φ y + (1 - s) • gradient φ x) from
      funext (dualGeodesic_apply φ φStar x y)]
    exact hφStar_c2.comp ((contDiff_id.smul contDiff_const).add
      ((contDiff_const.sub contDiff_id).smul contDiff_const))
  have hγ_diff1 : Differentiable ℝ γ := hγ_c2.differentiable (by decide)
  have hγ_diff2 : Differentiable ℝ (deriv γ) := by
    have hf1 := (hγ_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    rw [show deriv γ = fun s ↦ fderiv ℝ γ s 1 from
      funext fun s ↦ (hγ_diff1 s).hasFDerivAt.hasDerivAt.deriv]
    exact fun s ↦ ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).differentiableAt).comp s (hf1 s)
  have hIcc : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨(PaperLib.Manifold.isAffineGeodesicOn_iff_chart hIcc).2
    ⟨(contMDiffOn_iff_contDiffOn).2 hγ_c2.contDiffOn, fun t ht ↦ ?_⟩,
    dualGeodesic_zero hφ_conv hφStar_conj (hφ_diff x) (hφStar_diff _),
    dualGeodesic_one hφ_conv hφStar_conj (hφ_diff y) (hφStar_diff _)⟩
  have hEq1 : EqOn (derivWithin (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) (Set.Icc 0 1)) (deriv γ)
      (Set.Icc 0 1) := fun s hs ↦ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
    exact (hγ_diff1 s).hasDerivAt.hasDerivWithinAt.derivWithin (hIcc s hs)
  have hdd : derivWithin (derivWithin (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) (Set.Icc 0 1))
      (Set.Icc 0 1) t = deriv (deriv γ) t := by
    rw [derivWithin_congr hEq1 (hEq1 ht)]
    exact (hγ_diff2 t).hasDerivAt.hasDerivWithinAt.derivWithin (hIcc t ht)
  rw [hdd, hEq1 ht, christoffelMap_dualHessianConnection]
  refine (hnd (γ t)).1 _ fun w ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_add, add_apply, map_smul, smul_apply,
    smul_eq_mul, TauCeti.Manifold.apply_christoffelSecondKind (hnd (γ t)),
    two_mul_christoffelFirstKind_hessianMetricBilin (hφ_c3.contDiffAt)]
  have hfw_const : ∀ s : ℝ,
      HasDerivAt (fun r ↦ fderiv ℝ φ (γ r) w) ⟪gradient φ y - gradient φ x, w⟫_ℝ s :=
    fun s ↦ by
      rw [show (fun r ↦ fderiv ℝ φ (γ r) w) =
        fun r ↦ ⟪r • gradient φ y + (1 - r) • gradient φ x, w⟫_ℝ from funext fun r ↦ by
          rw [← inner_gradient_left]
          exact congrArg (fun z ↦ ⟪z, w⟫_ℝ)
            (gradient_dualGeodesic hφ_conv hφ_lsc hφStar_conj x y r (hφStar_diff _) (hφ_diff _))]
      have hd := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_dual_line (gradient φ x) (gradient φ y) s)
      convert hd using 1
      · ext r; simp [real_inner_comm]
      · simp [real_inner_comm]
  have hfw_chain : ∀ s : ℝ, HasDerivAt (fun r ↦ fderiv ℝ φ (γ r) w)
      (TauCeti.Manifold.hessianMetricBilin φ (γ s) (deriv γ s) w) s := fun s ↦ by
    have hf := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (γ s)
      ((hφ_c3.fderiv_right (m := 2) (by decide)).differentiable (by decide) (γ s)).hasFDerivAt
    rw [TauCeti.Manifold.hessianMetricBilin_apply, TauCeti.Manifold.hessianMetricForm_def]
    exact hf.comp_hasDerivAt s (hγ_diff1 s).hasDerivAt
  have hderiv_fw : (fun s ↦ TauCeti.Manifold.hessianMetricBilin φ (γ s) (deriv γ s) w) =
      fun _ ↦ ⟪gradient φ y - gradient φ x, w⟫_ℝ :=
    funext fun s ↦ (hfw_chain s).unique (hfw_const s)
  have hbm := funext (TauCeti.Manifold.hessianMetricBilin_def φ)
  have hd_bilin : Differentiable ℝ (TauCeti.Manifold.hessianMetricBilin φ) := by
    rw [hbm]; exact ((hφ_c3.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1)
      (by decide)).differentiable one_ne_zero
  have hc_deriv : HasDerivAt (fun s ↦ TauCeti.Manifold.hessianMetricBilin φ (γ s))
      (fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) (γ t) (deriv γ t)) t :=
    (hd_bilin (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_diff1 t).hasDerivAt
  have hprod := (hc_deriv.clm_apply (hγ_diff2 t).hasDerivAt).clm_apply (hasDerivAt_const t w)
  have hzero : HasDerivAt
      (fun s ↦ TauCeti.Manifold.hessianMetricBilin φ (γ s) (deriv γ s) w) 0 t := by
    rw [hderiv_fw]; exact hasDerivAt_const t _
  have hsum := hprod.unique hzero
  simp only [add_apply, map_zero, add_zero] at hsum
  rw [← show TauCeti.Manifold.hessianCubicForm φ (γ t) (deriv γ t) (deriv γ t) w =
    fderiv ℝ (TauCeti.Manifold.hessianMetricBilin φ) (γ t) (deriv γ t) (deriv γ t) w by
    rw [TauCeti.Manifold.hessianCubicForm_def, hbm]] at hsum
  linarith

/-- Specialization of `isAffineGeodesicBetween_dualGeodesic` where Hessian nondegeneracy follows
from `StrongConvexOn Set.univ m φ` (`0 < m`). -/
theorem isAffineGeodesicBetween_dualGeodesic_of_strongConvexOn [FiniteDimensional ℝ E]
    {φ φStar : E → ℝ} {m : ℝ} (hm : 0 < m) (hφ_sc : StrongConvexOn Set.univ m φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_c3 : ContDiff ℝ 3 φ)
    (hφStar_c2 : ContDiff ℝ 2 (gradient φStar))
    (hφStar_conj : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    (hφStar_diff : Differentiable ℝ φStar) (x y : E) :
    IsAffineGeodesicBetween (dualHessianConnection φ) (dualGeodesic φ φStar x y) x y :=
  isAffineGeodesicBetween_dualGeodesic (hφ_sc.convexOn (fun _ ↦ by positivity)) hφ_lsc hφ_c3
    hφStar_c2 hφStar_conj hφStar_diff
    (fun z ↦ nondegenerate_hessianMetricBilin_of_strongConvexOn hm hφ_sc
      ((hφ_c3.of_le (by decide)).contDiffAt (x := z)))
    x y

end DualGeodesics

/-! ### Section 4: Bregman Proximal Operators Follow Dual Geodesics -/

section BregmanProximalGeodesics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x` is a Bregman proximal step from `xPrev` with step-size weight `ρ` for objective `f` and
Bregman generator `φ` if `x` minimizes `z ↦ f z + ρ * bregmanDivergence φ z xPrev` over `E`. -/
def IsBregmanProxStep (f φ : E → ℝ) (ρ : ℝ) (xPrev x : E) : Prop :=
  IsMinOn (fun z ↦ f z + ρ * bregmanDivergence φ z xPrev) Set.univ x

/-- Definitional unfolding of `IsBregmanProxStep`. -/
theorem isBregmanProxStep_def (f φ : E → ℝ) (ρ : ℝ) (xPrev x : E) :
    IsBregmanProxStep f φ ρ xPrev x ↔
      IsMinOn (fun z ↦ f z + ρ * bregmanDivergence φ z xPrev) Set.univ x := Iff.rfl

/-- `simp`-normal unfolding of `IsBregmanProxStep`. -/
@[simp, grind =]
theorem isBregmanProxStep_iff (f φ : E → ℝ) (ρ : ℝ) (xPrev x : E) :
    IsBregmanProxStep f φ ρ xPrev x ↔
      IsMinOn (fun z ↦ f z + ρ * bregmanDivergence φ z xPrev) Set.univ x := Iff.rfl

private lemma convexOn_bregmanDivergence_left {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (xPrev : E) : ConvexOn ℝ Set.univ (fun z ↦ bregmanDivergence φ z xPrev) := by
  rw [show (fun z ↦ bregmanDivergence φ z xPrev) = Optimization.bregmanProxObj φ 0 1 xPrev from
    funext fun z ↦ by simp [Optimization.bregmanProxObj_def]]
  exact Optimization.convexOn_bregmanProxObj 0 xPrev hφ zero_le_one

/-- **Bridge to `Optimization.bregmanProxObj`**: for convex `f, φ` differentiable at `x` and
`0 ≤ ρ`, `x` is a Bregman proximal step iff `x` minimizes the linearized objective
`Optimization.bregmanProxObj φ (fderiv ℝ f x) ρ xPrev` over `Set.univ`. -/
theorem isBregmanProxStep_iff_isMinOn_bregmanProxObj {f φ : E → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf_conv : ConvexOn ℝ Set.univ f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    {xPrev x : E} (hf_diff : DifferentiableAt ℝ f x) (hφ_diff : DifferentiableAt ℝ φ x) :
    IsBregmanProxStep f φ ρ xPrev x ↔
      IsMinOn (Optimization.bregmanProxObj φ (fderiv ℝ f x) ρ xPrev) Set.univ x := by
  let F : E → ℝ := fun z ↦ f z + ρ * bregmanDivergence φ z xPrev
  have hF_conv := hf_conv.add ((convexOn_bregmanDivergence_left hφ_conv xPrev).smul hρ)
  have hF_deriv : HasFDerivWithinAt F
      (fderiv ℝ f x + ρ • (fderiv ℝ φ x - fderiv ℝ φ xPrev)) Set.univ x := by
    have hb : HasFDerivAt (fun z ↦ bregmanDivergence φ z xPrev)
        (fderiv ℝ φ x - fderiv ℝ φ xPrev) x := by
      convert Optimization.hasFDerivAt_bregmanProxObj 0 1 xPrev hφ_diff.hasFDerivAt using 1
      · ext z; simp [Optimization.bregmanProxObj_def]
      · simp
    exact (hf_diff.hasFDerivAt.add (hb.const_smul ρ)).hasFDerivWithinAt
  have hF_iff : IsMinOn F Set.univ x ↔
      ∀ z : E, 0 ≤ (fderiv ℝ f x + ρ • (fderiv ℝ φ x - fderiv ℝ φ xPrev)) (z - x) := by
    refine ⟨fun hmin z ↦ ?_, fun hvi z _ ↦ ?_⟩
    · set g : ℝ → ℝ := fun t ↦ F (x + t • (z - x))
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
      have hF0 : HasFDerivAt F (fderiv ℝ f x + ρ • (fderiv ℝ φ x - fderiv ℝ φ xPrev))
          (x + (0 : ℝ) • (z - x)) := by simpa [hasFDerivWithinAt_univ] using hF_deriv
      have hg : HasDerivWithinAt g
          ((fderiv ℝ f x + ρ • (fderiv ℝ φ x - fderiv ℝ φ xPrev)) (z - x)) (Ioi 0) 0 := by
        simpa only [Function.comp_def] using (hF0.comp_hasDerivAt 0 hline).hasDerivWithinAt
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg)
        (mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin (mem_univ _))) ht.le
    · change F x ≤ F z
      have htan := (strongConvexOn_zero.mpr hF_conv).add_add_le_of_hasFDerivWithinAt (mem_univ x)
        (mem_univ z) hF_deriv
      simp only [Pi.add_apply, smul_eq_mul, zero_div, zero_mul, add_zero] at htan
      linarith [hvi z]
  rw [isBregmanProxStep_iff]; change IsMinOn F Set.univ x ↔ _
  rw [hF_iff, Optimization.isMinOn_bregmanProxObj_iff_variational hφ_conv hρ (mem_univ x)
    hφ_diff.hasFDerivAt.hasFDerivWithinAt]
  simp only [mem_univ, forall_const, add_apply, smul_apply, smul_eq_mul]

/-- **Variational characterization of `IsBregmanProxStep`** via
`Optimization.isMinOn_bregmanProxObj_iff_variational`. -/
theorem isBregmanProxStep_iff_variational [CompleteSpace E] {f φ : E → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf_conv : ConvexOn ℝ Set.univ f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    {xPrev x : E} (hf_diff : DifferentiableAt ℝ f x) (hφ_diff : DifferentiableAt ℝ φ x) :
    IsBregmanProxStep f φ ρ xPrev x ↔
      ∀ z : E, 0 ≤ ⟪gradient f x, z - x⟫_ℝ + ρ * ⟪gradient φ x - gradient φ xPrev, z - x⟫_ℝ := by
  rw [isBregmanProxStep_iff_isMinOn_bregmanProxObj hρ hf_conv hφ_conv hf_diff hφ_diff,
    Optimization.isMinOn_bregmanProxObj_iff_variational hφ_conv hρ (mem_univ x)
      hφ_diff.hasFDerivAt.hasFDerivWithinAt]
  simp only [mem_univ, forall_const, sub_apply, inner_sub_left, inner_gradient_left]

/-- **First-order optimality of the Bregman proximal operator**: for `0 < ρ` and convex
differentiable `f, φ` on a real Hilbert space `E`, `x` is a Bregman proximal step from `xPrev` if
and only if the dual-coordinate geodesic velocity `∇φ(x) - ∇φ(xPrev)` equals `-(1 / ρ) • ∇f(x)`. -/
theorem isBregmanProxStep_iff_grad_eq [CompleteSpace E] {f φ : E → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf_conv : ConvexOn ℝ Set.univ f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hf_diff : Differentiable ℝ f) (hφ_diff : Differentiable ℝ φ) (xPrev x : E) :
    IsBregmanProxStep f φ ρ xPrev x ↔
      gradient φ x - gradient φ xPrev = -(1 / ρ) • gradient f x := by
  let g : E := gradient f x + ρ • (gradient φ x - gradient φ xPrev)
  have hvi : IsBregmanProxStep f φ ρ xPrev x ↔ g = 0 := by
    rw [isBregmanProxStep_iff_variational hρ.le hf_conv hφ_conv (hf_diff x) (hφ_diff x)]
    refine ⟨fun h ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_, fun hg0 z ↦ ?_⟩
    · have hp := h (x + g); rw [add_sub_cancel_left] at hp
      have hm := h (x - g); rw [sub_sub_cancel_left, inner_neg_right, inner_neg_right] at hm
      have hsum : ⟪g, g⟫_ℝ = ⟪gradient f x, g⟫_ℝ + ρ * ⟪gradient φ x - gradient φ xPrev, g⟫_ℝ := by
        simp only [g, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      linarith
    · have h0 : ⟪g, z - x⟫_ℝ = 0 := by rw [hg0, inner_zero_left]
      simp only [g, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h0; linarith
  rw [hvi]; have hρ_ne : ρ ≠ 0 := hρ.ne'
  refine ⟨fun hg0 ↦ ?_, fun hvel ↦ ?_⟩
  · calc gradient φ x - gradient φ xPrev
        = ρ⁻¹ • (ρ • (gradient φ x - gradient φ xPrev)) := by
          rw [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
      _ = -(1 / ρ) • gradient f x := by
          rw [eq_neg_of_add_eq_zero_right hg0, one_div, smul_neg, neg_smul]
  · simp [g, show ρ • (gradient φ x - gradient φ xPrev) = -gradient f x by
      rw [hvel, one_div, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hρ_ne, one_smul]]

/-- **Mirror descent step optimality**: minimizing the linearized Bregman objective
`z ↦ ⟪z, gradient f xPrev⟫_ℝ + ρ * bregmanDivergence φ z xPrev` over `E` is equivalent to
`gradient φ x - gradient φ xPrev = -(1 / ρ) • gradient f xPrev`. -/
theorem isMirrorDescentStep_iff_grad_eq [CompleteSpace E] {f φ : E → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_diff : Differentiable ℝ φ)
    (xPrev x : E) :
    IsMinOn (fun z ↦ ⟪z, gradient f xPrev⟫_ℝ + ρ * bregmanDivergence φ z xPrev) Set.univ x ↔
      gradient φ x - gradient φ xPrev = -(1 / ρ) • gradient f xPrev := by
  let ℓ : E → ℝ := fun z ↦ ⟪z, gradient f xPrev⟫_ℝ
  have hℓ_conv : ConvexOn ℝ Set.univ ℓ := ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
    simp only [ℓ, inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, le_rfl]⟩
  have hℓ_deriv : ∀ z : E,
      HasFDerivAt ℓ (InnerProductSpace.toDual ℝ E (gradient f xPrev)) z := fun _ ↦ by
    rw [show ℓ = (fun w : E ↦ ⟪gradient f xPrev, w⟫_ℝ) from
      funext fun w ↦ (real_inner_comm w _).symm]
    exact (InnerProductSpace.toDual ℝ E (gradient f xPrev)).hasFDerivAt
  have h := isBregmanProxStep_iff_grad_eq hρ hℓ_conv hφ_conv
    (fun z ↦ (hℓ_deriv z).differentiableAt) hφ_diff xPrev x
  rwa [show gradient ℓ x = gradient f xPrev from
    (InnerProductSpace.toDual ℝ E).injective (by rw [toDual_gradient, (hℓ_deriv x).fderiv])] at h

/-- **Euclidean proximal step optimality**: specializing `φ(z) = (1 / 2) * ‖z‖ ^ 2` gives
`IsMinOn (fun z ↦ f z + (ρ / 2) * ‖z - xPrev‖ ^ 2) Set.univ x ↔`
`x - xPrev = -(1 / ρ) • gradient f x`. -/
theorem isEuclideanProxStep_iff_grad_eq [CompleteSpace E] {f : E → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (xPrev x : E) :
    IsMinOn (fun z ↦ f z + (ρ / 2) * ‖z - xPrev‖ ^ 2) Set.univ x ↔
      x - xPrev = -(1 / ρ) • gradient f x := by
  let φ : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hφ_conv : ConvexOn ℝ Set.univ φ :=
    (Optimization.strongConvexOn_half_norm_sq convex_univ).convexOn (fun _ ↦ by positivity)
  have hφ_deriv : ∀ z : E, HasFDerivAt φ (InnerProductSpace.toDual ℝ E z) z := fun z ↦ by
    convert hasFDerivAt_half_norm_sq z using 1; ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hφ_grad (z : E) : gradient φ z = z :=
    (InnerProductSpace.toDual ℝ E).injective (by rw [toDual_gradient, (hφ_deriv z).fderiv])
  rw [show (fun z ↦ f z + (ρ / 2) * ‖z - xPrev‖ ^ 2) =
    fun z ↦ f z + ρ * bregmanDivergence φ z xPrev from funext fun z ↦ by
      rw [bregmanDivergence_half_norm_sq]; ring]
  have h := isBregmanProxStep_iff_grad_eq hρ hf_conv hφ_conv hf_diff
    (fun z ↦ (hφ_deriv z).differentiableAt) xPrev x
  rwa [hφ_grad x, hφ_grad xPrev] at h

/-- **Bregman proximal step via conjugate gradient**: under Fenchel conjugacy, a Bregman proximal
step `x` from `xPrev` satisfies `x = gradient φStar (gradient φ xPrev - (1 / ρ) • gradient f x)`.
-/
theorem eq_gradient_fenchelConjugate_sub_of_isBregmanProxStep [CompleteSpace E]
    {f φ φStar : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hf_diff : Differentiable ℝ f) (hφ_diff : Differentiable ℝ φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    {xPrev x : E} (hφStar_diff : DifferentiableAt ℝ φStar (gradient φ x))
    (hstep : IsBregmanProxStep f φ ρ xPrev x) :
    x = gradient φStar (gradient φ xPrev - (1 / ρ) • gradient f x) := by
  have hvel := (isBregmanProxStep_iff_grad_eq hρ hf_conv hφ_conv hf_diff hφ_diff xPrev x).mp hstep
  rw [← show gradient φ x = gradient φ xPrev - (1 / ρ) • gradient f x by
    rw [sub_eq_iff_eq_add.mp hvel, add_comm, sub_eq_add_neg, neg_smul]]
  exact (TauCeti.gradient_fenchelConjugate_comp_gradient hφ_conv hφStar
    (hφ_diff x) hφStar_diff).symm

/-- **Bregman proximal operators follow dual geodesics**: for a Bregman proximal step `x` from
`xPrev`, the dual-coordinate image `s ↦ hessianDualCoord φ (dualGeodesic φ φStar xPrev x s)` of
the connecting dual geodesic has constant velocity `-(1 / ρ) • gradient f x` at every `t : ℝ`. -/
theorem hasDerivAt_hessianDualCoord_dualGeodesic_of_isBregmanProxStep [CompleteSpace E]
    {f φ φStar : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ f) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hf_diff : Differentiable ℝ f) (hφ_diff : Differentiable ℝ φ)
    (hφStar : ∀ θ, (φStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (φ z : EReal)) θ)
    (hφStar_diff : Differentiable ℝ φStar)
    {xPrev x : E} (hstep : IsBregmanProxStep f φ ρ xPrev x) (t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.Manifold.hessianDualCoord φ (dualGeodesic φ φStar xPrev x s))
      (-(1 / ρ) • gradient f x) t := by
  have hvel := (isBregmanProxStep_iff_grad_eq hρ hf_conv hφ_conv hf_diff hφ_diff xPrev x).mp hstep
  rw [show (fun s ↦ TauCeti.Manifold.hessianDualCoord φ (dualGeodesic φ φStar xPrev x s)) =
    fun s ↦ s • gradient φ x + (1 - s) • gradient φ xPrev from funext fun s ↦ by
      rw [TauCeti.Manifold.hessianDualCoord_def]
      exact gradient_dualGeodesic hφ_conv hφ_lsc hφStar xPrev x s (hφStar_diff _) (hφ_diff _),
    ← hvel]
  exact hasDerivAt_dual_line (gradient φ xPrev) (gradient φ x) t

end BregmanProximalGeodesics

end Papers.arxiv_1812_04634
