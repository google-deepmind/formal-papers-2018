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

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.GeodesicConvexFunction
public import Papers.arxiv_1808_04789.Definitions

import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Curvature
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Statement-Discrepancy Counterexamples and Repairs

Formalizes counterexamples to three compiled source claims in Absos Ali Shaikh and Chandan Kumar
Mondal, *Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete
Riemannian manifold* (`arXiv:1808.04789v1`), together with the repaired complete-manifold
first-order convexity characterization:

1. **Definition 2.2 tangent-vector typo (Section 2)**:
   `not_geodesicConvexity_gradExpGrad_counterexample` exhibits `u(x) = ‖x‖²` on `ℝ²` as a smooth
   geodesically convex function violating `⟪∇u(x), X⟫ ≤ u(exp_x(∇u(x))) - u(x)` at `x = e₀`,
   `X = 10 • e₀`; `geodesicConvexity_inner_mgradient_le_exp` states the repaired equivalence
   with `exp_x(X)`.
2. **Unamended Theorem 2(i) (Eq. (6), Section 3)**:
   `not_compactSpace_counterexample_theorem2_i` exhibits on complete non-compact `ℝ²` the bounded
   smooth vector field `X(x) = arctan(x₀) e₀` (`‖X‖ ≤ π/2`), `λ = 0`, `μ = 1 > 1/2`, and
   `η_x(v) = v₀ / √(1 + x₀²)`, satisfying `Ric + (1/2) ℒ_X g ≥ λ g + μ (η ⊗ η)`.
3. **Unamended Theorem 6 (Section 4, missing `"non-trivial"` on conformal field)**:
   `not_isShrinking_or_isSteady_counterexample_theorem_main201` constructs the compact, connected,
   Hausdorff, boundaryless, complete `4`-dimensional Riemannian product `Σ₂ × Σ₂` of two closed
   genus-`2` hyperbolic surfaces (`Ric = -g`, `R = -4`), which with `f = 0`, `ρ = -1 ≤ 0`, `σ = 0`,
   and `λ = -5` is a compact gradient `ρ`-Einstein soliton with conformal gradient `∇f = 0` that
   is expanding (`λ < 0`), refuting the unamended shrinking-or-steady conclusion.

## Main declarations (in `Papers.arxiv_1808_04789`)

* `not_geodesicConvexity_gradExpGrad_counterexample`
* `geodesicConvexity_inner_mgradient_le_exp`
* `not_compactSpace_counterexample_theorem2_i`
* `not_isShrinking_or_isSteady_counterexample_theorem_main201`

## Source correspondence

* `arXiv:1808.04789v1`:
  * Section 2, Definition 2.2: `not_geodesicConvexity_gradExpGrad_counterexample`,
    `geodesicConvexity_inner_mgradient_le_exp`.
  * Section 3, Theorem 2(i) (`Eq. (6)`): `not_compactSpace_counterexample_theorem2_i`.
  * Section 4, Theorem 6: `not_isShrinking_or_isSteady_counterexample_theorem_main201`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical discussion of all three items.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold MatrixGroups Real RealInnerProductSpace Topology
open scoped UpperHalfPlane

namespace Papers.arxiv_1808_04789

section GeodesicConvexityErratum

/-- **Counterexample to Definition 2.2's displayed inequality (Section 2)**: on
`EuclideanSpace ℝ (Fin 2)`, `u(x) = ‖x‖²` is smooth and geodesically convex, yet at `x = e₀` and
`X = 10 • e₀` one has `u(exp_x(∇u(x))) - u(x) = 8 < 20 = ⟪∇u(x), X⟫`. -/
theorem not_geodesicConvexity_gradExpGrad_counterexample :
    let V := EuclideanSpace ℝ (Fin 2)
    let u : V → ℝ := fun x ↦ ‖x‖ ^ 2
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ u ∧
      IsGeodesicallyConvex 𝓘(ℝ, V) V u ∧
      ∃ (x : V) (X : TangentSpace 𝓘(ℝ, V) x),
        u (riemannianExp 𝓘(ℝ, V) V x (mgradient 𝓘(ℝ, V) u x)) - u x <
          ⟪mgradient 𝓘(ℝ, V) u x, X⟫_ℝ := by
  intro V u
  have hu_cd : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ u := (contDiff_norm_sq ℝ (E := V)).contMDiff
  have hu_conv : IsGeodesicallyConvex 𝓘(ℝ, V) V u :=
    Riemannian.geodesicallyConvex_norm_sq_euclidean2.1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : V := b 0
  have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 0
  have hgrad_from (x : V) :
      NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, V) u x) = (2 : ℝ) • x := by
    apply ext_inner_right ℝ
    intro w
    let w' : TangentSpace 𝓘(ℝ, V) x := (NormedSpace.fromTangentSpace x).symm w
    have hw : NormedSpace.fromTangentSpace x w' = w := by simp [w']
    rw [← hw, ← inner_tangentSpace_vectorSpace (F := V), inner_mgradient,
      show mvfderiv 𝓘(ℝ, V) u x = mfderiv 𝓘(ℝ, V) 𝓘(ℝ) u x from rfl, mfderiv_eq_fderiv]
    have hfd : HasFDerivAt u (2 • innerSL ℝ x) x := by
      simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [hfd.fderiv]
    change (2 • innerSL ℝ x) (NormedSpace.fromTangentSpace x w') = _
    rw [hw]
    simp [smul_apply, real_inner_smul_left]
  let x : V := e₀
  let X : TangentSpace 𝓘(ℝ, V) x := (5 : ℝ) • mgradient 𝓘(ℝ, V) u x
  refine ⟨hu_cd, hu_conv, x, X, ?_⟩
  rw [riemannianExp_model_space, hgrad_from x]
  have hexp : x + (2 : ℝ) • x = (3 : ℝ) • x := by module
  have hu_x : u x = 1 := by simp [u, x, he₀_norm]
  have hu_3x : u ((3 : ℝ) • x) = 9 := by
    simp only [u, norm_smul, Real.norm_ofNat, he₀_norm, mul_one, x]
    norm_num
  have hinner : ⟪mgradient 𝓘(ℝ, V) u x, X⟫_ℝ = 20 := by
    dsimp [X]
    rw [real_inner_smul_right, inner_tangentSpace_vectorSpace (F := V), hgrad_from x,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [x, he₀_norm, one_pow]
    norm_num
  rw [hexp, hu_3x, hu_x, hinner]
  norm_num

/-- **Repaired Definition 2.2 (Section 2)**: on a complete boundaryless smooth Riemannian
manifold `(M, g)`, a differentiable function `u : M → ℝ` is geodesically convex if and only if
`⟪∇u(x), X⟫ ≤ u(exp_x(X)) - u(x)` for all `x : M` and `X ∈ T_x M`. -/
theorem geodesicConvexity_inner_mgradient_le_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {u : M → ℝ} (hu : MDifferentiable I 𝓘(ℝ) u) :
    IsGeodesicallyConvex I M u ↔
      ∀ (x : M) (X : TangentSpace I x),
        ⟪mgradient I u x, X⟫_ℝ ≤ u (riemannianExp I M x X) - u x := by
  rw [isGeodesicallyConvex_iff_inner_mgradient_le hu]
  refine forall_congr' fun x ↦ ?_
  have hexp : expDomain I M x = univ :=
    expDomain_eq_univ_iff.mpr
      ((completeSpace_iff_isGeodesicallyCompleteAt (I := I) x).mp inferInstance)
  simp [hexp]

end GeodesicConvexityErratum

section Theorem2iErratum

/-- **Counterexample to unamended Theorem 2(i) (Eq. (6), Section 3)**: on the complete non-compact
plane `M = EuclideanSpace ℝ (Fin 2)`, `X(x) = arctan(x 0) e₀`, `B = π / 2`, `λ = 0`, `μ = 1`,
`c = 1 / 2`, and `η_x(v) = v₀ / √(1 + (x 0)²)` satisfy `Ric + (1 / 2) ℒ_X g ≥ λ g + μ (η ⊗ η)`,
`‖X‖ ≤ B`, `λ ≥ 0`, and `μ > c > 0`, yet `¬ CompactSpace M`. -/
theorem not_compactSpace_counterexample_theorem2_i :
    let M := EuclideanSpace ℝ (Fin 2)
    2 ≤ Module.finrank ℝ M ∧ CompleteSpace M ∧ Nonempty M ∧
      IsManifold 𝓘(ℝ, M) ∞ M ∧ IsRiemannianManifold 𝓘(ℝ, M) M ∧
      ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, M) x) (B : ℝ) (lam mu : M → ℝ)
        (eta : (x : M) → TangentSpace 𝓘(ℝ, M) x →L[ℝ] ℝ) (c : ℝ),
        ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M).tangent ∞ (T% X) ∧ (∀ x, ‖X x‖ ≤ B) ∧
          ContMDiff 𝓘(ℝ, M) 𝓘(ℝ) ∞ lam ∧ ContMDiff 𝓘(ℝ, M) 𝓘(ℝ) ∞ mu ∧
          Continuous (fun p : TangentBundle 𝓘(ℝ, M) M ↦ eta p.1 p.2) ∧
          0 < c ∧ (∀ x, 0 ≤ lam x) ∧ (∀ x, c < mu x) ∧
          (∀ (x : M) (v : TangentSpace 𝓘(ℝ, M) x),
            lam x * ‖v‖ ^ 2 + mu x * (eta x v) ^ 2 ≤
              (leviCivitaConnection 𝓘(ℝ, M) M).ricciTensor x v v +
                (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, M) X x v v) ∧
          ¬ CompactSpace M := by
  intro M
  have hdim : 2 ≤ Module.finrank ℝ M := by rw [finrank_euclideanSpace_fin]
  let L : M →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : M := b 0
  have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 0
  let W : M → M := fun x ↦ Real.arctan (L x) • e₀
  let X : (x : M) → TangentSpace 𝓘(ℝ, M) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, M) x).symm (W x)
  let B : ℝ := Real.pi / 2
  let lam : M → ℝ := fun _ ↦ 0
  let mu : M → ℝ := fun _ ↦ 1
  let c : ℝ := 1 / 2
  let eta : (x : M) → TangentSpace 𝓘(ℝ, M) x →L[ℝ] ℝ :=
    fun x ↦ (1 / Real.sqrt (1 + (L x) ^ 2)) •
      (L.comp (tangentSpaceCastModel 𝓘(ℝ, M) x).toContinuousLinearMap)
  have hW_cd : ContDiff ℝ ∞ W :=
    (Real.contDiff_arctan.comp L.contDiff).smul contDiff_const
  have hX_cd : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M).tangent ∞ (T% X) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    change ContDiff ℝ ∞ fun x : M ↦
      (tangentSpaceCastModel 𝓘(ℝ, M) x) ((tangentSpaceCastModel 𝓘(ℝ, M) x).symm (W x))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact hW_cd
  have hXB : ∀ x : M, ‖X x‖ ≤ B := fun x ↦ by
    have hnorm : ‖X x‖ = ‖W x‖ := by
      dsimp [X]
      rw [norm_tangentSpace_vectorSpace]
      rfl
    rw [hnorm]
    dsimp [W]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (L x),
      Real.arctan_lt_pi_div_two (L x)⟩).le
  have heta_cont : Continuous (fun p : TangentBundle 𝓘(ℝ, M) M ↦ eta p.1 p.2) := by
    have htb : Continuous (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, M)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, M)).continuous
    have hproj : Continuous (fun p : TangentBundle 𝓘(ℝ, M) M ↦ p.1) :=
      (continuous_fst.comp htb).congr fun _ ↦ rfl
    have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ, M) M ↦
        tangentSpaceCastModel 𝓘(ℝ, M) p.1 p.2) :=
      (continuous_snd.comp htb).congr fun _ ↦ rfl
    have hfun : (fun p : TangentBundle 𝓘(ℝ, M) M ↦ eta p.1 p.2) =
        fun p : TangentBundle 𝓘(ℝ, M) M ↦
          (1 / Real.sqrt (1 + (L p.1) ^ 2)) * L (tangentSpaceCastModel 𝓘(ℝ, M) p.1 p.2) := by
      ext p
      simp [eta, smul_apply, smul_eq_mul]
    rw [hfun]
    refine Continuous.mul ?_ (L.continuous.comp hsnd)
    exact continuous_const.div
      ((continuous_const.add ((L.continuous.comp hproj).pow 2)).sqrt)
      fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hineq : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, M) x),
      lam x * ‖v‖ ^ 2 + mu x * (eta x v) ^ 2 ≤
        (leviCivitaConnection 𝓘(ℝ, M) M).ricciTensor x v v +
          (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, M) X x v v := fun x v ↦ by
    have hric : (leviCivitaConnection 𝓘(ℝ, M) M).ricciTensor x v v = 0 := by
      rw [ricciTensor_leviCivitaConnection_model_space]
      simp
    let u : M := tangentSpaceCastModel 𝓘(ℝ, M) x v
    have hX_diff : DifferentiableAt ℝ X x := hW_cd.differentiable (by simp) x
    have hfderiv_W : fderiv ℝ W x u = ((1 / (1 + (L x) ^ 2)) * L u) • e₀ := by
      have harctan : HasDerivAt Real.arctan (1 / (1 + (L x) ^ 2)) (L x) :=
        Real.hasDerivAt_arctan (L x)
      have hcomp : HasFDerivAt (fun y : M ↦ Real.arctan (L y))
          ((1 / (1 + (L x) ^ 2)) • L) x :=
        harctan.comp_hasFDerivAt x L.hasFDerivAt
      have hd : HasFDerivAt W (((1 / (1 + (L x) ^ 2)) • L).smulRight e₀) x :=
        hcomp.smul_const e₀
      rw [hd.fderiv]
      simp [smul_eq_mul]
    have hconn : tangentSpaceCastModel 𝓘(ℝ, M) x (leviCivitaConnection 𝓘(ℝ, M) M X x v) =
        fderiv ℝ W x u := by
      have hv_eq : (tangentSpaceCastModel 𝓘(ℝ, M) x).symm u = v := by simp [u]
      rw [← hv_eq]
      exact leviCivitaConnection_eq_fderiv_model_space hX_diff u
    have hinner_conn :
        ⟪leviCivitaConnection 𝓘(ℝ, M) M X x v, v⟫_ℝ = (L u) ^ 2 / (1 + (L x) ^ 2) := by
      rw [inner_tangentSpace_vectorSpace (F := M),
        show NormedSpace.fromTangentSpace x v = u from rfl]
      change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, M) x (leviCivitaConnection 𝓘(ℝ, M) M X x v)) u = _
      rw [hconn, hfderiv_W, real_inner_smul_left]
      have he₀_eq : e₀ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [e₀, b]
      have he₀u : inner ℝ e₀ u = L u := by
        rw [he₀_eq, EuclideanSpace.inner_single_left]
        simp
        rfl
      rw [he₀u]
      ring
    have hlie : (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, M) X x v v = (L u) ^ 2 / (1 + (L x) ^ 2) := by
      have hswap : ⟪v, (leviCivitaConnection 𝓘(ℝ, M) M) X x v⟫_ℝ =
          ⟪(leviCivitaConnection 𝓘(ℝ, M) M) X x v, v⟫_ℝ := real_inner_comm _ _
      rw [lieDerivMetric_apply, hswap, hinner_conn]
      ring
    have heta_sq : (eta x v) ^ 2 = (L u) ^ 2 / (1 + (L x) ^ 2) := by
      have hpos : 0 < 1 + (L x) ^ 2 := by positivity
      have happly : eta x v = (1 / Real.sqrt (1 + (L x) ^ 2)) * L u := by
        simp [eta, u, smul_apply, smul_eq_mul]
      rw [happly, mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
      ring
    rw [hric, zero_add, hlie, heta_sq]
    dsimp [lam, mu]
    ring_nf
    exact le_rfl
  have hnc : ¬ CompactSpace M := by
    intro hcomp
    obtain ⟨C, _, hC⟩ := (isCompact_univ (X := M)).isBounded.exists_pos_norm_le
    have hmem : (C + 1 : ℝ) • e₀ ∈ (univ : Set M) := mem_univ _
    have hle := hC _ hmem
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hle
    linarith
  exact ⟨hdim, inferInstance, inferInstance, inferInstance, inferInstance,
    X, B, lam, mu, eta, c, hX_cd, hXB, contMDiff_const, contMDiff_const, heta_cont,
    by norm_num [c], fun _ ↦ le_rfl, fun _ ↦ by norm_num [c, mu], hineq, hnc⟩

end Theorem2iErratum

section Main201Erratum

/-- Closed orientable hyperbolic surface of genus `2`, defined as a nominal `def` (not `abbrev`)
so it does not inherit `ChartedSpace ℂ` and can carry `ChartedSpace ℍ` without typeclass
diamonds before forming `ChartedSpace.comp ℂ ℍ`. -/
private def Surf2 : Type :=
  MulAction.orbitRel.Quotient (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ

private lemma inner_complex_mul_left (c u v : ℂ) :
    inner ℝ (c * u) (c * v) = Complex.normSq c * inner ℝ u v := by
  simp only [Complex.inner, map_mul]
  have hre : ((c * v) * (starRingEnd ℂ c * starRingEnd ℂ u)).re =
      ((c * starRingEnd ℂ c) * (v * starRingEnd ℂ u)).re := by ring_nf
  rw [hre, Complex.mul_conj, Complex.re_ofReal_mul]

private lemma complex_normSq_smulDeriv (g : SL(2, ℝ)) (z : ℍ) :
    Complex.normSq (Matrix.ProjectiveSpecialLinearGroup.smulDeriv (g : PSL(2, ℝ)) z) =
      (Complex.normSq
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (z : ℂ)) ^ 2)⁻¹ := by
  rw [Matrix.SpecialLinearGroup.smulDeriv_coe, Complex.normSq_inv, map_pow]

private def pslToIsomFun (q : PSL(2, ℝ)) : TauCeti.Isom 𝓘(ℝ, ℂ) ℍ where
  toFun z := q • z
  invFun z := q⁻¹ • z
  left_inv z := inv_smul_smul q z
  right_inv z := smul_inv_smul q z
  contMDiff_toFun := by
    have hsmul : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun z : ℍ ↦ q • z) :=
      contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) q
    intro z
    rw [contMDiffAt_iff]
    exact ⟨hsmul.continuous.continuousAt,
      (hsmul.contMDiffAt.contDiffAt_writtenInExtChartAt.restrict_scalars ℝ).contDiffWithinAt⟩
  contMDiff_invFun := by
    have hsmul : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun z : ℍ ↦ q⁻¹ • z) :=
      contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) q⁻¹
    intro z
    rw [contMDiffAt_iff]
    exact ⟨hsmul.continuous.continuousAt,
      (hsmul.contMDiffAt.contDiffAt_writtenInExtChartAt.restrict_scalars ℝ).contDiffWithinAt⟩
  inner_mfderiv' z v w := by
    change TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner (q • z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℍ ↦ q • y) z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℍ ↦ q • y) z w) =
      TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner z v w
    rw [_root_.UpperHalfPlane.poincareRiemannianMetric_inner,
      _root_.UpperHalfPlane.poincareRiemannianMetric_inner]
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℍ ↦ q • y) z := by
      have hsmul : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (fun y : ℍ ↦ q • y) :=
        contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) q
      have hcd : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (fun y : ℍ ↦ q • y))
          (extChartAt 𝓘(ℝ, ℂ) z z) :=
        hsmul.contMDiffAt.contDiffAt_writtenInExtChartAt.restrict_scalars ℝ
      exact (contMDiffAt_iff.mpr
        ⟨hsmul.continuous.continuousAt, hcd.contDiffWithinAt⟩).mdifferentiableAt (by simp)
    have hcast (u : TangentSpace 𝓘(ℝ, ℂ) z) :
        tangentSpaceCastModel 𝓘(ℝ, ℂ) (q • z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℍ ↦ q • y) z u) =
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv q z *
            tangentSpaceCastModel 𝓘(ℝ, ℂ) z u := by
      rw [hmd.tangentSpaceCastModel_mfderiv_apply]
      have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (fun y : ℍ ↦ q • y) =ᶠ[𝓝 (z : ℂ)]
          fun w' : ℂ ↦ ((q • UpperHalfPlane.ofComplex w' : ℍ) : ℂ) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos]
          with w' hw'
        have hright : ((extChartAt 𝓘(ℝ, ℂ) z).symm w' : ℂ) = w' :=
          (extChartAt 𝓘(ℝ, ℂ) z).right_inv (by simpa using hw')
        have hofc : ((UpperHalfPlane.ofComplex w' : ℍ) : ℂ) = w' :=
          congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hw')
        have heq_hh : (extChartAt 𝓘(ℝ, ℂ) z).symm w' = UpperHalfPlane.ofComplex w' :=
          UpperHalfPlane.coe_injective (hright.trans hofc.symm)
        simp only [writtenInExtChartAt, Function.comp_apply, heq_hh]
        rfl
      have hchart : extChartAt 𝓘(ℝ, ℂ) z z = (z : ℂ) := by simp
      have hderiv := (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul q
        z).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      rw [hchart, hloc.fderiv_eq, hderiv.fderiv]
      simp [mul_comm]
    rw [hcast v, hcast w, inner_complex_mul_left]
    induction q using QuotientGroup.induction_on with | _ g =>
    have him : ((g : PSL(2, ℝ)) • z).im = z.im /
        Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (z : ℂ)) := by
      have him0 := UpperHalfPlane.im_smul_eq_div_normSq
        (Matrix.SpecialLinearGroup.mapGL ℝ g) z
      rw [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul] at him0
      simpa [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.mapGL_smul] using him0
    rw [complex_normSq_smulDeriv, him, div_pow]
    have hdenom : Complex.normSq
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) (z : ℂ)) ≠ 0 :=
      UpperHalfPlane.normSq_denom_ne_zero _ z.im_ne_zero
    field_simp [hdenom]

/-- **Counterexample to unamended Theorem 6 (Section 4, missing `"non-trivial"` on
the conformal Killing field)**: `M = Σ₂ × Σ₂` is a compact, connected, Hausdorff, boundaryless,
complete `4`-dimensional Riemannian manifold (`Ric = -g`, `R = -4`). With `f = 0`, `ρ = -1 ≤ 0`,
`σ = 0`, and `λ = -5 < 0`, `M` is a compact gradient `ρ`-Einstein soliton with conformal gradient
`∇f = 0`, yet it is expanding (`λ < 0`) rather than shrinking or steady. -/
theorem not_isShrinking_or_isSteady_counterexample_theorem_main201 :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (_ : CompleteSpace M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (f : M → ℝ) (rho lam : ℝ) (sigma : M → ℝ),
      3 ≤ Module.finrank ℝ E ∧ 2 ≤ Module.finrank ℝ E ∧
        ContMDiff I 𝓘(ℝ) ∞ f ∧
        IsGradientRhoEinsteinSoliton I M f rho lam ∧
        rho ≤ 0 ∧
        IsConformalKillingFieldWith I sigma (mgradient I f) ∧
        IsExpanding lam ∧ ¬ (IsShrinking lam ∨ IsSteady lam) := by
  let _ : TopologicalSpace Surf2 :=
    show TopologicalSpace (TauCeti.UpperHalfPlane.HyperbolicSurface (g := 2) le_rfl) from
      inferInstance
  have _ : CompactSpace Surf2 :=
    TauCeti.UpperHalfPlane.instCompactSpaceHyperbolicSurface (g := 2) le_rfl
  have _ : PathConnectedSpace Surf2 :=
    TauCeti.UpperHalfPlane.instPathConnectedSpaceHyperbolicSurface (g := 2) le_rfl
  have _ : ConnectedSpace Surf2 := PathConnectedSpace.connectedSpace
  have _ : T2Space Surf2 :=
    show T2Space (TauCeti.UpperHalfPlane.HyperbolicSurface (g := 2) le_rfl) from inferInstance
  have _ : T3Space Surf2 := inferInstance
  let _ : ChartedSpace ℍ Surf2 :=
    show ChartedSpace ℍ (MulAction.orbitRel.Quotient
      (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ) from inferInstance
  have _ : HasGroupoid Surf2 (TauCeti.smulGroupoid (TauCeti.Isom 𝓘(ℝ, ℂ) ℍ) ℍ) := by
    have hq : HasGroupoid (MulAction.orbitRel.Quotient
        (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ)
        (TauCeti.smulGroupoid
          (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ) :=
      TauCeti.hasGroupoid_smulGroupoid_quotient _
    have hle : TauCeti.smulGroupoid
          (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl) ℍ ≤
        TauCeti.smulGroupoid (TauCeti.Isom 𝓘(ℝ, ℂ) ℍ) ℍ :=
      TauCeti.smulGroupoid_le fun γ ↦
        ⟨pslToIsomFun (γ : PSL(2, ℝ)), fun z ↦ rfl⟩
    exact hasGroupoid_of_le hq hle
  let _ : ChartedSpace ℂ Surf2 := ChartedSpace.comp ℂ ℍ Surf2
  have _ : IsManifold 𝓘(ℝ, ℂ) ∞ Surf2 :=
    TauCeti.isManifold_of_hasGroupoid_smulGroupoid 𝓘(ℝ, ℂ) ∞ (TauCeti.Isom 𝓘(ℝ, ℂ) ℍ)
      (X := ℍ) Surf2
  have hℍ : ∀ (x : ℍ) (w u v : TangentSpace 𝓘(ℝ, ℂ) x),
      (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).curvatureTensor x w u v =
        (-1 : ℝ) • (inner ℝ u v • w - inner ℝ w v • u) := fun x w u v ↦
    (TauCeti.UpperHalfPlane.hasConstantSectionalCurvature.hasSectionalCurvatureAt
      x).curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℂ)) w u v
  let hypSurf : TauCeti.HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := Surf2) :=
    TauCeti.chartHyperbolicMetric hℍ
  let gSurf : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : Surf2 ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    hypSurf.metric
  let _ : RiemannianBundle (fun x : Surf2 ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨gSurf.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : Surf2 ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle gSurf
  have hSurf_ric (x : Surf2) (u v : TangentSpace 𝓘(ℝ, ℂ) x) :
      (leviCivitaConnection 𝓘(ℝ, ℂ) Surf2).ricciTensor x u v = -inner ℝ u v := by
    have h := CovariantDerivative.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub
      (leviCivitaConnection 𝓘(ℝ, ℂ) Surf2) x (-1) (hypSurf.curvatureTensor_eq x)
    rw [h]
    simp only [LinearMap.smul_apply, smul_eq_mul, TauCeti.finrank_tangentSpace,
      Complex.finrank_real_complex]
    change (((2 : ℕ) : ℝ) - 1) * (-1) * inner ℝ u v = -inner ℝ u v
    norm_num
  have hSurf_scal (x : Surf2) : (leviCivitaConnection 𝓘(ℝ, ℂ) Surf2).scalarCurvature x = -2 := by
    rw [← gSurf.scalarCurvature_def]
    exact hypSurf.scalarCurvature_metric_of_finrank_eq_two Complex.finrank_real_complex x
  let Iprod := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)
  let gProd : ContMDiffRiemannianMetric Iprod ∞ (ℂ × ℂ)
      (fun p : Surf2 × Surf2 ↦ TangentSpace Iprod p) :=
    gSurf.prodTangentSpace gSurf
  let _ : RiemannianBundle (fun p : Surf2 × Surf2 ↦ TangentSpace Iprod p) :=
    TauCeti.Manifold.instRiemannianBundleProd
  have _ : IsContMDiffRiemannianBundle Iprod ∞ (ℂ × ℂ)
      (fun p : Surf2 × Surf2 ↦ TangentSpace Iprod p) :=
    TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
  have hProd_ric (p : Surf2 × Surf2) (u v : TangentSpace Iprod p) :
      (leviCivitaConnection Iprod (Surf2 × Surf2)).ricciTensor p u v = -inner ℝ u v := by
    rw [ricciTensor_leviCivitaConnection_prod, hSurf_ric, hSurf_ric, inner_tangentSpace_prod]
    ring
  have hProd_scal (p : Surf2 × Surf2) :
      (leviCivitaConnection Iprod (Surf2 × Surf2)).scalarCurvature p = -4 := by
    rw [scalarCurvature_leviCivitaConnection_prod, hSurf_scal, hSurf_scal]
    norm_num
  let M := TauCeti.WithMetric gProd
  have _ : T3Space M := (TauCeti.WithMetric.homeomorph gProd).symm.t3Space
  have hM_conn : ConnectedSpace M :=
    (TauCeti.WithMetric.homeomorph gProd).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph gProd).symm.continuous
  have _ : PreconnectedSpace M := hM_conn.toPreconnectedSpace
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric Iprod M
  have hM_comp : CompleteSpace M := complete_of_compact
  have hisom : TauCeti.IsLocalRiemannianIsometry Iprod Iprod
      (TauCeti.WithMetric.ofWithMetric : M → Surf2 × Surf2) :=
    ⟨TauCeti.WithMetric.contMDiff_ofWithMetric,
      fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; rfl⟩,
      fun y u₁ u₂ ↦ by
        rw [TauCeti.WithMetric.inner_def,
          Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner,
          TauCeti.Manifold.inner_tangentSpace_prod]
        rfl⟩
  have hM_ric (x : M) (v w : TangentSpace Iprod x) :
      (leviCivitaConnection Iprod M).ricciTensor x v w = -⟪v, w⟫_ℝ := by
    rw [← hisom.ricciTensor_mfderiv x v w, hProd_ric, hisom.inner_mfderiv]
  have hM_scal (x : M) : (leviCivitaConnection Iprod M).scalarCurvature x = -4 := by
    rw [← hisom.scalarCurvature_map x, hProd_scal]
  refine ⟨ℂ × ℂ, inferInstance, inferInstance, inferInstance, ModelProd ℂ ℂ, inferInstance, Iprod,
    inferInstance, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hM_comp, inferInstance, hM_conn, 0, -1, -5, 0, ?_⟩
  have hfin : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  refine ⟨by omega, by omega, contMDiff_const, ?_, by norm_num, ?_,
    by rw [isExpanding_iff]; norm_num, ?_⟩
  · rw [isGradientRhoEinsteinSoliton_iff]
    refine ⟨by norm_num, fun x v w ↦ ?_⟩
    rw [hM_ric, hM_scal, hessian_zero]
    ring
  · have hf0 : (0 : M → ℝ) = fun _ ↦ 0 := rfl
    rw [hf0, isConformalKillingFieldWith_mgradient_iff contMDiff_const]
    intro x u v
    rw [hessian_const]
    simp
  · rw [isShrinking_iff, isSteady_iff]
    norm_num

end Main201Erratum

end Papers.arxiv_1808_04789

end
