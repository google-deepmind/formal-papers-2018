module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemah Mofarreh, Uday Chand De, "A note on
   Ricci soliton in almost Kenmotsu manifold", arXiv:1805.04451v2,
   https://arxiv.org/abs/1805.04451. Original paper copyright (c) 2018 Fatemah Mofarreh,
   Uday Chand De, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_04451.NonExistence
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Strictly Almost Kenmotsu `3`-Manifold Witness and Non-Normal Non-Existence

This module constructs a smooth Hausdorff `3`-dimensional Riemannian manifold
`StrictAlmostKenmotsu3` $= (\mathbb{R} \times_{e^{2t}} \mathbb{R}) \times \mathbb{R}$ with metric
$ds^2 = dt^2 + e^{4t}\,dx^2 + dy^2$ under standard Lean axioms, verifying the strictness of the
inclusion of Kenmotsu manifolds inside almost Kenmotsu manifolds and demonstrating that the main
non-existence theorem of `arXiv:1805.04451v2` (Fatemah Mofarreh and Uday Chand De, *A note on
Ricci soliton in almost Kenmotsu manifold*, `Revise_akm.tex`) applies non-vacuously to strictly
non-normal almost Kenmotsu manifolds with $h = \frac{1}{2}\pounds_\xi \phi \neq 0$:

1. **Warped-product smooth Riemannian carrier**: `StrictAlmostKenmotsuPlane` ($\mathbb{R}
   \times_{e^{2t}} \mathbb{R}$) and `StrictAlmostKenmotsu3` ($(\mathbb{R} \times_{e^{2t}}
   \mathbb{R}) \times \mathbb{R}$) equipped with smooth warped-product metrics via `TauCeti`.
2. **Strictly almost Kenmotsu structure**: `strictAlmostKenmotsu3Structure` satisfies
   `IsAlmostKenmotsu` ($d\eta = 0$ and $d\Phi = 2\,\eta \wedge \Phi$), has $h_p \neq 0$ at the
   origin $p = ((0, 0), 0)$, is neither Kenmotsu (`¬ IsKenmotsu`) nor normal (`¬ IsNormal`), and
   admits no Reeb Ricci soliton $(g, \xi, \lambda)$ for any $\lambda \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_1805_04451.strictPlaneWarping`, `StrictAlmostKenmotsuPlane`,
  `StrictAlmostKenmotsu3`, `finrank_strictAlmostKenmotsu3Model`: smooth `3`-manifold carrier with
  metric $dt^2 + e^{4t}\,dx^2 + dy^2$.
* `Papers.arxiv_1805_04451.strictAlmostKenmotsu3Structure`,
  `isAlmostKenmotsu_strictAlmostKenmotsu3Structure`,
  `exists_hOp_ne_zero_strictAlmostKenmotsu3Structure`,
  `not_isKenmotsu_strictAlmostKenmotsu3Structure`,
  `not_isNormal_strictAlmostKenmotsu3Structure`: strictly almost Kenmotsu `3`-manifold witness.
* `Papers.arxiv_1805_04451.not_exists_isRicciSoliton_strictAlmostKenmotsu3Structure`,
  `isAlmostKenmotsu_and_not_isKenmotsu_strictAlmostKenmotsu3Structure`: concrete specialization of
  the main non-existence theorem to a strictly non-normal almost Kenmotsu manifold with $h \neq 0$.

## Source correspondence

* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2 (lines 138–155, Eqs. (2.2)–(2.6)): almost
  Kenmotsu manifolds ($d\eta = 0$, $d\Phi = 2\,\eta \wedge \Phi$) with nonvanishing
  $h = \frac{1}{2}\pounds_\xi \phi \neq 0$ strictly extending normal Kenmotsu manifolds.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Theorem 3.1 (lines 217–220): joint
  non-vacuity and non-existence of Reeb Ricci solitons on a strictly almost Kenmotsu `3`-manifold.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Real Manifold Calculus Helpers -/

section Helpers

private theorem leviCivitaConnection_const_vectorSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (w : F) (x : F) (u : TangentSpace 𝓘(ℝ, F) x) :
    leviCivitaConnection 𝓘(ℝ, F) F
      (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm w) x u = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
  have hu : u = (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (tangentSpaceCastModel 𝓘(ℝ, F) x u) := by
    simp
  conv_lhs => rw [hu]
  rw [leviCivitaConnection_eq_fderiv_model_space (F := F)
    (V := fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm w) (differentiableAt_const w)]
  change fderiv ℝ (fun _ : F ↦ w) x (tangentSpaceCastModel 𝓘(ℝ, F) x u) = 0; simp

private theorem mvfderiv_real_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (u : TangentSpace 𝓘(ℝ) t) :
    mvfderiv 𝓘(ℝ) f t u = d * tangentSpaceCastModel 𝓘(ℝ) t u := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hf.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]; rfl

private theorem mgradient_real_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    mgradient 𝓘(ℝ) f t = (tangentSpaceCastModel 𝓘(ℝ) t).symm d := by
  apply ext_inner_right ℝ; intro w
  rw [inner_mgradient, mvfderiv_real_of_hasDerivAt hf, inner_tangentSpace_vectorSpace]
  change d * tangentSpaceCastModel 𝓘(ℝ) t w = inner ℝ d (tangentSpaceCastModel 𝓘(ℝ) t w)
  simp [mul_comm]

private theorem hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) t := (hasDerivAt_id t).const_mul a
  exact ((Real.hasDerivAt_exp (a * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_const_mul_exp (c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (a * s)) (c * a * Real.exp (a * t)) t :=
  ((hasDerivAt_exp_const_mul a t).const_mul c).congr_deriv (by ring)

end Helpers

/-! ### 2. Strictly Almost Kenmotsu `3`-Manifold Witness -/

section StrictAlmostKenmotsuThree

/-- The exponential warping factor `exp(2 t)` of `StrictAlmostKenmotsuPlane`. -/
@[expose] def strictPlaneWarping (t : ℝ) : ℝ := Real.exp (2 * t)

/-- Nonvanishing of `strictPlaneWarping t` for every `t : ℝ`. -/
theorem strictPlaneWarping_ne_zero (t : ℝ) : strictPlaneWarping t ≠ 0 :=
  (Real.exp_pos (2 * t)).ne'

private theorem hasDerivAt_strictPlaneWarping (t : ℝ) :
    HasDerivAt strictPlaneWarping (2 * strictPlaneWarping t) t :=
  hasDerivAt_exp_const_mul 2 t

private theorem contMDiff_strictPlaneWarping {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) k strictPlaneWarping := by
  rw [contMDiff_iff_contDiff]; change ContDiff ℝ k (fun t : ℝ ↦ Real.exp (2 * t)); fun_prop

/-- The `2`-dimensional warped-plane base $\mathbb{R} \times_{e^{2t}} \mathbb{R}$ carrying the
smooth Riemannian metric $dt^2 + e^{4t}\,dx^2$. -/
@[expose] def StrictAlmostKenmotsuPlane : Type := ℝ × ℝ

/-- Product topology on `StrictAlmostKenmotsuPlane`. -/
instance instTopologicalSpaceStrictAlmostKenmotsuPlane :
    TopologicalSpace StrictAlmostKenmotsuPlane := inferInstanceAs (TopologicalSpace (ℝ × ℝ))

/-- Hausdorff separation on `StrictAlmostKenmotsuPlane`. -/
instance instT2SpaceStrictAlmostKenmotsuPlane : T2Space StrictAlmostKenmotsuPlane :=
  inferInstanceAs (T2Space (ℝ × ℝ))

/-- Charted-space structure on `StrictAlmostKenmotsuPlane`. -/
instance instChartedSpaceStrictAlmostKenmotsuPlane :
    ChartedSpace (ModelProd ℝ ℝ) StrictAlmostKenmotsuPlane :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) (ℝ × ℝ))

/-- Smooth manifold structure on `StrictAlmostKenmotsuPlane`. -/
instance instIsManifoldStrictAlmostKenmotsuPlane {k : ℕ∞ω} :
    IsManifold (𝓘(ℝ).prod 𝓘(ℝ)) k StrictAlmostKenmotsuPlane :=
  inferInstanceAs (IsManifold (𝓘(ℝ).prod 𝓘(ℝ)) k (ℝ × ℝ))

/-- Warped-product Riemannian metric $dt^2 + e^{4t}\,dx^2$ on `StrictAlmostKenmotsuPlane`. -/
instance instRiemannianBundleStrictAlmostKenmotsuPlane :
    RiemannianBundle (fun q : StrictAlmostKenmotsuPlane ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
  ⟨(RiemannianBundle.g (E := fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t)).warpedProdTangentSpace
    strictPlaneWarping strictPlaneWarping_ne_zero
    (RiemannianBundle.g (E := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x))⟩

private theorem isWarpedProduct_strictAlmostKenmotsuPlane :
    let _ : RiemannianBundle (fun q : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
      instRiemannianBundleStrictAlmostKenmotsuPlane
    IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ) ℝ strictPlaneWarping := by
  let _ : RiemannianBundle (fun q : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    instRiemannianBundleStrictAlmostKenmotsuPlane
  exact isWarpedProduct_of_eq strictPlaneWarping_ne_zero rfl

/-- Smoothness (`C^k`) of the warped-product Riemannian metric on `StrictAlmostKenmotsuPlane`. -/
instance instIsContMDiffRiemannianBundleStrictAlmostKenmotsuPlane {k : ℕ∞ω} :
    IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) k (ℝ × ℝ)
      (fun q : StrictAlmostKenmotsuPlane ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) := by
  let _ : RiemannianBundle (fun q : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :=
    instRiemannianBundleStrictAlmostKenmotsuPlane
  exact isWarpedProduct_strictAlmostKenmotsuPlane.isContMDiffRiemannianBundle
    (contMDiff_strictPlaneWarping (k := k))

/-- **Strictly almost Kenmotsu `3`-manifold carrier**: the smooth `3`-dimensional Riemannian
manifold $(\mathbb{R} \times_{e^{2t}} \mathbb{R}) \times \mathbb{R}$ carrying the warped-product
metric $ds^2 = (dt^2 + e^{4t}\,dx^2) + dy^2$. -/
@[expose] def StrictAlmostKenmotsu3 : Type := StrictAlmostKenmotsuPlane × ℝ

/-- Product topology on `StrictAlmostKenmotsu3`. -/
instance instTopologicalSpaceStrictAlmostKenmotsu3 : TopologicalSpace StrictAlmostKenmotsu3 :=
  inferInstanceAs (TopologicalSpace (StrictAlmostKenmotsuPlane × ℝ))

/-- Hausdorff separation on `StrictAlmostKenmotsu3`. -/
instance instT2SpaceStrictAlmostKenmotsu3 : T2Space StrictAlmostKenmotsu3 :=
  inferInstanceAs (T2Space (StrictAlmostKenmotsuPlane × ℝ))

/-- Charted-space structure on `StrictAlmostKenmotsu3`. -/
instance instChartedSpaceStrictAlmostKenmotsu3 :
    ChartedSpace (ModelProd (ModelProd ℝ ℝ) ℝ) StrictAlmostKenmotsu3 :=
  inferInstanceAs (ChartedSpace (ModelProd (ModelProd ℝ ℝ) ℝ) (StrictAlmostKenmotsuPlane × ℝ))

/-- Smooth manifold structure on `StrictAlmostKenmotsu3`. -/
instance instIsManifoldStrictAlmostKenmotsu3 {k : ℕ∞ω} :
    IsManifold ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) k StrictAlmostKenmotsu3 :=
  inferInstanceAs (IsManifold ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) k (StrictAlmostKenmotsuPlane × ℝ))

/-- Nonemptiness of `StrictAlmostKenmotsu3`, witnessed by the origin `((0, 0), 0)`. -/
instance instNonemptyStrictAlmostKenmotsu3 : Nonempty StrictAlmostKenmotsu3 :=
  ⟨(((0 : ℝ), (0 : ℝ)), (0 : ℝ))⟩

/-- Riemannian metric $ds^2 = (dt^2 + e^{4t}\,dx^2) + dy^2$ on `StrictAlmostKenmotsu3`. -/
instance instRiemannianBundleStrictAlmostKenmotsu3 :
    RiemannianBundle
      (fun p : StrictAlmostKenmotsu3 ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :=
  ⟨(RiemannianBundle.g
      (E := fun q : StrictAlmostKenmotsuPlane ↦
        TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q)).warpedProdTangentSpace
    (fun _ : StrictAlmostKenmotsuPlane ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
    (RiemannianBundle.g (E := fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y))⟩

private theorem isWarpedProduct_strictAlmostKenmotsu3 :
    let _ : RiemannianBundle
        (fun p : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :=
      instRiemannianBundleStrictAlmostKenmotsu3
    IsWarpedProduct (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ℝ (fun _ : StrictAlmostKenmotsuPlane ↦ (1 : ℝ)) := by
  let _ : RiemannianBundle
      (fun p : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :=
    instRiemannianBundleStrictAlmostKenmotsu3
  exact isWarpedProduct_of_eq (fun _ ↦ one_ne_zero) rfl

/-- Smoothness (`C^k`) of the Riemannian metric on `StrictAlmostKenmotsu3`. -/
instance instIsContMDiffRiemannianBundleStrictAlmostKenmotsu3 {k : ℕ∞ω} :
    IsContMDiffRiemannianBundle ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) k ((ℝ × ℝ) × ℝ)
      (fun p : StrictAlmostKenmotsu3 ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) := by
  let _ : RiemannianBundle
      (fun p : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :=
    instRiemannianBundleStrictAlmostKenmotsu3
  exact isWarpedProduct_strictAlmostKenmotsu3.isContMDiffRiemannianBundle (contMDiff_const (n := k))

/-- The model space `(ℝ × ℝ) × ℝ` of `StrictAlmostKenmotsu3` has real dimension `3`. -/
theorem finrank_strictAlmostKenmotsu3Model : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

private abbrev strictModel := (𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)
private abbrev toPlaneProd (q : StrictAlmostKenmotsuPlane) : ℝ × ℝ := q
private abbrev toStrictProd (p : StrictAlmostKenmotsu3) : StrictAlmostKenmotsuPlane × ℝ := p
private def strictCoordTVal (p : StrictAlmostKenmotsu3) : ℝ := (toPlaneProd (toStrictProd p).1).1

private def planeTangentEquiv (q : StrictAlmostKenmotsuPlane) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def strictTangentEquiv (p : StrictAlmostKenmotsu3) :
    TangentSpace strictModel p ≃ₗ[ℝ] (ℝ × ℝ) × ℝ where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem planeTangentEquiv_fst_prodEquiv (p : StrictAlmostKenmotsuPlane × ℝ)
    (u : TangentSpace strictModel p) :
    planeTangentEquiv p.1 (tangentSpaceProdEquiv p u).1 = (strictTangentEquiv p u).1 := by
  rw [tangentSpaceProdEquiv_apply]; rfl

private theorem inner_strictPlane_aux (q : ℝ × ℝ) (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
      instRiemannianBundleStrictAlmostKenmotsuPlane
    inner ℝ u v = (planeTangentEquiv q u).1 * (planeTangentEquiv q v).1 +
      Real.exp (4 * q.1) * ((planeTangentEquiv q u).2 * (planeTangentEquiv q v).2) := by
  let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    instRiemannianBundleStrictAlmostKenmotsuPlane
  have h := isWarpedProduct_strictAlmostKenmotsuPlane.inner_eq q u v
  rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace] at h
  have hexp : strictPlaneWarping q.1 ^ 2 = Real.exp (4 * q.1) := by
    rw [strictPlaneWarping, sq, ← Real.exp_add]; ring_nf
  rw [hexp] at h
  refine h.trans ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have h1u : NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q u).1 =
      (planeTangentEquiv q u).1 := by rw [tangentSpaceProdEquiv_apply]; rfl
  have h1v : NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1 =
      (planeTangentEquiv q v).1 := by rw [tangentSpaceProdEquiv_apply]; rfl
  have h2u : NormedSpace.fromTangentSpace q.2 (tangentSpaceProdEquiv q u).2 =
      (planeTangentEquiv q u).2 := by rw [tangentSpaceProdEquiv_apply]; rfl
  have h2v : NormedSpace.fromTangentSpace q.2 (tangentSpaceProdEquiv q v).2 =
      (planeTangentEquiv q v).2 := by rw [tangentSpaceProdEquiv_apply]; rfl
  rw [h1u, h1v, h2u, h2v]
  ring

private theorem inner_strictAlmostKenmotsu3_aux (p : StrictAlmostKenmotsuPlane × ℝ)
    (u v : TangentSpace strictModel p) :
    let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
      instRiemannianBundleStrictAlmostKenmotsu3
    inner ℝ u v =
      (strictTangentEquiv p u).1.1 * (strictTangentEquiv p v).1.1 +
        Real.exp (4 * (toPlaneProd p.1).1) *
          ((strictTangentEquiv p u).1.2 * (strictTangentEquiv p v).1.2) +
        (strictTangentEquiv p u).2 * (strictTangentEquiv p v).2 := by
  let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
    instRiemannianBundleStrictAlmostKenmotsu3
  have h1 := isWarpedProduct_strictAlmostKenmotsu3.inner_eq p u v
  have h2 := inner_strictPlane_aux p.1
    (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
  rw [inner_tangentSpace_vectorSpace] at h1
  refine (h1.trans (congrArg (· + _) h2)).trans ?_
  have h2u : NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2 =
      (strictTangentEquiv p u).2 := by rw [tangentSpaceProdEquiv_apply]; rfl
  have h2v : NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2 =
      (strictTangentEquiv p v).2 := by rw [tangentSpaceProdEquiv_apply]; rfl
  rw [planeTangentEquiv_fst_prodEquiv p u, planeTangentEquiv_fst_prodEquiv p v]
  simp only [one_pow, one_mul, RCLike.inner_apply, conj_trivial, h2u, h2v]
  ring

private theorem inner_strictAlmostKenmotsu3_eq (p : StrictAlmostKenmotsu3)
    (u v : TangentSpace strictModel p) :
    inner ℝ u v =
      (strictTangentEquiv p u).1.1 * (strictTangentEquiv p v).1.1 +
        Real.exp (4 * strictCoordTVal p) *
          ((strictTangentEquiv p u).1.2 * (strictTangentEquiv p v).1.2) +
        (strictTangentEquiv p u).2 * (strictTangentEquiv p v).2 :=
  inner_strictAlmostKenmotsu3_aux p u v

private def planeFieldT : Π q : StrictAlmostKenmotsuPlane, TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
    (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) 0

private def planeFieldX : Π q : StrictAlmostKenmotsuPlane, TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q :=
  prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) 0
    (fun x : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm 1)

private def strictFieldT : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p :=
  prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) planeFieldT 0

private def strictFieldX : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p :=
  prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) planeFieldX 0

private def strictFieldY : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p :=
  prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) 0
    (fun y : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) y).symm 1)

@[simp]
private theorem strictTangentEquiv_fieldT (p : StrictAlmostKenmotsu3) :
    strictTangentEquiv p (strictFieldT p) = ((1, 0), 0) := by
  let r : StrictAlmostKenmotsuPlane × ℝ := p
  have h1 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ))
    planeFieldT 0 r
  rw [tangentSpaceProdEquiv_apply] at h1
  let q : ℝ × ℝ := r.1
  have h2 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
    (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) 0 q
  rw [tangentSpaceProdEquiv_apply] at h2
  exact (congrArg (strictTangentEquiv p) h1).trans (Prod.ext h2 rfl)

@[simp]
private theorem strictTangentEquiv_fieldX (p : StrictAlmostKenmotsu3) :
    strictTangentEquiv p (strictFieldX p) = ((0, 1), 0) := by
  let r : StrictAlmostKenmotsuPlane × ℝ := p
  have h1 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ))
    planeFieldX 0 r
  rw [tangentSpaceProdEquiv_apply] at h1
  let q : ℝ × ℝ := r.1
  have h2 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) 0
    (fun x : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm 1) q
  rw [tangentSpaceProdEquiv_apply] at h2
  exact (congrArg (strictTangentEquiv p) h1).trans (Prod.ext h2 rfl)

@[simp]
private theorem strictTangentEquiv_fieldY (p : StrictAlmostKenmotsu3) :
    strictTangentEquiv p (strictFieldY p) = ((0, 0), 1) := by
  let r : StrictAlmostKenmotsuPlane × ℝ := p
  have h1 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) 0
    (fun y : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) y).symm 1) r
  rw [tangentSpaceProdEquiv_apply] at h1
  exact (congrArg (strictTangentEquiv p) h1).trans (Prod.ext rfl rfl)

private theorem contMDiff_planeFieldT :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞ (T% planeFieldT) :=
  contMDiff_prodVectorField
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const)
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))

private theorem contMDiff_planeFieldX :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞ (T% planeFieldX) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const)

private theorem contMDiff_strictFieldT :
    ContMDiff strictModel strictModel.tangent ∞ (T% strictFieldT) :=
  contMDiff_prodVectorField contMDiff_planeFieldT (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))

private theorem contMDiff_strictFieldX :
    ContMDiff strictModel strictModel.tangent ∞ (T% strictFieldX) :=
  contMDiff_prodVectorField contMDiff_planeFieldX (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))

private theorem contMDiff_strictFieldY :
    ContMDiff strictModel strictModel.tangent ∞ (T% strictFieldY) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))))
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const)

private theorem contMDiff_strictExp (c a : ℝ) :
    ContMDiff strictModel 𝓘(ℝ) ∞
      (fun p : StrictAlmostKenmotsu3 ↦ c * Real.exp (a * strictCoordTVal p)) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ c * Real.exp (a * t)) := by fun_prop
  have h1 : ContMDiff strictModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : StrictAlmostKenmotsu3 ↦ (toStrictProd p).1) := contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : StrictAlmostKenmotsuPlane ↦ (toPlaneProd q).1) := contMDiff_fst
  exact ((contMDiff_iff_contDiff.2 h) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ _).comp (h2.comp h1)

private theorem contMDiff_strictCoordT
    {X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p}
    (hX : ContMDiff strictModel strictModel.tangent ∞ (T% X)) :
    ContMDiff strictModel 𝓘(ℝ) ∞ (fun p ↦ (strictTangentEquiv p (X p)).1.1) := by
  refine (ContMDiff.inner_bundle (IB := strictModel) (F := (ℝ × ℝ) × ℝ)
    (E := fun p : StrictAlmostKenmotsu3 ↦ TangentSpace strictModel p)
    hX contMDiff_strictFieldT).congr fun p ↦ ?_
  rw [inner_strictAlmostKenmotsu3_eq]; simp

private theorem contMDiff_strictCoordX
    {X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p}
    (hX : ContMDiff strictModel strictModel.tangent ∞ (T% X)) :
    ContMDiff strictModel 𝓘(ℝ) ∞ (fun p ↦ (strictTangentEquiv p (X p)).1.2) := by
  refine ((contMDiff_strictExp 1 (-4)).mul
    (ContMDiff.inner_bundle (IB := strictModel) (F := (ℝ × ℝ) × ℝ)
      (E := fun p : StrictAlmostKenmotsu3 ↦ TangentSpace strictModel p)
      hX contMDiff_strictFieldX)).congr fun p ↦ ?_
  dsimp only [Pi.mul_apply]; rw [inner_strictAlmostKenmotsu3_eq]
  simp only [strictTangentEquiv_fieldX, one_mul, mul_zero, mul_one, zero_add, add_zero]
  rw [← mul_assoc, ← Real.exp_add, show -4 * strictCoordTVal p + 4 * strictCoordTVal p = 0 by ring,
    Real.exp_zero, one_mul]

private theorem contMDiff_strictCoordY
    {X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p}
    (hX : ContMDiff strictModel strictModel.tangent ∞ (T% X)) :
    ContMDiff strictModel 𝓘(ℝ) ∞ (fun p ↦ (strictTangentEquiv p (X p)).2) := by
  refine (ContMDiff.inner_bundle (IB := strictModel) (F := (ℝ × ℝ) × ℝ)
    (E := fun p : StrictAlmostKenmotsu3 ↦ TangentSpace strictModel p)
    hX contMDiff_strictFieldY).congr fun p ↦ ?_
  rw [inner_strictAlmostKenmotsu3_eq]; simp

private def strictEta (p : StrictAlmostKenmotsu3) :
    Module.Dual ℝ (TangentSpace strictModel p) :=
  ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).comp
    (strictTangentEquiv p).toLinearMap

private def strictPhiModel (t : ℝ) : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun v := ((0, -Real.exp (-2 * t) * v.2), Real.exp (2 * t) * v.1.2)
  map_add' u v := Prod.ext (Prod.ext (by simp) (by dsimp; ring)) (by dsimp; ring)
  map_smul' r u := Prod.ext (Prod.ext (by simp) (by dsimp; ring)) (by dsimp; ring)

private def strictPhi (p : StrictAlmostKenmotsu3) :
    TangentSpace strictModel p →ₗ[ℝ] TangentSpace strictModel p :=
  (strictTangentEquiv p).symm.toLinearMap.comp
    ((strictPhiModel (strictCoordTVal p)).comp (strictTangentEquiv p).toLinearMap)

@[simp]
private theorem strictEta_apply (p : StrictAlmostKenmotsu3) (u : TangentSpace strictModel p) :
    strictEta p u = (strictTangentEquiv p u).1.1 := rfl

@[simp]
private theorem strictTangentEquiv_phi (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    strictTangentEquiv p (strictPhi p u) =
      ((0, -Real.exp (-2 * strictCoordTVal p) * (strictTangentEquiv p u).2),
        Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p u).1.2) := by
  simp [strictPhi, strictPhiModel]

private theorem strict_decomp (p : StrictAlmostKenmotsu3) (u : TangentSpace strictModel p) :
    u = (strictTangentEquiv p u).1.1 • strictFieldT p +
      ((strictTangentEquiv p u).1.2 • strictFieldX p +
        (strictTangentEquiv p u).2 • strictFieldY p) :=
  (strictTangentEquiv p).injective (by simp)

private theorem strictPhi_eq_fields (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    strictPhi p u = (-1 * Real.exp (-2 * strictCoordTVal p) * (strictTangentEquiv p u).2) •
        strictFieldX p +
      (1 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p u).1.2) • strictFieldY p :=
  (strictTangentEquiv p).injective (by simp)

/-- **Strictly almost Kenmotsu `3`-manifold structure**: on `StrictAlmostKenmotsu3` with metric
$dt^2 + e^{4t}\,dx^2 + dy^2$, the almost contact metric structure defined by $\xi = \partial_t$,
$\eta = dt$, and $\phi(u_t, u_x, u_y) = (0, -e^{-2t} u_y, e^{2t} u_x)$. -/
def strictAlmostKenmotsu3Structure :
    AlmostContactMetricStructure ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) StrictAlmostKenmotsu3 where
  toAlmostContact p :=
    { φ := strictPhi p
      ξ := strictFieldT p
      η := strictEta p
      η_ξ := by simp
      φ_apply_φ u := (strictTangentEquiv p).injective <|
        Prod.ext
          (Prod.ext (by simp) (by
            simp only [strictTangentEquiv_phi, map_add, map_neg, map_smul, strictEta_apply,
              strictTangentEquiv_fieldT, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
              Prod.smul_mk, smul_zero, add_zero]
            have hprod : Real.exp (-(2 * strictCoordTVal p)) * Real.exp (2 * strictCoordTVal p) =
                1 := by
              rw [← Real.exp_add, show -(2 * strictCoordTVal p) + 2 * strictCoordTVal p = 0 by ring,
                Real.exp_zero]
            calc
              -Real.exp (-2 * strictCoordTVal p) *
                  (Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p u).1.2) =
                -(Real.exp (-(2 * strictCoordTVal p)) * Real.exp (2 * strictCoordTVal p)) *
                  (strictTangentEquiv p u).1.2 := by ring_nf
              _ = -(strictTangentEquiv p u).1.2 := by rw [hprod]; ring))
          (by
            simp only [strictTangentEquiv_phi, map_add, map_neg, map_smul, strictEta_apply,
              strictTangentEquiv_fieldT, Prod.snd_add, Prod.snd_neg, Prod.smul_mk, smul_zero,
              add_zero]
            have hprod : Real.exp (2 * strictCoordTVal p) * Real.exp (-2 * strictCoordTVal p) =
                1 := by
              rw [← Real.exp_add, show 2 * strictCoordTVal p + -2 * strictCoordTVal p = 0 by ring,
                Real.exp_zero]
            calc
              Real.exp (2 * strictCoordTVal p) *
                  (-Real.exp (-2 * strictCoordTVal p) * (strictTangentEquiv p u).2) =
                -(Real.exp (2 * strictCoordTVal p) * Real.exp (-2 * strictCoordTVal p)) *
                  (strictTangentEquiv p u).2 := by ring
              _ = -(strictTangentEquiv p u).2 := by rw [hprod]; ring) }
  contMDiff_ξ := contMDiff_strictFieldT
  contMDiff_φ_apply X hX := by
    have h1 := ((contMDiff_strictExp (-1) (-2)).mul (contMDiff_strictCoordY hX)).smul_section
      contMDiff_strictFieldX
    have h2 := ((contMDiff_strictExp 1 2).mul (contMDiff_strictCoordX hX)).smul_section
      contMDiff_strictFieldY
    exact (h1.add_section h2).congr fun p ↦
      congrArg (TotalSpace.mk' ((ℝ × ℝ) × ℝ) p) (strictPhi_eq_fields p (X p))
  inner_φ_φ p u v := by
    rw [inner_strictAlmostKenmotsu3_eq, inner_strictAlmostKenmotsu3_eq]
    simp only [strictTangentEquiv_phi, strictEta_apply, mul_zero, zero_add]
    set t := strictCoordTVal p
    have he1 : Real.exp (4 * t) * (Real.exp (-2 * t) * Real.exp (-2 * t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show 4 * t + (-2 * t + -2 * t) = 0 by ring,
        Real.exp_zero]
    have he2 : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (4 * t) * (-Real.exp (-2 * t) * (strictTangentEquiv p u).2 *
          (-Real.exp (-2 * t) * (strictTangentEquiv p v).2)) +
          Real.exp (2 * t) * (strictTangentEquiv p u).1.2 *
            (Real.exp (2 * t) * (strictTangentEquiv p v).1.2)
        = (Real.exp (4 * t) * (Real.exp (-2 * t) * Real.exp (-2 * t))) *
            ((strictTangentEquiv p u).2 * (strictTangentEquiv p v).2) +
          (Real.exp (2 * t) * Real.exp (2 * t)) *
            ((strictTangentEquiv p u).1.2 * (strictTangentEquiv p v).1.2) := by ring
      _ = _ := by rw [he1, he2]; ring

private theorem leviCivita_planeFieldT_aux (q : ℝ × ℝ) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
      instRiemannianBundleStrictAlmostKenmotsuPlane
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
        (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
      instIsContMDiffRiemannianBundleStrictAlmostKenmotsuPlane
    planeTangentEquiv q
        (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
          (prodVectorField (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) 0) q v) =
      (0, 2 * (planeTangentEquiv q v).2) := by
  let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    instRiemannianBundleStrictAlmostKenmotsuPlane
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    instIsContMDiffRiemannianBundleStrictAlmostKenmotsuPlane
  have hf1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) strictPlaneWarping q.1 :=
    (contMDiff_strictPlaneWarping (k := ∞) q.1).mdifferentiableAt (by simp)
  have h1R : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) q.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hconn := isWarpedProduct_strictAlmostKenmotsuPlane
    |>.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf1 h1R v
  rw [leviCivitaConnection_const_vectorSpace (F := ℝ) 1 q.1,
    mvfderiv_real_of_hasDerivAt (hasDerivAt_strictPlaneWarping q.1),
    ContinuousLinearEquiv.apply_symm_apply, mul_one,
    mul_div_cancel_right₀ _ (strictPlaneWarping_ne_zero q.1),
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply] at hconn
  exact hconn

private theorem leviCivita_planeFieldT (q : StrictAlmostKenmotsuPlane)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    planeTangentEquiv q (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) StrictAlmostKenmotsuPlane
      planeFieldT q v) = (0, 2 * (planeTangentEquiv q v).2) :=
  leviCivita_planeFieldT_aux q v

private theorem leviCivita_planeFieldX_aux (q : ℝ × ℝ) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
      instRiemannianBundleStrictAlmostKenmotsuPlane
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
        (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
      instIsContMDiffRiemannianBundleStrictAlmostKenmotsuPlane
    planeTangentEquiv q
        (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)
          (prodVectorField 0 (fun x : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm 1)) q v) =
      (-2 * Real.exp (4 * q.1) * (planeTangentEquiv q v).2, 2 * (planeTangentEquiv q v).1) := by
  let _ : RiemannianBundle (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    instRiemannianBundleStrictAlmostKenmotsuPlane
  let _ : IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ)) 1 (ℝ × ℝ)
      (fun r : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) r) :=
    instIsContMDiffRiemannianBundleStrictAlmostKenmotsuPlane
  have hf1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) strictPlaneWarping q.1 :=
    (contMDiff_strictPlaneWarping (k := ∞) q.1).mdifferentiableAt (by simp)
  have h0R : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t)) q.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt one_ne_zero
  have h1R : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun x : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm 1)) q.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hconn := isWarpedProduct_strictAlmostKenmotsuPlane
    |>.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf1 h0R h1R v
  rw [((leviCivitaConnection 𝓘(ℝ) ℝ).isCovariantDerivativeOnUniv).zero trivial,
    leviCivitaConnection_const_vectorSpace (F := ℝ) 1 q.2,
    mgradient_real_of_hasDerivAt (hasDerivAt_strictPlaneWarping q.1),
    mvfderiv_real_of_hasDerivAt (hasDerivAt_strictPlaneWarping q.1),
    tangentSpaceProdEquiv_apply (v := leviCivitaConnection _ _ _ q v)] at hconn
  have hexp : strictPlaneWarping q.1 * strictPlaneWarping q.1 = Real.exp (4 * q.1) := by
    rw [strictPlaneWarping, ← Real.exp_add]; ring_nf
  have hin : inner ℝ (tangentSpaceProdEquiv q v).2 ((tangentSpaceCastModel 𝓘(ℝ) q.2).symm 1) =
      (planeTangentEquiv q v).2 := by
    rw [inner_tangentSpace_vectorSpace]
    have hv2 : NormedSpace.fromTangentSpace q.2 (tangentSpaceProdEquiv q v).2 =
        (planeTangentEquiv q v).2 := by rw [tangentSpaceProdEquiv_apply]; rfl
    simp only [RCLike.inner_apply, conj_trivial, hv2]
    change 1 * (planeTangentEquiv q v).2 = (planeTangentEquiv q v).2
    ring
  have hv1 : tangentSpaceCastModel 𝓘(ℝ) q.1 (tangentSpaceProdEquiv q v).1 =
      (planeTangentEquiv q v).1 := by rw [tangentSpaceProdEquiv_apply]; rfl
  refine hconn.trans (Prod.ext ?_ ?_)
  · apply (tangentSpaceCastModel 𝓘(ℝ) q.1).injective
    rw [hin]
    simp only [zero_apply, zero_sub, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      smul_eq_mul]
    change -(strictPlaneWarping q.1 * (planeTangentEquiv q v).2 * (2 * strictPlaneWarping q.1)) =
      -2 * Real.exp (4 * q.1) * (planeTangentEquiv q v).2
    calc
      -(strictPlaneWarping q.1 * (planeTangentEquiv q v).2 * (2 * strictPlaneWarping q.1)) =
          -2 * (strictPlaneWarping q.1 * strictPlaneWarping q.1) * (planeTangentEquiv q v).2 := by
        ring
      _ = -2 * Real.exp (4 * q.1) * (planeTangentEquiv q v).2 := by rw [hexp]
  · apply (tangentSpaceCastModel 𝓘(ℝ) q.2).injective
    rw [hv1]
    simp only [zero_add, Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    change 2 * strictPlaneWarping q.1 * (planeTangentEquiv q v).1 / strictPlaneWarping q.1 =
      2 * (planeTangentEquiv q v).1
    rw [mul_assoc, mul_comm (strictPlaneWarping q.1),
      ← mul_assoc, mul_div_cancel_right₀ _ (strictPlaneWarping_ne_zero q.1)]

private theorem leviCivita_planeFieldX (q : StrictAlmostKenmotsuPlane)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    planeTangentEquiv q (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) StrictAlmostKenmotsuPlane
      planeFieldX q v) =
      (-2 * Real.exp (4 * (toPlaneProd q).1) * (planeTangentEquiv q v).2,
        2 * (planeTangentEquiv q v).1) :=
  leviCivita_planeFieldX_aux q v

private theorem leviCivita_strictHorizLift_aux (W : Π q : StrictAlmostKenmotsuPlane,
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q)
    (hW : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞ (T% W))
    (p : StrictAlmostKenmotsuPlane × ℝ) (u : TangentSpace strictModel p) :
    let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
      instRiemannianBundleStrictAlmostKenmotsu3
    let _ : IsContMDiffRiemannianBundle strictModel 1 ((ℝ × ℝ) × ℝ)
        (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
      instIsContMDiffRiemannianBundleStrictAlmostKenmotsu3
    strictTangentEquiv p
        (leviCivitaConnection strictModel (StrictAlmostKenmotsuPlane × ℝ)
          (prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) W 0) p u) =
      (planeTangentEquiv p.1
        (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) StrictAlmostKenmotsuPlane W p.1
          (tangentSpaceProdEquiv p u).1), 0) := by
  let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
    instRiemannianBundleStrictAlmostKenmotsu3
  let _ : IsContMDiffRiemannianBundle strictModel 1 ((ℝ × ℝ) × ℝ)
      (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
    instIsContMDiffRiemannianBundleStrictAlmostKenmotsu3
  have hf2 : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun _ : StrictAlmostKenmotsuPlane ↦ (1 : ℝ)) p.1 :=
    (contMDiff_const (n := ∞) _).mdifferentiableAt (by simp)
  have hWp : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent (T% W) p.1 :=
    (hW _).mdifferentiableAt (by simp)
  have h1 := isWarpedProduct_strictAlmostKenmotsu3
    |>.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf2 hWp u
  rw [mvfderiv_const, zero_apply, zero_div, zero_smul, tangentSpaceProdEquiv_apply] at h1
  exact h1

private theorem leviCivita_strictHorizLift (W : Π q : StrictAlmostKenmotsuPlane,
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q)
    (hW : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞ (T% W))
    (p : StrictAlmostKenmotsu3) (u : TangentSpace strictModel p) :
    strictTangentEquiv p
        (leviCivitaConnection strictModel StrictAlmostKenmotsu3
          (prodVectorField (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) W 0) p u) =
      (planeTangentEquiv (toStrictProd p).1
        (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) StrictAlmostKenmotsuPlane W (toStrictProd p).1
          (tangentSpaceProdEquiv (toStrictProd p) u).1), 0) :=
  leviCivita_strictHorizLift_aux W hW p u

private theorem leviCivita_strictFieldT (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldT p u =
      (2 * (strictTangentEquiv p u).1.2) • strictFieldX p := by
  apply (strictTangentEquiv p).injective
  rw [map_smul, strictTangentEquiv_fieldX]
  refine (leviCivita_strictHorizLift planeFieldT contMDiff_planeFieldT p u).trans ?_
  rw [leviCivita_planeFieldT, planeTangentEquiv_fst_prodEquiv (toStrictProd p) u]
  simp

private theorem leviCivita_strictFieldX (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldX p u =
      (-2 * Real.exp (4 * strictCoordTVal p) * (strictTangentEquiv p u).1.2) • strictFieldT p +
        (2 * (strictTangentEquiv p u).1.1) • strictFieldX p := by
  apply (strictTangentEquiv p).injective
  rw [map_add, map_smul, map_smul, strictTangentEquiv_fieldT, strictTangentEquiv_fieldX]
  refine (leviCivita_strictHorizLift planeFieldX contMDiff_planeFieldX p u).trans ?_
  rw [leviCivita_planeFieldX, planeTangentEquiv_fst_prodEquiv (toStrictProd p) u]
  simp [strictCoordTVal]

private theorem leviCivita_strictFieldY_aux (p : StrictAlmostKenmotsuPlane × ℝ)
    (u : TangentSpace strictModel p) :
    let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
      instRiemannianBundleStrictAlmostKenmotsu3
    let _ : IsContMDiffRiemannianBundle strictModel 1 ((ℝ × ℝ) × ℝ)
        (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
      instIsContMDiffRiemannianBundleStrictAlmostKenmotsu3
    leviCivitaConnection strictModel (StrictAlmostKenmotsuPlane × ℝ)
      (prodVectorField 0 (fun y : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) y).symm 1)) p u = 0 := by
  let _ : RiemannianBundle (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
    instRiemannianBundleStrictAlmostKenmotsu3
  let _ : IsContMDiffRiemannianBundle strictModel 1 ((ℝ × ℝ) × ℝ)
      (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ TangentSpace strictModel r) :=
    instIsContMDiffRiemannianBundleStrictAlmostKenmotsu3
  have hf2 : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun _ : StrictAlmostKenmotsuPlane ↦ (1 : ℝ)) p.1 :=
    (contMDiff_const (n := ∞) _).mdifferentiableAt (by simp)
  have h0P : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent
      (T% (0 : Π q : StrictAlmostKenmotsuPlane, TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)))).mdifferentiableAt one_ne_zero
  have h1R : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun y : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) y).symm 1)) p.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := isWarpedProduct_strictAlmostKenmotsu3
    |>.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf2 h0P h1R u
  have hmgrad : mgradient (𝓘(ℝ).prod 𝓘(ℝ)) (fun _ : StrictAlmostKenmotsuPlane ↦ (1 : ℝ)) p.1 =
      0 := by apply ext_inner_right ℝ; intro w; rw [inner_mgradient, mvfderiv_const]; simp
  apply (tangentSpaceProdEquiv p).injective
  rw [h1, map_zero, ((leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ)) StrictAlmostKenmotsuPlane
      ).isCovariantDerivativeOnUniv).zero trivial,
    leviCivitaConnection_const_vectorSpace (F := ℝ) 1 p.2, hmgrad, mvfderiv_const]
  exact Prod.ext (by simp) (by simp)

private theorem leviCivita_strictFieldY (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldY p u = 0 :=
  leviCivita_strictFieldY_aux p u

private theorem mvfderiv_planeExp_aux (c a : ℝ) (q : ℝ × ℝ) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) q) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (fun r : ℝ × ℝ ↦ c * Real.exp (a * r.1)) q v =
      c * a * Real.exp (a * q.1) * (planeTangentEquiv q v).1 := by
  let g : ℝ → ℝ := fun t ↦ c * Real.exp (a * t)
  exact (mvfderiv_comp_fst_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) g q v).trans
    (mvfderiv_real_of_hasDerivAt (hasDerivAt_const_mul_exp c a q.1) v.1)

private theorem mvfderiv_strictExp_aux (c a : ℝ) (p : StrictAlmostKenmotsuPlane × ℝ)
    (u : TangentSpace strictModel p) :
    mvfderiv strictModel
        (fun r : StrictAlmostKenmotsuPlane × ℝ ↦ c * Real.exp (a * (toPlaneProd r.1).1)) p u =
      c * a * Real.exp (a * (toPlaneProd p.1).1) * (strictTangentEquiv p u).1.1 := by
  let f₁ : StrictAlmostKenmotsuPlane → ℝ := fun q ↦ c * Real.exp (a * (toPlaneProd q).1)
  exact (mvfderiv_comp_fst_apply (I := 𝓘(ℝ).prod 𝓘(ℝ)) (J := 𝓘(ℝ)) f₁ p u).trans
    (mvfderiv_planeExp_aux c a p.1 u.1)

private theorem mvfderiv_strictExp (c a : ℝ) (p : StrictAlmostKenmotsu3)
    (u : TangentSpace strictModel p) :
    mvfderiv strictModel (fun q : StrictAlmostKenmotsu3 ↦ c * Real.exp (a * strictCoordTVal q))
        p u =
      c * a * Real.exp (a * strictCoordTVal p) * (strictTangentEquiv p u).1.1 :=
  mvfderiv_strictExp_aux c a p u

private theorem covDerivPhi_strictFieldT
    (X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p) (p : StrictAlmostKenmotsu3) :
    strictAlmostKenmotsu3Structure.covDerivPhi X strictFieldT p =
      (-2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2) •
        strictFieldY p := by
  set S := strictAlmostKenmotsu3Structure
  have hφ0 : (fun q ↦ S.φ q (strictFieldT q)) = 0 := funext S.φ_ξ
  have hφX : S.φ p (strictFieldX p) = Real.exp (2 * strictCoordTVal p) • strictFieldY p := by
    apply (strictTangentEquiv p).injective
    change strictTangentEquiv p (strictPhi p (strictFieldX p)) = _; simp
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφ0,
    ((leviCivitaConnection strictModel StrictAlmostKenmotsu3).isCovariantDerivativeOnUniv
      ).zero trivial,
    leviCivita_strictFieldT, zero_apply, zero_sub, map_smul, hφX, smul_smul, ← neg_smul]
  congr 1; ring

private theorem covDerivPhi_strictFieldX
    (X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p) (p : StrictAlmostKenmotsu3) :
    strictAlmostKenmotsu3Structure.covDerivPhi X strictFieldX p = 0 := by
  set S := strictAlmostKenmotsu3Structure
  have hφX : (fun q ↦ S.φ q (strictFieldX q)) =
      (fun q : StrictAlmostKenmotsu3 ↦ 1 * Real.exp (2 * strictCoordTVal q)) • strictFieldY := by
    funext q; apply (strictTangentEquiv q).injective
    change strictTangentEquiv q (strictPhi q (strictFieldX q)) = _; simp
  have hf : MDifferentiableAt strictModel 𝓘(ℝ)
      (fun q : StrictAlmostKenmotsu3 ↦ 1 * Real.exp (2 * strictCoordTVal q)) p :=
    (contMDiff_strictExp 1 2 p).mdifferentiableAt (by simp)
  have hY : MDifferentiableAt strictModel strictModel.tangent (T% strictFieldY) p :=
    (contMDiff_strictFieldY p).mdifferentiableAt (by simp)
  have hφT : S.φ p (strictFieldT p) = 0 := S.φ_ξ p
  have hφXp : S.φ p (strictFieldX p) = (1 * Real.exp (2 * strictCoordTVal p)) • strictFieldY p :=
    congrFun hφX p
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφX,
    ((leviCivitaConnection strictModel StrictAlmostKenmotsu3).isCovariantDerivativeOnUniv
      ).leibniz hY hf trivial,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, leviCivita_strictFieldY,
    smul_zero, zero_add, mvfderiv_strictExp 1 2, leviCivita_strictFieldX, map_add, map_smul,
    map_smul, hφT, smul_zero, zero_add, hφXp, smul_smul]
  have hc : 1 * 2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.1 =
      2 * (strictTangentEquiv p (X p)).1.1 * (1 * Real.exp (2 * strictCoordTVal p)) := by ring
  rw [hc, sub_self]

private theorem covDerivPhi_strictFieldY
    (X : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p) (p : StrictAlmostKenmotsu3) :
    strictAlmostKenmotsu3Structure.covDerivPhi X strictFieldY p =
      (2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2) •
        strictFieldT p := by
  set S := strictAlmostKenmotsu3Structure
  have hφY : (fun q ↦ S.φ q (strictFieldY q)) =
      (fun q : StrictAlmostKenmotsu3 ↦ -1 * Real.exp (-2 * strictCoordTVal q)) • strictFieldX := by
    funext q; apply (strictTangentEquiv q).injective
    change strictTangentEquiv q (strictPhi q (strictFieldY q)) = _; simp
  have hf : MDifferentiableAt strictModel 𝓘(ℝ)
      (fun q : StrictAlmostKenmotsu3 ↦ -1 * Real.exp (-2 * strictCoordTVal q)) p :=
    (contMDiff_strictExp (-1) (-2) p).mdifferentiableAt (by simp)
  have hX : MDifferentiableAt strictModel strictModel.tangent (T% strictFieldX) p :=
    (contMDiff_strictFieldX p).mdifferentiableAt (by simp)
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφY,
    ((leviCivitaConnection strictModel StrictAlmostKenmotsu3).isCovariantDerivativeOnUniv
      ).leibniz hX hf trivial,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, leviCivita_strictFieldY,
    map_zero, sub_zero, leviCivita_strictFieldX, mvfderiv_strictExp (-1) (-2), smul_add,
    smul_smul, smul_smul]
  have he : Real.exp (-2 * strictCoordTVal p) * Real.exp (4 * strictCoordTVal p) =
      Real.exp (2 * strictCoordTVal p) := by rw [← Real.exp_add]; ring_nf
  have hT : -1 * Real.exp (-2 * strictCoordTVal p) *
      (-2 * Real.exp (4 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2) =
      2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2 := by
    calc
      -1 * Real.exp (-2 * strictCoordTVal p) *
          (-2 * Real.exp (4 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2)
        = 2 * (Real.exp (-2 * strictCoordTVal p) * Real.exp (4 * strictCoordTVal p)) *
            (strictTangentEquiv p (X p)).1.2 := by ring
      _ = 2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2 := by rw [he]
  rw [hT]
  module

private theorem inner_covDerivPhi_strictAlmostKenmotsu3
    {X Z : Π p : StrictAlmostKenmotsu3, TangentSpace strictModel p}
    (hZ : ContMDiff strictModel strictModel.tangent ∞ (T% Z)) (p : StrictAlmostKenmotsu3)
    (v : TangentSpace strictModel p) :
    inner ℝ v (strictAlmostKenmotsu3Structure.covDerivPhi X Z p) =
      2 * Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p (X p)).1.2 *
        ((strictTangentEquiv p v).1.1 * (strictTangentEquiv p (Z p)).2 -
          (strictTangentEquiv p v).2 * (strictTangentEquiv p (Z p)).1.1) := by
  set S := strictAlmostKenmotsu3Structure
  have hZ_eq : Z = (fun q ↦ (strictTangentEquiv q (Z q)).1.1) • strictFieldT +
      ((fun q ↦ (strictTangentEquiv q (Z q)).1.2) • strictFieldX +
        (fun q ↦ (strictTangentEquiv q (Z q)).2) • strictFieldY) :=
    funext fun q ↦ strict_decomp q (Z q)
  have hzT := contMDiff_strictCoordT hZ
  have hzX := contMDiff_strictCoordX hZ
  have hzY := contMDiff_strictCoordY hZ
  conv_lhs => rw [hZ_eq]
  rw [S.covDerivPhi_add_right X (hzT.smul_section contMDiff_strictFieldT)
      ((hzX.smul_section contMDiff_strictFieldX).add_section
        (hzY.smul_section contMDiff_strictFieldY)) p,
    S.covDerivPhi_add_right X (hzX.smul_section contMDiff_strictFieldX)
      (hzY.smul_section contMDiff_strictFieldY) p,
    S.covDerivPhi_smul_right X hzT contMDiff_strictFieldT p,
    S.covDerivPhi_smul_right X hzX contMDiff_strictFieldX p,
    S.covDerivPhi_smul_right X hzY contMDiff_strictFieldY p,
    covDerivPhi_strictFieldT, covDerivPhi_strictFieldX, covDerivPhi_strictFieldY]
  simp only [smul_zero, zero_add, smul_smul, inner_add_right, inner_smul_right]
  rw [inner_strictAlmostKenmotsu3_eq p v (strictFieldY p),
    inner_strictAlmostKenmotsu3_eq p v (strictFieldT p)]
  simp only [strictTangentEquiv_fieldY, strictTangentEquiv_fieldT, mul_zero, mul_one, add_zero,
    zero_add]; ring

/-- `strictAlmostKenmotsu3Structure` is an almost Kenmotsu structure on the `3`-manifold
`StrictAlmostKenmotsu3`. -/
theorem isAlmostKenmotsu_strictAlmostKenmotsu3Structure :
    IsAlmostKenmotsu strictAlmostKenmotsu3Structure := by
  set S := strictAlmostKenmotsu3Structure
  refine ⟨fun X Y hX hY p ↦ ?_, fun X Y Z hX hY hZ p ↦ ?_⟩
  · have h2 : 2 * S.extDerivEta X Y p = 0 := by
      rw [S.two_mul_extDerivEta, S.twoDEta_eq_covDerivEta hX hY p,
        S.covDerivEta_eq_inner_covDeriv_ξ X hY p, S.covDerivEta_eq_inner_covDeriv_ξ Y hX p]
      change inner ℝ (leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldT p (X p))
          (Y p) -
        inner ℝ (leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldT p (Y p))
          (X p) = 0
      rw [leviCivita_strictFieldT, leviCivita_strictFieldT,
        inner_strictAlmostKenmotsu3_eq, inner_strictAlmostKenmotsu3_eq]
      simp only [map_smul, strictTangentEquiv_fieldX, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
        zero_mul, zero_add, add_zero]; ring
    linarith
  · have h3 := three_mul_extDerivFundamentalForm_eq_covDerivPhi S hX hY hZ p
    rw [inner_covDerivPhi_strictAlmostKenmotsu3 hZ p (Y p),
      inner_covDerivPhi_strictAlmostKenmotsu3 hX p (Z p),
      inner_covDerivPhi_strictAlmostKenmotsu3 hY p (X p)] at h3
    have hΦ : ∀ a b : TangentSpace strictModel p,
        S.fundamentalForm p a b =
          Real.exp (2 * strictCoordTVal p) *
            ((strictTangentEquiv p a).2 * (strictTangentEquiv p b).1.2 -
              (strictTangentEquiv p a).1.2 * (strictTangentEquiv p b).2) := fun a b ↦ by
      rw [S.fundamentalForm_def, inner_strictAlmostKenmotsu3_eq]
      change (strictTangentEquiv p a).1.1 * (strictTangentEquiv p (strictPhi p b)).1.1 +
          Real.exp (4 * strictCoordTVal p) *
            ((strictTangentEquiv p a).1.2 * (strictTangentEquiv p (strictPhi p b)).1.2) +
          (strictTangentEquiv p a).2 * (strictTangentEquiv p (strictPhi p b)).2 = _
      simp only [strictTangentEquiv_phi, mul_zero, zero_add]
      have he : Real.exp (4 * strictCoordTVal p) * Real.exp (-2 * strictCoordTVal p) =
          Real.exp (2 * strictCoordTVal p) := by rw [← Real.exp_add]; ring_nf
      calc
        Real.exp (4 * strictCoordTVal p) *
            ((strictTangentEquiv p a).1.2 *
              (-Real.exp (-2 * strictCoordTVal p) * (strictTangentEquiv p b).2)) +
            (strictTangentEquiv p a).2 *
              (Real.exp (2 * strictCoordTVal p) * (strictTangentEquiv p b).1.2)
          = -(Real.exp (4 * strictCoordTVal p) * Real.exp (-2 * strictCoordTVal p)) *
              ((strictTangentEquiv p a).1.2 * (strictTangentEquiv p b).2) +
            Real.exp (2 * strictCoordTVal p) *
              ((strictTangentEquiv p a).2 * (strictTangentEquiv p b).1.2) := by ring
        _ = _ := by rw [he]; ring
    have hw : 3 * (2 * etaWedgeFundamentalForm S p (X p) (Y p) (Z p)) =
        3 * extDerivFundamentalForm S X Y Z p := by
      rw [h3, etaWedgeFundamentalForm_def, hΦ, hΦ, hΦ]
      change 3 * (2 * ((1 / 3 : ℝ) *
        ((strictTangentEquiv p (X p)).1.1 * _ +
          (strictTangentEquiv p (Y p)).1.1 * _ +
          (strictTangentEquiv p (Z p)).1.1 * _))) = _; ring
    linarith

/-- On `StrictAlmostKenmotsu3`, the operator `h = (1 / 2) 𝓛_ξ φ` is nonzero (specifically at the
origin `((0, 0), 0)`). -/
theorem exists_hOp_ne_zero_strictAlmostKenmotsu3Structure :
    ∃ p : StrictAlmostKenmotsu3, hOp strictAlmostKenmotsu3Structure p ≠ 0 := by
  let p₀ : StrictAlmostKenmotsu3 := (((0 : ℝ), (0 : ℝ)), (0 : ℝ))
  refine ⟨p₀, fun hh0 ↦ ?_⟩
  have hcov := isAlmostKenmotsu_strictAlmostKenmotsu3Structure.covDeriv_ξ p₀ (strictFieldX p₀)
  change leviCivitaConnection strictModel StrictAlmostKenmotsu3 strictFieldT p₀
      (strictFieldX p₀) = _ at hcov
  rw [leviCivita_strictFieldT, hh0, LinearMap.zero_apply, map_zero, sub_zero] at hcov
  have hx := congrArg (fun v ↦ (strictTangentEquiv p₀ v).1.2) hcov
  have hη0 : strictAlmostKenmotsu3Structure.η p₀ (strictFieldX p₀) = 0 := by
    change strictEta p₀ (strictFieldX p₀) = 0; simp
  rw [hη0, zero_smul, sub_zero, map_smul, strictTangentEquiv_fieldX] at hx
  norm_num at hx

/-- `strictAlmostKenmotsu3Structure` is **not** Kenmotsu, witnessing the strictness of the
inclusion `IsKenmotsu ⊂ IsAlmostKenmotsu` in dimension `3`. -/
theorem not_isKenmotsu_strictAlmostKenmotsu3Structure :
    ¬ IsKenmotsu strictAlmostKenmotsu3Structure := by
  intro hk
  obtain ⟨p, hp⟩ := exists_hOp_ne_zero_strictAlmostKenmotsu3Structure
  exact hp (hk.hOp_eq_zero p)

/-- `strictAlmostKenmotsu3Structure` is **not** normal (`N^(1) ≠ 0`). -/
theorem not_isNormal_strictAlmostKenmotsu3Structure :
    ¬ strictAlmostKenmotsu3Structure.IsNormal := fun hn ↦
  not_isKenmotsu_strictAlmostKenmotsu3Structure
    ⟨isAlmostKenmotsu_strictAlmostKenmotsu3Structure, hn⟩

/-- Concrete specialization of the main non-existence theorem to the strictly non-normal almost
Kenmotsu `3`-manifold `StrictAlmostKenmotsu3`: no constant `λ : ℝ` makes `(g, ξ, λ)` a Ricci
soliton. -/
theorem not_exists_isRicciSoliton_strictAlmostKenmotsu3Structure :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      strictAlmostKenmotsu3Structure.ξ lam :=
  isAlmostKenmotsu_strictAlmostKenmotsu3Structure.not_exists_isRicciSoliton_ξ
    (by rw [finrank_strictAlmostKenmotsu3Model])

/-- Combined properties of `StrictAlmostKenmotsu3`: dimension `3`, `IsAlmostKenmotsu`,
non-Kenmotsu (`¬ IsKenmotsu`), nonvanishing `h ≠ 0`, and non-existence of Reeb Ricci solitons hold
simultaneously. -/
theorem isAlmostKenmotsu_and_not_isKenmotsu_strictAlmostKenmotsu3Structure :
    Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 ∧
      IsAlmostKenmotsu strictAlmostKenmotsu3Structure ∧
      ¬ IsKenmotsu strictAlmostKenmotsu3Structure ∧
      (∃ p : StrictAlmostKenmotsu3, hOp strictAlmostKenmotsu3Structure p ≠ 0) ∧
      ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        strictAlmostKenmotsu3Structure.ξ lam :=
  ⟨finrank_strictAlmostKenmotsu3Model, isAlmostKenmotsu_strictAlmostKenmotsu3Structure,
    not_isKenmotsu_strictAlmostKenmotsu3Structure,
    exists_hOp_ne_zero_strictAlmostKenmotsu3Structure,
    not_exists_isRicciSoliton_strictAlmostKenmotsu3Structure⟩

end StrictAlmostKenmotsuThree

end Papers.arxiv_1805_04451
