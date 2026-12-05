module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_02533.StinespringFunctor

/-!
# Pullback Naturality, Counit, and Pointwise Stinespring Adjunction

Formalizes Steps (iii), (v), and (vii)–(viii) (pointwise level) of Theorem 5.8 from
Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"* (`arXiv:1807.02533v2`,
*Compositionality* 1, Issue 2 (2019)):

- `stinePullbackHilbert`, `stinePullbackComponent`, `stinePullbackTrans`: pullback Hilbert isometry
  $L_f : \mathcal{H}_{\varphi \circ f} \to \mathcal{H}_\varphi$ and the oplax-naturality
  component natural transformations $\mathbf{Stine}_f$ (Theorem 5.8 step (iii)).
- `counitAnchorMap`, `counitAnRepComponent`, `counitAnRep`, `counitPAnRep`: counit isometry
  $m_{\pi,V} : \mathcal{H}_{\mathrm{Ad}_{V^*} \circ \pi} \to \mathcal{H}$ and pointwise counit
  natural transformations (Theorem 5.8 step (v)).
- `restAnRep_comp_stineFunctor`, `restPAnRep_comp_pStineFunctor`: strict identity
  $\mathbf{rest}_{\mathcal{A}} \circ \mathbf{Stine}_{\mathcal{A}} = \mathrm{id}$
  (Theorem 5.8 step (vii)).
- `stineAdjunction`, `pStineAdjunction`: pointwise Stinespring adjunctions
  $\mathbf{Stine}_{\mathcal{A}} \dashv \mathbf{rest}_{\mathcal{A}}$ (Theorem 5.8 steps
  (vii)–(viii)).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

section StinespringCounitAndPointwise

universe u v

/-- Extensionality for bounded linear maps out of a Stinespring Hilbert space on elementary tensors
$[a \otimes v]_\varphi$. -/
theorem clm_ext_stinespring {A K H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : A →CP (K →L[ℂ] K)) (f g : φ.StinespringSpace →L[ℂ] H)
    (h : ∀ (a : A) (v : K),
      f (φ.toStinespringSpace (a ⊗ₜ[ℂ] v)) = g (φ.toStinespringSpace (a ⊗ₜ[ℂ] v))) :
    f = g := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine φ.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq f.continuous g.continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a v => exact h a v
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Helper lifting a linear map `M : A ⊗[ℂ] K →ₗ[ℂ] H` preserving the Stinespring inner
product to a continuous linear isometry `φ.StinespringSpace →L[ℂ] H`. -/
noncomputable def stinespringMapOfInner {A K H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (M : A ⊗[ℂ] K →ₗ[ℂ] H)
    (hinner : ∀ (a b : A) (v w : K),
      ⟪M (a ⊗ₜ[ℂ] v), M (b ⊗ₜ[ℂ] w)⟫_ℂ = ⟪v, φ (star a * b) w⟫_ℂ) :
    φ.StinespringSpace →L[ℂ] H :=
  (LinearMap.mkContinuous
    (M.comp φ.toPreStinespring.symm.toLinearMap) 1 (fun v ↦ by
      change ‖M (φ.toPreStinespring.symm v)‖ ≤ 1 * ‖v‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ)]
      obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul (φ.toPreStinespring.symm v)
      have hvv : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n,
          ⟪ξ i, φ (star (a i) * a j) (ξ j)⟫_ℂ := by
        change φ.stinespringForm (φ.toPreStinespring.symm v) (φ.toPreStinespring.symm v) = _
        rw [hz]
        simp only [map_sum, LinearMap.sum_apply, CompletelyPositiveMap.stinespringForm_tmul]
        exact Finset.sum_comm
      have hM : ⟪M (φ.toPreStinespring.symm v), M (φ.toPreStinespring.symm v)⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, φ (star (a i) * a j) (ξ j)⟫_ℂ := by
        have hsum : M (φ.toPreStinespring.symm v) = ∑ i : Fin n, M (a i ⊗ₜ[ℂ] ξ i) := by
          rw [hz, map_sum]
        rw [hsum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hinner (a i) (a j) (ξ i) (ξ j)
      rw [hM, hvv])).fromCompletion

theorem stinespringMapOfInner_tmul {A K H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (M : A ⊗[ℂ] K →ₗ[ℂ] H)
    (hinner : ∀ (a b : A) (v w : K),
      ⟪M (a ⊗ₜ[ℂ] v), M (b ⊗ₜ[ℂ] w)⟫_ℂ = ⟪v, φ (star a * b) w⟫_ℂ)
    (a : A) (v : K) :
    stinespringMapOfInner φ M hinner (φ.toStinespringSpace (a ⊗ₜ[ℂ] v)) = M (a ⊗ₜ[ℂ] v) := by
  change (LinearMap.mkContinuous _ 1 _).fromCompletion
    (φ.toPreStinespring (a ⊗ₜ[ℂ] v) : φ.StinespringSpace) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem stinespringMapOfInner_isometry {A K H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (M : A ⊗[ℂ] K →ₗ[ℂ] H)
    (hinner : ∀ (a b : A) (v w : K),
      ⟪M (a ⊗ₜ[ℂ] v), M (b ⊗ₜ[ℂ] w)⟫_ℂ = ⟪v, φ (star a * b) w⟫_ℂ) :
    Isometry (stinespringMapOfInner φ M hinner) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun w ↦ ?_
  refine φ.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq (stinespringMapOfInner φ M hinner).continuous.norm continuous_norm) fun z ↦ ?_
  obtain ⟨n, a, ξ, rfl⟩ := exists_fin_tmul z
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  refine congrArg RCLike.re ?_
  simp only [map_sum, stinespringMapOfInner_tmul]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [φ.inner_toStinespringSpace_tmul]
  exact hinner (a i) (a j) (ξ i) (ξ j)

/-- Pullback Hilbert isometry $L_f : \mathcal{H}_{\varphi \circ f} \to \mathcal{H}_{\varphi}$
sending $[a' \otimes v]_{\varphi \circ f} \mapsto [f(a') \otimes v]_\varphi$
(Theorem 5.8 step (iii)). -/
noncomputable def stinePullbackHilbert {A' A : Type*} [CStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) :
    (compCP φ (cpOfStarAlgHom f)).StinespringSpace →L[ℂ] φ.StinespringSpace :=
  stinespringMapOfInner (compCP φ (cpOfStarAlgHom f))
    (φ.toStinespringSpace.comp
      (TensorProduct.map f.toLinearMap (LinearMap.id : K →ₗ[ℂ] K)))
    (fun a b v w ↦ by
      change ⟪φ.toStinespringSpace (f a ⊗ₜ[ℂ] v), φ.toStinespringSpace (f b ⊗ₜ[ℂ] w)⟫_ℂ = _
      rw [φ.inner_toStinespringSpace_tmul, ← map_star, ← map_mul, compCP_apply,
        cpOfStarAlgHom_apply])

@[simp] theorem stinePullbackHilbert_toStinespringSpace_tmul {A' A : Type*} [CStarAlgebra A']
    [PartialOrder A'] [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) (a' : A') (v : K) :
    stinePullbackHilbert f φ
        ((compCP φ (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
      φ.toStinespringSpace (f a' ⊗ₜ[ℂ] v) :=
  stinespringMapOfInner_tmul _ _ _ a' v

/-- `L_f` is an isometry (Equation (5.39)). -/
theorem stinePullbackHilbert_isometry {A' A : Type*} [CStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) :
    Isometry (stinePullbackHilbert f φ) :=
  stinespringMapOfInner_isometry _ _ _

theorem stinePullbackHilbert_intertwine {A' A : Type*} [CStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) (a' : A') :
    (stinePullbackHilbert f φ).comp ((compCP φ (cpOfStarAlgHom f)).stinespringRep a') =
      (φ.stinespringRep (f a')).comp (stinePullbackHilbert f φ) := by
  let φf := compCP φ (cpOfStarAlgHom f)
  refine clm_ext_stinespring φf _ _ fun b' v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [φf.stinespringRep_apply_toStinespringSpace_tmul,
    stinePullbackHilbert_toStinespringSpace_tmul,
    stinePullbackHilbert_toStinespringSpace_tmul,
    φ.stinespringRep_apply_toStinespringSpace_tmul, map_mul]

theorem stinePullbackHilbert_anchor_comm {A' A : Type*} [CStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) :
    (stinePullbackHilbert f φ).comp (compCP φ (cpOfStarAlgHom f)).stinespringOp =
      φ.stinespringOp.comp (ContinuousLinearMap.id ℂ K) := by
  let φf := compCP φ (cpOfStarAlgHom f)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [φf.stinespringOp_apply, stinePullbackHilbert_toStinespringSpace_tmul, map_one,
    φ.stinespringOp_apply]

theorem stinePullbackHilbert_anchor_adjoint_comm {A' A : Type*} [CStarAlgebra A']
    [PartialOrder A'] [StarOrderedRing A'] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (f : A' →⋆ₐ[ℂ] A) (φ : A →CP (K →L[ℂ] K)) :
    (ContinuousLinearMap.id ℂ K).comp (compCP φ (cpOfStarAlgHom f)).stinespringOp.adjoint =
      φ.stinespringOp.adjoint.comp (stinePullbackHilbert f φ) := by
  let φf := compCP φ (cpOfStarAlgHom f)
  refine clm_ext_stinespring φf _ _ fun a' v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [stinespringOp_adjoint_apply_toStinespringSpace,
    stinePullbackHilbert_toStinespringSpace_tmul,
    stinespringOp_adjoint_apply_toStinespringSpace]
  rfl

/-- Component morphism `Stine_f(X) = (id, L_f)` in `AnRep A'` (Theorem 5.8 step (iii)). -/
noncomputable def stinePullbackComponent {A' A : CAlg.{u}} (f : A' ⟶ A) (X : OCP.{u, v} A) :
    (stineFunctor.{u, v} A').obj ((ocpMap f).obj X) ⟶
      (anRepMap f).obj ((stineFunctor.{u, v} A).obj X) where
  baseHom := ContinuousLinearMap.id ℂ X.space
  hilbertHom := stinePullbackHilbert (f : A' →⋆ₐ[ℂ] A) X.map
  intertwine := stinePullbackHilbert_intertwine (f : A' →⋆ₐ[ℂ] A) X.map
  anchor_comm := stinePullbackHilbert_anchor_comm (f : A' →⋆ₐ[ℂ] A) X.map
  anchor_adjoint_comm := stinePullbackHilbert_anchor_adjoint_comm (f : A' →⋆ₐ[ℂ] A) X.map

@[simp] theorem stinePullbackComponent_baseHom {A' A : CAlg.{u}} (f : A' ⟶ A)
    (X : OCP.{u, v} A) :
    (stinePullbackComponent f X).baseHom = ContinuousLinearMap.id ℂ X.space := rfl

@[simp] theorem stinePullbackComponent_hilbertHom {A' A : CAlg.{u}} (f : A' ⟶ A)
    (X : OCP.{u, v} A) :
    (stinePullbackComponent f X).hilbertHom = stinePullbackHilbert (f : A' →⋆ₐ[ℂ] A) X.map := rfl

private theorem stineHilbertMap_ocpMap_apply_tmul {A' A : CAlg.{u}} (f : A' ⟶ A)
    {X Y : OCP.{u, v} A} (T : X ⟶ Y) (a' : A') (v : X.space) :
    stineHilbertMap ((ocpMap f).map T)
        ((compCP X.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
      (compCP Y.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] T.toCLM v) :=
  stineHilbertMap_toStinespringSpace_tmul ((ocpMap f).map T) a' v

/-- Extensionality on elementary tensors `[a' ⊗ v]_{φ ∘ f}` for pullback Stinespring spaces. -/
theorem clm_ext_ocpMap {A' A : CAlg.{u}} (f : A' ⟶ A) (X : OCP.{u, v} A)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (g₁ g₂ : ((ocpMap f).obj X).map.StinespringSpace →L[ℂ] H)
    (h : ∀ (a' : A') (v : X.space),
      g₁ ((compCP X.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v)) =
        g₂ ((compCP X.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v))) :
    g₁ = g₂ :=
  clm_ext_stinespring (compCP X.map (cpOfStarAlgHom f)) g₁ g₂ h

/-- Natural transformation `Stine_f : ocpMap f ⋙ stineFunctor A' ⟶ stineFunctor A ⋙ anRepMap f`
(Theorem 5.8 step (iii)). -/
noncomputable def stinePullbackTrans {A' A : CAlg.{u}} (f : A' ⟶ A) :
    ocpMap.{u, v} f ⋙ stineFunctor A' ⟶ stineFunctor A ⋙ anRepMap f where
  app X := stinePullbackComponent f X
  naturality {X Y} T := by
    refine AnRepHom.ext ?_ ?_
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      change (stinePullbackComponent f Y).baseHom (((ocpMap f).map T).toCLM v) =
        T.toCLM ((stinePullbackComponent f X).baseHom v)
      rw [stinePullbackComponent_baseHom, stinePullbackComponent_baseHom]
      rfl
    · refine clm_ext_ocpMap f X _ _ fun a' v ↦ ?_
      change stinePullbackHilbert (f : A' →⋆ₐ[ℂ] A) Y.map
          (stineHilbertMap ((ocpMap f).map T)
            ((compCP X.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v))) =
        stineHilbertMap T (stinePullbackHilbert (f : A' →⋆ₐ[ℂ] A) X.map
          ((compCP X.map (cpOfStarAlgHom f)).toStinespringSpace (a' ⊗ₜ[ℂ] v)))
      rw [stineHilbertMap_ocpMap_apply_tmul,
        stinePullbackHilbert_toStinespringSpace_tmul,
        stinePullbackHilbert_toStinespringSpace_tmul,
        stineHilbertMap_toStinespringSpace_tmul]

@[simp] theorem stinePullbackTrans_app {A' A : CAlg.{u}} (f : A' ⟶ A) (X : OCP.{u, v} A) :
    (stinePullbackTrans.{u, v} f).app X = stinePullbackComponent f X := rfl

/-- Underlying linear map on the algebraic tensor product for `counitAnchorMap`. -/
noncomputable def counitAnchorLinMap {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    A ⊗[ℂ] R.base →ₗ[ℂ] R.hilbert :=
  TensorProduct.lift
    { toFun := fun a ↦ ((R.rep a).comp R.anchor).toLinearMap
      map_add' := fun a b ↦ by
        ext v; simp only [map_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply]
      map_smul' := fun c a ↦ by
        ext v; simp only [map_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- Counit anchor map $m_{\pi,V} : \mathcal{H}_{\mathrm{Ad}_{V^*} \circ \pi} \to \mathcal{H}$
sending $\sum [a_i \otimes v_i] \mapsto \sum \pi(a_i) V v_i$ (Theorem 5.8 step (v)). -/
noncomputable def counitAnchorMap {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)).StinespringSpace →L[ℂ]
      R.hilbert :=
  stinespringMapOfInner
    (compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep))
    (counitAnchorLinMap R)
    (fun a b v w ↦ by
      change ⟪R.rep a (R.anchor v), R.rep b (R.anchor w)⟫_ℂ = _
      rw [compCP_apply, cpOfStarAlgHom_apply, adjointActionCP_apply,
        ContinuousLinearMap.adjoint_adjoint, map_mul, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right])

@[simp] theorem counitAnchorMap_toStinespringSpace_tmul {A : CAlg.{u}} (R : AnRep.{u, v} A)
    (a : A) (v : R.base) :
    counitAnchorMap R
        ((compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)).toStinespringSpace
          (a ⊗ₜ[ℂ] v)) =
      R.rep a (R.anchor v) :=
  stinespringMapOfInner_tmul _ _ _ a v

/-- `m_{π,V}` is an isometry even when `(K, H, π, V)` is not preserving (Equation (5.44)). -/
theorem counitAnchorMap_isometry {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    Isometry (counitAnchorMap R) :=
  stinespringMapOfInner_isometry _ _ _

theorem counitAnchorMap_intertwine {A : CAlg.{u}} (R : AnRep.{u, v} A) (a : A) :
    (counitAnchorMap R).comp
        ((compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)).stinespringRep a) =
      (R.rep a).comp (counitAnchorMap R) := by
  let φ := compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)
  refine clm_ext_stinespring φ _ _ fun b v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [φ.stinespringRep_apply_toStinespringSpace_tmul,
    counitAnchorMap_toStinespringSpace_tmul, counitAnchorMap_toStinespringSpace_tmul,
    map_mul, mul_apply_eq_comp]

theorem counitAnchorMap_anchor_comm {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (counitAnchorMap R).comp
        (compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)).stinespringOp =
      R.anchor.comp (ContinuousLinearMap.id ℂ R.base) := by
  let φ := compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [φ.stinespringOp_apply, counitAnchorMap_toStinespringSpace_tmul, map_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

theorem counitAnchorMap_anchor_adjoint_comm {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (ContinuousLinearMap.id ℂ R.base).comp
        (compCP (adjointActionCP R.anchor.adjoint)
          (cpOfStarAlgHom R.rep)).stinespringOp.adjoint =
      R.anchor.adjoint.comp (counitAnchorMap R) := by
  let φ := compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)
  refine clm_ext_stinespring φ _ _ fun a v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [stinespringOp_adjoint_apply_toStinespringSpace, counitAnchorMap_toStinespringSpace_tmul,
    compCP_apply, cpOfStarAlgHom_apply, adjointActionCP_apply,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

/-- Counit component `(id, m_{π,V})` in `AnRep A` (Theorem 5.8 step (v)). -/
noncomputable def counitAnRepComponent {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (stineFunctor.{u, v} A).obj ((restAnRep A).obj R) ⟶ R where
  baseHom := ContinuousLinearMap.id ℂ R.base
  hilbertHom := counitAnchorMap R
  intertwine := counitAnchorMap_intertwine R
  anchor_comm := counitAnchorMap_anchor_comm R
  anchor_adjoint_comm := counitAnchorMap_anchor_adjoint_comm R

@[simp] theorem counitAnRepComponent_baseHom {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (counitAnRepComponent R).baseHom = ContinuousLinearMap.id ℂ R.base := rfl

@[simp] theorem counitAnRepComponent_hilbertHom {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (counitAnRepComponent R).hilbertHom = counitAnchorMap R := rfl

private theorem stineHilbertMap_restAnRep_apply_tmul {A : CAlg.{u}} {R S : AnRep.{u, v} A}
    (T : R ⟶ S) (a : A) (v : R.base) :
    stineHilbertMap ((restAnRep A).map T)
        ((compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)).toStinespringSpace
          (a ⊗ₜ[ℂ] v)) =
      (compCP (adjointActionCP S.anchor.adjoint) (cpOfStarAlgHom S.rep)).toStinespringSpace
        (a ⊗ₜ[ℂ] T.baseHom v) :=
  stineHilbertMap_toStinespringSpace_tmul ((restAnRep A).map T) a v

/-- Extensionality on elementary tensors for the Stinespring space of `(restAnRep A).obj R`. -/
theorem clm_ext_restAnRep {A : CAlg.{u}} (R : AnRep.{u, v} A)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (g₁ g₂ : ((restAnRep A).obj R).map.StinespringSpace →L[ℂ] H)
    (h : ∀ (a : A) (v : R.base),
      g₁ ((compCP (adjointActionCP R.anchor.adjoint)
        (cpOfStarAlgHom R.rep)).toStinespringSpace (a ⊗ₜ[ℂ] v)) =
        g₂ ((compCP (adjointActionCP R.anchor.adjoint)
          (cpOfStarAlgHom R.rep)).toStinespringSpace (a ⊗ₜ[ℂ] v))) :
    g₁ = g₂ :=
  clm_ext_stinespring (compCP (adjointActionCP R.anchor.adjoint) (cpOfStarAlgHom R.rep)) g₁ g₂ h

/-- Counit natural transformation `m_A : restAnRep A ⋙ stineFunctor A ⟶ 𝟭 (AnRep A)`
(Theorem 5.8 step (v)). -/
noncomputable def counitAnRep (A : CAlg.{u}) :
    restAnRep.{u, v} A ⋙ stineFunctor A ⟶ 𝟭 (AnRep A) where
  app := counitAnRepComponent
  naturality {R S} T := by
    refine AnRepHom.ext ?_ ?_
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      change (counitAnRepComponent S).baseHom (((restAnRep A).map T).toCLM v) =
        T.baseHom ((counitAnRepComponent R).baseHom v)
      rw [counitAnRepComponent_baseHom, counitAnRepComponent_baseHom]
      rfl
    · refine clm_ext_restAnRep R _ _ fun a v ↦ ?_
      change counitAnchorMap S (stineHilbertMap ((restAnRep A).map T)
          ((compCP (adjointActionCP R.anchor.adjoint)
            (cpOfStarAlgHom R.rep)).toStinespringSpace (a ⊗ₜ[ℂ] v))) =
        T.hilbertHom (counitAnchorMap R
          ((compCP (adjointActionCP R.anchor.adjoint)
            (cpOfStarAlgHom R.rep)).toStinespringSpace (a ⊗ₜ[ℂ] v)))
      rw [stineHilbertMap_restAnRep_apply_tmul,
        counitAnchorMap_toStinespringSpace_tmul, counitAnchorMap_toStinespringSpace_tmul]
      calc S.rep a (S.anchor (T.baseHom v))
          = S.rep a (T.hilbertHom (R.anchor v)) :=
              congrArg (S.rep a) (congrArg (fun f : R.base →L[ℂ] S.hilbert ↦ f v)
                T.anchor_comm.symm)
        _ = T.hilbertHom (R.rep a (R.anchor v)) :=
              congrArg (fun f : R.hilbert →L[ℂ] S.hilbert ↦ f (R.anchor v))
                (T.intertwine a).symm

@[simp] theorem counitAnRep_app {A : CAlg.{u}} (R : AnRep.{u, v} A) :
    (counitAnRep.{u, v} A).app R = counitAnRepComponent R := rfl

/-- Restricted counit `m_A : restPAnRep A ⋙ pStineFunctor A ⟶ 𝟭 (PAnRep A)`
(Theorem 5.8 step (v)). -/
noncomputable def counitPAnRep (A : CAlg.{u}) :
    restPAnRep.{u, v} A ⋙ pStineFunctor A ⟶ 𝟭 (PAnRep A) where
  app R := ⟨(counitAnRep A).app R.1, isometry_id, counitAnchorMap_isometry R.1⟩
  naturality {_R _S} T := PAnRepHom.ext ((counitAnRep A).naturality T.toAnRepHom)

@[simp] theorem counitPAnRep_app_toAnRepHom {A : CAlg.{u}} (R : PAnRep.{u, v} A) :
    ((counitPAnRep.{u, v} A).app R).toAnRepHom = counitAnRepComponent R.1 := rfl

private theorem heq_ocpHom {A : CAlg.{u}} {X₁ X₂ Y₁ Y₂ : OCP.{u, v} A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (T₁ : X₁ ⟶ Y₁) (T₂ : X₂ ⟶ Y₂)
    (hT : HEq T₁.toCLM T₂.toCLM) : HEq T₁ T₂ := by
  subst hX hY
  exact heq_of_eq (OCPHom.ext (eq_of_heq hT))

private theorem heq_opStHom {A : CAlg.{u}} {X₁ X₂ Y₁ Y₂ : OpSt.{u, v} A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (T₁ : X₁ ⟶ Y₁) (T₂ : X₂ ⟶ Y₂)
    (hT : HEq T₁.toOCPHom.toCLM T₂.toOCPHom.toCLM) : HEq T₁ T₂ := by
  subst hX hY
  exact heq_of_eq (OpStHom.ext (OCPHom.ext (eq_of_heq hT)))

theorem rest_stine_obj_eq {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineFunctor.{u, v} A ⋙ restAnRep A).obj X = X := by
  rcases X with ⟨K, φ⟩
  change (⟨K, compCP (adjointActionCP φ.stinespringOp.adjoint)
    (cpOfStarAlgHom φ.stinespringRep)⟩ : OCP.{u, v} A) = ⟨K, φ⟩
  congr 1
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [compCP_apply, cpOfStarAlgHom_apply, adjointActionCP_apply,
    ContinuousLinearMap.adjoint_adjoint]
  exact φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a

/-- Step (vii) on the nose: $\mathbf{rest}_{\mathcal{A}} \circ \mathbf{Stine}_{\mathcal{A}} =
\mathrm{id}_{\mathbf{OCP}(\mathcal{A})}$. -/
theorem restAnRep_comp_stineFunctor (A : CAlg.{u}) :
    stineFunctor.{u, v} A ⋙ restAnRep A = 𝟭 (OCP.{u, v} A) :=
  Functor.hext (rest_stine_obj_eq (A := A)) fun {X Y} _T ↦
    heq_ocpHom (rest_stine_obj_eq X) (rest_stine_obj_eq Y) _ _ HEq.rfl

/-- Objectwise equality `(pStineFunctor A ⋙ restPAnRep A).obj X = X`. -/
theorem rest_pStine_obj_eq {A : CAlg.{u}} (X : OpSt.{u, v} A) :
    (pStineFunctor.{u, v} A ⋙ restPAnRep A).obj X = X := by
  rcases X with ⟨X, hX⟩
  exact Subtype.ext (rest_stine_obj_eq X)

/-- Step (vii) on the nose for operator states:
$\mathbf{rest}_{\mathcal{A}} \circ \mathbf{Stine}_{\mathcal{A}} =
\mathrm{id}_{\mathbf{OpSt}(\mathcal{A})}$. -/
theorem restPAnRep_comp_pStineFunctor (A : CAlg.{u}) :
    pStineFunctor.{u, v} A ⋙ restPAnRep A = 𝟭 (OpSt.{u, v} A) :=
  Functor.hext (rest_pStine_obj_eq (A := A)) fun {X Y} _T ↦
    heq_opStHom (rest_pStine_obj_eq X) (rest_pStine_obj_eq Y) _ _ HEq.rfl

theorem ocp_eqToHom_toCLM {A : CAlg.{u}} {X Y : OCP.{u, v} A} (h : X = Y) (v : X.space) :
    (eqToHom h).toCLM v = cast (congrArg OCP.space h) v := by
  subst h; rfl

theorem ocp_eqToHom_toCLM_id {A : CAlg.{u}} {K : Type (max u v)}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ ψ : A →CP (K →L[ℂ] K)} (h : (⟨K, φ⟩ : OCP.{u, v} A) = ⟨K, ψ⟩) :
    (eqToHom h).toCLM = ContinuousLinearMap.id ℂ K := by
  have hφ : φ = ψ := by cases h; rfl
  subst hφ; rfl

theorem opSt_eqToHom_toCLM {A : CAlg.{u}} {X Y : OpSt.{u, v} A} (h : X = Y) (v : X.1.space) :
    (eqToHom h).toOCPHom.toCLM v =
      cast (congrArg (fun Z : OpSt.{u, v} A ↦ Z.1.space) h) v := by
  subst h; rfl

theorem opSt_eqToHom_toOCPHom {A : CAlg.{u}} {X₁ X₂ : OpSt.{u, v} A} (h : X₁ = X₂) :
    (eqToHom h).toOCPHom = eqToHom (congrArg Subtype.val h) := by
  subst h; rfl

theorem pAnRep_eqToHom_toAnRepHom {A : CAlg.{u}} {R₁ R₂ : PAnRep.{u, v} A} (h : R₁ = R₂) :
    (eqToHom h).toAnRepHom = eqToHom (congrArg Subtype.val h) := by
  subst h; rfl

theorem anRep_eqToHom_baseHom {A : CAlg.{u}} {R₁ R₂ : AnRep.{u, v} A} (h : R₁ = R₂)
    (v : R₁.base) :
    (eqToHom h).baseHom v = cast (congrArg AnRep.base h) v := by
  subst h; rfl

theorem anRep_eqToHom_hilbertHom {A : CAlg.{u}} {R₁ R₂ : AnRep.{u, v} A} (h : R₁ = R₂)
    (w : R₁.hilbert) :
    (eqToHom h).hilbertHom w = cast (congrArg AnRep.hilbert h) w := by
  subst h; rfl

theorem stineHilbertMap_eqToHom_tmul_id {A : CAlg.{u}} {K : Type (max u v)}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {φ ψ : A →CP (K →L[ℂ] K)} (h : (⟨K, φ⟩ : OCP.{u, v} A) = ⟨K, ψ⟩)
    (a : A) (v : K) :
    stineHilbertMap (eqToHom h) (φ.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      ψ.toStinespringSpace (a ⊗ₜ[ℂ] v) := by
  have hφ : φ = ψ := by cases h; rfl
  subst hφ
  rw [eqToHom_refl, stineHilbertMap_id, ContinuousLinearMap.id_apply]

theorem anRep_eqToHom_stine_tmul {A : CAlg.{u}} {X₁ X₂ : OCP.{u, v} A}
    (hR : stineObj A X₁ = stineObj A X₂) (hX : X₁ = X₂) (hsp : X₁.space = X₂.space)
    (a : A) (v : X₁.space) :
    (eqToHom hR).hilbertHom (X₁.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      X₂.map.toStinespringSpace (a ⊗ₜ[ℂ] cast hsp v) := by
  subst hX
  rw [show hR = rfl from rfl, eqToHom_refl]
  rfl

private theorem stine_eqToHom_rest_toCLM_apply {A : CAlg.{u}} (X : OCP.{u, v} A)
    (h : X = (stineFunctor.{u, v} A ⋙ restAnRep A).obj X) (v : X.space) :
    (eqToHom h).toCLM v = v := by
  rcases X with ⟨K, φ⟩
  exact congrFun (congrArg DFunLike.coe (ocp_eqToHom_toCLM_id h)) v

private theorem rest_stine_eqToHom_toCLM_apply {A : CAlg.{u}} (R : AnRep.{u, v} A)
    (h : (restAnRep.{u, v} A).obj R =
      (stineFunctor.{u, v} A ⋙ restAnRep A).obj ((restAnRep A).obj R)) (v : R.base) :
    (eqToHom h).toCLM v = v := by
  rcases R with ⟨K, H, π, V⟩
  exact congrFun (congrArg DFunLike.coe (ocp_eqToHom_toCLM_id h)) v

private theorem counit_stine_base_apply {A : CAlg.{u}} (X : OCP.{u, v} A)
    (w : ((stineFunctor.{u, v} A).obj ((restAnRep A).obj ((stineFunctor A).obj X))).base) :
    ((counitAnRep.{u, v} A).app ((stineFunctor A).obj X)).baseHom w = w := rfl

private theorem stine_map_eqToHom_base_apply {A : CAlg.{u}} (X : OCP.{u, v} A)
    (h : X = (stineFunctor.{u, v} A ⋙ restAnRep A).obj X)
    (v : ((stineFunctor.{u, v} A).obj X).base) :
    ((stineFunctor.{u, v} A).map (eqToHom h)).baseHom v = (eqToHom h).toCLM v := rfl

private theorem stine_left_triangle_hilbert_tmul {A : CAlg.{u}} (X : OCP.{u, v} A)
    (h : X = (stineFunctor.{u, v} A ⋙ restAnRep A).obj X) (a : A) (v : X.space) :
    counitAnchorMap (stineObj A X)
        (stineHilbertMap (eqToHom h) (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v))) =
      X.map.toStinespringSpace (a ⊗ₜ[ℂ] v) := by
  have h1 : stineHilbertMap (eqToHom h) (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      (compCP (adjointActionCP (stineObj A X).anchor.adjoint)
        (cpOfStarAlgHom (stineObj A X).rep)).toStinespringSpace
        (a ⊗ₜ[ℂ] (v : (stineObj A X).base)) := by
    rcases X with ⟨K, φ⟩
    exact stineHilbertMap_eqToHom_tmul_id h a v
  refine (congrArg (counitAnchorMap (stineObj A X)) h1).trans ?_
  exact (counitAnchorMap_toStinespringSpace_tmul (stineObj A X) a v).trans
    (X.map.stinespringRep_apply_stinespringOp a v)

private theorem stine_left_triangle_aux {A : CAlg.{u}} (X : OCP.{u, v} A)
    (h : X = (stineFunctor.{u, v} A ⋙ restAnRep A).obj X) :
    (stineFunctor.{u, v} A).map (eqToHom h) ≫
        (counitAnRep.{u, v} A).app ((stineFunctor A).obj X) =
      𝟙 ((stineFunctor A).obj X) := by
  refine AnRepHom.ext ?_ ?_
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [anRep_comp_baseHom, ContinuousLinearMap.comp_apply, anRep_id_baseHom,
      ContinuousLinearMap.id_apply]
    exact (counit_stine_base_apply X _).trans
      ((stine_map_eqToHom_base_apply X h v).trans (stine_eqToHom_rest_toCLM_apply X h v))
  · refine clm_ext_stinespring X.map _ _ fun a v ↦ ?_
    change counitAnchorMap (stineObj A X)
        (stineHilbertMap (eqToHom h) (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v))) =
      X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)
    exact stine_left_triangle_hilbert_tmul X h a v

private theorem rest_counit_toCLM_apply {A : CAlg.{u}} (R : AnRep.{u, v} A)
    (w : ((stineFunctor.{u, v} A ⋙ restAnRep A).obj ((restAnRep A).obj R)).space) :
    ((restAnRep A).map ((counitAnRep.{u, v} A).app R)).toCLM w = w := rfl

private theorem stine_right_triangle_aux {A : CAlg.{u}} (R : AnRep.{u, v} A)
    (h : (restAnRep.{u, v} A).obj R =
      (stineFunctor.{u, v} A ⋙ restAnRep A).obj ((restAnRep A).obj R)) :
    eqToHom h ≫ (restAnRep A).map ((counitAnRep.{u, v} A).app R) =
      𝟙 ((restAnRep A).obj R) := by
  refine OCPHom.ext (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ocp_comp_toCLM, ContinuousLinearMap.comp_apply, ocp_id_toCLM,
    ContinuousLinearMap.id_apply]
  exact (rest_counit_toCLM_apply R _).trans (rest_stine_eqToHom_toCLM_apply R h v)

/-- Pointwise adjunction $\mathbf{Stine}_{\mathcal{A}} \dashv \mathbf{rest}_{\mathcal{A}}$
between `OCP A` and `AnRep A` (Theorem 5.8 steps (vii)–(viii)). -/
noncomputable def stineAdjunction (A : CAlg.{u}) :
    stineFunctor.{u, v} A ⊣ restAnRep.{u, v} A where
  unit := eqToHom (restAnRep_comp_stineFunctor.{u, v} A).symm
  counit := counitAnRep.{u, v} A
  left_triangle_components X := by
    rw [CategoryTheory.eqToHom_app]
    exact stine_left_triangle_aux X (Functor.congr_obj (restAnRep_comp_stineFunctor A).symm X)
  right_triangle_components R := by
    rw [CategoryTheory.eqToHom_app]
    exact stine_right_triangle_aux R
      (Functor.congr_obj (restAnRep_comp_stineFunctor A).symm ((restAnRep A).obj R))

/-- Restricted pointwise adjunction $\mathbf{Stine}_{\mathcal{A}} \dashv
\mathbf{rest}_{\mathcal{A}}$ between `OpSt A` and `PAnRep A` (Theorem 5.8 steps
(vii)–(viii)). -/
noncomputable def pStineAdjunction (A : CAlg.{u}) :
    pStineFunctor.{u, v} A ⊣ restPAnRep.{u, v} A where
  unit := eqToHom (restPAnRep_comp_pStineFunctor.{u, v} A).symm
  counit := counitPAnRep.{u, v} A
  left_triangle_components X := by
    rw [CategoryTheory.eqToHom_app]
    refine PAnRepHom.ext ?_
    change (stineFunctor.{u, v} A).map
          (eqToHom (Functor.congr_obj (restPAnRep_comp_pStineFunctor.{u, v} A).symm X)).toOCPHom ≫
        (counitAnRep.{u, v} A).app ((stineFunctor A).obj X.1) =
      𝟙 ((stineFunctor A).obj X.1)
    rw [opSt_eqToHom_toOCPHom]
    exact stine_left_triangle_aux X.1 _
  right_triangle_components R := by
    rw [CategoryTheory.eqToHom_app]
    refine OpStHom.ext ?_
    change (eqToHom (Functor.congr_obj (restPAnRep_comp_pStineFunctor.{u, v} A).symm
          ((restPAnRep A).obj R))).toOCPHom ≫
        (restAnRep A).map ((counitAnRep.{u, v} A).app R.1) =
      𝟙 ((restAnRep A).obj R.1)
    rw [opSt_eqToHom_toOCPHom]
    exact stine_right_triangle_aux R.1 _

end StinespringCounitAndPointwise

end Papers.arxiv_1807_02533
