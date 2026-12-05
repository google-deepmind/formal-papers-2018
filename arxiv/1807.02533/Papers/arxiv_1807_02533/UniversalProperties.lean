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

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Papers.arxiv_1807_02533.StinespringAdjunction

/-!
# Universal Properties of Stinespring Representations

Formalizes Section 6 (first half, up to Remark 6.17) of Arthur J. Parzygnat, *"Stinespring's
construction as an adjunction"* (`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)):

- `StinespringRep`, `AnRep.IsStinespringOf`, `StinespringRep.IsMinimal`, `stineRep`: Stinespring
  dilations/representations of an OCP map `(K, φ)` and their minimality predicate
  (Definition 6.1, Remark 6.3), bridged to `CStarAlgebra.StinespringDilation`.
- `instCategoryStinespringRep`: the category of Stinespring representations of a fixed OCP map
  with morphisms `(id_K, L)` (Remark 6.8).
- `stineUniversalMorphism`, `universalPropMorphismStine`, `universalPropMorphismStine_preserving`:
  universal property for arbitrary OCP / OpSt morphisms `T : (K, φ) ⟶ (L, ψ)` into any
  Stinespring representation of `(L, ψ)` (Corollary 6.4).
- `stineInitialMorphism`, `stinespringInitial`, `stineRep_isInitial`: initiality of
  $\mathbf{Stine}_{\mathcal{A}}(\mathcal{K}, \varphi)$ among Stinespring representations of
  `(\mathcal{K}, \varphi)` (Corollary 6.7, Remark 6.8).
- `stineRep_isMinimal`, `counitMap_linearIsometryEquiv_of_isMinimal`,
  `minimalStinespring_uniqueIso`: minimality of $\mathbf{Stine}_{\mathcal{A}}(\mathcal{K},\varphi)$
  and unitary uniqueness (Corollary 6.9), bridged to `StinespringDilation.minimalEquiv`.
- `stinePullbackRep`, `stinePullbackComponent_eq_counit`, `stinePullbackComponent_comp`:
  universal characterization (Equation (6.12)) and functoriality (Equation (6.13)) of
  $\mathbf{Stine}_f$ under $^*$-homomorphisms `f : A' ⟶ A`
  (Corollary 6.11).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

section StinespringRepCategory

universe u v

/-- Predicate expressing that an anchored representation `R : AnRep A` is a Stinespring
representation of `X : OCP A`, i.e. $\mathbf{rest}_{\mathcal{A}}(R) = X$
(Remark 6.3). -/
def AnRep.IsStinespringOf {A : CAlg.{u}} (R : AnRep.{u, v} A) (X : OCP.{u, v} A) : Prop :=
  (restAnRep A).obj R = X

theorem isStinespringOf_iff_dilation {A : CAlg.{u}}
    {K H : Type (max u v)} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : K →L[ℂ] H) (φ : A →CP (K →L[ℂ] K)) :
    (⟨K, H, π, V⟩ : AnRep.{u, v} A).IsStinespringOf ⟨K, φ⟩ ↔
      CStarAlgebra.IsStinespringDilation φ.toLinearMap π V := by
  constructor
  · intro h a
    have hmap : compCP (adjointActionCP V.adjoint) (cpOfStarAlgHom π) = φ := by
      cases h; rfl
    have hfa := congrArg (fun ψ : A →CP (K →L[ℂ] K) ↦ ψ a) hmap
    rw [compCP_apply, cpOfStarAlgHom_apply, adjointActionCP_apply,
      ContinuousLinearMap.adjoint_adjoint] at hfa
    exact hfa
  · intro h
    change (⟨K, compCP (adjointActionCP V.adjoint) (cpOfStarAlgHom π)⟩ : OCP.{u, v} A) = ⟨K, φ⟩
    congr 1
    refine DFunLike.ext _ _ fun a ↦ ?_
    rw [compCP_apply, cpOfStarAlgHom_apply, adjointActionCP_apply,
      ContinuousLinearMap.adjoint_adjoint]
    exact h a

/-- Bundled Stinespring representation/dilation `(K, H, π, V)` of an OCP map `X = (K, φ)` on `A`
(Definition 6.1). -/
structure StinespringRep {A : CAlg.{u}} (X : OCP.{u, v} A) : Type (max u v + 1) where
  /-- The dilation Hilbert space `H`. -/
  hilbert : Type (max u v)
  /-- `NormedAddCommGroup` structure on `hilbert`. -/
  [instNormedAddCommGroup : NormedAddCommGroup hilbert]
  /-- `InnerProductSpace` structure on `hilbert`. -/
  [instInnerProductSpace : InnerProductSpace ℂ hilbert]
  /-- `CompleteSpace` structure on `hilbert`. -/
  [instCompleteSpace : CompleteSpace hilbert]
  /-- The unital `C*`-algebra representation `π : A →⋆ₐ[ℂ] B(H)`. -/
  rep : A →⋆ₐ[ℂ] (hilbert →L[ℂ] hilbert)
  /-- The anchor operator `V : K →L[ℂ] H`. -/
  anchor : X.space →L[ℂ] hilbert
  compress_eq : ∀ a : A, anchor.adjoint.comp ((rep a).comp anchor) = X.map a

instance {A : CAlg.{u}} {X : OCP.{u, v} A} (R : StinespringRep X) :
    NormedAddCommGroup R.hilbert :=
  R.instNormedAddCommGroup

instance {A : CAlg.{u}} {X : OCP.{u, v} A} (R : StinespringRep X) :
    InnerProductSpace ℂ R.hilbert :=
  R.instInnerProductSpace

instance {A : CAlg.{u}} {X : OCP.{u, v} A} (R : StinespringRep X) :
    CompleteSpace R.hilbert :=
  R.instCompleteSpace

/-- View a `StinespringRep X` as an anchored representation `AnRep A` (Definition 6.1). -/
def StinespringRep.toAnRep {A : CAlg.{u}} {X : OCP.{u, v} A} (R : StinespringRep X) :
    AnRep.{u, v} A where
  base := X.space
  hilbert := R.hilbert
  rep := R.rep
  anchor := R.anchor

@[simp] theorem StinespringRep.toAnRep_base {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) : R.toAnRep.base = X.space := rfl

@[simp] theorem StinespringRep.toAnRep_hilbert {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) : R.toAnRep.hilbert = R.hilbert := rfl

@[simp] theorem StinespringRep.toAnRep_rep {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) : R.toAnRep.rep = R.rep := rfl

@[simp] theorem StinespringRep.toAnRep_anchor {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) : R.toAnRep.anchor = R.anchor := rfl

/-- Remark 6.3: every `StinespringRep X` satisfies
`(restAnRep A).obj R.toAnRep = X`. -/
theorem StinespringRep.restAnRep_toAnRep {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) :
    (restAnRep A).obj R.toAnRep = X := by
  rcases X with ⟨K, φ⟩
  exact (isStinespringOf_iff_dilation R.rep R.anchor φ).mpr R.compress_eq

theorem StinespringRep.isStinespringOf_toAnRep {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) : R.toAnRep.IsStinespringOf X :=
  R.restAnRep_toAnRep

/-- Bridge from `StinespringRep X` to `PaperLib`'s `CStarAlgebra.StinespringDilation`. -/
def StinespringRep.toStinespringDilation {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) :
    CStarAlgebra.StinespringDilation.{max u v} X.map.toLinearMap where
  Space := R.hilbert
  rep := R.rep
  op := R.anchor
  compress_eq := R.compress_eq

/-- Convert a `CStarAlgebra.StinespringDilation.{max u v} X.map.toLinearMap` into
`StinespringRep X`. -/
def ofStinespringDilation {A : CAlg.{u}} {X : OCP.{u, v} A}
    (D : CStarAlgebra.StinespringDilation.{max u v} X.map.toLinearMap) :
    StinespringRep X where
  hilbert := D.Space
  rep := D.rep
  anchor := D.op
  compress_eq := D.compress_eq

/-- Minimality of a Stinespring representation: density of `span {π(a) V v : a ∈ A, v ∈ K}` in `H`
(Definition 6.1). -/
def StinespringRep.IsMinimal {A : CAlg.{u}} {X : OCP.{u, v} A} (R : StinespringRep X) : Prop :=
  R.toStinespringDilation.IsMinimal

@[simp] theorem StinespringRep.isMinimal_iff {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) :
    R.IsMinimal ↔ Dense (Submodule.span ℂ
      {ξ : R.hilbert | ∃ (a : A) (v : X.space), R.rep a (R.anchor v) = ξ} : Set R.hilbert) :=
  Iff.rfl

theorem StinespringRep.isMinimal_iff_denseRange_evalTensor {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) :
    R.IsMinimal ↔ DenseRange R.toStinespringDilation.evalTensor :=
  R.toStinespringDilation.isMinimal_iff_denseRange_evalTensor

/-- The canonical Stinespring representation $\mathbf{Stine}_{\mathcal{A}}(\mathcal{K}, \varphi)$
(Corollary 6.7, Corollary 6.9). -/
noncomputable def stineRep (A : CAlg.{u}) (X : OCP.{u, v} A) : StinespringRep X where
  hilbert := X.map.StinespringSpace
  rep := X.map.stinespringRep
  anchor := X.map.stinespringOp
  compress_eq := X.map.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp

@[simp] theorem stineRep_toAnRep {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineRep A X).toAnRep = stineObj A X := rfl

theorem stineRep_toStinespringDilation {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineRep A X).toStinespringDilation = X.map.stinespringDilation := rfl

/-- Morphisms in the category of Stinespring representations of `(K, φ)` are morphisms of
anchored representations of the form `(id_K, L)` (Remark 6.8). -/
@[ext]
structure StinespringRepHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R S : StinespringRep X) : Type (max u v) where
  /-- The bounded linear intertwiner `L : R.hilbert →L[ℂ] S.hilbert`. -/
  hilbertHom : R.hilbert →L[ℂ] S.hilbert
  intertwine : ∀ a : A, hilbertHom.comp (R.rep a) = (S.rep a).comp hilbertHom
  anchor_comm : hilbertHom.comp R.anchor = S.anchor
  anchor_adjoint_comm : R.anchor.adjoint = S.anchor.adjoint.comp hilbertHom

/-- Convert a `StinespringRepHom` into an `AnRepHom` with `baseHom = id`. -/
def StinespringRepHom.toAnRepHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    {R S : StinespringRep X} (f : StinespringRepHom R S) :
    R.toAnRep ⟶ S.toAnRep where
  baseHom := ContinuousLinearMap.id ℂ X.space
  hilbertHom := f.hilbertHom
  intertwine := f.intertwine
  anchor_comm := f.anchor_comm.trans (ContinuousLinearMap.comp_id S.anchor).symm
  anchor_adjoint_comm := (ContinuousLinearMap.id_comp R.anchor.adjoint).trans f.anchor_adjoint_comm

/-- Category of Stinespring representations of a fixed OCP map `X` (Remark 6.8). -/
instance instCategoryStinespringRep {A : CAlg.{u}} (X : OCP.{u, v} A) :
    Category (StinespringRep X) where
  Hom R S := StinespringRepHom R S
  id R :=
    { hilbertHom := ContinuousLinearMap.id ℂ R.hilbert
      intertwine _ := rfl
      anchor_comm := rfl
      anchor_adjoint_comm := rfl }
  comp f g :=
    { hilbertHom := g.hilbertHom.comp f.hilbertHom
      intertwine a := by
        rw [ContinuousLinearMap.comp_assoc, f.intertwine a, ← ContinuousLinearMap.comp_assoc,
          g.intertwine a, ContinuousLinearMap.comp_assoc]
      anchor_comm := by
        rw [ContinuousLinearMap.comp_assoc, f.anchor_comm, g.anchor_comm]
      anchor_adjoint_comm := by
        rw [f.anchor_adjoint_comm, ← ContinuousLinearMap.comp_assoc, g.anchor_adjoint_comm,
          ContinuousLinearMap.comp_assoc] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp] theorem stinespringRep_id_hilbertHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (R : StinespringRep X) :
    StinespringRepHom.hilbertHom (𝟙 R) = ContinuousLinearMap.id ℂ R.hilbert := rfl

@[simp] theorem stinespringRep_comp_hilbertHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    {R S T : StinespringRep X} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hilbertHom = g.hilbertHom.comp f.hilbertHom := rfl

/-- Faithful forgetful functor from `StinespringRep X` to `AnRep A` (Remark 6.8). -/
def stinespringRepToAnRep {A : CAlg.{u}} (X : OCP.{u, v} A) :
    StinespringRep X ⥤ AnRep.{u, v} A where
  obj R := R.toAnRep
  map f := f.toAnRepHom
  map_id _ := AnRepHom.ext rfl rfl
  map_comp _ _ := AnRepHom.ext rfl rfl

theorem stinespringRepToAnRep_faithful {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stinespringRepToAnRep X).Faithful where
  map_injective h := StinespringRepHom.ext (congrArg AnRepHom.hilbertHom h)

end StinespringRepCategory

section UniversalPropertiesSection6a

universe u v

/-- Direct counit isometry $m_{\pi,V} : \mathcal{H}_{\varphi} \to \mathcal{H}$ out of
`X.map.StinespringSpace` for a Stinespring representation `S : StinespringRep X`, avoiding
`eqToHom` transports on `StinespringSpace`. -/
noncomputable def StinespringRep.counitMap {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    X.map.StinespringSpace →L[ℂ] S.hilbert :=
  stinespringMapOfInner X.map (counitAnchorLinMap S.toAnRep) (fun a b v w ↦ by
    change ⟪S.rep a (S.anchor v), S.rep b (S.anchor w)⟫_ℂ = ⟪v, X.map (star a * b) w⟫_ℂ
    have h1 : S.rep (star a * b) (S.anchor w) = (S.rep a).adjoint (S.rep b (S.anchor w)) := by
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← h1]
    exact congrArg (⟪v, ·⟫_ℂ) (DFunLike.congr_fun (S.compress_eq (star a * b)) w))

@[simp] theorem StinespringRep.counitMap_toStinespringSpace_tmul {A : CAlg.{u}}
    {X : OCP.{u, v} A} (S : StinespringRep X) (a : A) (v : X.space) :
    S.counitMap (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) = S.rep a (S.anchor v) :=
  stinespringMapOfInner_tmul _ _ _ a v

theorem StinespringRep.counitMap_isometry {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) : Isometry S.counitMap :=
  stinespringMapOfInner_isometry _ _ _

theorem StinespringRep.counitMap_intertwine {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) (a : A) :
    S.counitMap.comp (X.map.stinespringRep a) = (S.rep a).comp S.counitMap := by
  refine clm_ext_stinespring X.map _ _ fun b v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [X.map.stinespringRep_apply_toStinespringSpace_tmul,
    S.counitMap_toStinespringSpace_tmul, S.counitMap_toStinespringSpace_tmul,
    map_mul, mul_apply_eq_comp]

theorem StinespringRep.counitMap_anchor_comm {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    S.counitMap.comp X.map.stinespringOp = S.anchor := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [X.map.stinespringOp_apply, S.counitMap_toStinespringSpace_tmul, map_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

theorem StinespringRep.counitMap_anchor_adjoint_comm {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    X.map.stinespringOp.adjoint = S.anchor.adjoint.comp S.counitMap := by
  refine clm_ext_stinespring X.map _ _ fun a v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [stinespringOp_adjoint_apply_toStinespringSpace, S.counitMap_toStinespringSpace_tmul]
  exact (DFunLike.congr_fun (S.compress_eq a) v).symm

universe u_cast in
private lemma cast_defeq_eq' {α β : Sort u_cast} (h : α = β) (a : α) (b : β) (hab : HEq a b) :
    cast h a = b := by
  subst h; cases hab; rfl

private theorem stine_map_eqToHom_counit_baseHom_apply {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (R : AnRep.{u, v} A) (hY : Y = (restAnRep A).obj R) (T : X ⟶ Y) (v : X.space) :
    ((stineFunctor A).map T ≫
      eqToHom (congrArg (stineFunctor A).obj hY) ≫ (counitAnRep A).app R).baseHom v =
      cast (congrArg OCP.space hY) (T.toCLM v) := by
  subst hY
  rw [eqToHom_refl, Category.id_comp]
  rfl

private theorem restAnRep_map_eq_iff_baseHom_eq {A : CAlg.{u}}
    {X Y : OCP.{u, v} A} (T : X ⟶ Y) (S : StinespringRep Y)
    (𝒯 : stineObj A X ⟶ S.toAnRep) :
    (restAnRep A).map 𝒯 =
        eqToHom (rest_stine_obj_eq X) ≫ T ≫ eqToHom S.restAnRep_toAnRep.symm ↔
      𝒯.baseHom = T.toCLM := by
  have hRHS : (eqToHom (rest_stine_obj_eq X) ≫ T ≫
      eqToHom S.restAnRep_toAnRep.symm).toCLM = T.toCLM := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (eqToHom S.restAnRep_toAnRep.symm).toCLM
      (T.toCLM ((eqToHom (rest_stine_obj_eq X)).toCLM v)) = T.toCLM v
    rw [ocp_eqToHom_toCLM, ocp_eqToHom_toCLM]
    have hL : cast (congrArg OCP.space (rest_stine_obj_eq X)) v = (v : X.space) :=
      cast_defeq_eq' _ _ (v : X.space) HEq.rfl
    rw [hL]
    exact cast_defeq_eq' _ _ (T.toCLM v) HEq.rfl
  constructor
  · intro h
    exact (congrArg OCPHom.toCLM h).trans hRHS
  · intro h
    refine OCPHom.ext (h.trans hRHS.symm)

/-- Explicit unique morphism $\mathcal{T} = (T, m_{\rho, W} L_T)$ from
$\mathbf{Stine}_{\mathcal{A}}(\mathcal{K},\varphi)$ to any Stinespring representation
$(\mathcal{L}, \mathcal{I}, \rho, W)$ of $\psi$ (Corollary 6.4). -/
noncomputable def stineUniversalMorphism {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    stineObj A X ⟶ S.toAnRep where
  baseHom := T.toCLM
  hilbertHom := S.counitMap.comp (stineHilbertMap T)
  intertwine a := by
    change (S.counitMap.comp (stineHilbertMap T)).comp (X.map.stinespringRep a) =
      (S.rep a).comp (S.counitMap.comp (stineHilbertMap T))
    rw [ContinuousLinearMap.comp_assoc, stineHilbertMap_intertwine T a,
      ← ContinuousLinearMap.comp_assoc, S.counitMap_intertwine a,
      ContinuousLinearMap.comp_assoc]
  anchor_comm := by
    change (S.counitMap.comp (stineHilbertMap T)).comp X.map.stinespringOp =
      S.anchor.comp T.toCLM
    rw [ContinuousLinearMap.comp_assoc, stineHilbertMap_anchor_comm T,
      ← ContinuousLinearMap.comp_assoc, S.counitMap_anchor_comm]
  anchor_adjoint_comm := by
    change T.toCLM.comp X.map.stinespringOp.adjoint =
      S.anchor.adjoint.comp (S.counitMap.comp (stineHilbertMap T))
    rw [stineHilbertMap_anchor_adjoint_comm T, S.counitMap_anchor_adjoint_comm,
      ContinuousLinearMap.comp_assoc]

@[simp] theorem stineUniversalMorphism_baseHom {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    (stineUniversalMorphism T S).baseHom = T.toCLM := rfl

@[simp] theorem stineUniversalMorphism_hilbertHom {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    (stineUniversalMorphism T S).hilbertHom = S.counitMap.comp (stineHilbertMap T) := rfl

theorem stineUniversalMorphism_hilbertHom_tmul {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) (a : A) (v : X.space) :
    (stineUniversalMorphism T S).hilbertHom (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      S.rep a (S.anchor (T.toCLM v)) := by
  change S.counitMap (stineHilbertMap T (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v))) =
    S.rep a (S.anchor (T.toCLM v))
  rw [stineHilbertMap_toStinespringSpace_tmul, S.counitMap_toStinespringSpace_tmul]

/-- Corollary 6.4: given `T : (K, φ) ⟶ (L, ψ)` in `OCP A` and any
Stinespring representation `S = (L, I, ρ, W)` of `ψ`, there exists a unique morphism
`𝒯 : stineObj A X ⟶ S.toAnRep` satisfying `rest_A(𝒯) = T` (equivalently `𝒯.baseHom = T.toCLM`),
explicitly `𝒯 = stineUniversalMorphism T S`. -/
theorem universalPropMorphismStine {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    ∃! 𝒯 : stineObj A X ⟶ S.toAnRep,
      (restAnRep A).map 𝒯 =
        eqToHom (rest_stine_obj_eq X) ≫ T ≫ eqToHom S.restAnRep_toAnRep.symm := by
  have huniv := universalPropertyAdjunction_left (stineAdjunction.{u, v} A) X S.toAnRep
    (T ≫ eqToHom S.restAnRep_toAnRep.symm)
  obtain ⟨𝒯₀, h𝒯₀, huniq⟩ := huniv
  have hunit : (stineAdjunction.{u, v} A).unit.app X = eqToHom (rest_stine_obj_eq X).symm := by
    change (eqToHom (restAnRep_comp_stineFunctor.{u, v} A).symm).app X = _
    rw [CategoryTheory.eqToHom_app]
  refine ⟨𝒯₀, ?_, fun 𝒯 h𝒯 ↦ ?_⟩
  · rw [hunit] at h𝒯₀
    have hcomp := congrArg (eqToHom (rest_stine_obj_eq X) ≫ ·) h𝒯₀
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hcomp
    exact hcomp
  · let 𝒯' : (stineFunctor A).obj X ⟶ S.toAnRep := 𝒯
    have h𝒯' : (stineAdjunction.{u, v} A).unit.app X ≫ (restAnRep A).map 𝒯' =
        T ≫ eqToHom S.restAnRep_toAnRep.symm := by
      have h0 : (restAnRep A).map 𝒯' =
          eqToHom (rest_stine_obj_eq X) ≫ T ≫ eqToHom S.restAnRep_toAnRep.symm := h𝒯
      rw [hunit, h0, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    exact huniq 𝒯' h𝒯'

/-- Direct `baseHom` uniqueness formulation of Corollary 6.4:
there exists a unique `𝒯 : stineObj A X ⟶ S.toAnRep` with `𝒯.baseHom = T.toCLM`, namely
`stineUniversalMorphism T S`. -/
theorem universalPropMorphismStine_baseHom {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    ∃! 𝒯 : stineObj A X ⟶ S.toAnRep, 𝒯.baseHom = T.toCLM := by
  have h := universalPropMorphismStine T S
  simp only [restAnRep_map_eq_iff_baseHom_eq] at h
  exact h

theorem stineUniversalMorphism_unique {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) {𝒯 : stineObj A X ⟶ S.toAnRep}
    (h𝒯 : 𝒯.baseHom = T.toCLM) :
    𝒯 = stineUniversalMorphism T S :=
  (universalPropMorphismStine_baseHom T S).unique h𝒯 (stineUniversalMorphism_baseHom T S)

theorem stineUniversalMorphism_eq_adjunction {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (S : StinespringRep Y) :
    stineUniversalMorphism T S =
      (stineFunctor A).map T ≫
        eqToHom (congrArg (stineFunctor A).obj S.restAnRep_toAnRep.symm) ≫
        (counitAnRep A).app S.toAnRep := by
  refine (stineUniversalMorphism_unique T S ?_).symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  exact (stine_map_eqToHom_counit_baseHom_apply S.toAnRep S.restAnRep_toAnRep.symm T v).trans
    (cast_defeq_eq' _ _ (T.toCLM v) HEq.rfl)

/-- Preserving clause of Corollary 6.4: if `T` is a morphism of
operator states (`Isometry T.toCLM`), then the unique morphism `𝒯 = stineUniversalMorphism T S`
consists of two isometries (hence lifts uniquely to `PAnRep`). -/
theorem universalPropMorphismStine_preserving {A : CAlg.{u}} {X : OpSt.{u, v} A}
    {Y : OCP.{u, v} A} (T : X.1 ⟶ Y) (hT : Isometry T.toCLM)
    (S : StinespringRep Y) :
    Isometry (stineUniversalMorphism T S).baseHom ∧
      Isometry (stineUniversalMorphism T S).hilbertHom := by
  rw [stineUniversalMorphism_baseHom, stineUniversalMorphism_hilbertHom]
  exact ⟨hT, S.counitMap_isometry.comp (stineHilbertMap_isometry T hT)⟩

/-- Canonical initial morphism `(stineRep A X) ⟶ S` in `StinespringRep X` with Hilbert map
`S.counitMap` (Corollary 6.7). -/
noncomputable def stineInitialMorphism {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) : stineRep A X ⟶ S where
  hilbertHom := S.counitMap
  intertwine := S.counitMap_intertwine
  anchor_comm := S.counitMap_anchor_comm
  anchor_adjoint_comm := S.counitMap_anchor_adjoint_comm

@[simp] theorem stineInitialMorphism_hilbertHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    (stineInitialMorphism S).hilbertHom = S.counitMap := rfl

theorem stineInitialMorphism_toAnRepHom_eq {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    (stineInitialMorphism S).toAnRepHom = stineUniversalMorphism (𝟙 X) S :=
  stineUniversalMorphism_unique (𝟙 X) S rfl

/-- Corollary 6.7: given any Stinespring representation `S` of `(K, φ)`,
there exists a unique morphism `𝒯 : stineObj A X ⟶ S.toAnRep` with `𝒯.baseHom = id` (i.e.
`rest_A(𝒯) = id_K`), namely `(id_K, S.counitMap)`, and both components are isometries. -/
theorem stinespringInitial {A : CAlg.{u}} {X : OCP.{u, v} A} (S : StinespringRep X) :
    ∃! 𝒯 : stineObj A X ⟶ S.toAnRep, 𝒯.baseHom = ContinuousLinearMap.id ℂ X.space ∧
      𝒯.hilbertHom = S.counitMap ∧ Isometry 𝒯.baseHom ∧ Isometry 𝒯.hilbertHom := by
  refine ⟨(stineInitialMorphism S).toAnRepHom, ⟨rfl, rfl, isometry_id,
    S.counitMap_isometry⟩, fun 𝒯 ⟨hbase, _⟩ ↦ ?_⟩
  exact (stineUniversalMorphism_unique (𝟙 X) S hbase).trans
    (stineInitialMorphism_toAnRepHom_eq S).symm

/-- Remark 6.8: $\mathbf{Stine}_{\mathcal{A}}(\mathcal{K}, \varphi)$ is an
initial object in the category `StinespringRep X`. -/
noncomputable def stineRep_isInitial (A : CAlg.{u}) (X : OCP.{u, v} A) :
    Limits.IsInitial (stineRep A X) :=
  Limits.IsInitial.ofUniqueHom (fun S ↦ stineInitialMorphism S) fun S f ↦ by
    apply (stinespringRepToAnRep_faithful X).map_injective
    exact (stineUniversalMorphism_unique (𝟙 X) S rfl).trans
      (stineInitialMorphism_toAnRepHom_eq S).symm

/-- Forward part of Corollary 6.9:
$\mathbf{Stine}_{\mathcal{A}}(\mathcal{K}, \varphi)$ is a minimal Stinespring representation. -/
theorem stineRep_isMinimal (A : CAlg.{u}) (X : OCP.{u, v} A) :
    (stineRep A X).IsMinimal :=
  X.map.isMinimal_stinespringDilation

/-- In a minimal Stinespring representation `S` of `X`, the counit isometry
`S.counitMap` is surjective onto `S.hilbert`, hence a unitary equivalence
(`LinearIsometryEquiv`) `X.map.StinespringSpace ≃ₗᵢ[ℂ] S.hilbert`. -/
noncomputable def counitMap_linearIsometryEquiv_of_isMinimal {A : CAlg.{u}}
    {X : OCP.{u, v} A} (S : StinespringRep X) (hS : S.IsMinimal) :
    X.map.StinespringSpace ≃ₗᵢ[ℂ] S.hilbert :=
  let m := S.counitMap
  have hm_iso : Isometry m := S.counitMap_isometry
  have hm_surj : Function.Surjective m := by
    have hclosed : IsClosed (Set.range m) := hm_iso.isClosedEmbedding.isClosed_range
    have hdense : closure (Submodule.span ℂ
        {ξ : S.hilbert | ∃ (a : A) (v : X.space), S.rep a (S.anchor v) = ξ} : Set S.hilbert) =
        Set.univ :=
      (S.isMinimal_iff.mp hS).closure_eq
    have hsub : Submodule.span ℂ
        {ξ : S.hilbert | ∃ (a : A) (v : X.space), S.rep a (S.anchor v) = ξ} ≤
        LinearMap.range m.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨a, v, rfl⟩
      exact ⟨X.map.toStinespringSpace (a ⊗ₜ[ℂ] v), S.counitMap_toStinespringSpace_tmul a v⟩
    have hlin : (Submodule.span ℂ
        {ξ : S.hilbert | ∃ (a : A) (v : X.space), S.rep a (S.anchor v) = ξ} : Set S.hilbert) ⊆
        Set.range m := hsub
    rw [← Set.range_eq_univ]
    exact Set.eq_univ_of_univ_subset (hdense ▸ closure_minimal hlin hclosed)
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := m.toLinearMap, norm_map' := hm_iso.norm_map_of_map_zero (map_zero m) } hm_surj

/-- Corollary 6.9 (converse): for any minimal Stinespring representation `S`
of `X = (K, φ)`, there exists a unique isomorphism `iso : stineRep A X ≅ S` in `StinespringRep X`
(equivalently a unique isomorphism `stineObj A X ≅ S.toAnRep` in `AnRep A` with `baseHom = id`);
both `iso.hom.baseHom` and `iso.hom.hilbertHom` are unitary (`LinearIsometryEquiv`), and
`iso.hom.hilbertHom` agrees with `StinespringDilation.minimalEquiv`. -/
theorem minimalStinespring_uniqueIso {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) (hS : S.IsMinimal) :
    ∃! iso : stineRep A X ≅ S,
      (∀ w : X.space, iso.hom.toAnRepHom.baseHom w = w) ∧
      ∃ U : X.map.StinespringSpace ≃ₗᵢ[ℂ] S.hilbert,
        iso.hom.hilbertHom = U.toLinearIsometry.toContinuousLinearMap ∧
        U = (stineRep A X).toStinespringDilation.minimalEquiv (stineRep_isMinimal A X) hS := by
  let Umin : X.map.StinespringSpace ≃ₗᵢ[ℂ] S.hilbert :=
    (stineRep A X).toStinespringDilation.minimalEquiv (stineRep_isMinimal A X) hS
  let Uinv : S.hilbert →L[ℂ] X.map.StinespringSpace :=
    Umin.symm.toLinearIsometry.toContinuousLinearMap
  have hhom_eq_Umin : (stineInitialMorphism S).hilbertHom =
      Umin.toLinearIsometry.toContinuousLinearMap := by
    refine clm_ext_stinespring X.map _ _ fun a v ↦ ?_
    change S.counitMap (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      Umin (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v))
    have hL : S.counitMap (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) = S.rep a (S.anchor v) :=
      S.counitMap_toStinespringSpace_tmul a v
    have hR : Umin (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) = S.rep a (S.anchor v) := by
      have hgen : X.map.toStinespringSpace (a ⊗ₜ[ℂ] v) =
          (stineRep A X).rep a ((stineRep A X).anchor v) :=
        (X.map.stinespringRep_apply_stinespringOp a v).symm
      rw [hgen]
      exact CStarAlgebra.StinespringDilation.minimalEquiv_apply_rep_op
        (stineRep_isMinimal A X) hS a v
    exact hL.trans hR.symm
  let g : S ⟶ stineRep A X :=
    { hilbertHom := Uinv
      intertwine := fun a ↦ by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        change Umin.symm (S.rep a y) = X.map.stinespringRep a (Umin.symm y)
        apply Umin.injective
        rw [Umin.apply_symm_apply]
        have hinter := CStarAlgebra.StinespringDilation.minimalEquiv_apply_rep
          (stineRep_isMinimal A X) hS a (Umin.symm y)
        exact (hinter.trans (congrArg (S.rep a) (Umin.apply_symm_apply y))).symm
      anchor_comm := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        change Umin.symm (S.anchor v) = X.map.stinespringOp v
        apply Umin.injective
        rw [Umin.apply_symm_apply]
        exact (CStarAlgebra.StinespringDilation.minimalEquiv_apply_op
          (stineRep_isMinimal A X) hS v).symm
      anchor_adjoint_comm := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        have hcomp := DFunLike.congr_fun (stineInitialMorphism S).anchor_adjoint_comm (Umin.symm y)
        have h2 : (stineInitialMorphism S).hilbertHom (Umin.symm y) = y := by
          rw [hhom_eq_Umin]
          exact Umin.apply_symm_apply y
        have h3 : (S.anchor.adjoint.comp (stineInitialMorphism S).hilbertHom) (Umin.symm y) =
            S.anchor.adjoint y :=
          congrArg S.anchor.adjoint h2
        exact (hcomp.trans h3).symm }
  let iso : stineRep A X ≅ S :=
    { hom := stineInitialMorphism S
      inv := g
      hom_inv_id := by
        refine StinespringRepHom.ext (ContinuousLinearMap.ext fun w ↦ ?_)
        change Umin.symm ((stineInitialMorphism S).hilbertHom w) = w
        rw [hhom_eq_Umin]
        exact Umin.symm_apply_apply w
      inv_hom_id := by
        refine StinespringRepHom.ext (ContinuousLinearMap.ext fun y ↦ ?_)
        change (stineInitialMorphism S).hilbertHom (Umin.symm y) = y
        rw [hhom_eq_Umin]
        exact Umin.apply_symm_apply y }
  refine ⟨iso, ⟨fun _ ↦ rfl, Umin, hhom_eq_Umin, rfl⟩, fun iso' _ ↦ ?_⟩
  refine Iso.ext (StinespringRepHom.ext (ContinuousLinearMap.ext fun w ↦ ?_))
  have huniq := (stineRep_isInitial A X).hom_ext iso'.hom (stineInitialMorphism S)
  exact congrArg (fun (f : stineRep A X ⟶ S) ↦ f.hilbertHom w) huniq

/-- Pullback of `stineObj A X` along `f : A' ⟶ A` viewed as a `StinespringRep ((ocpMap f).obj X)`
whose `.toAnRep` is definitionally `(anRepMap f).obj (stineObj A X)`. -/
noncomputable def stinePullbackRep {A' A : CAlg.{u}} (f : A' ⟶ A) (X : OCP.{u, v} A) :
    StinespringRep ((ocpMap f).obj X) :=
  let f' : A' →⋆ₐ[ℂ] A := f
  { hilbert := X.map.StinespringSpace
    rep := X.map.stinespringRep.comp f'
    anchor := X.map.stinespringOp
    compress_eq := fun a' ↦ by
      change X.map.stinespringOp.adjoint.comp
          ((X.map.stinespringRep (f' a')).comp X.map.stinespringOp) =
        compCP X.map (cpOfStarAlgHom f') a'
      rw [X.map.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp, compCP_apply,
        cpOfStarAlgHom_apply] }

@[simp] theorem stinePullbackRep_toAnRep {A' A : CAlg.{u}} (f : A' ⟶ A) (X : OCP.{u, v} A) :
    (stinePullbackRep f X).toAnRep = (anRepMap f).obj (stineObj A X) := rfl

/-- Corollary 6.11 (Equation (6.12)):
`stinePullbackComponent f X` is the unique morphism `(stineObj A' ((ocpMap f).obj X)) ⟶
((anRepMap f).obj (stineObj A X))` in `AnRep A'` whose `baseHom = id`, and equals
$m_{\mathcal{A}'}(\mathbf{AnRep}_f(\mathbf{Stine}_{\mathcal{A}}(\mathcal{K},\varphi)))$. -/
theorem stinePullbackComponent_eq_counit {A' A : CAlg.{u}} (f : A' ⟶ A)
    (X : OCP.{u, v} A) :
    (∃! 𝒯 : stineObj A' ((ocpMap f).obj X) ⟶ (anRepMap f).obj (stineObj A X),
      𝒯.baseHom = ContinuousLinearMap.id ℂ X.space) ∧
    stinePullbackComponent f X =
      eqToHom (congrArg (stineFunctor A').obj
        (stinePullbackRep f X).restAnRep_toAnRep.symm) ≫
        (counitAnRep A').app ((anRepMap f).obj (stineObj A X)) := by
  have huniv := universalPropMorphismStine_baseHom (𝟙 ((ocpMap f).obj X)) (stinePullbackRep f X)
  have heq : stinePullbackComponent f X = stineUniversalMorphism (𝟙 ((ocpMap f).obj X))
      (stinePullbackRep f X) :=
    stineUniversalMorphism_unique (𝟙 ((ocpMap f).obj X)) (stinePullbackRep f X) rfl
  have hid : (stineFunctor A').map (𝟙 ((ocpMap f).obj X)) =
      𝟙 ((stineFunctor A').obj ((ocpMap f).obj X)) :=
    (stineFunctor A').map_id ((ocpMap f).obj X)
  refine ⟨huniv, heq.trans ?_⟩
  rw [stineUniversalMorphism_eq_adjunction, hid, Category.id_comp]
  rfl

private lemma anRep_eqToHom_baseHom_apply' {A : CAlg.{u}} {R₁ R₂ : AnRep.{u, v} A}
    (h : R₁ = R₂) (v : R₁.base) (w : R₂.base) (hvw : HEq v w) :
    (eqToHom h).baseHom v = w := by
  subst h; cases hvw; rfl

private lemma cast_stine_tmul' {A : CAlg.{u}} {X₁ X₂ : OCP.{u, v} A}
    (h : (stineObj A X₁).hilbert = (stineObj A X₂).hilbert) (hX : X₁ = X₂)
    (a : A) (v : X₁.space) :
    cast h (X₁.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      X₂.map.toStinespringSpace (a ⊗ₜ[ℂ] cast (congrArg OCP.space hX) v) := by
  subst hX; rfl

/-- Functoriality in Corollary 6.11 (Equation (6.13)):
$\mathbf{Stine}_{f \circ f'}(\mathcal{K}, \varphi) =
\mathbf{Stine}_f(\mathcal{K}, \varphi) \circ \mathbf{Stine}_{f'}(\mathcal{K}, \varphi \circ f)$
for composable $^*$-homomorphisms `f' : A'' ⟶ A'` and `f : A' ⟶ A`. -/
theorem stinePullbackComponent_comp {A'' A' A : CAlg.{u}}
    (f' : A'' ⟶ A') (f : A' ⟶ A) (X : OCP.{u, v} A)
    (hAobj : (anRepMap (f' ≫ f)).obj (stineObj A X) =
      (anRepMap f').obj ((anRepMap f).obj (stineObj A X)))
    (hOobj : (ocpMap (f' ≫ f)).obj X = (ocpMap f').obj ((ocpMap f).obj X)) :
    stinePullbackComponent (f' ≫ f) X ≫ eqToHom hAobj =
      eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj) ≫
        stinePullbackComponent f' ((ocpMap f).obj X) ≫
        (anRepMap f').map (stinePullbackComponent f X) := by
  refine AnRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_) ?_
  · have hb1 : (stinePullbackComponent (f' ≫ f) X ≫ eqToHom hAobj).baseHom v =
        (v : X.space) := by
      change (eqToHom hAobj).baseHom ((stinePullbackComponent (f' ≫ f) X).baseHom v) = v
      exact anRep_eqToHom_baseHom_apply' hAobj _ (v : X.space) HEq.rfl
    have hb2 : (eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj) ≫
          stinePullbackComponent f' ((ocpMap f).obj X) ≫
          (anRepMap f').map (stinePullbackComponent f X)).baseHom v = (v : X.space) := by
      change ((anRepMap f').map (stinePullbackComponent f X)).baseHom
        ((stinePullbackComponent f' ((ocpMap f).obj X)).baseHom
          ((eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj)).baseHom v)) = v
      exact anRep_eqToHom_baseHom_apply' (congrArg (stineFunctor.{u, v} A'').obj hOobj)
        v (v : X.space) HEq.rfl
    exact hb1.trans hb2.symm
  · refine clm_ext_stinespring ((ocpMap (f' ≫ f)).obj X).map _ _ fun a'' v ↦ ?_
    let v' : X.space := v
    let fg' : A'' →⋆ₐ[ℂ] A := f' ≫ f
    let f₀' : A'' →⋆ₐ[ℂ] A' := f'
    let f₀ : A' →⋆ₐ[ℂ] A := f
    have hpull : (stinePullbackComponent (f' ≫ f) X).hilbertHom
        (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v')) =
        X.map.toStinespringSpace (fg' a'' ⊗ₜ[ℂ] v') :=
      stinePullbackHilbert_toStinespringSpace_tmul _ X.map a'' v'
    have hh1 : (stinePullbackComponent (f' ≫ f) X ≫ eqToHom hAobj).hilbertHom
          (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v)) =
        X.map.toStinespringSpace (fg' a'' ⊗ₜ[ℂ] v') := by
      change (eqToHom hAobj).hilbertHom ((stinePullbackComponent (f' ≫ f) X).hilbertHom
        (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v'))) = _
      exact (anRep_eqToHom_hilbertHom hAobj _).trans
        ((congrArg (cast (congrArg AnRep.hilbert hAobj)) hpull).trans
          (cast_defeq_eq' _ _ _ HEq.rfl))
    have hh2 : (eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj) ≫
          stinePullbackComponent f' ((ocpMap f).obj X) ≫
          (anRepMap f').map (stinePullbackComponent f X)).hilbertHom
          (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v)) =
        X.map.toStinespringSpace (fg' a'' ⊗ₜ[ℂ] v') := by
      change ((anRepMap f').map (stinePullbackComponent f X)).hilbertHom
        ((stinePullbackComponent f' ((ocpMap f).obj X)).hilbertHom
          ((eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj)).hilbertHom
            (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v')))) = _
      let v1 : ((ocpMap f').obj ((ocpMap f).obj X)).space :=
        cast (congrArg OCP.space hOobj) (v' : ((ocpMap (f' ≫ f)).obj X).space)
      have h0 : (eqToHom (congrArg (stineFunctor.{u, v} A'').obj hOobj)).hilbertHom
            (((ocpMap (f' ≫ f)).obj X).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v')) =
          ((ocpMap f').obj ((ocpMap f).obj X)).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v1) :=
        (anRep_eqToHom_hilbertHom _ _).trans (cast_stine_tmul' _ hOobj a'' v')
      have h1 : (stinePullbackComponent f' ((ocpMap f).obj X)).hilbertHom
            (((ocpMap f').obj ((ocpMap f).obj X)).map.toStinespringSpace (a'' ⊗ₜ[ℂ] v1)) =
          ((ocpMap f).obj X).map.toStinespringSpace (f₀' a'' ⊗ₜ[ℂ] v1) :=
        stinePullbackHilbert_toStinespringSpace_tmul f₀' ((ocpMap f).obj X).map a'' v1
      have h2 : ((anRepMap f').map (stinePullbackComponent f X)).hilbertHom
            (((ocpMap f).obj X).map.toStinespringSpace (f₀' a'' ⊗ₜ[ℂ] v1)) =
          X.map.toStinespringSpace (f₀ (f₀' a'') ⊗ₜ[ℂ] v1) :=
        stinePullbackHilbert_toStinespringSpace_tmul f₀ X.map (f₀' a'') v1
      have hv1 : v1 = v' := cast_defeq_eq' _ _ v' HEq.rfl
      have h3 : X.map.toStinespringSpace (f₀ (f₀' a'') ⊗ₜ[ℂ] v1) =
          X.map.toStinespringSpace (fg' a'' ⊗ₜ[ℂ] v') := by
        change X.map.toStinespringSpace (fg' a'' ⊗ₜ[ℂ] v1) = _
        rw [hv1]
      exact (congrArg (fun z ↦
          ((anRepMap f').map (stinePullbackComponent f X)).hilbertHom
            ((stinePullbackComponent f' ((ocpMap f).obj X)).hilbertHom z)) h0).trans
        ((congrArg ((anRepMap f').map (stinePullbackComponent f X)).hilbertHom h1).trans
          (h2.trans h3))
    exact hh1.trans hh2.symm

end UniversalPropertiesSection6a

end Papers.arxiv_1807_02533
