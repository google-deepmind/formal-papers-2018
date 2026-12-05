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

public import Papers.arxiv_1807_02533.UniversalProperties
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness

/-!
# Comparison with the GNS Construction and GNS Adjunction

Formalizes Section 7 (Example 7.1 and Remark 7.3) of Arthur J. Parzygnat, *"Stinespring's
construction as an adjunction"* (`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)):

- `cpOfPositiveFunctional_apply`, `gnsStinespringEquiv`, `gnsUniversalMap`: canonical unitary
  intertwiner identifying the GNS representation of a positive functional $\omega$ with
  $\mathbf{Stine}_{\mathcal{A}}(\mathbb{C}, \tilde{\omega})$ and matching the initial morphism
  `m_{π, V}([a]_ω) = π(a)(V 1)` (Example 7.1, with `gnsStinespringEquiv` universe-polymorphic in
  `A : Type*` and `gnsUniversalMap` at `CAlg.{0}` matching `ℂ : Type`).
- `PRep`, `PRepHom`, `StateCat`, `pRepMap`, `stateCatMap`, `PRepFunctor`, `StateFunctor`,
  `pRest`, `pGNS`, `pGNSAdjunction`: the categories and functors of pointed representations and
  states (Remark 7.3, at `u = v = 0` so `ℂ : Type` sits directly as the base Hilbert space).
- `sigma`, `upsilon`, `sigma_faithful`, `upsilon_faithful`, `sigma_not_full_of_nonempty`,
  `upsilon_not_full_of_nonempty`: faithful non-full embeddings $\Sigma : \mathbf{Rep}^{\bullet}
  \Rightarrow \mathbf{PAnRep}$ and $\Upsilon : \mathbf{States} \Rightarrow \mathbf{OpSt}$
  together with their phase-factor characterizations (Remark 7.3).
- `sigma_comp_rest_eq`, `pGNSOplaxTrans`, `pGNSUpsilonIso`, `upsilonStineIsoPGNS`: strict
  commutativity $\mathbf{rest} \circ \Sigma = \Upsilon \circ \mathbf{rest}$ and the invertible
  modification $\Upsilon \circ \mathbf{Stine} \cong \Sigma \circ \mathbf{GNS}^{\bullet}$ in the
  functor 2-category (Remark 7.3, Equations (7.8)–(7.12)).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory Bicategory CategoryTheory.Oplax
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
  CategoryTheory.Bicategory CategoryTheory.Oplax.OplaxTrans
  CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

section GNSExample

@[simp] theorem cpOfPositiveFunctional_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) :
    cpOfPositiveFunctional ω a = (ω a) • ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  calc cpOfPositiveFunctional ω a z
      = cpOfPositiveFunctional ω a (z • (1 : ℂ)) := by simp
    _ = z • cpOfPositiveFunctional ω a (1 : ℂ) := map_smul _ z 1
    _ = z • ω a := by rw [cpOfPositiveFunctional_apply_one]
    _ = ((ω a) • ContinuousLinearMap.id ℂ ℂ) z := by
        simp [smul_eq_mul, mul_comm]

theorem cpOfPositiveFunctional_map_one_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) :
    cpOfPositiveFunctional ω 1 = 1 ↔ ω 1 = 1 := by
  constructor
  · intro h
    simpa [cpOfPositiveFunctional_apply_one] using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h
  · intro h
    rw [cpOfPositiveFunctional_apply, h, one_smul]
    rfl

theorem denseRange_stinespring_tmul_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →CP (ℂ →L[ℂ] ℂ)) :
    DenseRange (fun a : A ↦ φ.stinespringRep a (φ.stinespringOp (1 : ℂ))) := by
  have hex : ∀ z : A ⊗[ℂ] ℂ, ∃ a : A, z = a ⊗ₜ[ℂ] (1 : ℂ) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      refine ⟨c • a, ?_⟩
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.add_tmul a b 1).symm⟩
  intro w
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨z, hz⟩ := Metric.mem_closure_range_iff.mp (φ.denseRange_toStinespringSpace w) ε hε
  obtain ⟨a, rfl⟩ := hex z
  refine ⟨a, ?_⟩
  rw [φ.stinespringRep_apply_stinespringOp]
  exact hz

/-- Example 7.1: under $A \otimes_{\mathbb{C}} \mathbb{C} \cong A$, the canonical GNS
Hilbert space `ω.GNS` identifies unitarily with `(cpOfPositiveFunctional ω).StinespringSpace`,
sending `[a]_ω ↦ [a ⊗ 1]` and intertwining the $C^*$-algebra representations. -/
noncomputable def gnsStinespringEquiv {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) :
    ω.GNS ≃ₗᵢ[ℂ] (cpOfPositiveFunctional ω).StinespringSpace :=
  PositiveLinearMap.gnsEquiv ω
    (cpOfPositiveFunctional ω).stinespringRep.toNonUnitalStarAlgHom
    ((cpOfPositiveFunctional ω).stinespringOp 1)
    (denseRange_stinespring_tmul_one (cpOfPositiveFunctional ω))
    (fun a ↦ by
      change ⟪(cpOfPositiveFunctional ω).stinespringOp 1,
        (cpOfPositiveFunctional ω).stinespringRep a
          ((cpOfPositiveFunctional ω).stinespringOp 1)⟫_ℂ = ω a
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply (cpOfPositiveFunctional ω).stinespringOp.adjoint,
        ← ContinuousLinearMap.comp_apply _ (cpOfPositiveFunctional ω).stinespringOp,
        ContinuousLinearMap.comp_assoc,
        (cpOfPositiveFunctional ω).stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a,
        cpOfPositiveFunctional_apply_one]
      simp)

@[simp] theorem gnsStinespringEquiv_apply_toGNS {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) :
    gnsStinespringEquiv ω (ω.toPreGNS a : ω.GNS) =
      (cpOfPositiveFunctional ω).toStinespringSpace (a ⊗ₜ[ℂ] (1 : ℂ)) :=
  (PositiveLinearMap.gnsEquiv_apply_coe ω
      (cpOfPositiveFunctional ω).stinespringRep.toNonUnitalStarAlgHom _ _ _ a).trans
    ((cpOfPositiveFunctional ω).stinespringRep_apply_stinespringOp a 1)

@[simp] theorem gnsStinespringEquiv_apply_gnsVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) :
    gnsStinespringEquiv ω ω.gnsVector = (cpOfPositiveFunctional ω).stinespringOp 1 := by
  dsimp only [gnsStinespringEquiv]
  exact PositiveLinearMap.gnsEquiv_apply_gnsVector ω
    (cpOfPositiveFunctional ω).stinespringRep _ _ _

@[simp] theorem gnsStinespringEquiv_intertwines {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) (v : ω.GNS) :
    gnsStinespringEquiv ω (ω.gnsNonUnitalStarAlgHom a v) =
      (cpOfPositiveFunctional ω).stinespringRep a (gnsStinespringEquiv ω v) := by
  dsimp only [gnsStinespringEquiv]
  exact PositiveLinearMap.gnsEquiv_intertwines_unital ω
    (cpOfPositiveFunctional ω).stinespringRep _ _ _ a v

theorem gnsStinespringEquiv_symm_apply_tmul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) (z : ℂ) :
    (gnsStinespringEquiv ω).symm ((cpOfPositiveFunctional ω).toStinespringSpace (a ⊗ₜ[ℂ] z)) =
      z • ω.toGNS a := by
  apply (gnsStinespringEquiv ω).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, PositiveLinearMap.toGNS_apply,
    gnsStinespringEquiv_apply_toGNS]
  conv_lhs => rw [← mul_one z, ← smul_eq_mul, TensorProduct.tmul_smul, map_smul]

/-- Null-space agreement (Example 7.1): `ω.toGNS a = 0` iff `[a ⊗ 1]_{ω̃} = 0`, matching
`ω (star a * a) = 0`. -/
theorem toGNS_eq_zero_iff_toStinespringSpace_eq_zero {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ω.toGNS a = 0 ↔
      (cpOfPositiveFunctional ω).toStinespringSpace (a ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
  rw [PositiveLinearMap.toGNS_apply, ← gnsStinespringEquiv_apply_toGNS ω a,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- Canonical GNS universal morphism `m_{π, V} : ω.GNS →L[ℂ] R.hilbert` induced from the initial
Stinespring morphism `R.counitMap` (Example 7.1, Equation (7.2)). -/
noncomputable def gnsUniversalMap {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) :
    ω.GNS →L[ℂ] R.hilbert :=
  R.counitMap.comp (gnsStinespringEquiv ω).toLinearIsometry.toContinuousLinearMap

@[simp] theorem gnsUniversalMap_toGNS {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) (a : A) :
    gnsUniversalMap R (ω.toPreGNS a : ω.GNS) = R.rep a (R.anchor 1) := by
  change R.counitMap (gnsStinespringEquiv ω (ω.toPreGNS a : ω.GNS)) = _
  rw [gnsStinespringEquiv_apply_toGNS, R.counitMap_toStinespringSpace_tmul]

@[simp] theorem gnsUniversalMap_gnsVector {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) :
    gnsUniversalMap R ω.gnsVector = R.anchor 1 := by
  rw [PositiveLinearMap.gnsVector_def, gnsUniversalMap_toGNS, map_one]
  rfl

theorem gnsUniversalMap_isometry {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) :
    Isometry (gnsUniversalMap R) :=
  R.counitMap_isometry.comp (gnsStinespringEquiv ω).isometry

theorem gnsUniversalMap_intertwine {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) (a : A) :
    (gnsUniversalMap R).comp (ω.gnsStarAlgHom a) = (R.rep a).comp (gnsUniversalMap R) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change R.counitMap (gnsStinespringEquiv ω (ω.gnsNonUnitalStarAlgHom a v)) =
    R.rep a (R.counitMap (gnsStinespringEquiv ω v))
  rw [gnsStinespringEquiv_intertwines]
  exact congrArg (fun f : _ →L[ℂ] R.hilbert ↦ f (gnsStinespringEquiv ω v))
    (R.counitMap_intertwine a)

/-- Example 7.1: `gnsUniversalMap R` is the unique continuous linear map
`ω.GNS →L[ℂ] R.hilbert` intertwining the representations and sending `ω.gnsVector` to
`R.anchor 1` (and it is isometric). -/
theorem gnsUniversalMap_existsUnique {A : CAlg.{0}} {ω : A →ₚ[ℂ] ℂ}
    (R : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω⟩) :
    ∃! m : ω.GNS →L[ℂ] R.hilbert,
      (∀ a : A, m.comp (ω.gnsStarAlgHom a) = (R.rep a).comp m) ∧ m ω.gnsVector = R.anchor 1 := by
  refine ⟨gnsUniversalMap R, ⟨gnsUniversalMap_intertwine R, gnsUniversalMap_gnsVector R⟩, ?_⟩
  rintro m ⟨hm_int, hm_vec⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine ω.denseRange_toGNS.induction_on v
    (isClosed_eq m.continuous (gnsUniversalMap R).continuous) fun a ↦ ?_
  rw [PositiveLinearMap.toGNS_apply, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector a]
  change m (ω.gnsStarAlgHom a ω.gnsVector) = gnsUniversalMap R (ω.gnsStarAlgHom a ω.gnsVector)
  have h1 := congrArg (fun f : ω.GNS →L[ℂ] R.hilbert ↦ f ω.gnsVector) (hm_int a)
  have h2 := congrArg (fun f : ω.GNS →L[ℂ] R.hilbert ↦ f ω.gnsVector)
    (gnsUniversalMap_intertwine R a)
  simp only [ContinuousLinearMap.comp_apply, hm_vec, gnsUniversalMap_gnsVector] at h1 h2
  exact h1.trans h2.symm

end GNSExample

section PointedRepsAndStates

/-- Pointed representation `(H, π, Ω)` with `‖Ω‖ = 1` (Remark 7.3), anchored over `ℂ`. -/
structure PRep (A : CAlg.{0}) : Type 1 where
  /-- The underlying Hilbert space `H`. -/
  hilbert : Type
  /-- `NormedAddCommGroup` structure on `hilbert`. -/
  [instNormedAddCommGroup : NormedAddCommGroup hilbert]
  /-- `InnerProductSpace` structure on `hilbert`. -/
  [instInnerProductSpace : InnerProductSpace ℂ hilbert]
  /-- `CompleteSpace` structure on `hilbert`. -/
  [instCompleteSpace : CompleteSpace hilbert]
  /-- The unital `C*`-algebra representation `π : A →⋆ₐ[ℂ] B(H)`. -/
  rep : A →⋆ₐ[ℂ] (hilbert →L[ℂ] hilbert)
  /-- The distinguished unit vector `Ω ∈ H`. -/
  vec : hilbert
  norm_vec : ‖vec‖ = 1

instance {A : CAlg.{0}} (R : PRep A) : NormedAddCommGroup R.hilbert :=
  R.instNormedAddCommGroup

instance {A : CAlg.{0}} (R : PRep A) : InnerProductSpace ℂ R.hilbert :=
  R.instInnerProductSpace

instance {A : CAlg.{0}} (R : PRep A) : CompleteSpace R.hilbert :=
  R.instCompleteSpace

/-- Morphism `(H, π, Ω) ⟶ (I, ρ, Ξ)` in `PRep A`: an isometric intertwiner preserving the
distinguished unit vector (Remark 7.3). -/
@[ext]
structure PRepHom {A : CAlg.{0}} (R S : PRep A) : Type where
  /-- The bounded linear intertwiner `L : R.hilbert →L[ℂ] S.hilbert`. -/
  hilbertHom : R.hilbert →L[ℂ] S.hilbert
  isometry : Isometry hilbertHom
  intertwine : ∀ a : A, hilbertHom.comp (R.rep a) = (S.rep a).comp hilbertHom
  vec_eq : hilbertHom R.vec = S.vec

/-- Category $\mathbf{Rep}^{\bullet}(\mathcal{A})$ of pointed representations
(Remark 7.3). -/
instance instCategoryPRep (A : CAlg.{0}) : Category (PRep A) where
  Hom R S := PRepHom R S
  id R :=
    { hilbertHom := ContinuousLinearMap.id ℂ R.hilbert
      isometry := isometry_id
      intertwine _ := rfl
      vec_eq := rfl }
  comp f g :=
    { hilbertHom := g.hilbertHom.comp f.hilbertHom
      isometry := g.isometry.comp f.isometry
      intertwine a := by
        rw [ContinuousLinearMap.comp_assoc, f.intertwine a, ← ContinuousLinearMap.comp_assoc,
          g.intertwine a, ContinuousLinearMap.comp_assoc]
      vec_eq := by
        rw [ContinuousLinearMap.comp_apply, f.vec_eq, g.vec_eq] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp] theorem pRep_id_hilbertHom {A : CAlg.{0}} (R : PRep A) :
    PRepHom.hilbertHom (𝟙 R) = ContinuousLinearMap.id ℂ R.hilbert := rfl

@[simp] theorem pRep_comp_hilbertHom {A : CAlg.{0}} {R S T : PRep A}
    (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hilbertHom = g.hilbertHom.comp f.hilbertHom := rfl

/-- States on a unital $C^*$-algebra `A`: positive unital linear functionals (Remark 7.3). -/
@[ext]
structure StateObj (A : CAlg.{0}) : Type where
  /-- The underlying positive linear functional `ω : A →ₚ[ℂ] ℂ`. -/
  toPositiveLinearMap : A →ₚ[ℂ] ℂ
  map_one : toPositiveLinearMap 1 = 1

/-- Universe-lifted state object for the `Cat.{0, 1}` functor bicategory (Remark 7.3). -/
abbrev StateCat (A : CAlg.{0}) : Type 1 := ULift.{1} (StateObj A)

theorem StateCat.ext {A : CAlg.{0}} {ω₁ ω₂ : StateCat A} (h : ω₁.down = ω₂.down) :
    ω₁ = ω₂ :=
  congrArg ULift.up h

/-- Discrete category $\mathbf{States}(\mathcal{A})$ of states (Remark 7.3). -/
instance instCategoryStateCat (A : CAlg.{0}) : Category (StateCat A) where
  Hom ω₁ ω₂ := PLift (ω₁ = ω₂)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem stateCatHom_ext {A : CAlg.{0}} {ω₁ ω₂ : StateCat A} (f g : ω₁ ⟶ ω₂) :
    f = g := by
  cases f; cases g; rfl

theorem stateCat_only_id {A : CAlg.{0}} {ω₁ ω₂ : StateCat A} (f : ω₁ ⟶ ω₂) :
    ∃ h : ω₁ = ω₂, f = eqToHom h :=
  ⟨f.down, stateCatHom_ext _ _⟩

/-- Pullback functor $\mathbf{Rep}^{\bullet}_f : \mathbf{Rep}^{\bullet}(\mathcal{A}) \to
\mathbf{Rep}^{\bullet}(\mathcal{A}')$ (Remark 7.3). -/
noncomputable def pRepMap {A' A : CAlg.{0}} (f : A' ⟶ A) : PRep A ⥤ PRep A' where
  obj R := ⟨R.hilbert, R.rep.comp f, R.vec, R.norm_vec⟩
  map T :=
    let f' : A' →⋆ₐ[ℂ] A := f
    ⟨T.hilbertHom, T.isometry, fun a' ↦ T.intertwine (f' a'), T.vec_eq⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `stateMap f` (Remark 7.3). -/
noncomputable def stateMapObj {A' A : CAlg.{0}} (f : A' ⟶ A) (ω : StateCat A) : StateCat A' :=
  let f' : A' →⋆ₐ[ℂ] A := f
  ⟨⟨PositiveLinearMap.mk₀
      (ω.down.1.toLinearMap.comp f'.toLinearMap)
      fun a' ha' ↦ by
        obtain ⟨b', rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha'
        change 0 ≤ ω.down.1 (f' (star b' * b'))
        rw [map_mul, map_star]
        exact ω.down.1.map_nonneg
          (CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨f' b', rfl⟩),
    by change ω.down.1 (f' 1) = 1; rw [map_one, ω.down.2]⟩⟩

/-- Pullback functor $\mathbf{States}_f : \mathbf{States}(\mathcal{A}) \to
\mathbf{States}(\mathcal{A}')$ (Remark 7.3). -/
noncomputable def stateMap {A' A : CAlg.{0}} (f : A' ⟶ A) : StateCat A ⥤ StateCat A' where
  obj := stateMapObj f
  map h := eqToHom (congrArg (stateMapObj f) h.down)
  map_id _ := stateCatHom_ext _ _
  map_comp _ _ := stateCatHom_ext _ _

theorem heq_pRepHom {A : CAlg.{0}} {R₁ R₂ S₁ S₂ : PRep A}
    (hR : R₁ = R₂) (hS : S₁ = S₂) (f₁ : R₁ ⟶ S₁) (f₂ : R₂ ⟶ S₂)
    (hh : HEq f₁.hilbertHom f₂.hilbertHom) : HEq f₁ f₂ := by
  subst hR hS
  exact heq_of_eq (PRepHom.ext (eq_of_heq hh))

theorem heq_stateHom {A : CAlg.{0}} {ω₁ ω₁' ω₂ ω₂' : StateCat A}
    (h₁ : ω₁ = ω₁') (h₂ : ω₂ = ω₂') (f₁ : ω₁ ⟶ ω₂) (f₂ : ω₁' ⟶ ω₂') : HEq f₁ f₂ := by
  subst h₁ h₂
  exact heq_of_eq (stateCatHom_ext f₁ f₂)

/-- Contravariant functor $\mathbf{Rep}^{\bullet} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Remark 7.3). -/
@[implicit_reducible]
noncomputable def PRepFunctor : CAlg.{0}ᵒᵖ ⥤ Cat.{0, 1} where
  obj A := Cat.of (PRep A.unop)
  map f := (pRepMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · cases R; congr 1
    · refine heq_pRepHom ?_ ?_ _ _ HEq.rfl <;> (cases ‹_›; congr 1)
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
    · cases R; congr 1
    · refine heq_pRepHom ?_ ?_ _ _ HEq.rfl <;> (cases ‹_›; congr 1)

/-- Contravariant functor $\mathbf{States} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Remark 7.3). -/
@[implicit_reducible]
noncomputable def StateFunctor : CAlg.{0}ᵒᵖ ⥤ Cat.{0, 1} where
  obj A := Cat.of (StateCat A.unop)
  map f := (stateMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun ω ↦ ?_) (fun {ω₁ ω₂} h ↦ ?_)
    · exact StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl))
    · exact heq_stateHom (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl)))
        (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl))) _ _
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun ω ↦ ?_) (fun {ω₁ ω₂} h ↦ ?_)
    · exact StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl))
    · exact heq_stateHom (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl)))
        (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl))) _ _

/-- Vector state $a \mapsto \langle \Omega, \pi(a)\Omega \rangle$ induced by `(H, π, Ω)`. -/
noncomputable def vectorPositiveFunctional {A : CAlg.{0}} (R : PRep A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ({ toFun := fun a : A ↦ ⟪R.vec, R.rep a R.vec⟫_ℂ
       map_add' := fun a b ↦ by simp [map_add]
       map_smul' := fun c a ↦ by simp [map_smul] } : A →ₗ[ℂ] ℂ)
    (fun a ha ↦ by
      obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      change 0 ≤ ⟪R.vec, R.rep a R.vec⟫_ℂ
      rw [hb, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (R.rep b R.vec))) 2)

@[simp] theorem vectorPositiveFunctional_apply {A : CAlg.{0}} (R : PRep A) (a : A) :
    vectorPositiveFunctional R a = ⟪R.vec, R.rep a R.vec⟫_ℂ := rfl

theorem vectorPositiveFunctional_map_one {A : CAlg.{0}} (R : PRep A) :
    vectorPositiveFunctional R 1 = 1 := by
  rw [vectorPositiveFunctional_apply, map_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, R.norm_vec]
  simp

/-- Pointed restriction functor $\mathbf{rest}_{\mathcal{A}} : \mathbf{Rep}^{\bullet}(\mathcal{A})
\to \mathbf{States}(\mathcal{A})$ (Remark 7.3). -/
noncomputable def pRest (A : CAlg.{0}) : PRep A ⥤ StateCat A where
  obj R := ⟨⟨vectorPositiveFunctional R, vectorPositiveFunctional_map_one R⟩⟩
  map {R S} T := eqToHom <| by
    refine StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun a ↦ ?_))
    change ⟪R.vec, R.rep a R.vec⟫_ℂ = ⟪S.vec, S.rep a S.vec⟫_ℂ
    rw [← T.vec_eq]
    have hinter := congrArg (fun f : R.hilbert →L[ℂ] S.hilbert ↦ f R.vec) (T.intertwine a)
    simp only [ContinuousLinearMap.comp_apply] at hinter
    rw [← hinter]
    let L : R.hilbert →ₗᵢ[ℂ] S.hilbert :=
      ⟨T.hilbertHom.toLinearMap, T.isometry.norm_map_of_map_zero (map_zero _)⟩
    exact (L.inner_map_map R.vec (R.rep a R.vec)).symm
  map_id _ := stateCatHom_ext _ _
  map_comp _ _ := stateCatHom_ext _ _

/-- Object action of `pGNS A` (Remark 7.3). -/
noncomputable def pGNSObj (A : CAlg.{0}) (ω : StateCat A) : PRep A :=
  ⟨ω.down.1.GNS, ω.down.1.gnsStarAlgHom, ω.down.1.gnsVector, ω.down.1.norm_gnsVector ω.down.2⟩

/-- Pointed GNS functor $\mathbf{GNS}^{\bullet}_{\mathcal{A}} : \mathbf{States}(\mathcal{A}) \to
\mathbf{Rep}^{\bullet}(\mathcal{A})$ (Remark 7.3). -/
noncomputable def pGNS (A : CAlg.{0}) : StateCat A ⥤ PRep A where
  obj := pGNSObj A
  map {ω₁ _} h := match h with | ⟨rfl⟩ => 𝟙 (pGNSObj A ω₁)
  map_id _ := rfl
  map_comp {ω₁ _ _} f g := by
    rcases f with ⟨rfl⟩
    rcases g with ⟨rfl⟩
    exact (Category.id_comp _).symm

/-- Canonical Stinespring representation associated to a state equality `ω ⟶ (pRest A).obj R`. -/
noncomputable def pGNSAdjStinespringRep {A : CAlg.{0}} {ω : StateCat A} {R : PRep A}
    (h : ω ⟶ (pRest A).obj R) :
    StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.down.1⟩ where
  hilbert := R.hilbert
  rep := R.rep
  anchor := pointedRepAnchor R.vec
  compress_eq a := ContinuousLinearMap.ext fun z ↦ by
    have hω : ⟪R.vec, R.rep a R.vec⟫_ℂ = ω.down.1 a :=
      (congrArg (fun s : StateCat A ↦ s.down.1 a) h.down).symm
    change (pointedRepAnchor R.vec).adjoint (R.rep a (z • R.vec)) =
      cpOfPositiveFunctional ω.down.1 a z
    rw [pointedRepAnchor_adjoint_apply, map_smul, inner_smul_right, hω,
      cpOfPositiveFunctional_apply]
    simp [smul_eq_mul, mul_comm]

/-- Every morphism `(pGNS A).obj ω ⟶ R` forces `ω = (pRest A).obj R`. -/
theorem pGNS_homEquiv_eq {A : CAlg.{0}} {ω : StateCat A} {R : PRep A}
    (L : (pGNS A).obj ω ⟶ R) : ω = (pRest A).obj R := by
  refine StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun a ↦ ?_))
  change ω.down.1 a = ⟪R.vec, R.rep a R.vec⟫_ℂ
  rw [← L.vec_eq]
  have hinter := congrArg
    (fun f : ((pGNS A).obj ω).hilbert →L[ℂ] R.hilbert ↦ f ((pGNS A).obj ω).vec)
    (L.intertwine a)
  change L.hilbertHom (((pGNS A).obj ω).rep a ((pGNS A).obj ω).vec) =
    R.rep a (L.hilbertHom ((pGNS A).obj ω).vec) at hinter
  let L' : ((pGNS A).obj ω).hilbert →ₗᵢ[ℂ] R.hilbert :=
    ⟨L.hilbertHom.toLinearMap, L.isometry.norm_map_of_map_zero (map_zero _)⟩
  have hinner : ⟪L.hilbertHom ((pGNS A).obj ω).vec,
      L.hilbertHom ((((pGNS A).obj ω).rep a) ((pGNS A).obj ω).vec)⟫_ℂ =
      ⟪((pGNS A).obj ω).vec, (((pGNS A).obj ω).rep a) ((pGNS A).obj ω).vec⟫_ℂ :=
    L'.inner_map_map ((pGNS A).obj ω).vec ((((pGNS A).obj ω).rep a) ((pGNS A).obj ω).vec)
  rw [← hinter, hinner]
  change ω.down.1 a =
    ⟪ω.down.1.gnsVector, ω.down.1.gnsNonUnitalStarAlgHom a ω.down.1.gnsVector⟫_ℂ
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
    PositiveLinearMap.inner_gnsVector_coe]

/-- Pointwise GNS adjunction $\mathbf{GNS}^{\bullet}_{\mathcal{A}} \dashv
\mathbf{rest}_{\mathcal{A}}$ (Equation (1.1), Remark 7.3). -/
noncomputable def pGNSAdjunction (A : CAlg.{0}) : pGNS A ⊣ pRest A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun ω R ↦
        { toFun := fun L ↦ eqToHom (pGNS_homEquiv_eq L)
          invFun := fun h ↦
            { hilbertHom := gnsUniversalMap (pGNSAdjStinespringRep h)
              isometry := gnsUniversalMap_isometry (pGNSAdjStinespringRep h)
              intertwine := gnsUniversalMap_intertwine (pGNSAdjStinespringRep h)
              vec_eq := by
                change gnsUniversalMap (pGNSAdjStinespringRep h) ω.down.1.gnsVector = R.vec
                rw [gnsUniversalMap_gnsVector]
                change pointedRepAnchor R.vec 1 = R.vec
                simp }
          left_inv := fun L ↦ by
            refine PRepHom.ext ?_
            let S := pGNSAdjStinespringRep (eqToHom (pGNS_homEquiv_eq L))
            exact (gnsUniversalMap_existsUnique S).unique
              (y₁ := gnsUniversalMap S)
              (y₂ := (L.hilbertHom : ω.down.1.GNS →L[ℂ] S.hilbert))
              ⟨gnsUniversalMap_intertwine S, gnsUniversalMap_gnsVector S⟩
              ⟨L.intertwine, L.vec_eq.trans (one_smul ℂ R.vec).symm⟩
          right_inv := fun _ ↦ stateCatHom_ext _ _ }
      homEquiv_naturality_left_symm := fun h f ↦ by
        rcases h with ⟨rfl⟩
        rcases f with ⟨hf⟩
        exact (Category.id_comp _).symm
      homEquiv_naturality_right := fun _ _ ↦ stateCatHom_ext _ _ }

end PointedRepsAndStates

section SigmaAndUpsilon

/-- Functor $\Sigma_{\mathcal{A}} : \mathbf{Rep}^{\bullet}(\mathcal{A}) \to
\mathbf{PAnRep}(\mathcal{A})$ sending $(H, \pi, \Omega) \mapsto (\mathbb{C}, H, \pi, V_\Omega)$
and $L \mapsto (\mathrm{id}_{\mathbb{C}}, L)$ (Remark 7.3). -/
noncomputable def sigma (A : CAlg.{0}) : PRep A ⥤ PAnRep.{0, 0} A where
  obj R := ⟨⟨ℂ, R.hilbert, R.rep, pointedRepAnchor R.vec⟩,
    (isometry_pointedRepAnchor_iff R.vec).mpr R.norm_vec⟩
  map {R S} T :=
    pAnRepHomOfPointed R.hilbert S.hilbert R.rep S.rep R.vec R.norm_vec S.vec S.norm_vec
      (ContinuousLinearMap.id ℂ ℂ) isometry_id T.hilbertHom T.isometry T.intertwine
      (by simpa using T.vec_eq)
  map_id R := PAnRepHom.ext (AnRepHom.ext rfl rfl)
  map_comp f g := PAnRepHom.ext (AnRepHom.ext rfl rfl)

@[simp] theorem sigma_obj_base {A : CAlg.{0}} (R : PRep A) :
    ((sigma A).obj R).1.base = ℂ := rfl

@[simp] theorem sigma_obj_hilbert {A : CAlg.{0}} (R : PRep A) :
    ((sigma A).obj R).1.hilbert = R.hilbert := rfl

@[simp] theorem sigma_map_baseHom {A : CAlg.{0}} {R S : PRep A} (T : R ⟶ S) :
    ((sigma A).map T).toAnRepHom.baseHom = ContinuousLinearMap.id ℂ ℂ := rfl

@[simp] theorem sigma_map_hilbertHom {A : CAlg.{0}} {R S : PRep A} (T : R ⟶ S) :
    ((sigma A).map T).toAnRepHom.hilbertHom = T.hilbertHom := rfl

/-- Object action of `upsilon A` (Remark 7.3). -/
noncomputable def upsilonObj (A : CAlg.{0}) (ω : StateCat A) : OpSt.{0, 0} A :=
  ⟨⟨ℂ, cpOfPositiveFunctional ω.down.1⟩,
    (cpOfPositiveFunctional_map_one_iff ω.down.1).mpr ω.down.2⟩

/-- Functor $\Upsilon_{\mathcal{A}} : \mathbf{States}(\mathcal{A}) \to \mathbf{OpSt}(\mathcal{A})$
sending $\omega \mapsto (\mathbb{C}, \tilde{\omega})$ (Remark 7.3). -/
noncomputable def upsilon (A : CAlg.{0}) : StateCat A ⥤ OpSt.{0, 0} A where
  obj := upsilonObj A
  map {ω₁ _} h := match h with | ⟨rfl⟩ => 𝟙 (upsilonObj A ω₁)
  map_id _ := rfl
  map_comp {ω₁ _ _} f g := by
    rcases f with ⟨rfl⟩
    rcases g with ⟨rfl⟩
    exact (Category.id_comp _).symm

@[simp] theorem upsilon_obj_space {A : CAlg.{0}} (ω : StateCat A) :
    ((upsilon A).obj ω).1.space = ℂ := rfl

@[simp] theorem upsilon_obj_map {A : CAlg.{0}} (ω : StateCat A) :
    ((upsilon A).obj ω).1.map = cpOfPositiveFunctional ω.down.1 := rfl

/-- Remark 7.3: `sigma A` is faithful. -/
theorem sigma_faithful (A : CAlg.{0}) : (sigma A).Faithful where
  map_injective h := PRepHom.ext (congrArg (fun T : _ ↦ T.toAnRepHom.hilbertHom) h)

/-- Remark 7.3: `upsilon A` is faithful. -/
theorem upsilon_faithful (A : CAlg.{0}) : (upsilon A).Faithful where
  map_injective _ := stateCatHom_ext _ _

/-- Phase-factor characterization (Remark 7.3, Example 2.12): every morphism `T` between states
in `OpSt A` satisfies `ω₁ = ω₂` and acts on `ℂ` by a unit phase `exp(θ * I)`. -/
theorem opStHom_upsilon_iff_phase {A : CAlg.{0}} (ω₁ ω₂ : StateCat A)
    (T : ((upsilon A).obj ω₁) ⟶ ((upsilon A).obj ω₂)) :
    ω₁ = ω₂ ∧ ∃ θ : ℝ, T.toOCPHom.toCLM (1 : ℂ) = Complex.exp (θ * Complex.I) := by
  let T₀ : ℂ →L[ℂ] ℂ := T.toOCPHom.toCLM
  have h1 : T₀ 1 = 0 ∨ ω₁.down.1 = ω₂.down.1 :=
    (ocpHom_complex_iff ω₁.down.1 ω₂.down.1 T₀).mp T.toOCPHom.comm
  obtain ⟨θ, hθ⟩ := (isometry_complex_clm_iff T₀).mp T.isometry
  have hne : T₀ 1 ≠ 0 := by rw [hθ]; exact Complex.exp_ne_zero _
  exact ⟨StateCat.ext (StateObj.ext (h1.resolve_left hne)), θ, hθ⟩

/-- Phase-factor characterization (Remark 7.3, Example 3.11): every morphism `(T, L)` between
`sigma A .obj R₁` and `sigma A .obj R₂` splits as a unit phase `T(1) = exp(θ * I)` times a
unique `PRepHom` `(e^{-iθ} • L)`. -/
theorem pAnRepHom_sigma_iff_phase {A : CAlg.{0}} (R₁ R₂ : PRep A)
    (M : ((sigma A).obj R₁) ⟶ ((sigma A).obj R₂)) :
    ∃ (θ : ℝ) (L₀ : R₁ ⟶ R₂),
      M.toAnRepHom.baseHom = Complex.exp (θ * Complex.I) • ContinuousLinearMap.id ℂ ℂ ∧
        M.toAnRepHom.hilbertHom = Complex.exp (θ * Complex.I) • L₀.hilbertHom := by
  let M' : PAnRepHom ((sigma A).obj R₁) ((sigma A).obj R₂) := M
  let B : ℂ →L[ℂ] ℂ := M'.toAnRepHom.baseHom
  let Hmap : R₁.hilbert →L[ℂ] R₂.hilbert := M'.toAnRepHom.hilbertHom
  obtain ⟨θ, hθ⟩ := (isometry_complex_clm_iff B).mp M'.base_isometry
  let phase : ℂ := Complex.exp (θ * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hphase_ne : phase ≠ 0 := Complex.exp_ne_zero _
  have hanch0 : Hmap.comp (pointedRepAnchor R₁.vec) = (pointedRepAnchor R₂.vec).comp B :=
    M'.toAnRepHom.anchor_comm
  have hinter0 : ∀ a : A, Hmap.comp (R₁.rep a) = (R₂.rep a).comp Hmap :=
    M'.toAnRepHom.intertwine
  have hH_iso : Isometry Hmap := M'.hilbert_isometry
  let L₀ : R₁ ⟶ R₂ :=
    { hilbertHom := phase⁻¹ • Hmap
      isometry := AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
        rw [smul_apply, norm_smul, norm_inv, hphase_norm, inv_one, one_mul,
          hH_iso.norm_map_of_map_zero (map_zero _)]
      intertwine := fun a ↦ by
        simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hinter0 a]
      vec_eq := by
        have hanch := congrArg (fun f : ℂ →L[ℂ] R₂.hilbert ↦ f 1) hanch0
        change Hmap (pointedRepAnchor R₁.vec 1) = pointedRepAnchor R₂.vec (B 1) at hanch
        simp only [pointedRepAnchor_apply, one_smul, hθ] at hanch
        change phase⁻¹ • Hmap R₁.vec = R₂.vec
        rw [hanch, smul_smul, inv_mul_cancel₀ hphase_ne, one_smul] }
  refine ⟨θ, L₀, ?_, ?_⟩
  · change B = phase • ContinuousLinearMap.id ℂ ℂ
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [show z = z • (1 : ℂ) by simp, map_smul, hθ]
    simp [phase, smul_eq_mul, mul_comm]
  · change Hmap = phase • (phase⁻¹ • Hmap)
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [smul_apply, smul_apply, smul_smul, mul_inv_cancel₀ hphase_ne, one_smul]

/-- Remark 7.3: `upsilon A` is not full whenever `StateCat A` is nonempty. -/
theorem upsilon_not_full_of_nonempty {A : CAlg.{0}} (hA : Nonempty (StateCat A)) :
    ¬ (upsilon A).Full := by
  intro hfull
  obtain ⟨ω⟩ := hA
  let T₀ : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ
  have hcomm : ∀ a : A, T₀.comp (((upsilon A).obj ω).1.map a) =
      (((upsilon A).obj ω).1.map a).comp T₀ := fun a ↦ by
    change (-ContinuousLinearMap.id ℂ ℂ).comp (cpOfPositiveFunctional ω.down.1 a) =
      (cpOfPositiveFunctional ω.down.1 a).comp (-ContinuousLinearMap.id ℂ ℂ)
    simp [cpOfPositiveFunctional_apply]
  have hiso : Isometry T₀ := AddMonoidHomClass.isometry_of_norm T₀ fun z ↦ by simp [T₀]
  let T : ((upsilon A).obj ω) ⟶ ((upsilon A).obj ω) := ⟨⟨T₀, hcomm⟩, hiso⟩
  have hpre := (upsilon A).map_preimage T
  have hT_eq : ((upsilon A).map ((upsilon A).preimage T)).toOCPHom.toCLM (1 : ℂ) =
      T.toOCPHom.toCLM (1 : ℂ) :=
    congrArg (fun f : ((upsilon A).obj ω) ⟶ ((upsilon A).obj ω) ↦ f.toOCPHom.toCLM (1 : ℂ)) hpre
  have hid : ((upsilon A).preimage T) = 𝟙 ω := stateCatHom_ext _ _
  rw [hid, CategoryTheory.Functor.map_id] at hT_eq
  change (1 : ℂ) = (-1 : ℂ) at hT_eq
  norm_num at hT_eq

/-- Remark 7.3: `sigma A` is not full whenever `PRep A` is nonempty. -/
theorem sigma_not_full_of_nonempty {A : CAlg.{0}} (hA : Nonempty (PRep A)) :
    ¬ (sigma A).Full := by
  intro hfull
  obtain ⟨R⟩ := hA
  let T : ((sigma A).obj R) ⟶ ((sigma A).obj R) :=
    pAnRepHomOfPointed R.hilbert R.hilbert R.rep R.rep R.vec R.norm_vec R.vec R.norm_vec
      (-ContinuousLinearMap.id ℂ ℂ) (AddMonoidHomClass.isometry_of_norm _ fun z ↦ by simp)
      (-ContinuousLinearMap.id ℂ R.hilbert)
      (AddMonoidHomClass.isometry_of_norm _ fun x ↦ by simp)
      (fun a ↦ by simp) (by simp)
  have hpre := congrArg
    (fun f : ((sigma A).obj R) ⟶ ((sigma A).obj R) ↦ (f.toAnRepHom.baseHom : ℂ →L[ℂ] ℂ))
    ((sigma A).map_preimage T)
  rw [sigma_map_baseHom] at hpre
  have hT_eq := congrArg (fun g : ℂ →L[ℂ] ℂ ↦ g 1) hpre
  change (1 : ℂ) = (-1 : ℂ) at hT_eq
  norm_num at hT_eq

/-- Concrete non-fullness witness on `A = ℂ` for both `upsilon` and `sigma` (Remark 7.3). -/
theorem upsilon_and_sigma_not_full_complex :
    let A := CAlg.of ℂ
    ¬ (upsilon A).Full ∧ ¬ (sigma A).Full := by
  intro A
  let ω : StateCat A :=
    ⟨⟨PositiveLinearMap.mk₀ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) fun x hx ↦ hx, rfl⟩⟩
  let repℂ : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun z ↦ z • ContinuousLinearMap.id ℂ ℂ
      map_one' := one_smul ℂ _
      map_mul' := fun z w ↦ ContinuousLinearMap.ext fun x ↦ by
        change (z * w) • (ContinuousLinearMap.id ℂ ℂ x) =
          (z • ContinuousLinearMap.id ℂ ℂ) ((w • ContinuousLinearMap.id ℂ ℂ) x)
        simp [smul_eq_mul, mul_assoc]
      map_zero' := zero_smul ℂ _
      map_add' := fun z w ↦ add_smul z w (ContinuousLinearMap.id ℂ ℂ)
      commutes' := fun z ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun z ↦ ContinuousLinearMap.ext fun x ↦ by
        refine ext_inner_left ℂ fun y ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
          inner_smul_left, inner_smul_right, starRingEnd_apply] }
  let R : PRep A := ⟨ℂ, repℂ, 1, norm_one⟩
  exact ⟨upsilon_not_full_of_nonempty ⟨ω⟩, sigma_not_full_of_nonempty ⟨R⟩⟩

private theorem heq_opStHom_local {A : CAlg.{0}} {X₁ X₂ Y₁ Y₂ : OpSt.{0, 0} A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (hc : HEq f₁.toOCPHom.toCLM f₂.toOCPHom.toCLM) : HEq f₁ f₂ := by
  subst hX hY
  exact heq_of_eq (OpStHom.ext (OCPHom.ext (eq_of_heq hc)))

private theorem upsilon_map_toCLM {A : CAlg.{0}} {ω₁ ω₂ : StateCat A} (h : ω₁ ⟶ ω₂) :
    ((upsilon A).map h).toOCPHom.toCLM = ContinuousLinearMap.id ℂ ℂ := by
  rcases h with ⟨rfl⟩
  rfl

/-- Strict naturality (Equation (7.6)): `pRepMap f ⋙ sigma A' = sigma A ⋙ pAnRepMap f`. -/
theorem sigma_natural {A' A : CAlg.{0}} (f : A' ⟶ A) :
    pRepMap f ⋙ sigma A' = sigma A ⋙ pAnRepMap f := by
  refine Functor.hext (fun R ↦ ?_) (fun {R S} T ↦ ?_)
  · cases R; rfl
  · exact heq_of_eq (PAnRepHom.ext (AnRepHom.ext rfl rfl))

/-- Strict naturality (Equation (7.6)): `stateMap f ⋙ upsilon A' = upsilon A ⋙ opStMap f`. -/
theorem upsilon_natural {A' A : CAlg.{0}} (f : A' ⟶ A) :
    stateMap f ⋙ upsilon A' = upsilon A ⋙ opStMap f := by
  have hobj : ∀ ω : StateCat A,
      (stateMap f ⋙ upsilon A').obj ω = (upsilon A ⋙ opStMap f).obj ω := fun ω ↦ by
    refine Subtype.ext (congrArg (OCP.mk.{0, 0} ℂ) ?_)
    refine DFunLike.ext _ _ fun a' ↦ ?_
    change cpOfPositiveFunctional ((stateMap f).obj ω).down.1 a' =
      compCP (cpOfPositiveFunctional ω.down.1) (cpOfStarAlgHom f) a'
    rw [compCP_apply, cpOfStarAlgHom_apply, cpOfPositiveFunctional_apply,
      cpOfPositiveFunctional_apply]
    rfl
  refine Functor.hext hobj fun {ω₁ ω₂} h ↦ ?_
  obtain ⟨rfl, rfl⟩ := stateCat_only_id h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hX : (stateMap f ⋙ upsilon A').obj ω₁ = (upsilon A ⋙ opStMap f).obj ω₁ := hobj ω₁
  generalize (stateMap f ⋙ upsilon A').obj ω₁ = X at hX ⊢
  generalize (upsilon A ⋙ opStMap f).obj ω₁ = Y at hX ⊢
  subst hX
  exact HEq.rfl

/-- Strict naturality: `pRepMap f ⋙ pRest A' = pRest A ⋙ stateMap f`. -/
theorem pRest_natural {A' A : CAlg.{0}} (f : A' ⟶ A) :
    pRepMap f ⋙ pRest A' = pRest A ⋙ stateMap f := by
  refine Functor.hext (fun R ↦ StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl)))
    fun {R S} T ↦ ?_
  exact heq_stateHom (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl)))
    (StateCat.ext (StateObj.ext (DFunLike.ext _ _ fun _ ↦ rfl))) _ _

/-- Strict equality (Equation (7.8)): `sigma A ⋙ restPAnRep A = pRest A ⋙ upsilon A`. -/
theorem sigma_comp_rest_eq_pRest_comp_upsilon (A : CAlg.{0}) :
    sigma A ⋙ restPAnRep A = pRest A ⋙ upsilon A := by
  have hobj : ∀ R : PRep A,
      (sigma A ⋙ restPAnRep A).obj R = (pRest A ⋙ upsilon A).obj R := fun R ↦ by
    refine Subtype.ext (congrArg (OCP.mk.{0, 0} ℂ) ?_)
    refine DFunLike.ext _ _ fun a ↦ ContinuousLinearMap.ext fun z ↦ ?_
    dsimp only [CategoryTheory.Functor.comp_obj, pRest, upsilon, upsilonObj]
    change ((restAnRep A).obj ((sigma A).obj R).1).map a z =
      cpOfPositiveFunctional (vectorPositiveFunctional R) a z
    rw [restAnRep_obj_map_apply ((sigma A).obj R).1 a]
    change (pointedRepAnchor R.vec).adjoint (R.rep a (pointedRepAnchor R.vec z)) =
      cpOfPositiveFunctional (vectorPositiveFunctional R) a z
    simp only [pointedRepAnchor_apply, pointedRepAnchor_adjoint_apply, map_smul,
      vectorPositiveFunctional_apply, cpOfPositiveFunctional_apply]
    simp [smul_eq_mul, mul_comm]
  refine Functor.hext hobj fun {R S} T ↦ ?_
  refine heq_opStHom_local (hobj R) (hobj S) _ _ ?_
  have hL : ((sigma A ⋙ restPAnRep A).map T).toOCPHom.toCLM = ContinuousLinearMap.id ℂ ℂ := rfl
  have hR : ((pRest A ⋙ upsilon A).map T).toOCPHom.toCLM = ContinuousLinearMap.id ℂ ℂ :=
    upsilon_map_toCLM ((pRest A).map T)
  rw [hL, hR]
  exact HEq.rfl

/-- `StrongTrans` promotion of `Sigma : PRepFunctor ⟶ PAnRepFunctor` (Remark 7.3). -/
noncomputable def sigmaStrongTrans :
    Oplax.StrongTrans PRepFunctor.toOplaxFunctor' PAnRepFunctor.{0, 0}.toOplaxFunctor' :=
  strongTransOfStrictNatTrans (F := PAnRepFunctor.{0, 0}) (G := PRepFunctor)
    (fun A ↦ (sigma A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact sigma_natural f.unop)

/-- `StrongTrans` promotion of `Upsilon : StateFunctor ⟶ OpStFunctor` (Remark 7.3). -/
noncomputable def upsilonStrongTrans :
    Oplax.StrongTrans StateFunctor.toOplaxFunctor' OpStFunctor.{0, 0}.toOplaxFunctor' :=
  strongTransOfStrictNatTrans (F := OpStFunctor.{0, 0}) (G := StateFunctor)
    (fun A ↦ (upsilon A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact upsilon_natural f.unop)

/-- `StrongTrans` promotion of `pRest : PRepFunctor ⟶ StateFunctor` (Remark 7.3). -/
noncomputable def pRestStrongTrans :
    Oplax.StrongTrans PRepFunctor.toOplaxFunctor' StateFunctor.toOplaxFunctor' :=
  strongTransOfStrictNatTrans (F := StateFunctor) (G := PRepFunctor)
    (fun A ↦ (pRest A.unop).toCatHom)
    (fun {A B} f ↦ by
      apply Cat.ext
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact pRest_natural f.unop)

/-- Oplax-natural promotion of `sigmaStrongTrans` (`PRepFunctor ⟶ PAnRepFunctor`). -/
noncomputable def sigmaOplaxTrans :
    PRepFunctor.toOplaxFunctor' ⟶ PAnRepFunctor.{0, 0}.toOplaxFunctor' :=
  sigmaStrongTrans.toOplax

/-- Oplax-natural promotion of `upsilonStrongTrans` (`StateFunctor ⟶ OpStFunctor`). -/
noncomputable def upsilonOplaxTrans :
    StateFunctor.toOplaxFunctor' ⟶ OpStFunctor.{0, 0}.toOplaxFunctor' :=
  upsilonStrongTrans.toOplax

/-- Oplax-natural promotion of `pRestStrongTrans` (`PRepFunctor ⟶ StateFunctor`). -/
noncomputable def pRestOplaxTrans :
    PRepFunctor.toOplaxFunctor' ⟶ StateFunctor.toOplaxFunctor' :=
  pRestStrongTrans.toOplax

/-- Oplax-natural promotion of `restPAnRepStrongTrans.{0, 0}` (`PAnRepFunctor ⟶ OpStFunctor`). -/
noncomputable def pRestPAnRepOplaxTrans :
    PAnRepFunctor.{0, 0}.toOplaxFunctor' ⟶ OpStFunctor.{0, 0}.toOplaxFunctor' :=
  restPAnRepStrongTrans.{0, 0}.toOplax

end SigmaAndUpsilon

section ModificationDiagram

theorem oplaxTrans_ext' {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : B ⥤ᵒᵖᴸ C} {η θ : F ⟶ G}
    (happ : ∀ x : B, η.app x = θ.app x)
    (hnat : ∀ {x y : B} (f : x ⟶ y),
      η.naturality f ≫ eqToHom (by rw [happ]) = eqToHom (by rw [happ]) ≫ θ.naturality f) :
    η = θ := by
  rcases η with ⟨app₁, nat₁, _⟩
  rcases θ with ⟨app₂, nat₂, _⟩
  have happ' : app₁ = app₂ := funext happ
  subst happ'
  congr 1
  funext x y f
  simpa using hnat f

universe u_cast' in
theorem cast_defeq_eq'' {α β : Sort u_cast'} (h : α = β) (a : α) (b : β) (hab : HEq a b) :
    cast h a = b := by
  subst h; cases hab; rfl

theorem pRep_eqToHom_hilbertHom {A : CAlg.{0}} {R₁ R₂ : PRep A} (h : R₁ = R₂)
    (x : R₁.hilbert) :
    (eqToHom h).hilbertHom x = cast (congrArg PRep.hilbert h) x := by
  subst h; rfl

private lemma strict_comp_oplax_naturality {I : Type*} [Category I]
    {C : Type*} [Bicategory C] [Bicategory.Strict C] {F G₁ G₂ H : I ⥤ C}
    (σ₁ : ∀ x : I, F.obj x ⟶ G₁.obj x)
    (hσ₁ : ∀ {a b : I} (γ : a ⟶ b), F.map γ ≫ σ₁ b = σ₁ a ≫ G₁.map γ)
    (τ₁ : ∀ x : I, G₁.obj x ⟶ H.obj x)
    (hτ₁ : ∀ {a b : I} (γ : a ⟶ b), G₁.map γ ≫ τ₁ b = τ₁ a ≫ H.map γ)
    (σ₂ : ∀ x : I, F.obj x ⟶ G₂.obj x)
    (hσ₂ : ∀ {a b : I} (γ : a ⟶ b), F.map γ ≫ σ₂ b = σ₂ a ≫ G₂.map γ)
    (τ₂ : ∀ x : I, G₂.obj x ⟶ H.obj x)
    (hτ₂ : ∀ {a b : I} (γ : a ⟶ b), G₂.map γ ≫ τ₂ b = τ₂ a ≫ H.map γ)
    (happ : ∀ x : I, σ₁ x ≫ τ₁ x = σ₂ x ≫ τ₂ x) {x y : LocallyDiscrete I} (γ : x ⟶ y) :
    ((α_ (F.map γ.as) (σ₁ y.as) (τ₁ y.as)).inv ≫ (eqToIso (hσ₁ γ.as)).hom ▷ τ₁ y.as ≫
        (α_ (σ₁ x.as) (G₁.map γ.as) (τ₁ y.as)).hom ≫ σ₁ x.as ◁ (eqToIso (hτ₁ γ.as)).hom ≫
        (α_ (σ₁ x.as) (τ₁ x.as) (H.map γ.as)).inv) ≫
      eqToHom (congrArg (· ≫ H.map γ.as) (happ x.as)) =
    eqToHom (congrArg (F.map γ.as ≫ ·) (happ y.as)) ≫
      ((α_ (F.map γ.as) (σ₂ y.as) (τ₂ y.as)).inv ≫ (eqToIso (hσ₂ γ.as)).hom ▷ τ₂ y.as ≫
        (α_ (σ₂ x.as) (G₂.map γ.as) (τ₂ y.as)).hom ≫ σ₂ x.as ◁ (eqToIso (hτ₂ γ.as)).hom ≫
        (α_ (σ₂ x.as) (τ₂ x.as) (H.map γ.as)).inv) := by
  have hi : ∀ {p q r s : C} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s),
      (α_ u v w).inv = eqToHom (Bicategory.Strict.assoc u v w).symm := fun u v w ↦ by
    rw [Bicategory.Strict.associator_eqToIso]; rfl
  have hh : ∀ {p q r s : C} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s),
      (α_ u v w).hom = eqToHom (Bicategory.Strict.assoc u v w) := fun u v w ↦ by
    rw [Bicategory.Strict.associator_eqToIso]; rfl
  rw [hi, hh, hi, hi, hh, hi]; simp

/-- Equation (7.8) in the functor 2-category:
$\mathbf{rest} \circ \Sigma = \Upsilon \circ \mathbf{rest}$. -/
theorem sigma_comp_rest_oplax_eq :
    sigmaOplaxTrans ≫ pRestPAnRepOplaxTrans = pRestOplaxTrans ≫ upsilonOplaxTrans := by
  have happ : ∀ A : CAlg.{0}ᵒᵖ, (sigma A.unop).toCatHom ≫ (restPAnRep.{0, 0} A.unop).toCatHom =
      (pRest A.unop).toCatHom ≫ (upsilon A.unop).toCatHom := fun A ↦
    Cat.ext (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact sigma_comp_rest_eq_pRest_comp_upsilon A.unop)
  refine oplaxTrans_ext' (fun A ↦ happ A.as) (fun {A B} f ↦ ?_)
  simp only [OplaxTrans.categoryStruct_comp_naturality]
  exact strict_comp_oplax_naturality
    (F := PRepFunctor) (G₁ := PAnRepFunctor.{0, 0}) (G₂ := StateFunctor) (H := OpStFunctor.{0, 0})
    (fun A ↦ (sigma A.unop).toCatHom)
    (fun {_ _} g ↦ Cat.ext (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]; exact sigma_natural g.unop))
    (fun A ↦ (restPAnRep A.unop).toCatHom)
    (fun {_ _} g ↦ Cat.ext (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
      exact (restPAnRep_natural.{0, 0} g.unop).symm))
    (fun A ↦ (pRest A.unop).toCatHom)
    (fun {_ _} g ↦ Cat.ext (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]; exact pRest_natural g.unop))
    (fun A ↦ (upsilon A.unop).toCatHom)
    (fun {_ _} g ↦ Cat.ext (by
      rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]; exact upsilon_natural g.unop))
    happ f

/-- Pullback Hilbert map `(ω ∘ f).GNS →L[ℂ] ω.GNS` sending `[a']_{ω ∘ f} ↦ [f a']_ω`
(Remark 7.3). -/
noncomputable def pGNSPullbackHilbert {A' A : CAlg.{0}} (f : A' ⟶ A) (ω : StateCat A) :
    ((stateMap f).obj ω).down.1.GNS →L[ℂ] ω.down.1.GNS :=
  let f' : A' →⋆ₐ[ℂ] A := f
  let ω' := (stateMap f).obj ω
  let L₀ : ω'.down.1.PreGNS →ₗ[ℂ] ω.down.1.GNS :=
    { toFun := fun x ↦ ω.down.1.toGNS (f' (ω'.down.1.ofPreGNS x))
      map_add' := fun x y ↦ by
        simp only [map_add, PositiveLinearMap.toGNS_apply]
      map_smul' := fun c x ↦ by
        simp only [map_smul, PositiveLinearMap.toGNS_apply, RingHom.id_apply] }
  (LinearMap.mkContinuous L₀ 1 fun x ↦ by
    rw [one_mul]
    change ‖ω.down.1.toGNS (f' (ω'.down.1.ofPreGNS x))‖ ≤ ‖x‖
    rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
      PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def,
      PositiveLinearMap.ofPreGNS_toPreGNS, ← map_star f', ← map_mul f']
    rfl).fromCompletion

@[simp] theorem pGNSPullbackHilbert_apply_toGNS {A' A : CAlg.{0}} (f : A' ⟶ A)
    (ω : StateCat A) (a' : A') :
    let f' : A' →⋆ₐ[ℂ] A := f
    pGNSPullbackHilbert f ω (((stateMap f).obj ω).down.1.toPreGNS a' :
        ((stateMap f).obj ω).down.1.GNS) =
      ω.down.1.toGNS (f' a') := by
  dsimp only [pGNSPullbackHilbert]
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem pGNSPullbackHilbert_isometry {A' A : CAlg.{0}} (f : A' ⟶ A) (ω : StateCat A) :
    Isometry (pGNSPullbackHilbert f ω) := by
  let f' : A' →⋆ₐ[ℂ] A := f
  let ω' := (stateMap f).obj ω
  refine AddMonoidHomClass.isometry_of_norm _ fun v ↦ ?_
  refine ω'.down.1.denseRange_toGNS.induction_on v
    (isClosed_eq (pGNSPullbackHilbert f ω).continuous.norm continuous_norm) fun a' ↦ ?_
  rw [PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS,
    PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS,
    PositiveLinearMap.ofPreGNS_toPreGNS, ← map_star f', ← map_mul f']
  rfl

/-- Component morphism of `pGNSPullbackTrans f` at `ω : StateCat A` (Remark 7.3, Eq. (7.7)). -/
noncomputable def pGNSPullbackComponent {A' A : CAlg.{0}} (f : A' ⟶ A) (ω : StateCat A) :
    (stateMap f ⋙ pGNS A').obj ω ⟶ (pGNS A ⋙ pRepMap f).obj ω where
  hilbertHom := pGNSPullbackHilbert f ω
  isometry := pGNSPullbackHilbert_isometry f ω
  intertwine a' := ContinuousLinearMap.ext fun v ↦ by
    let f' : A' →⋆ₐ[ℂ] A := f
    let ω' := (stateMap f).obj ω
    dsimp only [CategoryTheory.Functor.comp_obj, pGNS, pGNSObj, pRepMap]
    refine ω'.down.1.denseRange_toGNS.induction_on v
      (isClosed_eq
        ((pGNSPullbackHilbert f ω).comp (ω'.down.1.gnsStarAlgHom a')).continuous
        (((ω.down.1.gnsStarAlgHom (f' a')).comp (pGNSPullbackHilbert f ω)).continuous))
      fun b' ↦ ?_
    change pGNSPullbackHilbert f ω (ω'.down.1.gnsNonUnitalStarAlgHom a' (ω'.down.1.toGNS b')) =
      ω.down.1.gnsNonUnitalStarAlgHom (f' a') (pGNSPullbackHilbert f ω (ω'.down.1.toGNS b'))
    have hL : ω'.down.1.gnsNonUnitalStarAlgHom a' (ω'.down.1.toGNS b') =
        ω'.down.1.toGNS (a' * b') := by
      rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
        PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS,
        ← PositiveLinearMap.toGNS_apply]
    have hR : ω.down.1.gnsNonUnitalStarAlgHom (f' a') (ω.down.1.toGNS (f' b')) =
        ω.down.1.toGNS (f' a' * f' b') := by
      rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
        PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS,
        ← PositiveLinearMap.toGNS_apply]
    rw [hL, PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS]
    conv_rhs => rw [PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS]
    rw [hR, map_mul f']
  vec_eq := by
    let f' : A' →⋆ₐ[ℂ] A := f
    change pGNSPullbackHilbert f ω ((stateMap f).obj ω).down.1.gnsVector = ω.down.1.gnsVector
    rw [PositiveLinearMap.gnsVector_def, PositiveLinearMap.gnsVector_def,
      pGNSPullbackHilbert_apply_toGNS, map_one f', ← PositiveLinearMap.toGNS_apply]

@[simp] theorem pGNSPullbackComponent_hilbertHom {A' A : CAlg.{0}} (f : A' ⟶ A)
    (ω : StateCat A) :
    (pGNSPullbackComponent f ω).hilbertHom = pGNSPullbackHilbert f ω := rfl

/-- Pullback natural transformation `stateMap f ⋙ pGNS A' ⟶ pGNS A ⋙ pRepMap f`
(Remark 7.3, Equation (7.7)). -/
noncomputable def pGNSPullbackTrans {A' A : CAlg.{0}} (f : A' ⟶ A) :
    stateMap f ⋙ pGNS A' ⟶ pGNS A ⋙ pRepMap f where
  app := pGNSPullbackComponent f
  naturality {ω₁ ω₂} h := by
    obtain ⟨rfl, rfl⟩ := stateCat_only_id h
    simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem pGNSPullbackTrans_app {A' A : CAlg.{0}} (f : A' ⟶ A) (ω : StateCat A) :
    (pGNSPullbackTrans f).app ω = pGNSPullbackComponent f ω := rfl

@[simp] theorem pGNSPullbackTrans_app_hilbertHom {A' A : CAlg.{0}} (f : A' ⟶ A)
    (ω : StateCat A) :
    ((pGNSPullbackTrans f).app ω).hilbertHom = pGNSPullbackHilbert f ω := rfl

private lemma cast_pGNS_toGNS {A : CAlg.{0}} {ω₁ ω₂ : StateCat A}
    (h : ((pGNS A).obj ω₁).hilbert = ((pGNS A).obj ω₂).hilbert) (hω : ω₁ = ω₂) (a : A) :
    cast h (ω₁.down.1.toGNS a) = ω₂.down.1.toGNS a := by
  subst hω; rfl

private lemma pGNS_id_core (A : CAlg.{0}) (ω₀ : StateCat A)
    (hPRobj : (pRepMap (𝟙 A)).obj ((pGNS A).obj ω₀) = (pGNS A).obj ω₀)
    (hStobj : (stateMap (𝟙 A)).obj ω₀ = ω₀) :
    pGNSPullbackComponent (𝟙 A) ω₀ ≫ eqToHom hPRobj =
      eqToHom (congrArg (pGNS A).obj hStobj) := by
  refine PRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_)
  refine ((stateMap (𝟙 A)).obj ω₀).down.1.denseRange_toGNS.induction_on v
    (isClosed_eq
      (pGNSPullbackComponent (𝟙 A) ω₀ ≫ eqToHom hPRobj).hilbertHom.continuous
      (eqToHom (congrArg (pGNS A).obj hStobj)).hilbertHom.continuous) fun a ↦ ?_
  have h1 : (pGNSPullbackComponent (𝟙 A) ω₀ ≫ eqToHom hPRobj).hilbertHom
        (((stateMap (𝟙 A)).obj ω₀).down.1.toGNS a) = ω₀.down.1.toGNS a := by
    change (eqToHom hPRobj).hilbertHom
      (pGNSPullbackHilbert (𝟙 A) ω₀ (((stateMap (𝟙 A)).obj ω₀).down.1.toGNS a)) = _
    rw [PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS]
    exact (pRep_eqToHom_hilbertHom hPRobj _).trans
      (cast_defeq_eq'' _ _ (ω₀.down.1.toGNS a) HEq.rfl)
  have h2 : (eqToHom (congrArg (pGNS A).obj hStobj)).hilbertHom
        (((stateMap (𝟙 A)).obj ω₀).down.1.toGNS a) = ω₀.down.1.toGNS a :=
    (pRep_eqToHom_hilbertHom _ _).trans (cast_pGNS_toGNS _ hStobj a)
  exact h1.trans h2.symm

private lemma pGNS_comp_core {A B C : CAlg.{0}} (f : C ⟶ B) (g : B ⟶ A) (ω₀ : StateCat A)
    (hPRobj : (pRepMap (f ≫ g)).obj ((pGNS A).obj ω₀) =
      (pRepMap f).obj ((pRepMap g).obj ((pGNS A).obj ω₀)))
    (hStobj : (stateMap (f ≫ g)).obj ω₀ = (stateMap f).obj ((stateMap g).obj ω₀)) :
    pGNSPullbackComponent (f ≫ g) ω₀ ≫ eqToHom hPRobj =
      eqToHom (congrArg (pGNS C).obj hStobj) ≫
        pGNSPullbackComponent f ((stateMap g).obj ω₀) ≫
        (pRepMap f).map (pGNSPullbackComponent g ω₀) := by
  refine PRepHom.ext (ContinuousLinearMap.ext fun v ↦ ?_)
  refine ((stateMap (f ≫ g)).obj ω₀).down.1.denseRange_toGNS.induction_on v
    (isClosed_eq
      (pGNSPullbackComponent (f ≫ g) ω₀ ≫ eqToHom hPRobj).hilbertHom.continuous
      (eqToHom (congrArg (pGNS C).obj hStobj) ≫
        pGNSPullbackComponent f ((stateMap g).obj ω₀) ≫
        (pRepMap f).map (pGNSPullbackComponent g ω₀)).hilbertHom.continuous) fun a ↦ ?_
  let fg : C →⋆ₐ[ℂ] A := f ≫ g
  have h1 : (pGNSPullbackComponent (f ≫ g) ω₀ ≫ eqToHom hPRobj).hilbertHom
        (((stateMap (f ≫ g)).obj ω₀).down.1.toGNS a) = ω₀.down.1.toGNS (fg a) := by
    change (eqToHom hPRobj).hilbertHom
      (pGNSPullbackHilbert (f ≫ g) ω₀ (((stateMap (f ≫ g)).obj ω₀).down.1.toGNS a)) = _
    rw [PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS]
    exact (pRep_eqToHom_hilbertHom hPRobj _).trans
      (cast_defeq_eq'' _ _ (ω₀.down.1.toGNS (fg a)) HEq.rfl)
  have h2 : (eqToHom (congrArg (pGNS C).obj hStobj) ≫
        pGNSPullbackComponent f ((stateMap g).obj ω₀) ≫
        (pRepMap f).map (pGNSPullbackComponent g ω₀)).hilbertHom
        (((stateMap (f ≫ g)).obj ω₀).down.1.toGNS a) = ω₀.down.1.toGNS (fg a) := by
    have hcast : (eqToHom (congrArg (pGNS C).obj hStobj)).hilbertHom
        (((stateMap (f ≫ g)).obj ω₀).down.1.toGNS a) =
        ((stateMap f).obj ((stateMap g).obj ω₀)).down.1.toGNS a :=
      (pRep_eqToHom_hilbertHom _ _).trans (cast_pGNS_toGNS _ hStobj a)
    change pGNSPullbackHilbert g ω₀ (pGNSPullbackHilbert f ((stateMap g).obj ω₀)
      ((eqToHom (congrArg (pGNS C).obj hStobj)).hilbertHom
        (((stateMap (f ≫ g)).obj ω₀).down.1.toGNS a))) = _
    rw [hcast, PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS,
      PositiveLinearMap.toGNS_apply, pGNSPullbackHilbert_apply_toGNS]
    rfl
  exact h1.trans h2.symm

/-- Oplax-natural transformation $\mathbf{GNS}^{\bullet} : \mathbf{States} \Rightarrow
\mathbf{Rep}^{\bullet}$ (Remark 7.3). -/
noncomputable def pGNSOplaxTrans :
    StateFunctor.toOplaxFunctor' ⟶ PRepFunctor.toOplaxFunctor' where
  app A := (pGNS A.as.unop).toCatHom
  naturality f := NatTrans.toCatHom₂ (pGNSPullbackTrans f.as.unop)
  naturality_naturality {A B} {f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    bicategory
  naturality_id A := by
    rcases A with ⟨A₀⟩
    have hidPR : (pRepMap (𝟙 A₀).unop).toCatHom = 𝟙 (Cat.of (PRep A₀.unop)) :=
      PRepFunctor.map_id A₀
    have hidSt : (stateMap (𝟙 A₀).unop).toCatHom = 𝟙 (Cat.of (StateCat A₀.unop)) :=
      StateFunctor.map_id A₀
    change NatTrans.toCatHom₂ (pGNSPullbackTrans (𝟙 A₀).unop) ≫
        (pGNS A₀.unop).toCatHom ◁ eqToHom hidPR =
      eqToHom hidSt ▷ (pGNS A₀.unop).toCatHom ≫
        (λ_ (pGNS A₀.unop).toCatHom).hom ≫ (ρ_ (pGNS A₀.unop).toCatHom).inv
    apply Cat.Hom₂.ext
    ext ω
    let ω₀ : StateCat A₀.unop := ω
    let hPRobj : (pRepMap (𝟙 A₀).unop).obj ((pGNS A₀.unop).obj ω₀) =
        (pGNS A₀.unop).obj ω₀ :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor hidPR) ((pGNS A₀.unop).obj ω₀)
    let hStobj : (stateMap (𝟙 A₀).unop).obj ω₀ = ω₀ :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor hidSt) ω₀
    let M₁ : (pGNS A₀.unop).obj ((stateMap (𝟙 A₀).unop).obj ω₀) ⟶
        (pGNS A₀.unop).obj ω₀ :=
      pGNSPullbackComponent (𝟙 A₀).unop ω₀ ≫ eqToHom hPRobj
    let M₂ : (pGNS A₀.unop).obj ((stateMap (𝟙 A₀).unop).obj ω₀) ⟶
        (pGNS A₀.unop).obj ω₀ :=
      eqToHom (congrArg (pGNS A₀.unop).obj hStobj)
    have hL : (NatTrans.toCatHom₂ (pGNSPullbackTrans (𝟙 A₀).unop) ≫
        (pGNS A₀.unop).toCatHom ◁ eqToHom hidPR).toNatTrans.app ω = M₁ := by
      change pGNSPullbackComponent (𝟙 A₀).unop ω₀ ≫
        (eqToHom hidPR).toNatTrans.app ((pGNS A₀.unop).obj ω₀) = M₁
      rw [Cat.eqToHom_app]
    have hR : (eqToHom hidSt ▷ (pGNS A₀.unop).toCatHom ≫
        (λ_ (pGNS A₀.unop).toCatHom).hom ≫
        (ρ_ (pGNS A₀.unop).toCatHom).inv).toNatTrans.app ω = M₂ := by
      change (pGNS A₀.unop).map ((eqToHom hidSt).toNatTrans.app ω₀) ≫
        (λ_ (pGNS A₀.unop).toCatHom).hom.toNatTrans.app ω₀ ≫
        (ρ_ (pGNS A₀.unop).toCatHom).inv.toNatTrans.app ω₀ = M₂
      rw [Cat.eqToHom_app, eqToHom_map, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
      simp only [eqToHom_refl]
      exact Category.comp_id _
    exact hL.trans ((pGNS_id_core A₀.unop ω₀ hPRobj hStobj).trans hR.symm)
  naturality_comp {A B C} f g := by
    rcases A with ⟨A₀⟩; rcases B with ⟨B₀⟩; rcases C with ⟨C₀⟩
    rcases f with ⟨f₀⟩; rcases g with ⟨g₀⟩
    have hcompPR : (pRepMap (f₀ ≫ g₀).unop).toCatHom =
        (pRepMap f₀.unop).toCatHom ≫ (pRepMap g₀.unop).toCatHom :=
      PRepFunctor.map_comp f₀ g₀
    have hcompSt : (stateMap (f₀ ≫ g₀).unop).toCatHom =
        (stateMap f₀.unop).toCatHom ≫ (stateMap g₀.unop).toCatHom :=
      StateFunctor.map_comp f₀ g₀
    change NatTrans.toCatHom₂ (pGNSPullbackTrans (f₀ ≫ g₀).unop) ≫
        (pGNS A₀.unop).toCatHom ◁ eqToHom hcompPR =
      eqToHom hcompSt ▷ (pGNS C₀.unop).toCatHom ≫
        (α_ (stateMap f₀.unop).toCatHom (stateMap g₀.unop).toCatHom
          (pGNS C₀.unop).toCatHom).hom ≫
        (stateMap f₀.unop).toCatHom ◁ NatTrans.toCatHom₂ (pGNSPullbackTrans g₀.unop) ≫
        (α_ (stateMap f₀.unop).toCatHom (pGNS B₀.unop).toCatHom
          (pRepMap g₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (pGNSPullbackTrans f₀.unop) ▷ (pRepMap g₀.unop).toCatHom ≫
        (α_ (pGNS A₀.unop).toCatHom (pRepMap f₀.unop).toCatHom
          (pRepMap g₀.unop).toCatHom).hom
    apply Cat.Hom₂.ext
    ext ω
    let ω₀ : StateCat A₀.unop := ω
    let hPRobj : (pRepMap (f₀ ≫ g₀).unop).obj ((pGNS A₀.unop).obj ω₀) =
        (pRepMap g₀.unop).obj ((pRepMap f₀.unop).obj ((pGNS A₀.unop).obj ω₀)) :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompPR) ((pGNS A₀.unop).obj ω₀)
    let hStobj : (stateMap (f₀ ≫ g₀).unop).obj ω₀ =
        (stateMap g₀.unop).obj ((stateMap f₀.unop).obj ω₀) :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor hcompSt) ω₀
    let M₁ : (pGNS C₀.unop).obj ((stateMap (f₀ ≫ g₀).unop).obj ω₀) ⟶
        (pRepMap g₀.unop).obj ((pRepMap f₀.unop).obj ((pGNS A₀.unop).obj ω₀)) :=
      pGNSPullbackComponent (f₀ ≫ g₀).unop ω₀ ≫ eqToHom hPRobj
    let M₂ : (pGNS C₀.unop).obj ((stateMap (f₀ ≫ g₀).unop).obj ω₀) ⟶
        (pRepMap g₀.unop).obj ((pRepMap f₀.unop).obj ((pGNS A₀.unop).obj ω₀)) :=
      eqToHom (congrArg (pGNS C₀.unop).obj hStobj) ≫
        pGNSPullbackComponent g₀.unop ((stateMap f₀.unop).obj ω₀) ≫
        (pRepMap g₀.unop).map (pGNSPullbackComponent f₀.unop ω₀)
    have hL : (NatTrans.toCatHom₂ (pGNSPullbackTrans (f₀ ≫ g₀).unop) ≫
        (pGNS A₀.unop).toCatHom ◁ eqToHom hcompPR).toNatTrans.app ω = M₁ := by
      change pGNSPullbackComponent (f₀ ≫ g₀).unop ω₀ ≫
        (eqToHom hcompPR).toNatTrans.app ((pGNS A₀.unop).obj ω₀) = M₁
      rw [Cat.eqToHom_app]
    have hR : (eqToHom hcompSt ▷ (pGNS C₀.unop).toCatHom ≫
        (α_ (stateMap f₀.unop).toCatHom (stateMap g₀.unop).toCatHom
          (pGNS C₀.unop).toCatHom).hom ≫
        (stateMap f₀.unop).toCatHom ◁ NatTrans.toCatHom₂ (pGNSPullbackTrans g₀.unop) ≫
        (α_ (stateMap f₀.unop).toCatHom (pGNS B₀.unop).toCatHom
          (pRepMap g₀.unop).toCatHom).inv ≫
        NatTrans.toCatHom₂ (pGNSPullbackTrans f₀.unop) ▷ (pRepMap g₀.unop).toCatHom ≫
        (α_ (pGNS A₀.unop).toCatHom (pRepMap f₀.unop).toCatHom
          (pRepMap g₀.unop).toCatHom).hom).toNatTrans.app ω = M₂ := by
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj, Functor.toCatHom_toFunctor,
        Cat.eqToHom_app, eqToHom_map, NatTrans.toCatHom₂_toNatTrans, pGNSPullbackTrans_app]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    exact hL.trans ((pGNS_comp_core g₀.unop f₀.unop ω₀ hPRobj hStobj).trans hR.symm)

@[simp] theorem pGNSOplaxTrans_app (A : LocallyDiscrete CAlg.{0}ᵒᵖ) :
    pGNSOplaxTrans.app A = (pGNS A.as.unop).toCatHom := rfl

@[simp] theorem pGNSOplaxTrans_naturality {A B : LocallyDiscrete CAlg.{0}ᵒᵖ} (f : A ⟶ B) :
    pGNSOplaxTrans.naturality f = NatTrans.toCatHom₂ (pGNSPullbackTrans f.as.unop) := rfl

/-- Componentwise unitary isomorphism in `PAnRep A`: `(ℂ, H_ω, π_ω, V_{Ω_ω}) ≅
(ℂ, H_{ω̃}, π_{ω̃}, V_{ω̃})` (Remark 7.3, Equations (7.11)–(7.12)). -/
noncomputable def pGNSUpsilonComponentIso {A : CAlg.{0}} (ω : StateCat A) :
    (sigma A).obj ((pGNS A).obj ω) ≅ (pStineFunctor.{0, 0} A).obj ((upsilon A).obj ω) :=
  let φ := cpOfPositiveFunctional ω.down.1
  let L := gnsStinespringEquiv ω.down.1
  have hanchor : ∀ z : ℂ,
      L (pointedRepAnchor ω.down.1.gnsVector z) = φ.stinespringOp z := fun z ↦ by
    rw [pointedRepAnchor_apply, map_smul, gnsStinespringEquiv_apply_gnsVector]
    simpa [smul_eq_mul, mul_one] using (map_smul φ.stinespringOp z (1 : ℂ)).symm
  let hIsoHom :
      (sigma A).obj ((pGNS A).obj ω) ⟶ (pStineFunctor.{0, 0} A).obj ((upsilon A).obj ω) :=
    ⟨⟨ContinuousLinearMap.id ℂ ℂ, L.toLinearIsometry.toContinuousLinearMap,
        fun a ↦ ContinuousLinearMap.ext fun v : ω.down.1.GNS ↦
          gnsStinespringEquiv_intertwines ω.down.1 a v,
        ContinuousLinearMap.ext fun z : ℂ ↦ hanchor z,
        ContinuousLinearMap.ext fun v : ω.down.1.GNS ↦ ext_inner_left ℂ fun z : ℂ ↦ by
          change ⟪z, (pointedRepAnchor ω.down.1.gnsVector).adjoint v⟫_ℂ =
            ⟪z, φ.stinespringOp.adjoint (L v)⟫_ℂ
          rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
            ← L.inner_map_map (pointedRepAnchor ω.down.1.gnsVector z) v, hanchor z]⟩,
      isometry_id, L.isometry⟩
  let hIsoInv :
      (pStineFunctor.{0, 0} A).obj ((upsilon A).obj ω) ⟶ (sigma A).obj ((pGNS A).obj ω) :=
    ⟨⟨ContinuousLinearMap.id ℂ ℂ, L.symm.toLinearIsometry.toContinuousLinearMap,
        fun a ↦ ContinuousLinearMap.ext fun v : φ.StinespringSpace ↦ by
          apply L.injective
          change L (L.symm (φ.stinespringRep a v)) =
            L (ω.down.1.gnsNonUnitalStarAlgHom a (L.symm v))
          rw [LinearIsometryEquiv.apply_symm_apply, gnsStinespringEquiv_intertwines,
            LinearIsometryEquiv.apply_symm_apply],
        ContinuousLinearMap.ext fun z : ℂ ↦ by
          apply L.injective
          change L (L.symm (φ.stinespringOp z)) = L (pointedRepAnchor ω.down.1.gnsVector z)
          rw [LinearIsometryEquiv.apply_symm_apply, hanchor z],
        ContinuousLinearMap.ext fun v : φ.StinespringSpace ↦ ext_inner_left ℂ fun z : ℂ ↦ by
          change ⟪z, φ.stinespringOp.adjoint v⟫_ℂ =
            ⟪z, (pointedRepAnchor ω.down.1.gnsVector).adjoint (L.symm v)⟫_ℂ
          rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
            ← L.symm.inner_map_map (φ.stinespringOp z) v]
          congr 1
          apply L.injective
          change L (L.symm (φ.stinespringOp z)) = L (pointedRepAnchor ω.down.1.gnsVector z)
          rw [LinearIsometryEquiv.apply_symm_apply, hanchor z]⟩,
      isometry_id, L.symm.isometry⟩
  { hom := hIsoHom
    inv := hIsoInv
    hom_inv_id := PAnRepHom.ext (AnRepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
      (ContinuousLinearMap.ext fun v : ω.down.1.GNS ↦ L.symm_apply_apply v))
    inv_hom_id := PAnRepHom.ext (AnRepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
      (ContinuousLinearMap.ext fun v : φ.StinespringSpace ↦ L.apply_symm_apply v)) }

@[simp] theorem pGNSUpsilonComponentIso_hom_baseHom {A : CAlg.{0}} (ω : StateCat A) :
    (pGNSUpsilonComponentIso ω).hom.toAnRepHom.baseHom = ContinuousLinearMap.id ℂ ℂ := rfl

theorem pGNSUpsilonComponentIso_hom_baseHom_apply {A : CAlg.{0}} (ω : StateCat A)
    (z : (((sigma A).obj ((pGNS A).obj ω)).1).base) :
    ((pGNSUpsilonComponentIso ω).hom.toAnRepHom.baseHom z : ℂ) = z := rfl

@[simp] theorem pGNSUpsilonComponentIso_hom_hilbertHom {A : CAlg.{0}} (ω : StateCat A) :
    (pGNSUpsilonComponentIso ω).hom.toAnRepHom.hilbertHom =
      (gnsStinespringEquiv ω.down.1).toLinearIsometry.toContinuousLinearMap := rfl

theorem pGNSUpsilonComponentIso_hom_hilbertHom_toGNS {A : CAlg.{0}} (ω : StateCat A)
    (a : A) :
    ((pGNSUpsilonComponentIso ω).hom.toAnRepHom.hilbertHom
        (ω.down.1.toGNS a : (((sigma A).obj ((pGNS A).obj ω)).1).hilbert) :
      (((stineFunctor.{0, 0} A).obj ((upsilon A).obj ω).1)).hilbert) =
      (cpOfPositiveFunctional ω.down.1).toStinespringSpace (a ⊗ₜ[ℂ] (1 : ℂ)) := by
  rw [PositiveLinearMap.toGNS_apply]
  exact gnsStinespringEquiv_apply_toGNS ω.down.1 a

/-- Natural isomorphism `pGNS A ⋙ sigma A ≅ upsilon A ⋙ pStineFunctor A`
(Remark 7.3, Equations (7.10)–(7.12)). -/
noncomputable def pGNSUpsilonNatIso (A : CAlg.{0}) :
    pGNS A ⋙ sigma A ≅ upsilon A ⋙ pStineFunctor.{0, 0} A :=
  NatIso.ofComponents (fun ω ↦ pGNSUpsilonComponentIso (A := A) ω) fun {ω₁ ω₂} h ↦ by
    obtain ⟨rfl, rfl⟩ := stateCat_only_id h
    rw [eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

private lemma pGNSUpsilonNatIso_hom_app (A : CAlg.{0}) (ω : StateCat A) :
    (pGNSUpsilonNatIso A).hom.app ω = (pGNSUpsilonComponentIso ω).hom := rfl

theorem pGNS_comp_sigma_app (A : LocallyDiscrete CAlg.{0}ᵒᵖ) :
    (pGNSOplaxTrans ≫ sigmaOplaxTrans).app A =
      (pGNS A.as.unop ⋙ sigma A.as.unop).toCatHom := by
  apply Cat.ext
  rw [OplaxTrans.categoryStruct_comp_app]
  rfl

theorem upsilon_comp_pStine_app (A : LocallyDiscrete CAlg.{0}ᵒᵖ) :
    (upsilonOplaxTrans ≫ pStineOplaxTrans.{0, 0}).app A =
      (upsilon A.as.unop ⋙ pStineFunctor.{0, 0} A.as.unop).toCatHom := by
  apply Cat.ext
  rw [OplaxTrans.categoryStruct_comp_app]
  rfl

/-- `Cat` isomorphism `(pGNS A ⋙ sigma A).toCatHom ≅ (upsilon A ⋙ pStineFunctor A).toCatHom`. -/
noncomputable def pGNSUpsilonCatNatIso (A : CAlg.{0}) :
    (pGNS A ⋙ sigma A).toCatHom ≅ (upsilon A ⋙ pStineFunctor.{0, 0} A).toCatHom where
  hom := NatTrans.toCatHom₂ (pGNSUpsilonNatIso A).hom
  inv := NatTrans.toCatHom₂ (pGNSUpsilonNatIso A).inv
  hom_inv_id := by
    apply Cat.Hom₂.ext
    ext ω
    exact (pGNSUpsilonComponentIso ω).hom_inv_id
  inv_hom_id := by
    apply Cat.Hom₂.ext
    ext ω
    exact (pGNSUpsilonComponentIso ω).inv_hom_id

/-- Component isomorphism at `A` for the invertible modification `pGNSUpsilonIso`. -/
noncomputable def pGNSUpsilonAppIso (A : LocallyDiscrete CAlg.{0}ᵒᵖ) :
    (pGNSOplaxTrans ≫ sigmaOplaxTrans).app A ≅
      (upsilonOplaxTrans ≫ pStineOplaxTrans.{0, 0}).app A where
  hom := Cat.Hom₂.ofNatTrans (pGNSUpsilonNatIso A.as.unop).hom
  inv := Cat.Hom₂.ofNatTrans (pGNSUpsilonNatIso A.as.unop).inv
  hom_inv_id := by
    apply Cat.Hom₂.ext
    ext ω
    exact (pGNSUpsilonComponentIso ω).hom_inv_id
  inv_hom_id := by
    apply Cat.Hom₂.ext
    ext ω
    exact (pGNSUpsilonComponentIso ω).inv_hom_id

private lemma anRep_comp3_eq {B : CAlg.{0}} {X₁ X₂ X₃ X₄ Z₂ Z₃ : AnRep.{0, 0} B}
    (l₁ : X₁ ⟶ X₂) (eL : X₂ ⟶ X₃) (l₂ : X₃ ⟶ X₄)
    (r₁ : X₁ ⟶ Z₂) (eR : Z₂ ⟶ Z₃) (r₂ : Z₃ ⟶ X₄)
    (hb : ∀ z : X₁.base, l₂.baseHom (eL.baseHom (l₁.baseHom z)) =
      r₂.baseHom (eR.baseHom (r₁.baseHom z)))
    (hh : l₂.hilbertHom.comp (eL.hilbertHom.comp l₁.hilbertHom) =
      r₂.hilbertHom.comp (eR.hilbertHom.comp r₁.hilbertHom)) :
    l₁ ≫ eL ≫ l₂ = r₁ ≫ eR ≫ r₂ :=
  AnRepHom.ext (ContinuousLinearMap.ext hb) hh

private lemma pGNSUpsilonIso_anRep_eq {A B : CAlg.{0}} (f : B ⟶ A) (ω : StateCat A)
    (hX : ((upsilon B).obj ((stateMap f).obj ω)).1 = (ocpMap f).obj ((upsilon A).obj ω).1)
    (hZ : (((sigma B).obj ((pGNS A ⋙ pRepMap f).obj ω)).1) =
      (anRepMap f).obj (((sigma A).obj ((pGNS A).obj ω)).1)) :
    (pGNSUpsilonComponentIso ((stateMap f).obj ω)).hom.toAnRepHom ≫
      eqToHom (congrArg (stineFunctor.{0, 0} B).obj hX) ≫
      stinePullbackComponent f ((upsilon A).obj ω).1 =
    (((sigma B).map ((pGNSPullbackTrans f).app ω)).toAnRepHom :
        (((sigma B).obj ((pGNS B).obj ((stateMap f).obj ω))).1) ⟶
          (((sigma B).obj ((pGNS A ⋙ pRepMap f).obj ω)).1)) ≫
      eqToHom hZ ≫
      (anRepMap f).map (pGNSUpsilonComponentIso ω).hom.toAnRepHom := by
  let f₁ : B →⋆ₐ[ℂ] A := f
  let hY₂₃ := congrArg (stineFunctor.{0, 0} B).obj hX
  let l₁ : (((sigma B).obj ((pGNS B).obj ((stateMap f).obj ω))).1) ⟶
      (stineFunctor.{0, 0} B).obj ((upsilon B).obj ((stateMap f).obj ω)).1 :=
    (pGNSUpsilonComponentIso ((stateMap f).obj ω)).hom.toAnRepHom
  let gA : (((sigma A).obj ((pGNS A).obj ω)).1) ⟶
      (stineFunctor.{0, 0} A).obj ((upsilon A).obj ω).1 :=
    (pGNSUpsilonComponentIso ω).hom.toAnRepHom
  let l₂ := stinePullbackComponent f ((upsilon A).obj ω).1
  let r₁ : (((sigma B).obj ((pGNS B).obj ((stateMap f).obj ω))).1) ⟶
      (((sigma B).obj ((pGNS A ⋙ pRepMap f).obj ω)).1) :=
    ((sigma B).map ((pGNSPullbackTrans f).app ω)).toAnRepHom
  let r₂ := (anRepMap f).map gA
  refine anRep_comp3_eq l₁ (eqToHom hY₂₃) l₂ r₁ (eqToHom hZ) r₂ (fun z ↦ ?_) ?_
  · have hl₁ : (l₁.baseHom z : ℂ) = z := pGNSUpsilonComponentIso_hom_baseHom_apply _ z
    have heL : ∀ w : (((stineFunctor.{0, 0} B).obj ((upsilon B).obj ((stateMap f).obj ω)).1)).base,
        ((eqToHom hY₂₃).baseHom w : ℂ) = w := fun w ↦
      (anRep_eqToHom_baseHom hY₂₃ w).trans (cast_defeq_eq'' _ _ (w : ℂ) HEq.rfl)
    have hl₂ : ∀ w : (((stineFunctor.{0, 0} B).obj ((ocpMap f).obj ((upsilon A).obj ω).1))).base,
        (l₂.baseHom w : ℂ) = w := fun w ↦
      congrArg (· w) (stinePullbackComponent_baseHom f ((upsilon A).obj ω).1)
    have hr₁ : (r₁.baseHom z : ℂ) = z :=
      congrArg (· z) (sigma_map_baseHom ((pGNSPullbackTrans f).app ω))
    have heR : ∀ w : (((sigma B).obj ((pGNS A ⋙ pRepMap f).obj ω)).1).base,
        ((eqToHom hZ).baseHom w : ℂ) = w := fun w ↦
      (anRep_eqToHom_baseHom hZ w).trans (cast_defeq_eq'' _ _ (w : ℂ) HEq.rfl)
    have hr₂ : ∀ w : ((anRepMap f).obj (((sigma A).obj ((pGNS A).obj ω)).1)).base,
        (r₂.baseHom w : ℂ) = w := fun w ↦ pGNSUpsilonComponentIso_hom_baseHom_apply ω w
    exact ((hl₂ ((eqToHom hY₂₃).baseHom (l₁.baseHom z))).trans
      ((heL (l₁.baseHom z)).trans hl₁)).trans
      ((hr₂ ((eqToHom hZ).baseHom (r₁.baseHom z))).trans
        ((heR (r₁.baseHom z)).trans hr₁)).symm
  · let cL := l₂.hilbertHom.comp ((eqToHom hY₂₃).hilbertHom.comp l₁.hilbertHom)
    let cR := r₂.hilbertHom.comp ((eqToHom hZ).hilbertHom.comp r₁.hilbertHom)
    refine ContinuousLinearMap.ext fun v ↦
      ((stateMap f).obj ω).down.1.denseRange_toGNS.induction_on v
        (isClosed_eq cL.continuous cR.continuous) fun a ↦ ?_
    let v₀ : (((sigma B).obj ((pGNS B).obj ((stateMap f).obj ω))).1).hilbert :=
      ((stateMap f).obj ω).down.1.toGNS a
    let u₂ : (((stineFunctor.{0, 0} B).obj ((upsilon B).obj ((stateMap f).obj ω)).1)).hilbert :=
      (cpOfPositiveFunctional ((stateMap f).obj ω).down.1).toStinespringSpace (a ⊗ₜ[ℂ] (1 : ℂ))
    let u₃ : (((stineFunctor.{0, 0} B).obj ((ocpMap f).obj ((upsilon A).obj ω).1))).hilbert :=
      ((ocpMap f).obj ((upsilon A).obj ω).1).map.toStinespringSpace (a ⊗ₜ[ℂ] (1 : ℂ))
    have hs1 : l₁.hilbertHom v₀ = u₂ :=
      pGNSUpsilonComponentIso_hom_hilbertHom_toGNS ((stateMap f).obj ω) a
    have hs2 : (eqToHom hY₂₃).hilbertHom u₂ = u₃ := by
      refine (anRep_eqToHom_hilbertHom hY₂₃ u₂).trans ?_
      have hc : ∀ (X₁ X₂ : OCP.{0, 0} B) (hX' : X₁ = X₂)
          (hh : ((stineFunctor.{0, 0} B).obj X₁).hilbert =
            ((stineFunctor.{0, 0} B).obj X₂).hilbert)
          (z : X₁.space) (w : X₂.space) (hzw : HEq z w),
          cast hh (X₁.map.toStinespringSpace (a ⊗ₜ[ℂ] z)) =
            X₂.map.toStinespringSpace (a ⊗ₜ[ℂ] w) := by
        intro X₁ X₂ hX' hh z w hzw; subst hX'; cases hzw; rfl
      exact hc _ _ hX _ (1 : ℂ) (1 : ℂ) HEq.rfl
    let u₄ : ((anRepMap f).obj ((stineFunctor.{0, 0} A).obj ((upsilon A).obj ω).1)).hilbert :=
      ((upsilon A).obj ω).1.map.toStinespringSpace (f₁ a ⊗ₜ[ℂ] (1 : ℂ))
    have hs3 : l₂.hilbertHom u₃ = u₄ :=
      stinePullbackHilbert_toStinespringSpace_tmul f ((upsilon A).obj ω).1.map a (1 : ℂ)
    let w₂ : (((sigma B).obj ((pGNS A ⋙ pRepMap f).obj ω)).1).hilbert := ω.down.1.toGNS (f₁ a)
    let w₃ : ((anRepMap f).obj (((sigma A).obj ((pGNS A).obj ω)).1)).hilbert :=
      ω.down.1.toGNS (f₁ a)
    have hr1 : r₁.hilbertHom v₀ = w₂ := by
      dsimp only [v₀]
      rw [PositiveLinearMap.toGNS_apply]
      exact pGNSPullbackHilbert_apply_toGNS f ω a
    have hr2 : (eqToHom hZ).hilbertHom w₂ = w₃ :=
      (anRep_eqToHom_hilbertHom hZ w₂).trans (cast_defeq_eq'' _ w₂ w₃ HEq.rfl)
    have hr3 : r₂.hilbertHom w₃ = u₄ :=
      pGNSUpsilonComponentIso_hom_hilbertHom_toGNS ω (f₁ a)
    have hcL : cL v₀ = l₂.hilbertHom ((eqToHom hY₂₃).hilbertHom (l₁.hilbertHom v₀)) :=
      (ContinuousLinearMap.comp_apply _ _ v₀).trans
        (congrArg l₂.hilbertHom (ContinuousLinearMap.comp_apply _ _ v₀))
    have hcR : cR v₀ = r₂.hilbertHom ((eqToHom hZ).hilbertHom (r₁.hilbertHom v₀)) :=
      (ContinuousLinearMap.comp_apply _ _ v₀).trans
        (congrArg r₂.hilbertHom (ContinuousLinearMap.comp_apply _ _ v₀))
    exact (hcL.trans
      (((congrArg l₂.hilbertHom ((congrArg (eqToHom hY₂₃).hilbertHom hs1).trans hs2)).trans
        hs3))).trans
      (hcR.trans
        (((congrArg r₂.hilbertHom ((congrArg (eqToHom hZ).hilbertHom hr1).trans hr2)).trans
          hr3))).symm

theorem pGNSUpsilonIso_naturality {A B : LocallyDiscrete CAlg.{0}ᵒᵖ} (f : A ⟶ B) :
    StateFunctor.toOplaxFunctor'.map f ◁ (pGNSUpsilonAppIso B).hom ≫
        (upsilonOplaxTrans ≫ pStineOplaxTrans.{0, 0}).naturality f =
      (pGNSOplaxTrans ≫ sigmaOplaxTrans).naturality f ≫
        (pGNSUpsilonAppIso A).hom ▷ PAnRepFunctor.{0, 0}.toOplaxFunctor'.map f := by
  have hupsNat : (stateMap f.as.unop).toCatHom ≫ (upsilon B.as.unop).toCatHom =
      (upsilon A.as.unop).toCatHom ≫ (opStMap f.as.unop).toCatHom := by
    apply Cat.ext
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    exact upsilon_natural f.as.unop
  have hsigNat : (pRepMap f.as.unop).toCatHom ≫ (sigma B.as.unop).toCatHom =
      (sigma A.as.unop).toCatHom ≫ (pAnRepMap f.as.unop).toCatHom := by
    apply Cat.ext
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
    exact sigma_natural f.as.unop
  change (stateMap f.as.unop).toCatHom ◁
          NatTrans.toCatHom₂ (pGNSUpsilonNatIso B.as.unop).hom ≫
        ((α_ (stateMap f.as.unop).toCatHom (upsilon B.as.unop).toCatHom
            (pStineFunctor.{0, 0} B.as.unop).toCatHom).inv ≫
          eqToHom hupsNat ▷ (pStineFunctor.{0, 0} B.as.unop).toCatHom ≫
          (α_ (upsilon A.as.unop).toCatHom (opStMap f.as.unop).toCatHom
            (pStineFunctor.{0, 0} B.as.unop).toCatHom).hom ≫
          (upsilon A.as.unop).toCatHom ◁
            NatTrans.toCatHom₂ (pStinePullbackTrans.{0, 0} f.as.unop) ≫
          (α_ (upsilon A.as.unop).toCatHom (pStineFunctor.{0, 0} A.as.unop).toCatHom
            (pAnRepMap f.as.unop).toCatHom).inv) =
      ((α_ (stateMap f.as.unop).toCatHom (pGNS B.as.unop).toCatHom
            (sigma B.as.unop).toCatHom).inv ≫
          NatTrans.toCatHom₂ (pGNSPullbackTrans f.as.unop) ▷ (sigma B.as.unop).toCatHom ≫
          (α_ (pGNS A.as.unop).toCatHom (pRepMap f.as.unop).toCatHom
            (sigma B.as.unop).toCatHom).hom ≫
          (pGNS A.as.unop).toCatHom ◁ eqToHom hsigNat ≫
          (α_ (pGNS A.as.unop).toCatHom (sigma A.as.unop).toCatHom
            (pAnRepMap f.as.unop).toCatHom).inv) ≫
        NatTrans.toCatHom₂ (pGNSUpsilonNatIso A.as.unop).hom ▷ (pAnRepMap f.as.unop).toCatHom
  apply Cat.Hom₂.ext
  ext ω
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app,
    Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
    Functor.toCatHom_toFunctor, NatTrans.toCatHom₂_toNatTrans, Cat.eqToHom_app, eqToHom_map]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    pGNSUpsilonNatIso_hom_app]
  dsimp only [StateFunctor, PRepFunctor, Cat.of, Bundled.of] at ω ⊢
  refine PAnRepHom.ext ?_
  rw [pAnRep_comp_toAnRepHom, pAnRep_comp_toAnRepHom, pAnRep_eqToHom_toAnRepHom,
    pStinePullbackTrans_app_toAnRepHom, pAnRep_comp_toAnRepHom, pAnRep_comp_toAnRepHom,
    pAnRep_eqToHom_toAnRepHom]
  exact pGNSUpsilonIso_anRep_eq f.as.unop ω
    (congrArg Subtype.val (Functor.congr_obj (congrArg Cat.Hom.toFunctor hupsNat) ω))
    (congrArg Subtype.val
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor hsigNat) ((pGNS A.as.unop).obj ω)))

/-- Invertible modification (Equations (7.9)–(7.12)) in
`LocallyDiscrete CAlg.{0}ᵒᵖ ⥤ᵒᵖᴸ Cat.{0, 1}`:
$\Sigma \circ \mathbf{GNS}^{\bullet} \cong \mathbf{Stine} \circ \Upsilon$. -/
noncomputable def pGNSUpsilonIso :
    pGNSOplaxTrans ≫ sigmaOplaxTrans ≅
      upsilonOplaxTrans ≫ pStineOplaxTrans.{0, 0} :=
  OplaxTrans.isoMk pGNSUpsilonAppIso fun f ↦ pGNSUpsilonIso_naturality f

/-- Reverse direction of the invertible modification (Equations (7.9)–(7.12)):
$\mathbf{Stine} \circ \Upsilon \cong \Sigma \circ \mathbf{GNS}^{\bullet}$. -/
noncomputable def upsilonStineIsoPGNS :
    upsilonOplaxTrans ≫ pStineOplaxTrans.{0, 0} ≅
      pGNSOplaxTrans ≫ sigmaOplaxTrans :=
  pGNSUpsilonIso.symm

end ModificationDiagram

end Papers.arxiv_1807_02533

