module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, Julia
   Plavnik, "Completion for braided enriched monoidal categories", arXiv:1809.09782v1,
   https://arxiv.org/abs/1809.09782v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_09782.ClosedVMonoidalRoundTrip

/-!
# Main Correspondence for Centrally Closed and Rigid `V`-Monoidal Categories (Theorems 1.1 & 6.9)

This module packages the forward/reverse constructions, functoriality, and round-trip equivalences
of Section 6 into the main classification theorems of Morrison–Penneys–Plavnik (`arXiv:1809.09782`):
- **Theorem 1.1 (`closedVMonoidalCorrespondence`)**: the sharp equivalence-class bijection
  between centrally closed oplax-tensored `V`-monoidal categories and strongly unital braided oplax
  monoidal functors into Drinfeld centers of closed monoidal categories with right adjoint.
- **Theorem 6.9 (`rigidVMonoidalCorrespondence`)**: the verbatim rigid specialization of
  Theorem 1.1 (`RigidCategory C^V` and `RigidCategory T`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC uT₁ vT₁ uT₂ vT₂ uT₃ vT₃ uT₄ vT₄

/-! ### Transfer of Rigidity to `CenterQuotient` -/

section RigidTransfer

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type uT₁} [Category.{vT₁} T] [MonoidalCategory T] [RigidCategory T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
variable {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)

/-- If `T` is rigid, then the underlying monoidal category `(T // F)^V` is rigid
(transported along the strict-on-objects strong monoidal equivalence `T ≌ (T // F)^V`). -/
@[instance_reducible]
noncomputable def centerQuotientRigidCategory :
    letI : MonoidalClosed T := rigidBiclosedMonoidal.toMonoidalClosed
    RigidCategory (ForgetEnrichment V (CenterQuotient FZ adj)) := by
  letI : MonoidalClosed T := rigidBiclosedMonoidal.toMonoidalClosed
  have hWhiskL : ∀ {a b c : T} (g : b ⟶ c),
      ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ◁ qForgetHom FZ adj g =
        qForgetHom FZ adj (a ◁ g) := fun {a b c} g => by
    have h := Functor.LaxMonoidal.μ_natural_right (centerQuotientForgetEquiv FZ adj).functor a g
    rw [centerQuotientForgetEquiv_μ, centerQuotientForgetEquiv_μ] at h
    -- Unfold `CenterQuotient` functor/equivalence definition.
    change (ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ◁ qForgetHom FZ adj g) ≫ 𝟙 _ =
      𝟙 _ ≫ qForgetHom FZ adj (a ◁ g) at h
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  have hWhiskR : ∀ {a b c : T} (f : a ⟶ b),
      qForgetHom FZ adj f ▷ ForgetEnrichment.of V (CenterQuotient.of FZ adj c) =
        qForgetHom FZ adj (f ▷ c) := fun {a b c} f => by
    have h := Functor.LaxMonoidal.μ_natural_left (centerQuotientForgetEquiv FZ adj).functor f c
    rw [centerQuotientForgetEquiv_μ, centerQuotientForgetEquiv_μ] at h
    -- Unfold `CenterQuotient` functor/equivalence definition.
    change (qForgetHom FZ adj f ▷ ForgetEnrichment.of V (CenterQuotient.of FZ adj c)) ≫ 𝟙 _ =
      𝟙 _ ≫ qForgetHom FZ adj (f ▷ c) at h
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  refine
    { leftDual := fun X =>
        let a := CenterQuotient.to FZ adj (ForgetEnrichment.to V X)
        { leftDual := ForgetEnrichment.of V (CenterQuotient.of FZ adj (ᘁa))
          exact :=
            { coevaluation' := qForgetHom FZ adj (η_ (ᘁa) a)
              evaluation' := qForgetHom FZ adj (ε_ (ᘁa) a)
              coevaluation_evaluation' := by
                have h1 := hWhiskL (a := a) (η_ (ᘁa) a)
                have h2 := hWhiskR (c := a) (ε_ (ᘁa) a)
                -- Unfold `CenterQuotient` functor/equivalence definition.
                change (ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ◁
                    qForgetHom FZ adj (η_ (ᘁa) a)) ≫
                    qForgetHom FZ adj (α_ a (ᘁa) a).inv ≫
                    (qForgetHom FZ adj (ε_ (ᘁa) a) ▷
                      ForgetEnrichment.of V (CenterQuotient.of FZ adj a)) =
                  qForgetHom FZ adj (ρ_ a).hom ≫ qForgetHom FZ adj (λ_ a).inv
                exact (congrArg₂ (· ≫ ·) h1
                    (congrArg (qForgetHom FZ adj (α_ a (ᘁa) a).inv ≫ ·) h2)).trans <|
                  (congrArg (qForgetHom FZ adj (a ◁ η_ (ᘁa) a) ≫ ·)
                    (qForgetHom_comp FZ adj _ _).symm).trans <|
                  (qForgetHom_comp FZ adj _ _).symm.trans <|
                  (congrArg (qForgetHom FZ adj) (ExactPairing.coevaluation_evaluation (ᘁa) a)).trans
                    (qForgetHom_comp FZ adj _ _)
              evaluation_coevaluation' := by
                have h1 := hWhiskR (c := ᘁa) (η_ (ᘁa) a)
                have h2 := hWhiskL (a := ᘁa) (ε_ (ᘁa) a)
                change (qForgetHom FZ adj (η_ (ᘁa) a) ▷ -- unfold `CenterQuotient` data
                    ForgetEnrichment.of V (CenterQuotient.of FZ adj (ᘁa))) ≫
                    qForgetHom FZ adj (α_ (ᘁa) a (ᘁa)).hom ≫
                    (ForgetEnrichment.of V (CenterQuotient.of FZ adj (ᘁa)) ◁
                      qForgetHom FZ adj (ε_ (ᘁa) a)) =
                  qForgetHom FZ adj (λ_ (ᘁa)).hom ≫ qForgetHom FZ adj (ρ_ (ᘁa)).inv
                exact (congrArg₂ (· ≫ ·) h1
                    (congrArg (qForgetHom FZ adj (α_ (ᘁa) a (ᘁa)).hom ≫ ·) h2)).trans <|
                  (congrArg (qForgetHom FZ adj (η_ (ᘁa) a ▷ ᘁa) ≫ ·)
                    (qForgetHom_comp FZ adj _ _).symm).trans <|
                  (qForgetHom_comp FZ adj _ _).symm.trans <|
                  (congrArg (qForgetHom FZ adj) (ExactPairing.evaluation_coevaluation (ᘁa) a)).trans
                    (qForgetHom_comp FZ adj _ _) } }
      rightDual := fun X =>
        let a := CenterQuotient.to FZ adj (ForgetEnrichment.to V X)
        { rightDual := ForgetEnrichment.of V (CenterQuotient.of FZ adj (aᘁ))
          exact :=
            { coevaluation' := qForgetHom FZ adj (η_ a (aᘁ))
              evaluation' := qForgetHom FZ adj (ε_ a (aᘁ))
              coevaluation_evaluation' := by
                have h1 := hWhiskL (a := aᘁ) (η_ a (aᘁ))
                have h2 := hWhiskR (c := aᘁ) (ε_ a (aᘁ))
                -- Unfold `CenterQuotient` functor/equivalence definition.
                change (ForgetEnrichment.of V (CenterQuotient.of FZ adj (aᘁ)) ◁
                    qForgetHom FZ adj (η_ a (aᘁ))) ≫
                    qForgetHom FZ adj (α_ (aᘁ) a (aᘁ)).inv ≫
                    (qForgetHom FZ adj (ε_ a (aᘁ)) ▷
                      ForgetEnrichment.of V (CenterQuotient.of FZ adj (aᘁ))) =
                  qForgetHom FZ adj (ρ_ (aᘁ)).hom ≫ qForgetHom FZ adj (λ_ (aᘁ)).inv
                exact (congrArg₂ (· ≫ ·) h1
                    (congrArg (qForgetHom FZ adj (α_ (aᘁ) a (aᘁ)).inv ≫ ·) h2)).trans <|
                  (congrArg (qForgetHom FZ adj ((aᘁ) ◁ η_ a (aᘁ)) ≫ ·)
                    (qForgetHom_comp FZ adj _ _).symm).trans <|
                  (qForgetHom_comp FZ adj _ _).symm.trans <|
                  (congrArg (qForgetHom FZ adj) (ExactPairing.coevaluation_evaluation a (aᘁ))).trans
                    (qForgetHom_comp FZ adj _ _)
              evaluation_coevaluation' := by
                have h1 := hWhiskR (c := a) (η_ a (aᘁ))
                have h2 := hWhiskL (a := a) (ε_ a (aᘁ))
                change (qForgetHom FZ adj (η_ a (aᘁ)) ▷ -- unfold `CenterQuotient` data
                    ForgetEnrichment.of V (CenterQuotient.of FZ adj a)) ≫
                    qForgetHom FZ adj (α_ a (aᘁ) a).hom ≫
                    (ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ◁
                      qForgetHom FZ adj (ε_ a (aᘁ))) =
                  qForgetHom FZ adj (λ_ a).hom ≫ qForgetHom FZ adj (ρ_ a).inv
                exact (congrArg₂ (· ≫ ·) h1
                    (congrArg (qForgetHom FZ adj (α_ a (aᘁ) a).hom ≫ ·) h2)).trans <|
                  (congrArg (qForgetHom FZ adj (η_ a (aᘁ) ▷ a) ≫ ·)
                    (qForgetHom_comp FZ adj _ _).symm).trans <|
                  (qForgetHom_comp FZ adj _ _).symm.trans <|
                  (congrArg (qForgetHom FZ adj) (ExactPairing.evaluation_coevaluation a (aᘁ))).trans
                    (qForgetHom_comp FZ adj _ _) } } }

end RigidTransfer

/-! ### Theorem 1.1: Bijection for Centrally Closed `V`-Monoidal Categories -/

section Theorem1_1

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

/-- Bundled left-hand data for Theorem 1.1: a centrally closed oplax-tensored `V`-monoidal category
(equivalently, by Lemma 6.8, a centrally closed `V`-monoidal category where `R_{1_C}` admits a left
adjoint). -/
structure ClosedOplaxVMonoidalData where
  /-- Underlying type of objects. -/
  Obj : Type uC
  /-- `V`-enriched category structure. -/
  enrichedInst : EnrichedCategory V Obj
  /-- `V`-monoidal structure. -/
  vMonoidalInst : @VMonoidalCategory V _ _ _ Obj enrichedInst
  /-- Closedness with invertible canonical half-braidings
    (`IsCentralClosedVMonoidal V Obj`). -/
  central : @IsCentralClosedVMonoidal V _ _ _ Obj enrichedInst vMonoidalInst
  /-- Existence of a left adjoint to `repFunctor V Obj 1_C` (equivalently `IsOplaxTensored`). -/
  hasLeftAdj :
    @CategoryTheory.Functor.IsRightAdjoint _ _ _ _
      (@repFunctor V _ _ Obj enrichedInst (@VMonoidalCategory.vUnit V _ _ _ Obj enrichedInst
        vMonoidalInst))

/-- Equivalence relation on `ClosedOplaxVMonoidalData`: existence of a `V`-monoidal
equivalence `C₁ ≃_V C₂`. -/
def closedOplaxVMonoidalRel (X Y : ClosedOplaxVMonoidalData.{vV, uV, uC} V) : Prop :=
  letI := X.enrichedInst; letI := X.vMonoidalInst
  letI := Y.enrichedInst; letI := Y.vMonoidalInst
  Nonempty (VMonoidalEquivalence V X.Obj Y.Obj)

/-- Setoid of centrally closed oplax-tensored `V`-monoidal categories up to `V`-monoidal
equivalence. -/
def closedOplaxVMonoidalSetoid : Setoid (ClosedOplaxVMonoidalData.{vV, uV, uC} V) where
  r := closedOplaxVMonoidalRel V
  iseqv :=
    { refl := fun X => by
        let := X.enrichedInst; let := X.vMonoidalInst
        exact ⟨VMonoidalEquivalence.refl V X.Obj⟩
      symm := fun {X Y} ⟨e⟩ => by
        let := X.enrichedInst; let := X.vMonoidalInst
        let := Y.enrichedInst; let := Y.vMonoidalInst
        exact ⟨e.symm⟩
      trans := fun {X Y Z} ⟨e₁⟩ ⟨e₂⟩ => by
        let := X.enrichedInst; let := X.vMonoidalInst
        let := Y.enrichedInst; let := Y.vMonoidalInst
        let := Z.enrichedInst; let := Z.vMonoidalInst
        exact ⟨e₁.trans e₂⟩ }

/-- Bundled right-hand data for Theorem 1.1: a closed monoidal category `T` together with a
strongly unital braided oplax monoidal functor `F^Z : V ⥤ Z(T)` whose underlying functor
`F^Z ⋙ forget : V ⥤ T` admits a right adjoint. -/
structure ClosedCenterFunctorData where
  /-- Underlying monoidal category `T`. -/
  Obj : Type uC
  /-- Category structure on `T`. -/
  catInst : Category.{vV} Obj
  /-- Monoidal structure on `T`. -/
  monInst : @MonoidalCategory Obj catInst
  /-- Closed monoidal structure on `T`. -/
  closedInst : @MonoidalClosed Obj catInst monInst
  /-- Center functor `F^Z : V ⥤ Z(T)`. -/
  centerFunctor : letI := catInst; letI := monInst; V ⥤ DrinfeldCenter Obj
  /-- Oplax monoidal structure on `F^Z`. -/
  oplaxInst : letI := catInst; letI := monInst; centerFunctor.OplaxMonoidal
  /-- Oplax braided structure on `F^Z`. -/
  braidedInst : letI := catInst; letI := monInst; letI := oplaxInst; centerFunctor.OplaxBraided
  /-- Strong unitality `IsIso (η F^Z)`. -/
  isIsoEta : letI := catInst; letI := monInst; letI := oplaxInst; IsIso (η centerFunctor)
  /-- Existence of a right adjoint to `F^Z ⋙ DrinfeldCenter.forget T`. -/
  hasRightAdj :
    letI := catInst; letI := monInst; (centerForgetComp centerFunctor).IsLeftAdjoint

/-- Equivalence relation on `ClosedCenterFunctorData`: a strong monoidal equivalence
`E : T₁ ≌ T₂` together with an oplax monoidal natural isomorphism `F₁^Z ⋙ Z(E) ≅ F₂^Z`. -/
@[expose]
def closedCenterFunctorRel (A B : ClosedCenterFunctorData.{vV, uV, uC} V) : Prop :=
  letI := A.catInst; letI := A.monInst; letI := A.oplaxInst
  letI := B.catInst; letI := B.monInst; letI := B.oplaxInst
  ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal)
    (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
    NatTrans.IsOplaxMonoidal α.hom

lemma closedCenterFunctorRel_equiv :
    Equivalence (closedCenterFunctorRel.{vV, uV, uC} V) where
  refl A := by
    let := A.catInst; let := A.monInst; let := A.oplaxInst
    have : NatTrans.IsOplaxMonoidal (DrinfeldCenter.mapReflIso A.Obj).hom :=
      DrinfeldCenter.map_refl_iso_isOplax A.Obj
    let α : A.centerFunctor ⋙ DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := A.Obj)) ≅
        A.centerFunctor :=
      Functor.isoWhiskerLeft A.centerFunctor (DrinfeldCenter.mapReflIso A.Obj) ≪≫
        Functor.rightUnitor A.centerFunctor
    refine ⟨CategoryTheory.Equivalence.refl, inferInstance, α, ?_⟩
    dsimp only [α, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  symm := by
    intro A B ⟨E, hE, α, hα⟩
    let := A.catInst; let := A.monInst; let := A.oplaxInst
    let := B.catInst; let := B.monInst; let := B.oplaxInst
    let := hE
    have := hα
    let : E.symm.functor.Monoidal := E.inverseMonoidal
    have : NatTrans.IsOplaxMonoidal (DrinfeldCenter.mapSymmCompIso E).hom :=
      DrinfeldCenter.map_symm_comp_iso_isOplax E
    let α' : B.centerFunctor ⋙ DrinfeldCenter.map E.symm ≅ A.centerFunctor :=
      Functor.isoWhiskerRight α.symm (DrinfeldCenter.map E.symm) ≪≫
        Functor.associator A.centerFunctor (DrinfeldCenter.map E) (DrinfeldCenter.map E.symm) ≪≫
        Functor.isoWhiskerLeft A.centerFunctor (DrinfeldCenter.mapSymmCompIso E) ≪≫
        Functor.rightUnitor A.centerFunctor
    refine ⟨E.symm, inferInstance, α', ?_⟩
    dsimp only [α', Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance
  trans := by
    intro A B C ⟨E₁, hE₁, α₁, hα₁⟩ ⟨E₂, hE₂, α₂, hα₂⟩
    let := A.catInst; let := A.monInst; let := A.oplaxInst
    let := B.catInst; let := B.monInst; let := B.oplaxInst
    let := C.catInst; let := C.monInst; let := C.oplaxInst
    let := hE₁; let := hE₂; have := hα₁; have := hα₂
    have : NatTrans.IsOplaxMonoidal (DrinfeldCenter.mapTransIso E₁ E₂).hom :=
      DrinfeldCenter.map_trans_iso_isOplax E₁ E₂
    let α : A.centerFunctor ⋙ DrinfeldCenter.map (E₁.trans E₂) ≅ C.centerFunctor :=
      Functor.isoWhiskerLeft A.centerFunctor (DrinfeldCenter.mapTransIso E₁ E₂) ≪≫
        (Functor.associator A.centerFunctor (DrinfeldCenter.map E₁)
          (DrinfeldCenter.map E₂)).symm ≪≫
        Functor.isoWhiskerRight α₁ (DrinfeldCenter.map E₂) ≪≫ α₂
    refine ⟨E₁.trans E₂, inferInstance, α, ?_⟩
    dsimp only [α, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance

/-- Setoid of strongly unital braided oplax monoidal functors `V ⥤ Z(T)` (with `T` closed and
`F^Z ⋙ forget` admitting a right adjoint) up to strong monoidal equivalence and oplax monoidal
natural isomorphism. -/
@[expose]
def closedCenterFunctorSetoid : Setoid (ClosedCenterFunctorData.{vV, uV, uC} V) where
  r := closedCenterFunctorRel V
  iseqv := closedCenterFunctorRel_equiv V

/-- Forward map on bundled data for Theorem 1.1: `C ↦ (C^V, F^Z)`. -/
@[expose]
noncomputable def closedVMonoidalToCenter (X : ClosedOplaxVMonoidalData.{vV, uV, uC} V) :
    ClosedCenterFunctorData.{vV, uV, uC} V := by
  letI := X.enrichedInst; letI := X.vMonoidalInst
  letI : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
  let adj1 := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
  exact
    { Obj := ForgetEnrichment V X.Obj
      catInst := inferInstance
      monInst := inferInstance
      closedInst := closedVMonoidalMonoidalClosed X.central.left
      centerFunctor := centerLiftFunctor X.central adj1
      oplaxInst := inferInstance
      braidedInst := inferInstance
      isIsoEta := inferInstance
      hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
        ⟨adj1.ofNatIsoLeft (centerLiftFunctorCompForget X.central adj1).symm⟩⟩ }

/-- Reverse map on bundled data for Theorem 1.1: `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def closedCenterToVMonoidal (A : ClosedCenterFunctorData.{vV, uV, uC} V) :
    ClosedOplaxVMonoidalData.{vV, uV, uC} V := by
  letI := A.catInst; letI := A.monInst; letI := A.closedInst
  letI := A.oplaxInst; letI := A.braidedInst; letI := A.isIsoEta
  letI : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
  let adj := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
  exact
    { Obj := CenterQuotient A.centerFunctor adj
      enrichedInst := inferInstance
      vMonoidalInst := inferInstance
      central := centerQuotient_isCentralClosed A.centerFunctor adj
      hasLeftAdj := ⟨centerForgetComp A.centerFunctor ⋙
        (centerQuotientForgetEquiv A.centerFunctor adj).functor,
        ⟨centerQuotientRepUnitAdj A.centerFunctor adj⟩⟩ }

/-- **Theorem 1.1** (sharp form): Equivalence classes of centrally closed oplax-tensored
`V`-monoidal categories are in bijection with equivalence classes of pairs `(T, F^Z)` where `T` is
a closed monoidal category and `F^Z : V ⥤ Z(T)` is a strongly unital braided oplax monoidal
functor whose underlying functor `V ⥤ T` admits a right adjoint. -/
noncomputable def closedVMonoidalCorrespondence :
    Quotient (closedOplaxVMonoidalSetoid.{vV, uV, uC} V) ≃
      Quotient (closedCenterFunctorSetoid.{vV, uV, uC} V) where
  toFun := Quotient.lift
    (fun X => Quotient.mk _ (closedVMonoidalToCenter V X))
    (fun X Y ⟨e⟩ => Quotient.sound <| by
      let := X.enrichedInst; let := X.vMonoidalInst
      let := Y.enrichedInst; let := Y.vMonoidalInst
      have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
      have : (repFunctor V Y.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := Y.hasLeftAdj
      let adjX := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
      let adjY := Adjunction.ofIsRightAdjoint (repFunctor V Y.Obj (VMonoidalCategory.vUnit V))
      -- Unfold `centerLiftFunctor` oplax monoidal data.
      change ∃ (E : ForgetEnrichment V X.Obj ≌ ForgetEnrichment V Y.Obj) (_ : E.functor.Monoidal)
        (α : centerLiftFunctor X.central adjX ⋙ DrinfeldCenter.map E ≅
          centerLiftFunctor Y.central adjY), NatTrans.IsOplaxMonoidal α.hom
      exact ⟨eForgetEquiv e, inferInstance,
        centerLiftEquivIso e X.central Y.central adjX adjY,
        centerLift_equiv_iso_isOplax e X.central Y.central adjX adjY⟩)
  invFun := Quotient.lift
    (fun A => Quotient.mk _ (closedCenterToVMonoidal V A))
    (fun A B ⟨E, hE, α, hα⟩ => Quotient.sound <| by
      let := A.catInst; let := A.monInst; let := A.closedInst
      let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
      let := B.catInst; let := B.monInst; let := B.closedInst
      let := B.oplaxInst; let := B.braidedInst; have := B.isIsoEta
      let := hE; have := hα
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      have : (centerForgetComp B.centerFunctor).IsLeftAdjoint := B.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let adjB := Adjunction.ofIsLeftAdjoint (centerForgetComp B.centerFunctor)
      exact ⟨centerQuotientEquiv adjA adjB E α⟩)
  left_inv := Quotient.ind fun X => Quotient.sound <| by
    let := X.enrichedInst; let := X.vMonoidalInst
    have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
    let adjX := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
    let : MonoidalClosed (ForgetEnrichment V X.Obj) :=
      closedVMonoidalMonoidalClosed X.central.left
    let FZ := centerLiftFunctor X.central adjX
    let adjFZ : centerForgetComp FZ ⊣ repFunctor V X.Obj (VMonoidalCategory.vUnit V) :=
      adjX.ofNatIsoLeft (centerLiftIsoF X.central adjX)
    have : (centerForgetComp FZ).IsLeftAdjoint := ⟨_, ⟨adjFZ⟩⟩
    let adjChosen := Adjunction.ofIsLeftAdjoint (centerForgetComp FZ)
    let eRT : VMonoidalEquivalence V X.Obj (CenterQuotient FZ adjFZ) :=
      vMonoidalRoundTripEquiv X.central adjX
    have : NatTrans.IsOplaxMonoidal (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)).hom :=
      DrinfeldCenter.map_refl_iso_isOplax (ForgetEnrichment V X.Obj)
    let αId : FZ ⋙ DrinfeldCenter.map (CategoryTheory.Equivalence.refl
        (C := ForgetEnrichment V X.Obj)) ≅ FZ :=
      Functor.isoWhiskerLeft FZ (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)) ≪≫
        Functor.rightUnitor FZ
    have : NatTrans.IsOplaxMonoidal αId.hom := by
      dsimp only [αId, Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
    let eAdj : VMonoidalEquivalence V (CenterQuotient FZ adjFZ) (CenterQuotient FZ adjChosen) :=
      centerQuotientEquiv adjFZ adjChosen CategoryTheory.Equivalence.refl αId
    exact ⟨(eRT.trans eAdj).symm⟩
  right_inv := Quotient.ind fun A => Quotient.sound <| by
    let := A.catInst; let := A.monInst; let := A.closedInst
    let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
    have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
    let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
    let hbiQ := centerQuotient_isCentralClosed A.centerFunctor adjA
    let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
    have : (repFunctor V (CenterQuotient A.centerFunctor adjA)
        (VMonoidalCategory.vUnit V)).IsRightAdjoint := ⟨_, ⟨adjQ⟩⟩
    let adjChosen := Adjunction.ofIsRightAdjoint
      (repFunctor V (CenterQuotient A.centerFunctor adjA) (VMonoidalCategory.vUnit V))
    let E := centerQuotientForgetEquiv A.centerFunctor adjA
    have : NatTrans.IsOplaxMonoidal (centerFunctorRoundTripIso A.centerFunctor adjA).hom :=
      centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA
    have : NatTrans.IsOplaxMonoidal (centerLiftAdjUniq hbiQ adjQ adjChosen).hom :=
      centerLift_adj_uniq_isOplax hbiQ adjQ adjChosen
    let αFull : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ centerLiftFunctor hbiQ adjChosen :=
      centerFunctorRoundTripIso A.centerFunctor adjA ≪≫
        centerLiftAdjUniq hbiQ adjQ adjChosen
    have hαFull : NatTrans.IsOplaxMonoidal αFull.hom := by
      dsimp only [αFull, Iso.trans_hom]; infer_instance
    exact (closedCenterFunctorRel_equiv V).symm
      ⟨E, centerQuotientForgetEquivMonoidal A.centerFunctor adjA, αFull, hαFull⟩

/-- `closedVMonoidalCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem closedVMonoidalCorrespondence_mk
    (X : ClosedOplaxVMonoidalData.{vV, uV, uC} V) :
    closedVMonoidalCorrespondence V (Quotient.mk _ X) =
      Quotient.mk _ (closedVMonoidalToCenter V X) := by
  rfl

/-- The inverse of `closedVMonoidalCorrespondence` on representatives is the reverse construction.
-/
@[simp]
theorem closedVMonoidalCorrespondence_symm_mk
    (Y : ClosedCenterFunctorData.{vV, uV, uC} V) :
    (closedVMonoidalCorrespondence V).symm (Quotient.mk _ Y) =
      Quotient.mk _ (closedCenterToVMonoidal V Y) := by
  rfl

end Theorem1_1

/-! ### Theorem 6.9: Verbatim Rigid Specialization -/

section Theorem6_9

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

/-- Bundled left-hand data for Theorem 6.9: a rigid oplax-tensored `V`-monoidal category
(i.e. `RigidCategory C^V` with `R_{1_C}` admitting a left adjoint). -/
structure RigidOplaxVMonoidalData where
  /-- Underlying type of objects. -/
  Obj : Type uC
  /-- `V`-enriched category structure. -/
  enrichedInst : EnrichedCategory V Obj
  /-- `V`-monoidal structure. -/
  vMonoidalInst : @VMonoidalCategory V _ _ _ Obj enrichedInst
  /-- Rigidity of the underlying monoidal category `C^V`. -/
  rigidInst : letI := enrichedInst; letI := vMonoidalInst; RigidCategory (ForgetEnrichment V Obj)
  /-- Existence of a left adjoint to `repFunctor V Obj 1_C`. -/
  hasLeftAdj :
    letI := enrichedInst; letI := vMonoidalInst
    (repFunctor V Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint

/-- Setoid of rigid oplax-tensored `V`-monoidal categories up to `V`-monoidal equivalence. -/
def rigidOplaxVMonoidalSetoid : Setoid (RigidOplaxVMonoidalData.{vV, uV, uC} V) where
  r X Y :=
    letI := X.enrichedInst; letI := X.vMonoidalInst
    letI := Y.enrichedInst; letI := Y.vMonoidalInst
    Nonempty (VMonoidalEquivalence V X.Obj Y.Obj)
  iseqv :=
    { refl := fun X => by
        let := X.enrichedInst; let := X.vMonoidalInst
        exact ⟨VMonoidalEquivalence.refl V X.Obj⟩
      symm := fun {X Y} ⟨e⟩ => by
        let := X.enrichedInst; let := X.vMonoidalInst
        let := Y.enrichedInst; let := Y.vMonoidalInst
        exact ⟨e.symm⟩
      trans := fun {X Y Z} ⟨e₁⟩ ⟨e₂⟩ => by
        let := X.enrichedInst; let := X.vMonoidalInst
        let := Y.enrichedInst; let := Y.vMonoidalInst
        let := Z.enrichedInst; let := Z.vMonoidalInst
        exact ⟨e₁.trans e₂⟩ }

/-- Bundled right-hand data for Theorem 6.9: a rigid monoidal category `T` together with a
strongly unital braided oplax monoidal functor `F^Z : V ⥤ Z(T)` whose underlying functor
`V ⥤ T` admits a right adjoint. -/
structure RigidCenterFunctorData where
  /-- Underlying monoidal category `T`. -/
  Obj : Type uC
  /-- Category structure on `T`. -/
  catInst : Category.{vV} Obj
  /-- Monoidal structure on `T`. -/
  monInst : @MonoidalCategory Obj catInst
  /-- Rigidity of `T`. -/
  rigidInst : @RigidCategory Obj catInst monInst
  /-- Center functor `F^Z : V ⥤ Z(T)`. -/
  centerFunctor : letI := catInst; letI := monInst; V ⥤ DrinfeldCenter Obj
  /-- Oplax monoidal structure on `F^Z`. -/
  oplaxInst : letI := catInst; letI := monInst; centerFunctor.OplaxMonoidal
  /-- Oplax braided structure on `F^Z`. -/
  braidedInst : letI := catInst; letI := monInst; letI := oplaxInst; centerFunctor.OplaxBraided
  /-- Strong unitality `IsIso (η F^Z)`. -/
  isIsoEta : letI := catInst; letI := monInst; letI := oplaxInst; IsIso (η centerFunctor)
  /-- Existence of a right adjoint to `F^Z ⋙ DrinfeldCenter.forget T`. -/
  hasRightAdj :
    letI := catInst; letI := monInst; (centerForgetComp centerFunctor).IsLeftAdjoint

/-- Forget rigidity to central closedness on `RigidOplaxVMonoidalData`. -/
def RigidOplaxVMonoidalData.toClosed (X : RigidOplaxVMonoidalData.{vV, uV, uC} V) :
    ClosedOplaxVMonoidalData.{vV, uV, uC} V :=
  letI := X.enrichedInst; letI := X.vMonoidalInst; letI := X.rigidInst
  { Obj := X.Obj
    enrichedInst := X.enrichedInst
    vMonoidalInst := X.vMonoidalInst
    central := rigid_isCentralClosedVMonoidal
    hasLeftAdj := X.hasLeftAdj }

/-- Forget rigidity to central closedness on `RigidCenterFunctorData`. -/
noncomputable def RigidCenterFunctorData.toClosed (A : RigidCenterFunctorData.{vV, uV, uC} V) :
    ClosedCenterFunctorData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst
  { Obj := A.Obj
    catInst := A.catInst
    monInst := A.monInst
    closedInst := rigidBiclosedMonoidal.toMonoidalClosed
    centerFunctor := A.centerFunctor
    oplaxInst := A.oplaxInst
    braidedInst := A.braidedInst
    isIsoEta := A.isIsoEta
    hasRightAdj := A.hasRightAdj }

/-- Setoid of strongly unital braided oplax monoidal functors `V ⥤ Z(T)` for rigid `T`. -/
def rigidCenterFunctorSetoid : Setoid (RigidCenterFunctorData.{vV, uV, uC} V) where
  r A B := closedCenterFunctorRel V (A.toClosed V) (B.toClosed V)
  iseqv :=
    { refl := fun A => (closedCenterFunctorRel_equiv V).refl (A.toClosed V)
      symm := fun h => (closedCenterFunctorRel_equiv V).symm h
      trans := fun h₁ h₂ => (closedCenterFunctorRel_equiv V).trans h₁ h₂ }

/-- Forward map on bundled rigid data for Theorem 6.9: `C ↦ (C^V, F^Z)`. -/
noncomputable def rigidVMonoidalToCenter (X : RigidOplaxVMonoidalData.{vV, uV, uC} V) :
    RigidCenterFunctorData.{vV, uV, uC} V := by
  letI := X.enrichedInst; letI := X.vMonoidalInst; letI := X.rigidInst
  letI : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
  let adj1 := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
  exact
    { Obj := ForgetEnrichment V X.Obj
      catInst := inferInstance
      monInst := inferInstance
      rigidInst := X.rigidInst
      centerFunctor := centerLiftFunctor rigid_isCentralClosedVMonoidal adj1
      oplaxInst := inferInstance
      braidedInst := inferInstance
      isIsoEta := inferInstance
      hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
        ⟨adj1.ofNatIsoLeft
          (centerLiftFunctorCompForget rigid_isCentralClosedVMonoidal adj1).symm⟩⟩ }

/-- Reverse map on bundled rigid data for Theorem 6.9: `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def rigidCenterToVMonoidal (A : RigidCenterFunctorData.{vV, uV, uC} V) :
    RigidOplaxVMonoidalData.{vV, uV, uC} V := by
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst
  letI : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
  letI := A.oplaxInst; letI := A.braidedInst; letI := A.isIsoEta
  letI : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
  let adj := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
  exact
    { Obj := CenterQuotient A.centerFunctor adj
      enrichedInst := inferInstance
      vMonoidalInst := inferInstance
      rigidInst := centerQuotientRigidCategory A.centerFunctor adj
      hasLeftAdj := ⟨centerForgetComp A.centerFunctor ⋙
        (centerQuotientForgetEquiv A.centerFunctor adj).functor,
        ⟨centerQuotientRepUnitAdj A.centerFunctor adj⟩⟩ }

/-- **Theorem 6.9** (verbatim rigid form): Equivalence classes of rigid oplax-tensored
`V`-monoidal categories are in bijection with equivalence classes of pairs `(T, F^Z)` where `T` is
a rigid monoidal category and `F^Z : V ⥤ Z(T)` is a strongly unital braided oplax monoidal
functor whose underlying functor `V ⥤ T` admits a right adjoint. -/
noncomputable def rigidVMonoidalCorrespondence :
    Quotient (rigidOplaxVMonoidalSetoid.{vV, uV, uC} V) ≃
      Quotient (rigidCenterFunctorSetoid.{vV, uV, uC} V) where
  toFun := Quotient.lift
    (fun X => Quotient.mk _ (rigidVMonoidalToCenter V X))
    (fun X Y ⟨e⟩ => Quotient.sound <| by
      let := X.enrichedInst; let := X.vMonoidalInst; let := X.rigidInst
      let := Y.enrichedInst; let := Y.vMonoidalInst; let := Y.rigidInst
      have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
      have : (repFunctor V Y.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := Y.hasLeftAdj
      let adjX := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
      let adjY := Adjunction.ofIsRightAdjoint (repFunctor V Y.Obj (VMonoidalCategory.vUnit V))
      -- Unfold `centerLiftFunctor` oplax monoidal data.
      change ∃ (E : ForgetEnrichment V X.Obj ≌ ForgetEnrichment V Y.Obj) (_ : E.functor.Monoidal)
        (α : centerLiftFunctor rigid_isCentralClosedVMonoidal adjX ⋙ DrinfeldCenter.map E ≅
          centerLiftFunctor rigid_isCentralClosedVMonoidal adjY), NatTrans.IsOplaxMonoidal α.hom
      exact ⟨eForgetEquiv e, inferInstance,
        centerLiftEquivIso e rigid_isCentralClosedVMonoidal rigid_isCentralClosedVMonoidal
          adjX adjY,
        centerLift_equiv_iso_isOplax e rigid_isCentralClosedVMonoidal rigid_isCentralClosedVMonoidal
          adjX adjY⟩)
  invFun := Quotient.lift
    (fun A => Quotient.mk _ (rigidCenterToVMonoidal V A))
    (fun A B h => Quotient.sound <| by
      let := A.catInst; let := A.monInst; let := A.rigidInst
      let := B.catInst; let := B.monInst; let := B.rigidInst
      let : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
      let : MonoidalClosed B.Obj := rigidBiclosedMonoidal.toMonoidalClosed
      let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
      let := B.oplaxInst; let := B.braidedInst; have := B.isIsoEta
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      have : (centerForgetComp B.centerFunctor).IsLeftAdjoint := B.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let adjB := Adjunction.ofIsLeftAdjoint (centerForgetComp B.centerFunctor)
      change ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal) -- unfold setoid equivalence relation
        (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
        NatTrans.IsOplaxMonoidal α.hom at h
      rcases h with ⟨E, hE, α, hα⟩
      let : E.functor.Monoidal := hE; have := hα
      -- Unfold `CenterQuotient` functor/equivalence definition.
      change Nonempty (VMonoidalEquivalence V (CenterQuotient A.centerFunctor adjA)
        (CenterQuotient B.centerFunctor adjB))
      exact ⟨centerQuotientEquiv adjA adjB E α⟩)
  left_inv := Quotient.ind fun X => Quotient.sound <| by
    let := X.enrichedInst; let := X.vMonoidalInst; let := X.rigidInst
    have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
    let adjX := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
    let hbiX : IsCentralClosedVMonoidal V X.Obj := rigid_isCentralClosedVMonoidal
    let FZ := centerLiftFunctor hbiX adjX
    let adjFZ : centerForgetComp FZ ⊣ repFunctor V X.Obj (VMonoidalCategory.vUnit V) :=
      adjX.ofNatIsoLeft (centerLiftIsoF hbiX adjX)
    have : (centerForgetComp FZ).IsLeftAdjoint := ⟨_, ⟨adjFZ⟩⟩
    let adjChosen := Adjunction.ofIsLeftAdjoint (centerForgetComp FZ)
    let eRT : @VMonoidalEquivalence V _ _ _ X.Obj _ _ (CenterQuotient FZ adjFZ)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ adjFZ)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ _ adjFZ) := by
      let : MonoidalClosed (ForgetEnrichment V X.Obj) := closedVMonoidalMonoidalClosed hbiX.left
      exact vMonoidalRoundTripEquiv hbiX adjX
    have : NatTrans.IsOplaxMonoidal (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)).hom :=
      DrinfeldCenter.map_refl_iso_isOplax (ForgetEnrichment V X.Obj)
    let αId : FZ ⋙ DrinfeldCenter.map (CategoryTheory.Equivalence.refl
        (C := ForgetEnrichment V X.Obj)) ≅ FZ :=
      Functor.isoWhiskerLeft FZ (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)) ≪≫
        Functor.rightUnitor FZ
    have : NatTrans.IsOplaxMonoidal αId.hom := by
      dsimp only [αId, Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
    let eAdj : @VMonoidalEquivalence V _ _ _ (CenterQuotient FZ adjFZ)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ adjFZ)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ _ adjFZ)
        (CenterQuotient FZ adjChosen)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ adjChosen)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ _ adjChosen) :=
      @centerQuotientEquiv V _ _ _ (ForgetEnrichment V X.Obj) _ _
        (closedVMonoidalMonoidalClosed hbiX.left) (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ FZ _ _ _ adjFZ _ adjChosen
        CategoryTheory.Equivalence.refl inferInstance αId inferInstance
    let : MonoidalClosed (ForgetEnrichment V X.Obj) := rigidBiclosedMonoidal.toMonoidalClosed
    -- Unfold `CenterQuotient` functor/equivalence definition.
    change Nonempty (VMonoidalEquivalence V (CenterQuotient FZ adjChosen) X.Obj)
    exact ⟨(@VMonoidalEquivalence.trans V _ _ _ X.Obj _ _ (CenterQuotient FZ adjFZ)
      (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
        (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ adjFZ)
      (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
        (closedVMonoidalMonoidalClosed hbiX.left) FZ _ _ _ adjFZ)
      (CenterQuotient FZ adjChosen)
      (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ adjChosen)
      (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ _ adjChosen) eRT eAdj).symm⟩
  right_inv := Quotient.ind fun A => Quotient.sound <| by
    let := A.catInst; let := A.monInst; let := A.rigidInst
    let : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
    let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
    have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
    let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
    let hbiQ := centerQuotient_isCentralClosed A.centerFunctor adjA
    let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
    let : RigidCategory (ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)) :=
      centerQuotientRigidCategory A.centerFunctor adjA
    have : (repFunctor V (CenterQuotient A.centerFunctor adjA)
        (VMonoidalCategory.vUnit V)).IsRightAdjoint := ⟨_, ⟨adjQ⟩⟩
    let adjChosen := Adjunction.ofIsRightAdjoint
      (repFunctor V (CenterQuotient A.centerFunctor adjA) (VMonoidalCategory.vUnit V))
    let E := centerQuotientForgetEquiv A.centerFunctor adjA
    have : NatTrans.IsOplaxMonoidal (centerFunctorRoundTripIso A.centerFunctor adjA).hom :=
      centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA
    have : NatTrans.IsOplaxMonoidal
        (centerLiftEquivIso (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen).hom :=
      centerLift_equiv_iso_isOplax
        (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
        hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen
    let eRefl : ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) ≌
        ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) :=
      eForgetEquiv (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
    have hStep1 : closedCenterFunctorRel V (A.toClosed V)
        { Obj := ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)
          catInst := inferInstance
          monInst := inferInstance
          closedInst := rigidBiclosedMonoidal.toMonoidalClosed
          centerFunctor := centerLiftFunctor hbiQ adjQ
          oplaxInst := inferInstance
          braidedInst := inferInstance
          isIsoEta := inferInstance
          hasRightAdj :=
            ⟨_, ⟨adjQ.ofNatIsoLeft (centerLiftFunctorCompForget hbiQ adjQ).symm⟩⟩ } :=
      ⟨E, centerQuotientForgetEquivMonoidal A.centerFunctor adjA,
        centerFunctorRoundTripIso A.centerFunctor adjA,
        centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA⟩
    have hStep2 : closedCenterFunctorRel V
        { Obj := ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)
          catInst := inferInstance
          monInst := inferInstance
          closedInst := rigidBiclosedMonoidal.toMonoidalClosed
          centerFunctor := centerLiftFunctor hbiQ adjQ
          oplaxInst := inferInstance
          braidedInst := inferInstance
          isIsoEta := inferInstance
          hasRightAdj := ⟨_, ⟨adjQ.ofNatIsoLeft (centerLiftFunctorCompForget hbiQ adjQ).symm⟩⟩ }
        ((rigidVMonoidalToCenter V (rigidCenterToVMonoidal V A)).toClosed V) := by
      dsimp only [rigidVMonoidalToCenter, rigidCenterToVMonoidal,
        RigidCenterFunctorData.toClosed]
      exact ⟨eRefl,
        inferInstanceAs
          ((eForgetEquiv (VMonoidalEquivalence.refl V
            (CenterQuotient A.centerFunctor adjA))).functor.Monoidal),
        centerLiftEquivIso (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen,
        centerLift_equiv_iso_isOplax
          (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen⟩
    exact (closedCenterFunctorRel_equiv V).symm
      ((closedCenterFunctorRel_equiv V).trans hStep1 hStep2)

/-- `rigidVMonoidalCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem rigidVMonoidalCorrespondence_mk
    (X : RigidOplaxVMonoidalData.{vV, uV, uC} V) :
    rigidVMonoidalCorrespondence V (Quotient.mk _ X) =
      Quotient.mk _ (rigidVMonoidalToCenter V X) := by
  rfl

/-- The inverse of `rigidVMonoidalCorrespondence` on representatives is the reverse construction. -/
@[simp]
theorem rigidVMonoidalCorrespondence_symm_mk
    (Y : RigidCenterFunctorData.{vV, uV, uC} V) :
    (rigidVMonoidalCorrespondence V).symm (Quotient.mk _ Y) =
      Quotient.mk _ (rigidCenterToVMonoidal V Y) := by
  rfl

end Theorem6_9

end Papers.arxiv_1809_09782
