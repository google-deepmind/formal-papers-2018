module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, Julia
   Plavnik, "Completion for braided enriched monoidal categories", arXiv:1809.09782,
   https://arxiv.org/abs/1809.09782. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_09782.ClosedVMonoidalRoundTrip

/-!
# Main Correspondence for Biclosed and Rigid `V`-Monoidal Categories (Theorems 1.1 & 6.10)

This module packages the forward/reverse constructions, functoriality, and round-trip equivalences
of Section 6 into the main classification theorems of Morrison–Penneys–Plavnik (`arXiv:1809.09782`):
- **Theorem 1.1 (`biclosedVMonoidalCorrespondence`)**: the sharp equivalence-class bijection
  between biclosed oplax-tensored `V`-monoidal categories and strongly unital braided oplax
  monoidal functors into Drinfeld centers of biclosed monoidal categories with right adjoint.
- **Theorem 6.10 (`rigidVMonoidalCorrespondence`)**: the verbatim rigid specialization of
  Theorem 1.1 (`RigidCategory C^V` and `RigidCategory T`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC uT₁ vT₁ uT₂ vT₂ uT₃ vT₃ uT₄ vT₄

/-! ### Private `IsOplaxMonoidalNatTrans` Structural Helpers -/

section OplaxNatHelpers

instance isOplaxMonoidalNatTrans_whiskerLeft'
    {C₁ : Type uT₁} [Category.{vT₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type uT₂} [Category.{vT₂} C₂] [MonoidalCategory C₂]
    {C₃ : Type uT₃} [Category.{vT₃} C₃] [MonoidalCategory C₃]
    (L : C₁ ⥤ C₂) [L.OplaxMonoidal] {G₁ G₂ : C₂ ⥤ C₃} [G₁.OplaxMonoidal] [G₂.OplaxMonoidal]
    (τ : G₁ ⟶ G₂) [IsOplaxMonoidalNatTrans τ] :
    IsOplaxMonoidalNatTrans (Functor.whiskerLeft L τ) where
  unit := by
    simp only [Functor.whiskerLeft_app, Functor.OplaxMonoidal.comp_η]
    rw [← Category.assoc, ← τ.naturality, Category.assoc, IsOplaxMonoidalNatTrans.unit (τ := τ)]
  tensor X Y := by
    simp only [Functor.whiskerLeft_app, Functor.OplaxMonoidal.comp_δ, Category.assoc]
    rw [← Category.assoc (τ.app _), ← τ.naturality, Category.assoc,
      IsOplaxMonoidalNatTrans.tensor (τ := τ)]

private instance instIsOplaxMonoidalNatTransWhiskerRight
    {C₁ : Type uT₁} [Category.{vT₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type uT₂} [Category.{vT₂} C₂] [MonoidalCategory C₂]
    {C₃ : Type uT₃} [Category.{vT₃} C₃] [MonoidalCategory C₃]
    {F₁ F₂ : C₁ ⥤ C₂} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal]
    (τ : F₁ ⟶ F₂) [IsOplaxMonoidalNatTrans τ] (R : C₂ ⥤ C₃) [R.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.whiskerRight τ R) where
  unit := by
    simp only [Functor.whiskerRight_app, Functor.OplaxMonoidal.comp_η]
    rw [← Category.assoc, ← R.map_comp, IsOplaxMonoidalNatTrans.unit (τ := τ)]
  tensor X Y := by
    simp only [Functor.whiskerRight_app, Functor.OplaxMonoidal.comp_δ, Category.assoc]
    rw [← Category.assoc (R.map _), ← R.map_comp, IsOplaxMonoidalNatTrans.tensor (τ := τ),
      R.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural]

instance isOplaxMonoidalNatTrans_rightUnitor'
    {C₁ : Type uT₁} [Category.{vT₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type uT₂} [Category.{vT₂} C₂] [MonoidalCategory C₂]
    (F : C₁ ⥤ C₂) [F.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.rightUnitor F).hom where
  unit := by simp [Functor.OplaxMonoidal.comp_η]
  tensor X Y := by simp [Functor.OplaxMonoidal.comp_δ]

private instance isOplaxMonoidalNatTrans_associator
    {C₁ : Type uT₁} [Category.{vT₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type uT₂} [Category.{vT₂} C₂] [MonoidalCategory C₂]
    {C₃ : Type uT₃} [Category.{vT₃} C₃] [MonoidalCategory C₃]
    {C₄ : Type uT₄} [Category.{vT₄} C₄] [MonoidalCategory C₄]
    (F : C₁ ⥤ C₂) [F.OplaxMonoidal] (G : C₂ ⥤ C₃) [G.OplaxMonoidal]
    (H : C₃ ⥤ C₄) [H.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.associator F G H).hom where
  unit := by simp [Functor.OplaxMonoidal.comp_η]
  tensor X Y := by simp [Functor.OplaxMonoidal.comp_δ]

private instance instIsOplaxMonoidalNatTransAssociatorInv
    {C₁ : Type uT₁} [Category.{vT₁} C₁] [MonoidalCategory C₁]
    {C₂ : Type uT₂} [Category.{vT₂} C₂] [MonoidalCategory C₂]
    {C₃ : Type uT₃} [Category.{vT₃} C₃] [MonoidalCategory C₃]
    {C₄ : Type uT₄} [Category.{vT₄} C₄] [MonoidalCategory C₄]
    (F : C₁ ⥤ C₂) [F.OplaxMonoidal] (G : C₂ ⥤ C₃) [G.OplaxMonoidal]
    (H : C₃ ⥤ C₄) [H.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.associator F G H).inv :=
  isOplaxMonoidalNatTrans_inv (Functor.associator F G H)

end OplaxNatHelpers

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
    letI : BiclosedMonoidal T := rigidBiclosedMonoidal
    RigidCategory (ForgetEnrichment V (CenterQuotient FZ adj)) := by
  letI : BiclosedMonoidal T := rigidBiclosedMonoidal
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

/-! ### Theorem 1.1: Bijection for Biclosed `V`-Monoidal Categories -/

section Theorem1_1

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

/-- Bundled left-hand data for Theorem 1.1: a biclosed oplax-tensored `V`-monoidal category
(equivalently, by Lemma 6.8, a biclosed `V`-monoidal category where `R_{1_C}` admits a left
adjoint). -/
structure BiclosedOplaxVMonoidalData where
  /-- Underlying type of objects. -/
  Obj : Type uC
  /-- `V`-enriched category structure. -/
  enrichedInst : EnrichedCategory V Obj
  /-- `V`-monoidal structure. -/
  vMonoidalInst : @VMonoidalCategory V _ _ _ Obj enrichedInst
  /-- Biclosedness (`IsBiclosedVMonoidal V Obj`). -/
  biclosed : @IsBiclosedVMonoidal V _ _ _ Obj enrichedInst vMonoidalInst
  /-- Existence of a left adjoint to `repFunctor V Obj 1_C` (equivalently `IsOplaxTensored`). -/
  hasLeftAdj :
    @CategoryTheory.Functor.IsRightAdjoint _ _ _ _
      (@repFunctor V _ _ Obj enrichedInst (@VMonoidalCategory.vUnit V _ _ _ Obj enrichedInst
        vMonoidalInst))

/-- Equivalence relation on `BiclosedOplaxVMonoidalData`: existence of a `V`-monoidal
equivalence `C₁ ≃_V C₂`. -/
def biclosedOplaxVMonoidalRel (X Y : BiclosedOplaxVMonoidalData.{vV, uV, uC} V) : Prop :=
  letI := X.enrichedInst; letI := X.vMonoidalInst
  letI := Y.enrichedInst; letI := Y.vMonoidalInst
  Nonempty (VMonoidalEquivalence V X.Obj Y.Obj)

/-- Setoid of biclosed oplax-tensored `V`-monoidal categories up to `V`-monoidal equivalence. -/
def biclosedOplaxVMonoidalSetoid : Setoid (BiclosedOplaxVMonoidalData.{vV, uV, uC} V) where
  r := biclosedOplaxVMonoidalRel V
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

/-- Bundled right-hand data for Theorem 1.1: a biclosed monoidal category `T` together with a
strongly unital braided oplax monoidal functor `F^Z : V ⥤ Z(T)` whose underlying functor
`F^Z ⋙ forget : V ⥤ T` admits a right adjoint. -/
structure BiclosedCenterFunctorData where
  /-- Underlying monoidal category `T`. -/
  Obj : Type uC
  /-- Category structure on `T`. -/
  catInst : Category.{vV} Obj
  /-- Monoidal structure on `T`. -/
  monInst : @MonoidalCategory Obj catInst
  /-- Biclosed monoidal structure on `T`. -/
  biclosedInst : @BiclosedMonoidal Obj catInst monInst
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

/-- Equivalence relation on `BiclosedCenterFunctorData`: a strong monoidal equivalence
`E : T₁ ≌ T₂` together with an oplax monoidal natural isomorphism `F₁^Z ⋙ Z(E) ≅ F₂^Z`. -/
@[expose]
def biclosedCenterFunctorRel (A B : BiclosedCenterFunctorData.{vV, uV, uC} V) : Prop :=
  letI := A.catInst; letI := A.monInst; letI := A.oplaxInst
  letI := B.catInst; letI := B.monInst; letI := B.oplaxInst
  ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal)
    (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
    IsOplaxMonoidalNatTrans α.hom

lemma biclosedCenterFunctorRel_equiv :
    Equivalence (biclosedCenterFunctorRel.{vV, uV, uC} V) where
  refl A := by
    let := A.catInst; let := A.monInst; let := A.oplaxInst
    have : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapReflIso A.Obj).hom :=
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
    have : IsOplaxMonoidalNatTrans α.inv := isOplaxMonoidalNatTrans_inv α
    have : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapSymmCompIso E).hom :=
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
    have : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapTransIso E₁ E₂).hom :=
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

/-- Setoid of strongly unital braided oplax monoidal functors `V ⥤ Z(T)` (with `T` biclosed and
`F^Z ⋙ forget` admitting a right adjoint) up to strong monoidal equivalence and oplax monoidal
natural isomorphism. -/
@[expose]
def biclosedCenterFunctorSetoid : Setoid (BiclosedCenterFunctorData.{vV, uV, uC} V) where
  r := biclosedCenterFunctorRel V
  iseqv := biclosedCenterFunctorRel_equiv V

/-- Forward map on bundled data for Theorem 1.1: `C ↦ (C^V, F^Z)`. -/
noncomputable def biclosedVMonoidalToCenter (X : BiclosedOplaxVMonoidalData.{vV, uV, uC} V) :
    BiclosedCenterFunctorData.{vV, uV, uC} V := by
  letI := X.enrichedInst; letI := X.vMonoidalInst
  letI : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
  let adj1 := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
  exact
    { Obj := ForgetEnrichment V X.Obj
      catInst := inferInstance
      monInst := inferInstance
      biclosedInst := biclosedVMonoidalBiclosedMonoidal X.biclosed
      centerFunctor := centerLiftFunctor X.biclosed adj1
      oplaxInst := inferInstance
      braidedInst := inferInstance
      isIsoEta := inferInstance
      hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
        ⟨adj1.ofNatIsoLeft (centerLiftFunctorCompForget X.biclosed adj1).symm⟩⟩ }

/-- Reverse map on bundled data for Theorem 1.1: `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def biclosedCenterToVMonoidal (A : BiclosedCenterFunctorData.{vV, uV, uC} V) :
    BiclosedOplaxVMonoidalData.{vV, uV, uC} V := by
  letI := A.catInst; letI := A.monInst; letI := A.biclosedInst
  letI := A.oplaxInst; letI := A.braidedInst; letI := A.isIsoEta
  letI : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
  let adj := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
  exact
    { Obj := CenterQuotient A.centerFunctor adj
      enrichedInst := inferInstance
      vMonoidalInst := inferInstance
      biclosed := centerQuotient_isBiclosedVMonoidal A.centerFunctor adj
      hasLeftAdj := ⟨centerForgetComp A.centerFunctor ⋙
        (centerQuotientForgetEquiv A.centerFunctor adj).functor,
        ⟨centerQuotientRepUnitAdj A.centerFunctor adj⟩⟩ }

/-- **Theorem 1.1** (sharp biclosed form): Equivalence classes of biclosed oplax-tensored
`V`-monoidal categories are in bijection with equivalence classes of pairs `(T, F^Z)` where `T` is
a biclosed monoidal category and `F^Z : V ⥤ Z(T)` is a strongly unital braided oplax monoidal
functor whose underlying functor `V ⥤ T` admits a right adjoint. -/
noncomputable def biclosedVMonoidalCorrespondence :
    Quotient (biclosedOplaxVMonoidalSetoid.{vV, uV, uC} V) ≃
      Quotient (biclosedCenterFunctorSetoid.{vV, uV, uC} V) where
  toFun := Quotient.lift
    (fun X => Quotient.mk _ (biclosedVMonoidalToCenter V X))
    (fun X Y ⟨e⟩ => Quotient.sound <| by
      let := X.enrichedInst; let := X.vMonoidalInst
      let := Y.enrichedInst; let := Y.vMonoidalInst
      have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := X.hasLeftAdj
      have : (repFunctor V Y.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := Y.hasLeftAdj
      let adjX := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
      let adjY := Adjunction.ofIsRightAdjoint (repFunctor V Y.Obj (VMonoidalCategory.vUnit V))
      -- Unfold `centerLiftFunctor` oplax monoidal data.
      change ∃ (E : ForgetEnrichment V X.Obj ≌ ForgetEnrichment V Y.Obj) (_ : E.functor.Monoidal)
        (α : centerLiftFunctor X.biclosed adjX ⋙ DrinfeldCenter.map E ≅
          centerLiftFunctor Y.biclosed adjY), IsOplaxMonoidalNatTrans α.hom
      exact ⟨eForgetEquiv e, inferInstance,
        centerLiftEquivIso e X.biclosed Y.biclosed adjX adjY,
        centerLift_equiv_iso_isOplax e X.biclosed Y.biclosed adjX adjY⟩)
  invFun := Quotient.lift
    (fun A => Quotient.mk _ (biclosedCenterToVMonoidal V A))
    (fun A B ⟨E, hE, α, hα⟩ => Quotient.sound <| by
      let := A.catInst; let := A.monInst; let := A.biclosedInst
      let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
      let := B.catInst; let := B.monInst; let := B.biclosedInst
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
    let : BiclosedMonoidal (ForgetEnrichment V X.Obj) :=
      biclosedVMonoidalBiclosedMonoidal X.biclosed
    let FZ := centerLiftFunctor X.biclosed adjX
    let adjFZ : centerForgetComp FZ ⊣ repFunctor V X.Obj (VMonoidalCategory.vUnit V) :=
      adjX.ofNatIsoLeft (centerLiftIsoF X.biclosed adjX)
    have : (centerForgetComp FZ).IsLeftAdjoint := ⟨_, ⟨adjFZ⟩⟩
    let adjChosen := Adjunction.ofIsLeftAdjoint (centerForgetComp FZ)
    let eRT : VMonoidalEquivalence V X.Obj (CenterQuotient FZ adjFZ) :=
      vMonoidalRoundTripEquiv X.biclosed adjX
    have : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)).hom :=
      DrinfeldCenter.map_refl_iso_isOplax (ForgetEnrichment V X.Obj)
    let αId : FZ ⋙ DrinfeldCenter.map (CategoryTheory.Equivalence.refl
        (C := ForgetEnrichment V X.Obj)) ≅ FZ :=
      Functor.isoWhiskerLeft FZ (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)) ≪≫
        Functor.rightUnitor FZ
    have : IsOplaxMonoidalNatTrans αId.hom := by
      dsimp only [αId, Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
    let eAdj : VMonoidalEquivalence V (CenterQuotient FZ adjFZ) (CenterQuotient FZ adjChosen) :=
      centerQuotientEquiv adjFZ adjChosen CategoryTheory.Equivalence.refl αId
    exact ⟨(eRT.trans eAdj).symm⟩
  right_inv := Quotient.ind fun A => Quotient.sound <| by
    let := A.catInst; let := A.monInst; let := A.biclosedInst
    let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
    have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
    let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
    let hbiQ := centerQuotient_isBiclosedVMonoidal A.centerFunctor adjA
    let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
    have : (repFunctor V (CenterQuotient A.centerFunctor adjA)
        (VMonoidalCategory.vUnit V)).IsRightAdjoint := ⟨_, ⟨adjQ⟩⟩
    let adjChosen := Adjunction.ofIsRightAdjoint
      (repFunctor V (CenterQuotient A.centerFunctor adjA) (VMonoidalCategory.vUnit V))
    let E := centerQuotientForgetEquiv A.centerFunctor adjA
    have : IsOplaxMonoidalNatTrans (centerFunctorRoundTripIso A.centerFunctor adjA).hom :=
      centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA
    have : IsOplaxMonoidalNatTrans (centerLiftAdjUniq hbiQ adjQ adjChosen).hom :=
      centerLift_adj_uniq_isOplax hbiQ adjQ adjChosen
    let αFull : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ centerLiftFunctor hbiQ adjChosen :=
      centerFunctorRoundTripIso A.centerFunctor adjA ≪≫
        centerLiftAdjUniq hbiQ adjQ adjChosen
    have hαFull : IsOplaxMonoidalNatTrans αFull.hom := by
      dsimp only [αFull, Iso.trans_hom]; infer_instance
    exact (biclosedCenterFunctorRel_equiv V).symm
      ⟨E, centerQuotientForgetEquivMonoidal A.centerFunctor adjA, αFull, hαFull⟩

end Theorem1_1

/-! ### Theorem 6.10: Verbatim Rigid Specialization -/

section Theorem6_10

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

/-- Bundled left-hand data for Theorem 6.10: a rigid oplax-tensored `V`-monoidal category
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

/-- Bundled right-hand data for Theorem 6.10: a rigid monoidal category `T` together with a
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

/-- Forget rigidity to biclosedness on `RigidOplaxVMonoidalData`. -/
def RigidOplaxVMonoidalData.toBiclosed (X : RigidOplaxVMonoidalData.{vV, uV, uC} V) :
    BiclosedOplaxVMonoidalData.{vV, uV, uC} V :=
  letI := X.enrichedInst; letI := X.vMonoidalInst; letI := X.rigidInst
  { Obj := X.Obj
    enrichedInst := X.enrichedInst
    vMonoidalInst := X.vMonoidalInst
    biclosed := rigid_isBiclosedVMonoidal
    hasLeftAdj := X.hasLeftAdj }

/-- Forget rigidity to biclosedness on `RigidCenterFunctorData`. -/
noncomputable def RigidCenterFunctorData.toBiclosed (A : RigidCenterFunctorData.{vV, uV, uC} V) :
    BiclosedCenterFunctorData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst
  { Obj := A.Obj
    catInst := A.catInst
    monInst := A.monInst
    biclosedInst := rigidBiclosedMonoidal
    centerFunctor := A.centerFunctor
    oplaxInst := A.oplaxInst
    braidedInst := A.braidedInst
    isIsoEta := A.isIsoEta
    hasRightAdj := A.hasRightAdj }

/-- Setoid of strongly unital braided oplax monoidal functors `V ⥤ Z(T)` for rigid `T`. -/
def rigidCenterFunctorSetoid : Setoid (RigidCenterFunctorData.{vV, uV, uC} V) where
  r A B := biclosedCenterFunctorRel V (A.toBiclosed V) (B.toBiclosed V)
  iseqv :=
    { refl := fun A => (biclosedCenterFunctorRel_equiv V).refl (A.toBiclosed V)
      symm := fun h => (biclosedCenterFunctorRel_equiv V).symm h
      trans := fun h₁ h₂ => (biclosedCenterFunctorRel_equiv V).trans h₁ h₂ }

/-- Forward map on bundled rigid data for Theorem 6.10: `C ↦ (C^V, F^Z)`. -/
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
      centerFunctor := centerLiftFunctor rigid_isBiclosedVMonoidal adj1
      oplaxInst := inferInstance
      braidedInst := inferInstance
      isIsoEta := inferInstance
      hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
        ⟨adj1.ofNatIsoLeft (centerLiftFunctorCompForget rigid_isBiclosedVMonoidal adj1).symm⟩⟩ }

/-- Reverse map on bundled rigid data for Theorem 6.10: `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def rigidCenterToVMonoidal (A : RigidCenterFunctorData.{vV, uV, uC} V) :
    RigidOplaxVMonoidalData.{vV, uV, uC} V := by
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst
  letI : BiclosedMonoidal A.Obj := rigidBiclosedMonoidal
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

/-- **Theorem 6.10** (verbatim rigid form): Equivalence classes of rigid oplax-tensored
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
        (α : centerLiftFunctor rigid_isBiclosedVMonoidal adjX ⋙ DrinfeldCenter.map E ≅
          centerLiftFunctor rigid_isBiclosedVMonoidal adjY), IsOplaxMonoidalNatTrans α.hom
      exact ⟨eForgetEquiv e, inferInstance,
        centerLiftEquivIso e rigid_isBiclosedVMonoidal rigid_isBiclosedVMonoidal adjX adjY,
        centerLift_equiv_iso_isOplax e rigid_isBiclosedVMonoidal rigid_isBiclosedVMonoidal
          adjX adjY⟩)
  invFun := Quotient.lift
    (fun A => Quotient.mk _ (rigidCenterToVMonoidal V A))
    (fun A B h => Quotient.sound <| by
      let := A.catInst; let := A.monInst; let := A.rigidInst
      let := B.catInst; let := B.monInst; let := B.rigidInst
      let : BiclosedMonoidal A.Obj := rigidBiclosedMonoidal
      let : BiclosedMonoidal B.Obj := rigidBiclosedMonoidal
      let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
      let := B.oplaxInst; let := B.braidedInst; have := B.isIsoEta
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      have : (centerForgetComp B.centerFunctor).IsLeftAdjoint := B.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let adjB := Adjunction.ofIsLeftAdjoint (centerForgetComp B.centerFunctor)
      change ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal) -- unfold setoid equivalence relation
        (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
        IsOplaxMonoidalNatTrans α.hom at h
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
    let hbiX : IsBiclosedVMonoidal V X.Obj := rigid_isBiclosedVMonoidal
    let FZ := centerLiftFunctor hbiX adjX
    let adjFZ : centerForgetComp FZ ⊣ repFunctor V X.Obj (VMonoidalCategory.vUnit V) :=
      adjX.ofNatIsoLeft (centerLiftIsoF hbiX adjX)
    have : (centerForgetComp FZ).IsLeftAdjoint := ⟨_, ⟨adjFZ⟩⟩
    let adjChosen := Adjunction.ofIsLeftAdjoint (centerForgetComp FZ)
    let eRT : @VMonoidalEquivalence V _ _ _ X.Obj _ _ (CenterQuotient FZ adjFZ)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ adjFZ)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ _ adjFZ) := by
      let : BiclosedMonoidal (ForgetEnrichment V X.Obj) := biclosedVMonoidalBiclosedMonoidal hbiX
      exact vMonoidalRoundTripEquiv hbiX adjX
    have : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)).hom :=
      DrinfeldCenter.map_refl_iso_isOplax (ForgetEnrichment V X.Obj)
    let αId : FZ ⋙ DrinfeldCenter.map (CategoryTheory.Equivalence.refl
        (C := ForgetEnrichment V X.Obj)) ≅ FZ :=
      Functor.isoWhiskerLeft FZ (DrinfeldCenter.mapReflIso (ForgetEnrichment V X.Obj)) ≪≫
        Functor.rightUnitor FZ
    have : IsOplaxMonoidalNatTrans αId.hom := by
      dsimp only [αId, Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
    let eAdj : @VMonoidalEquivalence V _ _ _ (CenterQuotient FZ adjFZ)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ adjFZ)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ _ adjFZ)
        (CenterQuotient FZ adjChosen)
        (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
          rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ adjChosen)
        (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
          rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ _ adjChosen) :=
      @centerQuotientEquiv V _ _ _ (ForgetEnrichment V X.Obj) _ _
        (biclosedVMonoidalBiclosedMonoidal hbiX) (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal FZ _ _ FZ _ _ _ adjFZ _ adjChosen
        CategoryTheory.Equivalence.refl inferInstance αId inferInstance
    let : BiclosedMonoidal (ForgetEnrichment V X.Obj) := rigidBiclosedMonoidal
    -- Unfold `CenterQuotient` functor/equivalence definition.
    change Nonempty (VMonoidalEquivalence V (CenterQuotient FZ adjChosen) X.Obj)
    exact ⟨(@VMonoidalEquivalence.trans V _ _ _ X.Obj _ _ (CenterQuotient FZ adjFZ)
      (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
        (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ adjFZ)
      (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
        (biclosedVMonoidalBiclosedMonoidal hbiX).toMonoidalClosed FZ _ _ _ adjFZ)
      (CenterQuotient FZ adjChosen)
      (@centerQuotientEnriched V _ _ (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ adjChosen)
      (@centerQuotientVMonoidal V _ _ _ (ForgetEnrichment V X.Obj) _ _
        rigidBiclosedMonoidal.toMonoidalClosed FZ _ _ _ adjChosen) eRT eAdj).symm⟩
  right_inv := Quotient.ind fun A => Quotient.sound <| by
    let := A.catInst; let := A.monInst; let := A.rigidInst
    let : BiclosedMonoidal A.Obj := rigidBiclosedMonoidal
    let := A.oplaxInst; let := A.braidedInst; have := A.isIsoEta
    have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
    let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
    let hbiQ := centerQuotient_isBiclosedVMonoidal A.centerFunctor adjA
    let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
    let : RigidCategory (ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)) :=
      centerQuotientRigidCategory A.centerFunctor adjA
    have : (repFunctor V (CenterQuotient A.centerFunctor adjA)
        (VMonoidalCategory.vUnit V)).IsRightAdjoint := ⟨_, ⟨adjQ⟩⟩
    let adjChosen := Adjunction.ofIsRightAdjoint
      (repFunctor V (CenterQuotient A.centerFunctor adjA) (VMonoidalCategory.vUnit V))
    let E := centerQuotientForgetEquiv A.centerFunctor adjA
    have : IsOplaxMonoidalNatTrans (centerFunctorRoundTripIso A.centerFunctor adjA).hom :=
      centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA
    have : IsOplaxMonoidalNatTrans
        (centerLiftEquivIso (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isBiclosedVMonoidal adjQ adjChosen).hom :=
      centerLift_equiv_iso_isOplax
        (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
        hbiQ rigid_isBiclosedVMonoidal adjQ adjChosen
    let eRefl : ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) ≌
        ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) :=
      eForgetEquiv (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
    have hStep1 : biclosedCenterFunctorRel V (A.toBiclosed V)
        { Obj := ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)
          catInst := inferInstance
          monInst := inferInstance
          biclosedInst := rigidBiclosedMonoidal
          centerFunctor := centerLiftFunctor hbiQ adjQ
          oplaxInst := inferInstance
          braidedInst := inferInstance
          isIsoEta := inferInstance
          hasRightAdj :=
            ⟨_, ⟨adjQ.ofNatIsoLeft (centerLiftFunctorCompForget hbiQ adjQ).symm⟩⟩ } :=
      ⟨E, centerQuotientForgetEquivMonoidal A.centerFunctor adjA,
        centerFunctorRoundTripIso A.centerFunctor adjA,
        centerFunctor_roundTrip_iso_isOplax A.centerFunctor adjA⟩
    have hStep2 : biclosedCenterFunctorRel V
        { Obj := ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)
          catInst := inferInstance
          monInst := inferInstance
          biclosedInst := rigidBiclosedMonoidal
          centerFunctor := centerLiftFunctor hbiQ adjQ
          oplaxInst := inferInstance
          braidedInst := inferInstance
          isIsoEta := inferInstance
          hasRightAdj := ⟨_, ⟨adjQ.ofNatIsoLeft (centerLiftFunctorCompForget hbiQ adjQ).symm⟩⟩ }
        ((rigidVMonoidalToCenter V (rigidCenterToVMonoidal V A)).toBiclosed V) := by
      dsimp only [rigidVMonoidalToCenter, rigidCenterToVMonoidal,
        RigidCenterFunctorData.toBiclosed]
      exact ⟨eRefl,
        inferInstanceAs
          ((eForgetEquiv (VMonoidalEquivalence.refl V
            (CenterQuotient A.centerFunctor adjA))).functor.Monoidal),
        centerLiftEquivIso (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isBiclosedVMonoidal adjQ adjChosen,
        centerLift_equiv_iso_isOplax
          (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
          hbiQ rigid_isBiclosedVMonoidal adjQ adjChosen⟩
    exact (biclosedCenterFunctorRel_equiv V).symm
      ((biclosedCenterFunctorRel_equiv V).trans hStep1 hStep2)

end Theorem6_10

end Papers.arxiv_1809_09782
