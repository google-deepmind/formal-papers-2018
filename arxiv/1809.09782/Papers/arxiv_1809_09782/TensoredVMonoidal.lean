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

public import Papers.arxiv_1809_09782.TensoredVMonoidalBase

/-!
# Theorem 1.2: Classification of Tensored Centrally Closed and Rigid `V`-Monoidal Categories

This module completes Section 7 of Morrison–Penneys–Plavnik (`arXiv:1809.09782`), assuming `V` is
a braided closed monoidal category:

1. **Converse direction (`centerQuotient_isTensored_of_monoidal`)**: If `T` is closed monoidal
   and `F^Z : V ⥤ Z(T)` is braided strong monoidal whose underlying functor `V ⥤ T` admits a right
   adjoint, then `CenterOplaxMod F^Z` is a strong right `V`-module and `T // F^Z` is tensored.
2. **Theorem 1.2 (`tensoredClosedVMonoidalCorrespondence` &
   `tensoredRigidVMonoidalCorrespondence`)**: Restriction of Theorem 1.1 / 6.9 to equivalence
   classes of tensored centrally closed (resp. rigid) `V`-monoidal categories ↔ equivalence classes
   of pairs `(T, F^Z)` where `T` is closed (resp. rigid) monoidal and `F^Z : V ⥤ Z(T)` is braided
   strong monoidal with `F^Z ⋙ forget` admitting a right adjoint.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC uD uT

/-! ### Part 1: Strong Center Functors to Tensored `V`-Monoidal Categories -/

section CenterQuotientTensored

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]

/-- Converse step of Theorem 1.2: if `FZ : V ⥤ Z(T)` is braided strong monoidal and
`FZ ⋙ forget ⊣ R`, then `CenterOplaxMod FZ` is a strong right `V`-module and
`CenterQuotient FZ adj` is a tensored centrally closed `V`-monoidal category. -/
lemma centerQuotient_isTensored_of_monoidal {T : Type uT} [Category.{vV} T] [MonoidalCategory T]
    [MonoidalClosed T] (FZ : V ⥤ DrinfeldCenter T) [FZ.Braided]
    {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R) :
    IsTensored V (CenterQuotient FZ adj) := by
  have : OplaxRightModule.IsStrong V (CenterOplaxMod FZ) :=
    { isIso_oplaxUnit := fun _ => inferInstance
      isIso_oplaxAssoc := fun m u v => by
        change IsIso ((CenterOplaxMod.to FZ m ◁ cDelta FZ u v) ≫ -- unfold oplax-module action
          (α_ (CenterOplaxMod.to FZ m) ((centerForgetComp FZ).obj u)
            ((centerForgetComp FZ).obj v)).inv)
        have : IsIso (cDelta FZ u v) :=
          inferInstanceAs (IsIso ((DrinfeldCenter.forget T).map (δ FZ u v)))
        infer_instance }
  exact enrichedOfOplax_isTensored_of_isStrong (qRightAdj FZ R) (qAdjL FZ adj)

end CenterQuotientTensored

/-! ### Part 2: Theorem 1.2 — Classification of Tensored Centrally Closed & Rigid `V`-Monoidal
Categories -/

section Theorem1_2

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]

/-- Bundled left-hand data for Theorem 1.2 (centrally closed form): a tensored centrally closed
`V`-monoidal category. -/
structure TensoredClosedVMonoidalData where
  /-- Underlying type of objects. -/
  Obj : Type uC
  /-- `V`-enriched category structure. -/
  enrichedInst : EnrichedCategory V Obj
  /-- `V`-monoidal structure. -/
  vMonoidalInst : @VMonoidalCategory V _ _ _ Obj enrichedInst
  /-- Closedness of `C` with invertible canonical half-braidings. -/
  central : @IsCentralClosedVMonoidal V _ _ _ Obj enrichedInst vMonoidalInst
  /-- Tensoredness of `C` (every `R^a` admits a left `V`-adjoint). -/
  isTensored : @IsTensored V _ _ _ Obj enrichedInst

/-- Setoid of tensored centrally closed `V`-monoidal categories up to `V`-monoidal equivalence. -/
@[expose]
def tensoredClosedVMonoidalSetoid : Setoid (TensoredClosedVMonoidalData.{vV, uV, uC} V) where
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

/-- Bundled right-hand data for Theorem 1.2 (centrally closed form): a closed monoidal category `T`
together with a braided strong monoidal functor `F^Z : V ⥤ Z(T)` whose underlying functor
`F^Z ⋙ forget : V ⥤ T` admits a right adjoint. -/
structure StrongClosedCenterFunctorData where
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
  /-- Braided strong monoidal structure on `F^Z`. -/
  braidedInst : letI := catInst; letI := monInst; centerFunctor.Braided
  /-- Existence of a right adjoint to `F^Z ⋙ DrinfeldCenter.forget T`. -/
  hasRightAdj :
    letI := catInst; letI := monInst; (centerForgetComp centerFunctor).IsLeftAdjoint

/-- Forget strong monoidal to strongly unital oplax monoidal on
`StrongClosedCenterFunctorData`. -/
@[expose]
def StrongClosedCenterFunctorData.toOplax
    (A : StrongClosedCenterFunctorData.{vV, uV, uC} V) :
    ClosedCenterFunctorData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.closedInst; letI := A.braidedInst
  { Obj := A.Obj
    catInst := A.catInst
    monInst := A.monInst
    closedInst := A.closedInst
    centerFunctor := A.centerFunctor
    oplaxInst := inferInstance
    braidedInst := inferInstance
    isIsoEta := inferInstance
    hasRightAdj := A.hasRightAdj }

/-- Equivalence relation on `StrongClosedCenterFunctorData`: a strong monoidal equivalence
`E : T₁ ≌ T₂` together with a monoidal natural isomorphism `F₁^Z ⋙ Z(E) ≅ F₂^Z`. -/
@[expose]
def strongClosedCenterFunctorRel (A B : StrongClosedCenterFunctorData.{vV, uV, uC} V) : Prop :=
  letI := A.catInst; letI := A.monInst; letI := A.braidedInst
  letI := B.catInst; letI := B.monInst; letI := B.braidedInst
  ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal)
    (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
    NatTrans.IsMonoidal α.hom

omit [MonoidalClosed V] in
/-- Equivalence of strong-monoidal and oplax-monoidal center-functor relations on strong data. -/
lemma strongClosedCenterFunctorRel_iff_oplax
    (A B : StrongClosedCenterFunctorData.{vV, uV, uC} V) :
    strongClosedCenterFunctorRel V A B ↔
      closedCenterFunctorRel V (A.toOplax V) (B.toOplax V) := by
  let := A.catInst; let := A.monInst; let := A.braidedInst
  let := B.catInst; let := B.monInst; let := B.braidedInst
  dsimp only [strongClosedCenterFunctorRel, closedCenterFunctorRel,
    StrongClosedCenterFunctorData.toOplax]
  constructor
  · rintro ⟨E, hE, α, hα⟩
    let := hE
    exact ⟨E, hE, α, (NatTrans.isOplaxMonoidal_iff_isMonoidal α.hom).mpr hα⟩
  · rintro ⟨E, hE, α, hα⟩
    let := hE
    exact ⟨E, hE, α, (NatTrans.isOplaxMonoidal_iff_isMonoidal α.hom).mp hα⟩

/-- Setoid of braided strong monoidal functors `V ⥤ Z(T)` (with `T` closed and `F^Z ⋙ forget`
admitting a right adjoint) up to strong monoidal equivalence and monoidal natural isomorphism. -/
@[expose]
def strongClosedCenterFunctorSetoid :
    Setoid (StrongClosedCenterFunctorData.{vV, uV, uC} V) where
  r := strongClosedCenterFunctorRel V
  iseqv :=
    { refl := fun A => (strongClosedCenterFunctorRel_iff_oplax V A A).mpr
        ((closedCenterFunctorSetoid V).iseqv.refl (A.toOplax V))
      symm := fun {A B} h => (strongClosedCenterFunctorRel_iff_oplax V B A).mpr
        ((closedCenterFunctorSetoid V).iseqv.symm
          ((strongClosedCenterFunctorRel_iff_oplax V A B).mp h))
      trans := fun {A B C} h₁ h₂ => (strongClosedCenterFunctorRel_iff_oplax V A C).mpr
        ((closedCenterFunctorSetoid V).iseqv.trans
          ((strongClosedCenterFunctorRel_iff_oplax V A B).mp h₁)
          ((strongClosedCenterFunctorRel_iff_oplax V B C).mp h₂)) }

/-- Forward map on bundled data for Theorem 1.2 (centrally closed): `C ↦ (C^V, F^Z)`. -/
noncomputable def tensoredClosedToCenter (X : TensoredClosedVMonoidalData.{vV, uV, uC} V) :
    StrongClosedCenterFunctorData.{vV, uV, uC} V :=
  letI := X.enrichedInst; letI := X.vMonoidalInst
  let vadj := Classical.choice (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
  let adj1 := underlyingAdjOfVRepVAdj vadj
  { Obj := ForgetEnrichment V X.Obj
    catInst := inferInstance
    monInst := inferInstance
    closedInst := closedVMonoidalMonoidalClosed X.central.left
    centerFunctor := centerLiftFunctor X.central adj1
    braidedInst := centerLiftFunctorBraidedOfLeftVAdj X.central vadj
    hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
      ⟨adj1.ofNatIsoLeft (centerLiftFunctorCompForget X.central adj1).symm⟩⟩ }

/-- Reverse map on bundled data for Theorem 1.2 (centrally closed): `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def strongClosedCenterToVMonoidal
    (A : StrongClosedCenterFunctorData.{vV, uV, uC} V) :
    TensoredClosedVMonoidalData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.closedInst; letI := A.braidedInst
  letI : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
  let adj := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
  { Obj := CenterQuotient A.centerFunctor adj
    enrichedInst := inferInstance
    vMonoidalInst := inferInstance
    central := centerQuotient_isCentralClosed A.centerFunctor adj
    isTensored := centerQuotient_isTensored_of_monoidal A.centerFunctor adj }

/-- **Theorem 1.2** (sharp form): For a braided closed monoidal category `V`, equivalence
classes of tensored centrally closed `V`-monoidal categories are in bijection with equivalence
classes of pairs `(T, F^Z)` where `T` is a closed monoidal category and `F^Z : V ⥤ Z(T)` is a
braided strong monoidal functor whose underlying functor `V ⥤ T` admits a right adjoint. -/
noncomputable def tensoredClosedVMonoidalCorrespondence :
    Quotient (tensoredClosedVMonoidalSetoid.{vV, uV, uC} V) ≃
      Quotient (strongClosedCenterFunctorSetoid.{vV, uV, uC} V) where
  toFun := Quotient.lift
    (fun X => Quotient.mk _ (tensoredClosedToCenter V X))
    (fun X Y ⟨e⟩ => Quotient.sound <| (strongClosedCenterFunctorRel_iff_oplax V _ _).mpr <| by
      let := X.enrichedInst; let := X.vMonoidalInst
      let := Y.enrichedInst; let := Y.vMonoidalInst
      let vadjX := Classical.choice
        (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
      let vadjY := Classical.choice
        (Classical.choose_spec (Y.isTensored (VMonoidalCategory.vUnit V)))
      let adjX := underlyingAdjOfVRepVAdj vadjX
      let adjY := underlyingAdjOfVRepVAdj vadjY
      -- Unfold `centerLiftFunctor` oplax monoidal data.
      change ∃ (E : ForgetEnrichment V X.Obj ≌ ForgetEnrichment V Y.Obj) (_ : E.functor.Monoidal)
        (α : centerLiftFunctor X.central adjX ⋙ DrinfeldCenter.map E ≅
          centerLiftFunctor Y.central adjY), NatTrans.IsOplaxMonoidal α.hom
      exact ⟨eForgetEquiv e, inferInstance,
        centerLiftEquivIso e X.central Y.central adjX adjY,
        centerLift_equiv_iso_isOplax e X.central Y.central adjX adjY⟩)
  invFun := Quotient.lift
    (fun A => Quotient.mk _ (strongClosedCenterToVMonoidal V A))
    (fun A B h => Quotient.sound <| by
      have h' := (strongClosedCenterFunctorRel_iff_oplax V A B).mp h
      let := A.catInst; let := A.monInst; let := A.closedInst; let := A.braidedInst
      let := B.catInst; let := B.monInst; let := B.closedInst; let := B.braidedInst
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      have : (centerForgetComp B.centerFunctor).IsLeftAdjoint := B.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let adjB := Adjunction.ofIsLeftAdjoint (centerForgetComp B.centerFunctor)
      change ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal) -- unfold setoid equivalence relation
        (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
        NatTrans.IsOplaxMonoidal α.hom at h'
      rcases h' with ⟨E, hE, α, hα⟩
      let : E.functor.Monoidal := hE; have := hα
      -- Unfold `CenterQuotient` functor/equivalence definition.
      change Nonempty (VMonoidalEquivalence V (CenterQuotient A.centerFunctor adjA)
        (CenterQuotient B.centerFunctor adjB))
      exact ⟨centerQuotientEquiv adjA adjB E α⟩)
  left_inv := Quotient.ind fun X => Quotient.sound <| by
    let := X.enrichedInst; let := X.vMonoidalInst
    let vadjX := Classical.choice
      (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
    let adjX := underlyingAdjOfVRepVAdj vadjX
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
    have hαId : NatTrans.IsOplaxMonoidal αId.hom := by
      dsimp only [αId, Iso.trans_hom, Functor.isoWhiskerLeft_hom]; infer_instance
    let eAdj : VMonoidalEquivalence V (CenterQuotient FZ adjFZ) (CenterQuotient FZ adjChosen) :=
      @centerQuotientEquiv V _ _ _ (ForgetEnrichment V X.Obj) _ _ _ (ForgetEnrichment V X.Obj) _ _ _
        FZ _ _ FZ _ _ _ adjFZ _ adjChosen CategoryTheory.Equivalence.refl inferInstance
        αId hαId
    -- Unfold `CenterQuotient` functor/equivalence definition.
    change Nonempty (VMonoidalEquivalence V (CenterQuotient FZ adjChosen) X.Obj)
    exact ⟨(eRT.trans eAdj).symm⟩
  right_inv := Quotient.ind fun A => Quotient.sound <|
    (strongClosedCenterFunctorRel_iff_oplax V _ _).mpr <| by
      let := A.catInst; let := A.monInst; let := A.closedInst; let := A.braidedInst
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let hbiQ := centerQuotient_isCentralClosed A.centerFunctor adjA
      let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
      let hTQ := centerQuotient_isTensored_of_monoidal A.centerFunctor adjA
      let vadjChosen := Classical.choice (Classical.choose_spec (hTQ (VMonoidalCategory.vUnit V)))
      let adjChosen := underlyingAdjOfVRepVAdj vadjChosen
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
      exact (closedCenterFunctorSetoid V).iseqv.symm
        ⟨E, centerQuotientForgetEquivMonoidal A.centerFunctor adjA, αFull, hαFull⟩

/-- `tensoredClosedVMonoidalCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem tensoredClosedVMonoidalCorrespondence_mk
    (X : TensoredClosedVMonoidalData.{vV, uV, uC} V) :
    tensoredClosedVMonoidalCorrespondence V (Quotient.mk _ X) =
      Quotient.mk _ (tensoredClosedToCenter V X) := by
  rfl

/-- The inverse of `tensoredClosedVMonoidalCorrespondence` on representatives is the reverse
construction. -/
@[simp]
theorem tensoredClosedVMonoidalCorrespondence_symm_mk
    (Y : StrongClosedCenterFunctorData.{vV, uV, uC} V) :
    (tensoredClosedVMonoidalCorrespondence V).symm (Quotient.mk _ Y) =
      Quotient.mk _ (strongClosedCenterToVMonoidal V Y) := by
  rfl

/-- Forget tensoredness to oplax tensoredness on `TensoredClosedVMonoidalData`. -/
noncomputable def TensoredClosedVMonoidalData.toOplax
    (X : TensoredClosedVMonoidalData.{vV, uV, uC} V) :
    ClosedOplaxVMonoidalData.{vV, uV, uC} V :=
  letI := X.enrichedInst; letI := X.vMonoidalInst
  { Obj := X.Obj
    enrichedInst := X.enrichedInst
    vMonoidalInst := X.vMonoidalInst
    central := X.central
    hasLeftAdj := ⟨_, ⟨underlyingAdjOfVRepVAdj (Classical.choice
      (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V))))⟩⟩ }

/-- **Theorem 1.2 is Theorem 1.1 restricted** ("Under Theorem 1.1"): on tensored centrally closed
`V`-monoidal categories, the bijection of Theorem 1.1 lands in the classes of braided *strong*
monoidal functors, and agrees there with the bijection of Theorem 1.2. -/
theorem closedVMonoidalCorrespondence_toOplax
    (X : TensoredClosedVMonoidalData.{vV, uV, uC} V) :
    closedVMonoidalCorrespondence V (Quotient.mk _ (X.toOplax V)) =
      Quotient.mk _ ((tensoredClosedToCenter V X).toOplax V) := by
  rw [closedVMonoidalCorrespondence_mk]
  apply Quotient.sound
  let := X.enrichedInst; let := X.vMonoidalInst
  have : (repFunctor V X.Obj (VMonoidalCategory.vUnit V)).IsRightAdjoint := (X.toOplax V).hasLeftAdj
  let adjC := Adjunction.ofIsRightAdjoint (repFunctor V X.Obj (VMonoidalCategory.vUnit V))
  let adjT := underlyingAdjOfVRepVAdj (Classical.choice
    (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V))))
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change ∃ (E : ForgetEnrichment V X.Obj ≌ ForgetEnrichment V X.Obj) (_ : E.functor.Monoidal)
    (α : centerLiftFunctor X.central adjC ⋙ DrinfeldCenter.map E ≅
      centerLiftFunctor X.central adjT), NatTrans.IsOplaxMonoidal α.hom
  exact ⟨eForgetEquiv (VMonoidalEquivalence.refl V X.Obj), inferInstance,
    centerLiftEquivIso (VMonoidalEquivalence.refl V X.Obj) X.central X.central adjC adjT,
    centerLift_equiv_iso_isOplax _ X.central X.central adjC adjT⟩

/-- Bundled left-hand data for Theorem 1.2 (verbatim rigid form): a tensored rigid `V`-monoidal
category. -/
structure TensoredRigidVMonoidalData where
  /-- Underlying type of objects. -/
  Obj : Type uC
  /-- `V`-enriched category structure. -/
  enrichedInst : EnrichedCategory V Obj
  /-- `V`-monoidal structure. -/
  vMonoidalInst : @VMonoidalCategory V _ _ _ Obj enrichedInst
  /-- Rigidity of the underlying monoidal category `C^V`. -/
  rigidInst : letI := enrichedInst; letI := vMonoidalInst; RigidCategory (ForgetEnrichment V Obj)
  /-- Tensoredness of `C`. -/
  isTensored : @IsTensored V _ _ _ Obj enrichedInst

/-- Setoid of tensored rigid `V`-monoidal categories up to `V`-monoidal equivalence. -/
@[expose]
def tensoredRigidVMonoidalSetoid : Setoid (TensoredRigidVMonoidalData.{vV, uV, uC} V) where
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

/-- Bundled right-hand data for Theorem 1.2 (verbatim rigid form): a rigid monoidal category `T`
together with a braided strong monoidal functor `F^Z : V ⥤ Z(T)` whose underlying functor
`V ⥤ T` admits a right adjoint. -/
structure StrongRigidCenterFunctorData where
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
  /-- Braided strong monoidal structure on `F^Z`. -/
  braidedInst : letI := catInst; letI := monInst; centerFunctor.Braided
  /-- Existence of a right adjoint to `F^Z ⋙ DrinfeldCenter.forget T`. -/
  hasRightAdj :
    letI := catInst; letI := monInst; (centerForgetComp centerFunctor).IsLeftAdjoint

/-- Forget rigidity to central closedness on `StrongRigidCenterFunctorData`. -/
@[expose]
noncomputable def StrongRigidCenterFunctorData.toClosed
    (A : StrongRigidCenterFunctorData.{vV, uV, uC} V) :
    StrongClosedCenterFunctorData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst
  { Obj := A.Obj
    catInst := A.catInst
    monInst := A.monInst
    closedInst := rigidBiclosedMonoidal.toMonoidalClosed
    centerFunctor := A.centerFunctor
    braidedInst := A.braidedInst
    hasRightAdj := A.hasRightAdj }

/-- Setoid of braided strong monoidal functors `V ⥤ Z(T)` for rigid `T`. -/
@[expose]
def strongRigidCenterFunctorSetoid : Setoid (StrongRigidCenterFunctorData.{vV, uV, uC} V) where
  r A B := strongClosedCenterFunctorRel V (A.toClosed V) (B.toClosed V)
  iseqv :=
    { refl := fun A => (strongClosedCenterFunctorSetoid V).iseqv.refl (A.toClosed V)
      symm := fun h => (strongClosedCenterFunctorSetoid V).iseqv.symm h
      trans := fun h₁ h₂ => (strongClosedCenterFunctorSetoid V).iseqv.trans h₁ h₂ }

/-- Forward map on bundled rigid data for Theorem 1.2: `C ↦ (C^V, F^Z)`. -/
noncomputable def tensoredRigidToCenter (X : TensoredRigidVMonoidalData.{vV, uV, uC} V) :
    StrongRigidCenterFunctorData.{vV, uV, uC} V :=
  letI := X.enrichedInst; letI := X.vMonoidalInst; letI := X.rigidInst
  let vadj := Classical.choice (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
  let adj1 := underlyingAdjOfVRepVAdj vadj
  { Obj := ForgetEnrichment V X.Obj
    catInst := inferInstance
    monInst := inferInstance
    rigidInst := X.rigidInst
    centerFunctor := centerLiftFunctor rigid_isCentralClosedVMonoidal adj1
    braidedInst := centerLiftFunctorBraidedOfLeftVAdj rigid_isCentralClosedVMonoidal vadj
    hasRightAdj := ⟨repFunctor V X.Obj (VMonoidalCategory.vUnit V),
      ⟨adj1.ofNatIsoLeft
        (centerLiftFunctorCompForget rigid_isCentralClosedVMonoidal adj1).symm⟩⟩ }

/-- Reverse map on bundled rigid data for Theorem 1.2: `(T, F^Z) ↦ T // F^Z`. -/
noncomputable def strongRigidCenterToVMonoidal
    (A : StrongRigidCenterFunctorData.{vV, uV, uC} V) :
    TensoredRigidVMonoidalData.{vV, uV, uC} V :=
  letI := A.catInst; letI := A.monInst; letI := A.rigidInst; letI := A.braidedInst
  letI : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
  letI : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
  let adj := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
  { Obj := CenterQuotient A.centerFunctor adj
    enrichedInst := inferInstance
    vMonoidalInst := inferInstance
    rigidInst := centerQuotientRigidCategory A.centerFunctor adj
    isTensored := centerQuotient_isTensored_of_monoidal A.centerFunctor adj }

/-- **Theorem 1.2** (verbatim rigid form): Equivalence classes of tensored rigid `V`-monoidal
categories are in bijection with equivalence classes of pairs `(T, F^Z)` where `T` is a rigid
monoidal category and `F^Z : V ⥤ Z(T)` is a braided strong monoidal functor whose underlying
functor `V ⥤ T` admits a right adjoint. -/
noncomputable def tensoredRigidVMonoidalCorrespondence :
    Quotient (tensoredRigidVMonoidalSetoid.{vV, uV, uC} V) ≃
      Quotient (strongRigidCenterFunctorSetoid.{vV, uV, uC} V) where
  toFun := Quotient.lift
    (fun X => Quotient.mk _ (tensoredRigidToCenter V X))
    (fun X Y ⟨e⟩ => Quotient.sound <| (strongClosedCenterFunctorRel_iff_oplax V _ _).mpr <| by
      let := X.enrichedInst; let := X.vMonoidalInst; let := X.rigidInst
      let := Y.enrichedInst; let := Y.vMonoidalInst; let := Y.rigidInst
      let vadjX := Classical.choice
        (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
      let vadjY := Classical.choice
        (Classical.choose_spec (Y.isTensored (VMonoidalCategory.vUnit V)))
      let adjX := underlyingAdjOfVRepVAdj vadjX
      let adjY := underlyingAdjOfVRepVAdj vadjY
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
    (fun A => Quotient.mk _ (strongRigidCenterToVMonoidal V A))
    (fun A B h => Quotient.sound <| by
      have h' := (strongClosedCenterFunctorRel_iff_oplax V (A.toClosed V) (B.toClosed V)).mp h
      let := A.catInst; let := A.monInst; let := A.rigidInst; let := A.braidedInst
      let := B.catInst; let := B.monInst; let := B.rigidInst; let := B.braidedInst
      let : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
      let : MonoidalClosed B.Obj := rigidBiclosedMonoidal.toMonoidalClosed
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      have : (centerForgetComp B.centerFunctor).IsLeftAdjoint := B.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let adjB := Adjunction.ofIsLeftAdjoint (centerForgetComp B.centerFunctor)
      change ∃ (E : A.Obj ≌ B.Obj) (_ : E.functor.Monoidal) -- unfold setoid equivalence relation
        (α : A.centerFunctor ⋙ DrinfeldCenter.map E ≅ B.centerFunctor),
        NatTrans.IsOplaxMonoidal α.hom at h'
      rcases h' with ⟨E, hE, α, hα⟩
      let : E.functor.Monoidal := hE; have := hα
      -- Unfold `CenterQuotient` functor/equivalence definition.
      change Nonempty (VMonoidalEquivalence V (CenterQuotient A.centerFunctor adjA)
        (CenterQuotient B.centerFunctor adjB))
      exact ⟨centerQuotientEquiv adjA adjB E α⟩)
  left_inv := Quotient.ind fun X => Quotient.sound <| by
    let := X.enrichedInst; let := X.vMonoidalInst; let := X.rigidInst
    let vadjX := Classical.choice
      (Classical.choose_spec (X.isTensored (VMonoidalCategory.vUnit V)))
    let adjX := underlyingAdjOfVRepVAdj vadjX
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
    have hαId : NatTrans.IsOplaxMonoidal αId.hom := by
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
        CategoryTheory.Equivalence.refl inferInstance αId hαId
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
  right_inv := Quotient.ind fun A => Quotient.sound <|
    (strongClosedCenterFunctorRel_iff_oplax V _ _).mpr <| by
      let := A.catInst; let := A.monInst; let := A.rigidInst; let := A.braidedInst
      let : MonoidalClosed A.Obj := rigidBiclosedMonoidal.toMonoidalClosed
      have : (centerForgetComp A.centerFunctor).IsLeftAdjoint := A.hasRightAdj
      let adjA := Adjunction.ofIsLeftAdjoint (centerForgetComp A.centerFunctor)
      let hbiQ := centerQuotient_isCentralClosed A.centerFunctor adjA
      let adjQ := centerQuotientRepUnitAdj A.centerFunctor adjA
      let : RigidCategory (ForgetEnrichment V (CenterQuotient A.centerFunctor adjA)) :=
        centerQuotientRigidCategory A.centerFunctor adjA
      let hTQ := centerQuotient_isTensored_of_monoidal A.centerFunctor adjA
      let vadjChosen := Classical.choice (Classical.choose_spec (hTQ (VMonoidalCategory.vUnit V)))
      let adjChosen := underlyingAdjOfVRepVAdj vadjChosen
      let E := centerQuotientForgetEquiv A.centerFunctor adjA
      let eRefl : ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) ≌
          ForgetEnrichment V (CenterQuotient A.centerFunctor adjA) :=
        eForgetEquiv (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
      have hStep1 : closedCenterFunctorRel V ((A.toClosed V).toOplax V)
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
            hasRightAdj :=
              ⟨_, ⟨adjQ.ofNatIsoLeft (centerLiftFunctorCompForget hbiQ adjQ).symm⟩⟩ }
          (((tensoredRigidToCenter V (strongRigidCenterToVMonoidal V A)).toClosed V).toOplax
            V) := by
        dsimp only [tensoredRigidToCenter, strongRigidCenterToVMonoidal,
          StrongRigidCenterFunctorData.toClosed, StrongClosedCenterFunctorData.toOplax]
        exact ⟨eRefl,
          inferInstanceAs
            ((eForgetEquiv (VMonoidalEquivalence.refl V
              (CenterQuotient A.centerFunctor adjA))).functor.Monoidal),
          centerLiftEquivIso (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
            hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen,
          centerLift_equiv_iso_isOplax
            (VMonoidalEquivalence.refl V (CenterQuotient A.centerFunctor adjA))
            hbiQ rigid_isCentralClosedVMonoidal adjQ adjChosen⟩
      exact (closedCenterFunctorSetoid V).iseqv.symm
        ((closedCenterFunctorSetoid V).iseqv.trans hStep1 hStep2)

/-- `tensoredRigidVMonoidalCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem tensoredRigidVMonoidalCorrespondence_mk
    (X : TensoredRigidVMonoidalData.{vV, uV, uC} V) :
    tensoredRigidVMonoidalCorrespondence V (Quotient.mk _ X) =
      Quotient.mk _ (tensoredRigidToCenter V X) := by
  rfl

/-- The inverse of `tensoredRigidVMonoidalCorrespondence` on representatives is the reverse
construction. -/
@[simp]
theorem tensoredRigidVMonoidalCorrespondence_symm_mk
    (Y : StrongRigidCenterFunctorData.{vV, uV, uC} V) :
    (tensoredRigidVMonoidalCorrespondence V).symm (Quotient.mk _ Y) =
      Quotient.mk _ (strongRigidCenterToVMonoidal V Y) := by
  rfl

end Theorem1_2

end Papers.arxiv_1809_09782
