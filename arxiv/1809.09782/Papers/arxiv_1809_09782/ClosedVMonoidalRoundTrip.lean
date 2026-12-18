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

public import Papers.arxiv_1809_09782.ClosedVMonoidalMaps
public import Papers.arxiv_1809_09782.ClosedVMonoidalReverseMap

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Round-Trip Equivalences and Rigid Transfer for Section 6

This module proves the two round-trip equivalences underlying Theorems 1.1 and 6.9 of
Morrison–Penneys–Plavnik (`arXiv:1809.09782`):
- **Round-trip 1 (`vMonoidalRoundTripEquiv`)**: for every centrally closed `V`-monoidal category `C`
  with `F ⊣ repFunctor V C 1_C`, a strong `V`-monoidal equivalence `C ≃_V C^V // F^Z`.
- **Round-trip 2 (`centerFunctorRoundTripIso`)**: for every closed monoidal category `T` and
  strongly unital braided oplax monoidal functor `F^Z : V ⥤ Z(T)` with `F^Z ⋙ forget ⊣ R`, an
  oplax monoidal natural isomorphism `F^Z ⋙ Z(E) ≅ (T // F^Z)^Z` along the strong monoidal
  equivalence `E : T ≌ (T // F^Z)^V`.
- **Rigid transfer (`centerQuotientRigidCategory`)**: if `T` is rigid, then `(T // F^Z)^V` is
  rigid.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC vT uT

/-! ### Round-Trip 1: `C ≃_V C^V // F^Z` -/

section RoundTrip1

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable (hbi : IsCentralClosedVMonoidal V C)
variable {F : V ⥤ ForgetEnrichment V C} (adj1 : F ⊣ repFunctor V C (VMonoidalCategory.vUnit V))

private lemma homToOf_whiskerLeft_eq {a b c : C}
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    homToOf (a := VMonoidalCategory.vTensorObj V a b)
      (b := VMonoidalCategory.vTensorObj V a c) (ForgetEnrichment.of V a ◁ g) =
      (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ homToOf g) ≫ VMonoidalCategory.vTensorHom a a b c := by
  rw [homToOf_whiskerLeft] -- unfold `vTensorLeft.map`
  change homToOf g ≫ (λ_ (b ⟶[V] c)).inv ≫ (eId V a ▷ (b ⟶[V] c)) ≫
      VMonoidalCategory.vTensorHom a a b c = _
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

private lemma homToOf_whiskerRight_eq {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    homToOf (a := VMonoidalCategory.vTensorObj V a c)
      (b := VMonoidalCategory.vTensorObj V b c) (f ▷ ForgetEnrichment.of V c) =
      (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ eId V c) ≫ VMonoidalCategory.vTensorHom a b c c := by
  rw [homToOf_whiskerRight] -- unfold `vTensorRight.map`
  change homToOf f ≫ (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V c) ≫
      VMonoidalCategory.vTensorHom a b c c = _
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
  have hrl : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
  rw [hrl]

@[reassoc]
private lemma vTensorLeft_map_ePostComp {a b c₁ c₂ : C}
    (f : ForgetEnrichment.of V c₁ ⟶ ForgetEnrichment.of V c₂) :
    ePostComp (V := V) b (homToOf f) ≫ (vTensorLeft V a).map b c₂ =
      (vTensorLeft V a).map b c₁ ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
          (homToOf (a := VMonoidalCategory.vTensorObj V a c₁)
            (b := VMonoidalCategory.vTensorObj V a c₂) (ForgetEnrichment.of V a ◁ f)) := by
  dsimp only [vTensorLeft]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, homToOf_whiskerLeft_eq,
    Category.assoc, Category.assoc, ← tensorHom_id (eId V a), vTensorHom_ePostComp_tensorHom,
    ePostComp_eId, Category.comp_id, Category.id_comp]

private lemma vTensorRight_map_ePostComp {a b c₁ c₂ : C}
    (f : ForgetEnrichment.of V c₁ ⟶ ForgetEnrichment.of V c₂) :
    ePostComp (V := V) b (homToOf f) ≫ (vTensorRight V a).map b c₂ =
      (vTensorRight V a).map b c₁ ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V b a)
          (homToOf (a := VMonoidalCategory.vTensorObj V c₁ a)
            (b := VMonoidalCategory.vTensorObj V c₂ a) (f ▷ ForgetEnrichment.of V a)) := by
  dsimp only [vTensorRight]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, homToOf_whiskerRight_eq,
    Category.assoc, Category.assoc, ← id_tensorHom (b ⟶[V] c₁), vTensorHom_ePostComp_tensorHom,
    ePostComp_eId, Category.comp_id, Category.id_comp]

/-- Naturality of `bAdjLUnit` in the base object `a`: post-composing with `f ▷ F v` on `a₁`
equals pre-composing with `f` on `a₂`. -/
lemma bAdjLUnit_ePostComp_whiskerRight {a₁ a₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) (v : V) :
    bAdjLUnit hbi adj1 a₁ v ≫
        ePostComp (V := V) a₁
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ (ForgetEnrichment.to V (F.obj v)))
            (b := VMonoidalCategory.vTensorObj V a₂ (ForgetEnrichment.to V (F.obj v)))
            (f ▷ F.obj v)) =
      bAdjLUnit hbi adj1 a₂ v ≫
        ePreComp (V := V) (homToOf f)
          (VMonoidalCategory.vTensorObj V a₂ (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  rw [bAdjLUnit, closed_adjL_unit_tensor_eq, bAdjLUnit, closed_adjL_unit_tensor_eq]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  have hL : (eId V a₁ ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a₁ a₁ c1 fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a₁ c1)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ fv)
            (b := VMonoidalCategory.vTensorObj V a₂ fv) (f ▷ F.obj v)) =
      (homToOf f ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a₁ a₂ c1 fv := by -- unfold `F`
    change (eId V a₁ ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a₁ a₁ c1 fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a₁ c1)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ fv)
            (b := VMonoidalCategory.vTensorObj V a₂ fv) (f ▷ ForgetEnrichment.of V fv)) = _
    rw [homToOf_whiskerRight_eq, vTensorHom_ePostComp_tensorHom, ePostComp_eId,
      eId_comp_ePostComp, Category.comp_id]
  have hR : (eId V a₂ ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a₂ a₂ c1 fv ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ c1)
            (b := VMonoidalCategory.vTensorObj V a₂ c1) (f ▷ ForgetEnrichment.of V c1))
          (VMonoidalCategory.vTensorObj V a₂ fv) =
      (homToOf f ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a₁ a₂ c1 fv := by
    rw [homToOf_whiskerRight_eq, vTensorHom_ePreComp_tensorHom, ePreComp_eId,
      eId_comp_ePreComp, Category.comp_id]
  have hru : (VMonoidalCategory.vRightUnitor (V := V) a₁).inv ≫ (f ▷ ForgetEnrichment.of V c1) =
      f ≫ (VMonoidalCategory.vRightUnitor (V := V) a₂).inv :=
    (rightUnitor_inv_naturality f).symm
  rw [ePreComp_homToOf_comp, ← hru, ← ePreComp_homToOf_comp]
  dsimp only [c1, fv] at hL hR
  rw [reassoc_of% hL, reassoc_of% hR]

/-- Mate of `(a ◁ cEta) ≫ (ρ_ a).hom` under `biclosedAdjL a` is `eId V a`. -/
private lemma biclosed_adjL_homEquiv_eta (a : C) :
    (biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)
        ((ForgetEnrichment.of V a ◁ (centerLiftEtaIso adj1).hom) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom) =
      eId V a := by
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  let f1 := ForgetEnrichment.to V (F.obj (𝟙_ V))
  rw [(biclosedAdjL hbi adj1 a).homEquiv_unit, biclosed_adjL_unit_app, bAdjLUnit,
    closed_adjL_unit_tensor_eq] -- unfold `repFunctor.map` as `ePostComp`
  change ((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 (𝟙_ V)) ≫
      VMonoidalCategory.vTensorHom a a c1 f1 ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V a f1)) ≫
      ePostComp (V := V) a (homToOf
        ((ForgetEnrichment.of V a ◁ (centerLiftEtaIso adj1).hom) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom)) =
    eId V a
  rw [Category.assoc, Category.assoc, Category.assoc, ePreComp_ePostComp,
    ← ePostComp_homToOf_comp]
  simp only [Category.assoc]
  have hwl : homToOf (a := VMonoidalCategory.vTensorObj V a f1)
        (b := VMonoidalCategory.vTensorObj V a c1)
        (ForgetEnrichment.of V a ◁ (centerLiftEtaIso adj1).hom) =
      (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ homToOf (a := f1) (b := c1) (centerLiftEtaIso adj1).hom) ≫
        VMonoidalCategory.vTensorHom a a f1 c1 :=
    homToOf_whiskerLeft_eq (a := a) (b := f1) (c := c1) (centerLiftEtaIso adj1).hom
  rw [hwl, vTensorHom_ePostComp_tensorHom_assoc, ePostComp_eId, Category.comp_id]
  have heta : adj1Unit adj1 (𝟙_ V) ≫
        ePostComp (V := V) c1 (homToOf (a := f1) (b := c1) (centerLiftEtaIso adj1).hom) =
      eId V c1 := by
    have hm := centerLift_etaIso_hom_mate adj1
    rw [adj1Mate, Adjunction.homEquiv_unit] at hm
    exact hm
  have hidT : (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V c1) ≫ VMonoidalCategory.vTensorHom a a c1 c1 =
      eId V (VMonoidalCategory.vTensorObj V a c1) :=
    VMonoidalCategory.vTensorHom_id (V := V) a c1
  dsimp only [c1] at heta hidT ⊢
  rw [heta, ← Category.assoc (eId V a ⊗ₘ eId V (VMonoidalCategory.vUnit V)),
    ← Category.assoc (λ_ (𝟙_ V)).inv, hidT, eId_comp_ePostComp_assoc]
  have h1 : homToOf (VMonoidalCategory.vRightUnitor (V := V) a).hom ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv) a =
      homToOf ((VMonoidalCategory.vRightUnitor (V := V) a).inv ≫
        (VMonoidalCategory.vRightUnitor (V := V) a).hom) := by
    rw [homToOf_comp] -- unfold `ePreComp` definition
    change homToOf (VMonoidalCategory.vRightUnitor (V := V) a).hom ≫ (λ_ _).inv ≫
        (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv ▷ _) ≫ _ = _
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  exact h1.trans (by rw [Iso.inv_hom_id, homToOf_id])

/-- Associativity helper: `bAdjLUnit (a ⊗ b) v` post-composed with `(α_ a b (F v)).hom`
equals `bAdjLUnit b v ≫ (vTensorLeft V a).map b (b ⊗ F v)`. -/
private lemma bAdjLUnit_tensor_ePostComp_assoc (a b : C) (v : V) :
    bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V a b) v ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
          (homToOf
            (VMonoidalCategory.vAssociator (V := V) a b (ForgetEnrichment.to V (F.obj v))).hom) =
      bAdjLUnit hbi adj1 b v ≫
        (vTensorLeft V a).map b
          (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  let ab := VMonoidalCategory.vTensorObj V a b
  rw [bAdjLUnit, closed_adjL_unit_tensor_eq, bAdjLUnit, closed_adjL_unit_tensor_eq]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  dsimp only [vTensorLeft]
  have hpre : ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
          (VMonoidalCategory.vTensorObj V b fv) ≫
        (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a b
          (VMonoidalCategory.vTensorObj V b fv) =
      ((λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a
          (VMonoidalCategory.vTensorObj V b c1) (VMonoidalCategory.vTensorObj V b fv)) ≫
        ePreComp (V := V)
          (homToOf (a := ab) (b := VMonoidalCategory.vTensorObj V a
            (VMonoidalCategory.vTensorObj V b c1))
            (ForgetEnrichment.of V a ◁ (VMonoidalCategory.vRightUnitor (V := V) b).inv))
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b fv)) := by
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, homToOf_whiskerLeft_eq,
      Category.assoc, Category.assoc, ← tensorHom_id (eId V a), vTensorHom_ePreComp_tensorHom,
      ePreComp_eId, Category.comp_id, Category.id_comp]
  dsimp only [ab, c1, fv] at hpre
  rw [hpre]
  have hru_coh : (VMonoidalCategory.vRightUnitor (V := V) ab).inv ≫
        (VMonoidalCategory.vAssociator (V := V) a b c1).hom =
      ForgetEnrichment.of V a ◁ (VMonoidalCategory.vRightUnitor (V := V) b).inv := by -- monoidal
    change (ρ_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)).inv ≫
        (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (𝟙_ (ForgetEnrichment V C))).hom =
      ForgetEnrichment.of V a ◁ (ρ_ (ForgetEnrichment.of V b)).inv
    monoidal
  dsimp only [ab, c1] at hru_coh
  rw [← hru_coh, ← ePreComp_homToOf_comp]
  have heid : eId V ab = ((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b)) ≫
      VMonoidalCategory.vTensorHom a a b b := by
    rw [Category.assoc]
    exact (VMonoidalCategory.vTensorHom_id (V := V) a b).symm
  have hstep : (λ_ v).inv ≫ (eId V ab ⊗ₘ adj1Unit adj1 v) ≫
        VMonoidalCategory.vTensorHom ab ab c1 fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V ab c1)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b fv).hom) =
      (λ_ v).inv ≫ (eId V b ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom b b c1 fv ≫
        (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a
          (VMonoidalCategory.vTensorObj V b c1) (VMonoidalCategory.vTensorObj V b fv) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a b c1).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b fv)) := by
    have hass := VMonoidalCategory.vAssociator_naturality (V := V) a b c1 a b fv -- unfold nat.
    change (VMonoidalCategory.vTensorHom a a b b ▷ (c1 ⟶[V] fv)) ≫
        VMonoidalCategory.vTensorHom ab ab c1 fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V ab c1)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b fv).hom) =
      (α_ (a ⟶[V] a) (b ⟶[V] b) (c1 ⟶[V] fv)).hom ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom b b c1 fv) ≫
        VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V b c1)
          (VMonoidalCategory.vTensorObj V b fv) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a b c1).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b fv)) at hass
    rw [heid, ← Category.comp_id (adj1Unit adj1 v),
      ← tensorHom_comp_tensorHom_assoc, tensorHom_id, hass]
    simp only [← Category.assoc]
    congr 1; congr 1
    simp only [Category.assoc]
    have hR : (λ_ v).inv ≫ (eId V b ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom b b c1 fv ≫
          (λ_ _).inv ≫ (eId V a ▷ _) =
        (λ_ v).inv ≫ (λ_ (𝟙_ V ⊗ v)).inv ≫ (eId V a ⊗ₘ (eId V b ⊗ₘ adj1Unit adj1 v)) ≫
          ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom b b c1 fv) := by
      rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
        ← whiskerLeft_comp_assoc, ← tensorHom_def', ← id_tensorHom (a ⟶[V] a),
        ← Category.comp_id (eId V a), ← tensorHom_comp_tensorHom, Category.comp_id]
    have hL : (λ_ v).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b)) ⊗ₘ adj1Unit adj1 v) ≫
          (α_ (a ⟶[V] a) (b ⟶[V] b) (c1 ⟶[V] fv)).hom =
        (λ_ v).inv ≫ (λ_ (𝟙_ V ⊗ v)).inv ≫ (eId V a ⊗ₘ (eId V b ⊗ₘ adj1Unit adj1 v)) := by
      rw [← Category.id_comp (adj1Unit adj1 v), ← tensorHom_comp_tensorHom_assoc,
        associator_naturality]
      have h0 : (λ_ v).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ 𝟙 v) ≫ (α_ (𝟙_ V) (𝟙_ V) v).hom =
          (λ_ v).inv ≫ (λ_ (𝟙_ V ⊗ v)).inv := by monoidal
      rw [reassoc_of% h0, Category.id_comp]
    dsimp only [c1, fv] at hL hR ⊢
    rw [reassoc_of% hL, Category.comp_id]
    exact hR.symm
  dsimp only [ab, c1, fv] at hstep
  rw [reassoc_of% hstep]
  simp only [Category.assoc]

/-- Associativity helper: `bAdjRUnit c u ≫ (vTensorLeft V a).map c (F u ⊗ c)` post-composed with
`(α_ a (F u) c).inv` equals `bAdjLUnit a u ≫ (vTensorRight V c).map a (a ⊗ F u)`. -/
private lemma bAdjRUnit_vTensorLeft_ePostComp_assocInv (a c : C) (u : V) :
    bAdjRUnit adj1 c u ≫
        (vTensorLeft V a).map c
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u)) c) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a c)
          (homToOf
            (VMonoidalCategory.vAssociator (V := V) a (ForgetEnrichment.to V (F.obj u)) c).inv) =
      bAdjLUnit hbi adj1 a u ≫
        (vTensorRight V c).map a
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))) := by
  let fu := ForgetEnrichment.to V (F.obj u)
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  rw [bAdjRUnit, rUnit_tensor_eq, bAdjLUnit, closed_adjL_unit_tensor_eq]
  dsimp only [vTensorLeft, vTensorRight]
  simp only [Category.assoc]
  have hpreL : ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c).inv)
          (VMonoidalCategory.vTensorObj V fu c) ≫
        (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a c
          (VMonoidalCategory.vTensorObj V fu c) =
      (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a
          (VMonoidalCategory.vTensorObj V c1 c) (VMonoidalCategory.vTensorObj V fu c) ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a c)
            (b := VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V c1 c))
            (ForgetEnrichment.of V a ◁ (VMonoidalCategory.vLeftUnitor (V := V) c).inv))
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fu c)) := by
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, homToOf_whiskerLeft_eq,
      ← tensorHom_id (eId V a), vTensorHom_ePreComp_tensorHom,
      ePreComp_eId, Category.comp_id, Category.id_comp]
  have hpreR : ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V a fu) ≫
        (ρ_ _).inv ≫ (_ ◁ eId V c) ≫ VMonoidalCategory.vTensorHom a
          (VMonoidalCategory.vTensorObj V a fu) c c =
      (ρ_ _).inv ≫ (_ ◁ eId V c) ≫ VMonoidalCategory.vTensorHom
          (VMonoidalCategory.vTensorObj V a c1) (VMonoidalCategory.vTensorObj V a fu) c c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a c)
            (b := VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a c1) c)
            ((VMonoidalCategory.vRightUnitor (V := V) a).inv ▷ ForgetEnrichment.of V c))
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a fu) c) := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, homToOf_whiskerRight_eq,
      ← id_tensorHom (VMonoidalCategory.vTensorObj V a c1 ⟶[V]
        VMonoidalCategory.vTensorObj V a fu),
      vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id, Category.id_comp]
  dsimp only [c1, fu] at hpreL hpreR
  rw [reassoc_of% hpreL, hpreR, ePreComp_ePostComp]
  have hcoh_unit : (ForgetEnrichment.of V a ◁ (VMonoidalCategory.vLeftUnitor (V := V) c).inv) ≫
        (VMonoidalCategory.vAssociator (V := V) a c1 c).inv =
      (VMonoidalCategory.vRightUnitor (V := V) a).inv ▷ ForgetEnrichment.of V c := by -- monoidal
    change (ForgetEnrichment.of V a ◁ (λ_ (ForgetEnrichment.of V c)).inv) ≫
        (α_ (ForgetEnrichment.of V a) (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V c)).inv =
      (ρ_ (ForgetEnrichment.of V a)).inv ▷ ForgetEnrichment.of V c
    monoidal
  dsimp only [c1] at hcoh_unit
  rw [← hcoh_unit, ← ePreComp_homToOf_comp]
  have hassoc := VMonoidalCategory.vAssociator_naturality (V := V) a c1 c a fu c -- unfold nat.
  change (VMonoidalCategory.vTensorHom a a c1 fu ▷ (c ⟶[V] c)) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a c1)
        (VMonoidalCategory.vTensorObj V a fu) c c ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a c1) c)
        (homToOf (VMonoidalCategory.vAssociator (V := V) a fu c).hom) =
    (α_ (a ⟶[V] a) (c1 ⟶[V] fu) (c ⟶[V] c)).hom ≫
      ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom c1 fu c c) ≫
      VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V c1 c)
        (VMonoidalCategory.vTensorObj V fu c) ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a c1 c).hom)
        (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fu c)) at hassoc
  have hassoc' : (α_ (a ⟶[V] a) (c1 ⟶[V] fu) (c ⟶[V] c)).hom ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom c1 fu c c) ≫
        VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V c1 c)
          (VMonoidalCategory.vTensorObj V fu c) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V c1 c))
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fu c).inv) =
      (VMonoidalCategory.vTensorHom a a c1 fu ▷ (c ⟶[V] c)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a c1)
          (VMonoidalCategory.vTensorObj V a fu) c c ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a c1 c).inv)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a fu) c) := by
    have h := congrArg (fun k =>
      k ≫ ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a c1 c).inv)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fu c)) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a
            (VMonoidalCategory.vTensorObj V c1 c))
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fu c).inv)) hassoc.symm
    simp only [Category.assoc] at h
    rw [ePreComp_homToOf_comp_assoc, Iso.inv_hom_id, ePreComp_homToOf_id,
      Category.id_comp] at h
    rw [← ePreComp_ePostComp_assoc, ePostComp_homToOf_comp, Iso.hom_inv_id,
      ePostComp_homToOf_id, Category.comp_id] at h
    exact h
  have hL : (ρ_ u).inv ≫ (adj1Unit adj1 u ⊗ₘ eId V c) ≫ VMonoidalCategory.vTensorHom c1 fu c c ≫
        (λ_ _).inv ≫ (eId V a ▷ _) =
      (λ_ u).inv ≫ (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((eId V a ⊗ₘ adj1Unit adj1 u) ⊗ₘ eId V c) ≫
        (α_ (a ⟶[V] a) (c1 ⟶[V] fu) (c ⟶[V] c)).hom ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom c1 fu c c) := by
    rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
      ← whiskerLeft_comp_assoc, ← tensorHom_def', ← id_tensorHom (a ⟶[V] a),
      ← Category.comp_id (eId V a), ← tensorHom_comp_tensorHom, Category.comp_id]
    have h1 : (ρ_ u).inv ≫ (λ_ (u ⊗ 𝟙_ V)).inv ≫ (eId V a ⊗ₘ (adj1Unit adj1 u ⊗ₘ eId V c)) =
        (λ_ u).inv ≫ (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((eId V a ⊗ₘ adj1Unit adj1 u) ⊗ₘ eId V c) ≫
          (α_ (a ⟶[V] a) (c1 ⟶[V] fu) (c ⟶[V] c)).hom := by
      have h0 : (ρ_ u).inv ≫ (λ_ (u ⊗ 𝟙_ V)).inv =
          (λ_ u).inv ≫ (ρ_ (𝟙_ V ⊗ u)).inv ≫ (α_ (𝟙_ V) u (𝟙_ V)).hom := by monoidal
      rw [reassoc_of% h0, associator_naturality]
    rw [reassoc_of% h1]
  have hR : (λ_ u).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 u) ≫ VMonoidalCategory.vTensorHom a a c1 fu ≫
        (ρ_ _).inv ≫ (_ ◁ eId V c) =
      (λ_ u).inv ≫ (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((eId V a ⊗ₘ adj1Unit adj1 u) ⊗ₘ eId V c) ≫
        (VMonoidalCategory.vTensorHom a a c1 fu ▷ (c ⟶[V] c)) := by
    rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← comp_whiskerRight_assoc, ← tensorHom_def,
      ← tensorHom_id (VMonoidalCategory.vTensorHom a a c1 fu),
      ← Category.comp_id (eId V c), ← tensorHom_comp_tensorHom, Category.comp_id]
  dsimp only [c1, fu] at hL hR hassoc'
  rw [reassoc_of% hL, reassoc_of% hassoc', ← reassoc_of% hR]

/-- Braided interchange corollary: `(vTensorRight c ⊗ₘ vTensorLeft b) ≫ eComp = vTensorHom`. -/
private lemma vTensorRight_tensor_vTensorLeft_comp (a b c d : C) :
    ((vTensorRight V c).map a b ⊗ₘ (vTensorLeft V b).map c d) ≫
        eComp V (VMonoidalCategory.vTensorObj V a c) (VMonoidalCategory.vTensorObj V b c)
          (VMonoidalCategory.vTensorObj V b d) =
      VMonoidalCategory.vTensorHom a b c d := by
  let u := a ⟶[V] b
  let v := c ⟶[V] d
  dsimp only [vTensorRight, vTensorLeft]
  rw [← Category.assoc (ρ_ u).inv, ← Category.assoc (λ_ v).inv,
    ← tensorHom_comp_tensorHom_assoc, VMonoidalCategory.vTensorHom_comp]
  have h1 : (((ρ_ u).inv ≫ (u ◁ eId V c)) ⊗ₘ ((λ_ v).inv ≫ (eId V b ▷ v))) ≫
        (α_ u (c ⟶[V] c) ((b ⟶[V] b) ⊗ v)).hom ≫
        (u ◁ ((α_ (c ⟶[V] c) (b ⟶[V] b) v).inv ≫
          ((β_ (c ⟶[V] c) (b ⟶[V] b)).hom ▷ v) ≫
          (α_ (b ⟶[V] b) (c ⟶[V] c) v).hom)) ≫
        (α_ u (b ⟶[V] b) ((c ⟶[V] c) ⊗ v)).inv =
      ((ρ_ u).inv ≫ (u ◁ eId V b)) ⊗ₘ ((λ_ v).inv ≫ (eId V c ▷ v)) := by
    have hnat : ((u ◁ eId V c) ⊗ₘ (eId V b ▷ v)) ≫
          (α_ u (c ⟶[V] c) ((b ⟶[V] b) ⊗ v)).hom ≫
          (u ◁ ((α_ (c ⟶[V] c) (b ⟶[V] b) v).inv ≫
            ((β_ (c ⟶[V] c) (b ⟶[V] b)).hom ▷ v) ≫
            (α_ (b ⟶[V] b) (c ⟶[V] c) v).hom)) ≫
          (α_ u (b ⟶[V] b) ((c ⟶[V] c) ⊗ v)).inv =
        (α_ u (𝟙_ V) (𝟙_ V ⊗ v)).hom ≫
          (u ◁ ((α_ (𝟙_ V) (𝟙_ V) v).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v) ≫
            (α_ (𝟙_ V) (𝟙_ V) v).hom)) ≫
          (α_ u (𝟙_ V) (𝟙_ V ⊗ v)).inv ≫
          ((u ◁ eId V b) ⊗ₘ (eId V c ▷ v)) := by
      have hmid : (eId V c ⊗ₘ (eId V b ⊗ₘ 𝟙 v)) ≫
            (α_ (c ⟶[V] c) (b ⟶[V] b) v).inv ≫
            ((β_ (c ⟶[V] c) (b ⟶[V] b)).hom ▷ v) ≫
            (α_ (b ⟶[V] b) (c ⟶[V] c) v).hom =
          (α_ (𝟙_ V) (𝟙_ V) v).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v) ≫
            (α_ (𝟙_ V) (𝟙_ V) v).hom ≫ (eId V b ⊗ₘ (eId V c ⊗ₘ 𝟙 v)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          braiding_naturality, Category.id_comp, tensorHom_id, comp_whiskerRight_assoc,
          ← tensorHom_id (eId V b ⊗ₘ eId V c), associator_naturality]
      rw [← id_tensorHom u (eId V c), ← tensorHom_id (eId V b) v, associator_naturality_assoc,
        ← id_tensorHom u, tensorHom_comp_tensorHom_assoc, Category.id_comp, hmid]
      have hsplit : (𝟙 u ⊗ₘ ((α_ (𝟙_ V) (𝟙_ V) v).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v) ≫
            (α_ (𝟙_ V) (𝟙_ V) v).hom) ≫ (eId V b ⊗ₘ (eId V c ⊗ₘ 𝟙 v))) =
          (𝟙 u ⊗ₘ ((α_ (𝟙_ V) (𝟙_ V) v).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v) ≫
            (α_ (𝟙_ V) (𝟙_ V) v).hom)) ≫ (𝟙 u ⊗ₘ (eId V b ⊗ₘ (eId V c ⊗ₘ 𝟙 v))) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      rw [← Category.assoc ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v), ← Category.assoc (α_ (𝟙_ V) (𝟙_ V) v).inv,
        hsplit, Category.assoc, associator_inv_naturality]
      simp only [id_tensorHom, tensorHom_id]
    rw [← tensorHom_comp_tensorHom_assoc, hnat]
    have hunit : ((ρ_ u).inv ⊗ₘ (λ_ v).inv) ≫
          (α_ u (𝟙_ V) (𝟙_ V ⊗ v)).hom ≫
          (u ◁ ((α_ (𝟙_ V) (𝟙_ V) v).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ v) ≫
            (α_ (𝟙_ V) (𝟙_ V) v).hom)) ≫
          (α_ u (𝟙_ V) (𝟙_ V ⊗ v)).inv =
        (ρ_ u).inv ⊗ₘ (λ_ v).inv := by
      rw [braiding_tensorUnit_left]
      have hlr : (λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by monoidal
      rw [hlr]
      monoidal
    rw [reassoc_of% hunit, ← tensorHom_comp_tensorHom]
  rw [reassoc_of% h1, tensorHom_comp_tensorHom_assoc]
  have hR : ((ρ_ u).inv ≫ (u ◁ eId V b)) ≫ eComp V a b b = 𝟙 u := by
    rw [Category.assoc]; exact ePostComp_eId (V := V) a b
  have hL : ((λ_ v).inv ≫ (eId V c ▷ v)) ≫ eComp V c c d = 𝟙 v := by
    rw [Category.assoc]; exact ePreComp_eId (V := V) c d
  rw [hR, hL, id_tensorHom_id, Category.id_comp]

/-- The composite `centerForgetComp (centerLiftFunctor hbi adj1)` equals `F` on the nose. -/
noncomputable def centerLiftIsoF :
    F ≅ centerForgetComp (centerLiftFunctor hbi adj1) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    change F.map _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map _ -- unfold `Iso.refl` naturality
    rw [Category.comp_id, Category.id_comp])

private lemma bAdjLUnit_counit (x y : C) :
    bAdjLUnit hbi adj1 x (x ⟶[V] y) ≫
      ePostComp (V := V) x
        (homToOf ((biclosedAdjL hbi adj1 x).counit.app (ForgetEnrichment.of V y))) =
    𝟙 (x ⟶[V] y) := by
  have h := (biclosedAdjL hbi adj1 x).right_triangle_components (ForgetEnrichment.of V y)
  rw [biclosed_adjL_unit_app] at h
  exact h

/-- Explicit formula for the `(biclosedAdjL (a ⊗ b))`-mate of `vTensorHom a c b d`:
it factors through `centerLiftDeltaHom`, `centerHalfBraiding`, and the counits at `a` and `b`. -/
lemma biclosed_vTensorHom_mate_symm (a c b d : C) :
    ((biclosedAdjL hbi adj1 (VMonoidalCategory.vTensorObj V a b)).homEquiv
      ((a ⟶[V] c) ⊗ (b ⟶[V] d))
      (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c d))).symm
      (VMonoidalCategory.vTensorHom a c b d) =
    (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b) ◁
      centerLiftDeltaHom adj1 (a ⟶[V] c) (b ⟶[V] d)) ≫
    (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
      (F.obj (a ⟶[V] c)) (F.obj (b ⟶[V] d))).inv ≫
    (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
        (F.obj (a ⟶[V] c))).hom ≫
      (ForgetEnrichment.of V a ◁
        (centerHalfBraiding hbi adj1 (a ⟶[V] c) (ForgetEnrichment.of V b)).hom) ≫
      (α_ (ForgetEnrichment.of V a) (F.obj (a ⟶[V] c))
        (ForgetEnrichment.of V b)).inv) ▷ F.obj (b ⟶[V] d)) ≫
    (α_ (ForgetEnrichment.of V a ⊗ F.obj (a ⟶[V] c))
      (ForgetEnrichment.of V b) (F.obj (b ⟶[V] d))).hom ≫
    ((biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V c) ⊗ₘ
      (biclosedAdjL hbi adj1 b).counit.app (ForgetEnrichment.of V d)) := by
  let u := a ⟶[V] c
  let v := b ⟶[V] d
  let ab := VMonoidalCategory.vTensorObj V a b
  let cd := VMonoidalCategory.vTensorObj V c d
  let εac : ForgetEnrichment.of V a ⊗ F.obj u ⟶ ForgetEnrichment.of V c :=
    (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V c)
  let εbd : ForgetEnrichment.of V b ⊗ F.obj v ⟶ ForgetEnrichment.of V d :=
    (biclosedAdjL hbi adj1 b).counit.app (ForgetEnrichment.of V d)
  let mid : (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ⊗ F.obj u ⟶
      (ForgetEnrichment.of V a ⊗ F.obj u) ⊗ ForgetEnrichment.of V b :=
    (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (F.obj u)).hom ≫
      (ForgetEnrichment.of V a ◁ (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom) ≫
      (α_ (ForgetEnrichment.of V a) (F.obj u) (ForgetEnrichment.of V b)).inv
  apply ((biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V cd)).injective
  have hL : (biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V cd)
        (((biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V cd)).symm
          (VMonoidalCategory.vTensorHom a c b d)) =
      VMonoidalCategory.vTensorHom a c b d :=
    ((biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V cd)).apply_symm_apply _
  refine hL.trans (Eq.symm ?_)
  have hrew : (mid ▷ F.obj v) ≫
        (α_ (ForgetEnrichment.of V a ⊗ F.obj u) (ForgetEnrichment.of V b) (F.obj v)).hom ≫
        (εac ⊗ₘ εbd) =
      ((mid ≫ (εac ▷ ForgetEnrichment.of V b)) ▷ F.obj v) ≫
        (α_ (ForgetEnrichment.of V c) (ForgetEnrichment.of V b) (F.obj v)).hom ≫
        (ForgetEnrichment.of V c ◁ εbd) := by
    rw [tensorHom_def εac εbd, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
  change (biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V cd) -- unfold `mid`
      ((ForgetEnrichment.of V ab ◁ centerLiftDeltaHom adj1 u v) ≫
        (α_ (ForgetEnrichment.of V ab) (F.obj u) (F.obj v)).inv ≫
        (mid ▷ F.obj v) ≫
        (α_ (ForgetEnrichment.of V a ⊗ F.obj u) (ForgetEnrichment.of V b) (F.obj v)).hom ≫
        (εac ⊗ₘ εbd)) = VMonoidalCategory.vTensorHom a c b d
  rw [hrew, ← Category.assoc (ForgetEnrichment.of V ab ◁ _),
    Adjunction.homEquiv_naturality_right,
    vMonoidal_oplaxAssoc_eq_whiskerLeft_delta hbi adj1 ab u v]
  let g1 : ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (F.obj u))) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c b) :=
    mid ≫ (εac ▷ ForgetEnrichment.of V b)
  let g2 : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
      (VMonoidalCategory.vTensorObj V c b) (ForgetEnrichment.to V (F.obj v))) ⟶
      ForgetEnrichment.of V cd :=
    (α_ (ForgetEnrichment.of V c) (ForgetEnrichment.of V b) (F.obj v)).hom ≫
      (ForgetEnrichment.of V c ◁ εbd) -- unfold `repFunctor.map` as `ePostComp`
  change ((bAdjLUnit hbi adj1 ab u ⊗ₘ
      bAdjLUnit hbi adj1
        (VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (F.obj u))) v) ≫
    eComp V ab (VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (F.obj u)))
      (VMonoidalCategory.vTensorObj V
        (VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (F.obj u)))
        (ForgetEnrichment.to V (F.obj v)))) ≫
    ePostComp (V := V) ab (homToOf ((g1 ▷ F.obj v) ≫ g2)) =
    VMonoidalCategory.vTensorHom a c b d
  rw [← ePostComp_homToOf_comp, Category.assoc, eComp_ePostComp_eq_whiskerLeft_assoc,
    ← id_tensorHom (ab ⟶[V]
      VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (F.obj u))),
    tensorHom_comp_tensorHom_assoc, Category.comp_id,
    bAdjLUnit_ePostComp_whiskerRight hbi adj1 g1 v]
  dsimp only [ForgetEnrichment.to_of]
  rw [← Category.assoc (bAdjLUnit hbi adj1 ab u ⊗ₘ _), tensorHom_ePreComp_eComp,
    Category.assoc, eComp_ePostComp_eq_whiskerLeft,
    ← id_tensorHom (ab ⟶[V] VMonoidalCategory.vTensorObj V c b),
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hFac2 : bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V c b) v ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V c b) (homToOf g2) =
      (vTensorLeft V c).map b d := by
    have hstep1 : bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V c b) v ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V c b) (homToOf g2) =
        (bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V c b) v ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V c b)
            (homToOf (VMonoidalCategory.vAssociator (V := V) c b
              (ForgetEnrichment.to V (F.obj v))).hom)) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V c b)
          (homToOf (a := VMonoidalCategory.vTensorObj V c
              (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v))))
            (b := VMonoidalCategory.vTensorObj V c d) (ForgetEnrichment.of V c ◁ εbd)) := by
      rw [Category.assoc, ePostComp_homToOf_comp]; rfl
    exact hstep1.trans <|
      (congrArg (· ≫ _) (bAdjLUnit_tensor_ePostComp_assoc hbi adj1 c b v)).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (bAdjLUnit hbi adj1 b v ≫ ·) (vTensorLeft_map_ePostComp εbd).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (bAdjLUnit_counit hbi adj1 b d)).trans (Category.id_comp _)
  have hFac1 : bAdjLUnit hbi adj1 ab u ≫ ePostComp (V := V) ab (homToOf g1) =
      (vTensorRight V b).map a c := by
    have hstep1 : bAdjLUnit hbi adj1 ab u ≫ ePostComp (V := V) ab (homToOf g1) =
        (((bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V a b) u ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (VMonoidalCategory.vAssociator (V := V) a b
              (ForgetEnrichment.to V (F.obj u))).hom)) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (a := VMonoidalCategory.vTensorObj V a
                (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj u))))
              (b := VMonoidalCategory.vTensorObj V a
                (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u)) b))
              (ForgetEnrichment.of V a ◁
                (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom))) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (VMonoidalCategory.vAssociator (V := V) a
              (ForgetEnrichment.to V (F.obj u)) b).inv)) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (a := VMonoidalCategory.vTensorObj V
                (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))) b)
              (b := VMonoidalCategory.vTensorObj V c b) (εac ▷ ForgetEnrichment.of V b)) := by
      simp only [Category.assoc, ePostComp_homToOf_comp]
      dsimp only [ab, g1, mid]
      simp only [Category.assoc]
      rfl
    have h12 : (bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V a b) u ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (VMonoidalCategory.vAssociator (V := V) a b
              (ForgetEnrichment.to V (F.obj u))).hom)) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
            (homToOf (a := VMonoidalCategory.vTensorObj V a
                (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj u))))
              (b := VMonoidalCategory.vTensorObj V a
                (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u)) b))
              (ForgetEnrichment.of V a ◁
                (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom)) =
        bAdjRUnit adj1 b u ≫ (vTensorLeft V a).map b
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u)) b) :=
      (congrArg (· ≫ _) (bAdjLUnit_tensor_ePostComp_assoc hbi adj1 a b u)).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (bAdjLUnit hbi adj1 b u ≫ ·)
        (vTensorLeft_map_ePostComp
          (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ _) (centerHalfBraiding_hom_mate hbi adj1 u (ForgetEnrichment.of V b))
    exact hstep1.trans <|
      (congrArg (fun k => (k ≫ _) ≫ _) h12).trans <|
      (congrArg (· ≫ _)
        ((Category.assoc _ _ _).trans
          (bAdjRUnit_vTensorLeft_ePostComp_assocInv hbi adj1 a b u))).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (bAdjLUnit hbi adj1 a u ≫ ·) (vTensorRight_map_ePostComp εac).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (bAdjLUnit_counit hbi adj1 a c)).trans (Category.id_comp _)
  exact (congrArg (· ≫ eComp V ab (VMonoidalCategory.vTensorObj V c b) cd)
    (congrArg₂ (· ⊗ₘ ·) hFac1 hFac2)).trans (vTensorRight_tensor_vTensorLeft_comp a c b d)

private noncomputable def roundTripToMap (a b : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    (a ⟶[V] b) ⟶
      (CenterQuotient.of (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
        (ForgetEnrichment.of V a) ⟶[V]
        CenterQuotient.of (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
          (ForgetEnrichment.of V b)) :=
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  qMate (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
    ((biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b))

private noncomputable def roundTripFromMap (a b : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    (CenterQuotient.of (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
        (ForgetEnrichment.of V a) ⟶[V]
      CenterQuotient.of (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
        (ForgetEnrichment.of V b)) ⟶ (a ⟶[V] b) :=
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  (biclosedAdjL hbi adj1 a).homEquiv _ (ForgetEnrichment.of V b)
    (qCounit (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
      (ForgetEnrichment.of V a) (ForgetEnrichment.of V b))

private lemma roundTrip_toMap_symm (a b : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    qMateSymm (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
      (roundTripToMap hbi adj1 a b) =
      (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b) :=
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  qMateSymm_qMate (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)) _

private lemma biclosedAdjL_homEquiv_symm_eq {a b : C} {v : V} (g : v ⟶ (a ⟶[V] b)) :
    ((biclosedAdjL hbi adj1 a).homEquiv v (ForgetEnrichment.of V b)).symm g =
      (ForgetEnrichment.of V a ◁ F.map g) ≫
        (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b) :=
  (biclosedAdjL hbi adj1 a).homEquiv_counit (X := v) (Y := ForgetEnrichment.of V b) g

private lemma roundTrip_toFrom (a b : C) :
    roundTripToMap hbi adj1 a b ≫ roundTripFromMap hbi adj1 a b = 𝟙 (a ⟶[V] b) := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  apply ((biclosedAdjL hbi adj1 a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)).symm.injective
  rw [biclosedAdjL_homEquiv_symm_eq hbi adj1 (roundTripToMap hbi adj1 a b ≫
      roundTripFromMap hbi adj1 a b),
    biclosedAdjL_homEquiv_symm_eq hbi adj1 (𝟙 (a ⟶[V] b)), F.map_comp, whiskerLeft_comp,
    F.map_id, whiskerLeft_id]
  have hfm : (ForgetEnrichment.of V a ◁ F.map (roundTripFromMap hbi adj1 a b)) ≫
        (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b) =
      qCounit FZ adjFZ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) := by
    rw [← biclosedAdjL_homEquiv_symm_eq hbi adj1 (roundTripFromMap hbi adj1 a b)]
    exact ((biclosedAdjL hbi adj1 a).homEquiv _ (ForgetEnrichment.of V b)).symm_apply_apply _
  exact (Category.assoc _ _ _).trans <|
    (congrArg ((ForgetEnrichment.of V a ◁ F.map (roundTripToMap hbi adj1 a b)) ≫ ·) hfm).trans <|
    (roundTrip_toMap_symm hbi adj1 a b).trans (Category.id_comp _).symm

private lemma roundTrip_fromTo (a b : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    let FZ := centerLiftFunctor hbi adj1
    let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
    roundTripFromMap hbi adj1 a b ≫ roundTripToMap hbi adj1 a b =
      𝟙 (CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V a) ⟶[V]
        CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V b)) := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  apply qMateSymm_injective FZ adjFZ
  rw [qMateSymm_comp_left, roundTrip_toMap_symm hbi adj1, qMateSymm_id] -- unfold `centerForgetComp`
  change (ForgetEnrichment.of V a ◁ F.map (roundTripFromMap hbi adj1 a b)) ≫
      (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b) = _
  rw [← biclosedAdjL_homEquiv_symm_eq hbi adj1 (roundTripFromMap hbi adj1 a b)]
  exact ((biclosedAdjL hbi adj1 a).homEquiv _ (ForgetEnrichment.of V b)).symm_apply_apply _

private lemma roundTrip_toId (a : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    eId V a ≫ roundTripToMap hbi adj1 a a =
      eId V (CenterQuotient.of (centerLiftFunctor hbi adj1)
        (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)) (ForgetEnrichment.of V a)) := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  apply qMateSymm_injective (centerLiftFunctor hbi adj1)
    (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
  rw [qMateSymm_comp_left, roundTrip_toMap_symm hbi adj1, qMateSymm_eId]
  apply ((biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)).injective
  have hL : (biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)
        ((ForgetEnrichment.of V a ◁ F.map (eId V a)) ≫
          (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V a)) = eId V a := by
    rw [← biclosedAdjL_homEquiv_symm_eq hbi adj1 (eId V a)]
    exact ((biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)).apply_symm_apply _
  exact hL.trans (biclosed_adjL_homEquiv_eta hbi adj1 a).symm

private lemma roundTrip_toComp (a b c : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    let FZ := centerLiftFunctor hbi adj1
    let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
    eComp V a b c ≫ roundTripToMap hbi adj1 a c =
      (roundTripToMap hbi adj1 a b ⊗ₘ roundTripToMap hbi adj1 b c) ≫
        eComp V (CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V a))
          (CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V b))
          (CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V c)) := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  let u := a ⟶[V] b
  let v := b ⟶[V] c
  let εab : ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))) ⟶
      ForgetEnrichment.of V b := (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b)
  let εbc : ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v))) ⟶
      ForgetEnrichment.of V c := (biclosedAdjL hbi adj1 b).counit.app (ForgetEnrichment.of V c)
  apply qMateSymm_injective FZ adjFZ
  rw [qMateSymm_comp_left, roundTrip_toMap_symm hbi adj1, qMateSymm_tensorHom_comp_eComp,
    roundTrip_toMap_symm hbi adj1, roundTrip_toMap_symm hbi adj1]
  apply ((biclosedAdjL hbi adj1 a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)).injective
  have hL : (biclosedAdjL hbi adj1 a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)
        ((ForgetEnrichment.of V a ◁ F.map (eComp V a b c)) ≫
          (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V c)) = eComp V a b c := by
    rw [← biclosedAdjL_homEquiv_symm_eq hbi adj1 (eComp V a b c)]
    exact ((biclosedAdjL hbi adj1 a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)).apply_symm_apply _
  have hR : (biclosedAdjL hbi adj1 a).homEquiv (u ⊗ v) (ForgetEnrichment.of V c)
        ((ForgetEnrichment.of V a ◁ centerLiftDeltaHom adj1 u v) ≫
          (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv ≫
          (εab ▷ F.obj v) ≫ εbc) = eComp V a b c := by
    rw [← Category.assoc (ForgetEnrichment.of V a ◁ _),
      Adjunction.homEquiv_naturality_right,
      vMonoidal_oplaxAssoc_eq_whiskerLeft_delta hbi adj1 a u v] -- unfold `ePostComp`
    change ((bAdjLUnit hbi adj1 a u ⊗ₘ
        bAdjLUnit hbi adj1
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))) v) ≫
      eComp V a (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u)))
        (VMonoidalCategory.vTensorObj V
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u)))
          (ForgetEnrichment.to V (F.obj v)))) ≫
      ePostComp (V := V) a (homToOf ((εab ▷ F.obj v) ≫ εbc)) = eComp V a b c
    rw [← ePostComp_homToOf_comp, Category.assoc, eComp_ePostComp_eq_whiskerLeft_assoc,
      ← id_tensorHom (a ⟶[V] VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))),
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      bAdjLUnit_ePostComp_whiskerRight hbi adj1 εab v]
    dsimp only [ForgetEnrichment.to_of]
    rw [← Category.assoc (bAdjLUnit hbi adj1 a u ⊗ₘ _), tensorHom_ePreComp_eComp]
    rw [bAdjLUnit_counit hbi adj1 a b, Category.assoc, eComp_ePostComp_eq_whiskerLeft,
      ← id_tensorHom u, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      bAdjLUnit_counit hbi adj1 b c, id_tensorHom_id, Category.id_comp]
  exact hL.trans hR.symm

private lemma roundTrip_homToOf_toMap {a b : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    homToOf f ≫ roundTripToMap hbi adj1 a b =
      qHomToV (centerLiftFunctor hbi adj1) (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)) f := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  apply qMateSymm_injective (centerLiftFunctor hbi adj1)
    (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
  rw [qMateSymm_comp_left, roundTrip_toMap_symm hbi adj1, qMateSymm_qHomToV]
  apply ((biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V b)).injective
  have hL : (biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V b)
        ((ForgetEnrichment.of V a ◁ F.map (homToOf f)) ≫
          (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V b)) = homToOf f := by
    rw [← biclosedAdjL_homEquiv_symm_eq hbi adj1 (homToOf f)]
    exact ((biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V b)).apply_symm_apply _
  have hR : (biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V b)
        ((ForgetEnrichment.of V a ◁ (centerLiftEtaIso adj1).hom) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom ≫ f) = homToOf f := by
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right] -- unfold `ePostComp`
    change ((biclosedAdjL hbi adj1 a).homEquiv (𝟙_ V) (ForgetEnrichment.of V a)
        ((ForgetEnrichment.of V a ◁ (centerLiftEtaIso adj1).hom) ≫
          (ρ_ (ForgetEnrichment.of V a)).hom)) ≫
        ePostComp (V := V) a (homToOf f) = homToOf f
    rw [biclosed_adjL_homEquiv_eta hbi adj1 a]
    exact eId_comp_ePostComp (homToOf f)
  exact hL.trans hR.symm

private lemma roundTrip_toTensorNat (a b c d : C) :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    let FZ := centerLiftFunctor hbi adj1
    let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
    VMonoidalCategory.vTensorHom a c b d ≫
        roundTripToMap hbi adj1 (VMonoidalCategory.vTensorObj V a b)
          (VMonoidalCategory.vTensorObj V c d) =
      (roundTripToMap hbi adj1 a c ⊗ₘ roundTripToMap hbi adj1 b d) ≫
        qTensorHom FZ adjFZ (ForgetEnrichment.of V a) (ForgetEnrichment.of V c)
          (ForgetEnrichment.of V b) (ForgetEnrichment.of V d) := by
  let _ : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  apply qMateSymm_injective (centerLiftFunctor hbi adj1)
    (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))
  rw [qMateSymm_comp_left, roundTrip_toMap_symm hbi adj1, qMateSymm_tensorHom_comp_qTensorHom,
    roundTrip_toMap_symm hbi adj1, roundTrip_toMap_symm hbi adj1]
  exact (biclosedAdjL_homEquiv_symm_eq hbi adj1
      (VMonoidalCategory.vTensorHom a c b d)).symm.trans
    (biclosed_vTensorHom_mate_symm hbi adj1 a c b d)

private noncomputable def roundTripToVM :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    VMonoidalFunctor V C (CenterQuotient (centerLiftFunctor hbi adj1)
      (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))) := by
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  let toVF : EnrichedFunctor V C (CenterQuotient FZ adjFZ) :=
    { obj := fun a => CenterQuotient.of FZ adjFZ (ForgetEnrichment.of V a)
      map := roundTripToMap hbi adj1
      map_id := roundTrip_toId hbi adj1
      map_comp := roundTrip_toComp hbi adj1 }
  have hToForget : ∀ {a b : C} (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b),
      toVF.forget.map f = qForgetHom FZ adjFZ f := fun f => by
    apply forgetEnrichment_hom_ext (V := V) -- unfold `forget.map`
    change homToOf f ≫ roundTripToMap hbi adj1 _ _ = qHomToV FZ adjFZ f
    exact roundTrip_homToOf_toMap hbi adj1 f
  exact
    { toVFunctor := toVF
      vUnitIso := Iso.refl _
      vTensorIso := fun _ _ => Iso.refl _
      vTensorIso_natural := fun a b c d => by -- unfold `vTensorIso`
        change VMonoidalCategory.vTensorHom a c b d ≫ roundTripToMap hbi adj1 _ _ ≫
            ePostComp (V := V) _ (homToOf (𝟙 _)) =
          (roundTripToMap hbi adj1 a c ⊗ₘ roundTripToMap hbi adj1 b d) ≫
            qTensorHom FZ adjFZ _ _ _ _ ≫ ePreComp (V := V) (homToOf (𝟙 _)) _
        rw [ePostComp_homToOf_id, ePreComp_homToOf_id, Category.comp_id, Category.comp_id]
        exact roundTrip_toTensorNat hbi adj1 a b c d
      vAssociativity := fun a b c => by
        let fa := ForgetEnrichment.of V (toVF.obj a)
        let fb := ForgetEnrichment.of V (toVF.obj b)
        let fc := ForgetEnrichment.of V (toVF.obj c) -- unfold `vAssociativity`
        change toVF.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom ≫
            𝟙 (fa ⊗ (fb ⊗ fc)) ≫ (fa ◁ 𝟙 (fb ⊗ fc)) =
          𝟙 ((fa ⊗ fb) ⊗ fc) ≫ (𝟙 (fa ⊗ fb) ▷ fc) ≫
            (VMonoidalCategory.vAssociator (V := V) (toVF.obj a) (toVF.obj b) (toVF.obj c)).hom
        rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (congrArg (toVF.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom ≫ ·)
            (Category.id_comp _)).trans <|
          (Category.comp_id _).trans (hToForget (VMonoidalCategory.vAssociator (V := V) a b c).hom)
      vLeftUnitality := fun a => by
        let f1 := ForgetEnrichment.of V (toVF.obj (VMonoidalCategory.vUnit V))
        let fa := ForgetEnrichment.of V (toVF.obj a) -- unfold `vLeftUnitality`
        change 𝟙 (f1 ⊗ fa) ≫ (𝟙 f1 ▷ fa) ≫
            (VMonoidalCategory.vLeftUnitor (V := V) (toVF.obj a)).hom =
          toVF.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom
        rw [id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (hToForget (VMonoidalCategory.vLeftUnitor (V := V) a).hom).symm
      vRightUnitality := fun a => by
        let f1 := ForgetEnrichment.of V (toVF.obj (VMonoidalCategory.vUnit V))
        let fa := ForgetEnrichment.of V (toVF.obj a) -- unfold `vRightUnitality`
        change 𝟙 (fa ⊗ f1) ≫ (fa ◁ 𝟙 f1) ≫
            (VMonoidalCategory.vRightUnitor (V := V) (toVF.obj a)).hom =
          toVF.forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom
        rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (hToForget (VMonoidalCategory.vRightUnitor (V := V) a).hom).symm }

private noncomputable def roundTripFromVM :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    VMonoidalFunctor V (CenterQuotient (centerLiftFunctor hbi adj1)
      (adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1))) C := by
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ := adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  let fromMap := roundTripFromMap hbi adj1
  have hToFrom := roundTrip_toFrom hbi adj1
  have hFromTo := roundTrip_fromTo hbi adj1
  let fromVF : EnrichedFunctor V (CenterQuotient FZ adjFZ) C :=
    { obj := fun x => ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
      map := fun x y => fromMap (ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x))
        (ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y))
      map_id := fun x => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        have h := congrArg (· ≫ fromMap a a) (roundTrip_toId hbi adj1 a).symm
        rw [Category.assoc, hToFrom, Category.comp_id] at h
        exact h
      map_comp := fun x y z => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        let b := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y)
        let c := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ z)
        have h := congrArg (fun k => (fromMap a b ⊗ₘ fromMap b c) ≫ k ≫ fromMap a c)
          (roundTrip_toComp hbi adj1 a b c).symm
        simp only [Category.assoc] at h
        rw [hToFrom, Category.comp_id, tensorHom_comp_tensorHom_assoc, hFromTo, hFromTo,
          id_tensorHom_id, Category.id_comp] at h
        exact h }
  have hFromForget : ∀ {a b : C} (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b),
      fromVF.forget.map (qForgetHom FZ adjFZ f) = f := fun {a b} f => by
    apply forgetEnrichment_hom_ext (V := V) -- unfold `forget.map`
    change qHomToV FZ adjFZ f ≫ fromMap a b = homToOf f
    rw [← roundTrip_homToOf_toMap hbi adj1 f, Category.assoc, hToFrom, Category.comp_id]
  exact
    { toVFunctor := fromVF
      vUnitIso := Iso.refl _
      vTensorIso := fun _ _ => Iso.refl _
      vTensorIso_natural := fun x y z w => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        let b := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y)
        let c := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ z)
        let d := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ w) -- unfold `vTensorIso`
        change qTensorHom FZ adjFZ _ _ _ _ ≫ fromMap _ _ ≫ ePostComp (V := V) _ (homToOf (𝟙 _)) =
          (fromMap a c ⊗ₘ fromMap b d) ≫ VMonoidalCategory.vTensorHom a c b d ≫
            ePreComp (V := V) (homToOf (𝟙 _)) _
        rw [ePostComp_homToOf_id, ePreComp_homToOf_id, Category.comp_id, Category.comp_id]
        have h := congrArg (fun k => (fromMap a c ⊗ₘ fromMap b d) ≫ k ≫
            fromMap (VMonoidalCategory.vTensorObj V a b) (VMonoidalCategory.vTensorObj V c d))
          (roundTrip_toTensorNat hbi adj1 a b c d).symm
        simp only [Category.assoc] at h
        rw [hToFrom, Category.comp_id, tensorHom_comp_tensorHom_assoc, hFromTo, hFromTo,
          id_tensorHom_id, Category.id_comp] at h
        exact h
      vAssociativity := fun x y z => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        let b := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y)
        let c := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ z)
        let fa := ForgetEnrichment.of V a
        let fb := ForgetEnrichment.of V b
        let fc := ForgetEnrichment.of V c -- unfold `vAssociativity`
        change fromVF.forget.map (qForgetHom FZ adjFZ
            (VMonoidalCategory.vAssociator (V := V) a b c).hom) ≫
            𝟙 (fa ⊗ (fb ⊗ fc)) ≫ (fa ◁ 𝟙 (fb ⊗ fc)) =
          𝟙 ((fa ⊗ fb) ⊗ fc) ≫ (𝟙 (fa ⊗ fb) ▷ fc) ≫
            (VMonoidalCategory.vAssociator (V := V) a b c).hom
        rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (congrArg (fromVF.forget.map (qForgetHom FZ adjFZ
              (VMonoidalCategory.vAssociator (V := V) a b c).hom) ≫ ·)
            (Category.id_comp _)).trans <|
          (Category.comp_id _).trans
            (hFromForget (VMonoidalCategory.vAssociator (V := V) a b c).hom)
      vLeftUnitality := fun x => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        dsimp only [Iso.refl_hom]
        exact (Category.id_comp _).trans <|
          (congrArg (· ≫ (VMonoidalCategory.vLeftUnitor (V := V) a).hom)
            (id_whiskerRight _ _)).trans <|
          (Category.id_comp _).trans
            (hFromForget (VMonoidalCategory.vLeftUnitor (V := V) a).hom).symm
      vRightUnitality := fun x => by
        let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
        dsimp only [Iso.refl_hom]
        exact (Category.id_comp _).trans <|
          (congrArg (· ≫ (VMonoidalCategory.vRightUnitor (V := V) a).hom)
            (whiskerLeft_id _ _)).trans <|
          (Category.id_comp _).trans
            (hFromForget (VMonoidalCategory.vRightUnitor (V := V) a).hom).symm }

omit [BraidedCategory V] in
private lemma roundTrip_homOf_eId {D : Type uC} [EnrichedCategory V D] (x : D) :
    ForgetEnrichment.homOf V (eId V x) = 𝟙 (ForgetEnrichment.of V x) := by
  apply forgetEnrichment_hom_ext (V := V)
  rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]
  rfl

/-- Round-trip 1 (Theorem 1.1 / 6.9, `C ≃_V C^V // F^Z`): every centrally closed `V`-monoidal
category `C` with `adj1 : F ⊣ repFunctor V C (vUnit V)` is `V`-monoidally equivalent to the
center quotient `CenterQuotient (centerLiftFunctor hbi adj1) adjFZ`. -/
noncomputable def vMonoidalRoundTripEquiv :
    letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
    let adjFZ : centerForgetComp (centerLiftFunctor hbi adj1) ⊣
        repFunctor V C (VMonoidalCategory.vUnit V) :=
      adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
    VMonoidalEquivalence V C (CenterQuotient (centerLiftFunctor hbi adj1) adjFZ) := by
  letI : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ : centerForgetComp FZ ⊣ repFunctor V C (VMonoidalCategory.vUnit V) :=
    adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  let toVM := roundTripToVM hbi adj1
  let fromVM := roundTripFromVM hbi adj1
  have hToFrom := roundTrip_toFrom hbi adj1
  have hFromTo := roundTrip_fromTo hbi adj1
  refine
    { functor := toVM
      inverse := fromVM
      unitIso :=
        { toVNatIso :=
            { hom :=
                { app := fun a => eId V a
                  naturality := fun a b => by -- unfold `unitIso.hom` nat.
                    change 𝟙 (a ⟶[V] b) ≫ ePostComp (V := V) a (eId V b) =
                      (roundTripToMap hbi adj1 a b ≫ roundTripFromMap hbi adj1 a b) ≫
                        ePreComp (V := V) (eId V a) b
                    rw [hToFrom, ePostComp_eId, ePreComp_eId] }
              inv :=
                { app := fun a => eId V a
                  naturality := fun a b => by -- unfold `unitIso.inv` nat.
                    change (roundTripToMap hbi adj1 a b ≫ roundTripFromMap hbi adj1 a b) ≫
                        ePostComp (V := V) a (eId V b) =
                      𝟙 (a ⟶[V] b) ≫ ePreComp (V := V) (eId V a) b
                    rw [hToFrom, ePostComp_eId, ePreComp_eId] }
              hom_inv_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a
              inv_hom_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a }
          vUnit := by
            let o1 := ForgetEnrichment.of V (VMonoidalCategory.vUnit (V := V) (C := C))
            have hid := roundTrip_homOf_eId (V := V) (VMonoidalCategory.vUnit (V := V) (C := C))
            have hmap : fromVM.toVFunctor.forget.map
                (𝟙 (ForgetEnrichment.of V (toVM.toVFunctor.obj (VMonoidalCategory.vUnit V)))) =
                𝟙 o1 :=
              fromVM.toVFunctor.forget.map_id _
            exact (congrArg₂ (· ≫ ·) hid
                ((congrArg (· ≫ 𝟙 o1) hmap).trans (Category.id_comp _))).trans
              (Category.id_comp _)
          vTensor := fun a b => by
            let ob := ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)
            have hmap : fromVM.toVFunctor.forget.map
                (𝟙 (ForgetEnrichment.of V
                  (toVM.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)))) = 𝟙 ob :=
              fromVM.toVFunctor.forget.map_id _
            exact (congrArg₂ (· ≫ ·) (roundTrip_homOf_eId (VMonoidalCategory.vTensorObj V a b))
                ((congrArg (· ≫ 𝟙 ob) hmap).trans (Category.id_comp _))).trans <|
              (Category.id_comp _).trans <|
              (Category.id_comp _).symm.trans <|
              congrArg (𝟙 ob ≫ ·)
                ((id_tensorHom_id _ _).symm.trans
                  (congrArg₂ (· ⊗ₘ ·) (roundTrip_homOf_eId a).symm (roundTrip_homOf_eId b).symm)) }
      counitIso :=
        { toVNatIso :=
            { hom :=
                { app := fun x => eId (C := CenterQuotient FZ adjFZ) V x
                  naturality := fun x y => by
                    let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
                    let b := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y)
                    exact (congrArg (· ≫ ePostComp (V := V) (C := CenterQuotient FZ adjFZ) x
                          (eId (C := CenterQuotient FZ adjFZ) V y)) (hFromTo a b)).trans <|
                      (Category.id_comp _).trans <|
                      (ePostComp_eId (V := V) (C := CenterQuotient FZ adjFZ) x y).trans <|
                      (ePreComp_eId (V := V) (C := CenterQuotient FZ adjFZ) x y).symm.trans
                        (Category.id_comp _).symm }
              inv :=
                { app := fun x => eId (C := CenterQuotient FZ adjFZ) V x
                  naturality := fun x y => by
                    let a := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ x)
                    let b := ForgetEnrichment.to V (CenterQuotient.to FZ adjFZ y)
                    exact (Category.id_comp _).trans <|
                      (ePostComp_eId (V := V) (C := CenterQuotient FZ adjFZ) x y).trans <|
                      (ePreComp_eId (V := V) (C := CenterQuotient FZ adjFZ) x y).symm.trans <|
                      (Category.id_comp _).symm.trans
                        (congrArg (· ≫ ePreComp (V := V) (C := CenterQuotient FZ adjFZ)
                          (eId (C := CenterQuotient FZ adjFZ) V x) y) (hFromTo a b).symm) }
              hom_inv_id := by ext x; exact VNatIso.eId_comp_eId (V := V) x
              inv_hom_id := by ext x; exact VNatIso.eId_comp_eId (V := V) x }
          vUnit := by
            let o1 := ForgetEnrichment.of V
              (VMonoidalCategory.vUnit (V := V) (C := CenterQuotient FZ adjFZ))
            have hid := roundTrip_homOf_eId (V := V)
              (VMonoidalCategory.vUnit (V := V) (C := CenterQuotient FZ adjFZ))
            have hmap : toVM.toVFunctor.forget.map
                (𝟙 (ForgetEnrichment.of V (fromVM.toVFunctor.obj
                  (VMonoidalCategory.vUnit (V := V) (C := CenterQuotient FZ adjFZ))))) = 𝟙 o1 :=
              toVM.toVFunctor.forget.map_id _
            exact congrArg (· ≫ 𝟙 o1) (hid.trans hmap.symm)
          vTensor := fun x y => by
            let oxy := ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x y)
            have hmap : toVM.toVFunctor.forget.map
                (𝟙 (ForgetEnrichment.of V
                  (fromVM.toVFunctor.obj (VMonoidalCategory.vTensorObj V x y)))) = 𝟙 oxy :=
              toVM.toVFunctor.forget.map_id _
            exact (congrArg (· ≫ 𝟙 oxy)
                (roundTrip_homOf_eId (VMonoidalCategory.vTensorObj V x y))).trans <|
              (Category.id_comp _).trans <|
              (Category.id_comp _).symm.trans <|
              congrArg₂ (· ≫ ·)
                ((Category.id_comp _).symm.trans (congrArg (· ≫ 𝟙 oxy) hmap.symm))
                ((id_tensorHom_id _ _).symm.trans
                  (congrArg₂ (· ⊗ₘ ·) (roundTrip_homOf_eId x).symm
                    (roundTrip_homOf_eId y).symm)) } }

end RoundTrip1

/-! ### Round-Trip 2: `F^Z ⋙ Z(E) ≅ (T // F^Z)^Z` -/

section RoundTrip2

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [MonoidalClosed T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
variable {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)

private lemma qMateSymm_centerQuotient_repUnit_adj_unit (v : V) :
    qMateSymm FZ adj ((centerQuotientRepUnitAdj FZ adj).unit.app v) =
      (λ_ ((centerForgetComp FZ).obj v)).hom := by
  let e1 := enrichedOfOplaxLeftAdj (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R)
    (qAdjL FZ adj) (EnrichedOfOplax.of V (CenterOplaxMod.of FZ (𝟙_ T)))
  have hu : (centerQuotientRepUnitAdj FZ adj).unit.app v =
      e1.unit.app v ≫
        (repFunctor V (CenterQuotient FZ adj) (VMonoidalCategory.vUnit V)).map
          ((centerQuotientForgetEquiv FZ adj).functor.map
            (λ_ ((centerForgetComp FZ).obj v)).hom) := rfl
  rw [hu]
  have he1 : qMateSymm FZ adj (e1.unit.app v) = 𝟙 (𝟙_ T ⊗ (centerForgetComp FZ).obj v) := by
    let := enrichedOfOplaxRightModule (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R)
      (qAdjL FZ adj)
    let eqv := moduleToForgetEquiv (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R) (qAdjL FZ adj)
    let m0 : CenterOplaxMod FZ :=
      (OplaxRightModule.actFunctor (V := V)
        (EnrichedOfOplax.to V (EnrichedOfOplax.of V (CenterOplaxMod.of FZ (𝟙_ T))))).obj v
    let Y := eqv.functor.obj m0
    have hu1 : e1.unit.app v = e1.homEquiv v Y (𝟙 Y) := by
      rw [Adjunction.homEquiv_unit]
      exact (Category.comp_id _).symm.trans
        (congrArg (e1.unit.app v ≫ ·)
          ((repFunctor V (EnrichedOfOplax V (CenterOplaxMod FZ))
            (EnrichedOfOplax.of V (CenterOplaxMod.of FZ (𝟙_ T)))).map_id Y).symm)
    have hcomp : e1.homEquiv v Y (𝟙 Y) =
        ((qAdjL FZ adj (EnrichedOfOplax.to V
          (EnrichedOfOplax.of V (CenterOplaxMod.of FZ (𝟙_ T))))).homEquiv v _
            (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y))) ≫ 𝟙 _ := by
      dsimp only [e1, enrichedOfOplaxLeftAdj]
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
      rfl
    have hms : qMateSymm FZ adj
          ((qAdjL FZ adj (EnrichedOfOplax.to V
            (EnrichedOfOplax.of V (CenterOplaxMod.of FZ (𝟙_ T))))).homEquiv v _
              (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y))) =
        (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y) :
          𝟙_ T ⊗ (centerForgetComp FZ).obj v ⟶ 𝟙_ T ⊗ (centerForgetComp FZ).obj v) :=
      qMateSymm_qMate FZ adj _
    have hstep : qMateSymm FZ adj (e1.unit.app v) =
        (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y) :
          𝟙_ T ⊗ (centerForgetComp FZ).obj v ⟶ 𝟙_ T ⊗ (centerForgetComp FZ).obj v) :=
      ((congrArg (qMateSymm FZ adj) (hu1.trans (hcomp.trans (Category.comp_id _))))).trans hms
    have heqv_hom : (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y) :
        𝟙_ T ⊗ (centerForgetComp FZ).obj v ⟶ 𝟙_ T ⊗ (centerForgetComp FZ).obj v) =
        𝟙 (𝟙_ T ⊗ (centerForgetComp FZ).obj v) := by
      have h1 : eqv.toAdjunction.homEquiv m0 Y (𝟙 Y) = eqv.toAdjunction.unit.app m0 :=
        (Adjunction.homEquiv_unit eqv.toAdjunction m0 Y (𝟙 Y)).trans <|
          (congrArg (eqv.toAdjunction.unit.app m0 ≫ ·) (eqv.inverse.map_id Y)).trans
            (Category.comp_id _) -- unfold `m0` type
      change (eqv.toAdjunction.homEquiv m0 Y (𝟙 Y) : m0 ⟶ m0) = 𝟙 m0
      rw [h1]
      dsimp only [eqv, moduleToForgetEquiv]
      rfl
    exact hstep.trans heqv_hom
  let e1u : v ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V]
      CenterQuotient.of FZ adj (𝟙_ T ⊗ (centerForgetComp FZ).obj v)) := e1.unit.app v -- unfold
  change qMateSymm FZ adj (e1u ≫
      ePostComp (V := V) (CenterQuotient.of FZ adj (𝟙_ T))
        (qHomToV FZ adj (λ_ ((centerForgetComp FZ).obj v)).hom)) = _
  rw [qMateSymm_comp_ePostComp FZ adj e1u (λ_ ((centerForgetComp FZ).obj v)).hom]
  exact (congrArg (· ≫ (λ_ ((centerForgetComp FZ).obj v)).hom) he1).trans (Category.id_comp _)

private lemma qMateSymm_bAdjLUnit_centerQuotient (a : T)
    {Ra : EnrichedFunctor V (CenterQuotient FZ adj) (CenterQuotient FZ adj)}
    (hL : VAdjunction (vTensorLeft V (CenterQuotient.of FZ adj a)) Ra) (v : V) :
    qMateSymm FZ adj
        (adjLUnit (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) hL v) =
      𝟙 (a ⊗ (centerForgetComp FZ).obj v) := by
  let fv := (centerForgetComp FZ).obj v
  let f1 := (centerForgetComp FZ).obj (𝟙_ V)
  let uq : v ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V] CenterQuotient.of FZ adj fv) :=
    (centerQuotientRepUnitAdj FZ adj).unit.app v
  rw [closed_adjL_unit_tensor_eq] -- unfold `vTensorHom`/`vRightUnitor`
  change qMateSymm FZ adj ((λ_ v).inv ≫
      (eId V (CenterQuotient.of FZ adj a) ⊗ₘ uq) ≫
      qTensorHom FZ adj a a (𝟙_ T) fv ≫
      ePreComp (V := V) (qHomToV FZ adj (ρ_ a).inv) (CenterQuotient.of FZ adj (a ⊗ fv))) = _
  rw [← Category.assoc (eId V (CenterQuotient.of FZ adj a) ⊗ₘ uq), ← Category.assoc (λ_ v).inv,
    qMateSymm_comp_ePreComp, qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom,
    qMateSymm_eId]
  have hu : qMateSymm FZ adj uq = (λ_ fv).hom :=
    qMateSymm_centerQuotient_repUnit_adj_unit FZ adj v
  rw [hu]
  have h1 : (((α_ a (𝟙_ T) f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) (𝟙_ T)).hom) ≫
          (α_ a f1 (𝟙_ T)).inv) ▷ fv) ≫
        (α_ (a ⊗ f1) (𝟙_ T) fv).hom ≫
        (((a ◁ cEta FZ) ≫ (ρ_ a).hom) ⊗ₘ (λ_ fv).hom) =
      (((a ⊗ 𝟙_ T) ◁ cEta FZ) ▷ fv) ≫
        ((α_ a (𝟙_ T) (𝟙_ T)).hom ≫ (a ◁ ((ρ_ (𝟙_ T)).hom ≫ (λ_ (𝟙_ T)).inv)) ≫
          (α_ a (𝟙_ T) (𝟙_ T)).inv ≫ ((ρ_ a).hom ▷ 𝟙_ T)) ▷ fv ≫
        (α_ a (𝟙_ T) fv).hom ≫ (a ◁ (λ_ fv).hom) := by
    rw [tensorHom_def _ (λ_ fv).hom, ← associator_naturality_left_assoc]
    have hc : (((α_ a (𝟙_ T) f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) (𝟙_ T)).hom) ≫
            (α_ a f1 (𝟙_ T)).inv) ▷ fv) ≫
          ((((a ◁ cEta FZ) ≫ (ρ_ a).hom) ▷ 𝟙_ T) ▷ fv) =
        (((a ⊗ 𝟙_ T) ◁ cEta FZ) ▷ fv) ≫
          ((α_ a (𝟙_ T) (𝟙_ T)).hom ≫ (a ◁ ((ρ_ (𝟙_ T)).hom ≫ (λ_ (𝟙_ T)).inv)) ≫
            (α_ a (𝟙_ T) (𝟙_ T)).inv ≫ ((ρ_ a).hom ▷ 𝟙_ T)) ▷ fv := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
      simp only [Category.assoc]
      rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        ← cEta_comm_halfBraid, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
    rw [reassoc_of% hc]
  rw [h1, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _), cDelta_left_unitality]
  monoidal

private lemma qMateSymm_bAdjRUnit_centerQuotient (a : T) (v : V) :
    qMateSymm FZ adj
        (bAdjRUnit (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) v) =
      (cHalfBraid FZ v a).hom := by
  let fv := (centerForgetComp FZ).obj v
  let f1 := (centerForgetComp FZ).obj (𝟙_ V)
  let uq : v ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V] CenterQuotient.of FZ adj fv) :=
    (centerQuotientRepUnitAdj FZ adj).unit.app v
  rw [bAdjRUnit, rUnit_tensor_eq] -- unfold `vTensorHom`/`vLeftUnitor`
  change qMateSymm FZ adj ((ρ_ v).inv ≫
      (uq ⊗ₘ eId V (CenterQuotient.of FZ adj a)) ≫
      qTensorHom FZ adj (𝟙_ T) fv a a ≫
      ePreComp (V := V) (qHomToV FZ adj (λ_ a).inv) (CenterQuotient.of FZ adj (fv ⊗ a))) = _
  rw [← Category.assoc (uq ⊗ₘ eId V (CenterQuotient.of FZ adj a)), ← Category.assoc (ρ_ v).inv,
    qMateSymm_comp_ePreComp, qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom,
    qMateSymm_eId]
  have hu : qMateSymm FZ adj uq = (λ_ fv).hom :=
    qMateSymm_centerQuotient_repUnit_adj_unit FZ adj v
  rw [hu]
  have h1 : (α_ (𝟙_ T ⊗ fv) a f1).hom ≫ ((λ_ fv).hom ⊗ₘ ((a ◁ cEta FZ) ≫ (ρ_ a).hom)) =
      (((𝟙_ T ⊗ fv) ⊗ a) ◁ cEta FZ) ≫ (α_ (𝟙_ T ⊗ fv) a (𝟙_ T)).hom ≫
        ((𝟙_ T ⊗ fv) ◁ (ρ_ a).hom) ≫ ((λ_ fv).hom ▷ a) := by
    rw [tensorHom_def' (λ_ fv).hom, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
  rw [h1, ← whisker_exchange_assoc _ (cEta FZ), ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc ((centerForgetComp FZ).map _), cDelta_right_unitality]
  have hcoh : ((𝟙_ T ⊗ a) ◁ (ρ_ fv).inv) ≫ (α_ (𝟙_ T ⊗ a) fv (𝟙_ T)).inv ≫
        (((α_ (𝟙_ T) a fv).hom ≫ (𝟙_ T ◁ (cHalfBraid FZ v a).hom) ≫
          (α_ (𝟙_ T) fv a).inv) ▷ 𝟙_ T) ≫
        (α_ (𝟙_ T ⊗ fv) a (𝟙_ T)).hom ≫ ((𝟙_ T ⊗ fv) ◁ (ρ_ a).hom) =
      (α_ (𝟙_ T) a fv).hom ≫ (𝟙_ T ◁ (cHalfBraid FZ v a).hom) ≫ (α_ (𝟙_ T) fv a).inv := by
    have h2 : ((𝟙_ T ⊗ a) ◁ (ρ_ fv).inv) ≫ (α_ (𝟙_ T ⊗ a) fv (𝟙_ T)).inv =
        (ρ_ ((𝟙_ T ⊗ a) ⊗ fv)).inv := by monoidal
    rw [reassoc_of% h2, ← rightUnitor_inv_naturality_assoc]
    have h3 : (ρ_ ((𝟙_ T ⊗ fv) ⊗ a)).inv ≫ (α_ (𝟙_ T ⊗ fv) a (𝟙_ T)).hom ≫
        ((𝟙_ T ⊗ fv) ◁ (ρ_ a).hom) = 𝟙 _ := by monoidal
    rw [h3, Category.comp_id]
  rw [reassoc_of% hcoh]
  have h4 : ((λ_ a).inv ▷ fv) ≫ (α_ (𝟙_ T) a fv).hom ≫ (𝟙_ T ◁ (cHalfBraid FZ v a).hom) ≫
        (α_ (𝟙_ T) fv a).inv ≫ ((λ_ fv).hom ▷ a) = (cHalfBraid FZ v a).hom := by
    have ha : ((λ_ a).inv ▷ fv) ≫ (α_ (𝟙_ T) a fv).hom = (λ_ (a ⊗ fv)).inv := by monoidal
    have hb : (α_ (𝟙_ T) fv a).inv ≫ ((λ_ fv).hom ▷ a) = (λ_ (fv ⊗ a)).hom := by monoidal
    rw [reassoc_of% ha, hb, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  exact h4

/-- In `T // F^Z` (with the canonical left adjoint of `R_{1}`), the canonical morphism
`e_{a, F(v)}` of Section 6.4 is the half-braiding of `F^Z(v)`, transported along
`T ≃ (T // F^Z)^V`. -/
private lemma centerQuotient_halfBraidingMate (a : T)
    {Ra : EnrichedFunctor V (CenterQuotient FZ adj) (CenterQuotient FZ adj)}
    (hL : VAdjunction (vTensorLeft V (CenterQuotient.of FZ adj a)) Ra) (v : V) :
    ((closedAdjL (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) hL).homEquiv v
        ((centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor).obj v ⊗
          ForgetEnrichment.of V (CenterQuotient.of FZ adj a))).symm
        (rUnit (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) v) =
      qForgetHom FZ adj (cHalfBraid FZ v a).hom := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm
  let gL : v ⟶ (CenterQuotient.of FZ adj a ⟶[V]
      CenterQuotient.of FZ adj (a ⊗ (centerForgetComp FZ).obj v)) :=
    adjLUnit (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) hL v
  let gR : v ⟶ (CenterQuotient.of FZ adj a ⟶[V]
      CenterQuotient.of FZ adj ((centerForgetComp FZ).obj v ⊗ a)) :=
    rUnit (centerQuotientRepUnitAdj FZ adj) (CenterQuotient.of FZ adj a) v
  change gR = gL ≫ ePostComp (V := V) (CenterQuotient.of FZ adj a)
    (qHomToV FZ adj (cHalfBraid FZ v a).hom)
  apply qMateSymm_injective FZ adj
  rw [qMateSymm_comp_ePostComp FZ adj gL (cHalfBraid FZ v a).hom]
  exact (qMateSymm_bAdjRUnit_centerQuotient FZ adj a v).trans <|
    (Category.id_comp _).symm.trans
      (congrArg (· ≫ (cHalfBraid FZ v a).hom)
        (qMateSymm_bAdjLUnit_centerQuotient FZ adj a hL v).symm)

/-- **Reverse direction of the corrected Theorem 1.1**: for `T` closed (one-sided), `T // F^Z`
satisfies the hypothesis `IsCentralClosedVMonoidal`: it is closed (Proposition 6.17), and its
canonical half-braidings are the (invertible) half-braidings of `F^Z`. -/
theorem centerQuotient_isCentralClosed :
    IsCentralClosedVMonoidal V (CenterQuotient FZ adj) :=
  IsCentralClosedVMonoidal.of_adj (centerQuotient_isClosedVMonoidal FZ adj)
    (centerQuotientRepUnitAdj FZ adj) fun a v => by
      let a₀ := CenterQuotient.to FZ adj a
      have h := centerQuotient_halfBraidingMate FZ adj a₀
        ((centerQuotient_isClosedVMonoidal FZ adj a).choose_spec.some) v
      have hi := (qForgetIso FZ adj (cHalfBraid FZ v a₀)).isIso_hom
      change IsIso (qForgetHom FZ adj (cHalfBraid FZ v a₀).hom) at hi
      rw [← h] at hi
      exact hi

private lemma centerHalfBraiding_centerQuotient (v : V) (a : T) :
    (centerHalfBraiding (centerQuotient_isCentralClosed FZ adj)
        (centerQuotientRepUnitAdj FZ adj) v
        (ForgetEnrichment.of V (CenterQuotient.of FZ adj a))).hom =
      qForgetHom FZ adj (cHalfBraid FZ v a).hom :=
  (centerHalfBraiding_hom_eq _ _ v _).trans (centerQuotient_halfBraidingMate FZ adj a
    (biclosedHL (centerQuotient_isCentralClosed FZ adj) (CenterQuotient.of FZ adj a)) v)

private lemma centerLift_etaIso_centerQuotient :
    (centerLiftEtaIso (centerQuotientRepUnitAdj FZ adj)).hom =
      qForgetHom FZ adj (cEta FZ) := by
  let adj_Q := centerQuotientRepUnitAdj FZ adj
  let hq : (centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor).obj (𝟙_ V) ⟶
      𝟙_ (ForgetEnrichment V (CenterQuotient FZ adj)) :=
    qForgetHom FZ adj (cEta FZ) -- rewrite RHS as `hq`
  change (centerLiftEtaIso adj_Q).hom = hq
  apply (adj_Q.homEquiv (𝟙_ V) _).injective
  have hL : adj_Q.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V (CenterQuotient FZ adj)))
      (centerLiftEtaIso adj_Q).hom = eId V (VMonoidalCategory.vUnit V) :=
    centerLift_etaIso_hom_mate adj_Q
  rw [hL, Adjunction.homEquiv_unit]
  apply qMateSymm_injective FZ adj
  let u1 : 𝟙_ V ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V]
      CenterQuotient.of FZ adj ((centerForgetComp FZ).obj (𝟙_ V))) :=
    adj_Q.unit.app (𝟙_ V) -- unfold `repFunctor.map` as `ePostComp`
  change qMateSymm FZ adj (eId V (CenterQuotient.of FZ adj (𝟙_ T))) =
    qMateSymm FZ adj (u1 ≫
      ePostComp (V := V) (CenterQuotient.of FZ adj (𝟙_ T)) (qHomToV FZ adj (cEta FZ)))
  rw [qMateSymm_eId, qMateSymm_comp_ePostComp]
  have hu1 : qMateSymm FZ adj u1 = (λ_ ((centerForgetComp FZ).obj (𝟙_ V))).hom :=
    qMateSymm_centerQuotient_repUnit_adj_unit FZ adj (𝟙_ V)
  rw [hu1, ← leftUnitor_naturality (cEta FZ)]
  monoidal

private lemma centerLift_deltaHom_centerQuotient (u v : V) :
    centerLiftDeltaHom (centerQuotientRepUnitAdj FZ adj) u v =
      qForgetHom FZ adj (cDelta FZ u v) := by
  let hbi_Q := centerQuotient_isCentralClosed FZ adj
  let adj_Q := centerQuotientRepUnitAdj FZ adj
  let hq : (centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor).obj (u ⊗ v) ⟶
      (centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor).obj u ⊗
        (centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor).obj v :=
    qForgetHom FZ adj (cDelta FZ u v) -- rewrite RHS as `hq`
  change centerLiftDeltaHom adj_Q u v = hq
  apply (adj_Q.homEquiv (u ⊗ v) _).injective
  have hL : adj_Q.homEquiv (u ⊗ v) _ (centerLiftDeltaHom adj_Q u v) =
      (adj1Unit adj_Q u ⊗ₘ
        bAdjLUnit hbi_Q adj_Q (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u)) v) ≫
        eComp V (CenterQuotient.of FZ adj (𝟙_ T))
          (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u))
          (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v)) :=
    centerLift_deltaHom_mate_eq_comp hbi_Q adj_Q u v
  rw [hL, Adjunction.homEquiv_unit]
  apply qMateSymm_injective FZ adj
  let uu : u ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V]
      CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u)) := adj_Q.unit.app u
  let uuv : u ⊗ v ⟶ (CenterQuotient.of FZ adj (𝟙_ T) ⟶[V]
      CenterQuotient.of FZ adj ((centerForgetComp FZ).obj (u ⊗ v))) := adj_Q.unit.app (u ⊗ v)
  let gv : v ⟶ (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u) ⟶[V]
      CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v)) :=
    bAdjLUnit hbi_Q adj_Q (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u)) v -- unfold
  change qMateSymm FZ adj ((uu ⊗ₘ gv) ≫
      eComp V (CenterQuotient.of FZ adj (𝟙_ T))
        (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u))
        (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v))) =
    qMateSymm FZ adj (uuv ≫
      ePostComp (V := V) (CenterQuotient.of FZ adj (𝟙_ T)) (qHomToV FZ adj (cDelta FZ u v)))
  rw [qMateSymm_tensorHom_comp_eComp, qMateSymm_comp_ePostComp]
  have huu : qMateSymm FZ adj uu = (λ_ ((centerForgetComp FZ).obj u)).hom :=
    qMateSymm_centerQuotient_repUnit_adj_unit FZ adj u
  have huuv : qMateSymm FZ adj uuv = (λ_ ((centerForgetComp FZ).obj (u ⊗ v))).hom :=
    qMateSymm_centerQuotient_repUnit_adj_unit FZ adj (u ⊗ v)
  have hgv : qMateSymm FZ adj gv = 𝟙 ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v) :=
    qMateSymm_bAdjLUnit_centerQuotient FZ adj ((centerForgetComp FZ).obj u)
      (biclosedHL hbi_Q (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj u))) v
  rw [huu, huuv, hgv, Category.comp_id, ← leftUnitor_naturality (cDelta FZ u v)]
  monoidal

/-- Round-trip 2 (Theorem 1.1 / 6.9, `F^Z ⋙ Z(E) ≅ (T // F^Z)^Z`): along the strong monoidal
equivalence `E := centerQuotientForgetEquiv FZ adj`, the pushed-forward center functor
`FZ ⋙ DrinfeldCenter.map E` is oplax monoidally naturally isomorphic to the center lift of
`T // F^Z`. -/
noncomputable def centerFunctorRoundTripIso :
    FZ ⋙ DrinfeldCenter.map (centerQuotientForgetEquiv FZ adj) ≅
      centerLiftFunctor (centerQuotient_isCentralClosed FZ adj)
        (centerQuotientRepUnitAdj FZ adj) :=
  NatIso.ofComponents
    (fun v =>
      let E := centerQuotientForgetEquiv FZ adj
      let hbi_Q := centerQuotient_isCentralClosed FZ adj
      let adj_Q := centerQuotientRepUnitAdj FZ adj
      let h : (FZ ⋙ DrinfeldCenter.map E).obj v ⟶ (centerLiftFunctor hbi_Q adj_Q).obj v :=
        DrinfeldCenter.mkHom (𝟙 (E.functor.obj ((centerForgetComp FZ).obj v))) (fun b => by
          let a := CenterQuotient.to FZ adj (ForgetEnrichment.to V b) -- unfold half-braid
          change (b ◁ 𝟙 _) ≫ (centerHalfBraiding hbi_Q adj_Q v b).hom =
            (DrinfeldCenter.mapHalfBraiding E (FZ.obj v) b).hom ≫ (𝟙 _ ▷ b)
          rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
          let ea := E.functor.obj a
          let efv := E.functor.obj ((centerForgetComp FZ).obj v) -- unfold `mapHalfBraiding`
          change (ea ◁ 𝟙 efv) ≫ (centerHalfBraiding hbi_Q adj_Q v ea).hom =
            ((𝟙 ea ▷ efv) ≫ μ E.functor a ((centerForgetComp FZ).obj v) ≫
              E.functor.map (cHalfBraid FZ v a).hom ≫
              δ E.functor ((centerForgetComp FZ).obj v) a ≫ (efv ◁ 𝟙 ea)) ≫ (𝟙 efv ▷ ea)
          rw [whiskerLeft_id, id_whiskerRight, id_whiskerRight, whiskerLeft_id,
            Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
          have hμ : μ E.functor a ((centerForgetComp FZ).obj v) =
              𝟙 (ForgetEnrichment.of V
                (CenterQuotient.of FZ adj (a ⊗ (centerForgetComp FZ).obj v))) :=
            centerQuotientForgetEquiv_μ FZ adj a ((centerForgetComp FZ).obj v)
          have hδ : δ E.functor ((centerForgetComp FZ).obj v) a =
              𝟙 (ForgetEnrichment.of V
                (CenterQuotient.of FZ adj ((centerForgetComp FZ).obj v ⊗ a))) :=
            centerQuotientForgetEquiv_δ FZ adj ((centerForgetComp FZ).obj v) a -- unfold `E`
          change (centerHalfBraiding hbi_Q adj_Q v
              (ForgetEnrichment.of V (CenterQuotient.of FZ adj a))).hom =
            μ E.functor a ((centerForgetComp FZ).obj v) ≫
              qForgetHom FZ adj (cHalfBraid FZ v a).hom ≫
              δ E.functor ((centerForgetComp FZ).obj v) a
          rw [hμ, hδ]
          exact (centerHalfBraiding_centerQuotient FZ adj v a).trans
            ((Category.id_comp _).symm.trans
              (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)))
      letI : IsIso h.toCenterHom.f :=
        inferInstanceAs (IsIso (𝟙 (E.functor.obj ((centerForgetComp FZ).obj v))))
      DrinfeldCenter.isoMk h)
    (fun {u v} f => by
      apply DrinfeldCenter.Hom.ext_homF -- unfold `NatIso` naturality
      change (centerQuotientForgetEquiv FZ adj).functor.map ((centerForgetComp FZ).map f) ≫ 𝟙 _ =
        𝟙 _ ≫ (centerQuotientForgetEquiv FZ adj).functor.map ((centerForgetComp FZ).map f)
      rw [Category.comp_id, Category.id_comp])

lemma centerFunctor_roundTrip_iso_isOplax :
    NatTrans.IsOplaxMonoidal (centerFunctorRoundTripIso FZ adj).hom where
  counit := by
    apply DrinfeldCenter.Hom.ext_homF
    let E := centerQuotientForgetEquiv FZ adj
    have hηE : (η (DrinfeldCenter.map E)).homF = η E.functor := by
      have h := congrArg DrinfeldCenter.Hom.homF (ε_η (DrinfeldCenter.map E)) -- unfold `homF`
      change (ε (DrinfeldCenter.map E)).homF ≫ (η (DrinfeldCenter.map E)).homF =
        𝟙 (𝟙_ (ForgetEnrichment V (CenterQuotient FZ adj))) at h
      rw [DrinfeldCenter.map_ε_homF, ← ε_η E.functor] at h
      exact (cancel_epi (ε E.functor)).mp h
    rw [Functor.OplaxMonoidal.comp_η] -- unfold oplax unit coherence
    change 𝟙 _ ≫ (centerLiftEtaIso (centerQuotientRepUnitAdj FZ adj)).hom =
      ((DrinfeldCenter.map E).map (η FZ)).homF ≫ (η (DrinfeldCenter.map E)).homF
    rw [DrinfeldCenter.map_map_homF, hηE, Category.id_comp]
    have hη : η E.functor = 𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj (𝟙_ T))) :=
      centerQuotientForgetEquiv_η FZ adj -- unfold `map (η FZ)`
    change (centerLiftEtaIso (centerQuotientRepUnitAdj FZ adj)).hom =
      qForgetHom FZ adj (cEta FZ) ≫ η E.functor
    rw [hη, Category.comp_id]
    exact centerLift_etaIso_centerQuotient FZ adj
  comul u v := by
    apply DrinfeldCenter.Hom.ext_homF
    let E := centerQuotientForgetEquiv FZ adj
    have hδE : ∀ X Y : DrinfeldCenter T, (δ (DrinfeldCenter.map E) X Y).homF =
        δ E.functor X.obj Y.obj := fun X Y => by
      have h := congrArg DrinfeldCenter.Hom.homF (μ_δ (DrinfeldCenter.map E) X Y) -- unfold `homF`
      change (μ (DrinfeldCenter.map E) X Y).homF ≫ (δ (DrinfeldCenter.map E) X Y).homF =
        𝟙 (E.functor.obj X.obj ⊗ E.functor.obj Y.obj) at h
      rw [DrinfeldCenter.map_μ_homF, ← μ_δ E.functor X.obj Y.obj] at h
      exact (cancel_epi (μ E.functor X.obj Y.obj)).mp h
    rw [Functor.OplaxMonoidal.comp_δ] -- unfold oplax tensor coherence
    change 𝟙 _ ≫ centerLiftDeltaHom (centerQuotientRepUnitAdj FZ adj) u v =
      (((DrinfeldCenter.map E).map (δ FZ u v)).homF ≫
        (δ (DrinfeldCenter.map E) (FZ.obj u) (FZ.obj v)).homF) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [DrinfeldCenter.map_map_homF, hδE, Category.id_comp, id_tensorHom_id]
    have hδ : δ E.functor ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v) =
        𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj
          ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v))) :=
      centerQuotientForgetEquiv_δ FZ adj ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)
    change centerLiftDeltaHom (centerQuotientRepUnitAdj FZ adj) u v = -- unfold `map (δ FZ)`
      (qForgetHom FZ adj (cDelta FZ u v) ≫
        δ E.functor ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)) ≫
        𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj
          ((centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v)))
    rw [hδ]
    exact (centerLift_deltaHom_centerQuotient FZ adj u v).trans
      ((Category.comp_id _).symm.trans (Category.comp_id _).symm)

end RoundTrip2

end Papers.arxiv_1809_09782
