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

public import Papers.arxiv_1809_09782.CompletionVMonoidalClosed
public import Papers.arxiv_1809_09782.TensoredVMonoidal

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Mate Calculus and Drinfeld Center Helpers for the `V`-Monoidal Lift (Section 8.1)

This file provides the canonical `V`-adjunction family and mate-calculus infrastructure needed
for the `V`-monoidal universal property of completion (Theorem 8.3) and Lemma 8.4 in
Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- `vTensorLeftVFun` and `vTensorLeftVAdj`: for a centrally closed `V`-monoidal category `D` whose
  unit representable `R^{1_D}` admits a left `V`-adjoint `L₁ : V̂ → D`, the canonical
  `V`-adjunction family `d ↦ (u ↦ d ⊗ L₁ u) ⊣_V R^d` whose underlying ordinary adjunction agrees
  with `biclosedAdjL`.
- `biclosed_homEquiv_delta_eq_uncurry`, `liftToCompletion_eval_eq`,
  `liftToCompletion_forget_map_completionMkHom`, and `evalF_vTensorIso_natural`: mate-calculus
  identities for `liftToCompletion` and `F.vTensorIso`.
- `homOf_bAdjLUnit_unit` and Drinfeld-center coherence projections for `centerHalfBraiding`,
  `centerLiftEtaIso`, `centerLiftDeltaHom`, and its inverse `centerLiftMu`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.OplaxMonoidal CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.Monoidal

universe vV uV uC uD

public section

/-! ### Part 1: Canonical `V`-Adjunction Family `d ↦ (d ⊗ L₁ -)` for Centrally Closed `D` -/

section CanonicalVAdjFamily

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Canonical left-tensoring `V`-functor family `d ↦ (u ↦ d ⊗ L₁ u)` for a `V`-functor
`L₁ : V̂ → D`. -/
@[expose]
noncomputable def vTensorLeftVFun (L₁ : EnrichedFunctor V V D) (d : D) :
    EnrichedFunctor V V D :=
  L₁.comp V (vTensorLeft V d)

/-- Helper constructing `(u ↦ d ⊗ L₁ u) ⊣_V R^d` from an explicit `V`-adjunction
`hL : vTensorLeft V d ⊣_V R` and `vadj1 : L₁ ⊣_V R^{1_D}`. -/
@[expose]
noncomputable def vTensorLeftVAdjOfClosed
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (d : D) {R : EnrichedFunctor V D D} (hL : VAdjunction (vTensorLeft V d) R) :
    VAdjunction (vTensorLeftVFun L₁ d) (vRepFunctor V D d) :=
  let adj0 := vAdjunctionComp vadj1 hL
  let iso : ∀ e : D, (VMonoidalCategory.vUnit V ⟶[V] R.obj e) ≅ (d ⟶[V] e) := fun e =>
    ((closedRepFunctorIso d hL).app (ForgetEnrichment.of V e)).symm
  { homIso := fun u e => (adj0.homIso u e).trans ((ihom u).mapIso (iso e))
    naturality_left := fun u v e => by
      let aInv : ∀ (w : V), (ihom w).obj (VMonoidalCategory.vUnit V ⟶[V] R.obj e) ⟶
          ((vTensorLeftVFun L₁ d).obj w ⟶[V] e) := fun w => (adj0.homIso w e).inv
      -- Unfold enriched composition `eComp` and identity `eId`.
      change eComp V u v (d ⟶[V] e) ≫ ((ihom u).map (iso e).inv ≫ aInv u) =
        ((vTensorLeftVFun L₁ d).map u v ⊗ₘ ((ihom v).map (iso e).inv ≫ aInv v)) ≫
          eComp V ((vTensorLeftVFun L₁ d).obj u) ((vTensorLeftVFun L₁ d).obj v) e
      have hcomp : eComp V u v (d ⟶[V] e) ≫ (ihom u).map (iso e).inv =
          (𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (iso e).inv) ≫
            eComp V u v (VMonoidalCategory.vUnit V ⟶[V] R.obj e) := by
        apply uncurry_injective (A := u)
        -- Unfold `MonoidalClosed` self-enriched composition.
        change uncurry (A := u) (MonoidalClosed.comp u v (d ⟶[V] e) ≫
            (ihom u).map (iso e).inv) =
          uncurry (A := u) ((𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (iso e).inv) ≫
            MonoidalClosed.comp u v (VMonoidalCategory.vUnit V ⟶[V] R.obj e))
        rw [uncurry_natural_left, uncurry_ihom_map, ← Category.assoc, ← uncurry_eq,
          uncurry_natural_left]
        have hc1 : uncurry (A := u) (MonoidalClosed.comp u v (d ⟶[V] e)) =
            (α_ u ((ihom u).obj v) ((ihom v).obj (d ⟶[V] e))).inv ≫
              ((ihom.ev u).app v ▷ (ihom v).obj (d ⟶[V] e)) ≫ (ihom.ev v).app (d ⟶[V] e) :=
          uncurry_curry _
        have hc2 : uncurry (A := u)
              (MonoidalClosed.comp u v (VMonoidalCategory.vUnit V ⟶[V] R.obj e)) =
            (α_ u ((ihom u).obj v) ((ihom v).obj (VMonoidalCategory.vUnit V ⟶[V] R.obj e))).inv ≫
              ((ihom.ev u).app v ▷ (ihom v).obj (VMonoidalCategory.vUnit V ⟶[V] R.obj e)) ≫
              (ihom.ev v).app (VMonoidalCategory.vUnit V ⟶[V] R.obj e) :=
          uncurry_curry _
        rw [hc1, hc2, id_tensorHom, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        dsimp only [Functor.id_obj]
        rw [← uncurry_eq, uncurry_ihom_map]
        simp only [Category.assoc]
      have hadj0 : eComp V u v (VMonoidalCategory.vUnit V ⟶[V] R.obj e) ≫ aInv u =
          ((vTensorLeftVFun L₁ d).map u v ⊗ₘ aInv v) ≫
            eComp V ((vTensorLeftVFun L₁ d).obj u) ((vTensorLeftVFun L₁ d).obj v) e :=
        adj0.naturality_left u v e
      rw [← Category.assoc, hcomp, Category.assoc, hadj0,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
    naturality_right := fun u e₁ e₂ => by
      let aHom : ∀ (e : D), ((vTensorLeftVFun L₁ d).obj u ⟶[V] e) ⟶
          (ihom u).obj (VMonoidalCategory.vUnit V ⟶[V] R.obj e) := fun e => (adj0.homIso u e).hom
      let rMap : (e₁ ⟶[V] e₂) ⟶
          (ihom (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)).obj
            (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂) :=
        R.map e₁ e₂ ≫ (vRepFunctor V D (VMonoidalCategory.vUnit V)).map (R.obj e₁) (R.obj e₂)
      -- Unfold enriched composition `eComp` and identity `eId`.
      change eComp V ((vTensorLeftVFun L₁ d).obj u) e₁ e₂ ≫ (aHom e₂ ≫ (ihom u).map (iso e₂).hom) =
        ((aHom e₁ ≫ (ihom u).map (iso e₁).hom) ⊗ₘ (vRepFunctor V D d).map e₁ e₂) ≫
          eComp V u (d ⟶[V] e₁) (d ⟶[V] e₂)
      have hadj0 : eComp V ((vTensorLeftVFun L₁ d).obj u) e₁ e₂ ≫ aHom e₂ =
          (aHom e₁ ⊗ₘ rMap) ≫
            eComp V u (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)
              (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂) :=
        adj0.naturality_right u e₁ e₂
      rw [← Category.assoc, hadj0, Category.assoc]
      have hnat : eComp V u (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)
            (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂) ≫ (ihom u).map (iso e₂).hom =
          ((ihom u).map (iso e₁).hom ⊗ₘ (ihom (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)).map
            (iso e₂).hom) ≫
            (((ihom u).obj (d ⟶[V] e₁) ◁ (MonoidalClosed.pre (iso e₁).inv).app (d ⟶[V] e₂)) ≫
              eComp V u (d ⟶[V] e₁) (d ⟶[V] e₂)) := by
        apply uncurry_injective (A := u)
        -- Unfold `MonoidalClosed` self-enriched composition.
        change uncurry (A := u) (MonoidalClosed.comp u (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)
              (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂) ≫ (ihom u).map (iso e₂).hom) =
          uncurry (A := u) (((ihom u).map (iso e₁).hom ⊗ₘ
              (ihom (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)).map (iso e₂).hom) ≫
            (((ihom u).obj (d ⟶[V] e₁) ◁ (MonoidalClosed.pre (iso e₁).inv).app (d ⟶[V] e₂)) ≫
              MonoidalClosed.comp u (d ⟶[V] e₁) (d ⟶[V] e₂)))
        rw [uncurry_natural_left, uncurry_ihom_map, ← Category.assoc, ← uncurry_eq,
          uncurry_natural_left, uncurry_natural_left]
        have hc1 : uncurry (A := u) (MonoidalClosed.comp u (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)
              (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂)) =
            (α_ u _ _).inv ≫ ((ihom.ev u).app _ ▷ _) ≫ (ihom.ev _).app _ := uncurry_curry _
        have hc2 : uncurry (A := u) (MonoidalClosed.comp u (d ⟶[V] e₁) (d ⟶[V] e₂)) =
            (α_ u _ _).inv ≫ ((ihom.ev u).app _ ▷ _) ≫ (ihom.ev _).app _ := uncurry_curry _
        rw [hc1, hc2, ← whiskerLeft_comp_assoc, ← id_tensorHom ((ihom u).obj (d ⟶[V] e₁)),
          tensorHom_comp_tensorHom, Category.comp_id, tensorHom_def, whiskerLeft_comp_assoc]
        dsimp only [Functor.id_obj]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_pre, whisker_exchange_assoc,
          ← uncurry_eq, uncurry_ihom_map, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_ihom_map,
          ← comp_whiskerRight_assoc]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hiso : rMap ≫
            (ihom (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)).map (iso e₂).hom ≫
            (MonoidalClosed.pre (iso e₁).inv).app (d ⟶[V] e₂) =
          (vRepFunctor V D d).map e₁ e₂ := by
        apply uncurry_injective (A := d ⟶[V] e₁)
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
          ← uncurry_eq, uncurry_ihom_map, whisker_exchange_assoc]
        have hev : (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁) ◁ rMap ≫
              (ihom.ev (VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)).app
                (VMonoidalCategory.vUnit V ⟶[V] R.obj e₂) ≫ (iso e₂).hom =
            uncurry (A := VMonoidalCategory.vUnit V ⟶[V] R.obj e₁) rMap ≫ (iso e₂).hom := by
          rw [← Category.assoc, ← uncurry_eq]
        rw [hev]
        have hrMap : uncurry (A := VMonoidalCategory.vUnit V ⟶[V] R.obj e₁) rMap =
            ((VMonoidalCategory.vUnit V ⟶[V] R.obj e₁) ◁ R.map e₁ e₂) ≫
              eComp V (VMonoidalCategory.vUnit V) (R.obj e₁) (R.obj e₂) := by
          dsimp only [rMap]
          have hv1 : uncurry (A := VMonoidalCategory.vUnit V ⟶[V] R.obj e₁)
                ((vRepFunctor V D (VMonoidalCategory.vUnit V)).map (R.obj e₁) (R.obj e₂)) =
              eComp V (VMonoidalCategory.vUnit V) (R.obj e₁) (R.obj e₂) := uncurry_curry _
          exact (uncurry_natural_left (R.map e₁ e₂) _).trans (congrArg _ hv1)
        have hv2 : uncurry (A := d ⟶[V] e₁) ((vRepFunctor V D d).map e₁ e₂) =
            eComp V d e₁ e₂ := uncurry_curry _
        rw [hrMap]
        refine Eq.trans ?_ hv2.symm
        simp only [Category.assoc]
        let d1 : D := (vTensorLeft V d).obj (VMonoidalCategory.vUnit V)
        let pHom1 : (d ⟶[V] e₁) ⟶ (d1 ⟶[V] e₁) :=
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom) e₁
        let pInv2 : (d1 ⟶[V] e₂) ⟶ (d ⟶[V] e₂) :=
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv) e₂
        have hIso2 : (iso e₂).hom = (hL.homIso (VMonoidalCategory.vUnit V) e₂).inv ≫ pInv2 :=
          closed_repFunctorIso_inv_app d hL (ForgetEnrichment.of V e₂)
        have hIso1 : (iso e₁).inv = pHom1 ≫ (hL.homIso (VMonoidalCategory.vUnit V) e₁).hom := by
          let pInv1 : (d1 ⟶[V] e₁) ⟶ (d ⟶[V] e₁) :=
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv) e₁
          have h2 : (iso e₁).hom = (hL.homIso (VMonoidalCategory.vUnit V) e₁).inv ≫ pInv1 :=
            closed_repFunctorIso_inv_app d hL (ForgetEnrichment.of V e₁)
          have hpp : pInv1 ≫ pHom1 = 𝟙 (d1 ⟶[V] e₁) := by
            have h := ePreComp_homToOf_comp (d := e₁)
              (VMonoidalCategory.vRightUnitor (V := V) d).hom
              (VMonoidalCategory.vRightUnitor (V := V) d).inv
            rw [Iso.hom_inv_id, ePreComp_homToOf_id] at h
            exact h
          apply (cancel_epi (iso e₁).hom).mp
          rw [Iso.hom_inv_id, h2, Category.assoc, ← Category.assoc pInv1, hpp,
            Category.id_comp, Iso.inv_hom_id]
        rw [hIso1, hIso2, ← Category.assoc (_ ▷ (e₁ ⟶[V] e₂)), ← tensorHom_def]
        have hnatR : ((hL.homIso (VMonoidalCategory.vUnit V) e₁).hom ⊗ₘ R.map e₁ e₂) ≫
              eComp V (VMonoidalCategory.vUnit V) (R.obj e₁) (R.obj e₂) ≫
              (hL.homIso (VMonoidalCategory.vUnit V) e₂).inv =
            eComp V d1 e₁ e₂ := by
          rw [← Category.assoc, ← hL.naturality_right, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        have hspl : (pHom1 ≫ (hL.homIso (VMonoidalCategory.vUnit V) e₁).hom ⊗ₘ R.map e₁ e₂) =
            (pHom1 ▷ (e₁ ⟶[V] e₂)) ≫
              ((hL.homIso (VMonoidalCategory.vUnit V) e₁).hom ⊗ₘ R.map e₁ e₂) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
        rw [hspl, Category.assoc, reassoc_of% hnatR]
        have hpre : (pHom1 ▷ (e₁ ⟶[V] e₂)) ≫ eComp V d1 e₁ e₂ ≫ pInv2 = eComp V d e₁ e₂ := by
          -- Unfold `ePostComp`/`ePreComp` enriched composition.
          change (ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom) e₁ ▷
              (e₁ ⟶[V] e₂)) ≫
            eComp V (VMonoidalCategory.vTensorObj V d (VMonoidalCategory.vUnit V)) e₁ e₂ ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv) e₂ = _
          rw [eComp_ePreComp_eq_whiskerRight, ← comp_whiskerRight_assoc, ePreComp_homToOf_comp,
            Iso.inv_hom_id, ePreComp_homToOf_id, id_whiskerRight, Category.id_comp]
        exact hpre
      rw [hnat, ← id_tensorHom ((ihom u).obj (d ⟶[V] e₁)),
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        Category.assoc rMap, hiso]
      rfl }

/-- Canonical `V`-adjunction `(u ↦ d ⊗ L₁ u) ⊣_V R^d` obtained by composing `L₁ ⊣_V R^{1_D}` with
`vTensorLeft V d ⊣_V R_d` and transporting along `closedRepFunctorIso d hL : R^d ≅ R_d ⋙ R^{1_D}`.
Its underlying ordinary adjunction agrees on `homEquiv` with `biclosedAdjL`. -/
@[expose]
noncomputable def vTensorLeftVAdj (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V))) (d : D) :
    VAdjunction (vTensorLeftVFun L₁ d) (vRepFunctor V D d) :=
  vTensorLeftVAdjOfClosed vadj1 d (biclosedHL hbi d)

/-- Helper for `vTensorLeftVAdj_unit_eq` parameterized by an explicit right `V`-adjoint `hL`. -/
private lemma vTensorLeftVAdjOfClosed_unit_eq
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (d : D) {R : EnrichedFunctor V D D} (hL : VAdjunction (vTensorLeft V d) R) (u : V) :
    ((underlyingAdjOfVRepVAdj (vTensorLeftVAdjOfClosed vadj1 d hL)).unit.app u :
        u ⟶ (d ⟶[V] VMonoidalCategory.vTensorObj V d (L₁.obj u))) =
      adjLUnit (underlyingAdjOfVRepVAdj vadj1) d hL u := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let du : D := (vTensorLeft V d).obj (L₁.obj u)
  let I_D : D := VMonoidalCategory.vUnit V
  let u1 : u ⟶ (I_D ⟶[V] L₁.obj u) := adj1Unit adj1 u
  have hLHS : ((underlyingAdjOfVRepVAdj (vTensorLeftVAdjOfClosed vadj1 d hL)).unit.app u :
        u ⟶ (d ⟶[V] du)) =
      uncurry' (hL.unitApp (L₁.obj u) ≫ (vadj1.homIso u (R.obj du)).hom) ≫
        (closedRepFunctorIso d hL).inv.app (ForgetEnrichment.of V du) := by
    let isoInv : (I_D ⟶[V] R.obj du) ⟶ (d ⟶[V] du) :=
      (closedRepFunctorIso d hL).inv.app (ForgetEnrichment.of V du)
    let f0 : 𝟙_ V ⟶ (ihom u).obj (I_D ⟶[V] R.obj du) :=
      hL.unitApp (L₁.obj u) ≫ (vadj1.homIso u (R.obj du)).hom
    have hu := adjUnit_underlyingAdjOfVRepVAdj (vTensorLeftVAdjOfClosed vadj1 d hL) u
    rw [hu]
    have hstep : (vTensorLeftVAdjOfClosed vadj1 d hL).unitApp u =
        f0 ≫ (ihom u).map isoInv := by
      change eId V du ≫ ((hL.homIso (L₁.obj u) du).hom ≫ -- unfold enriched `eComp`/`eId`
          (vadj1.homIso u (R.obj du)).hom) ≫ (ihom u).map isoInv =
        ((eId V du ≫ (hL.homIso (L₁.obj u) du).hom) ≫ (vadj1.homIso u (R.obj du)).hom) ≫
          (ihom u).map isoInv
      simp only [Category.assoc]
    rw [hstep]
    change (ρ_ u).inv ≫ uncurry (f0 ≫ (ihom u).map isoInv) = _ -- unfold currying/`ForgetEnrichment`
    rw [uncurry_natural_left, uncurry_ihom_map, ← Category.assoc (u ◁ _), ← uncurry_eq]
    exact (Category.assoc (ρ_ u).inv (uncurry f0) isoInv).symm
  have hmid : uncurry' (hL.unitApp (L₁.obj u) ≫ (vadj1.homIso u (R.obj du)).hom) =
      u1 ≫ ePostComp (V := V) I_D (hL.unitApp (L₁.obj u)) := by
    let g : ForgetEnrichment.of V (L₁.obj u) ⟶ ForgetEnrichment.of V (R.obj du) :=
      ForgetEnrichment.homOf V (hL.unitApp (L₁.obj u))
    have hg := adj1.homEquiv_unit (X := u) (Y := ForgetEnrichment.of V (R.obj du)) g
    have hL1 : adj1.homEquiv u (ForgetEnrichment.of V (R.obj du)) g =
        uncurry' (hL.unitApp (L₁.obj u) ≫ (vadj1.homIso u (R.obj du)).hom) := by
      dsimp only [adj1, underlyingAdjOfVRepVAdj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      -- Unfold currying and `ForgetEnrichment` hom definition.
      change uncurry' (ForgetEnrichment.homTo V g ≫ (vadj1.homIso u (R.obj du)).hom) = _
      rw [ForgetEnrichment.homTo_homOf]
    have hR1 : adj1.unit.app u ≫ (repFunctor V D I_D).map g =
        u1 ≫ ePostComp (V := V) I_D (hL.unitApp (L₁.obj u)) := by
      -- Unfold `ePostComp`/`ePreComp` enriched composition.
      change u1 ≫ ePostComp (V := V) I_D (ForgetEnrichment.homTo V g) = _
      rw [ForgetEnrichment.homTo_homOf]
    exact hL1.symm.trans (hg.trans hR1)
  have hpost : ePostComp (V := V) I_D (hL.unitApp (L₁.obj u)) ≫ (hL.homIso I_D du).inv =
      (vTensorLeft V d).map I_D (L₁.obj u) := by
    dsimp only [ePostComp]
    rw [Category.assoc, Category.assoc, hL.naturality_left I_D (L₁.obj u) du]
    rw [← id_tensorHom (I_D ⟶[V] L₁.obj u), tensorHom_comp_tensorHom_assoc, Category.id_comp]
    have hcan : hL.unitApp (L₁.obj u) ≫ (hL.homIso (L₁.obj u) du).inv = eId V du := by
      dsimp only [VAdjunction.unitApp]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hcan, tensorHom_def, Category.assoc, ← Category.assoc (ρ_ _).inv,
      ← rightUnitor_inv_naturality, Category.assoc,
      e_comp_id V ((vTensorLeft V d).obj I_D) du, Category.comp_id]
  let ep : ((vTensorLeft V d).obj I_D ⟶[V] du) ⟶ (d ⟶[V] du) :=
    ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv) du
  have hinv : (closedRepFunctorIso d hL).inv.app (ForgetEnrichment.of V du) =
      (hL.homIso I_D du).inv ≫ ep :=
    closed_repFunctorIso_inv_app d hL (ForgetEnrichment.of V du)
  have hfinal : (u1 ≫ ePostComp (V := V) I_D (hL.unitApp (L₁.obj u))) ≫
        (hL.homIso I_D du).inv ≫ ep =
      u1 ≫ (vTensorLeft V d).map I_D (L₁.obj u) ≫ ep := by
    rw [Category.assoc, ← Category.assoc (ePostComp (V := V) I_D _), hpost]
  exact hLHS.trans ((congrArg (· ≫ _) hmid).trans <|
    (congrArg (_ ≫ ·) hinv).trans <| hfinal.trans (closed_adjL_unit_eq adj1 d hL u).symm)

/-- The unit `vadjUnit` of `vTensorLeftVAdj` equals `bAdjLUnit`. -/
lemma vTensorLeftVAdj_unit_eq (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (d : D) (u : V) :
    vadjUnit (vTensorLeftVAdj hbi vadj1) d u =
      bAdjLUnit hbi (underlyingAdjOfVRepVAdj vadj1) d u :=
  vTensorLeftVAdjOfClosed_unit_eq vadj1 d (biclosedHL hbi d) u

/-- The underlying ordinary adjunction of `vTensorLeftVAdj` agrees on `homEquiv` with
`biclosedAdjL`. -/
lemma vTensorLeftVAdj_homEquiv_eq (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (d : D) (u : V) (e : D)
    (g : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V d (L₁.obj u)) ⟶
      ForgetEnrichment.of V e) :
    (underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbi vadj1 d)).homEquiv u
        (ForgetEnrichment.of V e) g =
      (biclosedAdjL hbi (underlyingAdjOfVRepVAdj vadj1) d).homEquiv u
        (ForgetEnrichment.of V e) g := by
  have h1 := (underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbi vadj1 d)).homEquiv_unit
    (X := u) (Y := ForgetEnrichment.of V e) g
  have h2 := (biclosedAdjL hbi (underlyingAdjOfVRepVAdj vadj1) d).homEquiv_unit
    (X := u) (Y := ForgetEnrichment.of V e) g
  rw [biclosed_adjL_unit_app] at h2
  have hu := vTensorLeftVAdj_unit_eq hbi vadj1 d u
  exact h1.trans ((congrArg (· ≫ (repFunctor V D d).map g) hu).trans h2.symm)

end CanonicalVAdjFamily

/-! ### Part 2: Mate Calculus Helpers for `biclosedAdjL` and `liftToCompletion` -/

section MateCalculus

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

omit [MonoidalClosed V] in
/-- Compatibility of `(biclosedAdjL a).homEquiv.symm` with post-composition in `D`. -/
lemma biclosed_symm_ePostComp (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V))
    {a b c : D} {z : V} (g : z ⟶ (a ⟶[V] b))
    (k : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V c)).symm
        (g ≫ ePostComp (V := V) a (homToOf k)) =
      ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V b)).symm g ≫ k := by
  apply ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V c)).injective
  have h1 := ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V c)).apply_symm_apply
    (g ≫ ePostComp (V := V) a (homToOf k))
  have h2 := (biclosedAdjL hbi adj1 a).homEquiv_naturality_right
    (((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V b)).symm g) k
  have h3 := ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V b)).apply_symm_apply g
  exact h1.trans ((congrArg (· ≫ ePostComp (V := V) a (homToOf k)) h3.symm).trans h2.symm)

omit [MonoidalClosed V] in
/-- Compatibility of `(biclosedAdjL a).homEquiv.symm` with pre-composition in `D`. -/
lemma biclosed_symm_ePreComp (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V))
    {a₁ a₂ b : D} {z : V} (g : z ⟶ (a₂ ⟶[V] b))
    (k : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) :
    ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).symm
        (g ≫ ePreComp (V := V) (homToOf k) b) =
      (k ▷ F.obj z) ≫
        ((biclosedAdjL hbi adj1 a₂).homEquiv z (ForgetEnrichment.of V b)).symm g := by
  apply ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).injective
  have hL := ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).apply_symm_apply
    (g ≫ ePreComp (V := V) (homToOf k) b)
  have hR := (biclosedAdjL hbi adj1 a₂).homEquiv_counit (X := z) (Y := ForgetEnrichment.of V b)
    (g := g)
  let εa₂ : ForgetEnrichment.of V a₂ ⊗ F.obj (a₂ ⟶[V] b) ⟶ ForgetEnrichment.of V b :=
    (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b)
  have h1 : (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
        ((k ▷ F.obj z) ≫
          ((biclosedAdjL hbi adj1 a₂).homEquiv z (ForgetEnrichment.of V b)).symm g) =
      (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
        ((ForgetEnrichment.of V a₁ ◁ F.map g) ≫ ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)) := by
    apply congrArg ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b))
    have hstep : (k ▷ F.obj z) ≫ ((ForgetEnrichment.of V a₂ ◁ F.map g) ≫ εa₂) =
        (ForgetEnrichment.of V a₁ ◁ F.map g) ≫ ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂) :=
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ εa₂) (whisker_exchange k (F.map g)).symm).trans (Category.assoc _ _ _)
    exact (congrArg ((k ▷ F.obj z) ≫ ·) hR).trans hstep
  have hnatL := (biclosedAdjL hbi adj1 a₁).homEquiv_naturality_left
    (X := a₂ ⟶[V] b) (X' := z) (Y := ForgetEnrichment.of V b) g ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)
  have hu := (biclosedAdjL hbi adj1 a₁).homEquiv_unit
    (X := a₂ ⟶[V] b) (Y := ForgetEnrichment.of V b) ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)
  rw [biclosed_adjL_unit_app] at hu
  have hc : bAdjLUnit hbi adj1 a₁ (a₂ ⟶[V] b) ≫
        ePostComp (V := V) a₁ (homToOf ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)) =
      ePreComp (V := V) (homToOf k) b := by
    rw [← ePostComp_homToOf_comp, ← Category.assoc,
      bAdjLUnit_ePostComp_whiskerRight hbi adj1 k (a₂ ⟶[V] b),
      Category.assoc, ePreComp_ePostComp, ← Category.assoc]
    have htri := (biclosedAdjL hbi adj1 a₂).right_triangle_components (ForgetEnrichment.of V b)
    rw [biclosed_adjL_unit_app] at htri
    have htri' : bAdjLUnit hbi adj1 a₂ (a₂ ⟶[V] b) ≫ ePostComp (V := V) a₂ (homToOf εa₂) =
        𝟙 (a₂ ⟶[V] b) := htri
    rw [htri', Category.id_comp]
  exact hL.trans <| (congrArg (g ≫ ·) hc.symm).trans <| (congrArg (g ≫ ·) hu.symm).trans <|
    hnatL.symm.trans h1.symm

/-- Mate compatibility of `biclosedAdjL` with `centerLiftDeltaHom` and `vadjHomIso`:
for `g : (d ⊗ L₁ u) ⊗ L₁ v ⟶ e`, the `biclosedAdjL d`-mate of `(d ◁ δ_{u,v}) ≫ α⁻¹ ≫ g`
equals `uncurry ((biclosedAdjL (d ⊗ L₁ u)).homEquiv g ≫ (vadjHomIso vadj_D d e u).hom)`. -/
lemma biclosed_homEquiv_delta_eq_uncurry (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (d e : D) (u v : V)
    (g : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V d (L₁.obj u)) ⊗
        ForgetEnrichment.of V (L₁.obj v) ⟶ ForgetEnrichment.of V e) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbi vadj1
    (biclosedAdjL hbi adj1 d).homEquiv (u ⊗ v) (ForgetEnrichment.of V e)
        ((ForgetEnrichment.of V d ◁ centerLiftDeltaHom adj1 u v) ≫
          (α_ (ForgetEnrichment.of V d) (ForgetEnrichment.of V (L₁.obj u))
            (ForgetEnrichment.of V (L₁.obj v))).inv ≫ g) =
      uncurry (A := u)
        ((biclosedAdjL hbi adj1 (VMonoidalCategory.vTensorObj V d (L₁.obj u))).homEquiv v
            (ForgetEnrichment.of V e) g ≫
          (vadjHomIso vadjD d e u).hom) := by
  intro adj1 vadjD
  let du := VMonoidalCategory.vTensorObj V d (L₁.obj u)
  let duv := VMonoidalCategory.vTensorObj V du (L₁.obj v)
  let αinv : ForgetEnrichment.of V d ⊗ (ForgetEnrichment.of V (L₁.obj u) ⊗
        ForgetEnrichment.of V (L₁.obj v)) ⟶
      ForgetEnrichment.of V du ⊗ ForgetEnrichment.of V (L₁.obj v) :=
    (α_ (ForgetEnrichment.of V d) (ForgetEnrichment.of V (L₁.obj u))
      (ForgetEnrichment.of V (L₁.obj v))).inv
  have h1 := vMonoidal_oplaxAssoc_eq_whiskerLeft_delta hbi adj1 d u v
  have h2 := (biclosedAdjL hbi adj1 d).homEquiv_naturality_right
    (X := u ⊗ v) (Y := ForgetEnrichment.of V du ⊗ ForgetEnrichment.of V (L₁.obj v))
    (Y' := ForgetEnrichment.of V e)
    ((ForgetEnrichment.of V d ◁ centerLiftDeltaHom adj1 u v) ≫ αinv) g
  have h2' : (biclosedAdjL hbi adj1 d).homEquiv (u ⊗ v) (ForgetEnrichment.of V e)
        ((ForgetEnrichment.of V d ◁ centerLiftDeltaHom adj1 u v) ≫ αinv ≫ g) =
      (biclosedAdjL hbi adj1 d).homEquiv (u ⊗ v)
          (ForgetEnrichment.of V du ⊗ ForgetEnrichment.of V (L₁.obj v))
          ((ForgetEnrichment.of V d ◁ centerLiftDeltaHom adj1 u v) ≫ αinv) ≫
        ePostComp (V := V) d (homToOf g) :=
    (congrArg ((biclosedAdjL hbi adj1 d).homEquiv (u ⊗ v) (ForgetEnrichment.of V e))
      (Category.assoc _ _ _).symm).trans h2
  let bu : u ⟶ (d ⟶[V] du) := bAdjLUnit hbi adj1 d u
  let bv : v ⟶ (du ⟶[V] duv) := bAdjLUnit hbi adj1 du v
  have h1' : (biclosedAdjL hbi adj1 d).homEquiv (u ⊗ v)
        (ForgetEnrichment.of V du ⊗ ForgetEnrichment.of V (L₁.obj v))
        ((ForgetEnrichment.of V d ◁ centerLiftDeltaHom adj1 u v) ≫ αinv) =
      (bu ⊗ₘ bv) ≫ eComp V d du duv := h1
  refine h2'.trans ((congrArg (· ≫ ePostComp (V := V) d (homToOf g)) h1').trans ?_)
  rw [Category.assoc, eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hu : bu = vadjUnit vadjD d u :=
    (vTensorLeftVAdj_unit_eq hbi vadj1 d u).symm
  have hv : bv ≫ ePostComp (V := V) du (homToOf g) =
      (biclosedAdjL hbi adj1 du).homEquiv v (ForgetEnrichment.of V e) g := by
    have hv0 := (biclosedAdjL hbi adj1 du).homEquiv_unit (X := v) (Y := ForgetEnrichment.of V e) g
    rw [biclosed_adjL_unit_app] at hv0
    exact hv0.symm
  rw [hu, hv]
  exact adjUnit_tensor_comp_eq_uncurry_homIso (vTensorLeftVFun L₁) vadjD d e u v _

omit [BraidedCategory V] [MonoidalClosed V] [VMonoidalCategory V D] in
/-- Helper: moving `ePreComp` from the second factor of `eComp` to `ePostComp` on the first
factor, directly from `e_assoc`. -/
private lemma eComp_whiskerLeft_ePreComp {a b b' c : D}
    (k : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V b') :
    ((a ⟶[V] b) ◁ ePreComp (V := V) (homToOf k) c) ≫ eComp V a b c =
      (ePostComp (V := V) a (homToOf k) ▷ (b' ⟶[V] c)) ≫ eComp V a b' c := by
  dsimp only [ePreComp, ePostComp]
  rw [whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc]
  have hcoh : ((a ⟶[V] b) ◁ (λ_ (b' ⟶[V] c)).inv) ≫
        ((a ⟶[V] b) ◁ (homToOf k ▷ (b' ⟶[V] c))) =
      ((ρ_ (a ⟶[V] b)).inv ▷ (b' ⟶[V] c)) ≫
        (((a ⟶[V] b) ◁ homToOf k) ▷ (b' ⟶[V] c)) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] b') (b' ⟶[V] c)).hom := by
    have htri : ((a ⟶[V] b) ◁ (λ_ (b' ⟶[V] c)).inv) ≫
          (α_ (a ⟶[V] b) (𝟙_ V) (b' ⟶[V] c)).inv =
        (ρ_ (a ⟶[V] b)).inv ▷ (b' ⟶[V] c) := by monoidal
    rw [← htri, Category.assoc, ← associator_inv_naturality_middle_assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← Category.assoc ((a ⟶[V] b) ◁ (λ_ (b' ⟶[V] c)).inv), hcoh]
  simp only [Category.assoc]
  congr 1; congr 1
  have hass := e_assoc V a b b' c
  have h1 := congrArg ((α_ (a ⟶[V] b) (b ⟶[V] b') (b' ⟶[V] c)).hom ≫ ·) hass
  simp only [Iso.hom_inv_id_assoc] at h1
  exact h1.symm

/-- Mate evaluation formula for `liftToCompletion`: the `(biclosedAdjL (F a ⊗ L₁ u))`-mate of
`Fbar.map (a ◀ u) (c ◀ w)` factors through `μ_{u, H}`, `G(ev_u)`, `δ_{A, w}`, and `evalF a c`. -/
lemma liftToCompletion_eval_eq {C : Type uC} [EnrichedCategory V C]
    (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : EnrichedFunctor V C D) (x y : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbi vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) vadjD F
    let μ := fun s t : V =>
      enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
        (fun a => G ⋙ tensorLeft (ForgetEnrichment.of V a))
        (biclosedAdjL hbi adj1) L₁ (ForgetEnrichment.of V s) t
    let evalF := fun a c : C =>
      ((biclosedAdjL hbi adj1 (F.obj a)).homEquiv (a ⟶[V] c)
        (ForgetEnrichment.of V (F.obj c))).symm (F.map a c)
    ((biclosedAdjL hbi adj1 (Fbar.obj x)).homEquiv (x ⟶[V] y)
        (ForgetEnrichment.of V (Fbar.obj y))).symm (Fbar.map x y) =
      (α_ (ForgetEnrichment.of V (F.obj x.obj)) (G.obj x.act) (G.obj (x ⟶[V] y))).hom ≫
        (ForgetEnrichment.of V (F.obj x.obj) ◁
          (μ x.act (x ⟶[V] y) ≫
            G.map ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫
            centerLiftDeltaHom adj1 (x.obj ⟶[V] y.obj) y.act)) ≫
        (α_ (ForgetEnrichment.of V (F.obj x.obj)) (G.obj (x.obj ⟶[V] y.obj))
          (G.obj y.act)).inv ≫
        (evalF x.obj y.obj ▷ G.obj y.act) := by
  intro adj1 vadjD G Fbar μ evalF
  let a := x.obj
  let u := x.act
  let c := y.obj
  let w := y.act
  let A := a ⟶[V] c
  let H := x ⟶[V] y
  let μ' : ∀ s t : V, G.obj s ⊗ G.obj t ⟶ G.obj (s ⊗ t) := fun s t => μ s t
  let LHS : (ForgetEnrichment.of V (F.obj a) ⊗ G.obj u) ⊗ G.obj H ⟶
      ForgetEnrichment.of V (Fbar.obj y) :=
    ((biclosedAdjL hbi adj1 (Fbar.obj x)).homEquiv H
      (ForgetEnrichment.of V (Fbar.obj y))).symm (Fbar.map x y)
  let RHS : (ForgetEnrichment.of V (F.obj a) ⊗ G.obj u) ⊗ G.obj H ⟶
      ForgetEnrichment.of V (Fbar.obj y) :=
    (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj u) (G.obj H)).hom ≫
      (ForgetEnrichment.of V (F.obj a) ◁
        (μ' u H ≫ G.map ((ihom.ev u).app (A ⊗ w)) ≫ centerLiftDeltaHom adj1 A w)) ≫
      (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj A) (G.obj w)).inv ≫
      (evalF a c ▷ G.obj w)
  change LHS = RHS -- unfold closed-adjunction unit
  apply ((biclosedAdjL hbi adj1 (Fbar.obj x)).homEquiv H
    (ForgetEnrichment.of V (Fbar.obj y))).injective
  have hEq : ∀ f₁ f₂ : H ⟶ (Fbar.obj x ⟶[V] Fbar.obj y),
      uncurry (A := u) (f₁ ≫ (vadjHomIso vadjD (F.obj a) (Fbar.obj y) u).hom) =
        uncurry (A := u) (f₂ ≫ (vadjHomIso vadjD (F.obj a) (Fbar.obj y) u).hom) → f₁ = f₂ :=
    fun f₁ f₂ h => (Iso.cancel_iso_hom_right f₁ f₂ _).mp (uncurry_injective h)
  apply hEq
  let bw : w ⟶ (F.obj c ⟶[V] Fbar.obj y) := bAdjLUnit hbi adj1 (F.obj c) w
  -- Compute LHS via `biclosed_homEquiv_delta_eq_uncurry`
  have hL : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv (u ⊗ H)
        (ForgetEnrichment.of V (Fbar.obj y))
        ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 u H) ≫
          (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj u) (G.obj H)).inv ≫ LHS) =
      (ihom.ev u).app (A ⊗ w) ≫ (F.map a c ⊗ₘ bw) ≫
        eComp V (F.obj a) (F.obj c) (Fbar.obj y) := by
    refine (biclosed_homEquiv_delta_eq_uncurry hbi vadj1 (F.obj a) (Fbar.obj y) u H LHS).trans ?_
    have hlhs : (biclosedAdjL hbi adj1 (Fbar.obj x)).homEquiv H
          (ForgetEnrichment.of V (Fbar.obj y)) LHS = Fbar.map x y :=
      Equiv.apply_symm_apply _ _
    have hlhs' : uncurry (A := u)
          (((biclosedAdjL hbi adj1 (Fbar.obj x)).homEquiv H
            (ForgetEnrichment.of V (Fbar.obj y)) LHS) ≫
            (vadjHomIso vadjD (F.obj a) (Fbar.obj y) u).hom) =
        uncurry (A := u) (Fbar.map x y ≫ (vadjHomIso vadjD (F.obj a) (Fbar.obj y) u).hom) :=
      congrArg (fun k => uncurry (A := u)
        (k ≫ (vadjHomIso vadjD (F.obj a) (Fbar.obj y) u).hom)) hlhs
    refine hlhs'.trans ?_
    dsimp only [Fbar, liftToCompletion, a, u, c, w]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_ihom_map,
      vTensorLeftVAdj_unit_eq hbi vadj1 (F.obj c) w]
  -- Compute RHS by cancelling `δ ≫ μ = 𝟙` and applying `vMonoidal_oplaxAssoc_eq_whiskerLeft_delta`
  have hR : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv (u ⊗ H)
        (ForgetEnrichment.of V (Fbar.obj y))
        ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 u H) ≫
          (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj u) (G.obj H)).inv ≫ RHS) =
      (ihom.ev u).app (A ⊗ w) ≫ (F.map a c ⊗ₘ bw) ≫
        eComp V (F.obj a) (F.obj c) (Fbar.obj y) := by
    let stepR : ForgetEnrichment.of V (F.obj a) ⊗ G.obj (A ⊗ w) ⟶
        ForgetEnrichment.of V (Fbar.obj y) :=
      (ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 A w) ≫
        (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)
    have hsimp : (ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 u H) ≫
          (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj u) (G.obj H)).inv ≫ RHS =
        (ForgetEnrichment.of V (F.obj a) ◁ G.map ((ihom.ev u).app (A ⊗ w))) ≫ stepR := by
      dsimp only [RHS, stepR]
      rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        ← Category.assoc (centerLiftDeltaHom _ _ _)]
      have hδμ : centerLiftDeltaHom adj1 u H ≫ μ' u H = 𝟙 (G.obj (u ⊗ H)) :=
        vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj1 u H
      rw [hδμ, Category.id_comp, whiskerLeft_comp_assoc]
    have hnatL := (biclosedAdjL hbi adj1 (F.obj a)).homEquiv_naturality_left
      (X := A ⊗ w) (X' := u ⊗ H) (Y := ForgetEnrichment.of V (Fbar.obj y))
      ((ihom.ev u).app (A ⊗ w)) stepR
    refine (congrArg _ hsimp).trans (hnatL.trans (congrArg ((ihom.ev u).app (A ⊗ w) ≫ ·) ?_))
    let FaA := VMonoidalCategory.vTensorObj V (F.obj a) (L₁.obj A)
    let FaAw := VMonoidalCategory.vTensorObj V FaA (L₁.obj w)
    let αA : ForgetEnrichment.of V (F.obj a) ⊗ (G.obj A ⊗ G.obj w) ⟶
        ForgetEnrichment.of V FaA ⊗ G.obj w :=
      (α_ (ForgetEnrichment.of V (F.obj a)) (G.obj A) (G.obj w)).inv
    have hnatR := (biclosedAdjL hbi adj1 (F.obj a)).homEquiv_naturality_right
      (X := A ⊗ w) (Y := ForgetEnrichment.of V FaA ⊗ G.obj w)
      (Y' := ForgetEnrichment.of V (Fbar.obj y))
      ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 A w) ≫ αA)
      (evalF a c ▷ G.obj w)
    have hstepR : stepR =
        ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 A w) ≫ αA) ≫
          (evalF a c ▷ G.obj w) := (Category.assoc _ _ _).symm
    let bA : A ⟶ (F.obj a ⟶[V] FaA) := bAdjLUnit hbi adj1 (F.obj a) A
    let bAw : w ⟶ (FaA ⟶[V] FaAw) := bAdjLUnit hbi adj1 FaA w
    have h1' : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv (A ⊗ w)
          (ForgetEnrichment.of V FaA ⊗ G.obj w)
          ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 A w) ≫ αA) =
        (bA ⊗ₘ bAw) ≫ eComp V (F.obj a) FaA FaAw :=
      vMonoidal_oplaxAssoc_eq_whiskerLeft_delta hbi adj1 (F.obj a) A w
    refine (congrArg _ hstepR).trans (hnatR.trans ?_)
    let evF : ForgetEnrichment.of V FaA ⟶ ForgetEnrichment.of V (F.obj c) := evalF a c
    let evFw : ForgetEnrichment.of V FaAw ⟶ ForgetEnrichment.of V (Fbar.obj y) := evF ▷ G.obj w
    have hrew : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv (A ⊗ w)
            (ForgetEnrichment.of V FaA ⊗ G.obj w)
            ((ForgetEnrichment.of V (F.obj a) ◁ centerLiftDeltaHom adj1 A w) ≫ αA) ≫
          (repFunctor V D (F.obj a)).map (evalF a c ▷ G.obj w) =
        ((bA ⊗ₘ bAw) ≫ eComp V (F.obj a) FaA FaAw) ≫
          ePostComp (V := V) (F.obj a) (homToOf evFw) :=
      congrArg (· ≫ ePostComp (V := V) (F.obj a) (homToOf evFw)) h1'
    refine hrew.trans ?_
    rw [Category.assoc, eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hbw : bAw ≫ ePostComp (V := V) FaA (homToOf evFw) =
        bw ≫ ePreComp (V := V) (homToOf evF) (Fbar.obj y) :=
      bAdjLUnit_ePostComp_whiskerRight hbi adj1 evF w
    rw [hbw]
    have hsplit : (bA ⊗ₘ (bw ≫ ePreComp (V := V) (homToOf evF) (Fbar.obj y))) =
        (bA ⊗ₘ bw) ≫ ((F.obj a ⟶[V] FaA) ◁ ePreComp (V := V) (homToOf evF) (Fbar.obj y)) := by
      rw [← id_tensorHom (F.obj a ⟶[V] FaA) (ePreComp (V := V) (homToOf evF) (Fbar.obj y)),
        tensorHom_comp_tensorHom, Category.comp_id]
    rw [hsplit, Category.assoc, eComp_whiskerLeft_ePreComp evF, ← tensorHom_id]
    have hev : bA ≫ ePostComp (V := V) (F.obj a) (homToOf evF) = F.map a c := by
      have h := ((biclosedAdjL hbi adj1 (F.obj a)).homEquiv A
        (ForgetEnrichment.of V (F.obj c))).apply_symm_apply (F.map a c)
      rw [Adjunction.homEquiv_unit, biclosed_adjL_unit_app] at h
      exact h
    have hfin : (bA ⊗ₘ bw) ≫
          (ePostComp (V := V) (F.obj a) (homToOf evF) ⊗ₘ 𝟙 (F.obj c ⟶[V] Fbar.obj y)) ≫
          eComp V (F.obj a) (F.obj c) (Fbar.obj y) =
        (F.map a c ⊗ₘ bw) ≫ eComp V (F.obj a) (F.obj c) (Fbar.obj y) := by
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hev]
    exact hfin
  exact (biclosed_homEquiv_delta_eq_uncurry hbi vadj1 (F.obj a) (Fbar.obj y) u H LHS).symm.trans <|
    (hL.trans hR.symm).trans <|
      biclosed_homEquiv_delta_eq_uncurry hbi vadj1 (F.obj a) (Fbar.obj y) u H RHS

/-- Action of `liftToCompletion`'s underlying functor on a morphism `completionMkHom f g`:
`F̄^V(f ◀ g) = F^V(f) ⊗ L₁^V(g)`. -/
lemma liftToCompletion_forget_map_completionMkHom {C : Type uC} [EnrichedCategory V C]
    (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : EnrichedFunctor V C D) {a b : C} {u v : V}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (g : u ⟶ v) :
    let vadjD := vTensorLeftVAdj hbi vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) vadjD F
    Fbar.forget.map (completionMkHom f g) = F.forget.map f ⊗ₘ G.map g := by
  intro vadjD G Fbar
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let m₁ : ForgetEnrichment.of V (F.obj a) ⊗ G.obj u ⟶
      ForgetEnrichment.of V (Fbar.obj (Completion.mk b v)) :=
    Fbar.forget.map (completionMkHom f g)
  let m₂ : ForgetEnrichment.of V (F.obj a) ⊗ G.obj u ⟶
      ForgetEnrichment.of V (Fbar.obj (Completion.mk b v)) :=
    F.forget.map f ⊗ₘ G.map g
  change m₁ = m₂ -- unfold closed-adjunction unit
  apply ((biclosedAdjL hbi adj1 (F.obj a)).homEquiv u
    (ForgetEnrichment.of V (Fbar.obj (Completion.mk b v)))).injective
  let bv : v ⟶ (F.obj b ⟶[V] Fbar.obj (Completion.mk b v)) := bAdjLUnit hbi adj1 (F.obj b) v
  have hL : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv u
        (ForgetEnrichment.of V (Fbar.obj (Completion.mk b v))) m₁ =
      (λ_ u).inv ≫ ((ForgetEnrichment.homTo V f ≫ F.map a b) ⊗ₘ (g ≫ bv)) ≫
        eComp V (F.obj a) (F.obj b) (Fbar.obj (Completion.mk b v)) := by
    refine (vTensorLeftVAdj_homEquiv_eq hbi vadj1 (F.obj a) u
      (Fbar.obj (Completion.mk b v)) m₁).symm.trans ?_
    have hcur : (underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbi vadj1 (F.obj a))).homEquiv u
          (ForgetEnrichment.of V (Fbar.obj (Completion.mk b v))) m₁ =
        uncurry' ((ForgetEnrichment.homTo V (completionMkHom f g) ≫
          Fbar.map (Completion.mk a u) (Completion.mk b v)) ≫
          (vadjHomIso vadjD (F.obj a) (Fbar.obj (Completion.mk b v)) u).hom) := by
      dsimp only [underlyingAdjOfVRepVAdj]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    refine hcur.trans ?_
    have hgoal : uncurry' ((ForgetEnrichment.homTo V (completionMkHom f g) ≫
            Fbar.map (Completion.mk a u) (Completion.mk b v)) ≫
          (vadjHomIso vadjD (F.obj a) (Fbar.obj (Completion.mk b v)) u).hom) =
        (λ_ u).inv ≫ ((ForgetEnrichment.homTo V f ≫ F.map a b) ⊗ₘ (g ≫ bv)) ≫
          eComp V (F.obj a) (F.obj b) (Fbar.obj (Completion.mk b v)) := by
      let bv' : v ⟶ (F.obj b ⟶[V] (vTensorLeftVFun L₁ (F.obj b)).obj v) := bv
      -- Unfold `Completion` enriched hom/composition definition.
      change uncurry' ((ForgetEnrichment.homTo V (completionMkHom f g) ≫
            Fbar.map (Completion.mk a u) (Completion.mk b v)) ≫
          (vadjHomIso vadjD (F.obj a) ((vTensorLeftVFun L₁ (F.obj b)).obj v) u).hom) =
        (λ_ u).inv ≫ ((ForgetEnrichment.homTo V f ≫ F.map a b) ⊗ₘ (g ≫ bv')) ≫
          eComp V (F.obj a) (F.obj b) ((vTensorLeftVFun L₁ (F.obj b)).obj v)
      dsimp only [Fbar, liftToCompletion, Completion.obj, Completion.act]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        MonoidalClosed.uncurry', uncurry_natural_left, uncurry_ihom_map,
        ← Category.assoc (u ◁ _)]
      have hmk : (ρ_ u).inv ≫
            (u ◁ ForgetEnrichment.homTo V (completionMkHom f g) ≫
              (ihom.ev u).app ((a ⟶[V] b) ⊗ v)) =
          (λ_ u).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ g) :=
        uncurry'_homTo_completionMkHom f g
      have hbu : vadjUnit vadjD (F.obj b) v = bv' :=
        vTensorLeftVAdj_unit_eq hbi vadj1 (F.obj b) v
      rw [← Category.assoc, ← Category.assoc, hmk, Category.assoc, Category.assoc,
        hbu, ← tensorHom_comp_tensorHom_assoc]
    exact hgoal
  have hR : (biclosedAdjL hbi adj1 (F.obj a)).homEquiv u
        (ForgetEnrichment.of V (Fbar.obj (Completion.mk b v))) m₂ =
      (λ_ u).inv ≫ ((ForgetEnrichment.homTo V f ≫ F.map a b) ⊗ₘ (g ≫ bv)) ≫
        eComp V (F.obj a) (F.obj b) (Fbar.obj (Completion.mk b v)) := by
    let fF : ForgetEnrichment.of V (F.obj a) ⟶ ForgetEnrichment.of V (F.obj b) := F.forget.map f
    let step : ForgetEnrichment.of V (F.obj a) ⊗ G.obj v ⟶
        ForgetEnrichment.of V (Fbar.obj (Completion.mk b v)) := fF ▷ G.obj v
    have hm₂ : m₂ = (ForgetEnrichment.of V (F.obj a) ◁ G.map g) ≫ step :=
      tensorHom_def' fF (G.map g)
    have hnatL := (biclosedAdjL hbi adj1 (F.obj a)).homEquiv_naturality_left
      (X := v) (X' := u) (Y := ForgetEnrichment.of V (Fbar.obj (Completion.mk b v))) g step
    have hu := (biclosedAdjL hbi adj1 (F.obj a)).homEquiv_unit
      (X := v) (Y := ForgetEnrichment.of V (Fbar.obj (Completion.mk b v))) step
    rw [biclosed_adjL_unit_app] at hu
    refine (congrArg _ hm₂).trans (hnatL.trans ((congrArg (g ≫ ·) hu).trans ?_))
    have hbw : bAdjLUnit hbi adj1 (F.obj a) v ≫
          ePostComp (V := V) (F.obj a) (homToOf (fF ▷ G.obj v)) =
        bv ≫ ePreComp (V := V) (homToOf fF) (Fbar.obj (Completion.mk b v)) :=
      bAdjLUnit_ePostComp_whiskerRight hbi adj1 fF v
    have hrew : g ≫ bAdjLUnit hbi adj1 (F.obj a) v ≫ (repFunctor V D (F.obj a)).map step =
        g ≫ bv ≫ ePreComp (V := V) (homToOf fF) (Fbar.obj (Completion.mk b v)) :=
      congrArg (g ≫ ·) hbw
    refine hrew.trans ?_
    dsimp only [ePreComp]
    rw [← Category.assoc g bv, ← Category.assoc (g ≫ bv), leftUnitor_inv_naturality,
      Category.assoc, ← tensorHom_def'_assoc]
    rfl
  exact hL.trans hR.symm

/-- Mate form of `F.vTensorIso_natural` under `biclosedAdjL`. -/
lemma evalF_vTensorIso_natural {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
    (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (a b c d : C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let evalF := fun x y : C =>
      ((biclosedAdjL hbi adj1 (F.toVFunctor.obj x)).homEquiv (x ⟶[V] y)
        (ForgetEnrichment.of V (F.toVFunctor.obj y))).symm (F.toVFunctor.map x y)
    (ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) ◁
        G.map (VMonoidalCategory.vTensorHom a c b d)) ≫
        evalF (VMonoidalCategory.vTensorObj V a b) (VMonoidalCategory.vTensorObj V c d) ≫
        (F.vTensorIso c d).hom =
      ((F.vTensorIso a b).hom ▷ G.obj ((a ⟶[V] c) ⊗ (b ⟶[V] d))) ≫
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
          (F.toVFunctor.obj a) (F.toVFunctor.obj b)) ◁
          centerLiftDeltaHom adj1 (a ⟶[V] c) (b ⟶[V] d)) ≫
        (α_ (ForgetEnrichment.of V (F.toVFunctor.obj a) ⊗
            ForgetEnrichment.of V (F.toVFunctor.obj b))
          (G.obj (a ⟶[V] c)) (G.obj (b ⟶[V] d))).inv ≫
        (((α_ (ForgetEnrichment.of V (F.toVFunctor.obj a))
            (ForgetEnrichment.of V (F.toVFunctor.obj b)) (G.obj (a ⟶[V] c))).hom ≫
          (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁
            (centerHalfBraiding hbi adj1 (a ⟶[V] c)
              (ForgetEnrichment.of V (F.toVFunctor.obj b))).hom) ≫
          (α_ (ForgetEnrichment.of V (F.toVFunctor.obj a)) (G.obj (a ⟶[V] c))
            (ForgetEnrichment.of V (F.toVFunctor.obj b))).inv) ▷ G.obj (b ⟶[V] d)) ≫
        (α_ (ForgetEnrichment.of V (F.toVFunctor.obj a) ⊗ G.obj (a ⟶[V] c))
          (ForgetEnrichment.of V (F.toVFunctor.obj b)) (G.obj (b ⟶[V] d))).hom ≫
        (evalF a c ⊗ₘ evalF b d) := by
  intro adj1 G evalF
  let ab := VMonoidalCategory.vTensorObj V a b
  let cd := VMonoidalCategory.vTensorObj V c d
  let Fa := F.toVFunctor.obj a
  let Fb := F.toVFunctor.obj b
  let Fc := F.toVFunctor.obj c
  let Fd := F.toVFunctor.obj d
  let Fab := F.toVFunctor.obj ab
  let Fcd := F.toVFunctor.obj cd
  let A := a ⟶[V] c
  let B := b ⟶[V] d
  let h := congrArg (((biclosedAdjL hbi adj1 Fab).homEquiv (A ⊗ B)
      (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fc Fd))).symm)
    (F.vTensorIso_natural a b c d)
  have hL : ((biclosedAdjL hbi adj1 Fab).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fc Fd))).symm
        (VMonoidalCategory.vTensorHom a c b d ≫
          F.toVFunctor.map ab cd ≫
          ePostComp (V := V) Fab (homToOf (F.vTensorIso c d).hom)) =
      (ForgetEnrichment.of V Fab ◁ G.map (VMonoidalCategory.vTensorHom a c b d)) ≫
        evalF ab cd ≫ (F.vTensorIso c d).hom := by
    have h1 := biclosed_symm_ePostComp hbi adj1
      (VMonoidalCategory.vTensorHom a c b d ≫ F.toVFunctor.map ab cd) (F.vTensorIso c d).hom
    have h2 := (biclosedAdjL hbi adj1 Fab).homEquiv_naturality_left_symm
      (VMonoidalCategory.vTensorHom a c b d) (F.toVFunctor.map ab cd)
    have hass : VMonoidalCategory.vTensorHom a c b d ≫ F.toVFunctor.map ab cd ≫
          ePostComp (V := V) Fab (homToOf (F.vTensorIso c d).hom) =
        (VMonoidalCategory.vTensorHom a c b d ≫ F.toVFunctor.map ab cd) ≫
          ePostComp (V := V) Fab (homToOf (F.vTensorIso c d).hom) := (Category.assoc _ _ _).symm
    exact (congrArg _ hass).trans <| h1.trans <|
      (congrArg (· ≫ (F.vTensorIso c d).hom) h2).trans (Category.assoc _ _ _)
  have hR : ((biclosedAdjL hbi adj1 Fab).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fc Fd))).symm
        ((F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
          VMonoidalCategory.vTensorHom Fa Fc Fb Fd ≫
          ePreComp (V := V) (homToOf (F.vTensorIso a b).hom)
            (VMonoidalCategory.vTensorObj V Fc Fd)) =
      ((F.vTensorIso a b).hom ▷ G.obj (A ⊗ B)) ≫
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fa Fb) ◁
          centerLiftDeltaHom adj1 A B) ≫
        (α_ (ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb) (G.obj A) (G.obj B)).inv ≫
        (((α_ (ForgetEnrichment.of V Fa) (ForgetEnrichment.of V Fb) (G.obj A)).hom ≫
          (ForgetEnrichment.of V Fa ◁
            (centerHalfBraiding hbi adj1 A (ForgetEnrichment.of V Fb)).hom) ≫
          (α_ (ForgetEnrichment.of V Fa) (G.obj A) (ForgetEnrichment.of V Fb)).inv) ▷ G.obj B) ≫
        (α_ (ForgetEnrichment.of V Fa ⊗ G.obj A) (ForgetEnrichment.of V Fb) (G.obj B)).hom ≫
        (evalF a c ⊗ₘ evalF b d) := by
    have h1 := biclosed_symm_ePreComp hbi adj1
      ((F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
        VMonoidalCategory.vTensorHom Fa Fc Fb Fd) (F.vTensorIso a b).hom
    have h2 := (biclosedAdjL hbi adj1
        (VMonoidalCategory.vTensorObj V Fa Fb)).homEquiv_naturality_left_symm
      (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d)
      (VMonoidalCategory.vTensorHom Fa Fc Fb Fd)
    have h3 := biclosed_vTensorHom_mate_symm hbi adj1 Fa Fc Fb Fd
    have hass : (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
          VMonoidalCategory.vTensorHom Fa Fc Fb Fd ≫
          ePreComp (V := V) (homToOf (F.vTensorIso a b).hom)
            (VMonoidalCategory.vTensorObj V Fc Fd) =
        ((F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
          VMonoidalCategory.vTensorHom Fa Fc Fb Fd) ≫
          ePreComp (V := V) (homToOf (F.vTensorIso a b).hom)
            (VMonoidalCategory.vTensorObj V Fc Fd) := (Category.assoc _ _ _).symm
    refine (congrArg _ hass).trans <| h1.trans <|
      (congrArg ((F.vTensorIso a b).hom ▷ G.obj (A ⊗ B) ≫ ·) (h2.trans (congrArg _ h3))).trans ?_
    -- Push `G.map (F.map a c ⊗ₘ F.map b d)` past `δ`, associators, and `centerHalfBraiding`
    have hδnat : G.map (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
          centerLiftDeltaHom adj1 (Fa ⟶[V] Fc) (Fb ⟶[V] Fd) =
        centerLiftDeltaHom adj1 A B ≫
          (G.map (F.toVFunctor.map a c) ⊗ₘ G.map (F.toVFunctor.map b d)) := by
      have hdn := congrArg (fun k => k.toCenterHom.f)
        (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbi adj1)
          (F.toVFunctor.map a c) (F.toVFunctor.map b d))
      exact hdn.symm
    have hcomm : (ForgetEnrichment.of V Fb ◁ G.map (F.toVFunctor.map a c)) ≫
          (centerHalfBraiding hbi adj1 (Fa ⟶[V] Fc) (ForgetEnrichment.of V Fb)).hom =
        (centerHalfBraiding hbi adj1 A (ForgetEnrichment.of V Fb)).hom ≫
          (G.map (F.toVFunctor.map a c) ▷ ForgetEnrichment.of V Fb) :=
      DrinfeldCenter.hom_comm_rBraid ((centerLiftFunctor hbi adj1).map (F.toVFunctor.map a c))
        (ForgetEnrichment.of V Fb)
    let εA : ForgetEnrichment.of V Fa ⊗ G.obj (Fa ⟶[V] Fc) ⟶ ForgetEnrichment.of V Fc :=
      (biclosedAdjL hbi adj1 Fa).counit.app (ForgetEnrichment.of V Fc)
    let εB : ForgetEnrichment.of V Fb ⊗ G.obj (Fb ⟶[V] Fd) ⟶ ForgetEnrichment.of V Fd :=
      (biclosedAdjL hbi adj1 Fb).counit.app (ForgetEnrichment.of V Fd)
    have hevA : (ForgetEnrichment.of V Fa ◁ G.map (F.toVFunctor.map a c)) ≫ εA = evalF a c :=
      ((biclosedAdjL hbi adj1 Fa).homEquiv_counit (X := A)
        (Y := ForgetEnrichment.of V Fc) (g := F.toVFunctor.map a c)).symm
    have hevB : (ForgetEnrichment.of V Fb ◁ G.map (F.toVFunctor.map b d)) ≫ εB = evalF b d :=
      ((biclosedAdjL hbi adj1 Fb).homEquiv_counit (X := B)
        (Y := ForgetEnrichment.of V Fd) (g := F.toVFunctor.map b d)).symm
    have hinner : ((ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb) ◁
            G.map (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d)) ≫
          ((ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb) ◁
            centerLiftDeltaHom adj1 (Fa ⟶[V] Fc) (Fb ⟶[V] Fd)) ≫
          (α_ (ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb)
            (G.obj (Fa ⟶[V] Fc)) (G.obj (Fb ⟶[V] Fd))).inv ≫
          (((α_ (ForgetEnrichment.of V Fa) (ForgetEnrichment.of V Fb)
                (G.obj (Fa ⟶[V] Fc))).hom ≫
              (ForgetEnrichment.of V Fa ◁
                (centerHalfBraiding hbi adj1 (Fa ⟶[V] Fc) (ForgetEnrichment.of V Fb)).hom) ≫
              (α_ (ForgetEnrichment.of V Fa) (G.obj (Fa ⟶[V] Fc))
                (ForgetEnrichment.of V Fb)).inv) ▷ G.obj (Fb ⟶[V] Fd)) ≫
          (α_ (ForgetEnrichment.of V Fa ⊗ G.obj (Fa ⟶[V] Fc))
            (ForgetEnrichment.of V Fb) (G.obj (Fb ⟶[V] Fd))).hom ≫ (εA ⊗ₘ εB) =
        ((ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb) ◁
            centerLiftDeltaHom adj1 A B) ≫
          (α_ (ForgetEnrichment.of V Fa ⊗ ForgetEnrichment.of V Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ (ForgetEnrichment.of V Fa) (ForgetEnrichment.of V Fb) (G.obj A)).hom ≫
            (ForgetEnrichment.of V Fa ◁
              (centerHalfBraiding hbi adj1 A (ForgetEnrichment.of V Fb)).hom) ≫
            (α_ (ForgetEnrichment.of V Fa) (G.obj A) (ForgetEnrichment.of V Fb)).inv) ▷ G.obj B) ≫
          (α_ (ForgetEnrichment.of V Fa ⊗ G.obj A) (ForgetEnrichment.of V Fb) (G.obj B)).hom ≫
          (evalF a c ⊗ₘ evalF b d) := by
      rw [← whiskerLeft_comp_assoc, hδnat, whiskerLeft_comp_assoc]
      congr 1
      rw [tensorHom_def (G.map (F.toVFunctor.map a c)), whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc,
        ← id_tensorHom (ForgetEnrichment.of V Fa ⊗ G.obj (Fa ⟶[V] Fc))
          (ForgetEnrichment.of V Fb ◁ G.map (F.toVFunctor.map b d)),
        tensorHom_comp_tensorHom, Category.id_comp, hevB]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hcomm,
        whiskerLeft_comp_assoc, associator_inv_naturality_middle,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        associator_naturality_left_assoc,
        ← tensorHom_id (ForgetEnrichment.of V Fa ◁ G.map (F.toVFunctor.map a c))
          (ForgetEnrichment.of V Fb ⊗ G.obj B),
        tensorHom_comp_tensorHom, Category.id_comp, hevA,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
    exact congrArg ((F.vTensorIso a b).hom ▷ G.obj (A ⊗ B) ≫ ·) hinner
  exact hL.symm.trans (h.trans hR)

end MateCalculus

/-! ### Part 3: Drinfeld Center Coherence and Unit Mate Helpers -/

section CenterHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

omit [MonoidalClosed V] in
/-- Explicit formula for `ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 d (𝟙_ V))` in `D^V`:
it equals `(ρ_ (of d)).inv ≫ (of d ◁ (centerLiftEtaIso adj1).inv)`. -/
lemma homOf_bAdjLUnit_unit (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (d : D) :
    (ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 d (𝟙_ V)) :
        ForgetEnrichment.of V d ⟶ ForgetEnrichment.of V d ⊗ F.obj (𝟙_ V)) =
      (ρ_ (ForgetEnrichment.of V d)).inv ≫
        (ForgetEnrichment.of V d ◁ (centerLiftEtaIso adj1).inv) := by
  let I_D : D := VMonoidalCategory.vUnit V
  let f : ForgetEnrichment.of V d ⊗ F.obj (𝟙_ V) ⟶ ForgetEnrichment.of V d :=
    (ForgetEnrichment.of V d ◁ (centerLiftEtaIso adj1).hom) ≫
      (ρ_ (ForgetEnrichment.of V d)).hom
  have hf_mate : bAdjLUnit hbi adj1 d (𝟙_ V) ≫ ePostComp (V := V) d (homToOf f) = eId V d := by
    have h1 := closed_adjL_homEquiv_whiskerLeft adj1 d (biclosedHL hbi d)
      (centerLiftEtaIso adj1).hom
    rw [Adjunction.homEquiv_unit] at h1
    have h1' : bAdjLUnit hbi adj1 d (𝟙_ V) ≫
          ePostComp (V := V) d (homToOf (ForgetEnrichment.of V d ◁ (centerLiftEtaIso adj1).hom)) =
        adj1Mate adj1 (centerLiftEtaIso adj1).hom ≫
          vTensorLeftMap d I_D I_D ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv)
            (VMonoidalCategory.vTensorObj V d I_D) := h1
    dsimp only [f]
    rw [← ePostComp_homToOf_comp, ← Category.assoc, h1', centerLift_etaIso_hom_mate adj1]
    have hmap : eId V I_D ≫ vTensorLeftMap d I_D I_D =
        eId V (VMonoidalCategory.vTensorObj V d I_D) :=
      (vTensorLeft V d).map_id I_D
    rw [← Category.assoc (eId V I_D), hmap, Category.assoc, ePreComp_ePostComp]
    have he1 : eId V (VMonoidalCategory.vTensorObj V d I_D) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V d I_D)
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom) =
        homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom := by
      dsimp only [ePostComp]
      rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
      have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
      rw [hlr, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
        e_id_comp, Category.comp_id]
    have hfin : eId V (VMonoidalCategory.vTensorObj V d I_D) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V d I_D)
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv) d =
        eId V d := by
      rw [← Category.assoc, he1]
      -- Unfold definitional equality for rewriting.
      change homToOf (VMonoidalCategory.vRightUnitor (V := V) d).hom ≫
          (λ_ _).inv ≫ (homToOf (VMonoidalCategory.vRightUnitor (V := V) d).inv ▷ _) ≫
          eComp V d (VMonoidalCategory.vTensorObj V d I_D) d = eId V d
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
      have hc := ForgetEnrichment.homTo_comp V (VMonoidalCategory.vRightUnitor (V := V) d).inv
        (VMonoidalCategory.vRightUnitor (V := V) d).hom
      rw [Iso.inv_hom_id, ForgetEnrichment.homTo_id] at hc
      exact (Category.assoc _ _ _).symm.trans hc.symm
    exact hfin
  have hcomp_id : (ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 d (𝟙_ V)) :
        ForgetEnrichment.of V d ⟶ ForgetEnrichment.of V d ⊗ F.obj (𝟙_ V)) ≫ f =
      𝟙 (ForgetEnrichment.of V d) := by
    apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_id]
    have hcomp := ForgetEnrichment.homTo_comp V
      (ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 d (𝟙_ V)) :
        ForgetEnrichment.of V d ⟶ ForgetEnrichment.of V d ⊗ F.obj (𝟙_ V)) f
    rw [ForgetEnrichment.homTo_homOf] at hcomp
    rw [hcomp]
    have hpe : (λ_ (𝟙_ V)).inv ≫ (bAdjLUnit hbi adj1 d (𝟙_ V) ⊗ₘ homToOf f) ≫
          eComp V d (VMonoidalCategory.vTensorObj V d (ForgetEnrichment.to V (F.obj (𝟙_ V)))) d =
        bAdjLUnit hbi adj1 d (𝟙_ V) ≫ ePostComp (V := V) d (homToOf f) := by
      dsimp only [ePostComp]
      have hlr : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
      rw [hlr, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
    exact (Category.assoc _ _ _).trans (hpe.trans hf_mate)
  have hfinv : ((ρ_ (ForgetEnrichment.of V d)).inv ≫
        (ForgetEnrichment.of V d ◁ (centerLiftEtaIso adj1).inv)) ≫ f =
      𝟙 (ForgetEnrichment.of V d) := by
    dsimp only [f]
    rw [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  have : IsIso f := by
    dsimp only [f]
    infer_instance
  exact (cancel_mono f).mp (hcomp_id.trans hfinv.symm)

omit [MonoidalClosed V] in
/-- Half-braiding of `centerLiftFunctor` with the monoidal unit `1_D`. -/
lemma centerHalfBraiding_tensorUnit (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (u : V) :
    (centerHalfBraiding hbi adj1 u (𝟙_ (ForgetEnrichment V D))).hom =
      (λ_ (F.obj u)).hom ≫ (ρ_ (F.obj u)).inv := by
  have hm := centerHalfBraiding_monoidal hbi adj1 u (𝟙_ (ForgetEnrichment V D))
    (𝟙_ (ForgetEnrichment V D))
  have hnat := centerHalfBraiding_naturality hbi adj1 u (λ_ (𝟙_ (ForgetEnrichment V D))).hom
  have h1 : (centerHalfBraiding hbi adj1 u
        (𝟙_ (ForgetEnrichment V D) ⊗ 𝟙_ (ForgetEnrichment V D))).hom ≫
      (F.obj u ◁ (λ_ (𝟙_ (ForgetEnrichment V D))).hom) =
      ((λ_ (𝟙_ (ForgetEnrichment V D))).hom ▷ F.obj u) ≫
        (centerHalfBraiding hbi adj1 u (𝟙_ (ForgetEnrichment V D))).hom := hnat.symm
  rw [hm] at h1
  let e : 𝟙_ (ForgetEnrichment V D) ⊗ F.obj u ≅ F.obj u ⊗ 𝟙_ (ForgetEnrichment V D) :=
    centerHalfBraiding hbi adj1 u (𝟙_ (ForgetEnrichment V D))
  have h2 : (α_ (𝟙_ (ForgetEnrichment V D)) (𝟙_ (ForgetEnrichment V D)) (F.obj u)).hom ≫
        (𝟙_ (ForgetEnrichment V D) ◁ e.hom) ≫
        (α_ (𝟙_ (ForgetEnrichment V D)) (F.obj u) (𝟙_ (ForgetEnrichment V D))).inv ≫
        (e.hom ▷ 𝟙_ (ForgetEnrichment V D)) ≫
        (α_ (F.obj u) (𝟙_ (ForgetEnrichment V D)) (𝟙_ (ForgetEnrichment V D))).hom ≫
        (F.obj u ◁ (λ_ (𝟙_ (ForgetEnrichment V D))).hom) =
      ((λ_ (𝟙_ (ForgetEnrichment V D))).hom ▷ F.obj u) ≫ e.hom := by
    simpa only [Category.assoc] using h1
  have hL_nat : 𝟙_ (ForgetEnrichment V D) ◁ e.hom =
      (λ_ (𝟙_ (ForgetEnrichment V D) ⊗ F.obj u)).hom ≫ e.hom ≫
        (λ_ (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D))).inv := by
    rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have hR_nat : e.hom ▷ 𝟙_ (ForgetEnrichment V D) =
      (ρ_ (𝟙_ (ForgetEnrichment V D) ⊗ F.obj u)).hom ≫ e.hom ≫
        (ρ_ (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D))).inv := by
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have hc1 : (α_ (𝟙_ (ForgetEnrichment V D)) (𝟙_ (ForgetEnrichment V D)) (F.obj u)).hom ≫
        (λ_ (𝟙_ (ForgetEnrichment V D) ⊗ F.obj u)).hom =
      (λ_ (𝟙_ (ForgetEnrichment V D))).hom ▷ F.obj u := by monoidal
  have hc2 : (λ_ (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D))).inv ≫
        (α_ (𝟙_ (ForgetEnrichment V D)) (F.obj u) (𝟙_ (ForgetEnrichment V D))).inv ≫
        (ρ_ (𝟙_ (ForgetEnrichment V D) ⊗ F.obj u)).hom =
      (ρ_ (F.obj u)).hom ≫ (λ_ (F.obj u)).inv := by monoidal
  have hc3 : (ρ_ (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D))).inv ≫
        (α_ (F.obj u) (𝟙_ (ForgetEnrichment V D)) (𝟙_ (ForgetEnrichment V D))).hom ≫
        (F.obj u ◁ (λ_ (𝟙_ (ForgetEnrichment V D))).hom) =
      𝟙 (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D)) := by monoidal
  rw [hL_nat, hR_nat] at h2
  simp only [Category.assoc] at h2
  rw [← Category.assoc (α_ _ _ _).hom, hc1, reassoc_of% hc2, hc3, Category.comp_id] at h2
  have hcancel : (ρ_ (F.obj u)).hom ≫ (λ_ (F.obj u)).inv ≫ e.hom =
      𝟙 (F.obj u ⊗ 𝟙_ (ForgetEnrichment V D)) := by
    have : IsIso (((λ_ (𝟙_ (ForgetEnrichment V D))).hom ▷ F.obj u) ≫ e.hom) := inferInstance
    apply (cancel_epi (((λ_ (𝟙_ (ForgetEnrichment V D))).hom ▷ F.obj u) ≫ e.hom)).mp
    simpa only [Category.assoc, Category.comp_id] using h2
  have hfin := congrArg (((λ_ (F.obj u)).hom ≫ (ρ_ (F.obj u)).inv) ≫ ·) hcancel
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id] at hfin
  exact hfin

omit [MonoidalClosed V] in
/-- Half-braiding of `centerLiftFunctor` at `𝟙_ V` composed with `centerLiftEtaIso`. -/
lemma centerHalfBraiding_unit_comp_eta (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (b : ForgetEnrichment V D) :
    (centerHalfBraiding hbi adj1 (𝟙_ V) b).hom ≫ ((centerLiftEtaIso adj1).hom ▷ b) =
      (b ◁ (centerLiftEtaIso adj1).hom) ≫ (ρ_ b).hom ≫ (λ_ b).inv := by
  have hc := DrinfeldCenter.hom_comm_rBraid (centerLiftEta hbi adj1) b
  exact hc.symm

omit [MonoidalClosed V] in
/-- Half-braiding of `centerLiftFunctor` at `u ⊗ v` composed with `centerLiftDeltaHom`. -/
lemma centerHalfBraiding_tensor_comp_delta (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V))
    (u v : V) (b : ForgetEnrichment V D) :
    (centerHalfBraiding hbi adj1 (u ⊗ v) b).hom ≫ (centerLiftDeltaHom adj1 u v ▷ b) =
      (b ◁ centerLiftDeltaHom adj1 u v) ≫
        (α_ b (F.obj u) (F.obj v)).inv ≫
        ((centerHalfBraiding hbi adj1 u b).hom ▷ F.obj v) ≫
        (α_ (F.obj u) b (F.obj v)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 v b).hom) ≫
        (α_ (F.obj u) (F.obj v) b).inv := by
  have hc := DrinfeldCenter.hom_comm_rBraid (centerLiftDelta hbi adj1 u v) b
  dsimp only [DrinfeldCenter.rBraid] at hc
  rw [DrinfeldCenter.tensorObj_halfBraiding_hom] at hc
  exact hc.symm

omit [MonoidalClosed V] in
/-- Oplax associativity of `centerLiftDeltaHom` in `D^V`. -/
lemma centerLift_deltaHom_assoc (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (u v w : V) :
    F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
        (F.obj u ◁ centerLiftDeltaHom adj1 v w) =
      centerLiftDeltaHom adj1 (u ⊗ v) w ≫ (centerLiftDeltaHom adj1 u v ▷ F.obj w) ≫
        (α_ (F.obj u) (F.obj v) (F.obj w)).hom := by
  have h := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.oplax_associativity (centerLiftFunctor hbi adj1) u v w)
  exact h.symm

omit [MonoidalClosed V] in
/-- Oplax left unitality of `centerLiftDeltaHom` and `centerLiftEtaIso` in `D^V`. -/
lemma centerLift_deltaHom_leftUnitality (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (u : V) :
    centerLiftDeltaHom adj1 (𝟙_ V) u ≫ ((centerLiftEtaIso adj1).hom ▷ F.obj u) ≫
        (λ_ (F.obj u)).hom =
      F.map (λ_ u).hom := by
  have hl := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.oplax_left_unitality (centerLiftFunctor hbi adj1) u)
  have hlu : (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f = (λ_ (F.obj u)).inv := by
    have hi := congrArg (fun k => k.toCenterHom.f)
      (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv_hom_id
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f ≫ (λ_ (F.obj u)).hom =
      𝟙 (F.obj u) at hi
    exact (cancel_mono (λ_ (F.obj u)).hom).mp (hi.trans (Iso.inv_hom_id (λ_ (F.obj u))).symm)
  rw [hlu] at hl
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change (λ_ (F.obj u)).inv = F.map (λ_ u).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) u ≫
      ((centerLiftEtaIso adj1).hom ▷ F.obj u) at hl
  have h1 := congrArg (fun k => F.map (λ_ u).hom ≫ k ≫ (λ_ (F.obj u)).hom) hl.symm
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp_assoc,
    Iso.hom_inv_id, F.map_id, Category.id_comp] at h1
  exact h1

omit [MonoidalClosed V] in
/-- Oplax right unitality of `centerLiftDeltaHom` and `centerLiftEtaIso` in `D^V`. -/
lemma centerLift_deltaHom_rightUnitality (hbi : IsCentralClosedVMonoidal V D)
    {F : V ⥤ ForgetEnrichment V D}
    (adj1 : F ⊣ repFunctor V D (VMonoidalCategory.vUnit V)) (u : V) :
    centerLiftDeltaHom adj1 u (𝟙_ V) ≫ (F.obj u ◁ (centerLiftEtaIso adj1).hom) ≫
        (ρ_ (F.obj u)).hom =
      F.map (ρ_ u).hom := by
  have hr := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.oplax_right_unitality (centerLiftFunctor hbi adj1) u)
  have hru : (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f = (ρ_ (F.obj u)).inv := by
    have hi := congrArg (fun k => k.toCenterHom.f)
      (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv_hom_id
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f ≫ (ρ_ (F.obj u)).hom =
      𝟙 (F.obj u) at hi
    exact (cancel_mono (ρ_ (F.obj u)).hom).mp (hi.trans (Iso.inv_hom_id (ρ_ (F.obj u))).symm)
  rw [hru] at hr
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change (ρ_ (F.obj u)).inv = F.map (ρ_ u).inv ≫ centerLiftDeltaHom adj1 u (𝟙_ V) ≫
      (F.obj u ◁ (centerLiftEtaIso adj1).hom) at hr
  have h1 := congrArg (fun k => F.map (ρ_ u).hom ≫ k ≫ (ρ_ (F.obj u)).hom) hr.symm
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp_assoc,
    Iso.hom_inv_id, F.map_id, Category.id_comp] at h1
  exact h1

/-- Typed strong tensorator isomorphism `L₁(u ⊗ v) ≅ L₁(u) ⊗ L₁(v)` in `D^V` when `R^{1_D}`
admits a left `V`-adjoint `L₁`. -/
@[expose]
noncomputable def centerLiftDeltaIso (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V))) (u v : V) :
    ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj (u ⊗ v) ≅
      ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj u ⊗
        ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj v where
  hom := centerLiftDeltaHom (underlyingAdjOfVRepVAdj vadj1) u v
  inv := enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
    (fun a => ((vhatForgetEquiv V).inverse ⋙ L₁.forget) ⋙ tensorLeft (ForgetEnrichment.of V a))
    (biclosedAdjL hbi (underlyingAdjOfVRepVAdj vadj1)) L₁ (ForgetEnrichment.of V u) v
  hom_inv_id := vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj1 u v
  inv_hom_id := vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj1 u v

/-- Naturality of `(centerLiftDeltaIso hbi vadj1 u v).inv`. -/
lemma centerLiftDeltaIso_inv_natural (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    {s₁ s₂ t₁ t₂ : V} (f : s₁ ⟶ s₂) (g : t₁ ⟶ t₂) :
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    (G.map f ⊗ₘ G.map g) ≫ (centerLiftDeltaIso hbi vadj1 s₂ t₂).inv =
      (centerLiftDeltaIso hbi vadj1 s₁ t₁).inv ≫ G.map (f ⊗ₘ g) := by
  intro G
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  have hdn := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbi adj1) f g)
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change (centerLiftDeltaIso hbi vadj1 s₁ t₁).hom ≫ (G.map f ⊗ₘ G.map g) =
    G.map (f ⊗ₘ g) ≫ (centerLiftDeltaIso hbi vadj1 s₂ t₂).hom at hdn
  have h1 := congrArg (fun k => (centerLiftDeltaIso hbi vadj1 s₁ t₁).inv ≫ k ≫
    (centerLiftDeltaIso hbi vadj1 s₂ t₂).inv) hdn
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h1
  exact h1

/-- Associativity of `(centerLiftDeltaIso hbi vadj1 u v).inv`. -/
lemma centerLiftDeltaIso_inv_assoc (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V))) (r s t : V) :
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    ((centerLiftDeltaIso hbi vadj1 r s).inv ▷ G.obj t) ≫
        (centerLiftDeltaIso hbi vadj1 (r ⊗ s) t).inv ≫ G.map (α_ r s t).hom =
      (α_ (G.obj r) (G.obj s) (G.obj t)).hom ≫
        (G.obj r ◁ (centerLiftDeltaIso hbi vadj1 s t).inv) ≫
        (centerLiftDeltaIso hbi vadj1 r (s ⊗ t)).inv := by
  intro G
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  have ha := centerLift_deltaHom_assoc hbi adj1 r s t
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change G.map (α_ r s t).hom ≫ (centerLiftDeltaIso hbi vadj1 r (s ⊗ t)).hom ≫
      (G.obj r ◁ (centerLiftDeltaIso hbi vadj1 s t).hom) =
    (centerLiftDeltaIso hbi vadj1 (r ⊗ s) t).hom ≫
      ((centerLiftDeltaIso hbi vadj1 r s).hom ▷ G.obj t) ≫
      (α_ (G.obj r) (G.obj s) (G.obj t)).hom at ha
  -- Cancel the isomorphisms from both sides
  rw [← Iso.cancel_iso_hom_left
      (whiskerRightIso (centerLiftDeltaIso hbi vadj1 r s) (G.obj t)) _ _,
    ← Iso.cancel_iso_hom_left (centerLiftDeltaIso hbi vadj1 (r ⊗ s) t) _ _]
  simp only [whiskerRightIso_hom, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← Iso.cancel_iso_hom_right _ _ (centerLiftDeltaIso hbi vadj1 r (s ⊗ t)),
    ← Iso.cancel_iso_hom_right _ _ (whiskerLeftIso (G.obj r) (centerLiftDeltaIso hbi vadj1 s t))]
  simp only [whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]
  exact ha

/-- Braided compatibility of `(centerLiftDeltaIso hbi vadj1 s t).inv` with `β_ s t`. -/
lemma centerLiftDeltaIso_inv_braid (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V))) (s t : V) :
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    (centerLiftDeltaIso hbi vadj1 s t).inv ≫ G.map (β_ s t).hom =
      (centerHalfBraiding hbi adj1 t (G.obj s)).hom ≫ (centerLiftDeltaIso hbi vadj1 t s).inv := by
  intro G adj1
  have hb := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxBraided.braided (F := centerLiftFunctor hbi adj1) s t)
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change G.map (β_ s t).hom ≫ (centerLiftDeltaIso hbi vadj1 t s).hom =
    (centerLiftDeltaIso hbi vadj1 s t).hom ≫
      (β_ ((centerLiftFunctor hbi adj1).obj s)
        ((centerLiftFunctor hbi adj1).obj t)).hom.toCenterHom.f at hb
  rw [DrinfeldCenter.braiding_hom_f] at hb
  -- Unfold `centerLiftFunctor` oplax monoidal data.
  change G.map (β_ s t).hom ≫ (centerLiftDeltaIso hbi vadj1 t s).hom =
    (centerLiftDeltaIso hbi vadj1 s t).hom ≫ (centerHalfBraiding hbi adj1 t (G.obj s)).hom at hb
  have h := congrArg (fun k => (centerLiftDeltaIso hbi vadj1 s t).inv ≫ k ≫
    (centerLiftDeltaIso hbi vadj1 t s).inv) hb
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  exact h

/-- Inverse braided compatibility:
`μ_{t,s} ≫ G(β_{s,t}⁻¹) = (centerHalfBraiding t (G s)).inv ≫ μ_{s,t}`. -/
lemma centerLiftDeltaIso_inv_braid_inv (hbi : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V))) (s t : V) :
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    (centerLiftDeltaIso hbi vadj1 t s).inv ≫ G.map (β_ s t).inv =
      (centerHalfBraiding hbi adj1 t (G.obj s)).inv ≫ (centerLiftDeltaIso hbi vadj1 s t).inv := by
  intro G adj1
  dsimp only [G, adj1]
  have hb := centerLiftDeltaIso_inv_braid hbi vadj1 s t
  have h := congrArg (fun k =>
    (centerHalfBraiding hbi (underlyingAdjOfVRepVAdj vadj1) t
        (((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj s)).inv ≫ k ≫
      ((vhatForgetEquiv V).inverse ⋙ L₁.forget).map (β_ s t).inv) hb.symm
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  exact h

end CenterHelpers

end

end Papers.arxiv_1809_09782
