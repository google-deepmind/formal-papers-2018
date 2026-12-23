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

public import Papers.arxiv_1809_09782.CompletionVMonoidalUniversal
public import Papers.arxiv_1809_09782.CompletionLiftUnique
public import Papers.arxiv_1809_09782.ClosedVMonoidalAdj

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Uniqueness in the universal property of the `V`-monoidal completion (Theorem 8.3)

This file proves the uniqueness assertion of Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`)
of Morrison–Penneys–Plavnik, "Completion for braided enriched monoidal categories"
(arXiv:1809.09782): the tensored `V`-monoidal lift `(F̄, ν^{F̄})` of a `V`-monoidal functor
`F : C → D`, with its `V`-monoidal natural isomorphism `σ : F ≅ I ∘ F̄`, is unique up to unique
compatible `V`-monoidal natural isomorphism (`liftToCompletionVMonoidal_unique`).

By Theorem 5.7 (`liftToCompletion_unique`) there is a unique `V`-natural isomorphism
`τ : F̄ ⇒ G` compatible with `σ` and `σ'`, so it remains to show that `τ` is monoidal. Following
the paper, the tensor product in `C̄` of the arrows `η_{a,u}` and `η_{b,v}` is the arrow
`η_{a ⊗ b, u ⊗ v}` (`completionUnitArrow_tensor`). Taking mates under the copower
`F̄((a ⊗ b) ◀ (u ⊗ v)) = F(a ⊗ b) ◁ (u ⊗ v)`, `V`-naturality of the tensorators reduces both sides
of the monoidality equation to the same expression (`liftComparisonArrow_tensor`,
`vadjUnit_ePostComp_liftVTensorIso`, `liftComparison_vTensor`). The unit condition follows from
the unit conditions on `σ` and `σ'` (`liftComparison_vUnit`).
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD

public section

section UnitArrowTensor

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

omit [MonoidalClosed V] in
/-- Moving the braiding `β_{B,u}⁻¹` past a tensor product of `1_V`-points. -/
private lemma tensorHom_braid_inv_swap {A B u₁ u₂ v₁ v₂ : V} (h₁ : 𝟙_ V ⟶ A) (h₂ : 𝟙_ V ⟶ B)
    (g₁ : u₁ ⟶ u₂) (g₂ : v₁ ⟶ v₂) :
    ((h₁ ⊗ₘ g₁) ⊗ₘ (h₂ ⊗ₘ g₂)) ≫ (α_ A u₂ (B ⊗ v₂)).hom ≫
        (A ◁ ((α_ u₂ B v₂).inv ≫ ((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫
        (α_ A B (u₂ ⊗ v₂)).inv =
      (α_ (𝟙_ V) u₁ (𝟙_ V ⊗ v₁)).hom ≫
        (𝟙_ V ◁ ((α_ u₁ (𝟙_ V) v₁).inv ≫ ((ρ_ u₁).hom ≫ (λ_ u₁).inv) ▷ v₁ ≫
          (α_ (𝟙_ V) u₁ v₁).hom)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (u₁ ⊗ v₁)).inv ≫ ((h₁ ⊗ₘ h₂) ⊗ₘ (g₁ ⊗ₘ g₂)) := by
  have hbr2 : (g₁ ⊗ₘ h₂) ≫ (β_ B u₂).inv = (β_ (𝟙_ V) u₁).inv ≫ (h₂ ⊗ₘ g₁) := by
    rw [Iso.comp_inv_eq, Category.assoc, braiding_naturality, Iso.inv_hom_id_assoc]
  have hbr2' : (β_ (𝟙_ V) u₁).inv = (ρ_ u₁).hom ≫ (λ_ u₁).inv := by
    have h : (β_ (𝟙_ V) u₁).hom ≫ ((ρ_ u₁).hom ≫ (λ_ u₁).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_left]; monoidal
    rw [← Category.comp_id (β_ (𝟙_ V) u₁).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [associator_naturality_assoc, ← id_tensorHom A]
  have hmid : (g₁ ⊗ₘ (h₂ ⊗ₘ g₂)) ≫ (α_ u₂ B v₂).inv ≫
        ((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom =
      ((α_ u₁ (𝟙_ V) v₁).inv ≫ (((ρ_ u₁).hom ≫ (λ_ u₁).inv) ▷ v₁) ≫
        (α_ (𝟙_ V) u₁ v₁).hom) ≫ (h₂ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, ← tensorHom_id ((β_ B u₂).inv),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, hbr2, hbr2',
      ← Category.id_comp g₂, ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      associator_naturality, Category.id_comp]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hmid,
    ← Category.id_comp h₁, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
    Category.id_comp, associator_inv_naturality]

omit [BraidedCategory V] in
private lemma whiskerLeft_unit_comp_ev_eq {X Y W : V} (f : X ⟶ Y)
    (T : Y ⟶ (ihom (𝟙_ V ⊗ 𝟙_ V)).obj W) :
    (𝟙_ V ◁ f) ≫ (𝟙_ V ◁ T) ≫ ((λ_ (𝟙_ V)).inv ▷ (ihom (𝟙_ V ⊗ 𝟙_ V)).obj W) ≫
        (ihom.ev (𝟙_ V ⊗ 𝟙_ V)).app W =
      ((λ_ (𝟙_ V)).inv ▷ X) ≫ uncurry (f ≫ T) := by
  rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, uncurry_eq]

/-- The `V`-level computation behind `completionUnitArrow_tensor`. -/
private lemma unitArrow_tensor_aux {A B Z u v : V}
    (p : u ⟶ (ihom (𝟙_ V)).obj (A ⊗ u)) (q : v ⟶ (ihom (𝟙_ V)).obj (B ⊗ v))
    (ea : 𝟙_ V ⟶ A) (eb : 𝟙_ V ⟶ B) (t : A ⊗ B ⟶ Z) (e : 𝟙_ V ⟶ Z)
    (hp : uncurry p = ea ▷ u) (hq : uncurry q = eb ▷ v)
    (ht : (λ_ (𝟙_ V)).inv ≫ (ea ⊗ₘ eb) ≫ t = e)
    (T : (ihom (𝟙_ V)).obj (A ⊗ u) ⊗ (ihom (𝟙_ V)).obj (B ⊗ v) ⟶
      (ihom (𝟙_ V ⊗ 𝟙_ V)).obj (Z ⊗ (u ⊗ v)))
    (hT : uncurry T =
      (α_ (𝟙_ V ⊗ 𝟙_ V) ((ihom (𝟙_ V)).obj (A ⊗ u)) ((ihom (𝟙_ V)).obj (B ⊗ v))).inv ≫
      (((α_ (𝟙_ V) (𝟙_ V) ((ihom (𝟙_ V)).obj (A ⊗ u))).hom ≫
        (𝟙_ V ◁ (β_ (𝟙_ V) ((ihom (𝟙_ V)).obj (A ⊗ u))).hom) ≫
        (α_ (𝟙_ V) ((ihom (𝟙_ V)).obj (A ⊗ u)) (𝟙_ V)).inv ≫
        ((ihom.ev (𝟙_ V)).app (A ⊗ u) ▷ 𝟙_ V)) ▷ (ihom (𝟙_ V)).obj (B ⊗ v)) ≫
      (α_ (A ⊗ u) (𝟙_ V) ((ihom (𝟙_ V)).obj (B ⊗ v))).hom ≫
      ((A ⊗ u) ◁ (ihom.ev (𝟙_ V)).app (B ⊗ v)) ≫
      (α_ A u (B ⊗ v)).hom ≫
      (A ◁ ((α_ u B v).inv ≫ ((β_ B u).inv ▷ v) ≫ (α_ B u v).hom)) ≫
      (α_ A B (u ⊗ v)).inv ≫ (t ▷ (u ⊗ v)))
    (k : Z ⊗ (u ⊗ v) ⟶ Z ⊗ (u ⊗ v)) (hk : k = 𝟙 _) :
    (𝟙_ V ◁ (p ⊗ₘ q)) ≫ (𝟙_ V ◁ T) ≫
        ((λ_ (𝟙_ V)).inv ▷ (ihom (𝟙_ V ⊗ 𝟙_ V)).obj (Z ⊗ (u ⊗ v))) ≫
        (ihom.ev (𝟙_ V ⊗ 𝟙_ V)).app (Z ⊗ (u ⊗ v)) ≫ k =
      e ▷ (u ⊗ v) := by
  subst hk
  erw [Category.comp_id]
  rw [whiskerLeft_unit_comp_ev_eq, uncurry_natural_left, hT]
  let H₁ := (ihom (𝟙_ V)).obj (A ⊗ u)
  let H₂ := (ihom (𝟙_ V)).obj (B ⊗ v)
  have hev₁ : (𝟙_ V ◁ p) ≫ (ihom.ev (𝟙_ V)).app (A ⊗ u) = ea ▷ u := by
    rw [← uncurry_eq, hp]
  have hev₂ : (𝟙_ V ◁ q) ≫ (ihom.ev (𝟙_ V)).app (B ⊗ v) = eb ▷ v := by
    rw [← uncurry_eq, hq]
  have hbr : (𝟙_ V ◁ p) ≫ (β_ (𝟙_ V) H₁).hom = (β_ (𝟙_ V) u).hom ≫ (p ▷ 𝟙_ V) := by
    rw [← id_tensorHom (𝟙_ V), braiding_naturality, tensorHom_id]
  have hpush :
      ((𝟙_ V ⊗ 𝟙_ V) ◁ (p ⊗ₘ q)) ≫ (α_ (𝟙_ V ⊗ 𝟙_ V) H₁ H₂).inv ≫
        (((α_ (𝟙_ V) (𝟙_ V) H₁).hom ≫ (𝟙_ V ◁ (β_ (𝟙_ V) H₁).hom) ≫
          (α_ (𝟙_ V) H₁ (𝟙_ V)).inv ≫ ((ihom.ev (𝟙_ V)).app (A ⊗ u) ▷ 𝟙_ V)) ▷ H₂) ≫
        (α_ (A ⊗ u) (𝟙_ V) H₂).hom ≫ ((A ⊗ u) ◁ (ihom.ev (𝟙_ V)).app (B ⊗ v)) =
      (α_ (𝟙_ V ⊗ 𝟙_ V) u v).inv ≫
        (((α_ (𝟙_ V) (𝟙_ V) u).hom ≫ (𝟙_ V ◁ (β_ (𝟙_ V) u).hom) ≫
          (α_ (𝟙_ V) u (𝟙_ V)).inv ≫ ((ea ▷ u) ▷ 𝟙_ V)) ▷ v) ≫
        (α_ (A ⊗ u) (𝟙_ V) v).hom ≫ ((A ⊗ u) ◁ (eb ▷ v)) := by
    rw [← id_tensorHom (𝟙_ V ⊗ 𝟙_ V), associator_inv_naturality_assoc, id_tensorHom,
      tensorHom_def_assoc ((𝟙_ V ⊗ 𝟙_ V) ◁ p) q, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, hev₂,
      ← comp_whiskerRight_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, hbr, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hev₁]
  rw [reassoc_of% hpush, braiding_tensorUnit_left]
  have hpull : ((ea ▷ u) ▷ 𝟙_ V ▷ v) ≫ (α_ (A ⊗ u) (𝟙_ V) v).hom ≫ ((A ⊗ u) ◁ (eb ▷ v)) =
      (α_ (𝟙_ V ⊗ u) (𝟙_ V) v).hom ≫ ((ea ⊗ₘ 𝟙 u) ⊗ₘ (eb ⊗ₘ 𝟙 v)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange, ← tensorHom_def', tensorHom_id,
      tensorHom_id]
  have hcalc : (λ_ (𝟙_ V)).inv ▷ (u ⊗ v) ≫ (α_ (𝟙_ V ⊗ 𝟙_ V) u v).inv ≫
        (((α_ (𝟙_ V) (𝟙_ V) u).hom ≫ (𝟙_ V ◁ ((λ_ u).hom ≫ (ρ_ u).inv)) ≫
          (α_ (𝟙_ V) u (𝟙_ V)).inv ≫ ((ea ▷ u) ▷ 𝟙_ V)) ▷ v) ≫
        (α_ (A ⊗ u) (𝟙_ V) v).hom ≫ ((A ⊗ u) ◁ (eb ▷ v)) =
      (𝟙 _ ⊗≫ 𝟙 ((𝟙_ V ⊗ u) ⊗ (𝟙_ V ⊗ v))) ≫ ((ea ⊗ₘ 𝟙 u) ⊗ₘ (eb ⊗ₘ 𝟙 v)) := by
    rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [hpull]
    monoidal
  have ht' : (ea ⊗ₘ eb) ≫ t = (λ_ (𝟙_ V)).hom ≫ e := by
    rw [← ht, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hcalc, reassoc_of% tensorHom_braid_inv_swap, id_tensorHom_id, tensorHom_id,
    ← comp_whiskerRight, ht', comp_whiskerRight]
  monoidal

/-- The tensor product in `C̄` of the arrows `η_{a,u}` and `η_{b,v}`, precomposed with
`ν^I_{a,b} : (a ⊗ b) ◀ 1_V ≅ (a ⊗ b) ◀ (1_V ⊗ 1_V)`, is the arrow `η_{a ⊗ b, u ⊗ v}`. -/
lemma completionUnitArrow_tensor (a b : C) (u v : V) :
    (completionUnitArrow a u ⊗ₘ completionUnitArrow b v) ≫
        completionVTensorHom ((inclusionVFunctor V C).obj a) (Completion.mk a u)
          ((inclusionVFunctor V C).obj b) (Completion.mk b v) ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)))
              (λ_ (𝟙_ V)).inv))
          (Completion.mk (VMonoidalCategory.vTensorObj V a b) (u ⊗ v)) =
      completionUnitArrow (VMonoidalCategory.vTensorObj V a b) (u ⊗ v) := by
  apply uncurry_injective (A := 𝟙_ V)
  erw [uncurry_completionUnitArrow, uncurry_natural_left, uncurry_natural_left,
    uncurry_ePreComp_completionMkHom]
  exact unitArrow_tensor_aux (completionUnitArrow a u) (completionUnitArrow b v)
    (eId V a) (eId V b) (VMonoidalCategory.vTensorHom a a b b)
    (eId V (VMonoidalCategory.vTensorObj V a b))
    (uncurry_completionUnitArrow a u) (uncurry_completionUnitArrow b v)
    (VMonoidalCategory.vTensorHom_id a b) _ (uncurry_completionVTensorHom _ _ _ _) _
    (by rw [ForgetEnrichment.homTo_id, ePreComp_eId, id_whiskerRight]; rfl)

end UnitArrowTensor

section LiftComparisonTensor

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The arrow `liftComparisonArrow` of a `V`-monoidal comparison is compatible with the
tensorators: post-composing the arrow at `(a ⊗ b) ◀ (u ⊗ v)` with `ν^G` gives the tensor product
of the arrows at `a ◀ u` and `b ◀ v` followed by pre-composition with `ν^F_{a,b}`. -/
lemma liftComparisonArrow_tensor (F : VMonoidalFunctor V C D)
    (G : VMonoidalFunctor V (Completion V C) D)
    (s : ∀ a : C, 𝟙_ V ⟶ (F.toVFunctor.obj a ⟶[V]
      G.toVFunctor.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C,
      ForgetEnrichment.homOf V (s (VMonoidalCategory.vTensorObj V a b)) ≫
          G.toVFunctor.forget.map ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom ≫
          (G.vTensorIso ((inclusionVFunctor V C).obj a) ((inclusionVFunctor V C).obj b)).hom =
        (F.vTensorIso a b).hom ≫
          (ForgetEnrichment.homOf V (s a) ⊗ₘ ForgetEnrichment.homOf V (s b)))
    (a b : C) (u v : V) :
    liftComparisonArrow F.toVFunctor (G := G.toVFunctor) s
        (Completion.mk (VMonoidalCategory.vTensorObj V a b) (u ⊗ v)) ≫
      ePostComp (V := V) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
        (ForgetEnrichment.homTo V (G.vTensorIso (Completion.mk a u) (Completion.mk b v)).hom) =
    (liftComparisonArrow F.toVFunctor (G := G.toVFunctor) s (Completion.mk a u) ⊗ₘ
      liftComparisonArrow F.toVFunctor (G := G.toVFunctor) s (Completion.mk b v)) ≫
      VMonoidalCategory.vTensorHom (F.toVFunctor.obj a) (G.toVFunctor.obj (Completion.mk a u))
        (F.toVFunctor.obj b) (G.toVFunctor.obj (Completion.mk b v)) ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (F.vTensorIso a b).hom)
        (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (Completion.mk a u))
          (G.toVFunctor.obj (Completion.mk b v))) := by
  rw [liftComparisonArrow_def, liftComparisonArrow_def, liftComparisonArrow_def]
  dsimp only [Completion.obj, Completion.act]
  erw [Category.assoc, Category.assoc, ePreComp_ePostComp]
  erw [← completionUnitArrow_tensor a b u v]
  erw [Category.assoc, Category.assoc, enrichedFunctor_ePreComp_map_assoc]
  erw [ePreComp_ePostComp_assoc]
  erw [reassoc_of% (G.vTensorIso_natural ((inclusionVFunctor V C).obj a)
    ((inclusionVFunctor V C).obj b) (Completion.mk a u) (Completion.mk b v))]
  have htens :
      homToOf (C := D) (ForgetEnrichment.homOf V (s a) ⊗ₘ ForgetEnrichment.homOf V (s b)) =
      (λ_ (𝟙_ V)).inv ≫ (s a ⊗ₘ s b) ≫
        VMonoidalCategory.vTensorHom (F.toVFunctor.obj a)
          (G.toVFunctor.obj ((inclusionVFunctor V C).obj a)) (F.toVFunctor.obj b)
          (G.toVFunctor.obj ((inclusionVFunctor V C).obj b)) := by
    rw [homToOf, forgetEnrichment_homTo_tensorHom, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_homOf]
    rfl
  have hcomb : ∀ W : D,
      ePreComp (V := V) (homToOf (C := D)
        (G.vTensorIso ((inclusionVFunctor V C).obj a) ((inclusionVFunctor V C).obj b)).hom) W ≫
      ePreComp (V := V) (homToOf (C := D)
        (a := G.toVFunctor.obj ((inclusionVFunctor V C).obj (VMonoidalCategory.vTensorObj V a b)))
        (b := G.toVFunctor.obj (Completion.mk (VMonoidalCategory.vTensorObj V a b) (𝟙_ V ⊗ 𝟙_ V)))
        (G.toVFunctor.forget.map ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom)) W ≫
      ePreComp (V := V)
        (homToOf (C := D) (ForgetEnrichment.homOf V (s (VMonoidalCategory.vTensorObj V a b)))) W =
      ePreComp (V := V) ((λ_ (𝟙_ V)).inv ≫ (s a ⊗ₘ s b) ≫
          VMonoidalCategory.vTensorHom (F.toVFunctor.obj a)
            (G.toVFunctor.obj ((inclusionVFunctor V C).obj a)) (F.toVFunctor.obj b)
            (G.toVFunctor.obj ((inclusionVFunctor V C).obj b))) W ≫
      ePreComp (V := V) (homToOf (C := D) (F.vTensorIso a b).hom) W := by
    intro W
    erw [ePreComp_homToOf_comp_assoc, ePreComp_homToOf_comp, ← htens, ePreComp_homToOf_comp]
    exact congrArg (fun f => ePreComp (V := V) (homToOf (C := D) f) W) (hs a b)
  erw [hcomb]
  erw [vTensorHom_ePreComp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  rfl

end LiftComparisonTensor

section VMonoidalUnique

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

/-- The unit `η_{F(a ⊗ b), u ⊗ v}` followed by the tensorator `ν^{F̄}` of the lifted `V`-monoidal
functor is the tensor product of the units `η_{F a, u}` and `η_{F b, v}` followed by `ν^F_{a,b}`. -/
lemma vadjUnit_ePostComp_liftVTensorIso (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (a b : C) (u v : V) :
    vadjUnit (vTensorLeftVAdj hbiD vadj1) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
        (u ⊗ v) ≫
      ePostComp (V := V) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
        (ForgetEnrichment.homTo V ((liftToCompletionVMonoidal hbiD vadj1 F).vTensorIso
          (Completion.mk a u) (Completion.mk b v)).hom) =
    (vadjUnit (vTensorLeftVAdj hbiD vadj1) (F.toVFunctor.obj a) u ⊗ₘ
      vadjUnit (vTensorLeftVAdj hbiD vadj1) (F.toVFunctor.obj b) v) ≫
      VMonoidalCategory.vTensorHom (F.toVFunctor.obj a)
        ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk a u))
        (F.toVFunctor.obj b)
        ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk b v)) ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (F.vTensorIso a b).hom)
        (VMonoidalCategory.vTensorObj V
          ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk a u))
          ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk b v))) := by
  let vadj := vTensorLeftVAdj hbiD vadj1
  let σ := inclusionCompLiftVMonoidalIso hbiD vadj1 F
  have happ : ∀ c : C, σ.toVNatIso.hom.app c = vadjUnit vadj (F.toVFunctor.obj c) (𝟙_ V) :=
    fun c => inclusionCompLiftIso_hom_app (vTensorLeftVFun L₁) vadj F.toVFunctor c
  have hs : ∀ a b : C,
      ForgetEnrichment.homOf V
          (vadjUnit vadj (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) (𝟙_ V)) ≫
        (liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.forget.map
          ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom ≫
        ((liftToCompletionVMonoidal hbiD vadj1 F).vTensorIso ((inclusionVFunctor V C).obj a)
          ((inclusionVFunctor V C).obj b)).hom =
      (F.vTensorIso a b).hom ≫
        (ForgetEnrichment.homOf V (vadjUnit vadj (F.toVFunctor.obj a) (𝟙_ V)) ⊗ₘ
          ForgetEnrichment.homOf V (vadjUnit vadj (F.toVFunctor.obj b) (𝟙_ V))) := by
    intro a b
    have h := σ.vTensor a b
    rw [happ, happ, happ] at h
    exact h
  have hF : ∀ z : Completion V C,
      liftComparisonArrow F.toVFunctor (G := (liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor)
        (fun c => vadjUnit vadj (F.toVFunctor.obj c) (𝟙_ V)) z =
      vadjUnit vadj (F.toVFunctor.obj z.obj) z.act := by
    rintro ⟨c, w⟩
    exact (liftComparisonArrow_def _ _ _).trans
      (unitArrow_liftToCompletion_map (vTensorLeftVFun L₁) vadj F.toVFunctor c w)
  have hK := liftComparisonArrow_tensor F (liftToCompletionVMonoidal hbiD vadj1 F)
    (fun c => vadjUnit vadj (F.toVFunctor.obj c) (𝟙_ V)) hs a b u v
  rw [hF, hF, hF] at hK
  exact hK

/-- Monoidality of the comparison `τ = liftComparison : F̄ ⇒ G` of Theorem 5.7, for `σ^G`
`V`-monoidal. -/
lemma liftComparison_vTensor (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V (Completion V C) D)
    (s : ∀ a : C, 𝟙_ V ⟶ (F.toVFunctor.obj a ⟶[V]
      G.toVFunctor.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.toVFunctor.map a b ≫ ePostComp (V := V) (F.toVFunctor.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.toVFunctor.map _ _ ≫ ePreComp (V := V) (s a) _)
    (hsT : ∀ a b : C,
      ForgetEnrichment.homOf V (s (VMonoidalCategory.vTensorObj V a b)) ≫
          G.toVFunctor.forget.map ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom ≫
          (G.vTensorIso ((inclusionVFunctor V C).obj a) ((inclusionVFunctor V C).obj b)).hom =
        (F.vTensorIso a b).hom ≫
          (ForgetEnrichment.homOf V (s a) ⊗ₘ ForgetEnrichment.homOf V (s b)))
    (x y : Completion V C) :
    let τ := liftComparison (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
      (G := G.toVFunctor) s hs
    ForgetEnrichment.homOf V (τ.app (VMonoidalCategory.vTensorObj V x y)) ≫
        (G.vTensorIso x y).hom =
      ((liftToCompletionVMonoidal hbiD vadj1 F).vTensorIso x y).hom ≫
        (ForgetEnrichment.homOf V (τ.app x) ⊗ₘ ForgetEnrichment.homOf V (τ.app y)) := by
  intro τ
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  apply forgetEnrichment_hom_ext (V := V)
  apply vadjUnit_ePostComp_cancel (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
    (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) _ (u ⊗ v)
  erw [← ePostComp_homToOf_comp (C := D), ← ePostComp_homToOf_comp (C := D)]
  erw [reassoc_of% (vadjUnit_ePostComp_liftComparison (vTensorLeftVFun L₁)
    (vTensorLeftVAdj hbiD vadj1) F.toVFunctor s hs
    (Completion.mk (VMonoidalCategory.vTensorObj V a b) (u ⊗ v)))]
  erw [liftComparisonArrow_tensor F G s hsT a b u v]
  have htens : homToOf (C := D) (ForgetEnrichment.homOf V (τ.app (Completion.mk a u)) ⊗ₘ
        ForgetEnrichment.homOf V (τ.app (Completion.mk b v))) =
      (λ_ (𝟙_ V)).inv ≫ (τ.app (Completion.mk a u) ⊗ₘ τ.app (Completion.mk b v)) ≫
        VMonoidalCategory.vTensorHom
          ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk a u))
          (G.toVFunctor.obj (Completion.mk a u))
          ((liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.obj (Completion.mk b v))
          (G.toVFunctor.obj (Completion.mk b v)) := by
    rw [homToOf, forgetEnrichment_homTo_tensorHom, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_homOf]
    rfl
  have h2 := congrArg
    (· ≫ ePostComp (V := V) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
      (homToOf (C := D) (ForgetEnrichment.homOf V (τ.app (Completion.mk a u)) ⊗ₘ
        ForgetEnrichment.homOf V (τ.app (Completion.mk b v)))))
    (vadjUnit_ePostComp_liftVTensorIso hbiD vadj1 F a b u v)
  erw [Category.assoc] at h2
  refine Eq.trans ?_ h2.symm
  rw [htens]
  symm
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun k => _ ≫ _ ≫ k) (ePreComp_ePostComp _ _)).trans ?_
  refine (vTensorHom_ePostComp_tensorHom_assoc _ _ _ _ _).trans ?_
  exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·)
    (vadjUnit_ePostComp_liftComparison (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
      F.toVFunctor s hs (Completion.mk a u))
    (vadjUnit_ePostComp_liftComparison (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
      F.toVFunctor s hs (Completion.mk b v)))

/-- Unit compatibility of the comparison `τ = liftComparison : F̄ ⇒ G` of Theorem 5.7, for
`σ^G` `V`-monoidal. -/
lemma liftComparison_vUnit (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V (Completion V C) D)
    (s : ∀ a : C, 𝟙_ V ⟶ (F.toVFunctor.obj a ⟶[V]
      G.toVFunctor.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.toVFunctor.map a b ≫ ePostComp (V := V) (F.toVFunctor.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.toVFunctor.map _ _ ≫ ePreComp (V := V) (s a) _)
    (hsU : ForgetEnrichment.homOf V (s (VMonoidalCategory.vUnit V)) ≫
        G.toVFunctor.forget.map (inclusionVMonoidalFunctor V C).vUnitIso.hom ≫ G.vUnitIso.hom =
      F.vUnitIso.hom) :
    let τ := liftComparison (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
      (G := G.toVFunctor) s hs
    ForgetEnrichment.homOf V (τ.app (VMonoidalCategory.vUnit V)) ≫ G.vUnitIso.hom =
      (liftToCompletionVMonoidal hbiD vadj1 F).vUnitIso.hom := by
  intro τ
  let vadj := vTensorLeftVAdj hbiD vadj1
  let σ := inclusionCompLiftVMonoidalIso hbiD vadj1 F
  let I₁ : C := VMonoidalCategory.vUnit V
  have happ : σ.toVNatIso.hom.app I₁ = vadjUnit vadj (F.toVFunctor.obj I₁) (𝟙_ V) :=
    inclusionCompLiftIso_hom_app (vTensorLeftVFun L₁) vadj F.toVFunctor I₁
  have hσU := σ.vUnit
  have hiso : IsIso (ForgetEnrichment.homOf V (σ.toVNatIso.hom.app I₁)) :=
    σ.toVNatIso.isIso_app I₁
  refine (cancel_epi (ForgetEnrichment.homOf V (σ.toVNatIso.hom.app I₁))).mp ?_
  have hc : ForgetEnrichment.homOf V (σ.toVNatIso.hom.app I₁) ≫
      ForgetEnrichment.homOf V (τ.app ((inclusionVFunctor V C).obj I₁)) =
      ForgetEnrichment.homOf V (s I₁) := by
    rw [happ]
    refine (ForgetEnrichment.homOf_comp (W := V) _ _).symm.trans ?_
    exact congrArg (ForgetEnrichment.homOf V)
      (liftComparison_compat (vTensorLeftVFun L₁) vadj F.toVFunctor s hs I₁)
  have hGid : G.toVFunctor.forget.map (inclusionVMonoidalFunctor V C).vUnitIso.hom = 𝟙 _ :=
    G.toVFunctor.forget.map_id _
  have hFid : (liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.forget.map
      (inclusionVMonoidalFunctor V C).vUnitIso.hom = 𝟙 _ :=
    (liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor.forget.map_id _
  have hsU' : ForgetEnrichment.homOf V (s I₁) ≫ G.vUnitIso.hom = F.vUnitIso.hom := by
    refine Eq.trans ?_ hsU
    exact congrArg (ForgetEnrichment.homOf V (s I₁) ≫ ·)
      ((Category.id_comp _).symm.trans (congrArg (· ≫ G.vUnitIso.hom) hGid.symm))
  have hσU' : ForgetEnrichment.homOf V (σ.toVNatIso.hom.app I₁) ≫
      (liftToCompletionVMonoidal hbiD vadj1 F).vUnitIso.hom = F.vUnitIso.hom := by
    refine Eq.trans ?_ hσU
    exact congrArg (ForgetEnrichment.homOf V (σ.toVNatIso.hom.app I₁) ≫ ·)
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ (liftToCompletionVMonoidal hbiD vadj1 F).vUnitIso.hom) hFid.symm))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ G.vUnitIso.hom) hc).trans (hsU'.trans hσU'.symm)

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`), uniqueness**: the tensored
`V`-monoidal lift `(F̄, ν^{F̄})` of `liftToCompletionVMonoidal`, together with the `V`-monoidal
natural isomorphism `σ : F ≅ I ∘ F̄` of `inclusionCompLiftVMonoidalIso`, is unique up to unique
compatible `V`-monoidal natural isomorphism. Given any `V`-monoidal functor `G : C̄ → D` whose
underlying `V`-functor is tensored and any `V`-monoidal natural isomorphism `σ' : F ≅ I ∘ G`, there
is a `V`-monoidal natural isomorphism `τ : F̄ ≅ G` with `σ ≫ I τ = σ'`, and every `V`-natural
transformation `F̄ ⇒ G` with this compatibility equals `τ`. -/
theorem liftToCompletionVMonoidal_unique (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V (Completion V C) D)
    (hG : IsTensoredVFunctor completionLeftFunctor completionLeftAdj
      (fun d : D => (vhatForgetEquiv V).inverse ⋙ (vTensorLeftVFun L₁ d).forget)
      (fun d : D => underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbiD vadj1 d)) G.toVFunctor)
    (σG : VMonoidalNatIso F ((inclusionVMonoidalFunctor V C).comp G)) :
    ∃ τ : VMonoidalNatIso (liftToCompletionVMonoidal hbiD vadj1 F) G,
      (inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.comp
          (τ.toVNatIso.hom.whiskerLeft (inclusionVFunctor V C)) = σG.toVNatIso.hom ∧
        ∀ τ' : VNatTrans (liftToCompletionVMonoidal hbiD vadj1 F).toVFunctor G.toVFunctor,
          (inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.comp
              (τ'.whiskerLeft (inclusionVFunctor V C)) = σG.toVNatIso.hom →
            τ' = τ.toVNatIso.hom := by
  let LV := vTensorLeftVFun L₁
  let vadj := vTensorLeftVAdj hbiD vadj1
  have hs : ∀ a b : C, F.toVFunctor.map a b ≫
      ePostComp (V := V) (F.toVFunctor.obj a) (σG.toVNatIso.hom.app b) =
      (inclusionVFunctor V C).map a b ≫ G.toVFunctor.map _ _ ≫
        ePreComp (V := V) (σG.toVNatIso.hom.app a) _ := by
    intro a b
    have h := σG.toVNatIso.hom.naturality a b
    change F.toVFunctor.map a b ≫ _ =
      ((inclusionVFunctor V C).comp V G.toVFunctor).map a b ≫ _ at h
    rw [EnrichedFunctor.comp_map] at h
    exact h.trans (Category.assoc _ _ _)
  let τ := liftComparison LV vadj F.toVFunctor (G := G.toVFunctor) σG.toVNatIso.hom.app hs
  have hτ : ∀ x, IsIso (ForgetEnrichment.homOf V (τ.app x)) :=
    liftComparison_app_isIso LV vadj F.toVFunctor _ hs (fun a => σG.toVNatIso.isIso_app a) hG
  have hσ : ∀ a : C, (inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.app a =
      vadjUnit vadj (F.toVFunctor.obj a) (𝟙_ V) :=
    fun a => inclusionCompLiftIso_hom_app LV vadj F.toVFunctor a
  refine ⟨{ toVNatIso := VNatIso.ofIsIso τ hτ, vUnit := ?_, vTensor := ?_ }, ?_, ?_⟩
  · erw [VNatIso.ofIsIso_hom]
    exact liftComparison_vUnit hbiD vadj1 F G _ hs σG.vUnit
  · intro x y
    erw [VNatIso.ofIsIso_hom]
    exact liftComparison_vTensor hbiD vadj1 F G _ hs σG.vTensor x y
  · change (inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.comp
      ((VNatIso.ofIsIso τ hτ).hom.whiskerLeft (inclusionVFunctor V C)) = σG.toVNatIso.hom
    rw [VNatIso.ofIsIso_hom]
    ext a
    refine Eq.trans ?_ (liftComparison_compat LV vadj F.toVFunctor _ hs a)
    change (λ_ (𝟙_ V)).inv ≫
      ((inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.app a ⊗ₘ τ.app _) ≫
      eComp V _ _ _ = _
    rw [hσ]
    rfl
  · intro τ' h
    change τ' = (VNatIso.ofIsIso τ hτ).hom
    rw [VNatIso.ofIsIso_hom]
    refine liftComparison_unique LV vadj F.toVFunctor _ hs τ' (fun a => ?_)
    refine Eq.trans ?_ (congrArg (fun t => VNatTrans.app t a) h)
    change _ = (λ_ (𝟙_ V)).inv ≫
      ((inclusionCompLiftVMonoidalIso hbiD vadj1 F).toVNatIso.hom.app a ⊗ₘ τ'.app _) ≫
      eComp V _ _ _
    rw [hσ]
    rfl

end VMonoidalUnique

end

end Papers.arxiv_1809_09782
