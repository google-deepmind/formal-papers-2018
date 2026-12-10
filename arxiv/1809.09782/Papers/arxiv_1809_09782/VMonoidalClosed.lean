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

public import Papers.arxiv_1809_09782.VMonoidalFunctors
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closed, Biclosed, and Rigid `V`-Monoidal Categories (Section 6.2)

This module formalizes Definition 6.6, Example 6.7, and Lemma 6.8 of
Morrison–Penneys–Plavnik (arXiv:1809.09782), together with the sharp biclosed condition
(`IsBiclosedVMonoidal` and `BiclosedMonoidal`) needed for Theorems 1.1 and 1.2.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory

universe vV uV uC uD uE vT uT

section ClosedVMonoidal

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

omit [BraidedCategory V] [VMonoidalCategory V C] in
private def homToOf {a b : C} (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    𝟙_ V ⟶ (a ⟶[V] b) :=
  ForgetEnrichment.homTo V f

omit [BraidedCategory V] [VMonoidalCategory V C] in
private lemma homToOf_comp {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    homToOf (f ≫ g) = (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ homToOf g) ≫ eComp V a b c :=
  (ForgetEnrichment.homTo_comp (W := V) f g).trans (Category.assoc _ _ _)

omit [BraidedCategory V] [VMonoidalCategory V C] in
private lemma homToOf_id (a : C) : homToOf (𝟙 (ForgetEnrichment.of V a)) = eId V a :=
  ForgetEnrichment.homTo_id (W := V) (ForgetEnrichment.of V a)

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
private lemma ePostComp_homToOf_comp {a b c d : C}
    (f : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c)
    (g : ForgetEnrichment.of V c ⟶ ForgetEnrichment.of V d) :
    ePostComp (V := V) a (homToOf f) ≫ ePostComp (V := V) a (homToOf g) =
      ePostComp (V := V) a (homToOf (f ≫ g)) := by
  rw [homToOf_comp, ePostComp_comp]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
private lemma ePreComp_homToOf_comp {a b c d : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    ePreComp (V := V) (homToOf g) d ≫ ePreComp (V := V) (homToOf f) d =
      ePreComp (V := V) (homToOf (f ≫ g)) d := by
  rw [homToOf_comp, ePreComp_comp]

omit [BraidedCategory V] [VMonoidalCategory V C] in
private lemma ePreComp_homToOf_id (a b : C) :
    ePreComp (V := V) (homToOf (𝟙 (ForgetEnrichment.of V a))) b = 𝟙 (a ⟶[V] b) := by
  rw [homToOf_id, ePreComp_eId]

omit [BraidedCategory V] [VMonoidalCategory V C] in
private lemma ePostComp_homToOf_id (a b : C) :
    ePostComp (V := V) a (homToOf (𝟙 (ForgetEnrichment.of V b))) = 𝟙 (a ⟶[V] b) := by
  rw [homToOf_id, ePostComp_eId]

private def vTensorLeftMap (a b c : C) :
    (b ⟶[V] c) ⟶ (VMonoidalCategory.vTensorObj V a b ⟶[V] VMonoidalCategory.vTensorObj V a c) :=
  (vTensorLeft V a).map b c

private def vTensorRightMap (a b c : C) :
    (b ⟶[V] c) ⟶ (VMonoidalCategory.vTensorObj V b a ⟶[V] VMonoidalCategory.vTensorObj V c a) :=
  (vTensorRight V a).map b c

private lemma vTensorLeftMap_ePreComp_map {a b₁ b₂ c : C}
    (f : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) :
    ePreComp (V := V) (homToOf f) c ≫ vTensorLeftMap a b₁ c =
      vTensorLeftMap a b₂ c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a b₁)
            (b := VMonoidalCategory.vTensorObj V a b₂) (ForgetEnrichment.of V a ◁ f))
          (VMonoidalCategory.vTensorObj V a c) := by
  have h := enrichedFunctor_ePreComp_map (vTensorLeft V a) (c := c) f
  have hf := vTensorLeft_forget_map a f
  change ePreComp (V := V) (ForgetEnrichment.homTo V f) c ≫ (vTensorLeft V a).map b₁ c =
    (vTensorLeft V a).map b₂ c ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (ForgetEnrichment.of V a ◁ f))
        ((vTensorLeft V a).obj c)
  rw [← hf]
  exact h

private lemma vTensorLeftMap_ePostComp_map {a b c₁ c₂ : C}
    (f : ForgetEnrichment.of V c₁ ⟶ ForgetEnrichment.of V c₂) :
    ePostComp (V := V) b (homToOf f) ≫ vTensorLeftMap a b c₂ =
      vTensorLeftMap a b c₁ ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
          (homToOf (a := VMonoidalCategory.vTensorObj V a c₁)
            (b := VMonoidalCategory.vTensorObj V a c₂) (ForgetEnrichment.of V a ◁ f)) := by
  have h := enrichedFunctor_ePostComp_map (vTensorLeft V a) (a := b) f
  have hf := vTensorLeft_forget_map a f
  change ePostComp (V := V) b (ForgetEnrichment.homTo V f) ≫ (vTensorLeft V a).map b c₂ =
    (vTensorLeft V a).map b c₁ ≫
      ePostComp (V := V) ((vTensorLeft V a).obj b)
        (ForgetEnrichment.homTo V (ForgetEnrichment.of V a ◁ f))
  rw [← hf]
  exact h

private lemma vTensorRightMap_ePreComp_map {a b₁ b₂ c : C}
    (f : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) :
    ePreComp (V := V) (homToOf f) c ≫ vTensorRightMap a b₁ c =
      vTensorRightMap a b₂ c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V b₁ a)
            (b := VMonoidalCategory.vTensorObj V b₂ a) (f ▷ ForgetEnrichment.of V a))
          (VMonoidalCategory.vTensorObj V c a) := by
  have h := enrichedFunctor_ePreComp_map (vTensorRight V a) (c := c) f
  have hf := vTensorRight_forget_map a f
  change ePreComp (V := V) (ForgetEnrichment.homTo V f) c ≫ (vTensorRight V a).map b₁ c =
    (vTensorRight V a).map b₂ c ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V a))
        ((vTensorRight V a).obj c)
  rw [← hf]
  exact h

private lemma vTensorRightMap_ePostComp_map {a b c₁ c₂ : C}
    (f : ForgetEnrichment.of V c₁ ⟶ ForgetEnrichment.of V c₂) :
    ePostComp (V := V) b (homToOf f) ≫ vTensorRightMap a b c₂ =
      vTensorRightMap a b c₁ ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V b a)
          (homToOf (a := VMonoidalCategory.vTensorObj V c₁ a)
            (b := VMonoidalCategory.vTensorObj V c₂ a) (f ▷ ForgetEnrichment.of V a)) := by
  have h := enrichedFunctor_ePostComp_map (vTensorRight V a) (a := b) f
  have hf := vTensorRight_forget_map a f
  change ePostComp (V := V) b (ForgetEnrichment.homTo V f) ≫ (vTensorRight V a).map b c₂ =
    (vTensorRight V a).map b c₁ ≫
      ePostComp (V := V) ((vTensorRight V a).obj b)
        (ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V a))
  rw [← hf]
  exact h

/-- Braided-interchange naturality of `vTensorLeft`: post-composing with `f ▷ c` on `a₁ ⊗ -`
equals pre-composing with `f ▷ b` on `a₂ ⊗ -`. -/
private lemma vTensorLeft_ePostComp_whiskerRight {a₁ a₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) (b c : C) :
    vTensorLeftMap a₁ b c ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a₁ b)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ c)
            (b := VMonoidalCategory.vTensorObj V a₂ c) (f ▷ ForgetEnrichment.of V c)) =
      vTensorLeftMap a₂ b c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ b)
            (b := VMonoidalCategory.vTensorObj V a₂ b) (f ▷ ForgetEnrichment.of V b))
          (VMonoidalCategory.vTensorObj V a₂ c) := by
  let g : 𝟙_ V ⟶ (a₁ ⟶[V] a₂) := ForgetEnrichment.homTo V f
  let X := b ⟶[V] c
  have h1 : vTensorLeftMap a₁ b c ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a₁ b)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ c)
            (b := VMonoidalCategory.vTensorObj V a₂ c) (f ▷ ForgetEnrichment.of V c)) =
      (λ_ X).inv ≫ (g ▷ X) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b c := by
    have hfr : ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V c) =
        (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V c) ≫ VMonoidalCategory.vTensorHom a₁ a₂ c c :=
      forgetEnrichment_homTo_whiskerRight f (ForgetEnrichment.of V c)
    change ((λ_ X).inv ≫ (eId V a₁ ▷ X) ≫ VMonoidalCategory.vTensorHom a₁ a₁ b c) ≫
        ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V c)) ≫
          eComp V (VMonoidalCategory.vTensorObj V a₁ b)
            (VMonoidalCategory.vTensorObj V a₁ c) (VMonoidalCategory.vTensorObj V a₂ c)) = _
    rw [hfr]
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) a₁ a₁ a₂ b c c
    have hL : (λ_ X).inv ≫ (eId V a₁ ▷ X) ≫ VMonoidalCategory.vTensorHom a₁ a₁ b c ≫
          (ρ_ _).inv ≫ (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V c) ≫
            VMonoidalCategory.vTensorHom a₁ a₂ c c)) ≫ eComp V _ _ _ =
        (λ_ X).inv ≫ (eId V a₁ ▷ X) ≫ (ρ_ _).inv ≫
          (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V c))) ≫
          (VMonoidalCategory.vTensorHom a₁ a₁ b c ⊗ₘ VMonoidalCategory.vTensorHom a₁ a₂ c c) ≫
          eComp V _ _ _ := by
      rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      simp only [Category.assoc]
    rw [Category.assoc, Category.assoc, hL, hcomp]
    have hβ : (β_ X (𝟙_ V)).hom = (ρ_ X).hom ≫ (λ_ X).inv := braiding_tensorUnit_right X
    have hpull : (λ_ X).inv ≫ (eId V a₁ ▷ X) ≫ (ρ_ ((a₁ ⟶[V] a₁) ⊗ X)).inv ≫
          (((a₁ ⟶[V] a₁) ⊗ X) ◁ ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V c))) ≫
          (α_ (a₁ ⟶[V] a₁) X ((a₁ ⟶[V] a₂) ⊗ (c ⟶[V] c))).hom ≫
          ((a₁ ⟶[V] a₁) ◁ ((α_ X (a₁ ⟶[V] a₂) (c ⟶[V] c)).inv ≫
            ((β_ X (a₁ ⟶[V] a₂)).hom ▷ (c ⟶[V] c)) ≫
            (α_ (a₁ ⟶[V] a₂) X (c ⟶[V] c)).hom)) ≫
          (α_ (a₁ ⟶[V] a₁) (a₁ ⟶[V] a₂) (X ⊗ (c ⟶[V] c))).inv =
        (λ_ X).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V a₁ ⊗ₘ g)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ eId V c))) := by
      have hswap : (𝟙 X ⊗ₘ (g ⊗ₘ eId V c)) ≫
            (α_ X (a₁ ⟶[V] a₂) (c ⟶[V] c)).inv ≫
            ((β_ X (a₁ ⟶[V] a₂)).hom ▷ (c ⟶[V] c)) ≫
            (α_ (a₁ ⟶[V] a₂) X (c ⟶[V] c)).hom =
          (α_ X (𝟙_ V) (𝟙_ V)).inv ≫ ((β_ X (𝟙_ V)).hom ▷ 𝟙_ V) ≫
            (α_ (𝟙_ V) X (𝟙_ V)).hom ≫ (g ⊗ₘ (𝟙 X ⊗ₘ eId V c)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, id_tensorHom X, braiding_naturality_right, ← Category.id_comp (eId V c),
          ← tensorHom_comp_tensorHom_assoc, ← tensorHom_id g, associator_naturality,
          Category.id_comp, tensorHom_id]
      have hstep : ((eId V a₁ ▷ X) ≫ (ρ_ ((a₁ ⟶[V] a₁) ⊗ X)).inv ≫
            (((a₁ ⟶[V] a₁) ⊗ X) ◁ ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V c))) ≫
            (α_ (a₁ ⟶[V] a₁) X ((a₁ ⟶[V] a₂) ⊗ (c ⟶[V] c))).hom ≫
            ((a₁ ⟶[V] a₁) ◁ ((α_ X (a₁ ⟶[V] a₂) (c ⟶[V] c)).inv ≫
              ((β_ X (a₁ ⟶[V] a₂)).hom ▷ (c ⟶[V] c)) ≫
              (α_ (a₁ ⟶[V] a₂) X (c ⟶[V] c)).hom)) ≫
            (α_ (a₁ ⟶[V] a₁) (a₁ ⟶[V] a₂) (X ⊗ (c ⟶[V] c))).inv) =
          (ρ_ (𝟙_ V ⊗ X)).inv ≫ ((𝟙_ V ⊗ X) ◁ (λ_ (𝟙_ V)).inv) ≫
            (α_ (𝟙_ V) X (𝟙_ V ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ X (𝟙_ V) (𝟙_ V)).inv ≫ ((β_ X (𝟙_ V)).hom ▷ 𝟙_ V) ≫
              (α_ (𝟙_ V) X (𝟙_ V)).hom)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ 𝟙_ V)).inv ≫
            ((eId V a₁ ⊗ₘ g) ⊗ₘ (X ◁ eId V c)) := by
        rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
          ← tensorHom_def_assoc, ← tensorHom_id (eId V a₁), associator_naturality_assoc,
          tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, hswap,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
          ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          ← Category.assoc (eId V a₁ ▷ _), ← tensorHom_def, associator_inv_naturality,
          id_tensorHom, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
      rw [hstep, hβ]
      have hcoh : (λ_ X).inv ≫ (ρ_ (𝟙_ V ⊗ X)).inv ≫ ((𝟙_ V ⊗ X) ◁ (λ_ (𝟙_ V)).inv) ≫
            (α_ (𝟙_ V) X (𝟙_ V ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ X (𝟙_ V) (𝟙_ V)).inv ≫ (((ρ_ X).hom ≫ (λ_ X).inv) ▷ 𝟙_ V) ≫
              (α_ (𝟙_ V) X (𝟙_ V)).hom)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ 𝟙_ V)).inv =
          (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (ρ_ X).inv) := by
        rw [tensorHom_def]
        monoidal
      rw [reassoc_of% hcoh, tensorHom_comp_tensorHom]
    rw [reassoc_of% hpull, tensorHom_comp_tensorHom_assoc, Category.assoc (λ_ (𝟙_ V)).inv,
      Category.assoc (ρ_ X).inv]
    have hL1 : (λ_ (𝟙_ V)).inv ≫ (eId V a₁ ⊗ₘ g) ≫ eComp V a₁ a₁ a₂ = g := by
      rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
        Category.comp_id]
    have hL2 : (ρ_ X).inv ≫ (X ◁ eId V c) ≫ eComp V b c c = 𝟙 X := e_comp_id V b c
    rw [hL1, hL2, tensorHom_id]
  have h2 : vTensorLeftMap a₂ b c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V a₁ b)
            (b := VMonoidalCategory.vTensorObj V a₂ b) (f ▷ ForgetEnrichment.of V b))
          (VMonoidalCategory.vTensorObj V a₂ c) =
      (λ_ X).inv ≫ (g ▷ X) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b c := by
    have hfr : ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V b) =
        (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b b :=
      forgetEnrichment_homTo_whiskerRight f (ForgetEnrichment.of V b)
    change ((λ_ X).inv ≫ (eId V a₂ ▷ X) ≫ VMonoidalCategory.vTensorHom a₂ a₂ b c) ≫
        ((λ_ _).inv ≫ (ForgetEnrichment.homTo V (f ▷ ForgetEnrichment.of V b) ▷ _) ≫
          eComp V (VMonoidalCategory.vTensorObj V a₁ b)
            (VMonoidalCategory.vTensorObj V a₂ b) (VMonoidalCategory.vTensorObj V a₂ c)) = _
    rw [hfr]
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) a₁ a₂ a₂ b b c
    have hR : (λ_ X).inv ≫ (eId V a₂ ▷ X) ≫ VMonoidalCategory.vTensorHom a₂ a₂ b c ≫
          (λ_ _).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b) ≫
            VMonoidalCategory.vTensorHom a₁ a₂ b b) ▷ _) ≫ eComp V _ _ _ =
        (λ_ X).inv ≫ (eId V a₂ ▷ X) ≫ (λ_ _).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b)) ▷ _) ≫
          (VMonoidalCategory.vTensorHom a₁ a₂ b b ⊗ₘ VMonoidalCategory.vTensorHom a₂ a₂ b c) ≫
          eComp V _ _ _ := by
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
      symm
      rw [← tensorHom_id ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b)), tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
      simp only [Category.assoc]
    rw [Category.assoc, Category.assoc, hR, hcomp]
    have hpull : (λ_ X).inv ≫ (eId V a₂ ▷ X) ≫ (λ_ ((a₂ ⟶[V] a₂) ⊗ X)).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b)) ▷ ((a₂ ⟶[V] a₂) ⊗ X)) ≫
          (α_ (a₁ ⟶[V] a₂) (b ⟶[V] b) ((a₂ ⟶[V] a₂) ⊗ X)).hom ≫
          ((a₁ ⟶[V] a₂) ◁ ((α_ (b ⟶[V] b) (a₂ ⟶[V] a₂) X).inv ≫
            ((β_ (b ⟶[V] b) (a₂ ⟶[V] a₂)).hom ▷ X) ≫
            (α_ (a₂ ⟶[V] a₂) (b ⟶[V] b) X).hom)) ≫
          (α_ (a₁ ⟶[V] a₂) (a₂ ⟶[V] a₂) ((b ⟶[V] b) ⊗ X)).inv =
        (λ_ X).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V a₂)) ⊗ₘ ((λ_ X).inv ≫ (eId V b ▷ X))) := by
      have hswap : (eId V b ⊗ₘ (eId V a₂ ⊗ₘ 𝟙 X)) ≫
            (α_ (b ⟶[V] b) (a₂ ⟶[V] a₂) X).inv ≫
            ((β_ (b ⟶[V] b) (a₂ ⟶[V] a₂)).hom ▷ X) ≫
            (α_ (a₂ ⟶[V] a₂) (b ⟶[V] b) X).hom =
          (α_ (𝟙_ V) (𝟙_ V) X).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ X) ≫
            (α_ (𝟙_ V) (𝟙_ V) X).hom ≫ (eId V a₂ ⊗ₘ (eId V b ⊗ₘ 𝟙 X)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, braiding_naturality, ← Category.id_comp (𝟙 X),
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
      have hstep : ((eId V a₂ ▷ X) ≫ (λ_ ((a₂ ⟶[V] a₂) ⊗ X)).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V b)) ▷ ((a₂ ⟶[V] a₂) ⊗ X)) ≫
            (α_ (a₁ ⟶[V] a₂) (b ⟶[V] b) ((a₂ ⟶[V] a₂) ⊗ X)).hom ≫
            ((a₁ ⟶[V] a₂) ◁ ((α_ (b ⟶[V] b) (a₂ ⟶[V] a₂) X).inv ≫
              ((β_ (b ⟶[V] b) (a₂ ⟶[V] a₂)).hom ▷ X) ≫
              (α_ (a₂ ⟶[V] a₂) (b ⟶[V] b) X).hom)) ≫
            (α_ (a₁ ⟶[V] a₂) (a₂ ⟶[V] a₂) ((b ⟶[V] b) ⊗ X)).inv) =
          (λ_ (𝟙_ V ⊗ X)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (𝟙_ V ⊗ X)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ X)).hom ≫
            (𝟙_ V ◁ ((α_ (𝟙_ V) (𝟙_ V) X).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ X) ≫
              (α_ (𝟙_ V) (𝟙_ V) X).hom)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ X)).inv ≫
            ((g ⊗ₘ eId V a₂) ⊗ₘ (eId V b ▷ X)) := by
        rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc, whisker_exchange_assoc,
          ← tensorHom_def'_assoc, associator_naturality_assoc, tensorHom_def, Category.assoc,
          ← whiskerLeft_comp_assoc, ← tensorHom_id (eId V a₂), hswap,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
          ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          ← Category.assoc (g ▷ _), ← tensorHom_def, associator_inv_naturality, tensorHom_id,
          ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
      rw [hstep]
      have hβ1 : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by
        rw [braiding_tensorUnit_left]; monoidal
      rw [hβ1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc]
      have hcoh : (λ_ X).inv ≫ (λ_ (𝟙_ V ⊗ X)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (𝟙_ V ⊗ X)) =
          (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ X).inv) := by
        rw [tensorHom_def]; monoidal
      rw [reassoc_of% hcoh, tensorHom_comp_tensorHom]
    rw [reassoc_of% hpull, tensorHom_comp_tensorHom_assoc, Category.assoc (λ_ (𝟙_ V)).inv,
      Category.assoc (λ_ X).inv]
    have hR1 : (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V a₂) ≫ eComp V a₁ a₂ a₂ = g := by
      have hu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
      rw [hu, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
        Category.comp_id]
    have hR2 : (λ_ X).inv ≫ (eId V b ▷ X) ≫ eComp V b b c = 𝟙 X := e_id_comp V b c
    rw [hR1, hR2, tensorHom_id]
  exact h1.trans h2.symm

/-- Braided-interchange naturality of `vTensorRight`: post-composing with `c ◁ f` on `- ⊗ a₁`
equals pre-composing with `b ◁ f` on `- ⊗ a₂`. -/
private lemma vTensorRight_ePostComp_whiskerLeft {a₁ a₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) (b c : C) :
    vTensorRightMap a₁ b c ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V b a₁)
          (homToOf (a := VMonoidalCategory.vTensorObj V c a₁)
            (b := VMonoidalCategory.vTensorObj V c a₂) (ForgetEnrichment.of V c ◁ f)) =
      vTensorRightMap a₂ b c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V b a₁)
            (b := VMonoidalCategory.vTensorObj V b a₂) (ForgetEnrichment.of V b ◁ f))
          (VMonoidalCategory.vTensorObj V c a₂) := by
  let g : 𝟙_ V ⟶ (a₁ ⟶[V] a₂) := ForgetEnrichment.homTo V f
  let X := b ⟶[V] c
  have h1 : vTensorRightMap a₁ b c ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V b a₁)
          (homToOf (a := VMonoidalCategory.vTensorObj V c a₁)
            (b := VMonoidalCategory.vTensorObj V c a₂) (ForgetEnrichment.of V c ◁ f)) =
      (ρ_ X).inv ≫ (X ◁ g) ≫ VMonoidalCategory.vTensorHom b c a₁ a₂ := by
    have hfl : ForgetEnrichment.homTo V (ForgetEnrichment.of V c ◁ f) =
        (λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g) ≫ VMonoidalCategory.vTensorHom c c a₁ a₂ :=
      forgetEnrichment_homTo_whiskerLeft (ForgetEnrichment.of V c) f
    change ((ρ_ X).inv ≫ (X ◁ eId V a₁) ≫ VMonoidalCategory.vTensorHom b c a₁ a₁) ≫
        ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo V (ForgetEnrichment.of V c ◁ f)) ≫
          eComp V (VMonoidalCategory.vTensorObj V b a₁)
            (VMonoidalCategory.vTensorObj V c a₁) (VMonoidalCategory.vTensorObj V c a₂)) = _
    rw [hfl]
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) b c c a₁ a₁ a₂
    have hL : (ρ_ X).inv ≫ (X ◁ eId V a₁) ≫ VMonoidalCategory.vTensorHom b c a₁ a₁ ≫
          (ρ_ _).inv ≫ (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g) ≫
            VMonoidalCategory.vTensorHom c c a₁ a₂)) ≫ eComp V _ _ _ =
        (ρ_ X).inv ≫ (X ◁ eId V a₁) ≫ (ρ_ _).inv ≫
          (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g))) ≫
          (VMonoidalCategory.vTensorHom b c a₁ a₁ ⊗ₘ VMonoidalCategory.vTensorHom c c a₁ a₂) ≫
          eComp V _ _ _ := by
      rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
      symm
      rw [← id_tensorHom (X ⊗ (a₁ ⟶[V] a₁)) ((λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g)),
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      simp only [Category.assoc]
    rw [Category.assoc, Category.assoc, hL, hcomp]
    have hpull : (ρ_ X).inv ≫ (X ◁ eId V a₁) ≫ (ρ_ (X ⊗ (a₁ ⟶[V] a₁))).inv ≫
          ((X ⊗ (a₁ ⟶[V] a₁)) ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g))) ≫
          (α_ X (a₁ ⟶[V] a₁) ((c ⟶[V] c) ⊗ (a₁ ⟶[V] a₂))).hom ≫
          (X ◁ ((α_ (a₁ ⟶[V] a₁) (c ⟶[V] c) (a₁ ⟶[V] a₂)).inv ≫
            ((β_ (a₁ ⟶[V] a₁) (c ⟶[V] c)).hom ▷ (a₁ ⟶[V] a₂)) ≫
            (α_ (c ⟶[V] c) (a₁ ⟶[V] a₁) (a₁ ⟶[V] a₂)).hom)) ≫
          (α_ X (c ⟶[V] c) ((a₁ ⟶[V] a₁) ⊗ (a₁ ⟶[V] a₂))).inv =
        (ρ_ X).inv ≫ (((ρ_ X).inv ≫ (X ◁ eId V c)) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (eId V a₁ ⊗ₘ g))) := by
      have hswap : (eId V a₁ ⊗ₘ (eId V c ⊗ₘ g)) ≫
            (α_ (a₁ ⟶[V] a₁) (c ⟶[V] c) (a₁ ⟶[V] a₂)).inv ≫
            ((β_ (a₁ ⟶[V] a₁) (c ⟶[V] c)).hom ▷ (a₁ ⟶[V] a₂)) ≫
            (α_ (c ⟶[V] c) (a₁ ⟶[V] a₁) (a₁ ⟶[V] a₂)).hom =
          (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ 𝟙_ V) ≫
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ (eId V c ⊗ₘ (eId V a₁ ⊗ₘ g)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, braiding_naturality, ← Category.id_comp g,
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
      have hstep : ((X ◁ eId V a₁) ≫ (ρ_ (X ⊗ (a₁ ⟶[V] a₁))).inv ≫
            ((X ⊗ (a₁ ⟶[V] a₁)) ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ g))) ≫
            (α_ X (a₁ ⟶[V] a₁) ((c ⟶[V] c) ⊗ (a₁ ⟶[V] a₂))).hom ≫
            (X ◁ ((α_ (a₁ ⟶[V] a₁) (c ⟶[V] c) (a₁ ⟶[V] a₂)).inv ≫
              ((β_ (a₁ ⟶[V] a₁) (c ⟶[V] c)).hom ▷ (a₁ ⟶[V] a₂)) ≫
              (α_ (c ⟶[V] c) (a₁ ⟶[V] a₁) (a₁ ⟶[V] a₂)).hom)) ≫
            (α_ X (c ⟶[V] c) ((a₁ ⟶[V] a₁) ⊗ (a₁ ⟶[V] a₂))).inv) =
          (ρ_ (X ⊗ 𝟙_ V)).inv ≫ ((X ⊗ 𝟙_ V) ◁ (λ_ (𝟙_ V)).inv) ≫
            (α_ X (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).hom ≫
            (X ◁ ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ 𝟙_ V) ≫
              (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom)) ≫
            (α_ X (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).inv ≫
            ((X ◁ eId V c) ⊗ₘ (eId V a₁ ⊗ₘ g)) := by
        rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
          ← tensorHom_def_assoc, ← id_tensorHom X (eId V a₁), associator_naturality_assoc,
          ← id_tensorHom X, tensorHom_comp_tensorHom_assoc, Category.id_comp, id_tensorHom X,
          hswap, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
          ← id_tensorHom X (eId V c ⊗ₘ (eId V a₁ ⊗ₘ g)), associator_inv_naturality, id_tensorHom,
          ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
      rw [hstep]
      have hβ1 : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by
        rw [braiding_tensorUnit_left]; monoidal
      rw [hβ1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc]
      have hcoh : (ρ_ X).inv ≫ (ρ_ (X ⊗ 𝟙_ V)).inv ≫ ((X ⊗ 𝟙_ V) ◁ (λ_ (𝟙_ V)).inv) =
          (ρ_ X).inv ≫ ((ρ_ X).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
        rw [tensorHom_def]; monoidal
      rw [reassoc_of% hcoh, tensorHom_comp_tensorHom]
    rw [reassoc_of% hpull, tensorHom_comp_tensorHom_assoc, Category.assoc (ρ_ X).inv,
      Category.assoc (λ_ (𝟙_ V)).inv]
    have hL1 : (ρ_ X).inv ≫ (X ◁ eId V c) ≫ eComp V b c c = 𝟙 X := e_comp_id V b c
    have hL2 : (λ_ (𝟙_ V)).inv ≫ (eId V a₁ ⊗ₘ g) ≫ eComp V a₁ a₁ a₂ = g := by
      rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
        Category.comp_id]
    rw [hL1, hL2, id_tensorHom]
  have h2 : vTensorRightMap a₂ b c ≫
        ePreComp (V := V)
          (homToOf (a := VMonoidalCategory.vTensorObj V b a₁)
            (b := VMonoidalCategory.vTensorObj V b a₂) (ForgetEnrichment.of V b ◁ f))
          (VMonoidalCategory.vTensorObj V c a₂) =
      (ρ_ X).inv ≫ (X ◁ g) ≫ VMonoidalCategory.vTensorHom b c a₁ a₂ := by
    have hfl : ForgetEnrichment.homTo V (ForgetEnrichment.of V b ◁ f) =
        (λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ g) ≫ VMonoidalCategory.vTensorHom b b a₁ a₂ :=
      forgetEnrichment_homTo_whiskerLeft (ForgetEnrichment.of V b) f
    change ((ρ_ X).inv ≫ (X ◁ eId V a₂) ≫ VMonoidalCategory.vTensorHom b c a₂ a₂) ≫
        ((λ_ _).inv ≫ (ForgetEnrichment.homTo V (ForgetEnrichment.of V b ◁ f) ▷ _) ≫
          eComp V (VMonoidalCategory.vTensorObj V b a₁)
            (VMonoidalCategory.vTensorObj V b a₂) (VMonoidalCategory.vTensorObj V c a₂)) = _
    rw [hfl]
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) b b c a₁ a₂ a₂
    have hR : (ρ_ X).inv ≫ (X ◁ eId V a₂) ≫ VMonoidalCategory.vTensorHom b c a₂ a₂ ≫
          (λ_ _).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ g) ≫
            VMonoidalCategory.vTensorHom b b a₁ a₂) ▷ _) ≫ eComp V _ _ _ =
        (ρ_ X).inv ≫ (X ◁ eId V a₂) ≫ (λ_ _).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ g)) ▷ _) ≫
          (VMonoidalCategory.vTensorHom b b a₁ a₂ ⊗ₘ VMonoidalCategory.vTensorHom b c a₂ a₂) ≫
          eComp V _ _ _ := by
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
      symm
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      simp only [Category.assoc]
    rw [Category.assoc, Category.assoc, hR, hcomp]
    have hβ : (β_ (𝟙_ V) X).hom = (λ_ X).hom ≫ (ρ_ X).inv := braiding_tensorUnit_left X
    have hpull : (ρ_ X).inv ≫ (X ◁ eId V a₂) ≫ (λ_ (X ⊗ (a₂ ⟶[V] a₂))).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ g)) ▷ (X ⊗ (a₂ ⟶[V] a₂))) ≫
          (α_ (b ⟶[V] b) (a₁ ⟶[V] a₂) (X ⊗ (a₂ ⟶[V] a₂))).hom ≫
          ((b ⟶[V] b) ◁ ((α_ (a₁ ⟶[V] a₂) X (a₂ ⟶[V] a₂)).inv ≫
            ((β_ (a₁ ⟶[V] a₂) X).hom ▷ (a₂ ⟶[V] a₂)) ≫
            (α_ X (a₁ ⟶[V] a₂) (a₂ ⟶[V] a₂)).hom)) ≫
          (α_ (b ⟶[V] b) X ((a₁ ⟶[V] a₂) ⊗ (a₂ ⟶[V] a₂))).inv =
        (ρ_ X).inv ≫ (((λ_ X).inv ≫ (eId V b ▷ X)) ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V a₂))) := by
      have hswap : (g ⊗ₘ (𝟙 X ⊗ₘ eId V a₂)) ≫
            (α_ (a₁ ⟶[V] a₂) X (a₂ ⟶[V] a₂)).inv ≫
            ((β_ (a₁ ⟶[V] a₂) X).hom ▷ (a₂ ⟶[V] a₂)) ≫
            (α_ X (a₁ ⟶[V] a₂) (a₂ ⟶[V] a₂)).hom =
          (α_ (𝟙_ V) X (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) X).hom ▷ 𝟙_ V) ≫
            (α_ X (𝟙_ V) (𝟙_ V)).hom ≫ (𝟙 X ⊗ₘ (g ⊗ₘ eId V a₂)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, tensorHom_id, braiding_naturality_left, ← Category.id_comp (eId V a₂),
          ← tensorHom_comp_tensorHom_assoc, ← id_tensorHom X g, associator_naturality,
          Category.id_comp, tensorHom_id]
      have hstep : ((X ◁ eId V a₂) ≫ (λ_ (X ⊗ (a₂ ⟶[V] a₂))).inv ≫
            (((λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ g)) ▷ (X ⊗ (a₂ ⟶[V] a₂))) ≫
            (α_ (b ⟶[V] b) (a₁ ⟶[V] a₂) (X ⊗ (a₂ ⟶[V] a₂))).hom ≫
            ((b ⟶[V] b) ◁ ((α_ (a₁ ⟶[V] a₂) X (a₂ ⟶[V] a₂)).inv ≫
              ((β_ (a₁ ⟶[V] a₂) X).hom ▷ (a₂ ⟶[V] a₂)) ≫
              (α_ X (a₁ ⟶[V] a₂) (a₂ ⟶[V] a₂)).hom)) ≫
            (α_ (b ⟶[V] b) X ((a₁ ⟶[V] a₂) ⊗ (a₂ ⟶[V] a₂))).inv) =
          (λ_ (X ⊗ 𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ 𝟙_ V)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ (𝟙_ V) X (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) X).hom ▷ 𝟙_ V) ≫
              (α_ X (𝟙_ V) (𝟙_ V)).hom)) ≫
            (α_ (𝟙_ V) X (𝟙_ V ⊗ 𝟙_ V)).inv ≫
            ((eId V b ▷ X) ⊗ₘ (g ⊗ₘ eId V a₂)) := by
        rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc, whisker_exchange_assoc,
          ← tensorHom_def'_assoc, associator_naturality_assoc, tensorHom_def, Category.assoc,
          ← whiskerLeft_comp_assoc, ← id_tensorHom X, hswap, whiskerLeft_comp_assoc,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
          ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← Category.assoc (eId V b ▷ _),
          ← tensorHom_def, associator_inv_naturality, tensorHom_id, ← whiskerLeft_comp_assoc,
          ← whiskerLeft_comp_assoc, Category.assoc]
      rw [hstep, hβ]
      have hcoh : (ρ_ X).inv ≫ (λ_ (X ⊗ 𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ 𝟙_ V)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ (𝟙_ V) X (𝟙_ V)).inv ≫ (((λ_ X).hom ≫ (ρ_ X).inv) ▷ 𝟙_ V) ≫
              (α_ X (𝟙_ V) (𝟙_ V)).hom)) ≫
            (α_ (𝟙_ V) X (𝟙_ V ⊗ 𝟙_ V)).inv =
          (ρ_ X).inv ≫ ((λ_ X).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
        rw [tensorHom_def]; monoidal
      rw [reassoc_of% hcoh, tensorHom_comp_tensorHom]
    rw [reassoc_of% hpull, tensorHom_comp_tensorHom_assoc, Category.assoc (λ_ X).inv,
      Category.assoc (λ_ (𝟙_ V)).inv]
    have hR1 : (λ_ X).inv ≫ (eId V b ▷ X) ≫ eComp V b b c = 𝟙 X := e_id_comp V b c
    have hR2 : (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V a₂) ≫ eComp V a₁ a₂ a₂ = g := by
      have hu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
      rw [hu, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
        Category.comp_id]
    rw [hR1, hR2, id_tensorHom]
  exact h1.trans h2.symm

/-- `V`-naturality of `vAssociator` on `vTensorLeft`: `(vTensorLeft (a ⊗ b))` conjugated by
`α_{a,b,-}` equals `(vTensorLeft b).comp (vTensorLeft a)`. -/
private lemma vTensorLeft_comp_vTensorLeft (a b c d : C) :
    vTensorLeftMap (VMonoidalCategory.vTensorObj V a b) c d ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a b) c)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b d).hom) =
      vTensorLeftMap b c d ≫
        vTensorLeftMap a (VMonoidalCategory.vTensorObj V b c)
          (VMonoidalCategory.vTensorObj V b d) ≫
        ePreComp (V := V)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b c).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b d)) := by
  let X := c ⟶[V] d
  have h := congrArg (fun k =>
    (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ▷ X) ≫ ((eId V a ⊗ₘ eId V b) ▷ X) ≫ k)
    (VMonoidalCategory.vAssociator_naturality (V := V) a b c a b d)
  have hL : (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ▷ X) ≫ ((eId V a ⊗ₘ eId V b) ▷ X) ≫
        (VMonoidalCategory.vTensorHom a a b b ▷ X) ≫
        VMonoidalCategory.vTensorHom
          (VMonoidalCategory.vTensorObj V a b) (VMonoidalCategory.vTensorObj V a b) c d ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a b) c)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator (V := V) a b d).hom) =
      vTensorLeftMap (VMonoidalCategory.vTensorObj V a b) c d ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a b) c)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b d).hom) := by
    dsimp only [vTensorLeftMap, vTensorLeft, homToOf]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc (λ_ (𝟙_ V)).inv,
      VMonoidalCategory.vTensorHom_id (V := V) a b]
    simp only [Category.assoc]
    rfl
  have hR : (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ▷ X) ≫ ((eId V a ⊗ₘ eId V b) ▷ X) ≫
        (α_ (a ⟶[V] a) (b ⟶[V] b) X).hom ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom b b c d) ≫
        VMonoidalCategory.vTensorHom a a
          (VMonoidalCategory.vTensorObj V b c) (VMonoidalCategory.vTensorObj V b d) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator (V := V) a b c).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b d)) =
      vTensorLeftMap b c d ≫
        vTensorLeftMap a (VMonoidalCategory.vTensorObj V b c)
          (VMonoidalCategory.vTensorObj V b d) ≫
        ePreComp (V := V)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a b c).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b d)) := by
    dsimp only [vTensorLeftMap, vTensorLeft, homToOf]
    simp only [Category.assoc]
    rw [← tensorHom_id (eId V a ⊗ₘ eId V b), associator_naturality_assoc,
      ← id_tensorHom (a ⟶[V] a), tensorHom_comp_tensorHom_assoc, Category.comp_id,
      tensorHom_def, Category.assoc, tensorHom_id]
    have hcoh : (λ_ X).inv ≫ ((λ_ (𝟙_ V)).inv ▷ X) ≫ (α_ (𝟙_ V) (𝟙_ V) X).hom =
        (λ_ X).inv ≫ (λ_ (𝟙_ V ⊗ X)).inv := by monoidal
    rw [reassoc_of% hcoh, ← whisker_exchange_assoc (eId V a),
      ← leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
    rfl
  exact hL.symm.trans (h.trans hR)

/-- `V`-naturality of `vAssociator` on `vTensorRight`: `(vTensorRight (b ⊗ c))` conjugated by
`α_{-,b,c}` equals `(vTensorRight b).comp (vTensorRight c)`. -/
private lemma vTensorRight_comp_vTensorRight (a₁ a₂ b c : C) :
    vTensorRightMap b a₁ a₂ ≫
        vTensorRightMap c (VMonoidalCategory.vTensorObj V a₁ b)
          (VMonoidalCategory.vTensorObj V a₂ b) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b) c)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a₂ b c).hom) =
      vTensorRightMap (VMonoidalCategory.vTensorObj V b c) a₁ a₂ ≫
        ePreComp (V := V)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a₁ b c).hom)
          (VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b c)) := by
  let X := a₁ ⟶[V] a₂
  have h := congrArg (fun k =>
    (ρ_ X).inv ≫ (X ◁ (λ_ (𝟙_ V)).inv) ≫ (X ◁ (eId V b ⊗ₘ eId V c)) ≫
      (α_ X (b ⟶[V] b) (c ⟶[V] c)).inv ≫ k)
    (VMonoidalCategory.vAssociator_naturality (V := V) a₁ b c a₂ b c)
  have hL : (ρ_ X).inv ≫ (X ◁ (λ_ (𝟙_ V)).inv) ≫ (X ◁ (eId V b ⊗ₘ eId V c)) ≫
        (α_ X (b ⟶[V] b) (c ⟶[V] c)).inv ≫
        (VMonoidalCategory.vTensorHom a₁ a₂ b b ▷ (c ⟶[V] c)) ≫
        VMonoidalCategory.vTensorHom
          (VMonoidalCategory.vTensorObj V a₁ b) (VMonoidalCategory.vTensorObj V a₂ b) c c ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b) c)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator (V := V) a₂ b c).hom) =
      vTensorRightMap b a₁ a₂ ≫
        vTensorRightMap c (VMonoidalCategory.vTensorObj V a₁ b)
          (VMonoidalCategory.vTensorObj V a₂ b) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b) c)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a₂ b c).hom) := by
    dsimp only [vTensorRightMap, vTensorRight, homToOf]
    simp only [Category.assoc]
    have hstep : (X ◁ (eId V b ⊗ₘ eId V c)) ≫ (α_ X (b ⟶[V] b) (c ⟶[V] c)).inv ≫
          (VMonoidalCategory.vTensorHom a₁ a₂ b b ▷ (c ⟶[V] c)) =
        (α_ X (𝟙_ V) (𝟙_ V)).inv ≫
          (((X ◁ eId V b) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b b) ▷ 𝟙_ V) ≫
          ((VMonoidalCategory.vTensorObj V a₁ b ⟶[V] VMonoidalCategory.vTensorObj V a₂ b) ◁
            eId V c) := by
      rw [← id_tensorHom X (eId V b ⊗ₘ eId V c), associator_inv_naturality_assoc,
        ← tensorHom_id _ (c ⟶[V] c), tensorHom_comp_tensorHom, Category.comp_id,
        tensorHom_def, id_tensorHom X]
    rw [reassoc_of% hstep]
    have hcoh : (ρ_ X).inv ≫ (X ◁ (λ_ (𝟙_ V)).inv) ≫ (α_ X (𝟙_ V) (𝟙_ V)).inv =
        (ρ_ X).inv ≫ (ρ_ (X ⊗ 𝟙_ V)).inv := by monoidal
    rw [reassoc_of% hcoh, ← rightUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
    rfl
  have hR : (ρ_ X).inv ≫ (X ◁ (λ_ (𝟙_ V)).inv) ≫ (X ◁ (eId V b ⊗ₘ eId V c)) ≫
        (α_ X (b ⟶[V] b) (c ⟶[V] c)).inv ≫ (α_ X (b ⟶[V] b) (c ⟶[V] c)).hom ≫
        (X ◁ VMonoidalCategory.vTensorHom b b c c) ≫
        VMonoidalCategory.vTensorHom a₁ a₂
          (VMonoidalCategory.vTensorObj V b c) (VMonoidalCategory.vTensorObj V b c) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator (V := V) a₁ b c).hom)
          (VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b c)) =
      vTensorRightMap (VMonoidalCategory.vTensorObj V b c) a₁ a₂ ≫
        ePreComp (V := V)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a₁ b c).hom)
          (VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b c)) := by
    dsimp only [vTensorRightMap, vTensorRight, homToOf]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc (λ_ (𝟙_ V)).inv, VMonoidalCategory.vTensorHom_id (V := V) b c]
    simp only [Category.assoc]
    rfl
  exact hL.symm.trans (h.trans hR)


/-- Definition 6.6 (`def:ClosedVMonoidal`, literal paper statement): A `V`-monoidal category `C` is
*(left-)closed* if every left tensoring `V`-functor `a ⊗ - : C → C` admits a right `V`-adjoint. -/
@[expose]
def IsClosedVMonoidal (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C] : Prop :=
  ∀ a : C, ∃ (R : EnrichedFunctor V C C), Nonempty (VAdjunction (vTensorLeft V a) R)

/-- Right-tensor closure of a `V`-monoidal category `C`: every right tensoring `V`-functor
`- ⊗ a : C → C` admits a right `V`-adjoint. -/
@[expose]
def IsRightClosedVMonoidal (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C] : Prop :=
  ∀ a : C, ∃ (R : EnrichedFunctor V C C), Nonempty (VAdjunction (vTensorRight V a) R)

/-- Sharp repair for Theorems 1.1 and 1.2: A `V`-monoidal category `C` is *biclosed* if both
`a ⊗ -` and `- ⊗ a` admit right `V`-adjoints for every `a : C`. -/
@[expose]
def IsBiclosedVMonoidal (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C] : Prop :=
  IsClosedVMonoidal V C ∧ IsRightClosedVMonoidal V C

/-- Right-closed ordinary monoidal category: `- ⊗ X` is a left adjoint for every object `X`. -/
class RightMonoidalClosed (T : Type uT) [Category.{vT} T] [MonoidalCategory T] : Prop where
  isLeftAdjoint_tensorRight (X : T) : (tensorRight X).IsLeftAdjoint

/-- Biclosed ordinary monoidal category: both `X ⊗ -` and `- ⊗ X` have right adjoints. -/
class BiclosedMonoidal (T : Type uT) [Category.{vT} T] [MonoidalCategory T] extends
    MonoidalClosed T, RightMonoidalClosed T

/-- A closed `V`-monoidal category has a closed underlying monoidal category `C^V`. -/
@[instance_reducible]
noncomputable def closedVMonoidalMonoidalClosed (h : IsClosedVMonoidal V C) :
    MonoidalClosed (ForgetEnrichment V C) where
  closed X :=
    let a := ForgetEnrichment.to V X
    let R := (h a).choose
    let adj : VAdjunction (vTensorLeft V a) R := Classical.choice (h a).choose_spec
    { rightAdj := R.forget
      adj := adj.toForgetAdjunction.ofNatIsoLeft (vTensorLeftForgetIso a) }

/-- A right-closed `V`-monoidal category has a right-closed underlying monoidal category `C^V`. -/
lemma rightClosedVMonoidal_rightMonoidalClosed (h : IsRightClosedVMonoidal V C) :
    RightMonoidalClosed (ForgetEnrichment V C) where
  isLeftAdjoint_tensorRight X := by
    let a := ForgetEnrichment.to V X
    let R := (h a).choose
    let adj : VAdjunction (vTensorRight V a) R := Classical.choice (h a).choose_spec
    exact ⟨R.forget, ⟨adj.toForgetAdjunction.ofNatIsoLeft (vTensorRightForgetIso a)⟩⟩

/-- A biclosed `V`-monoidal category has a biclosed underlying monoidal category `C^V`. -/
@[instance_reducible]
noncomputable def biclosedVMonoidalBiclosedMonoidal (h : IsBiclosedVMonoidal V C) :
    BiclosedMonoidal (ForgetEnrichment V C) :=
  { closedVMonoidalMonoidalClosed h.1, rightClosedVMonoidal_rightMonoidalClosed h.2 with }

/-- Every right-rigid monoidal category is right-closed (`tensorRight X ⊣ tensorRight Xᘁ`). -/
lemma rightRigid_rightMonoidalClosed {T : Type uT} [Category.{vT} T] [MonoidalCategory T]
    [RightRigidCategory T] : RightMonoidalClosed T where
  isLeftAdjoint_tensorRight X := by
    refine ⟨tensorRight (Xᘁ), ⟨Adjunction.mkOfUnitCounit
      { unit :=
          { app := fun Y => (ρ_ Y).inv ≫ (Y ◁ η_ X (Xᘁ)) ≫ (α_ Y X (Xᘁ)).inv
            naturality := fun Y₁ Y₂ f => by
              change f ≫ (ρ_ Y₂).inv ≫ (Y₂ ◁ η_ X (Xᘁ)) ≫ (α_ Y₂ X (Xᘁ)).inv =
                ((ρ_ Y₁).inv ≫ (Y₁ ◁ η_ X (Xᘁ)) ≫ (α_ Y₁ X (Xᘁ)).inv) ≫ (f ▷ X) ▷ (Xᘁ)
              rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
                associator_inv_naturality_left]
              simp only [Category.assoc] }
        counit :=
          { app := fun Y => (α_ Y (Xᘁ) X).hom ≫ (Y ◁ ε_ X (Xᘁ)) ≫ (ρ_ Y).hom
            naturality := fun Y₁ Y₂ f => by
              change ((f ▷ (Xᘁ)) ▷ X) ≫ (α_ Y₂ (Xᘁ) X).hom ≫ (Y₂ ◁ ε_ X (Xᘁ)) ≫ (ρ_ Y₂).hom =
                ((α_ Y₁ (Xᘁ) X).hom ≫ (Y₁ ◁ ε_ X (Xᘁ)) ≫ (ρ_ Y₁).hom) ≫ f
              rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
                rightUnitor_naturality]
              simp only [Category.assoc] }
        left_triangle := by
          ext Y
          change ((ρ_ Y).inv ≫ (Y ◁ η_ X (Xᘁ)) ≫ (α_ Y X (Xᘁ)).inv) ▷ X ≫ 𝟙 _ ≫
              (α_ (Y ⊗ X) (Xᘁ) X).hom ≫ ((Y ⊗ X) ◁ ε_ X (Xᘁ)) ≫ (ρ_ (Y ⊗ X)).hom = 𝟙 (Y ⊗ X)
          rw [Category.id_comp]
          have h := ExactPairing.evaluation_coevaluation X (Xᘁ)
          calc ((ρ_ Y).inv ≫ (Y ◁ η_ X (Xᘁ)) ≫ (α_ Y X (Xᘁ)).inv) ▷ X ≫
                (α_ (Y ⊗ X) (Xᘁ) X).hom ≫ ((Y ⊗ X) ◁ ε_ X (Xᘁ)) ≫ (ρ_ (Y ⊗ X)).hom
              = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ (η_ X (Xᘁ) ▷ X ≫ (α_ X (Xᘁ) X).hom ≫ X ◁ ε_ X (Xᘁ)) ⊗≫
                  𝟙 (Y ⊗ X) := by monoidal
            _ = 𝟙 (Y ⊗ X) ⊗≫ Y ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ 𝟙 (Y ⊗ X) := by rw [h]
            _ = 𝟙 (Y ⊗ X) := by monoidal
        right_triangle := by
          ext Y
          change ((ρ_ (Y ⊗ Xᘁ)).inv ≫ ((Y ⊗ Xᘁ) ◁ η_ X (Xᘁ)) ≫ (α_ (Y ⊗ Xᘁ) X (Xᘁ)).inv) ≫ 𝟙 _ ≫
              ((α_ Y (Xᘁ) X).hom ≫ (Y ◁ ε_ X (Xᘁ)) ≫ (ρ_ Y).hom) ▷ (Xᘁ) = 𝟙 (Y ⊗ Xᘁ)
          rw [Category.id_comp, Category.assoc, Category.assoc]
          have h := ExactPairing.coevaluation_evaluation X (Xᘁ)
          calc (ρ_ (Y ⊗ Xᘁ)).inv ≫ ((Y ⊗ Xᘁ) ◁ η_ X (Xᘁ)) ≫ (α_ (Y ⊗ Xᘁ) X (Xᘁ)).inv ≫
                ((α_ Y (Xᘁ) X).hom ≫ (Y ◁ ε_ X (Xᘁ)) ≫ (ρ_ Y).hom) ▷ (Xᘁ)
              = 𝟙 (Y ⊗ Xᘁ) ⊗≫ Y ◁ (Xᘁ ◁ η_ X (Xᘁ) ≫ (α_ (Xᘁ) X (Xᘁ)).inv ≫ ε_ X (Xᘁ) ▷ Xᘁ) ⊗≫
                  𝟙 (Y ⊗ Xᘁ) := by monoidal
            _ = 𝟙 (Y ⊗ Xᘁ) ⊗≫ Y ◁ ((ρ_ (Xᘁ)).hom ≫ (λ_ (Xᘁ)).inv) ⊗≫ 𝟙 (Y ⊗ Xᘁ) := by rw [h]
            _ = 𝟙 (Y ⊗ Xᘁ) := by monoidal }⟩⟩

/-- Every rigid monoidal category is biclosed. -/
@[instance_reducible]
noncomputable def rigidBiclosedMonoidal {T : Type uT} [Category.{vT} T] [MonoidalCategory T]
    [RigidCategory T] : BiclosedMonoidal T :=
  { closed := fun X =>
      { rightAdj := tensorLeft (ᘁX)
        adj := Adjunction.mkOfUnitCounit
          { unit :=
              { app := fun Y => (λ_ Y).inv ≫ (η_ (ᘁX) X ▷ Y) ≫ (α_ (ᘁX) X Y).hom
                naturality := fun Y₁ Y₂ f => by
                  change f ≫ (λ_ Y₂).inv ≫ (η_ (ᘁX) X ▷ Y₂) ≫ (α_ (ᘁX) X Y₂).hom =
                    ((λ_ Y₁).inv ≫ (η_ (ᘁX) X ▷ Y₁) ≫ (α_ (ᘁX) X Y₁).hom) ≫ (ᘁX) ◁ X ◁ f
                  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
                    associator_naturality_right]
                  simp only [Category.assoc] }
            counit :=
              { app := fun Y => (α_ X (ᘁX) Y).inv ≫ (ε_ (ᘁX) X ▷ Y) ≫ (λ_ Y).hom
                naturality := fun Y₁ Y₂ f => by
                  change X ◁ (ᘁX) ◁ f ≫ (α_ X (ᘁX) Y₂).inv ≫ (ε_ (ᘁX) X ▷ Y₂) ≫ (λ_ Y₂).hom =
                    ((α_ X (ᘁX) Y₁).inv ≫ (ε_ (ᘁX) X ▷ Y₁) ≫ (λ_ Y₁).hom) ≫ f
                  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
                    leftUnitor_naturality]
                  simp only [Category.assoc] }
            left_triangle := by
              ext Y
              change X ◁ ((λ_ Y).inv ≫ (η_ (ᘁX) X ▷ Y) ≫ (α_ (ᘁX) X Y).hom) ≫ 𝟙 _ ≫
                  (α_ X (ᘁX) (X ⊗ Y)).inv ≫ (ε_ (ᘁX) X ▷ (X ⊗ Y)) ≫ (λ_ (X ⊗ Y)).hom = 𝟙 (X ⊗ Y)
              rw [Category.id_comp]
              have h := ExactPairing.coevaluation_evaluation (ᘁX) X
              calc X ◁ ((λ_ Y).inv ≫ (η_ (ᘁX) X ▷ Y) ≫ (α_ (ᘁX) X Y).hom) ≫
                    (α_ X (ᘁX) (X ⊗ Y)).inv ≫ (ε_ (ᘁX) X ▷ (X ⊗ Y)) ≫ (λ_ (X ⊗ Y)).hom
                  = 𝟙 (X ⊗ Y) ⊗≫ (X ◁ η_ (ᘁX) X ≫ (α_ X (ᘁX) X).inv ≫ ε_ (ᘁX) X ▷ X) ▷ Y ⊗≫
                      𝟙 (X ⊗ Y) := by monoidal
                _ = 𝟙 (X ⊗ Y) ⊗≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by rw [h]
                _ = 𝟙 (X ⊗ Y) := by monoidal
            right_triangle := by
              ext Y
              change ((λ_ ((ᘁX) ⊗ Y)).inv ≫ (η_ (ᘁX) X ▷ ((ᘁX) ⊗ Y)) ≫
                  (α_ (ᘁX) X ((ᘁX) ⊗ Y)).hom) ≫ 𝟙 _ ≫
                  (ᘁX) ◁ ((α_ X (ᘁX) Y).inv ≫ (ε_ (ᘁX) X ▷ Y) ≫ (λ_ Y).hom) = 𝟙 ((ᘁX) ⊗ Y)
              rw [Category.id_comp, Category.assoc, Category.assoc]
              have h := ExactPairing.evaluation_coevaluation (ᘁX) X
              calc (λ_ ((ᘁX) ⊗ Y)).inv ≫ (η_ (ᘁX) X ▷ ((ᘁX) ⊗ Y)) ≫
                    (α_ (ᘁX) X ((ᘁX) ⊗ Y)).hom ≫
                    (ᘁX) ◁ ((α_ X (ᘁX) Y).inv ≫ (ε_ (ᘁX) X ▷ Y) ≫ (λ_ Y).hom)
                  = 𝟙 ((ᘁX) ⊗ Y) ⊗≫
                      (η_ (ᘁX) X ▷ (ᘁX) ≫ (α_ (ᘁX) X (ᘁX)).hom ≫ (ᘁX) ◁ ε_ (ᘁX) X) ▷ Y ⊗≫
                      𝟙 ((ᘁX) ⊗ Y) := by monoidal
                _ = 𝟙 ((ᘁX) ⊗ Y) ⊗≫ ((λ_ (ᘁX)).hom ≫ (ρ_ (ᘁX)).inv) ▷ Y ⊗≫
                      𝟙 ((ᘁX) ⊗ Y) := by rw [h]
                _ = 𝟙 ((ᘁX) ⊗ Y) := by monoidal } }
    isLeftAdjoint_tensorRight :=
      (rightRigid_rightMonoidalClosed (T := T)).isLeftAdjoint_tensorRight }

/-! ### Example 6.7: Rigid `V`-Monoidal Categories are Closed and Biclosed -/

/-- Example 6.7 (left-tensor Frobenius reciprocity): An exact pairing `(x, y)` in `C^V` induces a
`V`-adjunction `(y ⊗ -) ⊣_V (x ⊗ -)` on `C`. -/
noncomputable def vTensorLeftVAdjOfExactPairing {x y : ForgetEnrichment V C}
    [ExactPairing x y] :
    VAdjunction (vTensorLeft V (ForgetEnrichment.to V y))
      (vTensorLeft V (ForgetEnrichment.to V x)) := by
  let x' := ForgetEnrichment.to V x
  let y' := ForgetEnrichment.to V y
  let adj0 : tensorLeft y ⊣ tensorLeft x :=
    Adjunction.mkOfUnitCounit
      { unit :=
          { app := fun b => (λ_ b).inv ≫ (η_ x y ▷ b) ≫ (α_ x y b).hom
            naturality := fun b₁ b₂ f => by
              change f ≫ (λ_ b₂).inv ≫ (η_ x y ▷ b₂) ≫ (α_ x y b₂).hom =
                ((λ_ b₁).inv ≫ (η_ x y ▷ b₁) ≫ (α_ x y b₁).hom) ≫ x ◁ y ◁ f
              rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
                associator_naturality_right]
              simp only [Category.assoc] }
        counit :=
          { app := fun c => (α_ y x c).inv ≫ (ε_ x y ▷ c) ≫ (λ_ c).hom
            naturality := fun c₁ c₂ f => by
              change y ◁ x ◁ f ≫ (α_ y x c₂).inv ≫ (ε_ x y ▷ c₂) ≫ (λ_ c₂).hom =
                ((α_ y x c₁).inv ≫ (ε_ x y ▷ c₁) ≫ (λ_ c₁).hom) ≫ f
              rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
                leftUnitor_naturality]
              simp only [Category.assoc] }
        left_triangle := by
          ext b
          change y ◁ ((λ_ b).inv ≫ (η_ x y ▷ b) ≫ (α_ x y b).hom) ≫ 𝟙 _ ≫
              (α_ y x (y ⊗ b)).inv ≫ (ε_ x y ▷ (y ⊗ b)) ≫ (λ_ (y ⊗ b)).hom = 𝟙 (y ⊗ b)
          rw [Category.id_comp]
          have h := ExactPairing.coevaluation_evaluation x y
          calc y ◁ ((λ_ b).inv ≫ (η_ x y ▷ b) ≫ (α_ x y b).hom) ≫
                (α_ y x (y ⊗ b)).inv ≫ (ε_ x y ▷ (y ⊗ b)) ≫ (λ_ (y ⊗ b)).hom
              = 𝟙 (y ⊗ b) ⊗≫ (y ◁ η_ x y ≫ (α_ y x y).inv ≫ ε_ x y ▷ y) ▷ b ⊗≫
                  𝟙 (y ⊗ b) := by monoidal
            _ = 𝟙 (y ⊗ b) ⊗≫ ((ρ_ y).hom ≫ (λ_ y).inv) ▷ b ⊗≫ 𝟙 (y ⊗ b) := by rw [h]
            _ = 𝟙 (y ⊗ b) := by monoidal
        right_triangle := by
          ext c
          change ((λ_ (x ⊗ c)).inv ≫ (η_ x y ▷ (x ⊗ c)) ≫ (α_ x y (x ⊗ c)).hom) ≫ 𝟙 _ ≫
              x ◁ ((α_ y x c).inv ≫ (ε_ x y ▷ c) ≫ (λ_ c).hom) = 𝟙 (x ⊗ c)
          rw [Category.id_comp, Category.assoc, Category.assoc]
          have h := ExactPairing.evaluation_coevaluation x y
          calc (λ_ (x ⊗ c)).inv ≫ (η_ x y ▷ (x ⊗ c)) ≫ (α_ x y (x ⊗ c)).hom ≫
                x ◁ ((α_ y x c).inv ≫ (ε_ x y ▷ c) ≫ (λ_ c).hom)
              = 𝟙 (x ⊗ c) ⊗≫ (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y) ▷ c ⊗≫
                  𝟙 (x ⊗ c) := by monoidal
            _ = 𝟙 (x ⊗ c) ⊗≫ ((λ_ x).hom ≫ (ρ_ x).inv) ▷ c ⊗≫ 𝟙 (x ⊗ c) := by rw [h]
            _ = 𝟙 (x ⊗ c) := by monoidal }
  let adj : (vTensorLeft V y').forget ⊣ (vTensorLeft V x').forget :=
    (adj0.ofNatIsoLeft (vTensorLeftForgetIso y').symm).ofNatIsoRight (vTensorLeftForgetIso x').symm
  have hunit : ∀ b : C,
      adj.unit.app (ForgetEnrichment.of V b) =
        (λ_ (ForgetEnrichment.of V b)).inv ≫ (η_ x y ▷ ForgetEnrichment.of V b) ≫
          (α_ x y (ForgetEnrichment.of V b)).hom := fun b => by
    change (adj0.unit.app (ForgetEnrichment.of V b) ≫ (tensorLeft x).map (𝟙 _)) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    change adj0.unit.app (ForgetEnrichment.of V b) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  have hcounit : ∀ c : C,
      adj.counit.app (ForgetEnrichment.of V c) =
        (α_ y x (ForgetEnrichment.of V c)).inv ≫ (ε_ x y ▷ ForgetEnrichment.of V c) ≫
          (λ_ (ForgetEnrichment.of V c)).hom := fun c => by
    change (vTensorLeft V y').forget.map
        (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x' c))) ≫ 𝟙 _ ≫ _ = _
    rw [vTensorLeft_forget_map]
    change (y ◁ 𝟙 (x ⊗ ForgetEnrichment.of V c)) ≫ 𝟙 _ ≫ _ = _
    rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl
  have hluNat : ∀ (u w : C),
      vTensorLeftMap (VMonoidalCategory.vUnit V) u w ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) u)
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) w).hom) =
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) u).hom) w := by
    intro u w; dsimp only [vTensorLeftMap, vTensorLeft, homToOf]; simp only [Category.assoc]
    exact VMonoidalCategory.vLeftUnitor_naturality (V := V) u w
  refine promoteToVAdjunction adj ?_ ?_
  · intro b c
    let yb := VMonoidalCategory.vTensorObj V y' b
    let xc := VMonoidalCategory.vTensorObj V x' c
    let xyb := VMonoidalCategory.vTensorObj V x' yb
    let yx := VMonoidalCategory.vTensorObj V y' x'
    let ηb : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V xyb :=
      adj.unit.app (ForgetEnrichment.of V b)
    let εc : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V y' xc) ⟶
        ForgetEnrichment.of V c := adj.counit.app (ForgetEnrichment.of V c)
    let lηb : ForgetEnrichment.of V yb ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V y' xyb) :=
      ForgetEnrichment.of V y' ◁ ηb
    let εcR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V yx c) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) c) :=
      ε_ x y ▷ ForgetEnrichment.of V c
    let εybR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V yx yb) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) yb) :=
      ε_ x y ▷ ForgetEnrichment.of V yb
    change (vTensorLeftMap x' yb c ≫ ePreComp (V := V) (homToOf ηb) xc) ≫
        (vTensorLeftMap y' b xc ≫ ePostComp (V := V) yb (homToOf εc)) = 𝟙 _
    rw [Category.assoc]
    have hcomp1 : vTensorLeftMap x' yb c ≫ vTensorLeftMap y' xyb xc =
        vTensorLeftMap yx yb c ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb)
            (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' c).hom) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' yb).inv)
            (VMonoidalCategory.vTensorObj V y' xc) := by
      rw [← Category.assoc, vTensorLeft_comp_vTensorLeft y' x' yb c, Category.assoc, Category.assoc,
        ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id, Category.comp_id]
    have hpost1 :
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb)
            (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' c).hom) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb) (homToOf εc) =
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb) (homToOf εcR) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb)
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c).hom) := by
      rw [ePostComp_homToOf_comp, ePostComp_homToOf_comp]; congr 2
      change (α_ y x (ForgetEnrichment.of V c)).hom ≫ adj.counit.app (ForgetEnrichment.of V c) = _
      rw [hcounit, Iso.hom_inv_id_assoc]; rfl
    calc vTensorLeftMap x' yb c ≫ ePreComp (V := V) (homToOf ηb) xc ≫
          vTensorLeftMap y' b xc ≫ ePostComp (V := V) yb (homToOf εc)
        = vTensorLeftMap x' yb c ≫ vTensorLeftMap y' xyb xc ≫
          ePreComp (V := V) (homToOf lηb) (VMonoidalCategory.vTensorObj V y' xc) ≫
          ePostComp (V := V) yb (homToOf εc) := by
          rw [← Category.assoc (ePreComp _ _), vTensorLeftMap_ePreComp_map ηb, Category.assoc]
      _ = vTensorLeftMap yx yb c ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb)
            (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' c).hom) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V yx yb) (homToOf εc) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' yb).inv) c ≫
          ePreComp (V := V) (homToOf lηb) c := by
          rw [← Category.assoc (vTensorLeftMap x' _ _), hcomp1]; simp only [Category.assoc]
          rw [ePreComp_ePostComp, ← Category.assoc (ePreComp _ _), ePreComp_ePostComp]
          simp only [Category.assoc]
          rfl
      _ = vTensorLeftMap (VMonoidalCategory.vUnit V) yb c ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) yb)
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c).hom) ≫
          ePreComp (V := V) (homToOf εybR) c ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) y' x' yb).inv) c ≫
          ePreComp (V := V) (homToOf lηb) c := by
          rw [reassoc_of% hpost1, ← Category.assoc (vTensorLeftMap _ _ _),
            vTensorLeft_ePostComp_whiskerRight (ε_ x y) yb c]
          simp only [Category.assoc]; rw [ePreComp_ePostComp_assoc]
      _ = ePreComp (V := V) (homToOf (lηb ≫
            (VMonoidalCategory.vAssociator (V := V) y' x' yb).inv ≫ εybR ≫
            (VMonoidalCategory.vLeftUnitor (V := V) yb).hom)) c := by
          rw [← Category.assoc (vTensorLeftMap _ _ _), hluNat yb c,
            ePreComp_homToOf_comp_assoc, ePreComp_homToOf_comp_assoc, ePreComp_homToOf_comp]
      _ = 𝟙 _ := by
          have htri : lηb ≫ (VMonoidalCategory.vAssociator (V := V) y' x' yb).inv ≫ εybR ≫
              (VMonoidalCategory.vLeftUnitor (V := V) yb).hom = 𝟙 (ForgetEnrichment.of V yb) := by
            change y ◁ adj.unit.app (ForgetEnrichment.of V b) ≫
                (α_ y x (y ⊗ ForgetEnrichment.of V b)).inv ≫
                (ε_ x y ▷ (y ⊗ ForgetEnrichment.of V b)) ≫
                (λ_ (y ⊗ ForgetEnrichment.of V b)).hom = 𝟙 _
            rw [hunit]
            have h := ExactPairing.coevaluation_evaluation x y
            calc y ◁ ((λ_ (ForgetEnrichment.of V b)).inv ≫ (η_ x y ▷ ForgetEnrichment.of V b) ≫
                    (α_ x y (ForgetEnrichment.of V b)).hom) ≫
                  (α_ y x (y ⊗ ForgetEnrichment.of V b)).inv ≫
                  (ε_ x y ▷ (y ⊗ ForgetEnrichment.of V b)) ≫
                  (λ_ (y ⊗ ForgetEnrichment.of V b)).hom
                = 𝟙 (y ⊗ ForgetEnrichment.of V b) ⊗≫
                    (y ◁ η_ x y ≫ (α_ y x y).inv ≫ ε_ x y ▷ y) ▷ ForgetEnrichment.of V b ⊗≫
                    𝟙 (y ⊗ ForgetEnrichment.of V b) := by monoidal
              _ = 𝟙 (y ⊗ ForgetEnrichment.of V b) ⊗≫
                    ((ρ_ y).hom ≫ (λ_ y).inv) ▷ ForgetEnrichment.of V b ⊗≫
                    𝟙 (y ⊗ ForgetEnrichment.of V b) := by rw [h]
              _ = 𝟙 (y ⊗ ForgetEnrichment.of V b) := by monoidal
          rw [htri, ePreComp_homToOf_id]
  · intro b c
    let yb := VMonoidalCategory.vTensorObj V y' b
    let xc := VMonoidalCategory.vTensorObj V x' c
    let yxc := VMonoidalCategory.vTensorObj V y' xc
    let xy := VMonoidalCategory.vTensorObj V x' y'
    let ηb : ForgetEnrichment.of V b ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x' yb) :=
      adj.unit.app (ForgetEnrichment.of V b)
    let εc : ForgetEnrichment.of V yxc ⟶ ForgetEnrichment.of V c :=
      adj.counit.app (ForgetEnrichment.of V c)
    let lεc : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x' yxc) ⟶
        ForgetEnrichment.of V xc := ForgetEnrichment.of V x' ◁ εc
    let ηbR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V xy b) :=
      η_ x y ▷ ForgetEnrichment.of V b
    let ηxcR : ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) xc) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V xy xc) :=
      η_ x y ▷ ForgetEnrichment.of V xc
    change (vTensorLeftMap y' b xc ≫ ePostComp (V := V) yb (homToOf εc)) ≫
        (vTensorLeftMap x' yb c ≫ ePreComp (V := V) (homToOf ηb) xc) = 𝟙 _
    rw [Category.assoc]
    have hcomp2 : vTensorLeftMap y' b xc ≫ vTensorLeftMap x' yb yxc =
        vTensorLeftMap xy b xc ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V xy b)
            (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' xc).hom) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' b).inv)
            (VMonoidalCategory.vTensorObj V x' yxc) := by
      rw [← Category.assoc, vTensorLeft_comp_vTensorLeft x' y' b xc, Category.assoc, Category.assoc,
        ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id, Category.comp_id]
    have hlu : vTensorLeftMap (VMonoidalCategory.vUnit V) b xc ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
            (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) xc) =
        ePostComp (V := V) b (homToOf (VMonoidalCategory.vLeftUnitor (V := V) xc).inv) := by
      calc vTensorLeftMap (VMonoidalCategory.vUnit V) b xc ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
              (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) xc)
          = vTensorLeftMap (VMonoidalCategory.vUnit V) b xc ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b)
              (homToOf (VMonoidalCategory.vLeftUnitor (V := V) xc).hom) ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b)
              (homToOf (VMonoidalCategory.vLeftUnitor (V := V) xc).inv) ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
              (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) xc) := by
            rw [ePostComp_homToOf_comp_assoc, Iso.hom_inv_id, ePostComp_homToOf_id,
              Category.id_comp]
        _ = ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).hom) xc ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv) xc ≫
            ePostComp (V := V) b (homToOf (VMonoidalCategory.vLeftUnitor (V := V) xc).inv) := by
            rw [← Category.assoc (vTensorLeftMap _ _ _), hluNat b xc, ← ePreComp_ePostComp]
        _ = _ := by
            rw [← Category.assoc, ePreComp_homToOf_comp, Iso.inv_hom_id,
              ePreComp_homToOf_id, Category.id_comp]
    calc vTensorLeftMap y' b xc ≫ ePostComp (V := V) yb (homToOf εc) ≫
          vTensorLeftMap x' yb c ≫ ePreComp (V := V) (homToOf ηb) xc
        = vTensorLeftMap y' b xc ≫ vTensorLeftMap x' yb yxc ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V x' yb) (homToOf lεc) ≫
          ePreComp (V := V) (homToOf ηb) xc := by
          rw [← Category.assoc (ePostComp _ _), vTensorLeftMap_ePostComp_map εc, Category.assoc]
      _ = vTensorLeftMap xy b xc ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' b).inv)
            (VMonoidalCategory.vTensorObj V xy xc) ≫
          ePreComp (V := V) (homToOf ηb) (VMonoidalCategory.vTensorObj V xy xc) ≫
          ePostComp (V := V) b (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' xc).hom) ≫
          ePostComp (V := V) b (homToOf lεc) := by
          rw [← Category.assoc (vTensorLeftMap y' _ _), hcomp2]; simp only [Category.assoc]
          rw [← ePreComp_ePostComp_assoc, ← ePreComp_ePostComp, ← ePreComp_ePostComp_assoc]
      _ = vTensorLeftMap (VMonoidalCategory.vUnit V) b xc ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
            (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) xc) ≫
          ePostComp (V := V) b (homToOf ηxcR) ≫
          ePostComp (V := V) b (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' xc).hom) ≫
          ePostComp (V := V) b (homToOf lεc) := by
          have hpre' :
              ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) x' y' b).inv)
                  (VMonoidalCategory.vTensorObj V xy xc) ≫
                ePreComp (V := V) (homToOf ηb) (VMonoidalCategory.vTensorObj V xy xc) =
              ePreComp (V := V) (homToOf ηbR) (VMonoidalCategory.vTensorObj V xy xc) ≫
                ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
                  (VMonoidalCategory.vTensorObj V xy xc) := by
            rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp]; congr 2
            have hu : ηb = (λ_ (ForgetEnrichment.of V b)).inv ≫
                (η_ x y ▷ ForgetEnrichment.of V b) ≫
                (α_ x y (ForgetEnrichment.of V b)).hom := hunit b
            change ηb ≫ (α_ x y (ForgetEnrichment.of V b)).inv = _
            rw [hu, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
          rw [reassoc_of% hpre', ← Category.assoc (vTensorLeftMap _ _ _),
            ← vTensorLeft_ePostComp_whiskerRight (η_ x y) b xc]
          simp only [Category.assoc]; rw [← ePreComp_ePostComp_assoc]
      _ = ePostComp (V := V) b (homToOf ((VMonoidalCategory.vLeftUnitor (V := V) xc).inv ≫
            ηxcR ≫ (VMonoidalCategory.vAssociator (V := V) x' y' xc).hom ≫ lεc)) := by
          rw [← Category.assoc (vTensorLeftMap _ _ _), hlu,
            ePostComp_homToOf_comp_assoc, ePostComp_homToOf_comp_assoc, ePostComp_homToOf_comp]
          simp only [Category.assoc]
      _ = 𝟙 _ := by
          have htri : (VMonoidalCategory.vLeftUnitor (V := V) xc).inv ≫ ηxcR ≫
              (VMonoidalCategory.vAssociator (V := V) x' y' xc).hom ≫ lεc =
              𝟙 (ForgetEnrichment.of V xc) := by
            change (λ_ (x ⊗ ForgetEnrichment.of V c)).inv ≫
                (η_ x y ▷ (x ⊗ ForgetEnrichment.of V c)) ≫
                (α_ x y (x ⊗ ForgetEnrichment.of V c)).hom ≫
                x ◁ adj.counit.app (ForgetEnrichment.of V c) = 𝟙 _
            rw [hcounit]
            have h := ExactPairing.evaluation_coevaluation x y
            calc (λ_ (x ⊗ ForgetEnrichment.of V c)).inv ≫
                  (η_ x y ▷ (x ⊗ ForgetEnrichment.of V c)) ≫
                  (α_ x y (x ⊗ ForgetEnrichment.of V c)).hom ≫
                  x ◁ ((α_ y x (ForgetEnrichment.of V c)).inv ≫
                    (ε_ x y ▷ ForgetEnrichment.of V c) ≫ (λ_ (ForgetEnrichment.of V c)).hom)
                = 𝟙 (x ⊗ ForgetEnrichment.of V c) ⊗≫
                    (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y) ▷ ForgetEnrichment.of V c ⊗≫
                    𝟙 (x ⊗ ForgetEnrichment.of V c) := by monoidal
              _ = 𝟙 (x ⊗ ForgetEnrichment.of V c) ⊗≫
                    ((λ_ x).hom ≫ (ρ_ x).inv) ▷ ForgetEnrichment.of V c ⊗≫
                    𝟙 (x ⊗ ForgetEnrichment.of V c) := by rw [h]
              _ = 𝟙 (x ⊗ ForgetEnrichment.of V c) := by monoidal
          rw [htri, ePostComp_homToOf_id]

/-- Example 6.7 (right-tensor Frobenius reciprocity): An exact pairing `(x, y)` in `C^V` induces a
`V`-adjunction `(- ⊗ x) ⊣_V (- ⊗ y)` on `C`. -/
noncomputable def vTensorRightVAdjOfExactPairing {x y : ForgetEnrichment V C}
    [ExactPairing x y] :
    VAdjunction (vTensorRight V (ForgetEnrichment.to V x))
      (vTensorRight V (ForgetEnrichment.to V y)) := by
  let x' := ForgetEnrichment.to V x
  let y' := ForgetEnrichment.to V y
  let adj0 : tensorRight x ⊣ tensorRight y :=
    Adjunction.mkOfUnitCounit
      { unit :=
          { app := fun b => (ρ_ b).inv ≫ (b ◁ η_ x y) ≫ (α_ b x y).inv
            naturality := fun b₁ b₂ f => by
              change f ≫ (ρ_ b₂).inv ≫ (b₂ ◁ η_ x y) ≫ (α_ b₂ x y).inv =
                ((ρ_ b₁).inv ≫ (b₁ ◁ η_ x y) ≫ (α_ b₁ x y).inv) ≫ (f ▷ x) ▷ y
              rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
                associator_inv_naturality_left]
              simp only [Category.assoc] }
        counit :=
          { app := fun c => (α_ c y x).hom ≫ (c ◁ ε_ x y) ≫ (ρ_ c).hom
            naturality := fun c₁ c₂ f => by
              change ((f ▷ y) ▷ x) ≫ (α_ c₂ y x).hom ≫ (c₂ ◁ ε_ x y) ≫ (ρ_ c₂).hom =
                ((α_ c₁ y x).hom ≫ (c₁ ◁ ε_ x y) ≫ (ρ_ c₁).hom) ≫ f
              rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
                rightUnitor_naturality]
              simp only [Category.assoc] }
        left_triangle := by
          ext b
          change ((ρ_ b).inv ≫ (b ◁ η_ x y) ≫ (α_ b x y).inv) ▷ x ≫ 𝟙 _ ≫
              (α_ (b ⊗ x) y x).hom ≫ ((b ⊗ x) ◁ ε_ x y) ≫ (ρ_ (b ⊗ x)).hom = 𝟙 (b ⊗ x)
          rw [Category.id_comp]
          have h := ExactPairing.evaluation_coevaluation x y
          calc ((ρ_ b).inv ≫ (b ◁ η_ x y) ≫ (α_ b x y).inv) ▷ x ≫
                (α_ (b ⊗ x) y x).hom ≫ ((b ⊗ x) ◁ ε_ x y) ≫ (ρ_ (b ⊗ x)).hom
              = 𝟙 (b ⊗ x) ⊗≫ b ◁ (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y) ⊗≫
                  𝟙 (b ⊗ x) := by monoidal
            _ = 𝟙 (b ⊗ x) ⊗≫ b ◁ ((λ_ x).hom ≫ (ρ_ x).inv) ⊗≫ 𝟙 (b ⊗ x) := by rw [h]
            _ = 𝟙 (b ⊗ x) := by monoidal
        right_triangle := by
          ext c
          change ((ρ_ (c ⊗ y)).inv ≫ ((c ⊗ y) ◁ η_ x y) ≫ (α_ (c ⊗ y) x y).inv) ≫ 𝟙 _ ≫
              ((α_ c y x).hom ≫ (c ◁ ε_ x y) ≫ (ρ_ c).hom) ▷ y = 𝟙 (c ⊗ y)
          rw [Category.id_comp, Category.assoc, Category.assoc]
          have h := ExactPairing.coevaluation_evaluation x y
          calc (ρ_ (c ⊗ y)).inv ≫ ((c ⊗ y) ◁ η_ x y) ≫ (α_ (c ⊗ y) x y).inv ≫
                ((α_ c y x).hom ≫ (c ◁ ε_ x y) ≫ (ρ_ c).hom) ▷ y
              = 𝟙 (c ⊗ y) ⊗≫ c ◁ (y ◁ η_ x y ≫ (α_ y x y).inv ≫ ε_ x y ▷ y) ⊗≫
                  𝟙 (c ⊗ y) := by monoidal
            _ = 𝟙 (c ⊗ y) ⊗≫ c ◁ ((ρ_ y).hom ≫ (λ_ y).inv) ⊗≫ 𝟙 (c ⊗ y) := by rw [h]
            _ = 𝟙 (c ⊗ y) := by monoidal }
  let adj : (vTensorRight V x').forget ⊣ (vTensorRight V y').forget :=
    (adj0.ofNatIsoLeft (vTensorRightForgetIso x').symm).ofNatIsoRight
      (vTensorRightForgetIso y').symm
  have hunit : ∀ b : C,
      adj.unit.app (ForgetEnrichment.of V b) =
        (ρ_ (ForgetEnrichment.of V b)).inv ≫ (ForgetEnrichment.of V b ◁ η_ x y) ≫
          (α_ (ForgetEnrichment.of V b) x y).inv := fun b => by
    change (adj0.unit.app (ForgetEnrichment.of V b) ≫ (tensorRight y).map (𝟙 _)) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    change adj0.unit.app (ForgetEnrichment.of V b) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  have hcounit : ∀ c : C,
      adj.counit.app (ForgetEnrichment.of V c) =
        (α_ (ForgetEnrichment.of V c) y x).hom ≫ (ForgetEnrichment.of V c ◁ ε_ x y) ≫
          (ρ_ (ForgetEnrichment.of V c)).hom := fun c => by
    change (vTensorRight V x').forget.map
        (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c y'))) ≫ 𝟙 _ ≫ _ = _
    rw [vTensorRight_forget_map]
    change (𝟙 (ForgetEnrichment.of V c ⊗ y) ▷ x) ≫ 𝟙 _ ≫ _ = _
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  have hruNat : ∀ (u w : C),
      vTensorRightMap (VMonoidalCategory.vUnit V) u w ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V u (VMonoidalCategory.vUnit V))
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) w).hom) =
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) u).hom) w := by
    intro u w; dsimp only [vTensorRightMap, vTensorRight, homToOf]; simp only [Category.assoc]
    exact VMonoidalCategory.vRightUnitor_naturality (V := V) u w
  refine promoteToVAdjunction adj ?_ ?_
  · intro b c
    let bx := VMonoidalCategory.vTensorObj V b x'
    let cy := VMonoidalCategory.vTensorObj V c y'
    let bxy := VMonoidalCategory.vTensorObj V bx y'
    let yx := VMonoidalCategory.vTensorObj V y' x'
    let ηb : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V bxy :=
      adj.unit.app (ForgetEnrichment.of V b)
    let εc : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V cy x') ⟶
        ForgetEnrichment.of V c := adj.counit.app (ForgetEnrichment.of V c)
    let rηb : ForgetEnrichment.of V bx ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V bxy x') :=
      ηb ▷ ForgetEnrichment.of V x'
    let εcL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c yx) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c (VMonoidalCategory.vUnit V)) :=
      ForgetEnrichment.of V c ◁ ε_ x y
    let εbxL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V bx yx) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V bx (VMonoidalCategory.vUnit V)) :=
      ForgetEnrichment.of V bx ◁ ε_ x y
    change (vTensorRightMap y' bx c ≫ ePreComp (V := V) (homToOf ηb) cy) ≫
        (vTensorRightMap x' b cy ≫ ePostComp (V := V) bx (homToOf εc)) = 𝟙 _
    rw [Category.assoc]
    have hcomp1 : vTensorRightMap y' bx c ≫ vTensorRightMap x' bxy cy =
        vTensorRightMap yx bx c ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) bx y' x').hom)
            (VMonoidalCategory.vTensorObj V c yx) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bxy x')
            (homToOf (VMonoidalCategory.vAssociator (V := V) c y' x').inv) := by
      rw [← Category.assoc (vTensorRightMap _ _ _), ← vTensorRight_comp_vTensorRight bx c y' x',
        Category.assoc, Category.assoc, ePostComp_homToOf_comp, Iso.hom_inv_id,
        ePostComp_homToOf_id, Category.comp_id]
    have hpost1 :
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx)
            (homToOf (VMonoidalCategory.vAssociator (V := V) c y' x').inv) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx) (homToOf εc) =
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx) (homToOf εcL) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx)
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) c).hom) := by
      rw [ePostComp_homToOf_comp, ePostComp_homToOf_comp]; congr 2
      change (α_ (ForgetEnrichment.of V c) y x).inv ≫ adj.counit.app (ForgetEnrichment.of V c) = _
      rw [hcounit, Iso.inv_hom_id_assoc]; rfl
    calc vTensorRightMap y' bx c ≫ ePreComp (V := V) (homToOf ηb) cy ≫
          vTensorRightMap x' b cy ≫ ePostComp (V := V) bx (homToOf εc)
        = vTensorRightMap y' bx c ≫ vTensorRightMap x' bxy cy ≫
          ePreComp (V := V) (homToOf rηb) (VMonoidalCategory.vTensorObj V cy x') ≫
          ePostComp (V := V) bx (homToOf εc) := by
          rw [← Category.assoc (ePreComp _ _), vTensorRightMap_ePreComp_map ηb, Category.assoc]
      _ = vTensorRightMap yx bx c ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx)
            (homToOf (VMonoidalCategory.vAssociator (V := V) c y' x').inv) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx yx) (homToOf εc) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) bx y' x').hom) c ≫
          ePreComp (V := V) (homToOf rηb) c := by
          rw [← Category.assoc (vTensorRightMap y' _ _), hcomp1]; simp only [Category.assoc]
          rw [ePreComp_ePostComp_assoc, ePreComp_ePostComp, ← Category.assoc (ePreComp _ _),
            ePreComp_ePostComp]
          simp only [Category.assoc]
          rfl
      _ = vTensorRightMap (VMonoidalCategory.vUnit V) bx c ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx (VMonoidalCategory.vUnit V))
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) c).hom) ≫
          ePreComp (V := V) (homToOf εbxL) c ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) bx y' x').hom) c ≫
          ePreComp (V := V) (homToOf rηb) c := by
          rw [reassoc_of% hpost1, ← Category.assoc (vTensorRightMap _ _ _),
            vTensorRight_ePostComp_whiskerLeft (ε_ x y) bx c]
          simp only [Category.assoc]; rw [ePreComp_ePostComp_assoc]
      _ = ePreComp (V := V) (homToOf (rηb ≫
            (VMonoidalCategory.vAssociator (V := V) bx y' x').hom ≫ εbxL ≫
            (VMonoidalCategory.vRightUnitor (V := V) bx).hom)) c := by
          rw [← Category.assoc (vTensorRightMap _ _ _), hruNat bx c,
            ePreComp_homToOf_comp_assoc, ePreComp_homToOf_comp_assoc, ePreComp_homToOf_comp]
      _ = 𝟙 _ := by
          have htri : rηb ≫ (VMonoidalCategory.vAssociator (V := V) bx y' x').hom ≫ εbxL ≫
              (VMonoidalCategory.vRightUnitor (V := V) bx).hom = 𝟙 (ForgetEnrichment.of V bx) := by
            change adj.unit.app (ForgetEnrichment.of V b) ▷ x ≫
                (α_ (ForgetEnrichment.of V b ⊗ x) y x).hom ≫
                ((ForgetEnrichment.of V b ⊗ x) ◁ ε_ x y) ≫
                (ρ_ (ForgetEnrichment.of V b ⊗ x)).hom = 𝟙 _
            rw [hunit]
            have h := ExactPairing.evaluation_coevaluation x y
            calc ((ρ_ (ForgetEnrichment.of V b)).inv ≫ (ForgetEnrichment.of V b ◁ η_ x y) ≫
                    (α_ (ForgetEnrichment.of V b) x y).inv) ▷ x ≫
                  (α_ (ForgetEnrichment.of V b ⊗ x) y x).hom ≫
                  ((ForgetEnrichment.of V b ⊗ x) ◁ ε_ x y) ≫
                  (ρ_ (ForgetEnrichment.of V b ⊗ x)).hom
                = 𝟙 (ForgetEnrichment.of V b ⊗ x) ⊗≫
                    ForgetEnrichment.of V b ◁ (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y) ⊗≫
                    𝟙 (ForgetEnrichment.of V b ⊗ x) := by monoidal
              _ = 𝟙 (ForgetEnrichment.of V b ⊗ x) ⊗≫
                    ForgetEnrichment.of V b ◁ ((λ_ x).hom ≫ (ρ_ x).inv) ⊗≫
                    𝟙 (ForgetEnrichment.of V b ⊗ x) := by rw [h]
              _ = 𝟙 (ForgetEnrichment.of V b ⊗ x) := by monoidal
          rw [htri, ePreComp_homToOf_id]
  · intro b c
    let bx := VMonoidalCategory.vTensorObj V b x'
    let cy := VMonoidalCategory.vTensorObj V c y'
    let cyx := VMonoidalCategory.vTensorObj V cy x'
    let xy := VMonoidalCategory.vTensorObj V x' y'
    let ηb : ForgetEnrichment.of V b ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V bx y') :=
      adj.unit.app (ForgetEnrichment.of V b)
    let εc : ForgetEnrichment.of V cyx ⟶ ForgetEnrichment.of V c :=
      adj.counit.app (ForgetEnrichment.of V c)
    let rεc : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V cyx y') ⟶
        ForgetEnrichment.of V cy := εc ▷ ForgetEnrichment.of V y'
    let ηbL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V)) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b xy) :=
      ForgetEnrichment.of V b ◁ η_ x y
    let ηcyL : ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V cy (VMonoidalCategory.vUnit V)) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V cy xy) :=
      ForgetEnrichment.of V cy ◁ η_ x y
    change (vTensorRightMap x' b cy ≫ ePostComp (V := V) bx (homToOf εc)) ≫
        (vTensorRightMap y' bx c ≫ ePreComp (V := V) (homToOf ηb) cy) = 𝟙 _
    rw [Category.assoc]
    have hcomp2 : vTensorRightMap x' b cy ≫ vTensorRightMap y' bx cyx =
        vTensorRightMap xy b cy ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) b x' y').hom)
            (VMonoidalCategory.vTensorObj V cy xy) ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx y')
            (homToOf (VMonoidalCategory.vAssociator (V := V) cy x' y').inv) := by
      rw [← Category.assoc (vTensorRightMap _ _ _), ← vTensorRight_comp_vTensorRight b cy x' y',
        Category.assoc, Category.assoc, ePostComp_homToOf_comp, Iso.hom_inv_id,
        ePostComp_homToOf_id, Category.comp_id]
    have hru : vTensorRightMap (VMonoidalCategory.vUnit V) b cy ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
            (VMonoidalCategory.vTensorObj V cy (VMonoidalCategory.vUnit V)) =
        ePostComp (V := V) b (homToOf (VMonoidalCategory.vRightUnitor (V := V) cy).inv) := by
      calc vTensorRightMap (VMonoidalCategory.vUnit V) b cy ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
              (VMonoidalCategory.vTensorObj V cy (VMonoidalCategory.vUnit V))
          = vTensorRightMap (VMonoidalCategory.vUnit V) b cy ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V))
              (homToOf (VMonoidalCategory.vRightUnitor (V := V) cy).hom) ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V))
              (homToOf (VMonoidalCategory.vRightUnitor (V := V) cy).inv) ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
              (VMonoidalCategory.vTensorObj V cy (VMonoidalCategory.vUnit V)) := by
            rw [ePostComp_homToOf_comp_assoc, Iso.hom_inv_id, ePostComp_homToOf_id,
              Category.id_comp]
        _ = ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).hom) cy ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv) cy ≫
            ePostComp (V := V) b (homToOf (VMonoidalCategory.vRightUnitor (V := V) cy).inv) := by
            rw [← Category.assoc (vTensorRightMap _ _ _), hruNat b cy, ← ePreComp_ePostComp]
        _ = _ := by
            rw [← Category.assoc, ePreComp_homToOf_comp, Iso.inv_hom_id,
              ePreComp_homToOf_id, Category.id_comp]
    calc vTensorRightMap x' b cy ≫ ePostComp (V := V) bx (homToOf εc) ≫
          vTensorRightMap y' bx c ≫ ePreComp (V := V) (homToOf ηb) cy
        = vTensorRightMap x' b cy ≫ vTensorRightMap y' bx cyx ≫
          ePostComp (V := V) (VMonoidalCategory.vTensorObj V bx y') (homToOf rεc) ≫
          ePreComp (V := V) (homToOf ηb) cy := by
          rw [← Category.assoc (ePostComp _ _), vTensorRightMap_ePostComp_map εc, Category.assoc]
      _ = vTensorRightMap xy b cy ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) b x' y').hom)
            (VMonoidalCategory.vTensorObj V cy xy) ≫
          ePreComp (V := V) (homToOf ηb) (VMonoidalCategory.vTensorObj V cy xy) ≫
          ePostComp (V := V) b (homToOf (VMonoidalCategory.vAssociator (V := V) cy x' y').inv) ≫
          ePostComp (V := V) b (homToOf rεc) := by
          rw [← Category.assoc (vTensorRightMap x' _ _), hcomp2]; simp only [Category.assoc]
          rw [← ePreComp_ePostComp, ← ePreComp_ePostComp_assoc]
      _ = vTensorRightMap (VMonoidalCategory.vUnit V) b cy ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
            (VMonoidalCategory.vTensorObj V cy (VMonoidalCategory.vUnit V)) ≫
          ePostComp (V := V) b (homToOf ηcyL) ≫
          ePostComp (V := V) b (homToOf (VMonoidalCategory.vAssociator (V := V) cy x' y').inv) ≫
          ePostComp (V := V) b (homToOf rεc) := by
          have hpre' :
              ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) b x' y').hom)
                  (VMonoidalCategory.vTensorObj V cy xy) ≫
                ePreComp (V := V) (homToOf ηb) (VMonoidalCategory.vTensorObj V cy xy) =
              ePreComp (V := V) (homToOf ηbL) (VMonoidalCategory.vTensorObj V cy xy) ≫
                ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
                  (VMonoidalCategory.vTensorObj V cy xy) := by
            rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp]; congr 2
            have hu : ηb = (ρ_ (ForgetEnrichment.of V b)).inv ≫
                (ForgetEnrichment.of V b ◁ η_ x y) ≫
                (α_ (ForgetEnrichment.of V b) x y).inv := hunit b
            change ηb ≫ (α_ (ForgetEnrichment.of V b) x y).hom = _
            rw [hu, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
          rw [reassoc_of% hpre', ← Category.assoc (vTensorRightMap _ _ _),
            ← vTensorRight_ePostComp_whiskerLeft (η_ x y) b cy]
          simp only [Category.assoc]; rw [← ePreComp_ePostComp_assoc]
      _ = ePostComp (V := V) b (homToOf ((VMonoidalCategory.vRightUnitor (V := V) cy).inv ≫
            ηcyL ≫ (VMonoidalCategory.vAssociator (V := V) cy x' y').inv ≫ rεc)) := by
          rw [← Category.assoc (vTensorRightMap _ _ _), hru,
            ePostComp_homToOf_comp_assoc, ePostComp_homToOf_comp_assoc, ePostComp_homToOf_comp]
          simp only [Category.assoc]
      _ = 𝟙 _ := by
          have htri : (VMonoidalCategory.vRightUnitor (V := V) cy).inv ≫ ηcyL ≫
              (VMonoidalCategory.vAssociator (V := V) cy x' y').inv ≫ rεc =
              𝟙 (ForgetEnrichment.of V cy) := by
            change (ρ_ (ForgetEnrichment.of V c ⊗ y)).inv ≫
                ((ForgetEnrichment.of V c ⊗ y) ◁ η_ x y) ≫
                (α_ (ForgetEnrichment.of V c ⊗ y) x y).inv ≫
                adj.counit.app (ForgetEnrichment.of V c) ▷ y = 𝟙 _
            rw [hcounit]
            have h := ExactPairing.coevaluation_evaluation x y
            calc (ρ_ (ForgetEnrichment.of V c ⊗ y)).inv ≫
                  ((ForgetEnrichment.of V c ⊗ y) ◁ η_ x y) ≫
                  (α_ (ForgetEnrichment.of V c ⊗ y) x y).inv ≫
                  ((α_ (ForgetEnrichment.of V c) y x).hom ≫
                    (ForgetEnrichment.of V c ◁ ε_ x y) ≫ (ρ_ (ForgetEnrichment.of V c)).hom) ▷ y
                = 𝟙 (ForgetEnrichment.of V c ⊗ y) ⊗≫
                    ForgetEnrichment.of V c ◁ (y ◁ η_ x y ≫ (α_ y x y).inv ≫ ε_ x y ▷ y) ⊗≫
                    𝟙 (ForgetEnrichment.of V c ⊗ y) := by monoidal
              _ = 𝟙 (ForgetEnrichment.of V c ⊗ y) ⊗≫
                    ForgetEnrichment.of V c ◁ ((ρ_ y).hom ≫ (λ_ y).inv) ⊗≫
                    𝟙 (ForgetEnrichment.of V c ⊗ y) := by rw [h]
              _ = 𝟙 (ForgetEnrichment.of V c ⊗ y) := by monoidal
          rw [htri, ePostComp_homToOf_id]

/-- Example 6.7 (`ex:RigidIsClosed`): Every left-rigid `V`-monoidal category is closed. -/
theorem leftRigid_isClosedVMonoidal [LeftRigidCategory (ForgetEnrichment V C)] :
    IsClosedVMonoidal V C := fun a =>
  let a' := ForgetEnrichment.of V a
  ⟨vTensorLeft V (ForgetEnrichment.to V (ᘁa')),
    ⟨vTensorLeftVAdjOfExactPairing (x := ᘁa') (y := a')⟩⟩

/-- Example 6.7 (right-hand twin): Every right-rigid `V`-monoidal category is right-closed. -/
theorem rightRigid_isRightClosedVMonoidal [RightRigidCategory (ForgetEnrichment V C)] :
    IsRightClosedVMonoidal V C := fun a =>
  let a' := ForgetEnrichment.of V a
  ⟨vTensorRight V (ForgetEnrichment.to V (a'ᘁ)),
    ⟨vTensorRightVAdjOfExactPairing (x := a') (y := a'ᘁ)⟩⟩

/-- Example 6.7: Every rigid `V`-monoidal category is biclosed. -/
theorem rigid_isBiclosedVMonoidal [RigidCategory (ForgetEnrichment V C)] :
    IsBiclosedVMonoidal V C :=
  ⟨leftRigid_isClosedVMonoidal, rightRigid_isRightClosedVMonoidal⟩

/-! ### Lemma 6.8 (`lem:ClosedAdjoints`) -/

/-- Natural isomorphism `repFunctor V C a ≅ R.forget ⋙ repFunctor V C (vUnit V)` coming from a
`V`-adjunction `(vTensorLeft V a) ⊣_V R` and the right unitor `a ⊗ 1_C ≅ a`. -/
noncomputable def closedRepFunctorIso (a : C) {R : EnrichedFunctor V C C}
    (adj : VAdjunction (vTensorLeft V a) R) :
    repFunctor V C a ≅ R.forget ⋙ repFunctor V C (VMonoidalCategory.vUnit V) :=
  NatIso.ofComponents
    (fun b =>
      let b' := ForgetEnrichment.to V b
      let e1 : (a ⟶[V] b') ≅
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V] b') :=
        { hom := ePreComp (V := V)
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).hom) b'
          inv := ePreComp (V := V)
            (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv) b'
          hom_inv_id := by
            rw [ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id]
          inv_hom_id := by
            rw [ePreComp_homToOf_comp, Iso.hom_inv_id, ePreComp_homToOf_id] }
      let e2 : (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V] b') ≅
          (VMonoidalCategory.vUnit V ⟶[V] R.obj b') :=
        adj.homIso (VMonoidalCategory.vUnit V) b'
      e1 ≪≫ e2)
    (fun {b₁ b₂} f => by
      let b₁' := ForgetEnrichment.to V b₁
      let b₂' := ForgetEnrichment.to V b₂
      let e2 : ∀ c : C,
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V] c) ⟶
            (VMonoidalCategory.vUnit V ⟶[V] R.obj c) :=
        fun c => (adj.homIso (VMonoidalCategory.vUnit V) c).hom
      change ePostComp (V := V) a (ForgetEnrichment.homTo V f) ≫
          (ePreComp (V := V)
            (ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor (V := V) a).hom) b₂' ≫
            e2 b₂') =
        (ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor (V := V) a).hom) b₁' ≫
          e2 b₁') ≫
          ePostComp (V := V) (VMonoidalCategory.vUnit V) (ForgetEnrichment.homTo V (R.forget.map f))
      have h1 : ePostComp (V := V) a (ForgetEnrichment.homTo V f) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor (V := V) a).hom) b₂' =
          ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor (V := V) a).hom) b₁' ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))
              (ForgetEnrichment.homTo V f) :=
        (ePreComp_ePostComp _ _).symm
      have h2 : ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))
              (ForgetEnrichment.homTo V f) ≫ e2 b₂' =
          e2 b₁' ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V)
              (ForgetEnrichment.homTo V (R.forget.map f)) := by
        let g : 𝟙_ V ⟶ (b₁' ⟶[V] b₂') := ForgetEnrichment.homTo V f
        have hfg : ForgetEnrichment.homTo V (R.forget.map f) = g ≫ R.map b₁' b₂' :=
          homTo_enrichedFunctor_forget_map R f
        change ((ρ_ _).inv ≫ (_ ◁ g) ≫ eComp V ((vTensorLeft V a).obj (VMonoidalCategory.vUnit V))
            b₁' b₂') ≫ (adj.homIso (VMonoidalCategory.vUnit V) b₂').hom =
          (adj.homIso (VMonoidalCategory.vUnit V) b₁').hom ≫
            (ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo V (R.forget.map f)) ≫
              eComp V (VMonoidalCategory.vUnit V) (R.obj b₁') (R.obj b₂')
        rw [hfg, Category.assoc, Category.assoc, adj.naturality_right,
          rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
          ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc])

lemma closed_repFunctorIso_inv_app (a : C) {R : EnrichedFunctor V C C}
    (adj : VAdjunction (vTensorLeft V a) R) (b : ForgetEnrichment V C) :
    (closedRepFunctorIso a adj).inv.app b =
      (adj.homIso (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V b)).inv ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (ForgetEnrichment.to V b) := by
  rfl

/-- Lemma 6.8 (`lem:ClosedAdjoints`): If `C` is a closed `V`-monoidal category, then `C` is
oplax tensored if and only if `R_{1_C} : C^V ⥤ V` admits a left adjoint. -/
theorem closed_isOplaxTensored_iff (h : IsClosedVMonoidal V C) :
    IsOplaxTensored V C ↔ (repFunctor V C (VMonoidalCategory.vUnit V)).IsRightAdjoint := by
  constructor
  · intro hoplax
    exact hoplax (VMonoidalCategory.vUnit V)
  · rintro ⟨F, ⟨adj1⟩⟩ a
    rcases h a with ⟨R, ⟨adjA⟩⟩
    have hcomp : ((F ⋙ (vTensorLeft V a).forget) ⊣ (R.forget ⋙ repFunctor V C
        (VMonoidalCategory.vUnit V))) :=
      adj1.comp adjA.toForgetAdjunction
    exact ⟨F ⋙ (vTensorLeft V a).forget, ⟨hcomp.ofNatIsoRight (closedRepFunctorIso a adjA).symm⟩⟩

end ClosedVMonoidal

end Papers.arxiv_1809_09782

