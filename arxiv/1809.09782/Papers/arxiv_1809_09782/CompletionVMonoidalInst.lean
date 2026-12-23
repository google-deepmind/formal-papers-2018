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

public import Papers.arxiv_1809_09782.CompletionVMonoidalBase

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Completion for `V`-Monoidal Categories: Monoidal Structure and Inclusion (Section 8)

This file formalizes Definitions 8.1 and 8.2 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- **Definition 8.1** (`instVMonoidalCategoryCompletion`): for a `V`-monoidal category `C` over a
  braided closed monoidal category `V`, the completion `Completion V C` carries a canonical
  `V`-monoidal category structure with unit `1_C ◀ 1_V` and tensor `(a ◀ u) ⊗ (b ◀ v) = ab ◀ uv`.
- **Definition 8.2** (`inclusionVMonoidalFunctor`): the inclusion `I : C → C̄` (`a ↦ a ◀ 1_V`)
  extends to a `V`-monoidal functor.

Example 8.8, Definition 8.9, and Proposition 8.10 are in `CompletionVMonoidalClosed.lean`;
Theorem 8.3 (universal property), Lemma 8.4, Theorem 8.5 / Corollary 1.7, and Corollaries 8.6–8.7
are in `CompletionVMonoidal.lean`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD uE

public section

/-! ### Part 1: Definition 8.1 — `VMonoidalCategory` Instance on `Completion V C` -/

section CompletionVMonoidalInstance

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

private lemma completionVTensorHom_id (x y : Completion V C) :
    (λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eId V y) ≫ completionVTensorHom x x y y =
      eId V (Completion.mk (VMonoidalCategory.vTensorObj V x.obj y.obj) (x.act ⊗ y.act)) := by
  have h := completionVTensorHom_mkHom (V := V) (C := C)
    (𝟙 (ForgetEnrichment.of V x.obj)) (𝟙 (ForgetEnrichment.of V y.obj)) (𝟙 x.act) (𝟙 y.act)
  have hidC : (𝟙 (ForgetEnrichment.of V x.obj) ⊗ₘ 𝟙 (ForgetEnrichment.of V y.obj) :
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj y.obj) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj y.obj)) =
      𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj y.obj)) := by
    apply forgetEnrichment_hom_ext (V := V)
    -- Unfold `ForgetEnrichment.homTo` of `𝟙 ⊗ₘ 𝟙` in `ForgetEnrichment V C`.
    change (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V x.obj)) ⊗ₘ
        ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V y.obj))) ≫
      VMonoidalCategory.vTensorHom x.obj x.obj y.obj y.obj =
      ForgetEnrichment.homTo V
        (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj y.obj)))
    rw [ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id]
    exact VMonoidalCategory.vTensorHom_id x.obj y.obj
  have hidV : (𝟙 x.act ⊗ₘ 𝟙 y.act : x.act ⊗ y.act ⟶ x.act ⊗ y.act) = 𝟙 (x.act ⊗ y.act) := by
    rw [tensorHom_id, id_whiskerRight]
  rw [completionMkHom_id, completionMkHom_id, hidC, hidV] at h
  -- Refold `Completion.mk x.obj x.act` and `Completion.mk y.obj y.act` back to `x` and `y`.
  change (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V x)) ⊗ₘ
        ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V y))) ≫
      completionVTensorHom x x y y =
    ForgetEnrichment.homTo V
      (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj y.obj)))
        (𝟙 (x.act ⊗ y.act))) at h
  rw [completionMkHom_id, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id,
    ForgetEnrichment.homTo_id] at h
  exact h

private lemma completionVAssociator_naturality_lhs_disj (a₁ b₁ c₁ a₂ b₂ c₂ : C)
    (u₁ v₁ w₁ u₂ v₂ w₂ : V) :
    let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
    let H₁ := (ihom u₁).obj (A ⊗ u₂)
    let H₂ := (ihom v₁).obj (B ⊗ v₂)
    let H₃ := (ihom w₁).obj (D ⊗ w₂)
    let ev₁ : u₁ ⊗ H₁ ⟶ A ⊗ u₂ := (ihom.ev u₁).app (A ⊗ u₂)
    let ev₂ : v₁ ⊗ H₂ ⟶ B ⊗ v₂ := (ihom.ev v₁).app (B ⊗ v₂)
    let ev₃ : w₁ ⊗ H₃ ⟶ D ⊗ w₂ := (ihom.ev w₁).app (D ⊗ w₂)
    𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
    ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
    ((u₁ ⊗ v₁) ◁ H₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
    (u₁ ◁ (β_ v₁ H₁).hom) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
    (ev₁ ▷ v₁) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
    (((A ◁ (((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫ (α_ A B (u₂ ⊗ v₂)).inv ≫
      (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (u₂ ⊗ v₂))) ▷ (w₁ ⊗ H₃)) ⊗≫
    (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
      VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ◁ ev₃) ⊗≫
    ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ◁
      ((α_ (u₂ ⊗ v₂) D w₂).inv ≫
        (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
          ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫
        (α_ D (u₂ ⊗ v₂) w₂).hom)) ⊗≫
    ((VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a₁ b₁)
      (VMonoidalCategory.vTensorObj V a₂ b₂) c₁ c₂ ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom)) ⊗ₘ
      (α_ u₂ v₂ w₂).hom) =
    𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
    ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
    (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
    ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
    (A ◁ (β_ B u₂).inv ▷ v₂) ▷ (D ⊗ w₂) ⊗≫
    ((A ⊗ B) ◁ (u₂ ◁ (β_ D v₂).inv) ▷ w₂) ⊗≫
    ((A ⊗ B) ◁ ((β_ D u₂).inv ▷ v₂) ▷ w₂) ⊗≫
    (((VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ D) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a₁ b₁)
        (VMonoidalCategory.vTensorObj V a₂ b₂) c₁ c₂ ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom)) ⊗ₘ
      (α_ u₂ v₂ w₂).hom) := by
  dsimp only
  let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
  let H₁ := (ihom u₁).obj (A ⊗ u₂)
  let H₂ := (ihom v₁).obj (B ⊗ v₂)
  let H₃ := (ihom w₁).obj (D ⊗ w₂)
  let ev₁ : u₁ ⊗ H₁ ⟶ A ⊗ u₂ := (ihom.ev u₁).app (A ⊗ u₂)
  let ev₂ : v₁ ⊗ H₂ ⟶ B ⊗ v₂ := (ihom.ev v₁).app (B ⊗ v₂)
  let ev₃ : w₁ ⊗ H₃ ⟶ D ⊗ w₂ := (ihom.ev w₁).app (D ⊗ w₂)
  have hdisj1 :
      𝟙 (((u₁ ⊗ v₁) ⊗ (H₁ ⊗ (w₁ ⊗ H₂))) ⊗ H₃) ⊗≫
      ((u₁ ⊗ v₁) ◁ H₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
      (u₁ ◁ (β_ v₁ H₁).hom) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
      (ev₁ ▷ v₁) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
      𝟙 (((((A ⊗ u₂) ⊗ v₁) ⊗ H₂) ⊗ w₁) ⊗ H₃) =
      𝟙 (((u₁ ⊗ v₁) ⊗ (H₁ ⊗ (w₁ ⊗ H₂))) ⊗ H₃) ⊗≫
      (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
      (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
      (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
      𝟙 (((((A ⊗ u₂) ⊗ v₁) ⊗ H₂) ⊗ w₁) ⊗ H₃) := by
    calc _ = 𝟙 (((u₁ ⊗ v₁) ⊗ (H₁ ⊗ (w₁ ⊗ H₂))) ⊗ H₃) ⊗≫
            (((u₁ ⊗ (v₁ ⊗ H₁)) ◁ ((β_ w₁ H₂).hom ▷ H₃)) ≫
              ((((u₁ ◁ (β_ v₁ H₁).hom) ≫ (α_ u₁ H₁ v₁).inv ≫ (ev₁ ▷ v₁)) ▷
                ((H₂ ⊗ w₁) ⊗ H₃)))) ⊗≫
            𝟙 (((((A ⊗ u₂) ⊗ v₁) ⊗ H₂) ⊗ w₁) ⊗ H₃) := by monoidal
      _ = 𝟙 (((u₁ ⊗ v₁) ⊗ (H₁ ⊗ (w₁ ⊗ H₂))) ⊗ H₃) ⊗≫
            (((((u₁ ◁ (β_ v₁ H₁).hom) ≫ (α_ u₁ H₁ v₁).inv ≫ (ev₁ ▷ v₁)) ▷
                ((w₁ ⊗ H₂) ⊗ H₃))) ≫
              (((A ⊗ u₂) ⊗ v₁) ◁ ((β_ w₁ H₂).hom ▷ H₃))) ⊗≫
            𝟙 (((((A ⊗ u₂) ⊗ v₁) ⊗ H₂) ⊗ w₁) ⊗ H₃) := by rw [whisker_exchange]
      _ = _ := by monoidal
  have hdisj2 :
      𝟙 (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ⊗ (w₁ ⊗ H₃)) ⊗≫
      (((A ◁ (((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫ (α_ A B (u₂ ⊗ v₂)).inv ≫
        (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (u₂ ⊗ v₂))) ▷ (w₁ ⊗ H₃)) ⊗≫
      (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (u₂ ⊗ v₂)) ◁ ev₃) ⊗≫
      𝟙 (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (u₂ ⊗ v₂)) ⊗ (D ⊗ w₂)) =
      𝟙 (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ⊗ (w₁ ⊗ H₃)) ⊗≫
      (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃) ⊗≫
      (((A ◁ (((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫ (α_ A B (u₂ ⊗ v₂)).inv ≫
        (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (u₂ ⊗ v₂))) ▷ (D ⊗ w₂)) ⊗≫
      𝟙 (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (u₂ ⊗ v₂)) ⊗ (D ⊗ w₂)) := by
    let f := (A ◁ (((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫ (α_ A B (u₂ ⊗ v₂)).inv ≫
      (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (u₂ ⊗ v₂))
    calc _ = 𝟙 (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ⊗ (w₁ ⊗ H₃)) ⊗≫
            ((f ▷ (w₁ ⊗ H₃)) ≫
              (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
                VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ◁ ev₃)) ⊗≫
            𝟙 (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ⊗ (D ⊗ w₂)) := by monoidal
      _ = 𝟙 (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ⊗ (w₁ ⊗ H₃)) ⊗≫
            ((((A ⊗ ((u₂ ⊗ B) ⊗ v₂)) ◁ ev₃) ≫ (f ▷ (D ⊗ w₂)))) ⊗≫
            𝟙 (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ⊗ (D ⊗ w₂)) := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  have hdisj3 :
      𝟙 ((A ⊗ B) ⊗ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
      (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
      ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ◁
        ((α_ (u₂ ⊗ v₂) D w₂).inv ≫
          (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
            ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫
          (α_ D (u₂ ⊗ v₂) w₂).hom)) ⊗≫
      𝟙 ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂))) =
      𝟙 ((A ⊗ B) ⊗ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
      ((A ⊗ B) ◁ ((α_ (u₂ ⊗ v₂) D w₂).inv ≫
        (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
          ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫
        (α_ D (u₂ ⊗ v₂) w₂).hom)) ⊗≫
      (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂))) ⊗≫
      𝟙 ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂))) := by
    let g := (α_ (u₂ ⊗ v₂) D w₂).inv ≫
      (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
        ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫ (α_ D (u₂ ⊗ v₂) w₂).hom
    calc _ = 𝟙 ((A ⊗ B) ⊗ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
            ((VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ≫
              ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
                VMonoidalCategory.vTensorObj V a₂ b₂) ◁ g)) ⊗≫
            𝟙 ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂))) := by monoidal
      _ = 𝟙 ((A ⊗ B) ⊗ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
            (((A ⊗ B) ◁ g) ≫
              (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂)))) ⊗≫
            𝟙 ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂))) := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  calc _ = 𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
          (𝟙 (((u₁ ⊗ v₁) ⊗ (H₁ ⊗ (w₁ ⊗ H₂))) ⊗ H₃) ⊗≫
            ((u₁ ⊗ v₁) ◁ H₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
            (u₁ ◁ (β_ v₁ H₁).hom) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
            (ev₁ ▷ v₁) ▷ H₂ ▷ w₁ ▷ H₃ ⊗≫
            𝟙 (((((A ⊗ u₂) ⊗ v₁) ⊗ H₂) ⊗ w₁) ⊗ H₃)) ⊗≫
          (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
          (𝟙 (((A ⊗ u₂) ⊗ (B ⊗ v₂)) ⊗ (w₁ ⊗ H₃)) ⊗≫
            (((A ◁ (((β_ B u₂).inv ▷ v₂) ≫ (α_ B u₂ v₂).hom)) ≫ (α_ A B (u₂ ⊗ v₂)).inv ≫
              (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ (u₂ ⊗ v₂))) ▷ (w₁ ⊗ H₃)) ⊗≫
            (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ◁ ev₃) ⊗≫
            𝟙 (((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (u₂ ⊗ v₂)) ⊗ (D ⊗ w₂))) ⊗≫
          ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ◁
            ((α_ (u₂ ⊗ v₂) D w₂).inv ≫
              (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
                ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫
              (α_ D (u₂ ⊗ v₂) w₂).hom)) ⊗≫
          ((VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a₁ b₁)
            (VMonoidalCategory.vTensorObj V a₂ b₂) c₁ c₂ ≫
            ePostComp (V := V) _
              (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom)) ⊗ₘ
            (α_ u₂ v₂ w₂).hom) := by monoidal
    _ = 𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
          (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
          ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
          (A ◁ (β_ B u₂).inv ▷ v₂) ▷ (D ⊗ w₂) ⊗≫
          (𝟙 ((A ⊗ B) ⊗ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
            (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ ((u₂ ⊗ v₂) ⊗ (D ⊗ w₂))) ⊗≫
            ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ◁
              ((α_ (u₂ ⊗ v₂) D w₂).inv ≫
                (((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
                  ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) ▷ w₂) ≫
                (α_ D (u₂ ⊗ v₂) w₂).hom)) ⊗≫
            𝟙 ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V]
              VMonoidalCategory.vTensorObj V a₂ b₂) ⊗ (D ⊗ ((u₂ ⊗ v₂) ⊗ w₂)))) ⊗≫
          ((VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a₁ b₁)
            (VMonoidalCategory.vTensorObj V a₂ b₂) c₁ c₂ ≫
            ePostComp (V := V) _
              (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom)) ⊗ₘ
            (α_ u₂ v₂ w₂).hom) := by rw [hdisj1, hdisj2]; monoidal
    _ = _ := by
          rw [hdisj3, tensorHom_def _ (α_ u₂ v₂ w₂).hom, tensorHom_def _ (α_ u₂ v₂ w₂).hom]
          monoidal

private lemma completionVAssociator_naturality_lhs (x₁ y₁ z₁ x₂ y₂ z₂ : Completion V C) :
    let a₁ := x₁.obj; let b₁ := y₁.obj; let c₁ := z₁.obj
    let a₂ := x₂.obj; let b₂ := y₂.obj; let c₂ := z₂.obj
    let u₁ := x₁.act; let v₁ := y₁.act; let w₁ := z₁.act
    let u₂ := x₂.act; let v₂ := y₂.act; let w₂ := z₂.act
    let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
    let H₁ := (ihom u₁).obj (A ⊗ u₂)
    let H₂ := (ihom v₁).obj (B ⊗ v₂)
    let H₃ := (ihom w₁).obj (D ⊗ w₂)
    let ev₁ : u₁ ⊗ H₁ ⟶ A ⊗ u₂ := (ihom.ev u₁).app (A ⊗ u₂)
    let ev₂ : v₁ ⊗ H₂ ⟶ B ⊗ v₂ := (ihom.ev v₁).app (B ⊗ v₂)
    let ev₃ : w₁ ⊗ H₃ ⟶ D ⊗ w₂ := (ihom.ev w₁).app (D ⊗ w₂)
    uncurry (A := (u₁ ⊗ v₁) ⊗ w₁)
      ((completionVTensorHom x₁ x₂ y₁ y₂ ▷ H₃) ≫
        completionVTensorHom
          (Completion.mk (VMonoidalCategory.vTensorObj V a₁ b₁) (u₁ ⊗ v₁))
          (Completion.mk (VMonoidalCategory.vTensorObj V a₂ b₂) (u₂ ⊗ v₂)) z₁ z₂ ≫
        ePostComp (V := V) _
          (ForgetEnrichment.homTo V
            (completionMkIso (VMonoidalCategory.vAssociator a₂ b₂ c₂) (α_ u₂ v₂ w₂)).hom)) =
    𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
    ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
    (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
    ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
    (A ◁ (β_ B u₂).inv ▷ v₂) ▷ (D ⊗ w₂) ⊗≫
    ((A ⊗ B) ◁ (u₂ ◁ (β_ D v₂).inv) ▷ w₂) ⊗≫
    ((A ⊗ B) ◁ ((β_ D u₂).inv ▷ v₂) ▷ w₂) ⊗≫
    (((VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ▷ D) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a₁ b₁)
        (VMonoidalCategory.vTensorObj V a₂ b₂) c₁ c₂ ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom)) ⊗ₘ
      (α_ u₂ v₂ w₂).hom) := by
  dsimp only
  let a₁ := x₁.obj; let b₁ := y₁.obj; let c₁ := z₁.obj
  let a₂ := x₂.obj; let b₂ := y₂.obj; let c₂ := z₂.obj
  let u₁ := x₁.act; let v₁ := y₁.act; let w₁ := z₁.act
  let u₂ := x₂.act; let v₂ := y₂.act; let w₂ := z₂.act
  let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
  let H₁ := (ihom u₁).obj (A ⊗ u₂)
  let H₂ := (ihom v₁).obj (B ⊗ v₂)
  let H₃ := (ihom w₁).obj (D ⊗ w₂)
  dsimp only [completionMkIso]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_ePostComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let t12 : H₁ ⊗ H₂ ⟶ (ihom (u₁ ⊗ v₁)).obj
      ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
        (u₂ ⊗ v₂)) := completionVTensorHom x₁ x₂ y₁ y₂
  let t123 : (ihom (u₁ ⊗ v₁)).obj
        ((VMonoidalCategory.vTensorObj V a₁ b₁ ⟶[V] VMonoidalCategory.vTensorObj V a₂ b₂) ⊗
          (u₂ ⊗ v₂)) ⊗ H₃ ⟶
      (ihom ((u₁ ⊗ v₁) ⊗ w₁)).obj
        ((VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b₁) c₁ ⟶[V]
          VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₂ b₂) c₂) ⊗
          ((u₂ ⊗ v₂) ⊗ w₂)) :=
    completionVTensorHom
      (Completion.mk (VMonoidalCategory.vTensorObj V a₁ b₁) (u₁ ⊗ v₁))
      (Completion.mk (VMonoidalCategory.vTensorObj V a₂ b₂) (u₂ ⊗ v₂)) z₁ z₂
  let a2h : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₂ b₂) c₂ ⟶[V]
        VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b₂ c₂)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₂ b₂ c₂).hom
  -- Introduce local abbreviations `t12`, `t123`, `a2h` on the LHS.
  change (((u₁ ⊗ v₁) ⊗ w₁) ◁ (t12 ▷ H₃)) ≫
      (((u₁ ⊗ v₁) ⊗ w₁) ◁ t123) ≫
      (ihom.ev ((u₁ ⊗ v₁) ⊗ w₁)).app _ ≫
      (ePostComp (V := V)
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b₁) c₁)
        a2h ⊗ₘ (α_ u₂ v₂ w₂).hom) = _
  have h1 : (((u₁ ⊗ v₁) ⊗ w₁) ◁ (t12 ▷ H₃)) ≫
        (α_ ((u₁ ⊗ v₁) ⊗ w₁) _ H₃).inv ≫
        (((α_ (u₁ ⊗ v₁) w₁ _).hom ≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ _).hom) ≫
          (α_ (u₁ ⊗ v₁) _ w₁).inv ≫
          ((ihom.ev (u₁ ⊗ v₁)).app _ ▷ w₁)) ▷ H₃) =
      (α_ ((u₁ ⊗ v₁) ⊗ w₁) (H₁ ⊗ H₂) H₃).inv ≫
        (((α_ (u₁ ⊗ v₁) w₁ (H₁ ⊗ H₂)).hom ≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ (H₁ ⊗ H₂)).hom) ≫
          (α_ (u₁ ⊗ v₁) (H₁ ⊗ H₂) w₁).inv ≫
          (uncurry (A := u₁ ⊗ v₁) t12 ▷ w₁)) ▷ H₃) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      braiding_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← uncurry_eq]
  rw [← Category.assoc (((u₁ ⊗ v₁) ⊗ w₁) ◁ t123),
    ← uncurry_eq (A := (u₁ ⊗ v₁) ⊗ w₁) (g := t123)]
  have ht123 : uncurry (A := (u₁ ⊗ v₁) ⊗ w₁) t123 =
      uncurry (A := (u₁ ⊗ v₁) ⊗ w₁) (completionVTensorHom
        (Completion.mk (VMonoidalCategory.vTensorObj V a₁ b₁) (u₁ ⊗ v₁))
        (Completion.mk (VMonoidalCategory.vTensorObj V a₂ b₂) (u₂ ⊗ v₂)) z₁ z₂) := rfl
  rw [ht123, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  simp only [Category.assoc]
  rw [reassoc_of% h1]
  have ht12 : uncurry (A := u₁ ⊗ v₁) t12 =
      uncurry (A := u₁ ⊗ v₁) (completionVTensorHom x₁ x₂ y₁ y₂) := rfl
  rw [ht12, uncurry_completionVTensorHom, BraidedCategory.braiding_tensor_right_hom w₁ H₁ H₂]
  have hbr_inv : (β_ D (u₂ ⊗ v₂)).inv =
      (α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
      ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom := by
    have h : (β_ D (u₂ ⊗ v₂)).hom ≫
        ((α_ u₂ v₂ D).hom ≫ (u₂ ◁ (β_ D v₂).inv) ≫ (α_ u₂ D v₂).inv ≫
          ((β_ D u₂).inv ▷ v₂) ≫ (α_ D u₂ v₂).hom) = 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
    rw [← Category.comp_id (β_ D (u₂ ⊗ v₂)).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [hbr_inv]
  refine Eq.trans ?_ (completionVAssociator_naturality_lhs_disj a₁ b₁ c₁ a₂ b₂ c₂ u₁ v₁ w₁ u₂ v₂ w₂)
  rw [tensorHom_def _ (α_ u₂ v₂ w₂).hom]
  monoidal

private lemma completionVAssociator_naturality_rhs (x₁ y₁ z₁ x₂ y₂ z₂ : Completion V C) :
    let a₁ := x₁.obj; let b₁ := y₁.obj; let c₁ := z₁.obj
    let a₂ := x₂.obj; let b₂ := y₂.obj; let c₂ := z₂.obj
    let u₁ := x₁.act; let v₁ := y₁.act; let w₁ := z₁.act
    let u₂ := x₂.act; let v₂ := y₂.act; let w₂ := z₂.act
    let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
    let H₁ := (ihom u₁).obj (A ⊗ u₂)
    let H₂ := (ihom v₁).obj (B ⊗ v₂)
    let H₃ := (ihom w₁).obj (D ⊗ w₂)
    let ev₁ : u₁ ⊗ H₁ ⟶ A ⊗ u₂ := (ihom.ev u₁).app (A ⊗ u₂)
    let ev₂ : v₁ ⊗ H₂ ⟶ B ⊗ v₂ := (ihom.ev v₁).app (B ⊗ v₂)
    let ev₃ : w₁ ⊗ H₃ ⟶ D ⊗ w₂ := (ihom.ev w₁).app (D ⊗ w₂)
    uncurry (A := (u₁ ⊗ v₁) ⊗ w₁)
      ((α_ H₁ H₂ H₃).hom ≫ (H₁ ◁ completionVTensorHom y₁ y₂ z₁ z₂) ≫
        completionVTensorHom x₁ x₂
          (Completion.mk (VMonoidalCategory.vTensorObj V b₁ c₁) (v₁ ⊗ w₁))
          (Completion.mk (VMonoidalCategory.vTensorObj V b₂ c₂) (v₂ ⊗ w₂)) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkIso (VMonoidalCategory.vAssociator a₁ b₁ c₁) (α_ u₁ v₁ w₁)).hom) _) =
    𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
    ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
    (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
    (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
    ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
    (A ◁ (β_ B u₂).inv ▷ v₂) ▷ (D ⊗ w₂) ⊗≫
    ((A ⊗ B) ◁ (u₂ ◁ (β_ D v₂).inv) ▷ w₂) ⊗≫
    ((A ⊗ B) ◁ ((β_ D u₂).inv ▷ v₂) ▷ w₂) ⊗≫
    (((α_ A B D).hom ≫ (A ◁ VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂) ≫
      VMonoidalCategory.vTensorHom a₁ a₂ (VMonoidalCategory.vTensorObj V b₁ c₁)
        (VMonoidalCategory.vTensorObj V b₂ c₂) ≫
      ePreComp (V := V)
        (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₁ b₁ c₁).hom) _) ⊗ₘ
      (α_ u₂ v₂ w₂).hom) := by
  dsimp only
  let a₁ := x₁.obj; let b₁ := y₁.obj; let c₁ := z₁.obj
  let a₂ := x₂.obj; let b₂ := y₂.obj; let c₂ := z₂.obj
  let u₁ := x₁.act; let v₁ := y₁.act; let w₁ := z₁.act
  let u₂ := x₂.act; let v₂ := y₂.act; let w₂ := z₂.act
  let A := a₁ ⟶[V] a₂; let B := b₁ ⟶[V] b₂; let D := c₁ ⟶[V] c₂
  let H₁ := (ihom u₁).obj (A ⊗ u₂)
  let H₂ := (ihom v₁).obj (B ⊗ v₂)
  let H₃ := (ihom w₁).obj (D ⊗ w₂)
  let ev₁ : u₁ ⊗ H₁ ⟶ A ⊗ u₂ := (ihom.ev u₁).app (A ⊗ u₂)
  let ev₂ : v₁ ⊗ H₂ ⟶ B ⊗ v₂ := (ihom.ev v₁).app (B ⊗ v₂)
  let ev₃ : w₁ ⊗ H₃ ⟶ D ⊗ w₂ := (ihom.ev w₁).app (D ⊗ w₂)
  dsimp only [completionMkIso]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_ePreComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let t23 : H₂ ⊗ H₃ ⟶ (ihom (v₁ ⊗ w₁)).obj
      ((VMonoidalCategory.vTensorObj V b₁ c₁ ⟶[V] VMonoidalCategory.vTensorObj V b₂ c₂) ⊗
        (v₂ ⊗ w₂)) := completionVTensorHom y₁ y₂ z₁ z₂
  let t123 : H₁ ⊗ (ihom (v₁ ⊗ w₁)).obj
        ((VMonoidalCategory.vTensorObj V b₁ c₁ ⟶[V] VMonoidalCategory.vTensorObj V b₂ c₂) ⊗
          (v₂ ⊗ w₂)) ⟶
      (ihom (u₁ ⊗ (v₁ ⊗ w₁))).obj
        ((VMonoidalCategory.vTensorObj V a₁ (VMonoidalCategory.vTensorObj V b₁ c₁) ⟶[V]
          VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b₂ c₂)) ⊗
          (u₂ ⊗ (v₂ ⊗ w₂))) :=
    completionVTensorHom x₁ x₂
      (Completion.mk (VMonoidalCategory.vTensorObj V b₁ c₁) (v₁ ⊗ w₁))
      (Completion.mk (VMonoidalCategory.vTensorObj V b₂ c₂) (v₂ ⊗ w₂))
  let a1h : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a₁ b₁) c₁ ⟶[V]
        VMonoidalCategory.vTensorObj V a₁ (VMonoidalCategory.vTensorObj V b₁ c₁)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₁ b₁ c₁).hom
  -- Introduce local abbreviations `t23`, `t123`, `a1h` on the LHS.
  change (((u₁ ⊗ v₁) ⊗ w₁) ◁ (α_ H₁ H₂ H₃).hom) ≫
      (((u₁ ⊗ v₁) ⊗ w₁) ◁ (H₁ ◁ t23)) ≫
      (((u₁ ⊗ v₁) ⊗ w₁) ◁ t123) ≫
      ((α_ u₁ v₁ w₁).hom ▷ _) ≫ (ihom.ev (u₁ ⊗ (v₁ ⊗ w₁))).app _ ≫
      (ePreComp (V := V) a1h
        (VMonoidalCategory.vTensorObj V a₂ (VMonoidalCategory.vTensorObj V b₂ c₂)) ▷
        (u₂ ⊗ (v₂ ⊗ w₂))) = _
  have h1 : (((u₁ ⊗ v₁) ⊗ w₁) ◁ (α_ H₁ H₂ H₃).hom) ≫
        (((u₁ ⊗ v₁) ⊗ w₁) ◁ (H₁ ◁ t23)) ≫
        (((u₁ ⊗ v₁) ⊗ w₁) ◁ t123) ≫
        ((α_ u₁ v₁ w₁).hom ▷ _) ≫ (ihom.ev (u₁ ⊗ (v₁ ⊗ w₁))).app _ =
      ((α_ u₁ v₁ w₁).hom ▷ ((H₁ ⊗ H₂) ⊗ H₃)) ≫
        ((u₁ ⊗ (v₁ ⊗ w₁)) ◁ (α_ H₁ H₂ H₃).hom) ≫
        ((u₁ ⊗ (v₁ ⊗ w₁)) ◁ (H₁ ◁ t23)) ≫
        uncurry (A := u₁ ⊗ (v₁ ⊗ w₁)) t123 := by
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      whisker_exchange_assoc (α_ u₁ v₁ w₁).hom, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc, ← uncurry_eq]
  rw [reassoc_of% h1]
  have ht123 : uncurry (A := u₁ ⊗ (v₁ ⊗ w₁)) t123 =
      uncurry (A := u₁ ⊗ (v₁ ⊗ w₁)) (completionVTensorHom x₁ x₂
        (Completion.mk (VMonoidalCategory.vTensorObj V b₁ c₁) (v₁ ⊗ w₁))
        (Completion.mk (VMonoidalCategory.vTensorObj V b₂ c₂) (v₂ ⊗ w₂))) := rfl
  rw [ht123, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  simp only [Category.assoc]
  have h2 : ((u₁ ⊗ (v₁ ⊗ w₁)) ◁ (H₁ ◁ t23)) ≫
        (α_ (u₁ ⊗ (v₁ ⊗ w₁)) H₁ _).inv ≫
        (((α_ u₁ (v₁ ⊗ w₁) H₁).hom ≫ (u₁ ◁ (β_ (v₁ ⊗ w₁) H₁).hom) ≫
          (α_ u₁ H₁ (v₁ ⊗ w₁)).inv ≫ (ev₁ ▷ (v₁ ⊗ w₁))) ▷ _) ≫
        (α_ (A ⊗ u₂) (v₁ ⊗ w₁) _).hom ≫
        ((A ⊗ u₂) ◁ (ihom.ev (v₁ ⊗ w₁)).app _) =
      (α_ (u₁ ⊗ (v₁ ⊗ w₁)) H₁ (H₂ ⊗ H₃)).inv ≫
        (((α_ u₁ (v₁ ⊗ w₁) H₁).hom ≫ (u₁ ◁ (β_ (v₁ ⊗ w₁) H₁).hom) ≫
          (α_ u₁ H₁ (v₁ ⊗ w₁)).inv ≫ (ev₁ ▷ (v₁ ⊗ w₁))) ▷ (H₂ ⊗ H₃)) ≫
        (α_ (A ⊗ u₂) (v₁ ⊗ w₁) (H₂ ⊗ H₃)).hom ≫
        ((A ⊗ u₂) ◁ uncurry (A := v₁ ⊗ w₁) t23) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq]
  rw [reassoc_of% h2]
  have ht23 : uncurry (A := v₁ ⊗ w₁) t23 =
      uncurry (A := v₁ ⊗ w₁) (completionVTensorHom y₁ y₂ z₁ z₂) := rfl
  rw [ht23, uncurry_completionVTensorHom, BraidedCategory.braiding_tensor_left_hom v₁ w₁ H₁]
  have hbn : (u₂ ◁ VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂) ≫
        (β_ (VMonoidalCategory.vTensorObj V b₁ c₁ ⟶[V]
          VMonoidalCategory.vTensorObj V b₂ c₂) u₂).inv =
      (β_ (B ⊗ D) u₂).inv ≫ (VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂ ▷ u₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← tensorHom_id, braiding_naturality,
      id_tensorHom, Iso.inv_hom_id_assoc]
  have hbr_BD : (β_ (B ⊗ D) u₂).inv =
      (α_ u₂ B D).inv ≫ ((β_ B u₂).inv ▷ D) ≫ (α_ B u₂ D).hom ≫
      (B ◁ (β_ D u₂).inv) ≫ (α_ B D u₂).inv := by
    have h : (β_ (B ⊗ D) u₂).hom ≫
        ((α_ u₂ B D).inv ≫ ((β_ B u₂).inv ▷ D) ≫ (α_ B u₂ D).hom ≫
          (B ◁ (β_ D u₂).inv) ≫ (α_ B D u₂).inv) = 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← Category.comp_id (β_ (B ⊗ D) u₂).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hpush :
      (u₂ ◁ (VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂ ▷ (v₂ ⊗ w₂))) ≫
        (α_ u₂ _ (v₂ ⊗ w₂)).inv ≫
        ((β_ _ u₂).inv ▷ (v₂ ⊗ w₂)) ≫ (α_ _ u₂ (v₂ ⊗ w₂)).hom =
      (α_ u₂ (B ⊗ D) (v₂ ⊗ w₂)).inv ≫ ((β_ (B ⊗ D) u₂).inv ▷ (v₂ ⊗ w₂)) ≫
        ((VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂ ▷ u₂) ▷ (v₂ ⊗ w₂)) ≫
        (α_ _ u₂ (v₂ ⊗ w₂)).hom := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hbn,
      comp_whiskerRight_assoc]
  have hcomm_u :
      𝟙 (A ⊗ ((u₂ ⊗ B) ⊗ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
      (A ◁ ((u₂ ⊗ B) ◁ ((β_ D v₂).inv ▷ w₂))) ⊗≫
      (A ◁ (((β_ B u₂).inv ▷ (D ⊗ (v₂ ⊗ w₂))))) ⊗≫
      𝟙 (A ⊗ ((B ⊗ u₂) ⊗ (D ⊗ (v₂ ⊗ w₂)))) =
      𝟙 (A ⊗ ((u₂ ⊗ B) ⊗ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
      (A ◁ ((β_ B u₂).inv ▷ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
      (A ◁ ((B ⊗ u₂) ◁ ((β_ D v₂).inv ▷ w₂))) ⊗≫
      𝟙 (A ⊗ ((B ⊗ u₂) ⊗ (D ⊗ (v₂ ⊗ w₂)))) := by
    let g : (v₂ ⊗ D) ⊗ w₂ ⟶ D ⊗ (v₂ ⊗ w₂) := ((β_ D v₂).inv ▷ w₂) ≫ (α_ D v₂ w₂).hom
    calc _ = 𝟙 (A ⊗ ((u₂ ⊗ B) ⊗ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
            (A ◁ (((u₂ ⊗ B) ◁ g) ≫ ((β_ B u₂).inv ▷ (D ⊗ (v₂ ⊗ w₂))))) ⊗≫
            𝟙 (A ⊗ ((B ⊗ u₂) ⊗ (D ⊗ (v₂ ⊗ w₂)))) := by dsimp only [g]; monoidal
      _ = 𝟙 (A ⊗ ((u₂ ⊗ B) ⊗ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
            (A ◁ (((β_ B u₂).inv ▷ ((v₂ ⊗ D) ⊗ w₂)) ≫ ((B ⊗ u₂) ◁ g))) ⊗≫
            𝟙 (A ⊗ ((B ⊗ u₂) ⊗ (D ⊗ (v₂ ⊗ w₂)))) := by rw [whisker_exchange]
      _ = _ := by dsimp only [g]; monoidal
  calc _ = 𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
          (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
          ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
          ((A ⊗ u₂) ◁ (B ◁ ((α_ v₂ D w₂).inv ≫ ((β_ D v₂).inv ▷ w₂) ≫
            (α_ D v₂ w₂).hom))) ⊗≫
          (A ◁ (u₂ ◁ (VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂ ▷ (v₂ ⊗ w₂)) ≫
            (α_ u₂ _ (v₂ ⊗ w₂)).inv ≫ ((β_ _ u₂).inv ▷ (v₂ ⊗ w₂)) ≫
            (α_ _ u₂ (v₂ ⊗ w₂)).hom)) ⊗≫
          ((VMonoidalCategory.vTensorHom a₁ a₂ (VMonoidalCategory.vTensorObj V b₁ c₁)
            (VMonoidalCategory.vTensorObj V b₂ c₂) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₁ b₁ c₁).hom) _) ▷
            (u₂ ⊗ (v₂ ⊗ w₂))) := by monoidal
    _ = 𝟙 (((u₁ ⊗ v₁) ⊗ w₁) ⊗ ((H₁ ⊗ H₂) ⊗ H₃)) ⊗≫
          ((u₁ ⊗ v₁) ◁ (β_ w₁ H₁).hom) ▷ H₂ ▷ H₃ ⊗≫
          (u₁ ◁ (β_ v₁ H₁).hom) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (ev₁ ▷ v₁) ▷ w₁ ▷ H₂ ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (v₁ ◁ (β_ w₁ H₂).hom) ▷ H₃ ⊗≫
          (A ⊗ u₂) ◁ (ev₂ ▷ w₁) ▷ H₃ ⊗≫
          ((A ⊗ u₂) ⊗ (B ⊗ v₂)) ◁ ev₃ ⊗≫
          (𝟙 (A ⊗ ((u₂ ⊗ B) ⊗ ((v₂ ⊗ D) ⊗ w₂))) ⊗≫
            (A ◁ ((u₂ ⊗ B) ◁ ((β_ D v₂).inv ▷ w₂))) ⊗≫
            (A ◁ ((β_ B u₂).inv ▷ (D ⊗ (v₂ ⊗ w₂)))) ⊗≫
            𝟙 (A ⊗ ((B ⊗ u₂) ⊗ (D ⊗ (v₂ ⊗ w₂))))) ⊗≫
          ((A ⊗ B) ◁ ((β_ D u₂).inv ▷ v₂) ▷ w₂) ⊗≫
          (((A ◁ VMonoidalCategory.vTensorHom b₁ b₂ c₁ c₂) ≫
            VMonoidalCategory.vTensorHom a₁ a₂ (VMonoidalCategory.vTensorObj V b₁ c₁)
              (VMonoidalCategory.vTensorObj V b₂ c₂) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a₁ b₁ c₁).hom) _) ▷
            (u₂ ⊗ (v₂ ⊗ w₂))) := by rw [hpush, hbr_BD]; monoidal
    _ = _ := by
          rw [hcomm_u, tensorHom_def _ (α_ u₂ v₂ w₂).hom]
          monoidal

private lemma completionVAssociator_naturality (x₁ y₁ z₁ x₂ y₂ z₂ : Completion V C) :
    (completionVTensorHom x₁ x₂ y₁ y₂ ▷ (z₁ ⟶[V] z₂)) ≫
      completionVTensorHom
        (Completion.mk (VMonoidalCategory.vTensorObj V x₁.obj y₁.obj) (x₁.act ⊗ y₁.act))
        (Completion.mk (VMonoidalCategory.vTensorObj V x₂.obj y₂.obj) (x₂.act ⊗ y₂.act)) z₁ z₂ ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vAssociator x₂.obj y₂.obj z₂.obj)
            (α_ x₂.act y₂.act z₂.act)).hom) =
    (α_ (x₁ ⟶[V] x₂) (y₁ ⟶[V] y₂) (z₁ ⟶[V] z₂)).hom ≫
      ((x₁ ⟶[V] x₂) ◁ completionVTensorHom y₁ y₂ z₁ z₂) ≫
      completionVTensorHom x₁ x₂
        (Completion.mk (VMonoidalCategory.vTensorObj V y₁.obj z₁.obj) (y₁.act ⊗ z₁.act))
        (Completion.mk (VMonoidalCategory.vTensorObj V y₂.obj z₂.obj) (y₂.act ⊗ z₂.act)) ≫
      ePreComp (V := V)
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vAssociator x₁.obj y₁.obj z₁.obj)
            (α_ x₁.act y₁.act z₁.act)).hom) _ := by
  apply uncurry_injective (A := (x₁.act ⊗ y₁.act) ⊗ z₁.act)
  refine (completionVAssociator_naturality_lhs x₁ y₁ z₁ x₂ y₂ z₂).trans ?_
  rw [VMonoidalCategory.vAssociator_naturality (V := V) x₁.obj y₁.obj z₁.obj x₂.obj y₂.obj z₂.obj]
  exact (completionVAssociator_naturality_rhs x₁ y₁ z₁ x₂ y₂ z₂).symm

private lemma completionVLeftUnitor_naturality (x y : Completion V C) :
    (λ_ (x ⟶[V] y)).inv ≫
      (eId V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) ▷ (x ⟶[V] y)) ≫
      completionVTensorHom
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) x y ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vLeftUnitor y.obj) (λ_ y.act)).hom) =
      ePreComp (V := V)
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vLeftUnitor x.obj) (λ_ x.act)).hom) y := by
  apply uncurry_injective (A := 𝟙_ V ⊗ x.act)
  let a := x.obj; let b := y.obj; let u := x.act; let v := y.act
  let A := a ⟶[V] b; let H := (ihom u).obj (A ⊗ v)
  let evH : u ⊗ H ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  dsimp only [completionMkIso]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_ePostComp_completionMkHom, uncurry_ePreComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let lu_b : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b ⟶[V] b) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor b).hom
  let lu_a : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V] a) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor a).hom
  let t1x : (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V) ⟶[V]
        Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) ⊗ H ⟶
      (ihom (𝟙_ V ⊗ u)).obj
      ((VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V]
        VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b) ⊗ (𝟙_ V ⊗ v)) :=
    completionVTensorHom (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
      (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) x y
  -- Introduce local abbreviations `lu_a`, `lu_b`, `t1x`, `evH` in the uncurried goal.
  change ((𝟙_ V ⊗ u) ◁ (λ_ H).inv) ≫
      ((𝟙_ V ⊗ u) ◁ (eId V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) ▷ H)) ≫
      ((𝟙_ V ⊗ u) ◁ t1x) ≫ (ihom.ev (𝟙_ V ⊗ u)).app _ ≫
      (ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a) lu_b ⊗ₘ
        (λ_ v).hom) =
    ((λ_ u).hom ▷ H) ≫ evH ≫ (ePreComp (V := V) lu_a b ▷ v)
  rw [← Category.assoc ((𝟙_ V ⊗ u) ◁ t1x), ← uncurry_eq (A := 𝟙_ V ⊗ u) (g := t1x)]
  have ht1x : uncurry (A := 𝟙_ V ⊗ u) t1x =
      uncurry (A := 𝟙_ V ⊗ u) (completionVTensorHom
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) x y) := rfl
  rw [ht1x, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  let I_C : C := VMonoidalCategory.vUnit V
  let id1 : 𝟙_ V ⟶ (ihom (𝟙_ V)).obj ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) :=
    eId V (Completion.mk I_C (𝟙_ V))
  have hev1 : (𝟙_ V ◁ id1) ≫
        (ihom.ev (𝟙_ V)).app ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) =
      (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V I_C ▷ 𝟙_ V) := by
    have hu := uncurry'_eId_completion (Completion.mk I_C (𝟙_ V))
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ (𝟙_ V)) _).symm.trans (congrArg ((ρ_ (𝟙_ V)).hom ≫ ·) hu)
  have hbr1 : (u ◁ id1) ≫ (β_ u _).hom = (β_ u (𝟙_ V)).hom ≫ (id1 ▷ u) := by
    rw [← id_tensorHom u, braiding_naturality, tensorHom_id]
  have hbr_u : (β_ u (𝟙_ V)).hom = (ρ_ u).hom ≫ (λ_ u).inv := braiding_tensorUnit_right u
  have hbr_inv : (β_ A (𝟙_ V)).inv = (λ_ A).hom ≫ (ρ_ A).inv := by
    have h : (β_ A (𝟙_ V)).hom ≫ ((λ_ A).hom ≫ (ρ_ A).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_right]; monoidal
    rw [← Category.comp_id (β_ A (𝟙_ V)).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hL1 : ((𝟙_ V ⊗ u) ◁ (id1 ▷ H)) ≫
        (α_ (𝟙_ V ⊗ u) _ H).inv ≫
        (((α_ (𝟙_ V) u _).hom ≫ (𝟙_ V ◁ (β_ u _).hom) ≫ (α_ (𝟙_ V) _ u).inv ≫
          ((ihom.ev (𝟙_ V)).app _ ▷ u)) ▷ H) =
      (α_ (𝟙_ V ⊗ u) (𝟙_ V) H).inv ≫
        (((α_ (𝟙_ V) u (𝟙_ V)).hom ≫ (𝟙_ V ◁ ((ρ_ u).hom ≫ (λ_ u).inv)) ≫
          (α_ (𝟙_ V) (𝟙_ V) u).inv ≫
          (((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫
            (eId V I_C ▷ 𝟙_ V)) ▷ u)) ▷ H) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hbr1, hbr_u,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, hev1]
  simp only [Category.assoc]
  rw [reassoc_of% hL1, hbr_inv]
  have hpull :
      ((eId V I_C ▷ 𝟙_ V) ▷ u) ▷ H ≫
        (α_ ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) u H).hom ≫
        (((I_C ⟶[V] I_C) ⊗ 𝟙_ V) ◁ evH) =
      (α_ (𝟙_ V ⊗ 𝟙_ V) u H).hom ≫ ((𝟙_ V ⊗ 𝟙_ V) ◁ evH) ≫
        ((eId V I_C ▷ 𝟙_ V) ▷ (A ⊗ v)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  calc _ = ((λ_ u).hom ▷ H) ≫ evH ≫
          (((λ_ A).inv ≫ (eId V I_C ▷ A) ≫
            VMonoidalCategory.vTensorHom I_C I_C a b ≫
            ePostComp (V := V) _ lu_b) ▷ v) := by
        calc _ = 𝟙 ((𝟙_ V ⊗ u) ⊗ H) ⊗≫
                (((eId V I_C ▷ 𝟙_ V) ▷ u) ▷ H ≫
                  (α_ ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) u H).hom ≫
                  (((I_C ⟶[V] I_C) ⊗ 𝟙_ V) ◁ evH)) ⊗≫
                ((VMonoidalCategory.vTensorHom I_C I_C a b ≫
                  ePostComp (V := V) _ lu_b) ⊗ₘ
                  (λ_ v).hom) := by rw [tensorHom_def _ (λ_ v).hom]; monoidal
          _ = _ := by rw [hpull, tensorHom_def _ (λ_ v).hom]; monoidal
    _ = _ := by rw [VMonoidalCategory.vLeftUnitor_naturality]

private lemma completionVRightUnitor_naturality (x y : Completion V C) :
    (ρ_ (x ⟶[V] y)).inv ≫
      ((x ⟶[V] y) ◁ eId V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))) ≫
      completionVTensorHom x y
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) ≫
      ePostComp (V := V) _
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vRightUnitor y.obj) (ρ_ y.act)).hom) =
      ePreComp (V := V)
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vRightUnitor x.obj) (ρ_ x.act)).hom) y := by
  apply uncurry_injective (A := x.act ⊗ 𝟙_ V)
  let a := x.obj; let b := y.obj; let u := x.act; let v := y.act
  let A := a ⟶[V] b; let H := (ihom u).obj (A ⊗ v)
  let evH : u ⊗ H ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  dsimp only [completionMkIso]
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_ePostComp_completionMkHom, uncurry_ePreComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let ru_b : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V) ⟶[V] b) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor b).hom
  let ru_a : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V] a) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vRightUnitor a).hom
  let tx1 : H ⊗ (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V) ⟶[V]
        Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)) ⟶
      (ihom (u ⊗ 𝟙_ V)).obj
      ((VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V]
        VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V)) ⊗ (v ⊗ 𝟙_ V)) :=
    completionVTensorHom x y (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
      (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
  -- Introduce local abbreviations `ru_a`, `ru_b`, `tx1`, `evH` in the uncurried goal.
  change ((u ⊗ 𝟙_ V) ◁ (ρ_ H).inv) ≫
      ((u ⊗ 𝟙_ V) ◁ (H ◁ eId V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)))) ≫
      ((u ⊗ 𝟙_ V) ◁ tx1) ≫ (ihom.ev (u ⊗ 𝟙_ V)).app _ ≫
      (ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V)) ru_b ⊗ₘ
        (ρ_ v).hom) =
    ((ρ_ u).hom ▷ H) ≫ evH ≫ (ePreComp (V := V) ru_a b ▷ v)
  rw [← Category.assoc ((u ⊗ 𝟙_ V) ◁ tx1), ← uncurry_eq (A := u ⊗ 𝟙_ V) (g := tx1)]
  have htx1 : uncurry (A := u ⊗ 𝟙_ V) tx1 =
      uncurry (A := u ⊗ 𝟙_ V) (completionVTensorHom x y
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))
        (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))) := rfl
  rw [htx1, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  let I_C : C := VMonoidalCategory.vUnit V
  let id1 : 𝟙_ V ⟶ (ihom (𝟙_ V)).obj ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) :=
    eId V (Completion.mk I_C (𝟙_ V))
  have hev1 : (𝟙_ V ◁ id1) ≫
        (ihom.ev (𝟙_ V)).app ((I_C ⟶[V] I_C) ⊗ 𝟙_ V) =
      (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V I_C ▷ 𝟙_ V) := by
    have hu := uncurry'_eId_completion (Completion.mk I_C (𝟙_ V))
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ (𝟙_ V)) _).symm.trans (congrArg ((ρ_ (𝟙_ V)).hom ≫ ·) hu)
  have hbr1 : (β_ (𝟙_ V) H).hom = (λ_ H).hom ≫ (ρ_ H).inv := braiding_tensorUnit_left H
  have hbr2 : (v ◁ eId V I_C) ≫ (β_ (I_C ⟶[V] I_C) v).inv =
      (β_ (𝟙_ V) v).inv ≫ (eId V I_C ▷ v) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← tensorHom_id, braiding_naturality,
      id_tensorHom, Iso.inv_hom_id_assoc]
  have hbr2' : (β_ (𝟙_ V) v).inv = (ρ_ v).hom ≫ (λ_ v).inv := by
    have h : (β_ (𝟙_ V) v).hom ≫ ((ρ_ v).hom ≫ (λ_ v).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_left]; monoidal
    rw [← Category.comp_id (β_ (𝟙_ V) v).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hR1 : ((u ⊗ 𝟙_ V) ◁ (H ◁ id1)) ≫
        (α_ (u ⊗ 𝟙_ V) H _).inv ≫
        (((α_ u (𝟙_ V) H).hom ≫ (u ◁ (β_ (𝟙_ V) H).hom) ≫ (α_ u H (𝟙_ V)).inv ≫
          (evH ▷ 𝟙_ V)) ▷ _) ≫
        (α_ (A ⊗ v) (𝟙_ V) _).hom ≫
        ((A ⊗ v) ◁ (ihom.ev (𝟙_ V)).app _) =
      (α_ (u ⊗ 𝟙_ V) H (𝟙_ V)).inv ≫
        (((α_ u (𝟙_ V) H).hom ≫ (u ◁ ((λ_ H).hom ≫ (ρ_ H).inv)) ≫ (α_ u H (𝟙_ V)).inv ≫
          (evH ▷ 𝟙_ V)) ▷ 𝟙_ V) ≫
        (α_ (A ⊗ v) (𝟙_ V) (𝟙_ V)).hom ≫
        ((A ⊗ v) ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫
          (eId V I_C ▷ 𝟙_ V))) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, hev1, hbr1]
  simp only [Category.assoc]
  rw [reassoc_of% hR1]
  have hswap : (v ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫
          (eId V I_C ▷ 𝟙_ V))) ≫
        (α_ v (I_C ⟶[V] I_C) (𝟙_ V)).inv ≫
        ((β_ (I_C ⟶[V] I_C) v).inv ▷ 𝟙_ V) =
      (v ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv)) ≫ (α_ v (𝟙_ V) (𝟙_ V)).inv ≫
        (((ρ_ v).hom ≫ (λ_ v).inv) ▷ 𝟙_ V) ≫
        ((eId V I_C ▷ v) ▷ 𝟙_ V) := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hbr2, hbr2',
      comp_whiskerRight]
  calc _ = ((ρ_ u).hom ▷ H) ≫ evH ≫
          (((ρ_ A).inv ≫ (A ◁ eId V I_C) ≫
            VMonoidalCategory.vTensorHom a b I_C I_C ≫
            ePostComp (V := V) _ ru_b) ▷ v) := by
        calc _ = 𝟙 ((u ⊗ 𝟙_ V) ⊗ H) ⊗≫ ((ρ_ u).hom ▷ H) ≫ evH ⊗≫
                (A ◁ ((v ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫
                    (eId V I_C ▷ 𝟙_ V))) ≫
                  (α_ v (I_C ⟶[V] I_C) (𝟙_ V)).inv ≫
                  ((β_ (I_C ⟶[V] I_C) v).inv ▷ 𝟙_ V))) ⊗≫
                ((VMonoidalCategory.vTensorHom a b I_C I_C ≫
                  ePostComp (V := V) _ ru_b) ⊗ₘ
                  (ρ_ v).hom) := by rw [tensorHom_def _ (ρ_ v).hom]; monoidal
          _ = _ := by rw [hswap, tensorHom_def _ (ρ_ v).hom]; monoidal
    _ = _ := by rw [VMonoidalCategory.vRightUnitor_naturality]

private lemma completionVPentagon (x y z w : Completion V C) :
    let vT (p q : Completion V C) :=
      Completion.mk (VMonoidalCategory.vTensorObj V p.obj q.obj) (p.act ⊗ q.act)
    let α (p q r : Completion V C) :=
      completionMkIso (VMonoidalCategory.vAssociator p.obj q.obj r.obj) (α_ p.act q.act r.act)
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (α x y z).hom ⊗ₘ eId V w) ≫
        completionVTensorHom (vT (vT x y) z) (vT x (vT y z)) w w) :
      ForgetEnrichment.of V (vT (vT (vT x y) z) w) ⟶
        ForgetEnrichment.of V (vT (vT x (vT y z)) w)) ≫
      (α x (vT y z) w).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V x ⊗ₘ ForgetEnrichment.homTo V (α y z w).hom) ≫
        completionVTensorHom x x (vT (vT y z) w) (vT y (vT z w))) :
      ForgetEnrichment.of V (vT x (vT (vT y z) w)) ⟶
        ForgetEnrichment.of V (vT x (vT y (vT z w)))) =
      (α (vT x y) z w).hom ≫ (α x y (vT z w)).hom := by
  dsimp only
  have h1 := completionVTensorHom_mkHom (VMonoidalCategory.vAssociator x.obj y.obj z.obj).hom
    (𝟙 (ForgetEnrichment.of V w.obj)) (α_ x.act y.act z.act).hom (𝟙 w.act)
  rw [completionMkHom_id, ForgetEnrichment.homTo_id] at h1
  have h2 := completionVTensorHom_mkHom (𝟙 (ForgetEnrichment.of V x.obj))
    (VMonoidalCategory.vAssociator y.obj z.obj w.obj).hom (𝟙 x.act) (α_ y.act z.act w.act).hom
  rw [completionMkHom_id, ForgetEnrichment.homTo_id] at h2
  have h1' : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vAssociator x.obj y.obj z.obj)
            (α_ x.act y.act z.act)).hom ⊗ₘ eId V w) ≫
        completionVTensorHom
          (Completion.mk
            (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V x.obj y.obj) z.obj)
            ((x.act ⊗ y.act) ⊗ z.act))
          (Completion.mk
            (VMonoidalCategory.vTensorObj V x.obj (VMonoidalCategory.vTensorObj V y.obj z.obj))
            (x.act ⊗ (y.act ⊗ z.act))) w w) :
      ForgetEnrichment.of V _ ⟶ ForgetEnrichment.of V _) =
      completionMkHom ((VMonoidalCategory.vAssociator x.obj y.obj z.obj).hom ⊗ₘ
        𝟙 (ForgetEnrichment.of V w.obj)) ((α_ x.act y.act z.act).hom ⊗ₘ 𝟙 w.act) := by
    apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_homOf]
    exact h1
  have h2' : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V x ⊗ₘ ForgetEnrichment.homTo V (completionMkIso
          (VMonoidalCategory.vAssociator y.obj z.obj w.obj) (α_ y.act z.act w.act)).hom) ≫
        completionVTensorHom x x
          (Completion.mk
            (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V y.obj z.obj) w.obj)
            ((y.act ⊗ z.act) ⊗ w.act))
          (Completion.mk
            (VMonoidalCategory.vTensorObj V y.obj (VMonoidalCategory.vTensorObj V z.obj w.obj))
            (y.act ⊗ (z.act ⊗ w.act)))) :
      ForgetEnrichment.of V _ ⟶ ForgetEnrichment.of V _) =
      completionMkHom (𝟙 (ForgetEnrichment.of V x.obj) ⊗ₘ
        (VMonoidalCategory.vAssociator y.obj z.obj w.obj).hom)
        (𝟙 x.act ⊗ₘ (α_ y.act z.act w.act).hom) := by
    apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_homOf]
    exact h2
  rw [h1', h2']
  dsimp only [completionMkIso]
  rw [completionMkHom_comp, completionMkHom_comp, completionMkHom_comp]
  congr 1
  · rw [tensorHom_id, id_tensorHom]
    exact pentagon (ForgetEnrichment.of V x.obj) (ForgetEnrichment.of V y.obj)
      (ForgetEnrichment.of V z.obj) (ForgetEnrichment.of V w.obj)
  · rw [tensorHom_id, id_tensorHom]; exact pentagon x.act y.act z.act w.act

private lemma completionVTriangle (x y : Completion V C) :
    let vI : Completion V C := Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)
    let vT (p q : Completion V C) :=
      Completion.mk (VMonoidalCategory.vTensorObj V p.obj q.obj) (p.act ⊗ q.act)
    (completionMkIso (VMonoidalCategory.vAssociator x.obj (VMonoidalCategory.vUnit V) y.obj)
        (α_ x.act (𝟙_ V) y.act)).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V x ⊗ₘ ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vLeftUnitor y.obj) (λ_ y.act)).hom) ≫
        completionVTensorHom x x (vT vI y) y) :
      ForgetEnrichment.of V (vT x (vT vI y)) ⟶ ForgetEnrichment.of V (vT x y)) =
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V
          (completionMkIso (VMonoidalCategory.vRightUnitor x.obj) (ρ_ x.act)).hom ⊗ₘ eId V y) ≫
        completionVTensorHom (vT x vI) x y y) :
      ForgetEnrichment.of V (vT (vT x vI) y) ⟶ ForgetEnrichment.of V (vT x y)) := by
  dsimp only
  have h1 := completionVTensorHom_mkHom (𝟙 (ForgetEnrichment.of V x.obj))
    (VMonoidalCategory.vLeftUnitor y.obj).hom (𝟙 x.act) (λ_ y.act).hom
  rw [completionMkHom_id, ForgetEnrichment.homTo_id] at h1
  have h2 := completionVTensorHom_mkHom (VMonoidalCategory.vRightUnitor x.obj).hom
    (𝟙 (ForgetEnrichment.of V y.obj)) (ρ_ x.act).hom (𝟙 y.act)
  rw [completionMkHom_id, ForgetEnrichment.homTo_id] at h2
  have h1' : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V x ⊗ₘ ForgetEnrichment.homTo V (completionMkIso
          (VMonoidalCategory.vLeftUnitor y.obj) (λ_ y.act)).hom) ≫
        completionVTensorHom x x
          (Completion.mk (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) y.obj)
            (𝟙_ V ⊗ y.act))
          y) :
      ForgetEnrichment.of V _ ⟶ ForgetEnrichment.of V _) =
      completionMkHom (𝟙 (ForgetEnrichment.of V x.obj) ⊗ₘ
        (VMonoidalCategory.vLeftUnitor y.obj).hom) (𝟙 x.act ⊗ₘ (λ_ y.act).hom) := by
    apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_homOf]
    exact h1
  have h2' : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (completionMkIso
          (VMonoidalCategory.vRightUnitor x.obj) (ρ_ x.act)).hom ⊗ₘ eId V y) ≫
        completionVTensorHom
          (Completion.mk (VMonoidalCategory.vTensorObj V x.obj (VMonoidalCategory.vUnit V))
            (x.act ⊗ 𝟙_ V))
          x y y) :
      ForgetEnrichment.of V _ ⟶ ForgetEnrichment.of V _) =
      completionMkHom ((VMonoidalCategory.vRightUnitor x.obj).hom ⊗ₘ
        𝟙 (ForgetEnrichment.of V y.obj)) ((ρ_ x.act).hom ⊗ₘ 𝟙 y.act) := by
    apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_homOf]
    exact h2
  rw [h1', h2']
  dsimp only [completionMkIso]
  rw [completionMkHom_comp]
  congr 1
  · rw [id_tensorHom, tensorHom_id]
    exact triangle (ForgetEnrichment.of V x.obj) (ForgetEnrichment.of V y.obj)
  · rw [id_tensorHom, tensorHom_id]; exact triangle x.act y.act

/-- Definition 8.1 (`defn:TensorProductMorphismForCompletion`): The completion `Completion V C`
of a `V`-monoidal category `C` over a braided closed monoidal category `V` is a `V`-monoidal
category with unit `1_C ◀ 1_V` and tensor product `(a ◀ u) ⊗ (b ◀ v) = (a ⊗ b) ◀ (u ⊗ v)`. -/
@[instance_reducible]
noncomputable instance instVMonoidalCategoryCompletion :
    VMonoidalCategory V (Completion V C) where
  vUnit := Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)
  vTensorObj x y := Completion.mk (VMonoidalCategory.vTensorObj V x.obj y.obj) (x.act ⊗ y.act)
  vTensorHom x₁ x₂ y₁ y₂ := completionVTensorHom x₁ x₂ y₁ y₂
  vTensorHom_id x y := by exact completionVTensorHom_id x y
  vTensorHom_comp x₁ x₂ x₃ y₁ y₂ y₃ := completionVTensorHom_comp x₁ x₂ x₃ y₁ y₂ y₃
  vAssociator x y z :=
    completionMkIso (VMonoidalCategory.vAssociator x.obj y.obj z.obj) (α_ x.act y.act z.act)
  vLeftUnitor x := completionMkIso (VMonoidalCategory.vLeftUnitor x.obj) (λ_ x.act)
  vRightUnitor x := completionMkIso (VMonoidalCategory.vRightUnitor x.obj) (ρ_ x.act)
  vAssociator_naturality x₁ y₁ z₁ x₂ y₂ z₂ := by
    exact completionVAssociator_naturality x₁ y₁ z₁ x₂ y₂ z₂
  vLeftUnitor_naturality x y := by exact completionVLeftUnitor_naturality x y
  vRightUnitor_naturality x y := by exact completionVRightUnitor_naturality x y
  vPentagon x y z w := by exact completionVPentagon x y z w
  vTriangle x y := by exact completionVTriangle x y

/-- Tensor product of `completionMkHom` morphisms in `ForgetEnrichment V (Completion V C)`. -/
lemma completionMkHom_tensorHom {a₁ a₂ b₁ b₂ : C} {u₁ u₂ v₁ v₂ : V}
    (f₁ : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂)
    (f₂ : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂)
    (g₁ : u₁ ⟶ u₂) (g₂ : v₁ ⟶ v₂) :
    (completionMkHom f₁ g₁ ⊗ₘ completionMkHom f₂ g₂ :
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a₁ b₁) (u₁ ⊗ v₁)) ⟶
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a₂ b₂) (u₂ ⊗ v₂))) =
      completionMkHom (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  apply forgetEnrichment_hom_ext (V := V)
  -- Unfold `ForgetEnrichment.homTo` of the tensor product morphism in `ForgetEnrichment`.
  change (λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V (completionMkHom f₁ g₁) ⊗ₘ
        ForgetEnrichment.homTo V (completionMkHom f₂ g₂)) ≫
      completionVTensorHom _ _ _ _ = _
  exact completionVTensorHom_mkHom f₁ f₂ g₁ g₂

lemma completionMkHom_whiskerLeft (a : C) (u : V) {b₁ b₂ : C} {v₁ v₂ : V}
    (f : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) (g : v₁ ⟶ v₂) :
    (ForgetEnrichment.of V (Completion.mk a u) ◁ completionMkHom f g :
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a b₁) (u ⊗ v₁)) ⟶
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a b₂) (u ⊗ v₂))) =
      completionMkHom (ForgetEnrichment.of V a ◁ f) (u ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← completionMkHom_id a u]
  exact completionMkHom_tensorHom (𝟙 (ForgetEnrichment.of V a)) f (𝟙 u) g

lemma completionMkHom_whiskerRight {a₁ a₂ : C} {u₁ u₂ : V}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) (g : u₁ ⟶ u₂)
    (b : C) (v : V) :
    (completionMkHom f g ▷ ForgetEnrichment.of V (Completion.mk b v) :
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a₁ b) (u₁ ⊗ v)) ⟶
        ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vTensorObj V a₂ b) (u₂ ⊗ v))) =
      completionMkHom (f ▷ ForgetEnrichment.of V b) (g ▷ v) := by
  rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← completionMkHom_id b v]
  exact completionMkHom_tensorHom f (𝟙 (ForgetEnrichment.of V b)) g (𝟙 v)

/-! ### Part 2: Definition 8.2 — Inclusion `V`-Monoidal Functor `I : C → Completion V C` -/

omit [BraidedCategory V] [VMonoidalCategory V C] in
lemma inclusionVFunctor_forget_map {a b : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    (inclusionVFunctor V C).forget.map f = completionMkHom f (𝟙 (𝟙_ V)) := by
  apply forgetEnrichment_hom_ext (V := V)
  let h : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
  -- Unfold `(inclusionVFunctor V C).forget.map f` via `inclusionVFunctor.map`.
  change h ≫ curry ((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv) =
    ForgetEnrichment.homTo V (completionMkHom f (𝟙 (𝟙_ V)))
  apply uncurry'_injective (X := 𝟙_ V)
  rw [uncurry'_homTo_completionMkHom, MonoidalClosed.uncurry', uncurry_natural_left,
    uncurry_curry, tensorHom_id]
  -- Simplify `(𝟙_ V ◁ h)` and `(h ▷ 𝟙_ V)` in the uncurried equation.
  change (ρ_ (𝟙_ V)).inv ≫ (𝟙_ V ◁ h) ≫ (λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv =
    (λ_ (𝟙_ V)).inv ≫ (h ▷ 𝟙_ V)
  rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality]
  have hco : (ρ_ (𝟙_ V)).inv ≫ (λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
  rw [reassoc_of% hco]

end CompletionVMonoidalInstance

/-- Definition 8.2 (`defn:InclusionVMonoidalFunctor`): The inclusion `V`-functor
`I : C → Completion V C` (`a ↦ a ◀ 1_V`) extends to a strong `V`-monoidal functor with
`vUnitIso = Iso.refl _` and `vTensorIso a b : (a ⊗ b) ◀ 1_V ≅ (a ⊗ b) ◀ (1_V ⊗ 1_V)`. -/
@[expose]
noncomputable def inclusionVMonoidalFunctor (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [BraidedCategory V] [MonoidalClosed V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C] :
    VMonoidalFunctor V C (Completion V C) where
  toVFunctor := inclusionVFunctor V C
  vUnitIso := Iso.refl _
  vTensorIso a b := completionMkIso (Iso.refl _) (λ_ (𝟙_ V)).symm
  vAssociativity a b c := by
    have hmap := inclusionVFunctor_forget_map (V := V) (C := C)
      (VMonoidalCategory.vAssociator a b c).hom
    rw [hmap]
    -- Unfold `vTensorIso` and `vAssociator` of `Completion V C` as `completionMkHom` morphisms.
    change completionMkHom (VMonoidalCategory.vAssociator a b c).hom (𝟙 (𝟙_ V)) ≫
        completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a
          (VMonoidalCategory.vTensorObj V b c)))) (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.of V (Completion.mk a (𝟙_ V)) ◁
          completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c)))
            (λ_ (𝟙_ V)).inv) =
      completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
          (VMonoidalCategory.vTensorObj V a b) c))) (λ_ (𝟙_ V)).inv ≫
        (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)))
            (λ_ (𝟙_ V)).inv ▷
          ForgetEnrichment.of V (Completion.mk c (𝟙_ V))) ≫
        completionMkHom (VMonoidalCategory.vAssociator a b c).hom (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom
    rw [completionMkHom_whiskerLeft, completionMkHom_whiskerRight]
    have hwl : ForgetEnrichment.of V a ◁
          𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c)) =
        𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a
          (VMonoidalCategory.vTensorObj V b c))) := whiskerLeft_id _ _
    have hwr : 𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)) ▷
          ForgetEnrichment.of V c =
        𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
          (VMonoidalCategory.vTensorObj V a b) c)) := id_whiskerRight _ _
    rw [hwl, hwr, completionMkHom_comp, completionMkHom_comp,
      completionMkHom_comp, completionMkHom_comp]
    simp only [Category.comp_id, Category.id_comp]
    congr 1
    · exact (Category.id_comp _).symm
    · monoidal
  vLeftUnitality a := by
    have hmap := inclusionVFunctor_forget_map (V := V) (C := C)
      (VMonoidalCategory.vLeftUnitor a).hom
    rw [hmap]
    -- Unfold `vTensorIso`, `vUnitIso`, and `vLeftUnitor` as `completionMkHom` morphisms.
    change completionMkHom (𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a))) (λ_ (𝟙_ V)).inv ≫
        (𝟙 (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V))) ▷
          ForgetEnrichment.of V (Completion.mk a (𝟙_ V))) ≫
        completionMkHom (VMonoidalCategory.vLeftUnitor a).hom (λ_ (𝟙_ V)).hom =
      completionMkHom (VMonoidalCategory.vLeftUnitor a).hom (𝟙 (𝟙_ V))
    have hid : (𝟙 (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (𝟙_ V))) ▷
          ForgetEnrichment.of V (Completion.mk a (𝟙_ V))) =
        𝟙 (ForgetEnrichment.of V (Completion.mk
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a) (𝟙_ V ⊗ 𝟙_ V))) :=
      id_whiskerRight _ _
    rw [hid, Category.id_comp, completionMkHom_comp, Category.id_comp, Iso.inv_hom_id]
  vRightUnitality a := by
    have hmap := inclusionVFunctor_forget_map (V := V) (C := C)
      (VMonoidalCategory.vRightUnitor a).hom
    rw [hmap]
    -- Unfold `vTensorIso`, `vUnitIso`, and `vRightUnitor` as `completionMkHom` morphisms.
    change completionMkHom (𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V)))) (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.of V (Completion.mk a (𝟙_ V)) ◁
          𝟙 (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V) (𝟙_ V)))) ≫
        completionMkHom (VMonoidalCategory.vRightUnitor a).hom (ρ_ (𝟙_ V)).hom =
      completionMkHom (VMonoidalCategory.vRightUnitor a).hom (𝟙 (𝟙_ V))
    have hid : (ForgetEnrichment.of V (Completion.mk a (𝟙_ V)) ◁
          𝟙 (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (𝟙_ V)))) =
        𝟙 (ForgetEnrichment.of V (Completion.mk
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V)) (𝟙_ V ⊗ 𝟙_ V))) :=
      whiskerLeft_id _ _
    rw [hid, Category.id_comp, completionMkHom_comp, Category.id_comp]
    congr 1
    monoidal
  vTensorIso_natural a b c d := by
    apply uncurry_injective (A := 𝟙_ V)
    let A := a ⟶[V] c; let B := b ⟶[V] d
    let T : A ⊗ B ⟶ (VMonoidalCategory.vTensorObj V a b ⟶[V] VMonoidalCategory.vTensorObj V c d) :=
      VMonoidalCategory.vTensorHom a c b d
    let iA : A ⟶ (ihom (𝟙_ V)).obj (A ⊗ 𝟙_ V) := curry ((λ_ A).hom ≫ (ρ_ A).inv)
    let iB : B ⟶ (ihom (𝟙_ V)).obj (B ⊗ 𝟙_ V) := curry ((λ_ B).hom ≫ (ρ_ B).inv)
    let iAB := curry ((λ_ (VMonoidalCategory.vTensorObj V a b ⟶[V]
      VMonoidalCategory.vTensorObj V c d)).hom ≫ (ρ_ _).inv)
    -- Unfold `inclusionVFunctor.map` and `completionMkIso.hom` using `T`, `iA`, `iB`, `iAB`.
    change uncurry (A := 𝟙_ V) (T ≫ iAB ≫
        ePostComp (V := V) (Completion.mk (VMonoidalCategory.vTensorObj V a b) (𝟙_ V))
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c d)))
              (λ_ (𝟙_ V)).inv))) =
      uncurry (A := 𝟙_ V) ((iA ⊗ₘ iB) ≫
        completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk c (𝟙_ V))
          (Completion.mk b (𝟙_ V)) (Completion.mk d (𝟙_ V)) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)))
              (λ_ (𝟙_ V)).inv))
          (Completion.mk (VMonoidalCategory.vTensorObj V c d) (𝟙_ V ⊗ 𝟙_ V)))
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_ePostComp_completionMkHom,
      uncurry_natural_left, uncurry_natural_left, uncurry_ePreComp_completionMkHom]
    dsimp only [Completion.obj, Completion.act]
    let idCD : 𝟙_ V ⟶
        (VMonoidalCategory.vTensorObj V c d ⟶[V] VMonoidalCategory.vTensorObj V c d) :=
      ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c d)))
    let idAB : 𝟙_ V ⟶
        (VMonoidalCategory.vTensorObj V a b ⟶[V] VMonoidalCategory.vTensorObj V a b) :=
      ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)))
    -- Rewrite the uncurried equation using local abbreviations `idCD` and `idAB`.
    change (𝟙_ V ◁ T) ≫ (𝟙_ V ◁ iAB) ≫ (ihom.ev (𝟙_ V)).app _ ≫
        (ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b) idCD ⊗ₘ (λ_ (𝟙_ V)).inv) =
      (𝟙_ V ◁ (iA ⊗ₘ iB)) ≫
        (𝟙_ V ◁ completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk c (𝟙_ V))
          (Completion.mk b (𝟙_ V)) (Completion.mk d (𝟙_ V))) ≫
        ((λ_ (𝟙_ V)).inv ▷ _) ≫ (ihom.ev (𝟙_ V ⊗ 𝟙_ V)).app _ ≫
        (ePreComp (V := V) idAB (VMonoidalCategory.vTensorObj V c d) ▷ (𝟙_ V ⊗ 𝟙_ V))
    have hidCD : idCD = eId V (VMonoidalCategory.vTensorObj V c d) :=
      ForgetEnrichment.homTo_id V _
    have hidAB : idAB = eId V (VMonoidalCategory.vTensorObj V a b) :=
      ForgetEnrichment.homTo_id V _
    rw [hidCD, hidAB, ePostComp_eId, ePreComp_eId, id_whiskerRight]
    dsimp only [Completion.obj, Completion.act, Functor.id_obj]
    rw [Category.comp_id]
    have hL : (𝟙_ V ◁ T) ≫ (𝟙_ V ◁ iAB) ≫ (ihom.ev (𝟙_ V)).app _ ≫
          (𝟙 _ ⊗ₘ (λ_ (𝟙_ V)).inv) =
        (λ_ (A ⊗ B)).hom ≫ (T ≫ (ρ_ _).inv) ≫ (_ ◁ (λ_ (𝟙_ V)).inv) := by
      rw [← Category.assoc (𝟙_ V ◁ iAB), ← uncurry_eq, uncurry_curry, id_tensorHom,
        Category.assoc, leftUnitor_naturality_assoc]
      simp only [Category.assoc]
    have hR1 : (𝟙_ V ◁ (iA ⊗ₘ iB)) ≫
          (𝟙_ V ◁ completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk c (𝟙_ V))
            (Completion.mk b (𝟙_ V)) (Completion.mk d (𝟙_ V))) ≫
          ((λ_ (𝟙_ V)).inv ▷ _) ≫ (ihom.ev (𝟙_ V ⊗ 𝟙_ V)).app _ =
        ((λ_ (𝟙_ V)).inv ▷ (A ⊗ B)) ≫
          (α_ (𝟙_ V ⊗ 𝟙_ V) A B).inv ≫
          (((α_ (𝟙_ V) (𝟙_ V) A).hom ≫
            (𝟙_ V ◁ ((λ_ A).hom ≫ (ρ_ A).inv)) ≫
            (α_ (𝟙_ V) A (𝟙_ V)).inv ≫
            (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V)) ▷ B) ≫
          (α_ (A ⊗ 𝟙_ V) (𝟙_ V) B).hom ≫
          ((A ⊗ 𝟙_ V) ◁ ((λ_ B).hom ≫ (ρ_ B).inv)) ≫
          (α_ A (𝟙_ V) (B ⊗ 𝟙_ V)).hom ≫
          (A ◁ ((α_ (𝟙_ V) B (𝟙_ V)).inv ≫ (((λ_ B).hom ≫ (ρ_ B).inv) ▷ 𝟙_ V) ≫
            (α_ B (𝟙_ V) (𝟙_ V)).hom)) ≫
          (α_ A B (𝟙_ V ⊗ 𝟙_ V)).inv ≫ (T ▷ (𝟙_ V ⊗ 𝟙_ V)) := by
      let t := completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk c (𝟙_ V))
        (Completion.mk b (𝟙_ V)) (Completion.mk d (𝟙_ V))
      -- Introduce local abbreviation `t` for `completionVTensorHom`.
      change (𝟙_ V ◁ (iA ⊗ₘ iB)) ≫ (𝟙_ V ◁ t) ≫ ((λ_ (𝟙_ V)).inv ▷ _) ≫
          (ihom.ev (𝟙_ V ⊗ 𝟙_ V)).app _ = _
      rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc, whiskerLeft_comp_assoc,
        ← uncurry_eq (A := 𝟙_ V ⊗ 𝟙_ V) (g := t)]
      have ht : uncurry (A := 𝟙_ V ⊗ 𝟙_ V) t =
          uncurry (A := 𝟙_ V ⊗ 𝟙_ V) (completionVTensorHom (Completion.mk a (𝟙_ V))
            (Completion.mk c (𝟙_ V)) (Completion.mk b (𝟙_ V)) (Completion.mk d (𝟙_ V))) := rfl
      rw [ht, uncurry_completionVTensorHom]
      have hbr1 : (β_ (𝟙_ V) ((ihom (𝟙_ V)).obj (A ⊗ 𝟙_ V))).hom =
          (λ_ _).hom ≫ (ρ_ _).inv := braiding_tensorUnit_left _
      have hbr2 : (β_ B (𝟙_ V)).inv = (λ_ B).hom ≫ (ρ_ B).inv := by
        have h : (β_ B (𝟙_ V)).hom ≫ ((λ_ B).hom ≫ (ρ_ B).inv) = 𝟙 _ := by
          rw [braiding_tensorUnit_right]; monoidal
        rw [← Category.comp_id (β_ B (𝟙_ V)).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp]
      rw [hbr1, hbr2]
      have hpush : ((𝟙_ V ⊗ 𝟙_ V) ◁ (iA ⊗ₘ iB)) ≫ (α_ (𝟙_ V ⊗ 𝟙_ V) _ _).inv ≫
            (((α_ (𝟙_ V) (𝟙_ V) _).hom ≫ (𝟙_ V ◁ ((λ_ _).hom ≫ (ρ_ _).inv)) ≫
              (α_ (𝟙_ V) _ (𝟙_ V)).inv ≫ ((ihom.ev (𝟙_ V)).app (A ⊗ 𝟙_ V) ▷ 𝟙_ V)) ▷ _) ≫
            (α_ (A ⊗ 𝟙_ V) (𝟙_ V) _).hom ≫ ((A ⊗ 𝟙_ V) ◁ (ihom.ev (𝟙_ V)).app (B ⊗ 𝟙_ V)) =
          (α_ (𝟙_ V ⊗ 𝟙_ V) A B).inv ≫
            (((α_ (𝟙_ V) (𝟙_ V) A).hom ≫ (𝟙_ V ◁ ((λ_ A).hom ≫ (ρ_ A).inv)) ≫
              (α_ (𝟙_ V) A (𝟙_ V)).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V)) ▷ B) ≫
            (α_ (A ⊗ 𝟙_ V) (𝟙_ V) B).hom ≫ ((A ⊗ 𝟙_ V) ◁ ((λ_ B).hom ≫ (ρ_ B).inv)) := by
        rw [← id_tensorHom (𝟙_ V ⊗ 𝟙_ V), associator_inv_naturality_assoc, id_tensorHom,
          tensorHom_def_assoc ((𝟙_ V ⊗ 𝟙_ V) ◁ iA) iB, whisker_exchange_assoc]
        dsimp only [Functor.id_obj]
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq, uncurry_curry,
          ← comp_whiskerRight_assoc, associator_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight, ← uncurry_eq, uncurry_curry, ← whiskerLeft_comp_assoc]
      rw [reassoc_of% hpush]
    rw [hL, hR1]
    have hcoh : (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ (λ_ (𝟙_ V)).inv) =
        ((λ_ (𝟙_ V)).inv ▷ (A ⊗ B)) ≫
          (α_ (𝟙_ V ⊗ 𝟙_ V) A B).inv ≫
          (((α_ (𝟙_ V) (𝟙_ V) A).hom ≫
            (𝟙_ V ◁ ((λ_ A).hom ≫ (ρ_ A).inv)) ≫
            (α_ (𝟙_ V) A (𝟙_ V)).inv ≫
            (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V)) ▷ B) ≫
          (α_ (A ⊗ 𝟙_ V) (𝟙_ V) B).hom ≫
          ((A ⊗ 𝟙_ V) ◁ ((λ_ B).hom ≫ (ρ_ B).inv)) ≫
          (α_ A (𝟙_ V) (B ⊗ 𝟙_ V)).hom ≫
          (A ◁ ((α_ (𝟙_ V) B (𝟙_ V)).inv ≫ (((λ_ B).hom ≫ (ρ_ B).inv) ▷ 𝟙_ V) ≫
            (α_ B (𝟙_ V) (𝟙_ V)).hom)) ≫
          (α_ A B (𝟙_ V ⊗ 𝟙_ V)).inv := by monoidal
    calc (λ_ (A ⊗ B)).hom ≫ (T ≫ (ρ_ _).inv) ≫ (_ ◁ (λ_ (𝟙_ V)).inv)
        = (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ (λ_ (𝟙_ V)).inv) ≫
            (T ▷ (𝟙_ V ⊗ 𝟙_ V)) := by
          rw [Category.assoc, rightUnitor_inv_naturality_assoc, whisker_exchange]
      _ = _ := by
          rw [← Category.assoc _ ((A ⊗ B) ◁ _), ← Category.assoc (λ_ (A ⊗ B)).hom, hcoh]
          simp only [Category.assoc]

end

end Papers.arxiv_1809_09782
