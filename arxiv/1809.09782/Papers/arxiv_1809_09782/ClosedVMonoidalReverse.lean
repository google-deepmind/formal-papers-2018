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

public import Papers.arxiv_1809_09782.ClosedVMonoidalReverseBase

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# `V`-Monoidal Structure and Closedness of `T // F` (Section 6.4)

This module completes Section 6.4 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- `centerQuotientVMonoidal : VMonoidalCategory V (CenterQuotient FZ adj)` (`T // F`);
- Strong monoidal equivalence `centerQuotientForgetEquiv : T ≌ ForgetEnrichment V (T // F)`;
- Left adjoint `centerQuotientRepUnitAdj` to `repFunctor V (T // F) (vUnit V)`;
- Definition 6.15 (`centerQuotientIhom`), Lemma 6.16 (`centerQuotientIhomForgetIso`), and
  Proposition 6.17 (`centerQuotientVTensorLeftVAdj` / `centerQuotient_isClosedVMonoidal`);
- Right-closed twin `centerQuotientRightIhom`, `centerQuotientVTensorRightVAdj`, and
  `centerQuotient_isBiclosedVMonoidal` when `T` is biclosed.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory EnrichedCategory
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal

universe vV uV vT uT

/-! ### `V`-Monoidal Category Structure on `T // F` -/

section CenterQuotientVMonoidal

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [MonoidalClosed T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
variable {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)

/-- The `V`-monoidal category structure on `CenterQuotient FZ adj` (`T // F`, Section 6.4). -/
noncomputable instance centerQuotientVMonoidal :
    VMonoidalCategory V (CenterQuotient FZ adj) where
  vUnit := CenterQuotient.of FZ adj (𝟙_ T)
  vTensorObj a b :=
    CenterQuotient.of FZ adj (CenterQuotient.to FZ adj a ⊗ CenterQuotient.to FZ adj b)
  vTensorHom a b c d :=
    qTensorHom FZ adj (CenterQuotient.to FZ adj a) (CenterQuotient.to FZ adj b)
      (CenterQuotient.to FZ adj c) (CenterQuotient.to FZ adj d)
  vTensorHom_id a b :=
    qTensorHom_id FZ adj (CenterQuotient.to FZ adj a) (CenterQuotient.to FZ adj b)
  vTensorHom_comp a b c d e f :=
    qTensorHom_comp FZ adj (CenterQuotient.to FZ adj a) (CenterQuotient.to FZ adj b)
      (CenterQuotient.to FZ adj c) (CenterQuotient.to FZ adj d)
      (CenterQuotient.to FZ adj e) (CenterQuotient.to FZ adj f)
  vAssociator a b c :=
    qForgetIso FZ adj (α_ (CenterQuotient.to FZ adj a) (CenterQuotient.to FZ adj b)
      (CenterQuotient.to FZ adj c))
  vLeftUnitor a := qForgetIso FZ adj (λ_ (CenterQuotient.to FZ adj a))
  vRightUnitor a := qForgetIso FZ adj (ρ_ (CenterQuotient.to FZ adj a))
  vAssociator_naturality a₁ b₁ c₁ a₂ b₂ c₂ := by
    let a₁' := CenterQuotient.to FZ adj a₁
    let a₂' := CenterQuotient.to FZ adj b₁
    let a₃' := CenterQuotient.to FZ adj c₁
    let b₁' := CenterQuotient.to FZ adj a₂
    let b₂' := CenterQuotient.to FZ adj b₂
    let b₃' := CenterQuotient.to FZ adj c₂
    let u₁ := CenterQuotient.of FZ adj a₁' ⟶[V] CenterQuotient.of FZ adj b₁'
    let u₂ := CenterQuotient.of FZ adj a₂' ⟶[V] CenterQuotient.of FZ adj b₂'
    let u₃ := CenterQuotient.of FZ adj a₃' ⟶[V] CenterQuotient.of FZ adj b₃'
    let fu₁ := (centerForgetComp FZ).obj u₁
    let fu₂ := (centerForgetComp FZ).obj u₂
    let fu₃ := (centerForgetComp FZ).obj u₃
    apply qMateSymm_injective FZ adj
    change qMateSymm FZ adj ((qTensorHom FZ adj a₁' b₁' a₂' b₂' ▷ u₃) ≫
          qTensorHom FZ adj (a₁' ⊗ a₂') (b₁' ⊗ b₂') a₃' b₃' ≫
        ePostComp (V := V) (CenterQuotient.of FZ adj ((a₁' ⊗ a₂') ⊗ a₃'))
          (homToOf (qForgetHom FZ adj (α_ b₁' b₂' b₃').hom))) =
      qMateSymm FZ adj ((α_ u₁ u₂ u₃).hom ≫
        (u₁ ◁ qTensorHom FZ adj a₂' b₂' a₃' b₃') ≫
          qTensorHom FZ adj a₁' b₁' (a₂' ⊗ a₃') (b₂' ⊗ b₃') ≫
        ePreComp (V := V) (homToOf (qForgetHom FZ adj (α_ a₁' a₂' a₃').hom))
          (CenterQuotient.of FZ adj (b₁' ⊗ (b₂' ⊗ b₃'))))
    rw [homToOf_qForgetHom, homToOf_qForgetHom,
      ← Category.assoc (qTensorHom FZ adj a₁' b₁' a₂' b₂' ▷ u₃), qMateSymm_comp_ePostComp,
      ← Category.assoc (u₁ ◁ _), ← Category.assoc (α_ u₁ u₂ u₃).hom, qMateSymm_comp_ePreComp,
      qMateSymm_comp_left FZ adj (α_ u₁ u₂ u₃).hom,
      ← tensorHom_id, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_qTensorHom, qMateSymm_id,
      ← id_tensorHom u₁, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_qTensorHom, qMateSymm_id]
    have hL : (((a₁' ⊗ a₂') ⊗ a₃') ◁ cDelta FZ (u₁ ⊗ u₂) u₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ a₃') _ fu₃).inv ≫
          (((α_ (a₁' ⊗ a₂') a₃' _).hom ≫
            ((a₁' ⊗ a₂') ◁ (cHalfBraid FZ (u₁ ⊗ u₂) a₃').hom) ≫
            (α_ (a₁' ⊗ a₂') _ a₃').inv) ▷ fu₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ _) a₃' fu₃).hom ≫
          ((((a₁' ⊗ a₂') ◁ cDelta FZ u₁ u₂ ≫ (α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ≫
              ((α_ a₁' a₂' fu₁).hom ≫ (a₁' ◁ (cHalfBraid FZ u₁ a₂').hom) ≫
                (α_ a₁' fu₁ a₂').inv) ▷ fu₂ ≫
              (α_ (a₁' ⊗ fu₁) a₂' fu₂).hom ≫ (qCounit FZ adj a₁' b₁' ⊗ₘ qCounit FZ adj a₂' b₂')) ⊗ₘ
            qCounit FZ adj a₃' b₃') ≫ (α_ b₁' b₂' b₃').hom) =
        (((a₁' ⊗ a₂') ⊗ a₃') ◁ (cDelta FZ (u₁ ⊗ u₂) u₃ ≫ (cDelta FZ u₁ u₂ ▷ fu₃))) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ a₃') (fu₁ ⊗ fu₂) fu₃).inv ≫
          (((α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ≫
            ((a₁' ⊗ a₂') ◁ ((α_ a₃' fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ a₃').hom ▷ fu₂) ≫
              (α_ fu₁ a₃' fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
              (α_ fu₁ fu₂ a₃').inv)) ≫
            (α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv) ▷ fu₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ (fu₁ ⊗ fu₂)) a₃' fu₃).hom ≫
          ((((α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ≫
              ((α_ a₁' a₂' fu₁).hom ≫ (a₁' ◁ (cHalfBraid FZ u₁ a₂').hom) ≫
                (α_ a₁' fu₁ a₂').inv) ▷ fu₂ ≫
              (α_ (a₁' ⊗ fu₁) a₂' fu₂).hom) ▷ (a₃' ⊗ fu₃)) ≫
            (α_ (a₁' ⊗ fu₁) (a₂' ⊗ fu₂) (a₃' ⊗ fu₃)).hom) ≫
          (qCounit FZ adj a₁' b₁' ⊗ₘ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃')) := by
      have hpull : (((a₁' ⊗ a₂') ◁ cDelta FZ u₁ u₂ ≫ (α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ≫
              ((α_ a₁' a₂' fu₁).hom ≫ (a₁' ◁ (cHalfBraid FZ u₁ a₂').hom) ≫
                (α_ a₁' fu₁ a₂').inv) ▷ fu₂ ≫
              (α_ (a₁' ⊗ fu₁) a₂' fu₂).hom ≫ (qCounit FZ adj a₁' b₁' ⊗ₘ qCounit FZ adj a₂' b₂')) ⊗ₘ
            qCounit FZ adj a₃' b₃') ≫ (α_ b₁' b₂' b₃').hom =
          (((a₁' ⊗ a₂') ◁ cDelta FZ u₁ u₂) ▷ (a₃' ⊗ fu₃)) ≫
            (((α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ≫
              ((α_ a₁' a₂' fu₁).hom ≫ (a₁' ◁ (cHalfBraid FZ u₁ a₂').hom) ≫
                (α_ a₁' fu₁ a₂').inv) ▷ fu₂ ≫
              (α_ (a₁' ⊗ fu₁) a₂' fu₂).hom) ▷ (a₃' ⊗ fu₃)) ≫
            (α_ (a₁' ⊗ fu₁) (a₂' ⊗ fu₂) (a₃' ⊗ fu₃)).hom ≫
            (qCounit FZ adj a₁' b₁' ⊗ₘ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃')) := by
        rw [tensorHom_def _ (qCounit FZ adj a₃' b₃')]
        simp only [comp_whiskerRight_assoc, Category.assoc]
        rw [← tensorHom_def_assoc (qCounit FZ adj a₁' b₁' ⊗ₘ qCounit FZ adj a₂' b₂'),
          associator_naturality]
      rw [hpull]
      have hcomm : (((α_ (a₁' ⊗ a₂') a₃' _).hom ≫
            ((a₁' ⊗ a₂') ◁ (cHalfBraid FZ (u₁ ⊗ u₂) a₃').hom) ≫
            (α_ (a₁' ⊗ a₂') _ a₃').inv) ▷ fu₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ _) a₃' fu₃).hom ≫
          (((a₁' ⊗ a₂') ◁ cDelta FZ u₁ u₂) ▷ (a₃' ⊗ fu₃)) =
        ((((a₁' ⊗ a₂') ⊗ a₃') ◁ cDelta FZ u₁ u₂) ▷ fu₃) ≫
          (((α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ≫
            ((a₁' ⊗ a₂') ◁ ((α_ a₃' fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ a₃').hom ▷ fu₂) ≫
              (α_ fu₁ a₃' fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
              (α_ fu₁ fu₂ a₃').inv)) ≫
            (α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv) ▷ fu₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ (fu₁ ⊗ fu₂)) a₃' fu₃).hom := by
        rw [← associator_naturality_left, ← comp_whiskerRight_assoc]
        have hc : ((α_ (a₁' ⊗ a₂') a₃' _).hom ≫
              ((a₁' ⊗ a₂') ◁ (cHalfBraid FZ (u₁ ⊗ u₂) a₃').hom) ≫
              (α_ (a₁' ⊗ a₂') _ a₃').inv) ≫ (((a₁' ⊗ a₂') ◁ cDelta FZ u₁ u₂) ▷ a₃') =
            (((a₁' ⊗ a₂') ⊗ a₃') ◁ cDelta FZ u₁ u₂) ≫
              (α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ≫
              ((a₁' ⊗ a₂') ◁ ((α_ a₃' fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ a₃').hom ▷ fu₂) ≫
                (α_ fu₁ a₃' fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
                (α_ fu₁ fu₂ a₃').inv)) ≫
              (α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv := by
          rw [Category.assoc, Category.assoc, ← associator_inv_naturality_middle,
            ← whiskerLeft_comp_assoc, ← cDelta_comm_halfBraid FZ u₁ u₂ a₃',
            whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
        rw [hc, comp_whiskerRight_assoc]
      rw [reassoc_of% hcomm, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
      simp only [Category.assoc]
      rfl
    have hR : ((α_ a₁' a₂' a₃').hom ▷ _) ≫
          ((a₁' ⊗ (a₂' ⊗ a₃')) ◁ (centerForgetComp FZ).map (α_ u₁ u₂ u₃).hom) ≫
          ((a₁' ⊗ (a₂' ⊗ a₃')) ◁ cDelta FZ u₁ (u₂ ⊗ u₃)) ≫
          (α_ (a₁' ⊗ (a₂' ⊗ a₃')) fu₁ _).inv ≫
          (((α_ a₁' (a₂' ⊗ a₃') fu₁).hom ≫
            (a₁' ◁ (cHalfBraid FZ u₁ (a₂' ⊗ a₃')).hom) ≫
            (α_ a₁' fu₁ (a₂' ⊗ a₃')).inv) ▷ _) ≫
          (α_ (a₁' ⊗ fu₁) (a₂' ⊗ a₃') _).hom ≫
          (qCounit FZ adj a₁' b₁' ⊗ₘ
            ((a₂' ⊗ a₃') ◁ cDelta FZ u₂ u₃ ≫ (α_ (a₂' ⊗ a₃') fu₂ fu₃).inv ≫
              ((α_ a₂' a₃' fu₂).hom ≫ (a₂' ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
                (α_ a₂' fu₂ a₃').inv) ▷ fu₃ ≫
              (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom ≫ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃'))) =
        (((a₁' ⊗ a₂') ⊗ a₃') ◁ (cDelta FZ (u₁ ⊗ u₂) u₃ ≫ (cDelta FZ u₁ u₂ ▷ fu₃) ≫
            (α_ fu₁ fu₂ fu₃).hom)) ≫
          ((α_ a₁' a₂' a₃').hom ▷ (fu₁ ⊗ (fu₂ ⊗ fu₃))) ≫
          (α_ (a₁' ⊗ (a₂' ⊗ a₃')) fu₁ (fu₂ ⊗ fu₃)).inv ≫
          (((α_ a₁' (a₂' ⊗ a₃') fu₁).hom ≫
            (a₁' ◁ (cHalfBraid FZ u₁ (a₂' ⊗ a₃')).hom) ≫
            (α_ a₁' fu₁ (a₂' ⊗ a₃')).inv) ▷ (fu₂ ⊗ fu₃)) ≫
          (α_ (a₁' ⊗ fu₁) (a₂' ⊗ a₃') (fu₂ ⊗ fu₃)).hom ≫
          ((a₁' ⊗ fu₁) ◁ ((α_ (a₂' ⊗ a₃') fu₂ fu₃).inv ≫
            ((α_ a₂' a₃' fu₂).hom ≫ (a₂' ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
              (α_ a₂' fu₂ a₃').inv) ▷ fu₃ ≫
            (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom)) ≫
          (qCounit FZ adj a₁' b₁' ⊗ₘ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃')) := by
      have hpull : (qCounit FZ adj a₁' b₁' ⊗ₘ
            ((a₂' ⊗ a₃') ◁ cDelta FZ u₂ u₃ ≫ (α_ (a₂' ⊗ a₃') fu₂ fu₃).inv ≫
              ((α_ a₂' a₃' fu₂).hom ≫ (a₂' ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
                (α_ a₂' fu₂ a₃').inv) ▷ fu₃ ≫
              (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom ≫ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃'))) =
          ((a₁' ⊗ fu₁) ◁ ((a₂' ⊗ a₃') ◁ cDelta FZ u₂ u₃)) ≫
            ((a₁' ⊗ fu₁) ◁ ((α_ (a₂' ⊗ a₃') fu₂ fu₃).inv ≫
              ((α_ a₂' a₃' fu₂).hom ≫ (a₂' ◁ (cHalfBraid FZ u₂ a₃').hom) ≫
                (α_ a₂' fu₂ a₃').inv) ▷ fu₃ ≫
              (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom)) ≫
            (qCounit FZ adj a₁' b₁' ⊗ₘ (qCounit FZ adj a₂' b₂' ⊗ₘ qCounit FZ adj a₃' b₃')) := by
        rw [tensorHom_def' (qCounit FZ adj a₁' b₁')]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [← tensorHom_def' (qCounit FZ adj a₁' b₁')]
      rw [hpull, ← associator_naturality_right_assoc, ← whisker_exchange_assoc _ (cDelta FZ u₂ u₃),
        ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _),
        cDelta_assoc FZ u₁ u₂ u₃, ← whisker_exchange_assoc (α_ a₁' a₂' a₃').hom]
    simp only [Category.assoc]
    rw [hL, hR]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [cHalfBraid_monoidal FZ u₁ a₂' a₃']
    let e12 := (cHalfBraid FZ u₁ a₂').hom
    let e13 := (cHalfBraid FZ u₁ a₃').hom
    let e23 := (cHalfBraid FZ u₂ a₃').hom
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hslide : (α_ ((a₁' ⊗ a₂') ⊗ a₃') (fu₁ ⊗ fu₂) fu₃).inv ≫
          ((α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ▷ fu₃) ≫
          (((a₁' ⊗ a₂') ◁ (α_ a₃' fu₁ fu₂).inv) ▷ fu₃) ≫
          (((a₁' ⊗ a₂') ◁ (e13 ▷ fu₂)) ▷ fu₃) ≫
          (((a₁' ⊗ a₂') ◁ (α_ fu₁ a₃' fu₂).hom) ▷ fu₃) ≫
          (((a₁' ⊗ a₂') ◁ (fu₁ ◁ e23)) ▷ fu₃) ≫
          (((a₁' ⊗ a₂') ◁ (α_ fu₁ fu₂ a₃').inv) ▷ fu₃) ≫
          ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv ▷ fu₃) ≫
          (α_ ((a₁' ⊗ a₂') ⊗ (fu₁ ⊗ fu₂)) a₃' fu₃).hom ≫
          ((α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ▷ (a₃' ⊗ fu₃)) ≫
          (((α_ a₁' a₂' fu₁).hom ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
          (((a₁' ◁ e12) ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
          (((α_ a₁' fu₁ a₂').inv ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
          ((α_ (a₁' ⊗ fu₁) a₂' fu₂).hom ▷ (a₃' ⊗ fu₃)) ≫
          (α_ (a₁' ⊗ fu₁) (a₂' ⊗ fu₂) (a₃' ⊗ fu₃)).hom =
        (((a₁' ⊗ a₂') ⊗ a₃') ◁ (α_ fu₁ fu₂ fu₃).hom) ≫
          ((α_ a₁' a₂' a₃').hom ▷ (fu₁ ⊗ (fu₂ ⊗ fu₃))) ≫
          (α_ (a₁' ⊗ (a₂' ⊗ a₃')) fu₁ (fu₂ ⊗ fu₃)).inv ≫
          ((α_ a₁' (a₂' ⊗ a₃') fu₁).hom ▷ (fu₂ ⊗ fu₃)) ≫
          ((a₁' ◁ (α_ a₂' a₃' fu₁).hom) ▷ (fu₂ ⊗ fu₃)) ≫
          ((a₁' ◁ (a₂' ◁ e13)) ▷ (fu₂ ⊗ fu₃)) ≫
          ((a₁' ◁ (α_ a₂' fu₁ a₃').inv) ▷ (fu₂ ⊗ fu₃)) ≫
          ((a₁' ◁ (e12 ▷ a₃')) ▷ (fu₂ ⊗ fu₃)) ≫
          ((a₁' ◁ (α_ fu₁ a₂' a₃').hom) ▷ (fu₂ ⊗ fu₃)) ≫
          ((α_ a₁' fu₁ (a₂' ⊗ a₃')).inv ▷ (fu₂ ⊗ fu₃)) ≫
          (α_ (a₁' ⊗ fu₁) (a₂' ⊗ a₃') (fu₂ ⊗ fu₃)).hom ≫
          ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ a₃') fu₂ fu₃).inv) ≫
          ((a₁' ⊗ fu₁) ◁ ((α_ a₂' a₃' fu₂).hom ▷ fu₃)) ≫
          ((a₁' ⊗ fu₁) ◁ ((a₂' ◁ e23) ▷ fu₃)) ≫
          ((a₁' ⊗ fu₁) ◁ ((α_ a₂' fu₂ a₃').inv ▷ fu₃)) ≫
          ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom) := by
      have hp1 : (α_ ((a₁' ⊗ a₂') ⊗ a₃') (fu₁ ⊗ fu₂) fu₃).inv ≫
            ((α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ▷ fu₃) ≫
            (((a₁' ⊗ a₂') ◁ (α_ a₃' fu₁ fu₂).inv) ▷ fu₃) ≫
            (((a₁' ⊗ a₂') ◁ (e13 ▷ fu₂)) ▷ fu₃) =
          (((a₁' ⊗ a₂') ⊗ a₃') ◁ (α_ fu₁ fu₂ fu₃).hom) ≫
            ((α_ a₁' a₂' a₃').hom ▷ (fu₁ ⊗ (fu₂ ⊗ fu₃))) ≫
            (α_ (a₁' ⊗ (a₂' ⊗ a₃')) fu₁ (fu₂ ⊗ fu₃)).inv ≫
            ((α_ a₁' (a₂' ⊗ a₃') fu₁).hom ▷ (fu₂ ⊗ fu₃)) ≫
            ((a₁' ◁ (α_ a₂' a₃' fu₁).hom) ▷ (fu₂ ⊗ fu₃)) ≫
            ((a₁' ◁ (a₂' ◁ e13)) ▷ (fu₂ ⊗ fu₃)) ≫
            ((a₁' ◁ (α_ a₂' fu₁ a₃').inv) ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' (a₂' ⊗ fu₁) a₃').inv ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' a₂' fu₁).inv ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
            (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).hom ≫
            ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).inv ≫
            (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).hom ≫
            (a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).inv ≫
            (α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).inv ≫
            (((a₁' ⊗ a₂') ◁ (α_ fu₁ a₃' fu₂).inv) ▷ fu₃) := by
        have hm : (((a₁' ⊗ a₂') ◁ (e13 ▷ fu₂)) ▷ fu₃) =
            ((α_ a₁' a₂' ((a₃' ⊗ fu₁) ⊗ fu₂)).hom ▷ fu₃) ≫
              ((a₁' ◁ (α_ a₂' (a₃' ⊗ fu₁) fu₂).inv) ▷ fu₃) ≫
              ((a₁' ◁ ((a₂' ◁ e13) ▷ fu₂)) ▷ fu₃) ≫
              ((a₁' ◁ (α_ a₂' (fu₁ ⊗ a₃') fu₂).hom) ▷ fu₃) ≫
              ((α_ a₁' a₂' ((fu₁ ⊗ a₃') ⊗ fu₂)).inv ▷ fu₃) := by monoidal
        rw [hm]
        have hm2 : ((a₁' ◁ ((a₂' ◁ e13) ▷ fu₂)) ▷ fu₃) =
            ((α_ a₁' (a₂' ⊗ (a₃' ⊗ fu₁)) fu₂).inv ▷ fu₃) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ (a₃' ⊗ fu₁))) fu₂ fu₃).hom ≫
              ((a₁' ◁ (a₂' ◁ e13)) ▷ (fu₂ ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ (fu₁ ⊗ a₃'))) fu₂ fu₃).inv ≫
              ((α_ a₁' (a₂' ⊗ (fu₁ ⊗ a₃')) fu₂).hom ▷ fu₃) := by monoidal
        rw [hm2]
        have hpre : (α_ ((a₁' ⊗ a₂') ⊗ a₃') (fu₁ ⊗ fu₂) fu₃).inv ≫
              ((α_ (a₁' ⊗ a₂') a₃' (fu₁ ⊗ fu₂)).hom ▷ fu₃) ≫
              (((a₁' ⊗ a₂') ◁ (α_ a₃' fu₁ fu₂).inv) ▷ fu₃) ≫
              ((α_ a₁' a₂' ((a₃' ⊗ fu₁) ⊗ fu₂)).hom ▷ fu₃) ≫
              ((a₁' ◁ (α_ a₂' (a₃' ⊗ fu₁) fu₂).inv) ▷ fu₃) ≫
              ((α_ a₁' (a₂' ⊗ (a₃' ⊗ fu₁)) fu₂).inv ▷ fu₃) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ (a₃' ⊗ fu₁))) fu₂ fu₃).hom =
            (((a₁' ⊗ a₂') ⊗ a₃') ◁ (α_ fu₁ fu₂ fu₃).hom) ≫
              ((α_ a₁' a₂' a₃').hom ▷ (fu₁ ⊗ (fu₂ ⊗ fu₃))) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ a₃')) fu₁ (fu₂ ⊗ fu₃)).inv ≫
              ((α_ a₁' (a₂' ⊗ a₃') fu₁).hom ▷ (fu₂ ⊗ fu₃)) ≫
              ((a₁' ◁ (α_ a₂' a₃' fu₁).hom) ▷ (fu₂ ⊗ fu₃)) := by monoidal
        have hpost : (α_ (a₁' ⊗ (a₂' ⊗ (fu₁ ⊗ a₃'))) fu₂ fu₃).inv ≫
              ((α_ a₁' (a₂' ⊗ (fu₁ ⊗ a₃')) fu₂).hom ▷ fu₃) ≫
              ((a₁' ◁ (α_ a₂' (fu₁ ⊗ a₃') fu₂).hom) ▷ fu₃) ≫
              ((α_ a₁' a₂' ((fu₁ ⊗ a₃') ⊗ fu₂)).inv ▷ fu₃) =
            ((a₁' ◁ (α_ a₂' fu₁ a₃').inv) ▷ (fu₂ ⊗ fu₃)) ≫
              ((α_ a₁' (a₂' ⊗ fu₁) a₃').inv ▷ (fu₂ ⊗ fu₃)) ≫
              ((α_ a₁' a₂' fu₁).inv ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
              (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).hom ≫
              ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).inv ≫
              (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).hom ≫
              (a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).inv ≫
              (α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).inv ≫
              (((a₁' ⊗ a₂') ◁ (α_ fu₁ a₃' fu₂).inv) ▷ fu₃) := by monoidal
        simp only [Category.assoc]
        rw [reassoc_of% hpre, hpost]
      rw [reassoc_of% hp1]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      have hcan : (((a₁' ⊗ a₂') ◁ (α_ fu₁ a₃' fu₂).inv) ▷ fu₃) ≫
            (((a₁' ⊗ a₂') ◁ (α_ fu₁ a₃' fu₂).hom) ▷ fu₃) = 𝟙 _ := by
        rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
          id_whiskerRight]
      rw [reassoc_of% hcan]
      have hp2 : (((a₁' ⊗ a₂') ◁ (fu₁ ◁ e23)) ▷ fu₃) ≫
            (((a₁' ⊗ a₂') ◁ (α_ fu₁ fu₂ a₃').inv) ▷ fu₃) ≫
            ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv ▷ fu₃) ≫
            (α_ ((a₁' ⊗ a₂') ⊗ (fu₁ ⊗ fu₂)) a₃' fu₃).hom ≫
            ((α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ▷ (a₃' ⊗ fu₃)) ≫
            (((α_ a₁' a₂' fu₁).hom ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
            (((a₁' ◁ e12) ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
            (((α_ a₁' fu₁ a₂').inv ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
            ((α_ (a₁' ⊗ fu₁) a₂' fu₂).hom ▷ (a₃' ⊗ fu₃)) ≫
            (α_ (a₁' ⊗ fu₁) (a₂' ⊗ fu₂) (a₃' ⊗ fu₃)).hom =
          ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).hom) ≫
            ((a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).hom) ≫
            (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).inv ≫
            ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).hom ≫
            (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).inv ≫
            ((α_ a₁' a₂' fu₁).hom ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' (a₂' ⊗ fu₁) a₃').hom ▷ (fu₂ ⊗ fu₃)) ≫
            ((a₁' ◁ (e12 ▷ a₃')) ▷ (fu₂ ⊗ fu₃)) ≫
            ((a₁' ◁ (α_ fu₁ a₂' a₃').hom) ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' fu₁ (a₂' ⊗ a₃')).inv ▷ (fu₂ ⊗ fu₃)) ≫
            (α_ (a₁' ⊗ fu₁) (a₂' ⊗ a₃') (fu₂ ⊗ fu₃)).hom ≫
            ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ a₃') fu₂ fu₃).inv) ≫
            ((a₁' ⊗ fu₁) ◁ ((α_ a₂' a₃' fu₂).hom ▷ fu₃)) ≫
            ((a₁' ⊗ fu₁) ◁ ((a₂' ◁ e23) ▷ fu₃)) ≫
            ((a₁' ⊗ fu₁) ◁ ((α_ a₂' fu₂ a₃').inv ▷ fu₃)) ≫
            ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom) := by
        have hmL : (((a₁' ⊗ a₂') ◁ (fu₁ ◁ e23)) ▷ fu₃) ≫
              (((a₁' ⊗ a₂') ◁ (α_ fu₁ fu₂ a₃').inv) ▷ fu₃) ≫
              ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ fu₂) a₃').inv ▷ fu₃) ≫
              (α_ ((a₁' ⊗ a₂') ⊗ (fu₁ ⊗ fu₂)) a₃' fu₃).hom ≫
              ((α_ (a₁' ⊗ a₂') fu₁ fu₂).inv ▷ (a₃' ⊗ fu₃)) ≫
              (((α_ a₁' a₂' fu₁).hom ▷ fu₂) ▷ (a₃' ⊗ fu₃)) =
            ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).hom) ≫
              ((a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).hom) ≫
              (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).inv ≫
              ((α_ a₁' a₂' fu₁).hom ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) ≫
              ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (e23 ▷ fu₃)) ≫
              ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (α_ fu₂ a₃' fu₃).hom) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ fu₁)) fu₂ (a₃' ⊗ fu₃)).inv := by monoidal
        rw [reassoc_of% hmL]
        have hswap : ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (e23 ▷ fu₃)) ≫
              ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (α_ fu₂ a₃' fu₃).hom) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ fu₁)) fu₂ (a₃' ⊗ fu₃)).inv ≫
              (((a₁' ◁ e12) ▷ fu₂) ▷ (a₃' ⊗ fu₃)) =
            ((a₁' ◁ e12) ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) ≫
              ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (e23 ▷ fu₃)) ≫
              ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (α_ fu₂ a₃' fu₃).hom) ≫
              (α_ (a₁' ⊗ (fu₁ ⊗ a₂')) fu₂ (a₃' ⊗ fu₃)).inv := by
          rw [← associator_inv_naturality_left,
            ← whisker_exchange_assoc (a₁' ◁ e12),
            ← whisker_exchange_assoc (a₁' ◁ e12)]
        rw [reassoc_of% hswap]
        have hpostL : ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (e23 ▷ fu₃)) ≫
              ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (α_ fu₂ a₃' fu₃).hom) ≫
              (α_ (a₁' ⊗ (fu₁ ⊗ a₂')) fu₂ (a₃' ⊗ fu₃)).inv ≫
              (((α_ a₁' fu₁ a₂').inv ▷ fu₂) ▷ (a₃' ⊗ fu₃)) ≫
              ((α_ (a₁' ⊗ fu₁) a₂' fu₂).hom ▷ (a₃' ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ fu₁) (a₂' ⊗ fu₂) (a₃' ⊗ fu₃)).hom =
            ((α_ a₁' fu₁ a₂').inv ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ fu₁) a₂' ((a₃' ⊗ fu₂) ⊗ fu₃)).hom ≫
              ((a₁' ⊗ fu₁) ◁ (α_ a₂' (a₃' ⊗ fu₂) fu₃).inv) ≫
              ((a₁' ⊗ fu₁) ◁ ((a₂' ◁ e23) ▷ fu₃)) ≫
              ((a₁' ⊗ fu₁) ◁ ((α_ a₂' fu₂ a₃').inv ▷ fu₃)) ≫
              ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ fu₂) a₃' fu₃).hom) := by monoidal
        rw [hpostL]
        have hpreR : ((a₁' ◁ (e12 ▷ a₃')) ▷ (fu₂ ⊗ fu₃)) =
            ((α_ a₁' (a₂' ⊗ fu₁) a₃').inv ▷ (fu₂ ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ fu₁)) a₃' (fu₂ ⊗ fu₃)).hom ≫
              ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (α_ a₃' fu₂ fu₃).inv) ≫
              ((a₁' ◁ e12) ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) ≫
              ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (α_ a₃' fu₂ fu₃).hom) ≫
              (α_ (a₁' ⊗ (fu₁ ⊗ a₂')) a₃' (fu₂ ⊗ fu₃)).inv ≫
              ((α_ a₁' (fu₁ ⊗ a₂') a₃').hom ▷ (fu₂ ⊗ fu₃)) := by monoidal
        rw [reassoc_of% hpreR]
        have hleft : ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).hom) ≫
              ((a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).hom) ≫
              (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).inv ≫
              ((α_ a₁' a₂' fu₁).hom ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) =
            ((α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).hom) ≫
              ((a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).hom) ≫
              (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).inv ≫
              ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).hom ≫
              (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).inv ≫
              ((α_ a₁' a₂' fu₁).hom ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
              ((α_ a₁' (a₂' ⊗ fu₁) a₃').hom ▷ (fu₂ ⊗ fu₃)) ≫
              ((α_ a₁' (a₂' ⊗ fu₁) a₃').inv ▷ (fu₂ ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ (a₂' ⊗ fu₁)) a₃' (fu₂ ⊗ fu₃)).hom ≫
              ((a₁' ⊗ (a₂' ⊗ fu₁)) ◁ (α_ a₃' fu₂ fu₃).inv) := by monoidal
        have hright : ((α_ a₁' fu₁ a₂').inv ▷ ((a₃' ⊗ fu₂) ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ fu₁) a₂' ((a₃' ⊗ fu₂) ⊗ fu₃)).hom ≫
              ((a₁' ⊗ fu₁) ◁ (α_ a₂' (a₃' ⊗ fu₂) fu₃).inv) =
            ((a₁' ⊗ (fu₁ ⊗ a₂')) ◁ (α_ a₃' fu₂ fu₃).hom) ≫
              (α_ (a₁' ⊗ (fu₁ ⊗ a₂')) a₃' (fu₂ ⊗ fu₃)).inv ≫
              ((α_ a₁' (fu₁ ⊗ a₂') a₃').hom ▷ (fu₂ ⊗ fu₃)) ≫
              ((a₁' ◁ (α_ fu₁ a₂' a₃').hom) ▷ (fu₂ ⊗ fu₃)) ≫
              ((α_ a₁' fu₁ (a₂' ⊗ a₃')).inv ▷ (fu₂ ⊗ fu₃)) ≫
              (α_ (a₁' ⊗ fu₁) (a₂' ⊗ a₃') (fu₂ ⊗ fu₃)).hom ≫
              ((a₁' ⊗ fu₁) ◁ (α_ (a₂' ⊗ a₃') fu₂ fu₃).inv) ≫
              ((a₁' ⊗ fu₁) ◁ ((α_ a₂' a₃' fu₂).hom ▷ fu₃)) := by monoidal
        rw [reassoc_of% hleft]
        congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
        congr 1
        rw [reassoc_of% hright]
      rw [hp2]
      have hcancel : ((α_ a₁' (a₂' ⊗ fu₁) a₃').inv ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' a₂' fu₁).inv ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
            (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).hom ≫
            ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).inv ≫
            (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).hom ≫
            (a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).inv ≫
            (α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).inv ≫
            (α_ (a₁' ⊗ a₂') (fu₁ ⊗ (a₃' ⊗ fu₂)) fu₃).hom ≫
            ((a₁' ⊗ a₂') ◁ (α_ fu₁ (a₃' ⊗ fu₂) fu₃).hom) ≫
            (α_ (a₁' ⊗ a₂') fu₁ ((a₃' ⊗ fu₂) ⊗ fu₃)).inv ≫
            ((a₁' ⊗ a₂') ⊗ fu₁) ◁ (α_ a₃' fu₂ fu₃).hom ≫
            (α_ ((a₁' ⊗ a₂') ⊗ fu₁) a₃' (fu₂ ⊗ fu₃)).inv ≫
            ((α_ a₁' a₂' fu₁).hom ▷ a₃' ▷ (fu₂ ⊗ fu₃)) ≫
            ((α_ a₁' (a₂' ⊗ fu₁) a₃').hom ▷ (fu₂ ⊗ fu₃)) = 𝟙 _ := by monoidal
      rw [reassoc_of% hcancel]
    rw [reassoc_of% hslide]
  vLeftUnitor_naturality a b := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let u := CenterQuotient.of FZ adj a' ⟶[V] CenterQuotient.of FZ adj b'
    let fu := (centerForgetComp FZ).obj u
    apply qMateSymm_injective FZ adj
    change qMateSymm FZ adj ((λ_ u).inv ≫
          (eId V (CenterQuotient.of FZ adj (𝟙_ T)) ▷ u) ≫
          qTensorHom FZ adj (𝟙_ T) (𝟙_ T) a' b' ≫
        ePostComp (V := V) (CenterQuotient.of FZ adj (𝟙_ T ⊗ a'))
          (homToOf (qForgetHom FZ adj (λ_ b').hom))) =
      qMateSymm FZ adj (ePreComp (V := V) (homToOf (qForgetHom FZ adj (λ_ a').hom))
        (CenterQuotient.of FZ adj b'))
    rw [homToOf_qForgetHom, homToOf_qForgetHom,
      ← Category.assoc (eId V (CenterQuotient.of FZ adj (𝟙_ T)) ▷ u),
      ← Category.assoc (λ_ u).inv, qMateSymm_comp_ePostComp,
      ← Category.id_comp (ePreComp _ _), qMateSymm_comp_ePreComp, qMateSymm_id,
      qMateSymm_comp_left, ← tensorHom_id, qMateSymm_tensorHom_comp_qTensorHom,
      qMateSymm_eId, qMateSymm_id]
    have h1 : (((α_ (𝟙_ T) a' _).hom ≫ (𝟙_ T ◁ (cHalfBraid FZ (𝟙_ V) a').hom) ≫
          (α_ (𝟙_ T) _ a').inv) ▷ fu) ≫
        (α_ (𝟙_ T ⊗ _) a' fu).hom ≫ (((𝟙_ T ◁ cEta FZ) ≫ (ρ_ (𝟙_ T)).hom) ⊗ₘ qCounit FZ adj a' b') ≫
        (λ_ b').hom =
      (((𝟙_ T ⊗ a') ◁ cEta FZ) ▷ fu) ≫
        ((α_ (𝟙_ T) a' (𝟙_ T)).hom ≫ (𝟙_ T ◁ ((ρ_ a').hom ≫ (λ_ a').inv)) ≫
          (α_ (𝟙_ T) (𝟙_ T) a').inv ≫ ((ρ_ (𝟙_ T)).hom ▷ a')) ▷ fu ≫
        (α_ (𝟙_ T) a' fu).hom ≫ (𝟙_ T ◁ qCounit FZ adj a' b') ≫ (λ_ b').hom := by
      rw [tensorHom_def _ (qCounit FZ adj a' b'), Category.assoc,
        ← associator_naturality_left_assoc]
      have hcomm : (((α_ (𝟙_ T) a' _).hom ≫ (𝟙_ T ◁ (cHalfBraid FZ (𝟙_ V) a').hom) ≫
              (α_ (𝟙_ T) _ a').inv) ▷ fu) ≫
            ((((𝟙_ T ◁ cEta FZ) ≫ (ρ_ (𝟙_ T)).hom) ▷ a') ▷ fu) =
          (((𝟙_ T ⊗ a') ◁ cEta FZ) ▷ fu) ≫
            ((α_ (𝟙_ T) a' (𝟙_ T)).hom ≫ (𝟙_ T ◁ ((ρ_ a').hom ≫ (λ_ a').inv)) ≫
              (α_ (𝟙_ T) (𝟙_ T) a').inv ≫ ((ρ_ (𝟙_ T)).hom ▷ a')) ▷ fu := by
        rw [← comp_whiskerRight, ← comp_whiskerRight]
        congr 1
        simp only [Category.assoc]
        rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
          ← cEta_comm_halfBraid, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
      rw [reassoc_of% hcomm]
    simp only [Category.assoc]
    rw [h1, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _),
      cDelta_left_unitality]
    rw [leftUnitor_naturality (qCounit FZ adj a' b')]
    have hcoh : (𝟙_ T ⊗ a') ◁ (λ_ fu).inv ≫ (α_ (𝟙_ T ⊗ a') (𝟙_ T) fu).inv ≫
          ((α_ (𝟙_ T) a' (𝟙_ T)).hom ≫ (𝟙_ T ◁ ((ρ_ a').hom ≫ (λ_ a').inv)) ≫
            (α_ (𝟙_ T) (𝟙_ T) a').inv ≫ ((ρ_ (𝟙_ T)).hom ▷ a')) ▷ fu ≫
          (α_ (𝟙_ T) a' fu).hom ≫ (λ_ (a' ⊗ fu)).hom =
        (λ_ a').hom ▷ fu := by monoidal
    rw [reassoc_of% hcoh]
  vRightUnitor_naturality a b := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let u := CenterQuotient.of FZ adj a' ⟶[V] CenterQuotient.of FZ adj b'
    let fu := (centerForgetComp FZ).obj u
    apply qMateSymm_injective FZ adj
    change qMateSymm FZ adj ((ρ_ u).inv ≫
          (u ◁ eId V (CenterQuotient.of FZ adj (𝟙_ T))) ≫
          qTensorHom FZ adj a' b' (𝟙_ T) (𝟙_ T) ≫
        ePostComp (V := V) (CenterQuotient.of FZ adj (a' ⊗ 𝟙_ T))
          (homToOf (qForgetHom FZ adj (ρ_ b').hom))) =
      qMateSymm FZ adj (ePreComp (V := V) (homToOf (qForgetHom FZ adj (ρ_ a').hom))
        (CenterQuotient.of FZ adj b'))
    rw [homToOf_qForgetHom, homToOf_qForgetHom,
      ← Category.assoc (u ◁ eId V (CenterQuotient.of FZ adj (𝟙_ T))),
      ← Category.assoc (ρ_ u).inv, qMateSymm_comp_ePostComp,
      ← Category.id_comp (ePreComp _ _), qMateSymm_comp_ePreComp, qMateSymm_id,
      qMateSymm_comp_left, ← id_tensorHom u, qMateSymm_tensorHom_comp_qTensorHom,
      qMateSymm_eId, qMateSymm_id]
    rw [cHalfBraid_unit FZ u]
    have h1 : (α_ (a' ⊗ fu) (𝟙_ T) _).hom ≫
          (qCounit FZ adj a' b' ⊗ₘ ((𝟙_ T ◁ cEta FZ) ≫ (ρ_ (𝟙_ T)).hom)) ≫ (ρ_ b').hom =
        ((a' ⊗ fu) ⊗ 𝟙_ T) ◁ cEta FZ ≫ (α_ (a' ⊗ fu) (𝟙_ T) (𝟙_ T)).hom ≫
          ((a' ⊗ fu) ◁ (ρ_ (𝟙_ T)).hom) ≫ (ρ_ (a' ⊗ fu)).hom ≫ qCounit FZ adj a' b' := by
      rw [tensorHom_def' (qCounit FZ adj a' b'), whiskerLeft_comp_assoc]
      simp only [Category.assoc]
      rw [← associator_naturality_right_assoc, rightUnitor_naturality]
    simp only [Category.assoc]
    rw [h1,
      ← whisker_exchange_assoc _ (cEta FZ), ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc ((centerForgetComp FZ).map _), cDelta_right_unitality]
    have hcoh : ((a' ⊗ 𝟙_ T) ◁ (ρ_ fu).inv) ≫ (α_ (a' ⊗ 𝟙_ T) fu (𝟙_ T)).inv ≫
          (((α_ a' (𝟙_ T) fu).hom ≫ (a' ◁ ((λ_ fu).hom ≫ (ρ_ fu).inv)) ≫
            (α_ a' fu (𝟙_ T)).inv) ▷ 𝟙_ T) ≫
          (α_ (a' ⊗ fu) (𝟙_ T) (𝟙_ T)).hom ≫ ((a' ⊗ fu) ◁ (ρ_ (𝟙_ T)).hom) ≫
          (ρ_ (a' ⊗ fu)).hom =
        (ρ_ a').hom ▷ fu := by monoidal
    rw [reassoc_of% hcoh]
  vPentagon a b c d := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let d' := CenterQuotient.to FZ adj d
    have hL1 : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (qForgetIso FZ adj (α_ a' b' c')).hom ⊗ₘ
            eId V (CenterQuotient.of FZ adj d')) ≫
          qTensorHom FZ adj ((a' ⊗ b') ⊗ c') (a' ⊗ (b' ⊗ c')) d' d') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (((a' ⊗ b') ⊗ c') ⊗ d')) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj ((a' ⊗ (b' ⊗ c')) ⊗ d'))) =
        qForgetHom FZ adj ((α_ a' b' c').hom ▷ d') := by
      apply forgetEnrichment_hom_ext (V := V)
      rw [ForgetEnrichment.homTo_homOf]
      change (λ_ (𝟙_ V)).inv ≫ (homToOf (qForgetHom FZ adj (α_ a' b' c').hom) ⊗ₘ
          eId V (CenterQuotient.of FZ adj d')) ≫ qTensorHom FZ adj _ _ d' d' =
        homToOf (qForgetHom FZ adj ((α_ a' b' c').hom ▷ d'))
      rw [homToOf_qForgetHom, homToOf_qForgetHom, ← qHomToV_id FZ adj d', ← tensorHom_id,
        qHomToV_tensorHom]
    have hL2 : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
            ForgetEnrichment.homTo V (qForgetIso FZ adj (α_ b' c' d')).hom) ≫
          qTensorHom FZ adj a' a' ((b' ⊗ c') ⊗ d') (b' ⊗ (c' ⊗ d'))) :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ ((b' ⊗ c') ⊗ d'))) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ (b' ⊗ (c' ⊗ d'))))) =
        qForgetHom FZ adj (a' ◁ (α_ b' c' d').hom) := by
      apply forgetEnrichment_hom_ext (V := V)
      rw [ForgetEnrichment.homTo_homOf]
      change (λ_ (𝟙_ V)).inv ≫ (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
          homToOf (qForgetHom FZ adj (α_ b' c' d').hom)) ≫ qTensorHom FZ adj a' a' _ _ =
        homToOf (qForgetHom FZ adj (a' ◁ (α_ b' c' d').hom))
      rw [homToOf_qForgetHom, homToOf_qForgetHom, ← qHomToV_id FZ adj a', ← id_tensorHom,
        qHomToV_tensorHom]
    change (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (qForgetIso FZ adj (α_ a' b' c')).hom ⊗ₘ
            eId V (CenterQuotient.of FZ adj d')) ≫
          qTensorHom FZ adj ((a' ⊗ b') ⊗ c') (a' ⊗ (b' ⊗ c')) d' d') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (((a' ⊗ b') ⊗ c') ⊗ d')) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj ((a' ⊗ (b' ⊗ c')) ⊗ d'))) ≫
        qForgetHom FZ adj (α_ a' (b' ⊗ c') d').hom ≫
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
            ForgetEnrichment.homTo V (qForgetIso FZ adj (α_ b' c' d')).hom) ≫
          qTensorHom FZ adj a' a' ((b' ⊗ c') ⊗ d') (b' ⊗ (c' ⊗ d'))) :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ ((b' ⊗ c') ⊗ d'))) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ (b' ⊗ (c' ⊗ d'))))) =
      qForgetHom FZ adj (α_ (a' ⊗ b') c' d').hom ≫ qForgetHom FZ adj (α_ a' b' (c' ⊗ d')).hom
    rw [hL1, hL2, ← qForgetHom_comp, ← qForgetHom_comp, ← qForgetHom_comp]
    exact congrArg (qForgetHom FZ adj) (pentagon a' b' c' d')
  vTriangle a b := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    have hL : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
            ForgetEnrichment.homTo V (qForgetIso FZ adj (λ_ b')).hom) ≫
          qTensorHom FZ adj a' a' (𝟙_ T ⊗ b') b') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ (𝟙_ T ⊗ b'))) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ b'))) =
        qForgetHom FZ adj (a' ◁ (λ_ b').hom) := by
      apply forgetEnrichment_hom_ext (V := V)
      rw [ForgetEnrichment.homTo_homOf]
      change (λ_ (𝟙_ V)).inv ≫ (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
          homToOf (qForgetHom FZ adj (λ_ b').hom)) ≫ qTensorHom FZ adj a' a' _ _ =
        homToOf (qForgetHom FZ adj (a' ◁ (λ_ b').hom))
      rw [homToOf_qForgetHom, homToOf_qForgetHom, ← qHomToV_id FZ adj a', ← id_tensorHom,
        qHomToV_tensorHom]
    have hR : (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (qForgetIso FZ adj (ρ_ a')).hom ⊗ₘ
            eId V (CenterQuotient.of FZ adj b')) ≫
          qTensorHom FZ adj (a' ⊗ 𝟙_ T) a' b' b') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj ((a' ⊗ 𝟙_ T) ⊗ b')) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ b'))) =
        qForgetHom FZ adj ((ρ_ a').hom ▷ b') := by
      apply forgetEnrichment_hom_ext (V := V)
      rw [ForgetEnrichment.homTo_homOf]
      change (λ_ (𝟙_ V)).inv ≫ (homToOf (qForgetHom FZ adj (ρ_ a').hom) ⊗ₘ
          eId V (CenterQuotient.of FZ adj b')) ≫ qTensorHom FZ adj _ _ b' b' =
        homToOf (qForgetHom FZ adj ((ρ_ a').hom ▷ b'))
      rw [homToOf_qForgetHom, homToOf_qForgetHom, ← qHomToV_id FZ adj b', ← tensorHom_id,
        qHomToV_tensorHom]
    change qForgetHom FZ adj (α_ a' (𝟙_ T) b').hom ≫
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V (CenterQuotient.of FZ adj a') ⊗ₘ
            ForgetEnrichment.homTo V (qForgetIso FZ adj (λ_ b')).hom) ≫
          qTensorHom FZ adj a' a' (𝟙_ T ⊗ b') b') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ (𝟙_ T ⊗ b'))) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ b'))) =
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (qForgetIso FZ adj (ρ_ a')).hom ⊗ₘ
            eId V (CenterQuotient.of FZ adj b')) ≫
          qTensorHom FZ adj (a' ⊗ 𝟙_ T) a' b' b') :
          ForgetEnrichment.of V (CenterQuotient.of FZ adj ((a' ⊗ 𝟙_ T) ⊗ b')) ⟶
            ForgetEnrichment.of V (CenterQuotient.of FZ adj (a' ⊗ b')))
    rw [hL, hR, ← qForgetHom_comp]
    exact congrArg (qForgetHom FZ adj) (triangle a' b')

/-- The underlying equivalence `T ≌ ForgetEnrichment V (CenterQuotient FZ adj)` (`T ≃ (T//F)^V`). -/
@[expose]
noncomputable def centerQuotientForgetEquiv :
    T ≌ ForgetEnrichment V (CenterQuotient FZ adj) :=
  moduleToForgetEquiv (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R) (qAdjL FZ adj)

/-- Core strong monoidal structure on `(centerQuotientForgetEquiv FZ adj).functor`. -/
@[expose]
noncomputable def centerQuotientForgetEquivCoreMonoidal :
    (centerQuotientForgetEquiv FZ adj).functor.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by
    intro X₁ X₂ f Y
    let ox₁ := ForgetEnrichment.of V (CenterQuotient.of FZ adj X₁)
    let ox₂ := ForgetEnrichment.of V (CenterQuotient.of FZ adj X₂)
    let oy := ForgetEnrichment.of V (CenterQuotient.of FZ adj Y)
    change (qForgetHom FZ adj f ▷ oy) ≫ 𝟙 (ox₂ ⊗ oy) =
      𝟙 (ox₁ ⊗ oy) ≫ (qForgetHom FZ adj (f ▷ Y) : ox₁ ⊗ oy ⟶ ox₂ ⊗ oy)
    rw [Category.comp_id, Category.id_comp]
    apply forgetEnrichment_hom_ext (V := V)
    change homToOf (qForgetHom FZ adj f ▷ oy) = homToOf (qForgetHom FZ adj (f ▷ Y))
    rw [homToOf_whiskerRight, homToOf_qForgetHom, homToOf_qForgetHom]
    change qHomToV FZ adj f ≫ (ρ_ _).inv ≫ (_ ◁ eId V (CenterQuotient.of FZ adj Y)) ≫
        qTensorHom FZ adj X₁ X₂ Y Y =
      qHomToV FZ adj (f ▷ Y)
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← qHomToV_id FZ adj Y]
    have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
    rw [hlr, qHomToV_tensorHom, tensorHom_id]
  μIso_hom_natural_right := by
    intro Y₁ Y₂ X g
    let ox := ForgetEnrichment.of V (CenterQuotient.of FZ adj X)
    let oy₁ := ForgetEnrichment.of V (CenterQuotient.of FZ adj Y₁)
    let oy₂ := ForgetEnrichment.of V (CenterQuotient.of FZ adj Y₂)
    change (ox ◁ qForgetHom FZ adj g) ≫ 𝟙 (ox ⊗ oy₂) =
      𝟙 (ox ⊗ oy₁) ≫ (qForgetHom FZ adj (X ◁ g) : ox ⊗ oy₁ ⟶ ox ⊗ oy₂)
    rw [Category.comp_id, Category.id_comp]
    apply forgetEnrichment_hom_ext (V := V)
    change homToOf (ox ◁ qForgetHom FZ adj g) = homToOf (qForgetHom FZ adj (X ◁ g))
    rw [homToOf_whiskerLeft, homToOf_qForgetHom, homToOf_qForgetHom]
    change qHomToV FZ adj g ≫ (λ_ _).inv ≫ (eId V (CenterQuotient.of FZ adj X) ▷ _) ≫
        qTensorHom FZ adj X X Y₁ Y₂ =
      qHomToV FZ adj (X ◁ g)
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, ← qHomToV_id FZ adj X,
      qHomToV_tensorHom, id_tensorHom]
  associativity X Y Z := by
    let ox := ForgetEnrichment.of V (CenterQuotient.of FZ adj X)
    let oy := ForgetEnrichment.of V (CenterQuotient.of FZ adj Y)
    let oz := ForgetEnrichment.of V (CenterQuotient.of FZ adj Z)
    change (𝟙 (ox ⊗ oy) ▷ oz) ≫ 𝟙 ((ox ⊗ oy) ⊗ oz) ≫ (α_ ox oy oz).hom =
      (α_ ox oy oz).hom ≫ (ox ◁ 𝟙 (oy ⊗ oz)) ≫ 𝟙 (ox ⊗ (oy ⊗ oz))
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
  left_unitality X := by
    let o1 := ForgetEnrichment.of V (CenterQuotient.of FZ adj (𝟙_ T))
    let ox := ForgetEnrichment.of V (CenterQuotient.of FZ adj X)
    change (λ_ ox).hom = (𝟙 o1 ▷ ox) ≫ 𝟙 (o1 ⊗ ox) ≫ (λ_ ox).hom
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]
  right_unitality X := by
    let o1 := ForgetEnrichment.of V (CenterQuotient.of FZ adj (𝟙_ T))
    let ox := ForgetEnrichment.of V (CenterQuotient.of FZ adj X)
    change (ρ_ ox).hom = (ox ◁ 𝟙 o1) ≫ 𝟙 (ox ⊗ o1) ≫ (ρ_ ox).hom
    rw [whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- The equivalence `T ≌ (T // F)^V` is strong monoidal (strict on objects). -/
noncomputable instance centerQuotientForgetEquivMonoidal :
    (centerQuotientForgetEquiv FZ adj).functor.Monoidal :=
  (centerQuotientForgetEquivCoreMonoidal FZ adj).toMonoidal

@[simp]
lemma centerQuotientForgetEquiv_ε :
    ε (centerQuotientForgetEquiv FZ adj).functor =
      𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj (𝟙_ T))) := by
  change (centerQuotientForgetEquivCoreMonoidal FZ adj).toMonoidal.toLaxMonoidal.ε = _
  rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_ε]; rfl

@[simp]
lemma centerQuotientForgetEquiv_μ (a b : T) :
    μ (centerQuotientForgetEquiv FZ adj).functor a b =
      𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj (a ⊗ b))) := by
  change (centerQuotientForgetEquivCoreMonoidal FZ adj).toMonoidal.toLaxMonoidal.μ a b = _
  rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_μ]; rfl

@[simp]
lemma centerQuotientForgetEquiv_η :
    η (centerQuotientForgetEquiv FZ adj).functor =
      𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj (𝟙_ T))) := by
  change (centerQuotientForgetEquivCoreMonoidal FZ adj).toMonoidal.toOplaxMonoidal.η = _
  rw [Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal, Functor.CoreMonoidal.toOplaxMonoidal_η]; rfl

@[simp]
lemma centerQuotientForgetEquiv_δ (a b : T) :
    δ (centerQuotientForgetEquiv FZ adj).functor a b =
      𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj (a ⊗ b))) := by
  change (centerQuotientForgetEquivCoreMonoidal FZ adj).toMonoidal.toOplaxMonoidal.δ a b = _
  rw [Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal, Functor.CoreMonoidal.toOplaxMonoidal_δ]; rfl

/-- The representable functor `repFunctor V (CenterQuotient FZ adj) (vUnit V)` admits left adjoint
`centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor`. -/
@[expose]
noncomputable def centerQuotientRepUnitAdj :
    centerForgetComp FZ ⋙ (centerQuotientForgetEquiv FZ adj).functor ⊣
      repFunctor V (CenterQuotient FZ adj) (VMonoidalCategory.vUnit V) :=
  (enrichedOfOplaxLeftAdj (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R) (qAdjL FZ adj)
      (CenterQuotient.of FZ adj (𝟙_ T))).ofNatIsoLeft
    (NatIso.ofComponents
      (fun v => (centerQuotientForgetEquiv FZ adj).functor.mapIso
        (λ_ ((centerForgetComp FZ).obj v)))
      (fun {u v} f => by
        change (centerQuotientForgetEquiv FZ adj).functor.map
            (𝟙_ T ◁ (centerForgetComp FZ).map f) ≫
            (centerQuotientForgetEquiv FZ adj).functor.map (λ_ ((centerForgetComp FZ).obj v)).hom =
          (centerQuotientForgetEquiv FZ adj).functor.map (λ_ ((centerForgetComp FZ).obj u)).hom ≫
            (centerQuotientForgetEquiv FZ adj).functor.map ((centerForgetComp FZ).map f)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          leftUnitor_naturality]))

omit [IsIso (η FZ)] in
/-- Evaluation of `qMateSymm ((vTensorLeft V a).map b c)`: equals
`(α_ a b F(b→c)).hom ≫ (a ◁ ev)`. -/
lemma qMateSymm_vTensorLeft_map (a b c : T) :
    qMateSymm FZ adj ((vTensorLeft V (CenterQuotient.of FZ adj a)).map
        (CenterQuotient.of FZ adj b) (CenterQuotient.of FZ adj c)) =
      (α_ a b ((centerForgetComp FZ).obj
          (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c))).hom ≫
        (a ◁ qCounit FZ adj b c) := by
  let u := CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c
  let fu := (centerForgetComp FZ).obj u
  let f1 := (centerForgetComp FZ).obj (𝟙_ V)
  change qMateSymm FZ adj ((λ_ u).inv ≫
      (eId V (CenterQuotient.of FZ adj a) ▷ u) ≫ qTensorHom FZ adj a a b c) = _
  rw [qMateSymm_comp_left, ← tensorHom_id, qMateSymm_tensorHom_comp_qTensorHom,
    qMateSymm_eId, qMateSymm_id]
  have h1 : (((α_ a b f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) b).hom) ≫ (α_ a f1 b).inv) ▷ fu) ≫
        (α_ (a ⊗ f1) b fu).hom ≫ (((a ◁ cEta FZ) ≫ (ρ_ a).hom) ⊗ₘ qCounit FZ adj b c) =
      (((a ⊗ b) ◁ cEta FZ) ▷ fu) ≫
        ((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
          ((ρ_ a).hom ▷ b)) ▷ fu ≫
        (α_ a b fu).hom ≫ (a ◁ qCounit FZ adj b c) := by
    rw [tensorHom_def _ (qCounit FZ adj b c), ← associator_naturality_left_assoc]
    have hc : (((α_ a b f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) b).hom) ≫ (α_ a f1 b).inv) ▷ fu) ≫
          ((((a ◁ cEta FZ) ≫ (ρ_ a).hom) ▷ b) ▷ fu) =
        (((a ⊗ b) ◁ cEta FZ) ▷ fu) ≫
          ((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
            ((ρ_ a).hom ▷ b)) ▷ fu := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
      simp only [Category.assoc]
      rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        ← cEta_comm_halfBraid, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
    rw [reassoc_of% hc]
  rw [h1, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _),
    cDelta_left_unitality]
  have hcoh : ((a ⊗ b) ◁ (λ_ fu).inv) ≫ (α_ (a ⊗ b) (𝟙_ T) fu).inv ≫
        ((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
          ((ρ_ a).hom ▷ b)) ▷ fu ≫ (α_ a b fu).hom =
      (α_ a b fu).hom := by monoidal
  rw [reassoc_of% hcoh]

omit [IsIso (η FZ)] in
/-- Evaluation of `qMateSymm ((vTensorRight V a).map b c)`: equals
`(α_ b a F(b→c)).hom ≫ (b ◁ e_{a, F(b→c)}) ≫ (α_ b F(b→c) a).inv ≫ (ev ▷ a)`. -/
lemma qMateSymm_vTensorRight_map (a b c : T) :
    qMateSymm FZ adj ((vTensorRight V (CenterQuotient.of FZ adj a)).map
        (CenterQuotient.of FZ adj b) (CenterQuotient.of FZ adj c)) =
      (α_ b a ((centerForgetComp FZ).obj
          (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c))).hom ≫
        (b ◁ (cHalfBraid FZ (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c) a).hom) ≫
        (α_ b ((centerForgetComp FZ).obj
          (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c)) a).inv ≫
        (qCounit FZ adj b c ▷ a) := by
  let u := CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c
  let fu := (centerForgetComp FZ).obj u
  let f1 := (centerForgetComp FZ).obj (𝟙_ V)
  change qMateSymm FZ adj ((ρ_ u).inv ≫
      (u ◁ eId V (CenterQuotient.of FZ adj a)) ≫ qTensorHom FZ adj b c a a) = _
  rw [qMateSymm_comp_left, ← id_tensorHom u, qMateSymm_tensorHom_comp_qTensorHom,
    qMateSymm_eId, qMateSymm_id]
  have h1 : (α_ (b ⊗ fu) a f1).hom ≫ (qCounit FZ adj b c ⊗ₘ ((a ◁ cEta FZ) ≫ (ρ_ a).hom)) =
      (((b ⊗ fu) ⊗ a) ◁ cEta FZ) ≫ (α_ (b ⊗ fu) a (𝟙_ T)).hom ≫
        ((b ⊗ fu) ◁ (ρ_ a).hom) ≫ (qCounit FZ adj b c ▷ a) := by
    rw [tensorHom_def' (qCounit FZ adj b c), whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc]
  rw [h1, ← whisker_exchange_assoc _ (cEta FZ), ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc ((centerForgetComp FZ).map _), cDelta_right_unitality]
  have hcoh : ((b ⊗ a) ◁ (ρ_ fu).inv) ≫ (α_ (b ⊗ a) fu (𝟙_ T)).inv ≫
        (((α_ b a fu).hom ≫ (b ◁ (cHalfBraid FZ u a).hom) ≫ (α_ b fu a).inv) ▷ 𝟙_ T) ≫
        (α_ (b ⊗ fu) a (𝟙_ T)).hom ≫ ((b ⊗ fu) ◁ (ρ_ a).hom) =
      (α_ b a fu).hom ≫ (b ◁ (cHalfBraid FZ u a).hom) ≫ (α_ b fu a).inv := by
    have h2 : ((b ⊗ a) ◁ (ρ_ fu).inv) ≫ (α_ (b ⊗ a) fu (𝟙_ T)).inv =
        (ρ_ ((b ⊗ a) ⊗ fu)).inv := by monoidal
    rw [reassoc_of% h2, ← rightUnitor_inv_naturality_assoc]
    have h3 : (ρ_ ((b ⊗ fu) ⊗ a)).inv ≫ (α_ (b ⊗ fu) a (𝟙_ T)).hom ≫
        ((b ⊗ fu) ◁ (ρ_ a).hom) = 𝟙 _ := by monoidal
    rw [h3, Category.comp_id]
  rw [reassoc_of% hcoh]

/-! ### Left-Closedness of `T // F` (Definition 6.15, Lemma 6.16, Proposition 6.17) -/

/-- Definition 6.15: The enriched internal hom functor `[a, -]` on `T // F`. -/
noncomputable def centerQuotientIhom (a : CenterQuotient FZ adj) :
    EnrichedFunctor V (CenterQuotient FZ adj) (CenterQuotient FZ adj) where
  obj b := CenterQuotient.of FZ adj ((ihom (CenterQuotient.to FZ adj a)).obj
    (CenterQuotient.to FZ adj b))
  map b c :=
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let u := CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj c'
    qMate FZ adj (MonoidalClosed.curry
      ((α_ a' ((ihom a').obj b') ((centerForgetComp FZ).obj u)).inv ≫
        ((ihom.ev a').app b' ▷ (centerForgetComp FZ).obj u) ≫ qCounit FZ adj b' c'))
  map_id b := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_eId]
    apply ((ihom.adjunction a').homEquiv _ _).symm.injective
    let ev : a' ⊗ (ihom a').obj b' ⟶ b' := (ihom.ev a').app b'
    change (a' ◁ (((ihom a').obj b' ◁ (centerForgetComp FZ).map
        (eId V (CenterQuotient.of FZ adj b'))) ≫
        MonoidalClosed.curry ((α_ a' ((ihom a').obj b') _).inv ≫
          (ev ▷ _) ≫ qCounit FZ adj b' b'))) ≫ ev =
      (a' ◁ (((ihom a').obj b' ◁ cEta FZ) ≫ (ρ_ ((ihom a').obj b')).hom)) ≫ ev
    rw [whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _),
      MonoidalClosed.uncurry_curry, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc ev, ← qMateSymm_eq FZ adj, qMateSymm_eId,
      ← whisker_exchange_assoc ev (cEta FZ), rightUnitor_naturality ev, whiskerLeft_comp_assoc]
    have hcoh : (a' ◁ ((ihom a').obj b' ◁ cEta FZ)) ≫ (α_ a' ((ihom a').obj b') (𝟙_ T)).inv ≫
          ((ρ_ (a' ⊗ (ihom a').obj b')).hom) =
        (a' ◁ ((ihom a').obj b' ◁ cEta FZ)) ≫ (a' ◁ (ρ_ ((ihom a').obj b')).hom) := by monoidal
    rw [← associator_inv_naturality_right_assoc, reassoc_of% hcoh]
  map_comp b c d := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let d' := CenterQuotient.to FZ adj d
    let u := CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj c'
    let v := CenterQuotient.of FZ adj c' ⟶[V] CenterQuotient.of FZ adj d'
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      qMateSymm_qMate, qMateSymm_qMate]
    apply ((ihom.adjunction a').homEquiv _ _).symm.injective
    let evb : a' ⊗ (ihom a').obj b' ⟶ b' := (ihom.ev a').app b'
    let evc : a' ⊗ (ihom a').obj c' ⟶ c' := (ihom.ev a').app c'
    let evd : a' ⊗ (ihom a').obj d' ⟶ d' := (ihom.ev a').app d'
    change (a' ◁ (((ihom a').obj b' ◁ (centerForgetComp FZ).map
        (eComp V (CenterQuotient.of FZ adj b') (CenterQuotient.of FZ adj c')
          (CenterQuotient.of FZ adj d'))) ≫
        MonoidalClosed.curry ((α_ a' ((ihom a').obj b') _).inv ≫
          (evb ▷ _) ≫ qCounit FZ adj b' d'))) ≫ evd =
      (a' ◁ (((ihom a').obj b' ◁ cDelta FZ u v) ≫ (α_ ((ihom a').obj b') fu fv).inv ≫
        (MonoidalClosed.curry ((α_ a' ((ihom a').obj b') fu).inv ≫
          (evb ▷ fu) ≫ qCounit FZ adj b' c') ▷ fv) ≫
        MonoidalClosed.curry ((α_ a' ((ihom a').obj c') fv).inv ≫
          (evc ▷ fv) ≫ qCounit FZ adj c' d'))) ≫ evd
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc evb,
      ← qMateSymm_eq FZ adj, qMateSymm_eComp]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    rw [← whisker_exchange_assoc evb (cDelta FZ u v),
      ← associator_inv_naturality_right_assoc]
    have hcoh : (α_ a' ((ihom a').obj b') (fu ⊗ fv)).inv ≫
          ((evb ▷ (fu ⊗ fv)) ≫ (α_ b' fu fv).inv) =
        (a' ◁ (α_ ((ihom a').obj b') fu fv).inv) ≫
          (α_ a' (((ihom a').obj b') ⊗ fu) fv).inv ≫
          ((α_ a' ((ihom a').obj b') fu).inv ▷ fv) ≫ ((evb ▷ fu) ▷ fv) := by
      rw [associator_inv_naturality_left]
      have hp : (α_ a' ((ihom a').obj b') (fu ⊗ fv)).inv ≫
            (α_ (a' ⊗ (ihom a').obj b') fu fv).inv =
          (a' ◁ (α_ ((ihom a').obj b') fu fv).inv) ≫
            (α_ a' (((ihom a').obj b') ⊗ fu) fv).inv ≫
            ((α_ a' ((ihom a').obj b') fu).inv ▷ fv) := by monoidal
      rw [reassoc_of% hp]
    rw [reassoc_of% hcoh]

/-- Lemma 6.16 (`lem:UnderlyingAdjunctionOfTensorInT`): Under `T ≌ (T // F)^V`, the underlying
functor `[a, -]^V` agrees with `ihom a : T ⥤ T`, so `(a ⊗ -)^V ⊣ [a, -]^V`. -/
noncomputable def centerQuotientIhomForgetIso (a : CenterQuotient FZ adj) :
    (centerQuotientIhom FZ adj a).forget ≅
      (centerQuotientForgetEquiv FZ adj).inverse ⋙ ihom (CenterQuotient.to FZ adj a) ⋙
        (centerQuotientForgetEquiv FZ adj).functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {b c} f => by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let f' : b' ⟶ c' := (centerQuotientForgetEquiv FZ adj).inverse.map f
    have hf : ForgetEnrichment.homTo V f = qHomToV FZ adj f' := by
      have h := (centerQuotientForgetEquiv FZ adj).counitIso.hom.naturality f
      change qForgetHom FZ adj f' ≫ 𝟙 _ = 𝟙 _ ≫ f at h
      rw [Category.comp_id, Category.id_comp] at h
      exact (congrArg (ForgetEnrichment.homTo V) h.symm).trans (homToOf_qForgetHom FZ adj f')
    change (centerQuotientIhom FZ adj a).forget.map f ≫ 𝟙 _ =
      𝟙 _ ≫ qForgetHom FZ adj ((ihom a').map f')
    rw [Category.comp_id, Category.id_comp]
    apply forgetEnrichment_hom_ext (V := V)
    rw [homTo_enrichedFunctor_forget_map, hf]
    change qHomToV FZ adj f' ≫ qMate FZ adj (MonoidalClosed.curry
        ((α_ a' ((ihom a').obj b') _).inv ≫ ((ihom.ev a').app b' ▷ _) ≫ qCounit FZ adj b' c')) =
      homToOf (qForgetHom FZ adj ((ihom a').map f'))
    rw [homToOf_qForgetHom]
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_qHomToV]
    apply ((ihom.adjunction a').homEquiv _ _).symm.injective
    let evb : a' ⊗ (ihom a').obj b' ⟶ b' := (ihom.ev a').app b'
    let evc : a' ⊗ (ihom a').obj c' ⟶ c' := (ihom.ev a').app c'
    change (a' ◁ (((ihom a').obj b' ◁ (centerForgetComp FZ).map (qHomToV FZ adj f')) ≫
        MonoidalClosed.curry ((α_ a' ((ihom a').obj b') _).inv ≫
          (evb ▷ _) ≫ qCounit FZ adj b' c'))) ≫ evc =
      (a' ◁ (((ihom a').obj b' ◁ cEta FZ) ≫ (ρ_ ((ihom a').obj b')).hom ≫
        (ihom a').map f')) ≫ evc
    rw [whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _),
      MonoidalClosed.uncurry_curry, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc evb, ← qMateSymm_eq FZ adj, qMateSymm_qHomToV,
      ← whisker_exchange_assoc evb (cEta FZ), rightUnitor_naturality_assoc evb,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ihom.ev_naturality]
    have hcoh : (a' ◁ ((ihom a').obj b' ◁ cEta FZ)) ≫ (α_ a' ((ihom a').obj b') (𝟙_ T)).inv ≫
          (ρ_ (a' ⊗ (ihom a').obj b')).hom =
        (a' ◁ ((ihom a').obj b' ◁ cEta FZ)) ≫ (a' ◁ (ρ_ ((ihom a').obj b')).hom) := by monoidal
    rw [← associator_inv_naturality_right_assoc, reassoc_of% hcoh])

/-- Proposition 6.17: `vTensorLeft V a` is left `V`-adjoint to `centerQuotientIhom a`. -/
noncomputable def centerQuotientVTensorLeftVAdj (a : CenterQuotient FZ adj) :
    VAdjunction (vTensorLeft V a) (centerQuotientIhom FZ adj a) where
  homIso b c :=
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let evc : a' ⊗ (ihom a').obj c' ⟶ c' := (ihom.ev a').app c'
    { hom := qMate FZ adj (MonoidalClosed.curry
        ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c'))
      inv := qMate FZ adj
        ((α_ a' b' _).hom ≫ (a' ◁ qCounit FZ adj b' ((ihom a').obj c')) ≫ evc)
      hom_inv_id := by
        change qMate FZ adj (MonoidalClosed.curry
            ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c')) ≫
            qMate FZ adj ((α_ a' b' _).hom ≫
              (a' ◁ qCounit FZ adj b' ((ihom a').obj c')) ≫ evc) =
          𝟙 (CenterQuotient.of FZ adj (a' ⊗ b') ⟶[V] CenterQuotient.of FZ adj c')
        apply qMateSymm_injective FZ adj
        rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_id,
          associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          ← qMateSymm_eq FZ adj, qMateSymm_qMate,
          ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _),
          MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        change qMate FZ adj ((α_ a' b' _).hom ≫
            (a' ◁ qCounit FZ adj b' ((ihom a').obj c')) ≫ evc) ≫
            qMate FZ adj (MonoidalClosed.curry
              ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c')) =
          𝟙 (CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj ((ihom a').obj c'))
        apply qMateSymm_injective FZ adj
        rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_id]
        apply ((ihom.adjunction a').homEquiv _ _).symm.injective
        change (a' ◁ ((b' ◁ (centerForgetComp FZ).map _) ≫
            MonoidalClosed.curry ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c'))) ≫ evc =
          (a' ◁ qCounit FZ adj b' ((ihom a').obj c')) ≫ evc
        rw [whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _),
          MonoidalClosed.uncurry_curry, associator_inv_naturality_right_assoc,
          ← qMateSymm_eq FZ adj, qMateSymm_qMate, Iso.inv_hom_id_assoc] }
  naturality_left b₁ b₂ c := by
    let a' := CenterQuotient.to FZ adj a
    let b₁' := CenterQuotient.to FZ adj b₁
    let b₂' := CenterQuotient.to FZ adj b₂
    let c' := CenterQuotient.to FZ adj c
    let u := CenterQuotient.of FZ adj b₁' ⟶[V] CenterQuotient.of FZ adj b₂'
    let v := CenterQuotient.of FZ adj b₂' ⟶[V] CenterQuotient.of FZ adj ((ihom a').obj c')
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    let evc : a' ⊗ (ihom a').obj c' ⟶ c' := (ihom.ev a').app c'
    let mL : u ⟶ (CenterQuotient.of FZ adj (a' ⊗ b₁') ⟶[V]
        CenterQuotient.of FZ adj (a' ⊗ b₂')) :=
      (vTensorLeft V (CenterQuotient.of FZ adj a')).map
        (CenterQuotient.of FZ adj b₁') (CenterQuotient.of FZ adj b₂')
    change eComp V (CenterQuotient.of FZ adj b₁') (CenterQuotient.of FZ adj b₂')
        (CenterQuotient.of FZ adj ((ihom a').obj c')) ≫
        qMate FZ adj ((α_ a' b₁' _).hom ≫ (a' ◁ qCounit FZ adj b₁' ((ihom a').obj c')) ≫ evc) =
      (mL ⊗ₘ qMate FZ adj ((α_ a' b₂' fv).hom ≫
          (a' ◁ qCounit FZ adj b₂' ((ihom a').obj c')) ≫ evc)) ≫
        eComp V (CenterQuotient.of FZ adj (a' ⊗ b₁')) (CenterQuotient.of FZ adj (a' ⊗ b₂'))
          (CenterQuotient.of FZ adj c')
    have hmL : qMateSymm FZ adj mL =
        (α_ a' b₁' fu).hom ≫ (a' ◁ qCounit FZ adj b₁' b₂') :=
      qMateSymm_vTensorLeft_map FZ adj a' b₁' b₂'
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      hmL, qMateSymm_qMate, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← qMateSymm_eq FZ adj, qMateSymm_eComp]
    simp only [whiskerLeft_comp, Category.assoc]
    have hcoh : (α_ a' b₁' (fu ⊗ fv)).hom ≫ (a' ◁ (α_ b₁' fu fv).inv) =
        (α_ (a' ⊗ b₁') fu fv).inv ≫ ((α_ a' b₁' fu).hom ▷ fv) ≫
          (α_ a' (b₁' ⊗ fu) fv).hom := by monoidal
    rw [← associator_naturality_right_assoc, reassoc_of% hcoh,
      ← associator_naturality_middle_assoc, comp_whiskerRight_assoc]
  naturality_right b c₁ c₂ := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c₁' := CenterQuotient.to FZ adj c₁
    let c₂' := CenterQuotient.to FZ adj c₂
    let u := CenterQuotient.of FZ adj (a' ⊗ b') ⟶[V] CenterQuotient.of FZ adj c₁'
    let v := CenterQuotient.of FZ adj c₁' ⟶[V] CenterQuotient.of FZ adj c₂'
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    let evc₁ : a' ⊗ (ihom a').obj c₁' ⟶ c₁' := (ihom.ev a').app c₁'
    let evc₂ : a' ⊗ (ihom a').obj c₂' ⟶ c₂' := (ihom.ev a').app c₂'
    change eComp V (CenterQuotient.of FZ adj (a' ⊗ b')) (CenterQuotient.of FZ adj c₁')
        (CenterQuotient.of FZ adj c₂') ≫
        qMate FZ adj (MonoidalClosed.curry ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c₂')) =
      (qMate FZ adj (MonoidalClosed.curry ((α_ a' b' fu).inv ≫ qCounit FZ adj (a' ⊗ b') c₁')) ⊗ₘ
        qMate FZ adj (MonoidalClosed.curry ((α_ a' ((ihom a').obj c₁') fv).inv ≫
          (evc₁ ▷ fv) ≫ qCounit FZ adj c₁' c₂'))) ≫
        eComp V (CenterQuotient.of FZ adj b') (CenterQuotient.of FZ adj ((ihom a').obj c₁'))
          (CenterQuotient.of FZ adj ((ihom a').obj c₂'))
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      qMateSymm_qMate, qMateSymm_qMate]
    apply ((ihom.adjunction a').homEquiv _ _).symm.injective
    change (a' ◁ ((b' ◁ (centerForgetComp FZ).map
          (eComp V (CenterQuotient.of FZ adj (a' ⊗ b')) (CenterQuotient.of FZ adj c₁')
            (CenterQuotient.of FZ adj c₂'))) ≫
        MonoidalClosed.curry ((α_ a' b' _).inv ≫ qCounit FZ adj (a' ⊗ b') c₂'))) ≫ evc₂ =
      (a' ◁ ((b' ◁ cDelta FZ u v) ≫ (α_ b' fu fv).inv ≫
        (MonoidalClosed.curry ((α_ a' b' fu).inv ≫ qCounit FZ adj (a' ⊗ b') c₁') ▷ fv) ≫
        MonoidalClosed.curry ((α_ a' ((ihom a').obj c₁') fv).inv ≫
          (evc₁ ▷ fv) ≫ qCounit FZ adj c₁' c₂'))) ≫ evc₂
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      associator_inv_naturality_right_assoc, ← qMateSymm_eq FZ adj, qMateSymm_eComp,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalClosed.uncurry_eq (MonoidalClosed.curry _), MonoidalClosed.uncurry_curry,
      comp_whiskerRight_assoc, ← associator_inv_naturality_right_assoc]
    have hcoh : (α_ a' b' (fu ⊗ fv)).inv ≫ (α_ (a' ⊗ b') fu fv).inv =
        (a' ◁ (α_ b' fu fv).inv) ≫ (α_ a' (b' ⊗ fu) fv).inv ≫
          ((α_ a' b' fu).inv ▷ fv) := by monoidal
    rw [reassoc_of% hcoh]

omit [IsIso (η FZ)] in
/-- Proposition 6.17: `T // F` is a closed `V`-monoidal category whenever `T` is closed. -/
lemma centerQuotient_isClosedVMonoidal :
    IsClosedVMonoidal V (CenterQuotient FZ adj) :=
  fun a => ⟨centerQuotientIhom FZ adj a, ⟨centerQuotientVTensorLeftVAdj FZ adj a⟩⟩

end CenterQuotientVMonoidal

/-! ### Right-Closedness and Biclosedness of `T // F` -/

section CenterQuotientRightClosed

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [BiclosedMonoidal T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
variable {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)

/-- Chosen right adjoint `- ⊗ a ⊣ rIhom a` in a biclosed monoidal category `T`. -/
private noncomputable def rIhom (a : T) : T ⥤ T :=
  haveI : (tensorRight a).IsLeftAdjoint := RightMonoidalClosed.isLeftAdjoint_tensorRight a
  (tensorRight a).rightAdjoint

private noncomputable def rIhomAdj (a : T) : tensorRight a ⊣ rIhom a :=
  haveI : (tensorRight a).IsLeftAdjoint := RightMonoidalClosed.isLeftAdjoint_tensorRight a
  Adjunction.ofIsLeftAdjoint (tensorRight a)

private noncomputable def rEv (a b : T) : (rIhom a).obj b ⊗ a ⟶ b :=
  (rIhomAdj a).counit.app b

private noncomputable def rCurry (a : T) {x b : T} (f : x ⊗ a ⟶ b) : x ⟶ (rIhom a).obj b :=
  (rIhomAdj a).homEquiv x b f

private lemma rUncurry_rCurry (a : T) {x b : T} (f : x ⊗ a ⟶ b) :
    (rCurry a f ▷ a) ≫ rEv a b = f :=
  ((rIhomAdj a).homEquiv x b).symm_apply_apply f

private lemma rUncurry_injective (a : T) {x b : T} {g₁ g₂ : x ⟶ (rIhom a).obj b}
    (h : (g₁ ▷ a) ≫ rEv a b = (g₂ ▷ a) ≫ rEv a b) : g₁ = g₂ :=
  ((rIhomAdj a).homEquiv x b).symm.injective h

omit [BraidedCategory V] [BiclosedMonoidal T] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Helper: inverse half-braiding version of `cEta_comm_halfBraid`. -/
private lemma cEta_comm_halfBraid_inv (a : T) :
    (cEta FZ ▷ a) ≫ (λ_ a).hom ≫ (ρ_ a).inv =
      (cHalfBraid FZ (𝟙_ V) a).inv ≫ (a ◁ cEta FZ) := by
  have h := congrArg (fun k => (cHalfBraid FZ (𝟙_ V) a).inv ≫ k ≫ (λ_ a).hom ≫ (ρ_ a).inv)
    (cEta_comm_halfBraid FZ a)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h.symm

omit [BraidedCategory V] [BiclosedMonoidal T] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Helper: inverse half-braiding version of `cDelta_comm_halfBraid`. -/
private lemma cDelta_comm_halfBraid_inv (u v : V) (a : T) :
    (cDelta FZ u v ▷ a) ≫
        (α_ ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v) a).hom ≫
        ((centerForgetComp FZ).obj u ◁ (cHalfBraid FZ v a).inv) ≫
        (α_ ((centerForgetComp FZ).obj u) a ((centerForgetComp FZ).obj v)).inv ≫
        ((cHalfBraid FZ u a).inv ▷ (centerForgetComp FZ).obj v) ≫
        (α_ a ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)).hom =
      (cHalfBraid FZ (u ⊗ v) a).inv ≫ (a ◁ cDelta FZ u v) := by
  have h := cDelta_comm_halfBraid FZ u v a
  have h1 := congrArg (fun k => (cHalfBraid FZ (u ⊗ v) a).inv ≫ k ≫
    (α_ ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v) a).hom ≫
    ((centerForgetComp FZ).obj u ◁ (cHalfBraid FZ v a).inv) ≫
    (α_ ((centerForgetComp FZ).obj u) a ((centerForgetComp FZ).obj v)).inv ≫
    ((cHalfBraid FZ u a).inv ▷ (centerForgetComp FZ).obj v) ≫
    (α_ a ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)).hom) h
  have hcan1 : ((centerForgetComp FZ).obj u ◁ (cHalfBraid FZ v a).hom) ≫
      ((centerForgetComp FZ).obj u ◁ (cHalfBraid FZ v a).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have hcan2 : ((cHalfBraid FZ u a).hom ▷ (centerForgetComp FZ).obj v) ≫
      ((cHalfBraid FZ u a).inv ▷ (centerForgetComp FZ).obj v) = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, reassoc_of% hcan1,
    reassoc_of% hcan2, Iso.inv_hom_id, Category.comp_id] at h1
  exact h1.symm

omit [MonoidalCategory V] [BraidedCategory V] [BiclosedMonoidal T]
  [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Helper: inverse half-braiding naturality in `V`. -/
private lemma cHalfBraid_inv_natural_V {u v : V} (f : u ⟶ v) (a : T) :
    ((centerForgetComp FZ).map f ▷ a) ≫ (cHalfBraid FZ v a).inv =
      (cHalfBraid FZ u a).inv ≫ (a ◁ (centerForgetComp FZ).map f) := by
  have h := congrArg (fun k => (cHalfBraid FZ u a).inv ≫ k ≫ (cHalfBraid FZ v a).inv)
    (cHalfBraid_natural_V FZ f a)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h.symm

/-- The right-closed enriched internal hom functor `rIhom a` on `T // F`. -/
noncomputable def centerQuotientRightIhom (a : CenterQuotient FZ adj) :
    EnrichedFunctor V (CenterQuotient FZ adj) (CenterQuotient FZ adj) where
  obj b := CenterQuotient.of FZ adj ((rIhom (CenterQuotient.to FZ adj a)).obj
    (CenterQuotient.to FZ adj b))
  map b c :=
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let u := CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj c'
    let fu := (centerForgetComp FZ).obj u
    qMate FZ adj (rCurry a'
      ((α_ ((rIhom a').obj b') fu a').hom ≫
        ((rIhom a').obj b' ◁ (cHalfBraid FZ u a').inv) ≫
        (α_ ((rIhom a').obj b') a' fu).inv ≫
        (rEv a' b' ▷ fu) ≫ qCounit FZ adj b' c'))
  map_id b := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let rb := (rIhom a').obj b'
    change eId V (CenterQuotient.of FZ adj b') ≫
        qMate FZ adj (rCurry a'
          ((α_ rb _ a').hom ≫ (rb ◁ (cHalfBraid FZ _ a').inv) ≫
            (α_ rb a' _).inv ≫ (rEv a' b' ▷ _) ≫ qCounit FZ adj b' b')) =
      eId V (CenterQuotient.of FZ adj rb)
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_eId]
    apply rUncurry_injective a'
    rw [comp_whiskerRight_assoc, rUncurry_rCurry,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      cHalfBraid_inv_natural_V, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc (rEv a' b'), ← qMateSymm_eq FZ adj, qMateSymm_eId]
    rw [← whisker_exchange_assoc (rEv a' b') (cEta FZ), rightUnitor_naturality (rEv a' b'),
      ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← cEta_comm_halfBraid_inv, whiskerLeft_comp_assoc, comp_whiskerRight_assoc]
    have hcoh : (α_ rb _ a').hom ≫ (rb ◁ (cEta FZ ▷ a')) ≫
          (rb ◁ ((λ_ a').hom ≫ (ρ_ a').inv)) ≫ (α_ rb a' (𝟙_ T)).inv ≫ (ρ_ (rb ⊗ a')).hom =
        ((rb ◁ cEta FZ) ▷ a') ≫ ((ρ_ rb).hom ▷ a') := by
      rw [← associator_naturality_middle_assoc]
      have h1 : (α_ rb (𝟙_ T) a').hom ≫ (rb ◁ ((λ_ a').hom ≫ (ρ_ a').inv)) ≫
            (α_ rb a' (𝟙_ T)).inv ≫ (ρ_ (rb ⊗ a')).hom = (ρ_ rb).hom ▷ a' := by monoidal
      rw [h1]
    rw [reassoc_of% hcoh]
  map_comp b c d := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let d' := CenterQuotient.to FZ adj d
    let rb := (rIhom a').obj b'
    let rc := (rIhom a').obj c'
    let u := CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj c'
    let v := CenterQuotient.of FZ adj c' ⟶[V] CenterQuotient.of FZ adj d'
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    change eComp V (CenterQuotient.of FZ adj b') (CenterQuotient.of FZ adj c')
        (CenterQuotient.of FZ adj d') ≫
        qMate FZ adj (rCurry a'
          ((α_ rb _ a').hom ≫ (rb ◁ (cHalfBraid FZ _ a').inv) ≫
            (α_ rb a' _).inv ≫ (rEv a' b' ▷ _) ≫ qCounit FZ adj b' d')) =
      (qMate FZ adj (rCurry a'
          ((α_ rb fu a').hom ≫ (rb ◁ (cHalfBraid FZ u a').inv) ≫
            (α_ rb a' fu).inv ≫ (rEv a' b' ▷ fu) ≫ qCounit FZ adj b' c')) ⊗ₘ
        qMate FZ adj (rCurry a'
          ((α_ rc fv a').hom ≫ (rc ◁ (cHalfBraid FZ v a').inv) ≫
            (α_ rc a' fv).inv ≫ (rEv a' c' ▷ fv) ≫ qCounit FZ adj c' d'))) ≫
        eComp V (CenterQuotient.of FZ adj rb) (CenterQuotient.of FZ adj rc)
          (CenterQuotient.of FZ adj ((rIhom a').obj d'))
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      qMateSymm_qMate, qMateSymm_qMate]
    apply rUncurry_injective a'
    rw [comp_whiskerRight_assoc, rUncurry_rCurry,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      cHalfBraid_inv_natural_V, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc (rEv a' b'), ← qMateSymm_eq FZ adj, qMateSymm_eComp]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc, rUncurry_rCurry]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc _ (cHalfBraid FZ v a').inv,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc _ (rEv a' c'),
      rUncurry_rCurry]
    rw [← whisker_exchange_assoc (rEv a' b') (cDelta FZ u v),
      ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← cDelta_comm_halfBraid_inv, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← associator_naturality_middle_assoc]
    simp only [comp_whiskerRight_assoc]
    congr 1
    -- Remaining pure associator coherence on `rb, fu, fv, a'` with `e⁻¹` and `rEv a' b'`
    have h1 : (α_ rb (fu ⊗ fv) a').hom ≫ (rb ◁ (α_ fu fv a').hom) ≫
          (rb ◁ (fu ◁ (cHalfBraid FZ v a').inv)) ≫ (rb ◁ (α_ fu a' fv).inv) ≫
          (rb ◁ ((cHalfBraid FZ u a').inv ▷ fv)) ≫ (rb ◁ (α_ a' fu fv).hom) ≫
          (α_ rb a' (fu ⊗ fv)).inv ≫ ((rEv a' b' ▷ (fu ⊗ fv)) ≫ (α_ b' fu fv).inv) =
        ((α_ rb fu fv).inv ▷ a') ≫ (α_ (rb ⊗ fu) fv a').hom ≫
          ((rb ⊗ fu) ◁ (cHalfBraid FZ v a').inv) ≫ (α_ (rb ⊗ fu) a' fv).inv ≫
          ((α_ rb fu a').hom ▷ fv) ≫ ((rb ◁ (cHalfBraid FZ u a').inv) ▷ fv) ≫
          ((α_ rb a' fu).inv ▷ fv) ≫ ((rEv a' b' ▷ fu) ▷ fv) := by
      rw [associator_inv_naturality_left]
      have ha : (α_ rb (fu ⊗ fv) a').hom ≫ (rb ◁ (α_ fu fv a').hom) ≫
            (rb ◁ (fu ◁ (cHalfBraid FZ v a').inv)) =
          ((α_ rb fu fv).inv ▷ a') ≫ (α_ (rb ⊗ fu) fv a').hom ≫
            ((rb ⊗ fu) ◁ (cHalfBraid FZ v a').inv) ≫
            (α_ rb fu (a' ⊗ fv)).hom := by monoidal
      rw [reassoc_of% ha]
      congr 1; congr 1; congr 1
      have hb : (α_ rb fu (a' ⊗ fv)).hom ≫ (rb ◁ (α_ fu a' fv).inv) ≫
            (rb ◁ ((cHalfBraid FZ u a').inv ▷ fv)) =
          (α_ (rb ⊗ fu) a' fv).inv ≫ ((α_ rb fu a').hom ▷ fv) ≫
            ((rb ◁ (cHalfBraid FZ u a').inv) ▷ fv) ≫
            (α_ rb (a' ⊗ fu) fv).hom := by monoidal
      rw [reassoc_of% hb]
      congr 1; congr 1; congr 1
      have hc : (α_ rb (a' ⊗ fu) fv).hom ≫ (rb ◁ (α_ a' fu fv).hom) ≫
            (α_ rb a' (fu ⊗ fv)).inv ≫ (α_ (rb ⊗ a') fu fv).inv =
          ((α_ rb a' fu).inv ▷ fv) := by monoidal
      rw [reassoc_of% hc]
    rw [reassoc_of% h1]

/-- Right-closed twin of Proposition 6.17: `vTensorRight V a` is left `V`-adjoint to
`centerQuotientRightIhom a`. -/
noncomputable def centerQuotientVTensorRightVAdj (a : CenterQuotient FZ adj) :
    VAdjunction (vTensorRight V a) (centerQuotientRightIhom FZ adj a) where
  homIso b c :=
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c' := CenterQuotient.to FZ adj c
    let u := CenterQuotient.of FZ adj (b' ⊗ a') ⟶[V] CenterQuotient.of FZ adj c'
    let v := CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj ((rIhom a').obj c')
    { hom := qMate FZ adj (rCurry a'
        ((α_ b' ((centerForgetComp FZ).obj u) a').hom ≫
          (b' ◁ (cHalfBraid FZ u a').inv) ≫
          (α_ b' a' ((centerForgetComp FZ).obj u)).inv ≫
          qCounit FZ adj (b' ⊗ a') c'))
      inv := qMate FZ adj
        ((α_ b' a' ((centerForgetComp FZ).obj v)).hom ≫
          (b' ◁ (cHalfBraid FZ v a').hom) ≫
          (α_ b' ((centerForgetComp FZ).obj v) a').inv ≫
          (qCounit FZ adj b' ((rIhom a').obj c') ▷ a') ≫ rEv a' c')
      hom_inv_id := by
        change qMate FZ adj (rCurry a'
            ((α_ b' ((centerForgetComp FZ).obj u) a').hom ≫
              (b' ◁ (cHalfBraid FZ u a').inv) ≫
              (α_ b' a' ((centerForgetComp FZ).obj u)).inv ≫
              qCounit FZ adj (b' ⊗ a') c')) ≫
            qMate FZ adj ((α_ b' a' ((centerForgetComp FZ).obj v)).hom ≫
              (b' ◁ (cHalfBraid FZ v a').hom) ≫
              (α_ b' ((centerForgetComp FZ).obj v) a').inv ≫
              (qCounit FZ adj b' ((rIhom a').obj c') ▷ a') ≫ rEv a' c') =
          𝟙 (CenterQuotient.of FZ adj (b' ⊗ a') ⟶[V] CenterQuotient.of FZ adj c')
        apply qMateSymm_injective FZ adj
        rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_id,
          associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, cHalfBraid_natural_V,
          whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, ← qMateSymm_eq FZ adj, qMateSymm_qMate,
          rUncurry_rCurry, Iso.inv_hom_id_assoc]
        have hcan : (b' ◁ (cHalfBraid FZ u a').hom) ≫ (b' ◁ (cHalfBraid FZ u a').inv) = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
        rw [reassoc_of% hcan, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        change qMate FZ adj ((α_ b' a' ((centerForgetComp FZ).obj v)).hom ≫
            (b' ◁ (cHalfBraid FZ v a').hom) ≫
            (α_ b' ((centerForgetComp FZ).obj v) a').inv ≫
            (qCounit FZ adj b' ((rIhom a').obj c') ▷ a') ≫ rEv a' c') ≫
            qMate FZ adj (rCurry a'
              ((α_ b' ((centerForgetComp FZ).obj u) a').hom ≫
                (b' ◁ (cHalfBraid FZ u a').inv) ≫
                (α_ b' a' ((centerForgetComp FZ).obj u)).inv ≫
                qCounit FZ adj (b' ⊗ a') c')) =
          𝟙 (CenterQuotient.of FZ adj b' ⟶[V] CenterQuotient.of FZ adj ((rIhom a').obj c'))
        apply qMateSymm_injective FZ adj
        rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_id]
        apply rUncurry_injective a'
        rw [comp_whiskerRight_assoc, rUncurry_rCurry,
          associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
          cHalfBraid_inv_natural_V, whiskerLeft_comp_assoc,
          associator_inv_naturality_right_assoc, ← qMateSymm_eq FZ adj, qMateSymm_qMate,
          Iso.inv_hom_id_assoc]
        have hcan : (b' ◁ (cHalfBraid FZ v a').inv) ≫ (b' ◁ (cHalfBraid FZ v a').hom) = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        rw [reassoc_of% hcan, Iso.hom_inv_id_assoc] }
  naturality_left b₁ b₂ c := by
    let a' := CenterQuotient.to FZ adj a
    let b₁' := CenterQuotient.to FZ adj b₁
    let b₂' := CenterQuotient.to FZ adj b₂
    let c' := CenterQuotient.to FZ adj c
    let u := CenterQuotient.of FZ adj b₁' ⟶[V] CenterQuotient.of FZ adj b₂'
    let v := CenterQuotient.of FZ adj b₂' ⟶[V] CenterQuotient.of FZ adj ((rIhom a').obj c')
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    let mR : u ⟶ (CenterQuotient.of FZ adj (b₁' ⊗ a') ⟶[V]
        CenterQuotient.of FZ adj (b₂' ⊗ a')) :=
      (vTensorRight V (CenterQuotient.of FZ adj a')).map
        (CenterQuotient.of FZ adj b₁') (CenterQuotient.of FZ adj b₂')
    change eComp V (CenterQuotient.of FZ adj b₁') (CenterQuotient.of FZ adj b₂')
        (CenterQuotient.of FZ adj ((rIhom a').obj c')) ≫
        qMate FZ adj ((α_ b₁' a' _).hom ≫ (b₁' ◁ (cHalfBraid FZ _ a').hom) ≫
          (α_ b₁' _ a').inv ≫ (qCounit FZ adj b₁' ((rIhom a').obj c') ▷ a') ≫ rEv a' c') =
      (mR ⊗ₘ qMate FZ adj ((α_ b₂' a' fv).hom ≫ (b₂' ◁ (cHalfBraid FZ v a').hom) ≫
          (α_ b₂' fv a').inv ≫ (qCounit FZ adj b₂' ((rIhom a').obj c') ▷ a') ≫ rEv a' c')) ≫
        eComp V (CenterQuotient.of FZ adj (b₁' ⊗ a')) (CenterQuotient.of FZ adj (b₂' ⊗ a'))
          (CenterQuotient.of FZ adj c')
    have hmR : qMateSymm FZ adj mR =
        (α_ b₁' a' fu).hom ≫ (b₁' ◁ (cHalfBraid FZ u a').hom) ≫ (α_ b₁' fu a').inv ≫
          (qCounit FZ adj b₁' b₂' ▷ a') :=
      qMateSymm_vTensorRight_map FZ adj a' b₁' b₂'
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      hmR, qMateSymm_qMate]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, cHalfBraid_natural_V,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← qMateSymm_eq FZ adj, qMateSymm_eComp]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc _ (cHalfBraid FZ v a').hom,
      associator_inv_naturality_left_assoc]
    rw [← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      ← cDelta_comm_halfBraid FZ u v a', whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc]
    congr 1
    have h1 : (α_ b₁' a' (fu ⊗ fv)).hom ≫ (b₁' ◁ (α_ a' fu fv).inv) ≫
          (b₁' ◁ ((cHalfBraid FZ u a').hom ▷ fv)) ≫ (b₁' ◁ (α_ fu a' fv).hom) ≫
          (b₁' ◁ (fu ◁ (cHalfBraid FZ v a').hom)) ≫ (b₁' ◁ (α_ fu fv a').inv) ≫
          (α_ b₁' (fu ⊗ fv) a').inv ≫ ((α_ b₁' fu fv).inv ▷ a') =
        (α_ (b₁' ⊗ a') fu fv).inv ≫ ((α_ b₁' a' fu).hom ▷ fv) ≫
          ((b₁' ◁ (cHalfBraid FZ u a').hom) ▷ fv) ≫ ((α_ b₁' fu a').inv ▷ fv) ≫
          (α_ (b₁' ⊗ fu) a' fv).hom ≫ ((b₁' ⊗ fu) ◁ (cHalfBraid FZ v a').hom) ≫
          (α_ (b₁' ⊗ fu) fv a').inv := by
      have ha : (α_ b₁' a' (fu ⊗ fv)).hom ≫ (b₁' ◁ (α_ a' fu fv).inv) ≫
            (b₁' ◁ ((cHalfBraid FZ u a').hom ▷ fv)) =
          (α_ (b₁' ⊗ a') fu fv).inv ≫ ((α_ b₁' a' fu).hom ▷ fv) ≫
            ((b₁' ◁ (cHalfBraid FZ u a').hom) ▷ fv) ≫ (α_ b₁' (fu ⊗ a') fv).hom := by monoidal
      rw [reassoc_of% ha]
      congr 1; congr 1; congr 1
      have hb : (α_ b₁' (fu ⊗ a') fv).hom ≫ (b₁' ◁ (α_ fu a' fv).hom) ≫
            (b₁' ◁ (fu ◁ (cHalfBraid FZ v a').hom)) =
          ((α_ b₁' fu a').inv ▷ fv) ≫ (α_ (b₁' ⊗ fu) a' fv).hom ≫
            ((b₁' ⊗ fu) ◁ (cHalfBraid FZ v a').hom) ≫ (α_ b₁' fu (fv ⊗ a')).hom := by monoidal
      rw [reassoc_of% hb]
      congr 1; congr 1; congr 1
      monoidal
    rw [reassoc_of% h1]
  naturality_right b c₁ c₂ := by
    let a' := CenterQuotient.to FZ adj a
    let b' := CenterQuotient.to FZ adj b
    let c₁' := CenterQuotient.to FZ adj c₁
    let c₂' := CenterQuotient.to FZ adj c₂
    let u := CenterQuotient.of FZ adj (b' ⊗ a') ⟶[V] CenterQuotient.of FZ adj c₁'
    let v := CenterQuotient.of FZ adj c₁' ⟶[V] CenterQuotient.of FZ adj c₂'
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    change eComp V (CenterQuotient.of FZ adj (b' ⊗ a')) (CenterQuotient.of FZ adj c₁')
        (CenterQuotient.of FZ adj c₂') ≫
        qMate FZ adj (rCurry a' ((α_ b' _ a').hom ≫ (b' ◁ (cHalfBraid FZ _ a').inv) ≫
          (α_ b' a' _).inv ≫ qCounit FZ adj (b' ⊗ a') c₂')) =
      (qMate FZ adj (rCurry a' ((α_ b' fu a').hom ≫ (b' ◁ (cHalfBraid FZ u a').inv) ≫
          (α_ b' a' fu).inv ≫ qCounit FZ adj (b' ⊗ a') c₁')) ⊗ₘ
        qMate FZ adj (rCurry a' ((α_ ((rIhom a').obj c₁') fv a').hom ≫
          (((rIhom a').obj c₁') ◁ (cHalfBraid FZ v a').inv) ≫
          (α_ ((rIhom a').obj c₁') a' fv).inv ≫ (rEv a' c₁' ▷ fv) ≫ qCounit FZ adj c₁' c₂'))) ≫
        eComp V (CenterQuotient.of FZ adj b') (CenterQuotient.of FZ adj ((rIhom a').obj c₁'))
          (CenterQuotient.of FZ adj ((rIhom a').obj c₂'))
    apply qMateSymm_injective FZ adj
    rw [qMateSymm_comp_left, qMateSymm_qMate, qMateSymm_tensorHom_comp_eComp,
      qMateSymm_qMate, qMateSymm_qMate]
    apply rUncurry_injective a'
    rw [comp_whiskerRight_assoc, rUncurry_rCurry,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      cHalfBraid_inv_natural_V, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, ← qMateSymm_eq FZ adj, qMateSymm_eComp]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc, rUncurry_rCurry]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc _ (cHalfBraid FZ v a').inv,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc _ (rEv a' c₁'),
      rUncurry_rCurry]
    rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← cDelta_comm_halfBraid_inv, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← associator_naturality_middle_assoc]
    simp only [comp_whiskerRight_assoc]
    congr 1
    have h1 : (α_ b' (fu ⊗ fv) a').hom ≫ (b' ◁ (α_ fu fv a').hom) ≫
          (b' ◁ (fu ◁ (cHalfBraid FZ v a').inv)) ≫ (b' ◁ (α_ fu a' fv).inv) ≫
          (b' ◁ ((cHalfBraid FZ u a').inv ▷ fv)) ≫ (b' ◁ (α_ a' fu fv).hom) ≫
          (α_ b' a' (fu ⊗ fv)).inv ≫ (α_ (b' ⊗ a') fu fv).inv =
        ((α_ b' fu fv).inv ▷ a') ≫ (α_ (b' ⊗ fu) fv a').hom ≫
          ((b' ⊗ fu) ◁ (cHalfBraid FZ v a').inv) ≫ (α_ (b' ⊗ fu) a' fv).inv ≫
          ((α_ b' fu a').hom ▷ fv) ≫ ((b' ◁ (cHalfBraid FZ u a').inv) ▷ fv) ≫
          ((α_ b' a' fu).inv ▷ fv) := by
      have ha : (α_ b' (fu ⊗ fv) a').hom ≫ (b' ◁ (α_ fu fv a').hom) ≫
            (b' ◁ (fu ◁ (cHalfBraid FZ v a').inv)) =
          ((α_ b' fu fv).inv ▷ a') ≫ (α_ (b' ⊗ fu) fv a').hom ≫
            ((b' ⊗ fu) ◁ (cHalfBraid FZ v a').inv) ≫ (α_ b' fu (a' ⊗ fv)).hom := by monoidal
      rw [reassoc_of% ha]
      congr 1; congr 1; congr 1
      have hb : (α_ b' fu (a' ⊗ fv)).hom ≫ (b' ◁ (α_ fu a' fv).inv) ≫
            (b' ◁ ((cHalfBraid FZ u a').inv ▷ fv)) =
          (α_ (b' ⊗ fu) a' fv).inv ≫ ((α_ b' fu a').hom ▷ fv) ≫
            ((b' ◁ (cHalfBraid FZ u a').inv) ▷ fv) ≫ (α_ b' (a' ⊗ fu) fv).hom := by monoidal
      rw [reassoc_of% hb]
      congr 1; congr 1; congr 1
      monoidal
    rw [reassoc_of% h1]

omit [IsIso (η FZ)] in
/-- `T // F` is right-closed whenever `T` is biclosed. -/
lemma centerQuotient_isRightClosedVMonoidal :
    IsRightClosedVMonoidal V (CenterQuotient FZ adj) :=
  fun a => ⟨centerQuotientRightIhom FZ adj a, ⟨centerQuotientVTensorRightVAdj FZ adj a⟩⟩

omit [IsIso (η FZ)] in
/-- `T // F` is biclosed whenever `T` is biclosed. -/
lemma centerQuotient_isBiclosedVMonoidal :
    IsBiclosedVMonoidal V (CenterQuotient FZ adj) :=
  ⟨centerQuotient_isClosedVMonoidal FZ adj, centerQuotient_isRightClosedVMonoidal FZ adj⟩

end CenterQuotientRightClosed

end Papers.arxiv_1809_09782
