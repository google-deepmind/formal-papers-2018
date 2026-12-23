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

public import Papers.arxiv_1809_09782.VMonoidal

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# `V`-Monoidal Functors, Equivalences, and Closed `V`-Monoidal Categories (Sections 6.1–6.2)

This module formalizes the remaining definitions and results of Sections 6.1–6.2 of
Morrison–Penneys–Plavnik (arXiv:1809.09782):
- Definition 6.3: (Weakly) strongly unital `V`-monoidal functors (`VMonoidalFunctor`), with
  composition, identities, and the induced `Functor.Monoidal` structure on underlying functors.
- Definition 6.4: `V`-monoidal natural transformations (`VMonoidalNatTrans`), isomorphisms
  (`VMonoidalNatIso`), and `V`-monoidal equivalences (`VMonoidalEquivalence`).
- Example 6.5: The left and right tensoring `V`-functors `a ⊗ -` (`vTensorLeft`) and
  `- ⊗ a` (`vTensorRight`).
- Definition 6.6: Closed (`IsClosedVMonoidal`), right-closed (`IsRightClosedVMonoidal`), and
  biclosed (`IsBiclosedVMonoidal`) `V`-monoidal categories, together with ordinary
  `RightMonoidalClosed` / `BiclosedMonoidal` categories and the induced closure of `C^V`.
- Example 6.7: Left-rigid `V`-monoidal categories are closed (`leftRigid_isClosedVMonoidal`),
  right-rigid ones are right-closed (`rightRigid_isRightClosedVMonoidal`), and rigid ones are
  biclosed (`rigid_isBiclosedVMonoidal`).
- Lemma 6.8 (`lem:ClosedAdjoints`): A closed `V`-monoidal category is oplax tensored iff
  `R_{1_C} : C^V ⥤ V` admits a left adjoint (`closed_isOplaxTensored_iff`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory

universe vV uV uC uD uE uF vT uT

/-! ### Enriched Functor Pre/Post-Composition Helpers -/

section EnrichedFunctorCompHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]
variable {D : Type uD} [EnrichedCategory V D]

/-- Underlying functor of a composition of enriched functors acts as the composite of underlying
functors on morphisms. -/
lemma enrichedFunctor_comp_forget_map {E : Type uE} [EnrichedCategory V E]
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E)
    {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    (F.comp V G).forget.map f = G.forget.map (F.forget.map f) := by
  apply forgetEnrichment_hom_ext (V := V) -- unfold `(F.comp V G).forget.map`
  change ForgetEnrichment.homTo V f ≫ (F.map _ _ ≫ G.map _ _) =
    (ForgetEnrichment.homTo V f ≫ F.map _ _) ≫ G.map _ _
  exact (Category.assoc _ _ _).symm

/-- `ForgetEnrichment.homTo` of an enriched functor's action on a morphism in `C^V`. -/
@[simp]
lemma homTo_enrichedFunctor_forget_map (F : EnrichedFunctor V C D) {a b : ForgetEnrichment V C}
    (f : a ⟶ b) :
    ForgetEnrichment.homTo V (F.forget.map f) =
      ForgetEnrichment.homTo V f ≫ F.map (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) :=
  rfl

/-- Applying an enriched functor `F` commutes with post-composition by a morphism in `C^V`. -/
@[reassoc]
lemma enrichedFunctor_ePostComp_map (F : EnrichedFunctor V C D) {a b c : C}
    (f : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    ePostComp (V := V) a (ForgetEnrichment.homTo V f) ≫ F.map a c =
      F.map a b ≫ ePostComp (V := V) (F.obj a) (ForgetEnrichment.homTo V (F.forget.map f)) := by
  let g : 𝟙_ V ⟶ (b ⟶[V] c) := ForgetEnrichment.homTo V f -- unfold `ePostComp`
  change ((ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ g ≫ eComp V a b c) ≫ F.map a c =
    F.map a b ≫ (ρ_ (F.obj a ⟶[V] F.obj b)).inv ≫
      (F.obj a ⟶[V] F.obj b) ◁ (g ≫ F.map b c) ≫ eComp V (F.obj a) (F.obj b) (F.obj c)
  simp only [Category.assoc]
  rw [F.map_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Applying an enriched functor `F` commutes with pre-composition by a morphism in `C^V`. -/
@[reassoc]
lemma enrichedFunctor_ePreComp_map (F : EnrichedFunctor V C D) {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    ePreComp (V := V) (ForgetEnrichment.homTo V f) c ≫ F.map a c =
      F.map b c ≫ ePreComp (V := V) (ForgetEnrichment.homTo V (F.forget.map f)) (F.obj c) := by
  let g : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f -- unfold `ePreComp`
  change ((λ_ (b ⟶[V] c)).inv ≫ g ▷ (b ⟶[V] c) ≫ eComp V a b c) ≫ F.map a c =
    F.map b c ≫ (λ_ (F.obj b ⟶[V] F.obj c)).inv ≫
      (g ≫ F.map a b) ▷ (F.obj b ⟶[V] F.obj c) ≫ eComp V (F.obj a) (F.obj b) (F.obj c)
  simp only [Category.assoc]
  rw [F.map_comp, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end EnrichedFunctorCompHelpers

/-! ### Section 6.1 (cont.): `V`-Monoidal Functors, Natural Transformations, and Equivalences -/

section VMonoidalFunctors

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]
variable {E : Type uE} [EnrichedCategory V E] [VMonoidalCategory V E]

/-- Definition 6.3 (`def:VMonoidalFunctor`, weak form): A strong `V`-monoidal functor `(F, ν)`
between `V`-monoidal categories `C` and `D`, consisting of a `V`-functor `F : C → D`, a unit
isomorphism `F(1_C) ≅ 1_D` in `D^V`, and an oplax tensorator isomorphism
`ν_{a,b} : F(a ⊗ b) ≅ F(a) ⊗ F(b)` in `D^V` satisfying associativity, unitality, and
`V`-naturality (Eq. `eq:NaturalityForVMonoidal`). When `F(1_C) = 1_D` strictly with
`vUnitIso = Iso.refl`, this recovers the strict-unital Def. 6.3. -/
structure VMonoidalFunctor (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C]
    (D : Type uD) [EnrichedCategory V D] [VMonoidalCategory V D] where
  /-- Underlying `V`-functor. -/
  toVFunctor : EnrichedFunctor V C D
  /-- Unit isomorphism `F(1_C) ≅ 1_D` in `D^V`. -/
  vUnitIso :
    ForgetEnrichment.of V (toVFunctor.obj (VMonoidalCategory.vUnit V)) ≅
      ForgetEnrichment.of V (VMonoidalCategory.vUnit V)
  /-- Oplax tensorator isomorphism `ν_{a,b} : F(a ⊗ b) ≅ F(a) ⊗ F(b)` in `D^V`. -/
  vTensorIso (a b : C) :
    ForgetEnrichment.of V (toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) ≅
      ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V (toVFunctor.obj a) (toVFunctor.obj b))
  /-- Associativity of `ν` in `D^V`. -/
  vAssociativity (a b c : C) :
      toVFunctor.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom ≫
        (vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ≫
        (ForgetEnrichment.of V (toVFunctor.obj a) ◁ (vTensorIso b c).hom) =
      (vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
        ((vTensorIso a b).hom ▷ ForgetEnrichment.of V (toVFunctor.obj c)) ≫
        (VMonoidalCategory.vAssociator (V := V)
          (toVFunctor.obj a) (toVFunctor.obj b) (toVFunctor.obj c)).hom
  /-- Left unitality of `ν` in `D^V`. -/
  vLeftUnitality (a : C) :
      (vTensorIso (VMonoidalCategory.vUnit V) a).hom ≫
        (vUnitIso.hom ▷ ForgetEnrichment.of V (toVFunctor.obj a)) ≫
        (VMonoidalCategory.vLeftUnitor (V := V) (toVFunctor.obj a)).hom =
      toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom
  /-- Right unitality of `ν` in `D^V`. -/
  vRightUnitality (a : C) :
      (vTensorIso a (VMonoidalCategory.vUnit V)).hom ≫
        (ForgetEnrichment.of V (toVFunctor.obj a) ◁ vUnitIso.hom) ≫
        (VMonoidalCategory.vRightUnitor (V := V) (toVFunctor.obj a)).hom =
      toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom
  /-- `V`-naturality of `ν` (Eq. `eq:NaturalityForVMonoidal`). -/
  vTensorIso_natural (a b c d : C) :
      VMonoidalCategory.vTensorHom a c b d ≫
        toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
          (VMonoidalCategory.vTensorObj V c d) ≫
        ePostComp (V := V) (toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (ForgetEnrichment.homTo V (vTensorIso c d).hom) =
      (toVFunctor.map a c ⊗ₘ toVFunctor.map b d) ≫
        VMonoidalCategory.vTensorHom (toVFunctor.obj a) (toVFunctor.obj c)
          (toVFunctor.obj b) (toVFunctor.obj d) ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V (vTensorIso a b).hom)
          (VMonoidalCategory.vTensorObj V (toVFunctor.obj c) (toVFunctor.obj d))

namespace VMonoidalFunctor

/-- Naturality of `vTensorIso` on morphisms in `C^V`. -/
lemma vTensorIso_hom_naturality (F : VMonoidalFunctor V C D) {a b c d : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V c)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V d) :
    F.toVFunctor.forget.map (f ⊗ₘ g) ≫ (F.vTensorIso c d).hom =
      (F.vTensorIso a b).hom ≫ (F.toVFunctor.forget.map f ⊗ₘ F.toVFunctor.forget.map g) := by
  apply forgetEnrichment_hom_ext (V := V)
  let u : 𝟙_ V ⟶ (a ⟶[V] c) := ForgetEnrichment.homTo V f
  let v : 𝟙_ V ⟶ (b ⟶[V] d) := ForgetEnrichment.homTo V g
  let wcd : 𝟙_ V ⟶ (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d) ⟶[V]
      VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) :=
    ForgetEnrichment.homTo V (F.vTensorIso c d).hom
  let wab : 𝟙_ V ⟶ (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b) ⟶[V]
      VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b)) :=
    ForgetEnrichment.homTo V (F.vTensorIso a b).hom
  have h := congrArg (fun k => (λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ v) ≫ k) (F.vTensorIso_natural a b c d)
  have hL : ForgetEnrichment.homTo V (F.toVFunctor.forget.map (f ⊗ₘ g) ≫ (F.vTensorIso c d).hom) =
      (λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ v) ≫
        VMonoidalCategory.vTensorHom a c b d ≫
        F.toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
          (VMonoidalCategory.vTensorObj V c d) ≫
        ePostComp (V := V) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) wcd := by
    change ((λ_ (𝟙_ V)).inv ≫ -- unfold `homTo` of composite and tensor product
        ((((λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ v) ≫ VMonoidalCategory.vTensorHom a c b d) ≫
          F.toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
            (VMonoidalCategory.vTensorObj V c d)) ⊗ₘ wcd)) ≫
        eComp V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d))
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) = _
    dsimp only [ePostComp]
    have hu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
    simp only [Category.assoc]
    rw [tensorHom_def, Category.assoc, hu, ← rightUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
  have hR : ForgetEnrichment.homTo V
        ((F.vTensorIso a b).hom ≫ (F.toVFunctor.forget.map f ⊗ₘ F.toVFunctor.forget.map g)) =
      (λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ v) ≫
        (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
        VMonoidalCategory.vTensorHom (F.toVFunctor.obj a) (F.toVFunctor.obj c)
          (F.toVFunctor.obj b) (F.toVFunctor.obj d) ≫
        ePreComp (V := V) wab
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) := by
    change ((λ_ (𝟙_ V)).inv ≫ -- unfold `homTo` of composite and tensor product
        (wab ⊗ₘ ((λ_ (𝟙_ V)).inv ≫
          ((u ≫ F.toVFunctor.map a c) ⊗ₘ (v ≫ F.toVFunctor.map b d)) ≫
          VMonoidalCategory.vTensorHom (F.toVFunctor.obj a) (F.toVFunctor.obj c)
            (F.toVFunctor.obj b) (F.toVFunctor.obj d)))) ≫
        eComp V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b))
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) = _
    dsimp only [ePreComp]
    simp only [Category.assoc]
    rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
      ← tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
  exact hL.trans (h.trans hR.symm)

/-- Remark after Definition 6.3: The underlying functor `F^V : C^V ⥤ D^V` of a strong `V`-monoidal
functor is strong monoidal, with `η F^V = vUnitIso.hom` and `δ F^V a b = (vTensorIso a b).hom`. -/
noncomputable instance forgetMonoidal (F : VMonoidalFunctor V C D) :
    F.toVFunctor.forget.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := F.vUnitIso.symm
      μIso := fun X Y => (F.vTensorIso (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).symm
      μIso_hom_natural_left := fun {X Y} f Z => by
        dsimp only [Iso.symm_hom]
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        let a := ForgetEnrichment.to V X
        let c := ForgetEnrichment.to V Y
        let b := ForgetEnrichment.to V Z
        have h := F.vTensorIso_hom_naturality (a := a) (b := b) (c := c) (d := b) f (𝟙 Z)
        have h1 : f ⊗ₘ 𝟙 Z = f ▷ Z := tensorHom_id f Z
        have h2 : F.toVFunctor.forget.map f ⊗ₘ F.toVFunctor.forget.map (𝟙 Z) =
            F.toVFunctor.forget.map f ▷ F.toVFunctor.forget.obj Z := by
          rw [CategoryTheory.Functor.map_id, tensorHom_id]
        rw [h1, h2] at h
        exact h.symm
      μIso_hom_natural_right := @fun Y₁ Y₂ X g => by
        dsimp only [Iso.symm_hom]
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        let a := ForgetEnrichment.to V X
        let b := ForgetEnrichment.to V Y₁
        let d := ForgetEnrichment.to V Y₂
        have h := F.vTensorIso_hom_naturality (a := a) (b := b) (c := a) (d := d) (𝟙 X) g
        have h1 : 𝟙 X ⊗ₘ g = X ◁ g := id_tensorHom X g
        have h2 : F.toVFunctor.forget.map (𝟙 X) ⊗ₘ F.toVFunctor.forget.map g =
            F.toVFunctor.forget.obj X ◁ F.toVFunctor.forget.map g := by
          rw [CategoryTheory.Functor.map_id, id_tensorHom]
        rw [h1, h2] at h
        exact h.symm
      associativity := fun X Y Z => by
        dsimp only [Iso.symm_hom]
        let a := ForgetEnrichment.to V X
        let b := ForgetEnrichment.to V Y
        let c := ForgetEnrichment.to V Z
        have h := F.vAssociativity a b c -- unfold `CoreMonoidal` associativity
        change ((F.vTensorIso a b).inv ▷ ForgetEnrichment.of V (F.toVFunctor.obj c)) ≫
            (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).inv ≫
            F.toVFunctor.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom =
          (VMonoidalCategory.vAssociator (V := V)
            (F.toVFunctor.obj a) (F.toVFunctor.obj b) (F.toVFunctor.obj c)).hom ≫
            (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ (F.vTensorIso b c).inv) ≫
            (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).inv
        rw [← cancel_epi ((F.vTensorIso a b).hom ▷ _), ← comp_whiskerRight_assoc,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
        rw [← cancel_epi (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom,
          Iso.hom_inv_id_assoc]
        rw [← cancel_mono (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom,
          Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        rw [← cancel_mono (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ (F.vTensorIso b c).hom),
          Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        have hw : (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ (F.vTensorIso b c).inv) ≫
            (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ (F.vTensorIso b c).hom) = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
        rw [hw]
        exact h.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm))
      left_unitality := fun X => by
        dsimp only [Iso.symm_hom]
        let a := ForgetEnrichment.to V X -- unfold `CoreMonoidal` left unitality
        change (VMonoidalCategory.vLeftUnitor (V := V) (F.toVFunctor.obj a)).hom =
          (F.vUnitIso.inv ▷ ForgetEnrichment.of V (F.toVFunctor.obj a)) ≫
            (F.vTensorIso (VMonoidalCategory.vUnit V) a).inv ≫
            F.toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom
        rw [← cancel_epi (F.vUnitIso.hom ▷ ForgetEnrichment.of V (F.toVFunctor.obj a)),
          ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
        rw [← cancel_epi (F.vTensorIso (VMonoidalCategory.vUnit V) a).hom, Iso.hom_inv_id_assoc]
        exact F.vLeftUnitality a
      right_unitality := fun X => by
        dsimp only [Iso.symm_hom]
        let a := ForgetEnrichment.to V X -- unfold `CoreMonoidal` right unitality
        change (VMonoidalCategory.vRightUnitor (V := V) (F.toVFunctor.obj a)).hom =
          (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ F.vUnitIso.inv) ≫
            (F.vTensorIso a (VMonoidalCategory.vUnit V)).inv ≫
            F.toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom
        rw [← cancel_epi (ForgetEnrichment.of V (F.toVFunctor.obj a) ◁ F.vUnitIso.hom),
          ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
        rw [← cancel_epi (F.vTensorIso a (VMonoidalCategory.vUnit V)).hom, Iso.hom_inv_id_assoc]
        exact F.vRightUnitality a }

@[simp] lemma forget_η (F : VMonoidalFunctor V C D) :
    Functor.OplaxMonoidal.η F.toVFunctor.forget = F.vUnitIso.hom := rfl

@[simp] lemma forget_ε (F : VMonoidalFunctor V C D) :
    Functor.LaxMonoidal.ε F.toVFunctor.forget = F.vUnitIso.inv := rfl

@[simp] lemma forget_δ (F : VMonoidalFunctor V C D) (X Y : ForgetEnrichment V C) :
    Functor.OplaxMonoidal.δ F.toVFunctor.forget X Y =
      (F.vTensorIso (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).hom := rfl

@[simp] lemma forget_μ (F : VMonoidalFunctor V C D) (X Y : ForgetEnrichment V C) :
    Functor.LaxMonoidal.μ F.toVFunctor.forget X Y =
      (F.vTensorIso (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)).inv := rfl

variable (V C) in
/-- Identity `V`-monoidal functor `id_C : C → C`. -/
@[expose]
def id : VMonoidalFunctor V C C where
  toVFunctor := EnrichedFunctor.id V C
  vUnitIso := Iso.refl _
  vTensorIso _ _ := Iso.refl _
  vAssociativity a b c := by
    have hmap :
        (EnrichedFunctor.id V C).forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom =
        (VMonoidalCategory.vAssociator (V := V) a b c).hom := by
      apply forgetEnrichment_hom_ext (V := V); simp [EnrichedFunctor.id, EnrichedFunctor.forget]
    rw [hmap]
    have hwl : ForgetEnrichment.of V a ◁
        𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c)) = 𝟙 _ :=
      whiskerLeft_id (ForgetEnrichment.of V a)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c))
    have hwr : 𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)) ▷
        ForgetEnrichment.of V c = 𝟙 _ :=
      id_whiskerRight (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b))
        (ForgetEnrichment.of V c)
    change (VMonoidalCategory.vAssociator (V := V) a b c).hom ≫ -- unfold `id.vTensorIso`
        𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b c))) ≫
        (ForgetEnrichment.of V a ◁
          𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c))) =
      𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a b) c)) ≫
        (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b)) ▷
          ForgetEnrichment.of V c) ≫
        (VMonoidalCategory.vAssociator (V := V) a b c).hom
    rw [hwl, hwr, Category.id_comp, Category.id_comp]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  vLeftUnitality a := by
    have hmap :
        (EnrichedFunctor.id V C).forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom =
        (VMonoidalCategory.vLeftUnitor (V := V) a).hom := by
      apply forgetEnrichment_hom_ext (V := V); simp [EnrichedFunctor.id, EnrichedFunctor.forget]
    rw [hmap]
    have hwr : 𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)) ▷ ForgetEnrichment.of V a =
        𝟙 _ :=
      id_whiskerRight (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)) (ForgetEnrichment.of V a)
    change 𝟙 (ForgetEnrichment.of V -- unfold `id.vUnitIso` and `id.vTensorIso`
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)) ≫
        (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)) ▷ ForgetEnrichment.of V a) ≫
        (VMonoidalCategory.vLeftUnitor (V := V) a).hom =
      (VMonoidalCategory.vLeftUnitor (V := V) a).hom
    rw [hwr, Category.id_comp]
    exact Category.id_comp _
  vRightUnitality a := by
    have hmap :
        (EnrichedFunctor.id V C).forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom =
        (VMonoidalCategory.vRightUnitor (V := V) a).hom := by
      apply forgetEnrichment_hom_ext (V := V); simp [EnrichedFunctor.id, EnrichedFunctor.forget]
    rw [hmap]
    have hwl : ForgetEnrichment.of V a ◁ 𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)) =
        𝟙 _ :=
      whiskerLeft_id (ForgetEnrichment.of V a) (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))
    change 𝟙 (ForgetEnrichment.of V -- unfold `id.vUnitIso` and `id.vTensorIso`
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))) ≫
        (ForgetEnrichment.of V a ◁ 𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))) ≫
        (VMonoidalCategory.vRightUnitor (V := V) a).hom =
      (VMonoidalCategory.vRightUnitor (V := V) a).hom
    rw [hwl, Category.id_comp]
    exact Category.id_comp _
  vTensorIso_natural a b c d := by
    have h1 : ForgetEnrichment.homTo V
        (Iso.refl (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c d))).hom =
        eId V (VMonoidalCategory.vTensorObj V c d) := ForgetEnrichment.homTo_id V _
    have h2 : ForgetEnrichment.homTo V
        (Iso.refl (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b))).hom =
        eId V (VMonoidalCategory.vTensorObj V a b) := ForgetEnrichment.homTo_id V _
    change VMonoidalCategory.vTensorHom a c b d ≫ 𝟙 _ ≫ -- unfold `id.toVFunctor`/`vTensorIso`
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
          (ForgetEnrichment.homTo V
            (Iso.refl (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c d))).hom) =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ VMonoidalCategory.vTensorHom a c b d ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (Iso.refl (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b))).hom)
          (VMonoidalCategory.vTensorObj V c d)
    have hpre : ePreComp (V := V) (eId V (VMonoidalCategory.vTensorObj V a b))
        (VMonoidalCategory.vTensorObj V c d) = 𝟙 _ := ePreComp_eId _ _
    rw [h1, h2, id_tensorHom_id, Category.id_comp, Category.id_comp, ePostComp_eId, hpre]

private lemma vTensorIso_hom_whiskerLeft (G : VMonoidalFunctor V D E) (a : D) {b c : D}
    (f : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    (G.vTensorIso a b).hom ≫
        (ForgetEnrichment.of V (G.toVFunctor.obj a) ◁ G.toVFunctor.forget.map f) =
      G.toVFunctor.forget.map (ForgetEnrichment.of V a ◁ f) ≫ (G.vTensorIso a c).hom := by
  have h := G.vTensorIso_hom_naturality (a := a) (b := b) (c := a) (d := c)
    (𝟙 (ForgetEnrichment.of V a)) f
  have h1 : 𝟙 (ForgetEnrichment.of V a) ⊗ₘ f = ForgetEnrichment.of V a ◁ f := id_tensorHom _ _
  have h2 : G.toVFunctor.forget.map (𝟙 (ForgetEnrichment.of V a)) ⊗ₘ G.toVFunctor.forget.map f =
      ForgetEnrichment.of V (G.toVFunctor.obj a) ◁ G.toVFunctor.forget.map f := by
    rw [G.toVFunctor.forget.map_id, id_tensorHom]; rfl
  rw [h1, h2] at h
  exact h.symm

private lemma vTensorIso_hom_whiskerRight (G : VMonoidalFunctor V D E) {a b : D}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (c : D) :
    (G.vTensorIso a c).hom ≫
        (G.toVFunctor.forget.map f ▷ ForgetEnrichment.of V (G.toVFunctor.obj c)) =
      G.toVFunctor.forget.map (f ▷ ForgetEnrichment.of V c) ≫ (G.vTensorIso b c).hom := by
  have h := G.vTensorIso_hom_naturality (a := a) (b := c) (c := b) (d := c)
    f (𝟙 (ForgetEnrichment.of V c))
  have h1 : f ⊗ₘ 𝟙 (ForgetEnrichment.of V c) = f ▷ ForgetEnrichment.of V c := tensorHom_id _ _
  have h2 : G.toVFunctor.forget.map f ⊗ₘ G.toVFunctor.forget.map (𝟙 (ForgetEnrichment.of V c)) =
      G.toVFunctor.forget.map f ▷ ForgetEnrichment.of V (G.toVFunctor.obj c) := by
    rw [G.toVFunctor.forget.map_id, tensorHom_id]; rfl
  rw [h1, h2] at h
  exact h.symm

private lemma comp_vAssociativity (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E)
    (a b c : C) :
    (F.toVFunctor.comp V G.toVFunctor).forget.map
        (VMonoidalCategory.vAssociator (V := V) a b c).hom ≫
      (G.toVFunctor.forget.mapIso (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)) ≪≫
        G.vTensorIso (F.toVFunctor.obj a)
          (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V b c))).hom ≫
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.mapIso (F.vTensorIso b c) ≪≫
          G.vTensorIso (F.toVFunctor.obj b) (F.toVFunctor.obj c)).hom) =
    (G.toVFunctor.forget.mapIso (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c) ≪≫
      G.vTensorIso (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
        (F.toVFunctor.obj c)).hom ≫
      ((G.toVFunctor.forget.mapIso (F.vTensorIso a b) ≪≫
        G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj c))) ≫
      (VMonoidalCategory.vAssociator (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))
        (G.toVFunctor.obj (F.toVFunctor.obj b)) (G.toVFunctor.obj (F.toVFunctor.obj c))).hom := by
  rw [enrichedFunctor_comp_forget_map]
  have hF := congrArg G.toVFunctor.forget.map (F.vAssociativity a b c)
  simp only [CategoryTheory.Functor.map_comp] at hF
  change G.toVFunctor.forget.map -- unfold `Iso.trans_hom` and `Functor.mapIso_hom`
        (F.toVFunctor.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom) ≫
      (G.toVFunctor.forget.map (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ≫
        (G.vTensorIso (F.toVFunctor.obj a)
          (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V b c))).hom) ≫
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.map (F.vTensorIso b c).hom ≫
          (G.vTensorIso (F.toVFunctor.obj b) (F.toVFunctor.obj c)).hom)) =
    (G.toVFunctor.forget.map (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
        (G.vTensorIso (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (F.toVFunctor.obj c)).hom) ≫
      ((G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
        (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj c))) ≫
      (VMonoidalCategory.vAssociator (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))
        (G.toVFunctor.obj (F.toVFunctor.obj b)) (G.toVFunctor.obj (F.toVFunctor.obj c))).hom
  have hwl : ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.map (F.vTensorIso b c).hom ≫
          (G.vTensorIso (F.toVFunctor.obj b) (F.toVFunctor.obj c)).hom) =
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
          G.toVFunctor.forget.map (F.vTensorIso b c).hom) ≫
        (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
          (G.vTensorIso (F.toVFunctor.obj b) (F.toVFunctor.obj c)).hom) :=
    whiskerLeft_comp _ _ _
  have hwr : (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj c)) =
      (G.toVFunctor.forget.map (F.vTensorIso a b).hom ▷
          ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj c))) ≫
        ((G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom ▷
          ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj c))) :=
    comp_whiskerRight _ _ _
  rw [hwl, hwr]
  have hGnL := vTensorIso_hom_whiskerLeft G (F.toVFunctor.obj a) (F.vTensorIso b c).hom
  have hGnR := vTensorIso_hom_whiskerRight G (F.vTensorIso a b).hom (F.toVFunctor.obj c)
  simp only [Category.assoc]
  rw [reassoc_of% hGnL, ← Category.assoc (G.toVFunctor.forget.map (F.vTensorIso a _).hom),
    ← Category.assoc (G.toVFunctor.forget.map (F.toVFunctor.forget.map _)), hF]
  simp only [Category.assoc]
  rw [G.vAssociativity (F.toVFunctor.obj a) (F.toVFunctor.obj b) (F.toVFunctor.obj c),
    ← reassoc_of% hGnR]

private lemma comp_vLeftUnitality (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E)
    (a : C) :
    (G.toVFunctor.forget.mapIso (F.vTensorIso (VMonoidalCategory.vUnit V) a) ≪≫
      G.vTensorIso (F.toVFunctor.obj (VMonoidalCategory.vUnit V)) (F.toVFunctor.obj a)).hom ≫
      ((G.toVFunctor.forget.mapIso F.vUnitIso ≪≫ G.vUnitIso).hom ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a))) ≫
      (VMonoidalCategory.vLeftUnitor (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))).hom =
    (F.toVFunctor.comp V G.toVFunctor).forget.map
      (VMonoidalCategory.vLeftUnitor (V := V) a).hom := by
  rw [enrichedFunctor_comp_forget_map]
  have hF := congrArg G.toVFunctor.forget.map (F.vLeftUnitality a)
  simp only [CategoryTheory.Functor.map_comp] at hF -- unfold `Iso.trans_hom`/`mapIso_hom`
  change (G.toVFunctor.forget.map (F.vTensorIso (VMonoidalCategory.vUnit V) a).hom ≫
        (G.vTensorIso (F.toVFunctor.obj (VMonoidalCategory.vUnit V)) (F.toVFunctor.obj a)).hom) ≫
      ((G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom) ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a))) ≫
      (VMonoidalCategory.vLeftUnitor (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))).hom =
    G.toVFunctor.forget.map
      (F.toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom)
  have hwr : (G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom) ▷
        ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) =
      (G.toVFunctor.forget.map F.vUnitIso.hom ▷
          ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a))) ≫
        (G.vUnitIso.hom ▷ ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a))) :=
    comp_whiskerRight _ _ _
  rw [hwr, Category.assoc, Category.assoc]
  have hGn := vTensorIso_hom_whiskerRight G F.vUnitIso.hom (F.toVFunctor.obj a)
  rw [reassoc_of% hGn, G.vLeftUnitality (F.toVFunctor.obj a)]
  exact hF

private lemma comp_vRightUnitality (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E)
    (a : C) :
    (G.toVFunctor.forget.mapIso (F.vTensorIso a (VMonoidalCategory.vUnit V)) ≪≫
      G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj (VMonoidalCategory.vUnit V))).hom ≫
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.mapIso F.vUnitIso ≪≫ G.vUnitIso).hom) ≫
      (VMonoidalCategory.vRightUnitor (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))).hom =
    (F.toVFunctor.comp V G.toVFunctor).forget.map
      (VMonoidalCategory.vRightUnitor (V := V) a).hom := by
  rw [enrichedFunctor_comp_forget_map]
  have hF := congrArg G.toVFunctor.forget.map (F.vRightUnitality a)
  simp only [CategoryTheory.Functor.map_comp] at hF -- unfold `Iso.trans_hom`/`mapIso_hom`
  change (G.toVFunctor.forget.map (F.vTensorIso a (VMonoidalCategory.vUnit V)).hom ≫
        (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj (VMonoidalCategory.vUnit V))).hom) ≫
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom)) ≫
      (VMonoidalCategory.vRightUnitor (V := V) (G.toVFunctor.obj (F.toVFunctor.obj a))).hom =
    G.toVFunctor.forget.map
      (F.toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom)
  have hwl : ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
        (G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom) =
      (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁
          G.toVFunctor.forget.map F.vUnitIso.hom) ≫
        (ForgetEnrichment.of V (G.toVFunctor.obj (F.toVFunctor.obj a)) ◁ G.vUnitIso.hom) :=
    whiskerLeft_comp _ _ _
  rw [hwl, Category.assoc, Category.assoc]
  have hGn := vTensorIso_hom_whiskerLeft G (F.toVFunctor.obj a) F.vUnitIso.hom
  rw [reassoc_of% hGn, G.vRightUnitality (F.toVFunctor.obj a)]
  exact hF

private lemma comp_vTensorIso_natural (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E)
    (a b c d : C) :
    VMonoidalCategory.vTensorHom a c b d ≫
      (F.toVFunctor.comp V G.toVFunctor).map (VMonoidalCategory.vTensorObj V a b)
        (VMonoidalCategory.vTensorObj V c d) ≫
      ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
          (VMonoidalCategory.vTensorObj V a b)))
        (ForgetEnrichment.homTo V
          (G.toVFunctor.forget.mapIso (F.vTensorIso c d) ≪≫
            G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom) =
    ((F.toVFunctor.comp V G.toVFunctor).map a c ⊗ₘ
        (F.toVFunctor.comp V G.toVFunctor).map b d) ≫
      VMonoidalCategory.vTensorHom
        (G.toVFunctor.obj (F.toVFunctor.obj a)) (G.toVFunctor.obj (F.toVFunctor.obj c))
        (G.toVFunctor.obj (F.toVFunctor.obj b)) (G.toVFunctor.obj (F.toVFunctor.obj d)) ≫
      ePreComp (V := V)
        (ForgetEnrichment.homTo V
          (G.toVFunctor.forget.mapIso (F.vTensorIso a b) ≪≫
            G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom)
        (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
          (G.toVFunctor.obj (F.toVFunctor.obj d))) := by
  have hcd : ForgetEnrichment.homTo V
        (G.toVFunctor.forget.map (F.vTensorIso c d).hom ≫
          (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom) =
      (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso c d).hom) ⊗ₘ
          ForgetEnrichment.homTo V (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom) ≫
        eComp V (G.toVFunctor.obj (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d)))
          (G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c)
            (F.toVFunctor.obj d)))
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
            (G.toVFunctor.obj (F.toVFunctor.obj d))) := by
    have h := ForgetEnrichment.homTo_comp V (G.toVFunctor.forget.map (F.vTensorIso c d).hom)
      (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom
    rw [Category.assoc] at h
    exact h
  have hab : ForgetEnrichment.homTo V
        (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) =
      (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso a b).hom) ⊗ₘ
          ForgetEnrichment.homTo V (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) ≫
        eComp V (G.toVFunctor.obj (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)))
          (G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a)
            (F.toVFunctor.obj b)))
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj a))
            (G.toVFunctor.obj (F.toVFunctor.obj b))) := by
    have h := ForgetEnrichment.homTo_comp V (G.toVFunctor.forget.map (F.vTensorIso a b).hom)
      (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom
    rw [Category.assoc] at h
    exact h
  change VMonoidalCategory.vTensorHom a c b d ≫ -- unfold `EnrichedFunctor.comp` and `Iso.trans`
        (F.toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
            (VMonoidalCategory.vTensorObj V c d) ≫
          G.toVFunctor.map (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
            (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d))) ≫
        ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V a b)))
          (ForgetEnrichment.homTo V
            (G.toVFunctor.forget.map (F.vTensorIso c d).hom ≫
              (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom)) =
      ((F.toVFunctor.map a c ≫ G.toVFunctor.map (F.toVFunctor.obj a) (F.toVFunctor.obj c)) ⊗ₘ
          (F.toVFunctor.map b d ≫ G.toVFunctor.map (F.toVFunctor.obj b) (F.toVFunctor.obj d))) ≫
        VMonoidalCategory.vTensorHom
          (G.toVFunctor.obj (F.toVFunctor.obj a)) (G.toVFunctor.obj (F.toVFunctor.obj c))
          (G.toVFunctor.obj (F.toVFunctor.obj b)) (G.toVFunctor.obj (F.toVFunctor.obj d)) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
              (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom))
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
            (G.toVFunctor.obj (F.toVFunctor.obj d)))
  let ucd : 𝟙_ V ⟶
      (G.toVFunctor.obj (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d)) ⟶[V]
        G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c)
          (F.toVFunctor.obj d))) :=
    ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso c d).hom)
  let vcd : 𝟙_ V ⟶ (G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c)
        (F.toVFunctor.obj d)) ⟶[V]
      VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
        (G.toVFunctor.obj (F.toVFunctor.obj d))) :=
    ForgetEnrichment.homTo V (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom
  let uab : 𝟙_ V ⟶
      (G.toVFunctor.obj (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b)) ⟶[V]
        G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a)
          (F.toVFunctor.obj b))) :=
    ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso a b).hom)
  let vab : 𝟙_ V ⟶ (G.toVFunctor.obj (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a)
        (F.toVFunctor.obj b)) ⟶[V]
      VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj a))
        (G.toVFunctor.obj (F.toVFunctor.obj b))) :=
    ForgetEnrichment.homTo V (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom
  have hpost : ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
        (VMonoidalCategory.vTensorObj V a b)))
      ((λ_ (𝟙_ V)).inv ≫ (ucd ⊗ₘ vcd) ≫ eComp V _ _ _) =
    ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
        (VMonoidalCategory.vTensorObj V a b))) ucd ≫
      ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
        (VMonoidalCategory.vTensorObj V a b))) vcd := ePostComp_comp _ ucd vcd
  have hpre : ePreComp (V := V) ((λ_ (𝟙_ V)).inv ≫ (uab ⊗ₘ vab) ≫ eComp V _ _ _)
      (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
        (G.toVFunctor.obj (F.toVFunctor.obj d))) =
    ePreComp (V := V) vab
        (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
          (G.toVFunctor.obj (F.toVFunctor.obj d))) ≫
      ePreComp (V := V) uab
        (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
          (G.toVFunctor.obj (F.toVFunctor.obj d))) := ePreComp_comp uab vab _
  rw [hcd, hab, hpost, hpre]
  calc VMonoidalCategory.vTensorHom a c b d ≫
        (F.toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
            (VMonoidalCategory.vTensorObj V c d) ≫
          G.toVFunctor.map (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
            (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d))) ≫
        ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V a b)))
          (ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso c d).hom)) ≫
        ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V a b)))
          (ForgetEnrichment.homTo V
            (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom)
      = (VMonoidalCategory.vTensorHom a c b d ≫
          F.toVFunctor.map (VMonoidalCategory.vTensorObj V a b)
            (VMonoidalCategory.vTensorObj V c d) ≫
          ePostComp (V := V) (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
            (ForgetEnrichment.homTo V (F.vTensorIso c d).hom)) ≫
        G.toVFunctor.map (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) ≫
        ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V a b)))
          (ForgetEnrichment.homTo V
            (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom) := by
        simp only [Category.assoc]
        congr 1; congr 1
        exact (enrichedFunctor_ePostComp_map_assoc G.toVFunctor (F.vTensorIso c d).hom _).symm
    _ = ((F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
          VMonoidalCategory.vTensorHom (F.toVFunctor.obj a) (F.toVFunctor.obj c)
            (F.toVFunctor.obj b) (F.toVFunctor.obj d) ≫
          ePreComp (V := V) (ForgetEnrichment.homTo V (F.vTensorIso a b).hom)
            (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d))) ≫
        G.toVFunctor.map (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) ≫
        ePostComp (V := V) (G.toVFunctor.obj (F.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V a b)))
          (ForgetEnrichment.homTo V
            (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom) := by
        rw [F.vTensorIso_natural a b c d]
    _ = (F.toVFunctor.map a c ⊗ₘ F.toVFunctor.map b d) ≫
        (VMonoidalCategory.vTensorHom (F.toVFunctor.obj a) (F.toVFunctor.obj c)
            (F.toVFunctor.obj b) (F.toVFunctor.obj d) ≫
          G.toVFunctor.map
            (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b))
            (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj c) (F.toVFunctor.obj d)) ≫
          ePostComp (V := V)
            (G.toVFunctor.obj
              (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b)))
            (ForgetEnrichment.homTo V
              (G.vTensorIso (F.toVFunctor.obj c) (F.toVFunctor.obj d)).hom)) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso a b).hom))
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
            (G.toVFunctor.obj (F.toVFunctor.obj d))) := by
        simp only [Category.assoc]
        rw [enrichedFunctor_ePreComp_map_assoc G.toVFunctor (F.vTensorIso a b).hom]
        congr 1; congr 1; congr 1
        exact ePreComp_ePostComp uab vcd
    _ = ((F.toVFunctor.map a c ≫ G.toVFunctor.map (F.toVFunctor.obj a) (F.toVFunctor.obj c)) ⊗ₘ
          (F.toVFunctor.map b d ≫ G.toVFunctor.map (F.toVFunctor.obj b) (F.toVFunctor.obj d))) ≫
        VMonoidalCategory.vTensorHom
          (G.toVFunctor.obj (F.toVFunctor.obj a)) (G.toVFunctor.obj (F.toVFunctor.obj c))
          (G.toVFunctor.obj (F.toVFunctor.obj b)) (G.toVFunctor.obj (F.toVFunctor.obj d)) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom)
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
            (G.toVFunctor.obj (F.toVFunctor.obj d))) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (G.toVFunctor.forget.map (F.vTensorIso a b).hom))
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj (F.toVFunctor.obj c))
            (G.toVFunctor.obj (F.toVFunctor.obj d))) := by
        rw [G.vTensorIso_natural (F.toVFunctor.obj a) (F.toVFunctor.obj b)
          (F.toVFunctor.obj c) (F.toVFunctor.obj d)]
        simp only [Category.assoc]
        rw [tensorHom_comp_tensorHom_assoc]

/-- Composition of `V`-monoidal functors. -/
@[expose]
def comp (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E) :
    VMonoidalFunctor V C E where
  toVFunctor := F.toVFunctor.comp V G.toVFunctor
  vUnitIso := G.toVFunctor.forget.mapIso F.vUnitIso ≪≫ G.vUnitIso
  vTensorIso a b :=
    G.toVFunctor.forget.mapIso (F.vTensorIso a b) ≪≫
      G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)
  vAssociativity a b c := by exact comp_vAssociativity F G a b c
  vLeftUnitality a := by exact comp_vLeftUnitality F G a
  vRightUnitality a := by exact comp_vRightUnitality F G a
  vTensorIso_natural a b c d := by exact comp_vTensorIso_natural F G a b c d

end VMonoidalFunctor

/-- Definition 6.4 (`def:VMonoidalNatTrans`, weak form): A `V`-monoidal natural transformation
between `V`-monoidal functors `(F, ν^F)` and `(G, ν^G)` is a `1_V`-graded `V`-natural
transformation `σ : F ⇒ G` compatible with the unit isomorphisms and oplax tensorators in `D^V`. -/
structure VMonoidalNatTrans (F G : VMonoidalFunctor V C D) where
  /-- Underlying `V`-natural transformation. -/
  toVNatTrans : VNatTrans F.toVFunctor G.toVFunctor
  /-- Compatibility with unit isomorphisms (`σ_{1_C} ≫ η_G = η_F`). -/
  vUnit :
    ForgetEnrichment.homOf V (toVNatTrans.app (VMonoidalCategory.vUnit V)) ≫ G.vUnitIso.hom =
      F.vUnitIso.hom
  /-- Monoidality (`σ_{a ⊗ b} ≫ ν^G_{a,b} = ν^F_{a,b} ≫ (σ_a ⊗ σ_b)`). -/
  vTensor (a b : C) :
    ForgetEnrichment.homOf V (toVNatTrans.app (VMonoidalCategory.vTensorObj V a b)) ≫
        (G.vTensorIso a b).hom =
      (F.vTensorIso a b).hom ≫
        (ForgetEnrichment.homOf V (toVNatTrans.app a) ⊗ₘ
          ForgetEnrichment.homOf V (toVNatTrans.app b))

namespace VMonoidalNatTrans

/-- The underlying natural transformation of a `V`-monoidal natural transformation is monoidal. -/
lemma forget_isMonoidal {F G : VMonoidalFunctor V C D} (σ : VMonoidalNatTrans F G) :
    NatTrans.IsMonoidal σ.toVNatTrans.forget where
  unit := by -- unfold `forgetMonoidal.ε` and `σ.toVNatTrans.forget`
    change F.vUnitIso.inv ≫ ForgetEnrichment.homOf V (σ.toVNatTrans.app _) = G.vUnitIso.inv
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
    exact σ.vUnit
  tensor X Y := by
    let a := ForgetEnrichment.to V X
    let b := ForgetEnrichment.to V Y
    change (F.vTensorIso a b).inv ≫ -- unfold `forgetMonoidal.μ` and `σ.toVNatTrans.forget`
        ForgetEnrichment.homOf V (σ.toVNatTrans.app (VMonoidalCategory.vTensorObj V a b)) =
      (ForgetEnrichment.homOf V (σ.toVNatTrans.app a) ⊗ₘ
        ForgetEnrichment.homOf V (σ.toVNatTrans.app b)) ≫ (G.vTensorIso a b).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact σ.vTensor a b

/-- Identity `V`-monoidal natural transformation. -/
@[expose]
def id (F : VMonoidalFunctor V C D) : VMonoidalNatTrans F F where
  toVNatTrans := VNatTrans.id F.toVFunctor
  vUnit := by
    have h1 : ForgetEnrichment.homOf V
        ((VNatTrans.id F.toVFunctor).app (VMonoidalCategory.vUnit V)) = 𝟙 _ := by
      apply forgetEnrichment_hom_ext (V := V)
      simp [VNatTrans.id]
    rw [h1, Category.id_comp]
  vTensor a b := by
    have h1 : ∀ x : C, ForgetEnrichment.homOf V ((VNatTrans.id F.toVFunctor).app x) = 𝟙 _ :=
      fun x => by apply forgetEnrichment_hom_ext (V := V); simp [VNatTrans.id]
    rw [h1, h1, h1, Category.id_comp]
    have hid : 𝟙 (ForgetEnrichment.of V (F.toVFunctor.obj a)) ⊗ₘ
        𝟙 (ForgetEnrichment.of V (F.toVFunctor.obj b)) =
        𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b))) :=
      id_tensorHom_id (ForgetEnrichment.of V (F.toVFunctor.obj a))
        (ForgetEnrichment.of V (F.toVFunctor.obj b))
    exact (Category.comp_id _).symm.trans (congrArg ((F.vTensorIso a b).hom ≫ ·) hid.symm)

/-- Vertical composition of `V`-monoidal natural transformations. -/
@[expose]
def comp {F G H : VMonoidalFunctor V C D}
    (σ : VMonoidalNatTrans F G) (τ : VMonoidalNatTrans G H) :
    VMonoidalNatTrans F H where
  toVNatTrans := σ.toVNatTrans.comp τ.toVNatTrans
  vUnit := by
    have hcomp : ForgetEnrichment.homOf V
          ((σ.toVNatTrans.comp τ.toVNatTrans).app (VMonoidalCategory.vUnit V)) =
        ForgetEnrichment.homOf V (σ.toVNatTrans.app (VMonoidalCategory.vUnit V)) ≫
          ForgetEnrichment.homOf V (τ.toVNatTrans.app (VMonoidalCategory.vUnit V)) := by
      apply forgetEnrichment_hom_ext (V := V)
      simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
    rw [hcomp, Category.assoc, τ.vUnit, σ.vUnit]
  vTensor a b := by
    have hcomp : ∀ x : C, ForgetEnrichment.homOf V ((σ.toVNatTrans.comp τ.toVNatTrans).app x) =
        ForgetEnrichment.homOf V (σ.toVNatTrans.app x) ≫
          ForgetEnrichment.homOf V (τ.toVNatTrans.app x) := fun x => by
      apply forgetEnrichment_hom_ext (V := V)
      simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
    rw [hcomp, hcomp, hcomp, Category.assoc, τ.vTensor, ← Category.assoc, σ.vTensor,
      Category.assoc]
    congr 1
    exact tensorHom_comp_tensorHom (ForgetEnrichment.homOf V (σ.toVNatTrans.app a))
      (ForgetEnrichment.homOf V (σ.toVNatTrans.app b))
      (ForgetEnrichment.homOf V (τ.toVNatTrans.app a))
      (ForgetEnrichment.homOf V (τ.toVNatTrans.app b))

end VMonoidalNatTrans

/-- A `V`-monoidal natural isomorphism between `V`-monoidal functors. -/
structure VMonoidalNatIso (F G : VMonoidalFunctor V C D) where
  /-- Underlying `V`-natural isomorphism. -/
  toVNatIso : VNatIso F.toVFunctor G.toVFunctor
  /-- Compatibility with unit isomorphisms. -/
  vUnit :
    ForgetEnrichment.homOf V (toVNatIso.hom.app (VMonoidalCategory.vUnit V)) ≫ G.vUnitIso.hom =
      F.vUnitIso.hom
  /-- Monoidality of the forward direction. -/
  vTensor (a b : C) :
    ForgetEnrichment.homOf V (toVNatIso.hom.app (VMonoidalCategory.vTensorObj V a b)) ≫
        (G.vTensorIso a b).hom =
      (F.vTensorIso a b).hom ≫
        (ForgetEnrichment.homOf V (toVNatIso.hom.app a) ⊗ₘ
          ForgetEnrichment.homOf V (toVNatIso.hom.app b))

namespace VMonoidalNatIso

/-- Forward `V`-monoidal natural transformation. -/
@[expose]
def hom {F G : VMonoidalFunctor V C D} (e : VMonoidalNatIso F G) : VMonoidalNatTrans F G where
  toVNatTrans := e.toVNatIso.hom
  vUnit := e.vUnit
  vTensor := e.vTensor

/-- Reflexivity of `V`-monoidal natural isomorphism. -/
@[expose]
def refl (F : VMonoidalFunctor V C D) : VMonoidalNatIso F F where
  toVNatIso := VNatIso.refl F.toVFunctor
  vUnit := (VMonoidalNatTrans.id F).vUnit
  vTensor := (VMonoidalNatTrans.id F).vTensor

/-- Symmetry of `V`-monoidal natural isomorphism. -/
@[expose]
def symm {F G : VMonoidalFunctor V C D} (e : VMonoidalNatIso F G) : VMonoidalNatIso G F where
  toVNatIso := e.toVNatIso.symm
  vUnit := by
    have hhi : ForgetEnrichment.homOf V (e.toVNatIso.inv.app (VMonoidalCategory.vUnit V)) ≫
        ForgetEnrichment.homOf V (e.toVNatIso.hom.app (VMonoidalCategory.vUnit V)) = 𝟙 _ :=
      congrArg (fun t => t.app (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)))
        e.toVNatIso.forget.inv_hom_id -- unfold `e.toVNatIso.symm.hom`
    change ForgetEnrichment.homOf V (e.toVNatIso.inv.app (VMonoidalCategory.vUnit V)) ≫
        F.vUnitIso.hom = G.vUnitIso.hom
    rw [← e.vUnit, ← Category.assoc, hhi, Category.id_comp]
  vTensor a b := by
    have hhi : ∀ x : C,
        ForgetEnrichment.homOf V (e.toVNatIso.hom.app x) ≫
          ForgetEnrichment.homOf V (e.toVNatIso.inv.app x) = 𝟙 _ := fun x =>
      congrArg (fun t => t.app (ForgetEnrichment.of V x)) e.toVNatIso.forget.hom_inv_id
    have : IsIso (ForgetEnrichment.homOf V
        (e.toVNatIso.hom.app (VMonoidalCategory.vTensorObj V a b))) :=
      e.toVNatIso.isIso_app (VMonoidalCategory.vTensorObj V a b) -- unfold `e.toVNatIso.symm`
    change ForgetEnrichment.homOf V (e.toVNatIso.inv.app (VMonoidalCategory.vTensorObj V a b)) ≫
        (F.vTensorIso a b).hom =
      (G.vTensorIso a b).hom ≫
        (ForgetEnrichment.homOf V (e.toVNatIso.inv.app a) ⊗ₘ
          ForgetEnrichment.homOf V (e.toVNatIso.inv.app b))
    rw [← cancel_epi (ForgetEnrichment.homOf V
        (e.toVNatIso.hom.app (VMonoidalCategory.vTensorObj V a b))),
      ← Category.assoc, hhi, Category.id_comp, ← Category.assoc, e.vTensor, Category.assoc]
    have hcomp := tensorHom_comp_tensorHom
      (ForgetEnrichment.homOf V (e.toVNatIso.hom.app a))
      (ForgetEnrichment.homOf V (e.toVNatIso.hom.app b))
      (ForgetEnrichment.homOf V (e.toVNatIso.inv.app a))
      (ForgetEnrichment.homOf V (e.toVNatIso.inv.app b))
    rw [hhi, hhi, id_tensorHom_id] at hcomp
    exact (Category.comp_id _).symm.trans (congrArg ((F.vTensorIso a b).hom ≫ ·) hcomp.symm)

/-- Transitivity of `V`-monoidal natural isomorphism. -/
@[expose]
def trans {F G H : VMonoidalFunctor V C D}
    (e₁ : VMonoidalNatIso F G) (e₂ : VMonoidalNatIso G H) : VMonoidalNatIso F H where
  toVNatIso :=
    { hom := e₁.toVNatIso.hom.comp e₂.toVNatIso.hom
      inv := e₂.toVNatIso.inv.comp e₁.toVNatIso.inv
      hom_inv_id := by
        ext a
        have h1 : ForgetEnrichment.homOf V ((e₁.toVNatIso.hom.comp e₂.toVNatIso.hom).app a) ≫
            ForgetEnrichment.homOf V ((e₂.toVNatIso.inv.comp e₁.toVNatIso.inv).app a) =
            𝟙 (ForgetEnrichment.of V (F.toVFunctor.obj a)) := by
          have hc1 : ForgetEnrichment.homOf V ((e₁.toVNatIso.hom.comp e₂.toVNatIso.hom).app a) =
              ForgetEnrichment.homOf V (e₁.toVNatIso.hom.app a) ≫
                ForgetEnrichment.homOf V (e₂.toVNatIso.hom.app a) := by
            apply forgetEnrichment_hom_ext (V := V)
            simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
          have hc2 : ForgetEnrichment.homOf V ((e₂.toVNatIso.inv.comp e₁.toVNatIso.inv).app a) =
              ForgetEnrichment.homOf V (e₂.toVNatIso.inv.app a) ≫
                ForgetEnrichment.homOf V (e₁.toVNatIso.inv.app a) := by
            apply forgetEnrichment_hom_ext (V := V)
            simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
          have hi1 : ForgetEnrichment.homOf V (e₁.toVNatIso.hom.app a) ≫
              ForgetEnrichment.homOf V (e₁.toVNatIso.inv.app a) = 𝟙 _ :=
            congrArg (fun t => t.app (ForgetEnrichment.of V a)) e₁.toVNatIso.forget.hom_inv_id
          have hi2 : ForgetEnrichment.homOf V (e₂.toVNatIso.hom.app a) ≫
              ForgetEnrichment.homOf V (e₂.toVNatIso.inv.app a) = 𝟙 _ :=
            congrArg (fun t => t.app (ForgetEnrichment.of V a)) e₂.toVNatIso.forget.hom_inv_id
          rw [hc1, hc2, Category.assoc, ← Category.assoc (ForgetEnrichment.homOf V
              (e₂.toVNatIso.hom.app a)), hi2, Category.id_comp, hi1]
        have h2 := congrArg (ForgetEnrichment.homTo V) h1
        rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, Category.assoc] at h2
        exact h2
      inv_hom_id := by
        ext a
        have h1 : ForgetEnrichment.homOf V ((e₂.toVNatIso.inv.comp e₁.toVNatIso.inv).app a) ≫
            ForgetEnrichment.homOf V ((e₁.toVNatIso.hom.comp e₂.toVNatIso.hom).app a) =
            𝟙 (ForgetEnrichment.of V (H.toVFunctor.obj a)) := by
          have hc1 : ForgetEnrichment.homOf V ((e₁.toVNatIso.hom.comp e₂.toVNatIso.hom).app a) =
              ForgetEnrichment.homOf V (e₁.toVNatIso.hom.app a) ≫
                ForgetEnrichment.homOf V (e₂.toVNatIso.hom.app a) := by
            apply forgetEnrichment_hom_ext (V := V)
            simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
          have hc2 : ForgetEnrichment.homOf V ((e₂.toVNatIso.inv.comp e₁.toVNatIso.inv).app a) =
              ForgetEnrichment.homOf V (e₂.toVNatIso.inv.app a) ≫
                ForgetEnrichment.homOf V (e₁.toVNatIso.inv.app a) := by
            apply forgetEnrichment_hom_ext (V := V)
            simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
          have hi1 : ForgetEnrichment.homOf V (e₁.toVNatIso.inv.app a) ≫
              ForgetEnrichment.homOf V (e₁.toVNatIso.hom.app a) = 𝟙 _ :=
            congrArg (fun t => t.app (ForgetEnrichment.of V a)) e₁.toVNatIso.forget.inv_hom_id
          have hi2 : ForgetEnrichment.homOf V (e₂.toVNatIso.inv.app a) ≫
              ForgetEnrichment.homOf V (e₂.toVNatIso.hom.app a) = 𝟙 _ :=
            congrArg (fun t => t.app (ForgetEnrichment.of V a)) e₂.toVNatIso.forget.inv_hom_id
          rw [hc1, hc2, Category.assoc, ← Category.assoc (ForgetEnrichment.homOf V
              (e₁.toVNatIso.inv.app a)), hi1, Category.id_comp, hi2]
        have h2 := congrArg (ForgetEnrichment.homTo V) h1
        rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, Category.assoc] at h2
        exact h2 }
  vUnit := (e₁.hom.comp e₂.hom).vUnit
  vTensor := (e₁.hom.comp e₂.hom).vTensor

/-- Left whiskering of a `V`-monoidal natural isomorphism by a `V`-monoidal functor. -/
@[expose]
def whiskerLeft (F : VMonoidalFunctor V C D) {G H : VMonoidalFunctor V D E}
    (e : VMonoidalNatIso G H) : VMonoidalNatIso (F.comp G) (F.comp H) where
  toVNatIso :=
    { hom := e.toVNatIso.hom.whiskerLeft F.toVFunctor
      inv := e.toVNatIso.inv.whiskerLeft F.toVFunctor
      hom_inv_id := by
        ext a
        exact congrArg (fun t => t.app (F.toVFunctor.obj a)) e.toVNatIso.hom_inv_id
      inv_hom_id := by
        ext a
        exact congrArg (fun t => t.app (F.toVFunctor.obj a)) e.toVNatIso.inv_hom_id }
  vUnit := by
    have hnat : ForgetEnrichment.homOf V
          (e.toVNatIso.hom.app (F.toVFunctor.obj (VMonoidalCategory.vUnit V))) ≫
        H.toVFunctor.forget.map F.vUnitIso.hom =
        G.toVFunctor.forget.map F.vUnitIso.hom ≫
          ForgetEnrichment.homOf V (e.toVNatIso.hom.app (VMonoidalCategory.vUnit V)) :=
      (e.toVNatIso.hom.forget.naturality F.vUnitIso.hom).symm
    change ForgetEnrichment.homOf V -- unfold `whiskerLeft` and `comp.vUnitIso`
          (e.toVNatIso.hom.app (F.toVFunctor.obj (VMonoidalCategory.vUnit V))) ≫
        (H.toVFunctor.forget.map F.vUnitIso.hom ≫ H.vUnitIso.hom) =
      G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom
    rw [← Category.assoc, hnat]
    exact (Category.assoc _ _ _).trans
      (congrArg (G.toVFunctor.forget.map F.vUnitIso.hom ≫ ·) e.vUnit)
  vTensor a b := by
    have hnat : ForgetEnrichment.homOf V
          (e.toVNatIso.hom.app (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))) ≫
        H.toVFunctor.forget.map (F.vTensorIso a b).hom =
        G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          ForgetEnrichment.homOf V (e.toVNatIso.hom.app
            (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b))) :=
      (e.toVNatIso.hom.forget.naturality (F.vTensorIso a b).hom).symm
    change ForgetEnrichment.homOf V -- unfold `whiskerLeft` and `comp.vTensorIso`
          (e.toVNatIso.hom.app (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))) ≫
        (H.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          (H.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) =
      (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) ≫
        (ForgetEnrichment.homOf V (e.toVNatIso.hom.app (F.toVFunctor.obj a)) ⊗ₘ
          ForgetEnrichment.homOf V (e.toVNatIso.hom.app (F.toVFunctor.obj b)))
    rw [← Category.assoc, hnat]
    exact (Category.assoc _ _ _).trans
      ((congrArg (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫ ·)
        (e.vTensor (F.toVFunctor.obj a) (F.toVFunctor.obj b))).trans (Category.assoc _ _ _).symm)

/-- Right whiskering of a `V`-monoidal natural isomorphism by a `V`-monoidal functor. -/
@[expose]
def whiskerRight {F G : VMonoidalFunctor V C D} (e : VMonoidalNatIso F G)
    (H : VMonoidalFunctor V D E) : VMonoidalNatIso (F.comp H) (G.comp H) where
  toVNatIso :=
    { hom := e.toVNatIso.hom.whiskerRight H.toVFunctor
      inv := e.toVNatIso.inv.whiskerRight H.toVFunctor
      hom_inv_id := by
        ext a
        have h := congrArg (fun t => ForgetEnrichment.homTo V
            (H.toVFunctor.forget.map (t.app (ForgetEnrichment.of V a))))
          e.toVNatIso.forget.hom_inv_id
        rw [NatTrans.comp_app, CategoryTheory.Functor.map_comp, NatTrans.id_app,
          CategoryTheory.Functor.map_id, ForgetEnrichment.homTo_comp,
          ForgetEnrichment.homTo_id, Category.assoc] at h
        exact h
      inv_hom_id := by
        ext a
        have h := congrArg (fun t => ForgetEnrichment.homTo V
            (H.toVFunctor.forget.map (t.app (ForgetEnrichment.of V a))))
          e.toVNatIso.forget.inv_hom_id
        rw [NatTrans.comp_app, CategoryTheory.Functor.map_comp, NatTrans.id_app,
          CategoryTheory.Functor.map_id, ForgetEnrichment.homTo_comp,
          ForgetEnrichment.homTo_id, Category.assoc] at h
        exact h }
  vUnit := by
    change H.toVFunctor.forget.map -- unfold `whiskerRight` and `comp.vUnitIso`
          (ForgetEnrichment.homOf V (e.toVNatIso.hom.app (VMonoidalCategory.vUnit V))) ≫
        (H.toVFunctor.forget.map G.vUnitIso.hom ≫ H.vUnitIso.hom) =
      H.toVFunctor.forget.map F.vUnitIso.hom ≫ H.vUnitIso.hom
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, e.vUnit]
  vTensor a b := by
    change H.toVFunctor.forget.map -- unfold `whiskerRight` and `comp.vTensorIso`
          (ForgetEnrichment.homOf V
            (e.toVNatIso.hom.app (VMonoidalCategory.vTensorObj V a b))) ≫
        (H.toVFunctor.forget.map (G.vTensorIso a b).hom ≫
          (H.vTensorIso (G.toVFunctor.obj a) (G.toVFunctor.obj b)).hom) =
      (H.toVFunctor.forget.map (F.vTensorIso a b).hom ≫
          (H.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom) ≫
        (H.toVFunctor.forget.map (ForgetEnrichment.homOf V (e.toVNatIso.hom.app a)) ⊗ₘ
          H.toVFunctor.forget.map
            (ForgetEnrichment.homOf V (e.toVNatIso.hom.app b)))
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, e.vTensor,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      H.vTensorIso_hom_naturality]

end VMonoidalNatIso

/-- A `V`-monoidal equivalence between `V`-monoidal categories `C` and `D`. -/
structure VMonoidalEquivalence (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [BraidedCategory V]
    (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C]
    (D : Type uD) [EnrichedCategory V D] [VMonoidalCategory V D] where
  /-- Forward `V`-monoidal functor `C → D`. -/
  functor : VMonoidalFunctor V C D
  /-- Quasi-inverse `V`-monoidal functor `D → C`. -/
  inverse : VMonoidalFunctor V D C
  /-- Unit `V`-monoidal natural isomorphism `id_C ≅ functor.comp inverse`. -/
  unitIso : VMonoidalNatIso (VMonoidalFunctor.id V C) (functor.comp inverse)
  /-- Counit `V`-monoidal natural isomorphism `inverse.comp functor ≅ id_D`. -/
  counitIso : VMonoidalNatIso (inverse.comp functor) (VMonoidalFunctor.id V D)

namespace VMonoidalEquivalence

/-- Underlying `V`-equivalence of a `V`-monoidal equivalence. -/
@[expose]
def toVEquivalence (e : VMonoidalEquivalence V C D) : VEquivalence V C D where
  functor := e.functor.toVFunctor
  inverse := e.inverse.toVFunctor
  unitIso := e.unitIso.toVNatIso
  counitIso := e.counitIso.toVNatIso

/-- Underlying ordinary equivalence `C^V ≌ D^V`. -/
noncomputable def forgetEquiv (e : VMonoidalEquivalence V C D) :
    ForgetEnrichment V C ≌ ForgetEnrichment V D :=
  e.toVEquivalence.toForgetEquiv

/-- Left unitor `V`-monoidal natural isomorphism `(id_C.comp F) ≅ F`. -/
@[expose]
def idComp (F : VMonoidalFunctor V C D) :
    VMonoidalNatIso ((VMonoidalFunctor.id V C).comp F) F where
  toVNatIso :=
    { hom :=
        { app := fun a => eId V (F.toVFunctor.obj a)
          naturality := fun a b => by -- unfold `(id.comp F).toVFunctor.map`
            change (𝟙 _ ≫ F.toVFunctor.map a b) ≫ ePostComp (V := V) _ (eId V _) =
              F.toVFunctor.map a b ≫ ePreComp (V := V) (eId V _) _
            rw [Category.id_comp, ePostComp_eId, ePreComp_eId] }
      inv :=
        { app := fun a => eId V (F.toVFunctor.obj a)
          naturality := fun a b => by -- unfold `(id.comp F).toVFunctor.map`
            change F.toVFunctor.map a b ≫ ePostComp (V := V) _ (eId V _) =
              (𝟙 _ ≫ F.toVFunctor.map a b) ≫ ePreComp (V := V) (eId V _) _
            rw [Category.id_comp, ePostComp_eId, ePreComp_eId] }
      hom_inv_id := by ext a; exact VNatIso.eId_comp_eId _
      inv_hom_id := by ext a; exact VNatIso.eId_comp_eId _ }
  vUnit := by
    have h1 : ForgetEnrichment.homOf V (eId V (F.toVFunctor.obj (VMonoidalCategory.vUnit V))) =
        𝟙 _ := by apply forgetEnrichment_hom_ext (V := V); simp
    change ForgetEnrichment.homOf V (eId V _) ≫ F.vUnitIso.hom = -- unfold `idComp`/`comp`
      F.toVFunctor.forget.map (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))) ≫
        F.vUnitIso.hom
    rw [h1, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  vTensor a b := by
    have h1 : ∀ x : C, ForgetEnrichment.homOf V (eId V (F.toVFunctor.obj x)) = 𝟙 _ := fun x => by
      apply forgetEnrichment_hom_ext (V := V); simp
    change ForgetEnrichment.homOf V (eId V _) ≫ (F.vTensorIso a b).hom = -- unfold `idComp`
      (F.toVFunctor.forget.map
          (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b))) ≫
          (F.vTensorIso a b).hom) ≫
        (ForgetEnrichment.homOf V (eId V _) ⊗ₘ ForgetEnrichment.homOf V (eId V _))
    rw [h1, h1, h1, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
    have hid : 𝟙 (ForgetEnrichment.of V (F.toVFunctor.obj a)) ⊗ₘ
        𝟙 (ForgetEnrichment.of V (F.toVFunctor.obj b)) =
        𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (F.toVFunctor.obj a) (F.toVFunctor.obj b))) :=
      id_tensorHom_id _ _
    exact (Category.comp_id _).symm.trans (congrArg ((F.vTensorIso a b).hom ≫ ·) hid.symm)

/-- Associator `V`-monoidal natural isomorphism `((F.comp G).comp H) ≅ (F.comp (G.comp H))`. -/
@[expose]
def compAssoc {C' : Type uF} [EnrichedCategory V C'] [VMonoidalCategory V C']
    (F : VMonoidalFunctor V C D) (G : VMonoidalFunctor V D E) (H : VMonoidalFunctor V E C') :
    VMonoidalNatIso ((F.comp G).comp H) (F.comp (G.comp H)) where
  toVNatIso :=
    { hom :=
        { app := fun a => eId V (H.toVFunctor.obj (G.toVFunctor.obj (F.toVFunctor.obj a)))
          naturality := fun a b => by -- unfold triple `comp.toVFunctor.map`
            change ((F.toVFunctor.map a b ≫ G.toVFunctor.map _ _) ≫ H.toVFunctor.map _ _) ≫
                ePostComp (V := V) _ (eId V _) =
              (F.toVFunctor.map a b ≫ (G.toVFunctor.map _ _ ≫ H.toVFunctor.map _ _)) ≫
                ePreComp (V := V) (eId V _) _
            rw [ePostComp_eId, ePreComp_eId, Category.comp_id, Category.comp_id, Category.assoc] }
      inv :=
        { app := fun a => eId V (H.toVFunctor.obj (G.toVFunctor.obj (F.toVFunctor.obj a)))
          naturality := fun a b => by -- unfold triple `comp.toVFunctor.map`
            change (F.toVFunctor.map a b ≫ (G.toVFunctor.map _ _ ≫ H.toVFunctor.map _ _)) ≫
                ePostComp (V := V) _ (eId V _) =
              ((F.toVFunctor.map a b ≫ G.toVFunctor.map _ _) ≫ H.toVFunctor.map _ _) ≫
                ePreComp (V := V) (eId V _) _
            rw [ePostComp_eId, ePreComp_eId, Category.comp_id, Category.comp_id, Category.assoc] }
      hom_inv_id := by ext a; exact VNatIso.eId_comp_eId _
      inv_hom_id := by ext a; exact VNatIso.eId_comp_eId _ }
  vUnit := by
    let u0 : C' := H.toVFunctor.obj (G.toVFunctor.obj (F.toVFunctor.obj
      (VMonoidalCategory.vUnit V)))
    have h1 : ForgetEnrichment.homOf V (eId V u0) = 𝟙 (ForgetEnrichment.of V u0) := by
      apply forgetEnrichment_hom_ext (V := V); simp
    have hmap := enrichedFunctor_comp_forget_map G.toVFunctor H.toVFunctor F.vUnitIso.hom
    have hcomp := H.toVFunctor.forget.map_comp (G.toVFunctor.forget.map F.vUnitIso.hom)
      G.vUnitIso.hom
    change ForgetEnrichment.homOf V (eId V u0) ≫ -- unfold `compAssoc`/`comp.vUnitIso`
        ((G.toVFunctor.comp V H.toVFunctor).forget.map F.vUnitIso.hom ≫
          (H.toVFunctor.forget.map G.vUnitIso.hom ≫ H.vUnitIso.hom)) =
      H.toVFunctor.forget.map (G.toVFunctor.forget.map F.vUnitIso.hom ≫ G.vUnitIso.hom) ≫
        H.vUnitIso.hom
    rw [h1, Category.id_comp]
    exact (congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ H.vUnitIso.hom) hcomp.symm))
  vTensor a b := by
    let obj3 : C → C' := fun x => H.toVFunctor.obj (G.toVFunctor.obj (F.toVFunctor.obj x))
    have h1 : ∀ x : C,
        ForgetEnrichment.homOf V (eId V (obj3 x)) = 𝟙 (ForgetEnrichment.of V (obj3 x)) :=
      fun x => by apply forgetEnrichment_hom_ext (V := V); simp
    have hmap := enrichedFunctor_comp_forget_map G.toVFunctor H.toVFunctor (F.vTensorIso a b).hom
    have hcomp := H.toVFunctor.forget.map_comp (G.toVFunctor.forget.map (F.vTensorIso a b).hom)
      (G.vTensorIso (F.toVFunctor.obj a) (F.toVFunctor.obj b)).hom
    have hid : 𝟙 (ForgetEnrichment.of V (obj3 a)) ⊗ₘ 𝟙 (ForgetEnrichment.of V (obj3 b)) =
        𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (obj3 a) (obj3 b))) :=
      id_tensorHom_id _ _ -- unfold `compAssoc`/`comp.vTensorIso`
    change ForgetEnrichment.homOf V (eId V (obj3 (VMonoidalCategory.vTensorObj V a b))) ≫
        ((G.toVFunctor.comp V H.toVFunctor).forget.map (F.vTensorIso a b).hom ≫
          (H.toVFunctor.forget.map (G.vTensorIso _ _).hom ≫ (H.vTensorIso _ _).hom)) =
      (H.toVFunctor.forget.map
          (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫ (G.vTensorIso _ _).hom) ≫
          (H.vTensorIso _ _).hom) ≫
        (ForgetEnrichment.homOf V (eId V (obj3 a)) ⊗ₘ ForgetEnrichment.homOf V (eId V (obj3 b)))
    rw [h1, h1, h1, Category.id_comp]
    have hL : (G.toVFunctor.comp V H.toVFunctor).forget.map (F.vTensorIso a b).hom ≫
        (H.toVFunctor.forget.map (G.vTensorIso _ _).hom ≫ (H.vTensorIso _ _).hom) =
        H.toVFunctor.forget.map
          (G.toVFunctor.forget.map (F.vTensorIso a b).hom ≫ (G.vTensorIso _ _).hom) ≫
          (H.vTensorIso _ _).hom :=
      (congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (H.vTensorIso _ _).hom) hcomp.symm))
    exact hL.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm))

variable (V C) in
/-- Reflexivity of `V`-monoidal equivalence. -/
@[expose]
def refl : VMonoidalEquivalence V C C where
  functor := VMonoidalFunctor.id V C
  inverse := VMonoidalFunctor.id V C
  unitIso := (idComp (VMonoidalFunctor.id V C)).symm
  counitIso := idComp (VMonoidalFunctor.id V C)

/-- Symmetry of `V`-monoidal equivalence. -/
@[expose]
def symm (e : VMonoidalEquivalence V C D) : VMonoidalEquivalence V D C where
  functor := e.inverse
  inverse := e.functor
  unitIso := e.counitIso.symm
  counitIso := e.unitIso.symm

/-- Transitivity of `V`-monoidal equivalence. -/
@[expose]
def trans (e₁ : VMonoidalEquivalence V C D) (e₂ : VMonoidalEquivalence V D E) :
    VMonoidalEquivalence V C E where
  functor := e₁.functor.comp e₂.functor
  inverse := e₂.inverse.comp e₁.inverse
  unitIso :=
    e₁.unitIso.trans
      (((idComp e₁.inverse).symm.whiskerLeft e₁.functor).trans
        (((e₂.unitIso.whiskerRight e₁.inverse).whiskerLeft e₁.functor).trans
          (((compAssoc e₂.functor e₂.inverse e₁.inverse).whiskerLeft e₁.functor).trans
            (compAssoc e₁.functor e₂.functor (e₂.inverse.comp e₁.inverse)).symm)))
  counitIso :=
    (compAssoc e₂.inverse e₁.inverse (e₁.functor.comp e₂.functor)).trans
      (((compAssoc e₁.inverse e₁.functor e₂.functor).symm.whiskerLeft e₂.inverse).trans
        (((e₁.counitIso.whiskerRight e₂.functor).whiskerLeft e₂.inverse).trans
          (((idComp e₂.functor).whiskerLeft e₂.inverse).trans e₂.counitIso)))

end VMonoidalEquivalence

end VMonoidalFunctors

/-! ### Section 6.2: Closed and Biclosed `V`-Monoidal Categories -/

section ClosedVMonoidal

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

/-- Example 6.5 (`ex:aOtimes- is V-monoidal`): The left tensoring `V`-functor `a ⊗ - : C → C`
for an object `a` of a `V`-monoidal category `C`. -/
@[expose]
def vTensorLeft (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C] (a : C) :
    EnrichedFunctor V C C where
  obj b := VMonoidalCategory.vTensorObj V a b
  map b c := (λ_ (b ⟶[V] c)).inv ≫ (eId V a ▷ (b ⟶[V] c)) ≫
    VMonoidalCategory.vTensorHom a a b c
  map_id b := by
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
    exact VMonoidalCategory.vTensorHom_id (V := V) a b
  map_comp b c d := by
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) a a a b c d
    have hid : (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a) ≫ eComp V a a a = eId V a :=
      VNatIso.eId_comp_eId a
    let X := b ⟶[V] c
    let Y := c ⟶[V] d
    have hmid : (((λ_ X).inv ≫ (eId V a ▷ X)) ⊗ₘ ((λ_ Y).inv ≫ (eId V a ▷ Y))) ≫
          (α_ (a ⟶[V] a) X ((a ⟶[V] a) ⊗ Y)).hom ≫
          ((a ⟶[V] a) ◁ ((α_ X (a ⟶[V] a) Y).inv ≫ ((β_ X (a ⟶[V] a)).hom ▷ Y) ≫
            (α_ (a ⟶[V] a) X Y).hom)) ≫
          (α_ (a ⟶[V] a) (a ⟶[V] a) (X ⊗ Y)).inv =
        (λ_ (X ⊗ Y)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a)) ▷ (X ⊗ Y)) := by
      have hβ : (β_ X (𝟙_ V)).hom = (ρ_ X).hom ≫ (λ_ X).inv := braiding_tensorUnit_right X
      have h1 : ((eId V a ▷ X) ⊗ₘ (eId V a ▷ Y)) ≫
            (α_ (a ⟶[V] a) X ((a ⟶[V] a) ⊗ Y)).hom ≫
            ((a ⟶[V] a) ◁ ((α_ X (a ⟶[V] a) Y).inv ≫ ((β_ X (a ⟶[V] a)).hom ▷ Y) ≫
              (α_ (a ⟶[V] a) X Y).hom)) ≫
            (α_ (a ⟶[V] a) (a ⟶[V] a) (X ⊗ Y)).inv =
          (α_ (𝟙_ V) X (𝟙_ V ⊗ Y)).hom ≫
            (𝟙_ V ◁ ((α_ X (𝟙_ V) Y).inv ≫ ((β_ X (𝟙_ V)).hom ▷ Y) ≫
              (α_ (𝟙_ V) X Y).hom)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ Y)).inv ≫
            ((eId V a ⊗ₘ eId V a) ▷ (X ⊗ Y)) := by
        rw [← tensorHom_id (eId V a), ← tensorHom_id (eId V a), associator_naturality_assoc]
        have h2 : (𝟙 X ⊗ₘ (eId V a ⊗ₘ 𝟙 Y)) ≫
              (α_ X (a ⟶[V] a) Y).inv ≫ ((β_ X (a ⟶[V] a)).hom ▷ Y) ≫ (α_ (a ⟶[V] a) X Y).hom =
            (α_ X (𝟙_ V) Y).inv ≫ ((β_ X (𝟙_ V)).hom ▷ Y) ≫ (α_ (𝟙_ V) X Y).hom ≫
              (eId V a ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) := by
          rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.comp_id, id_tensorHom, braiding_naturality_right, ← tensorHom_id,
            ← Category.id_comp (𝟙 Y), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
            associator_naturality, Category.id_comp]
        rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, h2,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
          ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          ← Category.assoc (eId V a ▷ _), ← tensorHom_def, id_tensorHom_id,
          associator_inv_naturality, tensorHom_id]
        simp only [whiskerLeft_comp, Category.assoc]
      rw [← tensorHom_comp_tensorHom_assoc, h1, hβ]
      have hcoh : ((λ_ X).inv ⊗ₘ (λ_ Y).inv) ≫
            (α_ (𝟙_ V) X (𝟙_ V ⊗ Y)).hom ≫
            (𝟙_ V ◁ ((α_ X (𝟙_ V) Y).inv ≫ (((ρ_ X).hom ≫ (λ_ X).inv) ▷ Y) ≫
              (α_ (𝟙_ V) X Y).hom)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (X ⊗ Y)).inv =
          (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ Y)) := by
        rw [tensorHom_def]
        monoidal
      rw [reassoc_of% hcoh, comp_whiskerRight]
    calc eComp V b c d ≫ (λ_ (b ⟶[V] d)).inv ≫ (eId V a ▷ (b ⟶[V] d)) ≫
            VMonoidalCategory.vTensorHom a a b d
        = (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ Y)) ≫
            (((eId V a ⊗ₘ eId V a) ≫ eComp V a a a) ▷ (X ⊗ Y)) ≫
            ((a ⟶[V] a) ◁ eComp V b c d) ≫ VMonoidalCategory.vTensorHom a a b d := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          conv_lhs => rw [← hid]
          rw [comp_whiskerRight_assoc]
      _ = (λ_ (X ⊗ Y)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a)) ▷ (X ⊗ Y)) ≫
            (eComp V a a a ⊗ₘ eComp V b c d) ≫ VMonoidalCategory.vTensorHom a a b d := by
          rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← tensorHom_def_assoc]
      _ = (((λ_ X).inv ≫ (eId V a ▷ X)) ⊗ₘ ((λ_ Y).inv ≫ (eId V a ▷ Y))) ≫
            (VMonoidalCategory.vTensorHom a a b c ⊗ₘ VMonoidalCategory.vTensorHom a a c d) ≫
            eComp V (VMonoidalCategory.vTensorObj V a b) (VMonoidalCategory.vTensorObj V a c)
              (VMonoidalCategory.vTensorObj V a d) := by
          rw [hcomp, ← reassoc_of% hmid]
      _ = _ := by rw [tensorHom_comp_tensorHom_assoc]; simp only [Category.assoc]; rfl

/-- Example 6.5 (right-hand twin): The right tensoring `V`-functor `- ⊗ a : C → C` for an object
`a` of a `V`-monoidal category `C`. -/
@[expose]
def vTensorRight (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C] (a : C) :
    EnrichedFunctor V C C where
  obj b := VMonoidalCategory.vTensorObj V b a
  map b c := (ρ_ (b ⟶[V] c)).inv ≫ ((b ⟶[V] c) ◁ eId V a) ≫
    VMonoidalCategory.vTensorHom b c a a
  map_id b := by
    have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
    rw [rightUnitor_inv_naturality_assoc, hlr, ← tensorHom_def_assoc]
    exact VMonoidalCategory.vTensorHom_id (V := V) b a
  map_comp b c d := by
    have hcomp := VMonoidalCategory.vTensorHom_comp (V := V) b c d a a a
    have hid : (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a) ≫ eComp V a a a = eId V a :=
      VNatIso.eId_comp_eId a
    let X := b ⟶[V] c
    let Y := c ⟶[V] d
    have hmid : (((ρ_ X).inv ≫ (X ◁ eId V a)) ⊗ₘ ((ρ_ Y).inv ≫ (Y ◁ eId V a))) ≫
          (α_ X (a ⟶[V] a) (Y ⊗ (a ⟶[V] a))).hom ≫
          (X ◁ ((α_ (a ⟶[V] a) Y (a ⟶[V] a)).inv ≫
            ((β_ (a ⟶[V] a) Y).hom ▷ (a ⟶[V] a)) ≫
            (α_ Y (a ⟶[V] a) (a ⟶[V] a)).hom)) ≫
          (α_ X Y ((a ⟶[V] a) ⊗ (a ⟶[V] a))).inv =
        (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a))) := by
      have hβ : (β_ (𝟙_ V) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := braiding_tensorUnit_left Y
      have h1 : ((X ◁ eId V a) ⊗ₘ (Y ◁ eId V a)) ≫
            (α_ X (a ⟶[V] a) (Y ⊗ (a ⟶[V] a))).hom ≫
            (X ◁ ((α_ (a ⟶[V] a) Y (a ⟶[V] a)).inv ≫
              ((β_ (a ⟶[V] a) Y).hom ▷ (a ⟶[V] a)) ≫
              (α_ Y (a ⟶[V] a) (a ⟶[V] a)).hom)) ≫
            (α_ X Y ((a ⟶[V] a) ⊗ (a ⟶[V] a))).inv =
          (α_ X (𝟙_ V) (Y ⊗ 𝟙_ V)).hom ≫
            (X ◁ ((α_ (𝟙_ V) Y (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) Y).hom ▷ 𝟙_ V) ≫
              (α_ Y (𝟙_ V) (𝟙_ V)).hom)) ≫
            (α_ X Y (𝟙_ V ⊗ 𝟙_ V)).inv ≫
            ((X ⊗ Y) ◁ (eId V a ⊗ₘ eId V a)) := by
        rw [← id_tensorHom X, ← id_tensorHom Y, associator_naturality_assoc]
        have h2 : (eId V a ⊗ₘ (𝟙 Y ⊗ₘ eId V a)) ≫
              (α_ (a ⟶[V] a) Y (a ⟶[V] a)).inv ≫
              ((β_ (a ⟶[V] a) Y).hom ▷ (a ⟶[V] a)) ≫
              (α_ Y (a ⟶[V] a) (a ⟶[V] a)).hom =
            (α_ (𝟙_ V) Y (𝟙_ V)).inv ≫ ((β_ (𝟙_ V) Y).hom ▷ 𝟙_ V) ≫
              (α_ Y (𝟙_ V) (𝟙_ V)).hom ≫ (𝟙 Y ⊗ₘ (eId V a ⊗ₘ eId V a)) := by
          rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.comp_id, tensorHom_id, braiding_naturality_left, ← id_tensorHom,
            ← Category.id_comp (eId V a), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
            associator_naturality, Category.id_comp]
        rw [id_tensorHom, ← whiskerLeft_comp_assoc, h2, whiskerLeft_comp_assoc,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        have h3 : X ◁ (𝟙 Y ⊗ₘ (eId V a ⊗ₘ eId V a)) ≫
              (α_ X Y ((a ⟶[V] a) ⊗ (a ⟶[V] a))).inv =
            (α_ X Y (𝟙_ V ⊗ 𝟙_ V)).inv ≫ ((X ⊗ Y) ◁ (eId V a ⊗ₘ eId V a)) := by
          rw [← id_tensorHom X, associator_inv_naturality, id_tensorHom_id, id_tensorHom]
        rw [h3]
        simp only [whiskerLeft_comp, Category.assoc]
      rw [← tensorHom_comp_tensorHom_assoc, h1, hβ]
      have hcoh : ((ρ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫
            (α_ X (𝟙_ V) (Y ⊗ 𝟙_ V)).hom ≫
            (X ◁ ((α_ (𝟙_ V) Y (𝟙_ V)).inv ≫ (((λ_ Y).hom ≫ (ρ_ Y).inv) ▷ 𝟙_ V) ≫
              (α_ Y (𝟙_ V) (𝟙_ V)).hom)) ≫
            (α_ X Y (𝟙_ V ⊗ 𝟙_ V)).inv =
          (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ (λ_ (𝟙_ V)).inv) := by
        rw [tensorHom_def]
        monoidal
      rw [reassoc_of% hcoh, whiskerLeft_comp]
    calc eComp V b c d ≫ (ρ_ (b ⟶[V] d)).inv ≫ ((b ⟶[V] d) ◁ eId V a) ≫
            VMonoidalCategory.vTensorHom b d a a
        = (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ (λ_ (𝟙_ V)).inv) ≫
            ((X ⊗ Y) ◁ ((eId V a ⊗ₘ eId V a) ≫ eComp V a a a)) ≫
            (eComp V b c d ▷ (a ⟶[V] a)) ≫ VMonoidalCategory.vTensorHom b d a a := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          conv_lhs => rw [← hid]
          rw [whiskerLeft_comp_assoc]
      _ = (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V a))) ≫
            (eComp V b c d ⊗ₘ eComp V a a a) ≫ VMonoidalCategory.vTensorHom b d a a := by
          rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ← tensorHom_def'_assoc]
      _ = (((ρ_ X).inv ≫ (X ◁ eId V a)) ⊗ₘ ((ρ_ Y).inv ≫ (Y ◁ eId V a))) ≫
            (VMonoidalCategory.vTensorHom b c a a ⊗ₘ VMonoidalCategory.vTensorHom c d a a) ≫
            eComp V (VMonoidalCategory.vTensorObj V b a) (VMonoidalCategory.vTensorObj V c a)
              (VMonoidalCategory.vTensorObj V d a) := by
          rw [hcomp, ← reassoc_of% hmid]
      _ = _ := by rw [tensorHom_comp_tensorHom_assoc]; simp only [Category.assoc]; rfl

/-- The underlying functor of `vTensorLeft V a` acts on morphisms as `a ◁ f`. -/
lemma vTensorLeft_forget_map (a : C) {b c : ForgetEnrichment V C} (f : b ⟶ c) :
    (vTensorLeft V a).forget.map f = ForgetEnrichment.of V a ◁ f := by
  apply forgetEnrichment_hom_ext (V := V)
  have hR := forgetEnrichment_homTo_whiskerLeft (V := V) (ForgetEnrichment.of V a) f
  let g := ForgetEnrichment.homTo V f
  have hL : ForgetEnrichment.homTo V ((vTensorLeft V a).forget.map f) =
      (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ g) ≫
        VMonoidalCategory.vTensorHom a a (ForgetEnrichment.to V b) (ForgetEnrichment.to V c) := by
    -- Unfold `(vTensorLeft V a).forget.map`.
    change g ≫ (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a _ _ = _
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  exact hL.trans hR.symm

/-- The underlying functor of `vTensorRight V a` acts on morphisms as `f ▷ a`. -/
lemma vTensorRight_forget_map (a : C) {b c : ForgetEnrichment V C} (f : b ⟶ c) :
    (vTensorRight V a).forget.map f = f ▷ ForgetEnrichment.of V a := by
  apply forgetEnrichment_hom_ext (V := V)
  have hR := forgetEnrichment_homTo_whiskerRight (V := V) f (ForgetEnrichment.of V a)
  let g := ForgetEnrichment.homTo V f
  have hL : ForgetEnrichment.homTo V ((vTensorRight V a).forget.map f) =
      (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V a) ≫
        VMonoidalCategory.vTensorHom (ForgetEnrichment.to V b) (ForgetEnrichment.to V c) a a := by
    -- Unfold `(vTensorRight V a).forget.map`.
    change g ≫ (ρ_ _).inv ≫ (_ ◁ eId V a) ≫ VMonoidalCategory.vTensorHom _ _ a a = _
    have hu : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
    rw [rightUnitor_inv_naturality_assoc, hu, ← tensorHom_def_assoc]
  exact hL.trans hR.symm

/-- Natural isomorphism `(vTensorLeft V a).forget ≅ tensorLeft (ForgetEnrichment.of V a)`. -/
@[expose]
def vTensorLeftForgetIso (a : C) :
    (vTensorLeft V a).forget ≅ tensorLeft (ForgetEnrichment.of V a) :=
  NatIso.ofComponents
    (fun b =>
      { hom := 𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V b)))
        inv := 𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V b)))
        hom_inv_id := Category.id_comp _
        inv_hom_id := Category.id_comp _ })
    (fun f => by -- unfold `tensorLeft` map to whiskering
      change (vTensorLeft V a).forget.map f ≫ 𝟙 _ = 𝟙 _ ≫ (ForgetEnrichment.of V a ◁ f)
      rw [Category.comp_id, Category.id_comp, vTensorLeft_forget_map])

/-- Natural isomorphism `(vTensorRight V a).forget ≅ tensorRight (ForgetEnrichment.of V a)`. -/
@[expose]
def vTensorRightForgetIso (a : C) :
    (vTensorRight V a).forget ≅ tensorRight (ForgetEnrichment.of V a) :=
  NatIso.ofComponents
    (fun b =>
      { hom := 𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V b) a))
        inv := 𝟙 (ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V b) a))
        hom_inv_id := Category.id_comp _
        inv_hom_id := Category.id_comp _ })
    (fun f => by -- unfold `tensorRight` map to whiskering
      change (vTensorRight V a).forget.map f ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ ForgetEnrichment.of V a)
      rw [Category.comp_id, Category.id_comp, vTensorRight_forget_map])

end ClosedVMonoidal

end Papers.arxiv_1809_09782
