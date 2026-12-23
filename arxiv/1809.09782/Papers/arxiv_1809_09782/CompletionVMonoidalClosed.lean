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

public import Papers.arxiv_1809_09782.CompletionVMonoidalInst

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closure of `Completion V C` (Proposition 8.10)

This file formalizes Proposition 8.10 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`). The
explicit formulas of Example 8.8 and of `(a ◀ u) ⊗ -` in Definition 8.9 are in
`CompletionRigidTensorFormulas.lean`, and the `V`-functor `[a ◀ u, -]` of Definition 8.9 with
the paper's `V`-adjunction via `θ̄` is in `CompletionRigidInternalHom.lean`. Here the right
`V`-adjoint of `(a ◀ u) ⊗ -` is instead obtained by composing the image under `completionMap` of
`(a ⊗ -) ⊣_V [a, -]` with the `V`-adjunction given by the exact pairing `(1_C ◀ ᘁu, 1_C ◀ u)`.
- `vAdjunctionComp`, `vAdjunctionOfVNatIsoLeft`: composition and transport of `V`-adjunctions.
- `completionMap`, `completionMapVAdj`: functoriality of `Completion V` on `V`-functors and
  `V`-adjunctions.
- `completionExactPairingOfExactPairing`: lifting exact pairings `(u, v)` in `V` to exact
  pairings `(1_C ◀ u, 1_C ◀ v)` in `(Completion V C)^V`.
- **Proposition 8.10** (`completion_isClosedVMonoidal_of_leftRigid`,
  `completion_isRightClosedVMonoidal_of_rightRigid`, `completion_isBiclosedVMonoidal_of_rigid`):
  if `V` is left-rigid (resp. right-rigid, rigid) and `C` is closed (resp. right-closed,
  biclosed), then `Completion V C` is closed (resp. right-closed, biclosed).
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD uE

public section

/-! ### Part 3: Proposition 8.10 — Closure of `Completion V C` -/

section VAdjunctionTools

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

/-- Composition of `V`-adjunctions: if `L₁ ⊣_V R₁` and `L₂ ⊣_V R₂`, then
`L₁ ⋙_V L₂ ⊣_V R₂ ⋙_V R₁`. -/
@[expose]
noncomputable def vAdjunctionComp
    {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    {E : Type uE} [EnrichedCategory V E]
    {L₁ : EnrichedFunctor V C D} {R₁ : EnrichedFunctor V D C}
    {L₂ : EnrichedFunctor V D E} {R₂ : EnrichedFunctor V E D}
    (adj₁ : VAdjunction L₁ R₁) (adj₂ : VAdjunction L₂ R₂) :
    VAdjunction (L₁.comp V L₂) (R₂.comp V R₁) where
  homIso a e := (adj₂.homIso (L₁.obj a) e).trans (adj₁.homIso a (R₂.obj e))
  naturality_left a b e := by
    change eComp V a b (R₁.obj (R₂.obj e)) ≫ -- unfold enriched `eComp`/`eId`
        (adj₁.homIso a (R₂.obj e)).inv ≫ (adj₂.homIso (L₁.obj a) e).inv =
      ((L₁.map a b ≫ L₂.map (L₁.obj a) (L₁.obj b)) ⊗ₘ
          ((adj₁.homIso b (R₂.obj e)).inv ≫ (adj₂.homIso (L₁.obj b) e).inv)) ≫
        eComp V (L₂.obj (L₁.obj a)) (L₂.obj (L₁.obj b)) e
    rw [← Category.assoc, adj₁.naturality_left, Category.assoc, adj₂.naturality_left,
      ← tensorHom_comp_tensorHom_assoc]
  naturality_right a e₁ e₂ := by
    change eComp V (L₂.obj (L₁.obj a)) e₁ e₂ ≫ -- unfold enriched `eComp`/`eId`
        (adj₂.homIso (L₁.obj a) e₂).hom ≫ (adj₁.homIso a (R₂.obj e₂)).hom =
      (((adj₂.homIso (L₁.obj a) e₁).hom ≫ (adj₁.homIso a (R₂.obj e₁)).hom) ⊗ₘ
          (R₂.map e₁ e₂ ≫ R₁.map (R₂.obj e₁) (R₂.obj e₂))) ≫
        eComp V a (R₁.obj (R₂.obj e₁)) (R₁.obj (R₂.obj e₂))
    rw [← Category.assoc, adj₂.naturality_right, Category.assoc, adj₁.naturality_right,
      ← tensorHom_comp_tensorHom_assoc]

/-- Transport a `V`-adjunction `L₂ ⊣_V R` along a `V`-natural isomorphism `L₁ ≅_V L₂`. -/
@[expose]
noncomputable def vAdjunctionOfVNatIsoLeft
    {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    {L₁ L₂ : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (e : ∀ a : C, ForgetEnrichment.of V (L₁.obj a) ≅ ForgetEnrichment.of V (L₂.obj a))
    (he : ∀ a b : C,
      L₁.map a b ≫ ePostComp (V := V) (L₁.obj a) (ForgetEnrichment.homTo V (e b).hom) =
        L₂.map a b ≫ ePreComp (V := V) (ForgetEnrichment.homTo V (e a).hom) (L₂.obj b))
    (adj : VAdjunction L₂ R) : VAdjunction L₁ R where
  homIso a d :=
    { hom := ePreComp (V := V) (ForgetEnrichment.homTo V (e a).inv) d ≫ (adj.homIso a d).hom
      inv := (adj.homIso a d).inv ≫ ePreComp (V := V) (ForgetEnrichment.homTo V (e a).hom) d
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← ePreComp_comp, ← Category.assoc,
          ← ForgetEnrichment.homTo_comp, Iso.hom_inv_id, ForgetEnrichment.homTo_id,
          ePreComp_eId]
        rfl
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (ePreComp _ _), ← ePreComp_comp,
          ← Category.assoc (λ_ (𝟙_ V)).inv, ← ForgetEnrichment.homTo_comp, Iso.inv_hom_id,
          ForgetEnrichment.homTo_id, ePreComp_eId, Category.id_comp, Iso.inv_hom_id] }
  naturality_left a b d := by
    dsimp only
    rw [← Category.assoc, adj.naturality_left, Category.assoc]
    have he' : eComp V (L₂.obj a) (L₂.obj b) d ≫
          ePreComp (V := V) (ForgetEnrichment.homTo V (e a).hom) d =
        (ePreComp (V := V) (ForgetEnrichment.homTo V (e a).hom) (L₂.obj b) ▷ (L₂.obj b ⟶[V] d)) ≫
          eComp V (L₁.obj a) (L₂.obj b) d := by
      rw [eComp_ePreComp]; rfl
    let ehb : 𝟙_ V ⟶ (L₁.obj b ⟶[V] L₂.obj b) := ForgetEnrichment.homTo V (e b).hom
    have hmid : (ePostComp (V := V) (L₁.obj a) ehb ▷ (L₂.obj b ⟶[V] d)) ≫
          eComp V (L₁.obj a) (L₂.obj b) d =
        ((L₁.obj a ⟶[V] L₁.obj b) ◁ ePreComp (V := V) ehb d) ≫
          eComp V (L₁.obj a) (L₁.obj b) d := by
      dsimp only [ePostComp, ePreComp]
      have hassoc : (eComp V (L₁.obj a) (L₁.obj b) (L₂.obj b) ▷ (L₂.obj b ⟶[V] d)) ≫
            eComp V (L₁.obj a) (L₂.obj b) d =
          (α_ (L₁.obj a ⟶[V] L₁.obj b) (L₁.obj b ⟶[V] L₂.obj b) (L₂.obj b ⟶[V] d)).hom ≫
            ((L₁.obj a ⟶[V] L₁.obj b) ◁ eComp V (L₁.obj b) (L₂.obj b) d) ≫
            eComp V (L₁.obj a) (L₁.obj b) d := by
        rw [← e_assoc, Iso.hom_inv_id_assoc]
      have hpref : ((ρ_ (L₁.obj a ⟶[V] L₁.obj b)).inv ▷ (L₂.obj b ⟶[V] d)) ≫
            (((L₁.obj a ⟶[V] L₁.obj b) ◁ ehb) ▷ (L₂.obj b ⟶[V] d)) ≫
            (α_ (L₁.obj a ⟶[V] L₁.obj b) (L₁.obj b ⟶[V] L₂.obj b) (L₂.obj b ⟶[V] d)).hom =
          ((L₁.obj a ⟶[V] L₁.obj b) ◁ (λ_ (L₂.obj b ⟶[V] d)).inv) ≫
            ((L₁.obj a ⟶[V] L₁.obj b) ◁ (ehb ▷ (L₂.obj b ⟶[V] d))) := by
        rw [← tensorHom_id ((L₁.obj a ⟶[V] L₁.obj b) ◁ ehb),
          ← id_tensorHom (L₁.obj a ⟶[V] L₁.obj b) ehb, associator_naturality]
        have hco : ((ρ_ (L₁.obj a ⟶[V] L₁.obj b)).inv ▷ (L₂.obj b ⟶[V] d)) ≫
              (α_ (L₁.obj a ⟶[V] L₁.obj b) (𝟙_ V) (L₂.obj b ⟶[V] d)).hom =
            (L₁.obj a ⟶[V] L₁.obj b) ◁ (λ_ (L₂.obj b ⟶[V] d)).inv := by monoidal
        rw [reassoc_of% hco, id_tensorHom, tensorHom_id]
      rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, whiskerLeft_comp, whiskerLeft_comp,
        Category.assoc, Category.assoc, hassoc, reassoc_of% hpref]
    rw [he', tensorHom_def'_assoc, ← comp_whiskerRight_assoc, ← he a b, comp_whiskerRight_assoc]
    -- Unfold `ePostComp`/`ePreComp` enriched composition.
    change ((a ⟶[V] b) ◁ (adj.homIso b d).inv) ≫ (L₁.map a b ▷ (L₂.obj b ⟶[V] d)) ≫
        (ePostComp (V := V) (L₁.obj a) ehb ▷ (L₂.obj b ⟶[V] d)) ≫
        eComp V (L₁.obj a) (L₂.obj b) d =
      (L₁.map a b ⊗ₘ ((adj.homIso b d).inv ≫ ePreComp (V := V) ehb d)) ≫
        eComp V (L₁.obj a) (L₁.obj b) d
    rw [hmid, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← tensorHom_def'_assoc]
  naturality_right a c d := by
    dsimp only
    have h1 : eComp V (L₁.obj a) c d ≫
          ePreComp (V := V) (ForgetEnrichment.homTo V (e a).inv) d =
        (ePreComp (V := V) (ForgetEnrichment.homTo V (e a).inv) c ▷ (c ⟶[V] d)) ≫
          eComp V (L₂.obj a) c d := by
      rw [eComp_ePreComp]; rfl
    rw [← Category.assoc, h1, Category.assoc, adj.naturality_right, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]

end VAdjunctionTools

section CompletionFunctoriality

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Functorial action of `Completion V` on a `V`-functor `F : C → D`: on objects
`a ◀ u ↦ F(a) ◀ u`, on hom-objects `(ihom u).map (F.map a b ▷ v)`. -/
@[expose]
noncomputable def completionMap {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] (F : EnrichedFunctor V C D) :
    EnrichedFunctor V (Completion V C) (Completion V D) where
  obj x := Completion.mk (F.obj x.obj) x.act
  map x y := (ihom x.act).map (F.map x.obj y.obj ▷ y.act)
  map_id x := by
    apply uncurry'_injective (X := x.act)
    rw [MonoidalClosed.uncurry', uncurry_natural_left, uncurry_ihom_map,
      ← Category.assoc (x.act ◁ eId V x), ← uncurry_eq]
    have h1 := uncurry'_eId_completion x
    have h2 := uncurry'_eId_completion (Completion.mk (F.obj x.obj) x.act)
    rw [MonoidalClosed.uncurry'] at h1
    rw [← Category.assoc (ρ_ x.act).inv, h1, h2]
    dsimp only [Completion.obj, Completion.act]
    rw [Category.assoc, ← comp_whiskerRight, F.map_id]
  map_comp x y z := by
    apply uncurry_injective (A := x.act)
    rw [uncurry_natural_left, uncurry_ihom_map, ← Category.assoc, ← uncurry_eq,
      uncurry_eComp_completion, uncurry_natural_left, uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act]
    rw [tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← uncurry_eq, uncurry_ihom_map, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_ihom_map]
    simp only [Category.assoc]
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp, Category.assoc, associator_inv_naturality_left_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← tensorHom_def',
      ← comp_whiskerRight, F.map_comp, comp_whiskerRight]

/-- A `V`-adjunction `L ⊣_V R` lifts directly to `completionMap L ⊣_V completionMap R`. -/
@[expose]
noncomputable def completionMapVAdj {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) : VAdjunction (completionMap L) (completionMap R) where
  homIso x y := (ihom x.act).mapIso (tensorIso (adj.homIso x.obj y.obj) (Iso.refl y.act))
  naturality_left x y z := by
    apply uncurry_injective (A := x.act)
    have hL : ((ihom x.act).mapIso (tensorIso (adj.homIso x.obj z.obj) (Iso.refl z.act))).inv =
        (ihom x.act).map ((adj.homIso x.obj z.obj).inv ▷ z.act) := by
      dsimp only [Functor.mapIso_inv, tensorIso, Iso.refl]; rw [tensorHom_id]
    have hR : ((ihom y.act).mapIso (tensorIso (adj.homIso y.obj z.obj) (Iso.refl z.act))).inv =
        (ihom y.act).map ((adj.homIso y.obj z.obj).inv ▷ z.act) := by
      dsimp only [Functor.mapIso_inv, tensorIso, Iso.refl]; rw [tensorHom_id]
    change uncurry (A := x.act) -- unfold `Completion` enriched data
        (eComp V x y (Completion.mk (R.obj z.obj) z.act) ≫
          ((ihom x.act).mapIso (tensorIso (adj.homIso x.obj z.obj) (Iso.refl z.act))).inv) =
      uncurry (A := x.act)
        (((ihom x.act).map (L.map x.obj y.obj ▷ y.act) ⊗ₘ
          ((ihom y.act).mapIso (tensorIso (adj.homIso y.obj z.obj) (Iso.refl z.act))).inv) ≫
          eComp V (Completion.mk (L.obj x.obj) x.act) (Completion.mk (L.obj y.obj) y.act) z)
    rw [hL, hR, uncurry_natural_left, uncurry_ihom_map, ← Category.assoc,
      ← uncurry_eq, uncurry_eComp_completion, uncurry_natural_left, uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act]
    let f₁ : (x ⟶[V] y) ⟶
        (Completion.mk (L.obj x.obj) x.act ⟶[V] Completion.mk (L.obj y.obj) y.act) :=
      (ihom x.act).map (L.map x.obj y.obj ▷ y.act)
    let f₂ : (y ⟶[V] Completion.mk (R.obj z.obj) z.act) ⟶
        (Completion.mk (L.obj y.obj) y.act ⟶[V] z) :=
      (ihom y.act).map ((adj.homIso y.obj z.obj).inv ▷ z.act)
    change _ = (x.act ◁ (f₁ ⊗ₘ f₂)) ≫ -- unfold `Completion` enriched data
        (α_ x.act (Completion.mk (L.obj x.obj) x.act ⟶[V] Completion.mk (L.obj y.obj) y.act)
          (Completion.mk (L.obj y.obj) y.act ⟶[V] z)).inv ≫ _
    rw [tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj, f₁, f₂]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← uncurry_eq, uncurry_ihom_map, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_ihom_map]
    simp only [Category.assoc]
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp, Category.assoc, associator_inv_naturality_left_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← tensorHom_def',
      ← comp_whiskerRight, adj.naturality_left, comp_whiskerRight]
  naturality_right x y z := by
    apply uncurry_injective (A := x.act)
    have hL : ((ihom x.act).mapIso (tensorIso (adj.homIso x.obj z.obj) (Iso.refl z.act))).hom =
        (ihom x.act).map ((adj.homIso x.obj z.obj).hom ▷ z.act) := by
      dsimp only [Functor.mapIso_hom, tensorIso, Iso.refl]; rw [tensorHom_id]
    have hR : ((ihom x.act).mapIso (tensorIso (adj.homIso x.obj y.obj) (Iso.refl y.act))).hom =
        (ihom x.act).map ((adj.homIso x.obj y.obj).hom ▷ y.act) := by
      dsimp only [Functor.mapIso_hom, tensorIso, Iso.refl]; rw [tensorHom_id]
    change uncurry (A := x.act) -- unfold `Completion` enriched data
        (eComp V (Completion.mk (L.obj x.obj) x.act) y z ≫
          ((ihom x.act).mapIso (tensorIso (adj.homIso x.obj z.obj) (Iso.refl z.act))).hom) =
      uncurry (A := x.act)
        ((((ihom x.act).mapIso (tensorIso (adj.homIso x.obj y.obj) (Iso.refl y.act))).hom ⊗ₘ
          (ihom y.act).map (R.map y.obj z.obj ▷ z.act)) ≫
          eComp V x (Completion.mk (R.obj y.obj) y.act) (Completion.mk (R.obj z.obj) z.act))
    rw [hL, hR, uncurry_natural_left, uncurry_ihom_map, ← Category.assoc,
      ← uncurry_eq, uncurry_eComp_completion, uncurry_natural_left, uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act]
    let f₁ : (Completion.mk (L.obj x.obj) x.act ⟶[V] y) ⟶
        (x ⟶[V] Completion.mk (R.obj y.obj) y.act) :=
      (ihom x.act).map ((adj.homIso x.obj y.obj).hom ▷ y.act)
    let f₂ : (y ⟶[V] z) ⟶
        (Completion.mk (R.obj y.obj) y.act ⟶[V] Completion.mk (R.obj z.obj) z.act) :=
      (ihom y.act).map (R.map y.obj z.obj ▷ z.act)
    change _ = (x.act ◁ (f₁ ⊗ₘ f₂)) ≫ -- unfold `Completion` enriched data
        (α_ x.act (x ⟶[V] Completion.mk (R.obj y.obj) y.act)
          (Completion.mk (R.obj y.obj) y.act ⟶[V] Completion.mk (R.obj z.obj) z.act)).inv ≫ _
    rw [tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj, f₁, f₂]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← uncurry_eq, uncurry_ihom_map, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_ihom_map]
    simp only [Category.assoc]
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp, Category.assoc, associator_inv_naturality_left_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← tensorHom_def',
      ← comp_whiskerRight, adj.naturality_right, comp_whiskerRight]

end CompletionFunctoriality

section CompletionClosure

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- For any `a : C`, `vTensorLeft V (a ◀ 1_V)` is `V`-naturally isomorphic to
`completionMap (vTensorLeft V a)` via `b ◀ v ↦ completionMkIso (Iso.refl _) (λ_ v)`. -/
private lemma vTensorLeft_unitAct_vNatIso (a : C) (x y : Completion V C) :
    (vTensorLeft V (Completion.mk a (𝟙_ V))).map x y ≫
        ePostComp (V := V) (Completion.mk (VMonoidalCategory.vTensorObj V a x.obj) (𝟙_ V ⊗ x.act))
          (ForgetEnrichment.homTo V
            (completionMkIso (Iso.refl (ForgetEnrichment.of V
              (VMonoidalCategory.vTensorObj V a y.obj))) (λ_ y.act)).hom) =
      (completionMap (vTensorLeft V a)).map x y ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkIso (Iso.refl (ForgetEnrichment.of V
              (VMonoidalCategory.vTensorObj V a x.obj))) (λ_ x.act)).hom)
          (Completion.mk (VMonoidalCategory.vTensorObj V a y.obj) y.act) := by
  apply uncurry_injective (A := 𝟙_ V ⊗ x.act)
  change uncurry (A := 𝟙_ V ⊗ x.act) -- unfold `Completion` enriched data
      (((λ_ (x ⟶[V] y)).inv ≫ (eId V (Completion.mk a (𝟙_ V)) ▷ (x ⟶[V] y)) ≫
          completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk a (𝟙_ V)) x y) ≫
        ePostComp (V := V) (Completion.mk (VMonoidalCategory.vTensorObj V a x.obj) (𝟙_ V ⊗ x.act))
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a y.obj)))
              (λ_ y.act).hom))) =
    uncurry (A := 𝟙_ V ⊗ x.act)
      ((ihom x.act).map (((λ_ (x.obj ⟶[V] y.obj)).inv ≫ (eId V a ▷ (x.obj ⟶[V] y.obj)) ≫
          VMonoidalCategory.vTensorHom a a x.obj y.obj) ▷ y.act) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a x.obj)))
              (λ_ x.act).hom))
          (Completion.mk (VMonoidalCategory.vTensorObj V a y.obj) y.act))
  rw [uncurry_natural_left, uncurry_ePostComp_completionMkHom, uncurry_natural_left,
    uncurry_ePreComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let idy : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V a y.obj ⟶[V] VMonoidalCategory.vTensorObj V a y.obj) :=
    ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a y.obj)))
  let idx : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V a x.obj ⟶[V] VMonoidalCategory.vTensorObj V a x.obj) :=
    ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a x.obj)))
  have hidy : idy = eId V (VMonoidalCategory.vTensorObj V a y.obj) := ForgetEnrichment.homTo_id V _
  have hidx : idx = eId V (VMonoidalCategory.vTensorObj V a x.obj) := ForgetEnrichment.homTo_id V _
  -- Unfold `Completion` enriched hom/composition definition.
  change ((𝟙_ V ⊗ x.act) ◁ ((λ_ (x ⟶[V] y)).inv ≫ (eId V (Completion.mk a (𝟙_ V)) ▷ (x ⟶[V] y)) ≫
        completionVTensorHom (Completion.mk a (𝟙_ V)) (Completion.mk a (𝟙_ V)) x y)) ≫
      (ihom.ev (𝟙_ V ⊗ x.act)).app _ ≫
      (ePostComp (V := V) (VMonoidalCategory.vTensorObj V a x.obj) idy ⊗ₘ (λ_ y.act).hom) =
    ((𝟙_ V ⊗ x.act) ◁ (ihom x.act).map (((λ_ (x.obj ⟶[V] y.obj)).inv ≫
        (eId V a ▷ (x.obj ⟶[V] y.obj)) ≫ VMonoidalCategory.vTensorHom a a x.obj y.obj) ▷ y.act)) ≫
      ((λ_ x.act).hom ▷ _) ≫ (ihom.ev x.act).app _ ≫
      (ePreComp (V := V) idx (VMonoidalCategory.vTensorObj V a y.obj) ▷ y.act)
  rw [hidy, hidx, ePostComp_eId, ePreComp_eId, id_whiskerRight]
  dsimp only [Completion.obj, Completion.act, Functor.id_obj]
  rw [Category.comp_id, id_tensorHom, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← uncurry_eq, uncurry_ihom_map]
  dsimp only [Functor.id_obj]
  let id1 : 𝟙_ V ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ 𝟙_ V) := eId V (Completion.mk a (𝟙_ V))
  let H : V := (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)
  let evH : x.act ⊗ H ⟶ (x.obj ⟶[V] y.obj) ⊗ y.act :=
    (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act)
  have h1 : (𝟙_ V ◁ id1) ≫ (ihom.ev (𝟙_ V)).app ((a ⟶[V] a) ⊗ 𝟙_ V) =
      (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V) := by
    have hu := uncurry'_eId_completion (Completion.mk a (𝟙_ V))
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ (𝟙_ V)) _).symm.trans (congrArg ((ρ_ (𝟙_ V)).hom ≫ ·) hu)
  have hbr1 : (x.act ◁ id1) ≫ (β_ x.act _).hom = (β_ x.act (𝟙_ V)).hom ≫ (id1 ▷ x.act) := by
    rw [← id_tensorHom x.act, braiding_naturality, tensorHom_id]
  have hbr_x : (β_ x.act (𝟙_ V)).hom = (ρ_ x.act).hom ≫ (λ_ x.act).inv :=
    braiding_tensorUnit_right x.act
  have hbr_inv : (β_ (x.obj ⟶[V] y.obj) (𝟙_ V)).inv =
      (λ_ (x.obj ⟶[V] y.obj)).hom ≫ (ρ_ (x.obj ⟶[V] y.obj)).inv := by
    have h : (β_ (x.obj ⟶[V] y.obj) (𝟙_ V)).hom ≫
        ((λ_ (x.obj ⟶[V] y.obj)).hom ≫ (ρ_ (x.obj ⟶[V] y.obj)).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_right]; monoidal
    rw [← Category.comp_id (β_ (x.obj ⟶[V] y.obj) (𝟙_ V)).inv, ← h, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  rw [← Category.assoc ((𝟙_ V ⊗ x.act) ◁ completionVTensorHom _ _ _ _),
    ← uncurry_eq, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  simp only [Category.assoc]
  have hL1 : ((𝟙_ V ⊗ x.act) ◁ (id1 ▷ H)) ≫
        (α_ (𝟙_ V ⊗ x.act) _ H).inv ≫
        (((α_ (𝟙_ V) x.act _).hom ≫ (𝟙_ V ◁ (β_ x.act _).hom) ≫ (α_ (𝟙_ V) _ x.act).inv ≫
          ((ihom.ev (𝟙_ V)).app ((a ⟶[V] a) ⊗ 𝟙_ V) ▷ x.act)) ▷ H) =
      (α_ (𝟙_ V ⊗ x.act) (𝟙_ V) H).inv ≫
        (((α_ (𝟙_ V) x.act (𝟙_ V)).hom ≫ (𝟙_ V ◁ ((ρ_ x.act).hom ≫ (λ_ x.act).inv)) ≫
          (α_ (𝟙_ V) (𝟙_ V) x.act).inv ≫
          (((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V)) ▷ x.act)) ▷ H) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hbr1, hbr_x,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h1]
  -- Unfold `Completion` enriched hom/composition definition.
  change ((𝟙_ V ⊗ x.act) ◁ (λ_ H).inv) ≫ ((𝟙_ V ⊗ x.act) ◁ (id1 ▷ H)) ≫ _ = _
  rw [reassoc_of% hL1, hbr_inv]
  have hpull :
      ((eId V a ▷ 𝟙_ V) ▷ x.act) ▷ H ≫
        (α_ ((a ⟶[V] a) ⊗ 𝟙_ V) x.act H).hom ≫ (((a ⟶[V] a) ⊗ 𝟙_ V) ◁ evH) =
      (α_ (𝟙_ V ⊗ 𝟙_ V) x.act H).hom ≫ ((𝟙_ V ⊗ 𝟙_ V) ◁ evH) ≫
        ((eId V a ▷ 𝟙_ V) ▷ ((x.obj ⟶[V] y.obj) ⊗ y.act)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  calc _ = 𝟙 ((𝟙_ V ⊗ x.act) ⊗ H) ⊗≫
          (((eId V a ▷ 𝟙_ V) ▷ x.act) ▷ H ≫
            (α_ ((a ⟶[V] a) ⊗ 𝟙_ V) x.act H).hom ≫ (((a ⟶[V] a) ⊗ 𝟙_ V) ◁ evH)) ⊗≫
          ((VMonoidalCategory.vTensorHom a a x.obj y.obj ▷ (𝟙_ V ⊗ y.act)) ≫
            (_ ◁ (λ_ y.act).hom)) := by monoidal
    _ = ((λ_ x.act).hom ▷ H) ≫ evH ≫
          (((λ_ (x.obj ⟶[V] y.obj)).inv ≫ (eId V a ▷ (x.obj ⟶[V] y.obj)) ≫
            VMonoidalCategory.vTensorHom a a x.obj y.obj) ▷ y.act) := by
        rw [hpull, ← whisker_exchange]; monoidal

/-- Right-handed twin: `vTensorRight V (a ◀ 1_V)` is `V`-naturally isomorphic to
`completionMap (vTensorRight V a)` via `b ◀ v ↦ completionMkIso (Iso.refl _) (ρ_ v)`. -/
private lemma vTensorRight_unitAct_vNatIso (a : C) (x y : Completion V C) :
    (vTensorRight V (Completion.mk a (𝟙_ V))).map x y ≫
        ePostComp (V := V) (Completion.mk (VMonoidalCategory.vTensorObj V x.obj a) (x.act ⊗ 𝟙_ V))
          (ForgetEnrichment.homTo V
            (completionMkIso (Iso.refl (ForgetEnrichment.of V
              (VMonoidalCategory.vTensorObj V y.obj a))) (ρ_ y.act)).hom) =
      (completionMap (vTensorRight V a)).map x y ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkIso (Iso.refl (ForgetEnrichment.of V
              (VMonoidalCategory.vTensorObj V x.obj a))) (ρ_ x.act)).hom)
          (Completion.mk (VMonoidalCategory.vTensorObj V y.obj a) y.act) := by
  apply uncurry_injective (A := x.act ⊗ 𝟙_ V)
  change uncurry (A := x.act ⊗ 𝟙_ V) -- unfold `Completion` enriched data
      (((ρ_ (x ⟶[V] y)).inv ≫ ((x ⟶[V] y) ◁ eId V (Completion.mk a (𝟙_ V))) ≫
          completionVTensorHom x y (Completion.mk a (𝟙_ V)) (Completion.mk a (𝟙_ V))) ≫
        ePostComp (V := V) (Completion.mk (VMonoidalCategory.vTensorObj V x.obj a) (x.act ⊗ 𝟙_ V))
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V y.obj a)))
              (ρ_ y.act).hom))) =
    uncurry (A := x.act ⊗ 𝟙_ V)
      ((ihom x.act).map (((ρ_ (x.obj ⟶[V] y.obj)).inv ≫ ((x.obj ⟶[V] y.obj) ◁ eId V a) ≫
          VMonoidalCategory.vTensorHom x.obj y.obj a a) ▷ y.act) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj a)))
              (ρ_ x.act).hom))
          (Completion.mk (VMonoidalCategory.vTensorObj V y.obj a) y.act))
  rw [uncurry_natural_left, uncurry_ePostComp_completionMkHom, uncurry_natural_left,
    uncurry_ePreComp_completionMkHom]
  dsimp only [Completion.obj, Completion.act]
  let idy : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V y.obj a ⟶[V] VMonoidalCategory.vTensorObj V y.obj a) :=
    ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V y.obj a)))
  let idx : 𝟙_ V ⟶
      (VMonoidalCategory.vTensorObj V x.obj a ⟶[V] VMonoidalCategory.vTensorObj V x.obj a) :=
    ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V x.obj a)))
  have hidy : idy = eId V (VMonoidalCategory.vTensorObj V y.obj a) := ForgetEnrichment.homTo_id V _
  have hidx : idx = eId V (VMonoidalCategory.vTensorObj V x.obj a) := ForgetEnrichment.homTo_id V _
  -- Unfold `Completion` enriched hom/composition definition.
  change ((x.act ⊗ 𝟙_ V) ◁ ((ρ_ (x ⟶[V] y)).inv ≫ ((x ⟶[V] y) ◁ eId V (Completion.mk a (𝟙_ V))) ≫
        completionVTensorHom x y (Completion.mk a (𝟙_ V)) (Completion.mk a (𝟙_ V)))) ≫
      (ihom.ev (x.act ⊗ 𝟙_ V)).app _ ≫
      (ePostComp (V := V) (VMonoidalCategory.vTensorObj V x.obj a) idy ⊗ₘ (ρ_ y.act).hom) =
    ((x.act ⊗ 𝟙_ V) ◁ (ihom x.act).map (((ρ_ (x.obj ⟶[V] y.obj)).inv ≫
        ((x.obj ⟶[V] y.obj) ◁ eId V a) ≫ VMonoidalCategory.vTensorHom x.obj y.obj a a) ▷ y.act)) ≫
      ((ρ_ x.act).hom ▷ _) ≫ (ihom.ev x.act).app _ ≫
      (ePreComp (V := V) idx (VMonoidalCategory.vTensorObj V y.obj a) ▷ y.act)
  rw [hidy, hidx, ePostComp_eId, ePreComp_eId, id_whiskerRight]
  dsimp only [Completion.obj, Completion.act, Functor.id_obj]
  rw [Category.comp_id, id_tensorHom, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← uncurry_eq, uncurry_ihom_map]
  dsimp only [Functor.id_obj]
  let id1 : 𝟙_ V ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ 𝟙_ V) := eId V (Completion.mk a (𝟙_ V))
  let H : V := (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)
  let evH : x.act ⊗ H ⟶ (x.obj ⟶[V] y.obj) ⊗ y.act :=
    (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act)
  have h1 : (𝟙_ V ◁ id1) ≫ (ihom.ev (𝟙_ V)).app ((a ⟶[V] a) ⊗ 𝟙_ V) =
      (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V) := by
    have hu := uncurry'_eId_completion (Completion.mk a (𝟙_ V))
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ (𝟙_ V)) _).symm.trans (congrArg ((ρ_ (𝟙_ V)).hom ≫ ·) hu)
  have hbr1 : (β_ (𝟙_ V) H).hom = (λ_ H).hom ≫ (ρ_ H).inv := braiding_tensorUnit_left H
  have hbr2 : (y.act ◁ eId V a) ≫ (β_ (a ⟶[V] a) y.act).inv =
      (β_ (𝟙_ V) y.act).inv ≫ (eId V a ▷ y.act) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← tensorHom_id, braiding_naturality,
      id_tensorHom, Iso.inv_hom_id_assoc]
  have hbr2' : (β_ (𝟙_ V) y.act).inv = (ρ_ y.act).hom ≫ (λ_ y.act).inv := by
    have h : (β_ (𝟙_ V) y.act).hom ≫ ((ρ_ y.act).hom ≫ (λ_ y.act).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_left]; monoidal
    rw [← Category.comp_id (β_ (𝟙_ V) y.act).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [← Category.assoc ((x.act ⊗ 𝟙_ V) ◁ completionVTensorHom _ _ _ _),
    ← uncurry_eq, uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  simp only [Category.assoc]
  have hR1 : ((x.act ⊗ 𝟙_ V) ◁ (H ◁ id1)) ≫
        (α_ (x.act ⊗ 𝟙_ V) H _).inv ≫
        (((α_ x.act (𝟙_ V) H).hom ≫ (x.act ◁ (β_ (𝟙_ V) H).hom) ≫ (α_ x.act H (𝟙_ V)).inv ≫
          (evH ▷ 𝟙_ V)) ▷ _) ≫
        (α_ ((x.obj ⟶[V] y.obj) ⊗ y.act) (𝟙_ V) _).hom ≫
        (((x.obj ⟶[V] y.obj) ⊗ y.act) ◁ (ihom.ev (𝟙_ V)).app _) =
      (α_ (x.act ⊗ 𝟙_ V) H (𝟙_ V)).inv ≫
        (((α_ x.act (𝟙_ V) H).hom ≫ (x.act ◁ ((λ_ H).hom ≫ (ρ_ H).inv)) ≫ (α_ x.act H (𝟙_ V)).inv ≫
          (evH ▷ 𝟙_ V)) ▷ 𝟙_ V) ≫
        (α_ ((x.obj ⟶[V] y.obj) ⊗ y.act) (𝟙_ V) (𝟙_ V)).hom ≫
        (((x.obj ⟶[V] y.obj) ⊗ y.act) ◁
          ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V))) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, h1, hbr1]
  -- Unfold `Completion` enriched hom/composition definition.
  change ((x.act ⊗ 𝟙_ V) ◁ (ρ_ H).inv) ≫ ((x.act ⊗ 𝟙_ V) ◁ (H ◁ id1)) ≫ _ = _
  rw [reassoc_of% hR1]
  have hswap : (y.act ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V))) ≫
        (α_ y.act (a ⟶[V] a) (𝟙_ V)).inv ≫ ((β_ (a ⟶[V] a) y.act).inv ▷ 𝟙_ V) =
      (y.act ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv)) ≫ (α_ y.act (𝟙_ V) (𝟙_ V)).inv ≫
        (((ρ_ y.act).hom ≫ (λ_ y.act).inv) ▷ 𝟙_ V) ≫ ((eId V a ▷ y.act) ▷ 𝟙_ V) := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hbr2, hbr2',
      comp_whiskerRight]
  calc _ = 𝟙 ((x.act ⊗ 𝟙_ V) ⊗ H) ⊗≫ ((ρ_ x.act).hom ▷ H) ≫ evH ⊗≫
          ((x.obj ⟶[V] y.obj) ◁ ((y.act ◁ ((ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V))) ≫
            (α_ y.act (a ⟶[V] a) (𝟙_ V)).inv ≫ ((β_ (a ⟶[V] a) y.act).inv ▷ 𝟙_ V))) ⊗≫
          ((VMonoidalCategory.vTensorHom x.obj y.obj a a ▷ (y.act ⊗ 𝟙_ V)) ≫
            (_ ◁ (ρ_ y.act).hom)) := by monoidal
    _ = ((ρ_ x.act).hom ▷ H) ≫ evH ≫
          (((ρ_ (x.obj ⟶[V] y.obj)).inv ≫ ((x.obj ⟶[V] y.obj) ◁ eId V a) ≫
            VMonoidalCategory.vTensorHom x.obj y.obj a a) ▷ y.act) := by
        rw [hswap, ← whisker_exchange]; monoidal

omit [MonoidalClosed V] in
/-- In any `V`-monoidal category `D`, `vTensorLeft V (x ⊗ y)` is `V`-naturally isomorphic to
`(vTensorLeft V y).comp V (vTensorLeft V x)` via `vAssociator x y -`. -/
private lemma vTensorLeft_tensor_vNatIso {D : Type uD} [EnrichedCategory V D]
    [VMonoidalCategory V D] (x y a b : D) :
    (vTensorLeft V (VMonoidalCategory.vTensorObj V x y)).map a b ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V x y) a)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator x y b).hom) =
      ((vTensorLeft V y).comp V (vTensorLeft V x)).map a b ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator x y a).hom)
          (VMonoidalCategory.vTensorObj V x (VMonoidalCategory.vTensorObj V y b)) := by
  have hA := VMonoidalCategory.vAssociator_naturality (V := V) x y a x y b
  let ab : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V x y) b ⟶[V]
      VMonoidalCategory.vTensorObj V x (VMonoidalCategory.vTensorObj V y b)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator x y b).hom
  let aa : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V x y) a ⟶[V]
      VMonoidalCategory.vTensorObj V x (VMonoidalCategory.vTensorObj V y a)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator x y a).hom
  -- Unfold enriched composition `eComp` and identity `eId`.
  change ((λ_ (a ⟶[V] b)).inv ≫ (eId V (VMonoidalCategory.vTensorObj V x y) ▷ (a ⟶[V] b)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V x y)
          (VMonoidalCategory.vTensorObj V x y) a b) ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V x y) a)
        ab =
    (((λ_ (a ⟶[V] b)).inv ≫ (eId V y ▷ (a ⟶[V] b)) ≫ VMonoidalCategory.vTensorHom y y a b) ≫
        (λ_ _).inv ≫ (eId V x ▷ _) ≫ VMonoidalCategory.vTensorHom x x _ _) ≫
      ePreComp (V := V) aa (VMonoidalCategory.vTensorObj V x (VMonoidalCategory.vTensorObj V y b))
  have hA' : (VMonoidalCategory.vTensorHom x x y y ▷ (a ⟶[V] b)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V x y)
          (VMonoidalCategory.vTensorObj V x y) a b ≫
        ePostComp (V := V) _ ab =
      (α_ (x ⟶[V] x) (y ⟶[V] y) (a ⟶[V] b)).hom ≫
        ((x ⟶[V] x) ◁ VMonoidalCategory.vTensorHom y y a b) ≫
        VMonoidalCategory.vTensorHom x x (VMonoidalCategory.vTensorObj V y a)
          (VMonoidalCategory.vTensorObj V y b) ≫
        ePreComp (V := V) aa _ := hA
  simp only [Category.assoc]
  rw [← VMonoidalCategory.vTensorHom_id x y, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hA']
  have h1 : (λ_ (a ⟶[V] b)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eId V y)) ▷ (a ⟶[V] b)) ≫
        (α_ (x ⟶[V] x) (y ⟶[V] y) (a ⟶[V] b)).hom =
      (λ_ (a ⟶[V] b)).inv ≫ (eId V x ▷ (a ⟶[V] b)) ≫ ((x ⟶[V] x) ◁ (λ_ (a ⟶[V] b)).inv) ≫
        ((x ⟶[V] x) ◁ (eId V y ▷ (a ⟶[V] b))) := by
    rw [comp_whiskerRight_assoc, ← tensorHom_id (eId V x ⊗ₘ eId V y),
      associator_naturality, tensorHom_id, tensorHom_def (eId V x) (eId V y ▷ (a ⟶[V] b))]
    have hco : (λ_ (a ⟶[V] b)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (a ⟶[V] b)) ≫
          (α_ (𝟙_ V) (𝟙_ V) (a ⟶[V] b)).hom =
        (λ_ (a ⟶[V] b)).inv ≫ (𝟙_ V ◁ (λ_ (a ⟶[V] b)).inv) := by monoidal
    rw [reassoc_of% hco,
      ← whisker_exchange_assoc (f := eId V x) (g := (λ_ (a ⟶[V] b)).inv)]
  rw [← comp_whiskerRight_assoc, reassoc_of% h1, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc]

omit [MonoidalClosed V] in
/-- Right-handed twin: `vTensorRight V (x ⊗ y)` is `V`-naturally isomorphic to
`(vTensorRight V x).comp V (vTensorRight V y)` via `(vAssociator - x y).symm`. -/
private lemma vTensorRight_tensor_vNatIso {D : Type uD} [EnrichedCategory V D]
    [VMonoidalCategory V D] (x y a b : D) :
    (vTensorRight V (VMonoidalCategory.vTensorObj V x y)).map a b ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V x y))
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator b x y).inv) =
      ((vTensorRight V x).comp V (vTensorRight V y)).map a b ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a x y).inv)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V b x) y) := by
  let ab : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vTensorObj V x y) ⟶[V]
      VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V b x) y) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator b x y).inv
  let aa : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V x y) ⟶[V]
      VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a x) y) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a x y).inv
  let abh : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V b x) y ⟶[V]
      VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vTensorObj V x y)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator b x y).hom
  let aah : 𝟙_ V ⟶ (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a x) y ⟶[V]
      VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V x y)) :=
    ForgetEnrichment.homTo V (VMonoidalCategory.vAssociator a x y).hom
  have hA : (VMonoidalCategory.vTensorHom a b x x ▷ (y ⟶[V] y)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a x)
          (VMonoidalCategory.vTensorObj V b x) y y ≫
        ePostComp (V := V) _ abh =
      (α_ (a ⟶[V] b) (x ⟶[V] x) (y ⟶[V] y)).hom ≫
        ((a ⟶[V] b) ◁ VMonoidalCategory.vTensorHom x x y y) ≫
        VMonoidalCategory.vTensorHom a b (VMonoidalCategory.vTensorObj V x y)
          (VMonoidalCategory.vTensorObj V x y) ≫
        ePreComp (V := V) aah _ :=
    VMonoidalCategory.vAssociator_naturality (V := V) a x y b x y
  have hA' : (α_ (a ⟶[V] b) (x ⟶[V] x) (y ⟶[V] y)).hom ≫
        ((a ⟶[V] b) ◁ VMonoidalCategory.vTensorHom x x y y) ≫
        VMonoidalCategory.vTensorHom a b (VMonoidalCategory.vTensorObj V x y)
          (VMonoidalCategory.vTensorObj V x y) ≫
        ePostComp (V := V) _ ab =
      (VMonoidalCategory.vTensorHom a b x x ▷ (y ⟶[V] y)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a x)
          (VMonoidalCategory.vTensorObj V b x) y y ≫
        ePreComp (V := V) aa _ := by
    have h1 := congrArg (fun k => k ≫ ePostComp (V := V) _ ab ≫ ePreComp (V := V) aa _) hA
    have hab : ePostComp (V := V)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a x) y)
          abh ≫ ePostComp (V := V) _ ab = 𝟙 _ := by
      have hcomp : ForgetEnrichment.homTo V
            ((VMonoidalCategory.vAssociator b x y).hom ≫
              (VMonoidalCategory.vAssociator b x y).inv) =
          ((λ_ (𝟙_ V)).inv ≫ (abh ⊗ₘ ab)) ≫ eComp V _ _ _ :=
        ForgetEnrichment.homTo_comp V _ _
      rw [Iso.hom_inv_id, ForgetEnrichment.homTo_id] at hcomp
      rw [← ePostComp_comp, ← Category.assoc, ← hcomp]
      change ePostComp (V := V) _ (eId V _) = 𝟙 _ -- unfold `ePostComp`/`ePreComp`
      rw [ePostComp_eId]
    have haa : ePreComp (V := V) aah
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V b x) y) ≫
        ePreComp (V := V) aa _ = 𝟙 _ := by
      have hcomp : ForgetEnrichment.homTo V
            ((VMonoidalCategory.vAssociator a x y).inv ≫
              (VMonoidalCategory.vAssociator a x y).hom) =
          ((λ_ (𝟙_ V)).inv ≫ (aa ⊗ₘ aah)) ≫ eComp V _ _ _ :=
        ForgetEnrichment.homTo_comp V _ _
      rw [Iso.inv_hom_id, ForgetEnrichment.homTo_id] at hcomp
      rw [← ePreComp_comp, ← Category.assoc, ← hcomp]
      change ePreComp (V := V) (eId V _) _ = 𝟙 _ -- unfold `ePostComp`/`ePreComp`
      rw [ePreComp_eId]
    simp only [Category.assoc] at h1
    rw [reassoc_of% hab] at h1
    rw [← Category.assoc (ePreComp _ _), ePreComp_ePostComp, Category.assoc, haa,
      Category.comp_id] at h1
    exact h1.symm
  -- Unfold enriched composition `eComp` and identity `eId`.
  change ((ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (VMonoidalCategory.vTensorObj V x y)) ≫
        VMonoidalCategory.vTensorHom a b (VMonoidalCategory.vTensorObj V x y)
          (VMonoidalCategory.vTensorObj V x y)) ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V x y))
        ab =
    (((ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V x) ≫ VMonoidalCategory.vTensorHom a b x x) ≫
        (ρ_ _).inv ≫ (_ ◁ eId V y) ≫ VMonoidalCategory.vTensorHom _ _ y y) ≫
      ePreComp (V := V) aa (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V b x) y)
  simp only [Category.assoc]
  rw [← VMonoidalCategory.vTensorHom_id x y, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  rw [← Iso.inv_hom_id_assoc (α_ (a ⟶[V] b) (x ⟶[V] x) (y ⟶[V] y))
      (((a ⟶[V] b) ◁ VMonoidalCategory.vTensorHom x x y y) ≫ _),
    hA']
  have h1 : (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eId V y))) ≫
        (α_ (a ⟶[V] b) (x ⟶[V] x) (y ⟶[V] y)).inv =
      (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V x) ≫ (ρ_ ((a ⟶[V] b) ⊗ (x ⟶[V] x))).inv ≫
        (((a ⟶[V] b) ⊗ (x ⟶[V] x)) ◁ eId V y) := by
    rw [whiskerLeft_comp_assoc, ← id_tensorHom (a ⟶[V] b) (eId V x ⊗ₘ eId V y),
      associator_inv_naturality, id_tensorHom, tensorHom_def' ((a ⟶[V] b) ◁ eId V x) (eId V y)]
    have hco : (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ (λ_ (𝟙_ V)).inv) ≫
          (α_ (a ⟶[V] b) (𝟙_ V) (𝟙_ V)).inv =
        (ρ_ (a ⟶[V] b)).inv ≫ (ρ_ ((a ⟶[V] b) ⊗ 𝟙_ V)).inv := by monoidal
    rw [reassoc_of% hco, whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  rw [← whiskerLeft_comp_assoc, reassoc_of% h1, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

omit [MonoidalClosed V] in
/-- Transporting `vTensorLeft` along an isomorphism `e : of x ≅ of y` in `D^V`. -/
private lemma vTensorLeft_iso_vNatIso {D : Type uD} [EnrichedCategory V D]
    [VMonoidalCategory V D] {x y : D} (e : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V y)
    (a b : D) :
    (vTensorLeft V x).map a b ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V x a)
          (ForgetEnrichment.homTo V (e.hom ▷ ForgetEnrichment.of V b)) =
      (vTensorLeft V y).map a b ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (e.hom ▷ ForgetEnrichment.of V a))
          (VMonoidalCategory.vTensorObj V y b) := by
  have hL : ForgetEnrichment.homTo V (e.hom ▷ ForgetEnrichment.of V b) =
      (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V e.hom ⊗ₘ eId V b) ≫
        VMonoidalCategory.vTensorHom x y b b := by
    -- Unfold `ForgetEnrichment` monoidal tensor action.
    change ForgetEnrichment.homTo V (vForgetTensorHom e.hom (𝟙 (ForgetEnrichment.of V b))) = _
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl
  have hR : ForgetEnrichment.homTo V (e.hom ▷ ForgetEnrichment.of V a) =
      (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V e.hom ⊗ₘ eId V a) ≫
        VMonoidalCategory.vTensorHom x y a a := by
    -- Unfold `ForgetEnrichment` monoidal tensor action.
    change ForgetEnrichment.homTo V (vForgetTensorHom e.hom (𝟙 (ForgetEnrichment.of V a))) = _
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl
  dsimp only [vTensorLeft, ePostComp, ePreComp]
  rw [hL, hR]
  let A := a ⟶[V] b
  let eh : 𝟙_ V ⟶ (x ⟶[V] y) := ForgetEnrichment.homTo V e.hom
  have hstepL : (λ_ A).inv ≫ (eId V x ▷ A) ≫ VMonoidalCategory.vTensorHom x x a b ≫
        (ρ_ _).inv ≫ (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (eh ⊗ₘ eId V b) ≫
          VMonoidalCategory.vTensorHom x y b b)) ≫ eComp V _ _ _ =
      (λ_ A).inv ≫ (eh ▷ A) ≫ VMonoidalCategory.vTensorHom x y a b := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← tensorHom_def'_assoc (VMonoidalCategory.vTensorHom x x a b),
      VMonoidalCategory.vTensorHom_comp]
    have hbr : (β_ A (𝟙_ V)).hom = (ρ_ A).hom ≫ (λ_ A).inv := braiding_tensorUnit_right A
    have hbr' : (A ◁ eh) ≫ (β_ A (x ⟶[V] y)).hom = (β_ A (𝟙_ V)).hom ≫ (eh ▷ A) := by
      rw [← id_tensorHom A, braiding_naturality, tensorHom_id]
    have h1 : (eId V x ▷ A) ≫ (ρ_ ((x ⟶[V] x) ⊗ A)).inv ≫
          (((x ⟶[V] x) ⊗ A) ◁ (λ_ (𝟙_ V)).inv) ≫ (((x ⟶[V] x) ⊗ A) ◁ (eh ⊗ₘ eId V b)) ≫
          (α_ (x ⟶[V] x) A ((x ⟶[V] y) ⊗ (b ⟶[V] b))).hom ≫
          ((x ⟶[V] x) ◁ ((α_ A (x ⟶[V] y) (b ⟶[V] b)).inv ≫ ((β_ A (x ⟶[V] y)).hom ▷ (b ⟶[V] b)) ≫
            (α_ (x ⟶[V] y) A (b ⟶[V] b)).hom)) ≫
          (α_ (x ⟶[V] x) (x ⟶[V] y) (A ⊗ (b ⟶[V] b))).inv ≫
          (eComp V x x y ⊗ₘ eComp V a b b) =
        (eh ▷ A) := by
      rw [← tensorHom_id (eId V x), rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← tensorHom_id (eId V x ⊗ₘ 𝟙 A), associator_naturality_assoc]
      have hmid : (𝟙 A ⊗ₘ (eh ⊗ₘ eId V b)) ≫ (α_ A (x ⟶[V] y) (b ⟶[V] b)).inv ≫
            ((β_ A (x ⟶[V] y)).hom ▷ (b ⟶[V] b)) ≫ (α_ (x ⟶[V] y) A (b ⟶[V] b)).hom =
          (α_ A (𝟙_ V) (𝟙_ V)).inv ≫ (((ρ_ A).hom ≫ (λ_ A).inv) ▷ 𝟙_ V) ≫
            (α_ (𝟙_ V) A (𝟙_ V)).hom ≫ (eh ⊗ₘ (𝟙 A ⊗ₘ eId V b)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id (β_ A (x ⟶[V] y)).hom,
          tensorHom_comp_tensorHom_assoc, id_tensorHom, hbr', hbr]
        have hsplit : ((((ρ_ A).hom ≫ (λ_ A).inv) ≫ (eh ▷ A)) ⊗ₘ eId V b) =
            (((ρ_ A).hom ≫ (λ_ A).inv) ▷ 𝟙_ V) ≫ ((eh ⊗ₘ 𝟙 A) ⊗ₘ eId V b) := by
          rw [← tensorHom_id ((ρ_ A).hom ≫ (λ_ A).inv), ← tensorHom_id eh,
            tensorHom_comp_tensorHom, Category.id_comp]
        rw [Category.comp_id, hsplit, Category.assoc, associator_naturality]
      rw [associator_naturality_right_assoc, ← id_tensorHom (𝟙_ V), ← id_tensorHom A,
        tensorHom_comp_tensorHom_assoc, Category.id_comp,
        ← id_tensorHom (x ⟶[V] x), tensorHom_comp_tensorHom_assoc, Category.comp_id,
        id_tensorHom_id, Category.comp_id, hmid]
      have h2 : (eId V x ⊗ₘ (eh ⊗ₘ (𝟙 A ⊗ₘ eId V b))) ≫
            (α_ (x ⟶[V] x) (x ⟶[V] y) (A ⊗ (b ⟶[V] b))).inv ≫
            (eComp V x x y ⊗ₘ eComp V a b b) =
          (α_ (𝟙_ V) (𝟙_ V) (A ⊗ 𝟙_ V)).inv ≫
            (((eId V x ⊗ₘ eh) ≫ eComp V x x y) ⊗ₘ ((𝟙 A ⊗ₘ eId V b) ≫ eComp V a b b)) := by
        rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom]
      have hco : (ρ_ (𝟙_ V ⊗ A)).inv ≫ ((𝟙_ V ⊗ A) ◁ (λ_ (𝟙_ V)).inv) ≫
            (α_ (𝟙_ V) A (𝟙_ V ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ A (𝟙_ V) (𝟙_ V)).inv ≫ (((ρ_ A).hom ≫ (λ_ A).inv) ▷ 𝟙_ V) ≫
              (α_ (𝟙_ V) A (𝟙_ V)).hom)) ≫ (α_ (𝟙_ V) (𝟙_ V) (A ⊗ 𝟙_ V)).inv =
          ((λ_ (𝟙_ V)).inv ⊗ₘ (ρ_ A).inv) := by rw [tensorHom_def]; monoidal
      have hid1 : (λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eh) ≫ eComp V x x y = eh := by
        rw [tensorHom_def' (eId V x) eh, Category.assoc, ← leftUnitor_inv_naturality_assoc]
        simpa only [Category.assoc, Category.comp_id] using congrArg (eh ≫ ·) (e_id_comp V x y)
      have hid2 : (ρ_ A).inv ≫ (𝟙 A ⊗ₘ eId V b) ≫ eComp V a b b = 𝟙 A := by
        rw [id_tensorHom]; exact e_comp_id V a b
      rw [← Category.assoc ((α_ A (𝟙_ V) (𝟙_ V)).inv),
        ← Category.assoc ((α_ A (𝟙_ V) (𝟙_ V)).inv ≫ (((ρ_ A).hom ≫ (λ_ A).inv) ▷ 𝟙_ V)),
        ← Category.id_comp (eId V x), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        Category.assoc ((α_ A (𝟙_ V) (𝟙_ V)).inv),
        h2, reassoc_of% hco, tensorHom_comp_tensorHom, hid1, hid2, tensorHom_id]
    rw [reassoc_of% h1]
  have hstepR : (λ_ A).inv ≫ (eId V y ▷ A) ≫ VMonoidalCategory.vTensorHom y y a b ≫
        (λ_ _).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eh ⊗ₘ eId V a) ≫
          VMonoidalCategory.vTensorHom x y a a) ▷ _) ≫ eComp V _ _ _ =
      (λ_ A).inv ≫ (eh ▷ A) ≫ VMonoidalCategory.vTensorHom x y a b := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc (VMonoidalCategory.vTensorHom x y a a),
      VMonoidalCategory.vTensorHom_comp]
    have hbr : (β_ (𝟙_ V) (y ⟶[V] y)).hom = (λ_ (y ⟶[V] y)).hom ≫ (ρ_ (y ⟶[V] y)).inv :=
      braiding_tensorUnit_left _
    have hbr' : (eId V a ▷ (y ⟶[V] y)) ≫ (β_ (a ⟶[V] a) (y ⟶[V] y)).hom =
        (β_ (𝟙_ V) (y ⟶[V] y)).hom ≫ ((y ⟶[V] y) ◁ eId V a) := by
      rw [← tensorHom_id (eId V a), braiding_naturality, id_tensorHom]
    have h1 : (λ_ A).inv ≫ (λ_ (𝟙_ V ⊗ A)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (𝟙_ V ⊗ A)) ≫
          ((eh ⊗ₘ eId V a) ▷ (𝟙_ V ⊗ A)) ≫
          (((x ⟶[V] y) ⊗ (a ⟶[V] a)) ◁ (eId V y ▷ A)) ≫
          (α_ (x ⟶[V] y) (a ⟶[V] a) ((y ⟶[V] y) ⊗ A)).hom ≫
          ((x ⟶[V] y) ◁ ((α_ (a ⟶[V] a) (y ⟶[V] y) A).inv ≫
            ((β_ (a ⟶[V] a) (y ⟶[V] y)).hom ▷ A) ≫ (α_ (y ⟶[V] y) (a ⟶[V] a) A).hom)) ≫
          (α_ (x ⟶[V] y) (y ⟶[V] y) ((a ⟶[V] a) ⊗ A)).inv ≫
          (eComp V x y y ⊗ₘ eComp V a a b) =
        (λ_ A).inv ≫ (eh ▷ A) := by
      have hmid : (eId V a ⊗ₘ (eId V y ▷ A)) ≫ (α_ (a ⟶[V] a) (y ⟶[V] y) A).inv ≫
            ((β_ (a ⟶[V] a) (y ⟶[V] y)).hom ▷ A) ≫ (α_ (y ⟶[V] y) (a ⟶[V] a) A).hom =
          (α_ (𝟙_ V) (𝟙_ V) A).inv ≫ (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ A) ≫
            (α_ (𝟙_ V) (𝟙_ V) A).hom ≫ (eId V y ⊗ₘ (eId V a ⊗ₘ 𝟙 A)) := by
        rw [← tensorHom_id (eId V y), associator_inv_naturality_assoc,
          ← tensorHom_id (β_ (a ⟶[V] a) (y ⟶[V] y)).hom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
        have hbr2 : (eId V a ⊗ₘ eId V y) ≫ (β_ (a ⟶[V] a) (y ⟶[V] y)).hom =
            (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (eId V y ⊗ₘ eId V a) := braiding_naturality (eId V a) (eId V y)
        rw [hbr2, braiding_tensorUnit_left, ← Category.id_comp (𝟙 A),
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
      rw [← tensorHom_def_assoc,
        associator_naturality_assoc, ← id_tensorHom (x ⟶[V] y),
        tensorHom_comp_tensorHom_assoc, Category.comp_id, hmid]
      have h2 : (eh ⊗ₘ (eId V y ⊗ₘ (eId V a ⊗ₘ 𝟙 A))) ≫
            (α_ (x ⟶[V] y) (y ⟶[V] y) ((a ⟶[V] a) ⊗ A)).inv ≫
            (eComp V x y y ⊗ₘ eComp V a a b) =
          (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ A)).inv ≫
            (((eh ⊗ₘ eId V y) ≫ eComp V x y y) ⊗ₘ ((eId V a ⊗ₘ 𝟙 A) ≫ eComp V a a b)) := by
        rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom]
      have hco : (λ_ A).inv ≫ (λ_ (𝟙_ V ⊗ A)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (𝟙_ V ⊗ A)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ A)).hom ≫
            (𝟙_ V ◁ ((α_ (𝟙_ V) (𝟙_ V) A).inv ≫ (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ A) ≫
              (α_ (𝟙_ V) (𝟙_ V) A).hom)) ≫ (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ A)).inv =
          (λ_ A).inv ≫ ((ρ_ (𝟙_ V)).inv ⊗ₘ (λ_ A).inv) := by rw [tensorHom_def]; monoidal
      have hid1 : (ρ_ (𝟙_ V)).inv ≫ (eh ⊗ₘ eId V y) ≫ eComp V x y y = eh := by
        rw [tensorHom_def eh (eId V y), Category.assoc, ← rightUnitor_inv_naturality_assoc]
        simpa only [Category.assoc, Category.comp_id] using congrArg (eh ≫ ·) (e_comp_id V x y)
      have hid2 : (λ_ A).inv ≫ (eId V a ⊗ₘ 𝟙 A) ≫ eComp V a a b = 𝟙 A := by
        rw [tensorHom_id]; exact e_id_comp V a b
      rw [← Category.assoc ((α_ (𝟙_ V) (𝟙_ V) A).inv),
        ← Category.assoc ((α_ (𝟙_ V) (𝟙_ V) A).inv ≫ (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ A)),
        ← Category.id_comp eh, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        Category.id_comp, Category.assoc ((α_ (𝟙_ V) (𝟙_ V) A).inv),
        h2, reassoc_of% hco, tensorHom_comp_tensorHom, hid1, hid2, tensorHom_id]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      reassoc_of% h1]
  simp only [Category.assoc]
  exact hstepL.trans hstepR.symm

omit [MonoidalClosed V] in
/-- Right-handed twin: transporting `vTensorRight` along an isomorphism `e : of x ≅ of y`. -/
private lemma vTensorRight_iso_vNatIso {D : Type uD} [EnrichedCategory V D]
    [VMonoidalCategory V D] {x y : D} (e : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V y)
    (a b : D) :
    (vTensorRight V x).map a b ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a x)
          (ForgetEnrichment.homTo V (ForgetEnrichment.of V b ◁ e.hom)) =
      (vTensorRight V y).map a b ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (ForgetEnrichment.of V a ◁ e.hom))
          (VMonoidalCategory.vTensorObj V b y) := by
  have hL : ForgetEnrichment.homTo V (ForgetEnrichment.of V b ◁ e.hom) =
      (λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ ForgetEnrichment.homTo V e.hom) ≫
        VMonoidalCategory.vTensorHom b b x y := by
    -- Unfold `ForgetEnrichment` monoidal tensor action.
    change ForgetEnrichment.homTo V (vForgetTensorHom (𝟙 (ForgetEnrichment.of V b)) e.hom) = _
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl
  have hR : ForgetEnrichment.homTo V (ForgetEnrichment.of V a ◁ e.hom) =
      (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ ForgetEnrichment.homTo V e.hom) ≫
        VMonoidalCategory.vTensorHom a a x y := by
    -- Unfold `ForgetEnrichment` monoidal tensor action.
    change ForgetEnrichment.homTo V (vForgetTensorHom (𝟙 (ForgetEnrichment.of V a)) e.hom) = _
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl
  dsimp only [vTensorRight, ePostComp, ePreComp]
  rw [hL, hR]
  let A := a ⟶[V] b
  let eh : 𝟙_ V ⟶ (x ⟶[V] y) := ForgetEnrichment.homTo V e.hom
  have hstepL : (ρ_ A).inv ≫ (A ◁ eId V x) ≫ VMonoidalCategory.vTensorHom a b x x ≫
        (ρ_ _).inv ≫ (_ ◁ ((λ_ (𝟙_ V)).inv ≫ (eId V b ⊗ₘ eh) ≫
          VMonoidalCategory.vTensorHom b b x y)) ≫ eComp V _ _ _ =
      (ρ_ A).inv ≫ (A ◁ eh) ≫ VMonoidalCategory.vTensorHom a b x y := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← tensorHom_def'_assoc (VMonoidalCategory.vTensorHom a b x x),
      VMonoidalCategory.vTensorHom_comp]
    have h1 : (A ◁ eId V x) ≫ (ρ_ (A ⊗ (x ⟶[V] x))).inv ≫
          ((A ⊗ (x ⟶[V] x)) ◁ (λ_ (𝟙_ V)).inv) ≫ ((A ⊗ (x ⟶[V] x)) ◁ (eId V b ⊗ₘ eh)) ≫
          (α_ A (x ⟶[V] x) ((b ⟶[V] b) ⊗ (x ⟶[V] y))).hom ≫
          (A ◁ ((α_ (x ⟶[V] x) (b ⟶[V] b) (x ⟶[V] y)).inv ≫
            ((β_ (x ⟶[V] x) (b ⟶[V] b)).hom ▷ (x ⟶[V] y)) ≫
            (α_ (b ⟶[V] b) (x ⟶[V] x) (x ⟶[V] y)).hom)) ≫
          (α_ A (b ⟶[V] b) ((x ⟶[V] x) ⊗ (x ⟶[V] y))).inv ≫
          (eComp V a b b ⊗ₘ eComp V x x y) =
        (A ◁ eh) := by
      have hmid : (eId V x ⊗ₘ (eId V b ⊗ₘ eh)) ≫ (α_ (x ⟶[V] x) (b ⟶[V] b) (x ⟶[V] y)).inv ≫
            ((β_ (x ⟶[V] x) (b ⟶[V] b)).hom ▷ (x ⟶[V] y)) ≫
            (α_ (b ⟶[V] b) (x ⟶[V] x) (x ⟶[V] y)).hom =
          (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ 𝟙_ V) ≫
            (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ (eId V b ⊗ₘ (eId V x ⊗ₘ eh)) := by
        rw [associator_inv_naturality_assoc, ← tensorHom_id (β_ (x ⟶[V] x) (b ⟶[V] b)).hom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
        have hbr2 : (eId V x ⊗ₘ eId V b) ≫ (β_ (x ⟶[V] x) (b ⟶[V] b)).hom =
            (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (eId V b ⊗ₘ eId V x) := braiding_naturality (eId V x) (eId V b)
        rw [hbr2, braiding_tensorUnit_left, ← Category.id_comp eh,
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
      rw [← id_tensorHom A, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← tensorHom_id (𝟙 A ⊗ₘ eId V x), associator_naturality_assoc,
        associator_naturality_right_assoc, ← id_tensorHom A, ← id_tensorHom (𝟙_ V),
        tensorHom_comp_tensorHom_assoc, Category.id_comp,
        tensorHom_comp_tensorHom (f₁ := 𝟙 (𝟙_ V)) (g₁ := eId V x),
        Category.id_comp, Category.comp_id,
        ← id_tensorHom A, tensorHom_comp_tensorHom_assoc, Category.comp_id, hmid]
      have h3 : (𝟙 A ⊗ₘ (eId V b ⊗ₘ (eId V x ⊗ₘ eh))) ≫
            (α_ A (b ⟶[V] b) ((x ⟶[V] x) ⊗ (x ⟶[V] y))).inv ≫
            (eComp V a b b ⊗ₘ eComp V x x y) =
          (α_ A (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).inv ≫
            (((𝟙 A ⊗ₘ eId V b) ≫ eComp V a b b) ⊗ₘ ((eId V x ⊗ₘ eh) ≫ eComp V x x y)) := by
        rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom]
      have hco : (ρ_ (A ⊗ 𝟙_ V)).inv ≫ ((A ⊗ 𝟙_ V) ◁ (λ_ (𝟙_ V)).inv) ≫
            (α_ A (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).hom ≫
            (A ◁ ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ 𝟙_ V) ≫
              (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom)) ≫ (α_ A (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).inv =
          ((ρ_ A).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by rw [tensorHom_def]; monoidal
      have hid1 : (ρ_ A).inv ≫ (𝟙 A ⊗ₘ eId V b) ≫ eComp V a b b = 𝟙 A := by
        rw [id_tensorHom]; exact e_comp_id V a b
      have hid2 : (λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eh) ≫ eComp V x x y = eh := by
        rw [tensorHom_def' (eId V x) eh, Category.assoc, ← leftUnitor_inv_naturality_assoc]
        simpa only [Category.assoc, Category.comp_id] using congrArg (eh ≫ ·) (e_id_comp V x y)
      rw [← Category.assoc ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv),
        ← Category.assoc ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫
          (((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) ▷ 𝟙_ V)),
        ← Category.id_comp (𝟙 A), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        Category.assoc ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv),
        h3, reassoc_of% hco, tensorHom_comp_tensorHom, hid1, hid2, id_tensorHom]
    rw [reassoc_of% h1]
  have hstepR : (ρ_ A).inv ≫ (A ◁ eId V y) ≫ VMonoidalCategory.vTensorHom a b y y ≫
        (λ_ _).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eh) ≫
          VMonoidalCategory.vTensorHom a a x y) ▷ _) ≫ eComp V _ _ _ =
      (ρ_ A).inv ≫ (A ◁ eh) ≫ VMonoidalCategory.vTensorHom a b x y := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc (VMonoidalCategory.vTensorHom a a x y),
      VMonoidalCategory.vTensorHom_comp]
    have hbr : (β_ (𝟙_ V) A).hom = (λ_ A).hom ≫ (ρ_ A).inv := braiding_tensorUnit_left A
    have hbr' : (eh ▷ A) ≫ (β_ (x ⟶[V] y) A).hom = (β_ (𝟙_ V) A).hom ≫ (A ◁ eh) := by
      rw [← tensorHom_id eh, braiding_naturality, id_tensorHom]
    have h1 : (ρ_ A).inv ≫ (λ_ (A ⊗ 𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (A ⊗ 𝟙_ V)) ≫
          ((eId V a ⊗ₘ eh) ▷ (A ⊗ 𝟙_ V)) ≫
          (((a ⟶[V] a) ⊗ (x ⟶[V] y)) ◁ (A ◁ eId V y)) ≫
          (α_ (a ⟶[V] a) (x ⟶[V] y) (A ⊗ (y ⟶[V] y))).hom ≫
          ((a ⟶[V] a) ◁ ((α_ (x ⟶[V] y) A (y ⟶[V] y)).inv ≫
            ((β_ (x ⟶[V] y) A).hom ▷ (y ⟶[V] y)) ≫ (α_ A (x ⟶[V] y) (y ⟶[V] y)).hom)) ≫
          (α_ (a ⟶[V] a) A ((x ⟶[V] y) ⊗ (y ⟶[V] y))).inv ≫
          (eComp V a a b ⊗ₘ eComp V x y y) =
        (ρ_ A).inv ≫ (A ◁ eh) := by
      have hmid : (eh ⊗ₘ (A ◁ eId V y)) ≫ (α_ (x ⟶[V] y) A (y ⟶[V] y)).inv ≫
            ((β_ (x ⟶[V] y) A).hom ▷ (y ⟶[V] y)) ≫ (α_ A (x ⟶[V] y) (y ⟶[V] y)).hom =
          (α_ (𝟙_ V) A (𝟙_ V)).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V) ≫
            (α_ A (𝟙_ V) (𝟙_ V)).hom ≫ (𝟙 A ⊗ₘ (eh ⊗ₘ eId V y)) := by
        rw [← id_tensorHom A, associator_inv_naturality_assoc,
          ← tensorHom_id (β_ (x ⟶[V] y) A).hom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, tensorHom_id, hbr', hbr, ← id_tensorHom A,
          ← Category.id_comp (eId V y), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
          associator_naturality, Category.id_comp]
      rw [← tensorHom_def_assoc,
        associator_naturality_assoc, ← id_tensorHom (a ⟶[V] a),
        tensorHom_comp_tensorHom_assoc, Category.comp_id, hmid]
      have h2 : (eId V a ⊗ₘ (𝟙 A ⊗ₘ (eh ⊗ₘ eId V y))) ≫
            (α_ (a ⟶[V] a) A ((x ⟶[V] y) ⊗ (y ⟶[V] y))).inv ≫
            (eComp V a a b ⊗ₘ eComp V x y y) =
          (α_ (𝟙_ V) A (𝟙_ V ⊗ 𝟙_ V)).inv ≫
            (((eId V a ⊗ₘ 𝟙 A) ≫ eComp V a a b) ⊗ₘ ((eh ⊗ₘ eId V y) ≫ eComp V x y y)) := by
        rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom]
      have hco : (ρ_ A).inv ≫ (λ_ (A ⊗ 𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (A ⊗ 𝟙_ V)) ≫
            (α_ (𝟙_ V) (𝟙_ V) (A ⊗ 𝟙_ V)).hom ≫
            (𝟙_ V ◁ ((α_ (𝟙_ V) A (𝟙_ V)).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V) ≫
              (α_ A (𝟙_ V) (𝟙_ V)).hom)) ≫ (α_ (𝟙_ V) A (𝟙_ V ⊗ 𝟙_ V)).inv =
          (ρ_ A).inv ≫ ((λ_ A).inv ⊗ₘ (ρ_ (𝟙_ V)).inv) := by rw [tensorHom_def]; monoidal
      have hid1 : (λ_ A).inv ≫ (eId V a ⊗ₘ 𝟙 A) ≫ eComp V a a b = 𝟙 A := by
        rw [tensorHom_id]; exact e_id_comp V a b
      have hid2 : (ρ_ (𝟙_ V)).inv ≫ (eh ⊗ₘ eId V y) ≫ eComp V x y y = eh := by
        rw [tensorHom_def eh (eId V y), Category.assoc, ← rightUnitor_inv_naturality_assoc]
        simpa only [Category.assoc, Category.comp_id] using congrArg (eh ≫ ·) (e_comp_id V x y)
      rw [← Category.assoc ((α_ (𝟙_ V) A (𝟙_ V)).inv),
        ← Category.assoc ((α_ (𝟙_ V) A (𝟙_ V)).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ 𝟙_ V)),
        ← Category.id_comp (eId V a), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        Category.assoc ((α_ (𝟙_ V) A (𝟙_ V)).inv),
        h2, reassoc_of% hco, tensorHom_comp_tensorHom, hid1, hid2, id_tensorHom]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      reassoc_of% h1]
  simp only [Category.assoc]
  exact hstepL.trans hstepR.symm

/-- Left duals in `Completion V C` (used for Proposition 8.10 in place of the explicit formulas
of Definition 8.9): for any `u : V` admitting a left dual `ᘁu`, `(1_C ◀ ᘁu, 1_C ◀ u)` is an exact
pairing in `(Completion V C)^V`. -/
@[instance_reducible]
noncomputable def completionExactPairingOfExactPairing {u v : V} [ExactPairing u v] :
    ExactPairing
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) u))
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) v)) where
  coevaluation' :=
    completionMkHom (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V : C)).inv
      (η_ u v)
  evaluation' :=
    completionMkHom (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V : C)).hom
      (ε_ u v)
  coevaluation_evaluation' := by
    let I_C : C := VMonoidalCategory.vUnit V
    have hL : (ForgetEnrichment.of V (Completion.mk I_C v) ◁
          completionMkHom (VMonoidalCategory.vLeftUnitor I_C).inv (η_ u v)) ≫
        (VMonoidalCategory.vAssociator (Completion.mk I_C v) (Completion.mk I_C u)
          (Completion.mk I_C v)).inv ≫
        (completionMkHom (VMonoidalCategory.vLeftUnitor I_C).hom (ε_ u v) ▷
          ForgetEnrichment.of V (Completion.mk I_C v)) =
      completionMkHom ((ForgetEnrichment.of V I_C ◁ (VMonoidalCategory.vLeftUnitor I_C).inv) ≫
          (VMonoidalCategory.vAssociator I_C I_C I_C).inv ≫
          ((VMonoidalCategory.vLeftUnitor I_C).hom ▷ ForgetEnrichment.of V I_C))
        ((v ◁ η_ u v) ≫ (α_ v u v).inv ≫ (ε_ u v ▷ v)) := by
      change (ForgetEnrichment.of V (Completion.mk I_C v) ◁ -- unfold `Completion` enriched data
            completionMkHom (VMonoidalCategory.vLeftUnitor I_C).inv (η_ u v)) ≫
          completionMkHom (VMonoidalCategory.vAssociator I_C I_C I_C).inv (α_ v u v).inv ≫
          (completionMkHom (VMonoidalCategory.vLeftUnitor I_C).hom (ε_ u v) ▷
            ForgetEnrichment.of V (Completion.mk I_C v)) = _
      rw [completionMkHom_whiskerLeft, completionMkHom_whiskerRight, completionMkHom_comp,
        completionMkHom_comp]
    have hR : (VMonoidalCategory.vRightUnitor (Completion.mk I_C v)).hom ≫
        (VMonoidalCategory.vLeftUnitor (Completion.mk I_C v)).inv =
      completionMkHom ((VMonoidalCategory.vRightUnitor I_C).hom ≫
          (VMonoidalCategory.vLeftUnitor I_C).inv)
        ((ρ_ v).hom ≫ (λ_ v).inv) := by
      -- Unfold `Completion` enriched hom/composition definition.
      change completionMkHom (VMonoidalCategory.vRightUnitor I_C).hom (ρ_ v).hom ≫
          completionMkHom (VMonoidalCategory.vLeftUnitor I_C).inv (λ_ v).inv = _
      rw [completionMkHom_comp]
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1
    · exact (show (𝟙_ (ForgetEnrichment V C) ◁ (λ_ (𝟙_ (ForgetEnrichment V C))).inv) ≫
          (α_ (𝟙_ (ForgetEnrichment V C)) (𝟙_ (ForgetEnrichment V C))
            (𝟙_ (ForgetEnrichment V C))).inv ≫
          ((λ_ (𝟙_ (ForgetEnrichment V C))).hom ▷ 𝟙_ (ForgetEnrichment V C)) =
        (ρ_ (𝟙_ (ForgetEnrichment V C))).hom ≫ (λ_ (𝟙_ (ForgetEnrichment V C))).inv by monoidal)
    · exact ExactPairing.coevaluation_evaluation' (X := u) (Y := v)
  evaluation_coevaluation' := by
    let I_C : C := VMonoidalCategory.vUnit V
    have hL : (completionMkHom (VMonoidalCategory.vLeftUnitor I_C).inv (η_ u v) ▷
          ForgetEnrichment.of V (Completion.mk I_C u)) ≫
        (VMonoidalCategory.vAssociator (Completion.mk I_C u) (Completion.mk I_C v)
          (Completion.mk I_C u)).hom ≫
        (ForgetEnrichment.of V (Completion.mk I_C u) ◁
          completionMkHom (VMonoidalCategory.vLeftUnitor I_C).hom (ε_ u v)) =
      completionMkHom (((VMonoidalCategory.vLeftUnitor I_C).inv ▷ ForgetEnrichment.of V I_C) ≫
          (VMonoidalCategory.vAssociator I_C I_C I_C).hom ≫
          (ForgetEnrichment.of V I_C ◁ (VMonoidalCategory.vLeftUnitor I_C).hom))
        ((η_ u v ▷ u) ≫ (α_ u v u).hom ≫ (u ◁ ε_ u v)) := by
      -- Unfold `Completion` enriched hom/composition definition.
      change (completionMkHom (VMonoidalCategory.vLeftUnitor I_C).inv (η_ u v) ▷
            ForgetEnrichment.of V (Completion.mk I_C u)) ≫
          completionMkHom (VMonoidalCategory.vAssociator I_C I_C I_C).hom (α_ u v u).hom ≫
          (ForgetEnrichment.of V (Completion.mk I_C u) ◁
            completionMkHom (VMonoidalCategory.vLeftUnitor I_C).hom (ε_ u v)) = _
      rw [completionMkHom_whiskerLeft, completionMkHom_whiskerRight, completionMkHom_comp,
        completionMkHom_comp]
    have hR : (VMonoidalCategory.vLeftUnitor (Completion.mk I_C u)).hom ≫
        (VMonoidalCategory.vRightUnitor (Completion.mk I_C u)).inv =
      completionMkHom ((VMonoidalCategory.vLeftUnitor I_C).hom ≫
          (VMonoidalCategory.vRightUnitor I_C).inv)
        ((λ_ u).hom ≫ (ρ_ u).inv) := by
      -- Unfold `Completion` enriched hom/composition definition.
      change completionMkHom (VMonoidalCategory.vLeftUnitor I_C).hom (λ_ u).hom ≫
          completionMkHom (VMonoidalCategory.vRightUnitor I_C).inv (ρ_ u).inv = _
      rw [completionMkHom_comp]
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1
    · exact (show ((λ_ (𝟙_ (ForgetEnrichment V C))).inv ▷ 𝟙_ (ForgetEnrichment V C)) ≫
          (α_ (𝟙_ (ForgetEnrichment V C)) (𝟙_ (ForgetEnrichment V C))
            (𝟙_ (ForgetEnrichment V C))).hom ≫
          (𝟙_ (ForgetEnrichment V C) ◁ (λ_ (𝟙_ (ForgetEnrichment V C))).hom) =
        (λ_ (𝟙_ (ForgetEnrichment V C))).hom ≫ (ρ_ (𝟙_ (ForgetEnrichment V C))).inv by monoidal)
    · exact ExactPairing.evaluation_coevaluation' (X := u) (Y := v)

/-- Proposition 8.10 (`prop:ClosedImpliesCompletionClosed`, left-closed half): If `V` is left-rigid
and `C` is a closed `V`-monoidal category, then `Completion V C` is a closed `V`-monoidal category.
-/
theorem completion_isClosedVMonoidal_of_leftRigid [LeftRigidCategory V]
    (hC : IsClosedVMonoidal V C) : IsClosedVMonoidal V (Completion V C) := by
  intro x
  obtain ⟨R, ⟨adjR⟩⟩ := hC x.obj
  -- Step 1: `vTensorLeft (x.obj ◀ 1_V) ⊣_V completionMap R`
  have adj1 : VAdjunction (vTensorLeft V (Completion.mk x.obj (𝟙_ V))) (completionMap R) :=
    vAdjunctionOfVNatIsoLeft
      (fun y => completionMkIso (Iso.refl _) (λ_ y.act))
      (vTensorLeft_unitAct_vNatIso x.obj)
      (completionMapVAdj adjR)
  -- Step 2: `vTensorLeft (1_C ◀ x.act) ⊣_V vTensorLeft (1_C ◀ ᘁx.act)`
  let _ : ExactPairing
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (ᘁx.act)))
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act)) :=
    completionExactPairingOfExactPairing (V := V) (C := C)
  have adj2 :
      VAdjunction (vTensorLeft V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act))
        (vTensorLeft V (Completion.mk (VMonoidalCategory.vUnit V : C) (ᘁx.act))) :=
    vTensorLeftVAdjOfExactPairing (V := V) (C := Completion V C)
      (x := ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (ᘁx.act)))
      (y := ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act))
  -- Step 3: `vTensorLeft ((x.obj ◀ 1_V) ⊗ (1_C ◀ x.act)) ⊣_V`
  -- `(completionMap R) ⋙_V vTensorLeft (1_C ◀ ᘁx.act)`
  let x1 := VMonoidalCategory.vTensorObj V
    (Completion.mk x.obj (𝟙_ V)) (Completion.mk (VMonoidalCategory.vUnit V : C) x.act)
  have adj12 :
      VAdjunction (vTensorLeft V x1)
        ((completionMap R).comp V
          (vTensorLeft V (Completion.mk (VMonoidalCategory.vUnit V : C) (ᘁx.act)))) :=
    vAdjunctionOfVNatIsoLeft
      (fun y => VMonoidalCategory.vAssociator _ _ y)
      (vTensorLeft_tensor_vNatIso _ _)
      (vAdjunctionComp adj2 adj1)
  -- Step 4: transport along `x ≅ (x.obj ◀ 1_V) ⊗ (1_C ◀ x.act)`
  let ex : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V x1 :=
    completionMkIso (VMonoidalCategory.vRightUnitor x.obj).symm (λ_ x.act).symm
  refine ⟨(completionMap R).comp V
      (vTensorLeft V (Completion.mk (VMonoidalCategory.vUnit V : C) (ᘁx.act))), ⟨?_⟩⟩
  exact vAdjunctionOfVNatIsoLeft (L₁ := vTensorLeft V x) (L₂ := vTensorLeft V x1)
    (fun y => whiskerRightIso ex (ForgetEnrichment.of V y))
    (vTensorLeft_iso_vNatIso ex)
    adj12

/-- Proposition 8.10 (`prop:ClosedImpliesCompletionClosed`, right-closed half): If `V` is
right-rigid and `C` is a right-closed `V`-monoidal category, then `Completion V C` is a right-closed
`V`-monoidal category. -/
theorem completion_isRightClosedVMonoidal_of_rightRigid [RightRigidCategory V]
    (hC : IsRightClosedVMonoidal V C) : IsRightClosedVMonoidal V (Completion V C) := by
  intro x
  obtain ⟨R, ⟨adjR⟩⟩ := hC x.obj
  -- Step 1: `vTensorRight (x.obj ◀ 1_V) ⊣_V completionMap R`
  have adj1 : VAdjunction (vTensorRight V (Completion.mk x.obj (𝟙_ V))) (completionMap R) :=
    vAdjunctionOfVNatIsoLeft
      (fun y => completionMkIso (Iso.refl _) (ρ_ y.act))
      (vTensorRight_unitAct_vNatIso x.obj)
      (completionMapVAdj adjR)
  -- Step 2: `vTensorRight (1_C ◀ x.act) ⊣_V vTensorRight (1_C ◀ x.actᘁ)`
  let _ : ExactPairing
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act))
      (ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (x.actᘁ))) :=
    completionExactPairingOfExactPairing (V := V) (C := C)
  have adj2 :
      VAdjunction (vTensorRight V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act))
        (vTensorRight V (Completion.mk (VMonoidalCategory.vUnit V : C) (x.actᘁ))) :=
    vTensorRightVAdjOfExactPairing (V := V) (C := Completion V C)
      (x := ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) x.act))
      (y := ForgetEnrichment.of V (Completion.mk (VMonoidalCategory.vUnit V : C) (x.actᘁ)))
  -- Step 3: `vTensorRight ((x.obj ◀ 1_V) ⊗ (1_C ◀ x.act)) ⊣_V`
  -- `vTensorRight (1_C ◀ x.actᘁ) ⋙_V completionMap R`
  let x1 := VMonoidalCategory.vTensorObj V
    (Completion.mk x.obj (𝟙_ V)) (Completion.mk (VMonoidalCategory.vUnit V : C) x.act)
  have adj12 :
      VAdjunction (vTensorRight V x1)
        ((vTensorRight V (Completion.mk (VMonoidalCategory.vUnit V : C) (x.actᘁ))).comp V
          (completionMap R)) :=
    vAdjunctionOfVNatIsoLeft
      (fun y => (VMonoidalCategory.vAssociator y _ _).symm)
      (vTensorRight_tensor_vNatIso _ _)
      (vAdjunctionComp adj1 adj2)
  -- Step 4: transport along `x ≅ (x.obj ◀ 1_V) ⊗ (1_C ◀ x.act)`
  let ex : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V x1 :=
    completionMkIso (VMonoidalCategory.vRightUnitor x.obj).symm (λ_ x.act).symm
  refine ⟨(vTensorRight V (Completion.mk (VMonoidalCategory.vUnit V : C) (x.actᘁ))).comp V
      (completionMap R), ⟨?_⟩⟩
  exact vAdjunctionOfVNatIsoLeft (L₁ := vTensorRight V x) (L₂ := vTensorRight V x1)
    (fun y => whiskerLeftIso (ForgetEnrichment.of V y) ex)
    (vTensorRight_iso_vNatIso ex)
    adj12

/-- Proposition 8.10 (`prop:ClosedImpliesCompletionClosed`, biclosed version): If `V` is rigid and
`C` is a biclosed `V`-monoidal category, then `Completion V C` is a biclosed `V`-monoidal category.
-/
theorem completion_isBiclosedVMonoidal_of_rigid [RigidCategory V]
    (hC : IsBiclosedVMonoidal V C) : IsBiclosedVMonoidal V (Completion V C) :=
  ⟨completion_isClosedVMonoidal_of_leftRigid hC.left,
    completion_isRightClosedVMonoidal_of_rightRigid hC.right⟩

end CompletionClosure

end

end Papers.arxiv_1809_09782
