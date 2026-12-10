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

public import Papers.arxiv_1809_09782.VMonoidalClosed

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closed `V`-Monoidal Adjunctions and Lemma 6.12 (Sections 6.2–6.3)

This module provides:
- Right half-braiding helper API for `DrinfeldCenter T`
- Enriched braided-interchange tensor composition lemmas (`vTensorHom_ePostComp_tensorHom`,
  `vTensorHom_ePreComp_tensorHom`, `vTensorHom_braid_swap`, `vTensorHom_unit_comp_swap`)
- The right-hand twin of Lemma 6.8 (`rightClosedRepFunctorIso`)
- Induced left/right adjunctions `closedAdjL` and `rightClosedAdjR`
- Lemma 6.12 (`closed_adjL_unit_eq`, `closed_adjL_homEquiv_whiskerLeft`, and right-hand twins)
- Naturality and tensor coherence lemmas for `closedAdjL` and `rightClosedAdjR` units.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory

universe vV uV uC uD vT uT

section DrinfeldHelpers

variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T]

/-- Construct a morphism in `DrinfeldCenter T` from a morphism in `T` commuting with the right
half-braidings `e_{a, X} : a ⊗ X ≅ X ⊗ a`. -/
@[expose]
def DrinfeldCenter.homOfRightHalfBraiding {X Y : DrinfeldCenter T}
    (f : X.toCenter.1 ⟶ Y.toCenter.1)
    (hf : ∀ a : T, (a ◁ f) ≫ (Y.halfBraiding a).hom = (X.halfBraiding a).hom ≫ (f ▷ a)) :
    X ⟶ Y :=
  ⟨⟨f, fun a => by
    change (f ▷ a) ≫ (Y.halfBraiding a).inv = (X.halfBraiding a).inv ≫ (a ◁ f)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hf a).symm⟩⟩

@[simp]
lemma DrinfeldCenter.homOfRightHalfBraiding_f {X Y : DrinfeldCenter T}
    (f : X.toCenter.1 ⟶ Y.toCenter.1)
    (hf : ∀ a : T, (a ◁ f) ≫ (Y.halfBraiding a).hom = (X.halfBraiding a).hom ≫ (f ▷ a)) :
    (DrinfeldCenter.homOfRightHalfBraiding f hf).toCenterHom.f = f := rfl

lemma DrinfeldCenter.hom_ext_f {X Y : DrinfeldCenter T} {f g : X ⟶ Y}
    (h : f.toCenterHom.f = g.toCenterHom.f) : f = g :=
  DrinfeldCenter.hom_ext (Center.Hom.ext h)

lemma DrinfeldCenter.tensorUnit_halfBraiding_hom (a : T) :
    ((𝟙_ (DrinfeldCenter T)).halfBraiding a).hom = (ρ_ a).hom ≫ (λ_ a).inv := rfl

lemma DrinfeldCenter.tensorObj_halfBraiding_hom (X Y : DrinfeldCenter T) (a : T) :
    ((X ⊗ Y).halfBraiding a).hom =
      (α_ a X.toCenter.1 Y.toCenter.1).inv ≫ ((X.halfBraiding a).hom ▷ Y.toCenter.1) ≫
        (α_ X.toCenter.1 a Y.toCenter.1).hom ≫ (X.toCenter.1 ◁ (Y.halfBraiding a).hom) ≫
        (α_ X.toCenter.1 Y.toCenter.1 a).inv := by
  change ((X.toCenter ⊗ Y.toCenter).2.β a).inv = _
  rw [Center.tensor_β]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc]
  rfl

end DrinfeldHelpers

section EnrichedHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

omit [BraidedCategory V] [VMonoidalCategory V C] in
/-- Typed `ForgetEnrichment.homTo V` wrapper for clean rewriting under `implicit` transparency. -/
@[expose]
def homToOf {a b : C} (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) :
    𝟙_ V ⟶ (a ⟶[V] b) :=
  ForgetEnrichment.homTo V f

omit [BraidedCategory V] [VMonoidalCategory V C] in
lemma homToOf_comp {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    homToOf (f ≫ g) = (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ homToOf g) ≫ eComp V a b c :=
  (ForgetEnrichment.homTo_comp (W := V) f g).trans (Category.assoc _ _ _)

omit [BraidedCategory V] [VMonoidalCategory V C] in
lemma homToOf_id (a : C) : homToOf (𝟙 (ForgetEnrichment.of V a)) = eId V a :=
  ForgetEnrichment.homTo_id (W := V) (ForgetEnrichment.of V a)

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma ePostComp_homToOf_comp {a b c d : C}
    (f : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c)
    (g : ForgetEnrichment.of V c ⟶ ForgetEnrichment.of V d) :
    ePostComp (V := V) a (homToOf f) ≫ ePostComp (V := V) a (homToOf g) =
      ePostComp (V := V) a (homToOf (f ≫ g)) := by
  rw [homToOf_comp, ePostComp_comp]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma ePreComp_homToOf_comp {a b c d : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    ePreComp (V := V) (homToOf g) d ≫ ePreComp (V := V) (homToOf f) d =
      ePreComp (V := V) (homToOf (f ≫ g)) d := by
  rw [homToOf_comp, ePreComp_comp]

omit [BraidedCategory V] [VMonoidalCategory V C] in
lemma ePreComp_homToOf_id (a b : C) :
    ePreComp (V := V) (homToOf (𝟙 (ForgetEnrichment.of V a))) b = 𝟙 (a ⟶[V] b) := by
  rw [homToOf_id, ePreComp_eId]

omit [BraidedCategory V] [VMonoidalCategory V C] in
lemma ePostComp_homToOf_id (a b : C) :
    ePostComp (V := V) a (homToOf (𝟙 (ForgetEnrichment.of V b))) = 𝟙 (a ⟶[V] b) := by
  rw [homToOf_id, ePostComp_eId]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma eId_comp_ePostComp {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eId V a ≫ ePostComp (V := V) a f = f := by
  dsimp only [ePostComp]
  have h1 : (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ f) =
      f ≫ (λ_ (a ⟶[V] b)).inv ≫ (eId V a ▷ (a ⟶[V] b)) := by
    rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
  have hlu : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, hlu, reassoc_of% h1,
    e_id_comp, Category.comp_id]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma eId_comp_ePreComp {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eId V b ≫ ePreComp (V := V) f b = f := by
  dsimp only [ePreComp]
  have h1 : (ρ_ (𝟙_ V)).inv ≫ (f ⊗ₘ eId V b) =
      f ≫ (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V b) := by
    rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
  have hlu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, hlu, reassoc_of% h1,
    e_comp_id, Category.comp_id]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma eComp_ePostComp_eq_whiskerLeft {x y z w : C} (f : 𝟙_ V ⟶ (z ⟶[V] w)) :
    eComp V x y z ≫ ePostComp (V := V) x f =
      ((x ⟶[V] y) ◁ ePostComp (V := V) y f) ≫ eComp V x y w := by
  dsimp only [ePostComp]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have hc : (ρ_ ((x ⟶[V] y) ⊗ (y ⟶[V] z))).inv =
      ((x ⟶[V] y) ◁ (ρ_ (y ⟶[V] z)).inv) ≫ (α_ (x ⟶[V] y) (y ⟶[V] z) (𝟙_ V)).inv := by monoidal
  have hα : (α_ (x ⟶[V] y) (y ⟶[V] z) (𝟙_ V)).inv ≫ (((x ⟶[V] y) ⊗ (y ⟶[V] z)) ◁ f) =
      ((x ⟶[V] y) ◁ ((y ⟶[V] z) ◁ f)) ≫ (α_ (x ⟶[V] y) (y ⟶[V] z) (z ⟶[V] w)).inv := by
    rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom_id,
      associator_inv_naturality]
  have h1 : (α_ (x ⟶[V] y) (y ⟶[V] z) (z ⟶[V] w)).inv ≫
      (eComp V x y z ▷ (z ⟶[V] w)) ≫ eComp V x z w =
      ((x ⟶[V] y) ◁ eComp V y z w) ≫ eComp V x y w := by
    rw [e_assoc]
  rw [hc, Category.assoc, reassoc_of% hα, h1]

omit [BraidedCategory V] [VMonoidalCategory V C] in
@[reassoc]
lemma eComp_ePreComp_eq_whiskerRight {x₀ x₁ y z : C} (f : 𝟙_ V ⟶ (x₀ ⟶[V] x₁)) :
    eComp V x₁ y z ≫ ePreComp (V := V) f z =
      (ePreComp (V := V) f y ▷ (y ⟶[V] z)) ≫ eComp V x₀ y z := by
  dsimp only [ePreComp]
  simp only [comp_whiskerRight, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have hc : (λ_ ((x₁ ⟶[V] y) ⊗ (y ⟶[V] z))).inv =
      ((λ_ (x₁ ⟶[V] y)).inv ▷ (y ⟶[V] z)) ≫ (α_ (𝟙_ V) (x₁ ⟶[V] y) (y ⟶[V] z)).hom := by monoidal
  have hα : (α_ (𝟙_ V) (x₁ ⟶[V] y) (y ⟶[V] z)).hom ≫ (f ▷ ((x₁ ⟶[V] y) ⊗ (y ⟶[V] z))) =
      ((f ▷ (x₁ ⟶[V] y)) ▷ (y ⟶[V] z)) ≫ (α_ (x₀ ⟶[V] x₁) (x₁ ⟶[V] y) (y ⟶[V] z)).hom := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← id_tensorHom_id, associator_naturality]
  rw [hc, Category.assoc, reassoc_of% hα, ← e_assoc, Iso.hom_inv_id_assoc]

omit [BraidedCategory V] [VMonoidalCategory V C] in
/-- General `V`-adjunction cancellation: `ePostComp x (adj.unitApp b) ≫ (adj.homIso x (L b)).inv =
L.map x b`. -/
@[reassoc]
lemma vAdjunction_ePostComp_unitApp_comp_homIso_inv {D : Type uD} [EnrichedCategory V D]
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (x b : C) :
    ePostComp (V := V) x (adj.unitApp b) ≫ (adj.homIso x (L.obj b)).inv = L.map x b := by
  rw [adj.homIso_inv_eq]
  have hmap : ePostComp (V := V) x (adj.unitApp b) ≫ L.map x (R.obj (L.obj b)) =
      L.map x b ≫ ePostComp (V := V) (L.obj x) (adj.unitApp b ≫ L.map b (R.obj (L.obj b))) := by
    have h0 := enrichedFunctor_ePostComp_map L (a := x) (ForgetEnrichment.homOf V (adj.unitApp b))
    rw [ForgetEnrichment.homTo_homOf] at h0
    exact h0
  rw [reassoc_of% hmap, ← ePostComp_comp]
  have hcomp : (λ_ (𝟙_ V)).inv ≫
      ((adj.unitApp b ≫ L.map b (R.obj (L.obj b))) ⊗ₘ adj.counitApp (L.obj b)) ≫
      eComp V (L.obj b) (L.obj (R.obj (L.obj b))) (L.obj b) = eId V (L.obj b) := by
    have hlu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
    have h1 : (λ_ (𝟙_ V)).inv ≫
        ((adj.unitApp b ≫ L.map b (R.obj (L.obj b))) ⊗ₘ adj.counitApp (L.obj b)) =
        (adj.unitApp b ≫ L.map b (R.obj (L.obj b))) ≫
          (ρ_ (L.obj b ⟶[V] L.obj (R.obj (L.obj b)))).inv ≫
          ((L.obj b ⟶[V] L.obj (R.obj (L.obj b))) ◁ adj.counitApp (L.obj b)) := by
      rw [hlu, tensorHom_def, rightUnitor_inv_naturality_assoc]
    rw [reassoc_of% h1]
    change adj.unitApp b ≫ L.map b (R.obj (L.obj b)) ≫
      ePostComp (V := V) (L.obj b) (adj.counitApp (L.obj b)) = eId V (L.obj b)
    rw [← adj.homIso_inv_eq]
    dsimp only [VAdjunction.unitApp]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomp, ePostComp_eId, Category.comp_id]

/-- Typed wrapper for `(vTensorLeft V a).map b c`. -/
@[expose]
def vTensorLeftMap (a b c : C) :
    (b ⟶[V] c) ⟶ (VMonoidalCategory.vTensorObj V a b ⟶[V] VMonoidalCategory.vTensorObj V a c) :=
  (vTensorLeft V a).map b c

/-- Typed wrapper for `(vTensorRight V a).map b c`. -/
@[expose]
def vTensorRightMap (a b c : C) :
    (b ⟶[V] c) ⟶ (VMonoidalCategory.vTensorObj V b a ⟶[V] VMonoidalCategory.vTensorObj V c a) :=
  (vTensorRight V a).map b c

lemma homToOf_tensorHom {a₁ a₂ b₁ b₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂)
    (g : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) :
    homToOf (a := VMonoidalCategory.vTensorObj V a₁ b₁)
      (b := VMonoidalCategory.vTensorObj V a₂ b₂) (f ⊗ₘ g) =
      (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ homToOf g) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ := by
  change ForgetEnrichment.homTo V (vForgetTensorHom (V := V) f g) = _
  dsimp only [vForgetTensorHom]
  exact ForgetEnrichment.homTo_homOf V _

lemma homToOf_whiskerLeft (a : C) {b₁ b₂ : C}
    (f : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) :
    homToOf (a := VMonoidalCategory.vTensorObj V a b₁)
      (b := VMonoidalCategory.vTensorObj V a b₂) (ForgetEnrichment.of V a ◁ f) =
      homToOf f ≫ vTensorLeftMap a b₁ b₂ := by
  change ForgetEnrichment.homTo V (vForgetTensorHom (V := V) (𝟙 (ForgetEnrichment.of V a)) f) =
    homToOf f ≫ (λ_ (b₁ ⟶[V] b₂)).inv ≫ (eId V a ▷ (b₁ ⟶[V] b₂)) ≫
      VMonoidalCategory.vTensorHom a a b₁ b₂
  dsimp only [vForgetTensorHom]
  rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, ← Category.assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, Category.assoc]
  rfl

lemma homToOf_whiskerRight {a₁ a₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) (b : C) :
    homToOf (a := VMonoidalCategory.vTensorObj V a₁ b)
      (b := VMonoidalCategory.vTensorObj V a₂ b) (f ▷ ForgetEnrichment.of V b) =
      homToOf f ≫ vTensorRightMap b a₁ a₂ := by
  have hlu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
  change ForgetEnrichment.homTo V (vForgetTensorHom (V := V) f (𝟙 (ForgetEnrichment.of V b))) =
    homToOf f ≫ (ρ_ (a₁ ⟶[V] a₂)).inv ≫ ((a₁ ⟶[V] a₂) ◁ eId V b) ≫
      VMonoidalCategory.vTensorHom a₁ a₂ b b
  dsimp only [vForgetTensorHom]
  rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, hlu, ← Category.assoc,
    rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, Category.assoc]
  rfl

/-- Inverse form of `vLeftUnitor_naturality`:
`(λ_ _).inv ≫ (eId V 1_C ▷ _) ≫ vTensorHom ≫ ePreComp (λ_a⁻¹) = ePostComp a (λ_b⁻¹)`. -/
@[reassoc]
lemma vLeftUnitor_naturality_inv (a b : C) :
    (λ_ (a ⟶[V] b)).inv ≫ (eId V (VMonoidalCategory.vUnit V) ▷ (a ⟶[V] b)) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V) a b ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b) =
    ePostComp (V := V) a (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv) := by
  have hnat : (λ_ (a ⟶[V] b)).inv ≫ (eId V (VMonoidalCategory.vUnit V) ▷ (a ⟶[V] b)) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V) a b ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)
        (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).hom) =
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b :=
    VMonoidalCategory.vLeftUnitor_naturality (V := V) a b
  have h2 := congrArg (fun k =>
    k ≫ ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)
      (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv) ≫
    ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
      (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) b)) hnat
  simp only [Category.assoc] at h2
  rw [ePostComp_homToOf_comp_assoc, Iso.hom_inv_id, ePostComp_homToOf_id, Category.id_comp,
    ePreComp_ePostComp_assoc, ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id,
    Category.comp_id] at h2
  exact h2

/-- Inverse form of `vRightUnitor_naturality`:
`(ρ_ _).inv ≫ (_ ◁ eId V 1_C) ≫ vTensorHom ≫ ePreComp (ρ_a⁻¹) = ePostComp a (ρ_b⁻¹)`. -/
@[reassoc]
lemma vRightUnitor_naturality_inv (a b : C) :
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (VMonoidalCategory.vUnit V)) ≫
      VMonoidalCategory.vTensorHom a b (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V) ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V)) =
    ePostComp (V := V) a (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv) := by
  have hnat : (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (VMonoidalCategory.vUnit V)) ≫
      VMonoidalCategory.vTensorHom a b (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V) ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))
        (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).hom) =
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).hom) b :=
    VMonoidalCategory.vRightUnitor_naturality (V := V) a b
  have h2 := congrArg (fun k =>
    k ≫ ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))
      (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv) ≫
    ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
      (VMonoidalCategory.vTensorObj V b (VMonoidalCategory.vUnit V))) hnat
  simp only [Category.assoc] at h2
  rw [ePostComp_homToOf_comp_assoc, Iso.hom_inv_id, ePostComp_homToOf_id, Category.id_comp,
    ePreComp_ePostComp_assoc, ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id,
    Category.comp_id] at h2
  exact h2

/-- Naturality of the middle-two braided interchange isomorphism in `V`. -/
private lemma braid_middle_naturality {X Y Z W A B C' D : V}
    (p : X ⟶ A) (q : Y ⟶ B) (r : Z ⟶ C') (s : W ⟶ D) :
    ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ s)) ≫
      (α_ A B (C' ⊗ D)).hom ≫
      (A ◁ ((α_ B C' D).inv ≫ ((β_ B C').hom ▷ D) ≫ (α_ C' B D).hom)) ≫
      (α_ A C' (B ⊗ D)).inv =
    (α_ X Y (Z ⊗ W)).hom ≫
      (X ◁ ((α_ Y Z W).inv ≫ ((β_ Y Z).hom ▷ W) ≫ (α_ Z Y W).hom)) ≫
      (α_ X Z (Y ⊗ W)).inv ≫
      ((p ⊗ₘ r) ⊗ₘ (q ⊗ₘ s)) := by
  have hsub : (q ⊗ₘ (r ⊗ₘ s)) ≫ (α_ B C' D).inv ≫ ((β_ B C').hom ▷ D) ≫ (α_ C' B D).hom =
      (α_ Y Z W).inv ≫ ((β_ Y Z).hom ▷ W) ≫ (α_ Z Y W).hom ≫ (r ⊗ₘ (q ⊗ₘ s)) := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      braiding_naturality, Category.comp_id, ← Category.id_comp s,
      ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
  rw [associator_naturality_assoc, tensorHom_def p (q ⊗ₘ (r ⊗ₘ s)), Category.assoc,
    ← whiskerLeft_comp_assoc, hsub]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← tensorHom_def_assoc, associator_inv_naturality]

/-- Master braided-interchange post-composition lemma: post-composing `vTensorHom` with a tensor
product of `1_V`-morphisms moves them inside each factor without residual braiding. -/
@[reassoc]
lemma vTensorHom_ePostComp_tensorHom {X Y : V} {a₁ a₂ a₃ b₁ b₂ b₃ : C}
    (p : X ⟶ (a₁ ⟶[V] a₂)) (q : Y ⟶ (b₁ ⟶[V] b₂))
    (f : 𝟙_ V ⟶ (a₂ ⟶[V] a₃)) (g : 𝟙_ V ⟶ (b₂ ⟶[V] b₃)) :
    (p ⊗ₘ q) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a₁ b₁)
        ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ VMonoidalCategory.vTensorHom a₂ a₃ b₂ b₃) =
      ((p ≫ ePostComp (V := V) a₁ f) ⊗ₘ (q ≫ ePostComp (V := V) b₁ g)) ≫
        VMonoidalCategory.vTensorHom a₁ a₃ b₁ b₃ := by
  let A := a₁ ⟶[V] a₂
  let B := b₁ ⟶[V] b₂
  let A' := a₂ ⟶[V] a₃
  let B' := b₂ ⟶[V] b₃
  dsimp only [ePostComp]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  rw [← tensorHom_def'_assoc, VMonoidalCategory.vTensorHom_comp]
  have hmid : (p ⊗ₘ q) ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ (λ_ (𝟙_ V)).inv) ≫
      ((A ⊗ B) ◁ (f ⊗ₘ g)) ≫ (α_ A B (A' ⊗ B')).hom ≫
      (A ◁ ((α_ B A' B').inv ≫ ((β_ B A').hom ▷ B') ≫ (α_ A' B B').hom)) ≫
      (α_ A A' (B ⊗ B')).inv =
      ((p ≫ (ρ_ A).inv ≫ (A ◁ f)) ⊗ₘ (q ≫ (ρ_ B).inv ≫ (B ◁ g))) := by
    have hpull : (p ⊗ₘ q) ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ (λ_ (𝟙_ V)).inv) ≫
        ((A ⊗ B) ◁ (f ⊗ₘ g)) =
        (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ (λ_ (𝟙_ V)).inv) ≫ ((p ⊗ₘ q) ⊗ₘ (f ⊗ₘ g)) := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        tensorHom_def (p ⊗ₘ q) (f ⊗ₘ g)]
    have hcoh : (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ (λ_ (𝟙_ V)).inv) ≫
        (α_ X Y (𝟙_ V ⊗ 𝟙_ V)).hom ≫
        (X ◁ ((α_ Y (𝟙_ V) (𝟙_ V)).inv ≫ ((β_ Y (𝟙_ V)).hom ▷ 𝟙_ V) ≫
          (α_ (𝟙_ V) Y (𝟙_ V)).hom)) ≫
        (α_ X (𝟙_ V) (Y ⊗ 𝟙_ V)).inv = (ρ_ X).inv ⊗ₘ (ρ_ Y).inv := by
      rw [braiding_tensorUnit_right, tensorHom_def]
      monoidal
    have hrhs : ((ρ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫ ((p ⊗ₘ f) ⊗ₘ (q ⊗ₘ g)) =
        ((p ≫ (ρ_ A).inv ≫ (A ◁ f)) ⊗ₘ (q ≫ (ρ_ B).inv ≫ (B ◁ g))) := by
      rw [tensorHom_comp_tensorHom]
      congr 1
      · rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
      · rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
    rw [reassoc_of% hpull, braid_middle_naturality p q f g, reassoc_of% hcoh, hrhs]
  rw [reassoc_of% hmid, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]; rfl

/-- Master braided-interchange pre-composition lemma: pre-composing `vTensorHom` with a tensor
product of `1_V`-morphisms moves them inside each factor without residual braiding. -/
@[reassoc]
lemma vTensorHom_ePreComp_tensorHom {X Y : V} {a₁ a₂ a₃ b₁ b₂ b₃ : C}
    (p : X ⟶ (a₂ ⟶[V] a₃)) (q : Y ⟶ (b₂ ⟶[V] b₃))
    (f : 𝟙_ V ⟶ (a₁ ⟶[V] a₂)) (g : 𝟙_ V ⟶ (b₁ ⟶[V] b₂)) :
    (p ⊗ₘ q) ≫ VMonoidalCategory.vTensorHom a₂ a₃ b₂ b₃ ≫
      ePreComp (V := V) ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂)
        (VMonoidalCategory.vTensorObj V a₃ b₃) =
      ((p ≫ ePreComp (V := V) f a₃) ⊗ₘ (q ≫ ePreComp (V := V) g b₃)) ≫
        VMonoidalCategory.vTensorHom a₁ a₃ b₁ b₃ := by
  let A := a₁ ⟶[V] a₂
  let B := b₁ ⟶[V] b₂
  let A' := a₂ ⟶[V] a₃
  let B' := b₂ ⟶[V] b₃
  dsimp only [ePreComp]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  rw [← tensorHom_def_assoc, VMonoidalCategory.vTensorHom_comp]
  have hmid : (p ⊗ₘ q) ≫ (λ_ (A' ⊗ B')).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (A' ⊗ B')) ≫
      ((f ⊗ₘ g) ▷ (A' ⊗ B')) ≫ (α_ A B (A' ⊗ B')).hom ≫
      (A ◁ ((α_ B A' B').inv ≫ ((β_ B A').hom ▷ B') ≫ (α_ A' B B').hom)) ≫
      (α_ A A' (B ⊗ B')).inv =
      ((p ≫ (λ_ A').inv ≫ (f ▷ A')) ⊗ₘ (q ≫ (λ_ B').inv ≫ (g ▷ B'))) := by
    have hpull : (p ⊗ₘ q) ≫ (λ_ (A' ⊗ B')).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (A' ⊗ B')) ≫
        ((f ⊗ₘ g) ▷ (A' ⊗ B')) =
        (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ Y)) ≫ ((f ⊗ₘ g) ⊗ₘ (p ⊗ₘ q)) := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        tensorHom_def' (f ⊗ₘ g) (p ⊗ₘ q)]
    have hcoh : (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (X ⊗ Y)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (X ⊗ Y)).hom ≫
        ((𝟙_ V) ◁ ((α_ (𝟙_ V) X Y).inv ≫ ((β_ (𝟙_ V) X).hom ▷ Y) ≫
          (α_ X (𝟙_ V) Y).hom)) ≫
        (α_ (𝟙_ V) X (𝟙_ V ⊗ Y)).inv = (λ_ X).inv ⊗ₘ (λ_ Y).inv := by
      rw [braiding_tensorUnit_left, tensorHom_def]
      monoidal
    have hrhs : ((λ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ ((f ⊗ₘ p) ⊗ₘ (g ⊗ₘ q)) =
        ((p ≫ (λ_ A').inv ≫ (f ▷ A')) ⊗ₘ (q ≫ (λ_ B').inv ≫ (g ▷ B'))) := by
      rw [tensorHom_comp_tensorHom]
      congr 1
      · rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
      · rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
    rw [reassoc_of% hpull, braid_middle_naturality f g p q, reassoc_of% hcoh, hrhs]
  rw [reassoc_of% hmid, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]; rfl

/-- Braiding swap via `vTensorHom_comp`: composing `(eId a₁ ⊗ₘ p)` with `(q ⊗ₘ eId b₂)` braids
`p` past `q`. -/
lemma vTensorHom_braid_swap {X Y : V} {a₁ a₂ b₁ b₂ : C}
    (p : X ⟶ (b₁ ⟶[V] b₂)) (q : Y ⟶ (a₁ ⟶[V] a₂)) :
    (((λ_ X).inv ≫ (eId V a₁ ⊗ₘ p) ≫ VMonoidalCategory.vTensorHom a₁ a₁ b₁ b₂) ⊗ₘ
      ((ρ_ Y).inv ≫ (q ⊗ₘ eId V b₂) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₂ b₂)) ≫
      eComp V (VMonoidalCategory.vTensorObj V a₁ b₁) (VMonoidalCategory.vTensorObj V a₁ b₂)
        (VMonoidalCategory.vTensorObj V a₂ b₂) =
    (β_ X Y).hom ≫ (q ⊗ₘ p) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ := by
  let A₂ := a₁ ⟶[V] a₂
  let B₁ := b₁ ⟶[V] b₂
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    VMonoidalCategory.vTensorHom_comp]
  have hcoh : ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫
      (α_ (𝟙_ V) X (Y ⊗ 𝟙_ V)).hom ≫
      ((𝟙_ V) ◁ ((α_ X Y (𝟙_ V)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ V) ≫ (α_ Y X (𝟙_ V)).hom)) ≫
      (α_ (𝟙_ V) Y (X ⊗ 𝟙_ V)).inv =
      (β_ X Y).hom ≫ ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) := by
    calc ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫
          (α_ (𝟙_ V) X (Y ⊗ 𝟙_ V)).hom ≫
          ((𝟙_ V) ◁ ((α_ X Y (𝟙_ V)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ V) ≫ (α_ Y X (𝟙_ V)).hom)) ≫
          (α_ (𝟙_ V) Y (X ⊗ 𝟙_ V)).inv
        = (λ_ (X ⊗ Y)).inv ≫ ((𝟙_ V) ◁ ((ρ_ (X ⊗ Y)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ V))) ≫
            ((𝟙_ V ◁ (α_ Y X (𝟙_ V)).hom) ≫ (α_ (𝟙_ V) Y (X ⊗ 𝟙_ V)).inv) := by
          rw [tensorHom_def]
          simp only [whiskerLeft_comp, Category.assoc]
          have hc : (λ_ X).inv ▷ Y ≫ (𝟙_ V ⊗ X) ◁ (ρ_ Y).inv ≫
              (α_ (𝟙_ V) X (Y ⊗ 𝟙_ V)).hom ≫ 𝟙_ V ◁ (α_ X Y (𝟙_ V)).inv =
              (λ_ (X ⊗ Y)).inv ≫ 𝟙_ V ◁ (ρ_ (X ⊗ Y)).inv := by monoidal
          rw [reassoc_of% hc]
      _ = (λ_ (X ⊗ Y)).inv ≫ ((𝟙_ V) ◁ ((β_ X Y).hom ≫ (ρ_ (Y ⊗ X)).inv)) ≫
            ((𝟙_ V ◁ (α_ Y X (𝟙_ V)).hom) ≫ (α_ (𝟙_ V) Y (X ⊗ 𝟙_ V)).inv) := by
          rw [rightUnitor_inv_naturality]
      _ = (β_ X Y).hom ≫ ((λ_ Y).inv ⊗ₘ (ρ_ X).inv) := by
          rw [whiskerLeft_comp_assoc, ← leftUnitor_inv_naturality_assoc, tensorHom_def]
          congr 1
          monoidal
  rw [reassoc_of% (braid_middle_naturality (eId V a₁) p q (eId V b₂)), reassoc_of% hcoh,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  have hL : ((λ_ Y).inv ≫ (eId V a₁ ⊗ₘ q)) ≫ eComp V a₁ a₁ a₂ = q := by
    have h2 : (λ_ Y).inv ≫ (eId V a₁ ⊗ₘ q) = q ≫ (λ_ A₂).inv ≫ (eId V a₁ ▷ A₂) := by
      rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
    rw [h2, Category.assoc, Category.assoc, e_id_comp, Category.comp_id]
  have hR : ((ρ_ X).inv ≫ (p ⊗ₘ eId V b₂)) ≫ eComp V b₁ b₂ b₂ = p := by
    have h2 : (ρ_ X).inv ≫ (p ⊗ₘ eId V b₂) = p ≫ (ρ_ B₁).inv ≫ (B₁ ◁ eId V b₂) := by
      rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
    rw [h2, Category.assoc, Category.assoc, e_comp_id, Category.comp_id]
  rw [hL, hR]

/-- Non-braiding twin of `vTensorHom_braid_swap`: composing `(p ⊗ₘ eId b₁)` with `(eId a₂ ⊗ₘ q)`
cancels cleanly with no braiding. -/
lemma vTensorHom_unit_comp_swap {X Y : V} {a₁ a₂ b₁ b₂ : C}
    (p : X ⟶ (a₁ ⟶[V] a₂)) (q : Y ⟶ (b₁ ⟶[V] b₂)) :
    (((ρ_ X).inv ≫ (p ⊗ₘ eId V b₁) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₁) ⊗ₘ
      ((λ_ Y).inv ≫ (eId V a₂ ⊗ₘ q) ≫ VMonoidalCategory.vTensorHom a₂ a₂ b₁ b₂)) ≫
      eComp V (VMonoidalCategory.vTensorObj V a₁ b₁) (VMonoidalCategory.vTensorObj V a₂ b₁)
        (VMonoidalCategory.vTensorObj V a₂ b₂) =
    (p ⊗ₘ q) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ := by
  let A₁ := a₁ ⟶[V] a₂
  let B₂ := b₁ ⟶[V] b₂
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    VMonoidalCategory.vTensorHom_comp]
  have hcoh : ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫
      (α_ X (𝟙_ V) (𝟙_ V ⊗ Y)).hom ≫
      (X ◁ ((α_ (𝟙_ V) (𝟙_ V) Y).inv ≫ ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ Y) ≫
        (α_ (𝟙_ V) (𝟙_ V) Y).hom)) ≫
      (α_ X (𝟙_ V) (𝟙_ V ⊗ Y)).inv = ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) := by
    have hβ : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by
      rw [braiding_tensorUnit_left]; monoidal
    rw [hβ, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% (braid_middle_naturality p (eId V b₁) (eId V a₂) q), reassoc_of% hcoh,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  have hL : ((ρ_ X).inv ≫ (p ⊗ₘ eId V a₂)) ≫ eComp V a₁ a₂ a₂ = p := by
    have h2 : (ρ_ X).inv ≫ (p ⊗ₘ eId V a₂) = p ≫ (ρ_ A₁).inv ≫ (A₁ ◁ eId V a₂) := by
      rw [tensorHom_def, rightUnitor_inv_naturality_assoc]
    rw [h2, Category.assoc, Category.assoc, e_comp_id, Category.comp_id]
  have hR : ((λ_ Y).inv ≫ (eId V b₁ ⊗ₘ q)) ≫ eComp V b₁ b₁ b₂ = q := by
    have h2 : (λ_ Y).inv ≫ (eId V b₁ ⊗ₘ q) = q ≫ (λ_ B₂).inv ≫ (eId V b₁ ▷ B₂) := by
      rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
    rw [h2, Category.assoc, Category.assoc, e_id_comp, Category.comp_id]
  rw [hL, hR]

end EnrichedHelpers

section ClosedAdjunctions

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

/-- Right-hand twin of `closedRepFunctorIso`: natural isomorphism
`repFunctor V C a ≅ R.forget ⋙ repFunctor V C (vUnit V)` from `vTensorRight V a ⊣_V R`. -/
@[expose]
noncomputable def rightClosedRepFunctorIso (a : C) {R : EnrichedFunctor V C C}
    (adj : VAdjunction (vTensorRight V a) R) :
    repFunctor V C a ≅ R.forget ⋙ repFunctor V C (VMonoidalCategory.vUnit V) :=
  NatIso.ofComponents
    (fun b =>
      let b' := ForgetEnrichment.to V b
      let e1 : (a ⟶[V] b') ≅
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V] b') :=
        { hom := ePreComp (V := V)
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b'
          inv := ePreComp (V := V)
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv) b'
          hom_inv_id := by
            rw [ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id]
          inv_hom_id := by
            rw [ePreComp_homToOf_comp, Iso.hom_inv_id, ePreComp_homToOf_id] }
      let e2 : (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V] b') ≅
          (VMonoidalCategory.vUnit V ⟶[V] R.obj b') :=
        adj.homIso (VMonoidalCategory.vUnit V) b'
      e1 ≪≫ e2)
    (fun {b₁ b₂} f => by
      let b₁' := ForgetEnrichment.to V b₁
      let b₂' := ForgetEnrichment.to V b₂
      let e2 : ∀ c : C,
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V] c) ⟶
            (VMonoidalCategory.vUnit V ⟶[V] R.obj c) :=
        fun c => (adj.homIso (VMonoidalCategory.vUnit V) c).hom
      change ePostComp (V := V) a (ForgetEnrichment.homTo V f) ≫
          (ePreComp (V := V)
            (ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b₂' ≫
            e2 b₂') =
        (ePreComp (V := V)
          (ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b₁' ≫
          e2 b₁') ≫
          ePostComp (V := V) (VMonoidalCategory.vUnit V) (ForgetEnrichment.homTo V (R.forget.map f))
      have h1 : ePostComp (V := V) a (ForgetEnrichment.homTo V f) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b₂' =
          ePreComp (V := V)
              (ForgetEnrichment.homTo V (VMonoidalCategory.vLeftUnitor (V := V) a).hom) b₁' ≫
            ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)
              (ForgetEnrichment.homTo V f) :=
        (ePreComp_ePostComp _ _).symm
      have h2 : ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)
              (ForgetEnrichment.homTo V f) ≫ e2 b₂' =
          e2 b₁' ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V)
              (ForgetEnrichment.homTo V (R.forget.map f)) := by
        let g : 𝟙_ V ⟶ (b₁' ⟶[V] b₂') := ForgetEnrichment.homTo V f
        have hfg : ForgetEnrichment.homTo V (R.forget.map f) = g ≫ R.map b₁' b₂' :=
          homTo_enrichedFunctor_forget_map R f
        change ((ρ_ _).inv ≫ (_ ◁ g) ≫ eComp V ((vTensorRight V a).obj (VMonoidalCategory.vUnit V))
            b₁' b₂') ≫ (adj.homIso (VMonoidalCategory.vUnit V) b₂').hom =
          (adj.homIso (VMonoidalCategory.vUnit V) b₁').hom ≫
            (ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo V (R.forget.map f)) ≫
              eComp V (VMonoidalCategory.vUnit V) (R.obj b₁') (R.obj b₂')
        rw [hfg, Category.assoc, Category.assoc, adj.naturality_right,
          rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
          ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc])

variable {F : V ⥤ ForgetEnrichment V C} (adj1 : F ⊣ repFunctor V C (VMonoidalCategory.vUnit V))

/-- Typed wrapper for `adj1.unit.app v : v ⟶ (vUnit V ⟶[V] F(v))`. -/
@[expose]
def adj1Unit (v : V) :
    v ⟶ (VMonoidalCategory.vUnit V ⟶[V] ForgetEnrichment.to V (F.obj v)) :=
  adj1.unit.app v

/-- Induced left adjunction `F ⋙ tensorLeft a ⊣ repFunctor V C a` from `vTensorLeft V a ⊣_V R`. -/
noncomputable def closedAdjL (a : C) {R : EnrichedFunctor V C C}
    (hL : VAdjunction (vTensorLeft V a) R) :
    F ⋙ tensorLeft (ForgetEnrichment.of V a) ⊣ repFunctor V C a :=
  (adj1.comp (hL.toForgetAdjunction.ofNatIsoLeft (vTensorLeftForgetIso a))).ofNatIsoRight
    (closedRepFunctorIso a hL).symm

/-- Induced right adjunction `F ⋙ tensorRight a ⊣ repFunctor V C a` from
`vTensorRight V a ⊣_V R`. -/
noncomputable def rightClosedAdjR (a : C) {R : EnrichedFunctor V C C}
    (hR : VAdjunction (vTensorRight V a) R) :
    F ⋙ tensorRight (ForgetEnrichment.of V a) ⊣ repFunctor V C a :=
  (adj1.comp (hR.toForgetAdjunction.ofNatIsoLeft (vTensorRightForgetIso a))).ofNatIsoRight
    (rightClosedRepFunctorIso a hR).symm

/-- Typed wrapper for `(closedAdjL adj1 a hL).unit.app v`. -/
@[expose]
noncomputable def adjLUnit (a : C) {R : EnrichedFunctor V C C}
    (hL : VAdjunction (vTensorLeft V a) R) (v : V) :
    v ⟶ (a ⟶[V] VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v))) :=
  (closedAdjL adj1 a hL).unit.app v

/-- Typed wrapper for `(rightClosedAdjR adj1 a hR).unit.app v`. -/
@[expose]
noncomputable def adjRUnit (a : C) {R : EnrichedFunctor V C C}
    (hR : VAdjunction (vTensorRight V a) R) (v : V) :
    v ⟶ (a ⟶[V] VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a) :=
  (rightClosedAdjR adj1 a hR).unit.app v

/-- Lemma 6.12 (`lem:MateOfIdOfTensorClosed`, unit form): The unit of `closedAdjL` is
`adj1Unit v ≫ (vTensorLeft V a).map 1_C (F v) ≫ ePreComp (ρ_a⁻¹)`, independent of the
chosen `V`-adjoint `R`. -/
lemma closed_adjL_unit_eq (a : C) {R : EnrichedFunctor V C C}
    (hL : VAdjunction (vTensorLeft V a) R) (v : V) :
    adjLUnit adj1 a hL v =
      adj1Unit adj1 v ≫
        vTensorLeftMap a (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj v)) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let afv := (vTensorLeft V a).obj fv
  let hL' := hL.toForgetAdjunction.ofNatIsoLeft (vTensorLeftForgetIso a)
  have hu : homToOf (a := fv) (b := R.obj afv) (hL'.unit.app (F.obj v)) = hL.unitApp fv := by
    let u0 : ForgetEnrichment.of V fv ⟶ ForgetEnrichment.of V (R.obj afv) :=
      hL.toForgetAdjunction.unit.app (F.obj v)
    let id1 : ForgetEnrichment.of V afv ⟶ ForgetEnrichment.of V afv :=
      (vTensorLeftForgetIso a).hom.app (F.obj v)
    let idR : ForgetEnrichment.of V (R.obj afv) ⟶ ForgetEnrichment.of V (R.obj afv) :=
      R.forget.map id1
    have hidR : idR = 𝟙 (ForgetEnrichment.of V (R.obj afv)) :=
      CategoryTheory.Functor.map_id R.forget (ForgetEnrichment.of V afv)
    have hcomp : homToOf (a := fv) (b := R.obj afv) (hL'.unit.app (F.obj v)) =
        homToOf (u0 ≫ idR) := rfl
    rw [hcomp, hidR, Category.comp_id]
    exact hL.toForgetAdjunction_unit_app (F.obj v)
  have heq0 : (closedAdjL adj1 a hL).unit.app v =
      adj1.unit.app v ≫ (repFunctor V C (VMonoidalCategory.vUnit V)).map (hL'.unit.app (F.obj v)) ≫
        (closedRepFunctorIso a hL).symm.hom.app
          ((F ⋙ tensorLeft (ForgetEnrichment.of V a)).obj v) := by
    simp only [closedAdjL, hL', Adjunction.ofNatIsoRight_unit, Adjunction.comp_unit,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
      Functor.rightUnitor_inv_app, Functor.associator_inv_app, Functor.associator_hom_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have heq : adjLUnit adj1 a hL v =
      adj1Unit adj1 v ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V)
          (homToOf (a := fv) (b := R.obj afv) (hL'.unit.app (F.obj v))) ≫
        ((hL.homIso (VMonoidalCategory.vUnit V) afv).inv ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv) afv) := by
    have hinv := closed_repFunctorIso_inv_app a hL
      ((F ⋙ tensorLeft (ForgetEnrichment.of V a)).obj v)
    change (closedAdjL adj1 a hL).unit.app v = _
    rw [heq0]
    exact congrArg (fun k => adj1.unit.app v ≫
      (repFunctor V C (VMonoidalCategory.vUnit V)).map (hL'.unit.app (F.obj v)) ≫ k) hinv
  rw [heq, hu]
  let hinv : (VMonoidalCategory.vUnit V ⟶[V] R.obj afv) ⟶
      (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V) ⟶[V] afv) :=
    (hL.homIso (VMonoidalCategory.vUnit V) afv).inv
  have hc : ePostComp (V := V) (VMonoidalCategory.vUnit V) (hL.unitApp fv) ≫ hinv =
      vTensorLeftMap a (VMonoidalCategory.vUnit V) fv :=
    vAdjunction_ePostComp_unitApp_comp_homIso_inv hL (VMonoidalCategory.vUnit V) fv
  change adj1Unit adj1 v ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V) (hL.unitApp fv) ≫
      (hinv ≫ ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv) afv) = _
  rw [← Category.assoc (ePostComp _ _), hc]
  rfl

/-- Lemma 6.12 (`lem:MateOfIdOfTensorClosed`, explicit tensor form):
`η^{closedAdjL}_{a, v} = (λ_ v)⁻¹ ≫ (j_a ⊗ₘ η_v) ≫ (- ⊗_C -) ≫ ePreComp (ρ_a⁻¹)`. -/
lemma closed_adjL_unit_tensor_eq (a : C) {R : EnrichedFunctor V C C}
    (hL : VAdjunction (vTensorLeft V a) R) (v : V) :
    adjLUnit adj1 a hL v =
      (λ_ v).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 v) ≫
        VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vUnit V)
          (ForgetEnrichment.to V (F.obj v)) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v))) := by
  rw [closed_adjL_unit_eq adj1 a hL v]
  change adj1Unit adj1 v ≫
      ((λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom _ _ _ _) ≫ _ = _
  rw [← Category.assoc, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
    Category.assoc, Category.assoc]

/-- Right-hand twin of Lemma 6.12 (`rightClosed_adjR_unit_eq`). -/
lemma rightClosed_adjR_unit_eq (a : C) {R : EnrichedFunctor V C C}
    (hR : VAdjunction (vTensorRight V a) R) (v : V) :
    adjRUnit adj1 a hR v =
      adj1Unit adj1 v ≫
        vTensorRightMap a (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj v)) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let fva := (vTensorRight V a).obj fv
  let hR' := hR.toForgetAdjunction.ofNatIsoLeft (vTensorRightForgetIso a)
  have hu : homToOf (a := fv) (b := R.obj fva) (hR'.unit.app (F.obj v)) = hR.unitApp fv := by
    let u0 : ForgetEnrichment.of V fv ⟶ ForgetEnrichment.of V (R.obj fva) :=
      hR.toForgetAdjunction.unit.app (F.obj v)
    let id1 : ForgetEnrichment.of V fva ⟶ ForgetEnrichment.of V fva :=
      (vTensorRightForgetIso a).hom.app (F.obj v)
    let idR : ForgetEnrichment.of V (R.obj fva) ⟶ ForgetEnrichment.of V (R.obj fva) :=
      R.forget.map id1
    have hidR : idR = 𝟙 (ForgetEnrichment.of V (R.obj fva)) :=
      CategoryTheory.Functor.map_id R.forget (ForgetEnrichment.of V fva)
    have hcomp : homToOf (a := fv) (b := R.obj fva) (hR'.unit.app (F.obj v)) =
        homToOf (u0 ≫ idR) := rfl
    rw [hcomp, hidR, Category.comp_id]
    exact hR.toForgetAdjunction_unit_app (F.obj v)
  have heq0 : (rightClosedAdjR adj1 a hR).unit.app v =
      adj1.unit.app v ≫ (repFunctor V C (VMonoidalCategory.vUnit V)).map (hR'.unit.app (F.obj v)) ≫
        (rightClosedRepFunctorIso a hR).symm.hom.app
          ((F ⋙ tensorRight (ForgetEnrichment.of V a)).obj v) := by
    simp only [rightClosedAdjR, hR', Adjunction.ofNatIsoRight_unit, Adjunction.comp_unit,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
      Functor.rightUnitor_inv_app, Functor.associator_inv_app, Functor.associator_hom_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have heq : adjRUnit adj1 a hR v =
      adj1Unit adj1 v ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V)
          (homToOf (a := fv) (b := R.obj fva) (hR'.unit.app (F.obj v))) ≫
        ((hR.homIso (VMonoidalCategory.vUnit V) fva).inv ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv) fva) :=
    heq0
  rw [heq, hu]
  let hinv : (VMonoidalCategory.vUnit V ⟶[V] R.obj fva) ⟶
      (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a ⟶[V] fva) :=
    (hR.homIso (VMonoidalCategory.vUnit V) fva).inv
  have hc : ePostComp (V := V) (VMonoidalCategory.vUnit V) (hR.unitApp fv) ≫ hinv =
      vTensorRightMap a (VMonoidalCategory.vUnit V) fv :=
    vAdjunction_ePostComp_unitApp_comp_homIso_inv hR (VMonoidalCategory.vUnit V) fv
  change adj1Unit adj1 v ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V) (hR.unitApp fv) ≫
      (hinv ≫ ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv) fva) = _
  rw [← Category.assoc (ePostComp _ _), hc]
  rfl

/-- Right-hand twin of Lemma 6.12 (explicit tensor form). -/
lemma rightClosed_adjR_unit_tensor_eq (a : C) {R : EnrichedFunctor V C C}
    (hR : VAdjunction (vTensorRight V a) R) (v : V) :
    adjRUnit adj1 a hR v =
      (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V a) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V)
          (ForgetEnrichment.to V (F.obj v)) a a ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a) := by
  rw [rightClosed_adjR_unit_eq adj1 a hR v]
  change adj1Unit adj1 v ≫
      ((ρ_ _).inv ≫ (_ ◁ eId V a) ≫ VMonoidalCategory.vTensorHom _ _ _ _) ≫ _ = _
  rw [← Category.assoc, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    Category.assoc, Category.assoc]

/-- Lemma 6.12 (mate of `a ◁ f`): the mate of `a ◁ f : a ⊗ F(v) ⟶ a ⊗ b` under `closedAdjL` is
`(adj1.homEquiv f) ≫ (vTensorLeft V a).map 1_C b ≫ ePreComp (ρ_a⁻¹)`. -/
lemma closed_adjL_homEquiv_whiskerLeft (a : C) {R : EnrichedFunctor V C C}
    (hL : VAdjunction (vTensorLeft V a) R) {v : V} {b : C}
    (f : F.obj v ⟶ ForgetEnrichment.of V b) :
    (closedAdjL adj1 a hL).homEquiv v (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
        (ForgetEnrichment.of V a ◁ f) =
      adj1.homEquiv v (ForgetEnrichment.of V b) f ≫
        vTensorLeftMap a (VMonoidalCategory.vUnit V) b ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V a b) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let f' : ForgetEnrichment.of V fv ⟶ ForgetEnrichment.of V b := f
  let af : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b) :=
    ForgetEnrichment.of V a ◁ f'
  change adjLUnit adj1 a hL v ≫ ePostComp (V := V) a (homToOf af) =
    (adj1Unit adj1 v ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf f')) ≫
      vTensorLeftMap a (VMonoidalCategory.vUnit V) b ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V a b)
  rw [closed_adjL_unit_eq adj1 a hL v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp, ← Category.assoc (vTensorLeftMap _ _ _)]
  have haf : homToOf af = homToOf f' ≫ vTensorLeftMap a fv b := homToOf_whiskerLeft a f'
  rw [haf]
  have hmap : ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf f') ≫
        vTensorLeftMap a (VMonoidalCategory.vUnit V) b =
      vTensorLeftMap a (VMonoidalCategory.vUnit V) fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vUnit V))
          (homToOf f' ≫ vTensorLeftMap a fv b) := by
    have h0 := enrichedFunctor_ePostComp_map (vTensorLeft V a) (a := VMonoidalCategory.vUnit V) f'
    rw [homTo_enrichedFunctor_forget_map] at h0
    exact h0
  rw [← hmap, Category.assoc]

/-- Right-hand twin of Lemma 6.12 (mate of `f ▷ a`). -/
lemma rightClosed_adjR_homEquiv_whiskerRight (a : C) {R : EnrichedFunctor V C C}
    (hR : VAdjunction (vTensorRight V a) R) {v : V} {b : C}
    (f : F.obj v ⟶ ForgetEnrichment.of V b) :
    (rightClosedAdjR adj1 a hR).homEquiv v (ForgetEnrichment.of V b ⊗ ForgetEnrichment.of V a)
        (f ▷ ForgetEnrichment.of V a) =
      adj1.homEquiv v (ForgetEnrichment.of V b) f ≫
        vTensorRightMap a (VMonoidalCategory.vUnit V) b ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V b a) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let f' : ForgetEnrichment.of V fv ⟶ ForgetEnrichment.of V b := f
  let fa : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b a) :=
    f' ▷ ForgetEnrichment.of V a
  change adjRUnit adj1 a hR v ≫ ePostComp (V := V) a (homToOf fa) =
    (adj1Unit adj1 v ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf f')) ≫
      vTensorRightMap a (VMonoidalCategory.vUnit V) b ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V b a)
  rw [rightClosed_adjR_unit_eq adj1 a hR v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp, ← Category.assoc (vTensorRightMap _ _ _)]
  have hfa : homToOf fa = homToOf f' ≫ vTensorRightMap a fv b := homToOf_whiskerRight f' a
  rw [hfa]
  have hmap : ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf f') ≫
        vTensorRightMap a (VMonoidalCategory.vUnit V) b =
      vTensorRightMap a (VMonoidalCategory.vUnit V) fv ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a)
          (homToOf f' ≫ vTensorRightMap a fv b) := by
    have h0 := enrichedFunctor_ePostComp_map (vTensorRight V a) (a := VMonoidalCategory.vUnit V) f'
    rw [homTo_enrichedFunctor_forget_map] at h0
    exact h0
  rw [← hmap, Category.assoc]

/-- Naturality of `closedAdjL` unit with respect to `f ▷ F(v)`. -/
lemma closed_adjL_unit_comp_whiskerRight {a b : C}
    {Ra Rb : EnrichedFunctor V C C}
    (hLa : VAdjunction (vTensorLeft V a) Ra) (hLb : VAdjunction (vTensorLeft V b) Rb)
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (v : V) :
    adjLUnit adj1 a hLa v ≫
      ePostComp (V := V) a
        (homToOf (a := VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v)))
          (b := VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v)))
          (f ▷ F.obj v)) =
    adjLUnit adj1 b hLb v ≫
      ePreComp (V := V) (homToOf f)
        (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let u := VMonoidalCategory.vUnit (V := V) (C := C)
  let fw : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b fv) := f ▷ F.obj v
  change adjLUnit adj1 a hLa v ≫ ePostComp (V := V) a (homToOf fw) = _
  rw [closed_adjL_unit_tensor_eq adj1 a hLa v, closed_adjL_unit_tensor_eq adj1 b hLb v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  have hfw : homToOf fw =
      (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ eId V fv) ≫ VMonoidalCategory.vTensorHom a b fv fv := by
    rw [← homToOf_id fv]
    exact homToOf_tensorHom f (𝟙 (ForgetEnrichment.of V fv))
  rw [hfw, vTensorHom_ePostComp_tensorHom_assoc, ePostComp_eId, Category.comp_id,
    eId_comp_ePostComp]
  let fu : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a u) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b u) := f ▷ ForgetEnrichment.of V u
  have hpre : (VMonoidalCategory.vRightUnitor (V := V) a).inv ≫ fu =
      f ≫ (VMonoidalCategory.vRightUnitor (V := V) b).inv := by
    change (ρ_ (ForgetEnrichment.of V a)).inv ≫ (f ▷ 𝟙_ (ForgetEnrichment V C)) =
      f ≫ (ρ_ (ForgetEnrichment.of V b)).inv
    exact (rightUnitor_inv_naturality f).symm
  rw [ePreComp_homToOf_comp, ← hpre, ← ePreComp_homToOf_comp]
  have hfu : homToOf fu =
      (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ eId V u) ≫ VMonoidalCategory.vTensorHom a b u u := by
    rw [← homToOf_id u]
    exact homToOf_tensorHom f (𝟙 (ForgetEnrichment.of V u))
  rw [hfu, vTensorHom_ePreComp_tensorHom_assoc, ePreComp_eId, Category.comp_id,
    eId_comp_ePreComp]

/-- Naturality of `rightClosedAdjR` unit with respect to `F(v) ◁ f`. -/
lemma rightClosed_adjR_unit_comp_whiskerLeft {a b : C}
    {Ra Rb : EnrichedFunctor V C C}
    (hRa : VAdjunction (vTensorRight V a) Ra) (hRb : VAdjunction (vTensorRight V b) Rb)
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (v : V) :
    adjRUnit adj1 a hRa v ≫
      ePostComp (V := V) a
        (homToOf (a := VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a)
          (b := VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) b)
          (F.obj v ◁ f)) =
    adjRUnit adj1 b hRb v ≫
      ePreComp (V := V) (homToOf f)
        (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) b) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let u := VMonoidalCategory.vUnit (V := V) (C := C)
  let fw : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv b) := F.obj v ◁ f
  change adjRUnit adj1 a hRa v ≫ ePostComp (V := V) a (homToOf fw) = _
  rw [rightClosed_adjR_unit_tensor_eq adj1 a hRa v, rightClosed_adjR_unit_tensor_eq adj1 b hRb v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  have hfw : homToOf fw =
      (λ_ (𝟙_ V)).inv ≫ (eId V fv ⊗ₘ homToOf f) ≫ VMonoidalCategory.vTensorHom fv fv a b := by
    rw [← homToOf_id fv]
    exact homToOf_tensorHom (𝟙 (ForgetEnrichment.of V fv)) f
  rw [hfw, vTensorHom_ePostComp_tensorHom_assoc, ePostComp_eId, Category.comp_id,
    eId_comp_ePostComp]
  let fu : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V u a) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V u b) := ForgetEnrichment.of V u ◁ f
  have hpre : (VMonoidalCategory.vLeftUnitor (V := V) a).inv ≫ fu =
      f ≫ (VMonoidalCategory.vLeftUnitor (V := V) b).inv := by
    change (λ_ (ForgetEnrichment.of V a)).inv ≫ (𝟙_ (ForgetEnrichment V C) ◁ f) =
      f ≫ (λ_ (ForgetEnrichment.of V b)).inv
    exact (leftUnitor_inv_naturality f).symm
  rw [ePreComp_homToOf_comp, ← hpre, ← ePreComp_homToOf_comp]
  have hfu : homToOf fu =
      (λ_ (𝟙_ V)).inv ≫ (eId V u ⊗ₘ homToOf f) ≫ VMonoidalCategory.vTensorHom u u a b := by
    rw [← homToOf_id u]
    exact homToOf_tensorHom (𝟙 (ForgetEnrichment.of V u)) f
  rw [hfu, vTensorHom_ePreComp_tensorHom_assoc, ePreComp_eId, Category.comp_id,
    eId_comp_ePreComp]

/-- Helper 1 for half-braiding monoidality:
`(closedAdjL (a ⊗ b)).unit.app v ≫ ePostComp (a ⊗ b) (α_{a, b, F v}) =
 (closedAdjL b).unit.app v ≫ (vTensorLeft V a).map b (b ⊗ F v)`. -/
lemma closed_adjL_unit_tensor (a b : C)
    {Rab Rb : EnrichedFunctor V C C}
    (hLab : VAdjunction (vTensorLeft V (VMonoidalCategory.vTensorObj V a b)) Rab)
    (hLb : VAdjunction (vTensorLeft V b) Rb) (v : V) :
    adjLUnit adj1 (VMonoidalCategory.vTensorObj V a b) hLab v ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
        (homToOf (VMonoidalCategory.vAssociator (V := V) a b
          (ForgetEnrichment.to V (F.obj v))).hom) =
    adjLUnit adj1 b hLb v ≫
      vTensorLeftMap a b (VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let u := VMonoidalCategory.vUnit (V := V) (C := C)
  rw [closed_adjL_unit_tensor_eq adj1 (VMonoidalCategory.vTensorObj V a b) hLab v,
    closed_adjL_unit_tensor_eq adj1 b hLb v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  rw [← VMonoidalCategory.vTensorHom_id (V := V) a b]
  have hlhs : (λ_ v).inv ≫
      (((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b) ≫ VMonoidalCategory.vTensorHom a a b b) ⊗ₘ
        adj1Unit adj1 v) =
      (λ_ v).inv ≫ ((λ_ (𝟙_ V)).inv ▷ v) ≫ ((eId V a ⊗ₘ eId V b) ⊗ₘ adj1Unit adj1 v) ≫
        (VMonoidalCategory.vTensorHom a a b b ▷ (u ⟶[V] fv)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  have hassoc : (VMonoidalCategory.vTensorHom a a b b ▷ (u ⟶[V] fv)) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a b)
        (VMonoidalCategory.vTensorObj V a b) u fv ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a b) u)
        (homToOf (VMonoidalCategory.vAssociator (V := V) a b fv).hom) =
      (α_ (a ⟶[V] a) (b ⟶[V] b) (u ⟶[V] fv)).hom ≫
      ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom b b u fv) ≫
      VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V b u)
        (VMonoidalCategory.vTensorObj V b fv) ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a b u).hom)
        (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b fv)) :=
    VMonoidalCategory.vAssociator_naturality (V := V) a b u a b fv
  rw [reassoc_of% hlhs, reassoc_of% hassoc]
  have hcoh1 : (λ_ v).inv ≫ ((λ_ (𝟙_ V)).inv ▷ v) ≫ ((eId V a ⊗ₘ eId V b) ⊗ₘ adj1Unit adj1 v) ≫
      (α_ (a ⟶[V] a) (b ⟶[V] b) (u ⟶[V] fv)).hom =
      (λ_ v).inv ≫ (eId V a ⊗ₘ ((λ_ v).inv ≫ (eId V b ⊗ₘ adj1Unit adj1 v))) := by
    rw [associator_naturality]
    have htri : (λ_ v).inv ≫ ((λ_ (𝟙_ V)).inv ▷ v) ≫ (α_ (𝟙_ V) (𝟙_ V) v).hom =
        (λ_ v).inv ≫ (𝟙_ V ◁ (λ_ v).inv) := by monoidal
    rw [reassoc_of% htri, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% hcoh1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hpre : (VMonoidalCategory.vRightUnitor (V := V) (VMonoidalCategory.vTensorObj V a b)).inv ≫
      (VMonoidalCategory.vAssociator (V := V) a b u).hom =
      ForgetEnrichment.of V a ◁ (VMonoidalCategory.vRightUnitor (V := V) b).inv := by
    change (ρ_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)).inv ≫
        (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (𝟙_ (ForgetEnrichment V C))).hom =
      ForgetEnrichment.of V a ◁ (ρ_ (ForgetEnrichment.of V b)).inv
    monoidal
  rw [ePreComp_homToOf_comp, hpre]
  have hpre' : homToOf (a := VMonoidalCategory.vTensorObj V a b)
      (b := VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V b u))
      (ForgetEnrichment.of V a ◁ (VMonoidalCategory.vRightUnitor (V := V) b).inv) =
      (λ_ (𝟙_ V)).inv ≫
        (eId V a ⊗ₘ homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv) ≫
        VMonoidalCategory.vTensorHom a a b (VMonoidalCategory.vTensorObj V b u) := by
    rw [← homToOf_id a]
    exact homToOf_tensorHom (𝟙 (ForgetEnrichment.of V a))
      (VMonoidalCategory.vRightUnitor (V := V) b).inv
  rw [hpre', vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
  simp only [Category.assoc]
  let g : v ⟶ (b ⟶[V] VMonoidalCategory.vTensorObj V b fv) :=
    (λ_ v).inv ≫ (eId V b ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom b b u fv ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) b).inv)
        (VMonoidalCategory.vTensorObj V b fv)
  have hg : (λ_ v).inv ≫ (eId V a ⊗ₘ g) ≫
      VMonoidalCategory.vTensorHom a a b (VMonoidalCategory.vTensorObj V b fv) =
      g ≫ vTensorLeftMap a b (VMonoidalCategory.vTensorObj V b fv) := by
    change (λ_ v).inv ≫ (eId V a ⊗ₘ g) ≫ _ =
      g ≫ (λ_ _).inv ≫ (eId V a ▷ _) ≫ _
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  simpa only [g, Category.assoc] using hg

/-- Helper 2 for half-braiding monoidality (middle swap):
`(rightClosedAdjR b).unit.app v ≫ (vTensorLeft V a).map b (F v ⊗ b) ≫ ePostComp (a ⊗ b) (α⁻¹) =
 (closedAdjL a).unit.app v ≫ (vTensorRight V b).map a (a ⊗ F v)`. -/
lemma rightClosed_adjR_to_closed_adjL_middle (a b : C)
    {Rb Ra : EnrichedFunctor V C C}
    (hRb : VAdjunction (vTensorRight V b) Rb)
    (hLa : VAdjunction (vTensorLeft V a) Ra) (v : V) :
    adjRUnit adj1 b hRb v ≫
      vTensorLeftMap a b (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) b) ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
        (homToOf (VMonoidalCategory.vAssociator (V := V) a
          (ForgetEnrichment.to V (F.obj v)) b).inv) =
    adjLUnit adj1 a hLa v ≫
      vTensorRightMap b a (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v))) := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let u := VMonoidalCategory.vUnit (V := V) (C := C)
  let wL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b) ⟶
      ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V u b)) :=
    ForgetEnrichment.of V a ◁ (VMonoidalCategory.vLeftUnitor (V := V) b).inv
  let wR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b) ⟶
      ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a u) b) :=
    (VMonoidalCategory.vRightUnitor (V := V) a).inv ▷ ForgetEnrichment.of V b
  rw [rightClosed_adjR_unit_tensor_eq adj1 b hRb v, closed_adjL_unit_tensor_eq adj1 a hLa v]
  simp only [Category.assoc]
  have hL : (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V b) ≫ VMonoidalCategory.vTensorHom u fv b b ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
        (VMonoidalCategory.vTensorObj V fv b) ≫
      vTensorLeftMap a b (VMonoidalCategory.vTensorObj V fv b) =
      (λ_ v).inv ≫ (eId V a ⊗ₘ ((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V b) ≫
        VMonoidalCategory.vTensorHom u fv b b)) ≫
      VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V u b)
        (VMonoidalCategory.vTensorObj V fv b) ≫
      ePreComp (V := V) (homToOf wL)
        (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fv b)) := by
    have hpre' : homToOf wL =
        (λ_ (𝟙_ V)).inv ≫
          (eId V a ⊗ₘ homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv) ≫
          VMonoidalCategory.vTensorHom a a b (VMonoidalCategory.vTensorObj V u b) := by
      rw [← homToOf_id a]
      exact homToOf_tensorHom (𝟙 (ForgetEnrichment.of V a))
        (VMonoidalCategory.vLeftUnitor (V := V) b).inv
    rw [hpre', vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
    change (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V b) ≫ VMonoidalCategory.vTensorHom u fv b b ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) b).inv)
        (VMonoidalCategory.vTensorObj V fv b) ≫
      (λ_ _).inv ≫ (eId V a ▷ _) ≫ VMonoidalCategory.vTensorHom a a b _ = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
    simp only [Category.assoc]
  have hR : (λ_ v).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a a u fv ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V a fv) ≫
      vTensorRightMap b a (VMonoidalCategory.vTensorObj V a fv) =
      (ρ_ v).inv ≫ (((λ_ v).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 v) ≫
        VMonoidalCategory.vTensorHom a a u fv) ⊗ₘ eId V b) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a u)
        (VMonoidalCategory.vTensorObj V a fv) b b ≫
      ePreComp (V := V) (homToOf wR)
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a fv) b) := by
    have hpre' : homToOf wR =
        (λ_ (𝟙_ V)).inv ≫
          (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv ⊗ₘ eId V b) ≫
          VMonoidalCategory.vTensorHom a (VMonoidalCategory.vTensorObj V a u) b b := by
      rw [← homToOf_id b]
      exact homToOf_tensorHom (VMonoidalCategory.vRightUnitor (V := V) a).inv
        (𝟙 (ForgetEnrichment.of V b))
    rw [hpre', vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
    change (λ_ v).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a a u fv ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V a fv) ≫
      (ρ_ _).inv ≫ (_ ◁ eId V b) ≫ VMonoidalCategory.vTensorHom _ _ b b = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
    simp only [Category.assoc]
  rw [reassoc_of% hL, hR, ePreComp_ePostComp]
  have hassoc_inv :
      ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom u fv b b) ≫
        VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V u b)
          (VMonoidalCategory.vTensorObj V fv b) ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V u b))
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fv b).inv) =
      (α_ (a ⟶[V] a) (u ⟶[V] fv) (b ⟶[V] b)).inv ≫
        (VMonoidalCategory.vTensorHom a a u fv ▷ (b ⟶[V] b)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a u)
          (VMonoidalCategory.vTensorObj V a fv) b b ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a u b).inv)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a fv) b) := by
    have hnat : (VMonoidalCategory.vTensorHom a a u fv ▷ (b ⟶[V] b)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V a u)
          (VMonoidalCategory.vTensorObj V a fv) b b ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a u) b)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fv b).hom) =
      (α_ (a ⟶[V] a) (u ⟶[V] fv) (b ⟶[V] b)).hom ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom u fv b b) ≫
        VMonoidalCategory.vTensorHom a a (VMonoidalCategory.vTensorObj V u b)
          (VMonoidalCategory.vTensorObj V fv b) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a u b).hom)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fv b)) :=
      VMonoidalCategory.vAssociator_naturality (V := V) a u b a fv b
    have h1 := congrArg (fun k =>
      (α_ (a ⟶[V] a) (u ⟶[V] fv) (b ⟶[V] b)).inv ≫ k ≫
        ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a u) b)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fv b).inv) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) a u b).inv)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a fv) b)) hnat
    simp only [Category.assoc] at h1
    rw [Iso.inv_hom_id_assoc] at h1
    have hL1 : ePostComp (V := V)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a u) b)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fv b).hom) ≫
        ePostComp (V := V)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V a u) b)
          (homToOf (VMonoidalCategory.vAssociator (V := V) a fv b).inv) = 𝟙 _ := by
      rw [ePostComp_homToOf_comp, Iso.hom_inv_id, ePostComp_homToOf_id]
    rw [reassoc_of% hL1] at h1
    rw [ePreComp_ePostComp_assoc, ePreComp_homToOf_comp, Iso.inv_hom_id,
      ePreComp_homToOf_id, Category.comp_id] at h1
    exact h1.symm
  have hsplit : (λ_ v).inv ≫
      (eId V a ⊗ₘ ((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V b) ≫
        VMonoidalCategory.vTensorHom u fv b b)) =
      (λ_ v).inv ≫ (𝟙_ V ◁ (ρ_ v).inv) ≫ (eId V a ⊗ₘ (adj1Unit adj1 v ⊗ₘ eId V b)) ≫
        ((a ⟶[V] a) ◁ VMonoidalCategory.vTensorHom u fv b b) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  have hsplitR : (ρ_ v).inv ≫
      (((λ_ v).inv ≫ (eId V a ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom a a u fv) ⊗ₘ
        eId V b) =
      (ρ_ v).inv ≫ ((λ_ v).inv ▷ 𝟙_ V) ≫ ((eId V a ⊗ₘ adj1Unit adj1 v) ⊗ₘ eId V b) ≫
        (VMonoidalCategory.vTensorHom a a u fv ▷ (b ⟶[V] b)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% hsplit, reassoc_of% hassoc_inv, reassoc_of% hsplitR]
  have hcoh : (λ_ v).inv ≫ (𝟙_ V ◁ (ρ_ v).inv) ≫ (eId V a ⊗ₘ (adj1Unit adj1 v ⊗ₘ eId V b)) ≫
      (α_ (a ⟶[V] a) (u ⟶[V] fv) (b ⟶[V] b)).inv =
      (ρ_ v).inv ≫ ((λ_ v).inv ▷ 𝟙_ V) ≫ ((eId V a ⊗ₘ adj1Unit adj1 v) ⊗ₘ eId V b) := by
    rw [associator_inv_naturality]
    have htri : (λ_ v).inv ≫ (𝟙_ V ◁ (ρ_ v).inv) ≫ (α_ (𝟙_ V) v (𝟙_ V)).inv =
        (ρ_ v).inv ≫ ((λ_ v).inv ▷ 𝟙_ V) := by monoidal
    rw [reassoc_of% htri]
  rw [reassoc_of% hcoh, ePreComp_homToOf_comp]
  have htri : wL ≫ (VMonoidalCategory.vAssociator (V := V) a u b).inv = wR := by
    change (ForgetEnrichment.of V a ◁ (λ_ (ForgetEnrichment.of V b)).inv) ≫
        (α_ (ForgetEnrichment.of V a) (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V b)).inv =
      (ρ_ (ForgetEnrichment.of V a)).inv ▷ ForgetEnrichment.of V b
    monoidal
  rw [htri]

/-- Helper 3 for half-braiding monoidality:
`(rightClosedAdjR a).unit.app v ≫ (vTensorRight V b).map a (F v ⊗ a) ≫ ePostComp (a ⊗ b) (α) =
 (rightClosedAdjR (a ⊗ b)).unit.app v`. -/
lemma rightClosed_adjR_unit_tensor (a b : C)
    {Ra Rab : EnrichedFunctor V C C}
    (hRa : VAdjunction (vTensorRight V a) Ra)
    (hRab : VAdjunction (vTensorRight V (VMonoidalCategory.vTensorObj V a b)) Rab) (v : V) :
    adjRUnit adj1 a hRa v ≫
      vTensorRightMap b a (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a) ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V a b)
        (homToOf (VMonoidalCategory.vAssociator (V := V)
          (ForgetEnrichment.to V (F.obj v)) a b).hom) =
    adjRUnit adj1 (VMonoidalCategory.vTensorObj V a b) hRab v := by
  let fv := ForgetEnrichment.to V (F.obj v)
  let u := VMonoidalCategory.vUnit (V := V) (C := C)
  let wL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a b) ⟶
      ForgetEnrichment.of V
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V u a) b) :=
    (VMonoidalCategory.vLeftUnitor (V := V) a).inv ▷ ForgetEnrichment.of V b
  rw [rightClosed_adjR_unit_tensor_eq adj1 a hRa v,
    rightClosed_adjR_unit_tensor_eq adj1 (VMonoidalCategory.vTensorObj V a b) hRab v]
  simp only [Category.assoc]
  have hL : (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V a) ≫ VMonoidalCategory.vTensorHom u fv a a ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V fv a) ≫
      vTensorRightMap b a (VMonoidalCategory.vTensorObj V fv a) =
      (ρ_ v).inv ≫ (((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V a) ≫
        VMonoidalCategory.vTensorHom u fv a a) ⊗ₘ eId V b) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V u a)
        (VMonoidalCategory.vTensorObj V fv a) b b ≫
      ePreComp (V := V) (homToOf wL)
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V fv a) b) := by
    have hpre' : homToOf wL =
        (λ_ (𝟙_ V)).inv ≫
          (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv ⊗ₘ eId V b) ≫
          VMonoidalCategory.vTensorHom a (VMonoidalCategory.vTensorObj V u a) b b := by
      rw [← homToOf_id b]
      exact homToOf_tensorHom (VMonoidalCategory.vLeftUnitor (V := V) a).inv
        (𝟙 (ForgetEnrichment.of V b))
    rw [hpre', vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
    change (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V a) ≫ VMonoidalCategory.vTensorHom u fv a a ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a).inv)
        (VMonoidalCategory.vTensorObj V fv a) ≫
      (ρ_ _).inv ≫ (_ ◁ eId V b) ≫ VMonoidalCategory.vTensorHom _ _ b b = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
    simp only [Category.assoc]
  rw [reassoc_of% hL, ePreComp_ePostComp]
  have hsplit : (ρ_ v).inv ≫
      (((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V a) ≫ VMonoidalCategory.vTensorHom u fv a a) ⊗ₘ
        eId V b) =
      (ρ_ v).inv ≫ ((ρ_ v).inv ▷ 𝟙_ V) ≫ ((adj1Unit adj1 v ⊗ₘ eId V a) ⊗ₘ eId V b) ≫
        (VMonoidalCategory.vTensorHom u fv a a ▷ (b ⟶[V] b)) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  have hassoc : (VMonoidalCategory.vTensorHom u fv a a ▷ (b ⟶[V] b)) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V u a)
        (VMonoidalCategory.vTensorObj V fv a) b b ≫
      ePostComp (V := V) (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V u a) b)
        (homToOf (VMonoidalCategory.vAssociator (V := V) fv a b).hom) =
      (α_ (u ⟶[V] fv) (a ⟶[V] a) (b ⟶[V] b)).hom ≫
      ((u ⟶[V] fv) ◁ VMonoidalCategory.vTensorHom a a b b) ≫
      VMonoidalCategory.vTensorHom u fv (VMonoidalCategory.vTensorObj V a b)
        (VMonoidalCategory.vTensorObj V a b) ≫
      ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) u a b).hom)
        (VMonoidalCategory.vTensorObj V fv (VMonoidalCategory.vTensorObj V a b)) :=
    VMonoidalCategory.vAssociator_naturality (V := V) u a b fv a b
  rw [reassoc_of% hsplit, reassoc_of% hassoc]
  have hcoh : (ρ_ v).inv ≫ ((ρ_ v).inv ▷ 𝟙_ V) ≫ ((adj1Unit adj1 v ⊗ₘ eId V a) ⊗ₘ eId V b) ≫
      (α_ (u ⟶[V] fv) (a ⟶[V] a) (b ⟶[V] b)).hom =
      (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b))) := by
    rw [associator_naturality]
    have htri : (ρ_ v).inv ≫ ((ρ_ v).inv ▷ 𝟙_ V) ≫ (α_ v (𝟙_ V) (𝟙_ V)).hom =
        (ρ_ v).inv ≫ (v ◁ (λ_ (𝟙_ V)).inv) := by monoidal
    rw [reassoc_of% htri, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% hcoh, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc (λ_ (𝟙_ V)).inv, VMonoidalCategory.vTensorHom_id, ePreComp_homToOf_comp]
  congr 4
  change ((λ_ (ForgetEnrichment.of V a)).inv ▷ ForgetEnrichment.of V b) ≫
      (α_ (𝟙_ (ForgetEnrichment V C)) (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)).hom =
    (λ_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)).inv
  monoidal

end ClosedAdjunctions

end Papers.arxiv_1809_09782
