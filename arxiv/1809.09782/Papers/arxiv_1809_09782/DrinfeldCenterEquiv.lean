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
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Functoriality of `DrinfeldCenter` on Monoidal Equivalences

This helper module provides:
- Closure of `IsOplaxMonoidalNatTrans` under whiskering, associators, and unitors.
- Typed `DrinfeldCenter.obj` / `DrinfeldCenter.rBraid` / `DrinfeldCenter.mkHom` helpers.
- Functoriality `DrinfeldCenter.map E : DrinfeldCenter T₁ ⥤ DrinfeldCenter T₂` for a strong
  monoidal equivalence `E : T₁ ≌ T₂`, its strong monoidal structure, and oplax monoidal
  coherence isomorphisms (`mapReflIso`, `mapTransIso`, `mapSymmCompIso`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal

universe uT₁ vT₁ uT₂ vT₂ uT₃ vT₃ uT₄ vT₄

/-! ### Oplax Monoidal Natural Transformation Combinators -/

section OplaxNatTransCombinators

variable {C : Type uT₁} [Category.{vT₁} C] [MonoidalCategory C]
variable {D : Type uT₂} [Category.{vT₂} D] [MonoidalCategory D]
variable {E : Type uT₃} [Category.{vT₃} E] [MonoidalCategory E]
variable {F : Type uT₄} [Category.{vT₄} F] [MonoidalCategory F]

lemma isOplaxMonoidalNatTrans_whiskerLeft (L : C ⥤ D) [L.OplaxMonoidal]
    {G₁ G₂ : D ⥤ E} [G₁.OplaxMonoidal] [G₂.OplaxMonoidal]
    (τ : G₁ ⟶ G₂) [IsOplaxMonoidalNatTrans τ] :
    IsOplaxMonoidalNatTrans (Functor.whiskerLeft L τ) where
  unit := by
    simp only [Functor.whiskerLeft_app, comp_η, ← τ.naturality_assoc,
      IsOplaxMonoidalNatTrans.unit]
  tensor X Y := by
    simp only [Functor.whiskerLeft_app, comp_δ, Category.assoc, ← τ.naturality_assoc,
      IsOplaxMonoidalNatTrans.tensor]

lemma isOplaxMonoidalNatTrans_whiskerRight {G₁ G₂ : C ⥤ D} [G₁.OplaxMonoidal] [G₂.OplaxMonoidal]
    (τ : G₁ ⟶ G₂) [IsOplaxMonoidalNatTrans τ] (R : D ⥤ E) [R.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.whiskerRight τ R) where
  unit := by
    simp only [Functor.whiskerRight_app, comp_η, ← Category.assoc, ← R.map_comp,
      IsOplaxMonoidalNatTrans.unit]
  tensor X Y := by
    simp only [Functor.whiskerRight_app, comp_δ]
    rw [← Category.assoc, ← R.map_comp, IsOplaxMonoidalNatTrans.tensor, R.map_comp,
      Category.assoc, ← δ_natural, Category.assoc]

lemma isOplaxMonoidalNatTrans_associator_hom (L : C ⥤ D) (M : D ⥤ E) (R : E ⥤ F)
    [L.OplaxMonoidal] [M.OplaxMonoidal] [R.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.associator L M R).hom where
  unit := by
    simp only [Functor.associator_hom_app, comp_η, Category.id_comp, R.map_comp, Category.assoc]
    rfl
  tensor X Y := by
    simp only [Functor.associator_hom_app, comp_δ, Category.id_comp, id_tensorHom_id,
      Category.comp_id, R.map_comp, Category.assoc]
    rfl

lemma isOplaxMonoidalNatTrans_associator_inv (L : C ⥤ D) (M : D ⥤ E) (R : E ⥤ F)
    [L.OplaxMonoidal] [M.OplaxMonoidal] [R.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans (Functor.associator L M R).inv :=
  letI := isOplaxMonoidalNatTrans_associator_hom L M R
  isOplaxMonoidalNatTrans_inv (Functor.associator L M R)

lemma isOplaxMonoidalNatTrans_rightUnitor_hom (L : C ⥤ D) [L.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans L.rightUnitor.hom where
  unit := by
    change 𝟙 (L.obj (𝟙_ C)) ≫ η L = η L ≫ 𝟙 (𝟙_ D) -- unfold oplax/monoidal coherence
    rw [Category.id_comp, Category.comp_id]
  tensor X Y := by
    -- Unfold oplax/monoidal functor coherence components.
    change 𝟙 (L.obj (X ⊗ Y)) ≫ δ L X Y = (δ L X Y ≫ 𝟙 (L.obj X ⊗ L.obj Y)) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [Category.id_comp, Category.comp_id, id_tensorHom_id, Category.comp_id]

lemma isOplaxMonoidalNatTrans_rightUnitor_inv (L : C ⥤ D) [L.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans L.rightUnitor.inv :=
  letI := isOplaxMonoidalNatTrans_rightUnitor_hom L
  isOplaxMonoidalNatTrans_inv L.rightUnitor

lemma isOplaxMonoidalNatTrans_leftUnitor_hom (L : C ⥤ D) [L.OplaxMonoidal] :
    IsOplaxMonoidalNatTrans L.leftUnitor.hom where
  unit := by
    change 𝟙 (L.obj (𝟙_ C)) ≫ η L = L.map (𝟙 (𝟙_ C)) ≫ η L -- unfold oplax/monoidal coherence
    rw [L.map_id]
  tensor X Y := by
    -- Unfold oplax/monoidal functor coherence components.
    change 𝟙 (L.obj (X ⊗ Y)) ≫ δ L X Y = (L.map (𝟙 (X ⊗ Y)) ≫ δ L X Y) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [L.map_id, id_tensorHom_id, Category.comp_id]

end OplaxNatTransCombinators

/-! ### `DrinfeldCenter` Typed Object & Half-Braiding Helpers -/

section DrinfeldCenterHelpers

variable {T : Type uT₁} [Category.{vT₁} T] [MonoidalCategory T]

/-- Underlying object of `X : DrinfeldCenter T` (typed cleanly to avoid exposing `Center` sigma
projections to `rw`). -/
@[expose]
def DrinfeldCenter.obj (X : DrinfeldCenter T) : T :=
  X.toCenter.fst

/-- Underlying morphism of `f : X ⟶ Y` in `DrinfeldCenter T`, typed cleanly as `X.obj ⟶ Y.obj`. -/
@[expose]
def DrinfeldCenter.Hom.homF {X Y : DrinfeldCenter T} (f : X ⟶ Y) : X.obj ⟶ Y.obj :=
  f.toCenterHom.f

@[simp]
lemma DrinfeldCenter.Hom.homF_id (X : DrinfeldCenter T) :
    (𝟙 X : X ⟶ X).homF = 𝟙 X.obj := rfl

@[simp]
lemma DrinfeldCenter.Hom.homF_comp {X Y Z : DrinfeldCenter T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).homF = f.homF ≫ g.homF := rfl

@[simp]
lemma DrinfeldCenter.Hom.homF_tensorHom {X₁ Y₁ X₂ Y₂ : DrinfeldCenter T}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).homF = f.homF ⊗ₘ g.homF := rfl

/-- Right half-braiding `a ⊗ X.obj ≅ X.obj ⊗ a`, typed cleanly using `DrinfeldCenter.obj`. -/
@[expose]
def DrinfeldCenter.rBraid (X : DrinfeldCenter T) (a : T) : a ⊗ X.obj ≅ X.obj ⊗ a :=
  X.halfBraiding a

@[reassoc]
lemma DrinfeldCenter.rBraid_naturality (X : DrinfeldCenter T) {a b : T} (f : a ⟶ b) :
    (f ▷ X.obj) ≫ (X.rBraid b).hom = (X.rBraid a).hom ≫ (X.obj ◁ f) :=
  X.halfBraiding_naturality f

lemma DrinfeldCenter.rBraid_monoidal (X : DrinfeldCenter T) (a b : T) :
    (X.rBraid (a ⊗ b)).hom =
      (α_ a b X.obj).hom ≫ (a ◁ (X.rBraid b).hom) ≫ (α_ a X.obj b).inv ≫
        ((X.rBraid a).hom ▷ b) ≫ (α_ X.obj a b).hom :=
  X.halfBraiding_monoidal a b

/-- Construct a morphism in `DrinfeldCenter T` from a morphism commuting with right
half-braidings. -/
@[expose]
def DrinfeldCenter.mkHom {X Y : DrinfeldCenter T} (f : X.obj ⟶ Y.obj)
    (h : ∀ b : T, (b ◁ f) ≫ (Y.rBraid b).hom = (X.rBraid b).hom ≫ (f ▷ b)) :
    X ⟶ Y :=
  ⟨⟨f, fun b => by
    -- Unfold `DrinfeldCenter` half-braiding definition.
    change (f ▷ b) ≫ (Y.rBraid b).inv = (X.rBraid b).inv ≫ (b ◁ f)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (h b).symm⟩⟩

lemma DrinfeldCenter.Hom.ext_homF {X Y : DrinfeldCenter T} {f g : X ⟶ Y}
    (h : f.homF = g.homF) : f = g := by
  ext; exact h

lemma DrinfeldCenter.hom_comm_rBraid {X Y : DrinfeldCenter T} (f : X ⟶ Y) (b : T) :
    (b ◁ f.homF) ≫ (Y.rBraid b).hom = (X.rBraid b).hom ≫ (f.homF ▷ b) := by
  have hc : (f.homF ▷ b) ≫ (Y.rBraid b).inv = (X.rBraid b).inv ≫ (b ◁ f.homF) :=
    f.toCenterHom.comm b
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at hc
  exact hc.symm

lemma DrinfeldCenter.unit_rBraid_hom (b : T) :
    ((𝟙_ (DrinfeldCenter T)).rBraid b).hom = (ρ_ b).hom ≫ (λ_ b).inv := by
  let e : b ⊗ 𝟙_ T ≅ 𝟙_ T ⊗ b := (𝟙_ (DrinfeldCenter T)).rBraid b
  change e.hom = (ρ_ b).hom ≫ (λ_ b).inv -- unfold `DrinfeldCenter` half-braiding
  have hinv : e.inv = (λ_ b).hom ≫ (ρ_ b).inv := rfl
  rw [← cancel_mono e.inv, Iso.hom_inv_id, hinv, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

lemma DrinfeldCenter.tensor_rBraid_hom (X Y : DrinfeldCenter T) (b : T) :
    ((X ⊗ Y).rBraid b).hom =
      (α_ b X.obj Y.obj).inv ≫ ((X.rBraid b).hom ▷ Y.obj) ≫ (α_ X.obj b Y.obj).hom ≫
        (X.obj ◁ (Y.rBraid b).hom) ≫ (α_ X.obj Y.obj b).inv := by
  let x := X.obj
  let y := Y.obj
  let eX := X.rBraid b
  let eY := Y.rBraid b
  let eXY : b ⊗ (x ⊗ y) ≅ (x ⊗ y) ⊗ b := (X ⊗ Y).rBraid b
  -- Unfold `DrinfeldCenter` half-braiding definition.
  change eXY.hom = (α_ b x y).inv ≫ (eX.hom ▷ y) ≫ (α_ x b y).hom ≫ (x ◁ eY.hom) ≫ (α_ x y b).inv
  have hinv : eXY.inv =
      (α_ x y b).hom ≫ (x ◁ eY.inv) ≫ (α_ x b y).inv ≫ (eX.inv ▷ y) ≫ (α_ b x y).hom := rfl
  rw [← cancel_epi eXY.inv, Iso.inv_hom_id, hinv]
  have h1 : (eX.inv ▷ y) ≫ (eX.hom ▷ y) = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have h2 : (x ◁ eY.inv) ≫ (x ◁ eY.hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% h1, reassoc_of% h2, Iso.hom_inv_id]

end DrinfeldCenterHelpers

/-! ### `DrinfeldCenter.map` for Strong Monoidal Equivalences -/

section DrinfeldCenterMap

variable {T₁ : Type uT₁} [Category.{vT₁} T₁] [MonoidalCategory T₁]
variable {T₂ : Type uT₂} [Category.{vT₂} T₂] [MonoidalCategory T₂]
variable {T₃ : Type uT₃} [Category.{vT₃} T₃] [MonoidalCategory T₃]

private lemma map_whiskerRight_μ (E : T₁ ≌ T₂) [E.functor.Monoidal]
    {a₁ a₂ : T₁} (f : a₁ ⟶ a₂) (x : T₁) :
    (E.functor.map f ▷ E.functor.obj x) ≫ μ E.functor a₂ x =
      μ E.functor a₁ x ≫ E.functor.map (f ▷ x) := by
  rw [← tensorHom_id (E.functor.map f), ← E.functor.map_id x, μ_natural E.functor, tensorHom_id]

private lemma map_whiskerLeft_μ (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (x : T₁) {a₁ a₂ : T₁} (f : a₁ ⟶ a₂) :
    (E.functor.obj x ◁ E.functor.map f) ≫ μ E.functor x a₂ =
      μ E.functor x a₁ ≫ E.functor.map (x ◁ f) := by
  rw [← id_tensorHom (E.functor.obj x), ← E.functor.map_id x, μ_natural E.functor, id_tensorHom]

private lemma map_whiskerLeft_δ (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (x : T₁) {a₁ a₂ : T₁} (f : a₁ ⟶ a₂) :
    E.functor.map (x ◁ f) ≫ δ E.functor x a₂ =
      δ E.functor x a₁ ≫ (E.functor.obj x ◁ E.functor.map f) := by
  rw [← id_tensorHom x, ← δ_natural E.functor, E.functor.map_id, id_tensorHom]

private lemma map_whiskerRight_δ (E : T₁ ≌ T₂) [E.functor.Monoidal]
    {a₁ a₂ : T₁} (f : a₁ ⟶ a₂) (x : T₁) :
    E.functor.map (f ▷ x) ≫ δ E.functor a₂ x =
      δ E.functor a₁ x ≫ (E.functor.map f ▷ E.functor.obj x) := by
  rw [← tensorHom_id f, ← δ_natural E.functor, E.functor.map_id, tensorHom_id]

/-- Transported right half-braiding on `E.functor.obj X.obj` along a monoidal equivalence
`E : T₁ ≌ T₂`. -/
@[expose]
noncomputable def DrinfeldCenter.mapHalfBraiding (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X : DrinfeldCenter T₁) (b : T₂) :
    b ⊗ E.functor.obj X.obj ≅ E.functor.obj X.obj ⊗ b :=
  letI := E.inverseMonoidal
  (E.counitIso.symm.app b ⊗ᵢ Iso.refl (E.functor.obj X.obj)) ≪≫
    μIso E.functor (E.inverse.obj b) X.obj ≪≫
    E.functor.mapIso (X.rBraid (E.inverse.obj b)) ≪≫
    (μIso E.functor X.obj (E.inverse.obj b)).symm ≪≫
    (Iso.refl (E.functor.obj X.obj) ⊗ᵢ E.counitIso.app b)

lemma DrinfeldCenter.mapHalfBraiding_hom_eq (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X : DrinfeldCenter T₁) (b : T₂) :
    (DrinfeldCenter.mapHalfBraiding E X b).hom =
      (E.counitIso.inv.app b ▷ E.functor.obj X.obj) ≫
        μ E.functor (E.inverse.obj b) X.obj ≫
        E.functor.map (X.rBraid (E.inverse.obj b)).hom ≫
        δ E.functor X.obj (E.inverse.obj b) ≫
        (E.functor.obj X.obj ◁ E.counitIso.hom.app b) := by
  dsimp only [DrinfeldCenter.mapHalfBraiding, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.app_hom, Functor.mapIso_hom, μIso_hom, μIso_inv]
  rw [tensorHom_id, id_tensorHom]

lemma DrinfeldCenter.mapHalfBraiding_naturality (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X : DrinfeldCenter T₁) {b₁ b₂ : T₂} (f : b₁ ⟶ b₂) :
    (f ▷ E.functor.obj X.obj) ≫ (DrinfeldCenter.mapHalfBraiding E X b₂).hom =
      (DrinfeldCenter.mapHalfBraiding E X b₁).hom ≫ (E.functor.obj X.obj ◁ f) := by
  let x := X.obj
  let ex := E.functor.obj x
  rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.mapHalfBraiding_hom_eq]
  have h1 : (f ▷ ex) ≫ (E.counitIso.inv.app b₂ ▷ ex) =
      (E.counitIso.inv.app b₁ ▷ ex) ≫ (E.functor.map (E.inverse.map f) ▷ ex) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (· ▷ ex) (E.counitIso.inv.naturality f)
  have h3 : E.functor.map (E.inverse.map f ▷ x) ≫
        E.functor.map (X.rBraid (E.inverse.obj b₂)).hom =
      E.functor.map (X.rBraid (E.inverse.obj b₁)).hom ≫
        E.functor.map (x ◁ E.inverse.map f) := by
    rw [← E.functor.map_comp, ← E.functor.map_comp, X.rBraid_naturality]
  have h5 : (ex ◁ E.functor.map (E.inverse.map f)) ≫ (ex ◁ E.counitIso.hom.app b₂) =
      (ex ◁ E.counitIso.hom.app b₁) ≫ (ex ◁ f) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    exact congrArg (ex ◁ ·) (E.counitIso.hom.naturality f)
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% (map_whiskerRight_μ E (E.inverse.map f) x), reassoc_of% h3,
    reassoc_of% (map_whiskerLeft_δ E x (E.inverse.map f)), h5]

lemma DrinfeldCenter.mapHalfBraiding_monoidal (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X : DrinfeldCenter T₁) (a b : T₂) :
    (DrinfeldCenter.mapHalfBraiding E X (a ⊗ b)).hom =
      (α_ a b (E.functor.obj X.obj)).hom ≫
        (a ◁ (DrinfeldCenter.mapHalfBraiding E X b).hom) ≫
        (α_ a (E.functor.obj X.obj) b).inv ≫
        ((DrinfeldCenter.mapHalfBraiding E X a).hom ▷ b) ≫
        (α_ (E.functor.obj X.obj) a b).hom := by
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  let x := X.obj
  let ex := E.functor.obj x
  let ia := E.inverse.obj a
  let ib := E.inverse.obj b
  let ci : ∀ z : T₂, z ⟶ E.functor.obj (E.inverse.obj z) := fun z => E.counitIso.inv.app z
  let ch : ∀ z : T₂, E.functor.obj (E.inverse.obj z) ⟶ z := fun z => E.counitIso.hom.app z
  have hcHom : ch (a ⊗ b) =
      E.functor.map (δ E.inverse a b) ≫ δ E.functor ia ib ≫ (ch a ⊗ₘ ch b) := by
    rw [← cancel_epi (E.functor.map (μ E.inverse a b)), ← E.functor.map_comp_assoc, μ_δ,
      E.functor.map_id, Category.id_comp]
    exact E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a b
  have hcInv : ci (a ⊗ b) =
      (ci a ⊗ₘ ci b) ≫ μ E.functor ia ib ≫ E.functor.map (μ E.inverse a b) := by
    rw [← cancel_mono (E.counitIso.hom.app (a ⊗ b)), Iso.inv_hom_id_app, Category.assoc,
      Category.assoc, E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a b,
      μ_δ_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    exact (id_tensorHom_id a b).symm
  rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.mapHalfBraiding_hom_eq,
    DrinfeldCenter.mapHalfBraiding_hom_eq]
  -- Unfold `DrinfeldCenter` half-braiding definition.
  change (ci (a ⊗ b) ▷ ex) ≫ μ E.functor (E.inverse.obj (a ⊗ b)) x ≫
      E.functor.map (X.rBraid (E.inverse.obj (a ⊗ b))).hom ≫
      δ E.functor x (E.inverse.obj (a ⊗ b)) ≫ (ex ◁ ch (a ⊗ b)) =
    (α_ a b ex).hom ≫
      (a ◁ ((ci b ▷ ex) ≫ μ E.functor ib x ≫ E.functor.map (X.rBraid ib).hom ≫
        δ E.functor x ib ≫ (ex ◁ ch b))) ≫
      (α_ a ex b).inv ≫
      (((ci a ▷ ex) ≫ μ E.functor ia x ≫ E.functor.map (X.rBraid ia).hom ≫
        δ E.functor x ia ≫ (ex ◁ ch a)) ▷ b) ≫
      (α_ ex a b).hom
  rw [hcInv, hcHom]
  have hhb : (μ E.inverse a b ▷ x) ≫ (X.rBraid (E.inverse.obj (a ⊗ b))).hom ≫
        (x ◁ δ E.inverse a b) = (X.rBraid (ia ⊗ ib)).hom := by
    rw [X.rBraid_naturality_assoc, ← whiskerLeft_comp, μ_δ, whiskerLeft_id, Category.comp_id]
  have hmid : (E.functor.map (μ E.inverse a b) ▷ ex) ≫ μ E.functor (E.inverse.obj (a ⊗ b)) x ≫
        E.functor.map (X.rBraid (E.inverse.obj (a ⊗ b))).hom ≫
        δ E.functor x (E.inverse.obj (a ⊗ b)) ≫ (ex ◁ E.functor.map (δ E.inverse a b)) =
      μ E.functor (ia ⊗ ib) x ≫ E.functor.map (X.rBraid (ia ⊗ ib)).hom ≫
        δ E.functor x (ia ⊗ ib) := by
    rw [reassoc_of% (map_whiskerRight_μ E (μ E.inverse a b) x),
      ← map_whiskerLeft_δ E x (δ E.inverse a b), ← E.functor.map_comp_assoc,
      ← E.functor.map_comp_assoc, Category.assoc, hhb]
  simp only [comp_whiskerRight_assoc, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hmid, X.rBraid_monoidal]
  have hcore : (μ E.functor ia ib ▷ ex) ≫ μ E.functor (ia ⊗ ib) x ≫
        E.functor.map ((α_ ia ib x).hom ≫ (ia ◁ (X.rBraid ib).hom) ≫
          (α_ ia x ib).inv ≫ ((X.rBraid ia).hom ▷ ib) ≫ (α_ x ia ib).hom) ≫
        δ E.functor x (ia ⊗ ib) ≫ (ex ◁ δ E.functor ia ib) =
      (α_ (E.functor.obj ia) (E.functor.obj ib) ex).hom ≫
        (E.functor.obj ia ◁ (μ E.functor ib x ≫ E.functor.map (X.rBraid ib).hom ≫
          δ E.functor x ib)) ≫
        (α_ (E.functor.obj ia) ex (E.functor.obj ib)).inv ≫
        ((μ E.functor ia x ≫ E.functor.map (X.rBraid ia).hom ≫ δ E.functor x ia) ▷
          E.functor.obj ib) ≫
        (α_ ex (E.functor.obj ia) (E.functor.obj ib)).hom := by
    simp only [E.functor.map_comp, Category.assoc]
    rw [Functor.LaxMonoidal.associativity_assoc E.functor ia ib x]
    have hL : μ E.functor ia (ib ⊗ x) ≫ E.functor.map (ia ◁ (X.rBraid ib).hom) =
        (E.functor.obj ia ◁ E.functor.map (X.rBraid ib).hom) ≫ μ E.functor ia (x ⊗ ib) :=
      (map_whiskerLeft_μ E ia (X.rBraid ib).hom).symm
    have hR : E.functor.map ((X.rBraid ia).hom ▷ ib) ≫ δ E.functor (x ⊗ ia) ib =
        δ E.functor (ia ⊗ x) ib ≫ (E.functor.map (X.rBraid ia).hom ▷ E.functor.obj ib) :=
      map_whiskerRight_δ E (X.rBraid ia).hom ib
    have hAinv : μ E.functor ia (x ⊗ ib) ≫ E.functor.map (α_ ia x ib).inv ≫
          δ E.functor (ia ⊗ x) ib =
        (E.functor.obj ia ◁ δ E.functor x ib) ≫ (α_ (E.functor.obj ia) ex (E.functor.obj ib)).inv ≫
          (μ E.functor ia x ▷ E.functor.obj ib) := by
      rw [← cancel_mono (δ E.functor ia x ▷ E.functor.obj ib), Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, ← comp_whiskerRight, μ_δ, id_whiskerRight, Category.comp_id]
      rw [← cancel_epi (E.functor.obj ia ◁ μ E.functor x ib), ← whiskerLeft_comp_assoc, μ_δ,
        whiskerLeft_id, Category.id_comp]
      rw [← cancel_epi (α_ (E.functor.obj ia) ex (E.functor.obj ib)).hom, Iso.hom_inv_id]
      have ha : (μ E.functor ia x ▷ E.functor.obj ib) ≫ μ E.functor (ia ⊗ x) ib ≫
            E.functor.map (α_ ia x ib).hom =
          (α_ (E.functor.obj ia) ex (E.functor.obj ib)).hom ≫
            (E.functor.obj ia ◁ μ E.functor x ib) ≫ μ E.functor ia (x ⊗ ib) :=
        Functor.LaxMonoidal.associativity E.functor ia x ib
      have ha' := congrArg (· ≫ E.functor.map (α_ ia x ib).inv) ha
      simp only [Category.assoc, ← E.functor.map_comp, Iso.hom_inv_id, E.functor.map_id,
        Category.comp_id] at ha'
      rw [← reassoc_of% ha', μ_δ_assoc, ← comp_whiskerRight, μ_δ, id_whiskerRight]
    have hAend : E.functor.map (α_ x ia ib).hom ≫ δ E.functor x (ia ⊗ ib) ≫
          (ex ◁ δ E.functor ia ib) =
        δ E.functor (x ⊗ ia) ib ≫ (δ E.functor x ia ▷ E.functor.obj ib) ≫
          (α_ ex (E.functor.obj ia) (E.functor.obj ib)).hom :=
      (Functor.OplaxMonoidal.associativity E.functor x ia ib).symm
    rw [hAend, reassoc_of% hR, reassoc_of% hL, reassoc_of% hAinv]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rfl
  rw [reassoc_of% hcore]
  rw [← tensorHom_id (ci a ⊗ₘ ci b), associator_naturality_assoc, tensorHom_id,
    tensorHom_def' (ci a) (ci b ▷ ex), Category.assoc, ← whisker_exchange_assoc (ci a),
    tensorHom_def (ch a) (ch b), whiskerLeft_comp ex (ch a ▷ _),
    ← associator_naturality_middle_assoc ex (ch a),
    ← associator_naturality_right ex a (ch b), ← whisker_exchange_assoc (ex ◁ ch a) (ch b),
    ← whisker_exchange_assoc _ (ch b), ← associator_inv_naturality_right_assoc _ ex (ch b),
    ← whisker_exchange_assoc (ci a) (ex ◁ ch b), ← associator_inv_naturality_left_assoc (ci a)]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rfl

/-- Functoriality `DrinfeldCenter.map E : DrinfeldCenter T₁ ⥤ DrinfeldCenter T₂` for a strong
monoidal equivalence `E : T₁ ≌ T₂`. -/
@[expose]
noncomputable def DrinfeldCenter.map (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    DrinfeldCenter T₁ ⥤ DrinfeldCenter T₂ where
  obj X :=
    DrinfeldCenter.ofRightHalfBraiding (E.functor.obj X.obj)
      (DrinfeldCenter.mapHalfBraiding E X)
      (DrinfeldCenter.mapHalfBraiding_monoidal E X)
      (fun f => DrinfeldCenter.mapHalfBraiding_naturality E X f)
  map {X Y} f :=
    DrinfeldCenter.mkHom (E.functor.map f.homF) (fun b => by
      let x := X.obj
      let y := Y.obj
      -- Unfold `DrinfeldCenter` half-braiding definition.
      change (b ◁ E.functor.map f.homF) ≫ (DrinfeldCenter.mapHalfBraiding E Y b).hom =
        (DrinfeldCenter.mapHalfBraiding E X b).hom ≫ (E.functor.map f.homF ▷ b)
      rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.mapHalfBraiding_hom_eq]
      have hcomm := DrinfeldCenter.hom_comm_rBraid f (E.inverse.obj b)
      have h1 : (b ◁ E.functor.map f.homF) ≫ (E.counitIso.inv.app b ▷ E.functor.obj y) =
          (E.counitIso.inv.app b ▷ E.functor.obj x) ≫
            (E.functor.obj (E.inverse.obj b) ◁ E.functor.map f.homF) :=
        whisker_exchange (E.counitIso.inv.app b) (E.functor.map f.homF)
      have h4 : (E.functor.map f.homF ▷ E.functor.obj (E.inverse.obj b)) ≫
            (E.functor.obj y ◁ E.counitIso.hom.app b) =
          (E.functor.obj x ◁ E.counitIso.hom.app b) ≫ (E.functor.map f.homF ▷ b) :=
        (whisker_exchange (E.functor.map f.homF) (E.counitIso.hom.app b)).symm
      rw [reassoc_of% h1, reassoc_of% (map_whiskerLeft_μ E (E.inverse.obj b) f.homF),
        ← E.functor.map_comp_assoc, hcomm, E.functor.map_comp_assoc,
        reassoc_of% (map_whiskerRight_δ E f.homF (E.inverse.obj b)), h4]
      simp only [Category.assoc]
      rfl)
  map_id X := by
    ext
    exact E.functor.map_id X.obj
  map_comp f g := by
    ext
    exact E.functor.map_comp f.homF g.homF

/-- Strict compatibility of `DrinfeldCenter.map E` with the forgetful functors `Z(Tᵢ) ⥤ Tᵢ`. -/
lemma DrinfeldCenter.map_comp_forget (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    DrinfeldCenter.map E ⋙ DrinfeldCenter.forget T₂ = DrinfeldCenter.forget T₁ ⋙ E.functor :=
  rfl

/-- Core strong monoidal data for `DrinfeldCenter.map E`. -/
noncomputable def DrinfeldCenter.mapCoreMonoidal (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    (DrinfeldCenter.map E).CoreMonoidal where
      εIso :=
        let hε : 𝟙_ (DrinfeldCenter T₂) ⟶ (DrinfeldCenter.map E).obj (𝟙_ (DrinfeldCenter T₁)) :=
          DrinfeldCenter.mkHom (ε E.functor) (fun b => by
            let ib := E.inverse.obj b
            let cib : b ⟶ E.functor.obj ib := E.counitIso.inv.app b
            let chb : E.functor.obj ib ⟶ b := E.counitIso.hom.app b
            -- Unfold `DrinfeldCenter` half-braiding definition.
            change (b ◁ ε E.functor) ≫ (DrinfeldCenter.mapHalfBraiding E (𝟙_ _) b).hom =
              ((𝟙_ (DrinfeldCenter T₂)).rBraid b).hom ≫ (ε E.functor ▷ b)
            rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.unit_rBraid_hom,
              DrinfeldCenter.unit_rBraid_hom]
            -- Unfold definitional equality for rewriting.
            change (b ◁ ε E.functor) ≫ (cib ▷ E.functor.obj (𝟙_ T₁)) ≫
                μ E.functor ib (𝟙_ T₁) ≫ E.functor.map ((ρ_ ib).hom ≫ (λ_ ib).inv) ≫
                δ E.functor (𝟙_ T₁) ib ≫ (E.functor.obj (𝟙_ T₁) ◁ chb) =
              ((ρ_ b).hom ≫ (λ_ b).inv) ≫ (ε E.functor ▷ b)
            rw [E.functor.map_comp]
            have hr : (E.functor.obj ib ◁ ε E.functor) ≫ μ E.functor ib (𝟙_ T₁) ≫
                  E.functor.map (ρ_ ib).hom = (ρ_ (E.functor.obj ib)).hom :=
              (Functor.LaxMonoidal.right_unitality E.functor ib).symm
            have hl : E.functor.map (λ_ ib).inv ≫ δ E.functor (𝟙_ T₁) ib =
                (λ_ (E.functor.obj ib)).inv ≫ (ε E.functor ▷ E.functor.obj ib) := by
              rw [← cancel_mono (η E.functor ▷ E.functor.obj ib), Category.assoc, Category.assoc,
                ← comp_whiskerRight, ε_η, id_whiskerRight, Category.comp_id]
              exact (Functor.OplaxMonoidal.left_unitality E.functor ib).symm
            have hih : cib ≫ chb = 𝟙 b := Iso.inv_hom_id_app E.counitIso b
            rw [Category.assoc (E.functor.map (ρ_ ib).hom),
              whisker_exchange_assoc cib (ε E.functor), reassoc_of% hr,
              reassoc_of% hl, rightUnitor_naturality_assoc cib,
              ← whisker_exchange (ε E.functor) chb,
              ← leftUnitor_inv_naturality_assoc chb, ← Category.assoc cib, hih, Category.id_comp,
              Category.assoc])
        letI : IsIso hε.toCenterHom.f := inferInstanceAs (IsIso (ε E.functor))
        DrinfeldCenter.isoMk hε
      μIso := fun X Y =>
        let x := X.obj
        let y := Y.obj
        let hμ : (DrinfeldCenter.map E).obj X ⊗ (DrinfeldCenter.map E).obj Y ⟶
            (DrinfeldCenter.map E).obj (X ⊗ Y) :=
          DrinfeldCenter.mkHom (μ E.functor x y) (fun b => by
            let ex := E.functor.obj x
            let ey := E.functor.obj y
            let ib := E.inverse.obj b
            let eib := E.functor.obj ib
            let cib : b ⟶ eib := E.counitIso.inv.app b
            let chb : eib ⟶ b := E.counitIso.hom.app b
            -- Unfold `DrinfeldCenter` half-braiding definition.
            change (b ◁ μ E.functor x y) ≫ (DrinfeldCenter.mapHalfBraiding E (X ⊗ Y) b).hom =
              (((DrinfeldCenter.map E).obj X ⊗ (DrinfeldCenter.map E).obj Y).rBraid b).hom ≫
                (μ E.functor x y ▷ b)
            rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.tensor_rBraid_hom,
              DrinfeldCenter.tensor_rBraid_hom]
            -- Unfold definitional equality for rewriting.
            change (b ◁ μ E.functor x y) ≫ (cib ▷ E.functor.obj (x ⊗ y)) ≫
                μ E.functor ib (x ⊗ y) ≫
                E.functor.map ((α_ ib x y).inv ≫ ((X.rBraid ib).hom ▷ y) ≫
                  (α_ x ib y).hom ≫ (x ◁ (Y.rBraid ib).hom) ≫ (α_ x y ib).inv) ≫
                δ E.functor (x ⊗ y) ib ≫ (E.functor.obj (x ⊗ y) ◁ chb) =
              ((α_ b ex ey).inv ≫ ((DrinfeldCenter.mapHalfBraiding E X b).hom ▷ ey) ≫
                (α_ ex b ey).hom ≫ (ex ◁ (DrinfeldCenter.mapHalfBraiding E Y b).hom) ≫
                (α_ ex ey b).inv) ≫ (μ E.functor x y ▷ b)
            rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.mapHalfBraiding_hom_eq]
            -- Unfold definitional equality for rewriting.
            change (b ◁ μ E.functor x y) ≫ (cib ▷ E.functor.obj (x ⊗ y)) ≫
                μ E.functor ib (x ⊗ y) ≫
                E.functor.map ((α_ ib x y).inv ≫ ((X.rBraid ib).hom ▷ y) ≫
                  (α_ x ib y).hom ≫ (x ◁ (Y.rBraid ib).hom) ≫ (α_ x y ib).inv) ≫
                δ E.functor (x ⊗ y) ib ≫ (E.functor.obj (x ⊗ y) ◁ chb) =
              ((α_ b ex ey).inv ≫ (((cib ▷ ex) ≫ μ E.functor ib x ≫
                  E.functor.map (X.rBraid ib).hom ≫ δ E.functor x ib ≫ (ex ◁ chb)) ▷ ey) ≫
                (α_ ex b ey).hom ≫ (ex ◁ ((cib ▷ ey) ≫ μ E.functor ib y ≫
                  E.functor.map (Y.rBraid ib).hom ≫ δ E.functor y ib ≫ (ey ◁ chb))) ≫
                (α_ ex ey b).inv) ≫ (μ E.functor x y ▷ b)
            simp only [E.functor.map_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
            rw [whisker_exchange_assoc cib (μ E.functor x y)]
            have hA1 : (eib ◁ μ E.functor x y) ≫ μ E.functor ib (x ⊗ y) ≫
                  E.functor.map (α_ ib x y).inv =
                (α_ eib ex ey).inv ≫ (μ E.functor ib x ▷ ey) ≫ μ E.functor (ib ⊗ x) y := by
              rw [← cancel_mono (E.functor.map (α_ ib x y).hom), Category.assoc, Category.assoc,
                ← E.functor.map_comp, Iso.inv_hom_id, E.functor.map_id, Category.comp_id]
              rw [← cancel_epi (α_ eib ex ey).hom, Category.assoc, Category.assoc,
                Iso.hom_inv_id_assoc]
              exact (Functor.LaxMonoidal.associativity E.functor ib x y).symm
            have hW1 : μ E.functor (ib ⊗ x) y ≫ E.functor.map ((X.rBraid ib).hom ▷ y) =
                (E.functor.map (X.rBraid ib).hom ▷ ey) ≫ μ E.functor (x ⊗ ib) y :=
              (map_whiskerRight_μ E (X.rBraid ib).hom y).symm
            have hA2 : μ E.functor (x ⊗ ib) y ≫ E.functor.map (α_ x ib y).hom =
                (δ E.functor x ib ▷ ey) ≫ (α_ ex eib ey).hom ≫ (ex ◁ μ E.functor ib y) ≫
                  μ E.functor x (ib ⊗ y) := by
              rw [← cancel_epi (μ E.functor x ib ▷ ey), ← comp_whiskerRight_assoc, μ_δ,
                id_whiskerRight, Category.id_comp]
              exact Functor.LaxMonoidal.associativity E.functor x ib y
            have hW2 : μ E.functor x (ib ⊗ y) ≫ E.functor.map (x ◁ (Y.rBraid ib).hom) =
                (ex ◁ E.functor.map (Y.rBraid ib).hom) ≫ μ E.functor x (y ⊗ ib) :=
              (map_whiskerLeft_μ E x (Y.rBraid ib).hom).symm
            have hA3 : μ E.functor x (y ⊗ ib) ≫ E.functor.map (α_ x y ib).inv ≫
                  δ E.functor (x ⊗ y) ib =
                (ex ◁ δ E.functor y ib) ≫ (α_ ex ey eib).inv ≫ (μ E.functor x y ▷ eib) := by
              rw [← cancel_mono (δ E.functor x y ▷ eib), Category.assoc, Category.assoc,
                Category.assoc, Category.assoc, ← comp_whiskerRight, μ_δ, id_whiskerRight,
                Category.comp_id]
              rw [← cancel_epi (ex ◁ μ E.functor y ib), ← whiskerLeft_comp_assoc, μ_δ,
                whiskerLeft_id, Category.id_comp]
              rw [← cancel_epi (α_ ex ey eib).hom, Iso.hom_inv_id]
              have ha : (μ E.functor x y ▷ eib) ≫ μ E.functor (x ⊗ y) ib ≫
                    E.functor.map (α_ x y ib).hom =
                  (α_ ex ey eib).hom ≫ (ex ◁ μ E.functor y ib) ≫ μ E.functor x (y ⊗ ib) :=
                Functor.LaxMonoidal.associativity E.functor x y ib
              have ha' := congrArg (· ≫ E.functor.map (α_ x y ib).inv) ha
              simp only [Category.assoc, ← E.functor.map_comp, Iso.hom_inv_id, E.functor.map_id,
                Category.comp_id] at ha'
              rw [← reassoc_of% ha', μ_δ_assoc, ← comp_whiskerRight, μ_δ, id_whiskerRight]
            rw [reassoc_of% hA1, reassoc_of% hW1, reassoc_of% hA2, reassoc_of% hW2,
              reassoc_of% hA3]
            have hhi : chb ≫ cib = 𝟙 eib := (E.counitIso.app b).hom_inv_id
            have hmid : ((ex ◁ chb) ▷ ey) ≫ (α_ ex b ey).hom ≫
                  (ex ◁ (cib ▷ ey)) = (α_ ex eib ey).hom := by
              rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
                hhi, id_whiskerRight, whiskerLeft_id, Category.comp_id]
            rw [← associator_inv_naturality_left_assoc cib,
              ← whisker_exchange (μ E.functor x y) chb,
              associator_inv_naturality_right_assoc ex ey chb, ← reassoc_of% hmid])
        letI : IsIso hμ.toCenterHom.f := inferInstanceAs (IsIso (μ E.functor x y))
        DrinfeldCenter.isoMk hμ
      μIso_hom_natural_left := fun f Y => by
        apply DrinfeldCenter.Hom.ext_homF; exact μ_natural_left E.functor f.homF Y.obj
      μIso_hom_natural_right := fun X g => by
        apply DrinfeldCenter.Hom.ext_homF; exact μ_natural_right E.functor X.obj g.homF
      associativity := fun X Y Z => by
        apply DrinfeldCenter.Hom.ext_homF
        exact Functor.LaxMonoidal.associativity E.functor X.obj Y.obj Z.obj
      left_unitality := fun X => by
        apply DrinfeldCenter.Hom.ext_homF
        exact Functor.LaxMonoidal.left_unitality E.functor X.obj
      right_unitality := fun X => by
        apply DrinfeldCenter.Hom.ext_homF
        exact Functor.LaxMonoidal.right_unitality E.functor X.obj

/-- `DrinfeldCenter.map E` is strong monoidal, with `εIso` and `μIso` lifted from `E.functor`. -/
noncomputable instance DrinfeldCenter.mapMonoidal (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    (DrinfeldCenter.map E).Monoidal :=
  (DrinfeldCenter.mapCoreMonoidal E).toMonoidal

@[simp]
lemma DrinfeldCenter.map_map_homF (E : T₁ ≌ T₂) [E.functor.Monoidal]
    {X Y : DrinfeldCenter T₁} (f : X ⟶ Y) :
    ((DrinfeldCenter.map E).map f).homF = E.functor.map f.homF := rfl

@[simp]
lemma DrinfeldCenter.map_ε_homF (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    (ε (DrinfeldCenter.map E)).homF = ε E.functor := by
  have h : ε (DrinfeldCenter.map E) = (DrinfeldCenter.mapCoreMonoidal E).εIso.hom := by
    -- Unfold quotient setoid equivalence relation.
    change @Functor.LaxMonoidal.ε _ _ _ _ _ _ (DrinfeldCenter.map E)
        (DrinfeldCenter.mapCoreMonoidal E).toMonoidal.toLaxMonoidal = _
    rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_ε]
  rw [h]
  rfl

@[simp]
lemma DrinfeldCenter.map_μ_homF (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X Y : DrinfeldCenter T₁) :
    (μ (DrinfeldCenter.map E) X Y).homF = μ E.functor X.obj Y.obj := by
  have h : μ (DrinfeldCenter.map E) X Y = ((DrinfeldCenter.mapCoreMonoidal E).μIso X Y).hom := by
    -- Unfold quotient setoid equivalence relation.
    change @Functor.LaxMonoidal.μ _ _ _ _ _ _ (DrinfeldCenter.map E)
        (DrinfeldCenter.mapCoreMonoidal E).toMonoidal.toLaxMonoidal X Y = _
    rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_μ]
  rw [h]
  rfl

/-- `DrinfeldCenter.map (Equivalence.refl)` is naturally isomorphic to `𝟭 (DrinfeldCenter T)`. -/
noncomputable def DrinfeldCenter.mapReflIso (T : Type uT₁) [Category.{vT₁} T]
    [MonoidalCategory T] :
    DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T)) ≅ 𝟭 (DrinfeldCenter T) :=
  NatIso.ofComponents
    (fun X =>
      let h : (DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T))).obj X ⟶ X :=
        DrinfeldCenter.mkHom (𝟙 X.obj) (fun b => by
          change (b ◁ 𝟙 X.obj) ≫ (X.rBraid b).hom = -- unfold `DrinfeldCenter` half-braiding
            (DrinfeldCenter.mapHalfBraiding (CategoryTheory.Equivalence.refl (C := T)) X b).hom ≫
              (𝟙 X.obj ▷ b)
          rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
          simp [whiskerLeft_id, id_whiskerRight])
      letI : IsIso h.toCenterHom.f := inferInstanceAs (IsIso (𝟙 X.obj))
      DrinfeldCenter.isoMk h)
    (fun f => by
      apply DrinfeldCenter.Hom.ext_homF
      change f.homF ≫ 𝟙 _ = 𝟙 _ ≫ f.homF -- unfold definitional equality
      simp)

lemma DrinfeldCenter.map_refl_iso_isOplax (T : Type uT₁) [Category.{vT₁} T] [MonoidalCategory T] :
    IsOplaxMonoidalNatTrans (DrinfeldCenter.mapReflIso T).hom where
  unit := by
    apply DrinfeldCenter.Hom.ext_homF
    let ηF : 𝟙_ T ⟶ 𝟙_ T :=
      (η (DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T)))).homF
    have h : 𝟙 (𝟙_ T) ≫ ηF = 𝟙 (𝟙_ T) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF
        (ε_η (DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T))))
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_ε_homF] at h0
      exact h0
    rw [Category.id_comp] at h
    change 𝟙 (𝟙_ T) ≫ 𝟙 (𝟙_ T) = ηF -- unfold definitional equality
    rw [Category.comp_id]
    exact h.symm
  tensor X Y := by
    apply DrinfeldCenter.Hom.ext_homF
    let δF : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj :=
      (δ (DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T))) X Y).homF
    have h : 𝟙 (X.obj ⊗ Y.obj) ≫ δF = 𝟙 (X.obj ⊗ Y.obj) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF
        (μ_δ (DrinfeldCenter.map (CategoryTheory.Equivalence.refl (C := T))) X Y)
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_μ_homF] at h0
      exact h0
    rw [Category.id_comp] at h
    -- Unfold oplax/monoidal functor coherence components.
    change 𝟙 (X.obj ⊗ Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj) = δF ≫ (𝟙 X.obj ⊗ₘ 𝟙 Y.obj)
    rw [Category.comp_id, id_tensorHom_id, Category.comp_id]
    exact h.symm

/-- `DrinfeldCenter.map (E₁.trans E₂) ≅ DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂`. -/
noncomputable def DrinfeldCenter.mapTransIso (E₁ : T₁ ≌ T₂) (E₂ : T₂ ≌ T₃)
    [E₁.functor.Monoidal] [E₂.functor.Monoidal] :
    DrinfeldCenter.map (E₁.trans E₂) ≅ DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂ :=
  NatIso.ofComponents
    (fun X =>
      let x := X.obj
      let e1x := E₁.functor.obj x
      let e21x := E₂.functor.obj e1x
      let h : (DrinfeldCenter.map (E₁.trans E₂)).obj X ⟶
          (DrinfeldCenter.map E₂).obj ((DrinfeldCenter.map E₁).obj X) :=
        DrinfeldCenter.mkHom (𝟙 e21x) (fun c => by
          let i2c := E₂.inverse.obj c
          let ch12 : E₂.functor.obj (E₁.functor.obj (E₁.inverse.obj i2c)) ⟶ c :=
            (E₁.trans E₂).counitIso.hom.app c
          let ci12 : c ⟶ E₂.functor.obj (E₁.functor.obj (E₁.inverse.obj i2c)) :=
            (E₁.trans E₂).counitIso.inv.app c
          change (c ◁ 𝟙 e21x) ≫ -- unfold `DrinfeldCenter` half-braiding
              (DrinfeldCenter.mapHalfBraiding E₂ ((DrinfeldCenter.map E₁).obj X) c).hom =
            (DrinfeldCenter.mapHalfBraiding (E₁.trans E₂) X c).hom ≫ (𝟙 e21x ▷ c)
          rw [DrinfeldCenter.mapHalfBraiding_hom_eq, DrinfeldCenter.mapHalfBraiding_hom_eq]
          change (c ◁ 𝟙 e21x) ≫ -- unfold definitional equality
              ((E₂.counitIso.inv.app c ▷ e21x) ≫ μ E₂.functor i2c e1x ≫
                E₂.functor.map (DrinfeldCenter.mapHalfBraiding E₁ X i2c).hom ≫
                δ E₂.functor e1x i2c ≫ (e21x ◁ E₂.counitIso.hom.app c)) =
            ((ci12 ▷ e21x) ≫
              μ (E₁.trans E₂).functor ((E₁.trans E₂).inverse.obj c) x ≫
              (E₁.trans E₂).functor.map (X.rBraid ((E₁.trans E₂).inverse.obj c)).hom ≫
              δ (E₁.trans E₂).functor x ((E₁.trans E₂).inverse.obj c) ≫
              (e21x ◁ ch12)) ≫ (𝟙 e21x ▷ c)
          rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
            DrinfeldCenter.mapHalfBraiding_hom_eq]
          simp only [E₂.functor.map_comp, Category.assoc]
          have hcI : ci12 = E₂.counitIso.inv.app c ≫ E₂.functor.map (E₁.counitIso.inv.app i2c) := by
            simp [ci12, i2c, CategoryTheory.Equivalence.trans_counitIso]
          have hcH : ch12 = E₂.functor.map (E₁.counitIso.hom.app i2c) ≫ E₂.counitIso.hom.app c := by
            simp [ch12, i2c, CategoryTheory.Equivalence.trans_counitIso]
          have hμ12 : μ (E₁.trans E₂).functor ((E₁.trans E₂).inverse.obj c) x =
              μ E₂.functor (E₁.functor.obj (E₁.inverse.obj i2c)) e1x ≫
                E₂.functor.map (μ E₁.functor (E₁.inverse.obj i2c) x) :=
            Functor.LaxMonoidal.comp_μ E₁.functor E₂.functor _ _
          have hδ12 : δ (E₁.trans E₂).functor x ((E₁.trans E₂).inverse.obj c) =
              E₂.functor.map (δ E₁.functor x (E₁.inverse.obj i2c)) ≫
                δ E₂.functor e1x (E₁.functor.obj (E₁.inverse.obj i2c)) :=
            Functor.OplaxMonoidal.comp_δ E₁.functor E₂.functor _ _
          rw [hcI, hcH, hμ12, hδ12, comp_whiskerRight_assoc, whiskerLeft_comp]
          simp only [Category.assoc]
          have h1 : (E₂.functor.map (E₁.counitIso.inv.app i2c) ▷ e21x) ≫
                μ E₂.functor (E₁.functor.obj (E₁.inverse.obj i2c)) e1x =
              μ E₂.functor i2c e1x ≫ E₂.functor.map (E₁.counitIso.inv.app i2c ▷ e1x) :=
            map_whiskerRight_μ E₂ (E₁.counitIso.inv.app i2c) e1x
          have h2 : E₂.functor.map (e1x ◁ E₁.counitIso.hom.app i2c) ≫ δ E₂.functor e1x i2c =
              δ E₂.functor e1x (E₁.functor.obj (E₁.inverse.obj i2c)) ≫
                (e21x ◁ E₂.functor.map (E₁.counitIso.hom.app i2c)) :=
            map_whiskerLeft_δ E₂ e1x (E₁.counitIso.hom.app i2c)
          rw [reassoc_of% h1, ← reassoc_of% h2]
          rfl)
      letI : IsIso h.toCenterHom.f := inferInstanceAs (IsIso (𝟙 e21x))
      DrinfeldCenter.isoMk h)
    (fun f => by
      apply DrinfeldCenter.Hom.ext_homF
      change E₂.functor.map (E₁.functor.map f.homF) ≫ 𝟙 _ = -- unfold definitional equality
        𝟙 _ ≫ E₂.functor.map (E₁.functor.map f.homF)
      simp)

lemma DrinfeldCenter.map_trans_iso_isOplax (E₁ : T₁ ≌ T₂) (E₂ : T₂ ≌ T₃)
    [E₁.functor.Monoidal] [E₂.functor.Monoidal] :
    IsOplaxMonoidalNatTrans (DrinfeldCenter.mapTransIso E₁ E₂).hom where
  unit := by
    apply DrinfeldCenter.Hom.ext_homF
    let η1 : E₂.functor.obj (E₁.functor.obj (𝟙_ T₁)) ⟶ 𝟙_ T₃ :=
      (η (DrinfeldCenter.map (E₁.trans E₂))).homF
    let η2 : E₂.functor.obj (E₁.functor.obj (𝟙_ T₁)) ⟶ 𝟙_ T₃ :=
      (η (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂)).homF
    have h1 : ε (E₁.functor ⋙ E₂.functor) ≫ η1 = 𝟙 (𝟙_ T₃) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF (ε_η (DrinfeldCenter.map (E₁.trans E₂)))
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_ε_homF] at h0
      exact h0
    have h2 : ε (E₁.functor ⋙ E₂.functor) ≫ η2 = 𝟙 (𝟙_ T₃) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF
        (ε_η (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂))
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h0
      have hε2 : (ε (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂)).homF =
          ε (E₁.functor ⋙ E₂.functor) := by
        rw [Functor.LaxMonoidal.comp_ε, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_ε_homF,
          DrinfeldCenter.map_map_homF, DrinfeldCenter.map_ε_homF, Functor.LaxMonoidal.comp_ε]
        rfl
      rw [hε2] at h0
      exact h0
    change 𝟙 _ ≫ η2 = η1 -- unfold definitional equality
    rw [Category.id_comp, ← cancel_epi (ε (E₁.functor ⋙ E₂.functor))]
    exact h2.trans h1.symm
  tensor X Y := by
    apply DrinfeldCenter.Hom.ext_homF
    let x := X.obj
    let y := Y.obj
    let δ1 : E₂.functor.obj (E₁.functor.obj (x ⊗ y)) ⟶
        E₂.functor.obj (E₁.functor.obj x) ⊗ E₂.functor.obj (E₁.functor.obj y) :=
      (δ (DrinfeldCenter.map (E₁.trans E₂)) X Y).homF
    let δ2 : E₂.functor.obj (E₁.functor.obj (x ⊗ y)) ⟶
        E₂.functor.obj (E₁.functor.obj x) ⊗ E₂.functor.obj (E₁.functor.obj y) :=
      (δ (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂) X Y).homF
    have h1 : μ (E₁.functor ⋙ E₂.functor) x y ≫ δ1 =
        𝟙 (E₂.functor.obj (E₁.functor.obj x) ⊗ E₂.functor.obj (E₁.functor.obj y)) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF (μ_δ (DrinfeldCenter.map (E₁.trans E₂)) X Y)
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_μ_homF] at h0
      exact h0
    have h2 : μ (E₁.functor ⋙ E₂.functor) x y ≫ δ2 =
        𝟙 (E₂.functor.obj (E₁.functor.obj x) ⊗ E₂.functor.obj (E₁.functor.obj y)) := by
      have h0 := congrArg DrinfeldCenter.Hom.homF
        (μ_δ (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂) X Y)
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h0
      have hμ2 : (μ (DrinfeldCenter.map E₁ ⋙ DrinfeldCenter.map E₂) X Y).homF =
          μ (E₁.functor ⋙ E₂.functor) x y := by
        rw [Functor.LaxMonoidal.comp_μ, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_μ_homF,
          DrinfeldCenter.map_map_homF, DrinfeldCenter.map_μ_homF, Functor.LaxMonoidal.comp_μ]
        rfl
      rw [hμ2] at h0
      exact h0
    change 𝟙 _ ≫ δ2 = δ1 ≫ (𝟙 _ ⊗ₘ 𝟙 _) -- unfold definitional equality
    rw [Category.id_comp, id_tensorHom_id, Category.comp_id,
      ← cancel_epi (μ (E₁.functor ⋙ E₂.functor) x y)]
    exact h2.trans h1.symm

/-- `DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm ≅ 𝟭 (DrinfeldCenter T₁)` (using
`E.inverseMonoidal` on `E.symm.functor = E.inverse`). -/
noncomputable def DrinfeldCenter.mapSymmCompIso (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    letI := E.inverseMonoidal
    DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm ≅ 𝟭 (DrinfeldCenter T₁) := by
  letI := E.inverseMonoidal
  exact NatIso.ofComponents
    (fun X =>
      let x := X.obj
      let uh : ∀ z : T₁, z ⟶ E.inverse.obj (E.functor.obj z) := fun z => E.unitIso.hom.app z
      let ui : ∀ z : T₁, E.inverse.obj (E.functor.obj z) ⟶ z := fun z => E.unitIso.inv.app z
      let h : (DrinfeldCenter.map E.symm).obj ((DrinfeldCenter.map E).obj X) ⟶ X :=
        DrinfeldCenter.mkHom (ui x) (fun a => by
          change (a ◁ ui x) ≫ (X.rBraid a).hom = -- unfold `DrinfeldCenter` half-braiding
            (DrinfeldCenter.mapHalfBraiding E.symm ((DrinfeldCenter.map E).obj X) a).hom ≫
              (ui x ▷ a)
          rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
          change (a ◁ ui x) ≫ (X.rBraid a).hom = -- unfold `DrinfeldCenter` half-braiding
            ((uh a ▷ E.inverse.obj (E.functor.obj x)) ≫
              μ E.inverse (E.functor.obj a) (E.functor.obj x) ≫
              E.inverse.map (DrinfeldCenter.mapHalfBraiding E X (E.functor.obj a)).hom ≫
              δ E.inverse (E.functor.obj x) (E.functor.obj a) ≫
              (E.inverse.obj (E.functor.obj x) ◁ ui a)) ≫
              (ui x ▷ a)
          rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
          simp only [E.inverse.map_comp, Category.assoc]
          have hhi : ∀ z : T₁, uh z ≫ ui z = 𝟙 z := fun z => (E.unitIso.app z).hom_inv_id
          have htriI : E.counitIso.inv.app (E.functor.obj a) = E.functor.map (uh a) := by
            rw [← cancel_mono (E.counitIso.hom.app (E.functor.obj a)), Iso.inv_hom_id_app]
            exact (E.functor_unitIso_comp a).symm
          have htriH : E.counitIso.hom.app (E.functor.obj a) = E.functor.map (ui a) := by
            rw [← cancel_epi (E.counitIso.inv.app (E.functor.obj a)), Iso.inv_hom_id_app, htriI,
              ← E.functor.map_comp, hhi a, E.functor.map_id]
            rfl
          rw [htriI, htriH]
          have hhb : (uh a ▷ x) ≫ (X.rBraid (E.inverse.obj (E.functor.obj a))).hom ≫ (x ◁ ui a) =
              (X.rBraid a).hom := by
            rw [X.rBraid_naturality_assoc, ← whiskerLeft_comp, hhi a, whiskerLeft_id,
              Category.comp_id]
          have hmid : E.inverse.map (E.functor.map (uh a) ▷ E.functor.obj x) ≫
                E.inverse.map (μ E.functor (E.inverse.obj (E.functor.obj a)) x) ≫
                E.inverse.map (E.functor.map (X.rBraid (E.inverse.obj (E.functor.obj a))).hom) ≫
                E.inverse.map (δ E.functor x (E.inverse.obj (E.functor.obj a))) ≫
                E.inverse.map (E.functor.obj x ◁ E.functor.map (ui a)) =
              E.inverse.map (μ E.functor a x) ≫
                E.inverse.map (E.functor.map (X.rBraid a).hom) ≫
                E.inverse.map (δ E.functor x a) := by
            rw [← E.inverse.map_comp_assoc, map_whiskerRight_μ E (uh a) x,
              E.inverse.map_comp_assoc, ← E.inverse.map_comp,
              ← map_whiskerLeft_δ E x (ui a), ← E.inverse.map_comp_assoc,
              ← E.inverse.map_comp_assoc, ← E.inverse.map_comp]
            simp only [Category.assoc, ← E.functor.map_comp_assoc]
            rw [hhb]
            simp only [E.inverse.map_comp]
          rw [reassoc_of% hmid]
          have huM : (uh a ⊗ₘ uh x) ≫ μ E.inverse (E.functor.obj a) (E.functor.obj x) ≫
                E.inverse.map (μ E.functor a x) = uh (a ⊗ x) := by
            rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc a x,
              ← E.inverse.map_comp, δ_μ, E.inverse.map_id, Category.comp_id]
          have huD : E.inverse.map (δ E.functor x a) ≫
                δ E.inverse (E.functor.obj x) (E.functor.obj a) ≫ (ui x ⊗ₘ ui a) = ui (x ⊗ a) := by
            rw [← cancel_epi (uh (x ⊗ a)), hhi (x ⊗ a),
              E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc x a, μ_δ_assoc,
              tensorHom_comp_tensorHom, hhi x, hhi a, id_tensorHom_id]
          rw [← cancel_epi (a ◁ uh x), ← whiskerLeft_comp_assoc, hhi x, whiskerLeft_id,
            Category.id_comp, ← tensorHom_def'_assoc (uh a) (uh x), reassoc_of% huM,
            ← tensorHom_def' (ui x) (ui a), huD]
          have hnat : E.inverse.map (E.functor.map (X.rBraid a).hom) ≫ ui (x ⊗ a) =
              ui (a ⊗ x) ≫ (X.rBraid a).hom :=
            E.unitIso.inv.naturality (X.rBraid a).hom
          rw [hnat, ← Category.assoc, hhi (a ⊗ x), Category.id_comp])
      letI : IsIso h.toCenterHom.f := inferInstanceAs (IsIso (ui x))
      DrinfeldCenter.isoMk h)
    (fun f => by
      apply DrinfeldCenter.Hom.ext_homF
      exact E.unitIso.inv.naturality f.homF)

@[simp]
lemma DrinfeldCenter.map_symm_comp_iso_hom_app_homF (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (X : DrinfeldCenter T₁) :
    letI := E.inverseMonoidal
    ((DrinfeldCenter.mapSymmCompIso E).hom.app X).homF = E.unitIso.inv.app X.obj := by
  rfl

lemma DrinfeldCenter.map_symm_comp_iso_isOplax (E : T₁ ≌ T₂) [E.functor.Monoidal] :
    letI := E.inverseMonoidal
    IsOplaxMonoidalNatTrans (DrinfeldCenter.mapSymmCompIso E).hom := by
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  refine ⟨?_, ?_⟩
  · ext
    let uinv : E.inverse.obj (E.functor.obj (𝟙_ T₁)) ⟶ 𝟙_ T₁ := E.unitIso.inv.app (𝟙_ T₁)
    let uhom : 𝟙_ T₁ ⟶ E.inverse.obj (E.functor.obj (𝟙_ T₁)) := E.unitIso.hom.app (𝟙_ T₁)
    let ηF : E.inverse.obj (E.functor.obj (𝟙_ T₁)) ⟶ 𝟙_ T₁ :=
      (η (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm)).homF
    change uinv ≫ 𝟙 (𝟙_ T₁) = ηF -- unfold definitional equality
    rw [Category.comp_id]
    have h2 := congrArg DrinfeldCenter.Hom.homF
      (ε_η (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm))
    simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h2
    have h3 : (ε (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm)).homF = uhom := by
      rw [Functor.LaxMonoidal.comp_ε, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_ε_homF,
        DrinfeldCenter.map_map_homF, DrinfeldCenter.map_ε_homF]
      change ε E.inverse ≫ E.inverse.map (ε E.functor) = uhom -- unfold definitional equality
      exact E.ε_comp_map_ε
    have h1 : uhom ≫ ηF = 𝟙 (𝟙_ T₁) := by
      -- Unfold quotient setoid equivalence relation.
      change (ε (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm)).homF ≫ ηF = 𝟙 (𝟙_ T₁) at h2
      rw [h3] at h2
      exact h2
    have hhi : uhom ≫ uinv = 𝟙 (𝟙_ T₁) := E.unitIso.hom_inv_id_app (𝟙_ T₁)
    rw [← cancel_epi uhom, hhi]
    exact h1.symm
  · intro X Y
    ext
    let x := X.obj
    let y := Y.obj
    let uinv : ∀ z : T₁, E.inverse.obj (E.functor.obj z) ⟶ z := fun z => E.unitIso.inv.app z
    let uhom : ∀ z : T₁, z ⟶ E.inverse.obj (E.functor.obj z) := fun z => E.unitIso.hom.app z
    let δF : E.inverse.obj (E.functor.obj (x ⊗ y)) ⟶
        E.inverse.obj (E.functor.obj x) ⊗ E.inverse.obj (E.functor.obj y) :=
      (δ (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm) X Y).homF
    let μF : E.inverse.obj (E.functor.obj x) ⊗ E.inverse.obj (E.functor.obj y) ⟶
        E.inverse.obj (E.functor.obj (x ⊗ y)) :=
      (μ (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm) X Y).homF
    change uinv (x ⊗ y) ≫ 𝟙 (x ⊗ y) = δF ≫ (uinv x ⊗ₘ uinv y) -- unfold oplax/monoidal coherence
    rw [Category.comp_id]
    have hμ : μF =
        μ E.inverse (E.functor.obj x) (E.functor.obj y) ≫ E.inverse.map (μ E.functor x y) := by
      -- Unfold quotient setoid equivalence relation.
      change (μ (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm) X Y).homF = _
      rw [Functor.LaxMonoidal.comp_μ, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_μ_homF,
        DrinfeldCenter.map_map_homF, DrinfeldCenter.map_μ_homF]
      rfl
    have huM : (uhom x ⊗ₘ uhom y) ≫ μF = uhom (x ⊗ y) := by
      rw [hμ, ← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc x y,
        ← E.inverse.map_comp, δ_μ, E.inverse.map_id, Category.comp_id]
    have hμδ : μF ≫ δF = 𝟙 _ := by
      have h := congrArg DrinfeldCenter.Hom.homF
        (μ_δ (DrinfeldCenter.map E ⋙ DrinfeldCenter.map E.symm) X Y)
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h
      exact h
    have hhi : ∀ z : T₁, uhom z ≫ uinv z = 𝟙 z := fun z => E.unitIso.hom_inv_id_app z
    rw [← cancel_epi (uhom (x ⊗ y)), hhi (x ⊗ y), ← huM, Category.assoc, reassoc_of% hμδ,
      tensorHom_comp_tensorHom, hhi x, hhi y, id_tensorHom_id]

end DrinfeldCenterMap

end Papers.arxiv_1809_09782
