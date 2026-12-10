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

public import Papers.arxiv_1809_09782.CompletionRigidity
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic

/-!
# `V`-Monoidal Categories, Closedness, and Drinfeld Center (Sections 6.1–6.2)

This file formalizes Sections 6.1–6.2 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`), along
with the Drinfeld center wrapper matching the paper's right-half-braiding convention:
- `DrinfeldCenter T`: wrapper around Mathlib's `Center T` carrying the reverse braiding
  `(β_ Y X).inv` corresponding to right half-braidings `e_{a, X} : a ⊗ X ≅ X ⊗ a`
  (`DrinfeldCenter.halfBraiding`), together with `DrinfeldCenter.forget`, `DrinfeldCenter.map`,
  and `NatTrans.IsOplaxMonoidal`.
- Definition 6.1 (`VMonoidalCategory`): weak `V`-monoidal category over a braided monoidal
  category `V`, and its induced `MonoidalCategory (ForgetEnrichment V C)` structure.
- Example 6.2 (`vhatVMonoidal`): self-enriched `V`-monoidal structure on `V̂` when `V` is braided
  monoidal closed, and strong monoidality of `vhatForgetEquiv V`.
- Definitions 6.3–6.4 (`VMonoidalFunctor`, `VMonoidalNatTrans`, `VMonoidalNatIso`,
  `VMonoidalEquivalence`): strong `V`-monoidal functors, `1_V`-graded monoidal `V`-natural
  transformations, and `V`-monoidal equivalences.
- Example 6.5 (`vTensorLeft`, `vTensorRight`), Definition 6.6 (`IsClosedVMonoidal`,
  `IsRightClosedVMonoidal`, `IsBiclosedVMonoidal`), Example 6.7 (`leftRigid_isClosedVMonoidal`,
  `rightRigid_isRightClosedVMonoidal`, `rigid_isBiclosedVMonoidal`), and Lemma 6.8
  (`closed_isOplaxTensored_iff`).
-/

namespace Papers.arxiv_1809_09782

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory EnrichedCategory
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal

universe uV vV uC uD uE uT vT uT₁ vT₁ uT₂ vT₂

/-! ### Oplax Monoidal Natural Transformations & Drinfeld Center Convention -/

section DrinfeldCenterSec

/-- A natural transformation `τ : F₁ ⟶ F₂` between oplax monoidal functors is oplax monoidal if it
commutes with `η` and `δ`. -/
class IsOplaxMonoidalNatTrans {C : Type uT₁} [Category.{vT₁} C] [MonoidalCategory C]
    {D : Type uT₂} [Category.{vT₂} D] [MonoidalCategory D]
    {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] (τ : F₁ ⟶ F₂) : Prop where
  unit : τ.app (𝟙_ C) ≫ η F₂ = η F₁
  tensor (X Y : C) : τ.app (X ⊗ Y) ≫ δ F₂ X Y = δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y)

attribute [reassoc (attr := simp)] IsOplaxMonoidalNatTrans.unit IsOplaxMonoidalNatTrans.tensor

instance isOplaxMonoidalNatTrans_id {C : Type uT₁} [Category.{vT₁} C] [MonoidalCategory C]
    {D : Type uT₂} [Category.{vT₂} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.OplaxMonoidal] : IsOplaxMonoidalNatTrans (𝟙 F) where
  unit := by simp
  tensor X Y := by simp

instance isOplaxMonoidalNatTrans_comp {C : Type uT₁} [Category.{vT₁} C] [MonoidalCategory C]
    {D : Type uT₂} [Category.{vT₂} D] [MonoidalCategory D]
    {F₁ F₂ F₃ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] [F₃.OplaxMonoidal]
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) [IsOplaxMonoidalNatTrans τ₁] [IsOplaxMonoidalNatTrans τ₂] :
    IsOplaxMonoidalNatTrans (τ₁ ≫ τ₂) where
  unit := by simp
  tensor X Y := by simp [tensorHom_comp_tensorHom]

instance isOplaxMonoidalNatTrans_inv {C : Type uT₁} [Category.{vT₁} C] [MonoidalCategory C]
    {D : Type uT₂} [Category.{vT₂} D] [MonoidalCategory D]
    {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal]
    (e : F₁ ≅ F₂) [IsOplaxMonoidalNatTrans e.hom] : IsOplaxMonoidalNatTrans e.inv where
  unit := by
    rw [← IsOplaxMonoidalNatTrans.unit (τ := e.hom), ← Category.assoc, e.inv_hom_id_app,
      Category.id_comp]
  tensor X Y := by
    rw [← cancel_epi (e.hom.app (X ⊗ Y)), e.hom_inv_id_app_assoc,
      IsOplaxMonoidalNatTrans.tensor_assoc, tensorHom_comp_tensorHom,
      e.hom_inv_id_app, e.hom_inv_id_app, tensorHom_id, id_whiskerRight, Category.comp_id]

/-- Wrapper around Mathlib's `Center T` carrying the reverse braiding `(β_ Y X).inv`, which
corresponds to right half-braidings `e_{a, X} := (X.2.β a).inv : a ⊗ X ≅ X ⊗ a` and braiding
`c_{X, Y} = e_{X, Y}` matching Morrison–Penneys–Plavnik's convention for `Z(T)`. -/
@[ext]
structure DrinfeldCenter (T : Type uT) [Category.{vT} T] [MonoidalCategory T] where
  /-- Underlying object in Mathlib's `Center T`. -/
  toCenter : Center T

namespace DrinfeldCenter

variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T]

/-- Morphisms in `DrinfeldCenter T` are morphisms in `Center T`. -/
@[ext]
structure Hom (X Y : DrinfeldCenter T) where
  /-- Underlying morphism in Mathlib's `Center T`. -/
  toCenterHom : X.toCenter ⟶ Y.toCenter

instance : Category (DrinfeldCenter T) where
  Hom := Hom
  id X := ⟨𝟙 X.toCenter⟩
  comp f g := ⟨f.toCenterHom ≫ g.toCenterHom⟩
  id_comp _ := by ext; exact Category.id_comp _
  comp_id _ := by ext; exact Category.comp_id _
  assoc _ _ _ := by ext; exact Category.assoc _ _ _

@[ext]
lemma hom_ext {X Y : DrinfeldCenter T} {f g : X ⟶ Y} (h : f.toCenterHom = g.toCenterHom) :
    f = g := by
  cases f; cases g; congr

@[simp] lemma id_toCenterHom (X : DrinfeldCenter T) :
    (𝟙 X : X ⟶ X).toCenterHom = 𝟙 X.toCenter := rfl

@[simp] lemma comp_toCenterHom {X Y Z : DrinfeldCenter T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toCenterHom = f.toCenterHom ≫ g.toCenterHom := rfl

/-- Construct an isomorphism in `DrinfeldCenter T` from a morphism whose underlying `T`-morphism
is an isomorphism. -/
@[expose, simps]
noncomputable def isoMk {X Y : DrinfeldCenter T} (f : X ⟶ Y) [IsIso f.toCenterHom.f] : X ≅ Y where
  hom := f
  inv := ⟨(Center.isoMk f.toCenterHom).inv⟩
  hom_inv_id := hom_ext (Center.isoMk f.toCenterHom).hom_inv_id
  inv_hom_id := hom_ext (Center.isoMk f.toCenterHom).inv_hom_id

/-- Construct a `DrinfeldCenter T` object from an object `X : T` and a right half-braiding
`e : ∀ a : T, a ⊗ X ≅ X ⊗ a`. -/
@[expose, simps]
def ofRightHalfBraiding (X : T) (e : ∀ a : T, a ⊗ X ≅ X ⊗ a)
    (he_mon : ∀ a b : T, (e (a ⊗ b)).hom =
      (α_ a b X).hom ≫ (a ◁ (e b).hom) ≫ (α_ a X b).inv ≫
        ((e a).hom ▷ b) ≫ (α_ X a b).hom)
    (he_nat : ∀ {a b : T} (f : a ⟶ b), (f ▷ X) ≫ (e b).hom = (e a).hom ≫ (X ◁ f)) :
    DrinfeldCenter T :=
  ⟨⟨X,
    { β := fun a => (e a).symm
      monoidal := fun a b => by
        dsimp only [Iso.symm_hom]
        apply (cancel_epi (e (a ⊗ b)).hom).mp
        rw [Iso.hom_inv_id, he_mon a b]
        have h1 : (e a).hom ▷ b ≫ (e a).inv ▷ b = 𝟙 _ := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
        have h2 : a ◁ (e b).hom ≫ a ◁ (e b).inv = 𝟙 _ := by
          rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
          reassoc_of% h1, reassoc_of% h2, Iso.hom_inv_id]
      naturality := fun f => by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (he_nat f).symm }⟩⟩

/-- The right half-braiding `e_{a, X} : a ⊗ X ≅ X ⊗ a` of an object `X : DrinfeldCenter T`. -/
@[expose] def halfBraiding (X : DrinfeldCenter T) (a : T) :
    a ⊗ X.toCenter.fst ≅ X.toCenter.fst ⊗ a :=
  (X.toCenter.snd.β a).symm

@[reassoc]
lemma halfBraiding_naturality (X : DrinfeldCenter T) {a b : T} (f : a ⟶ b) :
    (f ▷ X.toCenter.fst) ≫ (X.halfBraiding b).hom =
      (X.halfBraiding a).hom ≫ (X.toCenter.fst ◁ f) := by
  dsimp only [halfBraiding, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (X.toCenter.snd.naturality f).symm

@[reassoc]
lemma halfBraiding_monoidal (X : DrinfeldCenter T) (a b : T) :
    (X.halfBraiding (a ⊗ b)).hom =
      (α_ a b X.toCenter.fst).hom ≫ (a ◁ (X.halfBraiding b).hom) ≫
        (α_ a X.toCenter.fst b).inv ≫ ((X.halfBraiding a).hom ▷ b) ≫
        (α_ X.toCenter.fst a b).hom := by
  dsimp only [halfBraiding, Iso.symm_hom]
  apply (cancel_epi (X.toCenter.snd.β (a ⊗ b)).hom).mp
  rw [Iso.hom_inv_id, X.toCenter.snd.monoidal a b]
  have h1 : a ◁ (X.toCenter.snd.β b).hom ≫ a ◁ (X.toCenter.snd.β b).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have h2 : (X.toCenter.snd.β a).hom ▷ b ≫ (X.toCenter.snd.β a).inv ▷ b = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    reassoc_of% h1, reassoc_of% h2, Iso.inv_hom_id]

@[reassoc]
lemma hom_comm_halfBraiding {X Y : DrinfeldCenter T} (g : X ⟶ Y) (a : T) :
    (a ◁ g.toCenterHom.f) ≫ (Y.halfBraiding a).hom =
      (X.halfBraiding a).hom ≫ (g.toCenterHom.f ▷ a) := by
  dsimp only [halfBraiding, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (g.toCenterHom.comm a).symm

noncomputable instance : MonoidalCategory (DrinfeldCenter T) where
  tensorObj X Y := ⟨X.toCenter ⊗ Y.toCenter⟩
  whiskerLeft X _ _ f := ⟨X.toCenter ◁ f.toCenterHom⟩
  whiskerRight f Y := ⟨f.toCenterHom ▷ Y.toCenter⟩
  tensorHom f g := ⟨f.toCenterHom ⊗ₘ g.toCenterHom⟩
  tensorUnit := ⟨𝟙_ (Center T)⟩
  associator X Y Z :=
    { hom := ⟨(α_ X.toCenter Y.toCenter Z.toCenter).hom⟩
      inv := ⟨(α_ X.toCenter Y.toCenter Z.toCenter).inv⟩
      hom_inv_id := hom_ext (α_ X.toCenter Y.toCenter Z.toCenter).hom_inv_id
      inv_hom_id := hom_ext (α_ X.toCenter Y.toCenter Z.toCenter).inv_hom_id }
  leftUnitor X :=
    { hom := ⟨(λ_ X.toCenter).hom⟩
      inv := ⟨(λ_ X.toCenter).inv⟩
      hom_inv_id := hom_ext (λ_ X.toCenter).hom_inv_id
      inv_hom_id := hom_ext (λ_ X.toCenter).inv_hom_id }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.toCenter).hom⟩
      inv := ⟨(ρ_ X.toCenter).inv⟩
      hom_inv_id := hom_ext (ρ_ X.toCenter).hom_inv_id
      inv_hom_id := hom_ext (ρ_ X.toCenter).inv_hom_id }
  tensorHom_def _ _ := hom_ext (tensorHom_def _ _)
  id_tensorHom_id _ _ := hom_ext (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := hom_ext (whiskerLeft_id _ _)
  id_whiskerRight _ _ := hom_ext (id_whiskerRight _ _)
  associator_naturality _ _ _ := hom_ext (associator_naturality _ _ _)
  leftUnitor_naturality _ := hom_ext (leftUnitor_naturality _)
  rightUnitor_naturality _ := hom_ext (rightUnitor_naturality _)
  pentagon _ _ _ _ := hom_ext (pentagon _ _ _ _)
  triangle _ _ := hom_ext (triangle _ _)

/-- `DrinfeldCenter T` carries the reverse braiding of `Center T`, so `(β_ X Y).hom` is the right
half-braiding `e_{X, Y} = Y.halfBraiding X.toCenter.1`. -/
noncomputable instance : BraidedCategory (DrinfeldCenter T) where
  braiding X Y :=
    { hom := ⟨(β_ Y.toCenter X.toCenter).inv⟩
      inv := ⟨(β_ Y.toCenter X.toCenter).hom⟩
      hom_inv_id := hom_ext (β_ Y.toCenter X.toCenter).inv_hom_id
      inv_hom_id := hom_ext (β_ Y.toCenter X.toCenter).hom_inv_id }
  braiding_naturality_right X _ _ f :=
    hom_ext (BraidedCategory.braiding_inv_naturality_right X.toCenter f.toCenterHom)
  braiding_naturality_left f Z :=
    hom_ext (BraidedCategory.braiding_inv_naturality_left f.toCenterHom Z.toCenter)
  hexagon_forward X Y Z := hom_ext (by
    -- Unfold `DrinfeldCenter` associator and braiding to underlying `Center T` morphisms.
    change (α_ X.toCenter Y.toCenter Z.toCenter).hom ≫
        (β_ (Y.toCenter ⊗ Z.toCenter) X.toCenter).inv ≫
        (α_ Y.toCenter Z.toCenter X.toCenter).hom =
      ((β_ Y.toCenter X.toCenter).inv ▷ Z.toCenter) ≫
        (α_ Y.toCenter X.toCenter Z.toCenter).hom ≫
        (Y.toCenter ◁ (β_ Z.toCenter X.toCenter).inv)
    rw [BraidedCategory.braiding_tensor_left_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id])
  hexagon_reverse X Y Z := hom_ext (by
    -- Unfold `DrinfeldCenter` associator and braiding to underlying `Center T` morphisms.
    change (α_ X.toCenter Y.toCenter Z.toCenter).inv ≫
        (β_ Z.toCenter (X.toCenter ⊗ Y.toCenter)).inv ≫
        (α_ Z.toCenter X.toCenter Y.toCenter).inv =
      (X.toCenter ◁ (β_ Z.toCenter Y.toCenter).inv) ≫
        (α_ X.toCenter Z.toCenter Y.toCenter).inv ≫
        ((β_ Z.toCenter X.toCenter).inv ▷ Y.toCenter)
    rw [BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id])

@[simp] lemma tensorObj_toCenter (X Y : DrinfeldCenter T) :
    (X ⊗ Y).toCenter = X.toCenter ⊗ Y.toCenter := rfl
@[simp] lemma tensorUnit_toCenter : (𝟙_ (DrinfeldCenter T)).toCenter = 𝟙_ (Center T) := rfl
@[simp] lemma whiskerLeft_toCenterHom (X : DrinfeldCenter T) {Y₁ Y₂ : DrinfeldCenter T}
    (f : Y₁ ⟶ Y₂) : (X ◁ f).toCenterHom = X.toCenter ◁ f.toCenterHom := rfl
@[simp] lemma whiskerRight_toCenterHom {X₁ X₂ : DrinfeldCenter T} (f : X₁ ⟶ X₂)
    (Y : DrinfeldCenter T) : (f ▷ Y).toCenterHom = f.toCenterHom ▷ Y.toCenter := rfl
@[simp] lemma associator_hom_toCenterHom (X Y Z : DrinfeldCenter T) :
    (α_ X Y Z).hom.toCenterHom = (α_ X.toCenter Y.toCenter Z.toCenter).hom := rfl
@[simp] lemma leftUnitor_hom_toCenterHom (X : DrinfeldCenter T) :
    (λ_ X).hom.toCenterHom = (λ_ X.toCenter).hom := rfl
@[simp] lemma rightUnitor_hom_toCenterHom (X : DrinfeldCenter T) :
    (ρ_ X).hom.toCenterHom = (ρ_ X.toCenter).hom := rfl

@[simp] lemma braiding_hom_f (X Y : DrinfeldCenter T) :
    (β_ X Y).hom.toCenterHom.f = (Y.halfBraiding X.toCenter.fst).hom := by
  -- Unfold `DrinfeldCenter` braiding and `halfBraiding` to `Center.braiding`.
  change (Center.braiding Y.toCenter X.toCenter).inv.f = (Y.toCenter.snd.β X.toCenter.fst).inv
  simp [Center.braiding]

variable (T) in
/-- The strict-monoidal forgetful functor `Z(T) ⥤ T`. -/
@[expose, simps]
def forget : DrinfeldCenter T ⥤ T where
  obj X := X.toCenter.fst
  map f := f.toCenterHom.f

noncomputable instance : (forget T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := 𝟙 (𝟙_ T), inv := 𝟙 (𝟙_ T)
          hom_inv_id := Category.id_comp _, inv_hom_id := Category.id_comp _ }
      μIso := fun X Y =>
        { hom := 𝟙 (X.toCenter.fst ⊗ Y.toCenter.fst), inv := 𝟙 (X.toCenter.fst ⊗ Y.toCenter.fst)
          hom_inv_id := Category.id_comp _, inv_hom_id := Category.id_comp _ }
      μIso_hom_natural_left := fun _ _ => by dsimp [forget]; simp
      μIso_hom_natural_right := fun _ _ => by dsimp [forget]; simp
      associativity := fun _ _ _ => by dsimp [forget]; simp
      left_unitality := fun X => by
        -- Unfold `forget` and `CoreMonoidal` identity unit/tensorators.
        change (λ_ X.toCenter.fst).hom =
          𝟙 (𝟙_ T) ▷ X.toCenter.fst ≫ 𝟙 (𝟙_ T ⊗ X.toCenter.fst) ≫ (λ_ X.toCenter.fst).hom
        rw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun X => by
        -- Unfold `forget` and `CoreMonoidal` identity unit/tensorators.
        change (ρ_ X.toCenter.fst).hom =
          X.toCenter.fst ◁ 𝟙 (𝟙_ T) ≫ 𝟙 (X.toCenter.fst ⊗ 𝟙_ T) ≫ (ρ_ X.toCenter.fst).hom
        rw [whiskerLeft_id, Category.id_comp, Category.id_comp] }

@[simp] lemma forget_ε : ε (forget T) = 𝟙 _ := rfl
@[simp] lemma forget_η : η (forget T) = 𝟙 _ := rfl
@[simp] lemma forget_μ (X Y : DrinfeldCenter T) : μ (forget T) X Y = 𝟙 _ := rfl
@[simp] lemma forget_δ (X Y : DrinfeldCenter T) : δ (forget T) X Y = 𝟙 _ := rfl

end DrinfeldCenter

end DrinfeldCenterSec

/-! ### Section 6.1: `V`-Monoidal Categories, Functors, and Equivalences -/

section VMonoidalDef

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

/-- Definition 6.1 (weak form): A `V`-monoidal category over a braided monoidal category `V` is a
`V`-category `C` equipped with a unit object `1_C`, a tensor product on objects and hom-objects
satisfying unit preservation and the braided interchange law (`eq:BraidedInterchance`), and
`V`-natural associator and left/right unitor isomorphisms in `C^V` satisfying the pentagon and
triangle identities. -/
class VMonoidalCategory (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [BraidedCategory V] (C : Type uC) [EnrichedCategory V C] where
  /-- Distinguished unit object `1_C`. -/
  vUnit : C
  /-- Tensor product on objects `a ⊗ b`. -/
  vTensorObj : C → C → C
  /-- Tensor product on hom-objects `(- ⊗_C -) : C(a → b) ⊗ C(c → d) ⟶ C(a ⊗ c → b ⊗ d)`. -/
  vTensorHom (a b c d : C) :
    (a ⟶[V] b) ⊗ (c ⟶[V] d) ⟶ (vTensorObj a c ⟶[V] vTensorObj b d)
  /-- Unit preservation `(j_a ⊗ j_b) ≫ (- ⊗_C -) = j_{ab}`. -/
  vTensorHom_id (a b : C) :
    (λ_ (𝟙_ V)).inv ≫ (eId V a ⊗ₘ eId V b) ≫ vTensorHom a a b b = eId V (vTensorObj a b)
  /-- Braided interchange law (`eq:BraidedInterchance`). -/
  vTensorHom_comp (a b c d e f : C) :
    (vTensorHom a b d e ⊗ₘ vTensorHom b c e f) ≫
      eComp V (vTensorObj a d) (vTensorObj b e) (vTensorObj c f) =
    (α_ (a ⟶[V] b) (d ⟶[V] e) ((b ⟶[V] c) ⊗ (e ⟶[V] f))).hom ≫
      ((a ⟶[V] b) ◁ ((α_ (d ⟶[V] e) (b ⟶[V] c) (e ⟶[V] f)).inv ≫
        ((β_ (d ⟶[V] e) (b ⟶[V] c)).hom ▷ (e ⟶[V] f)) ≫
        (α_ (b ⟶[V] c) (d ⟶[V] e) (e ⟶[V] f)).hom)) ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) ((d ⟶[V] e) ⊗ (e ⟶[V] f))).inv ≫
      (eComp V a b c ⊗ₘ eComp V d e f) ≫ vTensorHom a c d f
  /-- Associator isomorphism `(a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)` in `C^V`. -/
  vAssociator (a b c : C) :
    ForgetEnrichment.of V (vTensorObj (vTensorObj a b) c) ≅
      ForgetEnrichment.of V (vTensorObj a (vTensorObj b c))
  /-- Left unitor isomorphism `1_C ⊗ a ≅ a` in `C^V`. -/
  vLeftUnitor (a : C) :
    ForgetEnrichment.of V (vTensorObj vUnit a) ≅ ForgetEnrichment.of V a
  /-- Right unitor isomorphism `a ⊗ 1_C ≅ a` in `C^V`. -/
  vRightUnitor (a : C) :
    ForgetEnrichment.of V (vTensorObj a vUnit) ≅ ForgetEnrichment.of V a
  /-- `V`-naturality of the associator. -/
  vAssociator_naturality (a₁ b₁ c₁ a₂ b₂ c₂ : C) :
    (vTensorHom a₁ a₂ b₁ b₂ ▷ (c₁ ⟶[V] c₂)) ≫
      vTensorHom (vTensorObj a₁ b₁) (vTensorObj a₂ b₂) c₁ c₂ ≫
      ePostComp (V := V) (vTensorObj (vTensorObj a₁ b₁) c₁)
        (ForgetEnrichment.homTo V (vAssociator a₂ b₂ c₂).hom) =
    (α_ (a₁ ⟶[V] a₂) (b₁ ⟶[V] b₂) (c₁ ⟶[V] c₂)).hom ≫
      ((a₁ ⟶[V] a₂) ◁ vTensorHom b₁ b₂ c₁ c₂) ≫
      vTensorHom a₁ a₂ (vTensorObj b₁ c₁) (vTensorObj b₂ c₂) ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (vAssociator a₁ b₁ c₁).hom)
        (vTensorObj a₂ (vTensorObj b₂ c₂))
  /-- `V`-naturality of the left unitor. -/
  vLeftUnitor_naturality (a b : C) :
    (λ_ (a ⟶[V] b)).inv ≫ (eId V vUnit ▷ (a ⟶[V] b)) ≫ vTensorHom vUnit vUnit a b ≫
      ePostComp (V := V) (vTensorObj vUnit a) (ForgetEnrichment.homTo V (vLeftUnitor b).hom) =
    ePreComp (V := V) (ForgetEnrichment.homTo V (vLeftUnitor a).hom) b
  /-- `V`-naturality of the right unitor. -/
  vRightUnitor_naturality (a b : C) :
    (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V vUnit) ≫ vTensorHom a b vUnit vUnit ≫
      ePostComp (V := V) (vTensorObj a vUnit) (ForgetEnrichment.homTo V (vRightUnitor b).hom) =
    ePreComp (V := V) (ForgetEnrichment.homTo V (vRightUnitor a).hom) b
  /-- Pentagon identity in `C^V`. -/
  vPentagon (a b c d : C) :
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (vAssociator a b c).hom ⊗ₘ eId V d) ≫
        vTensorHom (vTensorObj (vTensorObj a b) c) (vTensorObj a (vTensorObj b c)) d d) :
        ForgetEnrichment.of V (vTensorObj (vTensorObj (vTensorObj a b) c) d) ⟶
          ForgetEnrichment.of V (vTensorObj (vTensorObj a (vTensorObj b c)) d)) ≫
      (vAssociator a (vTensorObj b c) d).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V a ⊗ₘ ForgetEnrichment.homTo V (vAssociator b c d).hom) ≫
        vTensorHom a a (vTensorObj (vTensorObj b c) d) (vTensorObj b (vTensorObj c d))) :
        ForgetEnrichment.of V (vTensorObj a (vTensorObj (vTensorObj b c) d)) ⟶
          ForgetEnrichment.of V (vTensorObj a (vTensorObj b (vTensorObj c d)))) =
    (vAssociator (vTensorObj a b) c d).hom ≫ (vAssociator a b (vTensorObj c d)).hom
  /-- Triangle identity in `C^V`. -/
  vTriangle (a b : C) :
    (vAssociator a vUnit b).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V a ⊗ₘ ForgetEnrichment.homTo V (vLeftUnitor b).hom) ≫
        vTensorHom a a (vTensorObj vUnit b) b) :
        ForgetEnrichment.of V (vTensorObj a (vTensorObj vUnit b)) ⟶
          ForgetEnrichment.of V (vTensorObj a b)) =
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V (vRightUnitor a).hom ⊗ₘ eId V b) ≫
      vTensorHom (vTensorObj a vUnit) a b b) :
      ForgetEnrichment.of V (vTensorObj (vTensorObj a vUnit) b) ⟶
        ForgetEnrichment.of V (vTensorObj a b))

open VMonoidalCategory

omit [BraidedCategory V] in
private lemma vHomTo_injective {C : Type uC} [EnrichedCategory V C]
    {a b : ForgetEnrichment V C} {f g : a ⟶ b}
    (h : ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g) : f = g := by
  rw [← ForgetEnrichment.homOf_homTo V f, ← ForgetEnrichment.homOf_homTo V g, h]

/-- Helper: underlying tensor product of morphisms in `ForgetEnrichment V C`. -/
@[expose] def vForgetTensorHom {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
    {a b c d : ForgetEnrichment V C} (f : a ⟶ b) (g : c ⟶ d) :
    ForgetEnrichment.of V
        (vTensorObj (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V c)) ⟶
      ForgetEnrichment.of V
        (vTensorObj (V := V) (ForgetEnrichment.to V b) (ForgetEnrichment.to V d)) :=
  ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
    (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
    vTensorHom (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
      (ForgetEnrichment.to V c) (ForgetEnrichment.to V d))

lemma vForgetTensorHom_comp {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
    {a b c d e f : ForgetEnrichment V C}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ f) :
    vForgetTensorHom (V := V) (f₁ ≫ f₂) (g₁ ≫ g₂) =
      vForgetTensorHom (V := V) f₁ g₁ ≫ vForgetTensorHom (V := V) f₂ g₂ := by
  apply vHomTo_injective (V := V)
  dsimp only [vForgetTensorHom]
  simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, Category.assoc]
  let a' := ForgetEnrichment.to V a
  let b' := ForgetEnrichment.to V b
  let c' := ForgetEnrichment.to V c
  let d' := ForgetEnrichment.to V d
  let e' := ForgetEnrichment.to V e
  let f' := ForgetEnrichment.to V f
  let u₁ : 𝟙_ V ⟶ (a' ⟶[V] b') := ForgetEnrichment.homTo V f₁
  let u₂ : 𝟙_ V ⟶ (b' ⟶[V] c') := ForgetEnrichment.homTo V f₂
  let v₁ : 𝟙_ V ⟶ (d' ⟶[V] e') := ForgetEnrichment.homTo V g₁
  let v₂ : 𝟙_ V ⟶ (e' ⟶[V] f') := ForgetEnrichment.homTo V g₂
  -- Rewrite via `let`-abbreviations for the underlying hom-objects and `homTo` morphisms.
  change (λ_ (𝟙_ V)).inv ≫
      (((λ_ (𝟙_ V)).inv ≫ (u₁ ⊗ₘ u₂) ≫ eComp V a' b' c') ⊗ₘ
        ((λ_ (𝟙_ V)).inv ≫ (v₁ ⊗ₘ v₂) ≫ eComp V d' e' f')) ≫ vTensorHom a' c' d' f' =
    (λ_ (𝟙_ V)).inv ≫
      (((λ_ (𝟙_ V)).inv ≫ (u₁ ⊗ₘ v₁) ≫ vTensorHom a' b' d' e') ⊗ₘ
        ((λ_ (𝟙_ V)).inv ≫ (u₂ ⊗ₘ v₂) ≫ vTensorHom b' c' e' f')) ≫
      eComp V (vTensorObj V a' d') (vTensorObj V b' e') (vTensorObj V c' f')
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    vTensorHom_comp (V := V) a' b' c' d' e' f']
  have hmid : ((u₁ ⊗ₘ v₁) ⊗ₘ (u₂ ⊗ₘ v₂)) ≫
        (α_ (a' ⟶[V] b') (d' ⟶[V] e') ((b' ⟶[V] c') ⊗ (e' ⟶[V] f'))).hom ≫
        ((a' ⟶[V] b') ◁ ((α_ (d' ⟶[V] e') (b' ⟶[V] c') (e' ⟶[V] f')).inv ≫
          ((β_ (d' ⟶[V] e') (b' ⟶[V] c')).hom ▷ (e' ⟶[V] f')) ≫
          (α_ (b' ⟶[V] c') (d' ⟶[V] e') (e' ⟶[V] f')).hom)) ≫
        (α_ (a' ⟶[V] b') (b' ⟶[V] c') ((d' ⟶[V] e') ⊗ (e' ⟶[V] f'))).inv =
      (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).hom ≫
        ((𝟙_ V) ◁ ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫
          ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ 𝟙_ V) ≫ (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).inv ≫
        ((u₁ ⊗ₘ u₂) ⊗ₘ (v₁ ⊗ₘ v₂)) := by
    have hinner : (v₁ ⊗ₘ (u₂ ⊗ₘ v₂)) ≫
          (α_ (d' ⟶[V] e') (b' ⟶[V] c') (e' ⟶[V] f')).inv ≫
          ((β_ (d' ⟶[V] e') (b' ⟶[V] c')).hom ▷ (e' ⟶[V] f')) ≫
          (α_ (b' ⟶[V] c') (d' ⟶[V] e') (e' ⟶[V] f')).hom =
        (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫
          ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ 𝟙_ V) ≫
          (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ (u₂ ⊗ₘ (v₁ ⊗ₘ v₂)) := by
      rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, braiding_naturality, ← Category.id_comp v₂,
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id, associator_naturality, Category.id_comp]
    rw [associator_naturality_assoc, tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc,
      hinner, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← Category.assoc (u₁ ▷ _), ← tensorHom_def, associator_inv_naturality]
    simp only [whiskerLeft_comp, Category.assoc]
  have hunit : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
        (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).hom ≫
        ((𝟙_ V) ◁ ((α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).inv ≫
          ((β_ (𝟙_ V) (𝟙_ V)).hom ▷ 𝟙_ V) ≫ (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V ⊗ 𝟙_ V)).inv =
      (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
    have hβ : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by
      calc (β_ (𝟙_ V) (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv := by
            rw [braiding_tensorUnit_left]
        _ = 𝟙 (𝟙_ V ⊗ 𝟙_ V) := by monoidal
    rw [hβ, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hmid, reassoc_of% hunit]

/-- Underlying `MonoidalCategory` structure on `C^V = ForgetEnrichment V C` induced by a
`V`-monoidal category structure on `C` (Section 6.1). -/
instance vMonoidalForgetMonoidal {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C] :
    MonoidalCategory (ForgetEnrichment V C) where
  tensorObj a b :=
    ForgetEnrichment.of V (vTensorObj (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b))
  whiskerLeft a _ _ f := vForgetTensorHom (V := V) (𝟙 a) f
  whiskerRight f b := vForgetTensorHom (V := V) f (𝟙 b)
  tensorHom f g := vForgetTensorHom (V := V) f g
  tensorUnit := ForgetEnrichment.of V (vUnit (V := V) (C := C))
  associator a b c :=
    vAssociator (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
      (ForgetEnrichment.to V c)
  leftUnitor a := vLeftUnitor (V := V) (ForgetEnrichment.to V a)
  rightUnitor a := vRightUnitor (V := V) (ForgetEnrichment.to V a)
  tensorHom_def f g := by
    rw [← vForgetTensorHom_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id a b := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id,
      ForgetEnrichment.homTo_id]
    exact vTensorHom_id (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (vForgetTensorHom_comp f₁ g₁ f₂ g₂).symm
  whiskerLeft_id a b := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id,
      ForgetEnrichment.homTo_id]
    exact vTensorHom_id (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
  id_whiskerRight a b := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id,
      ForgetEnrichment.homTo_id]
    exact vTensorHom_id (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf]
    let a₁ := ForgetEnrichment.to V X₁; let b₁ := ForgetEnrichment.to V X₂
    let c₁ := ForgetEnrichment.to V X₃; let a₂ := ForgetEnrichment.to V Y₁
    let b₂ := ForgetEnrichment.to V Y₂; let c₂ := ForgetEnrichment.to V Y₃
    let g₁ : 𝟙_ V ⟶ (a₁ ⟶[V] a₂) := ForgetEnrichment.homTo V f₁
    let g₂ : 𝟙_ V ⟶ (b₁ ⟶[V] b₂) := ForgetEnrichment.homTo V f₂
    let g₃ : 𝟙_ V ⟶ (c₁ ⟶[V] c₂) := ForgetEnrichment.homTo V f₃
    let α₁ : 𝟙_ V ⟶ (vTensorObj V (vTensorObj V a₁ b₁) c₁ ⟶[V]
        vTensorObj V a₁ (vTensorObj V b₁ c₁)) :=
      ForgetEnrichment.homTo V (vAssociator (V := V) a₁ b₁ c₁).hom
    let α₂ : 𝟙_ V ⟶ (vTensorObj V (vTensorObj V a₂ b₂) c₂ ⟶[V]
        vTensorObj V a₂ (vTensorObj V b₂ c₂)) :=
      ForgetEnrichment.homTo V (vAssociator (V := V) a₂ b₂ c₂).hom
    have h := congrArg (fun k =>
      (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ 𝟙_ V) ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ g₃) ≫ k)
      (vAssociator_naturality (V := V) a₁ b₁ c₁ a₂ b₂ c₂)
    dsimp only [ePostComp, ePreComp] at h
    have h1 : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ 𝟙_ V) ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ g₃) ≫
          (vTensorHom a₁ a₂ b₁ b₂ ▷ (c₁ ⟶[V] c₂)) ≫
          vTensorHom (vTensorObj V a₁ b₁) (vTensorObj V a₂ b₂) c₁ c₂ ≫
          (ρ_ _).inv ≫ (_ ◁ α₂) ≫
          eComp V (vTensorObj V (vTensorObj V a₁ b₁) c₁)
            (vTensorObj V (vTensorObj V a₂ b₂) c₂) (vTensorObj V a₂ (vTensorObj V b₂ c₂)) =
        ((λ_ (𝟙_ V)).inv ≫
          (((λ_ (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (g₁ ⊗ₘ g₂) ≫ vTensorHom a₁ a₂ b₁ b₂) ⊗ₘ g₃) ≫
            vTensorHom (vTensorObj V a₁ b₁) (vTensorObj V a₂ b₂) c₁ c₂) ⊗ₘ α₂)) ≫
          eComp V (vTensorObj V (vTensorObj V a₁ b₁) c₁)
            (vTensorObj V (vTensorObj V a₂ b₂) c₂) (vTensorObj V a₂ (vTensorObj V b₂ c₂)) := by
      rw [← tensorHom_id (vTensorHom a₁ a₂ b₁ b₂), tensorHom_comp_tensorHom_assoc, Category.comp_id,
        ← tensorHom_id (λ_ (𝟙_ V)).inv, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        ← Category.assoc (((λ_ (𝟙_ V)).inv ≫ (g₁ ⊗ₘ g₂) ≫ vTensorHom a₁ a₂ b₁ b₂) ⊗ₘ g₃),
        ← Category.assoc (λ_ (𝟙_ V)).inv, rightUnitor_inv_naturality_assoc,
        ← Category.assoc (_ ▷ 𝟙_ V), ← tensorHom_def]
      have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
      rw [hlr, Category.assoc]
    have h2 : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ 𝟙_ V) ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ g₃) ≫
          (α_ (a₁ ⟶[V] a₂) (b₁ ⟶[V] b₂) (c₁ ⟶[V] c₂)).hom ≫
          ((a₁ ⟶[V] a₂) ◁ vTensorHom b₁ b₂ c₁ c₂) ≫
          vTensorHom a₁ a₂ (vTensorObj V b₁ c₁) (vTensorObj V b₂ c₂) ≫
          (λ_ _).inv ≫ (α₁ ▷ _) ≫
          eComp V (vTensorObj V (vTensorObj V a₁ b₁) c₁)
            (vTensorObj V a₁ (vTensorObj V b₁ c₁)) (vTensorObj V a₂ (vTensorObj V b₂ c₂)) =
        ((λ_ (𝟙_ V)).inv ≫
          (α₁ ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (g₁ ⊗ₘ
            ((λ_ (𝟙_ V)).inv ≫ (g₂ ⊗ₘ g₃) ≫ vTensorHom b₁ b₂ c₁ c₂)) ≫
            vTensorHom a₁ a₂ (vTensorObj V b₁ c₁) (vTensorObj V b₂ c₂)))) ≫
          eComp V (vTensorObj V (vTensorObj V a₁ b₁) c₁)
            (vTensorObj V a₁ (vTensorObj V b₁ c₁)) (vTensorObj V a₂ (vTensorObj V b₂ c₂)) := by
      rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
      have hu : (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ 𝟙_ V) ≫ (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom =
          (λ_ (𝟙_ V)).inv ≫ (𝟙_ V ◁ (λ_ (𝟙_ V)).inv) := by monoidal
      rw [reassoc_of% hu, ← id_tensorHom (𝟙_ V), tensorHom_comp_tensorHom_assoc,
        Category.id_comp,
        ← Category.assoc (g₁ ⊗ₘ ((λ_ (𝟙_ V)).inv ≫ (g₂ ⊗ₘ g₃) ≫ vTensorHom b₁ b₂ c₁ c₂)),
        ← Category.assoc (λ_ (𝟙_ V)).inv, leftUnitor_inv_naturality_assoc,
        ← Category.assoc (𝟙_ V ◁ _), ← tensorHom_def', Category.assoc]
    exact h1.symm.trans (h.trans h2)
  leftUnitor_naturality {X Y} f := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]
    let a := ForgetEnrichment.to V X; let b := ForgetEnrichment.to V Y
    let g : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
    let lu_a : 𝟙_ V ⟶ (vTensorObj V (vUnit V) a ⟶[V] a) :=
      ForgetEnrichment.homTo V (vLeftUnitor (V := V) a).hom
    let lu_b : 𝟙_ V ⟶ (vTensorObj V (vUnit V) b ⟶[V] b) :=
      ForgetEnrichment.homTo V (vLeftUnitor (V := V) b).hom
    have h := congrArg (g ≫ ·) (vLeftUnitor_naturality (V := V) a b)
    dsimp only [ePostComp, ePreComp] at h
    have hL : g ≫ (λ_ (a ⟶[V] b)).inv ≫ (eId V (vUnit V) ▷ (a ⟶[V] b)) ≫
          vTensorHom (vUnit V) (vUnit V) a b ≫ (ρ_ _).inv ≫ (_ ◁ lu_b) ≫
          eComp V (vTensorObj V (vUnit V) a) (vTensorObj V (vUnit V) b) b =
        ((λ_ (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (eId V (vUnit V) ⊗ₘ g) ≫
            vTensorHom (vUnit V) (vUnit V) a b) ⊗ₘ lu_b)) ≫
          eComp V (vTensorObj V (vUnit V) a) (vTensorObj V (vUnit V) b) b := by
      rw [leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ V ◁ g), ← tensorHom_def',
        ← Category.assoc (_ ⊗ₘ _), ← Category.assoc (λ_ (𝟙_ V)).inv,
        rightUnitor_inv_naturality_assoc, ← Category.assoc (_ ▷ 𝟙_ V), ← tensorHom_def]
      have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
      rw [hlr, Category.assoc]
    have hR : g ≫ (λ_ (a ⟶[V] b)).inv ≫ (lu_a ▷ (a ⟶[V] b)) ≫
          eComp V (vTensorObj V (vUnit V) a) a b =
        ((λ_ (𝟙_ V)).inv ≫ (lu_a ⊗ₘ g)) ≫ eComp V (vTensorObj V (vUnit V) a) a b := by
      rw [leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ V ◁ g), ← tensorHom_def',
        Category.assoc]
    exact hL.symm.trans (h.trans hR)
  rightUnitor_naturality {X Y} f := by
    apply vHomTo_injective (V := V)
    dsimp only [vForgetTensorHom]
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]
    let a := ForgetEnrichment.to V X; let b := ForgetEnrichment.to V Y
    let g : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
    let ru_a : 𝟙_ V ⟶ (vTensorObj V a (vUnit V) ⟶[V] a) :=
      ForgetEnrichment.homTo V (vRightUnitor (V := V) a).hom
    let ru_b : 𝟙_ V ⟶ (vTensorObj V b (vUnit V) ⟶[V] b) :=
      ForgetEnrichment.homTo V (vRightUnitor (V := V) b).hom
    have h := congrArg (g ≫ ·) (vRightUnitor_naturality (V := V) a b)
    dsimp only [ePostComp, ePreComp] at h
    have hL : g ≫ (ρ_ (a ⟶[V] b)).inv ≫ ((a ⟶[V] b) ◁ eId V (vUnit V)) ≫
          vTensorHom a b (vUnit V) (vUnit V) ≫ (ρ_ _).inv ≫ (_ ◁ ru_b) ≫
          eComp V (vTensorObj V a (vUnit V)) (vTensorObj V b (vUnit V)) b =
        ((λ_ (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ eId V (vUnit V)) ≫
            vTensorHom a b (vUnit V) (vUnit V)) ⊗ₘ ru_b)) ≫
          eComp V (vTensorObj V a (vUnit V)) (vTensorObj V b (vUnit V)) b := by
      rw [rightUnitor_inv_naturality_assoc, ← Category.assoc (g ▷ 𝟙_ V), ← tensorHom_def]
      have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
      rw [hlr, ← Category.assoc (_ ⊗ₘ _), ← Category.assoc (λ_ (𝟙_ V)).inv,
        rightUnitor_inv_naturality_assoc, ← Category.assoc (_ ▷ 𝟙_ V), ← tensorHom_def, hlr,
        Category.assoc]
    have hR : g ≫ (λ_ (a ⟶[V] b)).inv ≫ (ru_a ▷ (a ⟶[V] b)) ≫
          eComp V (vTensorObj V a (vUnit V)) a b =
        ((λ_ (𝟙_ V)).inv ≫ (ru_a ⊗ₘ g)) ≫ eComp V (vTensorObj V a (vUnit V)) a b := by
      rw [leftUnitor_inv_naturality_assoc, ← Category.assoc (𝟙_ V ◁ g), ← tensorHom_def',
        Category.assoc]
    exact hL.symm.trans (h.trans hR)
  pentagon a b c d := by
    have hp := vPentagon (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
      (ForgetEnrichment.to V c) (ForgetEnrichment.to V d)
    have h1 : ∀ x : ForgetEnrichment V C, ForgetEnrichment.homTo V (𝟙 x) =
        eId V (ForgetEnrichment.to V x) := fun x => ForgetEnrichment.homTo_id V x
    -- Unfold `MonoidalCategory` whiskering and associators in `ForgetEnrichment V C`.
    change vForgetTensorHom (vAssociator _ _ _).hom (𝟙 d) ≫ (vAssociator _ _ _).hom ≫
        vForgetTensorHom (𝟙 a) (vAssociator _ _ _).hom =
      (vAssociator _ _ _).hom ≫ (vAssociator _ _ _).hom
    dsimp only [vForgetTensorHom]
    rw [h1 d, h1 a]
    exact hp
  triangle a b := by
    have ht := vTriangle (V := V) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
    have h1 : ∀ x : ForgetEnrichment V C, ForgetEnrichment.homTo V (𝟙 x) =
        eId V (ForgetEnrichment.to V x) := fun x => ForgetEnrichment.homTo_id V x
    -- Unfold `MonoidalCategory` whiskering, associator, and unitors in `ForgetEnrichment V C`.
    change (vAssociator _ _ _).hom ≫ vForgetTensorHom (𝟙 a) (vLeftUnitor _).hom =
      vForgetTensorHom (vRightUnitor _).hom (𝟙 b)
    dsimp only [vForgetTensorHom]
    rw [h1 a, h1 b]
    exact ht

/-- `ForgetEnrichment.homTo` of a tensor product of morphisms in `C^V`. -/
lemma forgetEnrichment_homTo_tensorHom {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
    {a b c d : ForgetEnrichment V C} (f : a ⟶ b) (g : c ⟶ d) :
    ForgetEnrichment.homTo V (f ⊗ₘ g) =
      (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
        vTensorHom (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
          (ForgetEnrichment.to V c) (ForgetEnrichment.to V d) :=
  ForgetEnrichment.homTo_homOf V _

/-- `ForgetEnrichment.homTo` of a left whiskering in `C^V`. -/
lemma forgetEnrichment_homTo_whiskerLeft {C : Type uC} [EnrichedCategory V C]
    [VMonoidalCategory V C] (a : ForgetEnrichment V C) {b c : ForgetEnrichment V C} (f : b ⟶ c) :
    ForgetEnrichment.homTo V (a ◁ f) =
      (λ_ (𝟙_ V)).inv ≫ (eId V (ForgetEnrichment.to V a) ⊗ₘ ForgetEnrichment.homTo V f) ≫
        vTensorHom (ForgetEnrichment.to V a) (ForgetEnrichment.to V a)
          (ForgetEnrichment.to V b) (ForgetEnrichment.to V c) := by
      -- Unfold `a ◁ f` in `vMonoidalForgetMonoidal` to `vForgetTensorHom (𝟙 a) f`.
      change ForgetEnrichment.homTo V (vForgetTensorHom (V := V) (𝟙 a) f) = _
      dsimp only [vForgetTensorHom]
      rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]

/-- `ForgetEnrichment.homTo` of a right whiskering in `C^V`. -/
lemma forgetEnrichment_homTo_whiskerRight {C : Type uC} [EnrichedCategory V C]
    [VMonoidalCategory V C] {a b : ForgetEnrichment V C} (f : a ⟶ b) (c : ForgetEnrichment V C) :
    ForgetEnrichment.homTo V (f ▷ c) =
      (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ eId V (ForgetEnrichment.to V c)) ≫
        vTensorHom (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
          (ForgetEnrichment.to V c) (ForgetEnrichment.to V c) := by
  -- Unfold `f ▷ c` in `vMonoidalForgetMonoidal` to `vForgetTensorHom f (𝟙 c)`.
  change ForgetEnrichment.homTo V (vForgetTensorHom (V := V) f (𝟙 c)) = _
  dsimp only [vForgetTensorHom]
  rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]

/-! ### Example 6.2: Self-Enriched `V`-Monoidal Category `V̂` -/

section VHatVMonoidal

variable [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Tensor product morphism on hom-objects of `V̂` (Example 6.2):
`[u, v] ⊗ [w, x] ⟶ [u ⊗ w, v ⊗ x]` is the curried mate of
`(u ◁ β_{w, [u, v]}) ▷ [w, x]` followed by `ev_{u→v} ⊗ ev_{w→x}`. -/
@[expose] noncomputable def vhatTensorHom (u v w x : V) :
    (ihom u).obj v ⊗ (ihom w).obj x ⟶ (ihom (u ⊗ w)).obj (v ⊗ x) :=
  curry ((α_ (u ⊗ w) ((ihom u).obj v) ((ihom w).obj x)).inv ≫
    (((α_ u w ((ihom u).obj v)).hom ≫ (u ◁ (β_ w ((ihom u).obj v)).hom) ≫
      (α_ u ((ihom u).obj v) w).inv ≫ ((ihom.ev u).app v ▷ w)) ▷ (ihom w).obj x) ≫
    (α_ v w ((ihom w).obj x)).hom ≫ (v ◁ (ihom.ev w).app x))

@[simp]
lemma uncurry_vhatTensorHom (u v w x : V) :
    uncurry (vhatTensorHom u v w x) =
      (α_ (u ⊗ w) ((ihom u).obj v) ((ihom w).obj x)).inv ≫
      (((α_ u w ((ihom u).obj v)).hom ≫ (u ◁ (β_ w ((ihom u).obj v)).hom) ≫
        (α_ u ((ihom u).obj v) w).inv ≫ ((ihom.ev u).app v ▷ w)) ▷ (ihom w).obj x) ≫
      (α_ v w ((ihom w).obj x)).hom ≫ (v ◁ (ihom.ev w).app x) :=
  uncurry_curry _

omit [BraidedCategory V] in
/-- Helper: `uncurry (curry' f) = (ρ_ X).hom ≫ f`. -/
lemma uncurry_curry'_eq {X Y : V} (f : X ⟶ Y) :
    uncurry (curry' (X := X) f) = (ρ_ X).hom ≫ f :=
  uncurry_curry _

/-- Helper: naturality of `vhatForgetEquiv.inverse` vs `vhatTensorHom` on morphisms in `V`. -/
lemma vhatForgetEquiv_inverse_map_tensorHom {a b c d : V} (f : a ⟶ b) (g : c ⟶ d) :
    (λ_ (𝟙_ V)).inv ≫ (curry' (X := a) f ⊗ₘ curry' (X := c) g) ≫ vhatTensorHom a b c d =
      curry' (X := a ⊗ c) (f ⊗ₘ g) := by
  apply uncurry'_injective (X := a ⊗ c)
  rw [uncurry'_curry', MonoidalClosed.uncurry', uncurry_natural_left, uncurry_natural_left,
    uncurry_vhatTensorHom]
  have h1 : (a ⊗ c) ◁ (curry' (X := a) f ⊗ₘ curry' (X := c) g) ≫
        (α_ (a ⊗ c) ((ihom a).obj b) ((ihom c).obj d)).inv =
      (α_ (a ⊗ c) (𝟙_ V) (𝟙_ V)).inv ≫
        (((a ⊗ c) ◁ curry' (X := a) f) ▷ 𝟙_ V) ≫
        (((a ⊗ c) ⊗ (ihom a).obj b) ◁ curry' (X := c) g) := by
    rw [tensorHom_def, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right,
      associator_inv_naturality_middle_assoc]
  rw [reassoc_of% h1]
  have h2 : (α_ (a ⊗ c) (𝟙_ V) (𝟙_ V)).inv ≫
        (((a ⊗ c) ◁ curry' (X := a) f) ▷ 𝟙_ V) ≫
        (((a ⊗ c) ⊗ (ihom a).obj b) ◁ curry' (X := c) g) ≫
        (((α_ a c ((ihom a).obj b)).hom ≫ (a ◁ (β_ c ((ihom a).obj b)).hom) ≫
          (α_ a ((ihom a).obj b) c).inv ≫ ((ihom.ev a).app b ▷ c)) ▷ (ihom c).obj d) ≫
        (α_ b c ((ihom c).obj d)).hom ≫ (b ◁ (ihom.ev c).app d) =
      (α_ (a ⊗ c) (𝟙_ V) (𝟙_ V)).inv ≫
        (((α_ a c (𝟙_ V)).hom ≫ (a ◁ (β_ c (𝟙_ V)).hom) ≫ (α_ a (𝟙_ V) c).inv ≫
          ((ρ_ a).hom ≫ f) ▷ c) ▷ 𝟙_ V) ≫
        (α_ b c (𝟙_ V)).hom ≫ (b ◁ ((ρ_ c).hom ≫ g)) := by
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc]
    have hL : (a ⊗ c) ◁ curry' (X := a) f ≫
          (α_ a c ((ihom a).obj b)).hom ≫ (a ◁ (β_ c ((ihom a).obj b)).hom) ≫
          (α_ a ((ihom a).obj b) c).inv ≫ ((ihom.ev a).app b ▷ c) =
        (α_ a c (𝟙_ V)).hom ≫ (a ◁ (β_ c (𝟙_ V)).hom) ≫ (α_ a (𝟙_ V) c).inv ≫
          (((ρ_ a).hom ≫ f) ▷ c) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        braiding_naturality_right, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight, ← uncurry_eq, uncurry_curry'_eq]
    rw [hL]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq, uncurry_curry'_eq]
  rw [h2]
  have hβc : (β_ c (𝟙_ V)).hom = (ρ_ c).hom ≫ (λ_ c).inv := braiding_tensorUnit_right c
  rw [hβc, tensorHom_def]
  monoidal

/-- Helper: convert an isomorphism in `V` to an isomorphism in `ForgetEnrichment V V` with
definitional `hom` and `inv` via `curry'`. -/
@[expose] noncomputable def vhatIsoOfIso {x y : V} (e : x ≅ y) :
    ForgetEnrichment.of V x ≅ ForgetEnrichment.of V y where
  hom := ForgetEnrichment.homOf V (curry' (X := x) e.hom)
  inv := ForgetEnrichment.homOf V (curry' (X := y) e.inv)
  hom_inv_id := (vhatForgetEquiv V).functor.map_injective (by
    rw [(vhatForgetEquiv V).functor.map_comp, (vhatForgetEquiv V).functor.map_id]
    exact (congrArg₂ (· ≫ ·) (uncurry'_curry' e.hom) (uncurry'_curry' e.inv)).trans e.hom_inv_id)
  inv_hom_id := (vhatForgetEquiv V).functor.map_injective (by
    rw [(vhatForgetEquiv V).functor.map_comp, (vhatForgetEquiv V).functor.map_id]
    exact (congrArg₂ (· ≫ ·) (uncurry'_curry' e.inv) (uncurry'_curry' e.hom)).trans e.inv_hom_id)

private lemma vhatVMonoidal_vTensorHom_comp (a b c d e f : V) :
    (vhatTensorHom a b d e ⊗ₘ vhatTensorHom b c e f) ≫ eComp V (a ⊗ d) (b ⊗ e) (c ⊗ f) =
    (α_ ((ihom a).obj b) ((ihom d).obj e) ((ihom b).obj c ⊗ (ihom e).obj f)).hom ≫
      ((ihom a).obj b ◁ ((α_ ((ihom d).obj e) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
        ((β_ ((ihom d).obj e) ((ihom b).obj c)).hom ▷ (ihom e).obj f) ≫
        (α_ ((ihom b).obj c) ((ihom d).obj e) ((ihom e).obj f)).hom)) ≫
      (α_ ((ihom a).obj b) ((ihom b).obj c) ((ihom d).obj e ⊗ (ihom e).obj f)).inv ≫
      (eComp V a b c ⊗ₘ eComp V d e f) ≫ vhatTensorHom a c d f := by
  apply uncurry_injective
  -- Unfold self-enriched `eComp` and hom-objects to `MonoidalClosed.comp` and `ihom`.
  change uncurry ((vhatTensorHom a b d e ⊗ₘ vhatTensorHom b c e f) ≫
      MonoidalClosed.comp (a ⊗ d) (b ⊗ e) (c ⊗ f)) =
    uncurry ((α_ ((ihom a).obj b) ((ihom d).obj e) ((ihom b).obj c ⊗ (ihom e).obj f)).hom ≫
      ((ihom a).obj b ◁ ((α_ ((ihom d).obj e) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
        ((β_ ((ihom d).obj e) ((ihom b).obj c)).hom ▷ (ihom e).obj f) ≫
        (α_ ((ihom b).obj c) ((ihom d).obj e) ((ihom e).obj f)).hom)) ≫
      (α_ ((ihom a).obj b) ((ihom b).obj c) ((ihom d).obj e ⊗ (ihom e).obj f)).inv ≫
      (MonoidalClosed.comp a b c ⊗ₘ MonoidalClosed.comp d e f) ≫ vhatTensorHom a c d f)
  rw [uncurry_tensor_monoidalClosed_comp, uncurry_vhatTensorHom, uncurry_vhatTensorHom]
  have hR : uncurry ((α_ ((ihom a).obj b) ((ihom d).obj e)
          ((ihom b).obj c ⊗ (ihom e).obj f)).hom ≫
        ((ihom a).obj b ◁ ((α_ ((ihom d).obj e) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
          ((β_ ((ihom d).obj e) ((ihom b).obj c)).hom ▷ (ihom e).obj f) ≫
          (α_ ((ihom b).obj c) ((ihom d).obj e) ((ihom e).obj f)).hom)) ≫
        (α_ ((ihom a).obj b) ((ihom b).obj c) ((ihom d).obj e ⊗ (ihom e).obj f)).inv ≫
        (MonoidalClosed.comp a b c ⊗ₘ MonoidalClosed.comp d e f) ≫ vhatTensorHom a c d f) =
      ((a ⊗ d) ◁ ((α_ ((ihom a).obj b) ((ihom d).obj e)
          ((ihom b).obj c ⊗ (ihom e).obj f)).hom ≫
        ((ihom a).obj b ◁ ((α_ ((ihom d).obj e) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
          ((β_ ((ihom d).obj e) ((ihom b).obj c)).hom ▷ (ihom e).obj f) ≫
          (α_ ((ihom b).obj c) ((ihom d).obj e) ((ihom e).obj f)).hom)) ≫
        (α_ ((ihom a).obj b) ((ihom b).obj c) ((ihom d).obj e ⊗ (ihom e).obj f)).inv)) ≫
      (α_ (a ⊗ d) ((ihom a).obj b ⊗ (ihom b).obj c) ((ihom d).obj e ⊗ (ihom e).obj f)).inv ≫
      (((α_ a d ((ihom a).obj b ⊗ (ihom b).obj c)).hom ≫
        (a ◁ (β_ d ((ihom a).obj b ⊗ (ihom b).obj c)).hom) ≫
        (α_ a ((ihom a).obj b ⊗ (ihom b).obj c) d).inv ≫
        (((α_ a ((ihom a).obj b) ((ihom b).obj c)).inv ≫
          ((ihom.ev a).app b ▷ (ihom b).obj c) ≫ (ihom.ev b).app c) ▷ d)) ▷
        ((ihom d).obj e ⊗ (ihom e).obj f)) ≫
      (α_ c d ((ihom d).obj e ⊗ (ihom e).obj f)).hom ≫
      (c ◁ ((α_ d ((ihom d).obj e) ((ihom e).obj f)).inv ≫
        ((ihom.ev d).app e ▷ (ihom e).obj f) ≫ (ihom.ev e).app f)) := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      uncurry_natural_left, uncurry_vhatTensorHom]
    simp only [whiskerLeft_comp, Category.assoc]
    congr 1; congr 1; congr 1
    rw [tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc a, braiding_naturality_right, whiskerLeft_comp_assoc a,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      ← uncurry_eq, uncurry_monoidalClosed_comp]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
      uncurry_monoidalClosed_comp]
    simp only [whiskerLeft_comp]
  rw [hR]
  -- Both sides evaluate `ev_a, ev_b, ev_d, ev_e` in the same order after braiding `d` past
  -- `[a,b]`, `d` past `[b,c]`, and `[d,e]` past `[b,c]`. We normalize both sides via naturality
  -- of `β` and hexagon identities!
  have hLHS : (α_ (a ⊗ d) ((ihom a).obj b ⊗ (ihom d).obj e)
          ((ihom b).obj c ⊗ (ihom e).obj f)).inv ≫
        (((α_ (a ⊗ d) ((ihom a).obj b) ((ihom d).obj e)).inv ≫
          (((α_ a d ((ihom a).obj b)).hom ≫ (a ◁ (β_ d ((ihom a).obj b)).hom) ≫
            (α_ a ((ihom a).obj b) d).inv ≫ ((ihom.ev a).app b ▷ d)) ▷ (ihom d).obj e) ≫
          (α_ b d ((ihom d).obj e)).hom ≫ (b ◁ (ihom.ev d).app e)) ▷
          ((ihom b).obj c ⊗ (ihom e).obj f)) ≫
        (α_ (b ⊗ e) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
        (((α_ b e ((ihom b).obj c)).hom ≫ (b ◁ (β_ e ((ihom b).obj c)).hom) ≫
          (α_ b ((ihom b).obj c) e).inv ≫ ((ihom.ev b).app c ▷ e)) ▷ (ihom e).obj f) ≫
        (α_ c e ((ihom e).obj f)).hom ≫ (c ◁ (ihom.ev e).app f) =
      (α_ (a ⊗ d) ((ihom a).obj b ⊗ (ihom d).obj e)
          ((ihom b).obj c ⊗ (ihom e).obj f)).inv ≫
        (((α_ (a ⊗ d) ((ihom a).obj b) ((ihom d).obj e)).inv ≫
          (((α_ a d ((ihom a).obj b)).hom ≫ (a ◁ (β_ d ((ihom a).obj b)).hom) ≫
            (α_ a ((ihom a).obj b) d).inv ≫ ((ihom.ev a).app b ▷ d)) ▷ (ihom d).obj e) ≫
          (α_ b d ((ihom d).obj e)).hom) ▷ ((ihom b).obj c ⊗ (ihom e).obj f)) ≫
        (α_ (b ⊗ (d ⊗ (ihom d).obj e)) ((ihom b).obj c) ((ihom e).obj f)).inv ≫
        (((α_ b (d ⊗ (ihom d).obj e) ((ihom b).obj c)).hom ≫
          (b ◁ (β_ (d ⊗ (ihom d).obj e) ((ihom b).obj c)).hom) ≫
          (α_ b ((ihom b).obj c) (d ⊗ (ihom d).obj e)).inv ≫
          ((ihom.ev b).app c ▷ (d ⊗ (ihom d).obj e))) ▷ (ihom e).obj f) ≫
        (α_ c (d ⊗ (ihom d).obj e) ((ihom e).obj f)).hom ≫
        (c ◁ (((ihom.ev d).app e ▷ (ihom e).obj f) ≫ (ihom.ev e).app f)) := by
    simp only [comp_whiskerRight, Category.assoc]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    dsimp only [Functor.id_obj]
    rw [associator_inv_naturality_left_assoc]
    congr 1
    rw [← comp_whiskerRight_assoc, associator_naturality_middle, comp_whiskerRight_assoc]
    congr 1
    rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp b, braiding_naturality_left,
      whiskerLeft_comp b, comp_whiskerRight_assoc]
    congr 1
    rw [← comp_whiskerRight_assoc, associator_inv_naturality_right, comp_whiskerRight_assoc]
    congr 1
    rw [← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc]
    congr 1
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp]
  rw [hLHS, BraidedCategory.braiding_tensor_left_hom d ((ihom d).obj e) ((ihom b).obj c),
    BraidedCategory.braiding_tensor_right_hom d ((ihom a).obj b) ((ihom b).obj c)]
  let A := (ihom a).obj b
  let B := (ihom b).obj c
  let D := (ihom d).obj e
  let E := (ihom e).obj f
  let evA : a ⊗ A ⟶ b := (ihom.ev a).app b
  let evB : b ⊗ B ⟶ c := (ihom.ev b).app c
  let evD : d ⊗ D ⟶ e := (ihom.ev d).app e
  let evE : e ⊗ E ⟶ f := (ihom.ev e).app f
  change (α_ (a ⊗ d) (A ⊗ D) (B ⊗ E)).inv ≫ _ = _ -- fold `let` abbreviations
  let tgt := ((a ⊗ A) ⊗ (d ⊗ (B ⊗ D))) ⊗ E
  have hdisj :
      𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
      (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
      ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫ 𝟙 tgt =
      𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
      ((a ⊗ d) ◁ A ◁ (β_ D B).hom ▷ E) ⊗≫
      (a ◁ (β_ d A).hom ▷ B) ▷ (D ⊗ E) ⊗≫ 𝟙 tgt := by
    calc 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
          (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
          ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫ 𝟙 tgt
        = 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
          (((a ◁ (β_ d A).hom) ▷ ((D ⊗ B) ⊗ E)) ≫
            ((a ⊗ (A ⊗ d)) ◁ ((β_ D B).hom ▷ E))) ⊗≫ 𝟙 tgt := by monoidal
      _ = 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
          (((a ⊗ (d ⊗ A)) ◁ ((β_ D B).hom ▷ E)) ≫
            ((a ◁ (β_ d A).hom) ▷ ((B ⊗ D) ⊗ E))) ⊗≫ 𝟙 tgt := by rw [← whisker_exchange]
      _ = _ := by monoidal
  have hLHS_clean :
      (α_ (a ⊗ d) (A ⊗ D) (B ⊗ E)).inv ≫
        (((α_ (a ⊗ d) A D).inv ≫
          (((α_ a d A).hom ≫ (a ◁ (β_ d A).hom) ≫ (α_ a A d).inv ≫ (evA ▷ d)) ▷ D) ≫
          (α_ b d D).hom) ▷ (B ⊗ E)) ≫
        (α_ (b ⊗ (d ⊗ D)) B E).inv ≫
        (((α_ b (d ⊗ D) B).hom ≫
          (b ◁ ((α_ d D B).hom ≫ (d ◁ (β_ D B).hom) ≫ (α_ d B D).inv ≫
            ((β_ d B).hom ▷ D) ≫ (α_ B d D).hom)) ≫
          (α_ b B (d ⊗ D)).inv ≫ (evB ▷ (d ⊗ D))) ▷ E) ≫
        (α_ c (d ⊗ D) E).hom ≫ (c ◁ ((evD ▷ E) ≫ evE)) =
      𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
      (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
      ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
      ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
      ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫
      c ◁ ((evD ▷ E) ≫ evE) := by
    let src1 := (((a ⊗ A) ⊗ d) ⊗ D) ⊗ (B ⊗ E)
    let tgt1 := (c ⊗ (d ⊗ D)) ⊗ E
    have hmid1 :
        𝟙 src1 ⊗≫
        (((evA ▷ d) ▷ D) ▷ (B ⊗ E)) ⊗≫
        (b ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
        (b ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
        (evB ▷ (d ⊗ D)) ▷ E ⊗≫ 𝟙 tgt1 =
        𝟙 src1 ⊗≫
        ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
        ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
        ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫ 𝟙 tgt1 := by
      calc 𝟙 src1 ⊗≫
            (((evA ▷ d) ▷ D) ▷ (B ⊗ E)) ⊗≫
            (b ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
            (b ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
            (evB ▷ (d ⊗ D)) ▷ E ⊗≫ 𝟙 tgt1
          = 𝟙 src1 ⊗≫
            (evA ▷ ((d ⊗ (D ⊗ B)) ⊗ E) ≫
              b ◁ (((d ◁ (β_ D B).hom) ≫ (α_ d B D).inv ≫
                ((β_ d B).hom ▷ D)) ▷ E)) ⊗≫
              (evB ▷ (d ⊗ D)) ▷ E ⊗≫ 𝟙 tgt1 := by monoidal
        _ = 𝟙 src1 ⊗≫
            (((a ⊗ A) ◁ (((d ◁ (β_ D B).hom) ≫ (α_ d B D).inv ≫
                ((β_ d B).hom ▷ D)) ▷ E)) ≫
              evA ▷ (((B ⊗ d) ⊗ D) ⊗ E)) ⊗≫
              (evB ▷ (d ⊗ D)) ▷ E ⊗≫ 𝟙 tgt1 := by rw [← whisker_exchange]
        _ = _ := by monoidal
    calc _ = 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
            (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
            (𝟙 src1 ⊗≫
              (((evA ▷ d) ▷ D) ▷ (B ⊗ E)) ⊗≫
              (b ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
              (b ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
              (evB ▷ (d ⊗ D)) ▷ E ⊗≫ 𝟙 tgt1) ⊗≫
            c ◁ ((evD ▷ E) ≫ evE) := by monoidal
      _ = 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
            (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
            (𝟙 src1 ⊗≫
              ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
              ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
              ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫ 𝟙 tgt1) ⊗≫
            c ◁ ((evD ▷ E) ≫ evE) := by rw [hmid1]
      _ = _ := by monoidal
  have hRHS_clean :
      ((a ⊗ d) ◁ ((α_ A D (B ⊗ E)).hom ≫
        (A ◁ ((α_ D B E).inv ≫ ((β_ D B).hom ▷ E) ≫ (α_ B D E).hom)) ≫
        (α_ A B (D ⊗ E)).inv)) ≫
      (α_ (a ⊗ d) (A ⊗ B) (D ⊗ E)).inv ≫
      (((α_ a d (A ⊗ B)).hom ≫
        (a ◁ ((α_ d A B).inv ≫ ((β_ d A).hom ▷ B) ≫ (α_ A d B).hom ≫
          (A ◁ (β_ d B).hom) ≫ (α_ A B d).inv)) ≫
        (α_ a (A ⊗ B) d).inv ≫
        (((α_ a A B).inv ≫ (evA ▷ B) ≫ evB) ▷ d)) ▷ (D ⊗ E)) ≫
      (α_ c d (D ⊗ E)).hom ≫
      (c ◁ ((α_ d D E).inv ≫ (evD ▷ E) ≫ evE)) =
      𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
      ((a ⊗ d) ◁ A ◁ (β_ D B).hom ▷ E) ⊗≫
      (a ◁ (β_ d A).hom ▷ B) ▷ (D ⊗ E) ⊗≫
      ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
      ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫
      c ◁ ((evD ▷ E) ≫ evE) := by monoidal
  rw [hLHS_clean, hRHS_clean]
  calc 𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
        (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
        ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫
        ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
        ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫
        c ◁ ((evD ▷ E) ≫ evE)
      = (𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
          (a ◁ (β_ d A).hom) ▷ D ▷ (B ⊗ E) ⊗≫
          ((a ⊗ A) ◁ d ◁ (β_ D B).hom) ▷ E ⊗≫ 𝟙 tgt) ⊗≫
        ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
        ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫
        c ◁ ((evD ▷ E) ≫ evE) := by monoidal
    _ = (𝟙 ((a ⊗ d) ⊗ ((A ⊗ D) ⊗ (B ⊗ E))) ⊗≫
          ((a ⊗ d) ◁ A ◁ (β_ D B).hom ▷ E) ⊗≫
          (a ◁ (β_ d A).hom ▷ B) ▷ (D ⊗ E) ⊗≫ 𝟙 tgt) ⊗≫
        ((a ⊗ A) ◁ (β_ d B).hom ▷ D) ▷ E ⊗≫
        ((evA ▷ B) ≫ evB) ▷ (d ⊗ D) ▷ E ⊗≫
        c ◁ ((evD ▷ E) ≫ evE) := by rw [hdisj]
    _ = _ := by monoidal

private lemma vhatVMonoidal_vAssociator_naturality (a₁ b₁ c₁ a₂ b₂ c₂ : V) :
    (vhatTensorHom a₁ a₂ b₁ b₂ ▷ (ihom c₁).obj c₂) ≫
      vhatTensorHom (a₁ ⊗ b₁) (a₂ ⊗ b₂) c₁ c₂ ≫
      ePostComp (V := V) ((a₁ ⊗ b₁) ⊗ c₁)
        (ForgetEnrichment.homTo V (vhatIsoOfIso (α_ a₂ b₂ c₂)).hom) =
    (α_ ((ihom a₁).obj a₂) ((ihom b₁).obj b₂) ((ihom c₁).obj c₂)).hom ≫
      ((ihom a₁).obj a₂ ◁ vhatTensorHom b₁ b₂ c₁ c₂) ≫
      vhatTensorHom a₁ a₂ (b₁ ⊗ c₁) (b₂ ⊗ c₂) ≫
      ePreComp (V := V) (ForgetEnrichment.homTo V (vhatIsoOfIso (α_ a₁ b₁ c₁)).hom)
        (a₂ ⊗ (b₂ ⊗ c₂)) := by
  apply uncurry_injective
  let A := (ihom a₁).obj a₂
  let B := (ihom b₁).obj b₂
  let C := (ihom c₁).obj c₂
  let evA : a₁ ⊗ A ⟶ a₂ := (ihom.ev a₁).app a₂
  let evB : b₁ ⊗ B ⟶ b₂ := (ihom.ev b₁).app b₂
  let evC : c₁ ⊗ C ⟶ c₂ := (ihom.ev c₁).app c₂
  have hL : uncurry ((vhatTensorHom a₁ a₂ b₁ b₂ ▷ C) ≫
        vhatTensorHom (a₁ ⊗ b₁) (a₂ ⊗ b₂) c₁ c₂ ≫
        ePostComp (V := V) ((a₁ ⊗ b₁) ⊗ c₁) (curry' (α_ a₂ b₂ c₂).hom)) =
      𝟙 (((a₁ ⊗ b₁) ⊗ c₁) ⊗ ((A ⊗ B) ⊗ C)) ⊗≫
      ((a₁ ⊗ b₁) ◁ (β_ c₁ A).hom) ▷ B ▷ C ⊗≫
      (a₁ ◁ (β_ b₁ A).hom) ▷ c₁ ▷ B ▷ C ⊗≫
      (evA ▷ b₁) ▷ c₁ ▷ B ▷ C ⊗≫
      a₂ ◁ (b₁ ◁ (β_ c₁ B).hom) ▷ C ⊗≫
      a₂ ◁ (evB ▷ c₁) ▷ C ⊗≫
      (a₂ ⊗ b₂) ◁ evC ⊗≫ (α_ a₂ b₂ c₂).hom := by
    rw [uncurry_natural_left, uncurry_comp_ePostComp_vhat, uncurry_vhatTensorHom,
      uncurry'_curry']
    have h1 : (((a₁ ⊗ b₁) ⊗ c₁) ◁ (vhatTensorHom a₁ a₂ b₁ b₂ ▷ C)) ≫
          (α_ ((a₁ ⊗ b₁) ⊗ c₁) ((ihom (a₁ ⊗ b₁)).obj (a₂ ⊗ b₂)) C).inv ≫
          (((α_ (a₁ ⊗ b₁) c₁ ((ihom (a₁ ⊗ b₁)).obj (a₂ ⊗ b₂))).hom ≫
            ((a₁ ⊗ b₁) ◁ (β_ c₁ ((ihom (a₁ ⊗ b₁)).obj (a₂ ⊗ b₂))).hom) ≫
            (α_ (a₁ ⊗ b₁) ((ihom (a₁ ⊗ b₁)).obj (a₂ ⊗ b₂)) c₁).inv ≫
            ((ihom.ev (a₁ ⊗ b₁)).app (a₂ ⊗ b₂) ▷ c₁)) ▷ C) =
        (α_ ((a₁ ⊗ b₁) ⊗ c₁) (A ⊗ B) C).inv ≫
          (((α_ (a₁ ⊗ b₁) c₁ (A ⊗ B)).hom ≫
            ((a₁ ⊗ b₁) ◁ (β_ c₁ (A ⊗ B)).hom) ≫
            (α_ (a₁ ⊗ b₁) (A ⊗ B) c₁).inv ≫
            (uncurry (vhatTensorHom a₁ a₂ b₁ b₂) ▷ c₁)) ▷ C) := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
        associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        braiding_naturality_right, whiskerLeft_comp_assoc,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← uncurry_eq]
    simp only [Category.assoc]
    rw [reassoc_of% h1, uncurry_vhatTensorHom, BraidedCategory.braiding_tensor_right_hom c₁ A B]
    let tgt := ((((a₂ ⊗ b₁) ⊗ B) ⊗ c₁) ⊗ C)
    have hdisj :
        𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
        ((a₁ ⊗ b₁) ◁ A ◁ (β_ c₁ B).hom) ▷ C ⊗≫
        (a₁ ◁ (β_ b₁ A).hom) ▷ B ▷ c₁ ▷ C ⊗≫
        (evA ▷ b₁) ▷ B ▷ c₁ ▷ C ⊗≫ 𝟙 tgt =
        𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
        (a₁ ◁ (β_ b₁ A).hom) ▷ c₁ ▷ B ▷ C ⊗≫
        (evA ▷ b₁) ▷ c₁ ▷ B ▷ C ⊗≫
        a₂ ◁ (b₁ ◁ (β_ c₁ B).hom) ▷ C ⊗≫ 𝟙 tgt := by
      calc 𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
            ((a₁ ⊗ b₁) ◁ A ◁ (β_ c₁ B).hom) ▷ C ⊗≫
            (a₁ ◁ (β_ b₁ A).hom) ▷ B ▷ c₁ ▷ C ⊗≫
            (evA ▷ b₁) ▷ B ▷ c₁ ▷ C ⊗≫ 𝟙 tgt
          = 𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
            (((a₁ ⊗ (b₁ ⊗ A)) ◁ ((β_ c₁ B).hom ▷ C)) ≫
              ((((a₁ ◁ (β_ b₁ A).hom) ≫ (α_ a₁ A b₁).inv ≫ (evA ▷ b₁)) ▷
                ((B ⊗ c₁) ⊗ C)))) ⊗≫ 𝟙 tgt := by monoidal
        _ = 𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
            (((((a₁ ◁ (β_ b₁ A).hom) ≫ (α_ a₁ A b₁).inv ≫ (evA ▷ b₁)) ▷
                ((c₁ ⊗ B) ⊗ C))) ≫
              ((a₂ ⊗ b₁) ◁ ((β_ c₁ B).hom ▷ C))) ⊗≫ 𝟙 tgt := by
            rw [whisker_exchange]
        _ = _ := by monoidal
    calc _ = 𝟙 (((a₁ ⊗ b₁) ⊗ c₁) ⊗ ((A ⊗ B) ⊗ C)) ⊗≫
            ((a₁ ⊗ b₁) ◁ (β_ c₁ A).hom) ▷ B ▷ C ⊗≫
            (𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
              ((a₁ ⊗ b₁) ◁ A ◁ (β_ c₁ B).hom) ▷ C ⊗≫
              (a₁ ◁ (β_ b₁ A).hom) ▷ B ▷ c₁ ▷ C ⊗≫
              (evA ▷ b₁) ▷ B ▷ c₁ ▷ C ⊗≫ 𝟙 tgt) ⊗≫
            a₂ ◁ (evB ▷ c₁) ▷ C ⊗≫ (a₂ ⊗ b₂) ◁ evC ⊗≫ (α_ a₂ b₂ c₂).hom := by monoidal
      _ = 𝟙 (((a₁ ⊗ b₁) ⊗ c₁) ⊗ ((A ⊗ B) ⊗ C)) ⊗≫
            ((a₁ ⊗ b₁) ◁ (β_ c₁ A).hom) ▷ B ▷ C ⊗≫
            (𝟙 (((a₁ ⊗ b₁) ⊗ (A ⊗ (c₁ ⊗ B))) ⊗ C) ⊗≫
              (a₁ ◁ (β_ b₁ A).hom) ▷ c₁ ▷ B ▷ C ⊗≫
              (evA ▷ b₁) ▷ c₁ ▷ B ▷ C ⊗≫
              a₂ ◁ (b₁ ◁ (β_ c₁ B).hom) ▷ C ⊗≫ 𝟙 tgt) ⊗≫
            a₂ ◁ (evB ▷ c₁) ▷ C ⊗≫ (a₂ ⊗ b₂) ◁ evC ⊗≫ (α_ a₂ b₂ c₂).hom := by rw [hdisj]
      _ = _ := by monoidal
  have hR : uncurry ((α_ A B C).hom ≫ (A ◁ vhatTensorHom b₁ b₂ c₁ c₂) ≫
        vhatTensorHom a₁ a₂ (b₁ ⊗ c₁) (b₂ ⊗ c₂) ≫
        ePreComp (V := V) (curry' (α_ a₁ b₁ c₁).hom) (a₂ ⊗ (b₂ ⊗ c₂))) =
      𝟙 (((a₁ ⊗ b₁) ⊗ c₁) ⊗ ((A ⊗ B) ⊗ C)) ⊗≫
      ((a₁ ⊗ b₁) ◁ (β_ c₁ A).hom) ▷ B ▷ C ⊗≫
      (a₁ ◁ (β_ b₁ A).hom) ▷ c₁ ▷ B ▷ C ⊗≫
      (evA ▷ b₁) ▷ c₁ ▷ B ▷ C ⊗≫
      a₂ ◁ (b₁ ◁ (β_ c₁ B).hom) ▷ C ⊗≫
      a₂ ◁ (evB ▷ c₁) ▷ C ⊗≫
      (a₂ ⊗ b₂) ◁ evC ⊗≫ (α_ a₂ b₂ c₂).hom := by
    have hpre : ∀ {X : V} (k : X ⟶ (ihom (a₁ ⊗ (b₁ ⊗ c₁))).obj (a₂ ⊗ (b₂ ⊗ c₂))),
        uncurry (k ≫ ePreComp (V := V) (curry' (α_ a₁ b₁ c₁).hom) (a₂ ⊗ (b₂ ⊗ c₂))) =
        ((α_ a₁ b₁ c₁).hom ▷ X) ≫ uncurry k := by
      intro X k
      dsimp only [ePreComp]
      -- Unfold self-enriched `eComp` to `MonoidalClosed.comp`.
      change uncurry (k ≫ (λ_ _).inv ≫ (curry' (α_ a₁ b₁ c₁).hom ▷ _) ≫
          MonoidalClosed.comp ((a₁ ⊗ b₁) ⊗ c₁) (a₁ ⊗ (b₁ ⊗ c₁)) (a₂ ⊗ (b₂ ⊗ c₂))) = _
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
        uncurry_monoidalClosed_comp, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_curry'_eq]
      let Z := (ihom (a₁ ⊗ (b₁ ⊗ c₁))).obj (a₂ ⊗ (b₂ ⊗ c₂))
      have hco : (((a₁ ⊗ b₁) ⊗ c₁) ◁ (λ_ Z).inv) ≫
            (α_ ((a₁ ⊗ b₁) ⊗ c₁) (𝟙_ V) Z).inv ≫
            (((ρ_ ((a₁ ⊗ b₁) ⊗ c₁)).hom ≫ (α_ a₁ b₁ c₁).hom) ▷ Z) =
          (α_ a₁ b₁ c₁).hom ▷ Z := by
        rw [comp_whiskerRight]
        have h1 : (((a₁ ⊗ b₁) ⊗ c₁) ◁ (λ_ Z).inv) ≫
              (α_ ((a₁ ⊗ b₁) ⊗ c₁) (𝟙_ V) Z).inv ≫
              ((ρ_ ((a₁ ⊗ b₁) ⊗ c₁)).hom ▷ Z) = 𝟙 _ := by monoidal
        rw [reassoc_of% h1]
      rw [reassoc_of% hco, whisker_exchange_assoc ((α_ a₁ b₁ c₁).hom) k, ← uncurry_eq]
    rw [← Category.assoc _ (vhatTensorHom a₁ a₂ (b₁ ⊗ c₁) (b₂ ⊗ c₂)),
      ← Category.assoc (α_ A B C).hom, hpre, uncurry_natural_left, uncurry_natural_left,
      uncurry_vhatTensorHom]
    have h1 : ((a₁ ⊗ (b₁ ⊗ c₁)) ◁ (A ◁ vhatTensorHom b₁ b₂ c₁ c₂)) ≫
          (α_ (a₁ ⊗ (b₁ ⊗ c₁)) A ((ihom (b₁ ⊗ c₁)).obj (b₂ ⊗ c₂))).inv ≫
          (((α_ a₁ (b₁ ⊗ c₁) A).hom ≫ (a₁ ◁ (β_ (b₁ ⊗ c₁) A).hom) ≫
            (α_ a₁ A (b₁ ⊗ c₁)).inv ≫ (evA ▷ (b₁ ⊗ c₁))) ▷ ((ihom (b₁ ⊗ c₁)).obj (b₂ ⊗ c₂))) ≫
          (α_ a₂ (b₁ ⊗ c₁) ((ihom (b₁ ⊗ c₁)).obj (b₂ ⊗ c₂))).hom ≫
          (a₂ ◁ (ihom.ev (b₁ ⊗ c₁)).app (b₂ ⊗ c₂)) =
        (α_ (a₁ ⊗ (b₁ ⊗ c₁)) A (B ⊗ C)).inv ≫
          (((α_ a₁ (b₁ ⊗ c₁) A).hom ≫ (a₁ ◁ (β_ (b₁ ⊗ c₁) A).hom) ≫
            (α_ a₁ A (b₁ ⊗ c₁)).inv ≫ (evA ▷ (b₁ ⊗ c₁))) ▷ (B ⊗ C)) ≫
          (α_ a₂ (b₁ ⊗ c₁) (B ⊗ C)).hom ≫
          (a₂ ◁ uncurry (vhatTensorHom b₁ b₂ c₁ c₂)) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq]
    rw [h1, uncurry_vhatTensorHom, BraidedCategory.braiding_tensor_left_hom b₁ c₁ A]
    monoidal
  exact hL.trans hR.symm

private lemma vhatVMonoidal_vLeftUnitor_naturality (a b : V) :
    (λ_ ((ihom a).obj b)).inv ≫ (eId V (𝟙_ V) ▷ (ihom a).obj b) ≫
      vhatTensorHom (𝟙_ V) (𝟙_ V) a b ≫
      ePostComp (V := V) (𝟙_ V ⊗ a) (ForgetEnrichment.homTo V (vhatIsoOfIso (λ_ b)).hom) =
    ePreComp (V := V) (ForgetEnrichment.homTo V (vhatIsoOfIso (λ_ a)).hom) b := by
  apply uncurry_injective
  let A := (ihom a).obj b
  let evA : a ⊗ A ⟶ b := (ihom.ev a).app b
  have hL : uncurry ((λ_ A).inv ≫ (eId V (𝟙_ V) ▷ A) ≫ vhatTensorHom (𝟙_ V) (𝟙_ V) a b ≫
        ePostComp (V := V) (𝟙_ V ⊗ a) (curry' (λ_ b).hom)) =
      ((λ_ a).hom ▷ A) ≫ evA := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_comp_ePostComp_vhat,
      uncurry_vhatTensorHom, uncurry'_curry']
    have h1 : ((𝟙_ V ⊗ a) ◁ (MonoidalClosed.id (𝟙_ V) ▷ A)) ≫
          (α_ (𝟙_ V ⊗ a) ((ihom (𝟙_ V)).obj (𝟙_ V)) A).inv ≫
          (((α_ (𝟙_ V) a ((ihom (𝟙_ V)).obj (𝟙_ V))).hom ≫
            (𝟙_ V ◁ (β_ a ((ihom (𝟙_ V)).obj (𝟙_ V))).hom) ≫
            (α_ (𝟙_ V) ((ihom (𝟙_ V)).obj (𝟙_ V)) a).inv ≫
            ((ihom.ev (𝟙_ V)).app (𝟙_ V) ▷ a)) ▷ A) =
        (α_ (𝟙_ V ⊗ a) (𝟙_ V) A).inv ≫
          (((α_ (𝟙_ V) a (𝟙_ V)).hom ≫ (𝟙_ V ◁ (β_ a (𝟙_ V)).hom) ≫
            (α_ (𝟙_ V) (𝟙_ V) a).inv ≫ ((ρ_ (𝟙_ V)).hom ▷ a)) ▷ A) := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
        associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        braiding_naturality_right, whiskerLeft_comp_assoc,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← uncurry_eq,
        uncurry_monoidalClosed_id]
    -- Unfold self-enriched `eId V (𝟙_ V)` to `MonoidalClosed.id (𝟙_ V)`.
    change ((𝟙_ V ⊗ a) ◁ (λ_ A).inv) ≫ ((𝟙_ V ⊗ a) ◁ (MonoidalClosed.id (𝟙_ V) ▷ A)) ≫ _ = _
    simp only [Category.assoc]
    rw [reassoc_of% h1, braiding_tensorUnit_right a, leftUnitor_naturality evA]
    monoidal
  have hR : uncurry (ePreComp (V := V) (curry' (λ_ a).hom) b) = ((λ_ a).hom ▷ A) ≫ evA := by
    dsimp only [ePreComp]
    -- Unfold self-enriched `eComp` to `MonoidalClosed.comp`.
    change uncurry ((λ_ A).inv ≫ (curry' (λ_ a).hom ▷ A) ≫
        MonoidalClosed.comp (𝟙_ V ⊗ a) a b) = _
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_monoidalClosed_comp,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
      uncurry_curry'_eq]
    monoidal
  exact hL.trans hR.symm

private lemma vhatVMonoidal_vRightUnitor_naturality (a b : V) :
    (ρ_ ((ihom a).obj b)).inv ≫ ((ihom a).obj b ◁ eId V (𝟙_ V)) ≫
      vhatTensorHom a b (𝟙_ V) (𝟙_ V) ≫
      ePostComp (V := V) (a ⊗ 𝟙_ V) (ForgetEnrichment.homTo V (vhatIsoOfIso (ρ_ b)).hom) =
    ePreComp (V := V) (ForgetEnrichment.homTo V (vhatIsoOfIso (ρ_ a)).hom) b := by
  apply uncurry_injective
  let A := (ihom a).obj b
  let evA : a ⊗ A ⟶ b := (ihom.ev a).app b
  have hL : uncurry ((ρ_ A).inv ≫ (A ◁ eId V (𝟙_ V)) ≫ vhatTensorHom a b (𝟙_ V) (𝟙_ V) ≫
        ePostComp (V := V) (a ⊗ 𝟙_ V) (curry' (ρ_ b).hom)) =
      ((ρ_ a).hom ▷ A) ≫ evA := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_comp_ePostComp_vhat,
      uncurry_vhatTensorHom, uncurry'_curry']
    have h1 : ((a ⊗ 𝟙_ V) ◁ (A ◁ MonoidalClosed.id (𝟙_ V))) ≫
          (α_ (a ⊗ 𝟙_ V) A ((ihom (𝟙_ V)).obj (𝟙_ V))).inv ≫
          (((α_ a (𝟙_ V) A).hom ≫ (a ◁ (β_ (𝟙_ V) A).hom) ≫
            (α_ a A (𝟙_ V)).inv ≫ (evA ▷ 𝟙_ V)) ▷ ((ihom (𝟙_ V)).obj (𝟙_ V))) ≫
          (α_ b (𝟙_ V) ((ihom (𝟙_ V)).obj (𝟙_ V))).hom ≫
          (b ◁ (ihom.ev (𝟙_ V)).app (𝟙_ V)) =
        (α_ (a ⊗ 𝟙_ V) A (𝟙_ V)).inv ≫
          (((α_ a (𝟙_ V) A).hom ≫ (a ◁ (β_ (𝟙_ V) A).hom) ≫
            (α_ a A (𝟙_ V)).inv ≫ (evA ▷ 𝟙_ V)) ▷ 𝟙_ V) ≫
          (α_ b (𝟙_ V) (𝟙_ V)).hom ≫ (b ◁ (ρ_ (𝟙_ V)).hom) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
        uncurry_monoidalClosed_id]
    -- Unfold self-enriched `eId V (𝟙_ V)` to `MonoidalClosed.id (𝟙_ V)`.
    change ((a ⊗ 𝟙_ V) ◁ (ρ_ A).inv) ≫ ((a ⊗ 𝟙_ V) ◁ (A ◁ MonoidalClosed.id (𝟙_ V))) ≫ _ = _
    simp only [Category.assoc]
    rw [reassoc_of% h1, braiding_tensorUnit_left A]
    monoidal
  have hR : uncurry (ePreComp (V := V) (curry' (ρ_ a).hom) b) = ((ρ_ a).hom ▷ A) ≫ evA := by
    dsimp only [ePreComp]
    -- Unfold self-enriched `eComp` to `MonoidalClosed.comp`.
    change uncurry ((λ_ A).inv ≫ (curry' (ρ_ a).hom ▷ A) ≫
        MonoidalClosed.comp (a ⊗ 𝟙_ V) a b) = _
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_monoidalClosed_comp,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
      uncurry_curry'_eq]
    monoidal
  exact hL.trans hR.symm

private lemma vhatVMonoidal_vPentagon (a b c d : V) :
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V (vhatIsoOfIso (α_ a b c)).hom ⊗ₘ eId V d) ≫
        vhatTensorHom ((a ⊗ b) ⊗ c) (a ⊗ (b ⊗ c)) d d) :
        ForgetEnrichment.of V (((a ⊗ b) ⊗ c) ⊗ d) ⟶
          ForgetEnrichment.of V ((a ⊗ (b ⊗ c)) ⊗ d)) ≫
      (vhatIsoOfIso (α_ a (b ⊗ c) d)).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V a ⊗ₘ ForgetEnrichment.homTo V (vhatIsoOfIso (α_ b c d)).hom) ≫
        vhatTensorHom a a ((b ⊗ c) ⊗ d) (b ⊗ (c ⊗ d))) :
        ForgetEnrichment.of V (a ⊗ ((b ⊗ c) ⊗ d)) ⟶
          ForgetEnrichment.of V (a ⊗ (b ⊗ (c ⊗ d)))) =
    (vhatIsoOfIso (α_ (a ⊗ b) c d)).hom ≫ (vhatIsoOfIso (α_ a b (c ⊗ d))).hom := by
  apply (vhatForgetEquiv V).functor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  have hL : (vhatForgetEquiv V).functor.map
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (curry' (X := (a ⊗ b) ⊗ c) (α_ a b c).hom ⊗ₘ eId V d) ≫
          vhatTensorHom ((a ⊗ b) ⊗ c) (a ⊗ (b ⊗ c)) d d) :
          ForgetEnrichment.of V (((a ⊗ b) ⊗ c) ⊗ d) ⟶
            ForgetEnrichment.of V ((a ⊗ (b ⊗ c)) ⊗ d)) = (α_ a b c).hom ▷ d := by
    -- Unfold `(vhatForgetEquiv V).functor.map` to `uncurry'`.
    change uncurry' ((λ_ (𝟙_ V)).inv ≫
      (curry' (X := (a ⊗ b) ⊗ c) (α_ a b c).hom ⊗ₘ eId V d) ≫
      vhatTensorHom ((a ⊗ b) ⊗ c) (a ⊗ (b ⊗ c)) d d) = (α_ a b c).hom ▷ d
    rw [← curry'_id_eq_eId d, vhatForgetEquiv_inverse_map_tensorHom, uncurry'_curry',
      tensorHom_id]
  have hR : (vhatForgetEquiv V).functor.map
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V a ⊗ₘ curry' (X := (b ⊗ c) ⊗ d) (α_ b c d).hom) ≫
          vhatTensorHom a a ((b ⊗ c) ⊗ d) (b ⊗ (c ⊗ d))) :
          ForgetEnrichment.of V (a ⊗ ((b ⊗ c) ⊗ d)) ⟶
            ForgetEnrichment.of V (a ⊗ (b ⊗ (c ⊗ d)))) = a ◁ (α_ b c d).hom := by
    -- Unfold `(vhatForgetEquiv V).functor.map` to `uncurry'`.
    change uncurry' ((λ_ (𝟙_ V)).inv ≫
      (eId V a ⊗ₘ curry' (X := (b ⊗ c) ⊗ d) (α_ b c d).hom) ≫
      vhatTensorHom a a ((b ⊗ c) ⊗ d) (b ⊗ (c ⊗ d))) = a ◁ (α_ b c d).hom
    rw [← curry'_id_eq_eId a, vhatForgetEquiv_inverse_map_tensorHom, uncurry'_curry',
      id_tensorHom]
  have hA : ∀ x y z : V, (vhatForgetEquiv V).functor.map (vhatIsoOfIso (α_ x y z)).hom =
      (α_ x y z).hom := fun x y z => uncurry'_curry' (α_ x y z).hom
  have hto : ∀ {x y : V} (e : x ≅ y),
      ForgetEnrichment.homTo V (vhatIsoOfIso e).hom = curry' (X := x) e.hom := fun _ =>
    ForgetEnrichment.homTo_homOf V _
  rw [hto, hto, hL, hR, hA, hA, hA]
  exact pentagon a b c d

private lemma vhatVMonoidal_vTriangle (a b : V) :
    (vhatIsoOfIso (α_ a (𝟙_ V) b)).hom ≫
      (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
        (eId V a ⊗ₘ ForgetEnrichment.homTo V (vhatIsoOfIso (λ_ b)).hom) ≫
        vhatTensorHom a a (𝟙_ V ⊗ b) b) :
        ForgetEnrichment.of V (a ⊗ (𝟙_ V ⊗ b)) ⟶ ForgetEnrichment.of V (a ⊗ b)) =
    (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V (vhatIsoOfIso (ρ_ a)).hom ⊗ₘ eId V b) ≫
      vhatTensorHom (a ⊗ 𝟙_ V) a b b) :
      ForgetEnrichment.of V ((a ⊗ 𝟙_ V) ⊗ b) ⟶ ForgetEnrichment.of V (a ⊗ b)) := by
  apply (vhatForgetEquiv V).functor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  have hL : (vhatForgetEquiv V).functor.map
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (eId V a ⊗ₘ curry' (X := 𝟙_ V ⊗ b) (λ_ b).hom) ≫
          vhatTensorHom a a (𝟙_ V ⊗ b) b) :
          ForgetEnrichment.of V (a ⊗ (𝟙_ V ⊗ b)) ⟶ ForgetEnrichment.of V (a ⊗ b)) =
      a ◁ (λ_ b).hom := by
    -- Unfold `(vhatForgetEquiv V).functor.map` to `uncurry'`.
    change uncurry' ((λ_ (𝟙_ V)).inv ≫
      (eId V a ⊗ₘ curry' (X := 𝟙_ V ⊗ b) (λ_ b).hom) ≫
      vhatTensorHom a a (𝟙_ V ⊗ b) b) = a ◁ (λ_ b).hom
    rw [← curry'_id_eq_eId a, vhatForgetEquiv_inverse_map_tensorHom, uncurry'_curry',
      id_tensorHom]
  have hR : (vhatForgetEquiv V).functor.map
        (ForgetEnrichment.homOf V ((λ_ (𝟙_ V)).inv ≫
          (curry' (X := a ⊗ 𝟙_ V) (ρ_ a).hom ⊗ₘ eId V b) ≫
          vhatTensorHom (a ⊗ 𝟙_ V) a b b) :
          ForgetEnrichment.of V ((a ⊗ 𝟙_ V) ⊗ b) ⟶ ForgetEnrichment.of V (a ⊗ b)) =
      (ρ_ a).hom ▷ b := by
    -- Unfold `(vhatForgetEquiv V).functor.map` to `uncurry'`.
    change uncurry' ((λ_ (𝟙_ V)).inv ≫
      (curry' (X := a ⊗ 𝟙_ V) (ρ_ a).hom ⊗ₘ eId V b) ≫
      vhatTensorHom (a ⊗ 𝟙_ V) a b b) = (ρ_ a).hom ▷ b
    rw [← curry'_id_eq_eId b, vhatForgetEquiv_inverse_map_tensorHom, uncurry'_curry',
      tensorHom_id]
  have hA : (vhatForgetEquiv V).functor.map (vhatIsoOfIso (α_ a (𝟙_ V) b)).hom =
      (α_ a (𝟙_ V) b).hom := uncurry'_curry' (α_ a (𝟙_ V) b).hom
  have hto : ∀ {x y : V} (e : x ≅ y),
      ForgetEnrichment.homTo V (vhatIsoOfIso e).hom = curry' (X := x) e.hom := fun _ =>
    ForgetEnrichment.homTo_homOf V _
  rw [hto, hto, hL, hR, hA]
  exact triangle a b

/-- Example 6.2 (`ex:SelfEnrichedVMonoidal`): When `V` is braided monoidal closed, the
self-enriched category `V̂` is a `V`-monoidal category. -/
@[expose, instance_reducible]
noncomputable def vhatVMonoidal : VMonoidalCategory V V where
  vUnit := 𝟙_ V
  vTensorObj u v := u ⊗ v
  vTensorHom := vhatTensorHom
  vTensorHom_id a b := by
    have h := vhatForgetEquiv_inverse_map_tensorHom (V := V) (𝟙 a) (𝟙 b)
    rw [curry'_id_eq_eId, curry'_id_eq_eId, tensorHom_id, id_whiskerRight, curry'_id_eq_eId] at h
    exact h
  vTensorHom_comp a b c d e f := by exact vhatVMonoidal_vTensorHom_comp a b c d e f
  vAssociator a b c := vhatIsoOfIso (α_ a b c)
  vLeftUnitor a := vhatIsoOfIso (λ_ a)
  vRightUnitor a := vhatIsoOfIso (ρ_ a)
  vAssociator_naturality a₁ b₁ c₁ a₂ b₂ c₂ := by
    exact vhatVMonoidal_vAssociator_naturality a₁ b₁ c₁ a₂ b₂ c₂
  vLeftUnitor_naturality a b := by exact vhatVMonoidal_vLeftUnitor_naturality a b
  vRightUnitor_naturality a b := by exact vhatVMonoidal_vRightUnitor_naturality a b
  vPentagon a b c d := by exact vhatVMonoidal_vPentagon a b c d
  vTriangle a b := by exact vhatVMonoidal_vTriangle a b

/-- The identification `vhatForgetEquiv V : ForgetEnrichment V V ≌ V` is strict monoidal
when `V̂` is equipped with `vhatVMonoidal`. -/
@[instance_reducible]
noncomputable def vhatForgetEquivFunctorMonoidal :
    letI : VMonoidalCategory V V := vhatVMonoidal (V := V)
    (vhatForgetEquiv V).functor.Monoidal :=
  letI : VMonoidalCategory V V := vhatVMonoidal (V := V)
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ V)
      μIso := fun X Y => Iso.refl (ForgetEnrichment.to V X ⊗ ForgetEnrichment.to V Y)
      μIso_hom_natural_left := fun f Y => by
        dsimp only [vhatForgetEquiv_functor_obj, vhatForgetEquiv_functor_map, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, forgetEnrichment_homTo_whiskerRight,
          ← curry'_id_eq_eId (ForgetEnrichment.to V Y)]
        have h := vhatForgetEquiv_inverse_map_tensorHom (V := V)
          (uncurry' (ForgetEnrichment.homTo V f)) (𝟙 (ForgetEnrichment.to V Y))
        rw [curry'_uncurry'] at h
        -- Unfold `vTensorHom` in `vhatVMonoidal` to `vhatTensorHom`.
        change _ = uncurry' ((λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V f ⊗ₘ curry' (𝟙 (ForgetEnrichment.to V Y))) ≫
          vhatTensorHom _ _ _ _)
        rw [h, uncurry'_curry', tensorHom_id]
      μIso_hom_natural_right := fun X g => by
        dsimp only [vhatForgetEquiv_functor_obj, vhatForgetEquiv_functor_map, Iso.refl_hom]
        rw [Category.comp_id, Category.id_comp, forgetEnrichment_homTo_whiskerLeft,
          ← curry'_id_eq_eId (ForgetEnrichment.to V X)]
        have h := vhatForgetEquiv_inverse_map_tensorHom (V := V)
          (𝟙 (ForgetEnrichment.to V X)) (uncurry' (ForgetEnrichment.homTo V g))
        rw [curry'_uncurry'] at h
        -- Unfold `vTensorHom` in `vhatVMonoidal` to `vhatTensorHom`.
        change _ = uncurry' ((λ_ (𝟙_ V)).inv ≫
          (curry' (𝟙 (ForgetEnrichment.to V X)) ⊗ₘ ForgetEnrichment.homTo V g) ≫
          vhatTensorHom _ _ _ _)
        rw [h, uncurry'_curry', id_tensorHom]
      associativity := fun X Y Z => by
        dsimp only [vhatForgetEquiv_functor_obj, vhatForgetEquiv_functor_map, Iso.refl_hom]
        rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
          Category.comp_id]
        exact uncurry'_curry' (α_ _ _ _).hom
      left_unitality := fun X => by
        dsimp only [vhatForgetEquiv_functor_obj, vhatForgetEquiv_functor_map, Iso.refl_hom]
        rw [id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (uncurry'_curry' (λ_ _).hom).symm
      right_unitality := fun X => by
        dsimp only [vhatForgetEquiv_functor_obj, vhatForgetEquiv_functor_map, Iso.refl_hom]
        rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (uncurry'_curry' (ρ_ _).hom).symm }

end VHatVMonoidal

end VMonoidalDef

end

end Papers.arxiv_1809_09782
