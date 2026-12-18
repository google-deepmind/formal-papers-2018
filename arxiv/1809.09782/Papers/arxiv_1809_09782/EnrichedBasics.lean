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

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Enriched natural transformations, representables, `V`-adjunctions, and tensored `V`-categories

This file formalizes Sections 2.2, 2.3, 2.5, and 2.6 of Morrison--Penneys--Plavnik
(arXiv:1809.09782v1):
- Definition 2.9 (`VNatTrans`): `1_V`-graded `V`-natural transformations, `V`-natural isomorphisms
  (`VNatIso`), and `V`-equivalences (`VEquivalence`);
- Example 2.11 (`vhatForgetEquiv`): identification `V̂^V ≌ V`;
- Examples 2.8 and 2.13 and Lemma 2.14 (`vRepFunctor`, `repFunctor`, `vRepFunctorForgetIso`);
- Definition 2.15 (`VNatTrans.forget`);
- Definition 2.16 (`VAdjunction`), Remark 2.19 (`VAdjunction.toForgetAdjunction`, Eq. 2.10),
  and Lemma 2.21 (`promoteToVAdjunction`);
- Example 2.22 (`tensorLeftVFunctor`, `tensorLeftVAdj`);
- Definition 2.23 (`IsTensored`) and Definition 3.1 (`IsOplaxTensored`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD uE

section ClosedHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

/-- Uncurrying the self-enrichment identity morphism `MonoidalClosed.id x` gives `(ρ_ x).hom`. -/
@[simp]
lemma uncurry_monoidalClosed_id (x : V) :
    uncurry (MonoidalClosed.id x) = (ρ_ x).hom := by
  rw [MonoidalClosed.id_eq, uncurry_curry]

/-- Uncurrying the self-enrichment composition morphism `MonoidalClosed.comp x y z`. -/
lemma uncurry_monoidalClosed_comp (x y z : V) :
    uncurry (MonoidalClosed.comp x y z) =
      (α_ x ((ihom x).obj y) ((ihom y).obj z)).inv ≫
        (ihom.ev x).app y ▷ ((ihom y).obj z) ≫ (ihom.ev y).app z := by
  rw [MonoidalClosed.comp_eq, uncurry_curry, compTranspose_eq]

/-- Key mate identity for self-enrichment composition:
`uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp x y z) = (α_ x u v).inv ≫ uncurry f ▷ v ≫ uncurry g`. -/
lemma uncurry_tensor_monoidalClosed_comp {x y z u v : V}
    (f : u ⟶ (ihom x).obj y) (g : v ⟶ (ihom y).obj z) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp x y z) =
      (α_ x u v).inv ≫ uncurry f ▷ v ≫ uncurry g := by
  rw [uncurry_natural_left, uncurry_monoidalClosed_comp, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
    whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [← uncurry_eq]

end ClosedHelpers

section EnrichedHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]

/-- Extensionality for morphisms in `ForgetEnrichment V C` via `ForgetEnrichment.homTo V`. -/
lemma forgetEnrichment_hom_ext {X Y : ForgetEnrichment V C} {f g : X ⟶ Y}
    (h : ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g) : f = g := by
  rw [← ForgetEnrichment.homOf_homTo V f, h, ForgetEnrichment.homOf_homTo V g]

/-- Post-composition by a `𝟙_ V`-shaped morphism `f : 𝟙_ V ⟶ (b ⟶[V] c)` on hom-objects. -/
@[expose]
def ePostComp (a : C) {b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (a ⟶[V] b) ⟶ (a ⟶[V] c) :=
  (ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ f ≫ eComp V a b c

/-- Pre-composition by a `𝟙_ V`-shaped morphism `f : 𝟙_ V ⟶ (a ⟶[V] b)` on hom-objects. -/
@[expose]
def ePreComp {a b : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (c : C) :
    (b ⟶[V] c) ⟶ (a ⟶[V] c) :=
  (λ_ (b ⟶[V] c)).inv ≫ f ▷ (b ⟶[V] c) ≫ eComp V a b c

@[simp]
lemma ePostComp_eId (a b : C) : ePostComp (V := V) a (eId V b) = 𝟙 (a ⟶[V] b) :=
  e_comp_id V a b

@[simp]
lemma ePreComp_eId (a b : C) : ePreComp (V := V) (eId V a) b = 𝟙 (a ⟶[V] b) :=
  e_id_comp V a b

@[simp, reassoc]
lemma ePostComp_comp (a : C) {b c d : C}
    (f : 𝟙_ V ⟶ (b ⟶[V] c)) (g : 𝟙_ V ⟶ (c ⟶[V] d)) :
    ePostComp (V := V) a ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V b c d) =
      ePostComp (V := V) a f ≫ ePostComp (V := V) a g := by
  simp only [ePostComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← e_assoc]
  have h1 : (ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ (λ_ (𝟙_ V)).inv ≫
      (a ⟶[V] b) ◁ (f ⊗ₘ g) ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).inv =
      (ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ f ≫ (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv ≫
      ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ◁ g := by
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right, associator_inv_naturality_middle_assoc]
    have hcoh : (ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ (λ_ (𝟙_ V)).inv ≫
        (α_ (a ⟶[V] b) (𝟙_ V) (𝟙_ V)).inv =
        (ρ_ (a ⟶[V] b)).inv ≫ (ρ_ ((a ⟶[V] b) ⊗ 𝟙_ V)).inv := by monoidal
    rw [reassoc_of% hcoh, ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% h1, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

@[simp, reassoc]
lemma ePreComp_comp {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) (d : C) :
    ePreComp (V := V) ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V a b c) d =
      ePreComp (V := V) g d ≫ ePreComp (V := V) f d := by
  simp only [ePreComp, comp_whiskerRight, Category.assoc]
  have he : eComp V a b c ▷ (c ⟶[V] d) ≫ eComp V a c d =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom ≫
        (a ⟶[V] b) ◁ eComp V b c d ≫ eComp V a b d := by
    rw [← Iso.inv_comp_eq, e_assoc]
  rw [he]
  have h1 : (λ_ (c ⟶[V] d)).inv ≫ (λ_ (𝟙_ V)).inv ▷ (c ⟶[V] d) ≫
      (f ⊗ₘ g) ▷ (c ⟶[V] d) ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom =
      (λ_ (c ⟶[V] d)).inv ≫ g ▷ (c ⟶[V] d) ≫ (λ_ ((b ⟶[V] c) ⊗ (c ⟶[V] d))).inv ≫
      f ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d)) := by
    rw [tensorHom_def', comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left, associator_naturality_middle_assoc]
    have hcoh : (λ_ (c ⟶[V] d)).inv ≫ (λ_ (𝟙_ V)).inv ▷ (c ⟶[V] d) ≫
        (α_ (𝟙_ V) (𝟙_ V) (c ⟶[V] d)).hom =
        (λ_ (c ⟶[V] d)).inv ≫ (λ_ (𝟙_ V ⊗ (c ⟶[V] d))).inv := by monoidal
    rw [reassoc_of% hcoh, ← leftUnitor_inv_naturality_assoc]
  rw [reassoc_of% h1, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

@[reassoc]
lemma ePreComp_ePostComp {a b c d : C}
    (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (c ⟶[V] d)) :
    ePreComp (V := V) f c ≫ ePostComp (V := V) a g =
      ePostComp (V := V) b g ≫ ePreComp (V := V) f d := by
  simp only [ePreComp, ePostComp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc]
  rw [← whisker_exchange_assoc]
  rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc]
  rw [whisker_exchange_assoc]
  have h1 : (λ_ (b ⟶[V] c)).inv ≫ (ρ_ (𝟙_ V ⊗ (b ⟶[V] c))).inv ≫
      (f ▷ (b ⟶[V] c)) ▷ 𝟙_ V ≫ ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ◁ g ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom =
      (ρ_ (b ⟶[V] c)).inv ≫ (λ_ ((b ⟶[V] c) ⊗ 𝟙_ V)).inv ≫
      𝟙_ V ◁ ((b ⟶[V] c) ◁ g) ≫ f ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d)) := by
    rw [associator_naturality_right, associator_naturality_left_assoc]
    rw [whisker_exchange]
    have hcoh : (λ_ (b ⟶[V] c)).inv ≫ (ρ_ (𝟙_ V ⊗ (b ⟶[V] c))).inv ≫
        (α_ (𝟙_ V) (b ⟶[V] c) (𝟙_ V)).hom =
        (ρ_ (b ⟶[V] c)).inv ≫ (λ_ ((b ⟶[V] c) ⊗ 𝟙_ V)).inv := by monoidal
    rw [reassoc_of% hcoh]
  have h2 : (λ_ (b ⟶[V] c)).inv ≫ (ρ_ (𝟙_ V ⊗ (b ⟶[V] c))).inv ≫
      (f ▷ (b ⟶[V] c)) ▷ 𝟙_ V ≫ ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ◁ g =
      (ρ_ (b ⟶[V] c)).inv ≫ (λ_ ((b ⟶[V] c) ⊗ 𝟙_ V)).inv ≫
      𝟙_ V ◁ ((b ⟶[V] c) ◁ g) ≫ f ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d)) ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).inv := by
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv]
    simpa only [Category.assoc] using h1
  rw [← whisker_exchange_assoc, reassoc_of% h2]
  simp only [e_assoc]
  rw [← whisker_exchange_assoc]

@[reassoc]
lemma eComp_ePostComp (a b c d : C) (g : 𝟙_ V ⟶ (c ⟶[V] d)) :
    eComp V a b c ≫ ePostComp (V := V) a g =
      (a ⟶[V] b) ◁ ePostComp (V := V) b g ≫ eComp V a b d := by
  simp only [ePostComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← e_assoc]
  have hcoh : (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv ≫
      ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ◁ g ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom =
      (a ⟶[V] b) ◁ (ρ_ (b ⟶[V] c)).inv ≫ (a ⟶[V] b) ◁ ((b ⟶[V] c) ◁ g) := by
    rw [associator_naturality_right]
    have h0 : (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (𝟙_ V)).hom =
        (a ⟶[V] b) ◁ (ρ_ (b ⟶[V] c)).inv := by monoidal
    rw [reassoc_of% h0]
  have hcoh' : (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv ≫ ((a ⟶[V] b) ⊗ (b ⟶[V] c)) ◁ g =
      (a ⟶[V] b) ◁ (ρ_ (b ⟶[V] c)).inv ≫ (a ⟶[V] b) ◁ ((b ⟶[V] c) ◁ g) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    simpa only [Category.assoc] using hcoh
  rw [reassoc_of% hcoh']

@[reassoc]
lemma eComp_ePreComp (a b c d : C) (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    eComp V b c d ≫ ePreComp (V := V) f d =
      ePreComp (V := V) f c ▷ (c ⟶[V] d) ≫ eComp V a c d := by
  simp only [ePreComp, comp_whiskerRight, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have he : eComp V a b c ▷ (c ⟶[V] d) ≫ eComp V a c d =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom ≫
        (a ⟶[V] b) ◁ eComp V b c d ≫ eComp V a b d := by
    rw [← Iso.inv_comp_eq, e_assoc]
  rw [he]
  have hcoh : (λ_ ((b ⟶[V] c) ⊗ (c ⟶[V] d))).inv ≫
      f ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d)) ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).inv =
      (λ_ (b ⟶[V] c)).inv ▷ (c ⟶[V] d) ≫ (f ▷ (b ⟶[V] c)) ▷ (c ⟶[V] d) := by
    rw [associator_inv_naturality_left]
    have h0 : (λ_ ((b ⟶[V] c) ⊗ (c ⟶[V] d))).inv ≫ (α_ (𝟙_ V) (b ⟶[V] c) (c ⟶[V] d)).inv =
        (λ_ (b ⟶[V] c)).inv ▷ (c ⟶[V] d) := by monoidal
    rw [reassoc_of% h0]
  have hcoh' : (λ_ ((b ⟶[V] c) ⊗ (c ⟶[V] d))).inv ≫ f ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d)) =
      (λ_ (b ⟶[V] c)).inv ▷ (c ⟶[V] d) ≫ (f ▷ (b ⟶[V] c)) ▷ (c ⟶[V] d) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    simpa only [Category.assoc] using hcoh
  rw [reassoc_of% hcoh']

end EnrichedHelpers

section VNatTrans

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]
variable {D : Type uD} [EnrichedCategory V D]
variable {E : Type uE} [EnrichedCategory V E]

/-- Definition 2.9 (Eq. 2.2): A `1_V`-graded `V`-natural transformation `σ : F ⇒ G` between
`V`-functors `F, G : C → D`. -/
@[ext]
structure VNatTrans (F G : EnrichedFunctor V C D) where
  /-- Component at `a : C`, as a morphism `𝟙_ V ⟶ (F.obj a ⟶[V] G.obj a)`. -/
  app (a : C) : 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj a)
  /-- `V`-naturality (Eq. 2.2): `F_{a→b} ≫ ePostComp (σ b) = G_{a→b} ≫ ePreComp (σ a)`. -/
  naturality (a b : C) :
      F.map a b ≫ ePostComp (V := V) (F.obj a) (app b) =
        G.map a b ≫ ePreComp (V := V) (app a) (G.obj b) := by
    cat_disch

attribute [reassoc (attr := simp)] VNatTrans.naturality

/-- Equivalence between `VNatTrans.naturality` and the tensor-product diagram Eq. (2.2) in the
paper. -/
lemma VNatTrans.naturality_tensor {F G : EnrichedFunctor V C D} (σ : VNatTrans F G) (a b : C) :
    (ρ_ (a ⟶[V] b)).inv ≫ (F.map a b ⊗ₘ σ.app b) ≫ eComp V (F.obj a) (F.obj b) (G.obj b) =
      (λ_ (a ⟶[V] b)).inv ≫ (σ.app a ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b) := by
  have h := σ.naturality a b
  simp only [ePostComp, ePreComp] at h
  rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, h]
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-- Constructor for `VNatTrans` from the tensor-product diagram Eq. (2.2). -/
@[expose]
def VNatTrans.ofTensor {F G : EnrichedFunctor V C D}
    (app : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj a))
    (nat : ∀ a b : C,
      (ρ_ (a ⟶[V] b)).inv ≫ (F.map a b ⊗ₘ app b) ≫ eComp V (F.obj a) (F.obj b) (G.obj b) =
        (λ_ (a ⟶[V] b)).inv ≫ (app a ⊗ₘ G.map a b) ≫ eComp V (F.obj a) (G.obj a) (G.obj b)) :
    VNatTrans F G where
  app := app
  naturality a b := by
    have h := nat a b
    simp only [ePostComp, ePreComp]
    rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc] at h
    rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc] at h
    exact h

namespace VNatTrans

/-- The identity `1_V`-graded `V`-natural transformation. -/
@[expose]
def id (F : EnrichedFunctor V C D) : VNatTrans F F where
  app a := eId V (F.obj a)
  naturality a b := by simp

/-- Vertical composition of `1_V`-graded `V`-natural transformations. -/
@[expose]
def comp {F G H : EnrichedFunctor V C D} (σ : VNatTrans F G) (τ : VNatTrans G H) :
    VNatTrans F H where
  app a := (λ_ (𝟙_ V)).inv ≫ (σ.app a ⊗ₘ τ.app a) ≫ eComp V (F.obj a) (G.obj a) (H.obj a)
  naturality a b := by
    rw [ePostComp_comp, ePreComp_comp, σ.naturality_assoc, ePreComp_ePostComp,
      ← Category.assoc, τ.naturality, Category.assoc]

/-- Left whiskering of a `V`-natural transformation by a `V`-functor. -/
@[expose]
def whiskerLeft (F : EnrichedFunctor V C D) {G H : EnrichedFunctor V D E}
    (σ : VNatTrans G H) : VNatTrans (F.comp V G) (F.comp V H) where
  app a := σ.app (F.obj a)
  naturality a b := by
    change (F.map a b ≫ G.map (F.obj a) (F.obj b)) ≫ -- unfold `ePostComp`/`ePreComp`
        ePostComp (V := V) (G.obj (F.obj a)) (σ.app (F.obj b)) =
      (F.map a b ≫ H.map (F.obj a) (F.obj b)) ≫
        ePreComp (V := V) (σ.app (F.obj a)) (H.obj (F.obj b))
    rw [Category.assoc, σ.naturality, Category.assoc]

/-- Right whiskering of a `V`-natural transformation by a `V`-functor. -/
@[expose]
def whiskerRight {F G : EnrichedFunctor V C D} (σ : VNatTrans F G)
    (H : EnrichedFunctor V D E) : VNatTrans (F.comp V H) (G.comp V H) where
  app a := σ.app a ≫ H.map (F.obj a) (G.obj a)
  naturality a b := by
    change (F.map a b ≫ H.map (F.obj a) (F.obj b)) ≫ -- unfold `ePostComp`/`ePreComp`
        ePostComp (V := V) (H.obj (F.obj a)) (σ.app b ≫ H.map (F.obj b) (G.obj b)) =
      (G.map a b ≫ H.map (G.obj a) (G.obj b)) ≫
        ePreComp (V := V) (σ.app a ≫ H.map (F.obj a) (G.obj a)) (H.obj (G.obj b))
    have hL : (F.map a b ≫ H.map (F.obj a) (F.obj b)) ≫
        ePostComp (V := V) (H.obj (F.obj a)) (σ.app b ≫ H.map (F.obj b) (G.obj b)) =
        (F.map a b ≫ ePostComp (V := V) (F.obj a) (σ.app b)) ≫ H.map (F.obj a) (G.obj b) := by
      simp only [ePostComp, Category.assoc]
      rw [H.map_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    have hR : (G.map a b ≫ H.map (G.obj a) (G.obj b)) ≫
        ePreComp (V := V) (σ.app a ≫ H.map (F.obj a) (G.obj a)) (H.obj (G.obj b)) =
        (G.map a b ≫ ePreComp (V := V) (σ.app a) (G.obj b)) ≫ H.map (F.obj a) (G.obj b) := by
      simp only [ePreComp, Category.assoc]
      rw [H.map_comp, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [hL, hR, σ.naturality]

/-- Definition 2.15: The underlying natural transformation `σ^V : F^V ⟶ G^V`. -/
@[expose]
def forget {F G : EnrichedFunctor V C D} (σ : VNatTrans F G) : F.forget ⟶ G.forget where
  app a := ForgetEnrichment.homOf V (σ.app (ForgetEnrichment.to V a))
  naturality a b f := by
    apply forgetEnrichment_hom_ext (V := V)
    have h := σ.naturality_tensor (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
    have h' := congrArg (fun k => ForgetEnrichment.homTo V f ≫ k) h
    let a' := ForgetEnrichment.to V a
    let b' := ForgetEnrichment.to V b
    change ((λ_ (𝟙_ V)).inv ≫ -- unfold `ForgetEnrichment` hom
        ((ForgetEnrichment.homTo V f ≫ F.map a' b') ⊗ₘ σ.app b')) ≫ eComp V _ _ _ =
      ((λ_ (𝟙_ V)).inv ≫
        (σ.app a' ⊗ₘ (ForgetEnrichment.homTo V f ≫ G.map a' b'))) ≫ eComp V _ _ _
    simp only [Category.assoc]
    have hL : (λ_ (𝟙_ V)).inv ≫
        ((ForgetEnrichment.homTo V f ≫ F.map a' b') ⊗ₘ σ.app b') =
        ForgetEnrichment.homTo V f ≫ (ρ_ _).inv ≫ (F.map a' b' ⊗ₘ σ.app b') := by
      rw [tensorHom_def, tensorHom_def, comp_whiskerRight_assoc]
      have h0 : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
      rw [h0, ← rightUnitor_inv_naturality_assoc]
    have hR : (λ_ (𝟙_ V)).inv ≫
        (σ.app a' ⊗ₘ (ForgetEnrichment.homTo V f ≫ G.map a' b')) =
        ForgetEnrichment.homTo V f ≫ (λ_ _).inv ≫ (σ.app a' ⊗ₘ G.map a' b') := by
      rw [tensorHom_def', tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc]
      rw [← leftUnitor_inv_naturality_assoc]
    rw [reassoc_of% hL, reassoc_of% hR]
    exact h'

@[simp]
lemma homTo_forget_app {F G : EnrichedFunctor V C D} (σ : VNatTrans F G)
    (a : ForgetEnrichment V C) :
    ForgetEnrichment.homTo V (σ.forget.app a) = σ.app (ForgetEnrichment.to V a) :=
  rfl

/-- A `1_V`-graded `V`-natural transformation whose components are isomorphisms in `D^V` has an
inverse `1_V`-graded `V`-natural transformation. -/
noncomputable def invOfIsIso {F G : EnrichedFunctor V C D} (σ : VNatTrans F G)
    (h : ∀ a : C, IsIso (ForgetEnrichment.homOf V (σ.app a))) : VNatTrans G F where
  app a :=
    letI := h a
    ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app a)))
  naturality a b := by
    have := h
    have hleft : ∀ x y : C,
        ePostComp (V := V) (F.obj x) (σ.app y) ≫
          ePostComp (V := V) (F.obj x)
            (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app y)))) =
        𝟙 (F.obj x ⟶[V] F.obj y) := by
      intro x y
      rw [← ePostComp_comp]
      have h1 : (λ_ (𝟙_ V)).inv ≫
          (σ.app y ⊗ₘ ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app y)))) ≫
          eComp V _ _ _ = eId V (F.obj y) := by
        have h2 := congrArg (ForgetEnrichment.homTo V)
          (IsIso.hom_inv_id (ForgetEnrichment.homOf V (σ.app y)))
        simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_id, Category.assoc] at h2
        exact h2
      rw [h1, ePostComp_eId]
    have hright : ∀ x y : C,
        ePreComp (V := V) (σ.app x) (G.obj y) ≫
          ePreComp (V := V)
            (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app x)))) (G.obj y) =
        𝟙 (G.obj x ⟶[V] G.obj y) := by
      intro x y
      rw [← ePreComp_comp]
      have h1 : (λ_ (𝟙_ V)).inv ≫
          (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app x))) ⊗ₘ σ.app x) ≫
          eComp V (G.obj x) (F.obj x) (G.obj x) = eId V (G.obj x) := by
        have h2 := congrArg (ForgetEnrichment.homTo V)
          (IsIso.inv_hom_id (ForgetEnrichment.homOf V (σ.app x)))
        simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_id, Category.assoc] at h2
        exact h2
      dsimp only [ForgetEnrichment.to_of]
      rw [h1, ePreComp_eId]
    calc
      G.map a b ≫ ePostComp (V := V) (G.obj a)
            (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app b))))
        = G.map a b ≫ (ePreComp (V := V) (σ.app a) (G.obj b) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app a)))) (G.obj b)) ≫
            ePostComp (V := V) (G.obj a)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app b)))) := by
          rw [hright, Category.id_comp]
      _ = (G.map a b ≫ ePreComp (V := V) (σ.app a) (G.obj b)) ≫
            ePostComp (V := V) (F.obj a)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app b)))) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app a)))) (F.obj b) := by
          simp only [Category.assoc]
          congr 2
          exact ePreComp_ePostComp _ _
      _ = (F.map a b ≫ ePostComp (V := V) (F.obj a) (σ.app b)) ≫
            ePostComp (V := V) (F.obj a)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app b)))) ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app a)))) (F.obj b) := by
          rw [σ.naturality]
      _ = F.map a b ≫
            ePreComp (V := V)
              (ForgetEnrichment.homTo V (inv (ForgetEnrichment.homOf V (σ.app a)))) (F.obj b) := by
          rw [Category.assoc, reassoc_of% (hleft a b)]

end VNatTrans

/-- A `1_V`-graded `V`-natural isomorphism between `V`-functors. -/
structure VNatIso (F G : EnrichedFunctor V C D) where
  /-- Forward `V`-natural transformation. -/
  hom : VNatTrans F G
  /-- Inverse `V`-natural transformation. -/
  inv : VNatTrans G F
  hom_inv_id : VNatTrans.comp hom inv = VNatTrans.id F := by cat_disch
  inv_hom_id : VNatTrans.comp inv hom = VNatTrans.id G := by cat_disch

namespace VNatIso

/-- Identity composition `eId x ⊗ eId x ≫ eComp = eId x`. -/
lemma eId_comp_eId (x : D) :
    (λ_ (𝟙_ V)).inv ≫ (eId V x ⊗ₘ eId V x) ≫ eComp V x x x = eId V x := by
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
    Category.comp_id]

/-- Reflexivity of `V`-natural isomorphism. -/
@[expose]
def refl (F : EnrichedFunctor V C D) : VNatIso F F where
  hom := VNatTrans.id F
  inv := VNatTrans.id F
  hom_inv_id := by ext a; exact eId_comp_eId (F.obj a)
  inv_hom_id := by ext a; exact eId_comp_eId (F.obj a)

/-- Symmetry of `V`-natural isomorphism. -/
@[expose]
def symm {F G : EnrichedFunctor V C D} (e : VNatIso F G) : VNatIso G F where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Construct a `V`-natural isomorphism from a `V`-natural transformation whose components are
isomorphisms in the underlying category `D^V`. -/
noncomputable def ofIsIso {F G : EnrichedFunctor V C D} (σ : VNatTrans F G)
    (h : ∀ a : C, IsIso (ForgetEnrichment.homOf V (σ.app a))) : VNatIso F G where
  hom := σ
  inv := σ.invOfIsIso h
  hom_inv_id := by
    ext a
    have := h a
    have h1 := congrArg (ForgetEnrichment.homTo V)
      (IsIso.hom_inv_id (ForgetEnrichment.homOf V (σ.app a)))
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_id, Category.assoc] at h1
    exact h1
  inv_hom_id := by
    ext a
    have := h a
    have h1 := congrArg (ForgetEnrichment.homTo V)
      (IsIso.inv_hom_id (ForgetEnrichment.homOf V (σ.app a)))
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_id, Category.assoc] at h1
    exact h1

/-- The forward transformation of `VNatIso.ofIsIso σ h` is `σ`. -/
lemma ofIsIso_hom {F G : EnrichedFunctor V C D} (σ : VNatTrans F G)
    (h : ∀ a : C, IsIso (ForgetEnrichment.homOf V (σ.app a))) :
    (ofIsIso σ h).hom = σ := by rfl

/-- Each component of a `V`-natural isomorphism is an isomorphism in `D^V`. -/
lemma isIso_app {F G : EnrichedFunctor V C D} (e : VNatIso F G) (a : C) :
    IsIso (ForgetEnrichment.homOf V (e.hom.app a)) := by
  refine ⟨⟨ForgetEnrichment.homOf V (e.inv.app a), ?_, ?_⟩⟩
  · apply forgetEnrichment_hom_ext (V := V)
    have h := congrArg (fun t => t.app a) e.hom_inv_id
    simpa [VNatTrans.comp, VNatTrans.id, ForgetEnrichment.homTo_comp, Category.assoc] using h
  · apply forgetEnrichment_hom_ext (V := V)
    have h := congrArg (fun t => t.app a) e.inv_hom_id
    simpa [VNatTrans.comp, VNatTrans.id, ForgetEnrichment.homTo_comp, Category.assoc] using h

/-- Transitivity of `V`-natural isomorphism. -/
noncomputable def trans {F G H : EnrichedFunctor V C D}
    (e₁ : VNatIso F G) (e₂ : VNatIso G H) : VNatIso F H :=
  ofIsIso (e₁.hom.comp e₂.hom) (fun a => by
    have := e₁.isIso_app a
    have := e₂.isIso_app a
    have heq : ForgetEnrichment.homOf V ((e₁.hom.comp e₂.hom).app a) =
        ForgetEnrichment.homOf V (e₁.hom.app a) ≫ ForgetEnrichment.homOf V (e₂.hom.app a) := by
      apply forgetEnrichment_hom_ext (V := V)
      simp [VNatTrans.comp, ForgetEnrichment.homTo_comp, Category.assoc]
    rw [heq]
    infer_instance)

/-- Underlying natural isomorphism `F^V ≅ G^V`. -/
@[expose]
def forget {F G : EnrichedFunctor V C D} (e : VNatIso F G) : F.forget ≅ G.forget where
  hom := e.hom.forget
  inv := e.inv.forget
  hom_inv_id := by
    ext a
    apply forgetEnrichment_hom_ext (V := V)
    have h := congrArg (fun t => t.app (ForgetEnrichment.to V a)) e.hom_inv_id
    rw [NatTrans.comp_app, NatTrans.id_app, ForgetEnrichment.homTo_comp,
      VNatTrans.homTo_forget_app, VNatTrans.homTo_forget_app, ForgetEnrichment.homTo_id,
      Category.assoc]
    exact h
  inv_hom_id := by
    ext a
    apply forgetEnrichment_hom_ext (V := V)
    have h := congrArg (fun t => t.app (ForgetEnrichment.to V a)) e.inv_hom_id
    rw [NatTrans.comp_app, NatTrans.id_app, ForgetEnrichment.homTo_comp,
      VNatTrans.homTo_forget_app, VNatTrans.homTo_forget_app, ForgetEnrichment.homTo_id,
      Category.assoc]
    exact h

/-- Left whiskering of a `V`-natural isomorphism. -/
noncomputable def whiskerLeft (F : EnrichedFunctor V C D) {G H : EnrichedFunctor V D E}
    (e : VNatIso G H) : VNatIso (F.comp V G) (F.comp V H) :=
  ofIsIso (e.hom.whiskerLeft F) (fun a => e.isIso_app (F.obj a))

/-- Right whiskering of a `V`-natural isomorphism. -/
noncomputable def whiskerRight {F G : EnrichedFunctor V C D} (e : VNatIso F G)
    (H : EnrichedFunctor V D E) : VNatIso (F.comp V H) (G.comp V H) :=
  ofIsIso (e.hom.whiskerRight H) (fun a => by
    have := e.isIso_app a
    have heq : ForgetEnrichment.homOf V ((e.hom.whiskerRight H).app a) =
        H.forget.map (ForgetEnrichment.homOf V (e.hom.app a)) := by
      apply forgetEnrichment_hom_ext (V := V)
      rfl
    rw [heq]
    exact Functor.map_isIso H.forget _)

end VNatIso

/-- A `V`-equivalence between `V`-categories `C` and `D`. -/
structure VEquivalence (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (C : Type uC) [EnrichedCategory V C]
    (D : Type uD) [EnrichedCategory V D] where
  /-- Forward `V`-functor `C → D`. -/
  functor : EnrichedFunctor V C D
  /-- Backward `V`-functor `D → C`. -/
  inverse : EnrichedFunctor V D C
  /-- Unit `1_V`-graded `V`-natural isomorphism `id_C ≅ F ∘ G`. -/
  unitIso : VNatIso (EnrichedFunctor.id V C) (functor.comp V inverse)
  /-- Counit `1_V`-graded `V`-natural isomorphism `G ∘ F ≅ id_D`. -/
  counitIso : VNatIso (inverse.comp V functor) (EnrichedFunctor.id V D)

namespace VEquivalence

/-- Reflexivity of `V`-equivalence. -/
@[expose]
def refl (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (C : Type uC) [EnrichedCategory V C] : VEquivalence V C C where
  functor := EnrichedFunctor.id V C
  inverse := EnrichedFunctor.id V C
  unitIso :=
    { hom :=
        { app := fun a => eId V a
          naturality := fun _ _ => by simp [EnrichedFunctor.comp, EnrichedFunctor.id] }
      inv :=
        { app := fun a => eId V a
          naturality := fun _ _ => by simp [EnrichedFunctor.comp, EnrichedFunctor.id] }
      hom_inv_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a
      inv_hom_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a }
  counitIso :=
    { hom :=
        { app := fun a => eId V a
          naturality := fun _ _ => by simp [EnrichedFunctor.comp, EnrichedFunctor.id] }
      inv :=
        { app := fun a => eId V a
          naturality := fun _ _ => by simp [EnrichedFunctor.comp, EnrichedFunctor.id] }
      hom_inv_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a
      inv_hom_id := by ext a; exact VNatIso.eId_comp_eId (V := V) a }

/-- Symmetry of `V`-equivalence. -/
@[expose]
def symm (e : VEquivalence V C D) : VEquivalence V D C where
  functor := e.inverse
  inverse := e.functor
  unitIso := e.counitIso.symm
  counitIso := e.unitIso.symm

/-- Transitivity of `V`-equivalence. -/
noncomputable def trans (e₁ : VEquivalence V C D) (e₂ : VEquivalence V D E) :
    VEquivalence V C E where
  functor := e₁.functor.comp V e₂.functor
  inverse := e₂.inverse.comp V e₁.inverse
  unitIso :=
    have h1 : VNatIso (e₁.functor.comp V e₁.inverse)
        ((e₁.functor.comp V e₂.functor).comp V (e₂.inverse.comp V e₁.inverse)) :=
      VNatIso.ofIsIso
        { app := fun a => e₂.unitIso.hom.app (e₁.functor.obj a) ≫ e₁.inverse.map _ _
          naturality := fun a b => by
            have h := ((e₂.unitIso.whiskerLeft e₁.functor).whiskerRight e₁.inverse).hom.naturality
              a b
            simpa only [VNatIso.whiskerLeft, VNatIso.whiskerRight, VNatIso.ofIsIso,
              VNatTrans.whiskerLeft, VNatTrans.whiskerRight,
              EnrichedFunctor.comp, EnrichedFunctor.id,
              Category.comp_id, Category.assoc] using h }
        (fun a => ((e₂.unitIso.whiskerLeft e₁.functor).whiskerRight e₁.inverse).isIso_app a)
    e₁.unitIso.trans h1
  counitIso :=
    have h1 : VNatIso ((e₂.inverse.comp V e₁.inverse).comp V (e₁.functor.comp V e₂.functor))
        (e₂.inverse.comp V e₂.functor) :=
      VNatIso.ofIsIso
        { app := fun a => e₁.counitIso.hom.app (e₂.inverse.obj a) ≫ e₂.functor.map _ _
          naturality := fun a b => by
            have h := ((e₁.counitIso.whiskerLeft e₂.inverse).whiskerRight e₂.functor).hom.naturality
              a b
            simpa only [VNatIso.whiskerLeft, VNatIso.whiskerRight, VNatIso.ofIsIso,
              VNatTrans.whiskerLeft, VNatTrans.whiskerRight,
              EnrichedFunctor.comp, EnrichedFunctor.id,
              Category.comp_id, Category.assoc] using h }
        (fun a => ((e₁.counitIso.whiskerLeft e₂.inverse).whiskerRight e₂.functor).isIso_app a)
    h1.trans e₂.counitIso

/-- The underlying equivalence of categories `C^V ≌ D^V`. -/
@[expose]
noncomputable def toForgetEquiv (e : VEquivalence V C D) :
    ForgetEnrichment V C ≌ ForgetEnrichment V D :=
  CategoryTheory.Equivalence.mk e.functor.forget e.inverse.forget
    ((EnrichedFunctor.forgetId V C).symm ≪≫ e.unitIso.forget ≪≫
      EnrichedFunctor.forgetComp e.functor e.inverse)
    ((EnrichedFunctor.forgetComp e.inverse e.functor).symm ≪≫ e.counitIso.forget ≪≫
      EnrichedFunctor.forgetId V D)

end VEquivalence

end VNatTrans

section Representables

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
variable (C : Type uC) [EnrichedCategory V C]

/-- Example 2.13: The representable functor `R_a = C(a → -) : C^V ⥤ V`. -/
@[expose, simps]
def repFunctor (a : C) : ForgetEnrichment V C ⥤ V where
  obj b := a ⟶[V] ForgetEnrichment.to V b
  map f := ePostComp (V := V) a (ForgetEnrichment.homTo V f)
  map_id b := by simp
  map_comp f g := by
    simp only [ForgetEnrichment.homTo_comp, Category.assoc]
    exact ePostComp_comp a (ForgetEnrichment.homTo V f) (ForgetEnrichment.homTo V g)

section Closed

variable [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Example 2.11: Identification of the underlying category `V̂^V` of the self-enrichment `V̂` with
`V`. -/
@[expose]
def vhatForgetEquiv : ForgetEnrichment V V ≌ V where
  functor :=
    { obj := fun u => ForgetEnrichment.to V u
      map := fun f => uncurry' (ForgetEnrichment.homTo V f)
      map_id := fun u => by
        simp [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.uncurry']
      map_comp := fun f g => by
        rw [ForgetEnrichment.homTo_comp, MonoidalClosed.enrichedCategorySelf_comp, Category.assoc]
        have h := curry'_comp (uncurry' (ForgetEnrichment.homTo V f))
          (uncurry' (ForgetEnrichment.homTo V g))
        simp only [curry'_uncurry'] at h
        rw [← h, uncurry'_curry'] }
  inverse :=
    { obj := fun u => ForgetEnrichment.of V u
      map := fun f => ForgetEnrichment.homOf V (curry' f)
      map_id := fun u => by
        apply forgetEnrichment_hom_ext (V := V)
        simp [MonoidalClosed.enrichedCategorySelf_id, curry'_id]
      map_comp := fun f g => by
        apply forgetEnrichment_hom_ext (V := V)
        simp [ForgetEnrichment.homTo_comp, MonoidalClosed.enrichedCategorySelf_comp,
          curry'_comp] }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    apply forgetEnrichment_hom_ext (V := V)
    simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
  functor_unitIso_comp u := by
    -- Unfold currying and `ForgetEnrichment` hom definition.
    change uncurry' (ForgetEnrichment.homTo V (𝟙 u)) ≫ 𝟙 (ForgetEnrichment.to V u) =
      𝟙 (ForgetEnrichment.to V u)
    simp [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.uncurry']

@[simp]
lemma vhatForgetEquiv_functor_obj (u : ForgetEnrichment V V) :
    (vhatForgetEquiv V).functor.obj u = ForgetEnrichment.to V u := rfl

@[simp]
lemma vhatForgetEquiv_functor_map {u v : ForgetEnrichment V V} (f : u ⟶ v) :
    (vhatForgetEquiv V).functor.map f = uncurry' (ForgetEnrichment.homTo V f) := rfl

@[simp]
lemma vhatForgetEquiv_inverse_obj (u : V) :
    (vhatForgetEquiv V).inverse.obj u = ForgetEnrichment.of V u := rfl

@[simp]
lemma vhatForgetEquiv_inverse_map {u v : V} (f : u ⟶ v) :
    (vhatForgetEquiv V).inverse.map f = ForgetEnrichment.homOf V (curry' f) := rfl

/-- Example 2.8: The `V`-representable functor `R^a = C(a → -) : C → V̂`. -/
@[expose, simps]
def vRepFunctor (a : C) : EnrichedFunctor V C V where
  obj b := a ⟶[V] b
  map b c := curry (eComp V a b c)
  map_id b := by
    apply uncurry_injective
    rw [MonoidalClosed.enrichedCategorySelf_id, uncurry_monoidalClosed_id,
      uncurry_natural_left, uncurry_curry]
    rw [← Category.comp_id (ρ_ (a ⟶[V] b)).hom, ← Iso.inv_comp_eq, e_comp_id V a b]
  map_comp b c d := by
    apply uncurry_injective
    rw [MonoidalClosed.enrichedCategorySelf_comp, uncurry_natural_left, uncurry_curry]
    rw [uncurry_tensor_monoidalClosed_comp, uncurry_curry, uncurry_curry, e_assoc]

/-- Lemma 2.14: Under the identification `V̂^V ≌ V` of Example 2.11, the underlying functor of
the `V`-representable functor `R^a : C → V̂` is naturally isomorphic to `R_a : C^V ⥤ V`. -/
def vRepFunctorForgetIso (a : C) :
    (vRepFunctor V C a).forget ⋙ (vhatForgetEquiv V).functor ≅ repFunctor V C a :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    -- Unfold `ePostComp`/`ePreComp` enriched composition.
    change uncurry' (ForgetEnrichment.homTo V f ≫ curry (eComp V a _ _)) ≫ 𝟙 _ =
      𝟙 _ ≫ ePostComp (V := V) a (ForgetEnrichment.homTo V f)
    simp only [Category.comp_id, Category.id_comp, ePostComp,
      MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry])

end Closed

end Representables

section VAdjunction

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]
variable {D : Type uD} [EnrichedCategory V D]

/-- Definition 2.16 (Eqs. 2.7 and 2.8): A `V`-adjunction `L ⊣_V R` between `V`-functors
`L : C → D` and `R : D → C`. -/
structure VAdjunction (L : EnrichedFunctor V C D) (R : EnrichedFunctor V D C) where
  /-- Natural family of isomorphisms `θ_{a,d} : D(L a → d) ≅ C(a → R d)` in `V`. -/
  homIso (a : C) (d : D) : (L.obj a ⟶[V] d) ≅ (a ⟶[V] R.obj d)
  /-- Left `V`-naturality (Eq. 2.7). -/
  naturality_left (a b : C) (d : D) :
      eComp V a b (R.obj d) ≫ (homIso a d).inv =
        (L.map a b ⊗ₘ (homIso b d).inv) ≫ eComp V (L.obj a) (L.obj b) d := by
    cat_disch
  /-- Right `V`-naturality (Eq. 2.8). -/
  naturality_right (a : C) (c d : D) :
      eComp V (L.obj a) c d ≫ (homIso a d).hom =
        ((homIso a c).hom ⊗ₘ R.map c d) ≫ eComp V a (R.obj c) (R.obj d) := by
    cat_disch

attribute [reassoc (attr := simp)] VAdjunction.naturality_left VAdjunction.naturality_right

namespace VAdjunction

/-- Remark 2.19: Unit of the underlying adjunction `L^V ⊣ R^V` induced by `L ⊣_V R`. -/
@[expose]
def unitApp {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (a : C) : 𝟙_ V ⟶ (a ⟶[V] R.obj (L.obj a)) :=
  eId V (L.obj a) ≫ (adj.homIso a (L.obj a)).hom

/-- Remark 2.19: Counit of the underlying adjunction `L^V ⊣ R^V` induced by `L ⊣_V R`. -/
@[expose]
def counitApp {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (d : D) : 𝟙_ V ⟶ (L.obj (R.obj d) ⟶[V] d) :=
  eId V (R.obj d) ≫ (adj.homIso (R.obj d) d).inv

/-- Remark 2.19 (Eq. 2.10, first formula): `θ_{a,d} = (η^V_a ⊗ R_{L a → d}) ≫ eComp`. -/
lemma homIso_hom_eq {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (a : C) (d : D) :
    (adj.homIso a d).hom =
      R.map (L.obj a) d ≫ ePreComp (V := V) (adj.unitApp a) (R.obj d) := by
  simp only [ePreComp, unitApp]
  have h := adj.naturality_right a (L.obj a) d
  have h' := congrArg (fun k => (λ_ (L.obj a ⟶[V] d)).inv ≫ eId V (L.obj a) ▷ _ ≫ k) h
  rw [e_id_comp_assoc] at h'
  rw [h']
  rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- Remark 2.19 (Eq. 2.10, second formula):
`κ_{a,d} = θ_{a,d}⁻¹ = (L_{a → R d} ⊗ ε^V_d) ≫ eComp`. -/
lemma homIso_inv_eq {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (a : C) (d : D) :
    (adj.homIso a d).inv =
      L.map a (R.obj d) ≫ ePostComp (V := V) (L.obj a) (adj.counitApp d) := by
  simp only [ePostComp, counitApp]
  have h := adj.naturality_left a (R.obj d) d
  have h' := congrArg (fun k => (ρ_ (a ⟶[V] R.obj d)).inv ≫ _ ◁ eId V (R.obj d) ≫ k) h
  rw [e_comp_id_assoc] at h'
  rw [h']
  rw [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- Remark 2.19: A `V`-adjunction `L ⊣_V R` induces an adjunction `L^V ⊣ R^V` of underlying
functors. -/
def toForgetAdjunction {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) : L.forget ⊣ R.forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a d =>
        { toFun := fun f =>
            ForgetEnrichment.homOf V
              (ForgetEnrichment.homTo V f ≫
                (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).hom)
          invFun := fun g =>
            ForgetEnrichment.homOf V
              (ForgetEnrichment.homTo V g ≫
                (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).inv)
          left_inv := fun f => by
            apply forgetEnrichment_hom_ext (V := V)
            change (ForgetEnrichment.homTo V f ≫ -- unfold `ForgetEnrichment` hom
              (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).hom) ≫
              (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).inv =
              ForgetEnrichment.homTo V f
            simp
          right_inv := fun g => by
            apply forgetEnrichment_hom_ext (V := V)
            change (ForgetEnrichment.homTo V g ≫ -- unfold `ForgetEnrichment` hom
              (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).inv) ≫
              (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).hom =
              ForgetEnrichment.homTo V g
            simp }
      homEquiv_naturality_left_symm := fun {a b d} f g => by
        apply forgetEnrichment_hom_ext (V := V)
        -- Unfold `ForgetEnrichment` morphism definition.
        change (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g)) ≫
            eComp V (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
              (R.obj (ForgetEnrichment.to V d))) ≫
            (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).inv =
          ((λ_ (𝟙_ V)).inv ≫
            ((ForgetEnrichment.homTo V f ≫
                L.map (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)) ⊗ₘ
              (ForgetEnrichment.homTo V g ≫
                (adj.homIso (ForgetEnrichment.to V b) (ForgetEnrichment.to V d)).inv))) ≫
            eComp V (L.obj (ForgetEnrichment.to V a)) (L.obj (ForgetEnrichment.to V b))
              (ForgetEnrichment.to V d)
        simp only [Category.assoc]
        rw [adj.naturality_left, ← tensorHom_comp_tensorHom_assoc]
      homEquiv_naturality_right := fun {a c d} f g => by
        apply forgetEnrichment_hom_ext (V := V)
        -- Unfold `ForgetEnrichment` morphism definition.
        change (((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g)) ≫
            eComp V (L.obj (ForgetEnrichment.to V a)) (ForgetEnrichment.to V c)
              (ForgetEnrichment.to V d)) ≫
            (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V d)).hom =
          ((λ_ (𝟙_ V)).inv ≫
            ((ForgetEnrichment.homTo V f ≫
                (adj.homIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V c)).hom) ⊗ₘ
              (ForgetEnrichment.homTo V g ≫
                R.map (ForgetEnrichment.to V c) (ForgetEnrichment.to V d)))) ≫
            eComp V (ForgetEnrichment.to V a) (R.obj (ForgetEnrichment.to V c))
              (R.obj (ForgetEnrichment.to V d))
        simp only [Category.assoc]
        rw [adj.naturality_right, ← tensorHom_comp_tensorHom_assoc] }

@[simp]
lemma toForgetAdjunction_unit_app {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (a : ForgetEnrichment V C) :
    ForgetEnrichment.homTo V (adj.toForgetAdjunction.unit.app a) =
      adj.unitApp (ForgetEnrichment.to V a) := by
  change ForgetEnrichment.homTo V -- unfold `ForgetEnrichment` hom
      (ForgetEnrichment.homOf V
        (ForgetEnrichment.homTo V (𝟙 (L.forget.obj a)) ≫
          (adj.homIso (ForgetEnrichment.to V a) (L.obj (ForgetEnrichment.to V a))).hom)) = _
  simp [unitApp]

@[simp]
lemma toForgetAdjunction_counit_app {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : VAdjunction L R) (d : ForgetEnrichment V D) :
    ForgetEnrichment.homTo V (adj.toForgetAdjunction.counit.app d) =
      adj.counitApp (ForgetEnrichment.to V d) := by
  change ForgetEnrichment.homTo V -- unfold `ForgetEnrichment` hom
      (ForgetEnrichment.homOf V
        (ForgetEnrichment.homTo V (𝟙 (R.forget.obj d)) ≫
          (adj.homIso (R.obj (ForgetEnrichment.to V d)) (ForgetEnrichment.to V d)).inv)) = _
  simp [counitApp]

end VAdjunction

/-- Candidate morphism `θ_{a,d} : D(L a → d) ⟶ C(a → R d)` from Eq. (2.10) associated to an
underlying adjunction `L^V ⊣ R^V`. -/
@[expose]
def adjTheta {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : L.forget ⊣ R.forget) (a : C) (d : D) :
    (L.obj a ⟶[V] d) ⟶ (a ⟶[V] R.obj d) :=
  R.map (L.obj a) d ≫
    ePreComp (V := V) (ForgetEnrichment.homTo V (adj.unit.app (ForgetEnrichment.of V a))) (R.obj d)

/-- Candidate morphism `κ_{a,d} : C(a → R d) ⟶ D(L a → d)` from Eq. (2.10) associated to an
underlying adjunction `L^V ⊣ R^V`. -/
@[expose]
def adjKappa {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : L.forget ⊣ R.forget) (a : C) (d : D) :
    (a ⟶[V] R.obj d) ⟶ (L.obj a ⟶[V] d) :=
  L.map a (R.obj d) ≫
    ePostComp (V := V) (L.obj a)
      (ForgetEnrichment.homTo V (adj.counit.app (ForgetEnrichment.of V d)))

/-- Lemma 2.21 (`lem:PromoteToVAdjunction`): Given `V`-functors `L : C → D` and `R : D → C` with an
underlying adjunction `L^V ⊣ R^V`, if `θ_{a,d}` and `κ_{a,d}` are mutually inverse for all `a, d`,
then `L ⊣_V R`. -/
@[expose]
def promoteToVAdjunction {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (adj : L.forget ⊣ R.forget)
    (hθκ : ∀ (a : C) (d : D), adjTheta adj a d ≫ adjKappa adj a d = 𝟙 _)
    (hκθ : ∀ (a : C) (d : D), adjKappa adj a d ≫ adjTheta adj a d = 𝟙 _) :
    VAdjunction L R where
  homIso a d :=
    { hom := adjTheta adj a d
      inv := adjKappa adj a d
      hom_inv_id := hθκ a d
      inv_hom_id := hκθ a d }
  naturality_left a b d := by
    dsimp only [adjKappa]
    rw [EnrichedFunctor.map_comp_assoc, eComp_ePostComp]
    rw [tensorHom_def, tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc]
  naturality_right a c d := by
    dsimp only [adjTheta]
    rw [EnrichedFunctor.map_comp_assoc, eComp_ePreComp]
    rw [tensorHom_def', tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
      Category.assoc]
    rfl

end VAdjunction

section Example222AndTensored

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V]

/-- Definition 3.1 (`def:oplax-tensor`): A `V`-category `C` is *oplax tensored* if every
representable functor `R_a = C(a → -) : C^V ⥤ V` admits a left adjoint. -/
@[expose]
def IsOplaxTensored (C : Type uC) [EnrichedCategory V C] : Prop :=
  ∀ a : C, (repFunctor V C a).IsRightAdjoint

section Closed

variable [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Example 2.22: The left tensoring `V`-functor `u ⊗ - : V̂ → V̂`. -/
@[expose, simps]
def tensorLeftVFunctor (u : V) : EnrichedFunctor V V V where
  obj v := u ⊗ v
  map v w := curry ((α_ u v _).hom ≫ u ◁ (ihom.ev v).app w)
  map_id v := by
    apply uncurry_injective
    rw [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.enrichedCategorySelf_id]
    rw [uncurry_natural_left, uncurry_curry, uncurry_monoidalClosed_id]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← uncurry_eq, uncurry_monoidalClosed_id]
    monoidal
  map_comp v w x := by
    apply uncurry_injective
    rw [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.enrichedCategorySelf_comp]
    rw [uncurry_natural_left, uncurry_curry, uncurry_tensor_monoidalClosed_comp]
    rw [uncurry_curry, uncurry_curry, associator_naturality_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← uncurry_eq, uncurry_monoidalClosed_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      MonoidalClosed.enrichedCategorySelf_hom]
    have h1 : (u ◁ (ihom.ev v).app w) ▷ (ihom w).obj x ≫ (α_ u w ((ihom w).obj x)).hom =
        (α_ u (v ⊗ (ihom v).obj w) ((ihom w).obj x)).hom ≫
          u ◁ ((ihom.ev v).app w ▷ (ihom w).obj x) :=
      associator_naturality_middle _ _ _
    rw [reassoc_of% h1]
    have hcoh : (α_ u v ((ihom v).obj w ⊗ (ihom w).obj x)).hom ≫
        u ◁ (α_ v ((ihom v).obj w) ((ihom w).obj x)).inv =
        (α_ (u ⊗ v) ((ihom v).obj w) ((ihom w).obj x)).inv ≫
          (α_ u v ((ihom v).obj w)).hom ▷ (ihom w).obj x ≫
          (α_ u (v ⊗ (ihom v).obj w) ((ihom w).obj x)).hom := by monoidal
    rw [reassoc_of% hcoh]

/-- Example 2.22: The `V`-adjunction `(u ⊗ -) ⊣_V V̂(u → -)` on `V̂`. -/
@[expose]
def tensorLeftVAdj (u : V) : VAdjunction (tensorLeftVFunctor V u) (vRepFunctor V V u) where
  homIso v w :=
    { hom := curry (curry ((α_ u v _).inv ≫ (ihom.ev (u ⊗ v)).app w))
      inv := curry ((α_ u v _).hom ≫ u ◁ (ihom.ev v).app ((ihom u).obj w) ≫ (ihom.ev u).app w)
      hom_inv_id := by
        apply uncurry_injective
        change uncurry -- unfold `MonoidalClosed` self-enrichment
            (curry (curry ((α_ u v _).inv ≫ (ihom.ev (u ⊗ v)).app w)) ≫
              curry ((α_ u v _).hom ≫ u ◁ (ihom.ev v).app ((ihom u).obj w) ≫ (ihom.ev u).app w)) =
          uncurry (𝟙 ((ihom (u ⊗ v)).obj w))
        rw [uncurry_natural_left, uncurry_curry, uncurry_eq, whiskerLeft_id, Category.id_comp]
        rw [associator_naturality_right_assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc]
        dsimp only [Functor.comp_obj, Functor.id_obj]
        rw [← uncurry_eq, ← uncurry_eq, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply uncurry_injective; apply uncurry_injective
        change uncurry (uncurry -- unfold `MonoidalClosed` self-enrichment
            (curry ((α_ u v _).hom ≫ u ◁ (ihom.ev v).app ((ihom u).obj w) ≫ (ihom.ev u).app w) ≫
              curry (curry ((α_ u v _).inv ≫ (ihom.ev (u ⊗ v)).app w)))) =
          uncurry (uncurry (𝟙 ((ihom v).obj ((ihom u).obj w))))
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
        rw [associator_inv_naturality_right_assoc]
        dsimp only [Functor.comp_obj, Functor.id_obj]
        rw [← uncurry_eq, uncurry_curry, Iso.inv_hom_id_assoc]
        simp [uncurry_eq] }
  naturality_left v₁ v₂ w := by
    apply uncurry_injective
    let f₁ : (ihom v₁).obj v₂ ⟶ (ihom (u ⊗ v₁)).obj (u ⊗ v₂) :=
      curry ((α_ u v₁ _).hom ≫ u ◁ ((ihom.ev v₁).app v₂ : v₁ ⊗ (ihom v₁).obj v₂ ⟶ v₂))
    let f₂ : (ihom v₂).obj ((ihom u).obj w) ⟶ (ihom (u ⊗ v₂)).obj w :=
      curry ((α_ u v₂ _).hom ≫ u ◁ (ihom.ev v₂).app ((ihom u).obj w) ≫
        ((ihom.ev u).app w : u ⊗ (ihom u).obj w ⟶ w))
    change uncurry -- unfold currying/`ForgetEnrichment`
        (comp v₁ v₂ ((ihom u).obj w) ≫
          curry ((α_ u v₁ _).hom ≫ u ◁ (ihom.ev v₁).app ((ihom u).obj w) ≫
            ((ihom.ev u).app w : u ⊗ (ihom u).obj w ⟶ w))) =
      uncurry ((f₁ ⊗ₘ f₂) ≫ comp (u ⊗ v₁) (u ⊗ v₂) w)
    rw [uncurry_natural_left, uncurry_curry, uncurry_tensor_monoidalClosed_comp]
    dsimp only [f₁, f₂]
    rw [uncurry_curry, uncurry_curry]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [← uncurry_eq, ← uncurry_eq, uncurry_monoidalClosed_comp, uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have h1 : (u ◁ (ihom.ev v₁).app v₂) ▷ (ihom v₂).obj ((ihom u).obj w) ≫
        (α_ u v₂ ((ihom v₂).obj ((ihom u).obj w))).hom =
        (α_ u (v₁ ⊗ (ihom v₁).obj v₂) ((ihom v₂).obj ((ihom u).obj w))).hom ≫
          u ◁ ((ihom.ev v₁).app v₂ ▷ (ihom v₂).obj ((ihom u).obj w)) :=
      associator_naturality_middle _ _ _
    rw [reassoc_of% h1]
    have hcoh : (α_ (u ⊗ v₁) ((ihom v₁).obj v₂) ((ihom v₂).obj ((ihom u).obj w))).inv ≫
        (α_ u v₁ ((ihom v₁).obj v₂)).hom ▷ (ihom v₂).obj ((ihom u).obj w) ≫
        (α_ u (v₁ ⊗ (ihom v₁).obj v₂) ((ihom v₂).obj ((ihom u).obj w))).hom =
        (α_ u v₁ ((ihom v₁).obj v₂ ⊗ (ihom v₂).obj ((ihom u).obj w))).hom ≫
          u ◁ (α_ v₁ ((ihom v₁).obj v₂) ((ihom v₂).obj ((ihom u).obj w))).inv := by monoidal
    rw [reassoc_of% hcoh]
  naturality_right v w₁ w₂ := by
    apply uncurry_injective; apply uncurry_injective
    let g₁ : (ihom (u ⊗ v)).obj w₁ ⟶ (ihom v).obj ((ihom u).obj w₁) :=
      curry (curry ((α_ u v _).inv ≫
        ((ihom.ev (u ⊗ v)).app w₁ : (u ⊗ v) ⊗ (ihom (u ⊗ v)).obj w₁ ⟶ w₁)))
    let g₂ : (ihom w₁).obj w₂ ⟶ (ihom ((ihom u).obj w₁)).obj ((ihom u).obj w₂) :=
      curry (comp u w₁ w₂)
    change uncurry (uncurry -- unfold currying/`ForgetEnrichment`
        (comp (u ⊗ v) w₁ w₂ ≫
          curry (curry ((α_ u v _).inv ≫
            ((ihom.ev (u ⊗ v)).app w₂ : (u ⊗ v) ⊗ (ihom (u ⊗ v)).obj w₂ ⟶ w₂))))) =
      uncurry (uncurry ((g₁ ⊗ₘ g₂) ≫ comp v ((ihom u).obj w₁) ((ihom u).obj w₂)))
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    rw [uncurry_tensor_monoidalClosed_comp]
    dsimp only [g₁, g₂]
    rw [uncurry_curry]
    rw [associator_inv_naturality_right_assoc]
    rw [← uncurry_eq, uncurry_monoidalClosed_comp]
    rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_monoidalClosed_comp]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    rw [← uncurry_eq, uncurry_curry]
    rw [comp_whiskerRight, Category.assoc]
    have h2 : u ◁ (α_ v ((ihom (u ⊗ v)).obj w₁) ((ihom w₁).obj w₂)).inv ≫
        (α_ u (v ⊗ (ihom (u ⊗ v)).obj w₁) ((ihom w₁).obj w₂)).inv ≫
        (α_ u v ((ihom (u ⊗ v)).obj w₁)).inv ▷ (ihom w₁).obj w₂ =
        (α_ u v ((ihom (u ⊗ v)).obj w₁ ⊗ (ihom w₁).obj w₂)).inv ≫
          (α_ (u ⊗ v) ((ihom (u ⊗ v)).obj w₁) ((ihom w₁).obj w₂)).inv := by monoidal
    rw [reassoc_of% h2]

/-- Definition 2.23: A `V`-category `C` (with `V` closed) is *tensored* if every `V`-representable
functor `R^a = C(a → -) : C → V̂` admits a left `V`-adjoint `L^a : V̂ → C`. -/
@[expose]
def IsTensored (C : Type uC) [EnrichedCategory V C] : Prop :=
  ∀ a : C, ∃ (L : EnrichedFunctor V V C), Nonempty (VAdjunction L (vRepFunctor V C a))

/-- Any tensored `V`-category is oplax tensored (by Remark 2.19 and Lemma 2.14). -/
lemma IsTensored.isOplaxTensored {C : Type uC} [EnrichedCategory V C]
    (h : IsTensored V C) : IsOplaxTensored V C := by
  intro a
  obtain ⟨L, ⟨vadj⟩⟩ := h a
  have hadj : (vhatForgetEquiv V).inverse ⋙ L.forget ⊣
      (vRepFunctor V C a).forget ⋙ (vhatForgetEquiv V).functor :=
    (vhatForgetEquiv V).symm.toAdjunction.comp vadj.toForgetAdjunction
  have hadj' : (vhatForgetEquiv V).inverse ⋙ L.forget ⊣ repFunctor V C a :=
    hadj.ofNatIsoRight (vRepFunctorForgetIso V C a)
  exact hadj'.isRightAdjoint

end Closed

end Example222AndTensored

end Papers.arxiv_1809_09782
