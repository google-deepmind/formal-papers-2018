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

public import Papers.arxiv_1809_09782.StrongModulesEquiv
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.List.TFAE

/-!
# Completion for `V`-Categories (Sections 5.1–5.2)

This file formalizes Sections 5.1–5.2 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- Definition 5.1 (`Completion`, `instEnrichedCategoryCompletion`): the completion `C̄` of a
  `V`-category `C`, with objects `a ◀ u` and hom objects `[u, C(a → b) ⊗ v]`.
- Lemma 5.2 (`completionLeftVFunctor`), Proposition 5.3 (`completionLeftAdj`), and Corollary 5.4
  (`completionLeftVAdj`, `completion_isTensored`): `C̄` is tensored.
- Definition 5.5 (`inclusionVFunctor`), Remark 5.6 (`enrichedLaxitor_inclusion_homTo`),
  Proposition 5.7 (`liftToCompletion`, `liftToCompletion_isTensoredVFunctor`,
  `inclusionCompLiftIso`), and Lemma 5.9 (`tauVNatTrans`): universal property of completion.

Sections 5.3–5.4 (Theorem 5.12 / Theorem 1.6, Lemma 5.14, Corollaries 5.16–5.17) are formalized
in `CompletionRigidity.lean`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed OplaxRightModule

universe vV uV uC uD

public section

/-! ### Part 1: Section 5.1 — The completion operation -/

section CompletionDef

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Helper isomorphism `[u ⊗ v, Z] ≅ [v, [u, Z]]` in a monoidal closed category. -/
@[expose]
noncomputable def ihomTensorIso (u v Z : V) :
    (ihom (u ⊗ v)).obj Z ≅ (ihom v).obj ((ihom u).obj Z) where
  hom := curry (curry ((α_ u v _).inv ≫ (ihom.ev (u ⊗ v)).app Z))
  inv := curry ((α_ u v _).hom ≫ (u ◁ (ihom.ev v).app ((ihom u).obj Z)) ≫ (ihom.ev u).app Z)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eq, whiskerLeft_id, Category.id_comp,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
    have h1 : (v ◁ curry (curry ((α_ u v ((ihom (u ⊗ v)).obj Z)).inv ≫
          (ihom.ev (u ⊗ v)).app Z))) ≫ (ihom.ev v).app ((ihom u).obj Z) =
        curry ((α_ u v ((ihom (u ⊗ v)).obj Z)).inv ≫ (ihom.ev (u ⊗ v)).app Z) :=
      uncurry_curry _
    rw [h1]
    have h2 : u ◁ curry ((α_ u v ((ihom (u ⊗ v)).obj Z)).inv ≫ (ihom.ev (u ⊗ v)).app Z) ≫
        (ihom.ev u).app Z = (α_ u v ((ihom (u ⊗ v)).obj Z)).inv ≫ (ihom.ev (u ⊗ v)).app Z :=
      uncurry_curry _
    rw [h2, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      associator_inv_naturality_right_assoc, ← uncurry_eq, uncurry_curry,
      Iso.inv_hom_id_assoc, uncurry_eq, uncurry_eq, whiskerLeft_id, Category.id_comp]

@[simp]
lemma uncurry_ihomTensorIso_hom (u v Z : V) :
    uncurry (ihomTensorIso u v Z).hom =
      curry ((α_ u v ((ihom (u ⊗ v)).obj Z)).inv ≫ (ihom.ev (u ⊗ v)).app Z) :=
  uncurry_curry _

@[simp]
lemma uncurry_ihomTensorIso_inv (u v Z : V) :
    uncurry (ihomTensorIso u v Z).inv =
      (α_ u v ((ihom v).obj ((ihom u).obj Z))).hom ≫
        (u ◁ (ihom.ev v).app ((ihom u).obj Z)) ≫ (ihom.ev u).app Z :=
  uncurry_curry _

/-- Helper isomorphism `X ≅ [𝟙_ V, X]` in a monoidal closed category. -/
@[expose]
noncomputable def ihomUnitIso (X : V) : X ≅ (ihom (𝟙_ V)).obj X where
  hom := curry (λ_ X).hom
  inv := (λ_ _).inv ≫ (ihom.ev (𝟙_ V)).app X
  hom_inv_id := by
    rw [leftUnitor_inv_naturality_assoc, ← uncurry_eq, uncurry_curry, Iso.inv_hom_id]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eq, whiskerLeft_id, Category.id_comp,
      whiskerLeft_comp, Category.assoc]
    have hnat : 𝟙_ V ◁ (ihom.ev (𝟙_ V)).app X ≫ (λ_ X).hom =
        (λ_ (𝟙_ V ⊗ (ihom (𝟙_ V)).obj X)).hom ≫ (ihom.ev (𝟙_ V)).app X :=
      leftUnitor_naturality _
    rw [hnat]
    have h : 𝟙_ V ◁ (λ_ ((ihom (𝟙_ V)).obj X)).inv ≫ (λ_ (𝟙_ V ⊗ (ihom (𝟙_ V)).obj X)).hom =
        𝟙 (𝟙_ V ⊗ (ihom (𝟙_ V)).obj X) := by monoidal
    rw [reassoc_of% h]

/-- Definition 5.1 (`defn:CompletionOfVCategory`): Objects of the completion `C̄` of a
`V`-category `C`, written `a ◀ u` in the paper. -/
@[ext]
structure Completion (V : Type uV) (C : Type uC) where
  /-- Underlying object of `C`. -/
  obj : C
  /-- Tensoring object of `V`. -/
  act : V

variable {C : Type uC} [EnrichedCategory V C]

/-- Definition 5.1 (`defn:CompletionOfVCategory`): The `V`-category structure on `Completion V C`,
with hom-objects `C̄(a ◀ u → b ◀ v) = [u, C(a → b) ⊗ v]`. -/
noncomputable instance instEnrichedCategoryCompletion : EnrichedCategory V (Completion V C) where
  Hom x y := (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)
  id x := curry' ((λ_ x.act).inv ≫ (eId V x.obj ▷ x.act))
  comp x y z :=
    curry (
      (α_ x.act ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))
        ((ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act))).inv ≫
      ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷
        (ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
      (α_ (x.obj ⟶[V] y.obj) y.act ((ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act))).hom ≫
      ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
      (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
      (eComp V x.obj y.obj z.obj ▷ z.act))
  id_comp x y := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    have hev : (x.act ◁ curry' ((λ_ x.act).inv ≫ eId V x.obj ▷ x.act)) ≫
        (ihom.ev x.act).app ((x.obj ⟶[V] x.obj) ⊗ x.act) =
        (ρ_ x.act).hom ≫ (λ_ x.act).inv ≫ eId V x.obj ▷ x.act := by
      rw [← uncurry_eq, MonoidalClosed.curry', uncurry_curry]
    have h1 : x.act ◁ (λ_ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
        x.act ◁ (curry' ((λ_ x.act).inv ≫ eId V x.obj ▷ x.act) ▷ _) ≫
        (α_ _ _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) =
        (x.act ◁ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
        (((x.act ◁ curry' ((λ_ x.act).inv ≫ eId V x.obj ▷ x.act)) ≫
          (ihom.ev x.act).app _) ▷ _) := by
      simp only [comp_whiskerRight, associator_inv_naturality_middle_assoc]
    rw [reassoc_of% h1, hev]
    have h2 : (x.act ◁ (λ_ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv) ≫
        (α_ x.act (𝟙_ V) _).inv ≫
        (((ρ_ x.act).hom ≫ (λ_ x.act).inv ≫ eId V x.obj ▷ x.act) ▷ _) ≫
        (α_ (x.obj ⟶[V] x.obj) x.act _).hom =
        (λ_ (x.act ⊗ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
        (eId V x.obj ▷ (x.act ⊗ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))) := by
      simp only [comp_whiskerRight, Category.assoc]
      have htri : x.act ◁ (λ_ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
          (α_ x.act (𝟙_ V) _).inv ≫ ((ρ_ x.act).hom ▷ _) = 𝟙 _ := by monoidal
      rw [reassoc_of% htri]
      have hcoh : ((λ_ x.act).inv ▷ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))) ≫
          (eId V x.obj ▷ x.act) ▷ _ ≫ (α_ _ _ _).hom =
          (λ_ _).inv ≫ (eId V x.obj ▷ _) := by monoidal
      exact hcoh
    rw [reassoc_of% h2]
    rw [← whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_inv_naturality_left_assoc]
    have h3 : (λ_ (x.act ⊗ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
        𝟙_ V ◁ (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) =
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ≫ (λ_ _).inv :=
      (leftUnitor_inv_naturality _).symm
    rw [reassoc_of% h3]
    have h4 : (λ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
        (α_ (𝟙_ V) (x.obj ⟶[V] y.obj) y.act).inv ≫
        ((eId V x.obj ▷ (x.obj ⟶[V] y.obj)) ▷ y.act) ≫
        (eComp V x.obj x.obj y.obj ▷ y.act) =
        𝟙 ((x.obj ⟶[V] y.obj) ⊗ y.act) := by
      have hid := e_id_comp V x.obj y.obj
      have hcoh : (λ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
          (α_ (𝟙_ V) (x.obj ⟶[V] y.obj) y.act).inv = (λ_ (x.obj ⟶[V] y.obj)).inv ▷ y.act := by
        monoidal
      rw [reassoc_of% hcoh, ← comp_whiskerRight, ← comp_whiskerRight, hid, id_whiskerRight]
    rw [h4, Category.comp_id, uncurry_eq, whiskerLeft_id, Category.id_comp]
  comp_id x y := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    have hev : (y.act ◁ curry' ((λ_ y.act).inv ≫ eId V y.obj ▷ y.act)) ≫
        (ihom.ev y.act).app ((y.obj ⟶[V] y.obj) ⊗ y.act) =
        (ρ_ y.act).hom ≫ (λ_ y.act).inv ≫ eId V y.obj ▷ y.act := by
      rw [← uncurry_eq, MonoidalClosed.curry', uncurry_curry]
    have h1 : x.act ◁ (ρ_ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
        x.act ◁ (_ ◁ curry' ((λ_ y.act).inv ≫ eId V y.obj ▷ y.act)) ≫
        (α_ _ _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) ≫ (α_ _ _ _).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app _) =
        (ρ_ (x.act ⊗ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
        ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ 𝟙_ V) ≫
        (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ ((y.act ◁ curry' ((λ_ y.act).inv ≫ eId V y.obj ▷ y.act)) ≫
          (ihom.ev y.act).app _)) := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp]
      have hcoh : x.act ◁ (ρ_ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv ≫
          (α_ x.act _ (𝟙_ V)).inv =
          (ρ_ (x.act ⊗ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))).inv := by monoidal
      rw [reassoc_of% hcoh]
    rw [reassoc_of% h1, hev]
    have h2 : (ρ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
        (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ ((ρ_ y.act).hom ≫ (λ_ y.act).inv ≫ eId V y.obj ▷ y.act)) ≫
        (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] y.obj) y.act).inv ≫
        (eComp V x.obj y.obj y.obj ▷ y.act) = 𝟙 ((x.obj ⟶[V] y.obj) ⊗ y.act) := by
      have hid := e_comp_id V x.obj y.obj
      have hcoh : (ρ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
          (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫
          ((x.obj ⟶[V] y.obj) ◁ (ρ_ y.act).hom) ≫
          ((x.obj ⟶[V] y.obj) ◁ (λ_ y.act).inv) ≫
          (α_ (x.obj ⟶[V] y.obj) (𝟙_ V) y.act).inv = (ρ_ (x.obj ⟶[V] y.obj)).inv ▷ y.act := by
        monoidal
      simp only [whiskerLeft_comp, Category.assoc]
      have hnat : ((x.obj ⟶[V] y.obj) ◁ (eId V y.obj ▷ y.act)) ≫
          (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] y.obj) y.act).inv =
          (α_ (x.obj ⟶[V] y.obj) (𝟙_ V) y.act).inv ≫
            (((x.obj ⟶[V] y.obj) ◁ eId V y.obj) ▷ y.act) :=
        associator_inv_naturality_middle _ _ _
      rw [reassoc_of% hnat, reassoc_of% hcoh, ← comp_whiskerRight, ← comp_whiskerRight,
        hid, id_whiskerRight]
    rw [← rightUnitor_inv_naturality_assoc, h2, Category.comp_id, uncurry_eq,
      whiskerLeft_id, Category.id_comp]
  assoc w x y z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      uncurry_curry, uncurry_curry]
    let hwx := (ihom w.act).obj ((w.obj ⟶[V] x.obj) ⊗ x.act)
    let hxy := (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)
    let hyz := (ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act)
    let cwx := w.obj ⟶[V] x.obj
    let cxy := x.obj ⟶[V] y.obj
    let cyz := y.obj ⟶[V] z.obj
    let evw := (ihom.ev w.act).app (cwx ⊗ x.act)
    let evx := (ihom.ev x.act).app (cxy ⊗ y.act)
    let evy := (ihom.ev y.act).app (cyz ⊗ z.act)
    have hL : w.act ◁ (α_ hwx hxy hyz).hom ≫
        w.act ◁ (hwx ◁ curry ((α_ x.act hxy hyz).inv ≫ (evx ▷ hyz) ≫ (α_ cxy y.act hyz).hom ≫
          (cxy ◁ evy) ≫ (α_ cxy cyz z.act).inv ≫ (eComp V x.obj y.obj z.obj ▷ z.act))) ≫
        (α_ w.act hwx _).inv ≫ (evw ▷ _) ≫ (α_ cwx x.act _).hom ≫
        (cwx ◁ (ihom.ev x.act).app _) ≫ (α_ cwx _ z.act).inv ≫
        (eComp V w.obj x.obj z.obj ▷ z.act) =
        (α_ w.act (hwx ⊗ hxy) hyz).inv ≫
        (((α_ w.act hwx hxy).inv ≫ (evw ▷ hxy) ≫ (α_ cwx x.act hxy).hom ≫
          (cwx ◁ evx) ≫ (α_ cwx cxy y.act).inv) ▷ hyz) ≫
        (α_ (cwx ⊗ cxy) y.act hyz).hom ≫ ((cwx ⊗ cxy) ◁ evy) ≫
        (α_ (cwx ⊗ cxy) cyz z.act).inv ≫
        ((α_ cwx cxy cyz).hom ≫ (cwx ◁ eComp V x.obj y.obj z.obj) ≫
          eComp V w.obj x.obj z.obj) ▷ z.act := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      have h1 : w.act ◁ (α_ hwx hxy hyz).hom ≫ (α_ w.act hwx (hxy ⊗ hyz)).inv ≫
          (evw ▷ (hxy ⊗ hyz)) ≫ (α_ cwx x.act (hxy ⊗ hyz)).hom ≫
          (cwx ◁ (α_ x.act hxy hyz).inv) =
          (α_ w.act (hwx ⊗ hxy) hyz).inv ≫ ((α_ w.act hwx hxy).inv ▷ hyz) ≫
          ((evw ▷ hxy) ▷ hyz) ≫ ((α_ cwx x.act hxy).hom ▷ hyz) ≫
          (α_ cwx (x.act ⊗ hxy) hyz).hom := by monoidal
      rw [reassoc_of% h1]
      have h2 : (α_ cwx (x.act ⊗ hxy) hyz).hom ≫ (cwx ◁ (evx ▷ hyz)) =
          ((cwx ◁ evx) ▷ hyz) ≫ (α_ cwx (cxy ⊗ y.act) hyz).hom :=
        (associator_naturality_middle _ _ _).symm
      rw [reassoc_of% h2]
      have h3 : (α_ cwx (cxy ⊗ y.act) hyz).hom ≫ (cwx ◁ (α_ cxy y.act hyz).hom) ≫
          (cwx ◁ (cxy ◁ evy)) =
          ((α_ cwx cxy y.act).inv ▷ hyz) ≫ (α_ (cwx ⊗ cxy) y.act hyz).hom ≫
          ((cwx ⊗ cxy) ◁ evy) ≫ (α_ cwx cxy (cyz ⊗ z.act)).hom := by
        have ha : (α_ cwx (cxy ⊗ y.act) hyz).hom ≫ (cwx ◁ (α_ cxy y.act hyz).hom) =
            ((α_ cwx cxy y.act).inv ▷ hyz) ≫ (α_ (cwx ⊗ cxy) y.act hyz).hom ≫
            (α_ cwx cxy (y.act ⊗ hyz)).hom := by monoidal
        rw [reassoc_of% ha, ← associator_naturality_right]
        rfl
      rw [reassoc_of% h3]
      have h4 : (α_ cwx cxy (cyz ⊗ z.act)).hom ≫ (cwx ◁ (α_ cxy cyz z.act).inv) ≫
          (cwx ◁ (eComp V x.obj y.obj z.obj ▷ z.act)) ≫ (α_ cwx _ z.act).inv =
          (α_ (cwx ⊗ cxy) cyz z.act).inv ≫
          (((α_ cwx cxy cyz).hom ≫ (cwx ◁ eComp V x.obj y.obj z.obj)) ▷ z.act) := by
        have hb : (α_ cwx cxy (cyz ⊗ z.act)).hom ≫ (cwx ◁ (α_ cxy cyz z.act).inv) =
            (α_ (cwx ⊗ cxy) cyz z.act).inv ≫ ((α_ cwx cxy cyz).hom ▷ z.act) ≫
            (α_ cwx (cxy ⊗ cyz) z.act).hom := by monoidal
        rw [reassoc_of% hb, associator_inv_naturality_middle,
          Iso.hom_inv_id_assoc, ← comp_whiskerRight]
      rw [reassoc_of% h4, comp_whiskerRight, Category.assoc]
    have hR : w.act ◁ (curry ((α_ w.act hwx hxy).inv ≫ (evw ▷ hxy) ≫ (α_ cwx x.act hxy).hom ≫
          (cwx ◁ evx) ≫ (α_ cwx cxy y.act).inv ≫ (eComp V w.obj x.obj y.obj ▷ y.act)) ▷ hyz) ≫
        (α_ w.act _ hyz).inv ≫ ((ihom.ev w.act).app _ ▷ hyz) ≫ (α_ _ y.act hyz).hom ≫
        (_ ◁ evy) ≫ (α_ _ cyz z.act).inv ≫ (eComp V w.obj y.obj z.obj ▷ z.act) =
        (α_ w.act (hwx ⊗ hxy) hyz).inv ≫
        (((α_ w.act hwx hxy).inv ≫ (evw ▷ hxy) ≫ (α_ cwx x.act hxy).hom ≫
          (cwx ◁ evx) ≫ (α_ cwx cxy y.act).inv) ▷ hyz) ≫
        (α_ (cwx ⊗ cxy) y.act hyz).hom ≫ ((cwx ⊗ cxy) ◁ evy) ≫
        (α_ (cwx ⊗ cxy) cyz z.act).inv ≫
        ((eComp V w.obj x.obj y.obj ▷ cyz) ≫ eComp V w.obj y.obj z.obj) ▷ z.act := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
        uncurry_curry]
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_inv_naturality_left_assoc]
    have hL' : w.act ◁ (hwx ◁ curry ((α_ x.act hxy hyz).inv ≫ (evx ▷ hyz) ≫
          (α_ cxy y.act hyz).hom ≫ (cxy ◁ evy) ≫ (α_ cxy cyz z.act).inv ≫
          (eComp V x.obj y.obj z.obj ▷ z.act))) ≫
        (α_ w.act hwx _).inv ≫ (evw ▷ _) ≫ (α_ cwx x.act _).hom ≫
        (cwx ◁ (ihom.ev x.act).app _) ≫ (α_ cwx _ z.act).inv ≫
        (eComp V w.obj x.obj z.obj ▷ z.act) =
        w.act ◁ (α_ hwx hxy hyz).inv ≫
        (α_ w.act (hwx ⊗ hxy) hyz).inv ≫
        (((α_ w.act hwx hxy).inv ≫ (evw ▷ hxy) ≫ (α_ cwx x.act hxy).hom ≫
          (cwx ◁ evx) ≫ (α_ cwx cxy y.act).inv) ▷ hyz) ≫
        (α_ (cwx ⊗ cxy) y.act hyz).hom ≫ ((cwx ⊗ cxy) ◁ evy) ≫
        (α_ (cwx ⊗ cxy) cyz z.act).inv ≫
        ((α_ cwx cxy cyz).hom ≫ (cwx ◁ eComp V x.obj y.obj z.obj) ≫
          eComp V w.obj x.obj z.obj) ▷ z.act := by
      have h := congrArg (w.act ◁ (α_ hwx hxy hyz).inv ≫ ·) hL
      simp only [← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, Category.id_comp] at h
      simpa only [Category.assoc] using h
    have hassoc : (eComp V w.obj x.obj y.obj ▷ cyz) ≫ eComp V w.obj y.obj z.obj =
        (α_ cwx cxy cyz).hom ≫ (cwx ◁ eComp V x.obj y.obj z.obj) ≫ eComp V w.obj x.obj z.obj := by
      rw [← Iso.inv_comp_eq]
      exact e_assoc V w.obj x.obj y.obj z.obj
    rw [hR, hL', hassoc]

/-- `uncurry'` of the identity morphism in `Completion V C`. -/
lemma uncurry'_eId_completion (x : Completion V C) :
    uncurry' (X := x.act)
      (eId V x : 𝟙_ V ⟶ (ihom x.act).obj ((x.obj ⟶[V] x.obj) ⊗ x.act)) =
      (λ_ x.act).inv ≫ (eId V x.obj ▷ x.act) :=
  uncurry'_curry' _

/-- `uncurry` of composition in `Completion V C`. -/
lemma uncurry_eComp_completion (x y z : Completion V C) :
    uncurry (eComp V x y z : (x ⟶[V] y) ⊗ (y ⟶[V] z) ⟶
        (ihom x.act).obj ((x.obj ⟶[V] z.obj) ⊗ z.act)) =
      (α_ x.act (x ⟶[V] y) (y ⟶[V] z)).inv ≫
      ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ (y ⟶[V] z)) ≫
      (α_ (x.obj ⟶[V] y.obj) y.act (y ⟶[V] z)).hom ≫
      ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
      (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
      (eComp V x.obj y.obj z.obj ▷ z.act) :=
  uncurry_curry _

/-- Lemma 5.2: For every `x = a ◀ u ∈ C̄`, the canonical `V`-functor
`L^{a ◀ u} = a ◀ (u ⊗ -) : V̂ → C̄`. -/
@[expose]
noncomputable def completionLeftVFunctor (x : Completion V C) :
    EnrichedFunctor V V (Completion V C) where
  obj v := Completion.mk x.obj (x.act ⊗ v)
  map v w :=
    curry ((α_ x.act v ((ihom v).obj w)).hom ≫
      (x.act ◁ (ihom.ev v).app w) ≫
      (λ_ (x.act ⊗ w)).inv ≫ (eId V x.obj ▷ (x.act ⊗ w)))
  map_id v := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry] -- unfold `Completion` enriched data
    change (x.act ⊗ v) ◁ (eId V v : 𝟙_ V ⟶ (ihom v).obj v) ≫ _ =
      uncurry (curry' ((λ_ (x.act ⊗ v)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v))))
    have hα : (x.act ⊗ v) ◁ curry (ρ_ v).hom ≫ (α_ x.act v ((ihom v).obj v)).hom =
        (α_ x.act v (𝟙_ V)).hom ≫ x.act ◁ (v ◁ curry (ρ_ v).hom) :=
      associator_naturality_right x.act v (curry (ρ_ v).hom)
    rw [MonoidalClosed.enrichedCategorySelf_id, ← curry'_id, MonoidalClosed.curry',
      MonoidalClosed.curry', Category.comp_id, uncurry_curry, reassoc_of% hα,
      ← whiskerLeft_comp_assoc]
    have hev : (v ◁ curry (ρ_ v).hom) ≫ (ihom.ev v).app v = (ρ_ v).hom := by
      rw [← uncurry_eq, uncurry_curry]
    rw [hev]
    have hcoh : (α_ x.act v (𝟙_ V)).hom ≫ (x.act ◁ (ρ_ v).hom) = (ρ_ (x.act ⊗ v)).hom := by
      monoidal
    rw [reassoc_of% hcoh]
  map_comp v w z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    change (x.act ⊗ v) ◁ (MonoidalClosed.comp v w z) ≫ _ = -- unfold `Completion` enriched data
      (x.act ⊗ v) ◁ (_ ⊗ₘ _) ≫ uncurry
        (eComp V (Completion.mk x.obj (x.act ⊗ v))
          (Completion.mk x.obj (x.act ⊗ w)) (Completion.mk x.obj (x.act ⊗ z)) :
          _ ⟶ (ihom (x.act ⊗ v)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ z)))
    rw [uncurry_eComp_completion]
    have hL : (x.act ⊗ v) ◁ MonoidalClosed.comp v w z ≫
        (α_ x.act v ((ihom v).obj z)).hom ≫ (x.act ◁ (ihom.ev v).app z) =
        (α_ x.act v ((ihom v).obj w ⊗ (ihom w).obj z)).hom ≫
        (x.act ◁ ((α_ v ((ihom v).obj w) ((ihom w).obj z)).inv ≫
          ((ihom.ev v).app w ▷ (ihom w).obj z) ≫ (ihom.ev w).app z)) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
        uncurry_monoidalClosed_comp]
    rw [reassoc_of% hL]
    let fvw := curry ((α_ x.act v ((ihom v).obj w)).hom ≫ (x.act ◁ (ihom.ev v).app w) ≫
      (λ_ (x.act ⊗ w)).inv ≫ (eId V x.obj ▷ (x.act ⊗ w)))
    let fwz := curry ((α_ x.act w ((ihom w).obj z)).hom ≫ (x.act ◁ (ihom.ev w).app z) ≫
      (λ_ (x.act ⊗ z)).inv ≫ (eId V x.obj ▷ (x.act ⊗ z)))
    have hR1 : (x.act ⊗ v) ◁ (fvw ⊗ₘ fwz) ≫
        (α_ (x.act ⊗ v) _ _).inv ≫
        ((ihom.ev (x.act ⊗ v)).app _ ▷ _) ≫ (α_ _ _ _).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ (ihom.ev (x.act ⊗ w)).app _) =
        (α_ (x.act ⊗ v) ((ihom v).obj w) ((ihom w).obj z)).inv ≫
        (((x.act ⊗ v) ◁ fvw ≫ (ihom.ev (x.act ⊗ v)).app _) ▷ (ihom w).obj z) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ w) ((ihom w).obj z)).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ ((x.act ⊗ w) ◁ fwz ≫ (ihom.ev (x.act ⊗ w)).app _)) := by
      rw [tensorHom_def, whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    change _ = (x.act ⊗ v) ◁ (fvw ⊗ₘ fwz) ≫ -- unfold `Completion` enriched data
      (α_ (x.act ⊗ v) ((ihom (x.act ⊗ v)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ w)))
        ((ihom (x.act ⊗ w)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ z)))).inv ≫
      ((ihom.ev (x.act ⊗ v)).app ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ w)) ▷
        (ihom (x.act ⊗ w)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ z))) ≫
      (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ w)
        ((ihom (x.act ⊗ w)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ z)))).hom ≫
      ((x.obj ⟶[V] x.obj) ◁ (ihom.ev (x.act ⊗ w)).app ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ z))) ≫
      (α_ (x.obj ⟶[V] x.obj) (x.obj ⟶[V] x.obj) (x.act ⊗ z)).inv ≫
      (eComp V x.obj x.obj x.obj ▷ (x.act ⊗ z))
    rw [reassoc_of% hR1, ← uncurry_eq, ← uncurry_eq, uncurry_curry, uncurry_curry]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have hid := e_id_comp V x.obj x.obj
    have hmid : (eId V x.obj ▷ (x.act ⊗ w)) ▷ (ihom w).obj z ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ w) ((ihom w).obj z)).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ (α_ x.act w ((ihom w).obj z)).hom) ≫
        ((x.obj ⟶[V] x.obj) ◁ (x.act ◁ (ihom.ev w).app z)) ≫
        ((x.obj ⟶[V] x.obj) ◁ (λ_ (x.act ⊗ z)).inv) ≫
        ((x.obj ⟶[V] x.obj) ◁ (eId V x.obj ▷ (x.act ⊗ z))) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.obj ⟶[V] x.obj) (x.act ⊗ z)).inv ≫
        (eComp V x.obj x.obj x.obj ▷ (x.act ⊗ z)) =
        (α_ (𝟙_ V) (x.act ⊗ w) ((ihom w).obj z)).hom ≫
        (𝟙_ V ◁ (α_ x.act w ((ihom w).obj z)).hom) ≫
        (𝟙_ V ◁ (x.act ◁ (ihom.ev w).app z)) ≫
        (eId V x.obj ▷ (x.act ⊗ z)) := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc]
      have hstep : (eId V x.obj ▷ (𝟙_ V ⊗ (x.act ⊗ z))) ≫
          ((x.obj ⟶[V] x.obj) ◁ (eId V x.obj ▷ (x.act ⊗ z))) ≫
          (α_ (x.obj ⟶[V] x.obj) (x.obj ⟶[V] x.obj) (x.act ⊗ z)).inv ≫
          (eComp V x.obj x.obj x.obj ▷ (x.act ⊗ z)) =
          (𝟙_ V ◁ (λ_ (x.act ⊗ z)).hom) ≫ (eId V x.obj ▷ (x.act ⊗ z)) := by
        rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight]
        have hid2 : ((x.obj ⟶[V] x.obj) ◁ eId V x.obj) ≫ eComp V x.obj x.obj x.obj =
            (ρ_ (x.obj ⟶[V] x.obj)).hom := by
          rw [← Category.comp_id (ρ_ (x.obj ⟶[V] x.obj)).hom, ← Iso.inv_comp_eq]
          exact e_comp_id V x.obj x.obj
        have hco : (α_ (𝟙_ V) (𝟙_ V) (x.act ⊗ z)).inv ≫
            ((ρ_ (𝟙_ V)).hom ▷ (x.act ⊗ z)) = 𝟙_ V ◁ (λ_ (x.act ⊗ z)).hom := by monoidal
        rw [hid2, ← comp_whiskerRight, rightUnitor_naturality, comp_whiskerRight, reassoc_of% hco]
      rw [hstep, whiskerLeft_inv_hom_assoc]
    rw [hmid]
    have hfin : (α_ (x.act ⊗ v) ((ihom v).obj w) ((ihom w).obj z)).inv ≫
        ((α_ x.act v ((ihom v).obj w)).hom ▷ (ihom w).obj z) ≫
        ((x.act ◁ (ihom.ev v).app w) ▷ (ihom w).obj z) ≫
        ((λ_ (x.act ⊗ w)).inv ▷ (ihom w).obj z) ≫
        (α_ (𝟙_ V) (x.act ⊗ w) ((ihom w).obj z)).hom ≫
        (𝟙_ V ◁ (α_ x.act w ((ihom w).obj z)).hom) ≫
        (𝟙_ V ◁ (x.act ◁ (ihom.ev w).app z)) =
        (α_ x.act v ((ihom v).obj w ⊗ (ihom w).obj z)).hom ≫
        (x.act ◁ (α_ v ((ihom v).obj w) ((ihom w).obj z)).inv) ≫
        (x.act ◁ ((ihom.ev v).app w ▷ (ihom w).obj z)) ≫
        (x.act ◁ (ihom.ev w).app z) ≫ (λ_ (x.act ⊗ z)).inv := by
      have hp1 : (α_ (x.act ⊗ v) ((ihom v).obj w) ((ihom w).obj z)).inv ≫
          ((α_ x.act v ((ihom v).obj w)).hom ▷ (ihom w).obj z) =
          (α_ x.act v ((ihom v).obj w ⊗ (ihom w).obj z)).hom ≫
          (x.act ◁ (α_ v ((ihom v).obj w) ((ihom w).obj z)).inv) ≫
          (α_ x.act (v ⊗ (ihom v).obj w) ((ihom w).obj z)).inv := by monoidal
      rw [reassoc_of% hp1]
      have hp2 : (α_ x.act (v ⊗ (ihom v).obj w) ((ihom w).obj z)).inv ≫
          ((x.act ◁ (ihom.ev v).app w) ▷ (ihom w).obj z) =
          (x.act ◁ ((ihom.ev v).app w ▷ (ihom w).obj z)) ≫
          (α_ x.act w ((ihom w).obj z)).inv :=
        (associator_inv_naturality_middle _ _ _).symm
      rw [reassoc_of% hp2]
      have hp3 : (α_ x.act w ((ihom w).obj z)).inv ≫
          ((λ_ (x.act ⊗ w)).inv ▷ (ihom w).obj z) ≫
          (α_ (𝟙_ V) (x.act ⊗ w) ((ihom w).obj z)).hom ≫
          (𝟙_ V ◁ (α_ x.act w ((ihom w).obj z)).hom) =
          (λ_ (x.act ⊗ (w ⊗ (ihom w).obj z))).inv := by monoidal
      rw [reassoc_of% hp3, ← leftUnitor_inv_naturality]
      rfl
    rw [reassoc_of% hfin]

/-- Proposition 5.3: The underlying left adjoint functor `L_{a ◀ u} : V ⥤ C̄^V`. -/
@[expose]
noncomputable def completionLeftFunctor (x : Completion V C) :
    V ⥤ ForgetEnrichment V (Completion V C) :=
  (vhatForgetEquiv V).inverse ⋙ (completionLeftVFunctor x).forget

/-- Explicit morphism action of `completionLeftFunctor x`. -/
lemma completionLeftFunctor_map_homTo (x : Completion V C) {v w : V} (f : v ⟶ w) :
    ForgetEnrichment.homTo V ((completionLeftFunctor x).map f) =
      curry' ((x.act ◁ f) ≫ (λ_ (x.act ⊗ w)).inv ≫ (eId V x.obj ▷ (x.act ⊗ w))) := by
  let m : (ihom v).obj w ⟶ (ihom (x.act ⊗ v)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ w)) :=
    (completionLeftVFunctor x).map v w
  change curry' f ≫ m = -- unfold `Completion` enriched data
    curry' ((x.act ◁ f) ≫ (λ_ (x.act ⊗ w)).inv ≫ (eId V x.obj ▷ (x.act ⊗ w)))
  apply uncurry'_injective (X := x.act ⊗ v)
  rw [uncurry'_curry', MonoidalClosed.uncurry', uncurry_natural_left]
  have hm : uncurry m = (α_ x.act v ((ihom v).obj w)).hom ≫ (x.act ◁ (ihom.ev v).app w) ≫
      (λ_ (x.act ⊗ w)).inv ≫ (eId V x.obj ▷ (x.act ⊗ w)) := uncurry_curry _
  rw [hm]
  have h1 : (ρ_ (x.act ⊗ v)).inv ≫ (x.act ⊗ v) ◁ curry' f ≫
      (α_ x.act v ((ihom v).obj w)).hom ≫ (x.act ◁ (ihom.ev v).app w) = x.act ◁ f := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
      MonoidalClosed.curry', uncurry_curry]
    have hcoh : (ρ_ (x.act ⊗ v)).inv ≫ (α_ x.act v (𝟙_ V)).hom ≫
        (x.act ◁ (ρ_ v).hom) = 𝟙 (x.act ⊗ v) := by monoidal
    rw [whiskerLeft_comp, reassoc_of% hcoh]
  rw [reassoc_of% h1]

/-- Corollary 5.4 (`cor:CBarTensored`): Direct `V`-adjunction
`L^{a ◀ u} ⊣_V C̄(a ◀ u → -)` exhibiting `Completion V C` as a tensored `V`-category. -/
@[expose]
noncomputable def completionLeftVAdj (x : Completion V C) :
    VAdjunction (completionLeftVFunctor x) (vRepFunctor V (Completion V C) x) where
  homIso v y := ihomTensorIso x.act v ((x.obj ⟶[V] y.obj) ⊗ y.act)
  naturality_left v₁ v₂ y := by
    let f₁₂ : (ihom v₁).obj v₂ ⟶
        (ihom (x.act ⊗ v₁)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v₂)) :=
      (completionLeftVFunctor x).map v₁ v₂ -- unfold `Completion` enriched data
    change MonoidalClosed.comp v₁ v₂ ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫
        (ihomTensorIso x.act v₁ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv =
      (f₁₂ ⊗ₘ (ihomTensorIso x.act v₂ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv) ≫
        (eComp V (Completion.mk x.obj (x.act ⊗ v₁)) (Completion.mk x.obj (x.act ⊗ v₂)) y :
          ((ihom (x.act ⊗ v₁)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v₂)) ⊗
            (ihom (x.act ⊗ v₂)).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) ⟶
          (ihom (x.act ⊗ v₁)).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_ihomTensorIso_inv]
    have hec : uncurry (eComp V (Completion.mk x.obj (x.act ⊗ v₁))
          (Completion.mk x.obj (x.act ⊗ v₂)) y :
          ((ihom (x.act ⊗ v₁)).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v₂)) ⊗
            (ihom (x.act ⊗ v₂)).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) ⟶
          (ihom (x.act ⊗ v₁)).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) =
        (α_ (x.act ⊗ v₁) _ _).inv ≫
        ((ihom.ev (x.act ⊗ v₁)).app ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v₂)) ▷ _) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ v₂) _).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ (ihom.ev (x.act ⊗ v₂)).app ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.obj ⟶[V] y.obj) y.act).inv ≫
        (eComp V x.obj x.obj y.obj ▷ y.act) :=
      uncurry_eComp_completion (Completion.mk x.obj (x.act ⊗ v₁))
        (Completion.mk x.obj (x.act ⊗ v₂)) y
    rw [hec]
    have hL : (x.act ⊗ v₁) ◁ MonoidalClosed.comp v₁ v₂ ((ihom x.act).obj
            ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫
        (α_ x.act v₁ _).hom ≫ (x.act ◁ (ihom.ev v₁).app ((ihom x.act).obj _)) ≫
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) =
        (α_ x.act v₁ _).hom ≫ (x.act ◁ (α_ v₁ _ _).inv) ≫
        (x.act ◁ ((ihom.ev v₁).app v₂ ▷ _)) ≫
        (x.act ◁ (ihom.ev v₂).app ((ihom x.act).obj _)) ≫
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) := by
      have hmc : v₁ ◁ MonoidalClosed.comp v₁ v₂ ((ihom x.act).obj
            ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫
          (ihom.ev v₁).app ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) =
          (α_ v₁ ((ihom v₁).obj v₂) _).inv ≫ ((ihom.ev v₁).app v₂ ▷ _) ≫
          (ihom.ev v₂).app ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act)) :=
        uncurry_monoidalClosed_comp _ _ _
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hmc]
      simp only [whiskerLeft_comp, Category.assoc]
    rw [hL]
    have hR1 : (x.act ⊗ v₁) ◁ (f₁₂ ⊗ₘ
          (ihomTensorIso x.act v₂ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv) ≫
        (α_ (x.act ⊗ v₁) _ _).inv ≫ ((ihom.ev (x.act ⊗ v₁)).app _ ▷ _) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ v₂) _).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ (ihom.ev (x.act ⊗ v₂)).app _) =
        (α_ (x.act ⊗ v₁) _ _).inv ≫
        (((α_ x.act v₁ _).hom ≫ (x.act ◁ (ihom.ev v₁).app v₂) ≫
          (λ_ (x.act ⊗ v₂)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v₂))) ▷ _) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ v₂) _).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ ((α_ x.act v₂ _).hom ≫
          (x.act ◁ (ihom.ev v₂).app ((ihom x.act).obj _)) ≫
          (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act))) := by
      rw [tensorHom_def, whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← uncurry_eq, ← uncurry_eq, uncurry_ihomTensorIso_inv]
      have hf : uncurry f₁₂ = (α_ x.act v₁ _).hom ≫ (x.act ◁ (ihom.ev v₁).app v₂) ≫
          (λ_ (x.act ⊗ v₂)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v₂)) := uncurry_curry _
      rw [hf]
    rw [reassoc_of% hR1]
    let T := (ihom v₂).obj ((ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))
    have hR2 : (((λ_ (x.act ⊗ v₂)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v₂))) ▷ T) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ v₂) T).hom ≫
        ((x.obj ⟶[V] x.obj) ◁ ((α_ x.act v₂ T).hom ≫
          (x.act ◁ (ihom.ev v₂).app ((ihom x.act).obj _)) ≫
          (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act))) ≫
        (α_ (x.obj ⟶[V] x.obj) (x.obj ⟶[V] y.obj) y.act).inv ≫
        (eComp V x.obj x.obj y.obj ▷ y.act) =
        (α_ x.act v₂ T).hom ≫
        (x.act ◁ (ihom.ev v₂).app ((ihom x.act).obj _)) ≫
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) := by
      have hco : ((λ_ (x.act ⊗ v₂)).inv ▷ T) ≫ (eId V x.obj ▷ (x.act ⊗ v₂) ▷ T) ≫
          (α_ (x.obj ⟶[V] x.obj) (x.act ⊗ v₂) T).hom =
          (λ_ ((x.act ⊗ v₂) ⊗ T)).inv ≫ (eId V x.obj ▷ ((x.act ⊗ v₂) ⊗ T)) := by monoidal
      rw [comp_whiskerRight_assoc, reassoc_of% hco, ← whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc]
      have hco2 : (λ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
          (α_ (𝟙_ V) (x.obj ⟶[V] y.obj) y.act).inv ≫
          ((eId V x.obj ▷ (x.obj ⟶[V] y.obj)) ▷ y.act) ≫
          (eComp V x.obj x.obj y.obj ▷ y.act) = 𝟙 _ := by
        have hco3 : (λ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
            (α_ (𝟙_ V) (x.obj ⟶[V] y.obj) y.act).inv = (λ_ (x.obj ⟶[V] y.obj)).inv ▷ y.act := by
          monoidal
        rw [reassoc_of% hco3, ← comp_whiskerRight, ← comp_whiskerRight,
          e_id_comp, id_whiskerRight]
      rw [hco2, Category.comp_id]
    simp only [comp_whiskerRight, Category.assoc]
    rw [show ((λ_ (x.act ⊗ v₂)).inv ▷ T) ≫ ((eId V x.obj ▷ (x.act ⊗ v₂)) ▷ T) ≫ _ = _ from by
      simpa only [comp_whiskerRight, Category.assoc] using hR2]
    have hfin : (α_ (x.act ⊗ v₁) ((ihom v₁).obj v₂) T).inv ≫
        ((α_ x.act v₁ ((ihom v₁).obj v₂)).hom ▷ T) ≫
        ((x.act ◁ (ihom.ev v₁).app v₂) ▷ T) ≫ (α_ x.act v₂ T).hom =
        (α_ x.act v₁ ((ihom v₁).obj v₂ ⊗ T)).hom ≫
        (x.act ◁ (α_ v₁ ((ihom v₁).obj v₂) T).inv) ≫
        (x.act ◁ ((ihom.ev v₁).app v₂ ▷ T)) := by
      have hp1 : (α_ (x.act ⊗ v₁) ((ihom v₁).obj v₂) T).inv ≫
          ((α_ x.act v₁ ((ihom v₁).obj v₂)).hom ▷ T) =
          (α_ x.act v₁ ((ihom v₁).obj v₂ ⊗ T)).hom ≫
          (x.act ◁ (α_ v₁ ((ihom v₁).obj v₂) T).inv) ≫
          (α_ x.act (v₁ ⊗ (ihom v₁).obj v₂) T).inv := by monoidal
      rw [reassoc_of% hp1]
      have hp2 : (α_ x.act (v₁ ⊗ (ihom v₁).obj v₂) T).inv ≫
          ((x.act ◁ (ihom.ev v₁).app v₂) ▷ T) ≫ (α_ x.act v₂ T).hom =
          x.act ◁ ((ihom.ev v₁).app v₂ ▷ T) := by
        rw [← associator_inv_naturality_middle_assoc]
        dsimp only [Functor.id_obj]
        rw [Iso.inv_hom_id, Category.comp_id]
      rw [hp2]
    exact (by
      have h := congrArg (· ≫ x.act ◁ (ihom.ev v₂).app ((ihom x.act).obj
          ((x.obj ⟶[V] y.obj) ⊗ y.act)) ≫ (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act))
        hfin.symm
      simpa only [Category.assoc] using h)
  naturality_right v y₁ y₂ := by
    change eComp V (Completion.mk x.obj (x.act ⊗ v)) y₁ y₂ ≫ -- unfold `Completion` enriched data
        (ihomTensorIso x.act v ((x.obj ⟶[V] y₂.obj) ⊗ y₂.act)).hom =
      ((ihomTensorIso x.act v ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)).hom ⊗ₘ
          curry (eComp V x y₁ y₂)) ≫
        MonoidalClosed.comp v ((ihom x.act).obj ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act))
          ((ihom x.act).obj ((x.obj ⟶[V] y₂.obj) ⊗ y₂.act))
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_ihomTensorIso_hom, uncurry_curry,
      uncurry_tensor_monoidalClosed_comp]
    have hR : x.act ◁ ((α_ v _ _).inv ≫
          (uncurry (ihomTensorIso x.act v _).hom ▷ _) ≫
          uncurry (curry (eComp V x y₁ y₂))) ≫
        (ihom.ev x.act).app ((x.obj ⟶[V] y₂.obj) ⊗ y₂.act) =
        (α_ x.act v _).inv ≫ (α_ (x.act ⊗ v) _ _).inv ≫
        ((ihom.ev (x.act ⊗ v)).app ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act) ▷ _) ≫
        (α_ (x.obj ⟶[V] y₁.obj) y₁.act _).hom ≫
        ((x.obj ⟶[V] y₁.obj) ◁ (ihom.ev y₁.act).app ((y₁.obj ⟶[V] y₂.obj) ⊗ y₂.act)) ≫
        (α_ (x.obj ⟶[V] y₁.obj) (y₁.obj ⟶[V] y₂.obj) y₂.act).inv ≫
        (eComp V x.obj y₁.obj y₂.obj ▷ y₂.act) := by
      rw [uncurry_curry, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        ← uncurry_eq]
      change _ ≫ _ ≫ uncurry (eComp V x y₁ y₂ : -- unfold `Completion` enriched data
        _ ⟶ (ihom x.act).obj ((x.obj ⟶[V] y₂.obj) ⊗ y₂.act)) = _
      rw [uncurry_eComp_completion]
      have hev : x.act ◁ (uncurry (ihomTensorIso x.act v
            ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)).hom ▷ (y₁ ⟶[V] y₂)) ≫
          (α_ x.act ((ihom x.act).obj ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)) (y₁ ⟶[V] y₂)).inv ≫
          ((ihom.ev x.act).app _ ▷ (y₁ ⟶[V] y₂)) =
          (α_ x.act _ (y₁ ⟶[V] y₂)).inv ≫ ((α_ x.act v _).inv ▷ (y₁ ⟶[V] y₂)) ≫
          ((ihom.ev (x.act ⊗ v)).app _ ▷ (y₁ ⟶[V] y₂)) := by
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← uncurry_eq,
          uncurry_ihomTensorIso_hom, uncurry_curry, comp_whiskerRight]
      -- Unfold `Completion` enriched hom/composition definition.
      change x.act ◁ _ ≫ (x.act ◁ (uncurry (ihomTensorIso x.act v
            ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)).hom ▷ (y₁ ⟶[V] y₂))) ≫
          (α_ x.act ((ihom x.act).obj ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)) (y₁ ⟶[V] y₂)).inv ≫ _ = _
      rw [reassoc_of% hev]
      let H₁ := (ihom (x.act ⊗ v)).obj ((x.obj ⟶[V] y₁.obj) ⊗ y₁.act)
      have ha : x.act ◁ (α_ v H₁ (y₁ ⟶[V] y₂)).inv ≫ (α_ x.act (v ⊗ H₁) (y₁ ⟶[V] y₂)).inv ≫
            ((α_ x.act v H₁).inv ▷ (y₁ ⟶[V] y₂)) =
          (α_ x.act v (H₁ ⊗ (y₁ ⟶[V] y₂))).inv ≫ (α_ (x.act ⊗ v) H₁ (y₁ ⟶[V] y₂)).inv := by
        monoidal
      rw [reassoc_of% ha]
      rfl
    rw [uncurry_eq, hR]
    have hL : x.act ◁ (v ◁ eComp V (Completion.mk x.obj (x.act ⊗ v)) y₁ y₂) ≫
        (α_ x.act v _).inv ≫ (ihom.ev (x.act ⊗ v)).app _ =
        (α_ x.act v _).inv ≫
        uncurry (eComp V (Completion.mk x.obj (x.act ⊗ v)) y₁ y₂ :
          _ ⟶ (ihom (x.act ⊗ v)).obj ((x.obj ⟶[V] y₂.obj) ⊗ y₂.act)) := by
      rw [associator_inv_naturality_right_assoc, uncurry_eq]
    exact hL.trans (congrArg ((α_ x.act v _).inv ≫ ·)
      (uncurry_eComp_completion (Completion.mk x.obj (x.act ⊗ v)) y₁ y₂))

/-- Proposition 5.3: The underlying adjunction `L_{a ◀ u} ⊣ R_{a ◀ u}` for `Completion V C`. -/
@[expose]
noncomputable def completionLeftAdj (x : Completion V C) :
    completionLeftFunctor x ⊣ repFunctor V (Completion V C) x :=
  underlyingAdjOfVRepVAdj (completionLeftVAdj x)

/-- Corollary 5.4: `Completion V C` is oplax tensored. -/
lemma completion_isOplaxTensored : IsOplaxTensored V (Completion V C) :=
  fun x => ⟨completionLeftFunctor x, ⟨completionLeftAdj x⟩⟩

/-- Corollary 5.4 (`cor:CBarTensored`): The completion `Completion V C` is tensored. -/
lemma completion_isTensored : IsTensored V (Completion V C) :=
  fun x => ⟨completionLeftVFunctor x, ⟨completionLeftVAdj x⟩⟩

/-- Explicit unit of `completionLeftAdj x`:
`η^{C̄}_{a ◀ u, v} = curry ((λ_{u ⊗ v})⁻¹ ≫ (j_a ▷ (u ⊗ v)))`. -/
lemma adjUnit_completionLeftAdj (x : Completion V C) (v : V) :
    (adjUnit completionLeftAdj x v : v ⟶ (ihom x.act).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v))) =
      curry ((λ_ (x.act ⊗ v)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v))) := by
  have h0 : (adjUnit completionLeftAdj x v :
      v ⟶ (ihom x.act).obj ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v))) =
      uncurry' (eId V (Completion.mk x.obj (x.act ⊗ v)) ≫
        (ihomTensorIso x.act v ((x.obj ⟶[V] x.obj) ⊗ (x.act ⊗ v))).hom) :=
    adjUnit_underlyingAdjOfVRepVAdj (completionLeftVAdj x) v
  rw [h0]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_uncurry', uncurry_natural_left, uncurry_natural_left,
    uncurry_ihomTensorIso_hom, uncurry_curry] -- unfold `Completion` enriched data
  change x.act ◁ (ρ_ v).inv ≫ x.act ◁ (v ◁ eId V (Completion.mk x.obj (x.act ⊗ v))) ≫
      (α_ x.act v _).inv ≫ (ihom.ev (x.act ⊗ v)).app _ = _
  rw [associator_inv_naturality_right_assoc, ← uncurry_eq]
  change x.act ◁ (ρ_ v).inv ≫ (α_ x.act v (𝟙_ V)).inv ≫ -- unfold `Completion` enriched data
      uncurry (curry' ((λ_ (x.act ⊗ v)).inv ≫ (eId V x.obj ▷ (x.act ⊗ v)))) = _
  rw [MonoidalClosed.curry', uncurry_curry]
  have hcoh : x.act ◁ (ρ_ v).inv ≫ (α_ x.act v (𝟙_ V)).inv ≫ (ρ_ (x.act ⊗ v)).hom =
      𝟙 (x.act ⊗ v) := by monoidal
  rw [reassoc_of% hcoh]

end CompletionDef

/-! ### Part 2: Section 5.2 — Universal property of completion -/

section UniversalProperty

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Typed wrapper for the hom-isomorphism `((LV a).obj u ⟶[V] b) ≅ (ihom u).obj (a ⟶[V] b)`
of a `V`-adjunction `LV a ⊣_V R^a`, avoiding implicit-transparency mismatches. -/
@[expose]
noncomputable def vadjHomIso {D : Type uD} [EnrichedCategory V D]
    {LV : D → EnrichedFunctor V V D}
    (vadj : ∀ d : D, VAdjunction (LV d) (vRepFunctor V D d))
    (a b : D) (u : V) :
    ((LV a).obj u ⟶[V] b) ≅ (ihom u).obj (a ⟶[V] b) :=
  (vadj a).homIso u b

/-- Typed wrapper for the underlying unit `u ⟶ (a ⟶[V] (LV a).obj u)` of a `V`-adjunction
`LV a ⊣_V R^a`. -/
@[expose]
noncomputable def vadjUnit {D : Type uD} [EnrichedCategory V D]
    {LV : D → EnrichedFunctor V V D}
    (vadj : ∀ d : D, VAdjunction (LV d) (vRepFunctor V D d))
    (a : D) (u : V) :
    u ⟶ (a ⟶[V] (LV a).obj u) :=
  adjUnit (fun d => underlyingAdjOfVRepVAdj (vadj d)) a u

/-- Key helper for a tensored `V`-category: for any `V`-adjunction `LV a ⊣_V R^a` and any
`f : X ⟶ ((LV a).obj u ⟶[V] b)`, composing `(η^D_{a,u} ⊗ₘ f) ≫ eComp` equals
`uncurry (f ≫ (vadjHomIso vadj a b u).hom)`. -/
lemma adjUnit_tensor_comp_eq_uncurry_homIso {D : Type uD} [EnrichedCategory V D]
    (LV : D → EnrichedFunctor V V D)
    (vadj : ∀ d : D, VAdjunction (LV d) (vRepFunctor V D d))
    (a b : D) (u X : V) (f : X ⟶ ((LV a).obj u ⟶[V] b)) :
    (vadjUnit vadj a u ⊗ₘ f) ≫ eComp V a ((LV a).obj u) b =
      uncurry (f ≫ (vadjHomIso vadj a b u).hom) := by
  have hnat : eComp V ((LV a).obj u) ((LV a).obj u) b ≫ (vadjHomIso vadj a b u).hom =
      ((vadjHomIso vadj a ((LV a).obj u) u).hom ⊗ₘ curry (eComp V a ((LV a).obj u) b)) ≫
        MonoidalClosed.comp u (a ⟶[V] (LV a).obj u) (a ⟶[V] b) :=
    (vadj a).naturality_right u ((LV a).obj u) b
  have h1 : (λ_ X).inv ≫ (eId V ((LV a).obj u) ⊗ₘ f) ≫
        eComp V ((LV a).obj u) ((LV a).obj u) b ≫ (vadjHomIso vadj a b u).hom =
      f ≫ (vadjHomIso vadj a b u).hom := by
    rw [tensorHom_def', Category.assoc]
    have hpre : (λ_ X).inv ≫ (𝟙_ V ◁ f) = f ≫ (λ_ ((LV a).obj u ⟶[V] b)).inv :=
      (leftUnitor_inv_naturality f).symm
    rw [reassoc_of% hpre]
    have hid := e_id_comp V ((LV a).obj u) b
    rw [reassoc_of% hid]
  have h2 : (λ_ X).inv ≫ (eId V ((LV a).obj u) ⊗ₘ f) ≫
        eComp V ((LV a).obj u) ((LV a).obj u) b ≫ (vadjHomIso vadj a b u).hom =
      (λ_ X).inv ≫
        ((eId V ((LV a).obj u) ≫ (vadjHomIso vadj a ((LV a).obj u) u).hom) ⊗ₘ
          (f ≫ curry (eComp V a ((LV a).obj u) b))) ≫
        MonoidalClosed.comp u (a ⟶[V] (LV a).obj u) (a ⟶[V] b) := by
    rw [hnat, ← Category.assoc (eId V ((LV a).obj u) ⊗ₘ f), tensorHom_comp_tensorHom]
  have h3 := congrArg uncurry (h1.symm.trans h2)
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_tensor_monoidalClosed_comp,
    uncurry_natural_left (f := f), uncurry_curry] at h3
  have h4 : u ◁ (λ_ X).inv ≫ (α_ u (𝟙_ V) X).inv ≫
        (uncurry (eId V ((LV a).obj u) ≫ (vadjHomIso vadj a ((LV a).obj u) u).hom) ▷ X) =
      vadjUnit vadj a u ▷ X := by
    have hu : vadjUnit vadj a u =
        (ρ_ u).inv ≫ uncurry (eId V ((LV a).obj u) ≫ (vadjHomIso vadj a ((LV a).obj u) u).hom) :=
      adjUnit_underlyingAdjOfVRepVAdj (vadj a) u
    rw [hu, comp_whiskerRight]
    have hcoh : u ◁ (λ_ X).inv ≫ (α_ u (𝟙_ V) X).inv = (ρ_ u).inv ▷ X := by monoidal
    rw [reassoc_of% hcoh]
  have h5 : (vadjUnit vadj a u ▷ X) ≫ ((a ⟶[V] (LV a).obj u) ◁ f) = vadjUnit vadj a u ⊗ₘ f :=
    (tensorHom_def _ _).symm
  rw [reassoc_of% h4, ← Category.assoc (vadjUnit vadj a u ▷ X), h5] at h3
  exact h3.symm.trans (uncurry_natural_left f _).symm

/-- Definition 5.5 (`defn:InclusionVFunctor`): The inclusion `V`-functor `I : C → C̄`
given on objects by `a ↦ a ◀ 1_V`. -/
@[expose]
noncomputable def inclusionVFunctor (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] (C : Type uC) [EnrichedCategory V C] :
    EnrichedFunctor V C (Completion V C) where
  obj a := Completion.mk a (𝟙_ V)
  map a b := curry ((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv)
  map_id a := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry] -- unfold currying/`ForgetEnrichment`
    change 𝟙_ V ◁ eId V a ≫ (λ_ (a ⟶[V] a)).hom ≫ (ρ_ (a ⟶[V] a)).inv =
      uncurry (curry' ((λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V)))
    rw [MonoidalClosed.curry', uncurry_curry, leftUnitor_naturality_assoc]
    have h : (λ_ (𝟙_ V)).hom ≫ eId V a ≫ (ρ_ (a ⟶[V] a)).inv =
        (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V) := by
      rw [rightUnitor_inv_naturality]
      have hco : (λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv =
          (ρ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).inv := by monoidal
      rw [reassoc_of% hco]
    exact h
  map_comp a b c := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
    -- Unfold `Completion` enriched hom/composition definition.
    change _ = 𝟙_ V ◁ (_ ⊗ₘ _) ≫ uncurry (eComp V (Completion.mk a (𝟙_ V))
      (Completion.mk b (𝟙_ V)) (Completion.mk c (𝟙_ V)) :
      _ ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] c) ⊗ 𝟙_ V))
    rw [uncurry_eComp_completion]
    let fab := curry ((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv)
    let fbc := curry ((λ_ (b ⟶[V] c)).hom ≫ (ρ_ (b ⟶[V] c)).inv)
    -- Unfold `MonoidalClosed` self-enriched composition.
    change 𝟙_ V ◁ eComp V a b c ≫ (λ_ (a ⟶[V] c)).hom ≫ (ρ_ (a ⟶[V] c)).inv =
      𝟙_ V ◁ (fab ⊗ₘ fbc) ≫ (α_ (𝟙_ V) _ _).inv ≫ ((ihom.ev (𝟙_ V)).app _ ▷ _) ≫
        (α_ (a ⟶[V] b) (𝟙_ V) _).hom ≫ ((a ⟶[V] b) ◁ (ihom.ev (𝟙_ V)).app _) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) (𝟙_ V)).inv ≫ (eComp V a b c ▷ 𝟙_ V)
    have hR : 𝟙_ V ◁ (fab ⊗ₘ fbc) ≫ (α_ (𝟙_ V) _ _).inv ≫ ((ihom.ev (𝟙_ V)).app _ ▷ _) ≫
          (α_ (a ⟶[V] b) (𝟙_ V) _).hom ≫ ((a ⟶[V] b) ◁ (ihom.ev (𝟙_ V)).app _) =
        (α_ (𝟙_ V) (a ⟶[V] b) (b ⟶[V] c)).inv ≫
        (((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv) ▷ (b ⟶[V] c)) ≫
        (α_ (a ⟶[V] b) (𝟙_ V) (b ⟶[V] c)).hom ≫
        ((a ⟶[V] b) ◁ ((λ_ (b ⟶[V] c)).hom ≫ (ρ_ (b ⟶[V] c)).inv)) := by
      rw [tensorHom_def, whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← uncurry_eq, ← uncurry_eq, uncurry_curry, uncurry_curry]
    rw [reassoc_of% hR]
    have hcoh : (α_ (𝟙_ V) (a ⟶[V] b) (b ⟶[V] c)).inv ≫
        (((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv) ▷ (b ⟶[V] c)) ≫
        (α_ (a ⟶[V] b) (𝟙_ V) (b ⟶[V] c)).hom ≫
        ((a ⟶[V] b) ◁ ((λ_ (b ⟶[V] c)).hom ≫ (ρ_ (b ⟶[V] c)).inv)) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) (𝟙_ V)).inv =
        (λ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).hom ≫ (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv := by
      monoidal
    rw [reassoc_of% hcoh, ← rightUnitor_inv_naturality, leftUnitor_naturality_assoc]

/-- Remark 5.6 (Eqs. 5.2–5.3): Explicit formula for the laxitor `μ^I_{a, u}` of the
inclusion `V`-functor `I : C → C̄` in terms of `η^C_{a, u}`. -/
lemma enrichedLaxitor_inclusion_homTo {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ a : C, L_C a ⊣ repFunctor V C a) (a : C) (u : V) :
    (ForgetEnrichment.homTo V
        (enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
          (inclusionVFunctor V C) (ForgetEnrichment.of V a) u) :
        𝟙_ V ⟶ (ihom (𝟙_ V ⊗ u)).obj
          ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V)) =
      curry' ((λ_ u).hom ≫ adjUnit adj_C a u ≫
        (ρ_ (a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u))).inv) := by
  let x₀ := (completionLeftFunctor (Completion.mk a (𝟙_ V))).obj u
  let μ : x₀ ⟶
      ForgetEnrichment.of V (Completion.mk (ForgetEnrichment.to V ((L_C a).obj u)) (𝟙_ V)) :=
    enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
      (inclusionVFunctor V C) (ForgetEnrichment.of V a) u
  let m : 𝟙_ V ⟶ (ihom (𝟙_ V ⊗ u)).obj
      ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V) :=
    ForgetEnrichment.homTo V μ
  have hm : (adjMate completionLeftAdj (a := Completion.mk a (𝟙_ V)) μ :
        u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V)) =
      adjUnit adj_C a u ≫ (inclusionVFunctor V C).map a (ForgetEnrichment.to V ((L_C a).obj u)) :=
    adjMate_enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
      (inclusionVFunctor V C) (ForgetEnrichment.of V a) u
  have h1 : (adjMate completionLeftAdj (a := Completion.mk a (𝟙_ V)) μ :
        u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V)) =
      curry (uncurry' m) := by
    have h0 : (adjMate completionLeftAdj (a := Completion.mk a (𝟙_ V)) μ :
          u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V)) =
        adjUnit completionLeftAdj (Completion.mk a (𝟙_ V)) u ≫
          ePostComp (V := V) (Completion.mk a (𝟙_ V)) m := by
      have h := adjMate_comp_right completionLeftAdj (𝟙 x₀) μ
      rw [Category.id_comp, adjMate_id] at h
      exact h
    rw [h0]
    apply uncurry_injective
    let u_c : u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ (𝟙_ V ⊗ u)) :=
      adjUnit completionLeftAdj (Completion.mk a (𝟙_ V)) u
    change uncurry (u_c ≫ (ρ_ _).inv ≫ (_ ◁ m) ≫ -- unfold `Completion` enriched data
        (eComp V (Completion.mk a (𝟙_ V)) (Completion.mk a (𝟙_ V ⊗ u))
          (Completion.mk (ForgetEnrichment.to V ((L_C a).obj u)) (𝟙_ V)) :
          _ ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V))) =
      uncurry (curry (uncurry' m))
    rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act, EnrichedCategory.Hom,
      instEnrichedCategoryCompletion]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (a ⟶[V] a)]
    have hm' : (𝟙_ V ⊗ u) ◁ m ≫ (ihom.ev (𝟙_ V ⊗ u)).app _ = (ρ_ (𝟙_ V ⊗ u)).hom ≫ uncurry' m := by
      rw [← uncurry_eq, MonoidalClosed.uncurry', Iso.hom_inv_id_assoc]
    rw [hm']
    have hcoh1 : 𝟙_ V ◁ u_c ≫ 𝟙_ V ◁ (ρ_ _).inv ≫ (α_ (𝟙_ V) _ (𝟙_ V)).inv ≫
          ((ihom.ev (𝟙_ V)).app _ ▷ 𝟙_ V) =
        (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((λ_ (𝟙_ V ⊗ u)).inv ≫ (eId V a ▷ (𝟙_ V ⊗ u))) ▷ 𝟙_ V := by
      rw [← whiskerLeft_comp_assoc, rightUnitor_inv_naturality, whiskerLeft_comp,
        Category.assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
      have hu : 𝟙_ V ◁ u_c ≫ (ihom.ev (𝟙_ V)).app _ =
          (λ_ (𝟙_ V ⊗ u)).inv ≫ (eId V a ▷ (𝟙_ V ⊗ u)) := by
        rw [← uncurry_eq]; dsimp only [u_c]; rw [adjUnit_completionLeftAdj, uncurry_curry]
      have hco : 𝟙_ V ◁ (ρ_ u).inv ≫ (α_ (𝟙_ V) u (𝟙_ V)).inv = (ρ_ (𝟙_ V ⊗ u)).inv := by
        monoidal
      rw [hu, reassoc_of% hco]
    rw [reassoc_of% hcoh1]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have hcoh2 : (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((λ_ (𝟙_ V ⊗ u)).inv ▷ 𝟙_ V) ≫
        ((eId V a ▷ (𝟙_ V ⊗ u)) ▷ 𝟙_ V) ≫ (α_ (a ⟶[V] a) (𝟙_ V ⊗ u) (𝟙_ V)).hom ≫
        ((a ⟶[V] a) ◁ (ρ_ (𝟙_ V ⊗ u)).hom) = (λ_ (𝟙_ V ⊗ u)).inv ≫ (eId V a ▷ (𝟙_ V ⊗ u)) := by
      rw [reassoc_of% (associator_naturality_left (eId V a) (𝟙_ V ⊗ u) (𝟙_ V)),
        ← whisker_exchange]
      have hb : (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((λ_ (𝟙_ V ⊗ u)).inv ▷ 𝟙_ V) ≫
          (α_ (𝟙_ V) (𝟙_ V ⊗ u) (𝟙_ V)).hom ≫ (𝟙_ V ◁ (ρ_ (𝟙_ V ⊗ u)).hom) =
          (λ_ (𝟙_ V ⊗ u)).inv := by monoidal
      rw [reassoc_of% hb]
    rw [reassoc_of% hcoh2, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      associator_inv_naturality_left_assoc]
    have hco : (λ_ ((a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) ⊗ 𝟙_ V)).inv ≫
        (α_ (𝟙_ V) (a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u)) (𝟙_ V)).inv =
        (λ_ (a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u))).inv ▷ 𝟙_ V := by monoidal
    rw [reassoc_of% hco, ← comp_whiskerRight, ← comp_whiskerRight, e_id_comp, id_whiskerRight,
      Category.comp_id]
  have h2 : uncurry (adjUnit adj_C a u ≫ (inclusionVFunctor V C).map a
        (ForgetEnrichment.to V ((L_C a).obj u))) =
      (λ_ u).hom ≫ adjUnit adj_C a u ≫
        (ρ_ (a ⟶[V] ForgetEnrichment.to V ((L_C a).obj u))).inv := by
    rw [uncurry_natural_left] -- unfold adjunction mate/unit
    change 𝟙_ V ◁ adjUnit adj_C a u ≫ uncurry (curry ((λ_ _).hom ≫ (ρ_ _).inv)) = _
    rw [uncurry_curry, leftUnitor_naturality_assoc]
  change m = curry' _ -- unfold currying/`ForgetEnrichment`
  apply uncurry'_injective (X := 𝟙_ V ⊗ u)
  rw [uncurry'_curry']
  have h3 := congrArg uncurry (h1.symm.trans hm)
  rw [uncurry_curry] at h3
  exact h3.trans h2

/-- Proposition 5.7 (`prop:LiftToCBar`): Given a `V`-functor `F : C → D` into a tensored
`V`-category `D`, the lifted `V`-functor `F̄ : C̄ → D` sending `a ◀ u ↦ F(a) ◁ u`. -/
@[expose]
noncomputable def liftToCompletion {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    (LV_D : D → EnrichedFunctor V V D)
    (vadj_D : ∀ d : D, VAdjunction (LV_D d) (vRepFunctor V D d))
    (F : EnrichedFunctor V C D) :
    EnrichedFunctor V (Completion V C) D where
  obj x := (LV_D (F.obj x.obj)).obj x.act
  map x y :=
    (ihom x.act).map ((F.map x.obj y.obj ⊗ₘ vadjUnit vadj_D (F.obj y.obj) y.act) ≫
        eComp V (F.obj x.obj) (F.obj y.obj) ((LV_D (F.obj y.obj)).obj y.act)) ≫
      (vadjHomIso vadj_D (F.obj x.obj) ((LV_D (F.obj y.obj)).obj y.act) x.act).inv
  map_id x := by
    let gxx := (F.map x.obj x.obj ⊗ₘ vadjUnit vadj_D (F.obj x.obj) x.act) ≫
      eComp V (F.obj x.obj) (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act)
    -- Unfold `Completion` enriched hom/composition definition.
    change (eId V x : 𝟙_ V ⟶ (ihom x.act).obj ((x.obj ⟶[V] x.obj) ⊗ x.act)) ≫
        ((ihom x.act).map gxx ≫
          (vadjHomIso vadj_D (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) x.act).inv) =
      eId V ((LV_D (F.obj x.obj)).obj x.act)
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left]
    have hL : x.act ◁ (eId V x : 𝟙_ V ⟶ (ihom x.act).obj ((x.obj ⟶[V] x.obj) ⊗ x.act)) ≫
          uncurry ((ihom x.act).map gxx) =
        (ρ_ x.act).hom ≫ (λ_ x.act).inv ≫
        ((eId V x.obj ≫ F.map x.obj x.obj) ⊗ₘ vadjUnit vadj_D (F.obj x.obj) x.act) ≫
        eComp V (F.obj x.obj) (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) := by
      have hihom : uncurry ((ihom x.act).map gxx) =
          (ihom.ev x.act).app ((x.obj ⟶[V] x.obj) ⊗ x.act) ≫ gxx := by
        rw [uncurry_eq, ihom.ev_naturality]
      rw [hihom, ← Category.assoc, ← uncurry_eq] -- unfold `Completion` enriched data
      change uncurry (curry' ((λ_ x.act).inv ≫ (eId V x.obj ▷ x.act))) ≫ gxx = _
      rw [MonoidalClosed.curry', uncurry_curry]
      simp only [gxx, Category.assoc]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [hL, F.map_id]
    have hL2 : (λ_ x.act).inv ≫
          (eId V (F.obj x.obj) ⊗ₘ vadjUnit vadj_D (F.obj x.obj) x.act) ≫
          eComp V (F.obj x.obj) (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) =
        vadjUnit vadj_D (F.obj x.obj) x.act := by
      rw [tensorHom_def', Category.assoc]
      have hpre : (λ_ x.act).inv ≫ (𝟙_ V ◁ vadjUnit vadj_D (F.obj x.obj) x.act) =
          vadjUnit vadj_D (F.obj x.obj) x.act ≫ (λ_ _).inv :=
        (leftUnitor_inv_naturality _).symm
      rw [reassoc_of% hpre]
      have hid := e_id_comp V (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act)
      rw [hid, Category.comp_id]
    rw [hL2]
    have hR : x.act ◁ eId V ((LV_D (F.obj x.obj)).obj x.act) ≫
          uncurry ((vadjHomIso vadj_D (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) x.act).hom) =
        (ρ_ x.act).hom ≫ vadjUnit vadj_D (F.obj x.obj) x.act := by
      have hu : vadjUnit vadj_D (F.obj x.obj) x.act =
          (ρ_ x.act).inv ≫ uncurry (eId V ((LV_D (F.obj x.obj)).obj x.act) ≫
            (vadjHomIso vadj_D (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) x.act).hom) :=
        adjUnit_underlyingAdjOfVRepVAdj (vadj_D (F.obj x.obj)) x.act
      rw [hu, Iso.hom_inv_id_assoc, uncurry_natural_left]
    exact hR.symm
  map_comp x y z := by
    let Fx := F.obj x.obj
    let Fy := F.obj y.obj
    let Fz := F.obj z.obj
    let Lx := (LV_D Fx).obj x.act
    let Ly := (LV_D Fy).obj y.act
    let Lz := (LV_D Fz).obj z.act
    let gxy := (F.map x.obj y.obj ⊗ₘ vadjUnit vadj_D Fy y.act) ≫ eComp V Fx Fy Ly
    let gyz := (F.map y.obj z.obj ⊗ₘ vadjUnit vadj_D Fz z.act) ≫ eComp V Fy Fz Lz
    let gxz := (F.map x.obj z.obj ⊗ₘ vadjUnit vadj_D Fz z.act) ≫ eComp V Fx Fz Lz
    let mxy : (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act) ⟶ (Lx ⟶[V] Ly) :=
      (ihom x.act).map gxy ≫ (vadjHomIso vadj_D Fx Ly x.act).inv
    let myz : (ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act) ⟶ (Ly ⟶[V] Lz) :=
      (ihom y.act).map gyz ≫ (vadjHomIso vadj_D Fy Lz y.act).inv -- unfold adjunction mate/unit
    change (eComp V x y z : _ ⟶ (ihom x.act).obj ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫
        ((ihom x.act).map gxz ≫ (vadjHomIso vadj_D Fx Lz x.act).inv) =
      (mxy ⊗ₘ myz) ≫ eComp V Lx Ly Lz
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply uncurry_injective
    have hL : uncurry ((eComp V x y z : _ ⟶ (ihom x.act).obj ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫
          (ihom x.act).map gxz) =
        (α_ x.act (x ⟶[V] y) (y ⟶[V] z)).inv ≫
        ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ (y ⟶[V] z)) ≫
        (α_ (x.obj ⟶[V] y.obj) y.act (y ⟶[V] z)).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
        (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
        (((F.map x.obj y.obj ⊗ₘ F.map y.obj z.obj) ≫ eComp V Fx Fy Fz) ⊗ₘ
          vadjUnit vadj_D Fz z.act) ≫ eComp V Fx Fz Lz := by
      rw [uncurry_natural_left, uncurry_eq, ihom.ev_naturality, ← Category.assoc,
        ← uncurry_eq, uncurry_eComp_completion]
      simp only [Category.assoc, gxz]
      rw [← tensorHom_id (eComp V x.obj y.obj z.obj), tensorHom_comp_tensorHom_assoc,
        Category.id_comp, F.map_comp]
    have hR : uncurry (((mxy ⊗ₘ myz) ≫ eComp V Lx Ly Lz) ≫ (vadjHomIso vadj_D Fx Lz x.act).hom) =
        (α_ x.act (x ⟶[V] y) (y ⟶[V] z)).inv ≫
        ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ (y ⟶[V] z)) ≫
        (α_ (x.obj ⟶[V] y.obj) y.act (y ⟶[V] z)).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
        (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
        (((F.map x.obj y.obj ⊗ₘ F.map y.obj z.obj) ≫ eComp V Fx Fy Fz) ⊗ₘ
          vadjUnit vadj_D Fz z.act) ≫ eComp V Fx Fz Lz := by
      have hnat : eComp V Lx Ly Lz ≫ (vadjHomIso vadj_D Fx Lz x.act).hom =
          ((vadjHomIso vadj_D Fx Ly x.act).hom ⊗ₘ curry (eComp V Fx Ly Lz)) ≫
            MonoidalClosed.comp x.act (Fx ⟶[V] Ly) (Fx ⟶[V] Lz) :=
        (vadj_D Fx).naturality_right x.act Ly Lz
      rw [Category.assoc, hnat, ← Category.assoc (mxy ⊗ₘ myz), tensorHom_comp_tensorHom]
      have hmxy : mxy ≫ (vadjHomIso vadj_D Fx Ly x.act).hom = (ihom x.act).map gxy := by
        simp [mxy]
      rw [hmxy, uncurry_tensor_monoidalClosed_comp, uncurry_natural_left, uncurry_curry]
      have hihom : uncurry ((ihom x.act).map gxy) =
          (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ≫ gxy := by
        rw [uncurry_eq, ihom.ev_naturality]
      rw [hihom, comp_whiskerRight_assoc]
      have hmyz : (vadjUnit vadj_D Fy y.act ⊗ₘ myz) ≫ eComp V Fy Ly Lz =
          (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act) ≫ gyz := by
        rw [adjUnit_tensor_comp_eq_uncurry_homIso LV_D vadj_D Fy Lz y.act (y ⟶[V] z) myz]
        have h1 : myz ≫ (vadjHomIso vadj_D Fy Lz y.act).hom = (ihom y.act).map gyz := by
          simp [myz]
        rw [h1, uncurry_eq, ihom.ev_naturality]
      have hstep : (gxy ▷ (y ⟶[V] z)) ≫ ((Fx ⟶[V] Ly) ◁ myz) ≫ eComp V Fx Ly Lz =
          (α_ (x.obj ⟶[V] y.obj) y.act (y ⟶[V] z)).hom ≫
          ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
          (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
          (((F.map x.obj y.obj ⊗ₘ F.map y.obj z.obj) ≫ eComp V Fx Fy Fz) ⊗ₘ
            vadjUnit vadj_D Fz z.act) ≫ eComp V Fx Fz Lz := by
        simp only [gxy, comp_whiskerRight, Category.assoc]
        have h1' : (eComp V Fx Fy Ly ▷ (y ⟶[V] z)) ≫ ((Fx ⟶[V] Ly) ◁ myz) ≫ eComp V Fx Ly Lz =
            (α_ (Fx ⟶[V] Fy) (Fy ⟶[V] Ly) (y ⟶[V] z)).hom ≫
            ((Fx ⟶[V] Fy) ◁ (((Fy ⟶[V] Ly) ◁ myz) ≫ eComp V Fy Ly Lz)) ≫ eComp V Fx Fy Lz := by
          rw [← whisker_exchange_assoc]
          have ha : (eComp V Fx Fy Ly ▷ (Ly ⟶[V] Lz)) ≫ eComp V Fx Ly Lz =
              (α_ (Fx ⟶[V] Fy) (Fy ⟶[V] Ly) (Ly ⟶[V] Lz)).hom ≫
              ((Fx ⟶[V] Fy) ◁ eComp V Fy Ly Lz) ≫ eComp V Fx Fy Lz := by
            rw [← Iso.inv_comp_eq]; exact e_assoc V Fx Fy Ly Lz
          rw [ha, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
        rw [h1']
        have h2 : ((F.map x.obj y.obj ⊗ₘ vadjUnit vadj_D Fy y.act) ▷ (y ⟶[V] z)) ≫
            (α_ (Fx ⟶[V] Fy) (Fy ⟶[V] Ly) (y ⟶[V] z)).hom ≫
            ((Fx ⟶[V] Fy) ◁ (((Fy ⟶[V] Ly) ◁ myz) ≫ eComp V Fy Ly Lz)) =
            (α_ (x.obj ⟶[V] y.obj) y.act (y ⟶[V] z)).hom ≫
            (F.map x.obj y.obj ⊗ₘ ((vadjUnit vadj_D Fy y.act ⊗ₘ myz) ≫ eComp V Fy Ly Lz)) := by
          rw [tensorHom_def', comp_whiskerRight_assoc, associator_naturality_left_assoc,
            associator_naturality_middle_assoc, whisker_exchange_assoc,
            ← whiskerLeft_comp, ← tensorHom_def, ← Category.assoc _ (_ ◁ myz), ← tensorHom_def]
        rw [reassoc_of% h2, hmyz]
        simp only [gyz]
        have h3 : (F.map x.obj y.obj ⊗ₘ
              ((ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act) ≫
                (F.map y.obj z.obj ⊗ₘ vadjUnit vadj_D Fz z.act) ≫ eComp V Fy Fz Lz)) ≫
            eComp V Fx Fy Lz =
            ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
            (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] z.obj) z.act).inv ≫
            (((F.map x.obj y.obj ⊗ₘ F.map y.obj z.obj) ≫ eComp V Fx Fy Fz) ⊗ₘ
              vadjUnit vadj_D Fz z.act) ≫ eComp V Fx Fz Lz := by
          have h3a : F.map x.obj y.obj ⊗ₘ
              ((ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act) ≫
                (F.map y.obj z.obj ⊗ₘ vadjUnit vadj_D Fz z.act) ≫ eComp V Fy Fz Lz) =
              ((x.obj ⟶[V] y.obj) ◁ (ihom.ev y.act).app ((y.obj ⟶[V] z.obj) ⊗ z.act)) ≫
              (F.map x.obj y.obj ⊗ₘ (F.map y.obj z.obj ⊗ₘ vadjUnit vadj_D Fz z.act)) ≫
              ((Fx ⟶[V] Fy) ◁ eComp V Fy Fz Lz) := by
            rw [tensorHom_def, whiskerLeft_comp, whiskerLeft_comp,
              ← whisker_exchange_assoc]
            dsimp only [Functor.id_obj]
            rw [← Category.assoc (F.map x.obj y.obj ▷ _), ← tensorHom_def]
          rw [h3a, Category.assoc, Category.assoc]
          have ha2 : ((Fx ⟶[V] Fy) ◁ eComp V Fy Fz Lz) ≫ eComp V Fx Fy Lz =
              (α_ (Fx ⟶[V] Fy) (Fy ⟶[V] Fz) (Fz ⟶[V] Lz)).inv ≫
              (eComp V Fx Fy Fz ▷ (Fz ⟶[V] Lz)) ≫ eComp V Fx Fz Lz :=
            (e_assoc V Fx Fy Fz Lz).symm
          rw [ha2, associator_inv_naturality_assoc, ← tensorHom_id,
            tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rw [h3]
      change (α_ x.act (x ⟶[V] y) (y ⟶[V] z)).inv ≫ -- unfold `Completion` enriched data
          ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ (y ⟶[V] z)) ≫
          (gxy ▷ (y ⟶[V] z)) ≫ ((Fx ⟶[V] Ly) ◁ myz) ≫ eComp V Fx Ly Lz = _
      rw [hstep]
    exact hL.trans hR.symm

/-- Proposition 5.7, part 1: `liftToCompletion LV_D vadj_D F` is a tensored `V`-functor
(in fact `μ^{F̄}_{a ◀ u, v} = α_{F(a), u, v}⁻¹`). -/
lemma liftToCompletion_isTensoredVFunctor {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    (LV_D : D → EnrichedFunctor V V D)
    (vadj_D : ∀ d : D, VAdjunction (LV_D d) (vRepFunctor V D d))
    (F : EnrichedFunctor V C D) :
    let L_D := fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget
    let adj_D := fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)
    IsTensoredVFunctor completionLeftFunctor completionLeftAdj L_D adj_D
      (liftToCompletion LV_D vadj_D F) := by
  intro L_D adj_D x v
  let instM := oplaxRightModuleOfAdj L_D adj_D
  have hStr : @OplaxRightModule.IsStrong V _ _ (ForgetEnrichment V D) _ instM :=
    oplaxRightModuleOfAdj_isStrong_of_tensored (fun d => ⟨LV_D d, ⟨vadj_D d⟩⟩) L_D adj_D
  let x' := ForgetEnrichment.to V x
  let d0 := F.obj x'.obj
  let d1 := (LV_D d0).obj x'.act
  let d2 := (LV_D d1).obj v
  let d3 := (LV_D d0).obj (x'.act ⊗ v)
  let x₀ := (L_D d1).obj v
  let αx : ForgetEnrichment.of V d3 ⟶ x₀ :=
    @oplaxAssoc V _ _ (ForgetEnrichment V D) _ instM (ForgetEnrichment.of V d0) x'.act v
  have hIso : IsIso αx :=
    hStr.isIso_oplaxAssoc (ForgetEnrichment.of V d0) x'.act v
  let μ : x₀ ⟶ ForgetEnrichment.of V d3 :=
    enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D
      (liftToCompletion LV_D vadj_D F) x v
  have hcomp_id : αx ≫ μ = 𝟙 (ForgetEnrichment.of V d3) := by
    apply ((adj_D d0).homEquiv (x'.act ⊗ v) (ForgetEnrichment.of V d3)).injective
    have hcomp : (adjMate adj_D (αx ≫ μ) : x'.act ⊗ v ⟶ (d0 ⟶[V] d3)) =
        (vadjUnit vadj_D d0 x'.act ⊗ₘ
          (adjMate adj_D μ : v ⟶ (d1 ⟶[V] d3))) ≫ eComp V d0 d1 d3 := by
      have h1 : adjMate adj_D (αx ≫ μ) =
          adjMate adj_D αx ≫ ePostComp (V := V) d0 (ForgetEnrichment.homTo V μ) :=
        adjMate_comp_right adj_D αx μ
      have hα : (adjMate adj_D αx : x'.act ⊗ v ⟶ (d0 ⟶[V] d2)) =
          (vadjUnit vadj_D d0 x'.act ⊗ₘ vadjUnit vadj_D d1 v) ≫ eComp V d0 d1 d2 :=
        adjMate_adjMateSymm adj_D _
      have hpost : vadjUnit vadj_D d1 v ≫
            ePostComp (V := V) d1 (ForgetEnrichment.homTo V μ) = adjMate adj_D μ := by
        have h := adjMate_comp_right adj_D (𝟙 x₀) μ
        rw [Category.id_comp, adjMate_id] at h
        exact h.symm
      let m_μ : 𝟙_ V ⟶ (d2 ⟶[V] d3) := ForgetEnrichment.homTo V μ
      have hmid : ((vadjUnit vadj_D d0 x'.act ⊗ₘ vadjUnit vadj_D d1 v) ≫ eComp V d0 d1 d2) ≫
            (ρ_ (d0 ⟶[V] d2)).inv ≫ ((d0 ⟶[V] d2) ◁ m_μ) ≫ eComp V d0 d2 d3 =
          (vadjUnit vadj_D d0 x'.act ⊗ₘ
            (vadjUnit vadj_D d1 v ≫ (ρ_ (d1 ⟶[V] d2)).inv ≫
              ((d1 ⟶[V] d2) ◁ m_μ) ≫ eComp V d1 d2 d3)) ≫ eComp V d0 d1 d3 := by
        rw [tensorHom_def, Category.assoc, Category.assoc,
          rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc (eComp V d0 d1 d2)]
        have ha : (eComp V d0 d1 d2 ▷ (d2 ⟶[V] d3)) ≫ eComp V d0 d2 d3 =
            (α_ (d0 ⟶[V] d1) (d1 ⟶[V] d2) (d2 ⟶[V] d3)).hom ≫
              ((d0 ⟶[V] d1) ◁ eComp V d1 d2 d3) ≫ eComp V d0 d1 d3 := by
          rw [← Iso.inv_comp_eq]; exact e_assoc V d0 d1 d2 d3
        rw [ha, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
        have hcoh : (ρ_ ((d0 ⟶[V] d1) ⊗ (d1 ⟶[V] d2))).inv ≫
            (α_ (d0 ⟶[V] d1) (d1 ⟶[V] d2) (𝟙_ V)).hom = (d0 ⟶[V] d1) ◁ (ρ_ (d1 ⟶[V] d2)).inv := by
          monoidal
        rw [reassoc_of% hcoh, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
          Category.assoc, ← Category.assoc (vadjUnit vadj_D d0 x'.act ▷ v), ← tensorHom_def]
      exact h1.trans ((congrArg (· ≫ ePostComp (V := V) d0 m_μ) hα).trans
        (hmid.trans (congrArg (fun k => (vadjUnit vadj_D d0 x'.act ⊗ₘ k) ≫ eComp V d0 d1 d3)
          hpost)))
    change (adjMate adj_D (αx ≫ μ) : -- unfold adjunction mate/unit
        x'.act ⊗ v ⟶ (F.obj x'.obj ⟶[V] (LV_D (F.obj x'.obj)).obj (x'.act ⊗ v))) =
      adjMate adj_D (𝟙 _)
    rw [hcomp, adjMate_id]
    let u_c : v ⟶ (ihom x'.act).obj ((x'.obj ⟶[V] x'.obj) ⊗ (x'.act ⊗ v)) :=
      adjUnit completionLeftAdj x' v
    have hμm : (adjMate adj_D μ : v ⟶ ((LV_D (F.obj x'.obj)).obj x'.act ⟶[V]
          (LV_D (F.obj x'.obj)).obj (x'.act ⊗ v))) =
        u_c ≫ (liftToCompletion LV_D vadj_D F).map x' (Completion.mk x'.obj (x'.act ⊗ v)) :=
      adjMate_enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D
        (liftToCompletion LV_D vadj_D F) x v
    rw [hμm]
    let mu_map : v ⟶ ((LV_D (F.obj x'.obj)).obj x'.act ⟶[V]
        (LV_D (F.obj x'.obj)).obj (x'.act ⊗ v)) :=
      u_c ≫ (liftToCompletion LV_D vadj_D F).map x' (Completion.mk x'.obj (x'.act ⊗ v))
    change (vadjUnit vadj_D (F.obj x'.obj) x'.act ⊗ₘ mu_map) ≫ -- unfold adjunction mate/unit
        eComp V (F.obj x'.obj) ((LV_D (F.obj x'.obj)).obj x'.act)
          ((LV_D (F.obj x'.obj)).obj (x'.act ⊗ v)) =
      vadjUnit vadj_D (F.obj x'.obj) (x'.act ⊗ v)
    rw [adjUnit_tensor_comp_eq_uncurry_homIso LV_D vadj_D (F.obj x'.obj)
      ((LV_D (F.obj x'.obj)).obj (x'.act ⊗ v)) x'.act v mu_map]
    have hsimp : mu_map ≫
        (vadjHomIso vadj_D d0 d3 x'.act).hom =
        u_c ≫ (ihom x'.act).map ((F.map x'.obj x'.obj ⊗ₘ vadjUnit vadj_D d0 (x'.act ⊗ v)) ≫
          eComp V d0 d0 d3) := by
      change (u_c ≫ ((ihom x'.act).map _ ≫ -- unfold adjunction mate/unit
          (vadjHomIso vadj_D (F.obj x'.obj) _ x'.act).inv)) ≫
          (vadjHomIso vadj_D (F.obj x'.obj) _ x'.act).hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hsimp, uncurry_natural_left, uncurry_eq, ihom.ev_naturality, ← Category.assoc,
      ← uncurry_eq]
    dsimp only [u_c]
    rw [adjUnit_completionLeftAdj, uncurry_curry, Category.assoc,
      ← tensorHom_id (eId V x'.obj), tensorHom_comp_tensorHom_assoc,
      Category.id_comp, F.map_id, tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  have hμ : μ = @inv _ _ _ _ αx hIso := by
    rw [← Category.id_comp μ, ← @IsIso.inv_hom_id _ _ _ _ αx hIso, Category.assoc, hcomp_id,
      Category.comp_id]
  change IsIso μ -- unfold `IsIso`/`IsEquivalence` goal
  rw [hμ]
  exact @IsIso.inv_isIso _ _ _ _ αx hIso

/-- Proposition 5.7, part 2: Natural isomorphism `σ : F ≅ I ∘ F̄` of `V`-functors. -/
@[expose]
noncomputable def inclusionCompLiftIso {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    (LV_D : D → EnrichedFunctor V V D)
    (vadj_D : ∀ d : D, VAdjunction (LV_D d) (vRepFunctor V D d))
    (F : EnrichedFunctor V C D) :
    VNatIso F ((inclusionVFunctor V C).comp V (liftToCompletion LV_D vadj_D F)) :=
  let L_D := fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget
  let adj_D := fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)
  VNatIso.ofIsIso
    { app := fun a => vadjUnit vadj_D (F.obj a) (𝟙_ V)
      naturality := fun a b => by
        let inc_ab : (a ⟶[V] b) ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] b) ⊗ 𝟙_ V) :=
          curry ((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv)
        let f_ab : (a ⟶[V] b) ⟶
            ((LV_D (F.obj a)).obj (𝟙_ V) ⟶[V] (LV_D (F.obj b)).obj (𝟙_ V)) :=
          inc_ab ≫ (liftToCompletion LV_D vadj_D F).map (Completion.mk a (𝟙_ V))
            (Completion.mk b (𝟙_ V))
        change F.map a b ≫ (ρ_ (F.obj a ⟶[V] F.obj b)).inv ≫ -- unfold adjunction mate/unit
            (F.obj a ⟶[V] F.obj b) ◁ vadjUnit vadj_D (F.obj b) (𝟙_ V) ≫
            eComp V (F.obj a) (F.obj b) ((LV_D (F.obj b)).obj (𝟙_ V)) =
          f_ab ≫ (λ_ ((LV_D (F.obj a)).obj (𝟙_ V) ⟶[V] (LV_D (F.obj b)).obj (𝟙_ V))).inv ≫
            vadjUnit vadj_D (F.obj a) (𝟙_ V) ▷
              ((LV_D (F.obj a)).obj (𝟙_ V) ⟶[V] (LV_D (F.obj b)).obj (𝟙_ V)) ≫
            eComp V (F.obj a) ((LV_D (F.obj a)).obj (𝟙_ V)) ((LV_D (F.obj b)).obj (𝟙_ V))
        rw [rightUnitor_inv_naturality_assoc, ← Category.assoc (F.map a b ▷ 𝟙_ V),
          ← tensorHom_def, leftUnitor_inv_naturality_assoc,
          ← Category.assoc (𝟙_ V ◁ f_ab), ← tensorHom_def',
          adjUnit_tensor_comp_eq_uncurry_homIso LV_D vadj_D (F.obj a)
            ((LV_D (F.obj b)).obj (𝟙_ V)) (𝟙_ V) (a ⟶[V] b) f_ab]
        have h1 : f_ab ≫ (vadjHomIso vadj_D (F.obj a) ((LV_D (F.obj b)).obj (𝟙_ V)) (𝟙_ V)).hom =
            inc_ab ≫ (ihom (𝟙_ V)).map ((F.map a b ⊗ₘ vadjUnit vadj_D (F.obj b) (𝟙_ V)) ≫
              eComp V (F.obj a) (F.obj b) ((LV_D (F.obj b)).obj (𝟙_ V))) := by
          dsimp only [f_ab, liftToCompletion, Completion.obj, Completion.act]
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [h1, uncurry_natural_left, uncurry_eq, ihom.ev_naturality,
          ← Category.assoc (𝟙_ V ◁ inc_ab), ← uncurry_eq]
        dsimp only [inc_ab]
        rw [uncurry_curry, Category.assoc, Iso.inv_hom_id_assoc] }
    (fun a =>
      let instM := oplaxRightModuleOfAdj L_D adj_D
      let ⟨h1, h2⟩ := oplaxUnit_isIso_with_inv_eta L_D adj_D (ForgetEnrichment.of V (F.obj a))
      ⟨⟨@oplaxUnit V _ _ (ForgetEnrichment V D) _ instM (ForgetEnrichment.of V (F.obj a)),
        h2, h1⟩⟩)

/-- Lemma 5.9 (`lem:MuIsANaturalTransformation`): The `1_V`-graded `V`-natural transformation
`τ : id^{C̄} ⇒ id̄^C ∘ I`, whose component at `a ◀ u` is `μ^I_{a, u}`. -/
@[expose]
noncomputable def tauVNatTrans {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ a : C, VAdjunction (LV a) (vRepFunctor V C a)) :
    VNatTrans (EnrichedFunctor.id V (Completion V C))
      ((liftToCompletion LV vadj (EnrichedFunctor.id V C)).comp V (inclusionVFunctor V C)) where
  app x := curry' (vadjUnit vadj x.obj x.act ≫ (ρ_ (x.obj ⟶[V] (LV x.obj).obj x.act)).inv)
  naturality x y := by
    let mxy : (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act) ⟶
        ((LV x.obj).obj x.act ⟶[V] (LV y.obj).obj y.act) :=
      (liftToCompletion LV vadj (EnrichedFunctor.id V C)).map x y
    let τx : 𝟙_ V ⟶ (ihom x.act).obj ((x.obj ⟶[V] (LV x.obj).obj x.act) ⊗ 𝟙_ V) :=
      curry' (vadjUnit vadj x.obj x.act ≫ (ρ_ (x.obj ⟶[V] (LV x.obj).obj x.act)).inv)
    let τy : 𝟙_ V ⟶ (ihom y.act).obj ((y.obj ⟶[V] (LV y.obj).obj y.act) ⊗ 𝟙_ V) :=
      curry' (vadjUnit vadj y.obj y.act ≫ (ρ_ (y.obj ⟶[V] (LV y.obj).obj y.act)).inv)
    let incMap : ((LV x.obj).obj x.act ⟶[V] (LV y.obj).obj y.act) ⟶
        (Completion.mk ((LV x.obj).obj x.act) (𝟙_ V) ⟶[V]
          Completion.mk ((LV y.obj).obj y.act) (𝟙_ V)) :=
      curry ((λ_ _).hom ≫ (ρ_ _).inv) -- unfold `Completion` enriched data
    change 𝟙 (x ⟶[V] y) ≫ (ρ_ (x ⟶[V] y)).inv ≫ (x ⟶[V] y) ◁ τy ≫
        (eComp V x y (Completion.mk ((LV y.obj).obj y.act) (𝟙_ V)) :
          _ ⟶ (ihom x.act).obj ((x.obj ⟶[V] (LV y.obj).obj y.act) ⊗ 𝟙_ V)) =
      (mxy ≫ incMap) ≫
        (λ_ (Completion.mk ((LV x.obj).obj x.act) (𝟙_ V) ⟶[V]
          Completion.mk ((LV y.obj).obj y.act) (𝟙_ V))).inv ≫
        ((τx : 𝟙_ V ⟶ (x ⟶[V] Completion.mk ((LV x.obj).obj x.act) (𝟙_ V))) ▷
          (Completion.mk ((LV x.obj).obj x.act) (𝟙_ V) ⟶[V]
            Completion.mk ((LV y.obj).obj y.act) (𝟙_ V))) ≫
        (eComp V x (Completion.mk ((LV x.obj).obj x.act) (𝟙_ V))
          (Completion.mk ((LV y.obj).obj y.act) (𝟙_ V)) :
          _ ⟶ (ihom x.act).obj ((x.obj ⟶[V] (LV y.obj).obj y.act) ⊗ 𝟙_ V))
    rw [Category.id_comp, ← id_tensorHom, leftUnitor_inv_naturality_assoc,
      ← Category.assoc (𝟙_ V ◁ (mxy ≫ incMap)), ← tensorHom_def']
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      uncurry_eComp_completion, uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act, EnrichedCategory.Hom,
      instEnrichedCategoryCompletion]
    have hL : x.act ◁ (λ_ (x ⟶[V] y)).inv ≫
          x.act ◁ (τx ⊗ₘ (mxy ≫ incMap)) ≫
          (α_ x.act _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) ≫ (α_ _ (𝟙_ V) _).hom ≫
          (_ ◁ (ihom.ev (𝟙_ V)).app _) ≫ (α_ _ _ (𝟙_ V)).inv ≫ (eComp V _ _ _ ▷ 𝟙_ V) =
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ≫
        ((x.obj ⟶[V] y.obj) ◁ vadjUnit vadj y.obj y.act) ≫
        eComp V x.obj y.obj ((LV y.obj).obj y.act) ≫
        (ρ_ (x.obj ⟶[V] (LV y.obj).obj y.act)).inv := by
      have h1 : x.act ◁ (λ_ (x ⟶[V] y)).inv ≫
            x.act ◁ (τx ⊗ₘ (mxy ≫ incMap)) ≫
            (α_ x.act _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) ≫ (α_ _ (𝟙_ V) _).hom ≫
            (_ ◁ (ihom.ev (𝟙_ V)).app _) =
          (x.act ◁ (λ_ (x ⟶[V] y)).inv) ≫ (α_ x.act (𝟙_ V) (x ⟶[V] y)).inv ≫
          (((ρ_ x.act).hom ≫ vadjUnit vadj x.obj x.act ≫ (ρ_ _).inv) ▷ (x ⟶[V] y)) ≫
          (α_ (x.obj ⟶[V] (LV x.obj).obj x.act) (𝟙_ V) (x ⟶[V] y)).hom ≫
          ((x.obj ⟶[V] (LV x.obj).obj x.act) ◁
            ((𝟙_ V ◁ mxy) ≫ (λ_ _).hom ≫ (ρ_ _).inv)) := by
        rw [tensorHom_def, whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        dsimp only [Functor.id_obj]
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
          associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
          ← uncurry_eq]
        have hτx : uncurry τx = (ρ_ x.act).hom ≫ vadjUnit vadj x.obj x.act ≫ (ρ_ _).inv := by
          dsimp only [τx]; rw [MonoidalClosed.curry', uncurry_curry]
        have hinc : 𝟙_ V ◁ (mxy ≫ incMap) ≫ (ihom.ev (𝟙_ V)).app _ =
            (𝟙_ V ◁ mxy) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
          rw [whiskerLeft_comp, Category.assoc, ← uncurry_eq]
          dsimp only [incMap]; rw [uncurry_curry]
        rw [hτx, hinc]
      rw [reassoc_of% h1]
      have h2 : (x.act ◁ (λ_ (x ⟶[V] y)).inv) ≫ (α_ x.act (𝟙_ V) (x ⟶[V] y)).inv ≫
            (((ρ_ x.act).hom ≫ vadjUnit vadj x.obj x.act ≫ (ρ_ _).inv) ▷ (x ⟶[V] y)) ≫
            (α_ (x.obj ⟶[V] (LV x.obj).obj x.act) (𝟙_ V) (x ⟶[V] y)).hom ≫
            ((x.obj ⟶[V] (LV x.obj).obj x.act) ◁ ((𝟙_ V ◁ mxy) ≫ (λ_ _).hom ≫ (ρ_ _).inv)) ≫
            (α_ _ _ (𝟙_ V)).inv =
          (vadjUnit vadj x.obj x.act ⊗ₘ mxy) ≫ (ρ_ _).inv := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        have htri : (x.act ◁ (λ_ (x ⟶[V] y)).inv) ≫ (α_ x.act (𝟙_ V) (x ⟶[V] y)).inv ≫
            ((ρ_ x.act).hom ▷ (x ⟶[V] y)) = 𝟙 _ := by monoidal
        rw [reassoc_of% htri, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
        have hcoh : ((ρ_ (x.obj ⟶[V] (LV x.obj).obj x.act)).inv ▷
              ((LV x.obj).obj x.act ⟶[V] (LV y.obj).obj y.act)) ≫
            (α_ _ (𝟙_ V) _).hom ≫ (_ ◁ (λ_ _).hom) ≫ (_ ◁ (ρ_ _).inv) ≫ (α_ _ _ (𝟙_ V)).inv =
            (ρ_ _).inv := by monoidal
        rw [hcoh, ← Category.assoc (vadjUnit vadj x.obj x.act ▷ _), ← tensorHom_def]
      rw [reassoc_of% h2, ← rightUnitor_inv_naturality]
      have h3 := adjUnit_tensor_comp_eq_uncurry_homIso LV vadj x.obj ((LV y.obj).obj y.act)
        x.act (x ⟶[V] y) mxy
      rw [reassoc_of% h3]
      have h4 : mxy ≫ (vadjHomIso vadj x.obj ((LV y.obj).obj y.act) x.act).hom =
          (ihom x.act).map ((𝟙 (x.obj ⟶[V] y.obj) ⊗ₘ vadjUnit vadj y.obj y.act) ≫
            eComp V x.obj y.obj ((LV y.obj).obj y.act)) := by
        simp [mxy, liftToCompletion, EnrichedFunctor.id]
      rw [h4, uncurry_eq, ihom.ev_naturality, id_tensorHom]
      simp only [Category.assoc]
    have hR : x.act ◁ (ρ_ (x ⟶[V] y)).inv ≫
          x.act ◁ (𝟙 (x ⟶[V] y) ⊗ₘ τy) ≫
          (α_ x.act _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) ≫ (α_ _ y.act _).hom ≫
          (_ ◁ (ihom.ev y.act).app _) ≫ (α_ _ _ (𝟙_ V)).inv ≫ (eComp V _ _ _ ▷ 𝟙_ V) =
        (ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ≫
        ((x.obj ⟶[V] y.obj) ◁ vadjUnit vadj y.obj y.act) ≫
        eComp V x.obj y.obj ((LV y.obj).obj y.act) ≫
        (ρ_ (x.obj ⟶[V] (LV y.obj).obj y.act)).inv := by
      have h1 : x.act ◁ (ρ_ (x ⟶[V] y)).inv ≫
            x.act ◁ (𝟙 (x ⟶[V] y) ⊗ₘ τy) ≫
            (α_ x.act _ _).inv ≫ ((ihom.ev x.act).app _ ▷ _) ≫ (α_ _ y.act _).hom ≫
            (_ ◁ (ihom.ev y.act).app _) =
          (ρ_ (x.act ⊗ (x ⟶[V] y))).inv ≫
          ((ihom.ev x.act).app ((x.obj ⟶[V] y.obj) ⊗ y.act) ▷ 𝟙_ V) ≫
          (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫
          ((x.obj ⟶[V] y.obj) ◁ ((ρ_ y.act).hom ≫ vadjUnit vadj y.obj y.act ≫ (ρ_ _).inv)) := by
        rw [id_tensorHom, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        dsimp only [Functor.id_obj]
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq]
        have hτy : uncurry τy = (ρ_ y.act).hom ≫ vadjUnit vadj y.obj y.act ≫ (ρ_ _).inv := by
          dsimp only [τy]; rw [MonoidalClosed.curry', uncurry_curry]
        rw [hτy]
        have hco : x.act ◁ (ρ_ (x ⟶[V] y)).inv ≫ (α_ x.act (x ⟶[V] y) (𝟙_ V)).inv =
            (ρ_ (x.act ⊗ (x ⟶[V] y))).inv := by monoidal
        rw [reassoc_of% hco]
      rw [reassoc_of% h1, ← rightUnitor_inv_naturality_assoc]
      have h2 : (ρ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
            (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫
            ((x.obj ⟶[V] y.obj) ◁ ((ρ_ y.act).hom ≫ vadjUnit vadj y.obj y.act ≫ (ρ_ _).inv)) ≫
            (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] (LV y.obj).obj y.act) (𝟙_ V)).inv =
          ((x.obj ⟶[V] y.obj) ◁ vadjUnit vadj y.obj y.act) ≫ (ρ_ _).inv := by
        simp only [whiskerLeft_comp, Category.assoc]
        have hco1 : (ρ_ ((x.obj ⟶[V] y.obj) ⊗ y.act)).inv ≫
            (α_ (x.obj ⟶[V] y.obj) y.act (𝟙_ V)).hom ≫ ((x.obj ⟶[V] y.obj) ◁ (ρ_ y.act).hom) =
            𝟙 ((x.obj ⟶[V] y.obj) ⊗ y.act) := by monoidal
        rw [reassoc_of% hco1]
        have hco2 : ((x.obj ⟶[V] y.obj) ◁ (ρ_ (y.obj ⟶[V] (LV y.obj).obj y.act)).inv) ≫
            (α_ (x.obj ⟶[V] y.obj) (y.obj ⟶[V] (LV y.obj).obj y.act) (𝟙_ V)).inv =
            (ρ_ _).inv := by monoidal
        rw [hco2]
      rw [reassoc_of% h2, ← rightUnitor_inv_naturality]
    exact hR.trans hL.symm

/-- Comparison between `tauVNatTrans` and `enrichedLaxitor` of `inclusionVFunctor`:
up to the left unitor `λ_ u` on `𝟙_ V ⊗ u ≅ u`, `τ_{a ◀ u}` is `μ^I_{a, u}`. -/
lemma tauVNatTrans_app_eq_enrichedLaxitor_inclusion {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ a : C, VAdjunction (LV a) (vRepFunctor V C a)) (a : C) (u : V) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    (ForgetEnrichment.homTo V
        (enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
          (inclusionVFunctor V C) (ForgetEnrichment.of V a) u) :
        𝟙_ V ⟶ (ihom (𝟙_ V ⊗ u)).obj ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V)) =
      (tauVNatTrans LV vadj).app (Completion.mk a u) ≫
        (MonoidalClosed.pre (λ_ u).hom).app ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V) := by
  intro L_C adj_C
  rw [enrichedLaxitor_inclusion_homTo L_C adj_C a u] -- unfold adjunction mate/unit
  change curry' ((λ_ u).hom ≫ vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] (LV a).obj u)).inv) =
    curry' (vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] (LV a).obj u)).inv) ≫
      (MonoidalClosed.pre (λ_ u).hom).app ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V)
  apply uncurry'_injective (X := 𝟙_ V ⊗ u)
  rw [uncurry'_curry', MonoidalClosed.uncurry', uncurry_natural_left, uncurry_pre,
    whisker_exchange_assoc, ← uncurry_eq, MonoidalClosed.curry', uncurry_curry]
  have hco : (ρ_ (𝟙_ V ⊗ u)).inv ≫ ((λ_ u).hom ▷ 𝟙_ V) ≫ (ρ_ u).hom = (λ_ u).hom := by monoidal
  rw [← Category.assoc, reassoc_of% hco, Category.assoc]

end UniversalProperty

end

end Papers.arxiv_1809_09782
