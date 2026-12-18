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

public import Papers.arxiv_1809_09782.CompletionRigidity
public import Papers.arxiv_1809_09782.VMonoidalClosed

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Completion for `V`-Monoidal Categories: Tensor Product Primitives (Section 8)

This file develops the low-level morphism and tensor-product calculus on `Completion V C`
underlying Definition 8.1 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- `completionMkHom` and `completionMkIso`: functorial lifting of pairs `(f : a ⟶ b, g : u ⟶ v)`
  to morphisms/isomorphisms in `ForgetEnrichment V (Completion V C)`, together with uncurrying
  formulas for pre- and post-composition.
- `completionVTensorHom`: the `V`-tensor product on hom-objects `(a ◀ u ⟶[V] b ◀ v) ⊗
  (c ◀ r ⟶[V] d ◀ s) ⟶ (ac ◀ ur ⟶[V] bd ◀ vs)`, its compatibility with `completionMkHom`, and
  the braided interchange law `completionVTensorHom_comp`.

The `VMonoidalCategory` instance (Definition 8.1), inclusion `V`-monoidal functor
(Definition 8.2), and closure preservation (Proposition 8.10) are in `CompletionVMonoidalInst.lean`,
and Theorem 8.3, Lemma 8.4, Theorem 8.5 / Corollary 1.7, and Corollaries 8.6–8.7 are in
`CompletionVMonoidal.lean`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD

public section

/-! ### Part 1: Morphisms in `C̄^V` induced by pairs `(f : a ⟶ b, g : u ⟶ v)` -/

section CompletionMkHom

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Morphism `a ◀ u ⟶ b ◀ v` in `ForgetEnrichment V (Completion V C)` induced by a morphism
`f : of a ⟶ of b` in `C^V` and a morphism `g : u ⟶ v` in `V`. -/
noncomputable def completionMkHom {a b : C} {u v : V}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (g : u ⟶ v) :
    ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V (Completion.mk b v) :=
  ForgetEnrichment.homOf V
    (curry' ((λ_ u).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ g)))

lemma uncurry'_homTo_completionMkHom {a b : C} {u v : V}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (g : u ⟶ v) :
    uncurry' (X := u) (ForgetEnrichment.homTo V (completionMkHom f g)) =
      (λ_ u).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ g) := by
  dsimp only [completionMkHom]
  rw [ForgetEnrichment.homTo_homOf, uncurry'_curry']

lemma completionMkHom_id (a : C) (u : V) :
    completionMkHom (𝟙 (ForgetEnrichment.of V a)) (𝟙 u) =
      𝟙 (ForgetEnrichment.of V (Completion.mk a u)) := by
  apply forgetEnrichment_hom_ext (V := V)
  apply uncurry'_injective (X := u)
  rw [uncurry'_homTo_completionMkHom, ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_id]
  -- Unfold `ForgetEnrichment.homTo` of `𝟙` as `eId V`.
  change (λ_ u).inv ≫ (eId V a ⊗ₘ 𝟙 u) = uncurry' (X := u) (eId V (Completion.mk a u))
  rw [tensorHom_id]
  exact (uncurry'_eId_completion (Completion.mk a u)).symm

lemma completionMkHom_comp {a b c : C} {u v w : V}
    (f₁ : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (f₂ : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c)
    (g₁ : u ⟶ v) (g₂ : v ⟶ w) :
    completionMkHom f₁ g₁ ≫ completionMkHom f₂ g₂ =
      completionMkHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply forgetEnrichment_hom_ext (V := V)
  apply uncurry'_injective (X := u)
  rw [uncurry'_homTo_comp_completion, uncurry'_homTo_completionMkHom,
    uncurry'_homTo_completionMkHom, uncurry'_homTo_completionMkHom,
    ForgetEnrichment.homTo_comp]
  let h₁ : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f₁
  let h₂ : 𝟙_ V ⟶ (b ⟶[V] c) := ForgetEnrichment.homTo V f₂
  -- Rewrite the goal using local abbreviations `h₁` and `h₂` for `homTo V f₁`, `homTo V f₂`.
  change ((λ_ u).inv ≫ (h₁ ⊗ₘ g₁)) ≫
      ((a ⟶[V] b) ◁ ((λ_ v).inv ≫ (h₂ ⊗ₘ g₂))) ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w) =
    (λ_ u).inv ≫ ((((λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂)) ≫ eComp V a b c) ⊗ₘ (g₁ ≫ g₂))
  rw [Category.assoc]
  calc (λ_ u).inv ≫ (h₁ ⊗ₘ g₁) ≫ ((a ⟶[V] b) ◁ ((λ_ v).inv ≫ (h₂ ⊗ₘ g₂))) ≫
          (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w)
      = (λ_ u).inv ≫ ((λ_ (𝟙_ V)).inv ▷ u) ≫
          (α_ (𝟙_ V) (𝟙_ V) u).hom ≫ (h₁ ⊗ₘ (h₂ ⊗ₘ (g₁ ≫ g₂))) ≫
          (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w) := by
        rw [tensorHom_def' h₁ g₁, whiskerLeft_comp, Category.assoc, Category.assoc,
          ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, leftUnitor_inv_naturality,
          whiskerLeft_comp_assoc]
        have hstep : (𝟙_ V ◁ (λ_ u).inv) ≫ (𝟙_ V ◁ (𝟙_ V ◁ g₁)) ≫
              (h₁ ▷ (𝟙_ V ⊗ v)) ≫ ((a ⟶[V] b) ◁ (h₂ ⊗ₘ g₂)) =
            ((λ_ (𝟙_ V)).inv ▷ u) ≫ (α_ (𝟙_ V) (𝟙_ V) u).hom ≫ (h₁ ⊗ₘ (h₂ ⊗ₘ (g₁ ≫ g₂))) := by
          rw [whisker_exchange_assoc, ← whiskerLeft_comp,
            ← id_tensorHom (𝟙_ V) g₁, tensorHom_comp_tensorHom, Category.id_comp,
            ← tensorHom_def, ← Category.assoc ((λ_ (𝟙_ V)).inv ▷ u)]
          have hco : (𝟙_ V ◁ (λ_ u).inv) = ((λ_ (𝟙_ V)).inv ▷ u) ≫ (α_ (𝟙_ V) (𝟙_ V) u).hom := by
            monoidal
          rw [hco, Category.assoc]
        rw [reassoc_of% hstep]
    _ = (λ_ u).inv ≫ ((((λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂)) ≫ eComp V a b c) ⊗ₘ (g₁ ≫ g₂)) := by
        rw [associator_inv_naturality_assoc, Iso.hom_inv_id_assoc,
          ← tensorHom_id (λ_ (𝟙_ V)).inv, ← tensorHom_id (eComp V a b c),
          tensorHom_comp_tensorHom_assoc, Category.id_comp,
          tensorHom_comp_tensorHom, Category.comp_id]

/-- Isomorphism `a ◀ u ≅ b ◀ v` in `ForgetEnrichment V (Completion V C)` induced by an iso
`f : of a ≅ of b` in `C^V` and an iso `g : u ≅ v` in `V`. -/
@[expose]
noncomputable def completionMkIso {a b : C} {u v : V}
    (f : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) (g : u ≅ v) :
    ForgetEnrichment.of V (Completion.mk a u) ≅ ForgetEnrichment.of V (Completion.mk b v) where
  hom := completionMkHom f.hom g.hom
  inv := completionMkHom f.inv g.inv
  hom_inv_id := by rw [completionMkHom_comp, f.hom_inv_id, g.hom_inv_id, completionMkHom_id]
  inv_hom_id := by rw [completionMkHom_comp, f.inv_hom_id, g.inv_hom_id, completionMkHom_id]

/-- Uncurried action of `ePostComp` with `completionMkHom f g`. -/
lemma uncurry_ePostComp_completionMkHom (x : Completion V C) {b c : C} {v w : V}
    (f : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) (g : v ⟶ w) :
    uncurry (A := x.act)
        (ePostComp (V := V) x (ForgetEnrichment.homTo V (completionMkHom f g))) =
      (ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v) ≫
        (ePostComp (V := V) x.obj (ForgetEnrichment.homTo V f) ⊗ₘ g) := by
  let H := x ⟶[V] Completion.mk b v
  let h : 𝟙_ V ⟶ (b ⟶[V] c) := ForgetEnrichment.homTo V f
  let K := Completion.mk b v ⟶[V] Completion.mk c w
  let k : 𝟙_ V ⟶ K := ForgetEnrichment.homTo V (completionMkHom f g)
  -- Unfold `ePostComp` using local abbreviations `H`, `K`, and `k`.
  change uncurry (A := x.act)
      ((ρ_ H).inv ≫ (H ◁ k) ≫ eComp V x (Completion.mk b v) (Completion.mk c w)) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_eComp_completion]
  dsimp only [Completion.obj, Completion.act]
  have h1 : (x.act ◁ (H ◁ k)) ≫
        (α_ x.act H K).inv ≫ ((ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v) ▷ K) ≫
        (α_ (x.obj ⟶[V] b) v K).hom ≫
        ((x.obj ⟶[V] b) ◁ (ihom.ev v).app ((b ⟶[V] c) ⊗ w)) =
      (α_ x.act H (𝟙_ V)).inv ≫ ((ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v) ▷ 𝟙_ V) ≫
        (α_ (x.obj ⟶[V] b) v (𝟙_ V)).hom ≫
        ((x.obj ⟶[V] b) ◁ ((ρ_ v).hom ≫ (λ_ v).inv ≫ (h ⊗ₘ g))) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp]
    have hev : (v ◁ k) ≫ (ihom.ev v).app ((b ⟶[V] c) ⊗ w) =
        (ρ_ v).hom ≫ (λ_ v).inv ≫ (h ⊗ₘ g) := by
      have hu := uncurry'_homTo_completionMkHom f g
      rw [MonoidalClosed.uncurry', uncurry_eq] at hu
      exact (Iso.hom_inv_id_assoc (ρ_ v) _).symm.trans (congrArg ((ρ_ v).hom ≫ ·) hu)
    rw [hev]
  rw [reassoc_of% h1]
  have h2 : (x.act ◁ (ρ_ H).inv) ≫ (α_ x.act H (𝟙_ V)).inv ≫
        ((ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v) ▷ 𝟙_ V) =
      (ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v) ≫ (ρ_ ((x.obj ⟶[V] b) ⊗ v)).inv := by
    have hco : (x.act ◁ (ρ_ H).inv) ≫ (α_ x.act H (𝟙_ V)).inv = (ρ_ (x.act ⊗ H)).inv := by
      monoidal
    rw [reassoc_of% hco]
    dsimp only [H]
    exact (rightUnitor_inv_naturality ((ihom.ev x.act).app ((x.obj ⟶[V] b) ⊗ v))).symm
  rw [reassoc_of% h2]
  have h3 : (ρ_ ((x.obj ⟶[V] b) ⊗ v)).inv ≫ (α_ (x.obj ⟶[V] b) v (𝟙_ V)).hom ≫
        ((x.obj ⟶[V] b) ◁ ((ρ_ v).hom ≫ (λ_ v).inv ≫ (h ⊗ₘ g))) ≫
        (α_ (x.obj ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V x.obj b c ▷ w) =
      (ePostComp (V := V) x.obj h ⊗ₘ g) := by
    dsimp only [ePostComp]
    have hco : (ρ_ ((x.obj ⟶[V] b) ⊗ v)).inv ≫ (α_ (x.obj ⟶[V] b) v (𝟙_ V)).hom ≫
          ((x.obj ⟶[V] b) ◁ ((ρ_ v).hom ≫ (λ_ v).inv)) =
        ((ρ_ (x.obj ⟶[V] b)).inv ▷ v) ≫ (α_ (x.obj ⟶[V] b) (𝟙_ V) v).hom := by monoidal
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← whiskerLeft_comp_assoc (x.obj ⟶[V] b) (ρ_ v).hom (λ_ v).inv, reassoc_of% hco,
      ← id_tensorHom (x.obj ⟶[V] b), associator_inv_naturality_assoc, Iso.hom_inv_id_assoc,
      ← tensorHom_id (ρ_ (x.obj ⟶[V] b)).inv, ← tensorHom_id (eComp V x.obj b c),
      tensorHom_comp_tensorHom_assoc, Category.id_comp,
      tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom, Category.assoc]
  rw [h3]

/-- Uncurried action of `ePreComp` with `completionMkHom f g`. -/
lemma uncurry_ePreComp_completionMkHom {a b : C} {u v : V}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) (g : u ⟶ v) (y : Completion V C) :
    uncurry (A := u)
        (ePreComp (V := V) (ForgetEnrichment.homTo V (completionMkHom f g)) y) =
      (g ▷ (ihom v).obj ((b ⟶[V] y.obj) ⊗ y.act)) ≫
        (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act) ≫
        (ePreComp (V := V) (ForgetEnrichment.homTo V f) y.obj ▷ y.act) := by
  let H := Completion.mk b v ⟶[V] y
  let h : 𝟙_ V ⟶ (a ⟶[V] b) := ForgetEnrichment.homTo V f
  let K := Completion.mk a u ⟶[V] Completion.mk b v
  let k : 𝟙_ V ⟶ K := ForgetEnrichment.homTo V (completionMkHom f g)
  -- Unfold `ePreComp` using local abbreviations `H`, `K`, and `k`.
  change uncurry (A := u)
      ((λ_ H).inv ≫ (k ▷ H) ≫ eComp V (Completion.mk a u) (Completion.mk b v) y) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_eComp_completion]
  dsimp only [Completion.obj, Completion.act]
  have h1 : (u ◁ (λ_ H).inv) ≫ (u ◁ (k ▷ H)) ≫
        (α_ u K H).inv ≫ ((ihom.ev u).app ((a ⟶[V] b) ⊗ v) ▷ H) =
      (((λ_ u).inv ≫ (h ⊗ₘ g)) ▷ H) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    have hev : (u ◁ k) ≫ (ihom.ev u).app ((a ⟶[V] b) ⊗ v) =
        (ρ_ u).hom ≫ (λ_ u).inv ≫ (h ⊗ₘ g) := by
      have hu := uncurry'_homTo_completionMkHom f g
      rw [MonoidalClosed.uncurry', uncurry_eq] at hu
      exact (Iso.hom_inv_id_assoc (ρ_ u) _).symm.trans (congrArg ((ρ_ u).hom ≫ ·) hu)
    rw [hev]
    have hco : (u ◁ (λ_ H).inv) ≫ (α_ u (𝟙_ V) H).inv ≫ ((ρ_ u).hom ▷ H) = 𝟙 (u ⊗ H) := by
      monoidal
    rw [comp_whiskerRight, reassoc_of% hco]
  rw [reassoc_of% h1, comp_whiskerRight_assoc, tensorHom_def' h g, comp_whiskerRight_assoc]
  have h2 : ((𝟙_ V ◁ g) ▷ H) ≫ (α_ (𝟙_ V) v H).hom ≫
        (𝟙_ V ◁ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act)) =
      (α_ (𝟙_ V) u H).hom ≫ (𝟙_ V ◁ (g ▷ H)) ≫
        (𝟙_ V ◁ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act)) := by
    rw [associator_naturality_middle_assoc]
  have h3 : ((h ▷ v) ▷ H) ≫ (α_ (a ⟶[V] b) v H).hom ≫
        ((a ⟶[V] b) ◁ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act)) =
      (α_ (𝟙_ V) v H).hom ≫ (𝟙_ V ◁ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act)) ≫
        (h ▷ ((b ⟶[V] y.obj) ⊗ y.act)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    dsimp only [Functor.id_obj]
  rw [reassoc_of% h3, reassoc_of% h2]
  have h4 : ((λ_ u).inv ▷ H) ≫ (α_ (𝟙_ V) u H).hom ≫ (𝟙_ V ◁ (g ▷ H)) ≫
        (𝟙_ V ◁ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act)) =
      (g ▷ H) ≫ (ihom.ev v).app ((b ⟶[V] y.obj) ⊗ y.act) ≫
        (λ_ ((b ⟶[V] y.obj) ⊗ y.act)).inv := by
    have hco : ((λ_ u).inv ▷ H) ≫ (α_ (𝟙_ V) u H).hom = (λ_ (u ⊗ H)).inv := by monoidal
    rw [reassoc_of% hco, ← whiskerLeft_comp, ← leftUnitor_inv_naturality, Category.assoc]
    dsimp only [Functor.id_obj]
  rw [reassoc_of% h4]
  congr 2
  dsimp only [ePreComp, ForgetEnrichment.to_of]
  rw [comp_whiskerRight, comp_whiskerRight]
  have hco : (λ_ ((b ⟶[V] y.obj) ⊗ y.act)).inv ≫ (h ▷ ((b ⟶[V] y.obj) ⊗ y.act)) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] y.obj) y.act).inv =
      ((λ_ (b ⟶[V] y.obj)).inv ▷ y.act) ≫ ((h ▷ (b ⟶[V] y.obj)) ▷ y.act) := by
    rw [associator_inv_naturality_left]
    have hc : (λ_ ((b ⟶[V] y.obj) ⊗ y.act)).inv ≫ (α_ (𝟙_ V) (b ⟶[V] y.obj) y.act).inv =
        ((λ_ (b ⟶[V] y.obj)).inv ▷ y.act) := by monoidal
    rw [reassoc_of% hc]
  rw [reassoc_of% hco]

end CompletionMkHom

/-! ### Part 2: Definition 8.1 — `V`-Monoidal Structure on `Completion V C` -/

section CompletionVMonoidalDef

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Definition 8.1 (`defn:TensorProductMorphismForCompletion`): the tensor product morphism
`- ⊗_{C̄} - : C̄(a ◀ u → b ◀ v) ⊗ C̄(c ◀ w → d ◀ x) ⟶ C̄(ac ◀ uw → bd ◀ vx)` as the mate of
`(id_u ⊗ β_{w, H₁} ⊗ id_{H₂}) ≫ (ev_u ⊗ ev_w) ≫ (id_{C(a→b)} ⊗ β_{C(c→d), v}⁻¹ ⊗ id_x) ≫
(vTensorHom_C ⊗ id_{v⊗x})`. -/
@[expose]
noncomputable def completionVTensorHom (x₁ x₂ y₁ y₂ : Completion V C) :
    (x₁ ⟶[V] x₂) ⊗ (y₁ ⟶[V] y₂) ⟶
      (Completion.mk (VMonoidalCategory.vTensorObj V x₁.obj y₁.obj) (x₁.act ⊗ y₁.act) ⟶[V]
        Completion.mk (VMonoidalCategory.vTensorObj V x₂.obj y₂.obj) (x₂.act ⊗ y₂.act)) :=
  let H₁ := (ihom x₁.act).obj ((x₁.obj ⟶[V] x₂.obj) ⊗ x₂.act)
  let H₂ := (ihom y₁.act).obj ((y₁.obj ⟶[V] y₂.obj) ⊗ y₂.act)
  let A := x₁.obj ⟶[V] x₂.obj
  let B := y₁.obj ⟶[V] y₂.obj
  curry (A := x₁.act ⊗ y₁.act) <|
    (α_ (x₁.act ⊗ y₁.act) H₁ H₂).inv ≫
    (((α_ x₁.act y₁.act H₁).hom ≫
      (x₁.act ◁ (β_ y₁.act H₁).hom) ≫
      (α_ x₁.act H₁ y₁.act).inv ≫
      ((ihom.ev x₁.act).app (A ⊗ x₂.act) ▷ y₁.act)) ▷ H₂) ≫
    (α_ (A ⊗ x₂.act) y₁.act H₂).hom ≫
    ((A ⊗ x₂.act) ◁ (ihom.ev y₁.act).app (B ⊗ y₂.act)) ≫
    (α_ A x₂.act (B ⊗ y₂.act)).hom ≫
    (A ◁ ((α_ x₂.act B y₂.act).inv ≫
      ((β_ B x₂.act).inv ▷ y₂.act) ≫
      (α_ B x₂.act y₂.act).hom)) ≫
    (α_ A B (x₂.act ⊗ y₂.act)).inv ≫
    (VMonoidalCategory.vTensorHom x₁.obj x₂.obj y₁.obj y₂.obj ▷ (x₂.act ⊗ y₂.act))

lemma uncurry_completionVTensorHom (x₁ x₂ y₁ y₂ : Completion V C) :
    uncurry (A := x₁.act ⊗ y₁.act) (completionVTensorHom x₁ x₂ y₁ y₂) =
      (α_ (x₁.act ⊗ y₁.act) _ _).inv ≫
      (((α_ x₁.act y₁.act _).hom ≫
        (x₁.act ◁ (β_ y₁.act ((ihom x₁.act).obj ((x₁.obj ⟶[V] x₂.obj) ⊗ x₂.act))).hom) ≫
        (α_ x₁.act _ y₁.act).inv ≫
        ((ihom.ev x₁.act).app ((x₁.obj ⟶[V] x₂.obj) ⊗ x₂.act) ▷ y₁.act)) ▷ _) ≫
      (α_ ((x₁.obj ⟶[V] x₂.obj) ⊗ x₂.act) y₁.act _).hom ≫
      (((x₁.obj ⟶[V] x₂.obj) ⊗ x₂.act) ◁
        (ihom.ev y₁.act).app ((y₁.obj ⟶[V] y₂.obj) ⊗ y₂.act)) ≫
      (α_ (x₁.obj ⟶[V] x₂.obj) x₂.act ((y₁.obj ⟶[V] y₂.obj) ⊗ y₂.act)).hom ≫
      ((x₁.obj ⟶[V] x₂.obj) ◁ ((α_ x₂.act (y₁.obj ⟶[V] y₂.obj) y₂.act).inv ≫
        ((β_ (y₁.obj ⟶[V] y₂.obj) x₂.act).inv ▷ y₂.act) ≫
        (α_ (y₁.obj ⟶[V] y₂.obj) x₂.act y₂.act).hom)) ≫
      (α_ (x₁.obj ⟶[V] x₂.obj) (y₁.obj ⟶[V] y₂.obj) (x₂.act ⊗ y₂.act)).inv ≫
      (VMonoidalCategory.vTensorHom x₁.obj x₂.obj y₁.obj y₂.obj ▷ (x₂.act ⊗ y₂.act)) :=
  uncurry_curry _

/-- Tensoring `completionMkHom f₁ g₁` and `completionMkHom f₂ g₂` under `completionVTensorHom`
produces `completionMkHom (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)`. -/
lemma completionVTensorHom_mkHom {a₁ a₂ b₁ b₂ : C} {u₁ u₂ v₁ v₂ : V}
    (f₁ : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂)
    (f₂ : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂)
    (g₁ : u₁ ⟶ u₂) (g₂ : v₁ ⟶ v₂) :
    (λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V (completionMkHom f₁ g₁) ⊗ₘ
        ForgetEnrichment.homTo V (completionMkHom f₂ g₂)) ≫
      completionVTensorHom (Completion.mk a₁ u₁) (Completion.mk a₂ u₂)
        (Completion.mk b₁ v₁) (Completion.mk b₂ v₂) =
      ForgetEnrichment.homTo V (completionMkHom (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)) := by
  apply uncurry'_injective (X := u₁ ⊗ v₁)
  rw [uncurry'_homTo_completionMkHom]
  let h₁ : 𝟙_ V ⟶ (a₁ ⟶[V] a₂) := ForgetEnrichment.homTo V f₁
  let h₂ : 𝟙_ V ⟶ (b₁ ⟶[V] b₂) := ForgetEnrichment.homTo V f₂
  let k₁ : 𝟙_ V ⟶ (ihom u₁).obj ((a₁ ⟶[V] a₂) ⊗ u₂) :=
    ForgetEnrichment.homTo V (completionMkHom f₁ g₁)
  let k₂ : 𝟙_ V ⟶ (ihom v₁).obj ((b₁ ⟶[V] b₂) ⊗ v₂) :=
    ForgetEnrichment.homTo V (completionMkHom f₂ g₂)
  have hev₁ : (u₁ ◁ k₁) ≫ (ihom.ev u₁).app ((a₁ ⟶[V] a₂) ⊗ u₂) =
      (ρ_ u₁).hom ≫ (λ_ u₁).inv ≫ (h₁ ⊗ₘ g₁) := by
    have hu := uncurry'_homTo_completionMkHom f₁ g₁
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ u₁) _).symm.trans (congrArg ((ρ_ u₁).hom ≫ ·) hu)
  have hev₂ : (v₁ ◁ k₂) ≫ (ihom.ev v₁).app ((b₁ ⟶[V] b₂) ⊗ v₂) =
      (ρ_ v₁).hom ≫ (λ_ v₁).inv ≫ (h₂ ⊗ₘ g₂) := by
    have hu := uncurry'_homTo_completionMkHom f₂ g₂
    rw [MonoidalClosed.uncurry', uncurry_eq] at hu
    exact (Iso.hom_inv_id_assoc (ρ_ v₁) _).symm.trans (congrArg ((ρ_ v₁).hom ≫ ·) hu)
  rw [MonoidalClosed.uncurry', uncurry_natural_left, uncurry_natural_left,
    uncurry_completionVTensorHom]
  dsimp only [Completion.obj, Completion.act]
  have hstep1 :
      (ρ_ (u₁ ⊗ v₁)).inv ≫ ((u₁ ⊗ v₁) ◁ (λ_ (𝟙_ V)).inv) ≫
        ((u₁ ⊗ v₁) ◁ (k₁ ⊗ₘ k₂)) ≫ (α_ (u₁ ⊗ v₁) _ _).inv ≫
        (((α_ u₁ v₁ _).hom ≫ (u₁ ◁ (β_ v₁ _).hom) ≫ (α_ u₁ _ v₁).inv ≫
          ((ihom.ev u₁).app ((a₁ ⟶[V] a₂) ⊗ u₂) ▷ v₁)) ▷ _) ≫
        (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ _).hom ≫
        (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ (ihom.ev v₁).app ((b₁ ⟶[V] b₂) ⊗ v₂)) =
      (λ_ (u₁ ⊗ v₁)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (u₁ ⊗ v₁)) ≫
        (𝟙 ((𝟙_ V ⊗ 𝟙_ V) ⊗ (u₁ ⊗ v₁)) ⊗≫ 𝟙 ((𝟙_ V ⊗ u₁) ⊗ (𝟙_ V ⊗ v₁))) ≫
        ((h₁ ⊗ₘ g₁) ⊗ₘ (h₂ ⊗ₘ g₂)) := by
    have hbr : (v₁ ◁ k₁) ≫ (β_ v₁ _).hom = (β_ v₁ (𝟙_ V)).hom ≫ (k₁ ▷ v₁) := by
      rw [← id_tensorHom v₁, braiding_naturality, tensorHom_id]
    have hbr1 : (β_ v₁ (𝟙_ V)).hom = (ρ_ v₁).hom ≫ (λ_ v₁).inv := braiding_tensorUnit_right v₁
    have hpush :
        ((u₁ ⊗ v₁) ◁ (k₁ ⊗ₘ k₂)) ≫ (α_ (u₁ ⊗ v₁) _ _).inv ≫
          (((α_ u₁ v₁ _).hom ≫ (u₁ ◁ (β_ v₁ _).hom) ≫ (α_ u₁ _ v₁).inv ≫
            ((ihom.ev u₁).app ((a₁ ⟶[V] a₂) ⊗ u₂) ▷ v₁)) ▷ _) ≫
          (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ _).hom ≫
          (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ (ihom.ev v₁).app ((b₁ ⟶[V] b₂) ⊗ v₂)) =
        (α_ (u₁ ⊗ v₁) (𝟙_ V) (𝟙_ V)).inv ≫
          (((α_ u₁ v₁ (𝟙_ V)).hom ≫ (u₁ ◁ (β_ v₁ (𝟙_ V)).hom) ≫ (α_ u₁ (𝟙_ V) v₁).inv ≫
            (((ρ_ u₁).hom ≫ (λ_ u₁).inv ≫ (h₁ ⊗ₘ g₁)) ▷ v₁)) ▷ 𝟙_ V) ≫
          (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ (𝟙_ V)).hom ≫
          (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv ≫ (h₂ ⊗ₘ g₂))) := by
      rw [← id_tensorHom (u₁ ⊗ v₁), associator_inv_naturality_assoc, id_tensorHom,
        tensorHom_def_assoc ((u₁ ⊗ v₁) ◁ k₁) k₂, whisker_exchange_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, hev₂,
        ← comp_whiskerRight_assoc, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc, hbr, whiskerLeft_comp_assoc,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hev₁]
    rw [hpush, hbr1]
    have hpull :
        ((h₁ ⊗ₘ g₁) ▷ v₁ ▷ 𝟙_ V) ≫ (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ (𝟙_ V)).hom ≫
          (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv ≫ (h₂ ⊗ₘ g₂))) =
        (α_ (𝟙_ V ⊗ u₁) v₁ (𝟙_ V)).hom ≫
          ((𝟙_ V ⊗ u₁) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv)) ≫
          ((h₁ ⊗ₘ g₁) ⊗ₘ (h₂ ⊗ₘ g₂)) := by
      rw [associator_naturality_left_assoc, whiskerLeft_comp, whiskerLeft_comp,
        ← whiskerLeft_comp_assoc ((a₁ ⟶[V] a₂) ⊗ u₂) (ρ_ v₁).hom (λ_ v₁).inv,
        ← whisker_exchange_assoc, ← tensorHom_def]
    calc (ρ_ (u₁ ⊗ v₁)).inv ≫ ((u₁ ⊗ v₁) ◁ (λ_ (𝟙_ V)).inv) ≫
          (α_ (u₁ ⊗ v₁) (𝟙_ V) (𝟙_ V)).inv ≫
          (((α_ u₁ v₁ (𝟙_ V)).hom ≫ (u₁ ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv)) ≫
            (α_ u₁ (𝟙_ V) v₁).inv ≫
            (((ρ_ u₁).hom ≫ (λ_ u₁).inv ≫ (h₁ ⊗ₘ g₁)) ▷ v₁)) ▷ 𝟙_ V) ≫
          (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ (𝟙_ V)).hom ≫
          (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv ≫ (h₂ ⊗ₘ g₂)))
        = 𝟙 (u₁ ⊗ v₁) ⊗≫
          ((h₁ ⊗ₘ g₁) ▷ v₁ ▷ 𝟙_ V) ≫ (α_ ((a₁ ⟶[V] a₂) ⊗ u₂) v₁ (𝟙_ V)).hom ≫
          (((a₁ ⟶[V] a₂) ⊗ u₂) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv ≫ (h₂ ⊗ₘ g₂))) := by monoidal
      _ = 𝟙 (u₁ ⊗ v₁) ⊗≫ (α_ (𝟙_ V ⊗ u₁) v₁ (𝟙_ V)).hom ≫
          ((𝟙_ V ⊗ u₁) ◁ ((ρ_ v₁).hom ≫ (λ_ v₁).inv)) ≫
          ((h₁ ⊗ₘ g₁) ⊗ₘ (h₂ ⊗ₘ g₂)) := by rw [hpull]
      _ = _ := by monoidal
  rw [reassoc_of% hstep1]
  have hbr2 : (g₁ ⊗ₘ h₂) ≫ (β_ (b₁ ⟶[V] b₂) u₂).inv =
      (β_ (𝟙_ V) u₁).inv ≫ (h₂ ⊗ₘ g₁) := by
    rw [Iso.comp_inv_eq, Category.assoc, braiding_naturality, Iso.inv_hom_id_assoc]
  have hbr2' : (β_ (𝟙_ V) u₁).inv = (ρ_ u₁).hom ≫ (λ_ u₁).inv := by
    have h : (β_ (𝟙_ V) u₁).hom ≫ ((ρ_ u₁).hom ≫ (λ_ u₁).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_left]; monoidal
    rw [← Category.comp_id (β_ (𝟙_ V) u₁).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hswap : ((h₁ ⊗ₘ g₁) ⊗ₘ (h₂ ⊗ₘ g₂)) ≫
        (α_ (a₁ ⟶[V] a₂) u₂ ((b₁ ⟶[V] b₂) ⊗ v₂)).hom ≫
        ((a₁ ⟶[V] a₂) ◁ ((α_ u₂ (b₁ ⟶[V] b₂) v₂).inv ≫
          ((β_ (b₁ ⟶[V] b₂) u₂).inv ▷ v₂) ≫ (α_ (b₁ ⟶[V] b₂) u₂ v₂).hom)) ≫
        (α_ (a₁ ⟶[V] a₂) (b₁ ⟶[V] b₂) (u₂ ⊗ v₂)).inv =
      (α_ (𝟙_ V) u₁ (𝟙_ V ⊗ v₁)).hom ≫
        (𝟙_ V ◁ ((α_ u₁ (𝟙_ V) v₁).inv ≫ ((ρ_ u₁).hom ≫ (λ_ u₁).inv) ▷ v₁ ≫
          (α_ (𝟙_ V) u₁ v₁).hom)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (u₁ ⊗ v₁)).inv ≫ ((h₁ ⊗ₘ h₂) ⊗ₘ (g₁ ⊗ₘ g₂)) := by
    rw [associator_naturality_assoc, ← id_tensorHom (a₁ ⟶[V] a₂)]
    have hmid : (g₁ ⊗ₘ (h₂ ⊗ₘ g₂)) ≫ (α_ u₂ (b₁ ⟶[V] b₂) v₂).inv ≫
          ((β_ (b₁ ⟶[V] b₂) u₂).inv ▷ v₂) ≫ (α_ (b₁ ⟶[V] b₂) u₂ v₂).hom =
        ((α_ u₁ (𝟙_ V) v₁).inv ≫ (((ρ_ u₁).hom ≫ (λ_ u₁).inv) ▷ v₁) ≫
          (α_ (𝟙_ V) u₁ v₁).hom) ≫ (h₂ ⊗ₘ (g₁ ⊗ₘ g₂)) := by
      simp only [Category.assoc]
      rw [associator_inv_naturality_assoc, ← tensorHom_id ((β_ (b₁ ⟶[V] b₂) u₂).inv),
        tensorHom_comp_tensorHom_assoc, Category.comp_id, hbr2, hbr2',
        ← Category.id_comp g₂, ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        associator_naturality, Category.id_comp]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, hmid,
      ← Category.id_comp h₁, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      Category.id_comp, associator_inv_naturality]
  rw [reassoc_of% hswap]
  have hf12 : ForgetEnrichment.homTo V (f₁ ⊗ₘ f₂) =
      (λ_ (𝟙_ V)).inv ≫ (h₁ ⊗ₘ h₂) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ := by
    -- Unfold `f₁ ⊗ₘ f₂` in `ForgetEnrichment V C` as `vForgetTensorHom f₁ f₂`.
    change ForgetEnrichment.homTo V (vForgetTensorHom f₁ f₂) = _
    dsimp only [vForgetTensorHom]
    rw [ForgetEnrichment.homTo_homOf]
    rfl
  rw [← tensorHom_id (VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂),
    tensorHom_comp_tensorHom, Category.comp_id]
  calc (λ_ (u₁ ⊗ v₁)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (u₁ ⊗ v₁)) ≫
        (𝟙 ((𝟙_ V ⊗ 𝟙_ V) ⊗ (u₁ ⊗ v₁)) ⊗≫ 𝟙 ((𝟙_ V ⊗ u₁) ⊗ (𝟙_ V ⊗ v₁))) ≫
        (α_ (𝟙_ V) u₁ (𝟙_ V ⊗ v₁)).hom ≫
        (𝟙_ V ◁ ((α_ u₁ (𝟙_ V) v₁).inv ≫ (((ρ_ u₁).hom ≫ (λ_ u₁).inv) ▷ v₁) ≫
          (α_ (𝟙_ V) u₁ v₁).hom)) ≫
        (α_ (𝟙_ V) (𝟙_ V) (u₁ ⊗ v₁)).inv ≫
        ((h₁ ⊗ₘ h₂) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ⊗ₘ g₁ ⊗ₘ g₂)
      = (λ_ (u₁ ⊗ v₁)).inv ≫ ((λ_ (𝟙_ V)).inv ▷ (u₁ ⊗ v₁)) ≫
        ((h₁ ⊗ₘ h₂) ≫ VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ ⊗ₘ g₁ ⊗ₘ g₂) := by monoidal
    _ = (λ_ (u₁ ⊗ v₁)).inv ≫ (ForgetEnrichment.homTo V (f₁ ⊗ₘ f₂) ⊗ₘ g₁ ⊗ₘ g₂) := by
        rw [hf12, ← tensorHom_id (λ_ (𝟙_ V)).inv, tensorHom_comp_tensorHom, Category.id_comp]

private lemma completionVTensorHom_comp_lhs (x₁ x₂ x₃ y₁ y₂ y₃ : Completion V C) :
    let a := x₁.obj; let b := x₂.obj; let c := x₃.obj
    let d := y₁.obj; let e := y₂.obj; let f := y₃.obj
    let u := x₁.act; let v := x₂.act; let w := x₃.act
    let r := y₁.act; let s := y₂.act; let t := y₃.act
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
    let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
    let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
    let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
    let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
    let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
    let T₁ := VMonoidalCategory.vTensorHom (V := V) a b d e
    let T₂ := VMonoidalCategory.vTensorHom (V := V) b c e f
    uncurry (A := u ⊗ r) ((completionVTensorHom x₁ x₂ y₁ y₂ ⊗ₘ
        completionVTensorHom x₂ x₃ y₂ y₃) ≫
        eComp V (Completion.mk (VMonoidalCategory.vTensorObj V a d) (u ⊗ r))
          (Completion.mk (VMonoidalCategory.vTensorObj V b e) (v ⊗ s))
          (Completion.mk (VMonoidalCategory.vTensorObj V c f) (w ⊗ t))) =
      𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
      (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
      ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
      (A ◁ (β_ D v).inv ▷ s) ▷ (H₂ ⊗ K₂) ⊗≫
      ((A ⊗ D) ◁ (v ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
      ((A ⊗ D) ◁ (evH₂ ⊗ₘ evK₂)) ⊗≫
      ((A ⊗ D) ◁ (B ◁ (β_ E w).inv ▷ t)) ⊗≫
      ((((T₁ ⊗ₘ T₂) ≫ eComp V (VMonoidalCategory.vTensorObj V a d)
        (VMonoidalCategory.vTensorObj V b e) (VMonoidalCategory.vTensorObj V c f))) ▷ (w ⊗ t)) := by
  dsimp only
  let a := x₁.obj; let b := x₂.obj; let c := x₃.obj
  let d := y₁.obj; let e := y₂.obj; let f := y₃.obj
  let u := x₁.act; let v := x₂.act; let w := x₃.act
  let r := y₁.act; let s := y₂.act; let t := y₃.act
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
  let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
  let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
  let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
  let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
  let T₁ := VMonoidalCategory.vTensorHom (V := V) a b d e
  let T₂ := VMonoidalCategory.vTensorHom (V := V) b c e f
  rw [uncurry_natural_left, uncurry_eComp_completion]
  dsimp only [Completion.obj, Completion.act]
  rw [tensorHom_def (completionVTensorHom x₁ x₂ y₁ y₂) (completionVTensorHom x₂ x₃ y₂ y₃),
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← uncurry_eq, uncurry_completionVTensorHom,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq, uncurry_completionVTensorHom]
  have hpushT1 :
      (T₁ ▷ (v ⊗ s)) ▷ (H₂ ⊗ K₂) ≫ (α_ _ (v ⊗ s) (H₂ ⊗ K₂)).hom ≫
        ((VMonoidalCategory.vTensorObj V a d ⟶[V] VMonoidalCategory.vTensorObj V b e) ◁
          ((α_ (v ⊗ s) H₂ K₂).inv ≫
          (((α_ v s H₂).hom ≫ (v ◁ (β_ s H₂).hom) ≫ (α_ v H₂ s).inv ≫ (evH₂ ▷ s)) ▷ K₂) ≫
          (α_ (B ⊗ w) s K₂).hom ≫ ((B ⊗ w) ◁ evK₂) ≫
          (α_ B w (E ⊗ t)).hom ≫
          (B ◁ ((α_ w E t).inv ≫ ((β_ E w).inv ▷ t) ≫ (α_ E w t).hom)) ≫
          (α_ B E (w ⊗ t)).inv ≫ (T₂ ▷ (w ⊗ t)))) ≫
        (α_ _ _ (w ⊗ t)).inv ≫ (eComp V _ _ _ ▷ (w ⊗ t)) =
      (α_ (A ⊗ D) (v ⊗ s) (H₂ ⊗ K₂)).hom ≫
        ((A ⊗ D) ◁ ((α_ (v ⊗ s) H₂ K₂).inv ≫
          (((α_ v s H₂).hom ≫ (v ◁ (β_ s H₂).hom) ≫ (α_ v H₂ s).inv ≫ (evH₂ ▷ s)) ▷ K₂) ≫
          (α_ (B ⊗ w) s K₂).hom ≫ ((B ⊗ w) ◁ evK₂) ≫
          (α_ B w (E ⊗ t)).hom ≫
          (B ◁ ((α_ w E t).inv ≫ ((β_ E w).inv ▷ t) ≫ (α_ E w t).hom)) ≫
          (α_ B E (w ⊗ t)).inv)) ≫
        (α_ (A ⊗ D) (B ⊗ E) (w ⊗ t)).inv ≫
        (((T₁ ⊗ₘ T₂) ≫ eComp V _ _ _) ▷ (w ⊗ t)) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← tensorHom_def' T₁ T₂, ← comp_whiskerRight]
  calc _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
          ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
          (A ◁ (β_ D v).inv ▷ s) ▷ (H₂ ⊗ K₂) ⊗≫
          ((T₁ ▷ (v ⊗ s)) ▷ (H₂ ⊗ K₂) ≫ (α_ _ (v ⊗ s) (H₂ ⊗ K₂)).hom ≫
            ((VMonoidalCategory.vTensorObj V a d ⟶[V] VMonoidalCategory.vTensorObj V b e) ◁
              ((α_ (v ⊗ s) H₂ K₂).inv ≫
              (((α_ v s H₂).hom ≫ (v ◁ (β_ s H₂).hom) ≫ (α_ v H₂ s).inv ≫ (evH₂ ▷ s)) ▷ K₂) ≫
              (α_ (B ⊗ w) s K₂).hom ≫ ((B ⊗ w) ◁ evK₂) ≫
              (α_ B w (E ⊗ t)).hom ≫
              (B ◁ ((α_ w E t).inv ≫ ((β_ E w).inv ▷ t) ≫ (α_ E w t).hom)) ≫
              (α_ B E (w ⊗ t)).inv ≫ (T₂ ▷ (w ⊗ t)))) ≫
            (α_ _ _ (w ⊗ t)).inv ≫ (eComp V _ _ _ ▷ (w ⊗ t))) := by
        rw [tensorHom_def evH₁ evK₁]; monoidal
    _ = _ := by rw [hpushT1, tensorHom_def evH₂ evK₂]; monoidal

private lemma completionVTensorHom_comp_rhs (x₁ x₂ x₃ y₁ y₂ y₃ : Completion V C) :
    let a := x₁.obj; let b := x₂.obj; let c := x₃.obj
    let d := y₁.obj; let e := y₂.obj; let f := y₃.obj
    let u := x₁.act; let v := x₂.act; let w := x₃.act
    let r := y₁.act; let s := y₂.act; let t := y₃.act
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
    let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
    let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
    let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
    let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
    let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
    let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
    uncurry (A := u ⊗ r)
        ((α_ H₁ K₁ (H₂ ⊗ K₂)).hom ≫
          (H₁ ◁ ((α_ K₁ H₂ K₂).inv ≫ ((β_ K₁ H₂).hom ▷ K₂) ≫ (α_ H₂ K₁ K₂).hom)) ≫
          (α_ H₁ H₂ (K₁ ⊗ K₂)).inv ≫
          (eComp V x₁ x₂ x₃ ⊗ₘ eComp V y₁ y₂ y₃) ≫ completionVTensorHom x₁ x₃ y₁ y₃) =
      𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
      ((u ⊗ r) ◁ (H₁ ◁ (β_ K₁ H₂).hom ▷ K₂)) ⊗≫
      (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ▷ (K₁ ⊗ K₂) ⊗≫
      ((evH₁ ▷ H₂) ▷ (r ⊗ (K₁ ⊗ K₂))) ⊗≫
      ((A ◁ evH₂) ⊗ₘ (evK₁ ▷ K₂)) ⊗≫
      ((A ⊗ (B ⊗ w)) ◁ (D ◁ evK₂)) ⊗≫
      ((eComp V a b c ▷ w) ⊗ₘ (eComp V d e f ▷ t)) ⊗≫
      ((a ⟶[V] c) ◁ (β_ (d ⟶[V] f) w).inv ▷ t) ⊗≫
      (T₃ ▷ (w ⊗ t)) := by
  dsimp only
  let a := x₁.obj; let b := x₂.obj; let c := x₃.obj
  let d := y₁.obj; let e := y₂.obj; let f := y₃.obj
  let u := x₁.act; let v := x₂.act; let w := x₃.act
  let r := y₁.act; let s := y₂.act; let t := y₃.act
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
  let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
  let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
  let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
  let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
  let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_completionVTensorHom]
  have hpushE :
      ((u ⊗ r) ◁ (eComp V x₁ x₂ x₃ ⊗ₘ eComp V y₁ y₂ y₃)) ≫
        (α_ (u ⊗ r) ((ihom u).obj ((a ⟶[V] c) ⊗ w)) ((ihom r).obj ((d ⟶[V] f) ⊗ t))).inv ≫
        (((α_ u r ((ihom u).obj ((a ⟶[V] c) ⊗ w))).hom ≫
          (u ◁ (β_ r ((ihom u).obj ((a ⟶[V] c) ⊗ w))).hom) ≫
          (α_ u ((ihom u).obj ((a ⟶[V] c) ⊗ w)) r).inv ≫
          ((ihom.ev u).app ((a ⟶[V] c) ⊗ w) ▷ r)) ▷ ((ihom r).obj ((d ⟶[V] f) ⊗ t))) ≫
        (α_ ((a ⟶[V] c) ⊗ w) r ((ihom r).obj ((d ⟶[V] f) ⊗ t))).hom ≫
        (((a ⟶[V] c) ⊗ w) ◁ (ihom.ev r).app ((d ⟶[V] f) ⊗ t)) =
      (α_ (u ⊗ r) (H₁ ⊗ H₂) (K₁ ⊗ K₂)).inv ≫
        (((α_ u r (H₁ ⊗ H₂)).hom ≫ (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ≫
          (α_ u (H₁ ⊗ H₂) r).inv ≫
          (((α_ u H₁ H₂).inv ≫ (evH₁ ▷ H₂) ≫ (α_ A v H₂).hom ≫ (A ◁ evH₂) ≫
            (α_ A B w).inv ≫ (eComp V a b c ▷ w)) ▷ r)) ▷ (K₁ ⊗ K₂)) ≫
        (α_ ((a ⟶[V] c) ⊗ w) r (K₁ ⊗ K₂)).hom ≫
        (((a ⟶[V] c) ⊗ w) ◁ ((α_ r K₁ K₂).inv ≫ (evK₁ ▷ K₂) ≫
          (α_ D s K₂).hom ≫ (D ◁ evK₂) ≫ (α_ D E t).inv ≫ (eComp V d e f ▷ t))) := by
    -- Refold `ihom` targets back to enriched hom-objects `x₁ ⟶[V] x₃` and `y₁ ⟶[V] y₃`.
    change ((u ⊗ r) ◁ (eComp V x₁ x₂ x₃ ⊗ₘ eComp V y₁ y₂ y₃)) ≫
        (α_ (u ⊗ r) (x₁ ⟶[V] x₃) (y₁ ⟶[V] y₃)).inv ≫
        (((α_ u r (x₁ ⟶[V] x₃)).hom ≫
          (u ◁ (β_ r (x₁ ⟶[V] x₃)).hom) ≫
          (α_ u (x₁ ⟶[V] x₃) r).inv ≫
          ((ihom.ev u).app ((a ⟶[V] c) ⊗ w) ▷ r)) ▷ (y₁ ⟶[V] y₃)) ≫
        (α_ ((a ⟶[V] c) ⊗ w) r (y₁ ⟶[V] y₃)).hom ≫
        (((a ⟶[V] c) ⊗ w) ◁ (ihom.ev r).app ((d ⟶[V] f) ⊗ t)) = _
    rw [← id_tensorHom (u ⊗ r), associator_inv_naturality_assoc, id_tensorHom,
      tensorHom_def_assoc ((u ⊗ r) ◁ eComp V x₁ x₂ x₃) (eComp V y₁ y₂ y₃),
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
      uncurry_eComp_completion, ← comp_whiskerRight_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← id_tensorHom r, braiding_naturality, tensorHom_id,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, ← uncurry_eq, uncurry_eComp_completion]
    simp only [comp_whiskerRight, Category.assoc]
    rfl
  rw [reassoc_of% hpushE]
  have hpull :
      (((A ◁ evH₂) ≫ (α_ A B w).inv ≫ (eComp V a b c ▷ w)) ▷ r) ▷ (K₁ ⊗ K₂) ≫
        (α_ ((a ⟶[V] c) ⊗ w) r (K₁ ⊗ K₂)).hom ≫
        (((a ⟶[V] c) ⊗ w) ◁ ((α_ r K₁ K₂).inv ≫ (evK₁ ▷ K₂) ≫
          (α_ D s K₂).hom ≫ (D ◁ evK₂) ≫ (α_ D E t).inv ≫ (eComp V d e f ▷ t))) =
      ((A ◁ evH₂) ▷ r) ▷ (K₁ ⊗ K₂) ≫
        (α_ (A ⊗ (B ⊗ w)) r (K₁ ⊗ K₂)).hom ≫
        ((A ⊗ (B ⊗ w)) ◁ ((α_ r K₁ K₂).inv ≫ (evK₁ ▷ K₂))) ≫
        ((A ⊗ (B ⊗ w)) ◁ ((α_ D s K₂).hom ≫ (D ◁ evK₂))) ≫
        (((α_ A B w).inv ≫ (eComp V a b c ▷ w)) ⊗ₘ ((α_ D E t).inv ≫ (eComp V d e f ▷ t))) := by
    rw [comp_whiskerRight, comp_whiskerRight_assoc, associator_naturality_left_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← whiskerLeft_comp, ← tensorHom_def]
  calc _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          ((u ⊗ r) ◁ (H₁ ◁ (β_ K₁ H₂).hom ▷ K₂)) ⊗≫
          (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ▷ (K₁ ⊗ K₂) ⊗≫
          ((evH₁ ▷ H₂) ▷ (r ⊗ (K₁ ⊗ K₂))) ⊗≫
          ((((A ◁ evH₂) ≫ (α_ A B w).inv ≫ (eComp V a b c ▷ w)) ▷ r) ▷ (K₁ ⊗ K₂) ≫
            (α_ ((a ⟶[V] c) ⊗ w) r (K₁ ⊗ K₂)).hom ≫
            (((a ⟶[V] c) ⊗ w) ◁ ((α_ r K₁ K₂).inv ≫ (evK₁ ▷ K₂) ≫
              (α_ D s K₂).hom ≫ (D ◁ evK₂) ≫ (α_ D E t).inv ≫ (eComp V d e f ▷ t)))) ⊗≫
          ((a ⟶[V] c) ◁ (β_ (d ⟶[V] f) w).inv ▷ t) ⊗≫ (T₃ ▷ (w ⊗ t)) := by monoidal
    _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          ((u ⊗ r) ◁ (H₁ ◁ (β_ K₁ H₂).hom ▷ K₂)) ⊗≫
          (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ▷ (K₁ ⊗ K₂) ⊗≫
          ((evH₁ ▷ H₂) ▷ (r ⊗ (K₁ ⊗ K₂))) ⊗≫
          (((A ◁ evH₂) ▷ r) ▷ (K₁ ⊗ K₂) ≫
            (α_ (A ⊗ (B ⊗ w)) r (K₁ ⊗ K₂)).hom ≫
            ((A ⊗ (B ⊗ w)) ◁ ((α_ r K₁ K₂).inv ≫ (evK₁ ▷ K₂))) ≫
            ((A ⊗ (B ⊗ w)) ◁ ((α_ D s K₂).hom ≫ (D ◁ evK₂))) ≫
            (((α_ A B w).inv ≫ (eComp V a b c ▷ w)) ⊗ₘ
              ((α_ D E t).inv ≫ (eComp V d e f ▷ t)))) ⊗≫
          ((a ⟶[V] c) ◁ (β_ (d ⟶[V] f) w).inv ▷ t) ⊗≫ (T₃ ▷ (w ⊗ t)) := by rw [hpull]
    _ = _ := by
        rw [tensorHom_def (A ◁ evH₂) (evK₁ ▷ K₂), tensorHom_def (eComp V a b c ▷ w)
          (eComp V d e f ▷ t), tensorHom_def ((α_ A B w).inv ≫ _) ((α_ D E t).inv ≫ _)]
        monoidal

private lemma completionVTensorHom_comp_step1 (a b c d e f : C) (u v w r s t : V) :
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
    let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
    let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
    let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
    let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
    let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
    let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
    ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
    (A ◁ (β_ D v).inv ▷ s) ▷ (H₂ ⊗ K₂) ⊗≫
    ((A ⊗ D) ◁ (v ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
    ((A ⊗ D) ◁ (evH₂ ⊗ₘ evK₂)) ⊗≫
    ((A ⊗ D) ◁ (B ◁ (β_ E w).inv ▷ t)) ⊗≫
    (((α_ A D (B ⊗ E)).hom ≫
      (A ◁ ((α_ D B E).inv ≫ ((β_ D B).hom ▷ E) ≫ (α_ B D E).hom)) ≫
      (α_ A B (D ⊗ E)).inv ≫
      (eComp V a b c ⊗ₘ eComp V d e f) ≫ T₃) ▷ (w ⊗ t)) =
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
    ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
    ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
    (A ◁ (((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫ (D ◁ evH₂) ≫
      (α_ D B w).inv ≫ ((β_ D B).hom ▷ w))) ▷ (s ⊗ K₂) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
    ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
    (T₃ ▷ (w ⊗ t)) := by
  dsimp only
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
  let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
  let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
  let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
  let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
  let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
  have hcommA :
      𝟙 ((A ⊗ (v ⊗ D)) ⊗ ((s ⊗ H₂) ⊗ K₂)) ⊗≫
      (A ◁ (β_ D v).inv ▷ s) ▷ (H₂ ⊗ K₂) ⊗≫
      ((A ⊗ D) ◁ (v ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
      𝟙 (((A ⊗ (D ⊗ v)) ⊗ H₂) ⊗ (s ⊗ K₂)) =
      𝟙 ((A ⊗ (v ⊗ D)) ⊗ ((s ⊗ H₂) ⊗ K₂)) ⊗≫
      ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
      (A ◁ (β_ D v).inv ▷ H₂) ▷ (s ⊗ K₂) ⊗≫
      𝟙 (((A ⊗ (D ⊗ v)) ⊗ H₂) ⊗ (s ⊗ K₂)) := by
    calc _ = 𝟙 ((A ⊗ (v ⊗ D)) ⊗ ((s ⊗ H₂) ⊗ K₂)) ⊗≫
            (((A ◁ (β_ D v).inv) ▷ ((s ⊗ H₂) ⊗ K₂)) ≫
              ((A ⊗ (D ⊗ v)) ◁ ((β_ s H₂).hom ▷ K₂))) ⊗≫
            𝟙 (((A ⊗ (D ⊗ v)) ⊗ H₂) ⊗ (s ⊗ K₂)) := by monoidal
      _ = 𝟙 ((A ⊗ (v ⊗ D)) ⊗ ((s ⊗ H₂) ⊗ K₂)) ⊗≫
            (((A ⊗ (v ⊗ D)) ◁ ((β_ s H₂).hom ▷ K₂)) ≫
              ((A ◁ (β_ D v).inv) ▷ ((H₂ ⊗ s) ⊗ K₂))) ⊗≫
            𝟙 (((A ⊗ (D ⊗ v)) ⊗ H₂) ⊗ (s ⊗ K₂)) := by rw [← whisker_exchange]
      _ = _ := by monoidal
  have hcommB :
      𝟙 ((A ⊗ (D ⊗ (B ⊗ w))) ⊗ (s ⊗ K₂)) ⊗≫
      ((A ⊗ (D ⊗ (B ⊗ w))) ◁ evK₂) ⊗≫
      ((A ⊗ D) ◁ (B ◁ (β_ E w).inv ▷ t)) ⊗≫
      (A ◁ ((β_ D B).hom ▷ E)) ▷ (w ⊗ t) ⊗≫
      𝟙 ((A ⊗ (B ⊗ (D ⊗ E))) ⊗ (w ⊗ t)) =
      𝟙 ((A ⊗ (D ⊗ (B ⊗ w))) ⊗ (s ⊗ K₂)) ⊗≫
      (A ◁ ((β_ D B).hom ▷ w)) ▷ (s ⊗ K₂) ⊗≫
      ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
      ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
      𝟙 ((A ⊗ (B ⊗ (D ⊗ E))) ⊗ (w ⊗ t)) := by
    have h1 : 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (E ⊗ t))) ⊗≫
          ((A ⊗ (D ⊗ B)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
          ((A ◁ (β_ D B).hom) ▷ ((E ⊗ w) ⊗ t)) ⊗≫
          𝟙 ((A ⊗ (B ⊗ D)) ⊗ ((E ⊗ w) ⊗ t)) =
        𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (E ⊗ t))) ⊗≫
          ((A ◁ (β_ D B).hom) ▷ (w ⊗ (E ⊗ t))) ⊗≫
          ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
          𝟙 ((A ⊗ (B ⊗ D)) ⊗ ((E ⊗ w) ⊗ t)) := by
      calc _ = 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (E ⊗ t))) ⊗≫
              (((A ⊗ (D ⊗ B)) ◁ ((β_ E w).inv ▷ t)) ≫
                ((A ◁ (β_ D B).hom) ▷ ((E ⊗ w) ⊗ t))) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ ((E ⊗ w) ⊗ t)) := by monoidal
        _ = 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (E ⊗ t))) ⊗≫
              (((A ◁ (β_ D B).hom) ▷ ((w ⊗ E) ⊗ t)) ≫
                ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t))) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ ((E ⊗ w) ⊗ t)) := by rw [whisker_exchange]
        _ = _ := by monoidal
    have h2 : 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (s ⊗ K₂))) ⊗≫
          ((A ⊗ (D ⊗ B)) ◁ (w ◁ evK₂)) ⊗≫
          ((A ◁ (β_ D B).hom) ▷ (w ⊗ (E ⊗ t))) ⊗≫
          𝟙 ((A ⊗ (B ⊗ D)) ⊗ (w ⊗ (E ⊗ t))) =
        𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (s ⊗ K₂))) ⊗≫
          ((A ◁ (β_ D B).hom) ▷ (w ⊗ (s ⊗ K₂))) ⊗≫
          ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
          𝟙 ((A ⊗ (B ⊗ D)) ⊗ (w ⊗ (E ⊗ t))) := by
      calc _ = 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (s ⊗ K₂))) ⊗≫
              (((A ⊗ (D ⊗ B)) ◁ (w ◁ evK₂)) ≫
                ((A ◁ (β_ D B).hom) ▷ (w ⊗ (E ⊗ t)))) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ (w ⊗ (E ⊗ t))) := by monoidal
        _ = 𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (s ⊗ K₂))) ⊗≫
              (((A ◁ (β_ D B).hom) ▷ (w ⊗ (s ⊗ K₂))) ≫
                ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂))) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ (w ⊗ (E ⊗ t))) := by rw [whisker_exchange]
        _ = _ := by monoidal
    calc _ = 𝟙 ((A ⊗ (D ⊗ (B ⊗ w))) ⊗ (s ⊗ K₂)) ⊗≫
            ((A ⊗ (D ⊗ B)) ◁ (w ◁ evK₂)) ⊗≫
            (𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (E ⊗ t))) ⊗≫
              ((A ⊗ (D ⊗ B)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
              ((A ◁ (β_ D B).hom) ▷ ((E ⊗ w) ⊗ t)) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ ((E ⊗ w) ⊗ t))) ⊗≫
            𝟙 ((A ⊗ (B ⊗ (D ⊗ E))) ⊗ (w ⊗ t)) := by monoidal
      _ = 𝟙 ((A ⊗ (D ⊗ (B ⊗ w))) ⊗ (s ⊗ K₂)) ⊗≫
            (𝟙 ((A ⊗ (D ⊗ B)) ⊗ (w ⊗ (s ⊗ K₂))) ⊗≫
              ((A ⊗ (D ⊗ B)) ◁ (w ◁ evK₂)) ⊗≫
              ((A ◁ (β_ D B).hom) ▷ (w ⊗ (E ⊗ t))) ⊗≫
              𝟙 ((A ⊗ (B ⊗ D)) ⊗ (w ⊗ (E ⊗ t)))) ⊗≫
            ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
            𝟙 ((A ⊗ (B ⊗ (D ⊗ E))) ⊗ (w ⊗ t)) := by rw [h1]; monoidal
      _ = _ := by rw [h2]; monoidal
  calc _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
          ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
          (𝟙 ((A ⊗ (v ⊗ D)) ⊗ ((s ⊗ H₂) ⊗ K₂)) ⊗≫
            (A ◁ (β_ D v).inv ▷ s) ▷ (H₂ ⊗ K₂) ⊗≫
            ((A ⊗ D) ◁ (v ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
            𝟙 (((A ⊗ (D ⊗ v)) ⊗ H₂) ⊗ (s ⊗ K₂))) ⊗≫
          ((A ⊗ D) ◁ (evH₂ ▷ (s ⊗ K₂))) ⊗≫
          (𝟙 ((A ⊗ (D ⊗ (B ⊗ w))) ⊗ (s ⊗ K₂)) ⊗≫
            ((A ⊗ (D ⊗ (B ⊗ w))) ◁ evK₂) ⊗≫
            ((A ⊗ D) ◁ (B ◁ (β_ E w).inv ▷ t)) ⊗≫
            (A ◁ ((β_ D B).hom ▷ E)) ▷ (w ⊗ t) ⊗≫
            𝟙 ((A ⊗ (B ⊗ (D ⊗ E))) ⊗ (w ⊗ t))) ⊗≫
          ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
          (T₃ ▷ (w ⊗ t)) := by rw [tensorHom_def evH₂ evK₂]; monoidal
    _ = _ := by rw [hcommA, hcommB]; monoidal

omit [VMonoidalCategory V C] in
private lemma completionVTensorHom_comp_natH2 (b c d e : C) (v w : V) :
    let B := b ⟶[V] c; let D := d ⟶[V] e
    let H₂ := (ihom v).obj (B ⊗ w)
    let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
    ((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫ (D ◁ evH₂) ≫
      (α_ D B w).inv ≫ ((β_ D B).hom ▷ w) =
    (α_ v D H₂).hom ≫ (v ◁ (β_ D H₂).hom) ≫ (α_ v H₂ D).inv ≫
      (evH₂ ▷ D) ≫ (α_ B w D).hom ≫ (B ◁ (β_ D w).inv) ≫ (α_ B D w).inv := by
  dsimp only
  let B := b ⟶[V] c; let D := d ⟶[V] e
  let H₂ := (ihom v).obj (B ⊗ w)
  let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
  have hb := braiding_naturality_right D evH₂
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at hb
  have h2 : (((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫ (D ◁ evH₂) ≫
        (α_ D B w).inv ≫ ((β_ D B).hom ▷ w)) ≫ (α_ B D w).hom ≫ (B ◁ (β_ D w).hom) =
      (α_ v D H₂).hom ≫ (v ◁ (β_ D H₂).hom) ≫ (α_ v H₂ D).inv ≫ (evH₂ ▷ D) ≫
        (α_ B w D).hom := by
    have h3 : (D ◁ evH₂) ≫ (α_ D B w).inv ≫ ((β_ D B).hom ▷ w) ≫
          (α_ B D w).hom ≫ (B ◁ (β_ D w).hom) =
        (α_ D v H₂).inv ≫ ((β_ D v).hom ▷ H₂) ≫ (α_ v D H₂).hom ≫
          (v ◁ (β_ D H₂).hom) ≫ (α_ v H₂ D).inv ≫ (evH₂ ▷ D) ≫ (α_ B w D).hom := by
      have h3' := congrArg (fun k => k ≫ (α_ B w D).hom) hb
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h3'
    calc (((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫ (D ◁ evH₂) ≫
            (α_ D B w).inv ≫ ((β_ D B).hom ▷ w)) ≫
          (α_ B D w).hom ≫ (B ◁ (β_ D w).hom)
        = ((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫
            ((D ◁ evH₂) ≫ (α_ D B w).inv ≫ ((β_ D B).hom ▷ w) ≫
              (α_ B D w).hom ≫ (B ◁ (β_ D w).hom)) := by simp only [Category.assoc]
      _ = ((β_ D v).inv ▷ H₂) ≫ (α_ D v H₂).hom ≫
            ((α_ D v H₂).inv ≫ ((β_ D v).hom ▷ H₂) ≫ (α_ v D H₂).hom ≫
              (v ◁ (β_ D H₂).hom) ≫ (α_ v H₂ D).inv ≫ (evH₂ ▷ D) ≫
              (α_ B w D).hom) := by rw [h3]
      _ = _ := by
          simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
            id_whiskerRight, Category.id_comp]
  have h4 := congrArg (fun k => k ≫ (B ◁ (β_ D w).inv) ≫ (α_ B D w).inv) h2
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id] at h4
  exact h4

omit [VMonoidalCategory V C] in
private lemma completionVTensorHom_comp_step2_left (a b c d e f : C) (u v w r s t : V) :
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
    let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
    let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
    let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
    ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
    ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
    ((A ⊗ v) ◁ ((β_ D H₂).hom ▷ s) ▷ K₂) ⊗≫
    𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) =
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    ((u ⊗ r) ◁ (H₁ ◁ (β_ K₁ H₂).hom ▷ K₂)) ⊗≫
    (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ▷ (K₁ ⊗ K₂) ⊗≫
    ((evH₁ ▷ H₂) ▷ (r ⊗ (K₁ ⊗ K₂))) ⊗≫
    (((A ⊗ v) ⊗ H₂) ◁ (evK₁ ▷ K₂)) ⊗≫
    𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) := by
  dsimp only
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
  let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
  let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
  have hnatK₁ :
      (r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫ ((β_ r H₂).hom ▷ K₁) ≫
        (α_ H₂ r K₁).hom ≫ (H₂ ◁ evK₁) =
      (α_ r K₁ H₂).inv ≫ (evK₁ ▷ H₂) ≫ (α_ D s H₂).hom ≫
        (D ◁ (β_ s H₂).hom) ≫ (α_ D H₂ s).inv ≫ ((β_ D H₂).hom ▷ s) ≫
        (α_ H₂ D s).hom := by
    have hb := braiding_naturality_left evK₁ H₂
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom] at hb
    rw [Iso.eq_inv_comp]
    simpa only [Category.assoc] using hb.symm
  have hbr_r : (β_ r (H₁ ⊗ H₂)).hom =
      (α_ r H₁ H₂).inv ≫ ((β_ r H₁).hom ▷ H₂) ≫ (α_ H₁ r H₂).hom ≫
      (H₁ ◁ (β_ r H₂).hom) ≫ (α_ H₁ H₂ r).inv := BraidedCategory.braiding_tensor_right_hom r H₁ H₂
  have h1 :
      𝟙 (((u ⊗ H₁) ⊗ (r ⊗ K₁)) ⊗ (H₂ ⊗ K₂)) ⊗≫
      ((evH₁ ▷ (r ⊗ K₁)) ▷ (H₂ ⊗ K₂)) ⊗≫
      (((A ⊗ v) ◁ (evK₁ ▷ H₂)) ▷ K₂) ⊗≫
      ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
      ((A ⊗ v) ◁ ((β_ D H₂).hom ▷ s) ▷ K₂) ⊗≫
      𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) =
      𝟙 (((u ⊗ H₁) ⊗ (r ⊗ K₁)) ⊗ (H₂ ⊗ K₂)) ⊗≫
      ((evH₁ ▷ (r ⊗ K₁)) ▷ (H₂ ⊗ K₂)) ⊗≫
      (((A ⊗ v) ◁ ((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫ ((β_ r H₂).hom ▷ K₁) ≫
        (α_ H₂ r K₁).hom ≫ (H₂ ◁ evK₁))) ▷ K₂) ⊗≫
      𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) := by
    rw [hnatK₁]; monoidal
  have h2 :
      𝟙 ((u ⊗ H₁) ⊗ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
      (evH₁ ▷ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
      ((A ⊗ v) ◁ (((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫
        ((β_ r H₂).hom ▷ K₁) ≫ (α_ H₂ r K₁).hom) ▷ K₂)) ⊗≫
      𝟙 ((A ⊗ v) ⊗ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) =
      𝟙 ((u ⊗ H₁) ⊗ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
      ((u ⊗ H₁) ◁ (((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫
        ((β_ r H₂).hom ▷ K₁) ≫ (α_ H₂ r K₁).hom) ▷ K₂)) ⊗≫
      (evH₁ ▷ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) ⊗≫
      𝟙 ((A ⊗ v) ⊗ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) := by
    calc _ = 𝟙 ((u ⊗ H₁) ⊗ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
            ((evH₁ ▷ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ≫
              ((A ⊗ v) ◁ (((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫
                ((β_ r H₂).hom ▷ K₁) ≫ (α_ H₂ r K₁).hom) ▷ K₂))) ⊗≫
            𝟙 ((A ⊗ v) ⊗ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) := by monoidal
      _ = 𝟙 ((u ⊗ H₁) ⊗ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
            (((u ⊗ H₁) ◁ (((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫
                ((β_ r H₂).hom ▷ K₁) ≫ (α_ H₂ r K₁).hom) ▷ K₂)) ≫
              (evH₁ ▷ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂))) ⊗≫
            𝟙 ((A ⊗ v) ⊗ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) := by rw [← whisker_exchange]
      _ = _ := by monoidal
  have h3 :
      𝟙 (((u ⊗ (r ⊗ H₁)) ⊗ (K₁ ⊗ H₂)) ⊗ K₂) ⊗≫
      (((u ◁ (β_ r H₁).hom) ▷ (K₁ ⊗ H₂)) ▷ K₂) ⊗≫
      (((u ⊗ (H₁ ⊗ r)) ◁ (β_ K₁ H₂).hom) ▷ K₂) ⊗≫
      𝟙 (((u ⊗ (H₁ ⊗ r)) ⊗ (H₂ ⊗ K₁)) ⊗ K₂) =
      𝟙 (((u ⊗ (r ⊗ H₁)) ⊗ (K₁ ⊗ H₂)) ⊗ K₂) ⊗≫
      (((u ⊗ (r ⊗ H₁)) ◁ (β_ K₁ H₂).hom) ▷ K₂) ⊗≫
      (((u ◁ (β_ r H₁).hom) ▷ (H₂ ⊗ K₁)) ▷ K₂) ⊗≫
      𝟙 (((u ⊗ (H₁ ⊗ r)) ⊗ (H₂ ⊗ K₁)) ⊗ K₂) := by
    calc _ = 𝟙 (((u ⊗ (r ⊗ H₁)) ⊗ (K₁ ⊗ H₂)) ⊗ K₂) ⊗≫
            ((((u ◁ (β_ r H₁).hom) ▷ (K₁ ⊗ H₂)) ≫
              ((u ⊗ (H₁ ⊗ r)) ◁ (β_ K₁ H₂).hom)) ▷ K₂) ⊗≫
            𝟙 (((u ⊗ (H₁ ⊗ r)) ⊗ (H₂ ⊗ K₁)) ⊗ K₂) := by monoidal
      _ = 𝟙 (((u ⊗ (r ⊗ H₁)) ⊗ (K₁ ⊗ H₂)) ⊗ K₂) ⊗≫
            ((((u ⊗ (r ⊗ H₁)) ◁ (β_ K₁ H₂).hom) ≫
              ((u ◁ (β_ r H₁).hom) ▷ (H₂ ⊗ K₁))) ▷ K₂) ⊗≫
            𝟙 (((u ⊗ (H₁ ⊗ r)) ⊗ (H₂ ⊗ K₁)) ⊗ K₂) := by rw [← whisker_exchange]
      _ = _ := by monoidal
  calc _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
          (𝟙 (((u ⊗ H₁) ⊗ (r ⊗ K₁)) ⊗ (H₂ ⊗ K₂)) ⊗≫
            ((evH₁ ▷ (r ⊗ K₁)) ▷ (H₂ ⊗ K₂)) ⊗≫
            (((A ⊗ v) ◁ (evK₁ ▷ H₂)) ▷ K₂) ⊗≫
            ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
            ((A ⊗ v) ◁ ((β_ D H₂).hom ▷ s) ▷ K₂) ⊗≫
            𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂))) := by
        rw [tensorHom_def evH₁ evK₁]; monoidal
    _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
          (𝟙 ((u ⊗ H₁) ⊗ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
            (evH₁ ▷ ((r ⊗ (K₁ ⊗ H₂)) ⊗ K₂)) ⊗≫
            ((A ⊗ v) ◁ (((r ◁ (β_ K₁ H₂).hom) ≫ (α_ r H₂ K₁).inv ≫
              ((β_ r H₂).hom ▷ K₁) ≫ (α_ H₂ r K₁).hom) ▷ K₂)) ⊗≫
            𝟙 ((A ⊗ v) ⊗ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂))) ⊗≫
          (((A ⊗ v) ⊗ H₂) ◁ (evK₁ ▷ K₂)) ⊗≫
          𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) := by rw [h1]; monoidal
    _ = 𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
          (𝟙 (((u ⊗ (r ⊗ H₁)) ⊗ (K₁ ⊗ H₂)) ⊗ K₂) ⊗≫
            (((u ◁ (β_ r H₁).hom) ▷ (K₁ ⊗ H₂)) ▷ K₂) ⊗≫
            (((u ⊗ (H₁ ⊗ r)) ◁ (β_ K₁ H₂).hom) ▷ K₂) ⊗≫
            𝟙 (((u ⊗ (H₁ ⊗ r)) ⊗ (H₂ ⊗ K₁)) ⊗ K₂)) ⊗≫
          ((u ⊗ H₁) ◁ ((β_ r H₂).hom ▷ K₁) ▷ K₂) ⊗≫
          (evH₁ ▷ ((H₂ ⊗ (r ⊗ K₁)) ⊗ K₂)) ⊗≫
          (((A ⊗ v) ⊗ H₂) ◁ (evK₁ ▷ K₂)) ⊗≫
          𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂)) := by rw [h2]; monoidal
    _ = _ := by rw [h3, hbr_r]; monoidal

omit [VMonoidalCategory V C] in
private lemma completionVTensorHom_comp_step2_right (a b c d e f : C) (w s t : V) :
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let K₂ := (ihom s).obj (E ⊗ t)
    let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
    𝟙 ((A ⊗ (B ⊗ w)) ⊗ (D ⊗ (s ⊗ K₂))) ⊗≫
    ((A ⊗ B) ◁ ((β_ D w).inv ▷ (s ⊗ K₂))) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
    ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
    𝟙 (((a ⟶[V] c) ⊗ (d ⟶[V] f)) ⊗ (w ⊗ t)) =
    𝟙 ((A ⊗ (B ⊗ w)) ⊗ (D ⊗ (s ⊗ K₂))) ⊗≫
    ((A ⊗ (B ⊗ w)) ◁ (D ◁ evK₂)) ⊗≫
    ((eComp V a b c ▷ w) ⊗ₘ (eComp V d e f ▷ t)) ⊗≫
    ((a ⟶[V] c) ◁ (β_ (d ⟶[V] f) w).inv ▷ t) ⊗≫
    𝟙 (((a ⟶[V] c) ⊗ (d ⟶[V] f)) ⊗ (w ⊗ t)) := by
  dsimp only
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let K₂ := (ihom s).obj (E ⊗ t)
  let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
  have hbr_comp :
      ((eComp V a b c ▷ w) ⊗ₘ (eComp V d e f ▷ t)) ≫
        (α_ (a ⟶[V] c) w ((d ⟶[V] f) ⊗ t)).hom ≫
        ((a ⟶[V] c) ◁ ((α_ w (d ⟶[V] f) t).inv ≫ ((β_ (d ⟶[V] f) w).inv ▷ t) ≫
          (α_ (d ⟶[V] f) w t).hom)) ≫
        (α_ (a ⟶[V] c) (d ⟶[V] f) (w ⊗ t)).inv =
      (α_ (A ⊗ B) w ((D ⊗ E) ⊗ t)).hom ≫
        ((A ⊗ B) ◁ ((α_ w (D ⊗ E) t).inv ≫ ((β_ (D ⊗ E) w).inv ▷ t) ≫
          (α_ (D ⊗ E) w t).hom)) ≫
        (α_ (A ⊗ B) (D ⊗ E) (w ⊗ t)).inv ≫
        ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) := by
    have hbn : (w ◁ eComp V d e f) ≫ (β_ (d ⟶[V] f) w).inv =
        (β_ (D ⊗ E) w).inv ≫ (eComp V d e f ▷ w) := by
      rw [Iso.comp_inv_eq, Category.assoc, ← tensorHom_id, braiding_naturality,
        id_tensorHom, Iso.inv_hom_id_assoc]
    have hmid : (w ◁ (eComp V d e f ▷ t)) ≫ (α_ w (d ⟶[V] f) t).inv ≫
          ((β_ (d ⟶[V] f) w).inv ▷ t) ≫ (α_ (d ⟶[V] f) w t).hom =
        ((α_ w (D ⊗ E) t).inv ≫ ((β_ (D ⊗ E) w).inv ▷ t) ≫ (α_ (D ⊗ E) w t).hom) ≫
          (eComp V d e f ▷ (w ⊗ t)) := by
      simp only [Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hbn,
        comp_whiskerRight_assoc, associator_naturality_left]
    rw [← tensorHom_id (eComp V a b c), associator_naturality_assoc, ← id_tensorHom (a ⟶[V] c),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, id_tensorHom, hmid,
      ← Category.id_comp (eComp V a b c), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      Category.id_comp, ← tensorHom_id (eComp V d e f), associator_inv_naturality, tensorHom_id]
  have hbr_DE : (β_ (D ⊗ E) w).inv =
      (α_ w D E).inv ≫ ((β_ D w).inv ▷ E) ≫ (α_ D w E).hom ≫
      (D ◁ (β_ E w).inv) ≫ (α_ D E w).inv := by
    have h : (β_ (D ⊗ E) w).hom ≫
        ((α_ w D E).inv ≫ ((β_ D w).inv ▷ E) ≫ (α_ D w E).hom ≫
          (D ◁ (β_ E w).inv) ≫ (α_ D E w).inv) = 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← Category.comp_id (β_ (D ⊗ E) w).inv, ← h, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hcomm :
      𝟙 (((A ⊗ B) ⊗ (w ⊗ D)) ⊗ (s ⊗ K₂)) ⊗≫
      (((A ⊗ B) ◁ (β_ D w).inv) ▷ (s ⊗ K₂)) ⊗≫
      (((A ⊗ B) ⊗ (D ⊗ w)) ◁ evK₂) ⊗≫
      𝟙 (((A ⊗ B) ⊗ (D ⊗ w)) ⊗ (E ⊗ t)) =
      𝟙 (((A ⊗ B) ⊗ (w ⊗ D)) ⊗ (s ⊗ K₂)) ⊗≫
      (((A ⊗ B) ⊗ (w ⊗ D)) ◁ evK₂) ⊗≫
      (((A ⊗ B) ◁ (β_ D w).inv) ▷ (E ⊗ t)) ⊗≫
      𝟙 (((A ⊗ B) ⊗ (D ⊗ w)) ⊗ (E ⊗ t)) := by
    calc _ = 𝟙 (((A ⊗ B) ⊗ (w ⊗ D)) ⊗ (s ⊗ K₂)) ⊗≫
            ((((A ⊗ B) ◁ (β_ D w).inv) ▷ (s ⊗ K₂)) ≫
              (((A ⊗ B) ⊗ (D ⊗ w)) ◁ evK₂)) ⊗≫
            𝟙 (((A ⊗ B) ⊗ (D ⊗ w)) ⊗ (E ⊗ t)) := by monoidal
      _ = 𝟙 (((A ⊗ B) ⊗ (w ⊗ D)) ⊗ (s ⊗ K₂)) ⊗≫
            ((((A ⊗ B) ⊗ (w ⊗ D)) ◁ evK₂) ≫
              (((A ⊗ B) ◁ (β_ D w).inv) ▷ (E ⊗ t))) ⊗≫
            𝟙 (((A ⊗ B) ⊗ (D ⊗ w)) ⊗ (E ⊗ t)) := by rw [← whisker_exchange]
      _ = _ := by monoidal
  calc _ = 𝟙 ((A ⊗ (B ⊗ w)) ⊗ (D ⊗ (s ⊗ K₂))) ⊗≫
          (𝟙 (((A ⊗ B) ⊗ (w ⊗ D)) ⊗ (s ⊗ K₂)) ⊗≫
            (((A ⊗ B) ◁ (β_ D w).inv) ▷ (s ⊗ K₂)) ⊗≫
            (((A ⊗ B) ⊗ (D ⊗ w)) ◁ evK₂) ⊗≫
            𝟙 (((A ⊗ B) ⊗ (D ⊗ w)) ⊗ (E ⊗ t))) ⊗≫
          ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
          ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
          𝟙 (((a ⟶[V] c) ⊗ (d ⟶[V] f)) ⊗ (w ⊗ t)) := by monoidal
    _ = 𝟙 ((A ⊗ (B ⊗ w)) ⊗ (D ⊗ (s ⊗ K₂))) ⊗≫
          ((A ⊗ (B ⊗ w)) ◁ (D ◁ evK₂)) ⊗≫
          ((α_ (A ⊗ B) w ((D ⊗ E) ⊗ t)).hom ≫
            ((A ⊗ B) ◁ ((α_ w (D ⊗ E) t).inv ≫ ((β_ (D ⊗ E) w).inv ▷ t) ≫
              (α_ (D ⊗ E) w t).hom)) ≫
            (α_ (A ⊗ B) (D ⊗ E) (w ⊗ t)).inv ≫
            ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t))) ⊗≫
          𝟙 (((a ⟶[V] c) ⊗ (d ⟶[V] f)) ⊗ (w ⊗ t)) := by rw [hcomm, hbr_DE]; monoidal
    _ = _ := by rw [← hbr_comp]; monoidal

private lemma completionVTensorHom_comp_step2 (a b c d e f : C) (u v w r s t : V) :
    let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
    let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
    let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
    let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
    let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
    let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
    let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
    let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
    ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
    ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
    (A ◁ ((α_ v D H₂).hom ≫ (v ◁ (β_ D H₂).hom) ≫ (α_ v H₂ D).inv ≫
      (evH₂ ▷ D) ≫ (α_ B w D).hom ≫ (B ◁ (β_ D w).inv) ≫ (α_ B D w).inv)) ▷ (s ⊗ K₂) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
    ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
    ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
    (T₃ ▷ (w ⊗ t)) =
    𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
    ((u ⊗ r) ◁ (H₁ ◁ (β_ K₁ H₂).hom ▷ K₂)) ⊗≫
    (u ◁ (β_ r (H₁ ⊗ H₂)).hom) ▷ (K₁ ⊗ K₂) ⊗≫
    ((evH₁ ▷ H₂) ▷ (r ⊗ (K₁ ⊗ K₂))) ⊗≫
    ((A ◁ evH₂) ⊗ₘ (evK₁ ▷ K₂)) ⊗≫
    ((A ⊗ (B ⊗ w)) ◁ (D ◁ evK₂)) ⊗≫
    ((eComp V a b c ▷ w) ⊗ₘ (eComp V d e f ▷ t)) ⊗≫
    ((a ⟶[V] c) ◁ (β_ (d ⟶[V] f) w).inv ▷ t) ⊗≫
    (T₃ ▷ (w ⊗ t)) := by
  dsimp only
  let A := a ⟶[V] b; let B := b ⟶[V] c; let D := d ⟶[V] e; let E := e ⟶[V] f
  let H₁ := (ihom u).obj (A ⊗ v); let H₂ := (ihom v).obj (B ⊗ w)
  let K₁ := (ihom r).obj (D ⊗ s); let K₂ := (ihom s).obj (E ⊗ t)
  let evH₁ : u ⊗ H₁ ⟶ A ⊗ v := (ihom.ev u).app (A ⊗ v)
  let evH₂ : v ⊗ H₂ ⟶ B ⊗ w := (ihom.ev v).app (B ⊗ w)
  let evK₁ : r ⊗ K₁ ⟶ D ⊗ s := (ihom.ev r).app (D ⊗ s)
  let evK₂ : s ⊗ K₂ ⟶ E ⊗ t := (ihom.ev s).app (E ⊗ t)
  let T₃ := VMonoidalCategory.vTensorHom (V := V) a c d f
  calc _ = (𝟙 ((u ⊗ r) ⊗ ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ K₂))) ⊗≫
            (u ◁ (β_ r H₁).hom) ▷ K₁ ▷ (H₂ ⊗ K₂) ⊗≫
            ((evH₁ ⊗ₘ evK₁) ▷ (H₂ ⊗ K₂)) ⊗≫
            ((A ⊗ v) ◁ (D ◁ (β_ s H₂).hom) ▷ K₂) ⊗≫
            ((A ⊗ v) ◁ ((β_ D H₂).hom ▷ s) ▷ K₂) ⊗≫
            𝟙 (((A ⊗ v) ⊗ H₂) ⊗ ((D ⊗ s) ⊗ K₂))) ⊗≫
          ((A ◁ evH₂) ▷ ((D ⊗ s) ⊗ K₂)) ⊗≫
          (𝟙 ((A ⊗ (B ⊗ w)) ⊗ (D ⊗ (s ⊗ K₂))) ⊗≫
            ((A ⊗ B) ◁ ((β_ D w).inv ▷ (s ⊗ K₂))) ⊗≫
            ((A ⊗ (B ⊗ D)) ◁ (w ◁ evK₂)) ⊗≫
            ((A ⊗ (B ⊗ D)) ◁ ((β_ E w).inv ▷ t)) ⊗≫
            ((eComp V a b c ⊗ₘ eComp V d e f) ▷ (w ⊗ t)) ⊗≫
            𝟙 (((a ⟶[V] c) ⊗ (d ⟶[V] f)) ⊗ (w ⊗ t))) ⊗≫
          (T₃ ▷ (w ⊗ t)) := by monoidal
    _ = _ := by
        rw [completionVTensorHom_comp_step2_left a b c d e f u v w r s t,
          completionVTensorHom_comp_step2_right a b c d e f w s t,
          tensorHom_def' (A ◁ evH₂) (evK₁ ▷ K₂)]
        monoidal

/-- Braided interchange law for `completionVTensorHom` (Definition 8.1). -/
lemma completionVTensorHom_comp (x₁ x₂ x₃ y₁ y₂ y₃ : Completion V C) :
    (completionVTensorHom x₁ x₂ y₁ y₂ ⊗ₘ completionVTensorHom x₂ x₃ y₂ y₃) ≫
      eComp V (Completion.mk (VMonoidalCategory.vTensorObj V x₁.obj y₁.obj) (x₁.act ⊗ y₁.act))
        (Completion.mk (VMonoidalCategory.vTensorObj V x₂.obj y₂.obj) (x₂.act ⊗ y₂.act))
        (Completion.mk (VMonoidalCategory.vTensorObj V x₃.obj y₃.obj) (x₃.act ⊗ y₃.act)) =
    (α_ (x₁ ⟶[V] x₂) (y₁ ⟶[V] y₂) ((x₂ ⟶[V] x₃) ⊗ (y₂ ⟶[V] y₃))).hom ≫
      ((x₁ ⟶[V] x₂) ◁ ((α_ (y₁ ⟶[V] y₂) (x₂ ⟶[V] x₃) (y₂ ⟶[V] y₃)).inv ≫
        ((β_ (y₁ ⟶[V] y₂) (x₂ ⟶[V] x₃)).hom ▷ (y₂ ⟶[V] y₃)) ≫
        (α_ (x₂ ⟶[V] x₃) (y₁ ⟶[V] y₂) (y₂ ⟶[V] y₃)).hom)) ≫
      (α_ (x₁ ⟶[V] x₂) (x₂ ⟶[V] x₃) ((y₁ ⟶[V] y₂) ⊗ (y₂ ⟶[V] y₃))).inv ≫
      (eComp V x₁ x₂ x₃ ⊗ₘ eComp V y₁ y₂ y₃) ≫ completionVTensorHom x₁ x₃ y₁ y₃ := by
  apply uncurry_injective (A := x₁.act ⊗ y₁.act)
  refine (completionVTensorHom_comp_lhs x₁ x₂ x₃ y₁ y₂ y₃).trans
    (Eq.trans ?_ (completionVTensorHom_comp_rhs x₁ x₂ x₃ y₁ y₂ y₃).symm)
  rw [VMonoidalCategory.vTensorHom_comp]
  exact (completionVTensorHom_comp_step1 x₁.obj x₂.obj x₃.obj y₁.obj y₂.obj y₃.obj
    x₁.act x₂.act x₃.act y₁.act y₂.act y₃.act).trans <| by
      rw [completionVTensorHom_comp_natH2 x₂.obj x₃.obj y₁.obj y₂.obj x₂.act x₃.act]
      exact completionVTensorHom_comp_step2 x₁.obj x₂.obj x₃.obj y₁.obj y₂.obj y₃.obj
        x₁.act x₂.act x₃.act y₁.act y₂.act y₃.act

end CompletionVMonoidalDef

end

end Papers.arxiv_1809_09782
