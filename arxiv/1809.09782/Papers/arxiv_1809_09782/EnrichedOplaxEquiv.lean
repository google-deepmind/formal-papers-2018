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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Enriched.Basic
public import Papers.arxiv_1809_09782.OplaxModule
public import Papers.arxiv_1809_09782.EnrichedBasics

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Section 3: Equivalence between `V`-categories and oplax right `V`-modules

This file formalizes Section 3 of Morrison–Penneys–Plavnik (arXiv:1809.09782):
- Section 3.1: From an oplax tensored `V`-category `C` to a strongly unital oplax right
  `V`-module `C^V` (`oplaxRightModuleOfAdj`), including Lemma 3.2 (`oplaxUnit_inv_eq_eta`,
  `oplaxRightModuleOfAdj_isStronglyUnital`), Lemma 3.3 (`oplaxAssoc_unit_inverses`), and
  independence of the choice of left adjoints (`oplaxRightModuleOfAdjEquiv`).
- Section 3.2: From an oplax right `V`-module `M` with right adjoints (`HasRightAdjoints`) to a
  `V`-category `EnrichedOfOplax V M` (`enrichedOfOplaxRightModule`), including Lemma 3.4,
  functoriality on lax module functors (`enrichedFunctorOfLaxModule`), and independence of the
  choice of right adjoints (`enrichedOfOplaxEquiv`).
- Section 3.3: Both round-trip equivalences (`roundTripOplaxModule`, `roundTripEnriched`),
  together with `vEquivOfOplaxEquiv`.
-/

universe vV uV vM uM vN uN vP uP uC uD

open CategoryTheory CategoryTheory.MonoidalCategory

namespace Papers.arxiv_1809_09782

open OplaxRightModule

public section

/-! ### Helper lemmas for enriched composition and oplax modules -/

section Helpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]

/-- Post-composing the first factor of `eComp` with `f : 1_V ⟶ (b ⟶[V] c)` agrees with
pre-composing the second factor with `f`. -/
@[reassoc]
lemma ePostComp_eComp_eq_ePreComp_eComp (a b c d : C) (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ePostComp (V := V) a f ▷ (c ⟶[V] d) ≫ eComp V a c d =
      (a ⟶[V] b) ◁ ePreComp (V := V) f d ≫ eComp V a b d := by
  simp only [ePostComp, ePreComp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have he : eComp V a b c ▷ (c ⟶[V] d) ≫ eComp V a c d =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom ≫
        (a ⟶[V] b) ◁ eComp V b c d ≫ eComp V a b d := by
    rw [← Iso.inv_comp_eq, e_assoc]
  rw [he]
  have h : (ρ_ (a ⟶[V] b)).inv ▷ (c ⟶[V] d) ≫ ((a ⟶[V] b) ◁ f) ▷ (c ⟶[V] d) ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom =
      (a ⟶[V] b) ◁ (λ_ (c ⟶[V] d)).inv ≫ (a ⟶[V] b) ◁ (f ▷ (c ⟶[V] d)) := by
    rw [associator_naturality_middle]
    have h0 : (ρ_ (a ⟶[V] b)).inv ▷ (c ⟶[V] d) ≫ (α_ (a ⟶[V] b) (𝟙_ V) (c ⟶[V] d)).hom =
        (a ⟶[V] b) ◁ (λ_ (c ⟶[V] d)).inv := by monoidal
    rw [reassoc_of% h0]
  rw [reassoc_of% h]

/-- Moving `ePreComp` on the second tensor factor across `eComp` to `ePostComp` on the first. -/
lemma tensorHom_ePreComp_eComp {X Y : V} (a b c d : C)
    (g : X ⟶ (a ⟶[V] b)) (h : Y ⟶ (c ⟶[V] d)) (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (g ⊗ₘ (h ≫ ePreComp (V := V) f d)) ≫ eComp V a b d =
      ((g ≫ ePostComp (V := V) a f) ⊗ₘ h) ≫ eComp V a c d := by
  rw [← Category.comp_id g, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
    ← ePostComp_eComp_eq_ePreComp_eComp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id]

/-- Combined naturality of `oplaxAssoc` in a tensor product `f ⊗ₘ g` of morphisms in `V`. -/
@[reassoc]
lemma oplaxAssoc_natural_tensor {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
    (m : M) {u₁ u₂ v₁ v₂ : V} (f : u₁ ⟶ u₂) (g : v₁ ⟶ v₂) :
    actWhiskerLeft (V := V) m (f ⊗ₘ g) ≫ oplaxAssoc (V := V) m u₂ v₂ =
      oplaxAssoc (V := V) m u₁ v₁ ≫
        actWhiskerRight (V := V) (actWhiskerLeft (V := V) m f) v₁ ≫
        actWhiskerLeft (V := V) (actObj (V := V) m u₂) g := by
  rw [tensorHom_def, actWhiskerLeft_comp_assoc, oplaxAssoc_natural_right,
    oplaxAssoc_natural_mid_assoc]

end Helpers

/-! ### Section 3.1: `V`-categories to oplax right `V`-modules -/

section VCatToOplaxMod

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C : Type uC} [EnrichedCategory V C]

section AdjHelpers

variable {L : C → (V ⥤ ForgetEnrichment V C)} (adj : ∀ a : C, L a ⊣ repFunctor V C a)

/-- Typed unit `η_{a,v} : v ⟶ (a ⟶[V] (L a).obj v)` of `L a ⊣ repFunctor V C a`. -/
@[expose] def adjUnit (a : C) (v : V) : v ⟶ (a ⟶[V] ForgetEnrichment.to V ((L a).obj v)) :=
  (adj a).unit.app v

/-- Typed inverse mate `(adj a).homEquiv.symm` taking `g : v ⟶ (a ⟶[V] b)` to `(L a).obj v ⟶ b`. -/
@[expose] def adjMateSymm {a : C} {v : V} {b : ForgetEnrichment V C}
    (g : v ⟶ (a ⟶[V] ForgetEnrichment.to V b)) : (L a).obj v ⟶ b := ((adj a).homEquiv v b).symm g

/-- Typed mate `(adj a).homEquiv` taking `h : (L a).obj v ⟶ b` to `v ⟶ (a ⟶[V] b)`. -/
@[expose] def adjMate {a : C} {v : V} {b : ForgetEnrichment V C} (h : (L a).obj v ⟶ b) :
    v ⟶ (a ⟶[V] ForgetEnrichment.to V b) := (adj a).homEquiv v b h

lemma adjMate_eq {a : C} {v : V} {b : ForgetEnrichment V C} (h : (L a).obj v ⟶ b) :
    adjMate adj h = adjUnit adj a v ≫ ePostComp (V := V) a (ForgetEnrichment.homTo V h) := rfl

lemma adjMate_injective {a : C} {v : V} {b : ForgetEnrichment V C}
    {h₁ h₂ : (L a).obj v ⟶ b} (heq : adjMate adj h₁ = adjMate adj h₂) : h₁ = h₂ :=
  ((adj a).homEquiv v b).injective heq

@[simp] lemma adjMate_adjMateSymm {a : C} {v : V} {b : ForgetEnrichment V C}
    (g : v ⟶ (a ⟶[V] ForgetEnrichment.to V b)) : adjMate adj (adjMateSymm adj g) = g :=
  ((adj a).homEquiv v b).apply_symm_apply g

@[simp] lemma adjUnit_ePostComp_adjMateSymm {a : C} {v : V} {b : ForgetEnrichment V C}
    (g : v ⟶ (a ⟶[V] ForgetEnrichment.to V b)) :
    adjUnit adj a v ≫ ePostComp (V := V) a (ForgetEnrichment.homTo V (adjMateSymm adj g)) = g :=
  adjMate_adjMateSymm adj g

@[simp] lemma adjMate_id (a : C) (v : V) :
    adjMate adj (𝟙 ((L a).obj v)) = adjUnit adj a v := by
  rw [adjMate_eq, ForgetEnrichment.homTo_id, ePostComp_eId, Category.comp_id]

lemma adjMate_comp_right {a : C} {v : V} {b c : ForgetEnrichment V C}
    (h : (L a).obj v ⟶ b) (k : b ⟶ c) :
    adjMate adj (h ≫ k) = adjMate adj h ≫ ePostComp (V := V) a (ForgetEnrichment.homTo V k) :=
  (adj a).homEquiv_naturality_right h k

lemma adjMate_comp_left {a : C} {u v : V} {b : ForgetEnrichment V C}
    (g : u ⟶ v) (h : (L a).obj v ⟶ b) : adjMate adj ((L a).map g ≫ h) = g ≫ adjMate adj h :=
  (adj a).homEquiv_naturality_left g h

end AdjHelpers

@[reassoc]
lemma adjUnit_naturality {L : C → (V ⥤ ForgetEnrichment V C)}
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) (a : C) {u v : V} (g : u ⟶ v) :
    adjUnit adj a u ≫ ePostComp (V := V) a (ForgetEnrichment.homTo V ((L a).map g)) =
      g ≫ adjUnit adj a v :=
  ((adj a).unit.naturality g).symm

/-- Section 3.1: Endow `C^V = ForgetEnrichment V C` with a strongly unital oplax right `V`-module
structure from a chosen family of left adjoints `L a ⊣ repFunctor V C a`. -/
@[expose, instance_reducible]
def oplaxRightModuleOfAdj (L : C → (V ⥤ ForgetEnrichment V C))
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) :
    OplaxRightModule V (ForgetEnrichment V C) where
  actObj a v := (L (ForgetEnrichment.to V a)).obj v
  actWhiskerRight {a b} f v :=
    adjMateSymm adj
      (adjUnit adj (ForgetEnrichment.to V b) v ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V f)
          (ForgetEnrichment.to V ((L (ForgetEnrichment.to V b)).obj v)))
  actWhiskerLeft a _ _ g := (L (ForgetEnrichment.to V a)).map g
  id_actWhiskerRight a v := by
    apply adjMate_injective adj
    rw [adjMate_adjMateSymm, adjMate_id, ForgetEnrichment.homTo_id, ePreComp_eId, Category.comp_id]
  comp_actWhiskerRight {a b c} f₁ f₂ v := by
    apply adjMate_injective adj
    rw [adjMate_adjMateSymm, adjMate_comp_right, adjMate_adjMateSymm, Category.assoc,
      ePreComp_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj _),
      Category.assoc, ← ePreComp_comp, ForgetEnrichment.homTo_comp, Category.assoc]
  actWhiskerLeft_id a v := (L (ForgetEnrichment.to V a)).map_id v
  actWhiskerLeft_comp a _ _ _ g₁ g₂ := (L (ForgetEnrichment.to V a)).map_comp g₁ g₂
  act_exchange {a b u v} f g := by
    apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_comp_left, adjMate_adjMateSymm, adjMate_adjMateSymm,
      Category.assoc, ePreComp_ePostComp, adjUnit_naturality_assoc]
  oplaxAssoc a u v :=
    adjMateSymm adj
      ((adjUnit adj (ForgetEnrichment.to V a) u ⊗ₘ
          adjUnit adj (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u)) v) ≫
        eComp V (ForgetEnrichment.to V a)
          (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u))
          (ForgetEnrichment.to V
            ((L (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u))).obj v)))
  oplaxUnit a := adjMateSymm adj (eId V (ForgetEnrichment.to V a))
  oplaxAssoc_natural_left {a b} f u v := by
    apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_comp_right, adjMate_adjMateSymm, adjMate_adjMateSymm]
    rw [Category.assoc, ePreComp_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj _)]
    rw [Category.assoc, eComp_ePreComp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
    rw [Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    rw [tensorHom_ePreComp_eComp, adjUnit_ePostComp_adjMateSymm]
  oplaxAssoc_natural_mid a {u₁ u₂} g v := by
    apply adjMate_injective adj
    rw [adjMate_comp_left, adjMate_comp_right, adjMate_adjMateSymm, adjMate_adjMateSymm]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    rw [tensorHom_ePreComp_eComp, adjUnit_naturality]
  oplaxAssoc_natural_right a u {v₁ v₂} h := by
    apply adjMate_injective adj
    rw [adjMate_comp_left, adjMate_comp_right, adjMate_adjMateSymm, adjMate_adjMateSymm]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_naturality]
  oplaxUnit_natural {a b} f := by
    apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_comp_right, adjMate_adjMateSymm, adjMate_adjMateSymm]
    rw [Category.assoc, ePreComp_ePostComp, reassoc_of% (adjUnit_ePostComp_adjMateSymm adj _)]
    simp only [ePreComp, ePostComp]
    have hcomp_id : (ForgetEnrichment.to V a ⟶[V] ForgetEnrichment.to V b) ◁
          eId V (ForgetEnrichment.to V b) ≫
        eComp V (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) (ForgetEnrichment.to V b) =
        (ρ_ (ForgetEnrichment.to V a ⟶[V] ForgetEnrichment.to V b)).hom := by
      rw [← Category.comp_id (ρ_ _).hom, ← Iso.inv_comp_eq, e_comp_id]
    have hid_comp : eId V (ForgetEnrichment.to V a) ▷
          (ForgetEnrichment.to V a ⟶[V] ForgetEnrichment.to V b) ≫
        eComp V (ForgetEnrichment.to V a) (ForgetEnrichment.to V a) (ForgetEnrichment.to V b) =
        (λ_ (ForgetEnrichment.to V a ⟶[V] ForgetEnrichment.to V b)).hom := by
      rw [← Category.comp_id (λ_ _).hom, ← Iso.inv_comp_eq, e_id_comp]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, hcomp_id, rightUnitor_naturality]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hid_comp, leftUnitor_naturality]
    have hlr : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
    rw [hlr, Iso.inv_hom_id_assoc, ← hlr, Iso.inv_hom_id_assoc]
  oplax_associativity a u v w := by
    apply adjMate_injective adj
    rw [adjMate_comp_left, adjMate_comp_right, adjMate_comp_right, adjMate_adjMateSymm,
      adjMate_adjMateSymm]
    rw [Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    rw [Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    let a' := ForgetEnrichment.to V a
    let au := (L a').obj u
    let au_v := (L (ForgetEnrichment.to V au)).obj v
    let au_v_w := (L (ForgetEnrichment.to V au_v)).obj w
    have hR_step : (adjUnit adj a' (u ⊗ v) ⊗ₘ adjUnit adj (ForgetEnrichment.to V au_v) w ≫
            ePreComp (V := V) (ForgetEnrichment.homTo V (adjMateSymm adj
              ((adjUnit adj a' u ⊗ₘ adjUnit adj (ForgetEnrichment.to V au) v) ≫
                eComp V a' (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v))))
              (ForgetEnrichment.to V au_v_w)) ≫
          eComp V a' (ForgetEnrichment.to V ((L a').obj (u ⊗ v))) (ForgetEnrichment.to V au_v_w) =
        (((adjUnit adj a' u ⊗ₘ adjUnit adj (ForgetEnrichment.to V au) v) ≫
            eComp V a' (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v)) ⊗ₘ
          adjUnit adj (ForgetEnrichment.to V au_v) w) ≫
          eComp V a' (ForgetEnrichment.to V au_v) (ForgetEnrichment.to V au_v_w) := by
      rw [tensorHom_ePreComp_eComp, adjUnit_ePostComp_adjMateSymm]
    change (α_ u v w).hom ≫ -- unfold adjunction mate/unit
        (adjUnit adj a' u ⊗ₘ
          (adjUnit adj (ForgetEnrichment.to V au) v ⊗ₘ adjUnit adj (ForgetEnrichment.to V au_v) w) ≫
            eComp V (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v)
              (ForgetEnrichment.to V au_v_w)) ≫
        eComp V a' (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v_w) = _
    rw [hR_step]
    have hR_eq : ((adjUnit adj a' u ⊗ₘ adjUnit adj (ForgetEnrichment.to V au) v) ≫
            eComp V a' (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v) ⊗ₘ
          adjUnit adj (ForgetEnrichment.to V au_v) w) =
        ((adjUnit adj a' u ⊗ₘ adjUnit adj (ForgetEnrichment.to V au) v) ⊗ₘ
            adjUnit adj (ForgetEnrichment.to V au_v) w) ≫
          eComp V a' (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v) ▷ _ := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hL_eq : (adjUnit adj a' u ⊗ₘ
          (adjUnit adj (ForgetEnrichment.to V au) v ⊗ₘ
            adjUnit adj (ForgetEnrichment.to V au_v) w) ≫
          eComp V (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v)
            (ForgetEnrichment.to V au_v_w)) =
        (adjUnit adj a' u ⊗ₘ
          (adjUnit adj (ForgetEnrichment.to V au) v ⊗ₘ
            adjUnit adj (ForgetEnrichment.to V au_v) w)) ≫
          _ ◁ eComp V (ForgetEnrichment.to V au) (ForgetEnrichment.to V au_v)
            (ForgetEnrichment.to V au_v_w) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hL_eq, hR_eq, Category.assoc, Category.assoc, ← associator_naturality_assoc]
    congr 1
    rw [← Iso.eq_inv_comp, e_assoc]
  oplax_left_unitality a v := by
    apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_adjMateSymm]
    have hR : adjMate adj ((L (ForgetEnrichment.to V a)).map (λ_ v).hom) =
        (λ_ v).hom ≫ adjUnit adj (ForgetEnrichment.to V a) v := by
      rw [← Category.comp_id ((L _).map _), adjMate_comp_left, adjMate_id]
    rw [hR, Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    rw [tensorHom_ePreComp_eComp, adjUnit_ePostComp_adjMateSymm, tensorHom_def', Category.assoc]
    have hid_comp : eId V (ForgetEnrichment.to V a) ▷
          (ForgetEnrichment.to V a ⟶[V]
            ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj v)) ≫
        eComp V (ForgetEnrichment.to V a) (ForgetEnrichment.to V a)
          (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj v)) =
        (λ_ (ForgetEnrichment.to V a ⟶[V]
          ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj v))).hom := by
      rw [← Category.comp_id (λ_ _).hom, ← Iso.inv_comp_eq, e_id_comp]
    rw [hid_comp, leftUnitor_naturality]
  oplax_right_unitality a u := by
    apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_adjMateSymm]
    have hR : adjMate adj ((L (ForgetEnrichment.to V a)).map (ρ_ u).hom) =
        (ρ_ u).hom ≫ adjUnit adj (ForgetEnrichment.to V a) u := by
      rw [← Category.comp_id ((L _).map _), adjMate_comp_left, adjMate_id]
    rw [hR, Category.assoc, eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, adjUnit_ePostComp_adjMateSymm]
    rw [tensorHom_def, Category.assoc]
    have hcomp_id : (ForgetEnrichment.to V a ⟶[V]
          ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u)) ◁
          eId V (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u)) ≫
        eComp V (ForgetEnrichment.to V a)
          (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u))
          (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u)) =
        (ρ_ (ForgetEnrichment.to V a ⟶[V]
          ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj u))).hom := by
      rw [← Category.comp_id (ρ_ _).hom, ← Iso.inv_comp_eq, e_comp_id]
    rw [hcomp_id, rightUnitor_naturality]

/-- Typed morphism `η_{a, 1_V} : a ⟶ (L a).obj 1_V` in `ForgetEnrichment V C` (the inverse of
`ρ_a` in Lemma 3.2). -/
@[expose]
def oplaxUnitInv {L : C → (V ⥤ ForgetEnrichment V C)}
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) (a : ForgetEnrichment V C) :
    a ⟶ (L (ForgetEnrichment.to V a)).obj (𝟙_ V) :=
  @ForgetEnrichment.homOf C V _ _ _ (ForgetEnrichment.to V a)
    (ForgetEnrichment.to V ((L (ForgetEnrichment.to V a)).obj (𝟙_ V)))
    (adjUnit adj (ForgetEnrichment.to V a) (𝟙_ V))

/-- Lemma 3.2 (`lem:StrictlyUnital`): In `oplaxRightModuleOfAdj L adj`, the morphism
`ρ_a : a ◁ 1_V ⟶ a` is an isomorphism with explicit inverse `η_{a, 1_V}`. -/
lemma oplaxUnit_isIso_with_inv_eta (L : C → (V ⥤ ForgetEnrichment V C))
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) (a : ForgetEnrichment V C) :
    @oplaxUnit V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a ≫
        oplaxUnitInv adj a = 𝟙 ((L (ForgetEnrichment.to V a)).obj (𝟙_ V)) ∧
      oplaxUnitInv adj a ≫
        @oplaxUnit V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a = 𝟙 a := by
  let a' := ForgetEnrichment.to V a
  constructor
  · apply adjMate_injective adj
    rw [adjMate_comp_right, adjMate_id]
    change adjMate adj (adjMateSymm adj (eId V a')) ≫ -- unfold adjunction mate/unit
        ePostComp (V := V) a' (adjUnit adj a' (𝟙_ V)) = adjUnit adj a' (𝟙_ V)
    rw [adjMate_adjMateSymm]
    simp only [ePostComp]
    have hid_comp : eId V a' ▷ (a' ⟶[V] ForgetEnrichment.to V ((L a').obj (𝟙_ V))) ≫
        eComp V a' a' (ForgetEnrichment.to V ((L a').obj (𝟙_ V))) =
        (λ_ (a' ⟶[V] ForgetEnrichment.to V ((L a').obj (𝟙_ V)))).hom := by
      rw [← Category.comp_id (λ_ _).hom, ← Iso.inv_comp_eq, e_id_comp]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hid_comp, leftUnitor_naturality]
    have hlr : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
    rw [hlr, Iso.inv_hom_id_assoc]
  · apply forgetEnrichment_hom_ext (V := V)
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id]
    change ((λ_ (𝟙_ V)).inv ≫ (adjUnit adj a' (𝟙_ V) ⊗ₘ -- unfold adjunction mate/unit
        ForgetEnrichment.homTo V (adjMateSymm adj (eId V a')))) ≫
        eComp V a' (ForgetEnrichment.to V ((L a').obj (𝟙_ V))) a' = eId V a'
    rw [Category.assoc, tensorHom_def, Category.assoc]
    have hlr : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
    rw [hlr, ← rightUnitor_inv_naturality_assoc]
    exact adjUnit_ePostComp_adjMateSymm adj (eId V a')

/-- Lemma 3.2 (`lem:StrictlyUnital`): `oplaxRightModuleOfAdj L adj` is strongly unital. -/
lemma oplaxRightModuleOfAdj_isStronglyUnital (L : C → (V ⥤ ForgetEnrichment V C))
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) :
    @OplaxRightModule.IsStronglyUnital V _ _ (ForgetEnrichment V C) _
      (oplaxRightModuleOfAdj L adj) := by
  refine @OplaxRightModule.IsStronglyUnital.mk V _ _ (ForgetEnrichment V C) _
    (oplaxRightModuleOfAdj L adj) (fun a => ?_)
  obtain ⟨h1, h2⟩ := oplaxUnit_isIso_with_inv_eta L adj a
  exact ⟨⟨oplaxUnitInv adj a, h1, h2⟩⟩

/-- Lemma 3.2: Explicit formula for `inv (oplaxUnit a)` in `oplaxRightModuleOfAdj L adj`. -/
lemma oplaxUnit_inv_eq_eta (L : C → (V ⥤ ForgetEnrichment V C))
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) (a : ForgetEnrichment V C) :
    haveI : IsIso (@oplaxUnit V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a) :=
      (oplaxRightModuleOfAdj_isStronglyUnital L adj).isIso_oplaxUnit a
    inv (@oplaxUnit V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a) =
      oplaxUnitInv adj a := by
  have : IsIso (@oplaxUnit V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a) :=
    (oplaxRightModuleOfAdj_isStronglyUnital L adj).isIso_oplaxUnit a
  obtain ⟨_, h2⟩ := oplaxUnit_isIso_with_inv_eta L adj a
  exact (IsIso.eq_inv_of_inv_hom_id h2).symm

/-- Lemma 3.3 (`lem:AlphaInvertibleWhenOneArgumentIs1`): In `oplaxRightModuleOfAdj L adj`,
both `α_{c, u, 1_V}` and `α_{c, 1_V, u}` are isomorphisms. -/
lemma oplaxAssoc_unit_inverses (L : C → (V ⥤ ForgetEnrichment V C))
    (adj : ∀ a : C, L a ⊣ repFunctor V C a) (c : ForgetEnrichment V C) (u : V) :
    let _ := oplaxRightModuleOfAdj L adj
    IsIso (oplaxAssoc (V := V) c u (𝟙_ V)) ∧ IsIso (oplaxAssoc (V := V) c (𝟙_ V) u) := by
  let _ := oplaxRightModuleOfAdj L adj
  have := oplaxRightModuleOfAdj_isStronglyUnital L adj
  exact ⟨inferInstance, inferInstance⟩

/-- The oplax right `V`-module structure on `C^V` is independent of the choice of left adjoints
`L₁, L₂` up to strong `V`-module equivalence (identity functor on `C^V`). -/
noncomputable def oplaxRightModuleOfAdjEquiv
    (L₁ L₂ : C → (V ⥤ ForgetEnrichment V C))
    (adj₁ : ∀ a : C, L₁ a ⊣ repFunctor V C a)
    (adj₂ : ∀ a : C, L₂ a ⊣ repFunctor V C a) :
    @OplaxModuleEquivalence V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₁ adj₁)
      (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₂ adj₂) :=
  let iso : ∀ a : C, L₂ a ≅ L₁ a := fun a => (adj₂ a).leftAdjointUniq (adj₁ a)
  have hhom : ∀ (x : C) (w : V), adjMate adj₂ ((iso x).hom.app w) = adjUnit adj₁ x w := fun x w =>
    Adjunction.homEquiv_leftAdjointUniq_hom_app (adj₂ x) (adj₁ x) w
  have hhom_u : ∀ (x : C) (w : V),
      adjUnit adj₂ x w ≫ ePostComp (V := V) x (ForgetEnrichment.homTo V ((iso x).hom.app w)) =
        adjUnit adj₁ x w := hhom
  let F : @LaxModuleFunctor V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₁ adj₁)
      (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₂ adj₂) :=
    @LaxModuleFunctor.mk V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₁ adj₁)
      (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₂ adj₂)
      (𝟭 (ForgetEnrichment V C))
      (fun m v => (iso (ForgetEnrichment.to V m)).hom.app v)
      (fun {m₁ m₂} f v => by
        apply adjMate_injective adj₂
        rw [adjMate_comp_right, adjMate_comp_right]
        change adjMate adj₂ -- unfold adjunction mate/unit
              (adjMateSymm adj₂ (adjUnit adj₂ (ForgetEnrichment.to V m₂) v ≫
                ePreComp (V := V) (ForgetEnrichment.homTo V f) _)) ≫
            ePostComp (V := V) (ForgetEnrichment.to V m₁)
              (ForgetEnrichment.homTo V ((iso (ForgetEnrichment.to V m₂)).hom.app v)) =
          adjMate adj₂ ((iso (ForgetEnrichment.to V m₁)).hom.app v) ≫
            ePostComp (V := V) (ForgetEnrichment.to V m₁)
              (ForgetEnrichment.homTo V (adjMateSymm adj₁
                (adjUnit adj₁ (ForgetEnrichment.to V m₂) v ≫
                  ePreComp (V := V) (ForgetEnrichment.homTo V f) _)))
        rw [adjMate_adjMateSymm, hhom, adjUnit_ePostComp_adjMateSymm, Category.assoc,
          ePreComp_ePostComp, reassoc_of% (hhom_u (ForgetEnrichment.to V m₂) v)])
      (fun m {v₁ v₂} g => (iso (ForgetEnrichment.to V m)).hom.naturality g)
      (fun m u v => by
        let m' := ForgetEnrichment.to V m
        let mu₁ := (L₁ m').obj u
        let mu₂ := (L₂ m').obj u
        apply adjMate_injective adj₂
        rw [← Category.assoc, adjMate_comp_right, adjMate_comp_right, adjMate_comp_right,
          Category.assoc]
        change adjMate adj₂ ((iso m').hom.app (u ⊗ v)) ≫ -- unfold adjunction mate/unit
            ePostComp (V := V) m' (ForgetEnrichment.homTo V
              (adjMateSymm adj₁ ((adjUnit adj₁ m' u ⊗ₘ
                adjUnit adj₁ (ForgetEnrichment.to V mu₁) v) ≫
                eComp V m' (ForgetEnrichment.to V mu₁) _))) =
          adjMate adj₂ (adjMateSymm adj₂ ((adjUnit adj₂ m' u ⊗ₘ
              adjUnit adj₂ (ForgetEnrichment.to V mu₂) v) ≫
              eComp V m' (ForgetEnrichment.to V mu₂) _)) ≫
            ePostComp (V := V) m' (ForgetEnrichment.homTo V (adjMateSymm adj₂
              (adjUnit adj₂ (ForgetEnrichment.to V mu₁) v ≫
                ePreComp (V := V) (ForgetEnrichment.homTo V ((iso m').hom.app u)) _))) ≫
            ePostComp (V := V) m' (ForgetEnrichment.homTo V
              ((iso (ForgetEnrichment.to V mu₁)).hom.app v))
        rw [hhom, adjUnit_ePostComp_adjMateSymm, adjMate_adjMateSymm]
        rw [Category.assoc, eComp_ePostComp_assoc, eComp_ePostComp,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rw [reassoc_of% (adjUnit_ePostComp_adjMateSymm adj₂ _), Category.assoc,
          ePreComp_ePostComp, reassoc_of% (hhom_u (ForgetEnrichment.to V mu₁) v)]
        rw [tensorHom_ePreComp_eComp, hhom_u])
      (fun m => by
        let m' := ForgetEnrichment.to V m
        apply adjMate_injective adj₂
        rw [adjMate_comp_right]
        change adjMate adj₂ ((iso m').hom.app (𝟙_ V)) ≫ -- unfold adjunction mate/unit
            ePostComp (V := V) m' (ForgetEnrichment.homTo V (adjMateSymm adj₁ (eId V m'))) =
          adjMate adj₂ (adjMateSymm adj₂ (eId V m'))
        rw [hhom, adjUnit_ePostComp_adjMateSymm, adjMate_adjMateSymm])
  @OplaxModuleEquivalence.mk V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₁ adj₁)
    (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L₂ adj₂)
    F
    (fun m v => by
      dsimp only [F]
      infer_instance)
    Functor.isEquivalence_refl

end VCatToOplaxMod

/-! ### Section 3.2: Oplax right `V`-modules to `V`-categories -/

section OplaxModToVCat

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V]

/-- Condition in Section 3.2 / Theorem 1.4: for every object `a : M`, the functor
`a ◁ - : V ⥤ M` admits a right adjoint `R a : M ⥤ V`. -/
@[expose]
def HasRightAdjoints (M : Type uM) [Category.{vM} M] [OplaxRightModule V M] : Prop :=
  ∀ a : M, (actFunctor (V := V) a).IsLeftAdjoint

/-- Type alias carrying the `V`-enriched category structure constructed from an oplax right
`V`-module `M` with right adjoints (Section 3.2). -/
@[expose]
def EnrichedOfOplax (_V : Type uV) (M : Type uM) : Type uM := M

/-- Coercion into `EnrichedOfOplax V M`. -/
@[expose]
def EnrichedOfOplax.of {M : Type uM} (m : M) : EnrichedOfOplax V M := m

/-- Coercion out of `EnrichedOfOplax V M`. -/
@[expose]
def EnrichedOfOplax.to {M : Type uM} (m : EnrichedOfOplax V M) : M := m

omit [Category.{vV} V] [MonoidalCategory V] in
@[simp]
lemma EnrichedOfOplax.to_of {M : Type uM} (m : M) :
    EnrichedOfOplax.to V (EnrichedOfOplax.of V m) = m := rfl

omit [Category.{vV} V] [MonoidalCategory V] in
@[simp]
lemma EnrichedOfOplax.of_to {M : Type uM} (m : EnrichedOfOplax V M) :
    EnrichedOfOplax.of V (EnrichedOfOplax.to V m) = m := rfl

variable {V}
variable {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]

/-- Typed counit `ε_{a,b} : a ◁ (R a).obj b ⟶ b` of `actFunctor (V := V) a ⊣ R a`. -/
@[expose]
def modCounit {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a b : M) :
    actObj (V := V) a ((R a).obj b) ⟶ b :=
  (adj a).counit.app b

/-- Typed mate `(adj a).homEquiv` taking `f : a ◁ v ⟶ b` to `v ⟶ (R a).obj b`. -/
@[expose]
def modMate {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {a b : M} {v : V}
    (f : actObj (V := V) a v ⟶ b) : v ⟶ (R a).obj b :=
  (adj a).homEquiv v b f

/-- Typed inverse mate `(adj a).homEquiv.symm` taking `g : v ⟶ (R a).obj b` to `a ◁ v ⟶ b`. -/
@[expose]
def modMateSymm {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {a b : M} {v : V}
    (g : v ⟶ (R a).obj b) : actObj (V := V) a v ⟶ b :=
  ((adj a).homEquiv v b).symm g

lemma modMateSymm_eq {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b : M} {v : V} (g : v ⟶ (R a).obj b) :
    modMateSymm adj g = actWhiskerLeft (V := V) a g ≫ modCounit adj a b :=
  rfl

lemma modMateSymm_injective {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b : M} {v : V} {g₁ g₂ : v ⟶ (R a).obj b}
    (h : modMateSymm adj g₁ = modMateSymm adj g₂) : g₁ = g₂ :=
  ((adj a).homEquiv v b).symm.injective h

@[simp]
lemma modMateSymm_modMate {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b : M} {v : V} (f : actObj (V := V) a v ⟶ b) :
    modMateSymm adj (modMate adj f) = f :=
  ((adj a).homEquiv v b).symm_apply_apply f

@[simp]
lemma modMate_modMateSymm {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b : M} {v : V} (g : v ⟶ (R a).obj b) :
    modMate adj (modMateSymm adj g) = g :=
  ((adj a).homEquiv v b).apply_symm_apply g

@[simp]
lemma actWhiskerLeft_modMate_modCounit {R : M → (M ⥤ V)}
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {a b : M} {v : V}
    (f : actObj (V := V) a v ⟶ b) :
    actWhiskerLeft (V := V) a (modMate adj f) ≫ modCounit adj a b = f :=
  modMateSymm_modMate adj f

@[simp]
lemma modMateSymm_id {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a b : M) :
    modMateSymm adj (𝟙 ((R a).obj b)) = modCounit adj a b := by
  rw [modMateSymm_eq, actWhiskerLeft_id, Category.id_comp]

lemma modMateSymm_comp_left {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b : M} {u v : V} (h : u ⟶ v) (g : v ⟶ (R a).obj b) :
    modMateSymm adj (h ≫ g) = actWhiskerLeft (V := V) a h ≫ modMateSymm adj g :=
  (adj a).homEquiv_naturality_left_symm h g

lemma modMateSymm_comp_right {R : M → (M ⥤ V)} (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    {a b c : M} {v : V} (g : v ⟶ (R a).obj b) (k : b ⟶ c) :
    modMateSymm adj (g ≫ (R a).map k) = modMateSymm adj g ≫ k :=
  (adj a).homEquiv_naturality_right_symm g k

/-- Section 3.2 (including Lemma 3.4): The `V`-enriched category structure on `EnrichedOfOplax V M`
determined by a chosen family of right adjoints `actFunctor (V := V) a ⊣ R a`. -/
@[expose, instance_reducible]
def enrichedOfOplaxRightModule (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) :
    EnrichedCategory V (EnrichedOfOplax V M) where
  Hom a b := (R (EnrichedOfOplax.to V a)).obj (EnrichedOfOplax.to V b)
  id a := modMate adj (oplaxUnit (V := V) (EnrichedOfOplax.to V a))
  comp a b c :=
    let a' := EnrichedOfOplax.to V a
    let b' := EnrichedOfOplax.to V b
    let c' := EnrichedOfOplax.to V c
    modMate adj
      (oplaxAssoc (V := V) a' ((R a').obj b') ((R b').obj c') ≫
        actWhiskerRight (V := V) (modCounit adj a' b') ((R b').obj c') ≫
        modCounit adj b' c')
  id_comp a b := by
    -- Lemma 3.4: left identity axiom (does not require strong unitality).
    apply modMateSymm_injective adj
    rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_id]
    rw [oplaxAssoc_natural_mid_assoc, ← comp_actWhiskerRight_assoc,
      actWhiskerLeft_modMate_modCounit, oplax_left_unitality_assoc,
      ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id, actWhiskerLeft_id, Category.id_comp]
  comp_id a b := by
    -- Lemma 3.4: right identity axiom (uses right unitality triangle).
    apply modMateSymm_injective adj
    rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_id]
    rw [oplaxAssoc_natural_right_assoc, ← act_exchange_assoc,
      actWhiskerLeft_modMate_modCounit, oplaxUnit_natural, oplax_right_unitality_assoc,
      ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id, actWhiskerLeft_id, Category.id_comp]
  assoc a b c d := by
    let a' := EnrichedOfOplax.to V a
    let b' := EnrichedOfOplax.to V b
    let c' := EnrichedOfOplax.to V c
    let d' := EnrichedOfOplax.to V d
    apply modMateSymm_injective adj
    rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_comp_left,
      modMateSymm_modMate, modMateSymm_modMate]
    rw [oplaxAssoc_natural_mid_assoc, ← comp_actWhiskerRight_assoc,
      actWhiskerLeft_modMate_modCounit, comp_actWhiskerRight_assoc, comp_actWhiskerRight_assoc]
    rw [oplaxAssoc_natural_right_assoc, ← act_exchange_assoc, actWhiskerLeft_modMate_modCounit]
    have hpent' : actWhiskerLeft (V := V) a'
          (α_ ((R a').obj b') ((R b').obj c') ((R c').obj d')).inv ≫
        oplaxAssoc (V := V) a' ((R a').obj b' ⊗ (R b').obj c') ((R c').obj d') ≫
        actWhiskerRight (V := V)
          (oplaxAssoc (V := V) a' ((R a').obj b') ((R b').obj c')) ((R c').obj d') =
        oplaxAssoc (V := V) a' ((R a').obj b') ((R b').obj c' ⊗ (R c').obj d') ≫
        oplaxAssoc (V := V) (actObj (V := V) a' ((R a').obj b'))
          ((R b').obj c') ((R c').obj d') := by
      rw [← oplax_associativity, ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id,
        actWhiskerLeft_id, Category.id_comp]
    rw [reassoc_of% hpent', ← oplaxAssoc_natural_left_assoc]

/-- Any lax right `V`-module functor `F : M → N` induces a `V`-functor
`EnrichedOfOplax V M → EnrichedOfOplax V N`. -/
@[expose]
def enrichedFunctorOfLaxModule
    {N : Type uN} [Category.{vN} N] [OplaxRightModule V N]
    (R_M : M → (M ⥤ V)) (adj_M : ∀ a : M, actFunctor (V := V) a ⊣ R_M a)
    (R_N : N → (N ⥤ V)) (adj_N : ∀ a : N, actFunctor (V := V) a ⊣ R_N a)
    (F : LaxModuleFunctor V M N) :
    @EnrichedFunctor V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R_M adj_M)
      (EnrichedOfOplax V N) (enrichedOfOplaxRightModule R_N adj_N) :=
  @EnrichedFunctor.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R_M adj_M)
    (EnrichedOfOplax V N) (enrichedOfOplaxRightModule R_N adj_N)
    (fun a => EnrichedOfOplax.of V (F.toFunctor.obj (EnrichedOfOplax.to V a)))
    (fun a b =>
      let a' := EnrichedOfOplax.to V a
      let b' := EnrichedOfOplax.to V b
      modMate adj_N (F.laxitor a' ((R_M a').obj b') ≫ F.toFunctor.map (modCounit adj_M a' b')))
    (fun a => by
      let a' := EnrichedOfOplax.to V a
      apply modMateSymm_injective adj_N
      change modMateSymm adj_N (modMate adj_M (oplaxUnit (V := V) a') ≫ -- unfold oplax-module mate
          modMate adj_N (F.laxitor a' ((R_M a').obj a') ≫
            F.toFunctor.map (modCounit adj_M a' a'))) =
        modMateSymm adj_N (modMate adj_N (oplaxUnit (V := V) (F.toFunctor.obj a')))
      rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate,
        F.laxitor_natural_right_assoc, ← Functor.map_comp, actWhiskerLeft_modMate_modCounit,
        F.laxitor_unit])
    (fun a b c => by
      let a' := EnrichedOfOplax.to V a
      let b' := EnrichedOfOplax.to V b
      let c' := EnrichedOfOplax.to V c
      apply modMateSymm_injective adj_N
      change modMateSymm adj_N -- unfold oplax-module mate
          (modMate adj_M (oplaxAssoc (V := V) a' ((R_M a').obj b') ((R_M b').obj c') ≫
              actWhiskerRight (V := V) (modCounit adj_M a' b') ((R_M b').obj c') ≫
              modCounit adj_M b' c') ≫
            modMate adj_N
              (F.laxitor a' ((R_M a').obj c') ≫ F.toFunctor.map (modCounit adj_M a' c'))) =
        modMateSymm adj_N
          ((modMate adj_N (F.laxitor a' ((R_M a').obj b') ≫
                F.toFunctor.map (modCounit adj_M a' b')) ⊗ₘ
              modMate adj_N (F.laxitor b' ((R_M b').obj c') ≫
                F.toFunctor.map (modCounit adj_M b' c'))) ≫
            modMate adj_N (oplaxAssoc (V := V) (F.toFunctor.obj a') _ _ ≫
              actWhiskerRight (V := V)
                (modCounit adj_N (F.toFunctor.obj a') (F.toFunctor.obj b')) _ ≫
              modCounit adj_N (F.toFunctor.obj b') (F.toFunctor.obj c')))
      rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate]
      rw [F.laxitor_natural_right_assoc, ← Functor.map_comp, actWhiskerLeft_modMate_modCounit,
        Functor.map_comp, Functor.map_comp, F.laxitor_assoc_assoc]
      rw [oplaxAssoc_natural_tensor_assoc, ← act_exchange_assoc, ← comp_actWhiskerRight_assoc,
        actWhiskerLeft_modMate_modCounit, actWhiskerLeft_modMate_modCounit,
        comp_actWhiskerRight_assoc, F.laxitor_natural_left_assoc])

/-- For `enrichedFunctorOfLaxModule`, composition of lax module functors gives composition of
`V`-functors. -/
lemma enrichedFunctorOfLaxModule_comp
    {N : Type uN} [Category.{vN} N] [OplaxRightModule V N]
    {P : Type uP} [Category.{vP} P] [OplaxRightModule V P]
    (R_M : M → (M ⥤ V)) (adj_M : ∀ a : M, actFunctor (V := V) a ⊣ R_M a)
    (R_N : N → (N ⥤ V)) (adj_N : ∀ a : N, actFunctor (V := V) a ⊣ R_N a)
    (R_P : P → (P ⥤ V)) (adj_P : ∀ a : P, actFunctor (V := V) a ⊣ R_P a)
    (F : LaxModuleFunctor V M N) (G : LaxModuleFunctor V N P) (a b : EnrichedOfOplax V M) :
    @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R_M adj_M)
        (EnrichedOfOplax V P) (enrichedOfOplaxRightModule R_P adj_P)
        (enrichedFunctorOfLaxModule R_M adj_M R_P adj_P (F.comp G)) a b =
      @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R_M adj_M)
        (EnrichedOfOplax V N) (enrichedOfOplaxRightModule R_N adj_N)
        (enrichedFunctorOfLaxModule R_M adj_M R_N adj_N F) a b ≫
        @EnrichedFunctor.map V _ _ (EnrichedOfOplax V N) (enrichedOfOplaxRightModule R_N adj_N)
        (EnrichedOfOplax V P) (enrichedOfOplaxRightModule R_P adj_P)
        (enrichedFunctorOfLaxModule R_N adj_N R_P adj_P G)
          (EnrichedOfOplax.of V (F.toFunctor.obj (EnrichedOfOplax.to V a)))
          (EnrichedOfOplax.of V (F.toFunctor.obj (EnrichedOfOplax.to V b))) := by
  let a' := EnrichedOfOplax.to V a
  let b' := EnrichedOfOplax.to V b
  apply modMateSymm_injective adj_P
  change modMateSymm adj_P (modMate adj_P -- unfold oplax-module mate
      ((G.laxitor (F.toFunctor.obj a') ((R_M a').obj b') ≫
          G.toFunctor.map (F.laxitor a' ((R_M a').obj b'))) ≫
        G.toFunctor.map (F.toFunctor.map (modCounit adj_M a' b')))) =
    modMateSymm adj_P
      (modMate adj_N (F.laxitor a' ((R_M a').obj b') ≫ F.toFunctor.map (modCounit adj_M a' b')) ≫
        modMate adj_P (G.laxitor (F.toFunctor.obj a') _ ≫
          G.toFunctor.map (modCounit adj_N (F.toFunctor.obj a') (F.toFunctor.obj b'))))
  rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate,
    G.laxitor_natural_right_assoc, ← Functor.map_comp, actWhiskerLeft_modMate_modCounit,
    Functor.map_comp, Category.assoc]

/-- The `V`-enriched category `EnrichedOfOplax V M` is independent of the choice of right adjoints
`R₁, R₂` up to `V`-equivalence (identity on objects). -/
noncomputable def enrichedOfOplaxEquiv
    (R₁ R₂ : M → (M ⥤ V))
    (adj₁ : ∀ a : M, actFunctor (V := V) a ⊣ R₁ a)
    (adj₂ : ∀ a : M, actFunctor (V := V) a ⊣ R₂ a) :
    @VEquivalence V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
      (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) :=
  let F := enrichedFunctorOfLaxModule R₁ adj₁ R₂ adj₂ (LaxModuleFunctor.id V M)
  let G := enrichedFunctorOfLaxModule R₂ adj₂ R₁ adj₁ (LaxModuleFunctor.id V M)
  have hFG : ∀ a b : EnrichedOfOplax V M,
      @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
          (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) F a b ≫
        @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
          (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) G a b = 𝟙 _ := fun a b => by
    -- Unfold definitional equality for rewriting.
    change @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) F a b ≫
      @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) G
        (EnrichedOfOplax.of V ((LaxModuleFunctor.id V M).toFunctor.obj (EnrichedOfOplax.to V a)))
        (EnrichedOfOplax.of V ((LaxModuleFunctor.id V M).toFunctor.obj (EnrichedOfOplax.to V b))) =
      𝟙 _
    rw [← enrichedFunctorOfLaxModule_comp]
    apply modMateSymm_injective adj₁ -- unfold oplax-module mate
    change modMateSymm adj₁ (modMate adj₁ ((𝟙 _ ≫ 𝟙 _) ≫ modCounit adj₁ _ _)) =
      modMateSymm adj₁ (𝟙 _)
    rw [modMateSymm_modMate, modMateSymm_id, Category.id_comp, Category.id_comp]
  have hGF : ∀ a b : EnrichedOfOplax V M,
      @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
          (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) G a b ≫
        @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
          (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) F a b = 𝟙 _ := fun a b => by
    -- Unfold definitional equality for rewriting.
    change @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) G a b ≫
      @EnrichedFunctor.map V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) F
        (EnrichedOfOplax.of V ((LaxModuleFunctor.id V M).toFunctor.obj (EnrichedOfOplax.to V a)))
        (EnrichedOfOplax.of V ((LaxModuleFunctor.id V M).toFunctor.obj (EnrichedOfOplax.to V b))) =
      𝟙 _
    rw [← enrichedFunctorOfLaxModule_comp]
    apply modMateSymm_injective adj₂ -- unfold oplax-module mate
    change modMateSymm adj₂ (modMate adj₂ ((𝟙 _ ≫ 𝟙 _) ≫ modCounit adj₂ _ _)) =
      modMateSymm adj₂ (𝟙 _)
    rw [modMateSymm_modMate, modMateSymm_id, Category.id_comp, Category.id_comp]
  @VEquivalence.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
    (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) F G
    (@VNatIso.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
      (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
      (@EnrichedFunctor.id V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁))
      (@EnrichedFunctor.comp V _ _ (EnrichedOfOplax V M) (EnrichedOfOplax V M)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
        (enrichedOfOplaxRightModule R₂ adj₂) (enrichedOfOplaxRightModule R₁ adj₁) F G)
      (@VNatTrans.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) _ _
        (fun a => @eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a)
        (fun a b => by
          change 𝟙 _ ≫ @ePostComp V _ _ (EnrichedOfOplax V M) -- unfold `ePostComp`/`ePreComp`
              (enrichedOfOplaxRightModule R₁ adj₁) a b b
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) b) =
            (@EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) _
                (enrichedOfOplaxRightModule R₂ adj₂) F a b ≫
              @EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) _
                (enrichedOfOplaxRightModule R₁ adj₁) G a b) ≫
              @ePreComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a a
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a) b
          rw [hFG a b, @ePostComp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁),
            @ePreComp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁)]; rfl))
      (@VNatTrans.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) _ _
        (fun a => @eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a)
        (fun a b => by -- unfold definitional equality
          change (@EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) _
                (enrichedOfOplaxRightModule R₂ adj₂) F a b ≫
              @EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) _
                (enrichedOfOplaxRightModule R₁ adj₁) G a b) ≫
              @ePostComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a b b
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) b) =
            𝟙 _ ≫ @ePreComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a a
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₁ adj₁) a) b
          rw [hFG a b, @ePostComp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁),
            @ePreComp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁)]; rfl))
      (by ext a; exact @VNatIso.eId_comp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) a)
      (by ext a; exact @VNatIso.eId_comp_eId V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) a))
    (@VNatIso.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
      (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
      (@EnrichedFunctor.comp V _ _ (EnrichedOfOplax V M) (EnrichedOfOplax V M)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
        (enrichedOfOplaxRightModule R₁ adj₁) (enrichedOfOplaxRightModule R₂ adj₂) G F)
      (@EnrichedFunctor.id V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂))
      (@VNatTrans.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) _ _
        (fun a => @eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a)
        (fun a b => by -- unfold definitional equality
          change (@EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) _
                (enrichedOfOplaxRightModule R₁ adj₁) G a b ≫
              @EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) _
                (enrichedOfOplaxRightModule R₂ adj₂) F a b) ≫
              @ePostComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a b b
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) b) =
            𝟙 _ ≫ @ePreComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a a
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a) b
          rw [hGF a b, @ePostComp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂),
            @ePreComp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂)]; rfl))
      (@VNatTrans.mk V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂)
        (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) _ _
        (fun a => @eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a)
        (fun a b => by
          change 𝟙 _ ≫ @ePostComp V _ _ (EnrichedOfOplax V M) -- unfold `ePostComp`/`ePreComp`
              (enrichedOfOplaxRightModule R₂ adj₂) a b b
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) b) =
            (@EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) _
                (enrichedOfOplaxRightModule R₁ adj₁) G a b ≫
              @EnrichedFunctor.map V _ _ _ (enrichedOfOplaxRightModule R₁ adj₁) _
                (enrichedOfOplaxRightModule R₂ adj₂) F a b) ≫
              @ePreComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a a
              (@eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R₂ adj₂) a) b
          rw [hGF a b, @ePostComp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂),
            @ePreComp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂)]; rfl))
      (by ext a; exact @VNatIso.eId_comp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) a)
      (by ext a; exact @VNatIso.eId_comp_eId V _ _ _ (enrichedOfOplaxRightModule R₂ adj₂) a))

/-- Helper: mapping a morphism `f : x ⟶ y` in `M` to `1_V ⟶ (x ⟶[V] y)` in `EnrichedOfOplax V M`
via `ρ_x ≫ f`. -/
@[expose]
def oplaxHomToV (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {x y : M} (f : x ⟶ y) :
    𝟙_ V ⟶ (R x).obj y :=
  modMate adj (oplaxUnit (V := V) x ≫ f)

lemma oplaxHomToV_id (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (x : M) :
    oplaxHomToV R adj (𝟙 x) =
      @eId V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj)
        (EnrichedOfOplax.of V x) := by -- unfold oplax-module mate
  change modMate adj (oplaxUnit (V := V) x ≫ 𝟙 x) = modMate adj (oplaxUnit (V := V) x)
  rw [Category.comp_id]

lemma oplaxHomToV_comp (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    (λ_ (𝟙_ V)).inv ≫ (oplaxHomToV R adj f ⊗ₘ oplaxHomToV R adj g) ≫
        @eComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj)
          (EnrichedOfOplax.of V x) (EnrichedOfOplax.of V y) (EnrichedOfOplax.of V z) =
      oplaxHomToV R adj (f ≫ g) := by
  apply modMateSymm_injective adj -- unfold oplax-module mate
  change modMateSymm adj ((λ_ (𝟙_ V)).inv ≫ (oplaxHomToV R adj f ⊗ₘ oplaxHomToV R adj g) ≫
      modMate adj (oplaxAssoc (V := V) x ((R x).obj y) ((R y).obj z) ≫
        actWhiskerRight (V := V) (modCounit adj x y) ((R y).obj z) ≫ modCounit adj y z)) =
    modMateSymm adj (modMate adj (oplaxUnit (V := V) x ≫ f ≫ g))
  rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate]
  rw [oplaxAssoc_natural_tensor_assoc, ← act_exchange_assoc, ← comp_actWhiskerRight_assoc]
  simp only [oplaxHomToV]
  rw [actWhiskerLeft_modMate_modCounit, actWhiskerLeft_modMate_modCounit,
    comp_actWhiskerRight_assoc, oplaxUnit_natural_assoc, oplax_left_unitality_assoc,
    ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id, actWhiskerLeft_id, Category.id_comp]

lemma ePostComp_oplaxHomToV (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {x y z : M} (f : y ⟶ z) :
    @ePostComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj)
        (EnrichedOfOplax.of V x) (EnrichedOfOplax.of V y) (EnrichedOfOplax.of V z)
        (oplaxHomToV R adj f) =
      (R x).map f := by
  apply modMateSymm_injective adj -- unfold oplax-module mate
  change modMateSymm adj ((ρ_ ((R x).obj y)).inv ≫ ((R x).obj y ◁ oplaxHomToV R adj f) ≫
      modMate adj (oplaxAssoc (V := V) x ((R x).obj y) ((R y).obj z) ≫
        actWhiskerRight (V := V) (modCounit adj x y) ((R y).obj z) ≫ modCounit adj y z)) =
    modMateSymm adj ((R x).map f)
  rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate,
    ← Category.id_comp ((R x).map f), modMateSymm_comp_right, modMateSymm_id]
  rw [oplaxAssoc_natural_right_assoc, ← act_exchange_assoc]
  simp only [oplaxHomToV]
  rw [actWhiskerLeft_modMate_modCounit,
    oplaxUnit_natural_assoc, oplax_right_unitality_assoc, ← actWhiskerLeft_comp_assoc,
    Iso.inv_hom_id, actWhiskerLeft_id, Category.id_comp]

lemma ePreComp_oplaxHomToV (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {x y z : M} (f : x ⟶ y) :
    @ePreComp V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj)
        (EnrichedOfOplax.of V x) (EnrichedOfOplax.of V y) (oplaxHomToV R adj f)
        (EnrichedOfOplax.of V z) =
      modMate adj (actWhiskerRight (V := V) f ((R y).obj z) ≫ modCounit adj y z) := by
  apply modMateSymm_injective adj -- unfold oplax-module mate
  change modMateSymm adj ((λ_ ((R y).obj z)).inv ≫ (oplaxHomToV R adj f ▷ (R y).obj z) ≫
      modMate adj (oplaxAssoc (V := V) x ((R x).obj y) ((R y).obj z) ≫
        actWhiskerRight (V := V) (modCounit adj x y) ((R y).obj z) ≫ modCounit adj y z)) =
    modMateSymm adj (modMate adj (actWhiskerRight (V := V) f ((R y).obj z) ≫ modCounit adj y z))
  rw [modMateSymm_comp_left, modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate]
  rw [oplaxAssoc_natural_mid_assoc, ← comp_actWhiskerRight_assoc]
  simp only [oplaxHomToV]
  rw [actWhiskerLeft_modMate_modCounit, comp_actWhiskerRight_assoc, oplax_left_unitality_assoc,
    ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id, actWhiskerLeft_id, Category.id_comp]

/-- A `V`-module equivalence `M ≃_mod N` induces a `V`-equivalence
`EnrichedOfOplax V M ≃_V EnrichedOfOplax V N`. -/
noncomputable def vEquivOfOplaxEquiv
    {N : Type uN} [Category.{vN} N] [OplaxRightModule V N]
    (R_M : M → (M ⥤ V)) (adj_M : ∀ a : M, actFunctor (V := V) a ⊣ R_M a)
    (R_N : N → (N ⥤ V)) (adj_N : ∀ a : N, actFunctor (V := V) a ⊣ R_N a)
    (e : OplaxModuleEquivalence V M N) :
    @VEquivalence V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R_M adj_M)
      (EnrichedOfOplax V N) (enrichedOfOplaxRightModule R_N adj_N) := by
  letI instM := enrichedOfOplaxRightModule R_M adj_M
  letI instN := enrichedOfOplaxRightModule R_N adj_N
  let F := e.functor
  let G := e.symm.functor
  let eqv := F.toFunctor.asEquivalence
  let eF := enrichedFunctorOfLaxModule R_M adj_M R_N adj_N F
  let eG := enrichedFunctorOfLaxModule R_N adj_N R_M adj_M G
  let unitHom : @VNatTrans V _ _ (EnrichedOfOplax V M) instM (EnrichedOfOplax V M) instM
      (@EnrichedFunctor.id V _ _ (EnrichedOfOplax V M) instM) (eF.comp V eG) :=
    { app := fun a =>
        let a' := EnrichedOfOplax.to V a
        let η : a' ⟶ G.toFunctor.obj (F.toFunctor.obj a') := eqv.unitIso.hom.app a'
        oplaxHomToV R_M adj_M η
      naturality := fun a b => by
        let a' := EnrichedOfOplax.to V a
        let b' := EnrichedOfOplax.to V b
        let ηa : a' ⟶ G.toFunctor.obj (F.toFunctor.obj a') := eqv.unitIso.hom.app a'
        let ηb : b' ⟶ G.toFunctor.obj (F.toFunctor.obj b') := eqv.unitIso.hom.app b'
        -- Unfold `ePostComp`/`ePreComp` enriched composition.
        change 𝟙 _ ≫ @ePostComp V _ _ (EnrichedOfOplax V M) instM (EnrichedOfOplax.of V a')
            (EnrichedOfOplax.of V b') (EnrichedOfOplax.of V (G.toFunctor.obj (F.toFunctor.obj b')))
            (oplaxHomToV R_M adj_M ηb) =
          (eF.map a b ≫ eG.map (EnrichedOfOplax.of V (F.toFunctor.obj a'))
              (EnrichedOfOplax.of V (F.toFunctor.obj b'))) ≫
            @ePreComp V _ _ (EnrichedOfOplax V M) instM (EnrichedOfOplax.of V a')
              (EnrichedOfOplax.of V (G.toFunctor.obj (F.toFunctor.obj a')))
              (oplaxHomToV R_M adj_M ηa)
              (EnrichedOfOplax.of V (G.toFunctor.obj (F.toFunctor.obj b')))
        rw [Category.id_comp, ← enrichedFunctorOfLaxModule_comp,
          ePostComp_oplaxHomToV, ePreComp_oplaxHomToV]
        apply modMateSymm_injective adj_M
        let ηa' : a' ⟶ (F.comp G).toFunctor.obj a' := eqv.unitIso.hom.app a'
        change modMateSymm adj_M ((R_M a').map ηb) = -- unfold oplax-module mate
          modMateSymm adj_M (modMate adj_M ((F.comp G).laxitor a' ((R_M a').obj b') ≫
              (F.comp G).toFunctor.map (modCounit adj_M a' b')) ≫
            modMate adj_M (actWhiskerRight (V := V) ηa'
              ((R_M ((F.comp G).toFunctor.obj a')).obj ((F.comp G).toFunctor.obj b')) ≫
              modCounit adj_M ((F.comp G).toFunctor.obj a') ((F.comp G).toFunctor.obj b')))
        rw [← Category.id_comp ((R_M a').map ηb), modMateSymm_comp_right, modMateSymm_id,
          modMateSymm_comp_left, modMateSymm_modMate]
        rw [← act_exchange_assoc, actWhiskerLeft_modMate_modCounit]
        have h1 := congrArg (· ≫ (F.comp (F.symmOfEquiv e.isStrong)).toFunctor.map
            (modCounit adj_M a' b'))
          (LaxModuleFunctor.unit_laxitor_symmOfEquiv F e.isStrong a' ((R_M a').obj b'))
        have h2 : modCounit adj_M a' b' ≫ F.toFunctor.asEquivalence.unitIso.hom.app b' =
            F.toFunctor.asEquivalence.unitIso.hom.app (actObj (V := V) a' ((R_M a').obj b')) ≫
              (F.comp (F.symmOfEquiv e.isStrong)).toFunctor.map (modCounit adj_M a' b') :=
          F.toFunctor.asEquivalence.unitIso.hom.naturality (modCounit adj_M a' b')
        exact h2.trans (h1.symm.trans (Category.assoc _ _ _)) }
  let counitHom : @VNatTrans V _ _ (EnrichedOfOplax V N) instN (EnrichedOfOplax V N) instN
      (eG.comp V eF) (@EnrichedFunctor.id V _ _ (EnrichedOfOplax V N) instN) :=
    { app := fun a =>
        let a' := EnrichedOfOplax.to V a
        let ε : F.toFunctor.obj (G.toFunctor.obj a') ⟶ a' := eqv.counitIso.hom.app a'
        oplaxHomToV R_N adj_N ε
      naturality := fun a b => by
        let a' := EnrichedOfOplax.to V a
        let b' := EnrichedOfOplax.to V b
        let εa : F.toFunctor.obj (G.toFunctor.obj a') ⟶ a' := eqv.counitIso.hom.app a'
        let εb : F.toFunctor.obj (G.toFunctor.obj b') ⟶ b' := eqv.counitIso.hom.app b'
        -- Unfold definitional equality for rewriting.
        change (eG.map a b ≫ eF.map (EnrichedOfOplax.of V (G.toFunctor.obj a'))
              (EnrichedOfOplax.of V (G.toFunctor.obj b'))) ≫
            @ePostComp V _ _ (EnrichedOfOplax V N) instN
              (EnrichedOfOplax.of V (F.toFunctor.obj (G.toFunctor.obj a')))
              (EnrichedOfOplax.of V (F.toFunctor.obj (G.toFunctor.obj b')))
              (EnrichedOfOplax.of V b') (oplaxHomToV R_N adj_N εb) =
          𝟙 _ ≫ @ePreComp V _ _ (EnrichedOfOplax V N) instN
              (EnrichedOfOplax.of V (F.toFunctor.obj (G.toFunctor.obj a')))
              (EnrichedOfOplax.of V a') (oplaxHomToV R_N adj_N εa) (EnrichedOfOplax.of V b')
        rw [Category.id_comp, ← enrichedFunctorOfLaxModule_comp,
          ePostComp_oplaxHomToV, ePreComp_oplaxHomToV]
        apply modMateSymm_injective adj_N
        let εb' : (G.comp F).toFunctor.obj b' ⟶ b' := eqv.counitIso.hom.app b'
        -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
        change modMateSymm adj_N (modMate adj_N ((G.comp F).laxitor a' ((R_N a').obj b') ≫
              (G.comp F).toFunctor.map (modCounit adj_N a' b')) ≫
            (R_N ((G.comp F).toFunctor.obj a')).map εb') =
          modMateSymm adj_N (modMate adj_N (actWhiskerRight (V := V) εa ((R_N a').obj b') ≫
            modCounit adj_N a' b'))
        rw [modMateSymm_comp_right, modMateSymm_modMate, modMateSymm_modMate]
        have h1 := congrArg (· ≫ modCounit adj_N a' b')
          (LaxModuleFunctor.counit_laxitor_symmOfEquiv F e.isStrong a' ((R_N a').obj b'))
        have h2 : ((F.symmOfEquiv e.isStrong).comp F).toFunctor.map (modCounit adj_N a' b') ≫
              F.toFunctor.asEquivalence.counitIso.hom.app b' =
            F.toFunctor.asEquivalence.counitIso.hom.app (actObj (V := V) a' ((R_N a').obj b')) ≫
              modCounit adj_N a' b' :=
          F.toFunctor.asEquivalence.counitIso.hom.naturality (modCounit adj_N a' b')
        exact (Category.assoc _ _ _).trans
          ((congrArg (((F.symmOfEquiv e.isStrong).comp F).laxitor a' ((R_N a').obj b') ≫ ·)
              h2).trans
            ((Category.assoc _ _ _).symm.trans h1)) }
  have hunit_iso : ∀ a : EnrichedOfOplax V M,
      IsIso (@ForgetEnrichment.homOf (EnrichedOfOplax V M) V _ _ instM _ _ (unitHom.app a)) := by
    intro a
    let a' := EnrichedOfOplax.to V a
    let ηinv : G.toFunctor.obj (F.toFunctor.obj a') ⟶ a' := eqv.unitIso.inv.app a'
    refine ⟨⟨@ForgetEnrichment.homOf (EnrichedOfOplax V M) V _ _ instM _ _
        (oplaxHomToV R_M adj_M ηinv), ?_, ?_⟩⟩
    · apply @forgetEnrichment_hom_ext V _ _ (EnrichedOfOplax V M) instM
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
        ForgetEnrichment.homTo_id, Category.assoc]
      exact (oplaxHomToV_comp R_M adj_M (eqv.unitIso.hom.app a')
        (eqv.unitIso.inv.app a')).trans (by rw [eqv.unitIso.hom_inv_id_app, oplaxHomToV_id]; rfl)
    · apply @forgetEnrichment_hom_ext V _ _ (EnrichedOfOplax V M) instM
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
        ForgetEnrichment.homTo_id, Category.assoc]
      exact (oplaxHomToV_comp R_M adj_M (eqv.unitIso.inv.app a')
        (eqv.unitIso.hom.app a')).trans (by rw [eqv.unitIso.inv_hom_id_app, oplaxHomToV_id]; rfl)
  have hcounit_iso : ∀ a : EnrichedOfOplax V N,
      IsIso (@ForgetEnrichment.homOf (EnrichedOfOplax V N) V _ _ instN _ _ (counitHom.app a)) := by
    intro a
    let a' := EnrichedOfOplax.to V a
    let εinv : a' ⟶ F.toFunctor.obj (G.toFunctor.obj a') := eqv.counitIso.inv.app a'
    refine ⟨⟨@ForgetEnrichment.homOf (EnrichedOfOplax V N) V _ _ instN _ _
        (oplaxHomToV R_N adj_N εinv), ?_, ?_⟩⟩
    · apply @forgetEnrichment_hom_ext V _ _ (EnrichedOfOplax V N) instN
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
        ForgetEnrichment.homTo_id, Category.assoc]
      exact (oplaxHomToV_comp R_N adj_N (eqv.counitIso.hom.app a')
        (eqv.counitIso.inv.app a')).trans
        (by rw [eqv.counitIso.hom_inv_id_app, oplaxHomToV_id]; rfl)
    · apply @forgetEnrichment_hom_ext V _ _ (EnrichedOfOplax V N) instN
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
        ForgetEnrichment.homTo_id, Category.assoc]
      exact (oplaxHomToV_comp R_N adj_N (eqv.counitIso.inv.app a')
        (eqv.counitIso.hom.app a')).trans
        (by rw [eqv.counitIso.inv_hom_id_app, oplaxHomToV_id]; rfl)
  exact
    { functor := eF
      inverse := eG
      unitIso := VNatIso.ofIsIso unitHom hunit_iso
      counitIso := VNatIso.ofIsIso counitHom hcounit_iso }

end OplaxModToVCat

/-! ### Section 3.3: Round-trip equivalences -/

section RoundTrips

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

/-- Section 3.3 (Eq. 3.3): For a strongly unital oplax right `V`-module `M` with right adjoints
`R`, the identity-on-objects functor `M ⥤ ForgetEnrichment V (EnrichedOfOplax V M)` is an
equivalence of categories. -/
@[expose]
noncomputable def moduleToForgetEquiv {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
    [OplaxRightModule.IsStronglyUnital V M]
    (R : M → (M ⥤ V)) (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) :
    letI := enrichedOfOplaxRightModule R adj
    M ≌ ForgetEnrichment V (EnrichedOfOplax V M) :=
  letI instC := enrichedOfOplaxRightModule R adj
  let F : M ⥤ ForgetEnrichment V (EnrichedOfOplax V M) :=
    { obj := fun a => ForgetEnrichment.of V (EnrichedOfOplax.of V a)
      map := fun {a b} f =>
        @ForgetEnrichment.homOf (EnrichedOfOplax V M) V _ _ instC
          (EnrichedOfOplax.of V a) (EnrichedOfOplax.of V b) (oplaxHomToV R adj f)
      map_id := fun a => by
        apply forgetEnrichment_hom_ext (V := V)
        rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]
        exact oplaxHomToV_id R adj a
      map_comp := fun {a b c} f g => by
        apply forgetEnrichment_hom_ext (V := V)
        rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
          ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf, Category.assoc]
        exact (oplaxHomToV_comp R adj f g).symm }
  let G : ForgetEnrichment V (EnrichedOfOplax V M) ⥤ M :=
    { obj := fun a => EnrichedOfOplax.to V (ForgetEnrichment.to V a)
      map := fun {a b} g =>
        let a' := EnrichedOfOplax.to V (ForgetEnrichment.to V a)
        let b' := EnrichedOfOplax.to V (ForgetEnrichment.to V b)
        inv (oplaxUnit (V := V) a') ≫ modMateSymm adj (ForgetEnrichment.homTo V g)
      map_id := fun a => by
        let a' := EnrichedOfOplax.to V (ForgetEnrichment.to V a)
        dsimp only
        rw [ForgetEnrichment.homTo_id] -- unfold oplax-module mate
        change inv (oplaxUnit (V := V) a') ≫ modMateSymm adj (modMate adj (oplaxUnit (V := V) a')) =
          𝟙 a'
        rw [modMateSymm_modMate, IsIso.inv_hom_id]
      map_comp := fun {a b c} f g => by
        let a' := EnrichedOfOplax.to V (ForgetEnrichment.to V a)
        let b' := EnrichedOfOplax.to V (ForgetEnrichment.to V b)
        let c' := EnrichedOfOplax.to V (ForgetEnrichment.to V c)
        have hf : ForgetEnrichment.homTo V f =
            oplaxHomToV R adj (inv (oplaxUnit (V := V) a') ≫
              modMateSymm adj (ForgetEnrichment.homTo V f)) := by
          simp only [oplaxHomToV, IsIso.hom_inv_id_assoc, modMate_modMateSymm]
        have hg : ForgetEnrichment.homTo V g =
            oplaxHomToV R adj (inv (oplaxUnit (V := V) b') ≫
              modMateSymm adj (ForgetEnrichment.homTo V g)) := by
          simp only [oplaxHomToV, IsIso.hom_inv_id_assoc, modMate_modMateSymm]
        have hfg : ForgetEnrichment.homTo V (f ≫ g) =
            oplaxHomToV R adj ((inv (oplaxUnit (V := V) a') ≫
              modMateSymm adj (ForgetEnrichment.homTo V f)) ≫
              (inv (oplaxUnit (V := V) b') ≫
              modMateSymm adj (ForgetEnrichment.homTo V g))) := by
          rw [← oplaxHomToV_comp, ← hf, ← hg, ForgetEnrichment.homTo_comp, Category.assoc]
          rfl -- unfold oplax-module mate
        change inv (oplaxUnit (V := V) a') ≫ modMateSymm adj (ForgetEnrichment.homTo V (f ≫ g)) =
          (inv (oplaxUnit (V := V) a') ≫ modMateSymm adj (ForgetEnrichment.homTo V f)) ≫
            inv (oplaxUnit (V := V) b') ≫ modMateSymm adj (ForgetEnrichment.homTo V g)
        rw [hfg]
        simp only [oplaxHomToV, modMateSymm_modMate, IsIso.inv_hom_id_assoc] }
  { functor := F, inverse := G
    unitIso := NatIso.ofComponents (fun a => Iso.refl a) (fun {a b} f => by
      change f ≫ 𝟙 b = -- unfold oplax-module mate
        𝟙 a ≫ inv (oplaxUnit (V := V) a) ≫ modMateSymm adj (modMate adj (oplaxUnit (V := V) a ≫ f))
      rw [Category.comp_id, Category.id_comp, modMateSymm_modMate, IsIso.inv_hom_id_assoc])
    counitIso := NatIso.ofComponents (fun a => Iso.refl a) (fun {a b} g => by
      let a' := EnrichedOfOplax.to V (ForgetEnrichment.to V a)
      let g' : a ⟶ b := @ForgetEnrichment.homOf (EnrichedOfOplax V M) V _ _ instC
        (ForgetEnrichment.to V a) (ForgetEnrichment.to V b)
        (oplaxHomToV R adj (inv (oplaxUnit (V := V) a') ≫
          modMateSymm adj (ForgetEnrichment.homTo V g)))
      change g' ≫ 𝟙 b = 𝟙 a ≫ g -- unfold definitional equality
      rw [Category.comp_id, Category.id_comp]
      apply forgetEnrichment_hom_ext (V := V)
      change oplaxHomToV R adj (inv (oplaxUnit (V := V) a') ≫ -- unfold oplax-module mate
          modMateSymm adj (ForgetEnrichment.homTo V g)) = ForgetEnrichment.homTo V g
      simp only [oplaxHomToV, IsIso.hom_inv_id_assoc, modMate_modMateSymm])
    functor_unitIso_comp := fun a => by
      change F.map (𝟙 a) ≫ 𝟙 (F.obj a) = 𝟙 (F.obj a) -- unfold definitional equality
      rw [F.map_id, Category.comp_id] }

/-- Section 3.3: For a strongly unital oplax right `V`-module `M` with right adjoints `R`, the
constructed `V`-category `EnrichedOfOplax V M` is oplax tensored, with canonical left adjoints
`actFunctor (V := V) (EnrichedOfOplax.to V a) ⋙ (moduleToForgetEquiv R adj).functor`. -/
@[expose]
noncomputable def enrichedOfOplaxLeftAdj {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
    [OplaxRightModule.IsStronglyUnital V M]
    (R : M → (M ⥤ V)) (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    (a : EnrichedOfOplax V M) :
    letI := enrichedOfOplaxRightModule R adj
    actFunctor (V := V) (EnrichedOfOplax.to V a) ⋙ (moduleToForgetEquiv R adj).functor ⊣
      repFunctor V (EnrichedOfOplax V M) a := by
  letI instC := enrichedOfOplaxRightModule R adj
  let eqv := moduleToForgetEquiv R adj
  let a' := EnrichedOfOplax.to V a
  have hiso : eqv.inverse ⋙ R a' ≅ repFunctor V (EnrichedOfOplax V M) a := by
    refine NatIso.ofComponents
      (fun b => Iso.refl ((R a').obj (EnrichedOfOplax.to V (ForgetEnrichment.to V b)))) ?_
    intro x y g
    let x' := EnrichedOfOplax.to V (ForgetEnrichment.to V x)
    let y' := EnrichedOfOplax.to V (ForgetEnrichment.to V y)
    let g' : x' ⟶ y' :=
      inv (oplaxUnit (V := V) x') ≫ modMateSymm adj (ForgetEnrichment.homTo V g)
    have hg : ForgetEnrichment.homTo V g = oplaxHomToV R adj g' := by
      simp [g', oplaxHomToV]
    change (R a').map g' ≫ 𝟙 _ = -- unfold `ePostComp`/`ePreComp`
      𝟙 _ ≫ @ePostComp V _ _ (EnrichedOfOplax V M) instC a
        (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) (ForgetEnrichment.homTo V g)
    rw [Category.comp_id, Category.id_comp, hg]
    exact (ePostComp_oplaxHomToV R adj g').symm
  exact ((adj a').comp eqv.toAdjunction).ofNatIsoRight hiso

/-- Section 3.3: For a strongly unital oplax right `V`-module `M` with right adjoints,
`EnrichedOfOplax V M` is oplax tensored. -/
lemma enrichedOfOplax_isOplaxTensored {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
    [OplaxRightModule.IsStronglyUnital V M]
    (R : M → (M ⥤ V)) (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) :
    @IsOplaxTensored V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj) := by
  intro a
  exact ⟨actFunctor (V := V) (EnrichedOfOplax.to V a) ⋙ (moduleToForgetEquiv R adj).functor,
    ⟨enrichedOfOplaxLeftAdj R adj a⟩⟩

/-- Section 3.3 (first round trip): For a strongly unital oplax right `V`-module `M` with right
adjoints `R`, and ANY choice of left adjoints `L_C` on `C = EnrichedOfOplax V M`, `M` is
equivalent as an oplax right `V`-module to `C^V`. -/
noncomputable def roundTripOplaxModule {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
    [OplaxRightModule.IsStronglyUnital V M]
    (R : M → (M ⥤ V)) (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a)
    (L_C : EnrichedOfOplax V M →
      (V ⥤ @ForgetEnrichment V _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj)))
    (adj_C : ∀ a : EnrichedOfOplax V M,
      letI := enrichedOfOplaxRightModule R adj
      L_C a ⊣ repFunctor V (EnrichedOfOplax V M) a) :
    letI := enrichedOfOplaxRightModule R adj
    @OplaxModuleEquivalence V _ _ M _ _ (ForgetEnrichment V (EnrichedOfOplax V M)) _
      (oplaxRightModuleOfAdj L_C adj_C) := by
  letI instC := enrichedOfOplaxRightModule R adj
  let eqv := moduleToForgetEquiv R adj
  let L0 : EnrichedOfOplax V M → (V ⥤ ForgetEnrichment V (EnrichedOfOplax V M)) :=
    fun a => actFunctor (V := V) (EnrichedOfOplax.to V a) ⋙ eqv.functor
  let adj0 : ∀ a, L0 a ⊣ repFunctor V (EnrichedOfOplax V M) a :=
    enrichedOfOplaxLeftAdj R adj
  let inst0 : OplaxRightModule V (ForgetEnrichment V (EnrichedOfOplax V M)) :=
    oplaxRightModuleOfAdj L0 adj0
  have hunit0 : ∀ (a : M) (v : V),
      adjUnit adj0 (EnrichedOfOplax.of V a) v = (adj a).unit.app v := fun a v => by
    simp only [adjUnit, adj0, enrichedOfOplaxLeftAdj, Adjunction.ofNatIsoRight_unit,
      Adjunction.comp_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_inv_app,
      CategoryTheory.Equivalence.toAdjunction_unit, CategoryTheory.Equivalence.unit,
      moduleToForgetEquiv, CategoryTheory.Functor.map_id, Category.comp_id]
    -- Unfold definitional equality for rewriting.
    change ((adj a).unit.app v ≫ 𝟙 _ ≫ (R a).map (𝟙 ((actFunctor (V := V) a).obj v)) ≫ 𝟙 _) ≫
        𝟙 _ = (adj a).unit.app v
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
    exact (congrArg ((adj a).unit.app v ≫ ·) ((R a).map_id _)).trans (Category.comp_id _)
  have hmate_eq : ∀ (a b : M) (v : V) (k : actObj (V := V) a v ⟶ b),
      adjMate adj0 (a := EnrichedOfOplax.of V a) (eqv.functor.map k) = modMate adj k := by
    intro a b v k
    change adjUnit adj0 (EnrichedOfOplax.of V a) v ≫ -- unfold adjunction mate/unit
        @ePostComp V _ _ (EnrichedOfOplax V M) instC (EnrichedOfOplax.of V a)
          (EnrichedOfOplax.of V (actObj (V := V) a v)) (EnrichedOfOplax.of V b)
          (oplaxHomToV R adj k) = _
    rw [hunit0, ePostComp_oplaxHomToV]; rfl
  let laxIso (m : M) (v : V) :
      @actObj V _ _ _ _ inst0 (eqv.functor.obj m) v ≅ eqv.functor.obj (actObj (V := V) m v) :=
    ⟨𝟙 (eqv.functor.obj (actObj (V := V) m v)), 𝟙 (eqv.functor.obj (actObj (V := V) m v)),
      Category.id_comp _, Category.id_comp _⟩
  let F0 : @LaxModuleFunctor V _ _ M _ _ (ForgetEnrichment V (EnrichedOfOplax V M)) _ inst0 :=
    { toFunctor := eqv.functor
      laxitor := fun m v => (laxIso m v).hom
      laxitor_natural_left := fun {m₁ m₂} f v => by
        have h1 : adjMate adj0 (a := EnrichedOfOplax.of V m₁) (v := v)
            (b := ForgetEnrichment.of V (EnrichedOfOplax.of V (actObj (V := V) m₂ v)))
            (@actWhiskerRight V _ _ _ _ inst0 (eqv.functor.obj m₁) (eqv.functor.obj m₂)
              (eqv.functor.map f) v) = modMate adj (actWhiskerRight (V := V) f v) := by
          change adjMate adj0 -- unfold adjunction mate/unit
              (b := ForgetEnrichment.of V (EnrichedOfOplax.of V (actObj (V := V) m₂ v)))
              (adjMateSymm adj0
                (b := ForgetEnrichment.of V (EnrichedOfOplax.of V (actObj (V := V) m₂ v)))
                (adjUnit adj0 (EnrichedOfOplax.of V m₂) v ≫
                  @ePreComp V _ _ (EnrichedOfOplax V M) instC (EnrichedOfOplax.of V m₁)
                    (EnrichedOfOplax.of V m₂) (oplaxHomToV R adj f)
                    (EnrichedOfOplax.of V (actObj (V := V) m₂ v)))) =
            modMate adj (actWhiskerRight (V := V) f v)
          rw [adjMate_adjMateSymm, hunit0, ePreComp_oplaxHomToV]
          apply modMateSymm_injective adj
          let u₂ : v ⟶ (R m₂).obj (actObj (V := V) m₂ v) := (adj m₂).unit.app v
          change modMateSymm adj (u₂ ≫ modMate adj -- unfold oplax-module mate
              (actWhiskerRight (V := V) f ((R m₂).obj (actObj (V := V) m₂ v)) ≫
                modCounit adj m₂ (actObj (V := V) m₂ v))) =
            modMateSymm adj (modMate adj (actWhiskerRight (V := V) f v))
          rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate,
            ← act_exchange_assoc]
          have htri : actWhiskerLeft (V := V) m₂ u₂ ≫
              modCounit adj m₂ (actObj (V := V) m₂ v) = 𝟙 _ :=
            (adj m₂).left_triangle_components v
          rw [htri, Category.comp_id]
        have h : @actWhiskerRight V _ _ _ _ inst0 (eqv.functor.obj m₁) (eqv.functor.obj m₂)
            (eqv.functor.map f) v = eqv.functor.map (actWhiskerRight (V := V) f v) :=
          adjMate_injective adj0 (a := EnrichedOfOplax.of V m₁)
            (h1.trans (hmate_eq m₁ (actObj (V := V) m₂ v) v (actWhiskerRight (V := V) f v)).symm)
        exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
      laxitor_natural_right := fun m {v₁ v₂} g =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      laxitor_assoc := fun m u v => by
        let muv := actObj (V := V) (actObj (V := V) m u) v
        have h1 : modMate adj (oplaxAssoc (V := V) m u v) =
            adjMate adj0 (a := EnrichedOfOplax.of V m) (v := u ⊗ v)
              (b := ForgetEnrichment.of V (EnrichedOfOplax.of V muv))
              (@oplaxAssoc V _ _ _ _ inst0 (eqv.functor.obj m) u v) := by
          change modMate adj (oplaxAssoc (V := V) m u v) = -- unfold oplax-module mate
            adjMate adj0 (b := ForgetEnrichment.of V (EnrichedOfOplax.of V muv))
              (adjMateSymm adj0 (b := ForgetEnrichment.of V (EnrichedOfOplax.of V muv))
                ((adjUnit adj0 (EnrichedOfOplax.of V m) u ⊗ₘ
                    adjUnit adj0 (EnrichedOfOplax.of V (actObj (V := V) m u)) v) ≫
                  @eComp V _ _ (EnrichedOfOplax V M) instC (EnrichedOfOplax.of V m)
                    (EnrichedOfOplax.of V (actObj (V := V) m u))
                    (EnrichedOfOplax.of V muv)))
          rw [adjMate_adjMateSymm, hunit0, hunit0]
          apply modMateSymm_injective adj
          let u₁ : u ⟶ (R m).obj (actObj (V := V) m u) := (adj m).unit.app u
          let u₂ : v ⟶ (R (actObj (V := V) m u)).obj muv := (adj (actObj (V := V) m u)).unit.app v
          -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
          change modMateSymm adj (modMate adj (oplaxAssoc (V := V) m u v)) =
            modMateSymm adj ((u₁ ⊗ₘ u₂) ≫ modMate adj
              (oplaxAssoc (V := V) m ((R m).obj (actObj (V := V) m u))
                ((R (actObj (V := V) m u)).obj muv) ≫
                actWhiskerRight (V := V) (modCounit adj m (actObj (V := V) m u)) _ ≫
                modCounit adj (actObj (V := V) m u) muv))
          rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate]
          rw [oplaxAssoc_natural_tensor_assoc, ← act_exchange_assoc, ← comp_actWhiskerRight_assoc]
          have ha : actWhiskerLeft (V := V) m u₁ ≫
              modCounit adj m (actObj (V := V) m u) = 𝟙 _ := (adj m).left_triangle_components u
          have hb : actWhiskerLeft (V := V) (actObj (V := V) m u) u₂ ≫
              modCounit adj (actObj (V := V) m u) muv = 𝟙 _ :=
            (adj (actObj (V := V) m u)).left_triangle_components v
          rw [ha, hb, id_actWhiskerRight, Category.comp_id, Category.comp_id]
        have h : eqv.functor.map (oplaxAssoc (V := V) m u v) =
            @oplaxAssoc V _ _ _ _ inst0 (eqv.functor.obj m) u v :=
          adjMate_injective adj0 (a := EnrichedOfOplax.of V m)
            ((hmate_eq m _ (u ⊗ v) (oplaxAssoc (V := V) m u v)).trans h1)
        have hwr : @actWhiskerRight V _ _ _ _ inst0 _ _ (laxIso m u).hom v = 𝟙 _ :=
          @id_actWhiskerRight V _ _ _ _ inst0 _ v
        exact (Category.id_comp _).trans (h.trans (by
          symm
          exact (congrArg _ ((congrArg (· ≫ _) hwr).trans (Category.id_comp _))).trans
            (Category.comp_id _)))
      laxitor_unit := fun m => by
        have h1 : modMate adj (oplaxUnit (V := V) m) =
            adjMate adj0 (a := EnrichedOfOplax.of V m) (v := 𝟙_ V)
              (b := ForgetEnrichment.of V (EnrichedOfOplax.of V m))
              (@oplaxUnit V _ _ _ _ inst0 (eqv.functor.obj m)) := by
          change modMate adj (oplaxUnit (V := V) m) = -- unfold oplax-module mate
            adjMate adj0 (b := ForgetEnrichment.of V (EnrichedOfOplax.of V m))
              (adjMateSymm adj0 (b := ForgetEnrichment.of V (EnrichedOfOplax.of V m))
                (@eId V _ _ (EnrichedOfOplax V M) instC (EnrichedOfOplax.of V m)))
          rw [adjMate_adjMateSymm]; rfl
        have h : eqv.functor.map (oplaxUnit (V := V) m) =
            @oplaxUnit V _ _ _ _ inst0 (eqv.functor.obj m) :=
          adjMate_injective adj0 (a := EnrichedOfOplax.of V m)
            ((hmate_eq m m (𝟙_ V) (oplaxUnit (V := V) m)).trans h1)
        exact (Category.id_comp _).trans h }
  let e0 : @OplaxModuleEquivalence V _ _ M _ _
      (ForgetEnrichment V (EnrichedOfOplax V M)) _ inst0 :=
    { functor := F0
      isStrong := fun m v => Iso.isIso_hom (laxIso m v)
      isEquiv := eqv.isEquivalence_functor }
  exact @OplaxModuleEquivalence.trans V _ _ M _ _
    (ForgetEnrichment V (EnrichedOfOplax V M)) _ inst0
    (ForgetEnrichment V (EnrichedOfOplax V M)) _ (oplaxRightModuleOfAdj L_C adj_C)
    e0 (oplaxRightModuleOfAdjEquiv L0 L_C adj0 adj_C)

/-- Section 3.3: For an oplax tensored `V`-category `C` with left adjoints `L`, the oplax right
`V`-module `oplaxRightModuleOfAdj L adj` automatically has right adjoints (`repFunctor V C a`). -/
lemma oplaxRightModuleOfAdj_hasRightAdjoints {C : Type uC} [EnrichedCategory V C]
    (L : C → (V ⥤ ForgetEnrichment V C)) (adj : ∀ a : C, L a ⊣ repFunctor V C a) :
    @HasRightAdjoints V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) := by
  intro a
  refine ⟨repFunctor V C (ForgetEnrichment.to V a), ?_⟩
  let iso : L (ForgetEnrichment.to V a) ≅
      @actFunctor V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a :=
    NatIso.ofComponents (fun v => Iso.refl ((L (ForgetEnrichment.to V a)).obj v))
      (fun g => by
        change (L (ForgetEnrichment.to V a)).map g ≫ 𝟙 _ = -- unfold definitional equality
          𝟙 _ ≫ (L (ForgetEnrichment.to V a)).map g
        simp)
  exact ⟨(adj (ForgetEnrichment.to V a)).ofNatIsoLeft iso⟩

/-- Section 3.3 (second round trip): Starting from an oplax tensored `V`-category `C` with left
adjoints `L a ⊣ repFunctor V C a`, for ANY choice of right adjoints `R'` on
`M = (ForgetEnrichment V C, oplaxRightModuleOfAdj L adj)`, `C` is `V`-equivalent to
`EnrichedOfOplax V M`. -/
noncomputable def roundTripEnriched {C : Type uC} [EnrichedCategory V C]
    (L : C → (V ⥤ ForgetEnrichment V C)) (adj : ∀ a : C, L a ⊣ repFunctor V C a)
    (R' : ForgetEnrichment V C → (ForgetEnrichment V C ⥤ V))
    (adj' : ∀ a : ForgetEnrichment V C,
      letI := oplaxRightModuleOfAdj L adj
      actFunctor (V := V) a ⊣ R' a) :
    letI := oplaxRightModuleOfAdj L adj
    @VEquivalence V _ _ C _ (EnrichedOfOplax V (ForgetEnrichment V C))
      (enrichedOfOplaxRightModule R' adj') := by
  letI instM : OplaxRightModule V (ForgetEnrichment V C) := oplaxRightModuleOfAdj L adj
  let R0 : ForgetEnrichment V C → (ForgetEnrichment V C ⥤ V) :=
    fun a => repFunctor V C (ForgetEnrichment.to V a)
  let adj0 : ∀ a, @actFunctor V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) a ⊣
      R0 a := fun a =>
    (adj (ForgetEnrichment.to V a)).ofNatIsoLeft
      (NatIso.ofComponents (fun v => Iso.refl ((L (ForgetEnrichment.to V a)).obj v))
        (fun g => by
          change (L (ForgetEnrichment.to V a)).map g ≫ 𝟙 _ = -- unfold definitional equality
            𝟙 _ ≫ (L (ForgetEnrichment.to V a)).map g
          simp))
  let inst0 := enrichedOfOplaxRightModule R0 adj0
  have hmodMate0 : ∀ {a b : C} {v : V}
      (f : (L a).obj v ⟶ ForgetEnrichment.of V b),
      modMate adj0 (a := ForgetEnrichment.of V a) (b := ForgetEnrichment.of V b) (v := v) f =
        adjMate adj (a := a) f := fun {a b v} f =>
    congrArg (· ≫ (repFunctor V C a).map f)
      ((congrArg ((adj a).unit.app v ≫ ·) ((repFunctor V C a).map_id ((L a).obj v))).trans
        (Category.comp_id _))
  have hid : ∀ a : C,
      @eId V _ _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0
        (EnrichedOfOplax.of V (ForgetEnrichment.of V a)) = eId V a := fun a => by
    -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
    change modMate adj0 (a := ForgetEnrichment.of V a) (b := ForgetEnrichment.of V a)
        (v := 𝟙_ V) (adjMateSymm adj (eId V a)) = eId V a
    rw [hmodMate0, adjMate_adjMateSymm]
  have hcomp : ∀ a b c : C,
      @eComp V _ _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0
        (EnrichedOfOplax.of V (ForgetEnrichment.of V a))
        (EnrichedOfOplax.of V (ForgetEnrichment.of V b))
        (EnrichedOfOplax.of V (ForgetEnrichment.of V c)) = eComp V a b c := fun a b c => by
    let ab := (L a).obj (a ⟶[V] b)
    have hcou0 : ∀ (x y : C),
        modCounit adj0 (ForgetEnrichment.of V x) (ForgetEnrichment.of V y) =
          (adj x).counit.app (ForgetEnrichment.of V y) := fun x y => by
      change 𝟙 _ ≫ (adj x).counit.app (ForgetEnrichment.of V y) = _ -- unfold `ForgetEnrichment` hom
      exact Category.id_comp _ -- unfold oplax-module mate
    change modMate adj0 (a := ForgetEnrichment.of V a) (b := ForgetEnrichment.of V c)
        (v := (a ⟶[V] b) ⊗ (b ⟶[V] c))
        (oplaxAssoc (V := V) (ForgetEnrichment.of V a) (a ⟶[V] b) (b ⟶[V] c) ≫
          actWhiskerRight (V := V)
            (modCounit adj0 (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)) (b ⟶[V] c) ≫
          modCounit adj0 (ForgetEnrichment.of V b) (ForgetEnrichment.of V c)) = eComp V a b c
    rw [hmodMate0, hcou0, hcou0]
    let cou_ab : ab ⟶ ForgetEnrichment.of V b := (adj a).counit.app (ForgetEnrichment.of V b)
    let cou_bc : (L b).obj (b ⟶[V] c) ⟶ ForgetEnrichment.of V c :=
      (adj b).counit.app (ForgetEnrichment.of V c) -- unfold oplax-module mate
    change adjMate adj (oplaxAssoc (V := V) (ForgetEnrichment.of V a) (a ⟶[V] b) (b ⟶[V] c) ≫
        actWhiskerRight (V := V) cou_ab (b ⟶[V] c) ≫ cou_bc) = eComp V a b c
    rw [← Category.assoc, adjMate_comp_right, adjMate_comp_right, Category.assoc]
    change adjMate adj (adjMateSymm adj -- unfold adjunction mate/unit
          ((adjUnit adj a (a ⟶[V] b) ⊗ₘ adjUnit adj (ForgetEnrichment.to V ab) (b ⟶[V] c)) ≫
            eComp V a (ForgetEnrichment.to V ab) _)) ≫
        ePostComp (V := V) a (ForgetEnrichment.homTo V
          (adjMateSymm adj (adjUnit adj b (b ⟶[V] c) ≫
            ePreComp (V := V) (ForgetEnrichment.homTo V cou_ab) _))) ≫
        ePostComp (V := V) a (ForgetEnrichment.homTo V cou_bc) = eComp V a b c
    rw [adjMate_adjMateSymm, Category.assoc, eComp_ePostComp_assoc, eComp_ePostComp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      reassoc_of% (adjUnit_ePostComp_adjMateSymm adj _), Category.assoc, ePreComp_ePostComp]
    have h2 : adjUnit adj b (b ⟶[V] c) ≫
        ePostComp (V := V) b (ForgetEnrichment.homTo V cou_bc) = 𝟙 (b ⟶[V] c) :=
      (adj b).right_triangle_components (ForgetEnrichment.of V c)
    have h3 : adjUnit adj a (a ⟶[V] b) ≫
        ePostComp (V := V) a (ForgetEnrichment.homTo V cou_ab) = 𝟙 (a ⟶[V] b) :=
      (adj a).right_triangle_components (ForgetEnrichment.of V b)
    dsimp only [ForgetEnrichment.to_of]
    rw [reassoc_of% h2, tensorHom_def, Category.assoc,
      ← ePostComp_eComp_eq_ePreComp_eComp, ← comp_whiskerRight_assoc, h3,
      id_whiskerRight, Category.id_comp]
  let F0 : @EnrichedFunctor V _ _ C _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0 :=
    { obj := fun a => EnrichedOfOplax.of V (ForgetEnrichment.of V a)
      map := fun a b => 𝟙 (a ⟶[V] b)
      map_id := fun a => (Category.comp_id _).trans (hid a).symm
      map_comp := fun a b c => by
        have h1 : eComp V a b c ≫ 𝟙 (a ⟶[V] c) =
            (𝟙 (a ⟶[V] b) ⊗ₘ 𝟙 (b ⟶[V] c)) ≫ eComp V a b c := by
          rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        exact h1.trans (congrArg ((𝟙 (a ⟶[V] b) ⊗ₘ 𝟙 (b ⟶[V] c)) ≫ ·) (hcomp a b c).symm) }
  let G0 : @EnrichedFunctor V _ _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0 C _ :=
    { obj := fun a => ForgetEnrichment.to V (EnrichedOfOplax.to V a)
      map := fun a b =>
        𝟙 (ForgetEnrichment.to V (EnrichedOfOplax.to V a) ⟶[V]
          ForgetEnrichment.to V (EnrichedOfOplax.to V b))
      map_id := fun a => by
        let a' := ForgetEnrichment.to V (EnrichedOfOplax.to V a)
        exact (congrArg (· ≫ 𝟙 (a' ⟶[V] a')) (hid a')).trans (Category.comp_id _)
      map_comp := fun a b c => by
        let a' := ForgetEnrichment.to V (EnrichedOfOplax.to V a)
        let b' := ForgetEnrichment.to V (EnrichedOfOplax.to V b)
        let c' := ForgetEnrichment.to V (EnrichedOfOplax.to V c)
        have h1 : eComp V a' b' c' ≫ 𝟙 (a' ⟶[V] c') =
            (𝟙 (a' ⟶[V] b') ⊗ₘ 𝟙 (b' ⟶[V] c')) ≫ eComp V a' b' c' := by
          rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        exact (congrArg (· ≫ 𝟙 (a' ⟶[V] c')) (hcomp a' b' c')).trans h1 }
  let e0 : @VEquivalence V _ _ C _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0 :=
    { functor := F0, inverse := G0
      unitIso :=
        { hom := ⟨fun a => eId V a, fun a b => by
            change 𝟙 _ ≫ ePostComp (V := V) a (eId V b) = -- unfold `ePostComp`/`ePreComp`
              (𝟙 _ ≫ 𝟙 _) ≫ ePreComp (V := V) (eId V a) b; simp⟩
          inv := ⟨fun a => eId V a, fun a b => by
            change (𝟙 _ ≫ 𝟙 _) ≫ ePostComp (V := V) a (eId V b) = -- unfold `ePostComp`/`ePreComp`
              𝟙 _ ≫ ePreComp (V := V) (eId V a) b; simp⟩
          hom_inv_id := by ext a; exact VNatIso.eId_comp_eId a
          inv_hom_id := by ext a; exact VNatIso.eId_comp_eId a }
      counitIso :=
        { hom := ⟨fun a => @eId V _ _ _ inst0 a, fun a b => by -- unfold `ePostComp`/`ePreComp`
            change (𝟙 _ ≫ 𝟙 _) ≫ @ePostComp V _ _ _ inst0 a b b (@eId V _ _ _ inst0 b) =
              𝟙 _ ≫ @ePreComp V _ _ _ inst0 a a (@eId V _ _ _ inst0 a) b
            rw [@ePostComp_eId V _ _ _ inst0, @ePreComp_eId V _ _ _ inst0,
              Category.id_comp, Category.id_comp]⟩
          inv := ⟨fun a => @eId V _ _ _ inst0 a, fun a b => by -- unfold `ePostComp`/`ePreComp`
            change 𝟙 _ ≫ @ePostComp V _ _ _ inst0 a b b (@eId V _ _ _ inst0 b) =
              (𝟙 _ ≫ 𝟙 _) ≫ @ePreComp V _ _ _ inst0 a a (@eId V _ _ _ inst0 a) b
            rw [@ePostComp_eId V _ _ _ inst0, @ePreComp_eId V _ _ _ inst0,
              Category.id_comp, Category.id_comp]⟩
          hom_inv_id := by ext a; exact @VNatIso.eId_comp_eId V _ _ _ inst0 a
          inv_hom_id := by ext a; exact @VNatIso.eId_comp_eId V _ _ _ inst0 a } }
  exact @VEquivalence.trans V _ _ C _ (EnrichedOfOplax V (ForgetEnrichment V C)) inst0
    (EnrichedOfOplax V (ForgetEnrichment V C)) (enrichedOfOplaxRightModule R' adj')
    e0 (enrichedOfOplaxEquiv R0 R' adj0 adj')
end RoundTrips
end
end Papers.arxiv_1809_09782
