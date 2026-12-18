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

public import Papers.arxiv_1809_09782.ClosedVMonoidalForward

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Reverse Construction `T // F` for Closed `V`-Monoidal Categories (Section 6.4)

This module formalizes Section 6.4 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
given a closed (resp. biclosed) monoidal category `T`, a strongly unital oplax braided functor
`FZ : V ⥤ DrinfeldCenter T`, and an adjunction `adj : FZ ⋙ DrinfeldCenter.forget T ⊣ R`, we build:
- The strongly unital oplax right `V`-module `CenterOplaxMod FZ` on `T` (Remark 6.14);
- The `V`-monoidal category `CenterQuotient FZ adj` (written `T // F` in the paper);
- The strong monoidal equivalence `centerQuotientForgetEquiv : T ≌ ForgetEnrichment V (T // F)`;
- The left adjoint `centerQuotientRepUnitAdj` to `repFunctor V (T // F) (vUnit V)`;
- The enriched internal hom `centerQuotientIhom a` (Definition 6.15), Lemma 6.16, and
  Proposition 6.17 (`centerQuotientVTensorLeftVAdj` / `centerQuotient_isClosedVMonoidal`);
- The right-closed twin `centerQuotientRightIhom a`, `centerQuotientVTensorRightVAdj`, and
  `centerQuotient_isBiclosedVMonoidal` when `T` is biclosed.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory EnrichedCategory
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal

universe vV uV vT uT

/-! ### Helper: Drinfeld center half-braiding and oplax functor identities -/

section DrinfeldOplaxHelpers

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal]

/-- The underlying functor `F = FZ ⋙ DrinfeldCenter.forget T : V ⥤ T`. -/
@[expose]
def centerForgetComp : V ⥤ T :=
  FZ ⋙ DrinfeldCenter.forget T

/-- Underlying oplax unit morphism `η_F : F(1_V) ⟶ 1_T`. -/
@[expose]
noncomputable def cEta : (centerForgetComp FZ).obj (𝟙_ V) ⟶ 𝟙_ T :=
  (η FZ).toCenterHom.f

/-- Underlying oplax comultiplication `δ_{u, v} : F(u ⊗ v) ⟶ F(u) ⊗ F(v)`. -/
@[expose]
noncomputable def cDelta (u v : V) :
    (centerForgetComp FZ).obj (u ⊗ v) ⟶
      (centerForgetComp FZ).obj u ⊗ (centerForgetComp FZ).obj v :=
  (δ FZ u v).toCenterHom.f

/-- Right half-braiding `e_{a, F(v)} : a ⊗ F(v) ≅ F(v) ⊗ a` inherited from `FZ`. -/
@[expose]
def cHalfBraid (v : V) (a : T) :
    a ⊗ (centerForgetComp FZ).obj v ≅ (centerForgetComp FZ).obj v ⊗ a :=
  (FZ.obj v).halfBraiding a

instance cEta_isIso [IsIso (η FZ)] : IsIso (cEta FZ) :=
  inferInstanceAs (IsIso ((DrinfeldCenter.forget T).map (η FZ)))

@[reassoc]
lemma cDelta_natural_left {u₁ u₂ : V} (f : u₁ ⟶ u₂) (v : V) :
    (centerForgetComp FZ).map (f ▷ v) ≫ cDelta FZ u₂ v =
      cDelta FZ u₁ v ≫ ((centerForgetComp FZ).map f ▷ (centerForgetComp FZ).obj v) :=
  (congrArg (fun k => k.toCenterHom.f) (δ_natural_left FZ f v)).symm

@[reassoc]
lemma cDelta_natural_right (u : V) {v₁ v₂ : V} (g : v₁ ⟶ v₂) :
    (centerForgetComp FZ).map (u ◁ g) ≫ cDelta FZ u v₂ =
      cDelta FZ u v₁ ≫ ((centerForgetComp FZ).obj u ◁ (centerForgetComp FZ).map g) :=
  (congrArg (fun k => k.toCenterHom.f) (δ_natural_right FZ u g)).symm

@[reassoc]
lemma cDelta_natural {u₁ u₂ v₁ v₂ : V} (f : u₁ ⟶ u₂) (g : v₁ ⟶ v₂) :
    (centerForgetComp FZ).map (f ⊗ₘ g) ≫ cDelta FZ u₂ v₂ =
      cDelta FZ u₁ v₁ ≫ ((centerForgetComp FZ).map f ⊗ₘ (centerForgetComp FZ).map g) := by
  rw [tensorHom_def, Functor.map_comp, Category.assoc, cDelta_natural_right,
    cDelta_natural_left_assoc, ← tensorHom_def]

@[reassoc]
lemma cDelta_assoc (u v w : V) :
    (centerForgetComp FZ).map (α_ u v w).hom ≫ cDelta FZ u (v ⊗ w) ≫
        ((centerForgetComp FZ).obj u ◁ cDelta FZ v w) =
      cDelta FZ (u ⊗ v) w ≫ (cDelta FZ u v ▷ (centerForgetComp FZ).obj w) ≫
        (α_ ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)
          ((centerForgetComp FZ).obj w)).hom :=
  (congrArg (fun k => k.toCenterHom.f) (oplax_associativity FZ u v w)).symm

@[reassoc]
lemma cDelta_left_unitality (v : V) :
    (centerForgetComp FZ).map (λ_ v).inv ≫ cDelta FZ (𝟙_ V) v ≫
        (cEta FZ ▷ (centerForgetComp FZ).obj v) =
      (λ_ ((centerForgetComp FZ).obj v)).inv := by
  have h := congrArg (fun k => k.toCenterHom.f) (oplax_left_unitality FZ v)
  have hlu : (λ_ (FZ.obj v)).inv.toCenterHom.f = (λ_ ((centerForgetComp FZ).obj v)).inv := by
    have h1 : (λ_ (FZ.obj v)).inv.toCenterHom.f ≫ (λ_ ((centerForgetComp FZ).obj v)).hom =
        𝟙 ((centerForgetComp FZ).obj v) :=
      congrArg (fun k => k.toCenterHom.f) (λ_ (FZ.obj v)).inv_hom_id
    exact (cancel_mono (λ_ ((centerForgetComp FZ).obj v)).hom).mp
      (h1.trans (λ_ ((centerForgetComp FZ).obj v)).inv_hom_id.symm)
  exact h.symm.trans hlu

@[reassoc]
lemma cDelta_right_unitality (u : V) :
    (centerForgetComp FZ).map (ρ_ u).inv ≫ cDelta FZ u (𝟙_ V) ≫
        ((centerForgetComp FZ).obj u ◁ cEta FZ) =
      (ρ_ ((centerForgetComp FZ).obj u)).inv := by
  have h := congrArg (fun k => k.toCenterHom.f) (oplax_right_unitality FZ u)
  have hru : (ρ_ (FZ.obj u)).inv.toCenterHom.f = (ρ_ ((centerForgetComp FZ).obj u)).inv := by
    have h1 : (ρ_ (FZ.obj u)).inv.toCenterHom.f ≫ (ρ_ ((centerForgetComp FZ).obj u)).hom =
        𝟙 ((centerForgetComp FZ).obj u) :=
      congrArg (fun k => k.toCenterHom.f) (ρ_ (FZ.obj u)).inv_hom_id
    exact (cancel_mono (ρ_ ((centerForgetComp FZ).obj u)).hom).mp
      (h1.trans (ρ_ ((centerForgetComp FZ).obj u)).inv_hom_id.symm)
  exact h.symm.trans hru

@[reassoc]
lemma cDelta_braided [BraidedCategory V] [FZ.OplaxBraided] (u v : V) :
    (centerForgetComp FZ).map (β_ u v).hom ≫ cDelta FZ v u =
      cDelta FZ u v ≫ (cHalfBraid FZ v ((centerForgetComp FZ).obj u)).hom := by
  have h := congrArg (fun k => k.toCenterHom.f) (Functor.OplaxBraided.braided (F := FZ) u v)
  simp only [DrinfeldCenter.comp_toCenterHom, Center.comp_f, DrinfeldCenter.braiding_hom_f] at h
  exact h

@[reassoc]
lemma cEta_comm_halfBraid (a : T) :
    (a ◁ cEta FZ) ≫ (ρ_ a).hom ≫ (λ_ a).inv =
      (cHalfBraid FZ (𝟙_ V) a).hom ≫ (cEta FZ ▷ a) :=
  DrinfeldCenter.hom_comm_halfBraiding (η FZ) a

@[reassoc]
lemma cDelta_comm_halfBraid (u v : V) (a : T) :
    (a ◁ cDelta FZ u v) ≫
        (α_ a ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)).inv ≫
        ((cHalfBraid FZ u a).hom ▷ (centerForgetComp FZ).obj v) ≫
        (α_ ((centerForgetComp FZ).obj u) a ((centerForgetComp FZ).obj v)).hom ≫
        ((centerForgetComp FZ).obj u ◁ (cHalfBraid FZ v a).hom) ≫
        (α_ ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v) a).inv =
      (cHalfBraid FZ (u ⊗ v) a).hom ≫ (cDelta FZ u v ▷ a) := by
  have h := DrinfeldCenter.hom_comm_halfBraiding (δ FZ u v) a
  rwa [DrinfeldCenter.tensorObj_halfBraiding_hom] at h

omit [MonoidalCategory V] [FZ.OplaxMonoidal] in
@[reassoc]
lemma cHalfBraid_natural_V {u v : V} (f : u ⟶ v) (a : T) :
    (a ◁ (centerForgetComp FZ).map f) ≫ (cHalfBraid FZ v a).hom =
      (cHalfBraid FZ u a).hom ≫ ((centerForgetComp FZ).map f ▷ a) :=
  DrinfeldCenter.hom_comm_halfBraiding (FZ.map f) a

omit [MonoidalCategory V] [FZ.OplaxMonoidal] in
@[reassoc]
lemma cHalfBraid_natural_T (v : V) {a b : T} (f : a ⟶ b) :
    (f ▷ (centerForgetComp FZ).obj v) ≫ (cHalfBraid FZ v b).hom =
      (cHalfBraid FZ v a).hom ≫ ((centerForgetComp FZ).obj v ◁ f) :=
  (FZ.obj v).halfBraiding_naturality f

omit [MonoidalCategory V] [FZ.OplaxMonoidal] in
@[reassoc]
lemma cHalfBraid_monoidal (v : V) (a b : T) :
    (cHalfBraid FZ v (a ⊗ b)).hom =
      (α_ a b ((centerForgetComp FZ).obj v)).hom ≫ (a ◁ (cHalfBraid FZ v b).hom) ≫
        (α_ a ((centerForgetComp FZ).obj v) b).inv ≫ ((cHalfBraid FZ v a).hom ▷ b) ≫
        (α_ ((centerForgetComp FZ).obj v) a b).hom :=
  (FZ.obj v).halfBraiding_monoidal a b

omit [MonoidalCategory V] [FZ.OplaxMonoidal] in
@[reassoc]
lemma cHalfBraid_unit (v : V) :
    (cHalfBraid FZ v (𝟙_ T)).hom =
      (λ_ ((centerForgetComp FZ).obj v)).hom ≫ (ρ_ ((centerForgetComp FZ).obj v)).inv := by
  let X : T := (centerForgetComp FZ).obj v
  let e1 : 𝟙_ T ⊗ X ≅ X ⊗ 𝟙_ T := cHalfBraid FZ v (𝟙_ T)
  have hmon : (cHalfBraid FZ v (𝟙_ T ⊗ 𝟙_ T)).hom =
      (α_ (𝟙_ T) (𝟙_ T) X).hom ≫ (𝟙_ T ◁ e1.hom) ≫
        (α_ (𝟙_ T) X (𝟙_ T)).inv ≫ (e1.hom ▷ 𝟙_ T) ≫ (α_ X (𝟙_ T) (𝟙_ T)).hom :=
    cHalfBraid_monoidal FZ v (𝟙_ T) (𝟙_ T)
  have hnat : ((λ_ (𝟙_ T)).hom ▷ X) ≫ e1.hom =
      (cHalfBraid FZ v (𝟙_ T ⊗ 𝟙_ T)).hom ≫ (X ◁ (λ_ (𝟙_ T)).hom) :=
    cHalfBraid_natural_T FZ v (λ_ (𝟙_ T)).hom
  rw [hmon] at hnat
  have h1 := congrArg (fun k => (λ_ X).inv ≫ (λ_ (𝟙_ T ⊗ X)).inv ≫ (α_ (𝟙_ T) (𝟙_ T) X).inv ≫
    k ≫ (ρ_ X).hom) hnat
  have hL : (λ_ X).inv ≫ (λ_ (𝟙_ T ⊗ X)).inv ≫ (α_ (𝟙_ T) (𝟙_ T) X).inv ≫
        (((λ_ (𝟙_ T)).hom ▷ X) ≫ e1.hom) ≫ (ρ_ X).hom =
      (λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom := by
    have hp : (λ_ X).inv ≫ (λ_ (𝟙_ T ⊗ X)).inv ≫ (α_ (𝟙_ T) (𝟙_ T) X).inv ≫
        ((λ_ (𝟙_ T)).hom ▷ X) = (λ_ X).inv := by monoidal
    simp only [Category.assoc, reassoc_of% hp]
  have hR : (λ_ X).inv ≫ (λ_ (𝟙_ T ⊗ X)).inv ≫ (α_ (𝟙_ T) (𝟙_ T) X).inv ≫
        ((α_ (𝟙_ T) (𝟙_ T) X).hom ≫ (𝟙_ T ◁ e1.hom) ≫ (α_ (𝟙_ T) X (𝟙_ T)).inv ≫
          (e1.hom ▷ 𝟙_ T) ≫ (α_ X (𝟙_ T) (𝟙_ T)).hom ≫ (X ◁ (λ_ (𝟙_ T)).hom)) ≫ (ρ_ X).hom =
      ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom) ≫ ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom) := by
    have ha : (α_ X (𝟙_ T) (𝟙_ T)).hom ≫ (X ◁ (λ_ (𝟙_ T)).hom) ≫ (ρ_ X).hom =
        (ρ_ (X ⊗ 𝟙_ T)).hom ≫ (ρ_ X).hom := by monoidal
    have hb : (λ_ (X ⊗ 𝟙_ T)).inv ≫ (α_ (𝟙_ T) X (𝟙_ T)).inv =
        (ρ_ X).hom ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ T ⊗ X)).inv := by monoidal
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [ha, ← leftUnitor_inv_naturality_assoc e1.hom, reassoc_of% hb,
      ← rightUnitor_inv_naturality_assoc e1.hom, Iso.inv_hom_id_assoc]
  rw [hL] at h1
  have h1' : (λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom =
      ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom) ≫ ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom) := by
    simp only [Category.assoc] at h1 hR ⊢
    exact h1.trans hR
  have h1'' : (λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom = 𝟙 X := by
    have hiso : IsIso ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom) := inferInstance
    exact (cancel_epi ((λ_ X).inv ≫ e1.hom ≫ (ρ_ X).hom)).mp (by
      rw [Category.comp_id]; exact h1'.symm)
  have h2 := congrArg (fun k => (λ_ X).hom ≫ k ≫ (ρ_ X).inv) h1''
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp] at h2
  exact h2

end DrinfeldOplaxHelpers

/-! ### Oplax Right `V`-Module Structure on `T` (Remark 6.14) -/

section CenterOplaxModule

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T]

/-- Type alias of `T` carrying the oplax right `V`-module structure `a ◁ v := a ⊗ F(v)` induced by
an oplax monoidal functor `FZ : V ⥤ DrinfeldCenter T`. -/
@[expose]
def CenterOplaxMod (_FZ : V ⥤ DrinfeldCenter T) : Type uT := T

/-- Wrap an object of `T` into `CenterOplaxMod FZ`. -/
@[expose]
def CenterOplaxMod.of (FZ : V ⥤ DrinfeldCenter T) (a : T) : CenterOplaxMod FZ := a

/-- Unwrap an object of `CenterOplaxMod FZ` into `T`. -/
@[expose]
def CenterOplaxMod.to (FZ : V ⥤ DrinfeldCenter T) (a : CenterOplaxMod FZ) : T := a

variable (FZ : V ⥤ DrinfeldCenter T)

omit [MonoidalCategory V] in
instance centerOplaxModCategory : Category.{vT} (CenterOplaxMod FZ) :=
  inferInstanceAs (Category.{vT} T)

omit [MonoidalCategory V] in
instance centerOplaxModMonoidal : MonoidalCategory (CenterOplaxMod FZ) :=
  inferInstanceAs (MonoidalCategory T)

/-- Remark 6.14 (`rem:OplaxVModuleStructureOfT`): the oplax right `V`-module structure on `T`
given by `a ◁ v = a ⊗ F(v)`, `α_{a,u,v} = (a ◁ δ_{u,v}) ≫ α⁻¹`, `ρ_a = (a ◁ η_F) ≫ ρ_a`. -/
noncomputable instance centerOplaxModOplaxRightModule
    [FZ.OplaxMonoidal] :
    OplaxRightModule V (CenterOplaxMod FZ) where
  actObj a v := CenterOplaxMod.of FZ (CenterOplaxMod.to FZ a ⊗ (centerForgetComp FZ).obj v)
  actWhiskerRight {m₁ m₂} f v :=
    (f : CenterOplaxMod.to FZ m₁ ⟶ CenterOplaxMod.to FZ m₂) ▷ (centerForgetComp FZ).obj v
  actWhiskerLeft a {_ _} g := CenterOplaxMod.to FZ a ◁ (centerForgetComp FZ).map g
  id_actWhiskerRight a v := id_whiskerRight (CenterOplaxMod.to FZ a) ((centerForgetComp FZ).obj v)
  comp_actWhiskerRight {m₁ m₂ m₃} f g v :=
    comp_whiskerRight (f : CenterOplaxMod.to FZ m₁ ⟶ CenterOplaxMod.to FZ m₂)
      (g : CenterOplaxMod.to FZ m₂ ⟶ CenterOplaxMod.to FZ m₃) ((centerForgetComp FZ).obj v)
  actWhiskerLeft_id a v := by
    -- Unfold `actWhiskerLeft` as left whiskering by `a` on `(centerForgetComp FZ).map`.
    change CenterOplaxMod.to FZ a ◁ (centerForgetComp FZ).map (𝟙 v) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, whiskerLeft_id]
  actWhiskerLeft_comp a {_ _ _} f g := by
    -- Unfold `actWhiskerLeft` as left whiskering by `a` on `(centerForgetComp FZ).map`.
    change CenterOplaxMod.to FZ a ◁ (centerForgetComp FZ).map (f ≫ g) = _
    rw [CategoryTheory.Functor.map_comp, whiskerLeft_comp]
    rfl
  act_exchange {m₁ m₂} {_ _} f g :=
    (whisker_exchange (f : CenterOplaxMod.to FZ m₁ ⟶ CenterOplaxMod.to FZ m₂)
      ((centerForgetComp FZ).map g)).symm
  oplaxAssoc a u v :=
    (CenterOplaxMod.to FZ a ◁ cDelta FZ u v) ≫
      (α_ (CenterOplaxMod.to FZ a) ((centerForgetComp FZ).obj u)
        ((centerForgetComp FZ).obj v)).inv
  oplaxUnit a :=
    (CenterOplaxMod.to FZ a ◁ cEta FZ) ≫ (ρ_ (CenterOplaxMod.to FZ a)).hom
  oplaxAssoc_natural_left {m₁ m₂} f u v := by
    let a₁ : T := CenterOplaxMod.to FZ m₁
    let a₂ : T := CenterOplaxMod.to FZ m₂
    let f' : a₁ ⟶ a₂ := f
    -- Unfold `oplaxAssoc` and action whiskering in `T`.
    change (f' ▷ _) ≫ (a₂ ◁ cDelta FZ u v) ≫ (α_ a₂ _ _).inv =
      ((a₁ ◁ cDelta FZ u v) ≫ (α_ a₁ _ _).inv) ≫ ((f' ▷ _) ▷ _)
    rw [← whisker_exchange_assoc, Category.assoc, associator_inv_naturality_left]
  oplaxAssoc_natural_mid a {_ _} f v := by
    let a' : T := CenterOplaxMod.to FZ a
    -- Unfold `oplaxAssoc` and action whiskering in `T`.
    change (a' ◁ (centerForgetComp FZ).map (f ▷ v)) ≫
        (a' ◁ cDelta FZ _ v) ≫ (α_ a' _ _).inv =
      ((a' ◁ cDelta FZ _ v) ≫ (α_ a' _ _).inv) ≫
        ((a' ◁ (centerForgetComp FZ).map f) ▷ _)
    rw [← whiskerLeft_comp_assoc, cDelta_natural_left, whiskerLeft_comp_assoc, Category.assoc,
      associator_inv_naturality_middle]
  oplaxAssoc_natural_right a u {_ _} g := by
    let a' : T := CenterOplaxMod.to FZ a
    -- Unfold `oplaxAssoc` and action whiskering in `T`.
    change (a' ◁ (centerForgetComp FZ).map (u ◁ g)) ≫
        (a' ◁ cDelta FZ u _) ≫ (α_ a' _ _).inv =
      ((a' ◁ cDelta FZ u _) ≫ (α_ a' _ _).inv) ≫
        (_ ◁ (centerForgetComp FZ).map g)
    rw [← whiskerLeft_comp_assoc, cDelta_natural_right, whiskerLeft_comp_assoc, Category.assoc,
      associator_inv_naturality_right]
  oplaxUnit_natural {m₁ m₂} f := by
    let a₁ : T := CenterOplaxMod.to FZ m₁
    let a₂ : T := CenterOplaxMod.to FZ m₂
    let f' : a₁ ⟶ a₂ := f
    -- Unfold `oplaxUnit` and action whiskering in `T`.
    change (f' ▷ _) ≫ (a₂ ◁ cEta FZ) ≫ (ρ_ a₂).hom = ((a₁ ◁ cEta FZ) ≫ (ρ_ a₁).hom) ≫ f'
    rw [← whisker_exchange_assoc, Category.assoc, rightUnitor_naturality]
  oplax_associativity a u v w := by
    let a' : T := CenterOplaxMod.to FZ a
    let fu := (centerForgetComp FZ).obj u
    let fv := (centerForgetComp FZ).obj v
    let fw := (centerForgetComp FZ).obj w
    -- Unfold `oplaxAssoc` and action whiskering in `T`.
    change (a' ◁ (centerForgetComp FZ).map (α_ u v w).hom) ≫
        ((a' ◁ cDelta FZ u (v ⊗ w)) ≫ (α_ a' fu _).inv) ≫
        (((a' ⊗ fu) ◁ cDelta FZ v w) ≫ (α_ (a' ⊗ fu) fv fw).inv) =
      ((a' ◁ cDelta FZ (u ⊗ v) w) ≫ (α_ a' _ fw).inv) ≫
        (((a' ◁ cDelta FZ u v) ≫ (α_ a' fu fv).inv) ▷ fw)
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _), cDelta_assoc,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, comp_whiskerRight]
    have hclean : (a' ◁ (cDelta FZ u v ▷ fw)) ≫ (a' ◁ (α_ fu fv fw).hom) ≫
          (α_ a' fu (fv ⊗ fw)).inv ≫ (α_ (a' ⊗ fu) fv fw).inv =
        (α_ a' ((centerForgetComp FZ).obj (u ⊗ v)) fw).inv ≫
          ((a' ◁ cDelta FZ u v) ▷ fw) ≫ ((α_ a' fu fv).inv ▷ fw) := by
      have hpent : (a' ◁ (α_ fu fv fw).hom) ≫ (α_ a' fu (fv ⊗ fw)).inv ≫
            (α_ (a' ⊗ fu) fv fw).inv =
          (α_ a' (fu ⊗ fv) fw).inv ≫ ((α_ a' fu fv).inv ▷ fw) := by monoidal
      rw [hpent, ← associator_inv_naturality_middle_assoc]
    rw [hclean]
  oplax_left_unitality a v := by
    let a' : T := CenterOplaxMod.to FZ a
    let fv := (centerForgetComp FZ).obj v
    -- Unfold `oplaxAssoc` and `oplaxUnit` in `T`.
    change ((a' ◁ cDelta FZ (𝟙_ V) v) ≫ (α_ a' _ fv).inv) ≫
        (((a' ◁ cEta FZ) ≫ (ρ_ a').hom) ▷ fv) =
      a' ◁ (centerForgetComp FZ).map (λ_ v).hom
    have hinv : (a' ◁ (centerForgetComp FZ).map (λ_ v).inv) ≫
          ((a' ◁ cDelta FZ (𝟙_ V) v) ≫ (α_ a' _ fv).inv) ≫
          (((a' ◁ cEta FZ) ≫ (ρ_ a').hom) ▷ fv) =
        𝟙 (a' ⊗ fv) := by
      simp only [Category.assoc]
      rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
        ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
        Category.assoc ((centerForgetComp FZ).map _), cDelta_left_unitality]
      monoidal
    apply (cancel_epi (a' ◁ (centerForgetComp FZ).map (λ_ v).inv)).mp
    rw [hinv, ← whiskerLeft_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, whiskerLeft_id]
  oplax_right_unitality a u := by
    let a' : T := CenterOplaxMod.to FZ a
    let fu := (centerForgetComp FZ).obj u
    -- Unfold `oplaxAssoc` and `oplaxUnit` in `T`.
    change ((a' ◁ cDelta FZ u (𝟙_ V)) ≫ (α_ a' fu _).inv) ≫
        ((a' ⊗ fu) ◁ cEta FZ) ≫ (ρ_ (a' ⊗ fu)).hom =
      a' ◁ (centerForgetComp FZ).map (ρ_ u).hom
    have hinv : (a' ◁ (centerForgetComp FZ).map (ρ_ u).inv) ≫
          ((a' ◁ cDelta FZ u (𝟙_ V)) ≫ (α_ a' fu _).inv) ≫
          ((a' ⊗ fu) ◁ cEta FZ) ≫ (ρ_ (a' ⊗ fu)).hom =
        𝟙 (a' ⊗ fu) := by
      simp only [Category.assoc]
      rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _),
        cDelta_right_unitality]
      monoidal
    apply (cancel_epi (a' ◁ (centerForgetComp FZ).map (ρ_ u).inv)).mp
    rw [hinv, ← whiskerLeft_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, whiskerLeft_id]

instance centerOplaxMod_stronglyUnital [FZ.OplaxMonoidal] [IsIso (η FZ)] :
    OplaxRightModule.IsStronglyUnital V (CenterOplaxMod FZ) where
  isIso_oplaxUnit a := by
    -- Unfold `oplaxUnit` as `(a ◁ cEta FZ) ≫ (ρ_ a).hom`, which is a composition of isos.
    change IsIso ((CenterOplaxMod.to FZ a ◁ cEta FZ) ≫ (ρ_ (CenterOplaxMod.to FZ a)).hom)
    infer_instance

end CenterOplaxModule

/-! ### The `V`-Monoidal Category `T // F` (`CenterQuotient`) -/

section CenterQuotientDef

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [MonoidalClosed T]
variable (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
variable {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)

/-- Right adjoint `R_a = [a, -] ⋙ R` to `a ◁ - = F ⋙ (a ⊗ -)` on `CenterOplaxMod FZ`. -/
@[expose]
def qRightAdj (R : T ⥤ V) (a : CenterOplaxMod FZ) : CenterOplaxMod FZ ⥤ V :=
  (ihom (CenterOplaxMod.to FZ a) ⋙ R : T ⥤ V)

/-- Adjunction `a ◁ - ⊣ [a, -] ⋙ R` (`eq:V-T Adjunction Closed`). -/
noncomputable def qAdjL {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R) (a : CenterOplaxMod FZ) :
    OplaxRightModule.actFunctor (V := V) a ⊣ qRightAdj FZ R a :=
  (adj.comp (ihom.adjunction (CenterOplaxMod.to FZ a))).ofNatIsoLeft
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      -- Unfold functor maps on the identity isomorphism components.
      change (CenterOplaxMod.to FZ a ◁ (centerForgetComp FZ).map _) ≫ 𝟙 _ =
        𝟙 _ ≫ (CenterOplaxMod.to FZ a ◁ (centerForgetComp FZ).map _)
      rw [Category.comp_id, Category.id_comp]))

/-- The `V`-monoidal category `T // F` of Section 6.4, built on
`EnrichedOfOplax V (CenterOplaxMod FZ)`. -/
@[expose]
def CenterQuotient (_FZ : V ⥤ DrinfeldCenter T)
    {_R : T ⥤ V} (_adj : centerForgetComp _FZ ⊣ _R) : Type uT :=
  EnrichedOfOplax V (CenterOplaxMod _FZ)

/-- Wrap an object of `T` into `CenterQuotient FZ adj`. -/
@[expose]
def CenterQuotient.of (a : T) : CenterQuotient FZ adj :=
  EnrichedOfOplax.of V (CenterOplaxMod.of FZ a)

/-- Unwrap an object of `CenterQuotient FZ adj` into `T`. -/
@[expose]
def CenterQuotient.to (a : CenterQuotient FZ adj) : T :=
  CenterOplaxMod.to FZ (EnrichedOfOplax.to V a)

/-- Enriched category structure on `T // F`, inherited from `enrichedOfOplaxRightModule`. -/
noncomputable instance centerQuotientEnriched :
    EnrichedCategory V (CenterQuotient FZ adj) :=
  enrichedOfOplaxRightModule (V := V) (M := CenterOplaxMod FZ) (qRightAdj FZ R) (qAdjL FZ adj)

/-- Typed counit `ε^{T // F}_{a → b} : a ⊗ F(T//F(a → b)) ⟶ b`. -/
@[expose]
noncomputable def qCounit (a b : T) :
    a ⊗ (centerForgetComp FZ).obj (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b) ⟶
      b :=
  modCounit (qAdjL FZ adj) (CenterOplaxMod.of FZ a) (CenterOplaxMod.of FZ b)

/-- Typed mate taking `f : a ⊗ F(v) ⟶ b` to `v ⟶ (T//F)(a → b)`. -/
@[expose]
noncomputable def qMate {a b : T} {v : V} (f : a ⊗ (centerForgetComp FZ).obj v ⟶ b) :
    v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b) :=
  modMate (qAdjL FZ adj) (a := CenterOplaxMod.of FZ a) (b := CenterOplaxMod.of FZ b) f

/-- Typed inverse mate taking `g : v ⟶ (T//F)(a → b)` to `a ⊗ F(v) ⟶ b`. -/
@[expose]
noncomputable def qMateSymm {a b : T} {v : V}
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) :
    a ⊗ (centerForgetComp FZ).obj v ⟶ b :=
  modMateSymm (qAdjL FZ adj) (a := CenterOplaxMod.of FZ a) (b := CenterOplaxMod.of FZ b) g

section QMateLemmas

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)]

lemma qMateSymm_eq {a b : T} {v : V}
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) :
    qMateSymm FZ adj g = (a ◁ (centerForgetComp FZ).map g) ≫ qCounit FZ adj a b :=
  rfl

lemma qMateSymm_injective {a b : T} {v : V}
    {g₁ g₂ : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)}
    (h : qMateSymm FZ adj g₁ = qMateSymm FZ adj g₂) : g₁ = g₂ :=
  modMateSymm_injective (qAdjL FZ adj) h

@[simp]
lemma qMateSymm_qMate {a b : T} {v : V} (f : a ⊗ (centerForgetComp FZ).obj v ⟶ b) :
    qMateSymm FZ adj (qMate FZ adj f) = f :=
  modMateSymm_modMate (qAdjL FZ adj) f

@[simp]
lemma qMate_qMateSymm {a b : T} {v : V}
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) :
    qMate FZ adj (qMateSymm FZ adj g) = g :=
  modMate_modMateSymm (qAdjL FZ adj) g

@[simp]
lemma qMateSymm_id (a b : T) :
    qMateSymm FZ adj (𝟙 (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) =
      qCounit FZ adj a b :=
  modMateSymm_id (qAdjL FZ adj) _ _

lemma qMateSymm_comp_left {a b : T} {u v : V} (h : u ⟶ v)
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) :
    qMateSymm FZ adj (h ≫ g) = (a ◁ (centerForgetComp FZ).map h) ≫ qMateSymm FZ adj g :=
  modMateSymm_comp_left (qAdjL FZ adj) h g

lemma qMateSymm_comp_right {a b c : T} {v : V}
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) (k : b ⟶ c) :
    qMateSymm FZ adj (g ≫ (qRightAdj FZ R (CenterOplaxMod.of FZ a)).map k) =
      qMateSymm FZ adj g ≫ k :=
  modMateSymm_comp_right (qAdjL FZ adj) g k

@[simp]
lemma qMateSymm_eId (a : T) :
    qMateSymm FZ adj (eId V (CenterQuotient.of FZ adj a)) =
      (a ◁ cEta FZ) ≫ (ρ_ a).hom :=
  modMateSymm_modMate (qAdjL FZ adj) _

@[simp]
lemma qMateSymm_eComp (a b c : T) :
    qMateSymm FZ adj (eComp V (CenterQuotient.of FZ adj a)
        (CenterQuotient.of FZ adj b) (CenterQuotient.of FZ adj c)) =
      (a ◁ cDelta FZ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)
          (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c)) ≫
        (α_ a _ _).inv ≫ (qCounit FZ adj a b ▷ _) ≫ qCounit FZ adj b c :=
  (modMateSymm_modMate (qAdjL FZ adj) _).trans (Category.assoc _ _ _)

/-- Map a morphism `f : a ⟶ b` in `T` to `1_V ⟶ (T//F)(a → b)`. -/
@[expose]
noncomputable def qHomToV {a b : T} (f : a ⟶ b) :
    𝟙_ V ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b) :=
  oplaxHomToV (qRightAdj FZ R) (qAdjL FZ adj) f

@[simp]
lemma qMateSymm_qHomToV {a b : T} (f : a ⟶ b) :
    qMateSymm FZ adj (qHomToV FZ adj f) = (a ◁ cEta FZ) ≫ (ρ_ a).hom ≫ f :=
  (modMateSymm_modMate (qAdjL FZ adj) (a := CenterOplaxMod.of FZ a)
    (b := CenterOplaxMod.of FZ b) _).trans (Category.assoc _ _ _)

lemma qHomToV_id (a : T) :
    qHomToV FZ adj (𝟙 a) = eId V (CenterQuotient.of FZ adj a) :=
  oplaxHomToV_id (qRightAdj FZ R) (qAdjL FZ adj) a

lemma qHomToV_comp {a b c : T} (f : a ⟶ b) (g : b ⟶ c) :
    (λ_ (𝟙_ V)).inv ≫ (qHomToV FZ adj f ⊗ₘ qHomToV FZ adj g) ≫
        eComp V (CenterQuotient.of FZ adj a) (CenterQuotient.of FZ adj b)
          (CenterQuotient.of FZ adj c) =
      qHomToV FZ adj (f ≫ g) :=
  oplaxHomToV_comp (qRightAdj FZ R) (qAdjL FZ adj) f g

lemma q_ePostComp_qHomToV {a b c : T} (f : b ⟶ c) :
    ePostComp (V := V) (CenterQuotient.of FZ adj a) (qHomToV FZ adj f) =
      (qRightAdj FZ R (CenterOplaxMod.of FZ a)).map f :=
  ePostComp_oplaxHomToV (qRightAdj FZ R) (qAdjL FZ adj) f

lemma qMateSymm_comp_ePostComp {a b c : T} {v : V}
    (g : v ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b)) (f : b ⟶ c) :
    qMateSymm FZ adj (g ≫ ePostComp (V := V) (CenterQuotient.of FZ adj a) (qHomToV FZ adj f)) =
      qMateSymm FZ adj g ≫ f := by
  rw [q_ePostComp_qHomToV]
  exact qMateSymm_comp_right FZ adj g f

lemma qMateSymm_comp_ePreComp {a b c : T} {v : V} (f : a ⟶ b)
    (g : v ⟶ (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c)) :
    qMateSymm FZ adj (g ≫ ePreComp (V := V) (qHomToV FZ adj f) (CenterQuotient.of FZ adj c)) =
      (f ▷ (centerForgetComp FZ).obj v) ≫ qMateSymm FZ adj g := by
  have h : ePreComp (V := V) (qHomToV FZ adj f) (CenterQuotient.of FZ adj c) =
      qMate FZ adj ((f ▷ _) ≫ qCounit FZ adj b c) :=
    ePreComp_oplaxHomToV (qRightAdj FZ R) (qAdjL FZ adj)
      (x := CenterOplaxMod.of FZ a) (y := CenterOplaxMod.of FZ b)
      (z := CenterOplaxMod.of FZ c) f
  rw [h, qMateSymm_comp_left, qMateSymm_qMate, whisker_exchange_assoc, qMateSymm_eq]

end QMateLemmas

/-- The enriched tensor map `(a ⟶[V] b) ⊗ (c ⟶[V] d) ⟶ (a ⊗ c ⟶[V] b ⊗ d)` on `T // F`. -/
noncomputable def qTensorHom (a b c d : T) :
    (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b) ⊗
      (CenterQuotient.of FZ adj c ⟶[V] CenterQuotient.of FZ adj d) ⟶
      (CenterQuotient.of FZ adj (a ⊗ c) ⟶[V] CenterQuotient.of FZ adj (b ⊗ d)) :=
  qMate FZ adj
    (((a ⊗ c) ◁ cDelta FZ _ _) ≫
      (α_ (a ⊗ c) _ _).inv ≫
      (((α_ a c _).hom ≫ (a ◁ (cHalfBraid FZ _ c).hom) ≫ (α_ a _ c).inv) ▷ _) ≫
      (α_ (a ⊗ _) c _).hom ≫
      (qCounit FZ adj a b ⊗ₘ qCounit FZ adj c d))

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
lemma qMateSymm_qTensorHom (a b c d : T) :
    qMateSymm FZ adj (qTensorHom FZ adj a b c d) =
      ((a ⊗ c) ◁ cDelta FZ _ _) ≫
        (α_ (a ⊗ c) _ _).inv ≫
        (((α_ a c _).hom ≫ (a ◁ (cHalfBraid FZ _ c).hom) ≫ (α_ a _ c).inv) ▷ _) ≫
        (α_ (a ⊗ _) c _).hom ≫
        (qCounit FZ adj a b ⊗ₘ qCounit FZ adj c d) :=
  qMateSymm_qMate FZ adj _

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Master evaluation formula for `qMateSymm ((g₁ ⊗ₘ g₂) ≫ qTensorHom)`: pushes `g₁, g₂` through
`cDelta`, `cHalfBraid`, and `qCounit` directly to `qMateSymm g₁ ⊗ₘ qMateSymm g₂`. -/
lemma qMateSymm_tensorHom_comp_qTensorHom {u v : V} {a b c d : T}
    (g₁ : u ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b))
    (g₂ : v ⟶ (CenterQuotient.of FZ adj c ⟶[V] CenterQuotient.of FZ adj d)) :
    qMateSymm FZ adj ((g₁ ⊗ₘ g₂) ≫ qTensorHom FZ adj a b c d) =
      ((a ⊗ c) ◁ cDelta FZ u v) ≫
        (α_ (a ⊗ c) ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)).inv ≫
        (((α_ a c ((centerForgetComp FZ).obj u)).hom ≫
          (a ◁ (cHalfBraid FZ u c).hom) ≫
          (α_ a ((centerForgetComp FZ).obj u) c).inv) ▷ (centerForgetComp FZ).obj v) ≫
        (α_ (a ⊗ (centerForgetComp FZ).obj u) c ((centerForgetComp FZ).obj v)).hom ≫
        (qMateSymm FZ adj g₁ ⊗ₘ qMateSymm FZ adj g₂) := by
  let fu := (centerForgetComp FZ).obj u
  let fv := (centerForgetComp FZ).obj v
  let mg₁ := (centerForgetComp FZ).map g₁
  let mg₂ := (centerForgetComp FZ).map g₂
  have hpush1 : (((a ⊗ c) ◁ mg₁) ▷ fv) ≫
        (((α_ a c _).hom ≫ (a ◁ (cHalfBraid FZ _ c).hom) ≫ (α_ a _ c).inv) ▷ fv) =
      (((α_ a c fu).hom ≫ (a ◁ (cHalfBraid FZ u c).hom) ≫ (α_ a fu c).inv) ▷ fv) ≫
        (((a ◁ mg₁) ▷ c) ▷ fv) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    congr 1
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, cHalfBraid_natural_V,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle]
    simp only [Category.assoc]
    rfl
  have hcore : (((a ⊗ c) ◁ mg₁) ▷ fv) ≫ (((a ⊗ c) ⊗ _) ◁ mg₂) ≫
        (((α_ a c _).hom ≫ (a ◁ (cHalfBraid FZ _ c).hom) ≫ (α_ a _ c).inv) ▷ _) ≫
        (α_ (a ⊗ _) c _).hom ≫ (qCounit FZ adj a b ⊗ₘ qCounit FZ adj c d) =
      (((α_ a c fu).hom ≫ (a ◁ (cHalfBraid FZ u c).hom) ≫ (α_ a fu c).inv) ▷ fv) ≫
        (α_ (a ⊗ fu) c fv).hom ≫ (qMateSymm FZ adj g₁ ⊗ₘ qMateSymm FZ adj g₂) := by
    rw [whisker_exchange_assoc (((α_ a c _).hom ≫ (a ◁ (cHalfBraid FZ _ c).hom) ≫
        (α_ a _ c).inv)) mg₂, reassoc_of% hpush1,
      associator_naturality_right_assoc, associator_naturality_left_assoc]
    have htf : ((a ◁ mg₁) ▷ (c ⊗ fv)) ≫ ((a ⊗ _) ◁ (c ◁ mg₂)) =
        ((a ◁ mg₁) ⊗ₘ (c ◁ mg₂)) := (tensorHom_def _ _).symm
    rw [← Category.assoc ((a ◁ mg₁) ▷ _), htf, tensorHom_comp_tensorHom,
      qMateSymm_eq, qMateSymm_eq]
  rw [qMateSymm_comp_left, qMateSymm_qTensorHom, ← whiskerLeft_comp_assoc, cDelta_natural,
    whiskerLeft_comp_assoc, tensorHom_def, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc, hcore]

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Master evaluation formula for `qMateSymm ((g₁ ⊗ₘ g₂) ≫ eComp)`. -/
lemma qMateSymm_tensorHom_comp_eComp {u v : V} {a b c : T}
    (g₁ : u ⟶ (CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b))
    (g₂ : v ⟶ (CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c)) :
    qMateSymm FZ adj ((g₁ ⊗ₘ g₂) ≫ eComp V (CenterQuotient.of FZ adj a)
        (CenterQuotient.of FZ adj b) (CenterQuotient.of FZ adj c)) =
      (a ◁ cDelta FZ u v) ≫
        (α_ a ((centerForgetComp FZ).obj u) ((centerForgetComp FZ).obj v)).inv ≫
        (qMateSymm FZ adj g₁ ▷ (centerForgetComp FZ).obj v) ≫
        qMateSymm FZ adj g₂ := by
  rw [qMateSymm_comp_left, qMateSymm_eComp, ← whiskerLeft_comp_assoc, cDelta_natural,
    whiskerLeft_comp_assoc, tensorHom_def, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc (qCounit FZ adj a b), ← comp_whiskerRight_assoc,
    qMateSymm_eq, qMateSymm_eq]

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Unit preservation for `qTensorHom`. -/
lemma qTensorHom_id (a b : T) :
    (λ_ (𝟙_ V)).inv ≫ (eId V (CenterQuotient.of FZ adj a) ⊗ₘ
        eId V (CenterQuotient.of FZ adj b)) ≫ qTensorHom FZ adj a a b b =
      eId V (CenterQuotient.of FZ adj (a ⊗ b)) := by
  let f1 := (centerForgetComp FZ).obj (𝟙_ V)
  apply qMateSymm_injective FZ adj
  rw [qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_eId, qMateSymm_eId,
    qMateSymm_eId]
  have hstep : (((α_ a b f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) b).hom) ≫ (α_ a f1 b).inv) ▷ f1) ≫
        (α_ (a ⊗ f1) b f1).hom ≫
        (((a ◁ cEta FZ) ≫ (ρ_ a).hom) ⊗ₘ ((b ◁ cEta FZ) ≫ (ρ_ b).hom)) =
      (((a ⊗ b) ◁ cEta FZ) ▷ f1) ≫
        ((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
          ((ρ_ a).hom ▷ b)) ▷ f1 ≫
        (α_ a b f1).hom ≫ (a ◁ ((b ◁ cEta FZ) ≫ (ρ_ b).hom)) := by
    rw [tensorHom_def, ← associator_naturality_left_assoc]
    have h1 : (((α_ a b f1).hom ≫ (a ◁ (cHalfBraid FZ (𝟙_ V) b).hom) ≫ (α_ a f1 b).inv) ▷ f1) ≫
          ((((a ◁ cEta FZ) ≫ (ρ_ a).hom) ▷ b) ▷ f1) =
        (((a ⊗ b) ◁ cEta FZ) ▷ f1) ≫
          (((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
            ((ρ_ a).hom ▷ b)) ▷ f1) := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
      simp only [Category.assoc]
      rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        ← cEta_comm_halfBraid, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
    rw [reassoc_of% h1]
  rw [hstep, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc ((centerForgetComp FZ).map _),
    cDelta_left_unitality]
  have hmid : (a ⊗ b) ◁ (λ_ f1).inv ≫ (α_ (a ⊗ b) (𝟙_ T) f1).inv ≫
        ((α_ a b (𝟙_ T)).hom ≫ (a ◁ ((ρ_ b).hom ≫ (λ_ b).inv)) ≫ (α_ a (𝟙_ T) b).inv ≫
          ((ρ_ a).hom ▷ b)) ▷ f1 ≫ (α_ a b f1).hom =
      (α_ a b f1).hom := by monoidal
  rw [reassoc_of% hmid, whiskerLeft_comp, ← associator_naturality_right_assoc]
  have hr : (α_ a b (𝟙_ T)).hom ≫ (a ◁ (ρ_ b).hom) = (ρ_ (a ⊗ b)).hom := by monoidal
  rw [hr]

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
/-- Tensor preservation for `qHomToV`: `qHomToV (f ⊗ₘ g) = (λ_ 1)⁻¹ ≫ (qHomToV f ⊗ₘ qHomToV g)
≫ qTensorHom`. -/
lemma qHomToV_tensorHom {a b c d : T} (f : a ⟶ b) (g : c ⟶ d) :
    (λ_ (𝟙_ V)).inv ≫ (qHomToV FZ adj f ⊗ₘ qHomToV FZ adj g) ≫ qTensorHom FZ adj a b c d =
      qHomToV FZ adj (f ⊗ₘ g) := by
  apply qMateSymm_injective FZ adj
  rw [qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_qHomToV,
    qMateSymm_qHomToV, qMateSymm_qHomToV]
  have hpull : ((((a ◁ cEta FZ) ≫ (ρ_ a).hom ≫ f) ⊗ₘ ((c ◁ cEta FZ) ≫ (ρ_ c).hom ≫ g))) =
      (((a ◁ cEta FZ) ≫ (ρ_ a).hom) ⊗ₘ ((c ◁ cEta FZ) ≫ (ρ_ c).hom)) ≫ (f ⊗ₘ g) := by
    rw [← Category.assoc (a ◁ cEta FZ), ← Category.assoc (c ◁ cEta FZ), tensorHom_comp_tensorHom]
  rw [hpull]
  have hid := congrArg (qMateSymm FZ adj) (qTensorHom_id FZ adj a c)
  rw [qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_eId, qMateSymm_eId,
    qMateSymm_eId] at hid
  simp only [← Category.assoc] at hid ⊢
  rw [hid]

omit [MonoidalClosed T] [IsIso (η FZ)] in
private lemma qTensorHom_comp_cDelta4 (u₁ u₂ v₁ v₂ : V) :
    (centerForgetComp FZ).map
        ((α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
          (u₁ ◁ ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫ (α_ u₂ v₁ v₂).hom)) ≫
          (α_ u₁ u₂ (v₁ ⊗ v₂)).inv) ≫
      cDelta FZ (u₁ ⊗ u₂) (v₁ ⊗ v₂) ≫ (cDelta FZ u₁ u₂ ⊗ₘ cDelta FZ v₁ v₂) =
    cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂) ≫ (cDelta FZ u₁ v₁ ⊗ₘ cDelta FZ u₂ v₂) ≫
      (α_ ((centerForgetComp FZ).obj u₁) ((centerForgetComp FZ).obj v₁)
        ((centerForgetComp FZ).obj u₂ ⊗ (centerForgetComp FZ).obj v₂)).hom ≫
      ((centerForgetComp FZ).obj u₁ ◁
        ((α_ ((centerForgetComp FZ).obj v₁) ((centerForgetComp FZ).obj u₂)
          ((centerForgetComp FZ).obj v₂)).inv ≫
        ((cHalfBraid FZ u₂ ((centerForgetComp FZ).obj v₁)).hom ▷
          (centerForgetComp FZ).obj v₂) ≫
        (α_ ((centerForgetComp FZ).obj u₂) ((centerForgetComp FZ).obj v₁)
          ((centerForgetComp FZ).obj v₂)).hom)) ≫
      (α_ ((centerForgetComp FZ).obj u₁) ((centerForgetComp FZ).obj u₂)
        ((centerForgetComp FZ).obj v₁ ⊗ (centerForgetComp FZ).obj v₂)).inv := by
  let fu₁ : T := (centerForgetComp FZ).obj u₁
  let fu₂ : T := (centerForgetComp FZ).obj u₂
  let fv₁ : T := (centerForgetComp FZ).obj v₁
  let fv₂ : T := (centerForgetComp FZ).obj v₂
  have hR : (centerForgetComp FZ).map (α_ u₁ u₂ (v₁ ⊗ v₂)).inv ≫
        cDelta FZ (u₁ ⊗ u₂) (v₁ ⊗ v₂) ≫
        (cDelta FZ u₁ u₂ ▷ (centerForgetComp FZ).obj (v₁ ⊗ v₂)) =
      cDelta FZ u₁ (u₂ ⊗ (v₁ ⊗ v₂)) ≫ (fu₁ ◁ cDelta FZ u₂ (v₁ ⊗ v₂)) ≫
        (α_ fu₁ fu₂ ((centerForgetComp FZ).obj (v₁ ⊗ v₂))).inv := by
    have ha := cDelta_assoc FZ u₁ u₂ (v₁ ⊗ v₂)
    have h1 := congrArg (fun k => (centerForgetComp FZ).map (α_ u₁ u₂ (v₁ ⊗ v₂)).inv ≫ k ≫
      (α_ ((centerForgetComp FZ).obj u₁) ((centerForgetComp FZ).obj u₂)
        ((centerForgetComp FZ).obj (v₁ ⊗ v₂))).inv) ha
    simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h1
    exact h1.symm
  have hL : cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂) ≫
        (cDelta FZ u₁ v₁ ▷ (centerForgetComp FZ).obj (u₂ ⊗ v₂)) =
      (centerForgetComp FZ).map (α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
        cDelta FZ u₁ (v₁ ⊗ (u₂ ⊗ v₂)) ≫ (fu₁ ◁ cDelta FZ v₁ (u₂ ⊗ v₂)) ≫
        (α_ fu₁ fv₁ ((centerForgetComp FZ).obj (u₂ ⊗ v₂))).inv := by
    have ha := cDelta_assoc FZ u₁ v₁ (u₂ ⊗ v₂)
    have h1 := congrArg (fun k => k ≫
      (α_ ((centerForgetComp FZ).obj u₁) ((centerForgetComp FZ).obj v₁)
        ((centerForgetComp FZ).obj (u₂ ⊗ v₂))).inv) ha
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    exact h1.symm
  have hmid : (centerForgetComp FZ).map ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫
          (α_ u₂ v₁ v₂).hom) ≫
        cDelta FZ u₂ (v₁ ⊗ v₂) ≫ (fu₂ ◁ cDelta FZ v₁ v₂) =
      cDelta FZ v₁ (u₂ ⊗ v₂) ≫ (fv₁ ◁ cDelta FZ u₂ v₂) ≫
        (α_ fv₁ fu₂ fv₂).inv ≫ ((cHalfBraid FZ u₂ fv₁).hom ▷ fv₂) ≫ (α_ fu₂ fv₁ fv₂).hom := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [cDelta_assoc FZ u₂ v₁ v₂, cDelta_natural_left_assoc,
      ← comp_whiskerRight_assoc, cDelta_braided FZ v₁ u₂, comp_whiskerRight_assoc]
    have ha := cDelta_assoc FZ v₁ u₂ v₂
    have h1 := congrArg (fun k => (centerForgetComp FZ).map (α_ v₁ u₂ v₂).inv ≫ k ≫
      (α_ ((centerForgetComp FZ).obj v₁) ((centerForgetComp FZ).obj u₂)
        ((centerForgetComp FZ).obj v₂)).inv) ha
    simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h1
    have h2 := congrArg (fun k => k ≫ ((cHalfBraid FZ u₂ fv₁).hom ▷ fv₂) ≫
      (α_ fu₂ fv₁ fv₂).hom) h1
    simp only [Category.assoc] at h2
    exact h2.symm
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [tensorHom_def (cDelta FZ u₁ u₂), reassoc_of% hR, ← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc, cDelta_natural_right_assoc, ← whiskerLeft_comp_assoc,
    hmid, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    tensorHom_def (cDelta FZ u₁ v₁)]
  simp only [Category.assoc]
  rw [reassoc_of% hL, ← associator_inv_naturality_right_assoc]
  have hcan : (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).inv ≫ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  rw [reassoc_of% hcan]

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)] in
private lemma qTensorHom_comp_lhs (a b c d e f : T) :
    let u₁ : V := CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b
    let u₂ : V := CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c
    let v₁ : V := CenterQuotient.of FZ adj d ⟶[V] CenterQuotient.of FZ adj e
    let v₂ : V := CenterQuotient.of FZ adj e ⟶[V] CenterQuotient.of FZ adj f
    let fu₁ : T := (centerForgetComp FZ).obj u₁
    let fu₂ : T := (centerForgetComp FZ).obj u₂
    let fv₁ : T := (centerForgetComp FZ).obj v₁
    let fv₂ : T := (centerForgetComp FZ).obj v₂
    let ea₁ : a ⊗ d ⊗ fu₁ ⟶ (a ⊗ fu₁) ⊗ d :=
      (a ◁ (cHalfBraid FZ u₁ d).hom) ≫ (α_ a fu₁ d).inv
    let ea₂ : b ⊗ e ⊗ fu₂ ⟶ (b ⊗ fu₂) ⊗ e :=
      (b ◁ (cHalfBraid FZ u₂ e).hom) ≫ (α_ b fu₂ e).inv
    let ev1 : a ⊗ fu₁ ⟶ b := qCounit FZ adj a b
    let ev2 : b ⊗ fu₂ ⟶ c := qCounit FZ adj b c
    let ew1 : d ⊗ fv₁ ⟶ e := qCounit FZ adj d e
    let ew2 : e ⊗ fv₂ ⟶ f := qCounit FZ adj e f
    ((a ⊗ d) ◁ cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂)) ≫
      (α_ (a ⊗ d) ((centerForgetComp FZ).obj (u₁ ⊗ v₁))
        ((centerForgetComp FZ).obj (u₂ ⊗ v₂))).inv ≫
      (((a ⊗ d) ◁ cDelta FZ u₁ v₁ ≫ (α_ (a ⊗ d) fu₁ fv₁).inv ≫
        ((α_ a d fu₁).hom ≫ ea₁) ▷ fv₁ ≫ (α_ (a ⊗ fu₁) d fv₁).hom ≫ (ev1 ⊗ₘ ew1)) ▷
          ((centerForgetComp FZ).obj (u₂ ⊗ v₂))) ≫
      ((b ⊗ e) ◁ cDelta FZ u₂ v₂) ≫ (α_ (b ⊗ e) fu₂ fv₂).inv ≫
      (((α_ b e fu₂).hom ≫ ea₂) ▷ fv₂) ≫ (α_ (b ⊗ fu₂) e fv₂).hom ≫ (ev2 ⊗ₘ ew2) =
    ((a ⊗ d) ◁ (cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂) ≫ (cDelta FZ u₁ v₁ ⊗ₘ cDelta FZ u₂ v₂))) ≫
      (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
      (((α_ (a ⊗ d) fu₁ fv₁).inv ≫ ((α_ a d fu₁).hom ≫ ea₁) ▷ fv₁ ≫
        (α_ (a ⊗ fu₁) d fv₁).hom) ▷ (fu₂ ⊗ fv₂)) ≫
      (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fv₁)) fu₂ fv₂).inv ≫
      ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
      (((a ⊗ fu₁) ◁ (cHalfBraid FZ u₂ (d ⊗ fv₁)).hom) ▷ fv₂) ≫
      ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
      (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom ≫
      (((ev1 ▷ fu₂) ≫ ev2) ⊗ₘ ((ew1 ▷ fv₂) ≫ ew2)) := by
  intro u₁ u₂ v₁ v₂ fu₁ fu₂ fv₁ fv₂ ea₁ ea₂ ev1 ev2 ew1 ew2
  rw [whiskerLeft_comp_assoc, tensorHom_def (cDelta FZ u₁ v₁), whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  simp only [comp_whiskerRight_assoc]
  rw [← whisker_exchange_assoc (ev1 ⊗ₘ ew1) (cDelta FZ u₂ v₂)]
  rw [← whisker_exchange_assoc (α_ (a ⊗ fu₁) d fv₁).hom (cDelta FZ u₂ v₂)]
  rw [← whisker_exchange_assoc (ea₁ ▷ fv₁) (cDelta FZ u₂ v₂)]
  rw [← whisker_exchange_assoc ((α_ a d fu₁).hom ▷ fv₁) (cDelta FZ u₂ v₂)]
  rw [← whisker_exchange_assoc (α_ (a ⊗ d) fu₁ fv₁).inv (cDelta FZ u₂ v₂)]
  rw [associator_inv_naturality_left_assoc]
  have hbraid' : (((ev1 ⊗ₘ ew1) ▷ fu₂) ≫ ((α_ b e fu₂).hom ≫ ea₂)) ▷ fv₂ ≫
        (α_ (b ⊗ fu₂) e fv₂).hom ≫ (ev2 ⊗ₘ ew2) =
      ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (cHalfBraid FZ u₂ (d ⊗ fv₁)).hom) ▷ fv₂) ≫
        ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
        (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom ≫
        (((ev1 ▷ fu₂) ≫ ev2) ⊗ₘ ((ew1 ▷ fv₂) ≫ ew2)) := by
    have hb1 : ((ev1 ⊗ₘ ew1) ▷ fu₂) ≫ (α_ b e fu₂).hom ≫ ea₂ =
        (α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ≫
          ((a ⊗ fu₁) ◁ (cHalfBraid FZ u₂ (d ⊗ fv₁)).hom) ≫
          (α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ≫ ((ev1 ▷ fu₂) ⊗ₘ ew1) := by
      dsimp only [ea₂]
      rw [tensorHom_def ev1 ew1, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        associator_naturality_left_assoc, ← whiskerLeft_comp_assoc,
        cHalfBraid_natural_T FZ u₂ ew1, whiskerLeft_comp_assoc,
        ← whisker_exchange_assoc ev1, associator_inv_naturality_right,
        associator_inv_naturality_left_assoc, ← tensorHom_def (ev1 ▷ fu₂) ew1]
    rw [hb1]
    simp only [comp_whiskerRight_assoc]
    rw [tensorHom_def (ev1 ▷ fu₂) ew1, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      ← Category.assoc (ev1 ▷ fu₂ ▷ _), ← tensorHom_def (ev1 ▷ fu₂) (ew1 ▷ fv₂),
      tensorHom_comp_tensorHom]
  simp only [← comp_whiskerRight_assoc] at hbraid' ⊢
  dsimp only [fu₁, fu₂, fv₁, fv₂] at hbraid' ⊢
  rw [← comp_whiskerRight_assoc ((ev1 ⊗ₘ ew1) ▷ (centerForgetComp FZ).obj u₂), hbraid']

omit [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed T] [FZ.OplaxMonoidal]
  [FZ.OplaxBraided] [IsIso (η FZ)] in
private lemma qTensorHom_comp_coherence (a d : T) (u₁ u₂ v₁ v₂ : V) :
    let fu₁ : T := (centerForgetComp FZ).obj u₁
    let fu₂ : T := (centerForgetComp FZ).obj u₂
    let fv₁ : T := (centerForgetComp FZ).obj v₁
    let fv₂ : T := (centerForgetComp FZ).obj v₂
    let ea₁ : a ⊗ d ⊗ fu₁ ⟶ (a ⊗ fu₁) ⊗ d :=
      (a ◁ (cHalfBraid FZ u₁ d).hom) ≫ (α_ a fu₁ d).inv
    (a ⊗ d) ◁ ((α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).hom ≫
        (fu₁ ◁ ((α_ fv₁ fu₂ fv₂).inv ≫
          ((cHalfBraid FZ u₂ fv₁).hom ▷ fv₂) ≫ (α_ fu₂ fv₁ fv₂).hom)) ≫
        (α_ fu₁ fu₂ (fv₁ ⊗ fv₂)).inv) ≫
      (α_ (a ⊗ d) (fu₁ ⊗ fu₂) (fv₁ ⊗ fv₂)).inv ≫
      (((α_ a d (fu₁ ⊗ fu₂)).hom ≫
        (a ◁ ((α_ d fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ d).hom ▷ fu₂) ≫
          (α_ fu₁ d fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ d).hom) ≫
          (α_ fu₁ fu₂ d).inv)) ≫
        (α_ a (fu₁ ⊗ fu₂) d).inv) ▷ (fv₁ ⊗ fv₂)) ≫
      (α_ (a ⊗ (fu₁ ⊗ fu₂)) d (fv₁ ⊗ fv₂)).hom ≫
      ((α_ a fu₁ fu₂).inv ⊗ₘ (α_ d fv₁ fv₂).inv) =
    (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
      (((α_ (a ⊗ d) fu₁ fv₁).inv ≫ ((α_ a d fu₁).hom ≫ ea₁) ▷ fv₁ ≫
        (α_ (a ⊗ fu₁) d fv₁).hom) ▷ (fu₂ ⊗ fv₂)) ≫
      (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fv₁)) fu₂ fv₂).inv ≫
      ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
      (((a ⊗ fu₁) ◁ ((α_ d fv₁ fu₂).hom ≫ (d ◁ (cHalfBraid FZ u₂ fv₁).hom) ≫
        (α_ d fu₂ fv₁).inv ≫ ((cHalfBraid FZ u₂ d).hom ▷ fv₁) ≫
        (α_ fu₂ d fv₁).hom)) ▷ fv₂) ≫
      ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
      (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom := by
  intro fu₁ fu₂ fv₁ fv₂ ea₁
  dsimp only [ea₁]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  let f1 : d ⊗ fu₁ ⟶ fu₁ ⊗ d := (cHalfBraid FZ u₁ d).hom
  let f2 : fv₁ ⊗ fu₂ ⟶ fu₂ ⊗ fv₁ := (cHalfBraid FZ u₂ fv₁).hom
  let f3 : d ⊗ fu₂ ⟶ fu₂ ⊗ d := (cHalfBraid FZ u₂ d).hom
  have hslide1 : ((a ⊗ d) ◁ (fu₁ ◁ (f2 ▷ fv₂))) ≫
        ((a ⊗ d) ◁ (fu₁ ◁ (α_ fu₂ fv₁ fv₂).hom)) ≫
        ((a ⊗ d) ◁ (α_ fu₁ fu₂ (fv₁ ⊗ fv₂)).inv) ≫
        (α_ (a ⊗ d) (fu₁ ⊗ fu₂) (fv₁ ⊗ fv₂)).inv ≫
        ((α_ a d (fu₁ ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
        ((a ◁ (α_ d fu₁ fu₂).inv) ▷ (fv₁ ⊗ fv₂)) ≫
        ((a ◁ (f1 ▷ fu₂)) ▷ (fv₁ ⊗ fv₂)) ≫
        ((a ◁ (α_ fu₁ d fu₂).hom) ▷ (fv₁ ⊗ fv₂)) ≫
        ((a ◁ (fu₁ ◁ f3)) ▷ (fv₁ ⊗ fv₂)) ≫
        ((a ◁ (α_ fu₁ fu₂ d).inv) ▷ (fv₁ ⊗ fv₂)) ≫
        ((α_ a (fu₁ ⊗ fu₂) d).inv ▷ (fv₁ ⊗ fv₂)) ≫
        (α_ (a ⊗ (fu₁ ⊗ fu₂)) d (fv₁ ⊗ fv₂)).hom ≫
        ((α_ a fu₁ fu₂).inv ⊗ₘ (α_ d fv₁ fv₂).inv) =
      ((a ⊗ d) ◁ (fu₁ ◁ (α_ fv₁ fu₂ fv₂).hom)) ≫
        ((a ⊗ d) ◁ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).inv) ≫
        (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
        ((α_ (a ⊗ d) fu₁ fv₁).inv ▷ (fu₂ ⊗ fv₂)) ≫
        (((α_ a d fu₁).hom ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
        (((a ◁ f1) ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
        (((α_ a fu₁ d).inv ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
        ((α_ (a ⊗ fu₁) d fv₁).hom ▷ (fu₂ ⊗ fv₂)) ≫
        (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fv₁)) fu₂ fv₂).inv ≫
        ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (α_ d fv₁ fu₂).hom) ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (d ◁ f2)) ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (α_ d fu₂ fv₁).inv) ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (f3 ▷ fv₁)) ▷ fv₂) ≫
        (((a ⊗ fu₁) ◁ (α_ fu₂ d fv₁).hom) ▷ fv₂) ≫
        ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
        (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom := by
    have hstep1 : ((a ⊗ d) ◁ (fu₁ ◁ (f2 ▷ fv₂))) ≫
          ((a ⊗ d) ◁ (fu₁ ◁ (α_ fu₂ fv₁ fv₂).hom)) ≫
          ((a ⊗ d) ◁ (α_ fu₁ fu₂ (fv₁ ⊗ fv₂)).inv) ≫
          (α_ (a ⊗ d) (fu₁ ⊗ fu₂) (fv₁ ⊗ fv₂)).inv ≫
          ((α_ a d (fu₁ ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ d fu₁ fu₂).inv) ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (f1 ▷ fu₂)) ▷ (fv₁ ⊗ fv₂)) =
        ((a ⊗ d) ◁ (fu₁ ◁ (α_ fv₁ fu₂ fv₂).hom)) ≫
          ((a ⊗ d) ◁ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).inv) ≫
          (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
          ((α_ (a ⊗ d) fu₁ fv₁).inv ▷ (fu₂ ⊗ fv₂)) ≫
          (((α_ a d fu₁).hom ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
          (((a ◁ f1) ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
          (((α_ a fu₁ d).inv ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
          ((α_ (a ⊗ fu₁) d fv₁).hom ▷ (fu₂ ⊗ fv₂)) ≫
          (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fv₁)) fu₂ fv₂).inv ≫
          ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
          (((a ⊗ fu₁) ◁ (α_ d fv₁ fu₂).hom) ▷ fv₂) ≫
          (((a ⊗ fu₁) ◁ (d ◁ f2)) ▷ fv₂) ≫
          (((a ⊗ fu₁) ◁ (α_ d fu₂ fv₁).inv) ▷ fv₂) ≫
          ((α_ (a ⊗ fu₁) (d ⊗ fu₂) fv₁).inv ▷ fv₂) ≫
          (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fu₂)) fv₁ fv₂).hom ≫
          ((α_ a fu₁ (d ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ fu₁ d fu₂).inv) ▷ (fv₁ ⊗ fv₂)) := by
      have hL1 : ((a ⊗ d) ◁ (fu₁ ◁ (f2 ▷ fv₂))) ≫
            ((a ⊗ d) ◁ (fu₁ ◁ (α_ fu₂ fv₁ fv₂).hom)) ≫
            ((a ⊗ d) ◁ (α_ fu₁ fu₂ (fv₁ ⊗ fv₂)).inv) ≫
            (α_ (a ⊗ d) (fu₁ ⊗ fu₂) (fv₁ ⊗ fv₂)).inv ≫
            ((α_ a d (fu₁ ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
            ((a ◁ (α_ d fu₁ fu₂).inv) ▷ (fv₁ ⊗ fv₂)) =
          ((a ⊗ d) ◁ (fu₁ ◁ (α_ fv₁ fu₂ fv₂).hom)) ≫
            ((a ⊗ d) ◁ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).inv) ≫
            (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
            ((α_ (a ⊗ d) fu₁ fv₁).inv ▷ (fu₂ ⊗ fv₂)) ≫
            (((α_ a d fu₁).hom ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫
            ((α_ (a ⊗ (d ⊗ fu₁)) fv₁ (fu₂ ⊗ fv₂)).hom) ≫
            ((a ⊗ (d ⊗ fu₁)) ◁ ((α_ fv₁ fu₂ fv₂).inv ≫ (f2 ▷ fv₂) ≫ (α_ fu₂ fv₁ fv₂).hom)) ≫
            (α_ (a ⊗ (d ⊗ fu₁)) fu₂ (fv₁ ⊗ fv₂)).inv ≫
            ((α_ a (d ⊗ fu₁) fu₂).hom ▷ (fv₁ ⊗ fv₂)) := by monoidal
      rw [reassoc_of% hL1]
      have hswap : ((a ⊗ (d ⊗ fu₁)) ◁ ((α_ fv₁ fu₂ fv₂).inv ≫ (f2 ▷ fv₂) ≫
              (α_ fu₂ fv₁ fv₂).hom)) ≫
            (α_ (a ⊗ (d ⊗ fu₁)) fu₂ (fv₁ ⊗ fv₂)).inv ≫
            ((α_ a (d ⊗ fu₁) fu₂).hom ▷ (fv₁ ⊗ fv₂)) ≫
            ((a ◁ (f1 ▷ fu₂)) ▷ (fv₁ ⊗ fv₂)) =
          (((a ◁ f1) ▷ (fv₁ ⊗ (fu₂ ⊗ fv₂)))) ≫
            ((a ⊗ (fu₁ ⊗ d)) ◁ ((α_ fv₁ fu₂ fv₂).inv ≫ (f2 ▷ fv₂) ≫
              (α_ fu₂ fv₁ fv₂).hom)) ≫
            (α_ (a ⊗ (fu₁ ⊗ d)) fu₂ (fv₁ ⊗ fv₂)).inv ≫
            ((α_ a (fu₁ ⊗ d) fu₂).hom ▷ (fv₁ ⊗ fv₂)) := by
        rw [← comp_whiskerRight, ← associator_naturality_middle, comp_whiskerRight,
          ← associator_inv_naturality_left_assoc, ← whisker_exchange_assoc (a ◁ f1)]
      rw [hswap]
      have hco1 : (α_ (a ⊗ (d ⊗ fu₁)) fv₁ (fu₂ ⊗ fv₂)).hom ≫
            ((a ◁ f1) ▷ (fv₁ ⊗ (fu₂ ⊗ fv₂))) =
          (((a ◁ f1) ▷ fv₁) ▷ (fu₂ ⊗ fv₂)) ≫ (α_ (a ⊗ (fu₁ ⊗ d)) fv₁ (fu₂ ⊗ fv₂)).hom :=
        (associator_naturality_left (a ◁ f1) fv₁ (fu₂ ⊗ fv₂)).symm
      rw [reassoc_of% hco1]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      monoidal
    rw [reassoc_of% hstep1]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    congr 1; congr 1
    have hstep2 : (((a ⊗ fu₁) ◁ (α_ d fu₂ fv₁).inv) ▷ fv₂) ≫
          ((α_ (a ⊗ fu₁) (d ⊗ fu₂) fv₁).inv ▷ fv₂) ≫
          (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fu₂)) fv₁ fv₂).hom ≫
          ((α_ a fu₁ (d ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ fu₁ d fu₂).inv) ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ fu₁ d fu₂).hom) ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (fu₁ ◁ f3)) ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ fu₁ fu₂ d).inv) ▷ (fv₁ ⊗ fv₂)) ≫
          ((α_ a (fu₁ ⊗ fu₂) d).inv ▷ (fv₁ ⊗ fv₂)) ≫
          (α_ (a ⊗ (fu₁ ⊗ fu₂)) d (fv₁ ⊗ fv₂)).hom ≫
          ((α_ a fu₁ fu₂).inv ⊗ₘ (α_ d fv₁ fv₂).inv) =
        (((a ⊗ fu₁) ◁ (α_ d fu₂ fv₁).inv) ▷ fv₂) ≫
          (((a ⊗ fu₁) ◁ (f3 ▷ fv₁)) ▷ fv₂) ≫
          (((a ⊗ fu₁) ◁ (α_ fu₂ d fv₁).hom) ▷ fv₂) ≫
          ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
          (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom := by
      have hcan : ((a ◁ (α_ fu₁ d fu₂).inv) ▷ (fv₁ ⊗ fv₂)) ≫
          ((a ◁ (α_ fu₁ d fu₂).hom) ▷ (fv₁ ⊗ fv₂)) = 𝟙 _ := by
        rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
          id_whiskerRight]
      rw [reassoc_of% hcan]
      have hmove3 : ((α_ a fu₁ (d ⊗ fu₂)).hom ▷ (fv₁ ⊗ fv₂)) ≫
            ((a ◁ (fu₁ ◁ f3)) ▷ (fv₁ ⊗ fv₂)) =
          (((a ⊗ fu₁) ◁ f3) ▷ (fv₁ ⊗ fv₂)) ≫ ((α_ a fu₁ (fu₂ ⊗ d)).hom ▷ (fv₁ ⊗ fv₂)) := by
        rw [← comp_whiskerRight, ← comp_whiskerRight, associator_naturality_right]
      rw [reassoc_of% hmove3]
      have hmove3' : (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fu₂)) fv₁ fv₂).hom ≫
            (((a ⊗ fu₁) ◁ f3) ▷ (fv₁ ⊗ fv₂)) =
          ((((a ⊗ fu₁) ◁ f3) ▷ fv₁) ▷ fv₂) ≫ (α_ ((a ⊗ fu₁) ⊗ (fu₂ ⊗ d)) fv₁ fv₂).hom :=
        (associator_naturality_left ((a ⊗ fu₁) ◁ f3) fv₁ fv₂).symm
      rw [reassoc_of% hmove3']
      have hmove3'' : ((α_ (a ⊗ fu₁) (d ⊗ fu₂) fv₁).inv ▷ fv₂) ≫
            ((((a ⊗ fu₁) ◁ f3) ▷ fv₁) ▷ fv₂) =
          (((a ⊗ fu₁) ◁ (f3 ▷ fv₁)) ▷ fv₂) ≫ ((α_ (a ⊗ fu₁) (fu₂ ⊗ d) fv₁).inv ▷ fv₂) := by
        rw [← comp_whiskerRight, ← comp_whiskerRight, associator_inv_naturality_middle]
      rw [reassoc_of% hmove3'']
      congr 1; congr 1
      monoidal
    exact hstep2
  rw [hslide1]
  have hstart : (a ⊗ d) ◁ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).hom ≫
        (a ⊗ d) ◁ (fu₁ ◁ (α_ fv₁ fu₂ fv₂).inv) ≫
        (a ⊗ d) ◁ (fu₁ ◁ (α_ fv₁ fu₂ fv₂).hom) ≫
        (a ⊗ d) ◁ (α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).inv = 𝟙 _ := by monoidal
  rw [reassoc_of% hstart]

omit [IsIso (η FZ)] in
private lemma qTensorHom_comp_rhs (a b c d e f : T) :
    let u₁ : V := CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b
    let u₂ : V := CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c
    let v₁ : V := CenterQuotient.of FZ adj d ⟶[V] CenterQuotient.of FZ adj e
    let v₂ : V := CenterQuotient.of FZ adj e ⟶[V] CenterQuotient.of FZ adj f
    let fu₁ : T := (centerForgetComp FZ).obj u₁
    let fu₂ : T := (centerForgetComp FZ).obj u₂
    let fv₁ : T := (centerForgetComp FZ).obj v₁
    let fv₂ : T := (centerForgetComp FZ).obj v₂
    let ea₁ : a ⊗ d ⊗ fu₁ ⟶ (a ⊗ fu₁) ⊗ d :=
      (a ◁ (cHalfBraid FZ u₁ d).hom) ≫ (α_ a fu₁ d).inv
    let ev1 : a ⊗ fu₁ ⟶ b := qCounit FZ adj a b
    let ev2 : b ⊗ fu₂ ⟶ c := qCounit FZ adj b c
    let ew1 : d ⊗ fv₁ ⟶ e := qCounit FZ adj d e
    let ew2 : e ⊗ fv₂ ⟶ f := qCounit FZ adj e f
    (a ⊗ d) ◁ (centerForgetComp FZ).map
        ((α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
          (u₁ ◁ ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫ (α_ u₂ v₁ v₂).hom)) ≫
          (α_ u₁ u₂ (v₁ ⊗ v₂)).inv) ≫
      ((a ⊗ d) ◁ cDelta FZ (u₁ ⊗ u₂) (v₁ ⊗ v₂)) ≫
      (α_ (a ⊗ d) ((centerForgetComp FZ).obj (u₁ ⊗ u₂))
        ((centerForgetComp FZ).obj (v₁ ⊗ v₂))).inv ≫
      (((α_ a d ((centerForgetComp FZ).obj (u₁ ⊗ u₂))).hom ≫
        (a ◁ (cHalfBraid FZ (u₁ ⊗ u₂) d).hom) ≫
        (α_ a ((centerForgetComp FZ).obj (u₁ ⊗ u₂)) d).inv) ▷
          ((centerForgetComp FZ).obj (v₁ ⊗ v₂))) ≫
      (α_ (a ⊗ (centerForgetComp FZ).obj (u₁ ⊗ u₂)) d
        ((centerForgetComp FZ).obj (v₁ ⊗ v₂))).hom ≫
      (((a ◁ cDelta FZ u₁ u₂) ≫ (α_ a fu₁ fu₂).inv ≫ (ev1 ▷ fu₂) ≫ ev2) ⊗ₘ
        ((d ◁ cDelta FZ v₁ v₂) ≫ (α_ d fv₁ fv₂).inv ≫ (ew1 ▷ fv₂) ≫ ew2)) =
    ((a ⊗ d) ◁ (cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂) ≫ (cDelta FZ u₁ v₁ ⊗ₘ cDelta FZ u₂ v₂))) ≫
      (α_ (a ⊗ d) (fu₁ ⊗ fv₁) (fu₂ ⊗ fv₂)).inv ≫
      (((α_ (a ⊗ d) fu₁ fv₁).inv ≫ ((α_ a d fu₁).hom ≫ ea₁) ▷ fv₁ ≫
        (α_ (a ⊗ fu₁) d fv₁).hom) ▷ (fu₂ ⊗ fv₂)) ≫
      (α_ ((a ⊗ fu₁) ⊗ (d ⊗ fv₁)) fu₂ fv₂).inv ≫
      ((α_ (a ⊗ fu₁) (d ⊗ fv₁) fu₂).hom ▷ fv₂) ≫
      (((a ⊗ fu₁) ◁ (cHalfBraid FZ u₂ (d ⊗ fv₁)).hom) ▷ fv₂) ≫
      ((α_ (a ⊗ fu₁) fu₂ (d ⊗ fv₁)).inv ▷ fv₂) ≫
      (α_ ((a ⊗ fu₁) ⊗ fu₂) (d ⊗ fv₁) fv₂).hom ≫
      (((ev1 ▷ fu₂) ≫ ev2) ⊗ₘ ((ew1 ▷ fv₂) ≫ ew2)) := by
  intro u₁ u₂ v₁ v₂ fu₁ fu₂ fv₁ fv₂ ea₁ ev1 ev2 ew1 ew2
  have hsplit : (((a ◁ cDelta FZ u₁ u₂) ≫ (α_ a fu₁ fu₂).inv ≫ (ev1 ▷ fu₂) ≫ ev2) ⊗ₘ
        ((d ◁ cDelta FZ v₁ v₂) ≫ (α_ d fv₁ fv₂).inv ≫ (ew1 ▷ fv₂) ≫ ew2)) =
      ((a ◁ cDelta FZ u₁ u₂) ⊗ₘ (d ◁ cDelta FZ v₁ v₂)) ≫
        ((α_ a fu₁ fu₂).inv ⊗ₘ (α_ d fv₁ fv₂).inv) ≫
        (((ev1 ▷ fu₂) ≫ ev2) ⊗ₘ ((ew1 ▷ fv₂) ≫ ew2)) := by
    simp only [← Category.assoc, tensorHom_comp_tensorHom]
  rw [hsplit]
  have hpull : (((α_ a d _).hom ≫ (a ◁ (cHalfBraid FZ (u₁ ⊗ u₂) d).hom) ≫
          (α_ a _ d).inv) ▷ _) ≫
        (α_ (a ⊗ _) d _).hom ≫ ((a ◁ cDelta FZ u₁ u₂) ⊗ₘ (d ◁ cDelta FZ v₁ v₂)) =
      ((((a ⊗ d) ◁ cDelta FZ u₁ u₂) ▷ _) ≫ (((a ⊗ d) ⊗ _) ◁ cDelta FZ v₁ v₂)) ≫
        (((α_ a d (fu₁ ⊗ fu₂)).hom ≫
          (a ◁ ((α_ d fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ d).hom ▷ fu₂) ≫
            (α_ fu₁ d fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ d).hom) ≫
            (α_ fu₁ fu₂ d).inv)) ≫
          (α_ a (fu₁ ⊗ fu₂) d).inv) ▷ (fv₁ ⊗ fv₂)) ≫
        (α_ (a ⊗ (fu₁ ⊗ fu₂)) d (fv₁ ⊗ fv₂)).hom := by
    rw [tensorHom_def (a ◁ cDelta FZ u₁ u₂), ← associator_naturality_left_assoc,
      ← associator_naturality_right, ← comp_whiskerRight_assoc]
    have hcomm : ((α_ a d _).hom ≫ (a ◁ (cHalfBraid FZ (u₁ ⊗ u₂) d).hom) ≫
          (α_ a _ d).inv) ≫ ((a ◁ cDelta FZ u₁ u₂) ▷ d) =
        ((a ⊗ d) ◁ cDelta FZ u₁ u₂) ≫ (α_ a d (fu₁ ⊗ fu₂)).hom ≫
          (a ◁ ((α_ d fu₁ fu₂).inv ≫ ((cHalfBraid FZ u₁ d).hom ▷ fu₂) ≫
            (α_ fu₁ d fu₂).hom ≫ (fu₁ ◁ (cHalfBraid FZ u₂ d).hom) ≫
            (α_ fu₁ fu₂ d).inv)) ≫
          (α_ a (fu₁ ⊗ fu₂) d).inv := by
      rw [Category.assoc, Category.assoc, ← associator_inv_naturality_middle,
        ← whiskerLeft_comp_assoc, ← cDelta_comm_halfBraid FZ u₁ u₂ d,
        whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
    rw [hcomm, comp_whiskerRight_assoc, ← whisker_exchange_assoc _ (cDelta FZ v₁ v₂)]
    simp only [Category.assoc]
    rfl
  rw [reassoc_of% hpull]
  have hmerge : (a ⊗ d) ◁ (centerForgetComp FZ).map
          ((α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
            (u₁ ◁ ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫ (α_ u₂ v₁ v₂).hom)) ≫
            (α_ u₁ u₂ (v₁ ⊗ v₂)).inv) ≫
        ((a ⊗ d) ◁ cDelta FZ (u₁ ⊗ u₂) (v₁ ⊗ v₂)) ≫
        (α_ (a ⊗ d) _ _).inv ≫
        (((a ⊗ d) ◁ cDelta FZ u₁ u₂) ▷ _) ≫
        (((a ⊗ d) ⊗ _) ◁ cDelta FZ v₁ v₂) =
      ((a ⊗ d) ◁ (cDelta FZ (u₁ ⊗ v₁) (u₂ ⊗ v₂) ≫ (cDelta FZ u₁ v₁ ⊗ₘ cDelta FZ u₂ v₂))) ≫
        ((a ⊗ d) ◁ ((α_ fu₁ fv₁ (fu₂ ⊗ fv₂)).hom ≫
          (fu₁ ◁ ((α_ fv₁ fu₂ fv₂).inv ≫
            ((cHalfBraid FZ u₂ fv₁).hom ▷ fv₂) ≫ (α_ fu₂ fv₁ fv₂).hom)) ≫
          (α_ fu₁ fu₂ (fv₁ ⊗ fv₂)).inv)) ≫
        (α_ (a ⊗ d) (fu₁ ⊗ fu₂) (fv₁ ⊗ fv₂)).inv := by
    rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_right,
      ← whiskerLeft_comp_assoc (a ⊗ d) (cDelta FZ u₁ u₂ ▷ _), ← tensorHom_def,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc ((centerForgetComp FZ).map _), qTensorHom_comp_cDelta4 FZ u₁ u₂ v₁ v₂]
    simp only [whiskerLeft_comp, Category.assoc]
    rfl
  rw [reassoc_of% hmerge, cHalfBraid_monoidal FZ u₂ d fv₁]
  have hco := qTensorHom_comp_coherence FZ a d u₁ u₂ v₁ v₂
  rw [reassoc_of% hco]

omit [IsIso (η FZ)] in
/-- Braided interchange law (`eq:BraidedInterchance`) for `qTensorHom`. -/
lemma qTensorHom_comp (a b c d e f : T) :
    (qTensorHom FZ adj a b d e ⊗ₘ qTensorHom FZ adj b c e f) ≫
        eComp V (CenterQuotient.of FZ adj (a ⊗ d)) (CenterQuotient.of FZ adj (b ⊗ e))
          (CenterQuotient.of FZ adj (c ⊗ f)) =
      (α_ _ _ _).hom ≫
        (_ ◁ ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv ≫
        (eComp V (CenterQuotient.of FZ adj a) (CenterQuotient.of FZ adj b)
            (CenterQuotient.of FZ adj c) ⊗ₘ
          eComp V (CenterQuotient.of FZ adj d) (CenterQuotient.of FZ adj e)
            (CenterQuotient.of FZ adj f)) ≫
        qTensorHom FZ adj a c d f := by
  let u₁ : V := CenterQuotient.of FZ adj a ⟶[V] CenterQuotient.of FZ adj b
  let u₂ : V := CenterQuotient.of FZ adj b ⟶[V] CenterQuotient.of FZ adj c
  let v₁ : V := CenterQuotient.of FZ adj d ⟶[V] CenterQuotient.of FZ adj e
  let v₂ : V := CenterQuotient.of FZ adj e ⟶[V] CenterQuotient.of FZ adj f
  apply qMateSymm_injective FZ adj
  rw [qMateSymm_tensorHom_comp_eComp, qMateSymm_qTensorHom, qMateSymm_qTensorHom]
  have hgrp : ((α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
        (u₁ ◁ ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫ (α_ u₂ v₁ v₂).hom)) ≫
        (α_ u₁ u₂ (v₁ ⊗ v₂)).inv ≫
        (eComp V (CenterQuotient.of FZ adj a) (CenterQuotient.of FZ adj b)
            (CenterQuotient.of FZ adj c) ⊗ₘ
          eComp V (CenterQuotient.of FZ adj d) (CenterQuotient.of FZ adj e)
            (CenterQuotient.of FZ adj f)) ≫
        qTensorHom FZ adj a c d f) =
      ((α_ u₁ v₁ (u₂ ⊗ v₂)).hom ≫
        (u₁ ◁ ((α_ v₁ u₂ v₂).inv ≫ ((β_ v₁ u₂).hom ▷ v₂) ≫ (α_ u₂ v₁ v₂).hom)) ≫
        (α_ u₁ u₂ (v₁ ⊗ v₂)).inv) ≫
      ((eComp V (CenterQuotient.of FZ adj a) (CenterQuotient.of FZ adj b)
            (CenterQuotient.of FZ adj c) ⊗ₘ
          eComp V (CenterQuotient.of FZ adj d) (CenterQuotient.of FZ adj e)
            (CenterQuotient.of FZ adj f)) ≫
        qTensorHom FZ adj a c d f) := by simp only [Category.assoc]
  rw [hgrp, qMateSymm_comp_left, qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_eComp,
    qMateSymm_eComp]
  exact (qTensorHom_comp_lhs FZ adj a b c d e f).trans
    (qTensorHom_comp_rhs FZ adj a b c d e f).symm

/-- Helper: map a morphism `f : a ⟶ b` in `T` to `ForgetEnrichment V (CenterQuotient FZ adj)`. -/
@[expose]
noncomputable def qForgetHom {a b : T} (f : a ⟶ b) :
    ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ⟶
      ForgetEnrichment.of V (CenterQuotient.of FZ adj b) :=
  ForgetEnrichment.homOf V (qHomToV FZ adj f)

section QForgetHomLemmas

omit [BraidedCategory V] [FZ.OplaxBraided] [IsIso (η FZ)]

lemma homToOf_qForgetHom {a b : T} (f : a ⟶ b) :
    homToOf (qForgetHom FZ adj f) = qHomToV FZ adj f :=
  ForgetEnrichment.homTo_homOf V _

lemma qForgetHom_comp {a b c : T} (f : a ⟶ b) (g : b ⟶ c) :
    qForgetHom FZ adj (f ≫ g) = qForgetHom FZ adj f ≫ qForgetHom FZ adj g := by
  apply forgetEnrichment_hom_ext (V := V)
  -- Rewrite `ForgetEnrichment.homTo` as `homToOf` on `qForgetHom`.
  change homToOf (qForgetHom FZ adj (f ≫ g)) =
    homToOf (qForgetHom FZ adj f ≫ qForgetHom FZ adj g)
  rw [homToOf_comp, homToOf_qForgetHom, homToOf_qForgetHom, homToOf_qForgetHom]
  exact (qHomToV_comp FZ adj f g).symm

lemma qForgetHom_id (a : T) :
    qForgetHom FZ adj (𝟙 a) = 𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj a)) := by
  apply forgetEnrichment_hom_ext (V := V)
  -- Rewrite `ForgetEnrichment.homTo` as `homToOf` on `qForgetHom`.
  change homToOf (qForgetHom FZ adj (𝟙 a)) =
    homToOf (𝟙 (ForgetEnrichment.of V (CenterQuotient.of FZ adj a)))
  rw [homToOf_id, homToOf_qForgetHom]
  exact qHomToV_id FZ adj a

end QForgetHomLemmas

/-- Helper: map an isomorphism `e : a ≅ b` in `T` to
`ForgetEnrichment V (CenterQuotient FZ adj)`. -/
@[expose]
noncomputable def qForgetIso {a b : T} (e : a ≅ b) :
    ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ≅
      ForgetEnrichment.of V (CenterQuotient.of FZ adj b) where
  hom := qForgetHom FZ adj e.hom
  inv := qForgetHom FZ adj e.inv
  hom_inv_id := by rw [← qForgetHom_comp, Iso.hom_inv_id, qForgetHom_id]
  inv_hom_id := by rw [← qForgetHom_comp, Iso.inv_hom_id, qForgetHom_id]


end CenterQuotientDef

end Papers.arxiv_1809_09782
