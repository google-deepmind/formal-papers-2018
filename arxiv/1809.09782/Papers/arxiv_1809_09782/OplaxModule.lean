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

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Adjunction.Basic

import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Oplax right `V`-module categories and lax `V`-module functors

This file formalizes Section 2.1 of Morrison--Penneys--Plavnik (arXiv:1809.09782v1):
- Definition 2.2: oplax, strongly unital, and strong right `V`-module categories;
- Definition 2.3: lax, strongly unital, and strong `V`-module functors, and equivalences of
  oplax `V`-modules;
- Remark 2.4: automatic strong unitality of lax module functors between strongly unital modules.

See `Counterexamples.lean` (`rightUnitality_independent`) for a counterexample showing that the
right unitality axiom `α m u (𝟙_ V) ≫ ρ (m ◁ u) = m ⊴ (ρ_ u).hom` is independent of
associativity and left unitality for oplax right module categories (even when `ρ` is invertible).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory

universe vV uV vM uM vN uN vP uP

section OplaxRightModule

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V]

/-- Definition 2.2: An oplax right `V`-module category is a category `M` equipped with a bifunctor
`actObj : M → V → M` (written `m ◁ v` in the paper), natural oplaxitor morphisms
`α m u v : actObj m (u ⊗ v) ⟶ actObj (actObj m u) v`, and natural unitor morphisms
`ρ m : actObj m (𝟙_ V) ⟶ m`, satisfying associativity and left/right unitality.

Note: we include both the left unitality triangle (explicitly drawn in Definition 2.2) and the
symmetric right unitality triangle (used in Lemmas 3.3 and 3.4 and in the equivalence of
Theorem 1.4). -/
class OplaxRightModule (M : Type uM) [Category.{vM} M] where
  /-- Right action on objects. -/
  actObj : M → V → M
  /-- Right whiskering of a morphism in `M` by an object of `V`. -/
  actWhiskerRight {m₁ m₂ : M} (f : m₁ ⟶ m₂) (v : V) : actObj m₁ v ⟶ actObj m₂ v
  /-- Left whiskering of an object of `M` by a morphism in `V`. -/
  actWhiskerLeft (m : M) {v₁ v₂ : V} (g : v₁ ⟶ v₂) : actObj m v₁ ⟶ actObj m v₂
  id_actWhiskerRight (m : M) (v : V) : actWhiskerRight (𝟙 m) v = 𝟙 (actObj m v) := by
    cat_disch
  comp_actWhiskerRight {m₁ m₂ m₃ : M} (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) (v : V) :
      actWhiskerRight (f ≫ g) v = actWhiskerRight f v ≫ actWhiskerRight g v := by
    cat_disch
  actWhiskerLeft_id (m : M) (v : V) : actWhiskerLeft m (𝟙 v) = 𝟙 (actObj m v) := by
    cat_disch
  actWhiskerLeft_comp (m : M) {v₁ v₂ v₃ : V} (f : v₁ ⟶ v₂) (g : v₂ ⟶ v₃) :
      actWhiskerLeft m (f ≫ g) = actWhiskerLeft m f ≫ actWhiskerLeft m g := by
    cat_disch
  act_exchange {m₁ m₂ : M} {v₁ v₂ : V} (f : m₁ ⟶ m₂) (g : v₁ ⟶ v₂) :
      actWhiskerRight f v₁ ≫ actWhiskerLeft m₂ g =
        actWhiskerLeft m₁ g ≫ actWhiskerRight f v₂ := by
    cat_disch
  /-- Oplaxitor `α_{m,u,v} : m ◁ (u ⊗ v) ⟶ (m ◁ u) ◁ v`. -/
  oplaxAssoc (m : M) (u v : V) : actObj m (u ⊗ v) ⟶ actObj (actObj m u) v
  /-- Unitor `ρ_m : m ◁ 𝟙_ V ⟶ m`. -/
  oplaxUnit (m : M) : actObj m (𝟙_ V) ⟶ m
  oplaxAssoc_natural_left {m₁ m₂ : M} (f : m₁ ⟶ m₂) (u v : V) :
      actWhiskerRight f (u ⊗ v) ≫ oplaxAssoc m₂ u v =
        oplaxAssoc m₁ u v ≫ actWhiskerRight (actWhiskerRight f u) v := by
    cat_disch
  oplaxAssoc_natural_mid (m : M) {u₁ u₂ : V} (f : u₁ ⟶ u₂) (v : V) :
      actWhiskerLeft m (f ▷ v) ≫ oplaxAssoc m u₂ v =
        oplaxAssoc m u₁ v ≫ actWhiskerRight (actWhiskerLeft m f) v := by
    cat_disch
  oplaxAssoc_natural_right (m : M) (u : V) {v₁ v₂ : V} (g : v₁ ⟶ v₂) :
      actWhiskerLeft m (u ◁ g) ≫ oplaxAssoc m u v₂ =
        oplaxAssoc m u v₁ ≫ actWhiskerLeft (actObj m u) g := by
    cat_disch
  oplaxUnit_natural {m₁ m₂ : M} (f : m₁ ⟶ m₂) :
      actWhiskerRight f (𝟙_ V) ≫ oplaxUnit m₂ = oplaxUnit m₁ ≫ f := by
    cat_disch
  oplax_associativity (m : M) (u v w : V) :
      actWhiskerLeft m (α_ u v w).hom ≫ oplaxAssoc m u (v ⊗ w) ≫
          oplaxAssoc (actObj m u) v w =
        oplaxAssoc m (u ⊗ v) w ≫ actWhiskerRight (oplaxAssoc m u v) w := by
    cat_disch
  oplax_left_unitality (m : M) (v : V) :
      oplaxAssoc m (𝟙_ V) v ≫ actWhiskerRight (oplaxUnit m) v =
        actWhiskerLeft m (λ_ v).hom := by
    cat_disch
  oplax_right_unitality (m : M) (u : V) :
      oplaxAssoc m u (𝟙_ V) ≫ oplaxUnit (actObj m u) =
        actWhiskerLeft m (ρ_ u).hom := by
    cat_disch

attribute [simp, reassoc]
  OplaxRightModule.id_actWhiskerRight
  OplaxRightModule.comp_actWhiskerRight
  OplaxRightModule.actWhiskerLeft_id
  OplaxRightModule.actWhiskerLeft_comp

attribute [reassoc (attr := simp)]
  OplaxRightModule.act_exchange
  OplaxRightModule.oplaxAssoc_natural_left
  OplaxRightModule.oplaxAssoc_natural_mid
  OplaxRightModule.oplaxAssoc_natural_right
  OplaxRightModule.oplaxUnit_natural
  OplaxRightModule.oplax_associativity
  OplaxRightModule.oplax_left_unitality
  OplaxRightModule.oplax_right_unitality

namespace OplaxRightModule

variable {V}
variable {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]

/-- The bifunctorial action on a pair of morphisms `(f : m₁ ⟶ m₂)` and `(g : v₁ ⟶ v₂)`. -/
def actHom {m₁ m₂ : M} {v₁ v₂ : V} (f : m₁ ⟶ m₂) (g : v₁ ⟶ v₂) :
    actObj (V := V) m₁ v₁ ⟶ actObj (V := V) m₂ v₂ :=
  actWhiskerRight (V := V) f v₁ ≫ actWhiskerLeft (V := V) m₂ g

lemma actHom_eq {m₁ m₂ : M} {v₁ v₂ : V} (f : m₁ ⟶ m₂) (g : v₁ ⟶ v₂) :
    actHom (V := V) f g = actWhiskerLeft (V := V) m₁ g ≫ actWhiskerRight (V := V) f v₂ :=
  act_exchange f g

@[simp]
lemma actHom_id_right {m₁ m₂ : M} (f : m₁ ⟶ m₂) (v : V) :
    actHom (V := V) f (𝟙 v) = actWhiskerRight (V := V) f v := by
  simp [actHom]

@[simp]
lemma actHom_id_left (m : M) {v₁ v₂ : V} (g : v₁ ⟶ v₂) :
    actHom (V := V) (𝟙 m) g = actWhiskerLeft (V := V) m g := by
  simp [actHom]

@[simp, reassoc]
lemma actHom_comp {m₁ m₂ m₃ : M} {v₁ v₂ v₃ : V}
    (f₁ : m₁ ⟶ m₂) (f₂ : m₂ ⟶ m₃) (g₁ : v₁ ⟶ v₂) (g₂ : v₂ ⟶ v₃) :
    actHom (V := V) (f₁ ≫ f₂) (g₁ ≫ g₂) =
      actHom (V := V) f₁ g₁ ≫ actHom (V := V) f₂ g₂ := by
  simp only [actHom, comp_actWhiskerRight, actWhiskerLeft_comp, Category.assoc]
  rw [act_exchange_assoc]

/-- The right-action functor `m ◁ - : V ⥤ M` for a fixed object `m : M`. -/
@[expose, simps]
def actFunctor (m : M) : V ⥤ M where
  obj v := actObj (V := V) m v
  map g := actWhiskerLeft (V := V) m g
  map_id v := actWhiskerLeft_id m v
  map_comp f g := actWhiskerLeft_comp m f g

/-- The left-action functor `- ◁ v : M ⥤ M` for a fixed object `v : V`. -/
@[expose, simps]
def actFunctorRight (v : V) : M ⥤ M where
  obj m := actObj (V := V) m v
  map f := actWhiskerRight (V := V) f v
  map_id m := id_actWhiskerRight m v
  map_comp f g := comp_actWhiskerRight f g v

instance isIso_actWhiskerRight {m₁ m₂ : M} (f : m₁ ⟶ m₂) [IsIso f] (v : V) :
    IsIso (actWhiskerRight (V := V) f v) :=
  inferInstanceAs (IsIso ((actFunctorRight (V := V) v).map f))

instance isIso_actWhiskerLeft (m : M) {v₁ v₂ : V} (g : v₁ ⟶ v₂) [IsIso g] :
    IsIso (actWhiskerLeft (V := V) m g) :=
  inferInstanceAs (IsIso ((actFunctor (V := V) m).map g))

variable (V M) in
/-- Definition 2.2: An oplax right `V`-module category is *strongly unital* if every unitor
`ρ m : m ◁ 𝟙_ V ⟶ m` is an isomorphism. -/
class IsStronglyUnital : Prop where
  isIso_oplaxUnit : ∀ m : M, IsIso (oplaxUnit (V := V) m)

attribute [instance] IsStronglyUnital.isIso_oplaxUnit

/-- In a strongly unital oplax right `V`-module, `α_{m, 𝟙_ V, v}` is automatically an
isomorphism (reconciling the Introduction and Definition 2.2). -/
instance isIso_oplaxAssoc_unit_left [IsStronglyUnital V M] (m : M) (v : V) :
    IsIso (oplaxAssoc (V := V) m (𝟙_ V) v) := by
  have h : oplaxAssoc (V := V) m (𝟙_ V) v =
      actWhiskerLeft (V := V) m (λ_ v).hom ≫
        inv (actWhiskerRight (V := V) (oplaxUnit (V := V) m) v) := by
    rw [IsIso.eq_comp_inv]
    exact oplax_left_unitality m v
  rw [h]
  infer_instance

/-- In a strongly unital oplax right `V`-module, `α_{m, u, 𝟙_ V}` is automatically an
isomorphism (reconciling the Introduction and Definition 2.2). -/
instance isIso_oplaxAssoc_unit_right [IsStronglyUnital V M] (m : M) (u : V) :
    IsIso (oplaxAssoc (V := V) m u (𝟙_ V)) := by
  have h : oplaxAssoc (V := V) m u (𝟙_ V) =
      actWhiskerLeft (V := V) m (ρ_ u).hom ≫
        inv (oplaxUnit (V := V) (actObj (V := V) m u)) := by
    rw [IsIso.eq_comp_inv]
    exact oplax_right_unitality m u
  rw [h]
  infer_instance

variable (V M) in
/-- Definition 2.2: An oplax right `V`-module category is *strong* if all `ρ_m` and `α_{m,u,v}`
are isomorphisms. -/
class IsStrong : Prop extends IsStronglyUnital V M where
  isIso_oplaxAssoc : ∀ (m : M) (u v : V), IsIso (oplaxAssoc (V := V) m u v)

attribute [instance] IsStrong.isIso_oplaxAssoc

/-- A monoidal category `V` is canonically a strong right `V`-module over itself via `⊗`. -/
@[expose, instance_reducible]
def selfOplaxRightModule (V : Type uV) [Category.{vV} V] [MonoidalCategory V] :
    OplaxRightModule V V where
  actObj u v := u ⊗ v
  actWhiskerRight f v := f ▷ v
  actWhiskerLeft u _ _ g := u ◁ g
  act_exchange f g := (whisker_exchange f g).symm
  oplaxAssoc u v w := (α_ u v w).inv
  oplaxUnit u := (ρ_ u).hom
  oplax_associativity u v w x := by monoidal
  oplax_left_unitality u v := by monoidal
  oplax_right_unitality u v := by monoidal

lemma selfOplaxRightModule_isStrong (V : Type uV) [Category.{vV} V] [MonoidalCategory V] :
    letI := selfOplaxRightModule V
    IsStrong V V := by
  let _ := selfOplaxRightModule V
  exact {
    isIso_oplaxUnit := fun u => inferInstanceAs (IsIso (ρ_ u).hom)
    isIso_oplaxAssoc := fun u v w => inferInstanceAs (IsIso (α_ u v w).inv)
  }

end OplaxRightModule

end OplaxRightModule

section LaxModuleFunctor

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {M : Type uM} [Category.{vM} M] [OplaxRightModule V M]
variable {N : Type uN} [Category.{vN} N] [OplaxRightModule V N]
variable {P : Type uP} [Category.{vP} P] [OplaxRightModule V P]

open OplaxRightModule

/-- Definition 2.3: A lax `V`-module functor `M → N` between oplax right `V`-modules is a functor
`F : M ⥤ N` together with natural morphisms `μ m v : F(m) ◁ v ⟶ F(m ◁ v)` satisfying
associativity and unitality. -/
structure LaxModuleFunctor (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (M : Type uM) [Category.{vM} M] [OplaxRightModule V M]
    (N : Type uN) [Category.{vN} N] [OplaxRightModule V N] where
  /-- Underlying functor `M ⥤ N`. -/
  toFunctor : M ⥤ N
  /-- Laxitor `μ_{m,v} : F(m) ◁ v ⟶ F(m ◁ v)`. -/
  laxitor (m : M) (v : V) :
    actObj (V := V) (toFunctor.obj m) v ⟶ toFunctor.obj (actObj (V := V) m v)
  laxitor_natural_left {m₁ m₂ : M} (f : m₁ ⟶ m₂) (v : V) :
      actWhiskerRight (V := V) (toFunctor.map f) v ≫ laxitor m₂ v =
        laxitor m₁ v ≫ toFunctor.map (actWhiskerRight (V := V) f v) := by
    cat_disch
  laxitor_natural_right (m : M) {v₁ v₂ : V} (g : v₁ ⟶ v₂) :
      actWhiskerLeft (V := V) (toFunctor.obj m) g ≫ laxitor m v₂ =
        laxitor m v₁ ≫ toFunctor.map (actWhiskerLeft (V := V) m g) := by
    cat_disch
  laxitor_assoc (m : M) (u v : V) :
      laxitor m (u ⊗ v) ≫ toFunctor.map (oplaxAssoc (V := V) m u v) =
        oplaxAssoc (V := V) (toFunctor.obj m) u v ≫
          actWhiskerRight (V := V) (laxitor m u) v ≫ laxitor (actObj (V := V) m u) v := by
    cat_disch
  laxitor_unit (m : M) :
      laxitor m (𝟙_ V) ≫ toFunctor.map (oplaxUnit (V := V) m) =
        oplaxUnit (V := V) (toFunctor.obj m) := by
    cat_disch

attribute [reassoc (attr := simp)]
  LaxModuleFunctor.laxitor_natural_left
  LaxModuleFunctor.laxitor_natural_right
  LaxModuleFunctor.laxitor_assoc
  LaxModuleFunctor.laxitor_unit

namespace LaxModuleFunctor

/-- Definition 2.3: A lax `V`-module functor is *strongly unital* if `μ_{m, 𝟙_ V}` is an
isomorphism for every `m`. -/
def IsStronglyUnital (F : LaxModuleFunctor V M N) : Prop :=
  ∀ m : M, IsIso (F.laxitor m (𝟙_ V))

/-- Definition 2.3: A lax `V`-module functor is *strong* if `μ_{m, v}` is an isomorphism for all
`m` and `v`. -/
@[expose]
def IsStrong (F : LaxModuleFunctor V M N) : Prop :=
  ∀ (m : M) (v : V), IsIso (F.laxitor m v)

/-- Remark 2.4: Any lax `V`-module functor between strongly unital oplax `V`-modules is
automatically strongly unital. -/
theorem isStronglyUnital_of_isStronglyUnital
    [OplaxRightModule.IsStronglyUnital V M] [OplaxRightModule.IsStronglyUnital V N]
    (F : LaxModuleFunctor V M N) : F.IsStronglyUnital := by
  intro m
  have h : F.laxitor m (𝟙_ V) =
      oplaxUnit (V := V) (F.toFunctor.obj m) ≫ inv (F.toFunctor.map (oplaxUnit (V := V) m)) := by
    rw [IsIso.eq_comp_inv]
    exact F.laxitor_unit m
  rw [h]
  infer_instance

/-- The identity lax `V`-module functor. -/
@[expose]
def id (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (M : Type uM) [Category.{vM} M] [OplaxRightModule V M] :
    LaxModuleFunctor V M M where
  toFunctor := 𝟭 M
  laxitor _ _ := 𝟙 _

lemma id_isStrong : (id V M).IsStrong := fun _ _ => inferInstanceAs (IsIso (𝟙 _))

/-- Composition of lax `V`-module functors. -/
@[expose]
def comp (F : LaxModuleFunctor V M N) (G : LaxModuleFunctor V N P) :
    LaxModuleFunctor V M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  laxitor m v := G.laxitor (F.toFunctor.obj m) v ≫ G.toFunctor.map (F.laxitor m v)
  laxitor_natural_left f v := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [G.laxitor_natural_left_assoc, ← G.toFunctor.map_comp, F.laxitor_natural_left,
      G.toFunctor.map_comp, Category.assoc]
  laxitor_natural_right m _ _ g := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [G.laxitor_natural_right_assoc, ← G.toFunctor.map_comp, F.laxitor_natural_right,
      G.toFunctor.map_comp, Category.assoc]
  laxitor_assoc m u v := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, ← G.toFunctor.map_comp, F.laxitor_assoc, G.toFunctor.map_comp,
      G.toFunctor.map_comp, G.laxitor_assoc_assoc]
    simp only [Category.assoc, comp_actWhiskerRight, G.laxitor_natural_left_assoc]
  laxitor_unit m := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, ← G.toFunctor.map_comp, F.laxitor_unit, G.laxitor_unit]

lemma comp_isStrong {F : LaxModuleFunctor V M N} {G : LaxModuleFunctor V N P}
    (hF : F.IsStrong) (hG : G.IsStrong) : (F.comp G).IsStrong := by
  intro m v
  have := hF m v
  have := hG (F.toFunctor.obj m) v
  dsimp only [comp]
  infer_instance

/-- Given a strong `V`-module functor whose underlying functor is an equivalence, its quasi-inverse
inherits a strong `V`-module functor structure. -/
@[expose]
noncomputable def symmOfEquiv (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] : LaxModuleFunctor V N M :=
  let e : M ≌ N := F.toFunctor.asEquivalence
  { toFunctor := e.inverse
    laxitor := fun n v =>
      letI : IsIso (F.laxitor (e.inverse.obj n) v) := hF (e.inverse.obj n) v
      e.toAdjunction.homEquiv (actObj (V := V) (e.inverse.obj n) v) (actObj (V := V) n v)
        (inv (F.laxitor (e.inverse.obj n) v) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app n) v)
    laxitor_natural_left := by
      intro n₁ n₂ f v
      have : ∀ m w, IsIso (F.laxitor m w) := hF
      apply (e.toAdjunction.homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
        Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
      have h1 : F.toFunctor.map (actWhiskerRight (V := V) (e.inverse.map f) v) ≫
          inv (F.laxitor (e.inverse.obj n₂) v) =
          inv (F.laxitor (e.inverse.obj n₁) v) ≫
            actWhiskerRight (V := V) (F.toFunctor.map (e.inverse.map f)) v := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, F.laxitor_natural_left]
      -- Unfold oplax-module action and laxitor definitions.
      change F.toFunctor.map (actWhiskerRight (V := V) (e.inverse.map f) v) ≫
          inv (F.laxitor (e.inverse.obj n₂) v) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app n₂) v =
        (inv (F.laxitor (e.inverse.obj n₁) v) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app n₁) v) ≫ actWhiskerRight (V := V) f v
      have hn : F.toFunctor.map (e.inverse.map f) ≫ e.counitIso.hom.app n₂ =
          e.counitIso.hom.app n₁ ≫ f := e.counitIso.hom.naturality f
      rw [← Category.assoc, h1, Category.assoc, ← comp_actWhiskerRight, hn,
        comp_actWhiskerRight, Category.assoc]
    laxitor_natural_right := by
      intro n v₁ v₂ g
      have : ∀ m w, IsIso (F.laxitor m w) := hF
      apply (e.toAdjunction.homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
        Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
      have h1 : F.toFunctor.map (actWhiskerLeft (V := V) (e.inverse.obj n) g) ≫
          inv (F.laxitor (e.inverse.obj n) v₂) =
          inv (F.laxitor (e.inverse.obj n) v₁) ≫
            actWhiskerLeft (V := V) (F.toFunctor.obj (e.inverse.obj n)) g := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, F.laxitor_natural_right]
      -- Unfold oplax-module action and laxitor definitions.
      change F.toFunctor.map (actWhiskerLeft (V := V) (e.inverse.obj n) g) ≫
          inv (F.laxitor (e.inverse.obj n) v₂) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app n) v₂ =
        (inv (F.laxitor (e.inverse.obj n) v₁) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app n) v₁) ≫ actWhiskerLeft (V := V) n g
      rw [← Category.assoc, h1, Category.assoc, ← act_exchange, Category.assoc]
      rfl
    laxitor_assoc := by
      intro n u v
      have : ∀ m w, IsIso (F.laxitor m w) := hF
      apply (e.toAdjunction.homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply,
        Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
        Equiv.symm_apply_apply]
      have hF_inv : ∀ (m : M) (w : V)
          (h : actObj (V := V) m u ⟶ e.inverse.obj (actObj (V := V) n u)),
          F.toFunctor.map (actWhiskerRight (V := V) h w) ≫
            inv (F.laxitor (e.inverse.obj (actObj (V := V) n u)) w) =
          inv (F.laxitor (actObj (V := V) m u) w) ≫
            actWhiskerRight (V := V) (F.toFunctor.map h) w := by
        intro m w h
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, F.laxitor_natural_left]
      change (inv (F.laxitor (e.inverse.obj n) (u ⊗ v)) ≫ -- unfold oplax-module action
            actWhiskerRight (V := V) (e.counitIso.hom.app n) (u ⊗ v)) ≫
          oplaxAssoc (V := V) n u v =
        F.toFunctor.map (oplaxAssoc (V := V) (e.inverse.obj n) u v) ≫
          F.toFunctor.map (actWhiskerRight (V := V)
            ((e.toAdjunction.homEquiv (actObj (V := V) (e.inverse.obj n) u) (actObj (V := V) n u))
              (inv (F.laxitor (e.inverse.obj n) u) ≫
                actWhiskerRight (V := V) (e.counitIso.hom.app n) u)) v) ≫
          inv (F.laxitor (e.inverse.obj (actObj (V := V) n u)) v) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app (actObj (V := V) n u)) v
      rw [reassoc_of% (hF_inv (e.inverse.obj n) v _), ← comp_actWhiskerRight]
      have hcounit : F.toFunctor.map
            ((e.toAdjunction.homEquiv (actObj (V := V) (e.inverse.obj n) u) (actObj (V := V) n u))
              (inv (F.laxitor (e.inverse.obj n) u) ≫
                actWhiskerRight (V := V) (e.counitIso.hom.app n) u)) ≫
            e.counitIso.hom.app (actObj (V := V) n u) =
          inv (F.laxitor (e.inverse.obj n) u) ≫
            actWhiskerRight (V := V) (e.counitIso.hom.app n) u :=
        (e.toAdjunction.homEquiv _ _).symm_apply_apply _
      rw [hcounit, comp_actWhiskerRight, Category.assoc]
      have hnat : actWhiskerRight (V := V) (e.counitIso.hom.app n) (u ⊗ v) ≫
          oplaxAssoc (V := V) n u v =
          oplaxAssoc (V := V) (F.toFunctor.obj (e.inverse.obj n)) u v ≫
            actWhiskerRight (V := V) (actWhiskerRight (V := V) (e.counitIso.hom.app n) u) v :=
        oplaxAssoc_natural_left (V := V) (e.counitIso.hom.app n) u v
      rw [hnat, IsIso.inv_comp_eq, ← Category.assoc]
      have hμ := F.laxitor_assoc (e.inverse.obj n) u v
      rw [hμ, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
      rw [← comp_actWhiskerRight_assoc, IsIso.hom_inv_id, id_actWhiskerRight, Category.id_comp]
    laxitor_unit := by
      intro n
      have : ∀ m w, IsIso (F.laxitor m w) := hF
      apply (e.toAdjunction.homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
      change (inv (F.laxitor (e.inverse.obj n) (𝟙_ V)) ≫ -- unfold oplax-module action
            actWhiskerRight (V := V) (e.counitIso.hom.app n) (𝟙_ V)) ≫
          oplaxUnit (V := V) n =
        F.toFunctor.map (oplaxUnit (V := V) (e.inverse.obj n)) ≫ e.counitIso.hom.app n
      have hnat : actWhiskerRight (V := V) (e.counitIso.hom.app n) (𝟙_ V) ≫
          oplaxUnit (V := V) n =
          oplaxUnit (V := V) (F.toFunctor.obj (e.inverse.obj n)) ≫ e.counitIso.hom.app n :=
        oplaxUnit_natural (V := V) (e.counitIso.hom.app n)
      rw [Category.assoc, hnat, ← F.laxitor_unit_assoc, IsIso.inv_hom_id_assoc] }

lemma symmOfEquiv_isStrong (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] : (symmOfEquiv F hF).IsStrong := by
  intro n v
  have : ∀ m w, IsIso (F.laxitor m w) := hF
  dsimp only [symmOfEquiv]
  rw [Adjunction.homEquiv_unit]
  have : IsIso (F.toFunctor.asEquivalence.toAdjunction.unit.app
      (actObj (V := V) (F.toFunctor.asEquivalence.inverse.obj n) v)) :=
    inferInstanceAs (IsIso (F.toFunctor.asEquivalence.unitIso.hom.app _))
  infer_instance

instance symmOfEquiv_isEquivalence (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] : (symmOfEquiv F hF).toFunctor.IsEquivalence :=
  inferInstanceAs F.toFunctor.asEquivalence.inverse.IsEquivalence

/-- The underlying functor of `symmOfEquiv F hF` is `F.toFunctor.asEquivalence.inverse`. -/
lemma symmOfEquiv_toFunctor (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] :
    (symmOfEquiv F hF).toFunctor = F.toFunctor.asEquivalence.inverse :=
  rfl

/-- Module-naturality of the unit isomorphism `η : 𝟭 M ≅ F ⋙ F⁻¹` with respect to the composite
laxitor of `F.comp (symmOfEquiv F hF)`. -/
lemma unit_laxitor_symmOfEquiv (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] (m : M) (v : V) :
    let e := F.toFunctor.asEquivalence
    actWhiskerRight (V := V) (e.unitIso.hom.app m) v ≫
        (F.comp (symmOfEquiv F hF)).laxitor m v =
      e.unitIso.hom.app (actObj (V := V) m v) := by
  intro e
  have : ∀ x w, IsIso (F.laxitor x w) := hF
  apply F.toFunctor.map_injective
  -- Unfold oplax-module action and laxitor definitions.
  change F.toFunctor.map (actWhiskerRight (V := V) (e.unitIso.hom.app m) v ≫
      ((e.toAdjunction.homEquiv _ _)
          (inv (F.laxitor (e.inverse.obj (F.toFunctor.obj m)) v) ≫
            actWhiskerRight (V := V) (e.counitIso.hom.app (F.toFunctor.obj m)) v) ≫
        e.inverse.map (F.laxitor m v))) =
    F.toFunctor.map (e.unitIso.hom.app (actObj (V := V) m v))
  rw [← cancel_mono (e.counitIso.hom.app (F.toFunctor.obj (actObj (V := V) m v)))]
  have htri : F.toFunctor.map (e.unitIso.hom.app (actObj (V := V) m v)) ≫
      e.counitIso.hom.app (F.toFunctor.obj (actObj (V := V) m v)) = 𝟙 _ :=
    e.functor_unitIso_comp (actObj (V := V) m v)
  have htri_m : F.toFunctor.map (e.unitIso.hom.app m) ≫
      e.counitIso.hom.app (F.toFunctor.obj m) = 𝟙 _ :=
    e.functor_unitIso_comp m
  rw [htri]
  simp only [Functor.map_comp, Category.assoc]
  have hnat_c : F.toFunctor.map (e.inverse.map (F.laxitor m v)) ≫
      e.counitIso.hom.app (F.toFunctor.obj (actObj (V := V) m v)) =
      e.counitIso.hom.app (actObj (V := V) (F.toFunctor.obj m) v) ≫ F.laxitor m v :=
    e.counitIso.hom.naturality (F.laxitor m v)
  rw [hnat_c]
  have hcou : F.toFunctor.map ((e.toAdjunction.homEquiv _ _)
        (inv (F.laxitor (e.inverse.obj (F.toFunctor.obj m)) v) ≫
          actWhiskerRight (V := V) (e.counitIso.hom.app (F.toFunctor.obj m)) v)) ≫
      e.counitIso.hom.app (actObj (V := V) (F.toFunctor.obj m) v) =
      inv (F.laxitor (e.inverse.obj (F.toFunctor.obj m)) v) ≫
        actWhiskerRight (V := V) (e.counitIso.hom.app (F.toFunctor.obj m)) v :=
    (e.toAdjunction.homEquiv _ _).symm_apply_apply _
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.asEquivalence_functor, e] at hcou ⊢
  rw [reassoc_of% hcou]
  have hnat' : F.toFunctor.map (actWhiskerRight (V := V) (e.unitIso.hom.app m) v) ≫
      inv (F.laxitor (e.inverse.obj (F.toFunctor.obj m)) v) =
      inv (F.laxitor m v) ≫
        actWhiskerRight (V := V) (F.toFunctor.map (e.unitIso.hom.app m)) v := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (F.laxitor_natural_left (e.unitIso.hom.app m) v).symm
  dsimp only [Functor.id_obj] at htri_m
  rw [reassoc_of% hnat', ← comp_actWhiskerRight_assoc, htri_m,
    id_actWhiskerRight, Category.id_comp, IsIso.inv_hom_id]

/-- Module-naturality of the counit isomorphism `ε : F⁻¹ ⋙ F ≅ 𝟭 N` with respect to the composite
laxitor of `(symmOfEquiv F hF).comp F`. -/
lemma counit_laxitor_symmOfEquiv (F : LaxModuleFunctor V M N) (hF : F.IsStrong)
    [F.toFunctor.IsEquivalence] (n : N) (v : V) :
    let e := F.toFunctor.asEquivalence
    ((symmOfEquiv F hF).comp F).laxitor n v ≫
        e.counitIso.hom.app (actObj (V := V) n v) =
      actWhiskerRight (V := V) (e.counitIso.hom.app n) v := by
  intro e
  have : ∀ x w, IsIso (F.laxitor x w) := hF
  dsimp only [comp, symmOfEquiv, e]
  rw [Category.assoc]
  have hcou : F.toFunctor.map
        ((F.toFunctor.asEquivalence.toAdjunction.homEquiv
          (actObj (V := V) (F.toFunctor.asEquivalence.inverse.obj n) v) (actObj (V := V) n v))
          (inv (F.laxitor (F.toFunctor.asEquivalence.inverse.obj n) v) ≫
            actWhiskerRight (V := V) (F.toFunctor.asEquivalence.counitIso.hom.app n) v)) ≫
      F.toFunctor.asEquivalence.counitIso.hom.app (actObj (V := V) n v) =
      inv (F.laxitor (F.toFunctor.asEquivalence.inverse.obj n) v) ≫
        actWhiskerRight (V := V) (F.toFunctor.asEquivalence.counitIso.hom.app n) v :=
    (F.toFunctor.asEquivalence.toAdjunction.homEquiv
      (actObj (V := V) (F.toFunctor.asEquivalence.inverse.obj n) v)
      (actObj (V := V) n v)).symm_apply_apply _
  rw [hcou, IsIso.hom_inv_id_assoc]

end LaxModuleFunctor

/-- Definition 2.3: An equivalence between oplax right `V`-modules `M` and `N` consists of a
strong `V`-module functor `M → N` whose underlying functor is an equivalence of categories
(which automatically produces a quasi-inverse strong `V`-module functor via `symmOfEquiv`). -/
structure OplaxModuleEquivalence (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (M : Type uM) [Category.{vM} M] [OplaxRightModule V M]
    (N : Type uN) [Category.{vN} N] [OplaxRightModule V N] where
  /-- Forward strong `V`-module functor. -/
  functor : LaxModuleFunctor V M N
  /-- Strongness of `functor`. -/
  isStrong : functor.IsStrong
  /-- The underlying functor is an equivalence of categories. -/
  isEquiv : functor.toFunctor.IsEquivalence

namespace OplaxModuleEquivalence

attribute [instance] isEquiv

/-- Reflexivity of equivalence of oplax right `V`-modules. -/
def refl (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    (M : Type uM) [Category.{vM} M] [OplaxRightModule V M] :
    OplaxModuleEquivalence V M M where
  functor := LaxModuleFunctor.id V M
  isStrong := LaxModuleFunctor.id_isStrong
  isEquiv := inferInstanceAs (𝟭 M).IsEquivalence

/-- Symmetry of equivalence of oplax right `V`-modules. -/
@[expose]
noncomputable def symm (e : OplaxModuleEquivalence V M N) :
    OplaxModuleEquivalence V N M where
  functor := LaxModuleFunctor.symmOfEquiv e.functor e.isStrong
  isStrong := LaxModuleFunctor.symmOfEquiv_isStrong e.functor e.isStrong
  isEquiv := LaxModuleFunctor.symmOfEquiv_isEquivalence e.functor e.isStrong

/-- Transitivity of equivalence of oplax right `V`-modules. -/
def trans (e₁ : OplaxModuleEquivalence V M N) (e₂ : OplaxModuleEquivalence V N P) :
    OplaxModuleEquivalence V M P where
  functor := e₁.functor.comp e₂.functor
  isStrong := LaxModuleFunctor.comp_isStrong e₁.isStrong e₂.isStrong
  isEquiv := by
    -- Unfold target to definitional `IsIso`/`IsEquivalence` form.
    change (e₁.functor.toFunctor ⋙ e₂.functor.toFunctor).IsEquivalence
    infer_instance

/-- Equivalence of oplax right `V`-modules preserves strong unitality. -/
lemma isStronglyUnital_iff (e : OplaxModuleEquivalence V M N) :
    OplaxRightModule.IsStronglyUnital V M ↔ OplaxRightModule.IsStronglyUnital V N := by
  constructor
  · intro _
    refine ⟨fun n => ?_⟩
    have hF := e.symm.functor.laxitor_unit n
    have : IsIso (e.symm.functor.laxitor n (𝟙_ V)) := e.symm.isStrong n (𝟙_ V)
    have h1 : e.symm.functor.toFunctor.map (oplaxUnit (V := V) n) =
        inv (e.symm.functor.laxitor n (𝟙_ V)) ≫
          oplaxUnit (V := V) (e.symm.functor.toFunctor.obj n) := by
      rw [IsIso.eq_inv_comp, hF]
    have : IsIso (e.symm.functor.toFunctor.map (oplaxUnit (V := V) n)) := by
      rw [h1]; infer_instance
    exact isIso_of_reflects_iso (oplaxUnit (V := V) n) e.symm.functor.toFunctor
  · intro _
    refine ⟨fun m => ?_⟩
    have hF := e.functor.laxitor_unit m
    have : IsIso (e.functor.laxitor m (𝟙_ V)) := e.isStrong m (𝟙_ V)
    have h1 : e.functor.toFunctor.map (oplaxUnit (V := V) m) =
        inv (e.functor.laxitor m (𝟙_ V)) ≫
          oplaxUnit (V := V) (e.functor.toFunctor.obj m) := by
      rw [IsIso.eq_inv_comp, hF]
    have : IsIso (e.functor.toFunctor.map (oplaxUnit (V := V) m)) := by
      rw [h1]; infer_instance
    exact isIso_of_reflects_iso (oplaxUnit (V := V) m) e.functor.toFunctor

/-- Equivalence of oplax right `V`-modules preserves strongness. -/
lemma isStrong_iff (e : OplaxModuleEquivalence V M N) :
    OplaxRightModule.IsStrong V M ↔ OplaxRightModule.IsStrong V N := by
  constructor
  · intro _
    have : OplaxRightModule.IsStronglyUnital V N := (isStronglyUnital_iff e).mp inferInstance
    refine ⟨fun n u v => ?_⟩
    have hF := e.symm.functor.laxitor_assoc n u v
    have : ∀ x w, IsIso (e.symm.functor.laxitor x w) := e.symm.isStrong
    have h1 : e.symm.functor.toFunctor.map (oplaxAssoc (V := V) n u v) =
        inv (e.symm.functor.laxitor n (u ⊗ v)) ≫
          oplaxAssoc (V := V) (e.symm.functor.toFunctor.obj n) u v ≫
          actWhiskerRight (V := V) (e.symm.functor.laxitor n u) v ≫
          e.symm.functor.laxitor (actObj (V := V) n u) v := by
      rw [IsIso.eq_inv_comp, hF]
    have : IsIso (e.symm.functor.toFunctor.map (oplaxAssoc (V := V) n u v)) := by
      rw [h1]; infer_instance
    exact isIso_of_reflects_iso (oplaxAssoc (V := V) n u v) e.symm.functor.toFunctor
  · intro _
    have : OplaxRightModule.IsStronglyUnital V M := (isStronglyUnital_iff e).mpr inferInstance
    refine ⟨fun m u v => ?_⟩
    have hF := e.functor.laxitor_assoc m u v
    have : ∀ x w, IsIso (e.functor.laxitor x w) := e.isStrong
    have h1 : e.functor.toFunctor.map (oplaxAssoc (V := V) m u v) =
        inv (e.functor.laxitor m (u ⊗ v)) ≫
          oplaxAssoc (V := V) (e.functor.toFunctor.obj m) u v ≫
          actWhiskerRight (V := V) (e.functor.laxitor m u) v ≫
          e.functor.laxitor (actObj (V := V) m u) v := by
      rw [IsIso.eq_inv_comp, hF]
    have : IsIso (e.functor.toFunctor.map (oplaxAssoc (V := V) m u v)) := by
      rw [h1]; infer_instance
    exact isIso_of_reflects_iso (oplaxAssoc (V := V) m u v) e.functor.toFunctor

end OplaxModuleEquivalence

end LaxModuleFunctor

end Papers.arxiv_1809_09782
