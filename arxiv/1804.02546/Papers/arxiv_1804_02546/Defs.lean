module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meven Bertrand, Jurriaan Rot, "Coalgebraic
   Determinization of Alternating Automata", arXiv:1804.02546, https://arxiv.org/abs/1804.02546.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Category.PartOrd

/-!
# Core Categorical Definitions for Coalgebraic Determinization

This module formalizes the foundational categorical definitions and constructions from Sections 2,
3, and 4 of Bertrand and Rot, *Coalgebraic Determinization of Alternating Automata*
(`arXiv:1804.02546`), reusing Mathlib's `Category`, `Functor`, `NatTrans`, `Monad`, `Adjunction`,
`Monad.Algebra`, `Endofunctor.Coalgebra`, `Limits.IsTerminal`, `Type u`, and `PartOrd`.

## Main definitions

- `prodLeftFunctor`, `prodRightFunctor`, `prodSwapNatTrans`: product endofunctors on `Type u` and
  their symmetry natural transformation (Section 2.1–2.2).
- `expFunctor`: exponential endofunctor `(-)^X` on `Type u` (Section 2.1).
- `powersetPosetFunctor`, `powersetFunctor`, `powersetMonad`: the powerset functor into `PartOrd`
  and `Type u` and the powerset monad on `Type u` (Section 2.1–2.2).
- `discretePartialOrder`, `discreteOrderFunctor`, `discreteForgetAdj`: the discrete-order functor
  `O : Type u ⥤ PartOrd.{u}` and the adjunction `O ⊣ forget PartOrd` (Section 2.2).
- `streamFunctor`, `mooreFunctor`, `detFunctor`: endofunctors for stream systems, Moore machines,
  and deterministic automata (Section 3.1).
- `strength`, `strengthNatTrans`: the canonical exponent strength
  `T (Y → X) → (Y → T X)` of an endofunctor on `Type u` (Section 3.3).
- `DistributiveLaw`: distributive law of a monad over an endofunctor (Section 3.4).
- `MonadDistributiveLaw`: Beck distributive law between two monads (Section 4.2).
-/

public section

namespace Papers.arxiv_1804_02546

open CategoryTheory

universe v u

section BasicFunctors

/-- The left Cartesian product endofunctor `Y ↦ X × Y` on `Type u` (Section 2.1). -/
@[expose]
def prodLeftFunctor (X : Type u) : Type u ⥤ Type u where
  obj Y := X × Y
  map f := TypeCat.ofHom fun p ↦ (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right Cartesian product endofunctor `Y ↦ Y × X` on `Type u` (Section 2.2). -/
@[expose]
def prodRightFunctor (X : Type u) : Type u ⥤ Type u where
  obj Y := Y × X
  map f := TypeCat.ofHom fun p ↦ (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The symmetry natural transformation `X × (-) ⟹ (-) × X` on `Type u` (Section 2.2). -/
@[expose]
def prodSwapNatTrans (X : Type u) : prodLeftFunctor X ⟶ prodRightFunctor X where
  app _ := TypeCat.ofHom Prod.swap
  naturality _ _ _ := rfl

/-- The exponential endofunctor `Y ↦ (X → Y)` on `Type u` (Section 2.1). -/
@[expose]
def expFunctor (X : Type u) : Type u ⥤ Type u where
  obj Y := X → Y
  map f := TypeCat.ofHom fun g x ↦ f (g x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The powerset functor `P : Type u ⥤ PartOrd.{u}` sending `X` to `(Set X, ⊆)` and `f` to the
direct image `f '' ·` (Section 2.1). -/
@[expose]
def powersetPosetFunctor : Type u ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Set X)
  map f := PartOrd.ofHom ⟨Set.image f, fun _ _ h ↦ Set.image_mono h⟩
  map_id _ := PartOrd.ext fun s ↦ Set.image_id s
  map_comp f g := PartOrd.ext fun s ↦ Set.image_comp g f s

/-- The powerset endofunctor `P : Type u ⥤ Type u` obtained by forgetting the inclusion order
(Section 2.1). -/
@[expose]
def powersetFunctor : Type u ⥤ Type u :=
  powersetPosetFunctor.{u} ⋙ forget PartOrd.{u}

/-- The powerset monad `(P, η, μ)` on `Type u`, with unit `x ↦ {x}` and multiplication
`S ↦ ⋃₀ S` (Section 2.2). -/
@[expose]
def powersetMonad : Monad (Type u) where
  toFunctor := powersetFunctor.{u}
  η :=
    { app _ := TypeCat.ofHom fun x ↦ ({x} : Set _)
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
        (Set.image_singleton (f := f) (a := x)).symm }
  μ :=
    { app _ := TypeCat.ofHom Set.sUnion
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun S ↦ by
        change ⋃₀ ((Set.image f) '' S) = f '' (⋃₀ S)
        ext y
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, ⟨x, hx, rfl⟩⟩
          exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
        · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
          exact ⟨f '' s, ⟨s, hs, rfl⟩, ⟨x, hx, rfl⟩⟩ }
  assoc X := ConcreteCategory.hom_ext _ _ fun (S : Set (Set (Set X))) ↦ by
    change ⋃₀ (Set.sUnion '' S) = ⋃₀ (⋃₀ S)
    ext x
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, ⟨t, ht, hx⟩⟩
      exact ⟨t, ⟨T, hT, ht⟩, hx⟩
    · rintro ⟨t, ⟨T, hT, ht⟩, hx⟩
      exact ⟨⋃₀ T, ⟨T, hT, rfl⟩, ⟨t, ht, hx⟩⟩
  left_unit X := ConcreteCategory.hom_ext _ _ fun (s : Set X) ↦ by
    change ⋃₀ ({s} : Set (Set X)) = s
    ext x
    constructor
    · rintro ⟨t, rfl, hx⟩
      exact hx
    · intro hx
      exact ⟨s, rfl, hx⟩
  right_unit X := ConcreteCategory.hom_ext _ _ fun (s : Set X) ↦ by
    change ⋃₀ ((fun x ↦ ({x} : Set X)) '' s) = s
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      exact (Set.mem_singleton_iff.mp hxy) ▸ hy
    · intro hx
      exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩

/-- Explicit action of the unit of `powersetMonad`. -/
lemma powersetMonad_η_apply {X : Type u} (x : X) :
    powersetMonad.η.app X x = ({x} : Set X) :=
  rfl

/-- Explicit action of the multiplication of `powersetMonad`. -/
lemma powersetMonad_μ_apply {X : Type u} (S : Set (Set X)) :
    powersetMonad.μ.app X S = ⋃₀ S :=
  rfl

@[simp]
lemma powersetMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (s : Set X) :
    powersetMonad.map f s = f '' s :=
  rfl

end BasicFunctors

section DiscreteOrder

/-- The discrete partial order on a type `X`, in which `x ≤ y` holds iff `x = y` (Section 2.2). -/
@[expose, instance_reducible]
def discretePartialOrder (X : Type u) : PartialOrder X where
  le := (· = ·)
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
  le_antisymm _ _ h _ := h

lemma discretePartialOrder_le_iff {X : Type u} (x y : X) :
    (discretePartialOrder X).le x y ↔ x = y :=
  Iff.rfl

/-- The discrete order functor `O : Type u ⥤ PartOrd.{u}`, mapping a set `X` to `(X, =)` and a
function `f` to itself (Section 2.2, Definition "Discrete order functor"). -/
@[expose]
def discreteOrderFunctor : Type u ⥤ PartOrd.{u} where
  obj X := @PartOrd.of X (discretePartialOrder X)
  map {X Y} f := @PartOrd.ofHom X Y (discretePartialOrder X) (discretePartialOrder Y)
    (@OrderHom.mk X Y (discretePartialOrder X).toPreorder (discretePartialOrder Y).toPreorder
      f (fun _ _ h ↦ congrArg f h))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma discreteOrderFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (x : X) :
    (discreteOrderFunctor.map f) x = f x :=
  rfl

/-- Proposition (Adjunction for `O`, Section 2.2): `discreteOrderFunctor` is left adjoint to the
forgetful functor `forget PartOrd`, with identity unit and identity-on-elements counit. -/
@[expose]
def discreteForgetAdj : discreteOrderFunctor.{u} ⊣ forget PartOrd.{u} :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app X := 𝟙 X
          naturality _ _ _ := rfl }
      counit :=
        { app P := @PartOrd.ofHom P P (discretePartialOrder P) P.str
            (@OrderHom.mk P P (discretePartialOrder P).toPreorder P.str.toPreorder
              id (fun _ _ h ↦ h ▸ le_rfl))
          naturality _ _ _ := rfl }
      left_triangle := by
        ext X
        rfl
      right_triangle := by
        ext P
        rfl }

@[simp]
lemma discreteForgetAdj_unit_app (X : Type u) :
    discreteForgetAdj.unit.app X = 𝟙 X :=
  rfl

/-- Explicit action of the counit of `discreteForgetAdj` on elements. -/
lemma discreteForgetAdj_counit_app_apply (P : PartOrd.{u}) (x : P) :
    (discreteForgetAdj.counit.app P) x = x :=
  rfl

end DiscreteOrder

section AutomatonFunctors

/-- The stream-system endofunctor `X ↦ A × X` on `Type u` (Section 3.1). -/
abbrev streamFunctor (A : Type u) : Type u ⥤ Type u :=
  prodLeftFunctor A

/-- The Moore-automaton endofunctor `X ↦ B × (A → X)` on `Type u` with output alphabet `B` and
input alphabet `A`. When `B = Bool`, this is the deterministic automaton functor `D`
(Section 3.1). -/
@[expose]
def mooreFunctor (B A : Type u) : Type u ⥤ Type u where
  obj X := B × (A → X)
  map f := TypeCat.ofHom fun p ↦ (p.1, fun a ↦ f (p.2 a))
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma mooreFunctor_map_apply {B A X Y : Type u} (f : X ⟶ Y) (p : B × (A → X)) :
    (mooreFunctor B A).map f p = (p.1, fun a ↦ f (p.2 a)) :=
  rfl

/-- The deterministic automaton endofunctor `D = 2 × (-)^A` on `Type` (Section 3.1). -/
abbrev detFunctor (A : Type) : Type ⥤ Type :=
  mooreFunctor Bool A

end AutomatonFunctors

section Strength

/-- The strength `st : T (Y → X) → (Y → T X)` of a functor `T : Type u ⥤ Type u`, defined by
`st f y = T (fun h ↦ h y) f` (Section 3.3, Definition "Strength"). -/
@[expose]
def strength (T : Type u ⥤ Type u) (X Y : Type u) (f : T.obj (Y → X)) (y : Y) : T.obj X :=
  T.map (TypeCat.ofHom fun h : Y → X ↦ h y) f

/-- The strength as a natural transformation `(-)^Y ⋙ T ⟶ T ⋙ (-)^Y` (Section 3.3). -/
@[expose]
def strengthNatTrans (T : Type u ⥤ Type u) (Y : Type u) :
    expFunctor Y ⋙ T ⟶ T ⋙ expFunctor Y where
  app X := TypeCat.ofHom (strength T X Y)
  naturality X₁ X₂ g := ConcreteCategory.hom_ext _ _ fun f ↦ funext fun y ↦ by
    change T.map (TypeCat.ofHom fun h ↦ h y) (T.map ((expFunctor Y).map g) f) =
      T.map g (T.map (TypeCat.ofHom fun h ↦ h y) f)
    have h1 := ConcreteCategory.congr_hom (T.map_comp ((expFunctor Y).map g)
      (TypeCat.ofHom fun h : Y → X₂ ↦ h y)) f
    have h2 := ConcreteCategory.congr_hom (T.map_comp
      (TypeCat.ofHom fun h : Y → X₁ ↦ h y) g) f
    exact h1.symm.trans h2

/-- Explicit action of `strengthNatTrans` on elements. -/
lemma strengthNatTrans_app_apply (T : Type u ⥤ Type u) (Y X : Type u)
    (f : T.obj (Y → X)) (y : Y) :
    (strengthNatTrans T Y).app X f y = strength T X Y f y :=
  rfl

end Strength

section DistributiveLaws

/-- A distributive law of a monad `T` over an endofunctor `G` on a category `C`, consisting of a
natural transformation `λ : G ⋙ T ⟶ T ⋙ G` compatible with the unit and multiplication of `T`
(Section 3.4, Definition "Distributive law"). -/
@[ext]
structure DistributiveLaw {C : Type u} [Category.{v} C] (T : Monad C) (G : C ⥤ C) where
  /-- The underlying natural transformation `T G ⟹ G T`. -/
  natTrans : G ⋙ T.toFunctor ⟶ T.toFunctor ⋙ G
  /-- Compatibility with the unit: `η_{G X} ≫ λ_X = G (η_X)`. -/
  unit (X : C) : T.η.app (G.obj X) ≫ natTrans.app X = G.map (T.η.app X)
  /-- Compatibility with the multiplication:
  `μ_{G X} ≫ λ_X = T (λ_X) ≫ λ_{T X} ≫ G (μ_X)`. -/
  mul (X : C) :
    T.μ.app (G.obj X) ≫ natTrans.app X =
      T.map (natTrans.app X) ≫ natTrans.app (T.obj X) ≫ G.map (T.μ.app X)

attribute [reassoc (attr := simp)] DistributiveLaw.unit DistributiveLaw.mul

/-- A Beck distributive law between two monads `T₁` and `T₂` on a category `C`, consisting of a
natural transformation `λ : T₂ ⋙ T₁ ⟶ T₁ ⋙ T₂` (`T₁ T₂ ⟹ T₂ T₁` in functional order)
compatible with the units and multiplications of both monads (Section 4.2, Appendix A.3). -/
@[ext]
structure MonadDistributiveLaw {C : Type u} [Category.{v} C] (T₁ T₂ : Monad C) where
  /-- The underlying natural transformation `T₁ T₂ ⟹ T₂ T₁`. -/
  natTrans : T₂.toFunctor ⋙ T₁.toFunctor ⟶ T₁.toFunctor ⋙ T₂.toFunctor
  /-- Compatibility with `η₁`: `η₁_{T₂ X} ≫ λ_X = T₂ (η₁_X)`. -/
  unit_left (X : C) : T₁.η.app (T₂.obj X) ≫ natTrans.app X = T₂.map (T₁.η.app X)
  /-- Compatibility with `η₂`: `T₁ (η₂_X) ≫ λ_X = η₂_{T₁ X}`. -/
  unit_right (X : C) : T₁.map (T₂.η.app X) ≫ natTrans.app X = T₂.η.app (T₁.obj X)
  /-- Compatibility with `μ₁`:
  `μ₁_{T₂ X} ≫ λ_X = T₁ (λ_X) ≫ λ_{T₁ X} ≫ T₂ (μ₁_X)`. -/
  mul_left (X : C) :
    T₁.μ.app (T₂.obj X) ≫ natTrans.app X =
      T₁.map (natTrans.app X) ≫ natTrans.app (T₁.obj X) ≫ T₂.map (T₁.μ.app X)
  /-- Compatibility with `μ₂`:
  `T₁ (μ₂_X) ≫ λ_X = λ_{T₂ X} ≫ T₂ (λ_X) ≫ μ₂_{T₁ X}`. -/
  mul_right (X : C) :
    T₁.map (T₂.μ.app X) ≫ natTrans.app X =
      natTrans.app (T₂.obj X) ≫ T₂.map (natTrans.app X) ≫ T₂.μ.app (T₁.obj X)

attribute [reassoc (attr := simp)] MonadDistributiveLaw.unit_left MonadDistributiveLaw.unit_right
  MonadDistributiveLaw.mul_left MonadDistributiveLaw.mul_right

/-- Every distributive law between monads `T₁` and `T₂` forgets to a distributive law of `T₁` over
the underlying functor of `T₂`. -/
@[expose]
def MonadDistributiveLaw.toDistributiveLaw {C : Type u} [Category.{v} C]
    {T₁ T₂ : Monad C} (d : MonadDistributiveLaw T₁ T₂) :
    DistributiveLaw T₁ T₂.toFunctor where
  natTrans := d.natTrans
  unit := d.unit_left
  mul := d.mul_left

end DistributiveLaws

end Papers.arxiv_1804_02546
