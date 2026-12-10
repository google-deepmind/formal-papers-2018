/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiyared Iampan, "The UP-Isomorphism
   Theorems for UP-algebras", arXiv:1808.07370 (v1), https://arxiv.org/abs/1808.07370. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal

/-!
# UP-Homomorphisms, UP-Isomorphisms, Kernels, and Images

This module develops morphisms and structural transfer theorems for UP-algebras following
Iampan (2017):

- Bundled UP-homomorphisms (`PaperLib.Logic.UPAlgebra.Hom`) and UP-isomorphisms
  (`PaperLib.Logic.UPAlgebra.Equiv`), with identity, composition, inversion (`Equiv.refl`,
  `Equiv.symm`, `Equiv.trans`), and construction from bijective homomorphisms
  (`Equiv.ofBijective`).
- The canonical quotient epimorphism `Ideal.mkHom : Hom A B.Quotient` with kernel `B`.
- Structural preservation properties of UP-homomorphisms: preservation of `upZero` (`map_upZero`)
  and the UP-ordering (`map_upLe`); direct and inverse images of UP-subalgebras (`Subalgebra.map`,
  `Hom.range`, `Subalgebra.comap`, `Hom.kerSubalgebra`) and UP-ideals (`Ideal.comap`, `Hom.ker`,
  `Ideal.mapRange`, `Ideal.mapOfSurjective`); and the injectivity criterion
  `ker_eq_bot_iff_injective`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Logic.UPAlgebra.Hom`: bundled UP-homomorphisms preserving `upOp`.
* `PaperLib.Logic.UPAlgebra.Hom.id`, `PaperLib.Logic.UPAlgebra.Hom.comp`,
  `PaperLib.Logic.UPAlgebra.Subalgebra.subtypeHom`: identity, composition, and subalgebra inclusion.
* `PaperLib.Logic.UPAlgebra.Equiv`, `PaperLib.Logic.UPAlgebra.Equiv.toHom`,
  `PaperLib.Logic.UPAlgebra.Equiv.refl`, `PaperLib.Logic.UPAlgebra.Equiv.symm`,
  `PaperLib.Logic.UPAlgebra.Equiv.trans`, `PaperLib.Logic.UPAlgebra.Equiv.ofBijective`:
  UP-isomorphisms and their groupoid operations.
* `PaperLib.Logic.UPAlgebra.Ideal.mkHom`: natural quotient epimorphism `A → A / ~_B`.
* `PaperLib.Logic.UPAlgebra.Subalgebra.map`, `PaperLib.Logic.UPAlgebra.Hom.range`,
  `PaperLib.Logic.UPAlgebra.Hom.rangeRestrict`, `PaperLib.Logic.UPAlgebra.Subalgebra.comap`,
  `PaperLib.Logic.UPAlgebra.Hom.kerSubalgebra`: direct/inverse subalgebra images, range, and kernel
  subalgebra.
* `PaperLib.Logic.UPAlgebra.Ideal.comap`, `PaperLib.Logic.UPAlgebra.Hom.ker`,
  `PaperLib.Logic.UPAlgebra.Ideal.restrict`, `PaperLib.Logic.UPAlgebra.Ideal.mapRange`,
  `PaperLib.Logic.UPAlgebra.Ideal.mapOfSurjective`: inverse/direct ideal images, kernel ideal, and
  restriction.

## Main results

* `PaperLib.Logic.UPAlgebra.Hom.map_upZero`, `PaperLib.Logic.UPAlgebra.Hom.map_upLe`: preservation
  of `upZero` and `upLe`.
* `PaperLib.Logic.UPAlgebra.Subalgebra.subtypeHom_injective`: injectivity of subalgebra inclusion.
* `PaperLib.Logic.UPAlgebra.Ideal.mkHom_surjective`, `PaperLib.Logic.UPAlgebra.Ideal.ker_mkHom`:
  surjectivity and kernel of the canonical quotient projection.
* `PaperLib.Logic.UPAlgebra.Hom.rangeRestrict_surjective`,
  `PaperLib.Logic.UPAlgebra.Hom.ker_toSubalgebra`, `PaperLib.Logic.UPAlgebra.Hom.ker_rangeRestrict`:
  surjectivity onto the range and kernel identities.
* `PaperLib.Logic.UPAlgebra.Ideal.comap_mono`: monotonicity of inverse images of UP-ideals.
* `PaperLib.Logic.UPAlgebra.Hom.ker_eq_bot_iff_injective`: a UP-homomorphism is injective iff its
  kernel is `⊥`.

## References

* A. Iampan, *A new branch of the logical algebra: UP-algebras*, J. Algebra Relat. Top. **5**
  (2017), no. 1, 35--54, `doi:10.22124/jart.2017.2403`.

## Tags

UP-algebra, UP-homomorphism, UP-isomorphism, UP-ideal, kernel
-/

public section

universe u v w

namespace PaperLib.Logic

namespace UPAlgebra

/-! ### UP-Homomorphisms -/

/-- A UP-homomorphism between UP-algebras `A` and `B`: a map preserving the binary operation
`upOp`. Preservation of `upZero` follows automatically from `x · x = 0`. -/
structure Hom (A : Type u) (B : Type v) [UPAlgebra A] [UPAlgebra B] where
  /-- Underlying function of the UP-homomorphism. -/
  toFun : A → B
  /-- Preservation of the binary operation `upOp`. -/
  map_upOp' : ∀ x y : A, toFun (upOp x y) = upOp (toFun x) (toFun y)

namespace Hom

/-- The identity UP-homomorphism on `A`. -/
def id (A : Type u) [UPAlgebra A] : Hom A A where
  toFun x := x
  map_upOp' _ _ := rfl

section Basic

variable {A : Type u} {B : Type v} {C : Type w} [UPAlgebra A] [UPAlgebra B] [UPAlgebra C]

instance instFunLike : FunLike (Hom A B) A B where
  coe f := f.toFun
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Extensionality for UP-homomorphisms. -/
@[ext]
theorem ext {f g : Hom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercing `Hom.mk f hf` to a function recovers `f`. -/
@[simp]
theorem coe_mk (f : A → B) (hf : ∀ x y : A, f (upOp x y) = upOp (f x) (f y)) :
    ⇑(Hom.mk f hf) = f := by
  rfl

/-- A UP-homomorphism preserves the binary operation `upOp`. -/
@[simp]
theorem map_upOp (f : Hom A B) (x y : A) : f (upOp x y) = upOp (f x) (f y) :=
  f.map_upOp' x y

/-- Every UP-homomorphism preserves the distinguished constant `upZero`. -/
@[simp]
theorem map_upZero (f : Hom A B) : f upZero = upZero := by
  calc
    f upZero = f (upOp upZero upZero) := by rw [upOp_self]
    _ = upOp (f upZero) (f upZero) := f.map_upOp upZero upZero
    _ = upZero := upOp_self _

/-- Every UP-homomorphism is monotone with respect to the UP-ordering. -/
theorem map_upLe (f : Hom A B) {x y : A} (h : upLe x y) : upLe (f x) (f y) := by
  rw [upLe_iff] at h ⊢
  calc
    upOp (f x) (f y) = f (upOp x y) := (f.map_upOp x y).symm
    _ = f upZero := by rw [h]
    _ = upZero := f.map_upZero

/-- Pointwise action of the identity UP-homomorphism. -/
@[simp]
theorem id_apply (x : A) : Hom.id A x = x := by
  rfl

/-- Composition of UP-homomorphisms. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun x := g (f x)
  map_upOp' x y := by rw [f.map_upOp, g.map_upOp]

/-- Pointwise evaluation of composite UP-homomorphisms. -/
@[simp]
theorem comp_apply (g : Hom B C) (f : Hom A B) (x : A) : g.comp f x = g (f x) := by
  rfl

/-- Function-level formula for composition of UP-homomorphisms. -/
theorem coe_comp (g : Hom B C) (f : Hom A B) : ⇑(g.comp f) = g ∘ f := by
  rfl

/-- Right identity law for UP-homomorphism composition. -/
@[simp]
theorem comp_id (f : Hom A B) : f.comp (Hom.id A) = f := by
  ext x
  rfl

/-- Left identity law for UP-homomorphism composition. -/
@[simp]
theorem id_comp (f : Hom A B) : (Hom.id B).comp f = f := by
  ext x
  rfl

/-- Associativity of composition of UP-homomorphisms. -/
theorem comp_assoc {D : Type*} [UPAlgebra D] (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

end Basic

end Hom

/-- The canonical inclusion UP-homomorphism of a UP-subalgebra `S ⊆ A`. -/
def Subalgebra.subtypeHom {A : Type u} [UPAlgebra A] (S : Subalgebra A) : Hom S A where
  toFun x := x.1
  map_upOp' _ _ := rfl

/-- Pointwise evaluation of the inclusion homomorphism `Subalgebra.subtypeHom`. -/
@[simp]
theorem Subalgebra.subtypeHom_apply {A : Type u} [UPAlgebra A] (S : Subalgebra A) (x : S) :
    S.subtypeHom x = x.1 := by
  rfl

/-- The inclusion homomorphism of a UP-subalgebra is injective. -/
theorem Subalgebra.subtypeHom_injective {A : Type u} [UPAlgebra A] (S : Subalgebra A) :
    Function.Injective S.subtypeHom :=
  Subtype.val_injective

/-! ### UP-Isomorphisms -/

/-- A UP-isomorphism between UP-algebras `A` and `B`: a bijective UP-homomorphism bundled with
its two-sided inverse. -/
structure Equiv (A : Type u) (B : Type v) [UPAlgebra A] [UPAlgebra B] extends A ≃ B where
  /-- Preservation of the binary operation `upOp`. -/
  map_upOp' : ∀ x y : A, toFun (upOp x y) = upOp (toFun x) (toFun y)

namespace Equiv

/-- The identity mapping on a UP-algebra is a UP-isomorphism. -/
def refl (A : Type u) [UPAlgebra A] : Equiv A A where
  toEquiv := _root_.Equiv.refl A
  map_upOp' _ _ := rfl

section Basic

variable {A : Type u} {B : Type v} {C : Type w} [UPAlgebra A] [UPAlgebra B] [UPAlgebra C]

/-- Injectivity of the coercion from `Equiv A B` to `A ≃ B`. -/
theorem toEquiv_injective : Function.Injective (Equiv.toEquiv (A := A) (B := B)) :=
  fun | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instEquivLike : EquivLike (Equiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (DFunLike.coe_injective h)

/-- Extensionality for UP-isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : Equiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying UP-homomorphism of a UP-isomorphism. -/
def toHom (e : Equiv A B) : Hom A B where
  toFun := e
  map_upOp' := e.map_upOp'

/-- Pointwise evaluation of the underlying UP-homomorphism `Equiv.toHom`. -/
@[simp]
theorem toHom_apply (e : Equiv A B) (x : A) : e.toHom x = e x := by
  rfl

/-- A UP-isomorphism preserves the binary operation `upOp`. -/
@[simp]
theorem map_upOp (e : Equiv A B) (x y : A) : e (upOp x y) = upOp (e x) (e y) :=
  e.map_upOp' x y

/-- Every UP-isomorphism preserves the distinguished constant `upZero`. -/
@[simp]
theorem map_upZero (e : Equiv A B) : e upZero = upZero :=
  e.toHom.map_upZero

/-- Pointwise evaluation of the identity UP-isomorphism. -/
@[simp]
theorem refl_apply (x : A) : Equiv.refl A x = x := by
  rfl

/-- The inverse of a UP-isomorphism is a UP-isomorphism. -/
def symm (e : Equiv A B) : Equiv B A where
  toEquiv := e.toEquiv.symm
  map_upOp' x y := by
    apply e.toEquiv.injective
    have h1 : e.toEquiv (e.toEquiv.symm (upOp x y)) = upOp x y := e.toEquiv.apply_symm_apply _
    have h2 : e.toEquiv (upOp (e.toEquiv.symm x) (e.toEquiv.symm y)) = upOp x y := by
      change e (upOp (e.toEquiv.symm x) (e.toEquiv.symm y)) = upOp x y
      rw [e.map_upOp]
      exact congrArg₂ upOp (e.toEquiv.apply_symm_apply x) (e.toEquiv.apply_symm_apply y)
    exact h1.trans h2.symm

/-- Left inverse cancellation for UP-isomorphisms. -/
@[simp]
theorem symm_apply_apply (e : Equiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

/-- Right inverse cancellation for UP-isomorphisms. -/
@[simp]
theorem apply_symm_apply (e : Equiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- The composition of two UP-isomorphisms is a UP-isomorphism. -/
def trans (e₁ : Equiv A B) (e₂ : Equiv B C) : Equiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_upOp' x y := by
    change e₂ (e₁ (upOp x y)) = upOp (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_upOp, e₂.map_upOp]

/-- Pointwise evaluation of composite UP-isomorphisms. -/
@[simp]
theorem trans_apply (e₁ : Equiv A B) (e₂ : Equiv B C) (x : A) :
    e₁.trans e₂ x = e₂ (e₁ x) := by
  rfl

/-- Construct a UP-isomorphism from a bijective UP-homomorphism. -/
noncomputable def ofBijective (f : Hom A B) (hf : Function.Bijective f) : Equiv A B where
  toEquiv := _root_.Equiv.ofBijective f hf
  map_upOp' x y := f.map_upOp x y

/-- Pointwise evaluation of `Equiv.ofBijective`. -/
@[simp]
theorem ofBijective_apply (f : Hom A B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := by
  rfl

end Basic

end Equiv

/-! ### Natural Projection -/

section Projection

variable {A : Type u} [UPAlgebra A]

/-- The natural projection UP-homomorphism `π_B : A → A / ~_B`, `x ↦ (x)_{~_B}`. -/
def Ideal.mkHom (B : Ideal A) : Hom A B.Quotient where
  toFun := Ideal.Quotient.mk B
  map_upOp' x y := Ideal.Quotient.mk_upOp B x y

/-- Pointwise evaluation of the natural projection `Ideal.mkHom`. -/
@[simp]
theorem Ideal.mkHom_apply (B : Ideal A) (x : A) : B.mkHom x = Ideal.Quotient.mk B x := by
  rfl

/-- The natural projection `π_B : A → A / ~_B` is a UP-epimorphism (surjective). -/
theorem Ideal.mkHom_surjective (B : Ideal A) : Function.Surjective B.mkHom :=
  Ideal.Quotient.mk_surjective B

end Projection

/-! ### Images, Inverse Images, Range, and Kernel -/

section MapComap

variable {A : Type u} {B : Type v} [UPAlgebra A] [UPAlgebra B]

/-- The image `f(C)` of a UP-subalgebra `C` of `A` under a UP-homomorphism `f : A → B`. -/
def Subalgebra.map (f : Hom A B) (C : Subalgebra A) : Subalgebra B where
  carrier := f '' (C : Set A)
  upZero_mem' := ⟨upZero, C.upZero_mem, f.map_upZero⟩
  upOp_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨upOp x y, C.upOp_mem hx hy, f.map_upOp x y⟩

/-- Carrier set of the direct image `Subalgebra.map`. -/
@[simp]
theorem Subalgebra.coe_map (f : Hom A B) (C : Subalgebra A) :
    (C.map f : Set B) = f '' (C : Set A) := by
  rfl

/-- Membership characterization for the direct image `Subalgebra.map`. -/
@[simp]
theorem Subalgebra.mem_map {f : Hom A B} {C : Subalgebra A} {y : B} :
    y ∈ C.map f ↔ ∃ x ∈ C, f x = y := by
  rfl

/-- The image `Im(f)` of a UP-homomorphism `f : A → B`, as a UP-subalgebra of `B`. -/
def Hom.range (f : Hom A B) : Subalgebra B :=
  (⊤ : Subalgebra A).map f

/-- Definitional expansion of `Hom.range`. -/
theorem Hom.range_def (f : Hom A B) : f.range = (⊤ : Subalgebra A).map f := by
  rfl

/-- Membership characterization for `Hom.range`. -/
@[simp]
theorem Hom.mem_range {f : Hom A B} {y : B} : y ∈ f.range ↔ ∃ x : A, f x = y := by
  simp only [Hom.range_def, Subalgebra.mem_map, Subalgebra.mem_top, true_and]

/-- Carrier set of `Hom.range`. -/
@[simp]
theorem Hom.coe_range (f : Hom A B) : (f.range : Set B) = Set.range f := by
  ext y
  simp only [SetLike.mem_coe, Hom.mem_range, Set.mem_range]

/-- Corestriction of a UP-homomorphism `f : A → B` to its image `f.range`. -/
def Hom.rangeRestrict (f : Hom A B) : Hom A f.range where
  toFun x := ⟨f x, Hom.mem_range.mpr ⟨x, rfl⟩⟩
  map_upOp' x y := Subtype.ext (f.map_upOp x y)

/-- Ambient value of `Hom.rangeRestrict`. -/
@[simp]
theorem Hom.coe_rangeRestrict (f : Hom A B) (x : A) : (f.rangeRestrict x : B) = f x := by
  rfl

/-- The corestriction `A → Im(f)` of any UP-homomorphism is surjective (a UP-epimorphism). -/
theorem Hom.rangeRestrict_surjective (f : Hom A B) : Function.Surjective f.rangeRestrict := by
  rintro ⟨_, hy⟩
  rcases Hom.mem_range.mp hy with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-- The inverse image `f⁻¹(D)` of a UP-subalgebra `D` of `B` under `f : A → B`. -/
def Subalgebra.comap (f : Hom A B) (D : Subalgebra B) : Subalgebra A where
  carrier := f ⁻¹' (D : Set B)
  upZero_mem' := by
    change f upZero ∈ D
    rw [f.map_upZero]
    exact D.upZero_mem
  upOp_mem' := by
    intro x y hx hy
    change f (upOp x y) ∈ D
    rw [f.map_upOp]
    exact D.upOp_mem hx hy

/-- Carrier set of the inverse image `Subalgebra.comap`. -/
@[simp]
theorem Subalgebra.coe_comap (f : Hom A B) (D : Subalgebra B) :
    (D.comap f : Set A) = f ⁻¹' (D : Set B) := by
  rfl

/-- Membership characterization for the inverse image `Subalgebra.comap`. -/
@[simp]
theorem Subalgebra.mem_comap {f : Hom A B} {D : Subalgebra B} {x : A} :
    x ∈ D.comap f ↔ f x ∈ D := by
  rfl

/-- The kernel `Ker(f) = f⁻¹({0_B})` of a UP-homomorphism viewed as a UP-subalgebra of `A`. -/
def Hom.kerSubalgebra (f : Hom A B) : Subalgebra A :=
  (⊥ : Subalgebra B).comap f

/-- Membership characterization for `Hom.kerSubalgebra`. -/
@[simp]
theorem Hom.mem_kerSubalgebra {f : Hom A B} {x : A} : x ∈ f.kerSubalgebra ↔ f x = upZero := by
  rfl

/-- Carrier set of `Hom.kerSubalgebra`. -/
@[simp]
theorem Hom.coe_kerSubalgebra (f : Hom A B) : (f.kerSubalgebra : Set A) = f ⁻¹' {upZero} := by
  rfl

/-- The inverse image `f⁻¹(D)` of a UP-ideal `D` of `B` under a UP-homomorphism `f : A → B`. -/
def Ideal.comap (f : Hom A B) (D : Ideal B) : Ideal A where
  carrier := f ⁻¹' (D : Set B)
  upZero_mem' := by
    change f upZero ∈ D
    rw [f.map_upZero]
    exact D.upZero_mem
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    change f (upOp x z) ∈ D
    rw [f.map_upOp]
    have hxyz' : upOp (f x) (upOp (f y) (f z)) ∈ D := by
      simpa only [Set.mem_preimage, SetLike.mem_coe, f.map_upOp] using hxyz
    exact D.upOp_mem_of_upOp_upOp_mem hxyz' hy

/-- Carrier set of the inverse image `Ideal.comap`. -/
@[simp]
theorem Ideal.coe_comap (f : Hom A B) (D : Ideal B) : (D.comap f : Set A) = f ⁻¹' (D : Set B) := by
  rfl

/-- Membership characterization for the inverse image `Ideal.comap`. -/
@[simp]
theorem Ideal.mem_comap {f : Hom A B} {D : Ideal B} {x : A} : x ∈ D.comap f ↔ f x ∈ D := by
  rfl

/-- Monotonicity of inverse images of UP-ideals. -/
@[gcongr]
theorem Ideal.comap_mono (f : Hom A B) {D₁ D₂ : Ideal B} (h : D₁ ≤ D₂) :
    D₁.comap f ≤ D₂.comap f :=
  fun _ hx ↦ h hx

/-- The kernel `Ker(f) = f⁻¹({0_B})` of a UP-homomorphism `f : A → B`, as a UP-ideal of `A`. -/
def Hom.ker (f : Hom A B) : Ideal A :=
  (⊥ : Ideal B).comap f

/-- Definitional expansion of `Hom.ker`. -/
theorem Hom.ker_def (f : Hom A B) : f.ker = (⊥ : Ideal B).comap f := by
  rfl

/-- Membership characterization for `Hom.ker`. -/
@[simp]
theorem Hom.mem_ker {f : Hom A B} {x : A} : x ∈ f.ker ↔ f x = upZero := by
  rfl

/-- Carrier set of `Hom.ker`. -/
@[simp]
theorem Hom.coe_ker (f : Hom A B) : (f.ker : Set A) = f ⁻¹' {upZero} := by
  rfl

/-- Viewing `f.ker` as a UP-subalgebra coincides with `f.kerSubalgebra`. -/
@[simp]
theorem Hom.ker_toSubalgebra (f : Hom A B) : f.ker.toSubalgebra = f.kerSubalgebra := by
  ext x
  simp only [Ideal.mem_toSubalgebra, Hom.mem_ker, Hom.mem_kerSubalgebra]

/-- Corestricting a UP-homomorphism to its range does not change its kernel. -/
@[simp]
theorem Hom.ker_rangeRestrict (f : Hom A B) : f.rangeRestrict.ker = f.ker := by
  ext x
  simp only [Hom.mem_ker, Subtype.ext_iff, Hom.coe_rangeRestrict, Subalgebra.coe_upZero]

/-- The kernel of the natural projection `π_B : A → A / ~_B` is `B`. -/
@[simp]
theorem Ideal.ker_mkHom (B : Ideal A) : B.mkHom.ker = B := by
  ext x
  simp only [Hom.mem_ker, Ideal.mkHom_apply, Ideal.Quotient.mk_eq_zero_iff]

/-- Restriction `H ∩ K` of a UP-ideal `K` of `A` to a UP-subalgebra `H` of `A`, as a UP-ideal of
`H`. -/
def Ideal.restrict (H : Subalgebra A) (K : Ideal A) : Ideal H :=
  K.comap H.subtypeHom

/-- Membership characterization for `Ideal.restrict`. -/
@[simp]
theorem Ideal.mem_restrict {H : Subalgebra A} {K : Ideal A} {x : H} :
    x ∈ K.restrict H ↔ (x : A) ∈ K := by
  rfl

private theorem Ideal.image_upOp_mem_of_upOp_upOp_mem (f : Hom A B) (C : Ideal A)
    (hker : f.ker ≤ C) {x y z : A} (hyC : y ∈ C)
    (hxyz : upOp (f x) (upOp (f y) (f z)) ∈ f '' (C : Set A)) :
    upOp (f x) (f z) ∈ f '' (C : Set A) := by
  rcases hxyz with ⟨c, hcC, hcEq⟩
  have hkerMem : upOp c (upOp x (upOp y z)) ∈ f.ker := by
    rw [Hom.mem_ker, f.map_upOp, hcEq, f.map_upOp, f.map_upOp, upOp_self]
  have hxyzC : upOp x (upOp y z) ∈ C := C.mem_of_upOp_mem (hker hkerMem) hcC
  exact ⟨upOp x z, C.upOp_mem_of_upOp_upOp_mem hxyzC hyC, f.map_upOp x z⟩

/-- If `C` is a UP-ideal of `A` containing `Ker(f)`, then its image `f(C)` is a UP-ideal of
`Im(f)`. -/
def Ideal.mapRange (f : Hom A B) (C : Ideal A) (hker : f.ker ≤ C) : Ideal f.range where
  carrier := {y : f.range | (y : B) ∈ f '' (C : Set A)}
  upZero_mem' := ⟨upZero, C.upZero_mem, f.map_upZero⟩
  upOp_mem_of_upOp_upOp_mem' := by
    rintro ⟨_, hu⟩ ⟨_, _⟩ ⟨_, hw⟩ huvw hvC
    rcases Hom.mem_range.mp hu with ⟨x, rfl⟩
    rcases hvC with ⟨y, hyC, rfl⟩
    rcases Hom.mem_range.mp hw with ⟨z, rfl⟩
    exact Ideal.image_upOp_mem_of_upOp_upOp_mem f C hker hyC huvw

/-- Membership characterization for `Ideal.mapRange`. -/
@[simp]
theorem Ideal.mem_mapRange {f : Hom A B} {C : Ideal A} {hker : f.ker ≤ C} {y : f.range} :
    y ∈ C.mapRange f hker ↔ (y : B) ∈ f '' (C : Set A) := by
  rfl

/-- If `f : A → B` is a UP-epimorphism and `C` is a UP-ideal of `A` containing `Ker(f)`, then
`f(C)` is a UP-ideal of `B`. -/
def Ideal.mapOfSurjective (f : Hom A B) (hf : Function.Surjective f) (C : Ideal A)
    (hker : f.ker ≤ C) : Ideal B where
  carrier := f '' (C : Set A)
  upZero_mem' := ⟨upZero, C.upZero_mem, f.map_upZero⟩
  upOp_mem_of_upOp_upOp_mem' := by
    intro u v w huvw hvC
    rcases hf u with ⟨x, rfl⟩
    rcases hvC with ⟨y, hyC, rfl⟩
    rcases hf w with ⟨z, rfl⟩
    exact Ideal.image_upOp_mem_of_upOp_upOp_mem f C hker hyC huvw

/-- Carrier set of `Ideal.mapOfSurjective`. -/
@[simp]
theorem Ideal.coe_mapOfSurjective (f : Hom A B) (hf : Function.Surjective f) (C : Ideal A)
    (hker : f.ker ≤ C) : (C.mapOfSurjective f hf hker : Set B) = f '' (C : Set A) := by
  rfl

/-- Membership characterization for `Ideal.mapOfSurjective`. -/
@[simp]
theorem Ideal.mem_mapOfSurjective {f : Hom A B} {hf : Function.Surjective f} {C : Ideal A}
    {hker : f.ker ≤ C} {y : B} : y ∈ C.mapOfSurjective f hf hker ↔ ∃ x ∈ C, f x = y := by
  rfl

/-- A UP-homomorphism `f : A → B` is injective if and only if its kernel is trivial (`{0_A}`). -/
theorem Hom.ker_eq_bot_iff_injective (f : Hom A B) : f.ker = ⊥ ↔ Function.Injective f := by
  constructor
  · intro hker x y hxy
    have h1 : upOp x y ∈ f.ker := by
      rw [Hom.mem_ker, f.map_upOp, hxy, upOp_self]
    have h2 : upOp y x ∈ f.ker := by
      rw [Hom.mem_ker, f.map_upOp, hxy, upOp_self]
    rw [hker, Ideal.mem_bot] at h1 h2
    exact eq_of_upOp_eq_zero h1 h2
  · intro hinj
    ext x
    rw [Hom.mem_ker, Ideal.mem_bot]
    exact ⟨fun hx ↦ hinj (hx.trans f.map_upZero.symm), fun hx ↦ hx ▸ f.map_upZero⟩

end MapComap

end UPAlgebra

end PaperLib.Logic
