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

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed

/-!
# UP-Algebras: Axioms, Order Calculus, Subalgebras, and Canonical Constructions

This module develops the foundational theory of UP-algebras introduced by Iampan (2017) as a
generalization of KU-algebras and related logical algebras (in the tradition of Iorgulescu, 2008),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Axiomatic definition (`PaperLib.Logic.UPAlgebra`) with binary operation `upOp` and distinguished
  constant `upZero`, avoiding inheritance of `Mul`/`Zero`/`LE` so distinct UP-algebra structures on
  the same carrier (such as the type-1 and type-2 power-set constructions on `Set X`) coexist
  without typeclass diamonds, together with instance extensionality
  (`PaperLib.Logic.UPAlgebra.ext_inst`).
- Fundamental identities (`upOp_self`, `upOp_trans_zero`, `upOp_left_zero_of_eq_zero`,
  `upOp_right_zero_of_eq_zero`, `upOp_self_right`, `upOp_right_eq_zero_iff`, `upOp_upOp_self`,
  `upOp_comp_left_eq_zero`, `upOp_comp_right_eq_zero`, `upOp_upOp_upOp_right_eq_zero`,
  `upOp_upOp_of_eq_zero`, `upOp_assoc_eq_zero`, `upOp_upOp_insert_eq_zero`) and the equivalent
  three-axiom characterization (`ofThreeAxioms`, `threeAxioms_iff`).
- The induced UP-ordering (`upLe`, `toPartialOrder`, `toOrderTop`) making every UP-algebra a
  partially ordered set with `upZero` as greatest element.
- UP-subalgebras (`PaperLib.Logic.UPAlgebra.Subalgebra`), their nonempty closure characterization
  (`ofNonemptyClosed`, `exists_subalgebra_eq_iff_closed`), inherited UP-algebra structure, and
  complete lattice of subalgebras closed under arbitrary intersections.
- Canonical constructions: power UP-algebras of type 1 (`powerType1`, with set-complement
  presentation `powerType1_upOp_eq_compl_inter`) and type 2 (`powerType2`, with set-complement
  presentation `powerType2_upOp_eq_compl_union`) on `Set X`, poset-derived UP-algebras
  (`ofOrderTop`), pointed subsingleton UP-algebras (`ofSubsingleton`), and dependent products
  (`instUPAlgebraPi`).

## Main definitions

- `PaperLib.Logic.UPAlgebra`: typeclass of UP-algebras `(A, ·, 0)`.
- `PaperLib.Logic.UPAlgebra.ofThreeAxioms`: construction of a UP-algebra from the reduced
  three-axiom system.
- `PaperLib.Logic.UPAlgebra.upLe`, `PaperLib.Logic.UPAlgebra.toPartialOrder`,
  `PaperLib.Logic.UPAlgebra.toOrderTop`: the induced partial order with greatest element `upZero`.
- `PaperLib.Logic.UPAlgebra.Subalgebra`, `PaperLib.Logic.UPAlgebra.Subalgebra.instUPAlgebra`,
  `PaperLib.Logic.UPAlgebra.Subalgebra.ofNonemptyClosed`,
  `PaperLib.Logic.UPAlgebra.Subalgebra.instCompleteLattice`: UP-subalgebras, restriction structure,
  and complete lattice.
- `PaperLib.Logic.UPAlgebra.powerType1`, `PaperLib.Logic.UPAlgebra.powerType2`,
  `PaperLib.Logic.UPAlgebra.ofOrderTop`, `PaperLib.Logic.UPAlgebra.ofSubsingleton`,
  `PaperLib.Logic.UPAlgebra.instUPAlgebraPi`: canonical UP-algebra constructions.

## Main results

- `PaperLib.Logic.UPAlgebra.ext_inst`: instance extensionality from `upOp`.
- `PaperLib.Logic.UPAlgebra.upOp_self`, `PaperLib.Logic.UPAlgebra.upOp_trans_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_left_zero_of_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_right_zero_of_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_self_right`,
  `PaperLib.Logic.UPAlgebra.upOp_right_eq_zero_iff`, `PaperLib.Logic.UPAlgebra.upOp_upOp_self`,
  `PaperLib.Logic.UPAlgebra.upOp_comp_left_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_comp_right_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_upOp_upOp_right_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_upOp_of_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_assoc_eq_zero`,
  `PaperLib.Logic.UPAlgebra.upOp_upOp_insert_eq_zero`: derived identities in UP-algebras.
- `PaperLib.Logic.UPAlgebra.threeAxioms_iff`: equivalence between the four-axiom and
  three-axiom characterizations.
- `PaperLib.Logic.UPAlgebra.Subalgebra.exists_subalgebra_eq_iff_closed`: closure criterion for
  nonempty subsets to form UP-subalgebras.
- `PaperLib.Logic.UPAlgebra.powerType1_upOp_eq_compl_inter`,
  `PaperLib.Logic.UPAlgebra.powerType2_upOp_eq_compl_union`: complement-intersection and
  complement-union presentations of type-1 and type-2 power UP-algebras.
- `PaperLib.Logic.UPAlgebra.ofSubsingleton_upOp`,
  `PaperLib.Logic.UPAlgebra.ofSubsingleton_upZero`: evaluation lemmas for pointed subsingleton
  UP-algebras.

## References

- A. Iampan, *A new branch of the logical algebra: UP-algebras*, J. Algebra Relat. Top. **5**
  (2017), no. 1, 35–54, DOI `10.22124/jart.2017.2403`.
- A. Iorgulescu, *Algebras of logic as BCK algebras*, Bucharest: Editura ASE (2008),
  ISBN `9786065050914`, zbMATH `1172.03038`.

## Tags

UP-algebra, KU-algebra, BCK-algebra, non-classical logic, subalgebra, order
-/

public section

universe u v

namespace PaperLib.Logic

/-! ### Definition and Instance Extensionality -/

/-- A UP-algebra `(A, ·, 0)` of type `(2, 0)` in the sense of Iampan (2017): a type `A` equipped
with a binary operation `upOp` and a distinguished constant `upZero` satisfying axioms `(UP-1)`
through `(UP-4)`.

Deliberately does not extend `Mul`, `Zero`, or `LE`, so multiple UP-algebra structures on the same
carrier (such as `powerType1` and `powerType2` on `Set X`) coexist without typeclass diamonds. -/
class UPAlgebra (A : Type u) where
  /-- Binary operation `x · y` of the UP-algebra. -/
  upOp : A → A → A
  /-- Distinguished constant `0` of the UP-algebra. -/
  upZero : A
  /-- Axiom `(UP-1)`: `(y · z) · ((x · y) · (x · z)) = 0`. -/
  up_one : ∀ x y z : A, upOp (upOp y z) (upOp (upOp x y) (upOp x z)) = upZero
  /-- Axiom `(UP-2)`: `0 · x = x`. -/
  up_two : ∀ x : A, upOp upZero x = x
  /-- Axiom `(UP-3)`: `x · 0 = 0`. -/
  up_three : ∀ x : A, upOp x upZero = upZero
  /-- Axiom `(UP-4)`: `x · y = 0` and `y · x = 0` imply `x = y`. -/
  up_four : ∀ {x y : A}, upOp x y = upZero → upOp y x = upZero → x = y

namespace UPAlgebra

section CoreIdentities

variable {A : Type u} [UPAlgebra A]

/-- Left identity of `upZero` (axiom `(UP-2)`): `0 · x = x`. -/
@[simp, grind =]
theorem upOp_zero_left (x : A) : upOp upZero x = x :=
  up_two x

/-- Right annihilation by `upZero` (axiom `(UP-3)`): `x · 0 = 0`. -/
@[simp, grind =]
theorem upOp_zero_right (x : A) : upOp x upZero = upZero :=
  up_three x

/-- Antisymmetry of `upOp _ _ = upZero` (axiom `(UP-4)`). -/
theorem eq_of_upOp_eq_zero {x y : A} (hxy : upOp x y = upZero) (hyx : upOp y x = upZero) :
    x = y :=
  up_four hxy hyx

/-- Self-annihilation in a UP-algebra: `x · x = 0`. -/
@[simp, grind =]
theorem upOp_self (x : A) : upOp x x = upZero := by
  have h := up_one (A := A) upZero upZero x
  simpa using h

/-- Transitivity of `x · y = 0` in a UP-algebra. -/
theorem upOp_trans_zero {x y z : A} (hxy : upOp x y = upZero) (hyz : upOp y z = upZero) :
    upOp x z = upZero := by
  have h := up_one x y z
  rw [hyz, hxy, upOp_zero_left, upOp_zero_left] at h
  exact h

/-- Left compatibility of `x · y = 0`: if `x · y = 0`, then `(z · x) · (z · y) = 0`. -/
theorem upOp_left_zero_of_eq_zero {x y : A} (hxy : upOp x y = upZero) (z : A) :
    upOp (upOp z x) (upOp z y) = upZero := by
  have h := up_one z x y
  rw [hxy, upOp_zero_left] at h
  exact h

/-- Right antitonicity of `x · y = 0`: if `x · y = 0`, then `(y · z) · (x · z) = 0`. -/
theorem upOp_right_zero_of_eq_zero {x y : A} (hxy : upOp x y = upZero) (z : A) :
    upOp (upOp y z) (upOp x z) = upZero := by
  have h := up_one x y z
  rw [hxy, upOp_zero_left] at h
  exact h

/-- Absorption on the right: `x · (y · x) = 0`. -/
@[simp, grind =]
theorem upOp_self_right (x y : A) : upOp x (upOp y x) = upZero := by
  have h := up_one y upZero x
  simpa using h

/-- Fixed-point characterization: `(y · x) · x = 0` if and only if `x = y · x`. -/
theorem upOp_right_eq_zero_iff (x y : A) : upOp (upOp y x) x = upZero ↔ x = upOp y x := by
  constructor
  · intro h
    exact eq_of_upOp_eq_zero (upOp_self_right x y) h
  · intro h
    rw [← h, upOp_self]

/-- Annihilation by `y · y`: `x · (y · y) = 0`. -/
theorem upOp_upOp_self (x y : A) : upOp x (upOp y y) = upZero := by
  rw [upOp_self, upOp_zero_right]

/-- Left-composition identity: `(x · (y · z)) · (x · ((a · y) · (a · z))) = 0`. -/
theorem upOp_comp_left_eq_zero (a x y z : A) :
    upOp (upOp x (upOp y z)) (upOp x (upOp (upOp a y) (upOp a z))) = upZero :=
  upOp_left_zero_of_eq_zero (up_one a y z) x

/-- Right-composition identity: `(((a · x) · (a · y)) · z) · ((x · y) · z) = 0`. -/
theorem upOp_comp_right_eq_zero (a x y z : A) :
    upOp (upOp (upOp (upOp a x) (upOp a y)) z) (upOp (upOp x y) z) = upZero :=
  upOp_right_zero_of_eq_zero (up_one a x y) z

/-- Left-argument cancellation under right multiplication: `((x · y) · z) · (y · z) = 0`. -/
theorem upOp_upOp_upOp_right_eq_zero (x y z : A) :
    upOp (upOp (upOp x y) z) (upOp y z) = upZero :=
  upOp_right_zero_of_eq_zero (upOp_self_right y x) z

/-- Right-insertion monotonicity: if `x · y = 0`, then `x · (z · y) = 0`. -/
theorem upOp_upOp_of_eq_zero {x y : A} (z : A) (hxy : upOp x y = upZero) :
    upOp x (upOp z y) = upZero :=
  upOp_trans_zero hxy (upOp_self_right y z)

/-- Right-associative dominance: `((x · y) · z) · (x · (y · z)) = 0`. -/
theorem upOp_assoc_eq_zero (x y z : A) :
    upOp (upOp (upOp x y) z) (upOp x (upOp y z)) = upZero :=
  upOp_upOp_of_eq_zero x (upOp_upOp_upOp_right_eq_zero x y z)

/-- Double-insertion identity: `((x · y) · z) · (y · (a · z)) = 0`. -/
theorem upOp_upOp_insert_eq_zero (a x y z : A) :
    upOp (upOp (upOp x y) z) (upOp y (upOp a z)) = upZero :=
  upOp_trans_zero (upOp_upOp_upOp_right_eq_zero x y z)
    (upOp_left_zero_of_eq_zero (upOp_self_right z a) y)

end CoreIdentities

section ExtInst

/-- Extensionality for `UPAlgebra` instances on the same carrier `A`: two instances with the same
binary operation `upOp` are equal (since `upZero = upOp x x` is uniquely determined). -/
@[ext]
theorem ext_inst {A : Type u} {U₁ U₂ : UPAlgebra A}
    (hOp : ∀ x y : A, @upOp A U₁ x y = @upOp A U₂ x y) : U₁ = U₂ := by
  have hz : @upZero A U₁ = @upZero A U₂ := by
    calc
      @upZero A U₁ = @upOp A U₁ (@upZero A U₁) (@upZero A U₁) := (@upOp_self A U₁ _).symm
      _ = @upOp A U₂ (@upZero A U₁) (@upZero A U₁) := hOp _ _
      _ = @upZero A U₂ := @upOp_self A U₂ _
  cases U₁ with | mk op₁ z₁ _ _ _ _ =>
  cases U₂ with | mk op₂ z₂ _ _ _ _ =>
  have hfun : op₁ = op₂ := funext fun x ↦ funext fun y ↦ hOp x y
  subst hfun
  have hz' : z₁ = z₂ := hz
  subst hz'
  rfl

end ExtInst

/-! ### Three-Axiom Characterization -/

section ThreeAxioms

/-- Construct a `UPAlgebra` from the three-axiom characterization: `(UP-1)`,
`(y · 0) · x = x`, and `(UP-4)`. -/
@[instance_reducible]
def ofThreeAxioms {A : Type u} (op : A → A → A) (z : A)
    (h1 : ∀ x y w : A, op (op y w) (op (op x y) (op x w)) = z)
    (h2 : ∀ x y : A, op (op y z) x = x)
    (h4 : ∀ {x y : A}, op x y = z → op y x = z → x = y) : UPAlgebra A where
  upOp := op
  upZero := z
  up_one := h1
  up_two x := by
    have hzz : op z z = z := by
      have h0 := h1 (op z z) z z
      have h_inner : op (op z z) z = z := h2 z z
      rw [h_inner] at h0
      have h_self : op (op z z) (op z z) = op z z := h2 (op z z) z
      rw [h_self] at h0
      exact h0
    have h := h2 x z
    rwa [hzz] at h
  up_three y := by
    have hzz : op z z = z := by
      have h0 := h1 (op z z) z z
      have h_inner : op (op z z) z = z := h2 z z
      rw [h_inner] at h0
      have h_self : op (op z z) (op z z) = op z z := h2 (op z z) z
      rw [h_self] at h0
      exact h0
    have htwo : ∀ w : A, op z w = w := fun w ↦ by
      have h := h2 w z
      rwa [hzz] at h
    have h := h1 (op y z) z (op y z)
    rw [htwo (op y z), h2 z y, htwo (op (op y z) (op y z)), h2 (op y z) y, h2 (op y z) y] at h
    exact h
  up_four := h4

@[simp]
theorem ofThreeAxioms_upOp {A : Type u} (op : A → A → A) (z : A)
    (h1 : ∀ x y w : A, op (op y w) (op (op x y) (op x w)) = z)
    (h2 : ∀ x y : A, op (op y z) x = x)
    (h4 : ∀ {x y : A}, op x y = z → op y x = z → x = y) (x y : A) :
    @upOp A (ofThreeAxioms op z h1 h2 h4) x y = op x y := by
  rfl

@[simp]
theorem ofThreeAxioms_upZero {A : Type u} (op : A → A → A) (z : A)
    (h1 : ∀ x y w : A, op (op y w) (op (op x y) (op x w)) = z)
    (h2 : ∀ x y : A, op (op y z) x = x)
    (h4 : ∀ {x y : A}, op x y = z → op y x = z → x = y) :
    @upZero A (ofThreeAxioms op z h1 h2 h4) = z := by
  rfl

/-- An algebra `(A, op, z)` of type `(2, 0)` satisfies the four UP-algebra axioms if and only if
it satisfies `(UP-1)`, `(y · 0) · x = x`, and `(UP-4)`. -/
theorem threeAxioms_iff {A : Type u} (op : A → A → A) (z : A) :
    ((∀ x y w : A, op (op y w) (op (op x y) (op x w)) = z) ∧
      (∀ x : A, op z x = x) ∧
      (∀ x : A, op x z = z) ∧
      (∀ {x y : A}, op x y = z → op y x = z → x = y)) ↔
    ((∀ x y w : A, op (op y w) (op (op x y) (op x w)) = z) ∧
      (∀ x y : A, op (op y z) x = x) ∧
      (∀ {x y : A}, op x y = z → op y x = z → x = y)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h4⟩
    intro x y
    rw [h3 y, h2 x]
  · rintro ⟨h1, h2, h4⟩
    let U := ofThreeAxioms op z h1 h2 h4
    exact ⟨h1, U.up_two, U.up_three, h4⟩

end ThreeAxioms

/-! ### The UP-Ordering -/

section Order

variable {A : Type u} [UPAlgebra A]

/-- The UP-ordering on a UP-algebra: `upLe x y` holds iff `x · y = 0`. -/
def upLe (x y : A) : Prop :=
  upOp x y = upZero

/-- Definitional expansion of `PaperLib.Logic.UPAlgebra.upLe`. -/
theorem upLe_def (x y : A) : upLe x y = (upOp x y = upZero) := by
  rfl

/-- Characterization of the UP-ordering `upLe x y` as `upOp x y = upZero`. -/
@[grind =]
theorem upLe_iff {x y : A} : upLe x y ↔ upOp x y = upZero := by
  rfl

/-- Reflexivity of the UP-ordering. -/
theorem upLe_refl (x : A) : upLe x x :=
  upOp_self x

/-- Antisymmetry of the UP-ordering. -/
theorem upLe_antisymm {x y : A} (hxy : upLe x y) (hyx : upLe y x) : x = y :=
  eq_of_upOp_eq_zero hxy hyx

/-- Transitivity of the UP-ordering. -/
theorem upLe_trans {x y z : A} (hxy : upLe x y) (hyz : upLe y z) : upLe x z :=
  upOp_trans_zero hxy hyz

/-- The constant `upZero` is the greatest element for the UP-ordering. -/
@[simp]
theorem upLe_zero (x : A) : upLe x upZero :=
  upOp_zero_right x

/-- An element dominates `upZero` in the UP-ordering if and only if it equals `upZero`. -/
@[simp]
theorem zero_upLe_iff {x : A} : upLe upZero x ↔ x = upZero := by
  rw [upLe_iff, upOp_zero_left]

/-- Right dominance: `x ≤ y · x` in the UP-ordering. -/
theorem upLe_upOp_right (x y : A) : upLe x (upOp y x) :=
  upOp_self_right x y

/-- Right monotonicity of `upOp` with respect to the UP-ordering. -/
theorem upOp_mono_right (z : A) {x y : A} (h : upLe x y) : upLe (upOp z x) (upOp z y) :=
  upOp_left_zero_of_eq_zero h z

/-- Left antitonicity of `upOp` with respect to the UP-ordering. -/
theorem upOp_anti_left {x y : A} (h : upLe x y) (z : A) : upLe (upOp y z) (upOp x z) :=
  upOp_right_zero_of_eq_zero h z

end Order

section OrderInstances

/-- The partial order on a UP-algebra induced by its UP-ordering `x ≤ y ↔ x · y = 0`. -/
@[instance_reducible]
def toPartialOrder (A : Type u) [UPAlgebra A] : PartialOrder A where
  le := upLe
  le_refl := upLe_refl
  le_trans _ _ _ := upLe_trans
  le_antisymm _ _ := upLe_antisymm

/-- The partial order relation of `toPartialOrder` agrees with `upLe`. -/
@[simp]
theorem toPartialOrder_le_iff {A : Type u} [UPAlgebra A] (x y : A) :
    @LE.le A (toPartialOrder A).toLE x y ↔ upLe x y := by
  rfl

/-- The constant `upZero` is the greatest element of `(A, toPartialOrder A)`. -/
@[instance_reducible]
def toOrderTop (A : Type u) [UPAlgebra A] : @OrderTop A (toPartialOrder A).toLE :=
  @OrderTop.mk A (toPartialOrder A).toLE (Top.mk (upZero : A)) upLe_zero

/-- The top element of `toOrderTop` is `upZero`. -/
@[simp]
theorem toOrderTop_top {A : Type u} [UPAlgebra A] :
    @Top.top A (@OrderTop.toTop A (toPartialOrder A).toLE (toOrderTop A)) = upZero := by
  rfl

end OrderInstances

/-! ### UP-Subalgebras -/

/-- A UP-subalgebra of a UP-algebra `A`: a subset of `A` containing `upZero` and closed under the
binary operation `upOp`. -/
structure Subalgebra (A : Type u) [UPAlgebra A] where
  /-- The underlying carrier subset of the UP-subalgebra. -/
  carrier : Set A
  /-- Closure under the distinguished constant `upZero`. -/
  upZero_mem' : upZero ∈ carrier
  /-- Closure under the binary operation `upOp`. -/
  upOp_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → upOp x y ∈ carrier

namespace Subalgebra

variable {A : Type u} [UPAlgebra A]

instance instSetLike : SetLike (Subalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by
    cases S
    cases T
    congr

instance instPartialOrder : PartialOrder (Subalgebra A) :=
  PartialOrder.lift (fun S : Subalgebra A ↦ (S : Set A)) SetLike.coe_injective

/-- Extensionality for UP-subalgebras: two UP-subalgebras with the same elements are equal. -/
@[ext]
theorem ext {S T : Subalgebra A} (h : ∀ x : A, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Characterization of order on UP-subalgebras via subset inclusion. -/
theorem le_def {S T : Subalgebra A} : S ≤ T ↔ (S : Set A) ⊆ T :=
  Iff.rfl

@[simp]
theorem mem_carrier {S : Subalgebra A} {x : A} : x ∈ S.carrier ↔ x ∈ S :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set A} {h0 : upZero ∈ s}
    {hop : ∀ {x y : A}, x ∈ s → y ∈ s → upOp x y ∈ s} {x : A} :
    x ∈ (⟨s, h0, hop⟩ : Subalgebra A) ↔ x ∈ s :=
  Iff.rfl

/-- Every UP-subalgebra contains `upZero`. -/
@[simp]
theorem upZero_mem (S : Subalgebra A) : (upZero : A) ∈ S :=
  S.upZero_mem'

/-- Every UP-subalgebra is closed under `upOp`. -/
theorem upOp_mem (S : Subalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : upOp x y ∈ S :=
  S.upOp_mem' hx hy

/-- Every UP-subalgebra is nonempty (it contains `upZero`). -/
theorem nonempty (S : Subalgebra A) : (S : Set A).Nonempty :=
  ⟨upZero, S.upZero_mem⟩

/-- Every nonempty subset closed under `upOp` forms a UP-subalgebra (since `x · x = 0`). -/
def ofNonemptyClosed (s : Set A) (hne : s.Nonempty)
    (hclosed : ∀ {x y : A}, x ∈ s → y ∈ s → upOp x y ∈ s) : Subalgebra A where
  carrier := s
  upZero_mem' := by
    rcases hne with ⟨x, hx⟩
    simpa [upOp_self] using hclosed hx hx
  upOp_mem' := hclosed

@[simp]
theorem mem_ofNonemptyClosed {s : Set A} {hne : s.Nonempty}
    {hclosed : ∀ {x y : A}, x ∈ s → y ∈ s → upOp x y ∈ s} {x : A} :
    x ∈ ofNonemptyClosed s hne hclosed ↔ x ∈ s := by
  rfl

@[simp]
theorem coe_ofNonemptyClosed (s : Set A) {hne : s.Nonempty}
    {hclosed : ∀ {x y : A}, x ∈ s → y ∈ s → upOp x y ∈ s} :
    (ofNonemptyClosed s hne hclosed : Set A) = s := by
  rfl

/-- A nonempty subset of a UP-algebra is a UP-subalgebra iff it is closed under `upOp`. -/
theorem exists_subalgebra_eq_iff_closed {s : Set A} (hne : s.Nonempty) :
    (∃ S : Subalgebra A, (S : Set A) = s) ↔ ∀ x ∈ s, ∀ y ∈ s, upOp x y ∈ s := by
  constructor
  · rintro ⟨S, rfl⟩ x hx y hy
    exact S.upOp_mem hx hy
  · intro hclosed
    exact ⟨ofNonemptyClosed s hne fun hx hy ↦ hclosed _ hx _ hy, rfl⟩

/-- A UP-subalgebra inherits a canonical `UPAlgebra` structure by restriction. -/
instance instUPAlgebra (S : Subalgebra A) : UPAlgebra S where
  upOp x y := ⟨upOp x.1 y.1, S.upOp_mem x.2 y.2⟩
  upZero := ⟨upZero, S.upZero_mem⟩
  up_one x y z := Subtype.ext (up_one x.1 y.1 z.1)
  up_two x := Subtype.ext (up_two x.1)
  up_three x := Subtype.ext (up_three x.1)
  up_four hxy hyx := Subtype.ext (up_four (congrArg Subtype.val hxy) (congrArg Subtype.val hyx))

@[simp]
theorem coe_upZero (S : Subalgebra A) : ((upZero : S) : A) = upZero := by
  rfl

@[simp]
theorem coe_upOp (S : Subalgebra A) (x y : S) : ((upOp x y : S) : A) = upOp (x : A) (y : A) := by
  rfl

/-- The trivial UP-subalgebra `{0}`. -/
instance instBot : Bot (Subalgebra A) where
  bot :=
    { carrier := {upZero}
      upZero_mem' := rfl
      upOp_mem' := by
        intro x y hx hy
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, upOp_self] }

@[simp]
theorem mem_bot {x : A} : x ∈ (⊥ : Subalgebra A) ↔ x = upZero := by
  rfl

@[simp]
theorem coe_bot : ((⊥ : Subalgebra A) : Set A) = {upZero} := by
  rfl

/-- The whole UP-algebra `A` viewed as a UP-subalgebra. -/
instance instTop : Top (Subalgebra A) where
  top :=
    { carrier := Set.univ
      upZero_mem' := trivial
      upOp_mem' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (x : A) : x ∈ (⊤ : Subalgebra A) :=
  trivial

@[simp]
theorem coe_top : ((⊤ : Subalgebra A) : Set A) = Set.univ := by
  rfl

instance instInhabited : Inhabited (Subalgebra A) :=
  ⟨⊥⟩

/-- Binary intersection of UP-subalgebras. -/
instance instMin : Min (Subalgebra A) where
  min S T :=
    { carrier := (S : Set A) ∩ T
      upZero_mem' := ⟨S.upZero_mem, T.upZero_mem⟩
      upOp_mem' := fun hx hy ↦ ⟨S.upOp_mem hx.1 hy.1, T.upOp_mem hx.2 hy.2⟩ }

@[simp]
theorem mem_inf {S T : Subalgebra A} {x : A} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := by
  rfl

@[simp]
theorem coe_inf (S T : Subalgebra A) : ((S ⊓ T : Subalgebra A) : Set A) = (S : Set A) ∩ T := by
  rfl

/-- Arbitrary intersection of a set of UP-subalgebras. -/
instance instInfSet : InfSet (Subalgebra A) where
  sInf 𝒮 :=
    { carrier := {x : A | ∀ S ∈ 𝒮, x ∈ S}
      upZero_mem' := fun S _ ↦ S.upZero_mem
      upOp_mem' := fun hx hy S hS ↦ S.upOp_mem (hx S hS) (hy S hS) }

@[simp]
theorem mem_sInf {𝒮 : Set (Subalgebra A)} {x : A} : x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := by
  rfl

/-- The UP-subalgebras of `A` form a complete lattice with infimum given by intersection. -/
instance instCompleteLattice : CompleteLattice (Subalgebra A) where
  __ := completeLatticeOfInf (Subalgebra A) fun _ ↦
    ⟨fun _ hS _ hx ↦ mem_sInf.mp hx _ hS,
     fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le S _ hx := (mem_bot.mp hx) ▸ S.upZero_mem

/-- Arbitrary indexed intersection of UP-subalgebras. -/
@[simp]
theorem mem_iInf {ι : Sort*} {S : ι → Subalgebra A} {x : A} :
    x ∈ (⨅ i, S i) ↔ ∀ i, x ∈ S i := by
  rw [iInf, mem_sInf]
  exact ⟨fun h i ↦ h (S i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- The carrier of an indexed intersection of UP-subalgebras is the set-theoretic intersection of
their carriers. -/
theorem coe_iInf {ι : Sort*} (S : ι → Subalgebra A) :
    ((⨅ i, S i : Subalgebra A) : Set A) = ⋂ i, (S i : Set A) := by
  ext x
  simp

end Subalgebra

/-! ### Canonical Constructions -/

section Constructions

/-- The power UP-algebra of type 1 on `Set X`, with binary operation `A · B = B \ A` and
distinguished element `∅`. -/
@[instance_reducible]
def powerType1 (X : Type u) : UPAlgebra (Set X) where
  upOp A B := B \ A
  upZero := ∅
  up_one A B C := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨hxC, hxA⟩, hBA⟩, hCB⟩
    exact hCB ⟨hxC, fun hxB ↦ hBA ⟨hxB, hxA⟩⟩
  up_two A := Set.sdiff_empty
  up_three A := Set.empty_sdiff A
  up_four {A B} hAB hBA := by
    have h1 : B ⊆ A := Set.sdiff_eq_empty.mp hAB
    have h2 : A ⊆ B := Set.sdiff_eq_empty.mp hBA
    exact Set.Subset.antisymm h2 h1

@[simp]
theorem powerType1_upOp (X : Type u) (A B : Set X) :
    @upOp (Set X) (powerType1 X) A B = B \ A := by
  rfl

@[simp]
theorem powerType1_upZero (X : Type u) :
    @upZero (Set X) (powerType1 X) = ∅ := by
  rfl

/-- Complement-intersection presentation of `powerType1`: `A · B = Aᶜ ∩ B`. -/
theorem powerType1_upOp_eq_compl_inter (X : Type u) (A B : Set X) :
    @upOp (Set X) (powerType1 X) A B = Aᶜ ∩ B := by
  rw [powerType1_upOp, Set.sdiff_eq, Set.inter_comm]

/-- The power UP-algebra of type 2 on `Set X`, with binary operation `A * B = B ∪ Aᶜ` and
distinguished element `Set.univ`. -/
@[instance_reducible]
def powerType2 (X : Type u) : UPAlgebra (Set X) where
  upOp A B := B ∪ Aᶜ
  upZero := Set.univ
  up_one A B C := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, not_or, not_not]
    by_cases hxC : x ∈ C
    · exact Or.inl (Or.inl (Or.inl hxC))
    · by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxC, hxB⟩
      · by_cases hxA : x ∈ A
        · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
        · exact Or.inl (Or.inl (Or.inr hxA))
  up_two A := by
    simp
  up_three A := by
    simp
  up_four {A B} hAB hBA := by
    ext x
    constructor
    · intro hxA
      have hx : x ∈ B ∪ Aᶜ := by rw [hAB]; trivial
      rcases hx with hxB | hnA
      · exact hxB
      · exact (hnA hxA).elim
    · intro hxB
      have hx : x ∈ A ∪ Bᶜ := by rw [hBA]; trivial
      rcases hx with hxA | hnB
      · exact hxA
      · exact (hnB hxB).elim

@[simp]
theorem powerType2_upOp (X : Type u) (A B : Set X) :
    @upOp (Set X) (powerType2 X) A B = B ∪ Aᶜ := by
  rfl

@[simp]
theorem powerType2_upZero (X : Type u) :
    @upZero (Set X) (powerType2 X) = Set.univ := by
  rfl

/-- Complement-union presentation of `powerType2`: `A * B = Aᶜ ∪ B`. -/
theorem powerType2_upOp_eq_compl_union (X : Type u) (A B : Set X) :
    @upOp (Set X) (powerType2 X) A B = Aᶜ ∪ B := by
  rw [powerType2_upOp, Set.union_comm]

/-- Every partially ordered set with a greatest element `⊤` carries a UP-algebra structure defined
by `x · y = ⊤` if `x ≤ y` and `x · y = y` otherwise, with distinguished constant `⊤`. -/
@[instance_reducible]
def ofOrderTop (α : Type u) [PartialOrder α] [OrderTop α]
    [DecidableRel (· ≤ · : α → α → Prop)] : UPAlgebra α where
  upOp x y := if x ≤ y then ⊤ else y
  upZero := ⊤
  up_one x y z := by
    by_cases hxz : x ≤ z
    · simp [hxz]
    · by_cases hxy : x ≤ y
      · have hyz : ¬ y ≤ z := fun h ↦ hxz (hxy.trans h)
        by_cases htz : (⊤ : α) ≤ z
        · simp [top_unique htz]
        · simp [hxz, hxy, hyz, htz]
      · simp [hxz, hxy]
  up_two x := by
    by_cases h : (⊤ : α) ≤ x
    · simp [top_unique h]
    · simp [h]
  up_three x := by
    simp
  up_four {x y} hxy hyx := by
    have h1 : x ≤ y := by
      by_contra h
      simp only [h, ↓reduceIte] at hxy
      exact h (hxy ▸ le_top)
    have h2 : y ≤ x := by
      by_contra h
      simp only [h, ↓reduceIte] at hyx
      exact h (hyx ▸ le_top)
    exact le_antisymm h1 h2

@[simp]
theorem ofOrderTop_upOp {α : Type u} [PartialOrder α] [OrderTop α]
    [DecidableRel (· ≤ · : α → α → Prop)] (x y : α) :
    @upOp α (ofOrderTop α) x y = if x ≤ y then ⊤ else y := by
  rfl

@[simp]
theorem ofOrderTop_upZero {α : Type u} [PartialOrder α] [OrderTop α]
    [DecidableRel (· ≤ · : α → α → Prop)] :
    @upZero α (ofOrderTop α) = ⊤ := by
  rfl

/-- Every pointed subsingleton type `(A, z)` carries a unique trivial UP-algebra structure
with constant operation `x · y = z` and distinguished constant `z`. -/
@[instance_reducible]
def ofSubsingleton (A : Type u) [Subsingleton A] (z : A) : UPAlgebra A where
  upOp _ _ := z
  upZero := z
  up_one _ _ _ := rfl
  up_two _ := Subsingleton.elim _ _
  up_three _ := rfl
  up_four _ _ := Subsingleton.elim _ _

/-- Evaluation of `upOp` in the trivial UP-algebra on a pointed subsingleton type. -/
@[simp]
theorem ofSubsingleton_upOp {A : Type u} [Subsingleton A] (z x y : A) :
    @upOp A (ofSubsingleton A z) x y = z := by
  rfl

/-- Evaluation of `upZero` in the trivial UP-algebra on a pointed subsingleton type. -/
@[simp]
theorem ofSubsingleton_upZero {A : Type u} [Subsingleton A] (z : A) :
    @upZero A (ofSubsingleton A z) = z := by
  rfl

/-- Pointwise dependent product of UP-algebras. -/
instance instUPAlgebraPi {ι : Type v} {A : ι → Type u} [∀ i, UPAlgebra (A i)] :
    UPAlgebra (∀ i, A i) where
  upOp f g i := upOp (f i) (g i)
  upZero _ := upZero
  up_one f g h := funext fun i ↦ up_one (f i) (g i) (h i)
  up_two f := funext fun i ↦ up_two (f i)
  up_three f := funext fun i ↦ up_three (f i)
  up_four hfg hgf := funext fun i ↦ up_four (congrFun hfg i) (congrFun hgf i)

@[simp]
theorem pi_upOp_apply {ι : Type v} {A : ι → Type u} [∀ i, UPAlgebra (A i)]
    (f g : ∀ i, A i) (i : ι) : upOp f g i = upOp (f i) (g i) := by
  rfl

@[simp]
theorem pi_upZero_apply {ι : Type v} {A : ι → Type u} [∀ i, UPAlgebra (A i)] (i : ι) :
    (upZero : ∀ j, A j) i = upZero := by
  rfl

end Constructions

end UPAlgebra

end PaperLib.Logic
