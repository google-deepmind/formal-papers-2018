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

public import Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic

import Mathlib.Data.Set.Image

/-!
# UP-Ideals, Congruences, and Quotient UP-Algebras

This module develops the ideal theory, congruence theory, and quotient construction for UP-algebras
introduced by Iampan (2017), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- UP-ideals (`PaperLib.Logic.UPAlgebra.Ideal`), fundamental closure properties (`mem_of_upOp_mem`,
  `subset_of_image_upOp_subset`, `upOp_mem_right`, `image_upOp_subset`, `upOp_double_mem`),
  the complete lattice of UP-ideals (`instCompleteLattice`), ideal generation (`span`), inclusion
  into UP-subalgebras (`image2_upOp_subset`, `toSubalgebra`), and the double-operation criterion
  for UP-ideals (`ofDoubleMem`, `Subalgebra.idealOfDoubleMem`).
- Congruences on a UP-algebra (`PaperLib.Logic.UPAlgebra.Con`), congruence classes
  (`Con.classOf`), and the characterization of congruence classes forming UP-ideals or
  UP-subalgebras (`Con.zeroClassIdeal`, `Con.exists_ideal_eq_classOf_iff`,
  `Con.exists_subalgebra_eq_classOf_iff`).
- The congruence `Ideal.toCon` induced by a UP-ideal via `x ~_B y ↔ x · y ∈ B ∧ y · x ∈ B`,
  identification of its zero class with `B`, and the quotient UP-algebra `Ideal.Quotient` with its
  canonical `UPAlgebra` structure and universal lifting API.

## Main definitions

- `PaperLib.Logic.UPAlgebra.Ideal`, `PaperLib.Logic.UPAlgebra.Ideal.instCompleteLattice`,
  `PaperLib.Logic.UPAlgebra.Ideal.span`, `PaperLib.Logic.UPAlgebra.Ideal.toSubalgebra`,
  `PaperLib.Logic.UPAlgebra.Ideal.ofDoubleMem`,
  `PaperLib.Logic.UPAlgebra.Subalgebra.idealOfDoubleMem`: UP-ideals, their complete lattice,
  generation, and double-operation construction.
- `PaperLib.Logic.UPAlgebra.Con`, `PaperLib.Logic.UPAlgebra.Con.classOf`,
  `PaperLib.Logic.UPAlgebra.Con.zeroClassIdeal`: congruences and zero congruence classes.
- `PaperLib.Logic.UPAlgebra.Ideal.rel`, `PaperLib.Logic.UPAlgebra.Ideal.toCon`,
  `PaperLib.Logic.UPAlgebra.Ideal.Quotient`, `PaperLib.Logic.UPAlgebra.Ideal.Quotient.mk`,
  `PaperLib.Logic.UPAlgebra.Ideal.Quotient.instUPAlgebra`,
  `PaperLib.Logic.UPAlgebra.Ideal.Quotient.lift`: ideal-induced congruences and quotients.

## Main results

- `PaperLib.Logic.UPAlgebra.Ideal.mem_of_upOp_mem`,
  `PaperLib.Logic.UPAlgebra.Ideal.subset_of_image_upOp_subset`,
  `PaperLib.Logic.UPAlgebra.Ideal.upOp_mem_right`,
  `PaperLib.Logic.UPAlgebra.Ideal.image_upOp_subset`,
  `PaperLib.Logic.UPAlgebra.Ideal.upOp_double_mem`,
  `PaperLib.Logic.UPAlgebra.Ideal.image2_upOp_subset`: fundamental closure and absorption
  properties of UP-ideals.
- `PaperLib.Logic.UPAlgebra.Con.exists_ideal_eq_classOf_iff`,
  `PaperLib.Logic.UPAlgebra.Con.exists_subalgebra_eq_classOf_iff`: characterization of congruence
  classes forming UP-ideals or UP-subalgebras.
- `PaperLib.Logic.UPAlgebra.Ideal.toCon_zero_iff`,
  `PaperLib.Logic.UPAlgebra.Ideal.zeroClass_toCon_eq`,
  `PaperLib.Logic.UPAlgebra.Ideal.zeroClassIdeal_toCon`,
  `PaperLib.Logic.UPAlgebra.Ideal.exists_ideal_eq_classOf_toCon_iff`,
  `PaperLib.Logic.UPAlgebra.Ideal.exists_subalgebra_eq_classOf_toCon_iff`: correspondence between
  UP-ideals and `~_B`-congruence classes.

## References

* A. Iampan, *A new branch of the logical algebra: UP-algebras*, J. Algebra Relat. Top. **5**
  (2017), no. 1, 35–54, DOI `10.22124/jart.2017.2403`.

## Tags

UP-algebra, UP-ideal, congruence, quotient UP-algebra
-/

public section

universe u

namespace PaperLib.Logic

namespace UPAlgebra

/-! ### UP-Ideals -/

/-- A UP-ideal of a UP-algebra `A`: a subset of `A` containing `upZero` and satisfying
`x · (y · z) ∈ B → y ∈ B → x · z ∈ B` for all `x, y, z ∈ A`. -/
structure Ideal (A : Type u) [UPAlgebra A] where
  /-- The underlying carrier subset of the UP-ideal. -/
  carrier : Set A
  /-- Closure under `upZero`. -/
  upZero_mem' : upZero ∈ carrier
  /-- Ideal closure axiom: `x · (y · z) ∈ B` and `y ∈ B` imply `x · z ∈ B`. -/
  upOp_mem_of_upOp_upOp_mem' :
    ∀ {x y z : A}, upOp x (upOp y z) ∈ carrier → y ∈ carrier → upOp x z ∈ carrier

namespace Ideal

variable {A : Type u} [UPAlgebra A]

instance instSetLike : SetLike (Ideal A) A where
  coe B := B.carrier
  coe_injective B C h := by
    cases B
    cases C
    congr

instance instPartialOrder : PartialOrder (Ideal A) :=
  PartialOrder.lift (fun B : Ideal A ↦ (B : Set A)) SetLike.coe_injective

/-- Extensionality for UP-ideals: two UP-ideals with the same elements are equal. -/
@[ext]
theorem ext {B C : Ideal A} (h : ∀ x : A, x ∈ B ↔ x ∈ C) : B = C :=
  SetLike.ext h

/-- Characterization of order on UP-ideals via subset inclusion. -/
theorem le_def {B C : Ideal A} : B ≤ C ↔ (B : Set A) ⊆ C :=
  Iff.rfl

@[simp]
theorem mem_carrier {B : Ideal A} {x : A} : x ∈ B.carrier ↔ x ∈ B :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set A} {h0 : upZero ∈ s}
    {hstep : ∀ {x y z : A}, upOp x (upOp y z) ∈ s → y ∈ s → upOp x z ∈ s} {x : A} :
    x ∈ (⟨s, h0, hstep⟩ : Ideal A) ↔ x ∈ s :=
  Iff.rfl

/-- Every UP-ideal contains `upZero`. -/
@[simp]
theorem upZero_mem (B : Ideal A) : (upZero : A) ∈ B :=
  B.upZero_mem'

/-- The defining ideal closure property: `x · (y · z) ∈ B` and `y ∈ B` imply `x · z ∈ B`. -/
theorem upOp_mem_of_upOp_upOp_mem (B : Ideal A) {x y z : A}
    (hxyz : upOp x (upOp y z) ∈ B) (hy : y ∈ B) : upOp x z ∈ B :=
  B.upOp_mem_of_upOp_upOp_mem' hxyz hy

/-- Every UP-ideal is nonempty (it contains `upZero`). -/
theorem nonempty (B : Ideal A) : (B : Set A).Nonempty :=
  ⟨upZero, B.upZero_mem⟩

/-- Modus ponens for UP-ideals: if `b · x ∈ B` and `b ∈ B`, then `x ∈ B`. -/
theorem mem_of_upOp_mem (B : Ideal A) {b x : A} (hbx : upOp b x ∈ B) (hb : b ∈ B) : x ∈ B := by
  have h : upOp upZero (upOp b x) ∈ B := by simpa using hbx
  simpa using B.upOp_mem_of_upOp_upOp_mem h hb

/-- Set-level modus ponens for UP-ideals: if `b · X ⊆ B` and `b ∈ B`, then `X ⊆ B`. -/
theorem subset_of_image_upOp_subset (B : Ideal A) {b : A} {X : Set A}
    (hX : upOp b '' X ⊆ (B : Set A)) (hb : b ∈ B) : X ⊆ (B : Set A) := by
  intro x hx
  exact B.mem_of_upOp_mem (hX ⟨x, hx, rfl⟩) hb

/-- Upward closure of UP-ideals with respect to the UP-ordering: if `b ≤ x` and `b ∈ B`,
then `x ∈ B`. -/
theorem mem_of_upLe (B : Ideal A) {b x : A} (hbx : upLe b x) (hb : b ∈ B) : x ∈ B :=
  B.mem_of_upOp_mem (by rw [upLe_iff.mp hbx]; exact B.upZero_mem) hb

/-- Left absorption of UP-ideals: if `b ∈ B`, then `x · b ∈ B` for all `x ∈ A`. -/
theorem upOp_mem_right (B : Ideal A) (x : A) {b : A} (hb : b ∈ B) : upOp x b ∈ B := by
  have h : upOp x (upOp b b) ∈ B := by
    rw [upOp_self, upOp_zero_right]
    exact B.upZero_mem
  exact B.upOp_mem_of_upOp_upOp_mem h hb

/-- Set-level left absorption of UP-ideals: if `b ∈ B`, then `X · b ⊆ B`. -/
theorem image_upOp_subset (B : Ideal A) {b : A} (X : Set A) (hb : b ∈ B) :
    (fun x ↦ upOp x b) '' X ⊆ (B : Set A) := by
  rintro _ ⟨x, _, rfl⟩
  exact B.upOp_mem_right x hb

/-- Double-operation membership in UP-ideals: if `a, b ∈ B`, then `(b · (a · x)) · x ∈ B`. -/
theorem upOp_double_mem (B : Ideal A) {a b : A} (ha : a ∈ B) (hb : b ∈ B) (x : A) :
    upOp (upOp b (upOp a x)) x ∈ B := by
  have h1 : upOp (upOp b (upOp a x)) (upOp a x) ∈ B := by
    have h0 : upOp (upOp b (upOp a x)) (upOp b (upOp a x)) ∈ B := by
      rw [upOp_self]
      exact B.upZero_mem
    exact B.upOp_mem_of_upOp_upOp_mem h0 hb
  exact B.upOp_mem_of_upOp_upOp_mem h1 ha

/-- Left ideal absorption at the set level: `A · B ⊆ B`. -/
theorem image2_upOp_subset (B : Ideal A) : Set.image2 upOp Set.univ (B : Set A) ⊆ (B : Set A) := by
  rintro _ ⟨x, _, b, hb, rfl⟩
  exact B.upOp_mem_right x hb

/-- Every UP-ideal is a UP-subalgebra. -/
def toSubalgebra (B : Ideal A) : Subalgebra A where
  carrier := B
  upZero_mem' := B.upZero_mem
  upOp_mem' _ hy := B.upOp_mem_right _ hy

@[simp]
theorem coe_toSubalgebra (B : Ideal A) : (B.toSubalgebra : Set A) = (B : Set A) := by
  rfl

@[simp]
theorem mem_toSubalgebra (B : Ideal A) {x : A} : x ∈ B.toSubalgebra ↔ x ∈ B := by
  rfl

/-- Coercion from UP-ideals to UP-subalgebras is injective. -/
theorem toSubalgebra_injective : Function.Injective (toSubalgebra (A := A)) := by
  intro B C h
  ext x
  simpa using congrArg (fun S : Subalgebra A ↦ x ∈ S) h

/-- The trivial UP-ideal `{0}`. -/
instance instBot : Bot (Ideal A) where
  bot :=
    { carrier := {upZero}
      upZero_mem' := rfl
      upOp_mem_of_upOp_upOp_mem' := by
        intro x y z hxyz hy
        rw [Set.mem_singleton_iff] at hxyz hy ⊢
        rw [hy, upOp_zero_left] at hxyz
        exact hxyz }

@[simp]
theorem mem_bot {x : A} : x ∈ (⊥ : Ideal A) ↔ x = upZero := by
  rfl

@[simp]
theorem coe_bot : ((⊥ : Ideal A) : Set A) = {upZero} := by
  rfl

/-- The whole UP-algebra `A` viewed as a UP-ideal. -/
instance instTop : Top (Ideal A) where
  top :=
    { carrier := Set.univ
      upZero_mem' := trivial
      upOp_mem_of_upOp_upOp_mem' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (x : A) : x ∈ (⊤ : Ideal A) :=
  trivial

@[simp]
theorem coe_top : ((⊤ : Ideal A) : Set A) = Set.univ := by
  rfl

instance instInhabited : Inhabited (Ideal A) :=
  ⟨⊥⟩

/-- Binary intersection of UP-ideals. -/
instance instMin : Min (Ideal A) where
  min B C :=
    { carrier := (B : Set A) ∩ C
      upZero_mem' := ⟨B.upZero_mem, C.upZero_mem⟩
      upOp_mem_of_upOp_upOp_mem' := fun hxyz hy ↦
        ⟨B.upOp_mem_of_upOp_upOp_mem hxyz.1 hy.1, C.upOp_mem_of_upOp_upOp_mem hxyz.2 hy.2⟩ }

@[simp]
theorem mem_inf {B C : Ideal A} {x : A} : x ∈ B ⊓ C ↔ x ∈ B ∧ x ∈ C := by
  rfl

@[simp]
theorem coe_inf (B C : Ideal A) : ((B ⊓ C : Ideal A) : Set A) = (B : Set A) ∩ C := by
  rfl

/-- Arbitrary intersection of a set of UP-ideals. -/
instance instInfSet : InfSet (Ideal A) where
  sInf ℐ :=
    { carrier := {x : A | ∀ B ∈ ℐ, x ∈ B}
      upZero_mem' := fun B _ ↦ B.upZero_mem
      upOp_mem_of_upOp_upOp_mem' := fun hxyz hy B hB ↦
        B.upOp_mem_of_upOp_upOp_mem (hxyz B hB) (hy B hB) }

@[simp]
theorem mem_sInf {ℐ : Set (Ideal A)} {x : A} : x ∈ sInf ℐ ↔ ∀ B ∈ ℐ, x ∈ B := by
  rfl

/-- The UP-ideals of `A` form a complete lattice with infimum given by arbitrary intersection. -/
instance instCompleteLattice : CompleteLattice (Ideal A) where
  __ := completeLatticeOfInf (Ideal A) fun _ ↦
    ⟨fun _ hB _ hx ↦ mem_sInf.mp hx _ hB,
     fun _ hC _ hx ↦ mem_sInf.mpr fun _ hB ↦ hC hB hx⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le B _ hx := (mem_bot.mp hx) ▸ B.upZero_mem

/-- Arbitrary indexed intersection of UP-ideals. -/
@[simp]
theorem mem_iInf {ι : Sort*} {B : ι → Ideal A} {x : A} : x ∈ (⨅ i, B i) ↔ ∀ i, x ∈ B i := by
  rw [iInf, mem_sInf]
  exact ⟨fun h i ↦ h (B i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- The carrier of an indexed intersection of UP-ideals is the set-theoretic intersection of their
carriers. -/
theorem coe_iInf {ι : Sort*} (B : ι → Ideal A) :
    ((⨅ i, B i : Ideal A) : Set A) = ⋂ i, (B i : Set A) := by
  ext x
  simp

/-- The UP-ideal generated by a subset `S ⊆ A`: the intersection of all UP-ideals containing `S`. -/
def span (S : Set A) : Ideal A :=
  sInf {B : Ideal A | S ⊆ (B : Set A)}

/-- Definitional expansion of `Ideal.span`. -/
theorem span_def (S : Set A) : span S = sInf {B : Ideal A | S ⊆ (B : Set A)} := by
  rfl

/-- Every subset is contained in the UP-ideal it generates. -/
theorem subset_span {S : Set A} : S ⊆ (span S : Set A) := by
  intro x hx
  rw [span_def, SetLike.mem_coe, mem_sInf]
  intro B hB
  exact hB hx

/-- Galois connection characterization of `Ideal.span`. -/
theorem span_le {S : Set A} {B : Ideal A} : span S ≤ B ↔ S ⊆ (B : Set A) := by
  constructor
  · intro h
    exact subset_span.trans h
  · intro h x hx
    change x ∈ span S at hx
    rw [span_def, mem_sInf] at hx
    exact hx B h

/-- Monotonicity of `Ideal.span`. -/
theorem span_mono {S T : Set A} (h : S ⊆ T) : span S ≤ span T :=
  span_le.mpr (h.trans subset_span)

/-- The UP-ideal generated by the empty set is `{0}`. -/
@[simp]
theorem span_empty : span (∅ : Set A) = ⊥ :=
  le_antisymm (span_le.mpr (Set.empty_subset _)) bot_le

/-- The UP-ideal generated by `{0}` is `{0}`. -/
@[simp]
theorem span_singleton_upZero : span ({upZero} : Set A) = ⊥ :=
  le_antisymm (span_le.mpr (by simp)) bot_le

/-- The UP-ideal generated by the whole algebra `A` is `A`. -/
@[simp]
theorem span_univ : span (Set.univ : Set A) = ⊤ :=
  le_antisymm le_top (fun _ _ ↦ subset_span (S := Set.univ) trivial)

/-- The UP-ideal generated by an existing UP-ideal `B` is `B`. -/
@[simp]
theorem span_eq (B : Ideal A) : span (B : Set A) = B :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

/-- Sufficient double-operation criterion for a subset `S ⊆ A` to be a UP-ideal: if `0 ∈ S` and
`(b · (a · x)) · x ∈ S` for all `x ∈ A` and `a, b ∈ S`, then `S` is a UP-ideal of `A`. -/
def ofDoubleMem (S : Set A) (h0 : upZero ∈ S)
    (hdbl : ∀ x a b : A, a ∈ S → b ∈ S → upOp (upOp b (upOp a x)) x ∈ S) : Ideal A where
  carrier := S
  upZero_mem' := h0
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    have hp : upOp (upOp y z) z ∈ S := by
      have h := hdbl z upZero y h0 hy
      simpa using h
    have hstep := hdbl (upOp x z) (upOp x (upOp y z)) (upOp (upOp y z) z) hxyz hp
    have hzero : upOp (upOp (upOp y z) z) (upOp (upOp x (upOp y z)) (upOp x z)) = upZero :=
      up_one x (upOp y z) z
    rw [hzero, upOp_zero_left] at hstep
    exact hstep

@[simp]
theorem mem_ofDoubleMem {S : Set A} {h0 : upZero ∈ S}
    {hdbl : ∀ x a b : A, a ∈ S → b ∈ S → upOp (upOp b (upOp a x)) x ∈ S} {x : A} :
    x ∈ ofDoubleMem S h0 hdbl ↔ x ∈ S := by
  rfl

@[simp]
theorem coe_ofDoubleMem (S : Set A) {h0 : upZero ∈ S}
    {hdbl : ∀ x a b : A, a ∈ S → b ∈ S → upOp (upOp b (upOp a x)) x ∈ S} :
    (ofDoubleMem S h0 hdbl : Set A) = S := by
  rfl

end Ideal

/-- Sufficient double-operation criterion relative to a UP-subalgebra `B`: if `S ⊆ B` contains
`0` and satisfies `(b · (a · x)) · x ∈ S` for all `x ∈ B` and `a, b ∈ S`, then `S` forms a
UP-ideal of `B`. -/
def Subalgebra.idealOfDoubleMem {A : Type u} [UPAlgebra A] (B : Subalgebra A) (S : Set A)
    (h0 : upZero ∈ S)
    (hdbl : ∀ x ∈ B, ∀ a ∈ S, ∀ b ∈ S, upOp (upOp b (upOp a x)) x ∈ S) : Ideal B :=
  Ideal.ofDoubleMem {x : B | (x : A) ∈ S} h0 fun x a b ha hb ↦
    hdbl x.1 x.2 a.1 ha b.1 hb

@[simp]
theorem Subalgebra.mem_idealOfDoubleMem {A : Type u} [UPAlgebra A] (B : Subalgebra A) {S : Set A}
    {h0 : upZero ∈ S}
    {hdbl : ∀ x ∈ B, ∀ a ∈ S, ∀ b ∈ S, upOp (upOp b (upOp a x)) x ∈ S} {x : B} :
    x ∈ B.idealOfDoubleMem S h0 hdbl ↔ (x : A) ∈ S := by
  rfl

/-! ### Congruences on UP-Algebras -/

/-- A congruence on a UP-algebra `A`: an equivalence relation compatible on both sides with the
binary operation `upOp`. -/
structure Con (A : Type u) [UPAlgebra A] extends Setoid A where
  /-- Left compatibility: `x ~ y` implies `z · x ~ z · y`. -/
  upOp_left' : ∀ {x y : A}, r x y → ∀ z : A, r (upOp z x) (upOp z y)
  /-- Right compatibility: `x ~ y` implies `x · z ~ y · z`. -/
  upOp_right' : ∀ {x y : A}, r x y → ∀ z : A, r (upOp x z) (upOp y z)

namespace Con

variable {A : Type u} [UPAlgebra A]

/-- Injectivity of the coercion from `Con A` to `Setoid A`. -/
theorem toSetoid_injective : Function.Injective (Con.toSetoid (A := A)) := by
  intro c d h
  cases c
  cases d
  cases h
  rfl

instance instFunLike : FunLike (Con A) A (A → Prop) where
  coe c := c.r
  coe_injective _ _ h := toSetoid_injective (Setoid.ext fun x y ↦
    Eq.to_iff (congrFun (congrFun h x) y))

/-- The underlying relation of a congruence equals its function coercion. -/
@[simp]
theorem rel_eq_coe (c : Con A) : c.r = ⇑c := by
  rfl

/-- Compatibility between `c.toSetoid.r` and `c x y`. -/
theorem toSetoid_rel (c : Con A) {x y : A} : c.toSetoid.r x y ↔ c x y := by
  rfl

/-- Extensionality for congruences on a UP-algebra. -/
@[ext]
theorem ext {c d : Con A} (h : ∀ x y : A, c x y ↔ d x y) : c = d :=
  toSetoid_injective (Setoid.ext h)

/-- Reflexivity of a UP-algebra congruence. -/
theorem refl (c : Con A) (x : A) : c x x :=
  c.iseqv.refl x

/-- Symmetry of a UP-algebra congruence. -/
theorem symm (c : Con A) {x y : A} (h : c x y) : c y x :=
  c.iseqv.symm h

/-- Transitivity of a UP-algebra congruence. -/
theorem trans (c : Con A) {x y z : A} (hxy : c x y) (hyz : c y z) : c x z :=
  c.iseqv.trans hxy hyz

/-- Left compatibility of a congruence: `x ~ y → z · x ~ z · y`. -/
theorem upOp_left (c : Con A) {x y : A} (h : c x y) (z : A) : c (upOp z x) (upOp z y) :=
  c.upOp_left' h z

/-- Right compatibility of a congruence: `x ~ y → x · z ~ y · z`. -/
theorem upOp_right (c : Con A) {x y : A} (h : c x y) (z : A) : c (upOp x z) (upOp y z) :=
  c.upOp_right' h z

/-- Simultaneous two-sided compatibility of a congruence with `upOp`. -/
theorem upOp_congr (c : Con A) {x₁ y₁ x₂ y₂ : A} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (upOp x₁ x₂) (upOp y₁ y₂) :=
  c.trans (c.upOp_right h₁ x₂) (c.upOp_left h₂ y₁)

/-- The congruence class `(x)_ρ = {y ∈ A | y ρ x}` of an element `x ∈ A`. -/
def classOf (c : Con A) (x : A) : Set A :=
  {y : A | c y x}

/-- Definitional expansion of `Con.classOf`. -/
theorem classOf_def (c : Con A) (x : A) : c.classOf x = {y : A | c y x} := by
  rfl

@[simp]
theorem mem_classOf (c : Con A) {x y : A} : y ∈ c.classOf x ↔ c y x := by
  rfl

/-- Every element belongs to its own congruence class. -/
theorem self_mem_classOf (c : Con A) (x : A) : x ∈ c.classOf x :=
  c.refl x

/-- Two congruence classes coincide if and only if their representatives are congruent. -/
theorem classOf_eq_iff (c : Con A) {x y : A} : c.classOf x = c.classOf y ↔ c x y := by
  constructor
  · intro h
    have hx : x ∈ c.classOf y := h ▸ c.self_mem_classOf x
    exact hx
  · intro h
    ext z
    exact ⟨fun hz ↦ c.trans hz h, fun hz ↦ c.trans hz (c.symm h)⟩

/-- The zero congruence class `(0)_ρ` of a congruence `ρ` is a UP-ideal of `A`. -/
def zeroClassIdeal (c : Con A) : Ideal A where
  carrier := c.classOf upZero
  upZero_mem' := c.refl upZero
  upOp_mem_of_upOp_upOp_mem' := by
    intro x y z hxyz hy
    have hyz : c (upOp y z) z := by
      simpa [upOp_zero_left] using c.upOp_right hy z
    have hxz : c (upOp x (upOp y z)) (upOp x z) := c.upOp_left hyz x
    exact c.trans (c.symm hxz) hxyz

@[simp]
theorem coe_zeroClassIdeal (c : Con A) : (c.zeroClassIdeal : Set A) = c.classOf upZero := by
  rfl

@[simp]
theorem mem_zeroClassIdeal (c : Con A) {x : A} : x ∈ c.zeroClassIdeal ↔ c x upZero := by
  rfl

/-- The zero congruence class `(0)_ρ` of a congruence `ρ` is a UP-subalgebra of `A`. -/
def zeroClassSubalgebra (c : Con A) : Subalgebra A :=
  c.zeroClassIdeal.toSubalgebra

@[simp]
theorem coe_zeroClassSubalgebra (c : Con A) :
    (c.zeroClassSubalgebra : Set A) = c.classOf upZero := by
  rfl

/-- A congruence class `(x)_ρ` is a UP-ideal of `A` if and only if `x ρ 0`. -/
theorem exists_ideal_eq_classOf_iff (c : Con A) (x : A) :
    (∃ B : Ideal A, (B : Set A) = c.classOf x) ↔ c x upZero := by
  constructor
  · rintro ⟨B, hB⟩
    have h0 : upZero ∈ c.classOf x := hB ▸ B.upZero_mem
    exact c.symm h0
  · intro hx
    refine ⟨c.zeroClassIdeal, ?_⟩
    rw [coe_zeroClassIdeal, classOf_eq_iff]
    exact c.symm hx

/-- A congruence class `(x)_ρ` is a UP-subalgebra of `A` if and only if `x ρ 0`. -/
theorem exists_subalgebra_eq_classOf_iff (c : Con A) (x : A) :
    (∃ S : Subalgebra A, (S : Set A) = c.classOf x) ↔ c x upZero := by
  constructor
  · rintro ⟨S, hS⟩
    have h0 : upZero ∈ c.classOf x := hS ▸ S.upZero_mem
    exact c.symm h0
  · intro hx
    refine ⟨c.zeroClassSubalgebra, ?_⟩
    rw [coe_zeroClassSubalgebra, classOf_eq_iff]
    exact c.symm hx

end Con

/-! ### Congruence Induced by a UP-Ideal and Quotient UP-Algebra -/

namespace Ideal

variable {A : Type u} [UPAlgebra A]

/-- The binary relation `~_B` associated with a UP-ideal `B`: `x ~_B y ↔ x · y ∈ B ∧ y · x ∈ B`. -/
def rel (B : Ideal A) (x y : A) : Prop :=
  upOp x y ∈ B ∧ upOp y x ∈ B

/-- Definitional expansion of `Ideal.rel`. -/
theorem rel_def (B : Ideal A) (x y : A) : B.rel x y = (upOp x y ∈ B ∧ upOp y x ∈ B) := by
  rfl

theorem rel_iff (B : Ideal A) {x y : A} : B.rel x y ↔ upOp x y ∈ B ∧ upOp y x ∈ B := by
  rfl

/-- The relation `~_B` induced by a UP-ideal `B` is a congruence on `A`. -/
def toCon (B : Ideal A) : Con A where
  r := B.rel
  iseqv :=
    { refl := fun x ↦ ⟨by rw [upOp_self]; exact B.upZero_mem, by rw [upOp_self]; exact B.upZero_mem⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := by
        intro x y z hxy hyz
        constructor
        · have h1 : upOp (upOp y z) (upOp (upOp x y) (upOp x z)) ∈ B := by
            rw [up_one]
            exact B.upZero_mem
          have h2 : upOp (upOp x y) (upOp x z) ∈ B := B.mem_of_upOp_mem h1 hyz.1
          exact B.mem_of_upOp_mem h2 hxy.1
        · have h1 : upOp (upOp y x) (upOp (upOp z y) (upOp z x)) ∈ B := by
            rw [up_one]
            exact B.upZero_mem
          have h2 : upOp (upOp z y) (upOp z x) ∈ B := B.mem_of_upOp_mem h1 hxy.2
          exact B.mem_of_upOp_mem h2 hyz.2 }
  upOp_left' := by
    intro x y hxy z
    constructor
    · have h1 : upOp (upOp x y) (upOp (upOp z x) (upOp z y)) ∈ B := by
        rw [up_one]
        exact B.upZero_mem
      exact B.mem_of_upOp_mem h1 hxy.1
    · have h1 : upOp (upOp y x) (upOp (upOp z y) (upOp z x)) ∈ B := by
        rw [up_one]
        exact B.upZero_mem
      exact B.mem_of_upOp_mem h1 hxy.2
  upOp_right' := by
    intro x y hxy z
    constructor
    · have h1 : upOp (upOp x z) (upOp (upOp y x) (upOp y z)) ∈ B := by
        rw [up_one]
        exact B.upZero_mem
      exact B.upOp_mem_of_upOp_upOp_mem h1 hxy.2
    · have h1 : upOp (upOp y z) (upOp (upOp x y) (upOp x z)) ∈ B := by
        rw [up_one]
        exact B.upZero_mem
      exact B.upOp_mem_of_upOp_upOp_mem h1 hxy.1

/-- Characterization of `B.toCon x y` in terms of membership in `B`. -/
theorem toCon_apply (B : Ideal A) {x y : A} : B.toCon x y ↔ upOp x y ∈ B ∧ upOp y x ∈ B := by
  rfl

/-- An element is `~_B`-congruent to `upZero` if and only if it belongs to `B`. -/
@[simp]
theorem toCon_zero_iff (B : Ideal A) {x : A} : B.toCon x upZero ↔ x ∈ B := by
  simp [toCon_apply]

/-- The zero congruence class `(0)_{~_B}` coincides with the UP-ideal `B`. -/
theorem zeroClass_toCon_eq (B : Ideal A) : B.toCon.classOf upZero = (B : Set A) := by
  ext x
  simp

/-- The zero-class UP-ideal of `B.toCon` is `B` itself. -/
@[simp]
theorem zeroClassIdeal_toCon (B : Ideal A) : B.toCon.zeroClassIdeal = B := by
  ext x
  simp

/-- A `~_B`-congruence class `(x)_{~_B}` is a UP-ideal of `A` if and only if `x ∈ B`. -/
theorem exists_ideal_eq_classOf_toCon_iff (B : Ideal A) (x : A) :
    (∃ I : Ideal A, (I : Set A) = B.toCon.classOf x) ↔ x ∈ B := by
  rw [B.toCon.exists_ideal_eq_classOf_iff, toCon_zero_iff]

/-- A `~_B`-congruence class `(x)_{~_B}` is a UP-subalgebra of `A` if and only if `x ∈ B`. -/
theorem exists_subalgebra_eq_classOf_toCon_iff (B : Ideal A) (x : A) :
    (∃ S : Subalgebra A, (S : Set A) = B.toCon.classOf x) ↔ x ∈ B := by
  rw [B.toCon.exists_subalgebra_eq_classOf_iff, toCon_zero_iff]

/-- The quotient type `A / ~_B` of a UP-algebra `A` by a UP-ideal `B`. -/
def Quotient (B : Ideal A) : Type u :=
  _root_.Quotient B.toCon.toSetoid

namespace Quotient

/-- The canonical projection `x ↦ (x)_{~_B}` from `A` to `B.Quotient`. -/
def mk (B : Ideal A) (x : A) : B.Quotient :=
  _root_.Quotient.mk B.toCon.toSetoid x

/-- Equality in `B.Quotient` is equivalence under `B.toCon`. -/
theorem mk_eq_iff {B : Ideal A} {x y : A} :
    mk B x = mk B y ↔ upOp x y ∈ B ∧ upOp y x ∈ B := by
  exact _root_.Quotient.eq (r := B.toCon.toSetoid)

/-- The canonical quotient map `mk B` is surjective. -/
theorem mk_surjective (B : Ideal A) : Function.Surjective (mk B) :=
  _root_.Quotient.exists_rep

/-- Induction principle for `B.Quotient`. -/
theorem ind {B : Ideal A} {p : B.Quotient → Prop} (h : ∀ x : A, p (mk B x)) (q : B.Quotient) :
    p q :=
  _root_.Quotient.ind h q

/-- Lifting a function `A → β` that respects `B.toCon` to `B.Quotient → β`. -/
def lift {B : Ideal A} {β : Sort*} (f : A → β) (hf : ∀ x y : A, B.toCon x y → f x = f y) :
    B.Quotient → β :=
  _root_.Quotient.lift f hf

@[simp]
theorem lift_mk {B : Ideal A} {β : Sort*} (f : A → β)
    (hf : ∀ x y : A, B.toCon x y → f x = f y) (x : A) : lift f hf (mk B x) = f x := by
  rfl

/-- Lifting a binary function `A → A → β` respecting `B.toCon` to `B.Quotient`. -/
def lift₂ {B : Ideal A} {β : Sort*} (f : A → A → β)
    (hf : ∀ x₁ x₂ y₁ y₂ : A, B.toCon x₁ y₁ → B.toCon x₂ y₂ → f x₁ x₂ = f y₁ y₂) :
    B.Quotient → B.Quotient → β :=
  _root_.Quotient.lift₂ f hf

@[simp]
theorem lift₂_mk {B : Ideal A} {β : Sort*} (f : A → A → β)
    (hf : ∀ x₁ x₂ y₁ y₂ : A, B.toCon x₁ y₁ → B.toCon x₂ y₂ → f x₁ x₂ = f y₁ y₂) (x y : A) :
    lift₂ f hf (mk B x) (mk B y) = f x y := by
  rfl

/-- The quotient UP-algebra structure `(A / ~_B, *, (0)_{~_B})` induced by a UP-ideal `B`. -/
instance instUPAlgebra (B : Ideal A) : UPAlgebra B.Quotient where
  upOp := lift₂ (fun x y ↦ mk B (upOp x y)) fun _ _ _ _ h₁ h₂ ↦
    mk_eq_iff.mpr (B.toCon_apply.mp (B.toCon.upOp_congr h₁ h₂))
  upZero := mk B upZero
  up_one q₁ q₂ q₃ := by
    rcases mk_surjective B q₁ with ⟨x, rfl⟩
    rcases mk_surjective B q₂ with ⟨y, rfl⟩
    rcases mk_surjective B q₃ with ⟨z, rfl⟩
    change mk B (upOp (upOp y z) (upOp (upOp x y) (upOp x z))) = mk B upZero
    rw [up_one]
  up_two q := by
    rcases mk_surjective B q with ⟨x, rfl⟩
    change mk B (upOp upZero x) = mk B x
    rw [upOp_zero_left]
  up_three q := by
    rcases mk_surjective B q with ⟨x, rfl⟩
    change mk B (upOp x upZero) = mk B upZero
    rw [upOp_zero_right]
  up_four {q₁ q₂} hxy hyx := by
    rcases mk_surjective B q₁ with ⟨x, rfl⟩
    rcases mk_surjective B q₂ with ⟨y, rfl⟩
    have h1 : upOp x y ∈ B := by
      have h := mk_eq_iff.mp hxy
      simpa using h.2
    have h2 : upOp y x ∈ B := by
      have h := mk_eq_iff.mp hyx
      simpa using h.2
    exact mk_eq_iff.mpr ⟨h1, h2⟩

@[simp]
theorem mk_upZero (B : Ideal A) : mk B upZero = (upZero : B.Quotient) := by
  rfl

@[simp]
theorem mk_upOp (B : Ideal A) (x y : A) : mk B (upOp x y) = upOp (mk B x) (mk B y) := by
  rfl

/-- An equivalence class `(x)_{~_B}` equals the zero class if and only if `x ∈ B`. -/
@[simp]
theorem mk_eq_zero_iff {B : Ideal A} {x : A} : mk B x = (upZero : B.Quotient) ↔ x ∈ B := by
  rw [← mk_upZero, mk_eq_iff]
  simp

/-- The congruence class `(x)_{~_B}` is the fiber of `mk B` over `mk B x`. -/
theorem classOf_eq_fiber (B : Ideal A) (x : A) :
    B.toCon.classOf x = {y : A | mk B y = mk B x} := by
  ext y
  simp [mk_eq_iff, toCon_apply]

end Quotient

end Ideal

end UPAlgebra

end PaperLib.Logic
