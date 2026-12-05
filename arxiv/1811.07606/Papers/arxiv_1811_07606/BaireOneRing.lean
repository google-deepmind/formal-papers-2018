module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Deb Ray, Atanu Mondal, "On Rings of
   Baire one functions", arXiv:1811.07606, https://arxiv.org/abs/1811.07606, DOI:
   https://doi.org/10.4995/agt.2019.10776. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireOne
public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.UrysohnsLemma

/-!
# Rings of Baire Class One Functions $B_1(X)$ and $B_1^*(X)$

This module formalizes Section 2 of A. Deb Ray and Atanu Mondal, *On Rings of Baire one
functions* (`arXiv:1811.07606`), under standard Lean axioms.

Given any topological space `X`, we bundle real-valued Baire class one functions (pointwise
sequential limits of continuous functions `X → ℝ`) as `BaireOneMap X`, representing $B_1(X)$, and
establish its commutative lattice-ordered `ℝ`-algebra structure, the embedding of $C(X)$ as a
subring and sublattice, Veselý's $F_\sigma$-preimage characterization on normal spaces, unit
criteria in $B_1(X)$ via empty zero sets and strict sign preservation, stability under
postcomposition with continuous functions, and the commutative lattice-ordered subring $B_1^*(X)$
of bounded Baire one functions.

## Main declarations

- `Papers.arxiv_1811_07606.BaireOneMap`: bundled real-valued Baire class one functions $B_1(X)$,
  equipped with `CommRing`, `Module ℝ`, `Algebra ℝ`, `DistribLattice`, and `IsOrderedRing`
  instances, plus explicit lattice formulas `BaireOneMap.sup_eq_half_add_add_abs_sub` and
  `BaireOneMap.inf_eq_half_add_sub_abs_sub`.
- `Papers.arxiv_1811_07606.BaireOneMap.continuousSubring`,
  `Papers.arxiv_1811_07606.BaireOneMap.continuousSublattice`,
  `Papers.arxiv_1811_07606.BaireOneMap.continuousMapRingEquiv`: $C(X)$ as a subring and
  sublattice of $B_1(X)$, isomorphic to `C(X, ℝ)`.
- `Papers.arxiv_1811_07606.baireClassOne_subset_isBaireOne`,
  `Papers.arxiv_1811_07606.baireClassOne_eq_isBaireOne_of_normalSpace`,
  `Papers.arxiv_1811_07606.isBaireClassOne_iff_isBaireOne_of_normalSpace`: $F_\sigma$-preimage
  inclusion into `Descriptive.IsBaireOne` for metric/pseudometrizable targets and equality on
  normal spaces for real-valued functions.
- `Papers.arxiv_1811_07606.BaireOneMap.zeroSet`,
  `Papers.arxiv_1811_07606.BaireOneMap.isUnit_iff_zeroSet_eq_empty_of_normalSpace`,
  `Papers.arxiv_1811_07606.BaireOneMap.isUnit_iff_zeroSet_eq_empty`,
  `Papers.arxiv_1811_07606.BaireOneMap.invOfZeroSetEqEmpty`,
  `Papers.arxiv_1811_07606.isBaireClassOne_inv_of_forall_pos_or_forall_neg`,
  `Papers.arxiv_1811_07606.BaireOneMap.isUnit_of_forall_pos_or_forall_neg`: zero sets and
  characterizations of units in $B_1(X)$.
- `Papers.arxiv_1811_07606.isBaireClassOne_comp_continuous_real`,
  `Papers.arxiv_1811_07606.BaireOneMap.compContinuous`,
  `Papers.arxiv_1811_07606.BaireOneMap.compContinuousOnIoo`: postcomposition of Baire class one
  functions with continuous functions on `ℝ` and on open intervals `Set.Ioo a b`.
- `Papers.arxiv_1811_07606.BaireOneMap.boundedSubring`,
  `Papers.arxiv_1811_07606.BaireOneMap.boundedSublattice`: the commutative lattice-ordered
  subring and sublattice $B_1^*(X)$ of bounded Baire class one functions.

## Source correspondence

- `main.tex`, Section 2 ("$B_1(X)$ and $B_1^*(X)$", lines 74–127):
  - Lines 75–85, 90–95: `BaireOneMap`, ring and lattice-ordered algebra instances,
    `BaireOneMap.sup_eq_half_add_add_abs_sub`, `BaireOneMap.inf_eq_half_add_sub_abs_sub`,
    `BaireOneMap.add_le_add_right`, `BaireOneMap.mul_nonneg`, `BaireOneMap.continuousSubring`,
    `BaireOneMap.continuousSublattice`, `BaireOneMap.continuousMapRingEquiv`.
  - Lines 87–89 (Theorem 2.1, ): `baireClassOne_subset_isBaireOne`,
    `baireClassOne_eq_isBaireOne_of_normalSpace`, `isBaireClassOne_iff_isBaireOne_of_normalSpace`.
  - Lines 96–105 (zero set and unlabelled unit theorem on normal spaces):
    `BaireOneMap.zeroSet`, `BaireOneMap.zeroSet_eq_empty_of_isUnit`,
    `BaireOneMap.isUnit_iff_zeroSet_eq_empty_of_normalSpace`, and unconditional generalization
    `BaireOneMap.isUnit_iff_zeroSet_eq_empty`.
  - Lines 107–117 (Theorem 2.3, ):
    `isBaireClassOne_inv_of_forall_pos_or_forall_neg`,
    `BaireOneMap.isUnit_of_forall_pos_or_forall_neg`,
    `BaireOneMap.exists_inv_of_forall_pos_or_forall_neg`.
  - Lines 119–125 (Theorem 2.4, ): `isBaireClassOne_comp_continuous_real`,
    `BaireOneMap.compContinuous`, `BaireOneMap.compContinuousOnIoo`.
  - Line 127 ($B_1^*(X)$): `BaireOneMap.boundedSubring`, `BaireOneMap.boundedSublattice`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_1811_07606

/-! ### Bundled Baire Class One Functions $B_1(X)$ -/

/-- A bundled real-valued Baire class one function on a topological space `X`, representing an
element of the ring $B_1(X)$ of pointwise sequential limits of continuous functions `X → ℝ`. -/
structure BaireOneMap (X : Type*) [TopologicalSpace X] where
  /-- The underlying function `X → ℝ`. -/
  toFun : X → ℝ
  /-- The underlying function is a sequential pointwise limit of continuous functions. -/
  isBaireClassOne_toFun : IsBaireClassOne toFun

namespace BaireOneMap

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike : FunLike (BaireOneMap X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two Baire class one functions are equal if and only if they agree at every point. -/
@[ext] theorem ext {f g : BaireOneMap X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem coe_mk (f : X → ℝ) (hf : IsBaireClassOne f) : ⇑(mk f hf) = f := rfl

/-- Every `f : BaireOneMap X` satisfies `IsBaireClassOne f`. -/
theorem isBaireClassOne (f : BaireOneMap X) : IsBaireClassOne (f : X → ℝ) := f.isBaireClassOne_toFun

/-- Every `f : BaireOneMap X` is the pointwise limit of a sequence of bundled continuous maps
`g : ℕ → C(X, ℝ)`. -/
theorem exists_continuous_tendsto (f : BaireOneMap X) :
    ∃ g : ℕ → C(X, ℝ), ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  obtain ⟨g, hgc, hgt⟩ := isBaireClassOne_iff.mp f.isBaireClassOne
  exact ⟨fun n ↦ ⟨g n, hgc n⟩, hgt⟩

/-- Construct an element of `BaireOneMap X` from a pointwise convergent sequence of bundled
continuous maps `g : ℕ → C(X, ℝ)`. -/
def ofTendstoContinuous (g : ℕ → C(X, ℝ)) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) : BaireOneMap X where
  toFun := f
  isBaireClassOne_toFun := by
    exact isBaireClassOne_iff.mpr ⟨fun n ↦ g n, fun n ↦ (g n).continuous, h⟩

/-- Unfolds `BaireOneMap.ofTendstoContinuous` on the underlying function. -/
theorem ofTendstoContinuous_def (g : ℕ → C(X, ℝ)) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) : ⇑(ofTendstoContinuous g f h) = f := rfl
@[simp, grind =] theorem ofTendstoContinuous_apply (g : ℕ → C(X, ℝ)) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) (x : X) :
    ofTendstoContinuous g f h x = f x := rfl

variable (X) in
/-- Constant real-valued function as an element of `BaireOneMap X`. -/
def const (c : ℝ) : BaireOneMap X where
  toFun _ := c
  isBaireClassOne_toFun := by exact isBaireClassOne_const

/-- Unfolds `BaireOneMap.const` on the underlying function. -/
theorem const_def (c : ℝ) : ⇑(const X c) = fun _ : X ↦ c := rfl

@[simp, grind =] theorem const_apply (c : ℝ) (x : X) : const X c x = c := rfl

/-- Inclusion of a bundled continuous function `f : C(X, ℝ)` into `BaireOneMap X`, witnessing
$C(X) \subseteq B_1(X)$. -/
@[coe]
def ofContinuousMap (f : C(X, ℝ)) : BaireOneMap X where
  toFun := f
  isBaireClassOne_toFun := by exact f.continuous.isBaireClassOne

instance instCoeContinuousMap : Coe C(X, ℝ) (BaireOneMap X) := ⟨ofContinuousMap⟩

/-- Unfolds `BaireOneMap.ofContinuousMap` on the underlying function. -/
theorem ofContinuousMap_def (f : C(X, ℝ)) : ⇑(ofContinuousMap f) = ⇑f := rfl

@[simp] theorem coe_ofContinuousMap (f : C(X, ℝ)) : ⇑(ofContinuousMap f) = ⇑f := rfl
@[simp, grind =] theorem ofContinuousMap_apply (f : C(X, ℝ)) (x : X) : ofContinuousMap f x = f x :=
  rfl

/-- The inclusion `ofContinuousMap : C(X, ℝ) → BaireOneMap X` is injective. -/
theorem ofContinuousMap_injective : Injective (ofContinuousMap (X := X)) := fun _ _ h ↦ by
  ext x; exact DFunLike.congr_fun h x

/-! ### Pointwise Algebraic and Lattice Operations on $B_1(X)$ -/

instance instZero : Zero (BaireOneMap X) := ⟨const X 0⟩
instance instOne : One (BaireOneMap X) := ⟨const X 1⟩
instance instAdd : Add (BaireOneMap X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x + g x, by exact f.isBaireClassOne.add g.isBaireClassOne⟩⟩
instance instNeg : Neg (BaireOneMap X) := ⟨fun f ↦ ⟨fun x ↦ -f x, by exact f.isBaireClassOne.neg⟩⟩
instance instSub : Sub (BaireOneMap X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x - g x, by exact f.isBaireClassOne.sub g.isBaireClassOne⟩⟩
instance instMul : Mul (BaireOneMap X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x * g x, by exact f.isBaireClassOne.mul g.isBaireClassOne⟩⟩
instance instSMulNat : SMul ℕ (BaireOneMap X) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f x, by
    exact (continuous_const_smul n).comp_isBaireClassOne f.isBaireClassOne⟩⟩
instance instSMulInt : SMul ℤ (BaireOneMap X) :=
  ⟨fun z f ↦ ⟨fun x ↦ z • f x, by
    exact (continuous_const_smul z).comp_isBaireClassOne f.isBaireClassOne⟩⟩
instance instSMulReal : SMul ℝ (BaireOneMap X) :=
  ⟨fun c f ↦ ⟨fun x ↦ c • f x, by
    exact (continuous_const_smul c).comp_isBaireClassOne f.isBaireClassOne⟩⟩
instance instPowNat : Pow (BaireOneMap X) ℕ :=
  ⟨fun f n ↦ ⟨fun x ↦ f x ^ n, by exact (continuous_pow n).comp_isBaireClassOne f.isBaireClassOne⟩⟩
instance instNatCast : NatCast (BaireOneMap X) := ⟨fun n ↦ const X n⟩
instance instIntCast : IntCast (BaireOneMap X) := ⟨fun z ↦ const X z⟩
instance instMax : Max (BaireOneMap X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x ⊔ g x, by exact f.isBaireClassOne.sup g.isBaireClassOne⟩⟩
instance instMin : Min (BaireOneMap X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x ⊓ g x, by exact f.isBaireClassOne.inf g.isBaireClassOne⟩⟩

@[simp, norm_cast] theorem coe_zero : ⇑(0 : BaireOneMap X) = 0 := rfl
@[simp, grind =] theorem zero_apply (x : X) : (0 : BaireOneMap X) x = 0 := rfl
@[simp, norm_cast] theorem coe_one : ⇑(1 : BaireOneMap X) = 1 := rfl
@[simp, grind =] theorem one_apply (x : X) : (1 : BaireOneMap X) x = 1 := rfl
@[simp, norm_cast] theorem coe_add (f g : BaireOneMap X) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp, grind =] theorem add_apply (f g : BaireOneMap X) (x : X) : (f + g) x = f x + g x := rfl
@[simp, norm_cast] theorem coe_neg (f : BaireOneMap X) : ⇑(-f) = -⇑f := rfl
@[simp, grind =] theorem neg_apply (f : BaireOneMap X) (x : X) : (-f) x = -f x := rfl
@[simp, norm_cast] theorem coe_sub (f g : BaireOneMap X) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp, grind =] theorem sub_apply (f g : BaireOneMap X) (x : X) : (f - g) x = f x - g x := rfl
@[simp, norm_cast] theorem coe_mul (f g : BaireOneMap X) : ⇑(f * g) = ⇑f * ⇑g := rfl
@[simp, grind =] theorem mul_apply (f g : BaireOneMap X) (x : X) : (f * g) x = f x * g x := rfl
theorem coe_nsmul (n : ℕ) (f : BaireOneMap X) : ⇑(n • f) = n • ⇑f := rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : BaireOneMap X) (x : X) : (n • f) x = n • f x :=
  rfl
theorem coe_zsmul (z : ℤ) (f : BaireOneMap X) : ⇑(z • f) = z • ⇑f := rfl
@[simp, grind =] theorem zsmul_apply (z : ℤ) (f : BaireOneMap X) (x : X) : (z • f) x = z • f x :=
  rfl
@[simp, norm_cast] theorem coe_smul (c : ℝ) (f : BaireOneMap X) : ⇑(c • f) = c • ⇑f := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (f : BaireOneMap X) (x : X) : (c • f) x = c • f x := rfl
@[simp, norm_cast] theorem coe_pow (f : BaireOneMap X) (n : ℕ) : ⇑(f ^ n) = (⇑f) ^ n := rfl
@[simp, grind =] theorem pow_apply (f : BaireOneMap X) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := rfl
@[simp, norm_cast] theorem coe_natCast (n : ℕ) : ⇑(n : BaireOneMap X) = n := rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (x : X) : (n : BaireOneMap X) x = n := rfl
@[simp, norm_cast] theorem coe_intCast (z : ℤ) : ⇑(z : BaireOneMap X) = z := rfl
@[simp, grind =] theorem intCast_apply (z : ℤ) (x : X) : (z : BaireOneMap X) x = z := rfl
@[simp, norm_cast] theorem coe_sup (f g : BaireOneMap X) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl
@[simp, grind =] theorem sup_apply (f g : BaireOneMap X) (x : X) : (f ⊔ g) x = f x ⊔ g x := rfl
@[simp, norm_cast] theorem coe_inf (f g : BaireOneMap X) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl
@[simp, grind =] theorem inf_apply (f g : BaireOneMap X) (x : X) : (f ⊓ g) x = f x ⊓ g x := rfl
@[simp] theorem const_zero : const X (0 : ℝ) = 0 := rfl
@[simp] theorem const_one : const X (1 : ℝ) = 1 := rfl

instance instCommRing : CommRing (BaireOneMap X) :=
  DFunLike.coe_injective.commRing _ coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) coe_pow coe_natCast coe_intCast

instance instModuleReal : Module ℝ (BaireOneMap X) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } coe_smul

instance instAlgebraReal : Algebra ℝ (BaireOneMap X) where
  algebraMap :=
    { toFun := const X, map_one' := rfl, map_mul' _ _ := by ext x; simp [mul_apply]
      map_zero' := rfl, map_add' _ _ := by ext x; simp [add_apply] }
  commutes' _ _ := by ext x; exact mul_comm _ _
  smul_def' _ _ := by ext x; simp [smul_apply, mul_apply, smul_eq_mul]

@[simp, grind =] theorem algebraMap_apply (c : ℝ) (x : X) : algebraMap ℝ (BaireOneMap X) c x = c :=
  rfl
theorem algebraMap_eq_const (c : ℝ) : algebraMap ℝ (BaireOneMap X) c = const X c := rfl

/-! ### Pointwise Partial Order and Lattice-Ordered Ring Structure on $B_1(X)$ -/

instance instPartialOrder : PartialOrder (BaireOneMap X) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

@[simp, grind =] theorem le_def {f g : BaireOneMap X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl
theorem lt_def {f g : BaireOneMap X} : f < g ↔ (∀ x, f x ≤ g x) ∧ ∃ x, f x < g x := Pi.lt_def

instance instDistribLattice : DistribLattice (BaireOneMap X) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left f g x := le_sup_left (a := f x) (b := g x)
  le_sup_right f g x := le_sup_right (a := f x) (b := g x)
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf_le_left f g x := inf_le_left (a := f x) (b := g x)
  inf_le_right f g x := inf_le_right (a := f x) (b := g x)
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  le_sup_inf f g h x := le_sup_inf (x := f x) (y := g x) (z := h x)

@[simp, norm_cast] theorem coe_abs (f : BaireOneMap X) : ⇑|f| = |⇑f| := rfl
@[simp, grind =] theorem abs_apply (f : BaireOneMap X) (x : X) : |f| x = |f x| := rfl

/-- Pointwise translation invariance of the partial order on `BaireOneMap X`:
`f ≤ g` implies `f + h ≤ g + h`. -/
theorem add_le_add_right {f g : BaireOneMap X} (hfg : f ≤ g) (h : BaireOneMap X) :
    f + h ≤ g + h := fun x ↦ by
  change f x + h x ≤ g x + h x; exact _root_.add_le_add_left (hfg x) (h x)

/-- Pointwise product of two nonnegative Baire class one functions is nonnegative. -/
theorem mul_nonneg {f g : BaireOneMap X} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f * g := fun x ↦ by
  change 0 ≤ f x * g x; exact _root_.mul_nonneg (hf x) (hg x)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BaireOneMap X) where
  add_le_add_left _ _ hfg h := add_le_add_right hfg h
instance instZeroLEOneClass : ZeroLEOneClass (BaireOneMap X) := ⟨fun _ ↦ zero_le_one⟩
instance instIsOrderedRing : IsOrderedRing (BaireOneMap X) :=
  IsOrderedRing.of_mul_nonneg fun _ _ hf hg ↦ mul_nonneg hf hg

/-- Algebraic expression for the pointwise supremum in $B_1(X)$:
`f ⊔ g = (2⁻¹ : ℝ) • ((f + g) + |f - g|)`. -/
theorem sup_eq_half_add_add_abs_sub (f g : BaireOneMap X) :
    f ⊔ g = (2⁻¹ : ℝ) • ((f + g) + |f - g|) := by
  ext x; change f x ⊔ g x = (2⁻¹ : ℝ) * ((f x + g x) + |f x - g x|)
  rcases le_total (f x) (g x) with h | h
  · rw [sup_eq_right.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [sup_eq_left.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Algebraic expression for the pointwise infimum in $B_1(X)$:
`f ⊓ g = (2⁻¹ : ℝ) • ((f + g) - |f - g|)`. -/
theorem inf_eq_half_add_sub_abs_sub (f g : BaireOneMap X) :
    f ⊓ g = (2⁻¹ : ℝ) • ((f + g) - |f - g|) := by
  ext x; change f x ⊓ g x = (2⁻¹ : ℝ) * ((f x + g x) - |f x - g x|)
  rcases le_total (f x) (g x) with h | h
  · rw [inf_eq_left.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [inf_eq_right.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-! ### Continuous Functions $C(X)$ as a Subring and Sublattice of $B_1(X)$ -/

variable (X)

/-- The subring of `BaireOneMap X` consisting of continuous real-valued functions on `X`. -/
def continuousSubring : Subring (BaireOneMap X) where
  carrier := {f : BaireOneMap X | Continuous (f : X → ℝ)}
  mul_mem' {f g} hf hg := by change Continuous (fun x ↦ f x * g x); exact hf.mul hg
  one_mem' := by change Continuous (fun _ : X ↦ (1 : ℝ)); exact continuous_const
  add_mem' {f g} hf hg := by change Continuous (fun x ↦ f x + g x); exact hf.add hg
  zero_mem' := by change Continuous (fun _ : X ↦ (0 : ℝ)); exact continuous_const
  neg_mem' {f} hf := by change Continuous (fun x ↦ -f x); exact hf.neg

/-- Unfolds the carrier set of `BaireOneMap.continuousSubring`. -/
theorem continuousSubring_def :
    (continuousSubring X : Set (BaireOneMap X)) = {f : BaireOneMap X | Continuous (f : X → ℝ)} :=
  rfl

/-- The sublattice of `BaireOneMap X` consisting of continuous real-valued functions on `X`. -/
def continuousSublattice : Sublattice (BaireOneMap X) where
  carrier := {f : BaireOneMap X | Continuous (f : X → ℝ)}
  supClosed' {f} hf {g} hg := by change Continuous (fun x ↦ f x ⊔ g x); exact hf.max hg
  infClosed' {f} hf {g} hg := by change Continuous (fun x ↦ f x ⊓ g x); exact hf.min hg

/-- Unfolds the carrier set of `BaireOneMap.continuousSublattice`. -/
theorem continuousSublattice_def :
    (continuousSublattice X : Set (BaireOneMap X)) =
      {f : BaireOneMap X | Continuous (f : X → ℝ)} := rfl

variable {X}

@[simp, grind =] theorem mem_continuousSubring_iff {f : BaireOneMap X} :
    f ∈ continuousSubring X ↔ Continuous (f : X → ℝ) := Iff.rfl
@[simp, grind =] theorem mem_continuousSublattice_iff {f : BaireOneMap X} :
    f ∈ continuousSublattice X ↔ Continuous (f : X → ℝ) := Iff.rfl

/-- Every `ofContinuousMap f` belongs to `continuousSubring X`. -/
theorem ofContinuousMap_mem_continuousSubring (f : C(X, ℝ)) :
    ofContinuousMap f ∈ continuousSubring X := f.continuous

/-- The image of `ofContinuousMap` coincides with `continuousSubring X`. -/
theorem range_ofContinuousMap :
    Set.range (ofContinuousMap (X := X)) = (continuousSubring X : Set (BaireOneMap X)) := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.continuous, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

instance instMaxContinuousSubring : Max (continuousSubring X) :=
  ⟨fun f g ↦ ⟨(f : BaireOneMap X) ⊔ g, (continuousSublattice X).supClosed f.2 g.2⟩⟩
instance instMinContinuousSubring : Min (continuousSubring X) :=
  ⟨fun f g ↦ ⟨(f : BaireOneMap X) ⊓ g, (continuousSublattice X).infClosed f.2 g.2⟩⟩
@[simp, norm_cast] theorem coe_sup_continuousSubring (f g : continuousSubring X) :
    ((f ⊔ g : continuousSubring X) : BaireOneMap X) = (f : BaireOneMap X) ⊔ g := rfl
@[simp, norm_cast] theorem coe_inf_continuousSubring (f g : continuousSubring X) :
    ((f ⊓ g : continuousSubring X) : BaireOneMap X) = (f : BaireOneMap X) ⊓ g := rfl
instance instDistribLatticeContinuousSubring : DistribLattice (continuousSubring X) :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (X) in
/-- Canonical ring isomorphism between `C(X, ℝ)` and `BaireOneMap.continuousSubring X`. -/
def continuousMapRingEquiv : C(X, ℝ) ≃+* continuousSubring X where
  toFun f := ⟨ofContinuousMap f, f.continuous⟩
  invFun f := ⟨(f : BaireOneMap X), f.2⟩
  left_inv _ := by ext x; rfl
  right_inv _ := by apply Subtype.ext; ext x; rfl
  map_mul' _ _ := by apply Subtype.ext; ext x; rfl
  map_add' _ _ := by apply Subtype.ext; ext x; rfl

@[simp, grind =] theorem continuousMapRingEquiv_apply (f : C(X, ℝ)) :
    continuousMapRingEquiv X f = ⟨ofContinuousMap f, f.continuous⟩ := rfl
@[simp, grind =] theorem coe_continuousMapRingEquiv_apply (f : C(X, ℝ)) :
    (continuousMapRingEquiv X f : BaireOneMap X) = ofContinuousMap f := rfl
@[simp, grind =] theorem continuousMapRingEquiv_apply_apply (f : C(X, ℝ)) (x : X) :
    (continuousMapRingEquiv X f : BaireOneMap X) x = f x := rfl
@[simp, grind =] theorem continuousMapRingEquiv_symm_apply (f : continuousSubring X) (x : X) :
    (continuousMapRingEquiv X).symm f x = (f : BaireOneMap X) x := rfl

/-- The ring isomorphism `continuousMapRingEquiv` preserves binary suprema. -/
theorem continuousMapRingEquiv_map_sup (f g : C(X, ℝ)) :
    continuousMapRingEquiv X (f ⊔ g) =
      continuousMapRingEquiv X f ⊔ continuousMapRingEquiv X g := by
  apply Subtype.ext; ext x; rfl

/-- The ring isomorphism `continuousMapRingEquiv` preserves binary infima. -/
theorem continuousMapRingEquiv_map_inf (f g : C(X, ℝ)) :
    continuousMapRingEquiv X (f ⊓ g) =
      continuousMapRingEquiv X f ⊓ continuousMapRingEquiv X g := by
  apply Subtype.ext; ext x; rfl

end Basic

end BaireOneMap

/-! ### Open-Interval Composition Helper and Veselý's $F_\sigma$-Preimage Characterization -/

/-- Postcomposing a real-valued Baire class one map `f : X → ℝ` taking values in an open interval
`Set.Ioo a b` with a map `g : ℝ → ℝ` continuous on `Set.Ioo a b` yields a Baire class one map. -/
theorem isBaireClassOne_comp_continuousOn_Ioo {X : Type*} [TopologicalSpace X] {a b : ℝ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo a b)) {f : X → ℝ} (hf : IsBaireClassOne f)
    (hmem : ∀ x, f x ∈ Set.Ioo a b) : IsBaireClassOne (g ∘ f) := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact isBaireClassOne_iff.mpr
      ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun x ↦ (IsEmpty.false x).elim⟩
  have hab : a < b := (hmem x₀).1.trans (hmem x₀).2
  obtain ⟨u, huc, hut⟩ := isBaireClassOne_iff.mp hf
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos (sub_pos.mpr hab) (by positivity)
  have hδ_half (n : ℕ) : 2 * δ n < b - a := by
    dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hsub : 0 < b - a := sub_pos.mpr hab; nlinarith
  let clamp : ℕ → X → ℝ := fun n x ↦ max (a + δ n) (min (b - δ n) (u n x))
  have hclamp_cont (n : ℕ) : Continuous (clamp n) :=
    continuous_const.max (continuous_const.min (huc n))
  have hclamp_mem (n : ℕ) (x : X) : clamp n x ∈ Set.Ioo a b := by
    have hlo : a < a + δ n := lt_add_of_pos_right a (hδ_pos n)
    have hmid : a + δ n < b := by linarith [hδ_pos n, hδ_half n]
    refine ⟨hlo.trans_le (le_max_left _ _), max_lt hmid ?_⟩
    exact (min_le_left _ _).trans_lt (sub_lt_self b (hδ_pos n))
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [δ, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h1
  refine isBaireClassOne_iff.mpr
    ⟨fun n x ↦ g (clamp n x), fun n ↦ hg.comp_continuous (hclamp_cont n) (hclamp_mem n), fun x ↦ ?_⟩
  have ha_tend : Tendsto (fun n ↦ a + δ n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ_tend
  have hb_tend : Tendsto (fun n ↦ b - δ n) atTop (𝓝 b) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ_tend
  have hclamp_tend : Tendsto (fun n ↦ clamp n x) atTop (𝓝 (f x)) := by
    have hlim := ha_tend.max (hb_tend.min (hut x))
    rwa [min_eq_right (hmem x).2.le, max_eq_right (hmem x).1.le] at hlim
  exact (hg.continuousAt (isOpen_Ioo.mem_nhds (hmem x))).tendsto.comp hclamp_tend

/-- Every Baire class one map from a topological space `X` into a pseudometrizable space `Y` is
$F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem baireClassOne_subset_isBaireOne_of_pseudoMetrizableSpace (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y] :
    {f : X → Y | IsBaireClassOne f} ⊆ {f : X → Y | Descriptive.IsBaireOne f} :=
  fun _ hf ↦ Descriptive.isBaireOne_of_isBaireClassOne hf

/-- Every Baire class one map from a topological space `X` into a metric space `Y` pulls back open
sets to $F_\sigma$ sets (`Descriptive.IsBaireOne`). -/
theorem baireClassOne_subset_isBaireOne (X Y : Type*) [TopologicalSpace X] [MetricSpace Y] :
    {f : X → Y | IsBaireClassOne f} ⊆ {f : X → Y | Descriptive.IsBaireOne f} :=
  fun _ hf ↦ Descriptive.isBaireOne_of_isBaireClassOne hf

/-- Every `f : BaireOneMap X` is $F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem BaireOneMap.isBaireOne {X : Type*} [TopologicalSpace X] (f : BaireOneMap X) :
    Descriptive.IsBaireOne (f : X → ℝ) :=
  Descriptive.isBaireOne_of_isBaireClassOne f.isBaireClassOne

/-- For any `f : BaireOneMap X` and any open subset `G ⊆ ℝ`, the preimage `f ⁻¹' G` is a countable
union of closed subsets of `X`. -/
theorem BaireOneMap.exists_isClosed_iUnion_eq_preimage {X : Type*} [TopologicalSpace X]
    (f : BaireOneMap X) {G : Set ℝ} (hG : IsOpen G) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ f ⁻¹' G = ⋃ n, F n :=
  f.isBaireClassOne.exists_isClosed_iUnion_eq_preimage hG

/-- Urysohn-sum construction on normal spaces: any $F_\sigma$-measurable map `u : X → ℝ` valued in
`Set.Icc 0 1` on a normal space `X` is a sequential pointwise limit of continuous functions. -/
private lemma isBaireClassOne_of_isBaireOne_Icc_of_normalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {u : X → ℝ} (hu : Descriptive.IsBaireOne u)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : IsBaireClassOne u := by
  classical
  let q : ℕ → ℚ := (Denumerable.eqv ℚ).symm
  have hq : Surjective q := (Denumerable.eqv ℚ).symm.surjective
  choose E₀ hE₀c hE₀eq using fun i : ℕ ↦
    Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hu (Set.Ioi (q i : ℝ)) isOpen_Ioi
  choose F₀ hF₀c hF₀eq using fun i : ℕ ↦
    Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hu (Set.Iio (q i : ℝ)) isOpen_Iio
  let E_tilde : ℕ → ℝ → Set X := fun N t ↦
    ⋃ i ∈ Finset.range (N + 1), ⋃ j ∈ Finset.range (N + 1),
      if t ≤ (q i : ℝ) then E₀ i j else ∅
  let F_tilde : ℕ → ℝ → Set X := fun N t ↦
    ⋃ i ∈ Finset.range (N + 1), ⋃ j ∈ Finset.range (N + 1),
      if (q i : ℝ) ≤ t then F₀ i j else ∅
  have hEc (N : ℕ) (t : ℝ) : IsClosed (E_tilde N t) :=
    isClosed_biUnion_finset fun i _ ↦ isClosed_biUnion_finset fun j _ ↦ by
      split_ifs; exacts [hE₀c i j, isClosed_empty]
  have hFc (N : ℕ) (t : ℝ) : IsClosed (F_tilde N t) :=
    isClosed_biUnion_finset fun i _ ↦ isClosed_biUnion_finset fun j _ ↦ by
      split_ifs; exacts [hF₀c i j, isClosed_empty]
  have hE_sub (N : ℕ) {t : ℝ} {x : X} (hx : x ∈ E_tilde N t) : t < u x := by
    obtain ⟨i, _, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j, _, hx₂⟩ := Set.mem_iUnion₂.mp hx₁
    split_ifs at hx₂ with htq
    · have hx_pre : x ∈ u ⁻¹' Set.Ioi (q i : ℝ) := hE₀eq i ▸ Set.mem_iUnion.mpr ⟨j, hx₂⟩
      exact htq.trans_lt hx_pre
    · exact hx₂.elim
  have hF_sub (N : ℕ) {t : ℝ} {x : X} (hx : x ∈ F_tilde N t) : u x < t := by
    obtain ⟨i, _, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j, _, hx₂⟩ := Set.mem_iUnion₂.mp hx₁
    split_ifs at hx₂ with hqt
    · have hx_pre : x ∈ u ⁻¹' Set.Iio (q i : ℝ) := hF₀eq i ▸ Set.mem_iUnion.mpr ⟨j, hx₂⟩
      exact hx_pre.trans_le hqt
    · exact hx₂.elim
  have hdisj (N : ℕ) (t : ℝ) : Disjoint (F_tilde N t) (E_tilde N t) :=
    Set.disjoint_left.mpr fun _ hxF hxE ↦ lt_asymm (hF_sub N hxF) (hE_sub N hxE)
  choose φ hφ0 hφ1 hφIcc using fun (N k : ℕ) ↦
    exists_continuous_zero_one_of_isClosed (hFc N ((k : ℝ) / ((N : ℝ) + 1)))
      (hEc N ((k : ℝ) / ((N : ℝ) + 1))) (hdisj N ((k : ℝ) / ((N : ℝ) + 1)))
  let g : ℕ → X → ℝ := fun N x ↦ (((N : ℝ) + 1)⁻¹) * ∑ k ∈ Finset.Icc 1 (N + 1), φ N k x
  have hgc (N : ℕ) : Continuous (g N) := by
    refine continuous_const.mul ?_
    induction Finset.Icc 1 (N + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih => simp_rw [Finset.sum_insert hk]; exact (φ N k).continuous.add ih
  refine isBaireClassOne_iff.mpr ⟨g, hgc, fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := ε / 3
  have hδ_eq : 3 * δ = ε := by dsimp only [δ]; ring
  have hδ : 0 < δ := by positivity
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (by linarith : u x - δ < u x)
  obtain ⟨i₁, hi₁⟩ := hq r₁
  have hx_i₁ : x ∈ u ⁻¹' Set.Ioi (q i₁ : ℝ) := by simpa only [mem_preimage, mem_Ioi, hi₁]
  obtain ⟨j₁, hxj₁⟩ := Set.mem_iUnion.mp (hE₀eq i₁ ▸ hx_i₁)
  obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn (by linarith : u x < u x + δ)
  obtain ⟨i₂, hi₂⟩ := hq r₂
  have hx_i₂ : x ∈ u ⁻¹' Set.Iio (q i₂ : ℝ) := by simpa only [mem_preimage, mem_Iio, hi₂]
  obtain ⟨j₂, hxj₂⟩ := Set.mem_iUnion.mp (hF₀eq i₂ ▸ hx_i₂)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨max N₀ (max (max i₁ j₁) (max i₂ j₂)), fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_idx : max (max i₁ j₁) (max i₂ j₂) ≤ N := (le_max_right _ _).trans hN
  have hi₁N : i₁ < N + 1 :=
    Nat.lt_succ_of_le (((le_max_left _ _).trans (le_max_left _ _)).trans hN_idx)
  have hj₁N : j₁ < N + 1 :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_left _ _)).trans hN_idx)
  have hi₂N : i₂ < N + 1 :=
    Nat.lt_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans hN_idx)
  have hj₂N : j₂ < N + 1 :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans hN_idx)
  set M : ℕ := N + 1
  set MR : ℝ := (N : ℝ) + 1
  have hMR_pos : 0 < MR := by positivity
  have hMR_eq : (M : ℝ) = MR := by simp [M, MR]
  have hMR_inv_lt : MR⁻¹ < δ := by
    have hle : ((N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hNN₀ 1)
    exact hle.trans_lt (by simpa only [one_div] using hN₀)
  let K_hi : ℕ := ⌊MR * (u x + δ)⌋₊
  have hux_nonneg : 0 ≤ u x := (hu_mem x).1
  have hux_le_one : u x ≤ 1 := (hu_mem x).2
  have hsum_upper : ∑ k ∈ Finset.Icc 1 M, φ N k x ≤ (K_hi : ℝ) := by
    have hfilter_eq : ∑ k ∈ Finset.Icc 1 M, φ N k x =
        ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K_hi), φ N k x := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk_not ↦ ?_).symm
      rw [Finset.mem_filter, not_and] at hk_not
      have hk_gt : K_hi + 1 ≤ k := Nat.lt_of_not_ge (hk_not hk)
      have hk_real : MR * (u x + δ) < (k : ℝ) :=
        (Nat.lt_floor_add_one (MR * (u x + δ))).trans_le (by exact_mod_cast hk_gt)
      have hdiv_gt : u x + δ < (k : ℝ) / MR := (lt_div_iff₀ hMR_pos).mpr (by linarith)
      have hq_le : (q i₂ : ℝ) ≤ (k : ℝ) / MR := by linarith [hi₂ ▸ hr₂_hi]
      have hxF : x ∈ F_tilde N ((k : ℝ) / MR) := by
        refine Set.mem_iUnion₂.mpr ⟨i₂, Finset.mem_range.mpr hi₂N,
          Set.mem_iUnion₂.mpr ⟨j₂, Finset.mem_range.mpr hj₂N, ?_⟩⟩
        simp only [hq_le, ↓reduceIte, hxj₂]
      exact hφ0 N k hxF
    rw [hfilter_eq]
    calc ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K_hi), φ N k x
      _ ≤ ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K_hi), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (hφIcc N k x).2
      _ ≤ ∑ k ∈ Finset.Icc 1 K_hi, (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ zero_le_one)
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
      _ = (K_hi : ℝ) := by simp
  have hg_upper : g N x ≤ u x + δ := by
    have hKhi_le : (K_hi : ℝ) ≤ MR * (u x + δ) := Nat.floor_le (by positivity)
    calc g N x = MR⁻¹ * ∑ k ∈ Finset.Icc 1 M, φ N k x := rfl
      _ ≤ MR⁻¹ * (MR * (u x + δ)) :=
          mul_le_mul_of_nonneg_left (hsum_upper.trans hKhi_le) (inv_nonneg.mpr hMR_pos.le)
      _ = u x + δ := inv_mul_cancel_left₀ hMR_pos.ne' _
  have hg_lower : u x - 2 * δ < g N x := by
    by_cases hlo_sign : u x - δ < 0
    · have hg_nonneg : 0 ≤ g N x :=
        mul_nonneg (inv_nonneg.mpr hMR_pos.le) (Finset.sum_nonneg fun k _ ↦ (hφIcc N k x).1)
      linarith
    · push Not at hlo_sign
      let K_lo : ℕ := ⌊MR * (u x - δ)⌋₊
      have hKlo_lt_M : K_lo < M := by
        rw [Nat.floor_lt (mul_nonneg hMR_pos.le hlo_sign), hMR_eq]
        have hlt1 : u x - δ < 1 := by linarith
        nlinarith
      have hsub_Icc : Finset.Icc 1 K_lo ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc_right hKlo_lt_M.le
      have hsum_lower : (K_lo : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, φ N k x := by
        calc (K_lo : ℝ) = ∑ k ∈ Finset.Icc 1 K_lo, (1 : ℝ) := by simp
          _ = ∑ k ∈ Finset.Icc 1 K_lo, φ N k x := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_le : (k : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
              have hKlo_le : (K_lo : ℝ) ≤ MR * (u x - δ) :=
                Nat.floor_le (mul_nonneg hMR_pos.le hlo_sign)
              have hdiv_le : (k : ℝ) / MR ≤ u x - δ := (div_le_iff₀ hMR_pos).mpr (by linarith)
              have hle_q : (k : ℝ) / MR ≤ (q i₁ : ℝ) := by linarith [hi₁ ▸ hr₁_lo]
              have hxE : x ∈ E_tilde N ((k : ℝ) / MR) := by
                refine Set.mem_iUnion₂.mpr ⟨i₁, Finset.mem_range.mpr hi₁N,
                  Set.mem_iUnion₂.mpr ⟨j₁, Finset.mem_range.mpr hj₁N, ?_⟩⟩
                simp only [hle_q, ↓reduceIte, hxj₁]
              exact (hφ1 N k hxE).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 M, φ N k x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k _ _ ↦ (hφIcc N k x).1
      have hKlo_gt : MR * (u x - δ) - 1 < (K_lo : ℝ) := by
        linarith [Nat.lt_floor_add_one (MR * (u x - δ))]
      have h1 : MR⁻¹ * (MR * (u x - δ) - 1) < g N x :=
        mul_lt_mul_of_pos_left (hKlo_gt.trans_le hsum_lower) (inv_pos.mpr hMR_pos)
      have h2 : MR⁻¹ * (MR * (u x - δ) - 1) = u x - δ - MR⁻¹ := by
        rw [mul_sub, inv_mul_cancel_left₀ hMR_pos.ne', mul_one]
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Veselý's $F_\sigma$-Preimage Characterization**: on a normal topological space `X`, a
real-valued function `f : X → ℝ` is of Baire class one (`IsBaireClassOne f`) if and only if it is
$F_\sigma$-measurable (`Descriptive.IsBaireOne f`). -/
theorem isBaireClassOne_iff_isBaireOne_of_normalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {f : X → ℝ} : IsBaireClassOne f ↔ Descriptive.IsBaireOne f := by
  refine ⟨Descriptive.isBaireOne_of_isBaireClassOne, fun hf ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ 2⁻¹ * (1 + y / (1 + |y|))
  let ψ_inv : ℝ → ℝ := fun w ↦ (2 * w - 1) / (1 - |2 * w - 1|)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (continuous_const.add
      (continuous_id.div (continuous_const.add continuous_abs) fun _ ↦ by positivity))
  have hψ_mem (y : ℝ) : ψ y ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos : 0 < 1 + |y| := by positivity
    have hdiv_lo : -1 < y / (1 + |y|) := (lt_div_iff₀ hpos).mpr (by linarith [neg_abs_le y])
    have hdiv_hi : y / (1 + |y|) < 1 := (div_lt_one hpos).mpr (by linarith [le_abs_self y])
    exact ⟨by dsimp only [ψ]; linarith, by dsimp only [ψ]; linarith⟩
  have hψ_inv_contOn : ContinuousOn ψ_inv (Set.Ioo (0 : ℝ) 1) := by
    refine (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).div
      (continuousOn_const.sub (continuous_abs.comp_continuousOn
        (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const))) fun w hw ↦ ?_
    have habs : |2 * w - 1| < 1 := abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
    linarith
  have hleft_inv (y : ℝ) : ψ_inv (ψ y) = y := by
    have hpos : 0 < 1 + |y| := by positivity
    have h2ψ : 2 * ψ y - 1 = y / (1 + |y|) := by dsimp only [ψ]; ring
    dsimp only [ψ_inv]; rw [h2ψ, abs_div, abs_of_pos hpos]; field_simp [hpos.ne']; ring
  have hu_b1 : IsBaireClassOne (ψ ∘ f) :=
    isBaireClassOne_of_isBaireOne_Icc_of_normalSpace (hψ_cont.comp_isBaireOne hf)
      fun x ↦ Set.Ioo_subset_Icc_self (hψ_mem (f x))
  have hcomp : IsBaireClassOne (ψ_inv ∘ (ψ ∘ f)) :=
    isBaireClassOne_comp_continuousOn_Ioo hψ_inv_contOn hu_b1 fun x ↦ hψ_mem (f x)
  have heq : ψ_inv ∘ (ψ ∘ f) = f := funext fun x ↦ hleft_inv (f x)
  rwa [heq] at hcomp

/-- Explicit open-preimage $F_\sigma$ characterization of real-valued Baire class one functions on
a normal topological space `X`. -/
theorem isBaireClassOne_iff_forall_isOpen_exists_isClosed_iUnion_of_normalSpace {X : Type*}
    [TopologicalSpace X] [NormalSpace X] {f : X → ℝ} :
    IsBaireClassOne f ↔
      ∀ G : Set ℝ, IsOpen G → ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ f ⁻¹' G = ⋃ n, F n :=
  isBaireClassOne_iff_isBaireOne_of_normalSpace.trans
    Descriptive.isBaireOne_iff_exists_isClosed_iUnion

/-- Set-equality form of Veselý's characterization on a normal topological space `X`:
$B_1(X, \mathbb{R}) = \mathscr{F}_\sigma(X, \mathbb{R})$. -/
theorem baireClassOne_eq_isBaireOne_of_normalSpace (X : Type*) [TopologicalSpace X]
    [NormalSpace X] :
    {f : X → ℝ | IsBaireClassOne f} = {f : X → ℝ | Descriptive.IsBaireOne f} :=
  Set.ext fun _ ↦ isBaireClassOne_iff_isBaireOne_of_normalSpace

/-! ### Zero Sets and Units in $B_1(X)$ -/

/-- Pointwise reciprocal of a nowhere-vanishing real-valued Baire class one function on an
arbitrary topological space `X` is again of Baire class one, proved via the Tikhonov-regularized
continuous approximants `g n x / (g n x ^ 2 + ((n : ℝ) + 1)⁻¹)`. -/
theorem isBaireClassOne_inv_of_ne_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : IsBaireClassOne f) (hne : ∀ x, f x ≠ 0) : IsBaireClassOne (fun x ↦ (f x)⁻¹) := by
  obtain ⟨g, hgc, hgt⟩ := isBaireClassOne_iff.mp hf
  let h : ℕ → X → ℝ := fun n x ↦ g n x / (g n x ^ 2 + ((n : ℝ) + 1)⁻¹)
  have hhc (n : ℕ) : Continuous (h n) :=
    (hgc n).div (((hgc n).pow 2).add continuous_const) fun _ ↦ (by positivity : (0 : ℝ) < _).ne'
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine isBaireClassOne_iff.mpr ⟨h, hhc, fun x ↦ ?_⟩
  have hfx : f x ≠ 0 := hne x
  have hden : Tendsto (fun n ↦ g n x ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (f x ^ 2 + 0)) :=
    ((hgt x).pow 2).add hinv_tend
  have hden_ne : f x ^ 2 + 0 ≠ 0 := by rw [add_zero]; exact pow_ne_zero 2 hfx
  have hquot : Tendsto (fun n ↦ h n x) atTop (𝓝 (f x / (f x ^ 2 + 0))) :=
    (hgt x).div hden hden_ne
  have hlim_eq : f x / (f x ^ 2 + 0) = (f x)⁻¹ := by rw [add_zero]; field_simp [hfx]
  rwa [hlim_eq] at hquot

/-- Pointwise reciprocal of a strictly positive or strictly negative real-valued Baire class one
function on any topological space `X` is of Baire class one. -/
theorem isBaireClassOne_inv_of_forall_pos_or_forall_neg {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : IsBaireClassOne f) (hsign : (∀ x, 0 < f x) ∨ (∀ x, f x < 0)) :
    IsBaireClassOne (fun x ↦ (f x)⁻¹) := by
  rcases hsign with hpos | hneg
  · exact isBaireClassOne_inv_of_ne_zero hf fun x ↦ (hpos x).ne'
  · exact isBaireClassOne_inv_of_ne_zero hf fun x ↦ (hneg x).ne

namespace BaireOneMap

section UnitsAndZeroSet

variable {X : Type*} [TopologicalSpace X]

/-- The zero set $Z(f) = \{x \in X : f(x) = 0\}$ of `f : BaireOneMap X`. -/
def zeroSet (f : BaireOneMap X) : Set X := {x : X | f x = 0}

/-- Unfolds `BaireOneMap.zeroSet`. -/
theorem zeroSet_def (f : BaireOneMap X) : f.zeroSet = {x : X | f x = 0} := rfl
@[simp, grind =] theorem mem_zeroSet_iff {f : BaireOneMap X} {x : X} : x ∈ f.zeroSet ↔ f x = 0 :=
  Iff.rfl

/-- Characterization of an empty zero set by pointwise nonvanishing. -/
theorem zeroSet_eq_empty_iff {f : BaireOneMap X} : f.zeroSet = ∅ ↔ ∀ x, f x ≠ 0 := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_zeroSet_iff]

/-- Every unit in the ring `BaireOneMap X` has empty zero set. -/
theorem zeroSet_eq_empty_of_isUnit {f : BaireOneMap X} (hf : IsUnit f) : f.zeroSet = ∅ := by
  obtain ⟨u, rfl⟩ := hf; rw [zeroSet_eq_empty_iff]; intro x hx
  have hmul := DFunLike.congr_fun u.mul_inv x
  rw [mul_apply, one_apply, hx, zero_mul] at hmul; exact zero_ne_one hmul

/-- Pointwise multiplicative inverse of `f : BaireOneMap X` when `f.zeroSet = ∅`. -/
noncomputable def invOfZeroSetEqEmpty (f : BaireOneMap X) (hf : f.zeroSet = ∅) : BaireOneMap X where
  toFun x := (f x)⁻¹
  isBaireClassOne_toFun := by
    exact isBaireClassOne_inv_of_ne_zero f.isBaireClassOne (zeroSet_eq_empty_iff.mp hf)

/-- Unfolds `BaireOneMap.invOfZeroSetEqEmpty` on the underlying function. -/
theorem invOfZeroSetEqEmpty_def (f : BaireOneMap X) (hf : f.zeroSet = ∅) :
    ⇑(f.invOfZeroSetEqEmpty hf) = fun x ↦ (f x)⁻¹ := rfl
@[simp, grind =] theorem invOfZeroSetEqEmpty_apply (f : BaireOneMap X) (hf : f.zeroSet = ∅)
    (x : X) : f.invOfZeroSetEqEmpty hf x = (f x)⁻¹ := rfl
@[simp] theorem mul_invOfZeroSetEqEmpty (f : BaireOneMap X) (hf : f.zeroSet = ∅) :
    f * f.invOfZeroSetEqEmpty hf = 1 := by
  ext x; change f x * (f x)⁻¹ = 1; exact mul_inv_cancel₀ (zeroSet_eq_empty_iff.mp hf x)
@[simp] theorem invOfZeroSetEqEmpty_mul (f : BaireOneMap X) (hf : f.zeroSet = ∅) :
    f.invOfZeroSetEqEmpty hf * f = 1 := by
  ext x; change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ (zeroSet_eq_empty_iff.mp hf x)

/-- On any topological space `X`, an element `f : BaireOneMap X` is a unit in $B_1(X)$ if and only
if its zero set `f.zeroSet` is empty. -/
theorem isUnit_iff_zeroSet_eq_empty (f : BaireOneMap X) : IsUnit f ↔ f.zeroSet = ∅ :=
  ⟨zeroSet_eq_empty_of_isUnit, fun hf ↦
    ⟨⟨f, f.invOfZeroSetEqEmpty hf, f.mul_invOfZeroSetEqEmpty hf, f.invOfZeroSetEqEmpty_mul hf⟩,
      rfl⟩⟩

/-- On a normal topological space `X`, `f : BaireOneMap X` is a unit in $B_1(X)$ if and only if
`f.zeroSet = ∅`, proved directly via the $F_\sigma$-preimage characterization on normal spaces. -/
theorem isUnit_iff_zeroSet_eq_empty_of_normalSpace [NormalSpace X] (f : BaireOneMap X) :
    IsUnit f ↔ f.zeroSet = ∅ := by
  refine ⟨zeroSet_eq_empty_of_isUnit, fun hf ↦ ?_⟩
  have hne : ∀ x, f x ≠ 0 := zeroSet_eq_empty_iff.mp hf
  have hinv_b1 : IsBaireClassOne (fun x ↦ (f x)⁻¹) := by
    rw [isBaireClassOne_iff_isBaireOne_of_normalSpace]; intro G hG
    have hU : IsOpen ({y : ℝ | y ≠ 0} ∩ Inv.inv ⁻¹' G) :=
      continuousOn_inv₀.isOpen_inter_preimage isOpen_ne hG
    have hpre : (fun x ↦ (f x)⁻¹) ⁻¹' G = f ⁻¹' ({y : ℝ | y ≠ 0} ∩ Inv.inv ⁻¹' G) := by
      ext x; simp [hne x]
    exact hpre ▸ f.isBaireOne _ hU
  refine ⟨⟨f, ⟨fun x ↦ (f x)⁻¹, hinv_b1⟩, ?_, ?_⟩, rfl⟩
  · ext x; change f x * (f x)⁻¹ = 1; exact mul_inv_cancel₀ (hne x)
  · ext x; change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ (hne x)

/-- If `f : BaireOneMap X` is strictly positive everywhere or strictly negative everywhere on `X`,
then `f` is a unit in `BaireOneMap X`. -/
theorem isUnit_of_forall_pos_or_forall_neg {f : BaireOneMap X}
    (hsign : (∀ x, 0 < f x) ∨ (∀ x, f x < 0)) : IsUnit f := by
  have hne : ∀ x, f x ≠ 0 := fun x ↦ hsign.elim (fun h ↦ (h x).ne') (fun h ↦ (h x).ne)
  refine ⟨⟨f, ⟨fun x ↦ (f x)⁻¹,
    isBaireClassOne_inv_of_forall_pos_or_forall_neg f.isBaireClassOne hsign⟩, ?_, ?_⟩, rfl⟩
  · ext x; change f x * (f x)⁻¹ = 1; exact mul_inv_cancel₀ (hne x)
  · ext x; change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ (hne x)

/-- Bundled existence of the multiplicative inverse in `BaireOneMap X` for a strictly positive or
strictly negative Baire class one function. -/
theorem exists_inv_of_forall_pos_or_forall_neg {f : BaireOneMap X}
    (hsign : (∀ x, 0 < f x) ∨ (∀ x, f x < 0)) :
    ∃ g : BaireOneMap X, (∀ x, g x = (f x)⁻¹) ∧ f * g = 1 ∧ g * f = 1 := by
  have hzf : f.zeroSet = ∅ :=
    zeroSet_eq_empty_iff.mpr fun x ↦ hsign.elim (fun h ↦ (h x).ne') (fun h ↦ (h x).ne)
  exact ⟨f.invOfZeroSetEqEmpty hzf, fun _ ↦ rfl,
    f.mul_invOfZeroSetEqEmpty hzf, f.invOfZeroSetEqEmpty_mul hzf⟩

end UnitsAndZeroSet

end BaireOneMap

/-! ### Postcomposition with Continuous Functions -/

/-- Postcomposing a real-valued Baire class one function `f : X → ℝ` with a continuous function
`g : ℝ → ℝ` yields a Baire class one function `g ∘ f`. -/
theorem isBaireClassOne_comp_continuous_real {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : ℝ → ℝ} (hf : IsBaireClassOne f) (hg : Continuous g) : IsBaireClassOne (g ∘ f) :=
  hg.comp_isBaireClassOne hf

namespace BaireOneMap

section Composition

variable {X : Type*} [TopologicalSpace X]

/-- Postcomposition of `f : BaireOneMap X` with a bundled continuous map `g : C(ℝ, ℝ)`. -/
def compContinuous (g : C(ℝ, ℝ)) (f : BaireOneMap X) : BaireOneMap X where
  toFun x := g (f x)
  isBaireClassOne_toFun := by
    exact isBaireClassOne_comp_continuous_real f.isBaireClassOne g.continuous

/-- Unfolds `BaireOneMap.compContinuous` on the underlying function. -/
theorem compContinuous_def (g : C(ℝ, ℝ)) (f : BaireOneMap X) : ⇑(compContinuous g f) = g ∘ ⇑f := rfl
@[simp, grind =] theorem compContinuous_apply (g : C(ℝ, ℝ)) (f : BaireOneMap X) (x : X) :
    compContinuous g f x = g (f x) := rfl

/-- Postcomposition of `f : BaireOneMap X` taking values in an open interval `Set.Ioo a b` with a
map `g : ℝ → ℝ` continuous on `Set.Ioo a b`. -/
def compContinuousOnIoo {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo a b))
    (f : BaireOneMap X) (hf : ∀ x, f x ∈ Set.Ioo a b) : BaireOneMap X where
  toFun x := g (f x)
  isBaireClassOne_toFun := by exact isBaireClassOne_comp_continuousOn_Ioo hg f.isBaireClassOne hf

/-- Unfolds `BaireOneMap.compContinuousOnIoo` on the underlying function. -/
theorem compContinuousOnIoo_def {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo a b))
    (f : BaireOneMap X) (hf : ∀ x, f x ∈ Set.Ioo a b) :
    ⇑(compContinuousOnIoo hg f hf) = g ∘ ⇑f := rfl
@[simp, grind =] theorem compContinuousOnIoo_apply {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo a b)) (f : BaireOneMap X) (hf : ∀ x, f x ∈ Set.Ioo a b) (x : X) :
    compContinuousOnIoo hg f hf x = g (f x) := rfl

end Composition

/-! ### Bounded Baire Class One Functions $B_1^*(X)$ -/

section Bounded

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The commutative subring $B_1^*(X)$ of `BaireOneMap X` consisting of bounded real-valued Baire
class one functions on `X`. -/
def boundedSubring : Subring (BaireOneMap X) where
  carrier := {f : BaireOneMap X | ∃ M : ℝ, ∀ x : X, |f x| ≤ M}
  mul_mem' {f g} hf hg := by
    obtain ⟨M₁, hM₁⟩ := hf; obtain ⟨M₂, hM₂⟩ := hg
    refine ⟨|M₁| * |M₂|, fun x ↦ ?_⟩
    change |f x * g x| ≤ |M₁| * |M₂|; rw [abs_mul]
    exact mul_le_mul ((hM₁ x).trans (le_abs_self M₁)) ((hM₂ x).trans (le_abs_self M₂))
      (abs_nonneg _) (abs_nonneg _)
  one_mem' := ⟨1, fun _ ↦ by change |(1 : ℝ)| ≤ 1; norm_num⟩
  add_mem' {f g} hf hg := by
    obtain ⟨M₁, hM₁⟩ := hf; obtain ⟨M₂, hM₂⟩ := hg
    refine ⟨M₁ + M₂, fun x ↦ ?_⟩
    change |f x + g x| ≤ M₁ + M₂
    exact (abs_add_le _ _).trans (_root_.add_le_add (hM₁ x) (hM₂ x))
  zero_mem' := ⟨0, fun _ ↦ by change |(0 : ℝ)| ≤ 0; simp⟩
  neg_mem' {f} hf := by
    obtain ⟨M, hM⟩ := hf; refine ⟨M, fun x ↦ ?_⟩
    change |-f x| ≤ M; simpa only [abs_neg] using hM x

variable (X) in
/-- Unfolds the carrier set of `BaireOneMap.boundedSubring`. -/
theorem boundedSubring_def :
    (boundedSubring X : Set (BaireOneMap X)) = {f : BaireOneMap X | ∃ M : ℝ, ∀ x : X, |f x| ≤ M} :=
  rfl

@[simp, grind =] theorem mem_boundedSubring_iff {f : BaireOneMap X} :
    f ∈ boundedSubring X ↔ ∃ M : ℝ, ∀ x : X, |f x| ≤ M := Iff.rfl

/-- Membership in `boundedSubring X` is equivalent to metric boundedness of `Set.range f` in `ℝ`. -/
theorem mem_boundedSubring_iff_isBounded_range {f : BaireOneMap X} :
    f ∈ boundedSubring X ↔ Bornology.IsBounded (Set.range (f : X → ℝ)) := by
  rw [mem_boundedSubring_iff, Metric.isBounded_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨2 * |M|, fun a ⟨x, hx⟩ b ⟨y, hy⟩ ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · subst hx hy; rw [Real.dist_eq]
    have hxM : |f x| ≤ |M| := (hM x).trans (le_abs_self M)
    have hyM : |f y| ≤ |M| := (hM y).trans (le_abs_self M)
    linarith [abs_sub (f x) (f y)]
  · rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x ↦ (IsEmpty.false x).elim⟩
    · refine ⟨|C| + |f x₀|, fun x ↦ ?_⟩
      have hd : dist (f x) (f x₀) ≤ C := hC (Set.mem_range_self x) (Set.mem_range_self x₀)
      rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (f x) (f x₀), le_abs_self C]

/-- Constant Baire class one functions are bounded. -/
theorem const_mem_boundedSubring (c : ℝ) : const X c ∈ boundedSubring X := ⟨|c|, fun _ ↦ le_rfl⟩

/-- Scalar multiples of bounded Baire class one functions are bounded. -/
theorem smul_mem_boundedSubring (c : ℝ) {f : BaireOneMap X} (hf : f ∈ boundedSubring X) :
    c • f ∈ boundedSubring X := by
  obtain ⟨M, hM⟩ := hf; refine ⟨|c| * |M|, fun x ↦ ?_⟩
  change |c * f x| ≤ |c| * |M|; rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_abs_self M)) (abs_nonneg c)

/-- Pointwise modulus of a bounded Baire class one function is bounded. -/
theorem abs_mem_boundedSubring {f : BaireOneMap X} (hf : f ∈ boundedSubring X) :
    |f| ∈ boundedSubring X := by
  obtain ⟨M, hM⟩ := hf; refine ⟨M, fun x ↦ ?_⟩
  change |(|f x|)| ≤ M; simpa only [abs_abs] using hM x

/-- A Baire class one function has bounded modulus if and only if it is itself bounded. -/
theorem abs_mem_boundedSubring_iff {f : BaireOneMap X} :
    |f| ∈ boundedSubring X ↔ f ∈ boundedSubring X := by
  simp only [mem_boundedSubring_iff, abs_apply, abs_abs]

/-- Pointwise supremum of two bounded Baire class one functions is bounded. -/
theorem sup_mem_boundedSubring {f g : BaireOneMap X} (hf : f ∈ boundedSubring X)
    (hg : g ∈ boundedSubring X) : f ⊔ g ∈ boundedSubring X := by
  rw [sup_eq_half_add_add_abs_sub]
  exact smul_mem_boundedSubring (2⁻¹ : ℝ)
    ((boundedSubring X).add_mem ((boundedSubring X).add_mem hf hg)
      (abs_mem_boundedSubring ((boundedSubring X).sub_mem hf hg)))

/-- Pointwise infimum of two bounded Baire class one functions is bounded. -/
theorem inf_mem_boundedSubring {f g : BaireOneMap X} (hf : f ∈ boundedSubring X)
    (hg : g ∈ boundedSubring X) : f ⊓ g ∈ boundedSubring X := by
  rw [inf_eq_half_add_sub_abs_sub]
  exact smul_mem_boundedSubring (2⁻¹ : ℝ)
    ((boundedSubring X).sub_mem ((boundedSubring X).add_mem hf hg)
      (abs_mem_boundedSubring ((boundedSubring X).sub_mem hf hg)))

/-- Any Baire class one function sandwiched between two bounded Baire class one functions is
bounded. -/
theorem mem_boundedSubring_of_le {f g h : BaireOneMap X} (hg : g ∈ boundedSubring X)
    (hh : h ∈ boundedSubring X) (hgf : g ≤ f) (hfh : f ≤ h) : f ∈ boundedSubring X := by
  obtain ⟨M₁, hM₁⟩ := hg; obtain ⟨M₂, hM₂⟩ := hh
  refine ⟨|M₁| + |M₂|, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hx₁ : -|M₁| ≤ g x := (neg_le_neg ((hM₁ x).trans (le_abs_self M₁))).trans (neg_abs_le _)
    linarith [hgf x, abs_nonneg M₂]
  · have hx₂ : h x ≤ |M₂| := (le_abs_self _).trans ((hM₂ x).trans (le_abs_self M₂))
    linarith [hfh x, abs_nonneg M₁]

/-- Clamping any `f : BaireOneMap X` via `const X a ⊔ (const X b ⊓ f)` produces a bounded Baire
class one function. -/
theorem clamp_mem_boundedSubring (f : BaireOneMap X) (a b : ℝ) :
    const X a ⊔ (const X b ⊓ f) ∈ boundedSubring X := by
  refine mem_boundedSubring_of_le (const_mem_boundedSubring a)
    (sup_mem_boundedSubring (const_mem_boundedSubring a) (const_mem_boundedSubring b))
    (le_sup_left (α := BaireOneMap X)) ?_
  exact sup_le (α := BaireOneMap X) le_sup_left (inf_le_left.trans le_sup_right)

variable (X) in
/-- The sublattice of `BaireOneMap X` consisting of bounded real-valued Baire class one functions
on `X`. -/
def boundedSublattice : Sublattice (BaireOneMap X) where
  carrier := {f : BaireOneMap X | ∃ M : ℝ, ∀ x : X, |f x| ≤ M}
  supClosed' {f} hf {g} hg := by
    exact mem_boundedSubring_iff.mp
      (sup_mem_boundedSubring (mem_boundedSubring_iff.mpr hf) (mem_boundedSubring_iff.mpr hg))
  infClosed' {f} hf {g} hg := by
    exact mem_boundedSubring_iff.mp
      (inf_mem_boundedSubring (mem_boundedSubring_iff.mpr hf) (mem_boundedSubring_iff.mpr hg))

variable (X) in
/-- Unfolds the carrier set of `BaireOneMap.boundedSublattice`. -/
theorem boundedSublattice_def :
    (boundedSublattice X : Set (BaireOneMap X)) =
      {f : BaireOneMap X | ∃ M : ℝ, ∀ x : X, |f x| ≤ M} := rfl

@[simp, grind =] theorem mem_boundedSublattice_iff {f : BaireOneMap X} :
    f ∈ boundedSublattice X ↔ ∃ M : ℝ, ∀ x : X, |f x| ≤ M := Iff.rfl

instance instMaxBoundedSubring : Max (boundedSubring X) :=
  ⟨fun f g ↦ ⟨(f : BaireOneMap X) ⊔ g, sup_mem_boundedSubring f.2 g.2⟩⟩
instance instMinBoundedSubring : Min (boundedSubring X) :=
  ⟨fun f g ↦ ⟨(f : BaireOneMap X) ⊓ g, inf_mem_boundedSubring f.2 g.2⟩⟩
@[simp, norm_cast] theorem coe_sup_boundedSubring (f g : boundedSubring X) :
    ((f ⊔ g : boundedSubring X) : BaireOneMap X) = (f : BaireOneMap X) ⊔ g := rfl
@[simp, norm_cast] theorem coe_inf_boundedSubring (f g : boundedSubring X) :
    ((f ⊓ g : boundedSubring X) : BaireOneMap X) = (f : BaireOneMap X) ⊓ g := rfl
instance instDistribLatticeBoundedSubring : DistribLattice (boundedSubring X) :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instIsOrderedAddMonoidBoundedSubring : IsOrderedAddMonoid (boundedSubring X) where
  add_le_add_left _ _ hfg h := add_le_add_right (f := _) (g := _) hfg h
instance instZeroLEOneClassBoundedSubring : ZeroLEOneClass (boundedSubring X) :=
  ⟨zero_le_one (α := BaireOneMap X)⟩
instance instIsOrderedRingBoundedSubring : IsOrderedRing (boundedSubring X) :=
  Subring.toIsOrderedRing (boundedSubring X)
@[simp, norm_cast] theorem coe_abs_boundedSubring (f : boundedSubring X) :
    ((|f| : boundedSubring X) : BaireOneMap X) = |(f : BaireOneMap X)| := rfl

end Bounded

end BaireOneMap

end Papers.arxiv_1811_07606
