module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jochen Burghardt,
"Simple Laws about Nonprominent Properties of Binary Relations",
arXiv:1806.05036 (v2), https://arxiv.org/abs/1806.05036v2. Original paper
copyright (c) 2018 Jochen Burghardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Logic.Modal.Correspondence

/-!
# Definitions of Binary Relation Properties, Kinds, and Operations

This module formalizes the foundational definitions of Section 2 of Jochen Burghardt,
*Simple Laws about Nonprominent Properties of Binary Relations* (`arXiv:1806.05036v2`),
working directly on Mathlib's canonical homogeneous binary relation carrier `SetRel X X`
(`Set (X × X)`):

- Pointwise characterizations for the four relation properties already provided by
  `Mathlib.Basic.Rel` (`SetRel.IsRefl`, `SetRel.IsIrrefl`, `SetRel.IsSymm`, `SetRel.IsTrans`),
  alongside `SetRel.IsEuclidean` and `SetRel.IsSerial` from
  `PaperLib.Logic.Modal.Correspondence`.
- The remaining eighteen elementary binary relation properties, the incomparability relation
  `Incomp`, and the twenty-four converse (`SetRel.inv`) duality equivalences.
- The fifteen composite kinds of binary relations (equivalences, partial equivalences, tolerances,
  idempotent relations, trichotomous relations, non-strict and strict partial orders, semi-orders,
  preorders, weak orderings, and partial, total, injective, surjective, and bijective functions)
  together with bridges to Mathlib's unbundled relation classes and `Function.graph`.
- Relational operation bridges for subrelation induction (`SetRel.induce`), post-sets / equivalence
  classes (`SetRel.succ`), pre-sets (`SetRel.ball`), domains (`SetRel.dom`), and codomains
  (`SetRel.cod`), plus `ENat.card` cardinality utilities for finite-carrier threshold laws.

## Main declarations

- Elementary relation properties: `IsCorefl`, `IsLeftQuasiRefl`,
  `IsRightQuasiRefl`, `IsQuasiRefl`, `IsAsymm`, `IsAntisymm`,
  `IsSemiConnex`, `IsConnex`, `IsAntiTrans`, `IsQuasiTrans`,
  `IsLeftEuclidean`, `IsSemiOrd1`, `IsSemiOrd2`, `IsLeftSerial`,
  `IsDense`, `IsIncompTrans`, `IsLeftUnique`, `IsRightUnique`,
  `Incomp`.
- Converse (`SetRel.inv`) duality laws: `isRefl_inv`, `isIrrefl_inv`,
  `isCorefl_inv`, `isLeftQuasiRefl_inv`, `isRightQuasiRefl_inv`,
  `isQuasiRefl_inv`, `isSymm_inv`, `isAsymm_inv`, `isAntisymm_inv`,
  `isSemiConnex_inv`, `isConnex_inv`, `isTrans_inv`, `isAntiTrans_inv`,
  `isQuasiTrans_inv`, `isEuclidean_inv`, `isLeftEuclidean_inv`,
  `isSemiOrd1_inv`, `isSemiOrd2_inv`, `isSerial_inv`,
  `isLeftSerial_inv`, `isDense_inv`, `isIncompTrans_inv`,
  `isLeftUnique_inv`, `isRightUnique_inv`.
- Composite kinds of binary relations: `IsEquivalenceRel`, `IsPartialEquiv`,
  `IsTolerance`, `IsIdempotentRel`, `IsTrichotomousRel`,
  `IsNonStrictPartialOrder`, `IsStrictPartialOrder`, `IsSemiOrder`,
  `IsPreorderRel`, `IsWeakOrdering`, `IsPartialFunction`,
  `IsTotalFunction`, `IsInjectiveFunction`, `IsSurjectiveFunction`,
  `IsBijectiveFunction`.
- Operations and cardinality helpers: `succ_inv`, `ball_inv`,
  `natCast_le_enatCard_iff`, `two_le_enatCard_iff_nontrivial`,
  `not_enatCard_le_of_injective`, `finite_of_enatCard_le_natCast`.

## Source correspondence

- Section 2 (`\label{Definitions}`), Definition 1 (`\label{def}`):
  - `\label{def Refl}`: `SetRel.IsRefl`, `isRefl_iff`, `isRefl_inv`.
  - `\label{def Irrefl}`: `SetRel.IsIrrefl`, `isIrrefl_iff`, `isIrrefl_inv`.
  - `\label{def CoRefl}`: `IsCorefl`, `isCorefl_def`, `isCorefl_iff`,
    `isCorefl_inv`.
  - `\label{def LfQuasiRefl}`: `IsLeftQuasiRefl`, `isLeftQuasiRefl_def`,
    `isLeftQuasiRefl_iff`, `isLeftQuasiRefl_inv`.
  - `\label{def RgQuasiRefl}`: `IsRightQuasiRefl`, `isRightQuasiRefl_def`,
    `isRightQuasiRefl_iff`, `isRightQuasiRefl_inv`.
  - `\label{def QuasiRefl}`: `IsQuasiRefl`, `isQuasiRefl_def`,
    `isQuasiRefl_iff`, `isQuasiRefl_inv`.
  - `\label{def Sym}`: `SetRel.IsSymm`, `isSymm_iff`, `isSymm_inv`.
  - `\label{def ASym}`: `IsAsymm`, `isAsymm_def`, `isAsymm_iff`,
    `isAsymm_iff_stdAsymm`, `isAsymm_inv`.
  - `\label{def AntiSym}`: `IsAntisymm`, `isAntisymm_def`, `isAntisymm_iff`,
    `isAntisymm_iff_eq`, `isAntisymm_iff_stdAntisymm`, `isAntisymm_inv`.
  - `\label{def SemiConnex}`: `IsSemiConnex`, `isSemiConnex_def`,
    `isSemiConnex_iff`, `isSemiConnex_iff_stdTrichotomous`,
    `isSemiConnex_inv`.
  - `\label{def Connex}`: `IsConnex`, `isConnex_def`, `isConnex_iff`,
    `isConnex_iff_stdTotal`, `isConnex_inv`.
  - `\label{def Trans}`: `SetRel.IsTrans`, `isTrans_iff`, `isTrans_inv`.
  - `\label{def AntiTrans}`: `IsAntiTrans`, `isAntiTrans_def`,
    `isAntiTrans_iff`, `isAntiTrans_inv`.
  - `\label{def QuasiTrans}`: `IsQuasiTrans`, `isQuasiTrans_def`,
    `isQuasiTrans_iff`, `isQuasiTrans_inv`.
  - `\label{def RgEucl}`: `SetRel.IsEuclidean`, `isEuclidean_inv`.
  - `\label{def LfEucl}`: `IsLeftEuclidean`, `isLeftEuclidean_def`,
    `isLeftEuclidean_iff`, `isLeftEuclidean_inv`.
  - `\label{def SemiOrd1}`: `IsSemiOrd1`, `isSemiOrd1_def`, `isSemiOrd1_iff`,
    `isSemiOrd1_iff_incomp`, `isSemiOrd1_inv`.
  - `\label{def SemiOrd2}`: `IsSemiOrd2`, `isSemiOrd2_def`, `isSemiOrd2_iff`,
    `isSemiOrd2_iff_not_incomp`, `isSemiOrd2_inv`.
  - `\label{def RgSerial}`: `SetRel.IsSerial`, `isSerial_inv`.
  - `\label{def LfSerial}`: `IsLeftSerial`, `isLeftSerial_def`,
    `isLeftSerial_iff`, `isLeftSerial_inv`.
  - `\label{def Dense}`: `IsDense`, `isDense_def`, `isDense_iff`,
    `isDense_iff_exists`, `isDense_inv`.
  - `\label{def IncTrans}`: `IsIncompTrans`, `isIncompTrans_def`,
    `isIncompTrans_iff`, `isIncompTrans_iff_incomp`, `isIncompTrans_inv`.
  - `\label{def LfUnique}`: `IsLeftUnique`, `isLeftUnique_def`,
    `isLeftUnique_iff`, `isLeftUnique_inv`.
  - `\label{def RgUnique}`: `IsRightUnique`, `isRightUnique_def`,
    `isRightUnique_iff`, `isRightUnique_inv`.
  - Incomparability: `Incomp`, `incomp_def`, `incomp_iff`,
    `Incomp.symm`, `incomp_comm`, `incomp_inv`.
- Section 2, Definition 2 (`\label{Kinds of binary relations}`, `\label{semi-order}`):
  `IsEquivalenceRel`, `isEquivalenceRel_def`, `isEquivalenceRel_iff`,
  `isEquivalenceRel_iff_isEquiv`, `IsPartialEquiv`, `isPartialEquiv_def`,
  `isPartialEquiv_iff`, `IsTolerance`, `isTolerance_def`,
  `isTolerance_iff`, `IsIdempotentRel`, `isIdempotentRel_def`,
  `isIdempotentRel_iff`, `isIdempotentRel_iff_comp_eq_self`,
  `IsTrichotomousRel`, `isTrichotomousRel_def`, `isTrichotomousRel_iff`,
  `IsNonStrictPartialOrder`, `isNonStrictPartialOrder_def`,
  `isNonStrictPartialOrder_iff`, `isNonStrictPartialOrder_iff_isPartialOrder`,
  `IsStrictPartialOrder`, `isStrictPartialOrder_def`,
  `isStrictPartialOrder_iff`, `isStrictPartialOrder_iff_isStrictOrder`,
  `IsSemiOrder`, `isSemiOrder_def`, `isSemiOrder_iff`,
  `IsPreorderRel`, `isPreorderRel_def`, `isPreorderRel_iff`,
  `isPreorderRel_iff_isPreorder`, `IsWeakOrdering`, `isWeakOrdering_def`,
  `isWeakOrdering_iff`, `isWeakOrdering_iff_isStrictWeakOrder`,
  `IsPartialFunction`, `isPartialFunction_def`, `isPartialFunction_iff`,
  `IsTotalFunction`, `isTotalFunction_def`, `isTotalFunction_iff`,
  `isTotalFunction_iff_existsUnique`, `isTotalFunction_iff_exists_graph`,
  `IsInjectiveFunction`, `isInjectiveFunction_def`, `isInjectiveFunction_iff`,
  `isInjectiveFunction_iff_exists_graph`, `IsSurjectiveFunction`,
  `isSurjectiveFunction_def`, `isSurjectiveFunction_iff`,
  `isSurjectiveFunction_iff_exists_graph`, `IsBijectiveFunction`,
  `isBijectiveFunction_def`, `isBijectiveFunction_iff`,
  `isBijectiveFunction_iff_exists_graph`.
- Section 2, Definition 3 (Operations on relations) and cardinality utilities:
  `induce_inv`, `induce_empty`, `induce_univ`, `succ_inv`,
  `ball_inv`, `succ_eq_ball_of_isSymm`, `mem_dom_iff_succ_nonempty`,
  `mem_cod_iff_ball_nonempty`, `isSerial_iff_dom_eq_univ`,
  `isLeftSerial_iff_cod_eq_univ`, `natCast_le_enatCard_iff`,
  `two_le_enatCard_iff_nontrivial`, `not_enatCard_le_of_injective`,
  `finite_of_enatCard_le_natCast`.
-/

@[expose] public section

namespace Papers.arxiv_1806_05036

open SetRel

section RelationProperties

variable {X : Type*}

/-! ### Pointwise characterizations for `Mathlib.Basic.Rel` properties -/

/-- A homogeneous binary relation `R : SetRel X X` is reflexive if and only if `(x, x) ∈ R` for
every `x : X`. -/
@[scoped simp] theorem isRefl_iff {R : SetRel X X} : R.IsRefl ↔ ∀ x : X, (x, x) ∈ R :=
  ⟨fun h x ↦ h.refl x, fun h ↦ ⟨h⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is irreflexive if and only if `(x, x) ∉ R` for
every `x : X`. -/
@[scoped simp] theorem isIrrefl_iff {R : SetRel X X} : R.IsIrrefl ↔ ∀ x : X, (x, x) ∉ R :=
  ⟨fun h x ↦ h.irrefl x, fun h ↦ ⟨h⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is symmetric if and only if `(x, y) ∈ R` implies
`(y, x) ∈ R` for all `x, y : X`. -/
@[scoped simp] theorem isSymm_iff {R : SetRel X X} :
    R.IsSymm ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R :=
  ⟨fun h _ _ hxy ↦ h.symm _ _ hxy, fun h ↦ ⟨fun _ _ hxy ↦ h hxy⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is transitive if and only if `(x, y) ∈ R` and
`(y, z) ∈ R` imply `(x, z) ∈ R` for all `x, y, z : X`. -/
@[scoped simp] theorem isTrans_iff {R : SetRel X X} :
    R.IsTrans ↔ ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R :=
  ⟨fun h _ _ _ hxy hyz ↦ h.trans _ _ _ hxy hyz, fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h hxy hyz⟩⟩

/-! ### Elementary binary relation properties -/

/-- A homogeneous binary relation `R : SetRel X X` is *co-reflexive* if `(x, y) ∈ R` implies
`x = y` for all `x, y : X`. -/
def IsCorefl (R : SetRel X X) : Prop := ∀ ⦃x y : X⦄, (x, y) ∈ R → x = y

/-- Definitional expansion of `IsCorefl`. -/
lemma isCorefl_def (R : SetRel X X) : IsCorefl R = ∀ ⦃x y : X⦄, (x, y) ∈ R → x = y := rfl

/-- Unfolding characterization of `IsCorefl`. -/
@[scoped simp, grind =] theorem isCorefl_iff {R : SetRel X X} :
    IsCorefl R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → x = y := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *left quasi-reflexive* if `(x, y) ∈ R`
implies `(x, x) ∈ R` for all `x, y : X`. -/
def IsLeftQuasiRefl (R : SetRel X X) : Prop := ∀ ⦃x y : X⦄, (x, y) ∈ R → (x, x) ∈ R

/-- Definitional expansion of `IsLeftQuasiRefl`. -/
lemma isLeftQuasiRefl_def (R : SetRel X X) :
    IsLeftQuasiRefl R = ∀ ⦃x y : X⦄, (x, y) ∈ R → (x, x) ∈ R := rfl

/-- Unfolding characterization of `IsLeftQuasiRefl`. -/
@[scoped simp, grind =] theorem isLeftQuasiRefl_iff {R : SetRel X X} :
    IsLeftQuasiRefl R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → (x, x) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *right quasi-reflexive* if `(x, y) ∈ R`
implies `(y, y) ∈ R` for all `x, y : X`. -/
def IsRightQuasiRefl (R : SetRel X X) : Prop := ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, y) ∈ R

/-- Definitional expansion of `IsRightQuasiRefl`. -/
lemma isRightQuasiRefl_def (R : SetRel X X) :
    IsRightQuasiRefl R = ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, y) ∈ R := rfl

/-- Unfolding characterization of `IsRightQuasiRefl`. -/
@[scoped simp, grind =] theorem isRightQuasiRefl_iff {R : SetRel X X} :
    IsRightQuasiRefl R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, y) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *quasi-reflexive* if it is both left
quasi-reflexive and right quasi-reflexive. -/
def IsQuasiRefl (R : SetRel X X) : Prop := IsLeftQuasiRefl R ∧ IsRightQuasiRefl R

/-- Definitional expansion of `IsQuasiRefl`. -/
lemma isQuasiRefl_def (R : SetRel X X) :
    IsQuasiRefl R = (IsLeftQuasiRefl R ∧ IsRightQuasiRefl R) := rfl

/-- Unfolding characterization of `IsQuasiRefl`. -/
@[scoped simp, grind =] theorem isQuasiRefl_iff {R : SetRel X X} :
    IsQuasiRefl R ↔ IsLeftQuasiRefl R ∧ IsRightQuasiRefl R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *asymmetric* if `(x, y) ∈ R` implies
`(y, x) ∉ R` for all `x, y : X`. -/
def IsAsymm (R : SetRel X X) : Prop := ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∉ R

/-- Definitional expansion of `IsAsymm`. -/
lemma isAsymm_def (R : SetRel X X) : IsAsymm R = ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∉ R := rfl

/-- Unfolding characterization of `IsAsymm`. -/
@[scoped simp, grind =] theorem isAsymm_iff {R : SetRel X X} :
    IsAsymm R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∉ R := Iff.rfl

/-- `IsAsymm` agrees with `Std.Asymm` on `(· ~[R] ·)`. -/
theorem isAsymm_iff_stdAsymm {R : SetRel X X} : IsAsymm R ↔ Std.Asymm (· ~[R] ·) :=
  ⟨fun h ↦ ⟨fun _ _ hxy ↦ h hxy⟩, fun h _ _ hxy ↦ h.asymm _ _ hxy⟩

/-- A homogeneous binary relation `R : SetRel X X` is *anti-symmetric* if `(x, y) ∈ R` and
`x ≠ y` imply `(y, x) ∉ R` for all `x, y : X`. -/
def IsAntisymm (R : SetRel X X) : Prop := ∀ ⦃x y : X⦄, (x, y) ∈ R → x ≠ y → (y, x) ∉ R

/-- Definitional expansion of `IsAntisymm`. -/
lemma isAntisymm_def (R : SetRel X X) :
    IsAntisymm R = ∀ ⦃x y : X⦄, (x, y) ∈ R → x ≠ y → (y, x) ∉ R := rfl

/-- Unfolding characterization of `IsAntisymm`. -/
@[scoped simp, grind =] theorem isAntisymm_iff {R : SetRel X X} :
    IsAntisymm R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → x ≠ y → (y, x) ∉ R := Iff.rfl

/-- Contrapositive equality form of `IsAntisymm`: `(x, y) ∈ R` and `(y, x) ∈ R` imply
`x = y`. -/
theorem isAntisymm_iff_eq {R : SetRel X X} :
    IsAntisymm R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R → x = y :=
  ⟨fun h _ _ hxy hyx ↦ by_contra fun hne ↦ h hxy hne hyx,
    fun h _ _ hxy hne hyx ↦ hne (h hxy hyx)⟩

/-- `IsAntisymm` agrees with `Std.Antisymm` on `(· ~[R] ·)`. -/
theorem isAntisymm_iff_stdAntisymm {R : SetRel X X} : IsAntisymm R ↔ Std.Antisymm (· ~[R] ·) :=
  isAntisymm_iff_eq.trans ⟨fun h ↦ ⟨fun _ _ hxy hyx ↦ h hxy hyx⟩,
    fun h _ _ hxy hyx ↦ h.antisymm _ _ hxy hyx⟩

/-- A homogeneous binary relation `R : SetRel X X` is *semi-connex* if `(x, y) ∈ R ∨ (y, x) ∈ R ∨
x = y` holds for all `x, y : X`. -/
def IsSemiConnex (R : SetRel X X) : Prop := ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y

/-- Definitional expansion of `IsSemiConnex`. -/
lemma isSemiConnex_def (R : SetRel X X) :
    IsSemiConnex R = ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y := rfl

/-- Unfolding characterization of `IsSemiConnex`. -/
@[scoped simp, grind =] theorem isSemiConnex_iff {R : SetRel X X} :
    IsSemiConnex R ↔ ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R ∨ x = y := Iff.rfl

/-- `IsSemiConnex` agrees with `Std.Trichotomous` on `(· ~[R] ·)`. -/
theorem isSemiConnex_iff_stdTrichotomous {R : SetRel X X} :
    IsSemiConnex R ↔ Std.Trichotomous (· ~[R] ·) :=
  ⟨fun h ↦ ⟨fun x y hnxy hnyx ↦ ((h x y).resolve_left hnxy).resolve_left hnyx⟩,
    fun _ x y ↦ match trichotomous_of (· ~[R] ·) x y with
      | .inl hxy => .inl hxy
      | .inr (.inl heq) => .inr (.inr heq)
      | .inr (.inr hyx) => .inr (.inl hyx)⟩

/-- A homogeneous binary relation `R : SetRel X X` is *connex* if `(x, y) ∈ R ∨ (y, x) ∈ R` holds
for all `x, y : X`. -/
def IsConnex (R : SetRel X X) : Prop := ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R

/-- Definitional expansion of `IsConnex`. -/
lemma isConnex_def (R : SetRel X X) : IsConnex R = ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R := rfl

/-- Unfolding characterization of `IsConnex`. -/
@[scoped simp, grind =] theorem isConnex_iff {R : SetRel X X} :
    IsConnex R ↔ ∀ x y : X, (x, y) ∈ R ∨ (y, x) ∈ R := Iff.rfl

/-- `IsConnex` agrees with `Std.Total` on `(· ~[R] ·)`. -/
theorem isConnex_iff_stdTotal {R : SetRel X X} : IsConnex R ↔ Std.Total (· ~[R] ·) :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.total⟩

/-- A homogeneous binary relation `R : SetRel X X` is *anti-transitive* if `(x, y) ∈ R` and
`(y, z) ∈ R` imply `(x, z) ∉ R` for all `x, y, z : X`. -/
def IsAntiTrans (R : SetRel X X) : Prop := ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R

/-- Definitional expansion of `IsAntiTrans`. -/
lemma isAntiTrans_def (R : SetRel X X) :
    IsAntiTrans R = ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R := rfl

/-- Unfolding characterization of `IsAntiTrans`. -/
@[scoped simp, grind =] theorem isAntiTrans_iff {R : SetRel X X} :
    IsAntiTrans R ↔ ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *quasi-transitive* if strict preference steps
`(x, y) ∈ R ∧ (y, x) ∉ R` and `(y, z) ∈ R ∧ (z, y) ∉ R` imply `(x, z) ∈ R ∧ (z, x) ∉ R` for all
`x, y, z : X`. -/
def IsQuasiTrans (R : SetRel X X) : Prop :=
  ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, x) ∉ R → (y, z) ∈ R → (z, y) ∉ R → (x, z) ∈ R ∧ (z, x) ∉ R

/-- Definitional expansion of `IsQuasiTrans`. -/
lemma isQuasiTrans_def (R : SetRel X X) :
    IsQuasiTrans R = ∀ ⦃x y z : X⦄,
      (x, y) ∈ R → (y, x) ∉ R → (y, z) ∈ R → (z, y) ∉ R → (x, z) ∈ R ∧ (z, x) ∉ R := rfl

/-- Unfolding characterization of `IsQuasiTrans`. -/
@[scoped simp, grind =] theorem isQuasiTrans_iff {R : SetRel X X} :
    IsQuasiTrans R ↔ ∀ ⦃x y z : X⦄,
      (x, y) ∈ R → (y, x) ∉ R → (y, z) ∈ R → (z, y) ∉ R → (x, z) ∈ R ∧ (z, x) ∉ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *left Euclidean* if `(y, x) ∈ R` and
`(z, x) ∈ R` imply `(y, z) ∈ R` for all `x, y, z : X`. -/
def IsLeftEuclidean (R : SetRel X X) : Prop :=
  ∀ ⦃x y z : X⦄, (y, x) ∈ R → (z, x) ∈ R → (y, z) ∈ R

/-- Definitional expansion of `IsLeftEuclidean`. -/
lemma isLeftEuclidean_def (R : SetRel X X) :
    IsLeftEuclidean R = ∀ ⦃x y z : X⦄, (y, x) ∈ R → (z, x) ∈ R → (y, z) ∈ R := rfl

/-- Unfolding characterization of `IsLeftEuclidean`. -/
@[scoped simp, grind =] theorem isLeftEuclidean_iff {R : SetRel X X} :
    IsLeftEuclidean R ↔ ∀ ⦃x y z : X⦄, (y, x) ∈ R → (z, x) ∈ R → (y, z) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` satisfies the *first semi-order property* if
`(w, x) ∈ R`, `(x, y) ∉ R`, `(y, x) ∉ R`, and `(y, z) ∈ R` imply `(w, z) ∈ R` for all
`w, x, y, z : X`. -/
def IsSemiOrd1 (R : SetRel X X) : Prop :=
  ∀ ⦃w x y z : X⦄, (w, x) ∈ R → (x, y) ∉ R → (y, x) ∉ R → (y, z) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsSemiOrd1`. -/
lemma isSemiOrd1_def (R : SetRel X X) :
    IsSemiOrd1 R = ∀ ⦃w x y z : X⦄,
      (w, x) ∈ R → (x, y) ∉ R → (y, x) ∉ R → (y, z) ∈ R → (w, z) ∈ R := rfl

/-- Unfolding characterization of `IsSemiOrd1`. -/
@[scoped simp, grind =] theorem isSemiOrd1_iff {R : SetRel X X} :
    IsSemiOrd1 R ↔ ∀ ⦃w x y z : X⦄,
      (w, x) ∈ R → (x, y) ∉ R → (y, x) ∉ R → (y, z) ∈ R → (w, z) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` satisfies the *second semi-order property* if
`(x, y) ∈ R` and `(y, z) ∈ R` imply `(w, x) ∈ R ∨ (x, w) ∈ R ∨ (w, y) ∈ R ∨ (y, w) ∈ R ∨
(w, z) ∈ R ∨ (z, w) ∈ R` for all `w, x, y, z : X`. -/
def IsSemiOrd2 (R : SetRel X X) : Prop :=
  ∀ ⦃w x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R →
    (w, x) ∈ R ∨ (x, w) ∈ R ∨ (w, y) ∈ R ∨ (y, w) ∈ R ∨ (w, z) ∈ R ∨ (z, w) ∈ R

/-- Definitional expansion of `IsSemiOrd2`. -/
lemma isSemiOrd2_def (R : SetRel X X) :
    IsSemiOrd2 R = ∀ ⦃w x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R →
      (w, x) ∈ R ∨ (x, w) ∈ R ∨ (w, y) ∈ R ∨ (y, w) ∈ R ∨ (w, z) ∈ R ∨ (z, w) ∈ R := rfl

/-- Unfolding characterization of `IsSemiOrd2`. -/
@[scoped simp, grind =] theorem isSemiOrd2_iff {R : SetRel X X} :
    IsSemiOrd2 R ↔ ∀ ⦃w x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R →
      (w, x) ∈ R ∨ (x, w) ∈ R ∨ (w, y) ∈ R ∨ (y, w) ∈ R ∨ (w, z) ∈ R ∨ (z, w) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *left serial* if for every `y : X` there
exists `x : X` with `(x, y) ∈ R`. -/
def IsLeftSerial (R : SetRel X X) : Prop := ∀ y : X, ∃ x : X, (x, y) ∈ R

/-- Definitional expansion of `IsLeftSerial`. -/
lemma isLeftSerial_def (R : SetRel X X) : IsLeftSerial R = ∀ y : X, ∃ x : X, (x, y) ∈ R := rfl

/-- Unfolding characterization of `IsLeftSerial`. -/
@[scoped simp, grind =] theorem isLeftSerial_iff {R : SetRel X X} :
    IsLeftSerial R ↔ ∀ y : X, ∃ x : X, (x, y) ∈ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *dense* if for all `x, z : X` there exists
`y : X` such that `(x, z) ∈ R → (x, y) ∈ R ∧ (y, z) ∈ R`. -/
def IsDense (R : SetRel X X) : Prop :=
  ∀ x z : X, ∃ y : X, (x, z) ∈ R → (x, y) ∈ R ∧ (y, z) ∈ R

/-- Definitional expansion of `IsDense`. -/
lemma isDense_def (R : SetRel X X) :
    IsDense R = ∀ x z : X, ∃ y : X, (x, z) ∈ R → (x, y) ∈ R ∧ (y, z) ∈ R := rfl

/-- Unfolding characterization of `IsDense`. -/
@[scoped simp, grind =] theorem isDense_iff {R : SetRel X X} :
    IsDense R ↔ ∀ x z : X, ∃ y : X, (x, z) ∈ R → (x, y) ∈ R ∧ (y, z) ∈ R := Iff.rfl

/-- Guarded existential characterization of `IsDense`: `(x, z) ∈ R` implies the existence of
an intermediate element `y : X` with `(x, y) ∈ R ∧ (y, z) ∈ R`. -/
theorem isDense_iff_exists {R : SetRel X X} :
    IsDense R ↔ ∀ ⦃x z : X⦄, (x, z) ∈ R → ∃ y : X, (x, y) ∈ R ∧ (y, z) ∈ R := by
  refine ⟨fun h x z hxz ↦ ?_, fun h x z ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h x z
    exact ⟨y, hy hxz⟩
  · classical
    by_cases hxz : (x, z) ∈ R
    · obtain ⟨y, hy⟩ := h hxz
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x, fun h' ↦ absurd h' hxz⟩

/-- A homogeneous binary relation `R : SetRel X X` is *incomparability-transitive* if `(x, y) ∉ R`,
`(y, x) ∉ R`, `(y, z) ∉ R`, and `(z, y) ∉ R` imply `(x, z) ∉ R ∧ (z, x) ∉ R` for all `x, y, z : X`.
-/
def IsIncompTrans (R : SetRel X X) : Prop :=
  ∀ ⦃x y z : X⦄, (x, y) ∉ R → (y, x) ∉ R → (y, z) ∉ R → (z, y) ∉ R → (x, z) ∉ R ∧ (z, x) ∉ R

/-- Definitional expansion of `IsIncompTrans`. -/
lemma isIncompTrans_def (R : SetRel X X) :
    IsIncompTrans R = ∀ ⦃x y z : X⦄,
      (x, y) ∉ R → (y, x) ∉ R → (y, z) ∉ R → (z, y) ∉ R → (x, z) ∉ R ∧ (z, x) ∉ R := rfl

/-- Unfolding characterization of `IsIncompTrans`. -/
@[scoped simp, grind =] theorem isIncompTrans_iff {R : SetRel X X} :
    IsIncompTrans R ↔ ∀ ⦃x y z : X⦄,
      (x, y) ∉ R → (y, x) ∉ R → (y, z) ∉ R → (z, y) ∉ R → (x, z) ∉ R ∧ (z, x) ∉ R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *left unique* if `(x₁, y) ∈ R` and
`(x₂, y) ∈ R` imply `x₁ = x₂` for all `x₁, x₂, y : X`. -/
def IsLeftUnique (R : SetRel X X) : Prop :=
  ∀ ⦃x₁ x₂ y : X⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂

/-- Definitional expansion of `IsLeftUnique`. -/
lemma isLeftUnique_def (R : SetRel X X) :
    IsLeftUnique R = ∀ ⦃x₁ x₂ y : X⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂ := rfl

/-- Unfolding characterization of `IsLeftUnique`. -/
@[scoped simp, grind =] theorem isLeftUnique_iff {R : SetRel X X} :
    IsLeftUnique R ↔ ∀ ⦃x₁ x₂ y : X⦄, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂ := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *right unique* if `(x, y₁) ∈ R` and
`(x, y₂) ∈ R` imply `y₁ = y₂` for all `x, y₁, y₂ : X`. -/
def IsRightUnique (R : SetRel X X) : Prop :=
  ∀ ⦃x y₁ y₂ : X⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂

/-- Definitional expansion of `IsRightUnique`. -/
lemma isRightUnique_def (R : SetRel X X) :
    IsRightUnique R = ∀ ⦃x y₁ y₂ : X⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂ := rfl

/-- Unfolding characterization of `IsRightUnique`. -/
@[scoped simp, grind =] theorem isRightUnique_iff {R : SetRel X X} :
    IsRightUnique R ↔ ∀ ⦃x y₁ y₂ : X⦄, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂ := Iff.rfl

/-! ### Incomparability -/

/-- Two elements `x, y : X` are *incomparable* with respect to `R : SetRel X X` if neither
`(x, y) ∈ R` nor `(y, x) ∈ R` holds. -/
def Incomp (R : SetRel X X) (x y : X) : Prop := (x, y) ∉ R ∧ (y, x) ∉ R

/-- Definitional expansion of `Incomp`. -/
lemma incomp_def (R : SetRel X X) (x y : X) : Incomp R x y = ((x, y) ∉ R ∧ (y, x) ∉ R) := rfl

/-- Unfolding characterization of `Incomp`. -/
@[scoped simp, grind =] theorem incomp_iff {R : SetRel X X} {x y : X} :
    Incomp R x y ↔ (x, y) ∉ R ∧ (y, x) ∉ R := Iff.rfl

/-- Incomparability with respect to `R` is symmetric. -/
theorem Incomp.symm {R : SetRel X X} {x y : X} (h : Incomp R x y) : Incomp R y x :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Incomp`. -/
theorem incomp_comm {R : SetRel X X} {x y : X} : Incomp R x y ↔ Incomp R y x :=
  ⟨Incomp.symm, Incomp.symm⟩

/-- Incomparability with respect to the converse relation `R.inv` coincides with incomparability
with respect to `R`. -/
@[scoped simp high] theorem incomp_inv {R : SetRel X X} {x y : X} :
    Incomp R.inv x y ↔ Incomp R x y :=
  and_comm

/-- Characterization of `IsSemiOrd1` in terms of `Incomp`. -/
theorem isSemiOrd1_iff_incomp {R : SetRel X X} :
    IsSemiOrd1 R ↔ ∀ ⦃w x y z : X⦄, (w, x) ∈ R → Incomp R x y → (y, z) ∈ R → (w, z) ∈ R :=
  ⟨fun h _ _ _ _ hwx ⟨hxy, hyx⟩ hyz ↦ h hwx hxy hyx hyz,
    fun h _ _ _ _ hwx hxy hyx hyz ↦ h hwx ⟨hxy, hyx⟩ hyz⟩

/-- Characterization of `IsIncompTrans` as transitivity of `Incomp`. -/
theorem isIncompTrans_iff_incomp {R : SetRel X X} :
    IsIncompTrans R ↔ ∀ ⦃x y z : X⦄, Incomp R x y → Incomp R y z → Incomp R x z :=
  ⟨fun h _ _ _ ⟨hxy, hyx⟩ ⟨hyz, hzy⟩ ↦ h hxy hyx hyz hzy,
    fun h _ _ _ hxy hyx hyz hzy ↦ h ⟨hxy, hyx⟩ ⟨hyz, hzy⟩⟩

/-- Characterization of `IsSemiOrd2` via negated `Incomp`: no element `w` is
simultaneously `R`-incomparable with all three points of a two-step `R`-chain `x, y, z`. -/
theorem isSemiOrd2_iff_not_incomp {R : SetRel X X} :
    IsSemiOrd2 R ↔ ∀ ⦃w x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R →
      ¬ Incomp R w x ∨ ¬ Incomp R w y ∨ ¬ Incomp R w z := by
  classical
  simp only [isSemiOrd2_iff, incomp_iff, not_and_or, not_not, or_assoc]

/-! ### Converse (`SetRel.inv`) duality laws -/

/-- The converse `R.inv` is reflexive if and only if `R` is reflexive. -/
@[scoped simp high] theorem isRefl_inv {R : SetRel X X} : R.inv.IsRefl ↔ R.IsRefl :=
  ⟨fun h ↦ ⟨fun x ↦ h.refl x⟩, fun h ↦ ⟨fun x ↦ h.refl x⟩⟩

/-- The converse `R.inv` is irreflexive if and only if `R` is irreflexive. -/
@[scoped simp high] theorem isIrrefl_inv {R : SetRel X X} : R.inv.IsIrrefl ↔ R.IsIrrefl :=
  ⟨fun h ↦ ⟨fun x ↦ h.irrefl x⟩, fun h ↦ ⟨fun x ↦ h.irrefl x⟩⟩

/-- The converse `R.inv` is co-reflexive if and only if `R` is co-reflexive. -/
@[scoped simp high] theorem isCorefl_inv {R : SetRel X X} : IsCorefl R.inv ↔ IsCorefl R :=
  ⟨fun h _ _ hxy ↦ (h hxy).symm, fun h _ _ hxy ↦ (h hxy).symm⟩

/-- The converse `R.inv` is left quasi-reflexive if and only if `R` is right quasi-reflexive. -/
@[scoped simp high] theorem isLeftQuasiRefl_inv {R : SetRel X X} :
    IsLeftQuasiRefl R.inv ↔ IsRightQuasiRefl R :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h hxy⟩

/-- The converse `R.inv` is right quasi-reflexive if and only if `R` is left quasi-reflexive. -/
@[scoped simp high] theorem isRightQuasiRefl_inv {R : SetRel X X} :
    IsRightQuasiRefl R.inv ↔ IsLeftQuasiRefl R :=
  ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h hxy⟩

/-- The converse `R.inv` is quasi-reflexive if and only if `R` is quasi-reflexive. -/
@[scoped simp high] theorem isQuasiRefl_inv {R : SetRel X X} : IsQuasiRefl R.inv ↔ IsQuasiRefl R :=
  ⟨fun ⟨hl, hr⟩ ↦ ⟨isRightQuasiRefl_inv.mp hr, isLeftQuasiRefl_inv.mp hl⟩,
    fun ⟨hl, hr⟩ ↦ ⟨isLeftQuasiRefl_inv.mpr hr, isRightQuasiRefl_inv.mpr hl⟩⟩

/-- The converse `R.inv` is symmetric if and only if `R` is symmetric. -/
@[scoped simp high] theorem isSymm_inv {R : SetRel X X} : R.inv.IsSymm ↔ R.IsSymm :=
  ⟨fun h ↦ ⟨fun _ _ hxy ↦ h.symm _ _ hxy⟩, fun h ↦ ⟨fun _ _ hxy ↦ h.symm _ _ hxy⟩⟩

/-- The converse `R.inv` is asymmetric if and only if `R` is asymmetric. -/
@[scoped simp high] theorem isAsymm_inv {R : SetRel X X} : IsAsymm R.inv ↔ IsAsymm R :=
  ⟨fun h _ _ hxy hyx ↦ h hyx hxy, fun h _ _ hxy hyx ↦ h hyx hxy⟩

/-- The converse `R.inv` is anti-symmetric if and only if `R` is anti-symmetric. -/
@[scoped simp high] theorem isAntisymm_inv {R : SetRel X X} : IsAntisymm R.inv ↔ IsAntisymm R :=
  ⟨fun h _ _ hxy hne hyx ↦ h hyx hne hxy, fun h _ _ hxy hne hyx ↦ h hyx hne hxy⟩

/-- The converse `R.inv` is semi-connex if and only if `R` is semi-connex. -/
@[scoped simp high] theorem isSemiConnex_inv {R : SetRel X X} :
    IsSemiConnex R.inv ↔ IsSemiConnex R :=
  ⟨fun h x y ↦ (h y x).imp id (Or.imp id Eq.symm),
    fun h x y ↦ (h y x).imp id (Or.imp id Eq.symm)⟩

/-- The converse `R.inv` is connex if and only if `R` is connex. -/
@[scoped simp high] theorem isConnex_inv {R : SetRel X X} : IsConnex R.inv ↔ IsConnex R :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- The converse `R.inv` is transitive if and only if `R` is transitive. -/
@[scoped simp high] theorem isTrans_inv {R : SetRel X X} : R.inv.IsTrans ↔ R.IsTrans :=
  ⟨fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h.trans _ _ _ hyz hxy⟩,
    fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h.trans _ _ _ hyz hxy⟩⟩

/-- The converse `R.inv` is anti-transitive if and only if `R` is anti-transitive. -/
@[scoped simp high] theorem isAntiTrans_inv {R : SetRel X X} : IsAntiTrans R.inv ↔ IsAntiTrans R :=
  ⟨fun h _ _ _ hxy hyz ↦ h hyz hxy, fun h _ _ _ hxy hyz ↦ h hyz hxy⟩

/-- The converse `R.inv` is quasi-transitive if and only if `R` is quasi-transitive. -/
@[scoped simp high] theorem isQuasiTrans_inv {R : SetRel X X} :
    IsQuasiTrans R.inv ↔ IsQuasiTrans R :=
  ⟨fun h _ _ _ hxy hyx hyz hzy ↦ h hyz hzy hxy hyx,
    fun h _ _ _ hxy hyx hyz hzy ↦ h hyz hzy hxy hyx⟩

/-- The converse `R.inv` is right Euclidean if and only if `R` is left Euclidean. -/
@[scoped simp high] theorem isEuclidean_inv {R : SetRel X X} :
    R.inv.IsEuclidean ↔ IsLeftEuclidean R :=
  ⟨fun h _ _ _ hyx hzx ↦ isEuclidean_iff.mp h hzx hyx,
    fun h ↦ isEuclidean_iff.mpr fun _ _ _ hwv hwu ↦ h hwu hwv⟩

/-- The converse `R.inv` is left Euclidean if and only if `R` is right Euclidean. -/
@[scoped simp high] theorem isLeftEuclidean_inv {R : SetRel X X} :
    IsLeftEuclidean R.inv ↔ R.IsEuclidean :=
  ⟨fun h ↦ isEuclidean_iff.mpr fun _ _ _ hwv hwu ↦ h hwu hwv,
    fun h _ _ _ hyx hzx ↦ isEuclidean_iff.mp h hzx hyx⟩

/-- The converse `R.inv` satisfies the first semi-order property if and only if `R` does. -/
@[scoped simp high] theorem isSemiOrd1_inv {R : SetRel X X} : IsSemiOrd1 R.inv ↔ IsSemiOrd1 R :=
  ⟨fun h _ _ _ _ hwx hxy hyx hyz ↦ h hyz hxy hyx hwx,
    fun h _ _ _ _ hwx hxy hyx hyz ↦ h hyz hxy hyx hwx⟩

/-- The converse `R.inv` satisfies the second semi-order property if and only if `R` does. -/
@[scoped simp high] theorem isSemiOrd2_inv {R : SetRel X X} : IsSemiOrd2 R.inv ↔ IsSemiOrd2 R := by
  rw [isSemiOrd2_iff_not_incomp, isSemiOrd2_iff_not_incomp]
  simp only [incomp_inv]
  exact ⟨fun h w x y z hxy hyz ↦ by
      rcases h (w := w) hyz hxy with h₁ | h₂ | h₃
      · exact .inr (.inr h₁)
      · exact .inr (.inl h₂)
      · exact .inl h₃,
    fun h w x y z hxy hyz ↦ by
      rcases h (w := w) hyz hxy with h₁ | h₂ | h₃
      · exact .inr (.inr h₁)
      · exact .inr (.inl h₂)
      · exact .inl h₃⟩

/-- The converse `R.inv` is right serial if and only if `R` is left serial. -/
@[scoped simp high] theorem isSerial_inv {R : SetRel X X} :
    R.inv.IsSerial ↔ IsLeftSerial R := Iff.rfl

/-- The converse `R.inv` is left serial if and only if `R` is right serial. -/
@[scoped simp high] theorem isLeftSerial_inv {R : SetRel X X} :
    IsLeftSerial R.inv ↔ R.IsSerial := Iff.rfl

/-- The converse `R.inv` is dense if and only if `R` is dense. -/
@[scoped simp high] theorem isDense_inv {R : SetRel X X} : IsDense R.inv ↔ IsDense R :=
  ⟨fun h x z ↦ let ⟨y, hy⟩ := h z x; ⟨y, fun hxz ↦ (hy hxz).symm⟩,
    fun h x z ↦ let ⟨y, hy⟩ := h z x; ⟨y, fun hxz ↦ (hy hxz).symm⟩⟩

/-- The converse `R.inv` is incomparability-transitive if and only if `R` is
incomparability-transitive. -/
@[scoped simp high] theorem isIncompTrans_inv {R : SetRel X X} :
    IsIncompTrans R.inv ↔ IsIncompTrans R := by
  simp only [isIncompTrans_iff_incomp, incomp_inv]

/-- The converse `R.inv` is left unique if and only if `R` is right unique. -/
@[scoped simp high] theorem isLeftUnique_inv {R : SetRel X X} :
    IsLeftUnique R.inv ↔ IsRightUnique R :=
  ⟨fun h _ _ _ hy₁ hy₂ ↦ h hy₁ hy₂, fun h _ _ _ hx₁ hx₂ ↦ h hx₁ hx₂⟩

/-- The converse `R.inv` is right unique if and only if `R` is left unique. -/
@[scoped simp high] theorem isRightUnique_inv {R : SetRel X X} :
    IsRightUnique R.inv ↔ IsLeftUnique R :=
  ⟨fun h _ _ _ hx₁ hx₂ ↦ h hx₁ hx₂, fun h _ _ _ hy₁ hy₂ ↦ h hy₁ hy₂⟩

end RelationProperties

section RelationKinds

variable {X : Type*}

/-! ### Composite kinds of binary relations -/

/-- A homogeneous binary relation `R : SetRel X X` is an *equivalence* if it is reflexive,
symmetric, and transitive. -/
def IsEquivalenceRel (R : SetRel X X) : Prop := R.IsRefl ∧ R.IsSymm ∧ R.IsTrans

/-- Definitional expansion of `IsEquivalenceRel`. -/
lemma isEquivalenceRel_def (R : SetRel X X) :
    IsEquivalenceRel R = (R.IsRefl ∧ R.IsSymm ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsEquivalenceRel`. -/
@[scoped simp, grind =] theorem isEquivalenceRel_iff {R : SetRel X X} :
    IsEquivalenceRel R ↔ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans := Iff.rfl

/-- `IsEquivalenceRel` agrees with Mathlib's unbundled `_root_.IsEquiv` on `(· ~[R] ·)`. -/
theorem isEquivalenceRel_iff_isEquiv {R : SetRel X X} :
    IsEquivalenceRel R ↔ _root_.IsEquiv X (· ~[R] ·) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ { toRefl := h₁, toSymm := h₂, toIsTrans := h₃ },
    fun h ↦ ⟨h.toRefl, h.toSymm, h.toIsTrans⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *partial equivalence* if it is symmetric
and transitive. -/
def IsPartialEquiv (R : SetRel X X) : Prop := R.IsSymm ∧ R.IsTrans

/-- Definitional expansion of `IsPartialEquiv`. -/
lemma isPartialEquiv_def (R : SetRel X X) : IsPartialEquiv R = (R.IsSymm ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsPartialEquiv`. -/
@[scoped simp, grind =] theorem isPartialEquiv_iff {R : SetRel X X} :
    IsPartialEquiv R ↔ R.IsSymm ∧ R.IsTrans := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is a *tolerance relation* if it is reflexive and
symmetric. -/
def IsTolerance (R : SetRel X X) : Prop := R.IsRefl ∧ R.IsSymm

/-- Definitional expansion of `IsTolerance`. -/
lemma isTolerance_def (R : SetRel X X) : IsTolerance R = (R.IsRefl ∧ R.IsSymm) := rfl

/-- Unfolding characterization of `IsTolerance`. -/
@[scoped simp, grind =] theorem isTolerance_iff {R : SetRel X X} :
    IsTolerance R ↔ R.IsRefl ∧ R.IsSymm := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is *idempotent* if it is dense and transitive. -/
def IsIdempotentRel (R : SetRel X X) : Prop := IsDense R ∧ R.IsTrans

/-- Definitional expansion of `IsIdempotentRel`. -/
lemma isIdempotentRel_def (R : SetRel X X) : IsIdempotentRel R = (IsDense R ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsIdempotentRel`. -/
@[scoped simp, grind =] theorem isIdempotentRel_iff {R : SetRel X X} :
    IsIdempotentRel R ↔ IsDense R ∧ R.IsTrans := Iff.rfl

/-- A relation `R : SetRel X X` is idempotent (`R.IsDense ∧ R.IsTrans`) if and only if
`R.comp R = R`. -/
theorem isIdempotentRel_iff_comp_eq_self {R : SetRel X X} :
    IsIdempotentRel R ↔ R.comp R = R := by
  refine ⟨fun ⟨hdense, htrans⟩ ↦ Set.Subset.antisymm ?_ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    exact htrans.trans x y z hxy hyz
  · rintro ⟨x, z⟩ hxz
    exact isDense_iff_exists.mp hdense hxz
  · exact isDense_iff_exists.mpr fun x z hxz ↦ by rw [← h] at hxz; exact hxz
  · exact ⟨fun x y z hxy hyz ↦ h ▸ ⟨y, hxy, hyz⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is *trichotomous* if it is irreflexive,
asymmetric, and semi-connex. -/
def IsTrichotomousRel (R : SetRel X X) : Prop := R.IsIrrefl ∧ IsAsymm R ∧ IsSemiConnex R

/-- Definitional expansion of `IsTrichotomousRel`. -/
lemma isTrichotomousRel_def (R : SetRel X X) :
    IsTrichotomousRel R = (R.IsIrrefl ∧ IsAsymm R ∧ IsSemiConnex R) := rfl

/-- Unfolding characterization of `IsTrichotomousRel`. -/
@[scoped simp, grind =] theorem isTrichotomousRel_iff {R : SetRel X X} :
    IsTrichotomousRel R ↔ R.IsIrrefl ∧ IsAsymm R ∧ IsSemiConnex R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is a *non-strict partial order* if it is
reflexive, anti-symmetric, and transitive. -/
def IsNonStrictPartialOrder (R : SetRel X X) : Prop := R.IsRefl ∧ IsAntisymm R ∧ R.IsTrans

/-- Definitional expansion of `IsNonStrictPartialOrder`. -/
lemma isNonStrictPartialOrder_def (R : SetRel X X) :
    IsNonStrictPartialOrder R = (R.IsRefl ∧ IsAntisymm R ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsNonStrictPartialOrder`. -/
@[scoped simp, grind =] theorem isNonStrictPartialOrder_iff {R : SetRel X X} :
    IsNonStrictPartialOrder R ↔ R.IsRefl ∧ IsAntisymm R ∧ R.IsTrans := Iff.rfl

/-- `IsNonStrictPartialOrder` agrees with Mathlib's unbundled `_root_.IsPartialOrder` on
`(· ~[R] ·)`. -/
theorem isNonStrictPartialOrder_iff_isPartialOrder {R : SetRel X X} :
    IsNonStrictPartialOrder R ↔ _root_.IsPartialOrder X (· ~[R] ·) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦
      { toRefl := h₁, toIsTrans := h₃, toAntisymm := isAntisymm_iff_stdAntisymm.mp h₂ },
    fun h ↦ ⟨h.toRefl, isAntisymm_iff_stdAntisymm.mpr h.toAntisymm, h.toIsTrans⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *strict partial order* if it is
irreflexive, asymmetric, and transitive. -/
def IsStrictPartialOrder (R : SetRel X X) : Prop := R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans

/-- Definitional expansion of `IsStrictPartialOrder`. -/
lemma isStrictPartialOrder_def (R : SetRel X X) :
    IsStrictPartialOrder R = (R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsStrictPartialOrder`. -/
@[scoped simp, grind =] theorem isStrictPartialOrder_iff {R : SetRel X X} :
    IsStrictPartialOrder R ↔ R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans := Iff.rfl

/-- `IsStrictPartialOrder` agrees with Mathlib's unbundled `_root_.IsStrictOrder` on
`(· ~[R] ·)`. -/
theorem isStrictPartialOrder_iff_isStrictOrder {R : SetRel X X} :
    IsStrictPartialOrder R ↔ _root_.IsStrictOrder X (· ~[R] ·) :=
  ⟨fun ⟨h₁, _, h₃⟩ ↦ { toIrrefl := h₁, toIsTrans := h₃ },
    fun h ↦ ⟨h.toIrrefl, fun x y hxy hyx ↦ h.toIrrefl.irrefl x (h.toIsTrans.trans x y x hxy hyx),
      h.toIsTrans⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *semi-order* if it is asymmetric and
satisfies both the first and second semi-order properties. -/
def IsSemiOrder (R : SetRel X X) : Prop := IsAsymm R ∧ IsSemiOrd1 R ∧ IsSemiOrd2 R

/-- Definitional expansion of `IsSemiOrder`. -/
lemma isSemiOrder_def (R : SetRel X X) :
    IsSemiOrder R = (IsAsymm R ∧ IsSemiOrd1 R ∧ IsSemiOrd2 R) := rfl

/-- Unfolding characterization of `IsSemiOrder`. -/
@[scoped simp, grind =] theorem isSemiOrder_iff {R : SetRel X X} :
    IsSemiOrder R ↔ IsAsymm R ∧ IsSemiOrd1 R ∧ IsSemiOrd2 R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is a *preorder* if it is reflexive and
transitive. -/
def IsPreorderRel (R : SetRel X X) : Prop := R.IsRefl ∧ R.IsTrans

/-- Definitional expansion of `IsPreorderRel`. -/
lemma isPreorderRel_def (R : SetRel X X) : IsPreorderRel R = (R.IsRefl ∧ R.IsTrans) := rfl

/-- Unfolding characterization of `IsPreorderRel`. -/
@[scoped simp, grind =] theorem isPreorderRel_iff {R : SetRel X X} :
    IsPreorderRel R ↔ R.IsRefl ∧ R.IsTrans := Iff.rfl

/-- `IsPreorderRel` agrees with Mathlib's unbundled `_root_.IsPreorder` on `(· ~[R] ·)`. -/
theorem isPreorderRel_iff_isPreorder {R : SetRel X X} :
    IsPreorderRel R ↔ _root_.IsPreorder X (· ~[R] ·) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ { toRefl := h₁, toIsTrans := h₂ }, fun h ↦ ⟨h.toRefl, h.toIsTrans⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *weak ordering* if it is irreflexive,
asymmetric, transitive, and incomparability-transitive. -/
def IsWeakOrdering (R : SetRel X X) : Prop :=
  R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans ∧ IsIncompTrans R

/-- Definitional expansion of `IsWeakOrdering`. -/
lemma isWeakOrdering_def (R : SetRel X X) :
    IsWeakOrdering R = (R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans ∧ IsIncompTrans R) := rfl

/-- Unfolding characterization of `IsWeakOrdering`. -/
@[scoped simp, grind =] theorem isWeakOrdering_iff {R : SetRel X X} :
    IsWeakOrdering R ↔ R.IsIrrefl ∧ IsAsymm R ∧ R.IsTrans ∧ IsIncompTrans R := Iff.rfl

/-- `IsWeakOrdering` agrees with Mathlib's unbundled `_root_.IsStrictWeakOrder` on
`(· ~[R] ·)`. -/
theorem isWeakOrdering_iff_isStrictWeakOrder {R : SetRel X X} :
    IsWeakOrdering R ↔ _root_.IsStrictWeakOrder X (· ~[R] ·) :=
  ⟨fun ⟨h₁, _, h₃, h₄⟩ ↦
      { toIrrefl := h₁
        toIsTrans := h₃
        incomp_trans := fun _ _ _ ⟨hxy, hyx⟩ ⟨hyz, hzy⟩ ↦ h₄ hxy hyx hyz hzy },
    fun h ↦
      ⟨h.toIrrefl,
        fun x y hxy hyx ↦ h.toIrrefl.irrefl x (h.toIsTrans.trans x y x hxy hyx),
        h.toIsTrans,
        fun x y z hxy hyx hyz hzy ↦ h.incomp_trans x y z ⟨hxy, hyx⟩ ⟨hyz, hzy⟩⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *partial function* if it is right unique. -/
def IsPartialFunction (R : SetRel X X) : Prop := IsRightUnique R

/-- Definitional expansion of `IsPartialFunction`. -/
lemma isPartialFunction_def (R : SetRel X X) : IsPartialFunction R = IsRightUnique R := rfl

/-- Unfolding characterization of `IsPartialFunction`. -/
@[scoped simp, grind =] theorem isPartialFunction_iff {R : SetRel X X} :
    IsPartialFunction R ↔ IsRightUnique R := Iff.rfl

/-- A homogeneous binary relation `R : SetRel X X` is a *total function* if it is right unique and
right serial. -/
def IsTotalFunction (R : SetRel X X) : Prop := IsRightUnique R ∧ R.IsSerial

/-- Definitional expansion of `IsTotalFunction`. -/
lemma isTotalFunction_def (R : SetRel X X) :
    IsTotalFunction R = (IsRightUnique R ∧ R.IsSerial) := rfl

/-- Unfolding characterization of `IsTotalFunction`. -/
@[scoped simp, grind =] theorem isTotalFunction_iff {R : SetRel X X} :
    IsTotalFunction R ↔ IsRightUnique R ∧ R.IsSerial := Iff.rfl

/-- `R : SetRel X X` is a total function if and only if every `x : X` has a unique `y : X` with
`(x, y) ∈ R`. -/
theorem isTotalFunction_iff_existsUnique {R : SetRel X X} :
    IsTotalFunction R ↔ ∀ x : X, ∃! y : X, (x, y) ∈ R := by
  refine ⟨fun ⟨hru, hser⟩ x ↦ ?_, fun h ↦ ⟨fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hser x
    exact ⟨y, hy, fun y' hy' ↦ hru hy' hy⟩
  · exact (h x).unique hy₁ hy₂
  · obtain ⟨y, hy, -⟩ := h x
    exact ⟨y, hy⟩

/-- `R : SetRel X X` is a total function if and only if `R = Function.graph f` for some `f : X → X`.
-/
theorem isTotalFunction_iff_exists_graph {R : SetRel X X} :
    IsTotalFunction R ↔ ∃ f : X → X, Function.graph f = R := by
  rw [isTotalFunction_iff_existsUnique, ← exists_graph_eq_iff,
    Function.graph_injective.existsUnique_iff_exists]

/-- A homogeneous binary relation `R : SetRel X X` is an *injective function* if it is left unique,
right unique, and right serial. -/
def IsInjectiveFunction (R : SetRel X X) : Prop := IsLeftUnique R ∧ IsRightUnique R ∧ R.IsSerial

/-- Definitional expansion of `IsInjectiveFunction`. -/
lemma isInjectiveFunction_def (R : SetRel X X) :
    IsInjectiveFunction R = (IsLeftUnique R ∧ IsRightUnique R ∧ R.IsSerial) := rfl

/-- Unfolding characterization of `IsInjectiveFunction`. -/
@[scoped simp, grind =] theorem isInjectiveFunction_iff {R : SetRel X X} :
    IsInjectiveFunction R ↔ IsLeftUnique R ∧ IsRightUnique R ∧ R.IsSerial := Iff.rfl

/-- `R : SetRel X X` is an injective function if and only if `R = Function.graph f` for some
injective map `f : X → X`. -/
theorem isInjectiveFunction_iff_exists_graph {R : SetRel X X} :
    IsInjectiveFunction R ↔ ∃ f : X → X, Function.Injective f ∧ Function.graph f = R := by
  refine ⟨fun ⟨hlu, hru, hser⟩ ↦ ?_, fun ⟨f, hf, hR⟩ ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := isTotalFunction_iff_exists_graph.mp ⟨hru, hser⟩
    exact ⟨f, fun x₁ x₂ hfx ↦ hlu (y := f x₂) hfx rfl, rfl⟩
  · subst hR
    exact ⟨fun _ _ _ h₁ h₂ ↦ hf (h₁.trans h₂.symm), fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂,
      fun x ↦ ⟨f x, rfl⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *surjective function* if it is right unique,
left serial, and right serial. -/
def IsSurjectiveFunction (R : SetRel X X) : Prop := IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial

/-- Definitional expansion of `IsSurjectiveFunction`. -/
lemma isSurjectiveFunction_def (R : SetRel X X) :
    IsSurjectiveFunction R = (IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial) := rfl

/-- Unfolding characterization of `IsSurjectiveFunction`. -/
@[scoped simp, grind =] theorem isSurjectiveFunction_iff {R : SetRel X X} :
    IsSurjectiveFunction R ↔ IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial := Iff.rfl

/-- `R : SetRel X X` is a surjective function if and only if `R = Function.graph f` for some
surjective map `f : X → X`. -/
theorem isSurjectiveFunction_iff_exists_graph {R : SetRel X X} :
    IsSurjectiveFunction R ↔ ∃ f : X → X, Function.Surjective f ∧ Function.graph f = R := by
  refine ⟨fun ⟨hru, hls, hser⟩ ↦ ?_, fun ⟨f, hf, hR⟩ ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := isTotalFunction_iff_exists_graph.mp ⟨hru, hser⟩
    exact ⟨f, fun y ↦ hls y, rfl⟩
  · subst hR
    exact ⟨fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂, hf, fun x ↦ ⟨f x, rfl⟩⟩

/-- A homogeneous binary relation `R : SetRel X X` is a *bijective function* if it is left unique,
right unique, left serial, and right serial. -/
def IsBijectiveFunction (R : SetRel X X) : Prop :=
  IsLeftUnique R ∧ IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial

/-- Definitional expansion of `IsBijectiveFunction`. -/
lemma isBijectiveFunction_def (R : SetRel X X) :
    IsBijectiveFunction R = (IsLeftUnique R ∧ IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial) := rfl

/-- Unfolding characterization of `IsBijectiveFunction`. -/
@[scoped simp, grind =] theorem isBijectiveFunction_iff {R : SetRel X X} :
    IsBijectiveFunction R ↔ IsLeftUnique R ∧ IsRightUnique R ∧ IsLeftSerial R ∧ R.IsSerial :=
  Iff.rfl

/-- `R : SetRel X X` is a bijective function if and only if `R = Function.graph f` for some
bijective map `f : X → X`. -/
theorem isBijectiveFunction_iff_exists_graph {R : SetRel X X} :
    IsBijectiveFunction R ↔ ∃ f : X → X, Function.Bijective f ∧ Function.graph f = R := by
  refine ⟨fun ⟨hlu, hru, hls, hser⟩ ↦ ?_, fun ⟨f, ⟨hinj, hsurj⟩, hR⟩ ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := isTotalFunction_iff_exists_graph.mp ⟨hru, hser⟩
    exact ⟨f, ⟨fun x₁ x₂ hfx ↦ hlu (y := f x₂) hfx rfl, fun y ↦ hls y⟩, rfl⟩
  · subst hR
    exact ⟨fun _ _ _ h₁ h₂ ↦ hinj (h₁.trans h₂.symm), fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂,
      hsurj, fun x ↦ ⟨f x, rfl⟩⟩

end RelationKinds

section RelationOperationsAndCard

variable {X : Type*}

/-! ### Relational operation bridges (`induce`, `succ`, `ball`, `dom`, `cod`) -/

/-- Inducing the converse relation `R.inv` on `Y ⊆ X` coincides with taking the converse of
`R.induce Y`. -/
@[scoped simp] theorem induce_inv (R : SetRel X X) (Y : Set X) :
    R.inv.induce Y = (R.induce Y).inv := rfl

/-- Inducing the empty relation on any subset `Y ⊆ X` yields the empty relation on `Y`. -/
@[scoped simp] theorem induce_empty (Y : Set X) : (∅ : SetRel X X).induce Y = ∅ := rfl

/-- Inducing the universal relation on any subset `Y ⊆ X` yields the universal relation on `Y`. -/
@[scoped simp] theorem induce_univ (Y : Set X) : induce (.univ : SetRel X X) Y = Set.univ := rfl

/-- The post-set `R.inv.succ y` of `y` under the converse relation equals the pre-set `R.ball y`. -/
@[scoped simp] theorem succ_inv (R : SetRel X X) (y : X) : R.inv.succ y = R.ball y := rfl

/-- The pre-set `R.inv.ball x` of `x` under the converse relation equals the post-set `R.succ x`. -/
@[scoped simp] theorem ball_inv (R : SetRel X X) (x : X) : R.inv.ball x = R.succ x := rfl

/-- For a symmetric relation `R : SetRel X X`, the post-set `R.succ x` and pre-set `R.ball x`
coincide for every `x : X`. -/
theorem succ_eq_ball_of_isSymm (R : SetRel X X) [R.IsSymm] (x : X) : R.succ x = R.ball x := by
  rw [← succ_inv, R.inv_eq_self]

/-- An element `x : X` belongs to `R.dom` if and only if its post-set `R.succ x` is nonempty. -/
theorem mem_dom_iff_succ_nonempty {R : SetRel X X} {x : X} : x ∈ R.dom ↔ (R.succ x).Nonempty :=
  Iff.rfl

/-- An element `y : X` belongs to `R.cod` if and only if its pre-set `R.ball y` is nonempty. -/
theorem mem_cod_iff_ball_nonempty {R : SetRel X X} {y : X} : y ∈ R.cod ↔ (R.ball y).Nonempty :=
  Iff.rfl

/-- A relation `R : SetRel X X` is right serial if and only if its domain `R.dom` is `Set.univ`. -/
theorem isSerial_iff_dom_eq_univ {R : SetRel X X} : R.IsSerial ↔ R.dom = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- A relation `R : SetRel X X` is left serial if and only if its codomain `R.cod` is `Set.univ`. -/
theorem isLeftSerial_iff_cod_eq_univ {R : SetRel X X} : IsLeftSerial R ↔ R.cod = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-! ### Cardinality utilities (`ENat.card`) -/

/-- A carrier `X` has extended cardinality at least `k : ℕ` if and only if `Fin k` embeds
injectively into `X`. -/
theorem natCast_le_enatCard_iff {X : Type*} {k : ℕ} :
    (k : ℕ∞) ≤ ENat.card X ↔ Nonempty (Fin k ↪ X) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · rcases finite_or_infinite X with hfin | hinf
    · let _ : Fintype X := Fintype.ofFinite X
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
      exact ⟨(Fin.castLEEmb h).trans (Fintype.equivFin X).symm.toEmbedding⟩
    · exact ⟨⟨fun i ↦ Infinite.natEmbedding X i.val,
        (Infinite.natEmbedding X).injective.comp Fin.val_injective⟩⟩
  · simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective f.injective

/-- A carrier `X` has extended cardinality at least `2` if and only if `X` is nontrivial. -/
theorem two_le_enatCard_iff_nontrivial {X : Type*} :
    (2 : ℕ∞) ≤ ENat.card X ↔ Nontrivial X := by
  rw [← ENat.one_lt_card_iff_nontrivial, ← ENat.add_one_le_iff ENat.one_ne_top]
  rfl

/-- An injection `Fin (k + 1) → X` refutes the upper bound `ENat.card X ≤ k`. -/
theorem not_enatCard_le_of_injective {X : Type*} {k : ℕ} {f : Fin (k + 1) → X}
    (hf : Function.Injective f) : ¬ ENat.card X ≤ k := by
  intro hle
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ENat.card X := natCast_le_enatCard_iff.mpr ⟨⟨f, hf⟩⟩
  have hk : k + 1 ≤ k := Nat.cast_le.mp (hge.trans hle)
  omega

/-- Any type `X` whose extended cardinality `ENat.card X` is bounded above by a natural number `k`
is finite. -/
theorem finite_of_enatCard_le_natCast {X : Type*} {k : ℕ} (h : ENat.card X ≤ k) : Finite X :=
  ENat.card_lt_top.mp (h.trans_lt (WithTop.coe_lt_top k))

end RelationOperationsAndCard

end Papers.arxiv_1806_05036
