module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Zhang, "Reduction of wide
   subcategories and recollements", arXiv:1801.04410 (v3), https://arxiv.org/abs/1801.04410v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DerivedSheaves.WeakSerre
public import PaperLib.CategoryTheory.Abelian.Recollement.LocalizationSequences
public import PaperLib.RepresentationTheory.SiltingMutation.TwoTerm
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Preliminaries on Wide Subcategories and Recollements (arXiv:1801.04410v3, Section 2)

This module formalizes Section 2 of Yingying Zhang's paper
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`).

## Main declarations

- `WideSubcategory`, `WideSubcategoryContaining`, `isWide_iff_abelian_and_extensions`,
  `fullSubcategoryAbelian`, `isWeakSerreClass_op`, `isWeakSerreClass_unop`,
  `exists_shortExact_lift`: wide subcategories (`ObjectProperty.IsWeakSerreClass`) and duality.
- `isWeakSerreClass_isZero_moduleCat`, `isWeakSerreClass_top_moduleCat`,
  `not_containsZero_bot_moduleCat`, `not_isWeakSerreClass_bot_moduleCat`,
  `not_abelian_bot_moduleCat`, `not_map_iLowerStar_le_inverseImage_bot`: Example 2.2(1) and the
  empty-subcategory discrepancy (see `Papers/arxiv_1801_04410/README.md`).
- `cardLeProp`, `isWeakSerreClass_cardLeProp`: Example 2.2(2) (`κ`-bounded `R`-modules).
- `finDimRatProp`, `isWeakSerreClass_finDimRatProp`: Example 2.2(3) (finite-dim `ℚ`-spaces).
- `twoTermOrthProp`, `twoTermOrthProp_iff_homotopyCategory`,
  `isWeakSerreClass_twoTermOrthProp`: two-term complex orthogonal wide subcategories (supporting
  machinery used in `QuiverA2Wide`; formerly listed as Example 2.2(4) in pre-`v3` drafts).
- `iLowerStar_preservesFiniteLimits`, `jStar_preservesFiniteLimits`,
  `recollementComparisonIsos`, `remark25_localization_sequences`: Definitions 2.3–2.4 and
  Remark 2.5.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Definition 2.1 (`296-299`),
  Example 2.2(1)–(3) (`300-307`), Definition 2.3 (`309-311`), Definition 2.4 (`314-325`),
  Remark 2.5 (`326-335`).

## Formalization notes

* Example 2.2(1) (`main.tex:303`): lists the empty subcategory among wide subcategories, whereas
  Definition 2.1 (`main.tex:296-299`) requires a wide subcategory to be abelian (containing a zero
  object), and Proposition 3.3 (`main.tex:401-412`) also requires `0 ∈ 𝒲`; see
  `Papers/arxiv_1801_04410/README.md`.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

/-! ### Definition 2.1: Wide subcategories -/

section WideDefs

/-- The type of (replete, abelian) wide subcategories of an abelian category `A`
(Definition 2.1 of `arXiv:1801.04410v3`, matching
`CategoryTheory.ObjectProperty.IsWeakSerreClass`). -/
abbrev WideSubcategory (A : Type u) [Category.{v} A] [Abelian A] : Type u :=
  { P : ObjectProperty A // P.IsWeakSerreClass }

/-- The type of wide subcategories of `A` containing an object property `C : ObjectProperty A`. -/
abbrev WideSubcategoryContaining (A : Type u) [Category.{v} A] [Abelian A]
    (C : ObjectProperty A) : Type u :=
  { P : ObjectProperty A // P.IsWeakSerreClass ∧ C ≤ P }

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Definition 2.1 characterization: an isomorphism-closed, zero-containing full subcategory of an
abelian category `A` is wide iff it is closed under kernels, cokernels, and extensions. -/
theorem isWide_iff_abelian_and_extensions (P : ObjectProperty A) :
    P.IsWeakSerreClass ↔
      P.IsClosedUnderIsomorphisms ∧ P.ContainsZero ∧ P.IsClosedUnderKernels ∧
        P.IsClosedUnderCokernels ∧ P.IsClosedUnderExtensions :=
  P.isWeakSerreClass_iff

/-- A wide subcategory `P` yields an abelian full subcategory `P.FullSubcategory`. -/
@[instance_reducible]
noncomputable def fullSubcategoryAbelian (P : ObjectProperty A) [P.IsWeakSerreClass] :
    Abelian P.FullSubcategory :=
  inferInstance

/-- Opposite of a wide subcategory `P` is wide in `Aᵒᵖ`. -/
theorem isWeakSerreClass_op (P : ObjectProperty A) [P.IsWeakSerreClass] :
    P.op.IsWeakSerreClass :=
  { toIsClosedUnderIsomorphisms := inferInstance
    toContainsZero := inferInstance
    toIsClosedUnderKernels :=
      ⟨fun _ ⟨f, k, hk, hX, hY⟩ ↦ by
        let cf : CokernelCofork f.unop :=
          CokernelCofork.ofπ k.ι.unop (congrArg Quiver.Hom.unop k.condition)
        have hcf : IsColimit cf := CokernelCofork.IsColimit.ofπ _ _
          (fun s hs ↦ (Fork.IsLimit.lift hk s.op (by apply Quiver.Hom.unop_inj; simp [hs])).unop)
          (fun s hs ↦ by
            have hLift : Fork.IsLimit.lift hk s.op
                (by apply Quiver.Hom.unop_inj; simp [hs]) ≫ k.ι = s.op :=
              Fork.IsLimit.lift_ι hk
            exact congrArg Quiver.Hom.unop hLift)
          (fun s hs m hm ↦ Quiver.Hom.op_inj (Fork.IsLimit.hom_ext hk (by
            have hLift : Fork.IsLimit.lift hk s.op
                (by apply Quiver.Hom.unop_inj; simp [hs]) ≫ k.ι = s.op :=
              Fork.IsLimit.lift_ι hk
            have hmOp : m.op ≫ k.ι = s.op := by
              calc m.op ≫ k.ι
                  = m.op ≫ k.ι.unop.op := by rw [Quiver.Hom.op_unop]
                _ = (k.ι.unop ≫ m).op := (op_comp).symm
                _ = s.op := congrArg Quiver.Hom.op hm
            rw [Quiver.Hom.op_unop]
            exact hmOp.trans hLift.symm)))
        exact P.prop_of_isColimit_cokernelCofork hcf hY hX⟩
    toIsClosedUnderCokernels :=
      ⟨fun _ ⟨f, k, hk, hX, hY⟩ ↦ by
        let kf : KernelFork f.unop :=
          KernelFork.ofι k.π.unop (congrArg Quiver.Hom.unop k.condition)
        have hkf : IsLimit kf := KernelFork.IsLimit.ofι _ _
          (fun s hs ↦ (Cofork.IsColimit.desc hk s.op
            (by apply Quiver.Hom.unop_inj; simp [hs])).unop)
          (fun s hs ↦ by
            have hDesc : k.π ≫ Cofork.IsColimit.desc hk s.op
                (by apply Quiver.Hom.unop_inj; simp [hs]) = s.op :=
              Cofork.IsColimit.π_desc hk
            exact congrArg Quiver.Hom.unop hDesc)
          (fun s hs m hm ↦ Quiver.Hom.op_inj (Cofork.IsColimit.hom_ext hk (by
            have hDesc : k.π ≫ Cofork.IsColimit.desc hk s.op
                (by apply Quiver.Hom.unop_inj; simp [hs]) = s.op :=
              Cofork.IsColimit.π_desc hk
            have hmOp : k.π ≫ m.op = s.op := by
              calc k.π ≫ m.op
                  = k.π.unop.op ≫ m.op := by rw [Quiver.Hom.op_unop]
                _ = (m ≫ k.π.unop).op := (op_comp).symm
                _ = s.op := congrArg Quiver.Hom.op hm
            rw [Quiver.Hom.op_unop]
            exact hmOp.trans hDesc.symm)))
        exact P.prop_of_isLimit_kernelFork hkf hY hX⟩
    toIsClosedUnderExtensions := inferInstance }

/-- Preopposite of a wide subcategory `Q` in `Aᵒᵖ` is wide in `A`. -/
theorem isWeakSerreClass_unop (Q : ObjectProperty Aᵒᵖ) [Q.IsWeakSerreClass] :
    Q.unop.IsWeakSerreClass :=
  { toIsClosedUnderIsomorphisms := inferInstance
    toContainsZero := inferInstance
    toIsClosedUnderKernels :=
      ⟨fun _ ⟨f, k, hk, hX, hY⟩ ↦ by
        let cf : CokernelCofork f.op :=
          CokernelCofork.ofπ k.ι.op (congrArg Quiver.Hom.op k.condition)
        have hcf : IsColimit cf := CokernelCofork.IsColimit.ofπ _ _
          (fun s hs ↦ (Fork.IsLimit.lift hk s.unop (by apply Quiver.Hom.op_inj; simp [hs])).op)
          (fun s hs ↦ by
            have hLift : Fork.IsLimit.lift hk s.unop
                (by apply Quiver.Hom.op_inj; simp [hs]) ≫ k.ι = s.unop :=
              Fork.IsLimit.lift_ι hk
            exact congrArg Quiver.Hom.op hLift)
          (fun s hs m hm ↦ Quiver.Hom.unop_inj (Fork.IsLimit.hom_ext hk (by
            have hLift : Fork.IsLimit.lift hk s.unop
                (by apply Quiver.Hom.op_inj; simp [hs]) ≫ k.ι = s.unop :=
              Fork.IsLimit.lift_ι hk
            have hmUnop : m.unop ≫ k.ι = s.unop := by
              calc m.unop ≫ k.ι
                  = m.unop ≫ k.ι.op.unop := by rw [Quiver.Hom.unop_op]
                _ = (k.ι.op ≫ m).unop := (unop_comp).symm
                _ = s.unop := congrArg Quiver.Hom.unop hm
            rw [Quiver.Hom.unop_op]
            exact hmUnop.trans hLift.symm)))
        exact Q.prop_of_isColimit_cokernelCofork hcf hY hX⟩
    toIsClosedUnderCokernels :=
      ⟨fun _ ⟨f, k, hk, hX, hY⟩ ↦ by
        let kf : KernelFork f.op :=
          KernelFork.ofι k.π.op (congrArg Quiver.Hom.op k.condition)
        have hkf : IsLimit kf := KernelFork.IsLimit.ofι _ _
          (fun s hs ↦ (Cofork.IsColimit.desc hk s.unop
            (by apply Quiver.Hom.op_inj; simp [hs])).op)
          (fun s hs ↦ by
            have hDesc : k.π ≫ Cofork.IsColimit.desc hk s.unop
                (by apply Quiver.Hom.op_inj; simp [hs]) = s.unop :=
              Cofork.IsColimit.π_desc hk
            exact congrArg Quiver.Hom.op hDesc)
          (fun s hs m hm ↦ Quiver.Hom.unop_inj (Cofork.IsColimit.hom_ext hk (by
            have hDesc : k.π ≫ Cofork.IsColimit.desc hk s.unop
                (by apply Quiver.Hom.op_inj; simp [hs]) = s.unop :=
              Cofork.IsColimit.π_desc hk
            have hmUnop : k.π ≫ m.unop = s.unop := by
              calc k.π ≫ m.unop
                  = k.π.op.unop ≫ m.unop := by rw [Quiver.Hom.unop_op]
                _ = (m ≫ k.π.op).unop := (unop_comp).symm
                _ = s.unop := congrArg Quiver.Hom.unop hm
            rw [Quiver.Hom.unop_op]
            exact hmUnop.trans hDesc.symm)))
        exact Q.prop_of_isLimit_kernelFork hkf hY hX⟩
    toIsClosedUnderExtensions := inferInstance }

/-- Lifting an ambient short exact sequence in `A` whose outer terms satisfy `P` into
`P.FullSubcategory`. -/
theorem exists_shortExact_lift (P : ObjectProperty A) [P.IsWeakSerreClass]
    {S : ShortComplex A} (hS : S.ShortExact) (h₁ : P S.X₁) (h₃ : P S.X₃) :
    ∃ S' : ShortComplex P.FullSubcategory, S'.ShortExact ∧ S'.map P.ι = S := by
  have h₂ : P S.X₂ := P.prop_X₂_of_shortExact hS h₁ h₃
  let S' : ShortComplex P.FullSubcategory :=
    ShortComplex.mk (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S.X₂, h₂⟩) S.f)
      (ObjectProperty.homMk (X := ⟨S.X₂, h₂⟩) (Y := ⟨S.X₃, h₃⟩) S.g)
      (by apply ObjectProperty.hom_ext; exact S.zero)
  have hmap : S'.map P.ι = S := by cases S; rfl
  exact ⟨S', (P.shortExact_iff S').mpr (hmap.symm ▸ hS), hmap⟩

end WideDefs

/-! ### Example 2.2: Basic examples of wide subcategories -/

section Example22

/-- Example 2.2(1a): The `0`-subcategory `IsZero` of `ModuleCat.{v} R` is wide. -/
theorem isWeakSerreClass_isZero_moduleCat (R : Type u) [Ring R] :
    ObjectProperty.IsWeakSerreClass (IsZero (C := ModuleCat.{v} R)) :=
  inferInstance

/-- Example 2.2(1b): The entire category `⊤` of `ModuleCat.{v} R` is wide. -/
theorem isWeakSerreClass_top_moduleCat (R : Type u) [Ring R] :
    (⊤ : ObjectProperty (ModuleCat.{v} R)).IsWeakSerreClass :=
  inferInstance

/-- Example 2.2(1) counterexample witness (`main.tex:303`): the empty subcategory
`⊥ : ObjectProperty (ModuleCat.{v} R)` has empty full subcategory, fails `ContainsZero`, and is
therefore not an abelian (wide) subcategory under Definition 2.1 (`main.tex:296-299`). -/
theorem not_containsZero_bot_moduleCat (R : Type u) [Ring R] :
    ¬ (⊥ : ObjectProperty (ModuleCat.{v} R)).ContainsZero := by
  rintro ⟨Z, _, hZ⟩
  exact hZ

/-- The empty subcategory `⊥` of `ModuleCat.{v} R` is not a wide subcategory under Definition 2.1.
-/
theorem not_isWeakSerreClass_bot_moduleCat (R : Type u) [Ring R] :
    ¬ (⊥ : ObjectProperty (ModuleCat.{v} R)).IsWeakSerreClass :=
  fun h ↦ not_containsZero_bot_moduleCat R h.toContainsZero

/-- The full subcategory of `⊥` is empty (cannot carry a zero object). -/
theorem isEmpty_bot_fullSubcategory_moduleCat (R : Type u) [Ring R] :
    IsEmpty (⊥ : ObjectProperty (ModuleCat.{v} R)).FullSubcategory :=
  ⟨fun X ↦ False.elim X.property⟩

/-- No `HasZeroObject` instance can exist on `⊥.FullSubcategory` in `ModuleCat.{v} R`, so it is
not an abelian category under Definition 2.1. -/
theorem not_abelian_bot_moduleCat (R : Type u) [Ring R] :
    IsEmpty (HasZeroObject (⊥ : ObjectProperty (ModuleCat.{v} R)).FullSubcategory) :=
  ⟨fun ⟨Z, _⟩ ↦ False.elim Z.property⟩

/-- The empty subcategory `⊥` of `ModuleCat.{v} R` is vacuously closed under kernels, cokernels,
and extensions, explaining the discrepancy between "closed under kernels and cokernels" and
"abelian" in Definition 2.1. -/
theorem bot_vacuously_closed_moduleCat (R : Type u) [Ring R] :
    (⊥ : ObjectProperty (ModuleCat.{v} R)).IsClosedUnderKernels ∧
      (⊥ : ObjectProperty (ModuleCat.{v} R)).IsClosedUnderCokernels ∧
      (⊥ : ObjectProperty (ModuleCat.{v} R)).IsClosedUnderExtensions :=
  ⟨⟨fun _ ⟨_, _, _, hX, _⟩ ↦ False.elim hX⟩,
    ⟨fun _ ⟨_, _, _, hX, _⟩ ↦ False.elim hX⟩,
    ⟨fun _ h₁ _ ↦ False.elim h₁⟩⟩

/-- Proposition 3.3 (`i_*(A) ≤ 𝒲.inverseImage j^*`) also fails for `𝒲 = ⊥` on any abelian
recollement, since `0 ∈ i_*(A)` while `⊥.inverseImage j^* = ⊥` cannot contain `0`. -/
theorem not_map_iLowerStar_le_inverseImage_bot {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] {C : Type u₃} [Category.{v₃} C] [Abelian C]
    (R : CategoryTheory.Abelian.Recollement A B C) :
    ¬ ((⊤ : ObjectProperty A).map R.iLowerStar ≤
      (⊥ : ObjectProperty C).inverseImage R.jStar) := by
  intro hle
  exact hle (R.iLowerStar.obj 0) ((⊤ : ObjectProperty A).prop_map_obj R.iLowerStar trivial)

/-- Example 2.2(2): The object property of `R`-modules of cardinality at most `κ`. -/
@[expose]
def cardLeProp (R : Type u) [Ring R] (κ : Cardinal.{v}) :
    ObjectProperty (ModuleCat.{v} R) :=
  fun (M : ModuleCat.{v} R) ↦ Cardinal.mk M ≤ κ

/-- Definitional unfolding of `cardLeProp`. -/
lemma cardLeProp_def (R : Type u) [Ring R] (κ : Cardinal.{v}) :
    cardLeProp R κ = fun (M : ModuleCat.{v} R) ↦ Cardinal.mk M ≤ κ := rfl

/-- Membership characterization for `cardLeProp`. -/
@[simp]
lemma mem_cardLeProp_iff (R : Type u) [Ring R] (κ : Cardinal.{v}) (M : ModuleCat.{v} R) :
    cardLeProp R κ M ↔ Cardinal.mk M ≤ κ := Iff.rfl

/-- Example 2.2(2): For any infinite cardinal `κ` (`ℵ₀ ≤ κ`), the subcategory of `R`-modules of
cardinality `≤ κ` is wide. -/
theorem isWeakSerreClass_cardLeProp (R : Type u) [Ring R] (κ : Cardinal.{v})
    (hκ : Cardinal.aleph0 ≤ κ) : (cardLeProp R κ).IsWeakSerreClass := by
  have hiso : (cardLeProp R κ).IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} e hX ↦ by
        rw [mem_cardLeProp_iff] at hX ⊢
        exact le_of_eq_of_le (Cardinal.mk_congr e.toLinearEquiv.toEquiv.symm) hX }
  have hzero : (cardLeProp R κ).ContainsZero :=
    ⟨0, isZero_zero _, by
      rw [mem_cardLeProp_iff]
      have : Subsingleton (0 : ModuleCat.{v} R) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
      exact (Cardinal.mk_le_of_injective (f := fun _ : (0 : ModuleCat.{v} R) ↦ PUnit.unit)
        (fun _ _ _ ↦ Subsingleton.elim _ _)).trans
        ((le_of_eq Cardinal.mk_punit).trans (le_trans (le_of_lt Cardinal.one_lt_aleph0) hκ))⟩
  have hker : (cardLeProp R κ).IsClosedUnderKernels :=
    { kernels_le := by
        rintro _ ⟨f, k, hk, hX, _⟩
        have hMono : Mono k.ι := Fork.IsLimit.mono hk
        have hInj : Function.Injective k.ι := (ModuleCat.mono_iff_injective k.ι).mp hMono
        exact (Cardinal.mk_le_of_injective hInj).trans hX }
  have hcoker : (cardLeProp R κ).IsClosedUnderCokernels :=
    { cokernels_le := by
        rintro _ ⟨f, k, hk, _, hY⟩
        have hEpi : Epi k.π := Cofork.IsColimit.epi hk
        have hSurj : Function.Surjective k.π := (ModuleCat.epi_iff_surjective k.π).mp hEpi
        exact (Cardinal.mk_le_of_surjective hSurj).trans hY }
  have hext : (cardLeProp R κ).IsClosedUnderExtensions :=
    { prop_X₂_of_shortExact := fun {S} hS h₁ h₃ ↦ by
        rw [mem_cardLeProp_iff] at h₁ h₃ ⊢
        have hInj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
        have hSurj : Function.Surjective S.g := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
        have hEx : ∀ x₂ : S.X₂, S.g x₂ = 0 → ∃ x₁ : S.X₁, S.f x₁ = x₂ :=
          (ShortComplex.moduleCat_exact_iff S).mp hS.exact
        choose sec hsec using hSurj
        let φ : S.X₁ × S.X₃ → S.X₂ := fun p ↦ S.f p.1 + sec p.2
        have hPhiSurj : Function.Surjective φ := by
          intro y
          have hy' : S.g (y - sec (S.g y)) = 0 := by
            rw [map_sub, hsec (S.g y), sub_self]
          obtain ⟨x₁, hx₁⟩ := hEx (y - sec (S.g y)) hy'
          refine ⟨(x₁, S.g y), ?_⟩
          simp [φ, hx₁]
        have hCardLe : Cardinal.mk S.X₂ ≤ Cardinal.mk (S.X₁ × S.X₃) :=
          Cardinal.mk_le_of_surjective hPhiSurj
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hCardLe
        exact hCardLe.trans (Cardinal.mul_le_of_le hκ h₁ h₃) }
  exact
    { toIsClosedUnderIsomorphisms := hiso, toContainsZero := hzero,
      toIsClosedUnderKernels := hker, toIsClosedUnderCokernels := hcoker,
      toIsClosedUnderExtensions := hext }

/-- Example 2.2(3): The object property of finite-dimensional `ℚ`-vector spaces in
`AddCommGrpCat.{v}`. -/
@[expose]
def finDimRatProp : ObjectProperty AddCommGrpCat.{v} :=
  fun A ↦ ∃ _ : Module ℚ A, Module.Finite ℚ A

/-- Definitional unfolding of `finDimRatProp`. -/
theorem finDimRatProp_def :
    finDimRatProp.{v} = fun (A : AddCommGrpCat.{v}) ↦ ∃ _ : Module ℚ A, Module.Finite ℚ A := rfl

/-- Membership characterization for `finDimRatProp`. -/
@[simp]
lemma mem_finDimRatProp_iff (A : AddCommGrpCat.{v}) :
    finDimRatProp A ↔ ∃ _ : Module ℚ A, Module.Finite ℚ A := Iff.rfl

/-- Helper: construct a `Module ℚ` structure on an abelian group `G` on which multiplication by
every nonzero natural number `n` is bijective. -/
@[instance_reducible]
private noncomputable def ratModuleOfBijectiveNatSMul {G : Type v} [AddCommGroup G]
    (hbij : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : G ↦ (n : ℤ) • x)) : Module ℚ G :=
  let mulHom (n : ℕ) : G →+ G :=
    { toFun := fun x ↦ (n : ℤ) • x
      map_zero' := zsmul_zero _
      map_add' := fun _ _ ↦ zsmul_add _ _ _ }
  let divN (n : ℕ) (hn : n ≠ 0) : G ≃+ G := AddEquiv.ofBijective (mulHom n) (hbij n hn)
  let qsmul (q : ℚ) (x : G) : G := q.num • (divN q.den q.den_nz).symm x
  have hsmul_mul_den : ∀ (n : ℕ) (hn : n ≠ 0) (x : G),
      (n : ℤ) • (divN n hn).symm x = x := fun n hn x ↦ (divN n hn).apply_symm_apply x
  have hsmul_inj : ∀ (n : ℕ) (hn : n ≠ 0) {x y : G},
      (n : ℤ) • x = (n : ℤ) • y → x = y := fun n hn _ _ h ↦ (hbij n hn).1 h
  have hdiv_unique : ∀ (a : ℤ) (b : ℕ) (hb : b ≠ 0) (q : ℚ) (hq : q = a / b) (x : G),
      qsmul q x = a • (divN b hb).symm x := by
    intro a b hb q hq x
    have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by
      have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) :=
        (Rat.num_div_den q).trans hq
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      exact_mod_cast (div_eq_div_iff hden0 hb0).mp hq'
    apply hsmul_inj (q.den * b) (mul_ne_zero q.den_nz hb)
    have lhs_eq : ((q.den * b : ℕ) : ℤ) • qsmul q x = (q.num * (b : ℤ)) • x := by
      push_cast
      rw [mul_comm (q.den : ℤ) (b : ℤ), mul_smul, smul_comm (q.den : ℤ) q.num,
        hsmul_mul_den q.den q.den_nz x, ← mul_smul, mul_comm (b : ℤ) q.num]
    have rhs_eq : ((q.den * b : ℕ) : ℤ) • (a • (divN b hb).symm x) =
        (a * (q.den : ℤ)) • x := by
      push_cast
      rw [mul_smul, smul_comm (b : ℤ) a, hsmul_mul_den b hb x, ← mul_smul,
        mul_comm (q.den : ℤ) a]
    rw [lhs_eq, rhs_eq, hmul]
  { smul := qsmul
    one_smul := fun x ↦ by
      change qsmul 1 x = x
      rw [hdiv_unique 1 1 one_ne_zero 1 (by norm_num) x, one_zsmul]
      exact hsmul_inj 1 one_ne_zero (by rw [hsmul_mul_den 1 one_ne_zero]; exact (one_zsmul x).symm)
    mul_smul := fun p q x ↦ by
      change qsmul (p * q) x = qsmul p (qsmul q x)
      apply hsmul_inj (p.den * q.den) (mul_ne_zero p.den_nz q.den_nz)
      have hpq : (p * q : ℚ) = ((p.num * q.num : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
        push_cast
        ring
      rw [hdiv_unique (p.num * q.num) (p.den * q.den) (mul_ne_zero p.den_nz q.den_nz)
        (p * q) hpq x]
      rw [smul_comm (((p.den * q.den : ℕ) : ℤ)) (p.num * q.num),
        hsmul_mul_den _ (mul_ne_zero p.den_nz q.den_nz)]
      symm
      change ((p.den * q.den : ℕ) : ℤ) • (p.num • (divN p.den p.den_nz).symm
        (q.num • (divN q.den q.den_nz).symm x)) = (p.num * q.num) • x
      push_cast
      rw [mul_comm (p.den : ℤ) (q.den : ℤ), mul_smul, smul_comm (p.den : ℤ) p.num,
        hsmul_mul_den p.den p.den_nz, smul_comm (q.den : ℤ) p.num, smul_comm (q.den : ℤ) q.num,
        hsmul_mul_den q.den q.den_nz, ← mul_smul]
    smul_zero := fun q ↦ by
      change qsmul q 0 = 0
      simp [qsmul]
    smul_add := fun q x y ↦ by
      change qsmul q (x + y) = qsmul q x + qsmul q y
      simp [qsmul, map_add, smul_add]
    add_smul := fun p q x ↦ by
      change qsmul (p + q) x = qsmul p x + qsmul q x
      have hpq : (p + q : ℚ) =
          ((p.num * q.den + q.num * p.den : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
        have hp0 : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
        have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        push_cast
        rw [div_add_div _ _ hp0 hq0]
        ring
      apply hsmul_inj (p.den * q.den) (mul_ne_zero p.den_nz q.den_nz)
      rw [hdiv_unique _ (p.den * q.den) (mul_ne_zero p.den_nz q.den_nz) (p + q) hpq x,
        smul_comm _ (p.num * (q.den : ℤ) + q.num * (p.den : ℤ)),
        hsmul_mul_den _ (mul_ne_zero p.den_nz q.den_nz)]
      symm
      change ((p.den * q.den : ℕ) : ℤ) • (p.num • (divN p.den p.den_nz).symm x +
        q.num • (divN q.den q.den_nz).symm x) =
          (p.num * (q.den : ℤ) + q.num * (p.den : ℤ)) • x
      rw [smul_add, add_zsmul]
      congr 1
      · push_cast
        rw [mul_comm (p.den : ℤ) (q.den : ℤ), mul_smul, smul_comm (p.den : ℤ) p.num,
          hsmul_mul_den p.den p.den_nz x, ← mul_smul, mul_comm (q.den : ℤ) p.num]
      · push_cast
        rw [mul_smul, smul_comm (q.den : ℤ) q.num, hsmul_mul_den q.den q.den_nz x,
          ← mul_smul, mul_comm (p.den : ℤ) q.num]
    zero_smul := fun x ↦ by
      change qsmul 0 x = 0
      simp [qsmul] }

/-- Example 2.2(3): The subcategory of finite-dimensional rational vector spaces inside
`AddCommGrpCat.{v}` is wide. -/
theorem isWeakSerreClass_finDimRatProp : finDimRatProp.{v}.IsWeakSerreClass := by
  have hiso : finDimRatProp.{v}.IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} e ⟨mX, hfinX⟩ ↦ by
        let _ : Module ℚ X := mX
        let eAdd : X ≃+ Y := e.addCommGroupIsoToAddEquiv
        let mY : Module ℚ Y :=
          { smul := fun q y ↦ eAdd (q • eAdd.symm y)
            one_smul := fun y ↦ by
              change eAdd ((1 : ℚ) • eAdd.symm y) = y
              rw [one_smul, AddEquiv.apply_symm_apply]
            mul_smul := fun q₁ q₂ y ↦ by
              change eAdd ((q₁ * q₂) • eAdd.symm y) =
                eAdd (q₁ • eAdd.symm (eAdd (q₂ • eAdd.symm y)))
              rw [mul_smul, AddEquiv.symm_apply_apply]
            smul_zero := fun q ↦ by
              change eAdd (q • eAdd.symm 0) = 0
              rw [map_zero, smul_zero, map_zero]
            smul_add := fun q y₁ y₂ ↦ by
              change eAdd (q • eAdd.symm (y₁ + y₂)) =
                eAdd (q • eAdd.symm y₁) + eAdd (q • eAdd.symm y₂)
              rw [map_add, smul_add, map_add]
            add_smul := fun q₁ q₂ y ↦ by
              change eAdd ((q₁ + q₂) • eAdd.symm y) =
                eAdd (q₁ • eAdd.symm y) + eAdd (q₂ • eAdd.symm y)
              rw [add_smul, map_add]
            zero_smul := fun y ↦ by
              change eAdd ((0 : ℚ) • eAdd.symm y) = 0
              rw [zero_smul, map_zero] }
        let _ : Module ℚ Y := mY
        let eLin : X ≃ₗ[ℚ] Y :=
          { eAdd with
            map_smul' := fun q x ↦ by
              change eAdd (q • x) = eAdd (q • eAdd.symm (eAdd x))
              rw [AddEquiv.symm_apply_apply] }
        exact ⟨mY, Module.Finite.equiv eLin⟩ }
  have hzero : finDimRatProp.{v}.ContainsZero :=
    ⟨0, isZero_zero _, by
      have : Subsingleton (0 : AddCommGrpCat.{v}) := by
        rw [← AddCommGrpCat.isZero_iff_subsingleton]; exact isZero_zero _
      let m0 : Module ℚ (0 : AddCommGrpCat.{v}) :=
        { smul := fun _ _ ↦ 0
          one_smul := fun x ↦ Subsingleton.elim _ _
          mul_smul := fun _ _ _ ↦ Subsingleton.elim _ _
          smul_zero := fun _ ↦ rfl
          smul_add := fun _ _ _ ↦ Subsingleton.elim _ _
          add_smul := fun _ _ _ ↦ Subsingleton.elim _ _
          zero_smul := fun _ ↦ rfl }
      let _ : Module ℚ (0 : AddCommGrpCat.{v}) := m0
      exact ⟨m0, inferInstance⟩⟩
  have hker : finDimRatProp.{v}.IsClosedUnderKernels :=
    { kernels_le := by
        rintro _ ⟨f, k, hk, ⟨mX, hfinX⟩, ⟨mY, _⟩⟩
        let _ : Module ℚ _ := mX
        let _ : Module ℚ _ := mY
        let fL : _ →ₗ[ℚ] _ := f.hom.toRatLinearMap
        let K := LinearMap.ker fL
        let fk : KernelFork f :=
          KernelFork.ofι (AddCommGrpCat.ofHom K.subtype.toAddMonoidHom) (by
            ext x
            exact x.2)
        have hfk : IsLimit fk := KernelFork.IsLimit.ofι _ _
          (fun s hs ↦ AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun a ↦ ⟨s a, by
              change f.hom (s a) = 0
              rw [← ConcreteCategory.comp_apply, hs]
              rfl⟩) (fun a b ↦ Subtype.ext (map_add _ a b))))
          (fun s hs ↦ by ext a; rfl)
          (fun s hs m hm ↦ by
            ext a
            simpa [fk] using ConcreteCategory.congr_hom hm a)
        have e : k.pt ≅ AddCommGrpCat.of K := IsLimit.conePointUniqueUpToIso hk hfk
        have hK : finDimRatProp (AddCommGrpCat.of K) := ⟨inferInstance, inferInstance⟩
        exact hiso.of_iso e.symm hK }
  have hcoker : finDimRatProp.{v}.IsClosedUnderCokernels :=
    { cokernels_le := by
        rintro _ ⟨f, k, hk, ⟨mX, _⟩, ⟨mY, hfinY⟩⟩
        let _ : Module ℚ _ := mX
        let _ : Module ℚ _ := mY
        let fL : _ →ₗ[ℚ] _ := f.hom.toRatLinearMap
        let Q := _ ⧸ LinearMap.range fL
        let cf : CokernelCofork f :=
          CokernelCofork.ofπ (AddCommGrpCat.ofHom (LinearMap.range fL).mkQ.toAddMonoidHom) (by
            ext x
            exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
        have hcf : IsColimit cf := CokernelCofork.IsColimit.ofπ _ _
          (fun s hs ↦ AddCommGrpCat.ofHom
            ((QuotientAddGroup.lift (LinearMap.range fL).toAddSubgroup s.hom (by
              rintro y ⟨x, rfl⟩
              change s (f x) = 0
              rw [← ConcreteCategory.comp_apply, hs]
              rfl))))
          (fun s hs ↦ by ext y; rfl)
          (fun s hs m hm ↦ by
            ext q
            induction q using Submodule.Quotient.induction_on with
            | H y => exact ConcreteCategory.congr_hom hm y)
        have e : k.pt ≅ AddCommGrpCat.of Q := IsColimit.coconePointUniqueUpToIso hk hcf
        have hQ : finDimRatProp (AddCommGrpCat.of Q) := ⟨inferInstance, inferInstance⟩
        exact hiso.of_iso e.symm hQ }
  have hext : finDimRatProp.{v}.IsClosedUnderExtensions :=
    { prop_X₂_of_shortExact := fun {S} hS ⟨m₁, hfin₁⟩ ⟨m₃, hfin₃⟩ ↦ by
        let _ : Module ℚ S.X₁ := m₁
        let _ : Module ℚ S.X₃ := m₃
        have hInjF : Function.Injective S.f := (AddCommGrpCat.mono_iff_injective S.f).mp hS.mono_f
        have hSurjG : Function.Surjective S.g := (AddCommGrpCat.epi_iff_surjective S.g).mp hS.epi_g
        have hEx : ∀ x₂ : S.X₂, S.g x₂ = 0 → ∃ x₁ : S.X₁, S.f x₁ = x₂ :=
          (ShortComplex.ab_exact_iff S).mp hS.exact
        have hDiv₁ : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : S.X₁ ↦ (n : ℤ) • x) := by
          intro n hn
          have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          refine ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨((n : ℚ)⁻¹) • x, ?_⟩⟩
          · dsimp only at hxy
            have hq : (n : ℚ) • x = (n : ℚ) • y := by
              simp only [← Int.cast_smul_eq_zsmul ℚ (n : ℤ), Int.cast_natCast] at hxy
              exact hxy
            have hq' := congrArg ((n : ℚ)⁻¹ • ·) hq
            rwa [smul_smul, smul_smul, inv_mul_cancel₀ hn0, one_smul, one_smul] at hq'
          · dsimp only
            rw [← Int.cast_smul_eq_zsmul ℚ (n : ℤ), Int.cast_natCast,
              smul_smul, mul_inv_cancel₀ hn0, one_smul]
        have hDiv₃ : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : S.X₃ ↦ (n : ℤ) • x) := by
          intro n hn
          have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          refine ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨((n : ℚ)⁻¹) • x, ?_⟩⟩
          · dsimp only at hxy
            have hq : (n : ℚ) • x = (n : ℚ) • y := by
              simp only [← Int.cast_smul_eq_zsmul ℚ (n : ℤ), Int.cast_natCast] at hxy
              exact hxy
            have hq' := congrArg ((n : ℚ)⁻¹ • ·) hq
            rwa [smul_smul, smul_smul, inv_mul_cancel₀ hn0, one_smul, one_smul] at hq'
          · dsimp only
            rw [← Int.cast_smul_eq_zsmul ℚ (n : ℤ), Int.cast_natCast,
              smul_smul, mul_inv_cancel₀ hn0, one_smul]
        have hDiv₂ : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : S.X₂ ↦ (n : ℤ) • x) := by
          intro n hn
          refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
          · dsimp only at hxy
            have hgxy : (n : ℤ) • S.g x = (n : ℤ) • S.g y := by
              rw [← map_zsmul S.g.hom, ← map_zsmul S.g.hom]
              exact congrArg S.g hxy
            have hgx : S.g (x - y) = 0 := by rw [map_sub, (hDiv₃ n hn).1 hgxy, sub_self]
            obtain ⟨z, hz⟩ := hEx (x - y) hgx
            have hnz : S.f ((n : ℤ) • z) = 0 := by
              rw [map_zsmul S.f.hom, hz, zsmul_sub, hxy, sub_self]
            have hz0_eq : S.f ((n : ℤ) • z) = S.f 0 := hnz.trans (map_zero S.f.hom).symm
            have hz0 : (n : ℤ) • z = 0 := hInjF hz0_eq
            have hz0' : z = 0 := (hDiv₁ n hn).1 (hz0.trans (zsmul_zero _).symm)
            rw [hz0', map_zero] at hz
            exact sub_eq_zero.mp hz.symm
          · dsimp only
            obtain ⟨z₃, hz₃⟩ := (hDiv₃ n hn).2 (S.g x)
            obtain ⟨y₂, hy₂⟩ := hSurjG z₃
            have hdiff : S.g (x - (n : ℤ) • y₂) = 0 := by
              rw [map_sub, map_zsmul S.g.hom, hy₂]
              exact sub_eq_zero.mpr hz₃.symm
            obtain ⟨x₁, hx₁⟩ := hEx (x - (n : ℤ) • y₂) hdiff
            obtain ⟨y₁, hy₁⟩ := (hDiv₁ n hn).2 x₁
            dsimp only at hy₁
            refine ⟨y₂ + S.f y₁, ?_⟩
            rw [zsmul_add, ← map_zsmul S.f.hom, hy₁, hx₁, add_sub_cancel]
        let m₂ : Module ℚ S.X₂ := ratModuleOfBijectiveNatSMul hDiv₂
        let _ : Module ℚ S.X₂ := m₂
        let fL : S.X₁ →ₗ[ℚ] S.X₂ := S.f.hom.toRatLinearMap
        let gL : S.X₂ →ₗ[ℚ] S.X₃ := S.g.hom.toRatLinearMap
        have hExL : Function.Exact fL gL := by
          intro x₂
          change (S.g x₂ = 0 ↔ ∃ x₁ : S.X₁, S.f x₁ = x₂)
          exact ⟨hEx x₂, fun ⟨x₁, hx₁⟩ ↦ by rw [← hx₁]; exact S.ab_zero_apply x₁⟩
        exact ⟨m₂, Module.Finite.of_exact hExL hSurjG⟩ }
  exact
    { toIsClosedUnderIsomorphisms := hiso, toContainsZero := hzero,
      toIsClosedUnderKernels := hker, toIsClosedUnderCokernels := hcoker,
      toIsClosedUnderExtensions := hext }

/-- Two-term orthogonal wide subcategory: the right orthogonal subcategory attached to a two-term
complex `d : P₁ ⟶ P₀`, consisting of objects `X` on which precomposition `(· ≫ ·) : (P₀ ⟶ X) →
(P₁ ⟶ X)` is bijective (supporting machinery used in `QuiverA2Wide`; listed as Example 2.2(4) in
pre-`v3` drafts). -/
@[expose]
def twoTermOrthProp {A : Type u} [Category.{v} A] {P₁ P₀ : A} (d : P₁ ⟶ P₀) :
    ObjectProperty A :=
  fun X ↦ Function.Bijective (fun φ : P₀ ⟶ X ↦ d ≫ φ)

/-- Membership characterization for `twoTermOrthProp`. -/
@[simp]
lemma mem_twoTermOrthProp_iff {A : Type u} [Category.{v} A] {P₁ P₀ : A}
    (d : P₁ ⟶ P₀) (X : A) :
    twoTermOrthProp d X ↔ Function.Bijective (fun φ : P₀ ⟶ X ↦ d ≫ φ) :=
  Iff.rfl

/-- Connection to `HomotopyCategory.twoTerm d`: `twoTermOrthProp d X` holds iff both
`Hom_K(twoTerm d, X[0])` and `Hom_K(twoTerm d, X[0]⟦1⟧)` vanish (for a two-term presilting
complex `twoTerm d`). -/
theorem twoTermOrthProp_iff_homotopyCategory {A : Type u} [Category.{v} A] [Abelian A]
    {P₁ P₀ : A} (d : P₁ ⟶ P₀) (X : A) :
    twoTermOrthProp d X ↔
      Subsingleton (HomotopyCategory.twoTerm d ⟶ (HomotopyCategory.singleFunctor A 0).obj X) ∧
      Subsingleton (HomotopyCategory.twoTerm d ⟶
        ((HomotopyCategory.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧) := by
  have hInj : Function.Injective (fun φ : P₀ ⟶ X ↦ d ≫ φ) ↔
      Subsingleton (HomotopyCategory.twoTerm d ⟶ (HomotopyCategory.singleFunctor A 0).obj X) := by
    let e := HomotopyCategory.twoTermZeroIsoSingleZero X
    constructor
    · intro hinj
      refine ⟨fun a b ↦ ?_⟩
      have ha : ∃ (f₁ : P₁ ⟶ (0 : A)) (f₀ : P₀ ⟶ X) (hf : d ≫ f₀ = f₁ ≫ 0),
          a ≫ e.inv = HomotopyCategory.twoTermHom d (0 : (0 : A) ⟶ X) f₁ f₀ hf :=
        HomotopyCategory.exists_twoTermHom (a ≫ e.inv)
      have hb : ∃ (g₁ : P₁ ⟶ (0 : A)) (g₀ : P₀ ⟶ X) (hg : d ≫ g₀ = g₁ ≫ 0),
          b ≫ e.inv = HomotopyCategory.twoTermHom d (0 : (0 : A) ⟶ X) g₁ g₀ hg :=
        HomotopyCategory.exists_twoTermHom (b ≫ e.inv)
      obtain ⟨f₁, f₀, hf, ha'⟩ := ha
      obtain ⟨g₁, g₀, hg, hb'⟩ := hb
      have hf0 : d ≫ f₀ = 0 := hf.trans comp_zero
      have hg0 : d ≫ g₀ = 0 := hg.trans comp_zero
      have hf0' : f₀ = 0 := hinj (hf0.trans (comp_zero).symm)
      have hg0' : g₀ = 0 := hinj (hg0.trans (comp_zero).symm)
      have hf1' : f₁ = 0 := (isZero_zero A).eq_of_tgt f₁ 0
      have hg1' : g₁ = 0 := (isZero_zero A).eq_of_tgt g₁ 0
      have ha0 : a ≫ e.inv = 0 := by
        rw [ha']
        exact (HomotopyCategory.twoTermHom_eq_zero_iff d (0 : (0 : A) ⟶ X) f₁ f₀ hf).mpr
          ⟨0, by simp [hf1'], by simp [hf0']⟩
      have hb0 : b ≫ e.inv = 0 := by
        rw [hb']
        exact (HomotopyCategory.twoTermHom_eq_zero_iff d (0 : (0 : A) ⟶ X) g₁ g₀ hg).mpr
          ⟨0, by simp [hg1'], by simp [hg0']⟩
      rw [← Category.comp_id a, ← e.inv_hom_id, ← Category.assoc, ha0, zero_comp]
      rw [← Category.comp_id b, ← e.inv_hom_id, ← Category.assoc, hb0, zero_comp]
    · intro hsub φ ψ hφψ
      have hsub' : ∀ (u : P₀ ⟶ X), d ≫ u = 0 → u = 0 := by
        intro u hu
        let f : HomotopyCategory.twoTerm d ⟶ HomotopyCategory.twoTerm (0 : (0 : A) ⟶ X) :=
          HomotopyCategory.twoTermHom d (0 : (0 : A) ⟶ X) 0 u (by rw [hu, comp_zero])
        have hf0 : f ≫ e.hom = 0 := hsub.elim (f ≫ e.hom) 0
        have hf0' : f = 0 := by
          rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, hf0, zero_comp]
        obtain ⟨h, _, hh⟩ :=
          (HomotopyCategory.twoTermHom_eq_zero_iff d (0 : (0 : A) ⟶ X) 0 u _).mp hf0'
        have hh0 : h = 0 := (isZero_zero A).eq_of_tgt h 0
        rw [hh, hh0, zero_comp]
      · dsimp only at hφψ
        apply sub_eq_zero.mp
        exact hsub' (φ - ψ) (by rw [Preadditive.comp_sub, hφψ, sub_self])
  have hSurj : Function.Surjective (fun φ : P₀ ⟶ X ↦ d ≫ φ) ↔
      Subsingleton (HomotopyCategory.twoTerm d ⟶
        ((HomotopyCategory.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧) := by
    let Q := HomotopyCategory.quotient A (.up ℤ)
    let eS : ((HomotopyCategory.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧ ≅
        Q.obj (((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧) :=
      (shiftFunctor (HomotopyCategory A (.up ℤ)) (1 : ℤ)).mapIso
          ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).app X) ≪≫
        (Q.commShiftIso (1 : ℤ)).symm.app _
    constructor
    · intro hsurj
      refine ⟨fun a b ↦ ?_⟩
      suffices hzero : ∀ φ : HomotopyCategory.twoTerm d ⟶
          Q.obj (((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧), φ = 0 by
        have ha0 : a ≫ eS.hom = 0 := hzero (a ≫ eS.hom)
        have hb0 : b ≫ eS.hom = 0 := hzero (b ≫ eS.hom)
        calc a = (a ≫ eS.hom) ≫ eS.inv := by simp
          _ = (b ≫ eS.hom) ≫ eS.inv := by rw [ha0, hb0]
          _ = b := by simp
      intro φ
      obtain ⟨ψ, rfl⟩ := Q.map_surjective φ
      let g₁ : P₁ ⟶ X :=
        (CochainComplex.twoTermXNegOneIso d).inv ≫ ψ.f (-1) ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
      obtain ⟨h₀, hh₀⟩ := hsurj g₁
      let H : Homotopy ψ 0 :=
        { hom := fun i j ↦
            if h : i = 0 ∧ j = -1 then
              eqToHom (congrArg (CochainComplex.twoTerm d).X h.1) ≫
                (CochainComplex.twoTermXZeroIso d).hom ≫ h₀ ≫
                  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫
                    eqToHom (show ((CochainComplex.singleFunctor A 0).obj X).X 0 =
                      (((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧).X j by
                        cases h.2; rfl)
            else 0
          zero := fun i j hij ↦ by
            by_cases h : i = 0 ∧ j = -1
            · exact False.elim (hij (by rcases h with ⟨rfl, rfl⟩; simp))
            · exact dite_eq_right h
          comm := fun i ↦ by
            by_cases hi1 : i = -1
            · subst hi1
              rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
                prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
              have hH01 : (if h : (0 : ℤ) = 0 ∧ (-1 : ℤ) = -1 then
                  eqToHom (congrArg (CochainComplex.twoTerm d).X h.1) ≫
                    (CochainComplex.twoTermXZeroIso d).hom ≫ h₀ ≫
                      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫
                        eqToHom (show ((CochainComplex.singleFunctor A 0).obj X).X 0 =
                          (((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧).X (-1) by
                            cases h.2; rfl)
                  else 0) =
                  (CochainComplex.twoTermXZeroIso d).hom ≫ h₀ ≫
                    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv := by
                split_ifs with h
                · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                · exact False.elim (h ⟨rfl, rfl⟩)
              have hH12 : (if h : (-1 : ℤ) = 0 ∧ (-2 : ℤ) = -1 then
                  eqToHom (congrArg (CochainComplex.twoTerm d).X h.1) ≫
                    (CochainComplex.twoTermXZeroIso d).hom ≫ h₀ ≫
                      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫
                        eqToHom (show ((CochainComplex.singleFunctor A 0).obj X).X 0 =
                          (((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧).X (-2) by
                            cases h.2)
                  else 0) = 0 := dite_eq_right (by omega)
              have hd_eq : (CochainComplex.twoTerm d).d (-1) 0 =
                  (CochainComplex.twoTermXNegOneIso d).hom ≫ d ≫
                    (CochainComplex.twoTermXZeroIso d).inv := rfl
              rw [hH01, hH12, hd_eq]
              dsimp only at hh₀
              simp only [HomologicalComplex.zero_f, zero_comp, add_zero, Category.assoc,
                Iso.inv_hom_id_assoc]
              rw [reassoc_of% hh₀]
              simp only [g₁, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
                Category.comp_id]
            · have hzX : IsZero ((((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧).X i) :=
                HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (i + 1) (by omega)
              exact hzX.eq_of_tgt _ _ }
      exact (HomotopyCategory.eq_of_homotopy _ _ H).trans (Q.map_zero _ _)
    · intro hsub f₁
      let K₁ := CochainComplex.twoTerm d
      let K₂ := ((CochainComplex.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧
      let eShift : K₂.X (-1) ≅ ((CochainComplex.singleFunctor A 0).obj X).X 0 := Iso.refl _
      let ψ : K₁ ⟶ K₂ :=
        { f := fun i ↦
            if hi : i = -1 then
              eqToHom (congrArg K₁.X hi) ≫ (CochainComplex.twoTermXNegOneIso d).hom ≫ f₁ ≫
                (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫ eShift.inv ≫
                  eqToHom (congrArg K₂.X hi.symm)
            else 0
          comm' := fun i j hij ↦ by
            by_cases hi1 : i = -1
            · subst hi1
              have hz : IsZero (K₂.X j) := by
                have hj : j = 0 := by
                  have : (-1 : ℤ) + 1 = j := hij
                  omega
                subst hj
                exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (0 + 1) (by omega)
              exact hz.eq_of_tgt _ _
            · by_cases hj1 : j = -1
              · subst hj1
                have hi2 : i = -2 := by
                  have : i + 1 = (-1 : ℤ) := hij
                  omega
                have hzK1 : IsZero (K₁.X i) := CochainComplex.isZero_twoTerm_X_of_ne d
                  (by omega) (by omega)
                exact hzK1.eq_of_src _ _
              · simp [hi1, hj1] }
      have hq : Q.map ψ ≫ eS.inv = 0 := hsub.elim (Q.map ψ ≫ eS.inv) 0
      have hq0 : Q.map ψ = 0 := by
        rw [← Category.comp_id (Q.map ψ), ← eS.inv_hom_id, ← Category.assoc, hq, zero_comp]
      let H := HomotopyCategory.homotopyOfEq ψ 0 (hq0.trans (Q.map_zero _ _).symm)
      let h₀ : P₀ ⟶ X := (CochainComplex.twoTermXZeroIso d).inv ≫ H.hom 0 (-1) ≫
        eShift.hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
      refine ⟨h₀, ?_⟩
      have hc := H.comm (-1)
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)] at hc
      have hz2 : IsZero (K₂.X (-2)) := by
        dsimp [K₂]
        exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (-2 + 1) (by omega)
      have hprev_eq : H.hom (-1) (-2) ≫ K₂.d (-2) (-1) = 0 := by
        rw [hz2.eq_of_tgt (H.hom (-1) (-2)) 0, zero_comp]
      simp only [hprev_eq, HomologicalComplex.zero_f, add_zero] at hc
      have hψ1 : ψ.f (-1) = (CochainComplex.twoTermXNegOneIso d).hom ≫ f₁ ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv ≫ eShift.inv := by
        dsimp only [ψ]
        split_ifs with h
        · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        · exact False.elim (h rfl)
      rw [hψ1] at hc
      have hc' := (CochainComplex.twoTermXNegOneIso d).inv ≫= hc =≫
        (eShift.hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom)
      rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at hc'
      have hd_eq : K₁.d (-1) 0 =
          (CochainComplex.twoTermXNegOneIso d).hom ≫ d ≫
            (CochainComplex.twoTermXZeroIso d).inv := rfl
      rw [hd_eq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc] at hc'
      change d ≫ h₀ = f₁
      rw [hc']
  exact and_congr hInj hSurj

/-- For any morphism `d : P₁ ⟶ P₀` between projective objects in an abelian category `A` (in
particular any two-term presilting complex), `twoTermOrthProp d` is a wide subcategory of `A`. -/
theorem isWeakSerreClass_twoTermOrthProp {A : Type u} [Category.{v} A] [Abelian A]
    {P₁ P₀ : A} (d : P₁ ⟶ P₀) [Projective P₁] [Projective P₀] :
    (twoTermOrthProp d).IsWeakSerreClass := by
  have hiso : (twoTermOrthProp d).IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} e hX ↦ by
        rw [mem_twoTermOrthProp_iff] at hX ⊢
        refine ⟨fun f g hfg ↦ ?_, fun ψ ↦ ?_⟩
        · dsimp only at hfg
          have hf : d ≫ f ≫ e.inv = d ≫ g ≫ e.inv := by
            rw [← Category.assoc, ← Category.assoc, hfg]
          have heq := hX.1 hf
          simpa using heq =≫ e.hom
        · obtain ⟨φ, hφ⟩ := hX.2 (ψ ≫ e.inv)
          dsimp only at hφ
          refine ⟨φ ≫ e.hom, ?_⟩
          dsimp only
          rw [← Category.assoc, hφ, Category.assoc, e.inv_hom_id, Category.comp_id] }
  have hzero : (twoTermOrthProp d).ContainsZero :=
    ⟨0, isZero_zero _, ⟨fun f g _ ↦ (isZero_zero A).eq_of_tgt f g,
      fun ψ ↦ ⟨0, (isZero_zero A).eq_of_tgt _ _⟩⟩⟩
  have exact_hom_of_shortExact : ∀ {S : ShortComplex A}, S.ShortExact →
      ∀ (P : A) [Projective P] (u : P ⟶ S.X₂), u ≫ S.g = 0 → ∃ v : P ⟶ S.X₁, v ≫ S.f = u := by
    intro S hS P _ u hu
    have hKer : IsLimit (KernelFork.ofι S.f S.zero) := hS.fIsKernel
    exact ⟨Fork.IsLimit.lift hKer u (hu.trans comp_zero.symm), Fork.IsLimit.lift_ι hKer⟩
  have exact_hom_epi_of_shortExact : ∀ {S : ShortComplex A}, S.ShortExact →
      ∀ (P : A) [Projective P] (w : P ⟶ S.X₃), ∃ u : P ⟶ S.X₂, u ≫ S.g = w := by
    intro S hS P _ w
    have := hS.epi_g
    exact ⟨Projective.factorThru w S.g, Projective.factorThru_comp w S.g⟩
  have hext : (twoTermOrthProp d).IsClosedUnderExtensions :=
    { prop_X₂_of_shortExact := fun {S} hS h₁ h₃ ↦ by
        rw [mem_twoTermOrthProp_iff] at h₁ h₃ ⊢
        have := hS.mono_f
        refine ⟨fun φ ψ hφψ ↦ ?_, fun α ↦ ?_⟩
        · dsimp only at hφψ
          have hfg : d ≫ (φ - ψ) = 0 := by rw [Preadditive.comp_sub, hφψ, sub_self]
          have hcomp : d ≫ (φ - ψ) ≫ S.g = 0 := by rw [← Category.assoc, hfg, zero_comp]
          have h3eq : (φ - ψ) ≫ S.g = 0 := h₃.1 (hcomp.trans (comp_zero).symm)
          obtain ⟨v, hv⟩ := exact_hom_of_shortExact hS P₀ (φ - ψ) h3eq
          have hdvf : (d ≫ v) ≫ S.f = 0 := by rw [Category.assoc, hv, hfg]
          have hdv : d ≫ v = 0 := (cancel_mono S.f).mp (hdvf.trans (zero_comp).symm)
          have hv0 : v = 0 := h₁.1 (hdv.trans (comp_zero).symm)
          have hdiff : φ - ψ = 0 := by rw [← hv, hv0, zero_comp]
          exact sub_eq_zero.mp hdiff
        · obtain ⟨β, hβ⟩ := h₃.2 (α ≫ S.g)
          dsimp only at hβ
          obtain ⟨φ₀, hφ₀⟩ := exact_hom_epi_of_shortExact hS P₀ β
          have hrem : (α - d ≫ φ₀) ≫ S.g = 0 := by
            rw [Preadditive.sub_comp, Category.assoc, hφ₀, ← hβ, sub_self]
          obtain ⟨γ, hγ⟩ := exact_hom_of_shortExact hS P₁ (α - d ≫ φ₀) hrem
          obtain ⟨v₁, hv₁⟩ := h₁.2 γ
          dsimp only at hv₁
          refine ⟨φ₀ + v₁ ≫ S.f, ?_⟩
          dsimp only
          rw [Preadditive.comp_add, ← Category.assoc, hv₁, hγ, add_sub_cancel] }
  have hker : (twoTermOrthProp d).IsClosedUnderKernels :=
    { kernels_le := by
        rintro _ ⟨f, k, hk, hX, hY⟩
        rw [mem_twoTermOrthProp_iff] at hX hY ⊢
        have hMono : Mono k.ι := Fork.IsLimit.mono hk
        refine ⟨fun φ ψ hφψ ↦ ?_, fun α ↦ ?_⟩
        · dsimp only at hφψ
          have hcomp : d ≫ φ ≫ k.ι = d ≫ ψ ≫ k.ι := by
            rw [← Category.assoc, ← Category.assoc, hφψ]
          have heq := hX.1 hcomp
          exact (cancel_mono k.ι).mp heq
        · obtain ⟨β, hβ⟩ := hX.2 (α ≫ k.ι)
          dsimp only at hβ
          have hcompf : d ≫ β ≫ f = 0 := by
            rw [← Category.assoc, hβ, Category.assoc, k.condition, comp_zero]
          have hβf : β ≫ f = 0 := hY.1 (hcompf.trans (comp_zero).symm)
          refine ⟨Fork.IsLimit.lift hk β (hβf.trans comp_zero.symm), ?_⟩
          dsimp only
          have hLift : Fork.IsLimit.lift hk β (hβf.trans comp_zero.symm) ≫ k.ι = β :=
            Fork.IsLimit.lift_ι hk
          rw [← cancel_mono k.ι, Category.assoc, hLift, hβ] }
  have hcoker : (twoTermOrthProp d).IsClosedUnderCokernels :=
    { cokernels_le := by
        rintro _ ⟨f, k, hk, hX, hY⟩
        rw [mem_twoTermOrthProp_iff] at hX hY ⊢
        let I := Abelian.image f
        let p : _ ⟶ I := Abelian.factorThruImage f
        let ι : I ⟶ _ := Abelian.image.ι f
        have hcomp0 : ι ≫ k.π = 0 := by
          rw [← cancel_epi p, ← Category.assoc, Abelian.image.fac, k.condition, comp_zero]
        have hSE : (ShortComplex.mk ι k.π hcomp0).ShortExact := by
          have hc : IsColimit (CokernelCofork.ofπ k.π hcomp0) :=
            CokernelCofork.IsColimit.ofπ _ _
              (fun s hs ↦ Cofork.IsColimit.desc hk s
                ((by rw [← Abelian.image.fac f, Category.assoc, hs, comp_zero] :
                  f ≫ s = 0).trans zero_comp.symm))
              (fun s hs ↦ Cofork.IsColimit.π_desc hk)
              (fun s hs m hm ↦ Cofork.IsColimit.hom_ext hk (by
                have hDesc : k.π ≫ Cofork.IsColimit.desc hk s
                    ((by rw [← Abelian.image.fac f, Category.assoc, hs, comp_zero] :
                      f ≫ s = 0).trans zero_comp.symm) = s :=
                  Cofork.IsColimit.π_desc hk
                exact hm.trans hDesc.symm))
          exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hc)
            inferInstance (Cofork.IsColimit.epi hk)
        have hIsurj : Function.Surjective (fun φ : P₀ ⟶ I ↦ d ≫ φ) := by
          intro γ
          have hpEpi : Epi p := inferInstance
          let γ' : P₁ ⟶ _ := Projective.factorThru γ p
          obtain ⟨β', hβ'⟩ := hX.2 γ'
          dsimp only at hβ'
          refine ⟨β' ≫ p, ?_⟩
          dsimp only
          rw [← Category.assoc, hβ', Projective.factorThru_comp]
        have := hSE.epi_g
        refine ⟨fun φ ψ hφψ ↦ ?_, fun α ↦ ?_⟩
        · dsimp only at hφψ
          let w : P₀ ⟶ _ := Projective.factorThru (φ - ψ) k.π
          have hw : w ≫ k.π = φ - ψ := Projective.factorThru_comp (φ - ψ) k.π
          have hdwk : (d ≫ w) ≫ k.π = 0 := by
            rw [Category.assoc, hw, Preadditive.comp_sub, hφψ, sub_self]
          let u : P₁ ⟶ I := Fork.IsLimit.lift hSE.fIsKernel (d ≫ w) (hdwk.trans comp_zero.symm)
          have hu : u ≫ ι = d ≫ w := Fork.IsLimit.lift_ι hSE.fIsKernel
          obtain ⟨v, hv⟩ := hIsurj u
          dsimp only at hv
          have hdwv : d ≫ (w - v ≫ ι) = d ≫ 0 := by
            rw [Preadditive.comp_sub, ← Category.assoc, hv, hu, sub_self, comp_zero]
          have hwv : w - v ≫ ι = 0 := hY.1 hdwv
          have hw_eq : w = v ≫ ι := sub_eq_zero.mp hwv
          have hdiff : φ - ψ = 0 := by
            rw [← hw, hw_eq, Category.assoc, hcomp0, comp_zero]
          exact sub_eq_zero.mp hdiff
        · let α' : P₁ ⟶ _ := Projective.factorThru α k.π
          obtain ⟨β, hβ⟩ := hY.2 α'
          dsimp only at hβ
          refine ⟨β ≫ k.π, ?_⟩
          dsimp only
          rw [← Category.assoc, hβ, Projective.factorThru_comp] }
  exact
    { toIsClosedUnderIsomorphisms := hiso, toContainsZero := hzero,
      toIsClosedUnderKernels := hker, toIsClosedUnderCokernels := hcoker,
      toIsClosedUnderExtensions := hext }

/-! ### Definitions 2.3–2.4 & Remark 2.5: Recollements and exact localization sequences -/

section RecollementRemark25

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : CategoryTheory.Abelian.Recollement A B C)

/-- Remark 2.5(1): `i_*` is exact (`PreservesFiniteLimits` and `PreservesFiniteColimits`). -/
theorem iLowerStar_preservesFiniteLimits : PreservesFiniteLimits R.iLowerStar := inferInstance

/-- Remark 2.5(1): `i_*` preserves finite colimits. -/
theorem iLowerStar_preservesFiniteColimits : PreservesFiniteColimits R.iLowerStar := inferInstance

/-- Remark 2.5(1): `j^*` is exact (`PreservesFiniteLimits` and `PreservesFiniteColimits`). -/
theorem jStar_preservesFiniteLimits : PreservesFiniteLimits R.jStar := inferInstance

/-- Remark 2.5(1): `j^*` preserves finite colimits. -/
theorem jStar_preservesFiniteColimits : PreservesFiniteColimits R.jStar := inferInstance

/-- Remark 2.5(2): `i^* i_* ≅ id`, `i^! i_* ≅ id`, `j^* j_! ≅ id`, `j^* j_* ≅ id`. -/
noncomputable def recollementComparisonIsos :
    (R.iLowerStar ⋙ R.iStar ≅ 𝟭 A) ×
    (𝟭 A ≅ R.iLowerStar ⋙ R.iShriek) ×
    (𝟭 C ≅ R.jShriek ⋙ R.jStar) ×
    (R.jLowerStar ⋙ R.jStar ≅ 𝟭 C) :=
  (R.iStarCompILowerStarIso, R.idIsoILowerStarCompIShriek,
    R.idIsoJShriekCompJStar, R.jStarCompJLowerStarIso)

/-- Remark 2.5(3): Psaroudakis–Vitória four-term exact localization sequences for any object
`M : B`. -/
theorem remark25_localization_sequences (M : B) :
    (∃ (M' : A) (ι : R.iLowerStar.obj M' ⟶ R.jShriek.obj (R.jStar.obj M))
      (hι : ι ≫ R.adjJShriekJStar.counit.app M = 0),
      Mono ι ∧
      (ShortComplex.mk ι (R.adjJShriekJStar.counit.app M) hι).Exact ∧
      (ShortComplex.mk (R.adjJShriekJStar.counit.app M) (R.adjIStarILowerStar.unit.app M)
        (R.jShriekCounit_comp_iStarUnit M)).Exact ∧
      Epi (R.adjIStarILowerStar.unit.app M)) ∧
    (∃ (N' : A) (π : R.jLowerStar.obj (R.jStar.obj M) ⟶ R.iLowerStar.obj N')
      (hπ : R.adjJStarJLowerStar.unit.app M ≫ π = 0),
      Mono (R.adjILowerStarIShriek.counit.app M) ∧
      (ShortComplex.mk (R.adjILowerStarIShriek.counit.app M) (R.adjJStarJLowerStar.unit.app M)
        (R.iShriekCounit_comp_jStarUnit M)).Exact ∧
      (ShortComplex.mk (R.adjJStarJLowerStar.unit.app M) π hπ).Exact ∧
      Epi π) :=
  ⟨R.exists_exact_jShriek_jStar_iStar M, R.exists_exact_iShriek_jStar_jLowerStar M⟩

end RecollementRemark25

end Example22

end Papers.arxiv_1801_04410
