module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.Semidirect

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility

/-!
# Lieization Quotient and Levi Splitting for Simple Right Leibniz Algebras

Formalization of the Lieization quotient `A / Leib(A)`, simplicity transfer across right Leibniz
equivalences, and the Levi-splitting reduction to `RightLeibnizSemidirect (sl (Fin n) K) V` for
finite-dimensional simple right Leibniz algebras whose Lieization is isomorphic to `sl (Fin n) K`,
supporting Ayupov and Kudaybergenov, *Local automorphisms on finite-dimensional Lie and Leibniz
algebras* (`arXiv:1803.03142`, §3).

## Main declarations

- `RightLeibnizLieization`: wrapper around `A ⧸ RightLeibnizAlgebra.leibnizKernel R A` carrying
  canonical `AddCommGroup`, `Module R`, `Bracket`, `LieRing`, and `LieAlgebra R` instances.
- `lieizationMk`, `lieizationMk_surjective`, `ker_lieizationMk`, `lieizationMk_eq_iff`:
  canonical quotient homomorphism `A → RightLeibnizLieization R A` and its kernel API.
- `IsSimpleRightLeibniz.of_equiv`: transfer of simplicity across `RightLeibnizEquiv`.
- `exists_rightLeibnizSemidirect_equiv_of_lieization_sl`: Levi splitting for finite-dimensional
  simple right Leibniz algebras over characteristic zero fields with Lieization `≃ sl (Fin n) K`.
-/

public section

namespace Papers.arxiv_1803_03142

universe u v

/-! ### 1. Lieization quotient of a right Leibniz algebra -/

section Lieization

/-- The Lieization `A / Leib(A)` of a right Leibniz `R`-algebra `A`, wrapped in a dedicated
structure so all Lie algebra instances live directly on `RightLeibnizLieization R A`. -/
@[ext]
structure RightLeibnizLieization (R : Type*) (A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] where
  /-- The underlying quotient class in `A ⧸ RightLeibnizAlgebra.leibnizKernel R A`. -/
  toQuotient : A ⧸ RightLeibnizAlgebra.leibnizKernel R A

namespace RightLeibnizLieization

section Operations

variable {R A : Type*} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

instance instZero : Zero (RightLeibnizLieization R A) :=
  ⟨⟨0⟩⟩

instance instInhabited : Inhabited (RightLeibnizLieization R A) :=
  ⟨0⟩

instance instAdd : Add (RightLeibnizLieization R A) :=
  ⟨fun x y ↦ ⟨x.toQuotient + y.toQuotient⟩⟩

instance instNeg : Neg (RightLeibnizLieization R A) :=
  ⟨fun x ↦ ⟨-x.toQuotient⟩⟩

instance instSub : Sub (RightLeibnizLieization R A) :=
  ⟨fun x y ↦ ⟨x.toQuotient - y.toQuotient⟩⟩

instance instSMul : SMul R (RightLeibnizLieization R A) :=
  ⟨fun r x ↦ ⟨r • x.toQuotient⟩⟩

@[simp]
theorem toQuotient_zero : (0 : RightLeibnizLieization R A).toQuotient = 0 := by
  rfl

@[simp]
theorem toQuotient_add (x y : RightLeibnizLieization R A) :
    (x + y).toQuotient = x.toQuotient + y.toQuotient := by
  rfl

@[simp]
theorem toQuotient_neg (x : RightLeibnizLieization R A) : (-x).toQuotient = -x.toQuotient := by
  rfl

@[simp]
theorem toQuotient_sub (x y : RightLeibnizLieization R A) :
    (x - y).toQuotient = x.toQuotient - y.toQuotient := by
  rfl

@[simp]
theorem toQuotient_smul (r : R) (x : RightLeibnizLieization R A) :
    (r • x).toQuotient = r • x.toQuotient := by
  rfl

instance instAddCommGroup : AddCommGroup (RightLeibnizLieization R A) where
  add_assoc _ _ _ := RightLeibnizLieization.ext (add_assoc _ _ _)
  zero_add _ := RightLeibnizLieization.ext (zero_add _)
  add_zero _ := RightLeibnizLieization.ext (add_zero _)
  add_comm _ _ := RightLeibnizLieization.ext (add_comm _ _)
  neg_add_cancel _ := RightLeibnizLieization.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := RightLeibnizLieization.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module R (RightLeibnizLieization R A) where
  one_smul _ := RightLeibnizLieization.ext (one_smul R _)
  mul_smul _ _ _ := RightLeibnizLieization.ext (mul_smul _ _ _)
  smul_zero _ := RightLeibnizLieization.ext (smul_zero _)
  smul_add _ _ _ := RightLeibnizLieization.ext (smul_add _ _ _)
  add_smul _ _ _ := RightLeibnizLieization.ext (add_smul _ _ _)
  zero_smul _ := RightLeibnizLieization.ext (zero_smul R _)

instance instBracket :
    Bracket (RightLeibnizLieization R A) (RightLeibnizLieization R A) :=
  ⟨fun x y ↦
    ⟨Quotient.liftOn₂' x.toQuotient y.toQuotient
      (fun x' y' ↦ Submodule.Quotient.mk ⁅x', y'⁆) fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by
        apply (Submodule.Quotient.eq (RightLeibnizAlgebra.leibnizKernel R A)).2
        rw [Submodule.quotientRel_def] at h₁ h₂
        have hdiff : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
          rw [RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie]
          abel
        rw [hdiff]
        refine Submodule.add_mem _ ?_ ?_
        · rw [RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel h₂ x₁]
          exact Submodule.zero_mem _
        · exact RightLeibnizAlgebra.lie_mem_leibnizKernel_right h₁ y₂⟩⟩

private theorem toQuotient_bracket_mk (x y : A) :
    (⁅(⟨Submodule.Quotient.mk x⟩ : RightLeibnizLieization R A),
      (⟨Submodule.Quotient.mk y⟩ : RightLeibnizLieization R A)⁆).toQuotient =
      Submodule.Quotient.mk ⁅x, y⁆ := by
  rfl

private theorem bracket_mk_mk (x y : A) :
    ⁅(⟨Submodule.Quotient.mk x⟩ : RightLeibnizLieization R A),
      (⟨Submodule.Quotient.mk y⟩ : RightLeibnizLieization R A)⁆ =
      ⟨Submodule.Quotient.mk ⁅x, y⁆⟩ := by
  apply RightLeibnizLieization.ext
  exact toQuotient_bracket_mk x y

private theorem mk_add_mk (x y : A) :
    (⟨Submodule.Quotient.mk x⟩ : RightLeibnizLieization R A) +
      (⟨Submodule.Quotient.mk y⟩ : RightLeibnizLieization R A) =
      ⟨Submodule.Quotient.mk (x + y)⟩ := by
  apply RightLeibnizLieization.ext
  rfl

private theorem mk_smul_mk (r : R) (x : A) :
    r • (⟨Submodule.Quotient.mk x⟩ : RightLeibnizLieization R A) =
      ⟨Submodule.Quotient.mk (r • x)⟩ := by
  apply RightLeibnizLieization.ext
  rfl

private theorem lie_skew_mk (x y : A) :
    (Submodule.Quotient.mk ⁅x, y⁆ : A ⧸ RightLeibnizAlgebra.leibnizKernel R A) =
      Submodule.Quotient.mk (-⁅y, x⁆) := by
  apply (Submodule.Quotient.eq (RightLeibnizAlgebra.leibnizKernel R A)).2
  rw [sub_neg_eq_add]
  exact RightLeibnizAlgebra.lie_add_swap_mem_leibnizKernel x y

instance instLieRing : LieRing (RightLeibnizLieization R A) where
  add_lie x' y' z' := by
    cases x' with | mk qx =>
    cases y' with | mk qy =>
    cases z' with | mk qz =>
    induction qx using Submodule.Quotient.induction_on with | _ x =>
    induction qy using Submodule.Quotient.induction_on with | _ y =>
    induction qz using Submodule.Quotient.induction_on with | _ z =>
    rw [mk_add_mk, bracket_mk_mk, bracket_mk_mk, bracket_mk_mk, mk_add_mk,
      RightLeibnizRing.add_lie]
  lie_add x' y' z' := by
    cases x' with | mk qx =>
    cases y' with | mk qy =>
    cases z' with | mk qz =>
    induction qx using Submodule.Quotient.induction_on with | _ x =>
    induction qy using Submodule.Quotient.induction_on with | _ y =>
    induction qz using Submodule.Quotient.induction_on with | _ z =>
    rw [mk_add_mk, bracket_mk_mk, bracket_mk_mk, bracket_mk_mk, mk_add_mk,
      RightLeibnizRing.lie_add]
  lie_self x' := by
    cases x' with | mk qx =>
    induction qx using Submodule.Quotient.induction_on with | _ x =>
    rw [bracket_mk_mk]
    apply RightLeibnizLieization.ext
    rw [toQuotient_zero, Submodule.Quotient.mk_eq_zero]
    exact RightLeibnizAlgebra.lie_self_mem_leibnizKernel x
  leibniz_lie x' y' z' := by
    cases x' with | mk qx =>
    cases y' with | mk qy =>
    cases z' with | mk qz =>
    induction qx using Submodule.Quotient.induction_on with | _ x =>
    induction qy using Submodule.Quotient.induction_on with | _ y =>
    induction qz using Submodule.Quotient.induction_on with | _ z =>
    rw [bracket_mk_mk, bracket_mk_mk, bracket_mk_mk, bracket_mk_mk, bracket_mk_mk,
      bracket_mk_mk, mk_add_mk]
    apply RightLeibnizLieization.ext
    rw [Submodule.Quotient.mk_add, lie_skew_mk y ⁅x, z⁆, ← Submodule.Quotient.mk_add,
      RightLeibnizRing.lie_leibniz, sub_eq_add_neg]

instance instLieAlgebra : LieAlgebra R (RightLeibnizLieization R A) where
  lie_smul r x' y' := by
    cases x' with | mk qx =>
    cases y' with | mk qy =>
    induction qx using Submodule.Quotient.induction_on with | _ x =>
    induction qy using Submodule.Quotient.induction_on with | _ y =>
    rw [mk_smul_mk, bracket_mk_mk, bracket_mk_mk, mk_smul_mk, RightLeibnizAlgebra.lie_smul]

end Operations

end RightLeibnizLieization

/-- The canonical quotient homomorphism from a right Leibniz algebra `A` to its Lieization
`RightLeibnizLieization R A`. -/
def lieizationMk (R A : Type*) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A] :
    RightLeibnizHom R A (RightLeibnizLieization R A) where
  toFun a := ⟨Submodule.Quotient.mk a⟩
  map_add' _ _ := by apply RightLeibnizLieization.ext; rfl
  map_smul' _ _ := by apply RightLeibnizLieization.ext; rfl
  map_lie' x y := by exact RightLeibnizLieization.bracket_mk_mk x y

/-- Underlying quotient representative of `lieizationMk R A x`. -/
@[simp]
theorem toQuotient_lieizationMk (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (x : A) :
    (lieizationMk R A x).toQuotient = Submodule.Quotient.mk x := by
  rfl

/-- `lieizationMk R A` is surjective. -/
theorem lieizationMk_surjective (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    Function.Surjective (lieizationMk R A) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨x, by apply RightLeibnizLieization.ext; rfl⟩

/-- Two elements of `A` have the same image under `lieizationMk R A` if and only if their
difference belongs to `RightLeibnizAlgebra.leibnizKernel R A`. -/
@[simp]
theorem lieizationMk_eq_iff (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] {x y : A} :
    lieizationMk R A x = lieizationMk R A y ↔
      x - y ∈ RightLeibnizAlgebra.leibnizKernel R A := by
  constructor
  · intro h
    have hq : (lieizationMk R A x).toQuotient = (lieizationMk R A y).toQuotient :=
      congrArg RightLeibnizLieization.toQuotient h
    rw [toQuotient_lieizationMk, toQuotient_lieizationMk] at hq
    exact (Submodule.Quotient.eq (RightLeibnizAlgebra.leibnizKernel R A)).mp hq
  · intro h
    apply RightLeibnizLieization.ext
    rw [toQuotient_lieizationMk, toQuotient_lieizationMk]
    exact (Submodule.Quotient.eq (RightLeibnizAlgebra.leibnizKernel R A)).mpr h

/-- An element of `A` lies in the kernel of `lieizationMk R A` if and only if it belongs to
`RightLeibnizAlgebra.leibnizKernel R A`. -/
@[simp]
theorem lieizationMk_eq_zero_iff (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] {x : A} :
    lieizationMk R A x = 0 ↔ x ∈ RightLeibnizAlgebra.leibnizKernel R A := by
  rw [← map_zero (lieizationMk R A), lieizationMk_eq_iff, sub_zero]

/-- The kernel of `lieizationMk R A` is precisely `RightLeibnizAlgebra.leibnizKernel R A`. -/
theorem ker_lieizationMk (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    LinearMap.ker (lieizationMk R A).toLinearMap = RightLeibnizAlgebra.leibnizKernel R A := by
  ext x
  simp [LinearMap.mem_ker]

end Lieization

/-! ### 2. Simplicity transfer across `RightLeibnizEquiv` -/

section SimplicityTransfer

private theorem map_leibnizKernel_equiv {K A B : Type*} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    (e : RightLeibnizEquiv K A B) :
    (RightLeibnizAlgebra.leibnizKernel K A).map e.toLinearEquiv.toLinearMap =
      RightLeibnizAlgebra.leibnizKernel K B := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, RightLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change e ⁅x, x⁆ ∈ RightLeibnizAlgebra.leibnizKernel K B
    rw [e.map_lie]
    exact RightLeibnizAlgebra.lie_self_mem_leibnizKernel (e x)
  · rw [RightLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    refine ⟨⁅e.symm y, e.symm y⁆, RightLeibnizAlgebra.lie_self_mem_leibnizKernel (e.symm y), ?_⟩
    change e ⁅e.symm y, e.symm y⁆ = ⁅y, y⁆
    rw [e.map_lie, e.apply_symm_apply]

private theorem mem_leibnizKernel_equiv_iff {K A B : Type*} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    (e : RightLeibnizEquiv K A B) (x : A) :
    e x ∈ RightLeibnizAlgebra.leibnizKernel K B ↔ x ∈ RightLeibnizAlgebra.leibnizKernel K A := by
  rw [← map_leibnizKernel_equiv e]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rcases hx with ⟨a, ha, hae⟩
  have hxa : a = x := e.injective hae
  rwa [← hxa]

private theorem isRightLeibnizIdeal_comap_equiv {K A B : Type*} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    (e : RightLeibnizEquiv K A B) {J : Submodule K B}
    (hJ : IsRightLeibnizIdeal K J) :
    IsRightLeibnizIdeal K (J.comap e.toLinearEquiv.toLinearMap) := by
  rw [isRightLeibnizIdeal_iff] at hJ ⊢
  refine ⟨fun a ha x ↦ ?_, fun x a ha ↦ ?_⟩
  · change e ⁅a, x⁆ ∈ J
    rw [e.map_lie]
    exact hJ.1 (e a) ha (e x)
  · change e ⁅x, a⁆ ∈ J
    rw [e.map_lie]
    exact hJ.2 (e x) (e a) ha

/-- Simplicity of right Leibniz algebras is invariant under `RightLeibnizEquiv`. -/
theorem IsSimpleRightLeibniz.of_equiv {K A B : Type*} [Field K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [RightLeibnizRing B] [RightLeibnizAlgebra K B]
    (e : RightLeibnizEquiv K A B) (hA : IsSimpleRightLeibniz K A) :
    IsSimpleRightLeibniz K B := by
  rw [isSimpleRightLeibniz_iff] at hA ⊢
  rcases hA with ⟨hntA, hker_bot, hker_top, hnot_ab, hideal⟩
  have hntB : Nontrivial B := by
    obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
    exact ⟨⟨e a₁, e a₂, fun h ↦ hne (e.injective h)⟩⟩
  have hkerB_bot : RightLeibnizAlgebra.leibnizKernel K B ≠ ⊥ := by
    intro hbot
    apply hker_bot
    rw [eq_bot_iff]
    intro a ha
    have hea : e a ∈ RightLeibnizAlgebra.leibnizKernel K B :=
      (mem_leibnizKernel_equiv_iff e a).mpr ha
    rw [hbot, Submodule.mem_bot] at hea
    exact e.injective (hea.trans (map_zero e).symm)
  have hkerB_top : RightLeibnizAlgebra.leibnizKernel K B ≠ ⊤ := by
    intro htop
    apply hker_top
    rw [eq_top_iff]
    intro a _
    have hea : e a ∈ RightLeibnizAlgebra.leibnizKernel K B := by rw [htop]; trivial
    exact (mem_leibnizKernel_equiv_iff e a).mp hea
  have hnotB_ab : ¬ (∀ x y : B, ⁅x, y⁆ ∈ RightLeibnizAlgebra.leibnizKernel K B) := by
    intro hall
    apply hnot_ab
    intro x y
    rw [← mem_leibnizKernel_equiv_iff e, e.map_lie]
    exact hall (e x) (e y)
  refine ⟨hntB, hkerB_bot, hkerB_top, hnotB_ab, fun J hJ ↦ ?_⟩
  let I : Submodule K A := J.comap e.toLinearEquiv.toLinearMap
  have hI : IsRightLeibnizIdeal K I := isRightLeibnizIdeal_comap_equiv e hJ
  rcases hideal I hI with hIbot | hIker | hItop
  · left
    rw [eq_bot_iff]
    intro y hy
    have hyI : e.symm y ∈ I := by
      change e (e.symm y) ∈ J
      simpa using hy
    rw [hIbot, Submodule.mem_bot] at hyI
    have hy0 : y = e 0 := by rw [← hyI, e.apply_symm_apply]
    simpa using hy0
  · right; left
    ext y
    have hy_iff : y ∈ J ↔ e.symm y ∈ I := by
      change y ∈ J ↔ e (e.symm y) ∈ J
      simp
    rw [hy_iff, hIker, ← mem_leibnizKernel_equiv_iff e]
    simp
  · right; right
    rw [eq_top_iff]
    intro y _
    have hyI : e.symm y ∈ I := by rw [hItop]; trivial
    change e (e.symm y) ∈ J at hyI
    simpa using hyI

end SimplicityTransfer

/-! ### 3. Levi splitting for Lieization `≃ sl (Fin n) K` -/

section LeviSplitting

open LieAlgebra.SpecialLinear

private structure PulledBackA {K A : Type*} [Field K] [RightLeibnizRing A]
    [RightLeibnizAlgebra K A] {n : ℕ}
    (e : RightLeibnizLieization K A ≃ₗ⁅K⁆ sl (Fin n) K)
    (s : RightLeibnizLieization K A →ₗ[K] A)
    (hs : (lieizationMk K A).toLinearMap.comp s = LinearMap.id) where
  val : A

namespace PulledBackA

section Instances

variable {K A : Type*} [Field K] [RightLeibnizRing A] [RightLeibnizAlgebra K A] {n : ℕ}
  {e : RightLeibnizLieization K A ≃ₗ⁅K⁆ sl (Fin n) K}
  {s : RightLeibnizLieization K A →ₗ[K] A}
  {hs : (lieizationMk K A).toLinearMap.comp s = LinearMap.id}

private theorem ext {x y : PulledBackA e s hs} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instZero : Zero (PulledBackA e s hs) :=
  ⟨⟨0⟩⟩

private instance instAdd : Add (PulledBackA e s hs) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instNeg : Neg (PulledBackA e s hs) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instSub : Sub (PulledBackA e s hs) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instSMul : SMul K (PulledBackA e s hs) :=
  ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance instAddCommGroup : AddCommGroup (PulledBackA e s hs) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance instModule : Module K (PulledBackA e s hs) where
  one_smul _ := ext (one_smul K _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul K _)

private def toLinearEquiv : PulledBackA e s hs ≃ₗ[K] A where
  toFun x := x.val
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instFiniteDimensional [FiniteDimensional K A] :
    FiniteDimensional K (PulledBackA e s hs) :=
  Module.Finite.equiv (toLinearEquiv (e := e) (s := s) (hs := hs)).symm

private instance instBracket : Bracket (sl (Fin n) K) (PulledBackA e s hs) :=
  ⟨fun x a ↦ ⟨-⁅a.val, s (e.symm x)⁆⟩⟩

private theorem hs_apply (hs : (lieizationMk K A).toLinearMap.comp s = LinearMap.id)
    (q : RightLeibnizLieization K A) :
    lieizationMk K A (s q) = q :=
  LinearMap.congr_fun hs q

private theorem bracket_section_eq (hs : (lieizationMk K A).toLinearMap.comp s = LinearMap.id)
    (x y : sl (Fin n) K) (a : A) :
    ⁅a, s (e.symm ⁅x, y⁆)⁆ = ⁅a, ⁅s (e.symm x), s (e.symm y)⁆⁆ := by
  have hmem : s (e.symm ⁅x, y⁆) - ⁅s (e.symm x), s (e.symm y)⁆ ∈
      RightLeibnizAlgebra.leibnizKernel K A := by
    rw [← lieizationMk_eq_iff, RightLeibnizHom.map_lie, hs_apply hs, hs_apply hs, hs_apply hs,
      LieEquiv.map_lie]
  have h0 := RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hmem a
  rw [RightLeibnizRing.lie_sub, sub_eq_zero] at h0
  exact h0

private instance instLieRingModule :
    LieRingModule (sl (Fin n) K) (PulledBackA e s hs) where
  add_lie x y a := by
    apply ext
    change -⁅a.val, s (e.symm (x + y))⁆ = -⁅a.val, s (e.symm x)⁆ + -⁅a.val, s (e.symm y)⁆
    rw [map_add, map_add, RightLeibnizRing.lie_add]
    abel
  lie_add x a b := by
    apply ext
    change -⁅a.val + b.val, s (e.symm x)⁆ = -⁅a.val, s (e.symm x)⁆ + -⁅b.val, s (e.symm x)⁆
    rw [RightLeibnizRing.add_lie]
    abel
  leibniz_lie x y a := by
    apply ext
    change -⁅-⁅a.val, s (e.symm y)⁆, s (e.symm x)⁆ =
      -⁅a.val, s (e.symm ⁅x, y⁆)⁆ + -⁅-⁅a.val, s (e.symm x)⁆, s (e.symm y)⁆
    rw [RightLeibnizRing.neg_lie, neg_neg, RightLeibnizRing.neg_lie, neg_neg,
      bracket_section_eq hs x y a.val, RightLeibnizRing.lie_leibniz]
    abel

private instance instLieModule :
    LieModule K (sl (Fin n) K) (PulledBackA e s hs) where
  smul_lie r x a := by
    apply ext
    change -⁅a.val, s (e.symm (r • x))⁆ = r • (-⁅a.val, s (e.symm x)⁆)
    rw [map_smul, map_smul, RightLeibnizAlgebra.lie_smul, smul_neg]
  lie_smul r x a := by
    apply ext
    change -⁅r • a.val, s (e.symm x)⁆ = r • (-⁅a.val, s (e.symm x)⁆)
    rw [RightLeibnizAlgebra.smul_lie, smul_neg]

end Instances

end PulledBackA

private theorem isCompl_map_linearEquiv {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (L : E ≃ₗ[K] F) {p q : Submodule K E} (hpq : IsCompl p q) :
    IsCompl (p.map L.toLinearMap) (q.map L.toLinearMap) := by
  refine isCompl_iff.mpr ⟨?_, ?_⟩
  · rw [disjoint_iff, ← Submodule.map_inf L.toLinearMap L.injective, hpq.inf_eq_bot,
      Submodule.map_bot]
  · rw [codisjoint_iff, ← Submodule.map_sup, hpq.sup_eq_top, Submodule.map_top,
      LinearEquiv.range]

/-- **Levi splitting for Lieization `sl (Fin n) K`**: every finite-dimensional simple right
Leibniz algebra `A` over a characteristic-zero field `K` whose Lieization is isomorphic to
`sl (Fin n) K` is isomorphic to a semidirect product `RightLeibnizSemidirect (sl (Fin n) K) V`
which is itself a simple right Leibniz algebra. -/
theorem exists_rightLeibnizSemidirect_equiv_of_lieization_sl {K : Type u} {A : Type v}
    [Field K] [CharZero K] [RightLeibnizRing A] [RightLeibnizAlgebra K A]
    [FiniteDimensional K A] (hsimp : IsSimpleRightLeibniz K A) {n : ℕ}
    (e : RightLeibnizLieization K A ≃ₗ⁅K⁆ sl (Fin n) K) :
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (_ : LieRingModule (sl (Fin n) K) V) (_ : LieModule K (sl (Fin n) K) V)
      (_ : RightLeibnizEquiv K A (RightLeibnizSemidirect (sl (Fin n) K) V)),
      IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V) := by
  obtain ⟨s, hs⟩ := (lieizationMk K A).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (lieizationMk_surjective K A))
  let L : PulledBackA e s hs ≃ₗ[K] A := PulledBackA.toLinearEquiv
  let N₀ : Submodule K A := RightLeibnizAlgebra.leibnizKernel K A
  let N : LieSubmodule K (sl (Fin n) K) (PulledBackA e s hs) :=
    { N₀.comap L.toLinearMap with
      lie_mem := fun {x a} ha ↦ by
        change -⁅a.val, s (e.symm x)⁆ ∈ N₀
        exact N₀.neg_mem (RightLeibnizAlgebra.lie_mem_leibnizKernel_right ha (s (e.symm x))) }
  obtain ⟨S, hcompl⟩ :=
    @TauCeti.exists_isCompl_of_isKilling K (sl (Fin n) K) _ _ _ _ sl_isKilling
      (PulledBackA e s hs) _ _ _ _ _ N
  let S₀ : Submodule K A := S.toSubmodule.map L.toLinearMap
  have hN_map : N.toSubmodule.map L.toLinearMap = N₀ := by
    ext a
    refine ⟨?_, fun ha ↦ ⟨⟨a⟩, ha, rfl⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact hb
  have hcompl_toSub : IsCompl N.toSubmodule S.toSubmodule := by
    refine isCompl_iff.mpr ⟨?_, ?_⟩
    · rw [disjoint_iff, ← LieSubmodule.inf_toSubmodule, hcompl.inf_eq_bot,
        LieSubmodule.bot_toSubmodule]
    · rw [codisjoint_iff, ← LieSubmodule.sup_toSubmodule, hcompl.sup_eq_top,
        LieSubmodule.top_toSubmodule]
  have hcompl₀ : IsCompl N₀ S₀ := by
    simpa [hN_map] using isCompl_map_linearEquiv L hcompl_toSub
  have hS₀_mem : ∀ {a : A}, a ∈ S₀ ↔ (⟨a⟩ : PulledBackA e s hs) ∈ S := by
    intro a
    refine ⟨?_, fun ha ↦ ⟨⟨a⟩, ha, rfl⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact hb
  have hS₀_closed : ∀ {a b : A}, a ∈ S₀ → ⁅a, b⁆ ∈ S₀ := by
    intro a b ha
    let x : sl (Fin n) K := e (lieizationMk K A b)
    have hdiff : s (e.symm x) - b ∈ N₀ := by
      rw [← lieizationMk_eq_iff, PulledBackA.hs_apply hs]
      simp [x]
    have h0 := RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hdiff a
    rw [RightLeibnizRing.lie_sub, sub_eq_zero] at h0
    have hact : ⁅x, (⟨a⟩ : PulledBackA e s hs)⁆ ∈ S := S.lie_mem (hS₀_mem.mp ha)
    have hneg : -⁅a, s (e.symm x)⁆ ∈ S₀ := hS₀_mem.mpr hact
    have hpos : ⁅a, s (e.symm x)⁆ ∈ S₀ := by simpa using S₀.neg_mem hneg
    rwa [← h0]
  let fS : S₀ →ₗ[K] sl (Fin n) K :=
    e.toLinearEquiv.toLinearMap.comp ((lieizationMk K A).toLinearMap.comp S₀.subtype)
  have hfS_bij : Function.Bijective fS := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ⟨a, ha⟩ hfa
      have hlie : lieizationMk K A a = 0 := by
        apply e.injective
        simpa [fS] using hfa
      have haN : a ∈ N₀ := (lieizationMk_eq_zero_iff K A).mp hlie
      have ha0 : a = 0 := (Submodule.mem_bot K).mp
        (hcompl₀.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨haN, ha⟩)
      exact Subtype.ext ha0
    · intro x
      have htop : s (e.symm x) ∈ N₀ ⊔ S₀ := by rw [hcompl₀.sup_eq_top]; trivial
      obtain ⟨n₀, hn₀, a₀, ha₀, hsum⟩ := Submodule.mem_sup.mp htop
      refine ⟨⟨a₀, ha₀⟩, ?_⟩
      have hdiff : a₀ - s (e.symm x) ∈ N₀ := by
        have heq : a₀ - s (e.symm x) = -n₀ := by
          rw [← hsum]
          abel
        rw [heq]
        exact N₀.neg_mem hn₀
      have hlie : lieizationMk K A a₀ = e.symm x := by
        rw [← PulledBackA.hs_apply hs (e.symm x), lieizationMk_eq_iff]
        exact hdiff
      change e (lieizationMk K A a₀) = x
      rw [hlie, e.apply_symm_apply]
  let eS : S₀ ≃ₗ[K] sl (Fin n) K := LinearEquiv.ofBijective fS hfS_bij
  let eN : N₀ ≃ₗ[K] ↥N :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a.val, ha⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Ψlin : RightLeibnizSemidirect (sl (Fin n) K) ↥N ≃ₗ[K] A :=
    (RightLeibnizSemidirect.linearEquivProd K).trans
      ((eS.symm.prodCongr eN.symm).trans (S₀.prodEquivOfIsCompl N₀ hcompl₀.symm))
  have hΨ_apply : ∀ (x : sl (Fin n) K) (v : ↥N),
      Ψlin ⟨x, v⟩ = (eS.symm x : A) + v.1.val := by
    intro x v
    simp [Ψlin, RightLeibnizSemidirect.linearEquivProd_apply,
      Submodule.coe_prodEquivOfIsCompl', eN]
  have heS_lie : ∀ a₁ a₂ : S₀,
      (eS.symm ⁅eS a₁, eS a₂⁆ : A) = ⁅(a₁ : A), (a₂ : A)⁆ := by
    intro a₁ a₂
    let w : S₀ := ⟨⁅(a₁ : A), (a₂ : A)⁆, hS₀_closed a₁.2⟩
    have hw : eS w = ⁅eS a₁, eS a₂⁆ := by
      change e (lieizationMk K A ⁅(a₁ : A), (a₂ : A)⁆) =
        ⁅e (lieizationMk K A a₁), e (lieizationMk K A a₂)⁆
      rw [RightLeibnizHom.map_lie, LieEquiv.map_lie]
    exact congrArg Subtype.val (eS.symm_apply_eq.mpr hw.symm)
  let Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) ↥N) A :=
    { Ψlin with
      map_lie' := fun p q ↦ by
        rcases p with ⟨x₁, v₁⟩
        rcases q with ⟨x₂, v₂⟩
        change Ψlin ⟨⁅x₁, x₂⁆, -⁅x₂, v₁⁆⟩ =
          ⁅Ψlin ⟨x₁, v₁⟩, Ψlin ⟨x₂, v₂⟩⁆
        rw [hΨ_apply, hΨ_apply, hΨ_apply, RightLeibnizRing.add_lie, RightLeibnizRing.lie_add,
          RightLeibnizRing.lie_add]
        have hv₂ : v₂.1.val ∈ N₀ := v₂.2
        rw [RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₂ _,
          RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₂ _, add_zero, add_zero]
        have hfst_eq : (eS.symm ⁅x₁, x₂⁆ : A) =
            ⁅(eS.symm x₁ : A), (eS.symm x₂ : A)⁆ := by
          simpa using heS_lie (eS.symm x₁) (eS.symm x₂)
        have hx₂ : e (lieizationMk K A (eS.symm x₂ : A)) = x₂ := eS.apply_symm_apply x₂
        have hs₂ : (eS.symm x₂ : A) - s (e.symm x₂) ∈ N₀ := by
          rw [← lieizationMk_eq_iff, PulledBackA.hs_apply hs]
          exact e.eq_symm_apply.mpr hx₂
        have hsnd_eq : ⁅v₁.1.val, (eS.symm x₂ : A)⁆ = (-⁅x₂, v₁⁆).1.val := by
          have h0 := RightLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hs₂ v₁.1.val
          rw [RightLeibnizRing.lie_sub, sub_eq_zero] at h0
          rw [h0]
          change ⁅v₁.1.val, s (e.symm x₂)⁆ = -(-⁅v₁.1.val, s (e.symm x₂)⁆)
          rw [neg_neg]
        rw [hfst_eq, hsnd_eq] }
  let Φ : RightLeibnizEquiv K A (RightLeibnizSemidirect (sl (Fin n) K) ↥N) := Ψ.symm
  exact ⟨↥N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Φ,
    IsSimpleRightLeibniz.of_equiv Φ hsimp⟩

end LeviSplitting

end Papers.arxiv_1803_03142
