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
public import Mathlib.Algebra.Lie.Semisimple.Defs

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Right Leibniz Semidirect Products and Simple Leibniz Algebras

Formalization of the right Leibniz semidirect product `G ⋉ V`, two-sided Leibniz ideals, and
the characterization of simplicity for `RightLeibnizSemidirect G V` in Ayupov and Kudaybergenov,
*Local automorphisms on finite-dimensional Lie and Leibniz algebras* (`arXiv:1803.03142`, §3).
-/

public section

namespace Papers.arxiv_1803_03142

universe u v

/-! ### Right Leibniz semidirect product `G ⋉ V` -/

section RightLeibnizSemidirectSection

/-- The right Leibniz semidirect product `G ⋉ V` of a Lie algebra `G` and a `G`-module `V`,
with bracket `⁅(g₁, v₁), (g₂, v₂)⁆ = (⁅g₁, g₂⁆, -⁅g₂, v₁⁆)`. -/
@[ext]
structure RightLeibnizSemidirect (G : Type u) (V : Type v) where
  /-- The Lie-algebra component in `G`. -/
  fst : G
  /-- The module component in `V`. -/
  snd : V

namespace RightLeibnizSemidirect

section Instances

instance instZero {G : Type u} {V : Type v} [Zero G] [Zero V] :
    Zero (RightLeibnizSemidirect G V) :=
  ⟨⟨0, 0⟩⟩

instance instAdd {G : Type u} {V : Type v} [Add G] [Add V] :
    Add (RightLeibnizSemidirect G V) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance instNeg {G : Type u} {V : Type v} [Neg G] [Neg V] :
    Neg (RightLeibnizSemidirect G V) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance instSub {G : Type u} {V : Type v} [Sub G] [Sub V] :
    Sub (RightLeibnizSemidirect G V) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance instSMul {R : Type*} {G : Type u} {V : Type v} [SMul R G] [SMul R V] :
    SMul R (RightLeibnizSemidirect G V) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

instance instBracket {G : Type u} {V : Type v} [Bracket G G] [Bracket G V] [Neg V] :
    Bracket (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V) :=
  ⟨fun x y ↦ ⟨⁅x.fst, y.fst⁆, -⁅y.fst, x.snd⁆⟩⟩

@[simp] theorem zero_fst {G : Type u} {V : Type v} [Zero G] [Zero V] :
    (0 : RightLeibnizSemidirect G V).fst = 0 := by rfl

@[simp] theorem zero_snd {G : Type u} {V : Type v} [Zero G] [Zero V] :
    (0 : RightLeibnizSemidirect G V).snd = 0 := by rfl

@[simp] theorem add_fst {G : Type u} {V : Type v} [Add G] [Add V]
    (x y : RightLeibnizSemidirect G V) : (x + y).fst = x.fst + y.fst := by rfl

@[simp] theorem add_snd {G : Type u} {V : Type v} [Add G] [Add V]
    (x y : RightLeibnizSemidirect G V) : (x + y).snd = x.snd + y.snd := by rfl

@[simp] theorem neg_fst {G : Type u} {V : Type v} [Neg G] [Neg V]
    (x : RightLeibnizSemidirect G V) : (-x).fst = -x.fst := by rfl

@[simp] theorem neg_snd {G : Type u} {V : Type v} [Neg G] [Neg V]
    (x : RightLeibnizSemidirect G V) : (-x).snd = -x.snd := by rfl

@[simp] theorem sub_fst {G : Type u} {V : Type v} [Sub G] [Sub V]
    (x y : RightLeibnizSemidirect G V) : (x - y).fst = x.fst - y.fst := by rfl

@[simp] theorem sub_snd {G : Type u} {V : Type v} [Sub G] [Sub V]
    (x y : RightLeibnizSemidirect G V) : (x - y).snd = x.snd - y.snd := by rfl

@[simp] theorem smul_fst {R : Type*} {G : Type u} {V : Type v} [SMul R G] [SMul R V]
    (r : R) (x : RightLeibnizSemidirect G V) : (r • x).fst = r • x.fst := by rfl

@[simp] theorem smul_snd {R : Type*} {G : Type u} {V : Type v} [SMul R G] [SMul R V]
    (r : R) (x : RightLeibnizSemidirect G V) : (r • x).snd = r • x.snd := by rfl

@[simp] theorem bracket_fst {G : Type u} {V : Type v} [Bracket G G] [Bracket G V] [Neg V]
    (x y : RightLeibnizSemidirect G V) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := by rfl

@[simp] theorem bracket_snd {G : Type u} {V : Type v} [Bracket G G] [Bracket G V] [Neg V]
    (x y : RightLeibnizSemidirect G V) : ⁅x, y⁆.snd = -⁅y.fst, x.snd⁆ := by rfl

instance instAddCommGroup {G : Type u} {V : Type v} [AddCommGroup G] [AddCommGroup V] :
    AddCommGroup (RightLeibnizSemidirect G V) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule {R : Type*} {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] :
    Module R (RightLeibnizSemidirect G V) where
  one_smul _ := by ext <;> exact one_smul _ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul _ _

instance instRightLeibnizRing {G : Type u} {V : Type v} [LieRing G] [AddCommGroup V]
    [LieRingModule G V] : RightLeibnizRing (RightLeibnizSemidirect G V) where
  add_lie _ _ _ := by
    ext
    · exact add_lie _ _ _
    · simp only [bracket_snd, add_snd, lie_add, neg_add]
  lie_add _ _ _ := by
    ext
    · exact lie_add _ _ _
    · simp only [bracket_snd, add_fst, add_snd, add_lie, neg_add]
  lie_leibniz x y z := by
    ext
    · simp only [bracket_fst, sub_fst]
      rw [leibniz_lie, ← lie_skew ⁅x.fst, z.fst⁆ y.fst, sub_neg_eq_add]
    · simp only [bracket_snd, bracket_fst, sub_snd, lie_neg, neg_neg]
      rw [leibniz_lie, ← lie_skew z.fst y.fst, neg_lie]
      abel

instance instRightLeibnizAlgebra {R : Type*} {G : Type u} {V : Type v} [CommRing R]
    [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V]
    [LieModule R G V] : RightLeibnizAlgebra R (RightLeibnizSemidirect G V) where
  smul_lie r x y := by ext <;> simp [smul_lie]
  lie_smul r x y := by ext <;> simp [lie_smul]

/-- Underlying `R`-linear equivalence between `RightLeibnizSemidirect G V` and `G × V`. -/
def linearEquivProd (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] :
    RightLeibnizSemidirect G V ≃ₗ[R] G × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquivProd_apply (R : Type*) {G : Type u} {V : Type v} [Semiring R]
    [AddCommGroup G] [AddCommGroup V] [Module R G] [Module R V]
    (x : RightLeibnizSemidirect G V) :
    linearEquivProd R x = (x.fst, x.snd) := by
  rfl

@[simp] theorem linearEquivProd_symm_apply (R : Type*) {G : Type u} {V : Type v} [Semiring R]
    [AddCommGroup G] [AddCommGroup V] [Module R G] [Module R V] (p : G × V) :
    (linearEquivProd R).symm p = ⟨p.1, p.2⟩ := by
  rfl

instance instModuleFinite {R : Type*} {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] [Module.Finite R G] [Module.Finite R V] :
    Module.Finite R (RightLeibnizSemidirect G V) :=
  Module.Finite.equiv (linearEquivProd R).symm

end Instances

section Maps

/-- Canonical inclusion of `G` into `RightLeibnizSemidirect G V`. -/
def inl (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G] [AddCommGroup V]
    [Module R G] [Module R V] : G →ₗ[R] RightLeibnizSemidirect G V where
  toFun g := ⟨g, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional expansion of `inl`. -/
theorem inl_def (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (g : G) :
    inl R (V := V) g = ⟨g, 0⟩ := by
  rfl

@[simp] theorem inl_fst (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (g : G) :
    (inl R (V := V) g).fst = g := by
  rfl

@[simp] theorem inl_snd (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (g : G) :
    (inl R (V := V) g).snd = 0 := by
  rfl

theorem inl_injective (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] :
    Function.Injective (inl R (G := G) (V := V)) :=
  fun _ _ h ↦ congrArg fst h

@[simp] theorem inl_lie (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V]
    (g₁ g₂ : G) :
    ⁅inl R (V := V) g₁, inl R (V := V) g₂⁆ = inl R ⁅g₁, g₂⁆ := by
  ext <;> simp

/-- Canonical inclusion of `V` into `RightLeibnizSemidirect G V`. -/
def inr (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G] [AddCommGroup V]
    [Module R G] [Module R V] : V →ₗ[R] RightLeibnizSemidirect G V where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional expansion of `inr`. -/
theorem inr_def (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (v : V) :
    inr R (G := G) v = ⟨0, v⟩ := by
  rfl

@[simp] theorem inr_fst (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (v : V) :
    (inr R (G := G) v).fst = 0 := by
  rfl

@[simp] theorem inr_snd (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (v : V) :
    (inr R (G := G) v).snd = v := by
  rfl

theorem inr_injective (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] :
    Function.Injective (inr R (G := G) (V := V)) :=
  fun _ _ h ↦ congrArg snd h

@[simp] theorem lie_inr (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V]
    (x : RightLeibnizSemidirect G V) (v : V) :
    ⁅x, inr R (G := G) v⁆ = 0 := by
  ext <;> simp

@[simp] theorem inr_lie_inl (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V]
    (v : V) (g : G) :
    ⁅inr R (G := G) v, inl R (V := V) g⁆ = inr R (-⁅g, v⁆) := by
  ext <;> simp

/-- Canonical projection `RightLeibnizSemidirect G V → G` as a right Leibniz homomorphism. -/
def fstHom (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G] [LieAlgebra R G]
    [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V] :
    RightLeibnizHom R (RightLeibnizSemidirect G V) G where
  toFun := fst
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' _ _ := by simp

@[simp] theorem fstHom_apply (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V]
    (x : RightLeibnizSemidirect G V) :
    fstHom R x = x.fst := by
  rfl

theorem fstHom_inl (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V]
    (g : G) :
    fstHom R (inl R (V := V) g) = g := by
  rfl

theorem fstHom_inr (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V]
    (v : V) :
    fstHom R (inr R (G := G) v) = 0 := by
  rfl

/-- Decomposition of any element of `RightLeibnizSemidirect G V` into its `G` and `V` parts. -/
theorem inl_fst_add_inr_snd (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (x : RightLeibnizSemidirect G V) :
    inl R x.fst + inr R x.snd = x := by
  ext <;> simp

/-- Membership in `LinearMap.range (inr R)` characterizes elements with zero `fst` component. -/
theorem mem_range_inr_iff (R : Type*) {G : Type u} {V : Type v} [Semiring R] [AddCommGroup G]
    [AddCommGroup V] [Module R G] [Module R V] (x : RightLeibnizSemidirect G V) :
    x ∈ LinearMap.range (inr R (G := G) (V := V)) ↔ x.fst = 0 := by
  refine ⟨?_, fun hx ↦ ⟨x.snd, by ext <;> simp [hx]⟩⟩
  rintro ⟨v, rfl⟩
  simp

/-- The range of `inr R` equals the kernel of `fstHom R`. -/
theorem range_inr_eq_ker_fstHom (R : Type*) {G : Type u} {V : Type v} [CommRing R] [LieRing G]
    [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V] :
    LinearMap.range (inr R (G := G) (V := V)) =
      LinearMap.ker (fstHom R (G := G) (V := V)).toLinearMap := by
  ext x
  rw [mem_range_inr_iff, LinearMap.mem_ker, RightLeibnizHom.coe_toLinearMap, fstHom_apply]

end Maps

end RightLeibnizSemidirect

section LeibnizIdealsAndSimple

/-- A submodule `J` of a right Leibniz `R`-algebra `A` is a *two-sided Leibniz ideal* if it is
stable under bracketing on both the right and the left by elements of `A`. -/
def IsRightLeibnizIdeal (R : Type*) {A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (J : Submodule R A) : Prop :=
  (∀ a ∈ J, ∀ x : A, ⁅a, x⁆ ∈ J) ∧ ∀ x : A, ∀ a ∈ J, ⁅x, a⁆ ∈ J

/-- Definitional unfolding of `IsRightLeibnizIdeal`. -/
theorem isRightLeibnizIdeal_def (R : Type*) {A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (J : Submodule R A) :
    IsRightLeibnizIdeal R J =
      ((∀ a ∈ J, ∀ x : A, ⁅a, x⁆ ∈ J) ∧ ∀ x : A, ∀ a ∈ J, ⁅x, a⁆ ∈ J) := by
  rfl

/-- Characterization of `IsRightLeibnizIdeal`. -/
@[simp]
theorem isRightLeibnizIdeal_iff (R : Type*) {A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] {J : Submodule R A} :
    IsRightLeibnizIdeal R J ↔
      (∀ a ∈ J, ∀ x : A, ⁅a, x⁆ ∈ J) ∧ ∀ x : A, ∀ a ∈ J, ⁅x, a⁆ ∈ J := by
  rfl

/-- The bottom submodule is a right Leibniz ideal. -/
theorem isRightLeibnizIdeal_bot (R : Type*) {A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : IsRightLeibnizIdeal R (⊥ : Submodule R A) := by
  rw [isRightLeibnizIdeal_iff]
  refine ⟨fun a ha x ↦ ?_, fun x a ha ↦ ?_⟩ <;> simp_all

/-- The top submodule is a right Leibniz ideal. -/
theorem isRightLeibnizIdeal_top (R : Type*) {A : Type*} [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : IsRightLeibnizIdeal R (⊤ : Submodule R A) := by
  rw [isRightLeibnizIdeal_iff]
  exact ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The Leibniz kernel `RightLeibnizAlgebra.leibnizKernel R A` is a two-sided Leibniz ideal. -/
theorem isRightLeibnizIdeal_leibnizKernel (R : Type*) (A : Type*) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] :
    IsRightLeibnizIdeal R (RightLeibnizAlgebra.leibnizKernel R A) := by
  rw [isRightLeibnizIdeal_iff]
  exact ⟨fun _ ha y ↦ RightLeibnizAlgebra.lie_mem_leibnizKernel_right ha y,
    fun x _ ha ↦ RightLeibnizAlgebra.lie_mem_leibnizKernel_left x ha⟩

/-- A right Leibniz `R`-algebra `A` is a (non-Lie) *simple Leibniz algebra* if `A` is
nontrivial, its Leibniz kernel `I` is a proper nonzero ideal (`I ≠ ⊥`, `I ≠ ⊤`), the liezation
`A / I` is non-abelian, and `I` is the unique nontrivial proper two-sided ideal of `A`. -/
def IsSimpleRightLeibniz (R : Type*) (A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : Prop :=
  Nontrivial A ∧
    RightLeibnizAlgebra.leibnizKernel R A ≠ ⊥ ∧
    RightLeibnizAlgebra.leibnizKernel R A ≠ ⊤ ∧
    ¬ (∀ x y : A, ⁅x, y⁆ ∈ RightLeibnizAlgebra.leibnizKernel R A) ∧
    ∀ J : Submodule R A, IsRightLeibnizIdeal R J →
      J = ⊥ ∨ J = RightLeibnizAlgebra.leibnizKernel R A ∨ J = ⊤

/-- Definitional unfolding of `IsSimpleRightLeibniz`. -/
theorem isSimpleRightLeibniz_def (R : Type*) (A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    IsSimpleRightLeibniz R A =
      (Nontrivial A ∧
        RightLeibnizAlgebra.leibnizKernel R A ≠ ⊥ ∧
        RightLeibnizAlgebra.leibnizKernel R A ≠ ⊤ ∧
        ¬ (∀ x y : A, ⁅x, y⁆ ∈ RightLeibnizAlgebra.leibnizKernel R A) ∧
        ∀ J : Submodule R A, IsRightLeibnizIdeal R J →
          J = ⊥ ∨ J = RightLeibnizAlgebra.leibnizKernel R A ∨ J = ⊤) := by
  rfl

/-- Characterization of `IsSimpleRightLeibniz`. -/
@[simp]
theorem isSimpleRightLeibniz_iff (R : Type*) (A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    IsSimpleRightLeibniz R A ↔
      Nontrivial A ∧
        RightLeibnizAlgebra.leibnizKernel R A ≠ ⊥ ∧
        RightLeibnizAlgebra.leibnizKernel R A ≠ ⊤ ∧
        ¬ (∀ x y : A, ⁅x, y⁆ ∈ RightLeibnizAlgebra.leibnizKernel R A) ∧
        ∀ J : Submodule R A, IsRightLeibnizIdeal R J →
          J = ⊥ ∨ J = RightLeibnizAlgebra.leibnizKernel R A ∨ J = ⊤ := by
  rfl

open RightLeibnizSemidirect in
/-- The Leibniz kernel of `RightLeibnizSemidirect G V` is always contained in `range (inr R)`. -/
theorem leibnizKernel_rightLeibnizSemidirect_le_range_inr (R : Type*) {G : Type u} {V : Type v}
    [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    [LieRingModule G V] [LieModule R G V] :
    RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) ≤
      LinearMap.range (inr R (G := G) (V := V)) := by
  rw [RightLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
  rintro y ⟨x, rfl⟩
  rw [SetLike.mem_coe, mem_range_inr_iff, bracket_fst, lie_self]

open RightLeibnizSemidirect in
/-- The range of `inr R` is a two-sided Leibniz ideal of `RightLeibnizSemidirect G V`. -/
theorem isRightLeibnizIdeal_range_inr (R : Type*) {G : Type u} {V : Type v} [CommRing R]
    [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V] [LieRingModule G V]
    [LieModule R G V] :
    IsRightLeibnizIdeal R (LinearMap.range (inr R (G := G) (V := V))) := by
  rw [isRightLeibnizIdeal_iff]
  refine ⟨fun a ha x ↦ ?_, fun x a ha ↦ ?_⟩
  · rw [mem_range_inr_iff] at ha ⊢
    simp [ha]
  · rw [mem_range_inr_iff] at ha
    obtain ⟨v, hv⟩ : ∃ v : V, inr R v = a := ⟨a.snd, by ext <;> simp [ha]⟩
    rw [← hv, lie_inr]
    exact Submodule.zero_mem _

open RightLeibnizSemidirect in
/-- For an irreducible nontrivial `G`-module `V`, the Leibniz kernel of `G ⋉ V` coincides with
`range (inr R)`. -/
theorem leibnizKernel_rightLeibnizSemidirect_eq_range_inr (R : Type*) {G : Type u} {V : Type v}
    [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    [LieRingModule G V] [LieModule R G V] [LieModule.IsIrreducible R G V]
    (hnt : ¬ LieModule.IsTrivial G V) :
    RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)) := by
  refine le_antisymm (leibnizKernel_rightLeibnizSemidirect_le_range_inr R) ?_
  let W : LieSubmodule R G V :=
    { (RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V)).comap
        (inr R (G := G) (V := V)) with
      lie_mem := fun {g v} hv ↦ by
        change inr R (G := G) v ∈
          RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) at hv
        change inr R (G := G) ⁅g, v⁆ ∈
          RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V)
        have hbr := RightLeibnizAlgebra.lie_mem_leibnizKernel_right hv (inl R g)
        rw [inr_lie_inl] at hbr
        simpa using (RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V)).neg_mem hbr }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hWbot
    apply hnt
    refine ⟨fun g v ↦ ?_⟩
    have hmem : ⁅(⟨g, v⟩ : RightLeibnizSemidirect G V), ⟨g, v⟩⁆ ∈
        RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) :=
      RightLeibnizAlgebra.lie_self_mem_leibnizKernel (⟨g, v⟩ : RightLeibnizSemidirect G V)
    have heq : ⁅(⟨g, v⟩ : RightLeibnizSemidirect G V), ⟨g, v⟩⁆ = inr R (-⁅g, v⁆) := by
      ext <;> simp
    rw [heq] at hmem
    have hvW : -⁅g, v⁆ ∈ W := hmem
    rw [hWbot] at hvW
    exact neg_eq_zero.mp hvW
  have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne_bot
  rintro x ⟨v, rfl⟩
  have hvW : v ∈ W := by rw [hW_top]; trivial
  exact hvW

open RightLeibnizSemidirect in
/-- If `RightLeibnizSemidirect G V` is simple, its Leibniz kernel is `range (inr R)`. -/
theorem IsSimpleRightLeibniz.leibnizKernel_rightLeibnizSemidirect_eq_range_inr {R : Type*}
    {G : Type u} {V : Type v} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V]
    [Module R V] [LieRingModule G V] [LieModule R G V]
    (h : IsSimpleRightLeibniz R (RightLeibnizSemidirect G V)) :
    RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)) := by
  rw [isSimpleRightLeibniz_iff] at h
  rcases h with ⟨_, hker_bot, _, hnot_ab, hideal⟩
  rcases hideal (LinearMap.range (inr R (G := G) (V := V)))
      (isRightLeibnizIdeal_range_inr R) with hbot | heq | htop
  · exfalso
    apply hker_bot
    exact le_bot_iff.mp ((leibnizKernel_rightLeibnizSemidirect_le_range_inr R).trans hbot.le)
  · exact heq.symm
  · exfalso
    apply hnot_ab
    intro x y
    have hy : y.fst = 0 := by rw [← mem_range_inr_iff R, htop]; trivial
    have h0 : ⁅x, y⁆ = 0 := by
      ext <;> simp [hy]
    rw [h0]
    exact Submodule.zero_mem _

open RightLeibnizSemidirect in
/-- If `RightLeibnizSemidirect G V` is simple, then `V` is a nontrivial `G`-module. -/
theorem IsSimpleRightLeibniz.not_isTrivial_rightLeibnizSemidirect {R : Type*} {G : Type u}
    {V : Type v} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    [LieRingModule G V] [LieModule R G V]
    (h : IsSimpleRightLeibniz R (RightLeibnizSemidirect G V)) :
    ¬ LieModule.IsTrivial G V := by
  rw [isSimpleRightLeibniz_iff] at h
  rcases h with ⟨_, hker_bot, _, _, _⟩
  intro htriv
  apply hker_bot
  rw [RightLeibnizAlgebra.leibnizKernel_eq_bot_iff]
  intro x
  ext <;> simp [htriv.trivial]

open RightLeibnizSemidirect in
/-- If `RightLeibnizSemidirect G V` is simple, then `V` is an irreducible `G`-module. -/
theorem IsSimpleRightLeibniz.isIrreducible_rightLeibnizSemidirect {R : Type*} {G : Type u}
    {V : Type v} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    [LieRingModule G V] [LieModule R G V]
    (h : IsSimpleRightLeibniz R (RightLeibnizSemidirect G V)) :
    LieModule.IsIrreducible R G V := by
  have hker_eq := h.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
  rw [isSimpleRightLeibniz_iff] at h
  rcases h with ⟨_, hker_bot, hker_top, _, hideal⟩
  have hV_nt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hker_bot
    rw [hker_eq, eq_bot_iff]
    rintro x ⟨v, rfl⟩
    simp [Subsingleton.elim v 0]
  refine LieModule.IsIrreducible.mk fun N hNbot ↦ ?_
  let J : Submodule R (RightLeibnizSemidirect G V) :=
    N.toSubmodule.map (inr R (G := G) (V := V))
  have hJ_ideal : IsRightLeibnizIdeal R J := by
    rw [isRightLeibnizIdeal_iff]
    refine ⟨?_, ?_⟩
    · rintro a ⟨w, hw, rfl⟩ x
      refine ⟨-⁅x.fst, w⁆, N.neg_mem (N.lie_mem hw), ?_⟩
      ext <;> simp
    · rintro x a ⟨w, hw, rfl⟩
      rw [lie_inr]
      exact Submodule.zero_mem _
  rcases hideal J hJ_ideal with hJbot | hJker | hJtop
  · exfalso
    apply hNbot
    rw [eq_bot_iff]
    intro w hw
    have hwJ : inr R (G := G) w ∈ J := ⟨w, hw, rfl⟩
    rw [hJbot] at hwJ
    exact inr_injective R (hwJ.trans (map_zero (inr R)).symm)
  · rw [eq_top_iff]
    intro v _
    have hvker : inr R (G := G) v ∈
        RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) := by
      rw [hker_eq]
      exact ⟨v, rfl⟩
    rw [← hJker] at hvker
    rcases hvker with ⟨w, hw, hweq⟩
    rwa [← inr_injective R hweq]
  · exfalso
    apply hker_top
    rw [hker_eq, eq_top_iff]
    intro x _
    have hxJ : x ∈ J := by rw [hJtop]; trivial
    rcases hxJ with ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩

open RightLeibnizSemidirect in
/-- If `RightLeibnizSemidirect G V` is simple, then `G` is a simple Lie algebra. -/
theorem IsSimpleRightLeibniz.isSimple_rightLeibnizSemidirect {R : Type*} {G : Type u}
    {V : Type v} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup V] [Module R V]
    [LieRingModule G V] [LieModule R G V]
    (h : IsSimpleRightLeibniz R (RightLeibnizSemidirect G V)) :
    LieAlgebra.IsSimple R G := by
  have hker_eq := h.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
  rw [isSimpleRightLeibniz_iff] at h
  rcases h with ⟨_, hker_bot, _, hnot_ab, hideal⟩
  refine ⟨fun I ↦ ?_, fun hab ↦ hnot_ab fun x y ↦ ?_⟩
  · let J : Submodule R (RightLeibnizSemidirect G V) :=
      I.toSubmodule.comap (fstHom R (G := G) (V := V)).toLinearMap
    have hJ_ideal : IsRightLeibnizIdeal R J := by
      rw [isRightLeibnizIdeal_iff]
      refine ⟨fun a ha x ↦ ?_, fun x a ha ↦ ?_⟩
      · change ⁅a, x⁆.fst ∈ I
        rw [bracket_fst, ← lie_skew]
        exact I.neg_mem (I.lie_mem ha)
      · change ⁅x, a⁆.fst ∈ I
        rw [bracket_fst]
        exact I.lie_mem ha
    have hrange_le : LinearMap.range (inr R (G := G) (V := V)) ≤ J := by
      rintro x ⟨v, rfl⟩
      change (inr R (G := G) v).fst ∈ I
      simp
    rcases hideal J hJ_ideal with hJbot | hJker | hJtop
    · exfalso
      apply hker_bot
      rw [hker_eq]
      exact le_bot_iff.mp (hrange_le.trans hJbot.le)
    · left
      rw [eq_bot_iff]
      intro g hg
      have hgJ : inl R (V := V) g ∈ J := by change (inl R (V := V) g).fst ∈ I; simpa using hg
      rw [hJker, hker_eq, mem_range_inr_iff] at hgJ
      simpa using hgJ
    · right
      rw [eq_top_iff]
      intro g _
      have hgJ : inl R (V := V) g ∈ J := by rw [hJtop]; trivial
      change (inl R (V := V) g).fst ∈ I at hgJ
      simpa using hgJ
  · rw [hker_eq, mem_range_inr_iff, bracket_fst, hab.trivial]

open RightLeibnizSemidirect in
/-- For a simple Lie algebra `G` and an irreducible `G`-module `V`, `G ⋉ V` is a simple
right Leibniz algebra if and only if the `G`-action on `V` is nontrivial. -/
theorem isSimpleRightLeibniz_rightLeibnizSemidirect_iff {K : Type*} {G : Type u} {V : Type v}
    [Field K] [LieRing G] [LieAlgebra K G] [AddCommGroup V] [Module K V]
    [LieRingModule G V] [LieModule K G V]
    (hG : LieAlgebra.IsSimple K G) (hV : LieModule.IsIrreducible K G V) :
    IsSimpleRightLeibniz K (RightLeibnizSemidirect G V) ↔ ¬ LieModule.IsTrivial G V := by
  have : LieAlgebra.IsSimple K G := hG
  have : LieModule.IsIrreducible K G V := hV
  refine ⟨fun h ↦ h.not_isTrivial_rightLeibnizSemidirect, fun hnt ↦ ?_⟩
  have hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V) =
      LinearMap.range (inr K (G := G) (V := V)) :=
    leibnizKernel_rightLeibnizSemidirect_eq_range_inr K hnt
  have hker_ne_bot : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V) ≠ ⊥ := by
    intro hbot
    apply hnt
    refine ⟨fun g v ↦ ?_⟩
    have hmem : ⁅(⟨g, v⟩ : RightLeibnizSemidirect G V), ⟨g, v⟩⁆ ∈
        RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V) :=
      RightLeibnizAlgebra.lie_self_mem_leibnizKernel (⟨g, v⟩ : RightLeibnizSemidirect G V)
    rw [hbot] at hmem
    have h0 :
        ⁅(⟨g, v⟩ : RightLeibnizSemidirect G V), (⟨g, v⟩ : RightLeibnizSemidirect G V)⁆ =
          (0 : RightLeibnizSemidirect G V) := by
      simpa using hmem
    have hsnd := congrArg snd h0
    simpa using hsnd
  have hG_nontriv : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact LieAlgebra.IsSimple.non_abelian (R := K) (L := G) ⟨fun x y ↦ Subsingleton.elim _ 0⟩
  have hV_nontriv : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnt
    exact ⟨fun g v ↦ Subsingleton.elim _ 0⟩
  have hL_nontriv : Nontrivial (RightLeibnizSemidirect G V) := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    exact ⟨⟨inr K v₀, 0, fun h ↦ hv₀ (congrArg snd h)⟩⟩
  have hker_ne_top : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V) ≠ ⊤ := by
    intro htop
    obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
    have hmem : inl K (V := V) g₀ ∈
        RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V) := by
      rw [htop]; trivial
    rw [hker, mem_range_inr_iff, inl_fst] at hmem
    exact hg₀ hmem
  have hnot_ab :
      ¬ (∀ x y : RightLeibnizSemidirect G V,
        ⁅x, y⁆ ∈ RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect G V)) := by
    intro hall
    apply LieAlgebra.IsSimple.non_abelian (R := K) (L := G)
    refine ⟨fun g₁ g₂ ↦ ?_⟩
    have hmem := hall (inl K (V := V) g₁) (inl K (V := V) g₂)
    rw [hker, mem_range_inr_iff, bracket_fst, inl_fst, inl_fst] at hmem
    exact hmem
  rw [isSimpleRightLeibniz_iff]
  refine ⟨hL_nontriv, hker_ne_bot, hker_ne_top, hnot_ab, fun J hJ ↦ ?_⟩
  rw [isRightLeibnizIdeal_iff] at hJ
  let I : LieIdeal K G :=
    { J.map (fstHom K (G := G) (V := V)).toLinearMap with
      lie_mem := fun {g₁ g₂} hg₂ ↦ by
        rcases hg₂ with ⟨x, hx, rfl⟩
        exact ⟨⁅inl K g₁, x⁆, hJ.2 (inl K g₁) x hx, by simp⟩ }
  let W : LieSubmodule K G V :=
    { J.comap (inr K (G := G) (V := V)) with
      lie_mem := fun {g v} hv ↦ by
        change inr K (G := G) v ∈ J at hv
        change inr K (G := G) ⁅g, v⁆ ∈ J
        have hbr := hJ.1 (inr K v) hv (inl K g)
        rw [inr_lie_inl] at hbr
        simpa using J.neg_mem hbr }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K) (L := G) I with hIbot | hItop
  · have hJle : J ≤ LinearMap.range (inr K (G := G) (V := V)) := by
      intro x hx
      rw [mem_range_inr_iff]
      have hxI : x.fst ∈ I := ⟨x, hx, rfl⟩
      rw [hIbot] at hxI
      exact hxI
    rcases IsSimpleOrder.eq_bot_or_eq_top W with hWbot | hWtop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hfst : x.fst = 0 := (mem_range_inr_iff K x).mp (hJle hx)
      have hx_eq : inr K (G := G) x.snd = x := by ext <;> simp [hfst]
      have hsnd : x.snd ∈ W := by
        change inr K (G := G) x.snd ∈ J
        rwa [hx_eq]
      rw [hWbot] at hsnd
      have hsnd0 : x.snd = 0 := hsnd
      ext <;> simp [hfst, hsnd0]
    · right; left
      rw [hker]
      refine le_antisymm hJle ?_
      rintro x ⟨v, rfl⟩
      have hvW : v ∈ W := by rw [hWtop]; trivial
      exact hvW
  · have hW_ne_bot : W ≠ ⊥ := by
      intro hWbot
      apply hnt
      refine ⟨fun g v ↦ ?_⟩
      have hgI : g ∈ I := by rw [hItop]; trivial
      rcases hgI with ⟨a, haJ, rfl⟩
      have hbr : ⁅inr K (G := G) v, a⁆ ∈ J := hJ.2 (inr K v) a haJ
      have heq : ⁅inr K (G := G) v, a⁆ = inr K (-⁅a.fst, v⁆) := by ext <;> simp
      rw [heq] at hbr
      have hvW : -⁅a.fst, v⁆ ∈ W := hbr
      rw [hWbot] at hvW
      exact neg_eq_zero.mp hvW
    have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne_bot
    have hrange_le : LinearMap.range (inr K (G := G) (V := V)) ≤ J := by
      rintro x ⟨v, rfl⟩
      have hvW : v ∈ W := by rw [hW_top]; trivial
      exact hvW
    right; right
    rw [eq_top_iff]
    intro y _
    have hyI : y.fst ∈ I := by rw [hItop]; trivial
    rcases hyI with ⟨x, hxJ, hxfst⟩
    change x.fst = y.fst at hxfst
    have hyx : y - x ∈ LinearMap.range (inr K (G := G) (V := V)) := by
      rw [mem_range_inr_iff, sub_fst, hxfst, sub_self]
    have hyxJ := hrange_le hyx
    simpa using J.add_mem hyxJ hxJ

end LeibnizIdealsAndSimple

end RightLeibnizSemidirectSection

end Papers.arxiv_1803_03142
