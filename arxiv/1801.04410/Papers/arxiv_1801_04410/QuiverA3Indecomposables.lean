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
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Papers.arxiv_1801_04410.QuiverA3Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RepresentationTheory.Quiver.Representation.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple

import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Indecomposable Representations of `Q₃` (`1 ← 2 → 3`) (arXiv:1801.04410v3, Example 3.9)

## Main declarations

1. `prop_of_retract_of_isWeakSerreClass`, `prop_biproduct_of_isWeakSerreClass`,
   `mem_of_ambient_biproduct`, `mem_ambient_biproduct`: retract and biproduct closure.
2. `q3S1`, `q3S3`, `q3P2`, `q3M23`, `q3M21`, `q3S2`, `q3Indec`, `not_nonempty_q3Indec_iso`: the
   six pairwise non-isomorphic indecomposables of `Q₃`.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 (`494-499`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe u v

/-! ### 1. Retract and Biproduct Closure of Wide Subcategories -/

section RetractAndBiproduct

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Any wide subcategory (`IsWeakSerreClass`) in an abelian category is closed under retracts:
if `r : Retract X Y` and `P Y`, then `X ≅ kernel (𝟙 Y - r.r ≫ r.i)` lies in `P`. -/
theorem prop_of_retract_of_isWeakSerreClass (P : ObjectProperty C) [P.IsWeakSerreClass]
    {X Y : C} (r : Retract X Y) (hY : P Y) : P X := by
  let e : Y ⟶ Y := 𝟙 Y - r.r ≫ r.i
  have he : r.i ≫ e = 0 := by
    simp only [e, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, r.retract,
      Category.id_comp, sub_self]
  let kf : KernelFork e := KernelFork.ofι r.i he
  have hkf : IsLimit kf := KernelFork.IsLimit.ofι _ _
    (fun s hs ↦ s ≫ r.r)
    (fun s hs ↦ by
      have hs' : s - (s ≫ r.r) ≫ r.i = 0 := by
        simpa [e, Preadditive.comp_sub, Category.assoc] using hs
      exact (sub_eq_zero.mp hs').symm)
    (fun s _ m hm ↦ by
      have hm' : m ≫ r.i = s := hm
      calc m = m ≫ (r.i ≫ r.r) := by rw [r.retract, Category.comp_id]
        _ = (m ≫ r.i) ≫ r.r := (Category.assoc _ _ _).symm
        _ = s ≫ r.r := by rw [hm'])
  exact P.prop_of_isLimit_kernelFork hkf hY hY

local instance instIsStableUnderRetractsOfIsWeakSerreClass (P : ObjectProperty C)
    [P.IsWeakSerreClass] : P.IsStableUnderRetracts where
  of_retract r hY := prop_of_retract_of_isWeakSerreClass P r hY

/-- A wide subcategory contains the left summand of any binary biproduct in it. -/
theorem prop_of_biprod_left (P : ObjectProperty C) [P.IsWeakSerreClass] {X Y : C}
    (h : P (X ⊞ Y)) : P X :=
  ObjectProperty.IsStableUnderRetracts.of_biprod_left P h

/-- A wide subcategory contains the right summand of any binary biproduct in it. -/
theorem prop_of_biprod_right (P : ObjectProperty C) [P.IsWeakSerreClass] {X Y : C}
    (h : P (X ⊞ Y)) : P Y :=
  ObjectProperty.IsStableUnderRetracts.of_biprod_right P h

/-- A wide subcategory contains every summand of any finite biproduct in it. -/
theorem prop_of_biproduct (P : ObjectProperty C) [P.IsWeakSerreClass] {J : Type*}
    (F : J → C) [HasBiproduct F] (h : P (⨁ F)) (j : J) : P (F j) :=
  ObjectProperty.IsStableUnderRetracts.of_biproduct P F h j

/-- A wide subcategory is closed under finite biproducts. -/
theorem prop_biproduct_of_isWeakSerreClass (P : ObjectProperty C) [P.IsWeakSerreClass]
    {J : Type*} [Finite J] (F : J → C) [HasBiproduct F] (hF : ∀ j, P (F j)) : P (⨁ F) := by
  let F' : J → P.FullSubcategory := fun j ↦ ⟨F j, hF j⟩
  have hFB : HasFiniteBiproducts P.FullSubcategory :=
    ObjectProperty.hasFiniteBiproducts_fullSubcategory_of_isWeakSerreClass P
  have : HasBiproductsOfShape J P.FullSubcategory :=
    @Limits.hasBiproductsOfShape_finite _ _ _ _ hFB _
  have : HasBiproduct F' := inferInstance
  have iso : P.ι.obj (⨁ F') ≅ ⨁ F := P.ι.mapBiproduct F'
  exact P.prop_of_iso iso (⨁ F').property

/-- A wide subcategory `𝒞` on a weak Serre subcategory `P.FullSubcategory` contains every
summand of a finite biproduct in `𝒞` (lifting the ambient biproduct in `C`). -/
theorem mem_of_ambient_biproduct (P : ObjectProperty C) [P.IsWeakSerreClass]
    (𝒞 : ObjectProperty P.FullSubcategory) [𝒞.IsWeakSerreClass]
    {J : Type*} [Finite J] (F : J → P.FullSubcategory) [HasBiproduct fun j ↦ (F j).obj]
    (e : ∃ (X : P.FullSubcategory), 𝒞 X ∧ Nonempty (X.obj ≅ ⨁ (fun j ↦ (F j).obj))) (j : J) :
    𝒞 (F j) := by
  obtain ⟨X, hX, ⟨eX⟩⟩ := e
  have hFB : HasFiniteBiproducts P.FullSubcategory :=
    ObjectProperty.hasFiniteBiproducts_fullSubcategory_of_isWeakSerreClass P
  have : HasBiproductsOfShape J P.FullSubcategory :=
    @Limits.hasBiproductsOfShape_finite _ _ _ _ hFB _
  have : HasBiproduct F := inferInstance
  have e' : X ≅ ⨁ F := P.fullyFaithfulι.preimageIso (eX ≪≫ (P.ι.mapBiproduct F).symm)
  exact ObjectProperty.IsStableUnderRetracts.of_biproduct 𝒞 F (𝒞.prop_of_iso e' hX) j

/-- A wide subcategory `𝒞` on a weak Serre subcategory `P.FullSubcategory` is closed under
ambient finite biproducts whose summands lie in `𝒞`. -/
theorem mem_ambient_biproduct (P : ObjectProperty C) [P.IsWeakSerreClass]
    (𝒞 : ObjectProperty P.FullSubcategory) [𝒞.IsWeakSerreClass]
    {J : Type*} [Finite J] (F : J → P.FullSubcategory) [HasBiproduct fun j ↦ (F j).obj]
    (hF : ∀ j, 𝒞 (F j)) (Y : P.FullSubcategory) (eY : Y.obj ≅ ⨁ (fun j ↦ (F j).obj)) :
    𝒞 Y := by
  have hFB : HasFiniteBiproducts P.FullSubcategory :=
    ObjectProperty.hasFiniteBiproducts_fullSubcategory_of_isWeakSerreClass P
  have : HasBiproductsOfShape J P.FullSubcategory :=
    @Limits.hasBiproductsOfShape_finite _ _ _ _ hFB _
  have : HasBiproduct F := inferInstance
  have hBip : 𝒞 (⨁ F) := prop_biproduct_of_isWeakSerreClass 𝒞 F hF
  have e' : (⨁ F) ≅ Y := P.fullyFaithfulι.preimageIso (P.ι.mapBiproduct F ≪≫ eY.symm)
  exact 𝒞.prop_of_iso e' hBip

end RetractAndBiproduct

/-! ### 2. The Six Indecomposable Representations of `Q₃` (`1 ←α 2 →β 3`) -/

section SixIndecomposables

variable (K : Type u) [Field K]

local instance instIsWeakSerreClassIsFinDimA3 {Q : Type} [_root_.Quiver.{0} Q] :
    CategoryTheory.ObjectProperty.IsWeakSerreClass (IsFinDim.{u, 0, 0, u} K Q) where
  toIsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  toContainsZero := inferInstance
  toIsClosedUnderKernels := inferInstance
  toIsClosedUnderCokernels := inferInstance
  toIsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (IsFinDim.isExtensionClosed K Q)

/-- The canonical 1-dimensional `K`-module `K₀ := ModuleCat.of K K`. -/
abbrev K0 : ModuleCat.{u} K := ModuleCat.of K K

/-- Simple `S₁`: `(K ←0 0 →0 0)`. -/
noncomputable abbrev q3S1 : QuiverRep.{u, 0, 0, u} K Q3Vertex := simpleRep K Q3Vertex .v1

/-- Simple `S₃`: `(0 ←0 0 →0 K)`. -/
noncomputable abbrev q3S3 : QuiverRep.{u, 0, 0, u} K Q3Vertex := simpleRep K Q3Vertex .v3

/-- Simple `S₂`: `(0 ←0 K →0 0)`. -/
noncomputable abbrev q3S2 : QuiverRep.{u, 0, 0, u} K Q3Vertex := simpleRep K Q3Vertex .v2

/-- Projective `P₂ = 2 / (1 ⊕ 3)`: `(K ←id K →id K)`. -/
@[expose]
noncomputable def q3P2 : QuiverRep.{u, 0, 0, u} K Q3Vertex :=
  q3Rep (K0 K) (K0 K) (K0 K) (𝟙 (K0 K)) (𝟙 (K0 K))

/-- Indecomposable `M₂₃ = 2 / 3`: `(0 ←0 K →id K)`. -/
@[expose]
noncomputable def q3M23 : QuiverRep.{u, 0, 0, u} K Q3Vertex :=
  q3Rep 0 (K0 K) (K0 K) 0 (𝟙 (K0 K))

/-- Indecomposable `M₂₁ = 2 / 1`: `(K ←id K →0 0)`. -/
@[expose]
noncomputable def q3M21 : QuiverRep.{u, 0, 0, u} K Q3Vertex :=
  q3Rep (K0 K) (K0 K) 0 (𝟙 (K0 K)) 0

@[simp] theorem q3P2_obj_v1 : (q3P2 K).obj (Q3Vertex.v1 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3P2_obj_v2 : (q3P2 K).obj (Q3Vertex.v2 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3P2_obj_v3 : (q3P2 K).obj (Q3Vertex.v3 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3P2_map_alpha :
    (q3P2 K).map Q3Arrow.alphaPath = 𝟙 (K0 K) := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3P2_map_beta :
    (q3P2 K).map Q3Arrow.betaPath = 𝟙 (K0 K) := q3Rep_map_beta _ _ _ _ _

@[simp] theorem q3M23_obj_v1 : (q3M23 K).obj (Q3Vertex.v1 : Paths Q3Vertex) = 0 := rfl
@[simp] theorem q3M23_obj_v2 : (q3M23 K).obj (Q3Vertex.v2 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3M23_obj_v3 : (q3M23 K).obj (Q3Vertex.v3 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3M23_map_alpha : (q3M23 K).map Q3Arrow.alphaPath = 0 := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3M23_map_beta :
    (q3M23 K).map Q3Arrow.betaPath = 𝟙 (K0 K) := q3Rep_map_beta _ _ _ _ _

@[simp] theorem q3M21_obj_v1 : (q3M21 K).obj (Q3Vertex.v1 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3M21_obj_v2 : (q3M21 K).obj (Q3Vertex.v2 : Paths Q3Vertex) = K0 K := rfl
@[simp] theorem q3M21_obj_v3 : (q3M21 K).obj (Q3Vertex.v3 : Paths Q3Vertex) = 0 := rfl
@[simp] theorem q3M21_map_alpha :
    (q3M21 K).map Q3Arrow.alphaPath = 𝟙 (K0 K) := q3Rep_map_alpha _ _ _ _ _
@[simp] theorem q3M21_map_beta : (q3M21 K).map Q3Arrow.betaPath = 0 := q3Rep_map_beta _ _ _ _ _

private theorem finiteDimensional_zero : FiniteDimensional K (0 : ModuleCat.{u} K) := by
  have : Subsingleton (0 : ModuleCat.{u} K) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  infer_instance

theorem isFinDim_q3S1 : IsFinDim K Q3Vertex (q3S1 K) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_simpleRep_obj (k := K) (Q := Q3Vertex) .v1 v

theorem isFinDim_q3S3 : IsFinDim K Q3Vertex (q3S3 K) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_simpleRep_obj (k := K) (Q := Q3Vertex) .v3 v

theorem isFinDim_q3S2 : IsFinDim K Q3Vertex (q3S2 K) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_simpleRep_obj (k := K) (Q := Q3Vertex) .v2 v

theorem isFinDim_q3P2 : IsFinDim K Q3Vertex (q3P2 K) := by
  rw [isFinDim_iff]
  intro v; cases v
  · rw [q3P2_obj_v1]; exact inferInstanceAs (FiniteDimensional K K)
  · rw [q3P2_obj_v2]; exact inferInstanceAs (FiniteDimensional K K)
  · rw [q3P2_obj_v3]; exact inferInstanceAs (FiniteDimensional K K)

theorem isFinDim_q3M23 : IsFinDim K Q3Vertex (q3M23 K) := by
  rw [isFinDim_iff]
  intro v; cases v
  · rw [q3M23_obj_v1]; exact finiteDimensional_zero K
  · rw [q3M23_obj_v2]; exact inferInstanceAs (FiniteDimensional K K)
  · rw [q3M23_obj_v3]; exact inferInstanceAs (FiniteDimensional K K)

theorem isFinDim_q3M21 : IsFinDim K Q3Vertex (q3M21 K) := by
  rw [isFinDim_iff]
  intro v; cases v
  · rw [q3M21_obj_v1]; exact inferInstanceAs (FiniteDimensional K K)
  · rw [q3M21_obj_v2]; exact inferInstanceAs (FiniteDimensional K K)
  · rw [q3M21_obj_v3]; exact finiteDimensional_zero K

/-- Finite-dimensional full-subcategory object for `S₁`. -/
@[expose] noncomputable def fdS1 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3S1 K, isFinDim_q3S1 K⟩

/-- Finite-dimensional full-subcategory object for `S₃`. -/
@[expose] noncomputable def fdS3 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3S3 K, isFinDim_q3S3 K⟩

/-- Finite-dimensional full-subcategory object for `P₂`. -/
@[expose] noncomputable def fdP2 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3P2 K, isFinDim_q3P2 K⟩

/-- Finite-dimensional full-subcategory object for `M₂₃`. -/
@[expose] noncomputable def fdM23 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3M23 K, isFinDim_q3M23 K⟩

/-- Finite-dimensional full-subcategory object for `M₂₁`. -/
@[expose] noncomputable def fdM21 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3M21 K, isFinDim_q3M21 K⟩

/-- Finite-dimensional full-subcategory object for `S₂`. -/
@[expose] noncomputable def fdS2 :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex) :=
  ⟨q3S2 K, isFinDim_q3S2 K⟩

private theorem finrank_zero_mod : Module.finrank K (0 : ModuleCat.{u} K) = 0 := by
  have : Subsingleton (0 : ModuleCat.{u} K) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  exact Module.finrank_zero_of_subsingleton

private theorem dimVector_q3Rep (M₁ M₂ M₃ : ModuleCat.{u} K) (fα : M₂ ⟶ M₁) (fβ : M₂ ⟶ M₃) :
    dimVector (q3Rep M₁ M₂ M₃ fα fβ) =
      ![Module.finrank K M₁, Module.finrank K M₂, Module.finrank K M₃] ∘
        q3VertexEquivFin3 := by
  funext v
  cases v
  · exact (dimVector_apply (q3Rep M₁ M₂ M₃ fα fβ) .v1).trans rfl
  · exact (dimVector_apply (q3Rep M₁ M₂ M₃ fα fβ) .v2).trans rfl
  · exact (dimVector_apply (q3Rep M₁ M₂ M₃ fα fβ) .v3).trans rfl

theorem dimVector_q3S1 : dimVector (q3S1 K) = ![1, 0, 0] ∘ q3VertexEquivFin3 := by
  rw [q3S1, dimVector_simpleRep]
  funext v; cases v
  · simp [Pi.single_eq_same]
  · simp
  · simp

theorem dimVector_q3S3 : dimVector (q3S3 K) = ![0, 0, 1] ∘ q3VertexEquivFin3 := by
  rw [q3S3, dimVector_simpleRep]
  funext v; cases v
  · simp
  · simp
  · simp [Pi.single_eq_same]

theorem dimVector_q3S2 : dimVector (q3S2 K) = ![0, 1, 0] ∘ q3VertexEquivFin3 := by
  rw [q3S2, dimVector_simpleRep]
  funext v; cases v
  · simp
  · simp [Pi.single_eq_same]
  · simp

theorem dimVector_q3P2 : dimVector (q3P2 K) = ![1, 1, 1] ∘ q3VertexEquivFin3 := by
  rw [q3P2, dimVector_q3Rep, Module.finrank_self K]

theorem dimVector_q3M23 : dimVector (q3M23 K) = ![0, 1, 1] ∘ q3VertexEquivFin3 := by
  rw [q3M23, dimVector_q3Rep, finrank_zero_mod K, Module.finrank_self K]

theorem dimVector_q3M21 : dimVector (q3M21 K) = ![1, 1, 0] ∘ q3VertexEquivFin3 := by
  rw [q3M21, dimVector_q3Rep, finrank_zero_mod K, Module.finrank_self K]

private theorem moduleCat_end_eq_smul {M : ModuleCat.{u} K} (h : Module.finrank K M = 1)
    (f : M ⟶ M) : ∃ c : K, f = c • 𝟙 M := by
  have hnt : Nontrivial M :=
    not_subsingleton_iff_nontrivial.mp fun hs ↦ by
      have : Module.finrank K M = 0 := Module.finrank_zero_of_subsingleton
      omega
  have hid : (𝟙 M : M ⟶ M) ≠ 0 := fun h0 ↦ by
    have hz : IsZero M := (IsZero.iff_id_eq_zero M).mpr h0
    exact (not_subsingleton_iff_nontrivial.mpr hnt) (ModuleCat.subsingleton_of_isZero hz)
  have h1 : Module.finrank K (M ⟶ M) = 1 := by
    have hfin : Module.finrank K (↥M →ₗ[K] ↥M) = 1 := by
      have := Module.finite_of_finrank_eq_succ h
      rw [Module.finrank_linearMap, h, mul_one]
    exact (ModuleCat.homLinearEquiv (R := K)).finrank_eq.trans hfin
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (𝟙 M) hid).mp h1 f
  exact ⟨c, hc.symm⟩

private theorem isIdempotent_smul_id_eq {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {X : C} (hX : 𝟙 X ≠ 0) {c : K} (hc : (c • 𝟙 X) ≫ (c • 𝟙 X) = c • 𝟙 X) : c = 0 ∨ c = 1 := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at hc
  exact IsIdempotentElem.iff_eq_zero_or_one.mp (smul_left_injective K hX hc)

private theorem not_isZero_K0 : ¬ IsZero (K0 K) := fun hz ↦
  not_subsingleton K (ModuleCat.isZero_iff_subsingleton.mp hz)

theorem indecomposable_q3S1 : Indecomposable (q3S1 K) := indecomposable_of_simple _
theorem indecomposable_q3S3 : Indecomposable (q3S3 K) := indecomposable_of_simple _
theorem indecomposable_q3S2 : Indecomposable (q3S2 K) := indecomposable_of_simple _

private theorem indecomposable_q3_of_v2_line {X : QuiverRep.{u, 0, 0, u} K Q3Vertex}
    (hv2 : X.obj (Q3Vertex.v2 : Paths Q3Vertex) = K0 K)
    (hEnd : ∀ (e : X ⟶ X) (c : K),
      e.app (Q3Vertex.v2 : Paths Q3Vertex) = c • 𝟙 (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) →
        (c = 0 → e.app (Q3Vertex.v1 : Paths Q3Vertex) = 0 ∧
          e.app (Q3Vertex.v3 : Paths Q3Vertex) = 0) ∧
        (c = 1 → e.app (Q3Vertex.v1 : Paths Q3Vertex) = 𝟙 _ ∧
          e.app (Q3Vertex.v3 : Paths Q3Vertex) = 𝟙 _)) :
    Indecomposable X := by
  refine indecomposable_of_idempotent_eq_zero_or_id
    (fun hz ↦ not_isZero_K0 K (hv2 ▸ hz.obj (Q3Vertex.v2 : Paths Q3Vertex))) fun e he ↦ ?_
  have hf2 : Module.finrank K (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) = 1 := by
    rw [hv2]; exact Module.finrank_self K
  obtain ⟨c, hc2⟩ := moduleCat_end_eq_smul K hf2 (e.app (Q3Vertex.v2 : Paths Q3Vertex))
  have hcomp :=
    (congrArg (fun φ : X ⟶ X ↦ φ.app (Q3Vertex.v2 : Paths Q3Vertex)) he).symm.trans
      (NatTrans.comp_app e e (Q3Vertex.v2 : Paths Q3Vertex))
  have he2 : (c • 𝟙 (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) ≫
      (c • 𝟙 (X.obj (Q3Vertex.v2 : Paths Q3Vertex))) =
      c • 𝟙 (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) := by
    rw [← hc2]; exact hcomp.symm
  have hne : 𝟙 (X.obj (Q3Vertex.v2 : Paths Q3Vertex)) ≠ 0 := fun h0 ↦
    not_isZero_K0 K (hv2 ▸ (IsZero.iff_id_eq_zero _).mpr h0)
  rcases isIdempotent_smul_id_eq K hne he2 with rfl | rfl
  · have ⟨h1, h3⟩ := (hEnd e 0 hc2).1 rfl
    exact Or.inl (q3Rep_hom_ext (h1.trans (NatTrans.app_zero _).symm)
      (hc2.trans ((zero_smul K _).trans (NatTrans.app_zero _).symm))
      (h3.trans (NatTrans.app_zero _).symm))
  · have ⟨h1, h3⟩ := (hEnd e 1 hc2).2 rfl
    exact Or.inr (q3Rep_hom_ext (h1.trans (NatTrans.id_app _ _).symm)
      (hc2.trans ((one_smul K _).trans (NatTrans.id_app _ _).symm))
      (h3.trans (NatTrans.id_app _ _).symm))

theorem indecomposable_q3P2 : Indecomposable (q3P2 K) := by
  refine indecomposable_q3_of_v2_line K rfl fun e c hc2 ↦ ?_
  have h1 : e.app (Q3Vertex.v1 : Paths Q3Vertex) = c • 𝟙 (K0 K) :=
    ((id_comp _).symm.trans ((congrArg (· ≫ _) (q3P2_map_alpha K).symm).trans
      ((e.naturality Q3Arrow.alphaPath).trans
        ((congrArg (_ ≫ ·) (q3P2_map_alpha K)).trans (comp_id _))))).trans hc2
  have h3 : e.app (Q3Vertex.v3 : Paths Q3Vertex) = c • 𝟙 (K0 K) :=
    ((id_comp _).symm.trans ((congrArg (· ≫ _) (q3P2_map_beta K).symm).trans
      ((e.naturality Q3Arrow.betaPath).trans
        ((congrArg (_ ≫ ·) (q3P2_map_beta K)).trans (comp_id _))))).trans hc2
  exact ⟨fun hc ↦ ⟨h1.trans (hc ▸ zero_smul K _), h3.trans (hc ▸ zero_smul K _)⟩,
    fun hc ↦ ⟨h1.trans (hc ▸ one_smul K _), h3.trans (hc ▸ one_smul K _)⟩⟩

theorem indecomposable_q3M23 : Indecomposable (q3M23 K) := by
  refine indecomposable_q3_of_v2_line K rfl fun e c hc2 ↦ ?_
  have h3 : e.app (Q3Vertex.v3 : Paths Q3Vertex) = c • 𝟙 (K0 K) :=
    ((id_comp _).symm.trans ((congrArg (· ≫ _) (q3M23_map_beta K).symm).trans
      ((e.naturality Q3Arrow.betaPath).trans
        ((congrArg (_ ≫ ·) (q3M23_map_beta K)).trans (comp_id _))))).trans hc2
  exact ⟨fun hc ↦ ⟨(isZero_zero _).eq_of_src _ _, h3.trans (hc ▸ zero_smul K _)⟩,
    fun hc ↦ ⟨(isZero_zero _).eq_of_src _ _, h3.trans (hc ▸ one_smul K _)⟩⟩

theorem indecomposable_q3M21 : Indecomposable (q3M21 K) := by
  refine indecomposable_q3_of_v2_line K rfl fun e c hc2 ↦ ?_
  have h1 : e.app (Q3Vertex.v1 : Paths Q3Vertex) = c • 𝟙 (K0 K) :=
    ((id_comp _).symm.trans ((congrArg (· ≫ _) (q3M21_map_alpha K).symm).trans
      ((e.naturality Q3Arrow.alphaPath).trans
        ((congrArg (_ ≫ ·) (q3M21_map_alpha K)).trans (comp_id _))))).trans hc2
  exact ⟨fun hc ↦ ⟨h1.trans (hc ▸ zero_smul K _), (isZero_zero _).eq_of_src _ _⟩,
    fun hc ↦ ⟨h1.trans (hc ▸ one_smul K _), (isZero_zero _).eq_of_src _ _⟩⟩

/-- Indexing the 6 indecomposable representations of `Q₃` by `Fin 6`:
`0 ↦ S₁`, `1 ↦ S₃`, `2 ↦ P₂`, `3 ↦ M₂₃`, `4 ↦ M₂₁`, `5 ↦ S₂`. -/
@[expose]
noncomputable def q3Indec (i : Fin 6) : QuiverRep.{u, 0, 0, u} K Q3Vertex :=
  match i with
  | 0 => q3S1 K
  | 1 => q3S3 K
  | 2 => q3P2 K
  | 3 => q3M23 K
  | 4 => q3M21 K
  | 5 => q3S2 K

theorem isFinDim_q3Indec (i : Fin 6) : IsFinDim K Q3Vertex (q3Indec K i) := by
  fin_cases i
  · exact isFinDim_q3S1 K
  · exact isFinDim_q3S3 K
  · exact isFinDim_q3P2 K
  · exact isFinDim_q3M23 K
  · exact isFinDim_q3M21 K
  · exact isFinDim_q3S2 K

theorem indecomposable_q3Indec (i : Fin 6) : Indecomposable (q3Indec K i) := by
  fin_cases i
  · exact indecomposable_q3S1 K
  · exact indecomposable_q3S3 K
  · exact indecomposable_q3P2 K
  · exact indecomposable_q3M23 K
  · exact indecomposable_q3M21 K
  · exact indecomposable_q3S2 K

private def q3DimTriple : Fin 6 → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | 1 => (0, 0, 1)
  | 2 => (1, 1, 1)
  | 3 => (0, 1, 1)
  | 4 => (1, 1, 0)
  | 5 => (0, 1, 0)

private theorem dimVector_triple_q3Indec (i : Fin 6) :
    (dimVector (q3Indec K i) .v1, dimVector (q3Indec K i) .v2, dimVector (q3Indec K i) .v3) =
      q3DimTriple i := by
  fin_cases i
  · dsimp [q3Indec]; rw [dimVector_q3S1]; rfl
  · dsimp [q3Indec]; rw [dimVector_q3S3]; rfl
  · dsimp [q3Indec]; rw [dimVector_q3P2]; rfl
  · dsimp [q3Indec]; rw [dimVector_q3M23]; rfl
  · dsimp [q3Indec]; rw [dimVector_q3M21]; rfl
  · dsimp [q3Indec]; rw [dimVector_q3S2]; rfl

/-- The 6 indecomposables of `Q₃` are pairwise non-isomorphic (distinct dimension vectors). -/
theorem not_nonempty_q3Indec_iso {i j : Fin 6} (hij : i ≠ j) :
    ¬ Nonempty (q3Indec K i ≅ q3Indec K j) := by
  rintro ⟨e⟩
  have hd := dimVector_eq_of_iso e
  have htrip : q3DimTriple i = q3DimTriple j := by
    rw [← dimVector_triple_q3Indec K i, ← dimVector_triple_q3Indec K j, hd]
  have hdec : ∀ a b : Fin 6, q3DimTriple a = q3DimTriple b → a = b := by decide
  exact hij (hdec i j htrip)

end SixIndecomposables

end Papers.arxiv_1801_04410
