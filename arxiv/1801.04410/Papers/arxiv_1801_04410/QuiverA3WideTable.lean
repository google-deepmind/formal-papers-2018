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
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Papers.arxiv_1801_04410.QuiverA2Wide
public import Papers.arxiv_1801_04410.QuiverA3Classification
public import Papers.arxiv_1801_04410.QuiverA3Indecomposables
public import Papers.arxiv_1801_04410.QuiverA3Recollement
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Complete Table 1 Classification for Type `A₃` (arXiv:1801.04410v3, Example 3.9)

This module completes the formalization of Example 3.9 and Table 1 in Yingying Zhang's
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`):

1. Constructs the finite-dimensional module-category recollement `(mod(Λ/ΛeΛ), mod(Λ), mod(eΛe))`
   (`fdModuleA3Recollement`), transporting `(mod(Q₁), mod(Q₃), mod(Q₂))`.
2. Explicitly defines all five wide subcategories of `mod(Q₃)` containing `i_*(mod(Q₁))`
   (`fdQ3WideTop`, `fdQ3WideBetaIso`, `fdQ3WideV2Zero`, `fdQ3WideV3Zero`, `fdQ3WideOnlyS1`,
   indexed by `fdQ3WideRow : Fin 5 → ...`), verifies all `6 × 5` and `3 × 5` indecomposable
   entries of Table 1 (`q3TableSpec`, `q2TableSpec`), and proves equivalence with Krull–Schmidt
   additive closures (`mem_fdQ3WideRow_iff_biproduct_q3Indec`) and minimal generated wide
   subcategories (`fdQ3WideRow_eq_iInf`).
3. Proves completeness of Table 1 (`q3WideContainingEquivFin5`, `exists_unique_fdQ3WideRow_eq`,
   `moduleA3WideContainingEquivFin5`) and instantiates Theorem 1.2 / Theorem 3.8 on each Table 1
   row with non-vacuity witnesses (`inducedRecollement_fdQ3WideRow`,
   `nonvacuous_inducedRecollement_row1`).

## Main declarations

* `ModuleCat.finDimProp`, `fdQuiverRepEquivFdMod`, `fdModEquivOfAlgEquiv`, `fdModuleA3Recollement`:
  finite-dimensional module category equivalences and `(mod(Λ/ΛeΛ), mod(Λ), mod(eΛe))`.
* `fdQ3Indec`, `fdQ3WideTop`, `fdQ3WideBetaIso`, `fdQ3WideV2Zero`, `fdQ3WideV3Zero`,
  `fdQ3WideOnlyS1`, `fdQ3WideRow`: the five Table 1 wide subcategories of `mod(Q₃)`.
* `q3TableSpec`, `q2TableSpec`, `fdQ3WideRow_mem_fdQ3Indec_iff`, `fdQ2WideRow_mem_fdQ2Indec_iff`,
  `mem_fdQ3WideRow_iff_biproduct_q3Indec`, `fdQ3WideRow_le_of_forall_indec`, `fdQ3WideRow_eq_iInf`:
  full verification of Table 1.
* `q3WideContainingEquivFin5`, `exists_unique_fdQ3WideRow_eq`, `moduleA3WideContainingEquivFin5`,
  `inducedRecollement_fdQ3WideRow`, `nonvacuous_inducedRecollement_row1`: completeness and induced
  recollements.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Example 3.9 and Table 1
  (`487-589`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti
open scoped ModuleCat
open PaperLib

universe u

variable (K : Type u) [Field K]

local instance instIsWeakSerreClassIsFinDimTable {Q : Type} [_root_.Quiver.{0} Q] :
    ObjectProperty.IsWeakSerreClass (IsFinDim.{u, 0, 0, u} K Q) where
  toIsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  toContainsZero := inferInstance
  toIsClosedUnderKernels := inferInstance
  toIsClosedUnderCokernels := inferInstance
  toIsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (IsFinDim.isExtensionClosed K Q)

local instance instIsSerreClassFinDimProp (R : Type u) [Ring R] [Algebra K R] :
    (ModuleCat.finDimProp K R).IsSerreClass where

/-! ### 1. Finite-Dimensional Module-Category Recollement `(mod(Λ/ΛeΛ), mod(Λ), mod(eΛe))` -/

section FiniteDimensionalModules

/-- Equivalence between `mod(Q)` and finite-dimensional `KQ`-modules. -/
@[expose]
noncomputable def fdQuiverRepEquivFdMod (Q : Type) [_root_.Quiver.{0} Q] [Fintype Q] :
    ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q) ≌
      ObjectProperty.FullSubcategory (ModuleCat.finDimProp K (TauCeti.pathAlgebra K Q)) :=
  CategoryTheory.Equivalence.mk
    ((ModuleCat.finDimProp K (TauCeti.pathAlgebra K Q)).lift
      (ObjectProperty.ι (IsFinDim K Q) ⋙ (quiverRepEquivalence.{u, 0, 0, u} K Q).functor)
      (fun M ↦ (ModuleCat.finDimProp_iff K (TauCeti.pathAlgebra K Q) _).mpr
        (module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim K Q M.obj M.property)))
    (ObjectProperty.lift (IsFinDim K Q)
      (ObjectProperty.ι (ModuleCat.finDimProp K (TauCeti.pathAlgebra K Q)) ⋙
        (quiverRepEquivalence.{u, 0, 0, u} K Q).inverse)
      (fun M ↦ by
        rw [quiverRepEquivalence_inverse]
        exact isFinDim_quiverRepFunctor_obj K Q M.obj
          ((ModuleCat.finDimProp_iff K (TauCeti.pathAlgebra K Q) M.obj).mp M.property)))
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ ((quiverRepEquivalence K Q).unitIso.app M.obj))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        exact (quiverRepEquivalence K Q).unitIso.hom.naturality f.hom))
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ ((quiverRepEquivalence K Q).counitIso.app M.obj))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        exact (quiverRepEquivalence K Q).counitIso.hom.naturality f.hom))

/-- Restriction of scalars along a `K`-algebra isomorphism preserves finite-dimensionality over
`K`. -/
theorem finiteDimensional_restrictScalars_of_algEquiv {R S : Type u} [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (M : ModuleCat.{u} S)
    (hM : FiniteDimensional K M) :
    FiniteDimensional K ((ModuleCat.restrictScalars e.toRingHom).obj M) := by
  have : FiniteDimensional K M := hM
  let φ : M →ₗ[K] ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        change (algebraMap K S c) • x = e (algebraMap K R c) • x
        rw [e.commutes] }
  let eLin : M ≃ₗ[K] ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
    LinearEquiv.ofBijective φ ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  exact Module.Finite.equiv eLin

/-- Equivalence `mod(S) ≌ mod(R)` induced by a `K`-algebra isomorphism `e : R ≃ₐ[K] S`. -/
@[expose]
noncomputable def fdModEquivOfAlgEquiv {R S : Type u} [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    ObjectProperty.FullSubcategory (ModuleCat.finDimProp K S) ≌
      ObjectProperty.FullSubcategory (ModuleCat.finDimProp K R) :=
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv
  CategoryTheory.Equivalence.mk
    ((ModuleCat.finDimProp K R).lift (ObjectProperty.ι (ModuleCat.finDimProp K S) ⋙ eqv.functor)
      (fun M ↦ (ModuleCat.finDimProp_iff K R _).mpr
        (finiteDimensional_restrictScalars_of_algEquiv K e M.obj
          ((ModuleCat.finDimProp_iff K S M.obj).mp M.property))))
    ((ModuleCat.finDimProp K S).lift (ObjectProperty.ι (ModuleCat.finDimProp K R) ⋙ eqv.inverse)
      (fun M ↦ (ModuleCat.finDimProp_iff K S _).mpr
        (finiteDimensional_restrictScalars_of_algEquiv K e.symm M.obj
          ((ModuleCat.finDimProp_iff K R M.obj).mp M.property))))
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ (eqv.unitIso.app M.obj))
      (fun f ↦ by apply ObjectProperty.hom_ext; exact eqv.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents
      (fun M ↦ ObjectProperty.isoMk _ (eqv.counitIso.app M.obj))
      (fun f ↦ by apply ObjectProperty.hom_ext; exact eqv.counitIso.hom.naturality f.hom))

/-- The finite-dimensional module-category recollement `(mod(Λ/ΛeΛ), mod(Λ), mod(eΛe))`
(`main.tex:489-493`). -/
@[expose]
noncomputable def fdModuleA3Recollement :
    @CategoryTheory.Abelian.Recollement
      (ObjectProperty.FullSubcategory
        (ModuleCat.finDimProp K (a3PathAlgebra K ⧸ a3QuotientIdeal K))) _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass _ _ _ _
        (@ObjectProperty.instIsWeakSerreClassOfIsSerreClass _ _ _ _ ⟨⟩))
      (ObjectProperty.FullSubcategory (ModuleCat.finDimProp K (a3PathAlgebra K))) _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass _ _ _ _
        (@ObjectProperty.instIsWeakSerreClassOfIsSerreClass _ _ _ _ ⟨⟩))
      (ObjectProperty.FullSubcategory
        (ModuleCat.finDimProp K (isIdempotentElem_idempE K).Corner)) _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass _ _ _ _
        (@ObjectProperty.instIsWeakSerreClassOfIsSerreClass _ _ _ _ ⟨⟩)) :=
  recollementCongrEquiv (fdQuiverA3Recollement.{u, u} K)
    ((fdQuiverRepEquivFdMod K Q1Vertex).trans
      (fdModEquivOfAlgEquiv K ((a3QuotientAlgEquiv K).trans (q1PathAlgebraAlgEquiv K).symm)))
    (fdQuiverRepEquivFdMod K Q3Vertex)
    ((fdQuiverRepEquivFdMod K Q2).trans (fdModEquivOfAlgEquiv K (cornerAlgEquivQ2 K)))

end FiniteDimensionalModules

/-! ### 2. The Five Table 1 Wide Subcategories of `mod(Q₃)` -/

section Table1WideSubcategories

/-- Indexing the six finite-dimensional indecomposable representations inside `mod(Q₃)`:
`0 ↦ S₁`, `1 ↦ S₃`, `2 ↦ P₂`, `3 ↦ M₂₃`, `4 ↦ M₂₁`, `5 ↦ S₂`. -/
@[expose]
noncomputable def fdQ3Indec :
    Fin 6 → ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)
  | 0 => fdS1 K
  | 1 => fdS3 K
  | 2 => fdP2 K
  | 3 => fdM23 K
  | 4 => fdM21 K
  | 5 => fdS2 K

@[simp]
theorem fdQ3Indec_obj (i : Fin 6) : (fdQ3Indec K i).obj = q3Indec K i := by
  fin_cases i <;> rfl

/-- Table 1, Row 1 (`𝒞₁ = mod(Q₃)`, all 6 indecomposables). -/
@[expose]
def fdQ3WideTop :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :=
  ⊤

/-- Table 1, Row 2 (`𝒞₂ = add(S₁, P₂, M₂₃)`): representations whose arrow `2 →β 3` is an
isomorphism. -/
@[expose]
def fdQ3WideBetaIso :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :=
  fun X ↦ IsIso (X.obj.map Q3Arrow.betaPath)

/-- Table 1, Row 3 (`𝒞₃ = add(S₁, S₃)`): representations vanishing at vertex `2`. -/
@[expose]
def fdQ3WideV2Zero :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :=
  fun X ↦ IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex))

/-- Table 1, Row 4 (`𝒞₄ = add(S₁, M₂₁, S₂)`): representations vanishing at vertex `3`. -/
@[expose]
def fdQ3WideV3Zero :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :=
  fun X ↦ IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex))

/-- Table 1, Row 5 (`𝒞₅ = add(S₁) = i_*(mod(Q₁))`): representations vanishing at vertices `2`
and `3`. -/
@[expose]
def fdQ3WideOnlyS1 :
    ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :=
  fun X ↦ IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex)) ∧
    IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex))

@[simp]
theorem mem_fdQ3WideTop_iff
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    fdQ3WideTop K X ↔ True := Iff.rfl

@[simp]
theorem mem_fdQ3WideBetaIso_iff
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    fdQ3WideBetaIso K X ↔ IsIso (X.obj.map Q3Arrow.betaPath) := Iff.rfl

@[simp]
theorem mem_fdQ3WideV2Zero_iff
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    fdQ3WideV2Zero K X ↔ IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex)) := Iff.rfl

@[simp]
theorem mem_fdQ3WideV3Zero_iff
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    fdQ3WideV3Zero K X ↔ IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex)) := Iff.rfl

@[simp]
theorem mem_fdQ3WideOnlyS1_iff
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    fdQ3WideOnlyS1 K X ↔ IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex)) ∧
      IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex)) := Iff.rfl

theorem fdQ3WideTop_eq_inverseImage :
    fdQ3WideTop K = (fdQ2WideRow K 0).1.inverseImage (fdQ3JStar K) := by
  ext X
  rfl

theorem fdQ3WideBetaIso_eq_inverseImage :
    fdQ3WideBetaIso K = (fdQ2WideRow K 1).1.inverseImage (fdQ3JStar K) := by
  ext X
  change IsIso (X.obj.map Q3Arrow.betaPath) ↔
    IsIso (((q3JStar K).obj X.obj).map (_root_.TauCeti.Quiver.Kronecker.arrowPath ()))
  rw [q3JStar_map_arrow]
  exact Iff.rfl

theorem fdQ3WideV2Zero_eq_inverseImage :
    fdQ3WideV2Zero K = (fdQ2WideRow K 2).1.inverseImage (fdQ3JStar K) := by
  ext X
  rfl

theorem fdQ3WideV3Zero_eq_inverseImage :
    fdQ3WideV3Zero K = (fdQ2WideRow K 3).1.inverseImage (fdQ3JStar K) := by
  ext X
  rfl

theorem fdQ3WideOnlyS1_eq_inverseImage :
    fdQ3WideOnlyS1 K = (fdQ2WideRow K 4).1.inverseImage (fdQ3JStar K) := by
  ext X
  change (IsZero (X.obj.obj (Q3Vertex.v2 : Paths Q3Vertex)) ∧
      IsZero (X.obj.obj (Q3Vertex.v3 : Paths Q3Vertex))) ↔
    IsZero ((fdQ3JStar K).obj X)
  constructor
  · rintro ⟨h2, h3⟩
    have hZ' : IsZero ((q3JStar K).obj X.obj) :=
      Functor.isZero _ fun v ↦ by cases v <;> [exact h2; exact h3]
    rw [IsZero.iff_id_eq_zero] at hZ' ⊢
    exact ObjectProperty.hom_ext (IsFinDim K Q2) hZ'
  · intro hZ
    have hZ' : IsZero ((q3JStar K).obj X.obj) := by
      rw [IsZero.iff_id_eq_zero] at hZ ⊢
      exact (ObjectProperty.ι (IsFinDim K Q2)).congr_map hZ
    exact ⟨hZ'.obj (_root_.TauCeti.Quiver.Kronecker.src : Paths Q2),
      hZ'.obj (_root_.TauCeti.Quiver.Kronecker.tgt : Paths Q2)⟩

instance instIsWeakSerreClassFdQ3WideTop : (fdQ3WideTop.{u} K).IsWeakSerreClass :=
  inferInstanceAs (⊤ : ObjectProperty _).IsWeakSerreClass

instance instIsWeakSerreClassFdQ3WideBetaIso : (fdQ3WideBetaIso.{u} K).IsWeakSerreClass := by
  rw [fdQ3WideBetaIso_eq_inverseImage]
  let _ := (fdQ2WideRow K 1).2
  exact isWeakSerreClass_inverseImage_jStar (fdQuiverA3Recollement.{u, u} K) (fdQ2WideRow K 1).1

instance instIsWeakSerreClassFdQ3WideV2Zero : (fdQ3WideV2Zero.{u} K).IsWeakSerreClass := by
  rw [fdQ3WideV2Zero_eq_inverseImage]
  let _ := (fdQ2WideRow K 2).2
  exact isWeakSerreClass_inverseImage_jStar (fdQuiverA3Recollement.{u, u} K) (fdQ2WideRow K 2).1

instance instIsWeakSerreClassFdQ3WideV3Zero : (fdQ3WideV3Zero.{u} K).IsWeakSerreClass := by
  rw [fdQ3WideV3Zero_eq_inverseImage]
  let _ := (fdQ2WideRow K 3).2
  exact isWeakSerreClass_inverseImage_jStar (fdQuiverA3Recollement.{u, u} K) (fdQ2WideRow K 3).1

instance instIsWeakSerreClassFdQ3WideOnlyS1 : (fdQ3WideOnlyS1.{u} K).IsWeakSerreClass := by
  rw [fdQ3WideOnlyS1_eq_inverseImage]
  let _ := (fdQ2WideRow K 4).2
  exact isWeakSerreClass_inverseImage_jStar (fdQuiverA3Recollement.{u, u} K) (fdQ2WideRow K 4).1

private lemma fdQ3WideProp_contains_iLowerStar (r : Fin 5) :
    (⊤ : ObjectProperty _).map (fdQ3ILowerStar K) ≤
      ((fdQ2WideRow K r).1.inverseImage (fdQ3JStar K)) := by
  let _ := (fdQ2WideRow K r).2
  exact map_iLowerStar_le_inverseImage_jStar (fdQuiverA3Recollement.{u, u} K) (fdQ2WideRow K r).1

/-- Explicit enumeration of the five Table 1 wide subcategories of `mod(Q₃)` containing
`i_*(mod(Q₁))`. -/
@[expose]
noncomputable def fdQ3WideRow :
    Fin 5 → WideSubcategoryContaining
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex))
      ((⊤ : ObjectProperty _).map (fdQ3ILowerStar.{u, u} K))
  | 0 => ⟨fdQ3WideTop K, ⟨instIsWeakSerreClassFdQ3WideTop K, by
      rw [fdQ3WideTop_eq_inverseImage]; exact fdQ3WideProp_contains_iLowerStar K 0⟩⟩
  | 1 => ⟨fdQ3WideBetaIso K, ⟨instIsWeakSerreClassFdQ3WideBetaIso K, by
      rw [fdQ3WideBetaIso_eq_inverseImage]; exact fdQ3WideProp_contains_iLowerStar K 1⟩⟩
  | 2 => ⟨fdQ3WideV2Zero K, ⟨instIsWeakSerreClassFdQ3WideV2Zero K, by
      rw [fdQ3WideV2Zero_eq_inverseImage]; exact fdQ3WideProp_contains_iLowerStar K 2⟩⟩
  | 3 => ⟨fdQ3WideV3Zero K, ⟨instIsWeakSerreClassFdQ3WideV3Zero K, by
      rw [fdQ3WideV3Zero_eq_inverseImage]; exact fdQ3WideProp_contains_iLowerStar K 3⟩⟩
  | 4 => ⟨fdQ3WideOnlyS1 K, ⟨instIsWeakSerreClassFdQ3WideOnlyS1 K, by
      rw [fdQ3WideOnlyS1_eq_inverseImage]; exact fdQ3WideProp_contains_iLowerStar K 4⟩⟩

/-- Each explicit Table 1 row `fdQ3WideRow K r` is the inverse image of `fdQ2WideRow K r` under
`(wideSubcategoryContainingEquiv (fdQuiverA3Recollement K)).symm`. -/
theorem fdQ3WideRow_eq_symm (r : Fin 5) :
    fdQ3WideRow K r =
      (wideSubcategoryContainingEquiv (fdQuiverA3Recollement.{u, u} K)).symm
        (fdQ2WideRow K r) := by
  apply Subtype.ext
  fin_cases r
  · exact fdQ3WideTop_eq_inverseImage K
  · exact fdQ3WideBetaIso_eq_inverseImage K
  · exact fdQ3WideV2Zero_eq_inverseImage K
  · exact fdQ3WideV3Zero_eq_inverseImage K
  · exact fdQ3WideOnlyS1_eq_inverseImage K

/-- Table 1 right-column verification: `j^*(𝒞_r)` equals `fdQ2WideRow K r`. -/
theorem map_jStar_fdQ3WideRow (r : Fin 5) :
    (fdQ3WideRow K r).1.map (fdQ3JStar K) = (fdQ2WideRow K r).1 := by
  have h := congrArg Subtype.val
    ((wideSubcategoryContainingEquiv (fdQuiverA3Recollement.{u, u} K)).apply_symm_apply
      (fdQ2WideRow K r))
  rw [← fdQ3WideRow_eq_symm K r] at h
  exact h

/-- Table 1 left-column verification (`mod(Λ/ΛeΛ)`): for every Table 1 row `r`, Lemma 3.7 gives
`i^*(𝒞_r) = i^!(𝒞_r) = mod(Q₁)`. -/
theorem map_iStar_iShriek_fdQ3WideRow (r : Fin 5) :
    (fdQ3WideRow K r).1.map (fdQ3IStar K) = ⊤ ∧
      (fdQ3WideRow K r).1.map (fdQ3IShriek K) = ⊤ :=
  lemma37 (fdQuiverA3Recollement.{u, u} K) (fdQ3WideRow K r).1 (fdQ3WideRow K r).2.2

end Table1WideSubcategories

/-! ### 3. Full Verification of Table 1 Entries and `add(...)` Closures -/

section Table1Matrix

/-- Boolean specification of the middle column `𝒞` of Table 1 (`main.tex:513-588`), indexed by
row `r : Fin 5` (`𝒞₁..𝒞₅`) and indecomposable `i : Fin 6` (`S₁, S₃, P₂, M₂₃, M₂₁, S₂`). -/
@[expose]
def q3TableSpec : Fin 5 → Fin 6 → Bool
  | 0, _ => true
  | 1, 0 => true
  | 1, 2 => true
  | 1, 3 => true
  | 1, _ => false
  | 2, 0 => true
  | 2, 1 => true
  | 2, _ => false
  | 3, 0 => true
  | 3, 4 => true
  | 3, 5 => true
  | 3, _ => false
  | 4, 0 => true
  | 4, _ => false

/-- Boolean specification of the right column `j^*(𝒞)` of Table 1 (`main.tex:523-587`), indexed by
row `r : Fin 5` and `Q₂`-indecomposable `j : Fin 3` (`S₃, 2/3, S₂`). -/
@[expose]
def q2TableSpec : Fin 5 → Fin 3 → Bool
  | 0, _ => true
  | 1, 1 => true
  | 1, _ => false
  | 2, 0 => true
  | 2, _ => false
  | 3, 2 => true
  | 3, _ => false
  | 4, _ => false

private theorem not_isZero_K0' : ¬ IsZero (K0 K) := fun hz ↦
  not_subsingleton K (ModuleCat.isZero_iff_subsingleton.mp hz)

private theorem not_isIso_zero_to_K0 :
    ¬ IsIso (0 : (0 : ModuleCat.{u} K) ⟶ K0 K) := by
  intro h
  exact not_isZero_K0' K
    ((isZero_zero _).of_iso (@asIso _ _ _ _ (0 : (0 : ModuleCat.{u} K) ⟶ K0 K) h).symm)

private theorem not_isIso_K0_to_zero :
    ¬ IsIso (0 : K0 K ⟶ (0 : ModuleCat.{u} K)) := by
  intro h
  exact not_isZero_K0' K
    ((isZero_zero _).of_iso (@asIso _ _ _ _ (0 : K0 K ⟶ (0 : ModuleCat.{u} K)) h))

private theorem not_isZero_simpleRep_self {Q : Type} [_root_.Quiver.{0} Q] (v : Q) :
    ¬ IsZero ((simpleRep K Q v).obj ((Paths.of Q).obj v)) := by
  intro hz
  have h1 : IsZero (K0 K) :=
    hz.of_iso (simpleRepSelfEquiv (k := K) (Q := Q) v).toModuleIso.symm
  exact not_isZero_K0' K h1

private theorem isZero_map_beta_S1 :
    IsIso ((q3S1 K).map Q3Arrow.betaPath) := by
  have hz2 : IsZero ((q3S1 K).obj (Q3Vertex.v2 : Paths Q3Vertex)) :=
    isZero_simpleRep_obj (by decide)
  have hz3 : IsZero ((q3S1 K).obj (Q3Vertex.v3 : Paths Q3Vertex)) :=
    isZero_simpleRep_obj (by decide)
  exact ⟨⟨0, hz2.eq_of_src _ _, hz3.eq_of_src _ _⟩⟩

private theorem not_isIso_map_beta_S3 :
    ¬ IsIso ((q3S3 K).map Q3Arrow.betaPath) := by
  intro h
  have hz2 : IsZero ((q3S3 K).obj (Q3Vertex.v2 : Paths Q3Vertex)) :=
    isZero_simpleRep_obj (by decide)
  exact not_isZero_simpleRep_self K (Q := Q3Vertex) .v3
    (hz2.of_iso (@asIso _ _ _ _ ((q3S3 K).map Q3Arrow.betaPath) h).symm)

private theorem not_isIso_map_beta_S2 :
    ¬ IsIso ((q3S2 K).map Q3Arrow.betaPath) := by
  intro h
  have hz3 : IsZero ((q3S2 K).obj (Q3Vertex.v3 : Paths Q3Vertex)) :=
    isZero_simpleRep_obj (by decide)
  exact not_isZero_simpleRep_self K (Q := Q3Vertex) .v2
    (hz3.of_iso (@asIso _ _ _ _ ((q3S2 K).map Q3Arrow.betaPath) h))

/-- Complete `6 × 5` truth table for the middle column `𝒞` of Table 1. -/
theorem fdQ3WideRow_mem_fdQ3Indec_iff (r : Fin 5) (i : Fin 6) :
    (fdQ3WideRow K r).1 (fdQ3Indec K i) ↔ q3TableSpec r i = true := by
  fin_cases r <;> fin_cases i <;>
    dsimp only [fdQ3WideRow, fdQ3Indec, q3TableSpec]
  · exact iff_of_true trivial rfl
  · exact iff_of_true trivial rfl
  · exact iff_of_true trivial rfl
  · exact iff_of_true trivial rfl
  · exact iff_of_true trivial rfl
  · exact iff_of_true trivial rfl
  · exact iff_of_true (isZero_map_beta_S1 K) rfl
  · exact iff_of_false (not_isIso_map_beta_S3 K) (by decide)
  · rw [mem_fdQ3WideBetaIso_iff]
    change IsIso ((q3P2 K).map Q3Arrow.betaPath) ↔ true = true
    rw [q3P2_map_beta]
    exact iff_of_true (IsIso.id _) rfl
  · rw [mem_fdQ3WideBetaIso_iff]
    change IsIso ((q3M23 K).map Q3Arrow.betaPath) ↔ true = true
    rw [q3M23_map_beta]
    exact iff_of_true (IsIso.id _) rfl
  · rw [mem_fdQ3WideBetaIso_iff]
    change IsIso ((q3M21 K).map Q3Arrow.betaPath) ↔ false = true
    rw [q3M21_map_beta]
    exact iff_of_false (not_isIso_K0_to_zero K) (by decide)
  · exact iff_of_false (not_isIso_map_beta_S2 K) (by decide)
  · exact iff_of_true (isZero_simpleRep_obj (by decide)) rfl
  · exact iff_of_true (isZero_simpleRep_obj (by decide)) rfl
  · rw [mem_fdQ3WideV2Zero_iff]
    change IsZero ((q3P2 K).obj (Q3Vertex.v2 : Paths Q3Vertex)) ↔ false = true
    rw [q3P2_obj_v2]
    exact iff_of_false (not_isZero_K0' K) (by decide)
  · rw [mem_fdQ3WideV2Zero_iff]
    change IsZero ((q3M23 K).obj (Q3Vertex.v2 : Paths Q3Vertex)) ↔ false = true
    rw [q3M23_obj_v2]
    exact iff_of_false (not_isZero_K0' K) (by decide)
  · rw [mem_fdQ3WideV2Zero_iff]
    change IsZero ((q3M21 K).obj (Q3Vertex.v2 : Paths Q3Vertex)) ↔ false = true
    rw [q3M21_obj_v2]
    exact iff_of_false (not_isZero_K0' K) (by decide)
  · exact iff_of_false (not_isZero_simpleRep_self K (Q := Q3Vertex) .v2) (by decide)
  · exact iff_of_true (isZero_simpleRep_obj (by decide)) rfl
  · exact iff_of_false (not_isZero_simpleRep_self K (Q := Q3Vertex) .v3) (by decide)
  · rw [mem_fdQ3WideV3Zero_iff]
    change IsZero ((q3P2 K).obj (Q3Vertex.v3 : Paths Q3Vertex)) ↔ false = true
    rw [q3P2_obj_v3]
    exact iff_of_false (not_isZero_K0' K) (by decide)
  · rw [mem_fdQ3WideV3Zero_iff]
    change IsZero ((q3M23 K).obj (Q3Vertex.v3 : Paths Q3Vertex)) ↔ false = true
    rw [q3M23_obj_v3]
    exact iff_of_false (not_isZero_K0' K) (by decide)
  · rw [mem_fdQ3WideV3Zero_iff]
    change IsZero ((q3M21 K).obj (Q3Vertex.v3 : Paths Q3Vertex)) ↔ true = true
    rw [q3M21_obj_v3]
    exact iff_of_true (isZero_zero _) rfl
  · exact iff_of_true (isZero_simpleRep_obj (by decide)) rfl
  · exact iff_of_true ⟨isZero_simpleRep_obj (by decide), isZero_simpleRep_obj (by decide)⟩ rfl
  · exact iff_of_false (fun h ↦ not_isZero_simpleRep_self K (Q := Q3Vertex) .v3 h.2) (by decide)
  · exact iff_of_false (fun h ↦ not_isZero_K0' K h.1) (by decide)
  · exact iff_of_false (fun h ↦ not_isZero_K0' K h.1) (by decide)
  · exact iff_of_false (fun h ↦ not_isZero_K0' K h.1) (by decide)
  · exact iff_of_false (fun h ↦ not_isZero_simpleRep_self K (Q := Q3Vertex) .v2 h.1) (by decide)

/-- Complete `3 × 5` truth table for the right column `j^*(𝒞)` of Table 1. -/
theorem fdQ2WideRow_mem_fdQ2Indec_iff (r : Fin 5) (j : Fin 3) :
    (fdQ2WideRow K r).1 (fdQ2Indec K j) ↔ q2TableSpec r j = true := by
  fin_cases r <;> fin_cases j <;> dsimp only [q2TableSpec]
  · exact iff_of_true ((mem_fdQ2WideTop_iff K _).mpr trivial) rfl
  · exact iff_of_true ((mem_fdQ2WideTop_iff K _).mpr trivial) rfl
  · exact iff_of_true ((mem_fdQ2WideTop_iff K _).mpr trivial) rfl
  · exact iff_of_false (not_fdQ2WideProj_fdQ2STgt K) (by decide)
  · exact iff_of_true (fdQ2WideProj_fdQ2P23 K) rfl
  · exact iff_of_false (not_fdQ2WideProj_fdQ2SSrc K) (by decide)
  · exact iff_of_true (fdQ2WideTgt_fdQ2STgt K) rfl
  · exact iff_of_false (not_fdQ2WideTgt_fdQ2P23 K) (by decide)
  · exact iff_of_false (not_fdQ2WideTgt_fdQ2SSrc K) (by decide)
  · exact iff_of_false (not_fdQ2WideSrc_fdQ2STgt K) (by decide)
  · exact iff_of_false (not_fdQ2WideSrc_fdQ2P23 K) (by decide)
  · exact iff_of_true (fdQ2WideSrc_fdQ2SSrc K) rfl
  · exact iff_of_false (not_fdQ2WideZero_fdQ2Indec K 0) (by decide)
  · exact iff_of_false (not_fdQ2WideZero_fdQ2Indec K 1) (by decide)
  · exact iff_of_false (not_fdQ2WideZero_fdQ2Indec K 2) (by decide)

private noncomputable def biproductFdQ3IndecIso {n : ℕ} (idx : Fin n → Fin 6) :
    (⨁ fun k ↦ q3Indec K (idx k)) ≅ ⨁ fun k ↦ (fdQ3Indec K (idx k)).obj :=
  Limits.biproduct.mapIso fun k ↦ eqToIso (fdQ3Indec_obj K (idx k)).symm

/-- Krull–Schmidt `add(...)` characterization of every Table 1 row: `X ∈ 𝒞_r` iff `X` is a
finite direct sum of copies of the indecomposables specified in Table 1 row `r`. -/
theorem mem_fdQ3WideRow_iff_biproduct_q3Indec (r : Fin 5)
    (X : ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)) :
    (fdQ3WideRow K r).1 X ↔
      ∃ (n : ℕ) (idx : Fin n → Fin 6),
        Nonempty (X.obj ≅ ⨁ fun k ↦ q3Indec K (idx k)) ∧
          ∀ k, q3TableSpec r (idx k) = true := by
  let _ := (fdQ3WideRow K r).2.1
  constructor
  · intro hX
    obtain ⟨n, P, hPind, _, ⟨e⟩⟩ :=
      TauCeti.QuiverRep.exists_indecomposable_iso_biproduct X.obj X.property
    choose idx hidx using fun k ↦ exists_q3Indec_iso_of_indecomposable K (P k) (hPind k)
    let eBip : (⨁ P) ≅ ⨁ (fun k ↦ q3Indec K (idx k)) :=
      Limits.biproduct.mapIso fun k ↦ (hidx k).some
    have eTotal : X.obj ≅ ⨁ (fun k ↦ q3Indec K (idx k)) := e.trans eBip
    refine ⟨n, idx, ⟨eTotal⟩, fun k ↦ ?_⟩
    rw [← fdQ3WideRow_mem_fdQ3Indec_iff K r (idx k)]
    exact mem_of_ambient_biproduct (IsFinDim K Q3Vertex) (fdQ3WideRow K r).1
      (fun k ↦ fdQ3Indec K (idx k)) ⟨X, hX, ⟨eTotal ≪≫ biproductFdQ3IndecIso K idx⟩⟩ k
  · rintro ⟨n, idx, ⟨e⟩, hspec⟩
    exact mem_ambient_biproduct (IsFinDim K Q3Vertex) (fdQ3WideRow K r).1
      (fun k ↦ fdQ3Indec K (idx k))
      (fun k ↦ (fdQ3WideRow_mem_fdQ3Indec_iff K r (idx k)).mpr (hspec k))
      X (e ≪≫ biproductFdQ3IndecIso K idx)

/-- Minimality of each Table 1 row: any wide subcategory `𝒞` of `mod(Q₃)` containing the
indecomposables specified in row `r` contains `(fdQ3WideRow K r).1`. -/
theorem fdQ3WideRow_le_of_forall_indec (r : Fin 5)
    (𝒞 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)))
    [𝒞.IsWeakSerreClass] (h : ∀ i : Fin 6, q3TableSpec r i = true → 𝒞 (fdQ3Indec K i)) :
    (fdQ3WideRow K r).1 ≤ 𝒞 := by
  intro X hX
  obtain ⟨n, idx, ⟨e⟩, hspec⟩ := (mem_fdQ3WideRow_iff_biproduct_q3Indec K r X).mp hX
  exact mem_ambient_biproduct (IsFinDim K Q3Vertex) 𝒞 (fun k ↦ fdQ3Indec K (idx k))
    (fun k ↦ h (idx k) (hspec k)) X (e ≪≫ biproductFdQ3IndecIso K idx)

/-- For each Table 1 row `r`, `(fdQ3WideRow K r).1` is the smallest wide subcategory of `mod(Q₃)`
containing the specified indecomposables. -/
theorem fdQ3WideRow_eq_iInf (r : Fin 5) :
    (fdQ3WideRow K r).1 =
      ⨅ (𝒞 : ObjectProperty (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex)))
        (_ : 𝒞.IsWeakSerreClass) (_ : ∀ i : Fin 6, q3TableSpec r i = true → 𝒞 (fdQ3Indec K i)),
        𝒞 := by
  apply le_antisymm
  · exact le_iInf fun 𝒞 ↦ le_iInf fun _ ↦ le_iInf fun h ↦
      fdQ3WideRow_le_of_forall_indec K r 𝒞 h
  · let _ := (fdQ3WideRow K r).2.1
    exact iInf_le_of_le (fdQ3WideRow K r).1
      (iInf_le_of_le ‹_› (iInf_le _ fun i hi ↦
        (fdQ3WideRow_mem_fdQ3Indec_iff K r i).mpr hi))

end Table1Matrix

/-! ### 4. Completeness of Table 1 and Induced Recollements -/

section CompletenessAndInduced

/-- **Table 1 completeness equivalence**: there are exactly five wide subcategories of `mod(Q₃)`
containing `i_*(mod(Q₁))`. -/
@[expose]
noncomputable def q3WideContainingEquivFin5 :
    WideSubcategoryContaining
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex))
      ((⊤ : ObjectProperty _).map (fdQ3ILowerStar.{u, u} K)) ≃ Fin 5 :=
  (wideSubcategoryContainingEquiv (fdQuiverA3Recollement.{u, u} K)).trans (q2WideEquivFin5 K)

@[simp]
theorem q3WideContainingEquivFin5_symm_apply (r : Fin 5) :
    (q3WideContainingEquivFin5 K).symm r = fdQ3WideRow K r := by
  apply Subtype.ext
  change ((q2WideEquivFin5 K).symm r).1.inverseImage (fdQ3JStar K) = (fdQ3WideRow K r).1
  rw [q2WideEquivFin5_symm_apply]
  exact (congrArg Subtype.val (fdQ3WideRow_eq_symm K r)).symm

@[simp]
theorem q3WideContainingEquivFin5_apply_row (r : Fin 5) :
    q3WideContainingEquivFin5 K (fdQ3WideRow K r) = r := by
  rw [← q3WideContainingEquivFin5_symm_apply K r, Equiv.apply_symm_apply]

/-- Every wide subcategory `𝒞` of `mod(Q₃)` containing `i_*(mod(Q₁))` is uniquely equal to one
of the five Table 1 wide subcategories `fdQ3WideRow K r`. -/
theorem exists_unique_fdQ3WideRow_eq
    (𝒞 : WideSubcategoryContaining
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q3Vertex))
      ((⊤ : ObjectProperty _).map (fdQ3ILowerStar.{u, u} K))) :
    ∃! r : Fin 5, 𝒞 = fdQ3WideRow K r := by
  refine ⟨q3WideContainingEquivFin5 K 𝒞, ?_, ?_⟩
  · dsimp only
    rw [← q3WideContainingEquivFin5_symm_apply K (q3WideContainingEquivFin5 K 𝒞),
      Equiv.symm_apply_apply]
  · intro r hr
    rw [hr, q3WideContainingEquivFin5_apply_row]

/-- Transport of `WideSubcategory` along any categorical equivalence between abelian categories. -/
@[expose]
noncomputable def wideSubcategoryEquivOfEquiv
    {C C' : Type*} [Category* C] [Abelian C] [Category* C'] [Abelian C'] (e : C ≌ C') :
    WideSubcategory C ≃ WideSubcategory C' where
  toFun 𝒲 := by
    let _ := 𝒲.2
    exact ⟨𝒲.1.inverseImage e.inverse, inferInstance⟩
  invFun 𝒲' := by
    let _ := 𝒲'.2
    exact ⟨𝒲'.1.inverseImage e.functor, inferInstance⟩
  left_inv 𝒲 := by
    apply Subtype.ext
    ext X
    let _ := 𝒲.2
    exact ⟨fun h ↦ 𝒲.1.prop_of_iso (e.unitIso.app X).symm h,
      fun h ↦ 𝒲.1.prop_of_iso (e.unitIso.app X) h⟩
  right_inv 𝒲' := by
    apply Subtype.ext
    ext Y
    let _ := 𝒲'.2
    exact ⟨fun h ↦ 𝒲'.1.prop_of_iso (e.counitIso.app Y) h,
      fun h ↦ 𝒲'.1.prop_of_iso (e.counitIso.app Y).symm h⟩

/-- Classification equivalence in `mod(Λ)`: there are exactly five wide subcategories of
`mod(Λ)` containing `i_*(mod(Λ/ΛeΛ))`. -/
noncomputable def moduleA3WideContainingEquivFin5 :
    @WideSubcategoryContaining
      (ObjectProperty.FullSubcategory (ModuleCat.finDimProp K (a3PathAlgebra K))) _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass _ _ _ _
        (@ObjectProperty.instIsWeakSerreClassOfIsSerreClass _ _ _ _ ⟨⟩))
      ((⊤ : ObjectProperty _).map (fdModuleA3Recollement K).iLowerStar) ≃ Fin 5 :=
  (wideSubcategoryContainingEquiv (fdModuleA3Recollement K)).trans
    ((wideSubcategoryEquivOfEquiv
      ((fdQuiverRepEquivFdMod K Q2).trans (fdModEquivOfAlgEquiv K (cornerAlgEquivQ2 K))).symm).trans
        (q2WideEquivFin5 K))

/-- Theorem 3.8 / Theorem 1.2 instantiated on each of the five Table 1 rows `fdQ3WideRow K r`:
each `𝒞_r` yields an induced abelian recollement `(mod(Q₁), 𝒞_r, j^*(𝒞_r))`. -/
noncomputable def inducedRecollement_fdQ3WideRow (r : Fin 5) :
    let _ := (fdQ3WideRow K r).2.1
    @CategoryTheory.Abelian.Recollement
      (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} K Q1Vertex)) _ _
      (fdQ3WideRow K r).1.FullSubcategory _ _
      ((fdQ3WideRow K r).1.map (fdQ3JStar K)).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass _ _ _
        ((fdQ3WideRow K r).1.map (fdQ3JStar K))
        (isWeakSerreClass_map_jStar (fdQuiverA3Recollement.{u, u} K)
          (fdQ3WideRow K r).1 (fdQ3WideRow K r).2.2)) :=
  let _ := (fdQ3WideRow K r).2.1
  inducedRecollement (fdQuiverA3Recollement.{u, u} K) (fdQ3WideRow K r).1 (fdQ3WideRow K r).2.2

/-- Non-vacuity witness on Table 1 Row 2 (`𝒞₂ = add(S₁, P₂, M₂₃)`): all three categories of
the reduced recollement `(mod(Q₁), 𝒞₂, j^*(𝒞₂))` are non-trivial (`S₁`, `P₂`, `M₂₃`, and
`2/3 = j^*(P₂)` are non-zero objects, while `S₃ ∉ 𝒞₂`). -/
theorem nonvacuous_inducedRecollement_row1 :
    let _ := (fdQ3WideRow K 1).2.1
    ∃ (P₂ M₂₃ : (fdQ3WideRow K 1).1.FullSubcategory)
      (W₂₃ : ((fdQ3WideRow K 1).1.map (fdQ3JStar K)).FullSubcategory),
      P₂.obj = fdP2 K ∧ M₂₃.obj = fdM23 K ∧ W₂₃.obj = fdQ2P23 K ∧
      ¬ IsZero P₂ ∧ ¬ IsZero M₂₃ ∧ ¬ IsZero W₂₃ ∧ ¬ (fdQ3WideRow K 1).1 (fdS3 K) := by
  have hP2 : (fdQ3WideRow K 1).1 (fdP2 K) := (fdQ3WideRow_mem_fdQ3Indec_iff K 1 2).mpr rfl
  have hM23 : (fdQ3WideRow K 1).1 (fdM23 K) := (fdQ3WideRow_mem_fdQ3Indec_iff K 1 3).mpr rfl
  have hW23 : ((fdQ3WideRow K 1).1.map (fdQ3JStar K)) (fdQ2P23 K) := by
    rw [map_jStar_fdQ3WideRow K 1]
    exact fdQ2WideProj_fdQ2P23 K
  have hNotP2 : ¬ IsZero (⟨fdP2 K, hP2⟩ : (fdQ3WideRow K 1).1.FullSubcategory) := by
    intro hZ
    rw [IsZero.iff_id_eq_zero] at hZ
    have hZ' : (𝟙 (q3P2 K) : q3P2 K ⟶ q3P2 K) = 0 :=
      (ObjectProperty.ι (IsFinDim K Q3Vertex)).congr_map
        ((ObjectProperty.ι (fdQ3WideRow K 1).1).congr_map hZ)
    exact not_isZero_K0' K
      (((IsZero.iff_id_eq_zero _).mpr hZ').obj (Q3Vertex.v2 : Paths Q3Vertex))
  have hNotM23 : ¬ IsZero (⟨fdM23 K, hM23⟩ : (fdQ3WideRow K 1).1.FullSubcategory) := by
    intro hZ
    rw [IsZero.iff_id_eq_zero] at hZ
    have hZ' : (𝟙 (q3M23 K) : q3M23 K ⟶ q3M23 K) = 0 :=
      (ObjectProperty.ι (IsFinDim K Q3Vertex)).congr_map
        ((ObjectProperty.ι (fdQ3WideRow K 1).1).congr_map hZ)
    exact not_isZero_K0' K
      (((IsZero.iff_id_eq_zero _).mpr hZ').obj (Q3Vertex.v2 : Paths Q3Vertex))
  have hNotW23 : ¬ IsZero (⟨fdQ2P23 K, hW23⟩ :
      ((fdQ3WideRow K 1).1.map (fdQ3JStar K)).FullSubcategory) := by
    intro hZ
    rw [IsZero.iff_id_eq_zero] at hZ
    have hZ' : (𝟙 (q2P23 K) : q2P23 K ⟶ q2P23 K) = 0 :=
      (ObjectProperty.ι (IsFinDim K Q2)).congr_map
        ((ObjectProperty.ι ((fdQ3WideRow K 1).1.map (fdQ3JStar K))).congr_map hZ)
    exact (not_isZero_indecProjRep (k := K) (Q := Q2) _root_.TauCeti.Quiver.Kronecker.src)
      ((IsZero.iff_id_eq_zero _).mpr hZ')
  have hNotS3 : ¬ (fdQ3WideRow K 1).1 (fdS3 K) := by
    have := (fdQ3WideRow_mem_fdQ3Indec_iff K 1 1).not.mpr (by decide)
    exact this
  exact ⟨⟨fdP2 K, hP2⟩, ⟨fdM23 K, hM23⟩, ⟨fdQ2P23 K, hW23⟩,
    rfl, rfl, rfl, hNotP2, hNotM23, hNotW23, hNotS3⟩

end CompletenessAndInduced

end Papers.arxiv_1801_04410
