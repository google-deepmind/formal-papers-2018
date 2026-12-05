module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Operator-Valued Completely Positive Maps and Operator States

Formalizes Section 2 of Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"*
(`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)): unital $C^*$-algebras
`CAlg`, completely positive maps and positive maps, adjoint action maps `adjointActionCP`,
self-adjointness and composition closure (Lemma 2.6), the categories `OCP` and `OpSt` of
operator-valued completely positive maps and operator states (Definition 2.7, Lemma 2.30), the
implication hierarchy among morphism conditions (Remark 2.9, Examples 2.12, 2.14, 2.17,
2.22), the
direct-sum decomposition for morphisms of operator states (Proposition 2.27), and
the contravariant pullback functors `OCPFunctor` and `OpStFunctor` (Lemma 2.32,
Lemma 2.34).

## Main declarations

- `CAlg`, `adjointActionCP`, `cpOfStarAlgHom`, `cpOfPositiveFunctional`, `tracialCP`.
- `compPositive`, `compCP`, `positiveLinearMap_map_star`.
- `OCP`, `OCPHom`, `OpSt`, `OpStHom`, `opStToOCP`, `opstHom_adjoint_comm`.
- `exImplication1_witness`, `exImplication2_witness`, `exists_opStHom_iff_directSum`.
- `OCPFunctor`, `OpStFunctor`.

## Source correspondence

- *Compositionality* 1, Issue 2 (2019) (`arXiv:1807.02533v2`), Section 2:
  - Definition 2.2: `isPositiveElement_iff_nonneg`, `CompletelyPositiveMap`.
  - Example 2.4: `cpOfStarAlgHom`, `adjointActionCP`, `adjointActionCP_comp`,
    `adjointActionCP_unital_iff`, `nonnegCombAdjointActionCP`.
  - Lemma 2.6: `compPositive`, `compCP`, `compCP_map_one`,
    `positiveLinearMap_map_star`.
  - Definition 2.7: `OCP`, `OCPHom`, `OCP.IsOperatorState`, `OpSt`, `OpStHom`.
  - Remark 2.9: `opStHom_eq_of_adjointAction_eq`,
    `opStHom_adjoint_action_rev`, `opStHom_tfae_of_unitary`.
  - Example 2.12, Example 2.14, Example 2.17,
    Example 2.22: `cpOfPositiveFunctional`, `ocpHom_complex_iff`,
    `tracialCP`, `tracial_any_morphism`, `exImplication1_witness`, `exImplication2_witness`.
  - Proposition 2.27: `opstHom_adjoint_comm`,
    `exists_opStHom_iff_directSum`.
  - Lemma 2.30, Lemma 2.32, Lemma 2.34: `OCPFunctor`,
    `OpStFunctor`, `opStToOCP`.
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace

section CAlgCategory

universe u

/-- Unital $C^*$-algebra bundled with its canonical spectral order (Notation 2.1). -/
structure CAlg : Type (u + 1) where
  /-- The underlying unital $C^*$-algebra type. -/
  carrier : Type u
  /-- `CStarAlgebra` structure on `carrier`. -/
  [instCStarAlgebra : CStarAlgebra carrier]
  /-- `PartialOrder` structure on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- `StarOrderedRing` structure on `carrier`. -/
  [instStarOrderedRing : StarOrderedRing carrier]

instance (A : CAlg.{u}) : CStarAlgebra A.carrier := A.instCStarAlgebra
instance (A : CAlg.{u}) : PartialOrder A.carrier := A.instPartialOrder
instance (A : CAlg.{u}) : StarOrderedRing A.carrier := A.instStarOrderedRing

instance : CoeSort CAlg.{u} (Type u) := ⟨CAlg.carrier⟩

/-- Wrap a unital $C^*$-algebra already carrying `[PartialOrder]` and `[StarOrderedRing]`
into `CAlg`. -/
abbrev CAlg.of (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : CAlg.{u} :=
  ⟨A⟩

/-- Wrap any unital $C^*$-algebra into `CAlg` using `CStarAlgebra.spectralOrder`. -/
noncomputable def CAlg.ofSpectral (A : Type u) [CStarAlgebra A] : CAlg.{u} :=
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  ⟨A⟩

/-- Category $\mathbf{C^*\text{-}Alg}$ of unital $C^*$-algebras and unital $\star$-homomorphisms. -/
instance instCategoryCAlg : Category CAlg.{u} where
  Hom A B := A →⋆ₐ[ℂ] B
  id A := StarAlgHom.id ℂ A
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CAlgCategory

section CPMapsAndPositivity

/-- Equivalence between `a = b* b` and `0 ≤ a` in a $C^*$-algebra (Definition 2.2). -/
theorem isPositiveElement_iff_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    (∃ b : A, a = star b * b) ↔ 0 ≤ a := by
  simpa only [eq_comm] using CStarAlgebra.nonneg_iff_eq_star_mul_self.symm

/-- Every unital $\star$-homomorphism between unital $C^*$-algebras is completely positive
and unital (Example 2.4 (a)). -/
noncomputable def cpOfStarAlgHom {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) : A →CP B :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap f

@[simp] theorem cpOfStarAlgHom_apply {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (a : A) :
    cpOfStarAlgHom f a = f a := rfl

theorem cpOfStarAlgHom_map_one {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) :
    cpOfStarAlgHom f 1 = 1 :=
  map_one f

/-- The adjoint action map $\mathrm{Ad}_T : \mathcal{B}(\mathcal{K}) \to \mathcal{B}(\mathcal{L})$
defined by $A \mapsto T A T^*$ (Example 2.4 (b)). -/
noncomputable def adjointActionCP {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (T : K →L[ℂ] L) : (K →L[ℂ] K) →CP (L →L[ℂ] L) :=
  CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (K →L[ℂ] K)) T.adjoint

@[simp] theorem adjointActionCP_apply {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (T : K →L[ℂ] L) (A : K →L[ℂ] K) :
    adjointActionCP T A = T ∘L A ∘L T.adjoint := by
  ext x
  change (T.adjoint).adjoint (A (T.adjoint x)) = _
  rw [ContinuousLinearMap.adjoint_adjoint]; rfl

theorem adjointActionCP_unital_iff {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (T : K →L[ℂ] L) :
    adjointActionCP T 1 = 1 ↔ Isometry T.adjoint := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, adjointActionCP_apply,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Composition functoriality $\mathrm{Ad}_S \circ \mathrm{Ad}_T = \mathrm{Ad}_{ST}$
(Example 2.4 (b)). -/
theorem adjointActionCP_comp {K L M : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (S : L →L[ℂ] M) (T : K →L[ℂ] L) (A : K →L[ℂ] K) :
    adjointActionCP S (adjointActionCP T A) = adjointActionCP (S ∘L T) A := by
  ext x
  simp [adjointActionCP_apply, ContinuousLinearMap.adjoint_comp]

private theorem cstarMatrix_smul_nonneg {k : ℕ} {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {r : ℝ} (hr : 0 ≤ r)
    {M : CStarMatrix (Fin k) (Fin k) B} (hM : 0 ≤ M) : 0 ≤ (r : ℂ) • M := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨(Real.sqrt r : ℂ) • R, ?_⟩
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr, ← hR]

/-- Non-negative linear combinations of adjoint action maps are completely positive
(Example 2.4 (c)). -/
noncomputable def nonnegCombAdjointActionCP {K L : Type*} {ι : Type*} (s : Finset ι)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (T : ι → (K →L[ℂ] L)) :
    (K →L[ℂ] K) →CP (L →L[ℂ] L) where
  toLinearMap := ∑ i ∈ s, (c i : ℂ) • (adjointActionCP (T i)).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hmap : M.map (⇑(∑ i ∈ s, (c i : ℂ) • (adjointActionCP (T i)).toLinearMap)) =
        ∑ i ∈ s, (c i : ℂ) • M.map (adjointActionCP (T i)) := by
      classical
      clear hc
      induction s using Finset.induction_on with
      | empty => ext p q; simp [CStarMatrix.map_apply]
      | insert a s ha ih =>
        refine CStarMatrix.ext fun p q ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.map_apply,
          LinearMap.add_apply, CStarMatrix.add_apply]
        refine congrArg₂ (· + ·) rfl ?_
        simpa [CStarMatrix.map_apply] using
          congrArg (fun N : CStarMatrix (Fin k) (Fin k) (L →L[ℂ] L) ↦ N p q) ih
    rw [hmap]
    exact Finset.sum_nonneg fun i hi ↦
      cstarMatrix_smul_nonneg (hc i hi) ((adjointActionCP (T i)).map_cstarMatrix_nonneg _ hM)

@[simp] theorem nonnegCombAdjointActionCP_apply {K L : Type*} {ι : Type*} (s : Finset ι)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (T : ι → (K →L[ℂ] L)) (A : K →L[ℂ] K) :
    nonnegCombAdjointActionCP s c hc T A =
      ∑ i ∈ s, (c i : ℂ) • (T i ∘L A ∘L (T i).adjoint) := by
  change (∑ i ∈ s, (c i : ℂ) • (adjointActionCP (T i)).toLinearMap) A = _
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply]
  change (c i : ℂ) • adjointActionCP (T i) A = _
  rw [adjointActionCP_apply]

/-- Composition of positive linear maps (Lemma 2.6). -/
def compPositive {A B C : Type*} [AddCommMonoid A] [PartialOrder A]
    [AddCommMonoid B] [PartialOrder B] [AddCommMonoid C] [PartialOrder C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (ψ : B →ₚ[ℂ] C) (φ : A →ₚ[ℂ] B) : A →ₚ[ℂ] C :=
  ψ.comp φ

@[simp] theorem compPositive_apply {A B C : Type*} [AddCommMonoid A] [PartialOrder A]
    [AddCommMonoid B] [PartialOrder B] [AddCommMonoid C] [PartialOrder C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (ψ : B →ₚ[ℂ] C) (φ : A →ₚ[ℂ] B) (a : A) :
    compPositive ψ φ a = ψ (φ a) := rfl

/-- Composition of completely positive maps (Lemma 2.6). -/
def compCP {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ψ : B →CP C) (φ : A →CP B) : A →CP C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    change 0 ≤ (M.map φ).map ψ
    exact ψ.map_cstarMatrix_nonneg' k (M.map φ) (φ.map_cstarMatrix_nonneg' k M hM)

@[simp] theorem compCP_apply {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ψ : B →CP C) (φ : A →CP B) (a : A) :
    compCP ψ φ a = ψ (φ a) := rfl

theorem compCP_map_one {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ψ : B →CP C) (φ : A →CP B) (hφ : φ 1 = 1) (hψ : ψ 1 = 1) :
    compCP ψ φ 1 = 1 := by
  simp [hφ, hψ]

/-- Every positive linear map between $C^*$-algebras preserves `star` (Lemma 2.6). -/
theorem positiveLinearMap_map_star {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →ₚ[ℂ] B) (a : A) : φ (star a) = star (φ a) :=
  map_star φ a

end CPMapsAndPositivity

section OCPAndOpStCategories

universe u v

/-- An operator-valued completely positive (OCP) map `(K, φ)` on a $C^*$-algebra `A`
(Definition 2.7). Hilbert spaces live in `Type (max u v)` so `StinespringSpace` shares
the same universe level. -/
structure OCP (A : CAlg.{u}) : Type (max u v + 1) where
  /-- The Hilbert space `K` on which the operator-valued map acts. -/
  space : Type (max u v)
  /-- `NormedAddCommGroup` structure on `space`. -/
  [instNormedAddCommGroup : NormedAddCommGroup space]
  /-- `InnerProductSpace` structure on `space`. -/
  [instInnerProductSpace : InnerProductSpace ℂ space]
  /-- `CompleteSpace` structure on `space`. -/
  [instCompleteSpace : CompleteSpace space]
  /-- The completely positive linear map `φ : A →CP B(K)`. -/
  map : A →CP (space →L[ℂ] space)

instance {A : CAlg.{u}} (X : OCP.{u, v} A) : NormedAddCommGroup X.space :=
  X.instNormedAddCommGroup

instance {A : CAlg.{u}} (X : OCP.{u, v} A) : InnerProductSpace ℂ X.space :=
  X.instInnerProductSpace

instance {A : CAlg.{u}} (X : OCP.{u, v} A) : CompleteSpace X.space :=
  X.instCompleteSpace

/-- Predicate asserting that an OCP map `(K, φ)` is unital, i.e., an operator state
(Definition 2.7). -/
def OCP.IsOperatorState {A : CAlg.{u}} (X : OCP.{u, v} A) : Prop :=
  X.map 1 = 1

/-- Morphism of OCP maps `T : (K, φ) → (L, ψ)` satisfying `T ∘ φ(a) = ψ(a) ∘ T` for all `a ∈ A`
(Definition 2.7). -/
@[ext]
structure OCPHom {A : CAlg.{u}} (X Y : OCP.{u, v} A) : Type (max u v) where
  /-- The underlying bounded linear operator `T : K →L[ℂ] L`. -/
  toCLM : X.space →L[ℂ] Y.space
  comm : ∀ a : A, toCLM.comp (X.map a) = (Y.map a).comp toCLM

/-- Category $\mathbf{OCP}(\mathcal{A})$ (Lemma 2.30). -/
instance instCategoryOCP (A : CAlg.{u}) : Category (OCP.{u, v} A) where
  Hom X Y := OCPHom X Y
  id X := ⟨ContinuousLinearMap.id ℂ X.space, fun _ ↦ rfl⟩
  comp T S :=
    { toCLM := S.toCLM.comp T.toCLM
      comm a := by
        rw [ContinuousLinearMap.comp_assoc, T.comm a, ← ContinuousLinearMap.comp_assoc,
          S.comm a, ContinuousLinearMap.comp_assoc] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp] theorem ocp_id_toCLM {A : CAlg.{u}} (X : OCP.{u, v} A) :
    OCPHom.toCLM (𝟙 X) = ContinuousLinearMap.id ℂ X.space := rfl

@[simp] theorem ocp_comp_toCLM {A : CAlg.{u}} {X Y Z : OCP.{u, v} A}
    (T : X ⟶ Y) (S : Y ⟶ Z) :
    (T ≫ S).toCLM = S.toCLM.comp T.toCLM := rfl

/-- Objects of $\mathbf{OpSt}(\mathcal{A})$: operator states on `A` (Definition 2.7). -/
def OpSt (A : CAlg.{u}) : Type (max u v + 1) :=
  { X : OCP.{u, v} A // X.IsOperatorState }

/-- Morphism of operator states: a morphism of OCP maps whose underlying operator is an isometry
(Definition 2.7). -/
@[ext]
structure OpStHom {A : CAlg.{u}} (X Y : OpSt.{u, v} A) : Type (max u v) where
  /-- The underlying morphism of OCP maps. -/
  toOCPHom : X.1 ⟶ Y.1
  isometry : Isometry toOCPHom.toCLM

/-- Category $\mathbf{OpSt}(\mathcal{A})$ (Lemma 2.30). -/
instance instCategoryOpSt (A : CAlg.{u}) : Category (OpSt.{u, v} A) where
  Hom X Y := OpStHom X Y
  id X := ⟨𝟙 X.1, isometry_id⟩
  comp T S := ⟨T.toOCPHom ≫ S.toOCPHom, S.isometry.comp T.isometry⟩
  id_comp T := by apply OpStHom.ext; exact Category.id_comp T.toOCPHom
  comp_id T := by apply OpStHom.ext; exact Category.comp_id T.toOCPHom
  assoc T S U := by apply OpStHom.ext; exact Category.assoc T.toOCPHom S.toOCPHom U.toOCPHom

@[simp] theorem opSt_id_toOCPHom {A : CAlg.{u}} (X : OpSt.{u, v} A) :
    OpStHom.toOCPHom (𝟙 X) = 𝟙 X.1 := rfl

@[simp] theorem opSt_comp_toOCPHom {A : CAlg.{u}} {X Y Z : OpSt.{u, v} A}
    (T : X ⟶ Y) (S : Y ⟶ Z) :
    (T ≫ S).toOCPHom = T.toOCPHom ≫ S.toOCPHom := rfl

/-- Canonical subcategory inclusion $\mathbf{OpSt}(\mathcal{A}) \hookrightarrow
\mathbf{OCP}(\mathcal{A})$ (Lemma 2.30). -/
noncomputable def opStToOCP (A : CAlg.{u}) : OpSt.{u, v} A ⥤ OCP.{u, v} A where
  obj X := X.1
  map T := T.toOCPHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem opStToOCP_faithful (A : CAlg.{u}) : (opStToOCP.{u, v} A).Faithful where
  map_injective h := OpStHom.ext h

/-- Adjoint equivariance `T^* ∘ ψ(a) = φ(a) ∘ T^*` for any morphism of OCP maps
(proof of Proposition 2.27 and Remark 2.31). -/
theorem opstHom_adjoint_comm {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (a : A) :
    T.toCLM.adjoint.comp (Y.map a) = (X.map a).comp T.toCLM.adjoint := by
  have hstar := congrArg ContinuousLinearMap.adjoint (T.comm (star a))
  simp only [ContinuousLinearMap.adjoint_comp, X.map.map_star_eq, Y.map.map_star_eq,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint] at hstar
  exact hstar.symm

end OCPAndOpStCategories

section RemarkAndExamples

universe u v

/-- Forward chain of implications in Remark 2.9 when `T` is an isometry:
`(2.10) ⇒ (2.8) ⇒ (2.11)`. -/
theorem opStHom_eq_of_adjointAction_eq {A : CAlg.{u}} (X Y : OCP.{u, v} A)
    (T : X.space →L[ℂ] Y.space) (hT : Isometry T)
    (h27 : ∀ a : A, adjointActionCP T (X.map a) = Y.map a) :
    ∀ a : A, T.comp (X.map a) = (Y.map a).comp T := fun a ↦ by
  have hT' : T.adjoint ∘L T = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self T).mp hT
  have h1 := congrArg (fun f : Y.space →L[ℂ] Y.space ↦ f.comp T) (h27 a)
  rw [adjointActionCP_apply, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    hT', ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at h1
  exact h1

theorem opStHom_adjoint_action_rev {A : CAlg.{u}} (X Y : OCP.{u, v} A)
    (T : X.space →L[ℂ] Y.space) (hT : Isometry T)
    (h25 : ∀ a : A, T.comp (X.map a) = (Y.map a).comp T) :
    ∀ a : A, X.map a = adjointActionCP T.adjoint (Y.map a) := fun a ↦ by
  have hT' : T.adjoint ∘L T = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self T).mp hT
  have h1 := congrArg (fun f : X.space →L[ℂ] Y.space ↦ T.adjoint.comp f) (h25 a)
  rw [← ContinuousLinearMap.comp_assoc, hT', ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] at h1
  rw [adjointActionCP_apply, ContinuousLinearMap.adjoint_adjoint]
  exact h1

/-- Equivalence of all three conditions `(2.10)`, `(2.8)`, `(2.11)` in Remark 2.9
when `T` is unitary (`Isometry T` and `Isometry T†`). -/
theorem opStHom_tfae_of_unitary {A : CAlg.{u}} (X Y : OCP.{u, v} A)
    (T : X.space →L[ℂ] Y.space) (hT : Isometry T) (hTadj : Isometry T.adjoint) :
    List.TFAE
      [ ∀ a : A, adjointActionCP T (X.map a) = Y.map a,
        ∀ a : A, T.comp (X.map a) = (Y.map a).comp T,
        ∀ a : A, X.map a = adjointActionCP T.adjoint (Y.map a) ] := by
  have hTadj' : T ∘L T.adjoint = 1 := by
    simpa [ContinuousLinearMap.adjoint_adjoint] using
      (ContinuousLinearMap.isometry_iff_adjoint_comp_self T.adjoint).mp hTadj
  tfae_have 1 → 2 := opStHom_eq_of_adjointAction_eq X Y T hT
  tfae_have 2 → 3 := opStHom_adjoint_action_rev X Y T hT
  tfae_have 3 → 2 := fun h28 a ↦ by
    have h1 := congrArg (fun f : X.space →L[ℂ] X.space ↦ T.comp f) (h28 a)
    rw [adjointActionCP_apply, ContinuousLinearMap.adjoint_adjoint,
      ← ContinuousLinearMap.comp_assoc, hTadj', ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at h1
    exact h1
  tfae_have 2 → 1 := fun h25 a ↦ by
    have h1 := congrArg (fun f : X.space →L[ℂ] Y.space ↦ f.comp T.adjoint) (h25 a)
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      hTadj', ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at h1
    rw [adjointActionCP_apply]
    exact h1
  tfae_finish

/-- Stinespring Theorem 3 (used in Example 2.12 and Example 2.14): every positive
linear functional into $\mathbb{C}$ induces a completely positive map `A →CP (ℂ →L[ℂ] ℂ)` via its
GNS representation. -/
noncomputable def cpOfPositiveFunctional {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) : A →CP (ℂ →L[ℂ] ℂ) :=
  let ξ₀ : ω.GNS := (ω.toPreGNS 1 : ω.GNS)
  let V : ℂ →L[ℂ] ω.GNS := LinearMap.toContinuousLinearMap
    { toFun z := z • ξ₀
      map_add' _ _ := add_smul _ _ _
      map_smul' _ _ := mul_smul _ _ _ }
  CStarAlgebra.compressionCP ω.gnsStarAlgHom.toNonUnitalStarAlgHom V

theorem cpOfPositiveFunctional_apply_one {A : Type u} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) (a : A) :
    cpOfPositiveFunctional ω a (1 : ℂ) = ω a := by
  set ξ₀ : ω.GNS := (ω.toPreGNS 1 : ω.GNS)
  have hinner : ⟪(1 : ℂ), cpOfPositiveFunctional ω a (1 : ℂ)⟫_ℂ = ω a := by
    dsimp only [cpOfPositiveFunctional]
    rw [CStarAlgebra.compressionCP_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    change ⟪ξ₀, ω.gnsNonUnitalStarAlgHom a ξ₀⟫_ℂ = ω a
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
      PositiveLinearMap.leftMulMapPreGNS_apply, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    simp
  simpa using hinner

/-- Example 2.12: morphisms between scalar-valued OCP maps on $\mathbb{C}$. -/
theorem ocpHom_complex_iff {A : CAlg.{0}} (ω₁ ω₂ : A →ₚ[ℂ] ℂ) :
    let X₁ : OCP.{0, 0} A := ⟨ℂ, cpOfPositiveFunctional ω₁⟩
    let X₂ : OCP.{0, 0} A := ⟨ℂ, cpOfPositiveFunctional ω₂⟩
    ∀ T : ℂ →L[ℂ] ℂ,
      (∀ a : A, T.comp (X₁.map a) = (X₂.map a).comp T) ↔
        (T 1 = 0 ∨ ω₁ = ω₂) := by
  intro X₁ X₂ T
  constructor
  · intro h
    by_cases hz : T 1 = 0
    · exact Or.inl hz
    · right
      ext a
      have ha := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1) (h a)
      have hT : ∀ w : ℂ, T w = w * T 1 := fun w ↦ by
        have hm := T.map_smul w (1 : ℂ)
        simpa [smul_eq_mul, mul_comm] using hm
      have hX1 : X₁.map a 1 = ω₁ a := cpOfPositiveFunctional_apply_one ω₁ a
      have hX2 : X₂.map a (T 1) = T 1 * ω₂ a := by
        rw [show T 1 = T 1 • (1 : ℂ) by simp, map_smul, cpOfPositiveFunctional_apply_one]
        simp [smul_eq_mul]
      simp only [ContinuousLinearMap.comp_apply, hX1] at ha
      rw [hT (ω₁ a), hX2] at ha
      exact mul_right_cancel₀ hz (by linear_combination ha)
  · rintro (hz | rfl) a
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      have hT0 : T = 0 := ContinuousLinearMap.ext fun z ↦ by
        rw [show z = z • (1 : ℂ) by simp, map_smul, hz, smul_zero, zero_apply]
      simp [hT0]
    · refine ContinuousLinearMap.ext fun w ↦ ?_
      have hT : ∀ z : ℂ, T z = z • T 1 := fun z ↦ by rw [← map_smul]; simp
      have hM : ∀ z : ℂ, X₁.map a z = z • X₁.map a 1 := fun z ↦ by rw [← map_smul]; simp
      simp only [ContinuousLinearMap.comp_apply]
      rw [hM w, map_smul, hT (X₁.map a 1), hT w, hM (w • T 1)]
      simp only [smul_eq_mul]
      ring

/-- Normalized matrix trace positive linear functional $\frac{1}{m}\mathrm{tr} :
M_m(\mathbb{C}) \to \mathbb{C}$ (Example 2.14). -/
noncomputable def normalizedTracePositive (m : ℕ) :
    CStarMatrix (Fin m) (Fin m) ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ({ toFun := fun M : CStarMatrix (Fin m) (Fin m) ℂ ↦
        ((m : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm M).trace
       map_add' := fun M₁ M₂ ↦ by
         change ((m : ℂ)⁻¹) *
           (CStarMatrix.ofMatrix.symm M₁ + CStarMatrix.ofMatrix.symm M₂).trace = _
         rw [Matrix.trace_add, mul_add]
       map_smul' := fun c M ↦ by
         change ((m : ℂ)⁻¹) * (c • CStarMatrix.ofMatrix.symm M).trace =
           c • (((m : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm M).trace)
         rw [Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_left_comm] } :
      CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ)
    (fun M hM ↦ by
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      have htr : (CStarMatrix.ofMatrix.symm (star R * R)).trace =
          ∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (R j i) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, CStarMatrix.mul_apply, CStarMatrix.star_apply,
          CStarMatrix.ofMatrix_symm_apply]
        simp_rw [Complex.star_def, mul_comm (starRingEnd ℂ (R _ _)), Complex.mul_conj]
      change 0 ≤ ((m : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm (star R * R)).trace
      rw [htr]
      have hnonneg : (0 : ℂ) ≤ ∑ i : Fin m, ∑ j : Fin m, ((Complex.normSq (R j i) : ℝ) : ℂ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
      have hinv : (0 : ℂ) ≤ ((m : ℂ)⁻¹) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg m))
      exact mul_nonneg hinv hnonneg)

@[simp] theorem normalizedTracePositive_apply (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) ℂ) :
    normalizedTracePositive m M = ((m : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm M).trace := rfl

/-- Unital $\star$-algebra isomorphism `(ℂ →L[ℂ] ℂ) →⋆ₐ[ℂ] ℂ` evaluating at `1`. -/
noncomputable def evalOneStarAlgHom : (ℂ →L[ℂ] ℂ) →⋆ₐ[ℂ] ℂ where
  toFun T := T 1
  map_one' := rfl
  map_mul' S T := by
    change S (T 1) = S 1 * T 1
    calc S (T 1) = S (T 1 • (1 : ℂ)) := by simp
      _ = T 1 • S 1 := map_smul S _ _
      _ = S 1 * T 1 := by simp [smul_eq_mul, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change (algebraMap ℂ (ℂ →L[ℂ] ℂ) c) 1 = c
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    have h1 : ⟪(1 : ℂ), T.adjoint 1⟫_ℂ = ⟪T 1, (1 : ℂ)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right T 1 1
    simpa [RCLike.inner_apply, Complex.star_def] using h1

/-- Unital $\star$-homomorphism embedding $\mathbb{C}$ as scalar operators on
$\mathbb{C}^p$. -/
noncomputable def scalarEndStarAlgHom (p : ℕ) :
    ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p)) where
  toFun z := z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p))
  map_one' := one_smul _ _
  map_mul' z w := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (z * w) • x = z • (w • x)
    rw [mul_smul]
  map_zero' := zero_smul _ _
  map_add' z w := add_smul z w (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)))
  commutes' _ := rfl
  map_star' z := by
    change (star z) • (1 : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p)) =
      star (z • 1)
    rw [star_smul, star_one]

/-- The tracial CPU map $\tau : M_m(\mathbb{C}) \to \mathcal{B}(\mathbb{C}^p)$ sending
$A \mapsto \frac{1}{m}\mathrm{tr}(A)\mathds{1}_p$ (Example 2.14). -/
noncomputable def tracialCP (m p : ℕ) :
    CStarMatrix (Fin m) (Fin m) ℂ →CP
      (EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p)) :=
  compCP (cpOfStarAlgHom ((scalarEndStarAlgHom p).comp evalOneStarAlgHom))
    (cpOfPositiveFunctional (normalizedTracePositive m))

@[simp] theorem tracialCP_apply (m p : ℕ) (M : CStarMatrix (Fin m) (Fin m) ℂ) :
    tracialCP m p M =
      (((m : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm M).trace) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)) := by
  dsimp only [tracialCP]
  rw [compCP_apply, cpOfStarAlgHom_apply, StarAlgHom.comp_apply]
  dsimp only [evalOneStarAlgHom, scalarEndStarAlgHom]
  change (cpOfPositiveFunctional (normalizedTracePositive m) M 1) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)) = _
  rw [cpOfPositiveFunctional_apply_one, normalizedTracePositive_apply]

theorem tracialCP_unital (m p : ℕ) (hm : 0 < m) :
    tracialCP m p 1 = 1 := by
  rw [tracialCP_apply]
  have htr : (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin m) (Fin m) ℂ)).trace = (m : ℂ) := by
    simp [Matrix.trace]
  rw [htr, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  rfl

/-- Any bounded linear map $T : \mathbb{C}^p \to \mathbb{C}^q$ defines a morphism of OCP maps
between tracial maps (Example 2.14). -/
theorem tracial_any_morphism (m p q : ℕ)
    (T : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin q)) :
    let X : OCP.{0, 0} (CAlg.of (CStarMatrix (Fin m) (Fin m) ℂ)) :=
      ⟨EuclideanSpace ℂ (Fin p), tracialCP m p⟩
    let Y : OCP.{0, 0} (CAlg.of (CStarMatrix (Fin m) (Fin m) ℂ)) :=
      ⟨EuclideanSpace ℂ (Fin q), tracialCP m q⟩
    ∀ a : CStarMatrix (Fin m) (Fin m) ℂ, T.comp (X.map a) = (Y.map a).comp T := by
  intro X Y a
  change T.comp (tracialCP m p a) = (tracialCP m q a).comp T
  rw [tracialCP_apply, tracialCP_apply]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- Example 2.17: `(2.8)` does not imply `(2.10)` for operator states. -/
theorem exImplication1_witness :
    let A := CAlg.of (CStarMatrix (Fin 2) (Fin 2) ℂ)
    ∃ (X Y : OpSt.{0, 0} A) (T : X ⟶ Y),
      ¬ (∀ M : A, adjointActionCP T.toOCPHom.toCLM (X.1.map M) = Y.1.map M) := by
  intro A
  let X₀ : OCP.{0, 0} A := ⟨EuclideanSpace ℂ (Fin 1), tracialCP 2 1⟩
  let Y₀ : OCP.{0, 0} A := ⟨EuclideanSpace ℂ (Fin 2), tracialCP 2 2⟩
  have hX : X₀.IsOperatorState := tracialCP_unital 2 1 (by norm_num)
  have hY : Y₀.IsOperatorState := tracialCP_unital 2 2 (by norm_num)
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let T₀ : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun _ ↦ s * v.ofLp 0
        map_add' _ _ := by ext; simp [mul_add]
        map_smul' _ _ := by ext; simp [mul_left_comm] }
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    rw [show s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) by simp [s],
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hT_iso : Isometry T₀ := by
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      one_apply_eq_self]
    simp only [T₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      map_mul, hs_conj]
    linear_combination starRingEnd ℂ (u.ofLp 0) * w.ofLp 0 * (2 * hs_sq)
  let T : OpStHom ⟨X₀, hX⟩ ⟨Y₀, hY⟩ :=
    ⟨⟨T₀, tracial_any_morphism 2 1 2 T₀⟩, hT_iso⟩
  refine ⟨⟨X₀, hX⟩, ⟨Y₀, hY⟩, T, fun h ↦ ?_⟩
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  have heq := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    ⟪e0, f e0⟫_ℂ) (h 1)
  have hTadj_e0 : T₀.adjoint e0 = WithLp.toLp 2 fun _ ↦ s := by
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    simp [T₀, e0, hs_conj, mul_comm]
  have hlhs : ⟪e0, adjointActionCP T₀ (X₀.map 1) e0⟫_ℂ = (2 : ℂ)⁻¹ := by
    rw [adjointActionCP_apply, hX, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hTadj_e0,
      PiLp.inner_apply]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, hs_conj]
    exact hs_sq
  have hrhs : ⟪e0, Y₀.map 1 e0⟫_ℂ = 1 := by
    rw [hY, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, PiLp.inner_apply]
    simp [e0, Fin.sum_univ_two]
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- Example 2.22: `(2.11)` and `Isometry T` do not imply `(2.8)`. -/
theorem exImplication2_witness :
    let A := CAlg.of (CStarMatrix (Fin 2) (Fin 2) ℂ)
    ∃ (X Y : OpSt.{0, 0} A) (T : X.1.space →L[ℂ] Y.1.space),
      Isometry T ∧
      (∀ M : A, X.1.map M = adjointActionCP T.adjoint (Y.1.map M)) ∧
      ¬ (∀ M : A, T.comp (X.1.map M) = (Y.1.map M).comp T) := by
  intro A
  let X₀ : OCP.{0, 0} A := ⟨EuclideanSpace ℂ (Fin 1), tracialCP 2 1⟩
  have hX : X₀.IsOperatorState := tracialCP_unital 2 1 (by norm_num)
  let swapMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let swapCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) swapMat
  have hswap_adj : swapCLM.adjoint = swapCLM := by
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) swapMat).adjoint =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) swapMat
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMat]
  have hswap_iso : Isometry swapCLM.adjoint := by
    rw [hswap_adj, ContinuousLinearMap.isometry_iff_adjoint_comp_self, hswap_adj,
      ← ContinuousLinearMap.mul_def, ← map_mul]
    have h1 : swapMat * swapMat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply]
    rw [h1, map_one]
  let inclHom : CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun M := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm M)
      map_one' := map_one _
      map_mul' _ _ := map_mul _ _ _
      map_zero' := map_zero _
      map_add' _ _ := map_add _ _ _
      commutes' c := by
        change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (CStarMatrix.ofMatrix.symm (algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) c)) =
          algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          c • 1
        rw [map_smul, map_one]
      map_star' x := by
        change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (star (CStarMatrix.ofMatrix.symm x)) =
          star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm x))
        exact map_star _ _ }
  let inclCP : CStarMatrix (Fin 2) (Fin 2) ℂ →CP
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    cpOfStarAlgHom inclHom
  let ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toLinearMap :=
        ((2 : ℂ)⁻¹) • inclCP.toLinearMap +
        ((2 : ℂ)⁻¹) • (compCP (adjointActionCP swapCLM) inclCP).toLinearMap
      map_cstarMatrix_nonneg' k M hM := by
        have h1 : 0 ≤ ((2⁻¹ : ℝ) : ℂ) • M.map inclCP :=
          cstarMatrix_smul_nonneg (by norm_num) (inclCP.map_cstarMatrix_nonneg' k M hM)
        have h2 : 0 ≤ ((2⁻¹ : ℝ) : ℂ) • M.map (compCP (adjointActionCP swapCLM) inclCP) :=
          cstarMatrix_smul_nonneg (by norm_num)
            ((compCP (adjointActionCP swapCLM) inclCP).map_cstarMatrix_nonneg' k M hM)
        have hsum : M.map (((2 : ℂ)⁻¹) • inclCP.toLinearMap +
              ((2 : ℂ)⁻¹) • (compCP (adjointActionCP swapCLM) inclCP).toLinearMap) =
            ((2⁻¹ : ℝ) : ℂ) • M.map inclCP +
              ((2⁻¹ : ℝ) : ℂ) • M.map (compCP (adjointActionCP swapCLM) inclCP) := by
          refine CStarMatrix.ext fun p q ↦ ?_
          rw [CStarMatrix.map_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
            CStarMatrix.smul_apply]
          simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
          rfl
        rw [hsum]
        exact add_nonneg h1 h2 }
  let Y₀ : OCP.{0, 0} A := ⟨EuclideanSpace ℂ (Fin 2), ψ⟩
  have hY : Y₀.IsOperatorState := by
    change ψ 1 = 1
    have hi1 : inclCP 1 = 1 := map_one inclHom
    have hadj1 : adjointActionCP swapCLM 1 = 1 :=
      (adjointActionCP_unital_iff swapCLM).mpr hswap_iso
    change ((2 : ℂ)⁻¹) • inclCP 1 + ((2 : ℂ)⁻¹) • adjointActionCP swapCLM (inclCP 1) = 1
    rw [hi1, hadj1, ← add_smul ((2 : ℂ)⁻¹) ((2 : ℂ)⁻¹)
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))]
    norm_num
  let T : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v.ofLp 0 else 0
        map_add' _ _ := by ext i; fin_cases i <;> simp
        map_smul' _ _ := by ext i; fin_cases i <;> simp }
  have hT_iso : Isometry T := by
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      one_apply_eq_self]
    simp [T, PiLp.inner_apply, RCLike.inner_apply]
  have hy_apply : ∀ (M : A) (w : EuclideanSpace ℂ (Fin 2)),
      Y₀.map M w =
        ((2 : ℂ)⁻¹) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (CStarMatrix.ofMatrix.symm M) w +
          ((2 : ℂ)⁻¹) • swapCLM (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (CStarMatrix.ofMatrix.symm M) (swapCLM.adjoint w)) := fun M w ↦ by
    change (((2 : ℂ)⁻¹) • inclCP.toLinearMap +
      ((2 : ℂ)⁻¹) • (compCP (adjointActionCP swapCLM) inclCP).toLinearMap) M w = _
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      add_apply, smul_apply, smul_apply]
    change _ + ((2 : ℂ)⁻¹) • (adjointActionCP swapCLM (inclCP M)) w = _
    rw [adjointActionCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hmat_0 : ∀ (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (w : EuclideanSpace ℂ (Fin 2)),
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (CStarMatrix.ofMatrix.symm M) w).ofLp 0 = M 0 0 * w.ofLp 0 + M 0 1 * w.ofLp 1 := by
    intro M w
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmat_1 : ∀ (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (w : EuclideanSpace ℂ (Fin 2)),
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (CStarMatrix.ofMatrix.symm M) w).ofLp 1 = M 1 0 * w.ofLp 0 + M 1 1 * w.ofLp 1 := by
    intro M w
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hswap_0 : ∀ w : EuclideanSpace ℂ (Fin 2), (swapCLM w).ofLp 0 = w.ofLp 1 := by
    intro w
    simp [swapCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, swapMat,
      Fin.sum_univ_two]
  have hswap_1 : ∀ w : EuclideanSpace ℂ (Fin 2), (swapCLM w).ofLp 1 = w.ofLp 0 := by
    intro w
    simp [swapCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, swapMat,
      Fin.sum_univ_two]
  refine ⟨⟨X₀, hX⟩, ⟨Y₀, hY⟩, T, hT_iso, fun M ↦ ?_, fun h ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℂ (Fin 1)) ↦
      ext_inner_left ℂ fun (u : EuclideanSpace ℂ (Fin 1)) ↦ ?_
    rw [adjointActionCP_apply, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪u, X₀.map M v⟫_ℂ = ⟪T u, Y₀.map M (T v)⟫_ℂ
    rw [show X₀.map M = tracialCP 2 1 M from rfl, tracialCP_apply, smul_apply,
      ContinuousLinearMap.id_apply, hy_apply M (T v)]
    have hT0 : ∀ x : EuclideanSpace ℂ (Fin 1), (T x).ofLp 0 = x.ofLp 0 := fun _ ↦ rfl
    have hT1 : ∀ x : EuclideanSpace ℂ (Fin 1), (T x).ofLp 1 = 0 := fun _ ↦ rfl
    have htr : (CStarMatrix.ofMatrix.symm M).trace = M 0 0 + M 1 1 :=
      Fin.sum_univ_two _
    rw [htr]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, hswap_adj, hswap_0, hswap_1, hmat_0, hmat_1,
      hT0, hT1, RCLike.inner_apply, smul_eq_mul, map_zero, mul_zero,
      add_zero, zero_add, Nat.cast_ofNat]
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  · let M : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0)
    let e0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
    have heq := congrArg (fun f : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e1, f e0⟫_ℂ) (h M)
    have hlhs : ⟪e1, T (X₀.map M e0)⟫_ℂ = 0 := by
      have htr : (CStarMatrix.ofMatrix.symm M).trace = 0 := by
        simp [M, Matrix.trace, Matrix.diag]
      rw [show X₀.map M = tracialCP 2 1 M from rfl, tracialCP_apply, htr]
      simp
    have hrhs : ⟪e1, Y₀.map M (T e0)⟫_ℂ = (2 : ℂ)⁻¹ := by
      rw [hy_apply M (T e0)]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.smul_apply, hswap_adj, hswap_0, hswap_1, hmat_0, hmat_1]
      simp [e1, T, e0, M, RCLike.inner_apply, smul_eq_mul]
    dsimp only [ContinuousLinearMap.comp_apply] at heq
    rw [hlhs, hrhs] at heq
    norm_num at heq

/-- Proposition 2.27: existence of a morphism of operator states is
equivalent to an orthogonal direct-sum decomposition of `Y` with a unitary equivalence onto the
first summand. -/
theorem exists_opStHom_iff_directSum {A : CAlg.{u}} (X Y : OpSt.{u, v} A) :
    Nonempty (X ⟶ Y) ↔
      ∃ (L₁ L₂ : Submodule ℂ Y.1.space) (hL₁ : IsClosed (L₁ : Set Y.1.space))
        (hL₂ : IsClosed (L₂ : Set Y.1.space)),
        L₁ ⊓ L₂ = ⊥ ∧ L₁ ⊔ L₂ = ⊤ ∧ (∀ x ∈ L₁, ∀ y ∈ L₂, ⟪x, y⟫_ℂ = 0) ∧
        let _ : CompleteSpace L₁ := hL₁.completeSpace_coe
        let _ : CompleteSpace L₂ := hL₂.completeSpace_coe
        ∃ (ψ₁ : A →CP (L₁ →L[ℂ] L₁)) (ψ₂ : A →CP (L₂ →L[ℂ] L₂))
          (U : X.1.space ≃ₗᵢ[ℂ] L₁),
          ψ₁ 1 = 1 ∧ ψ₂ 1 = 1 ∧
            (∀ a : A, U.toLinearIsometry.toContinuousLinearMap ∘L X.1.map a ∘L
                U.toLinearIsometry.toContinuousLinearMap.adjoint = ψ₁ a) ∧
            (∀ a : A, Y.1.map a =
              L₁.subtypeL ∘L ψ₁ a ∘L L₁.orthogonalProjectionOnto +
              L₂.subtypeL ∘L ψ₂ a ∘L L₂.orthogonalProjectionOnto) := by
  constructor
  · rintro ⟨T⟩
    let L₁ : Submodule ℂ Y.1.space := LinearMap.range T.toOCPHom.toCLM.toLinearMap
    let L₂ : Submodule ℂ Y.1.space := L₁ᗮ
    have hL₁_closed : IsClosed (L₁ : Set Y.1.space) :=
      T.isometry.isClosedEmbedding.isClosed_range
    have hL₂_closed : IsClosed (L₂ : Set Y.1.space) := L₁.isClosed_orthogonal
    let _ : CompleteSpace L₁ := hL₁_closed.completeSpace_coe
    let _ : CompleteSpace L₂ := hL₂_closed.completeSpace_coe
    let π₁ : Y.1.space →L[ℂ] L₁ := L₁.orthogonalProjectionOnto
    let π₂ : Y.1.space →L[ℂ] L₂ := L₂.orthogonalProjectionOnto
    let i₁ : L₁ →L[ℂ] Y.1.space := L₁.subtypeL
    let i₂ : L₂ →L[ℂ] Y.1.space := L₂.subtypeL
    have hi₁_adj : i₁.adjoint = π₁ := by
      refine ((ContinuousLinearMap.eq_adjoint_iff π₁ i₁).mpr fun y x ↦ ?_).symm
      calc ⟪(π₁ y : Y.1.space), (x : Y.1.space)⟫_ℂ
          = ⟪L₁.starProjection y, x.1⟫_ℂ := rfl
        _ = ⟪y, x.1⟫_ℂ - ⟪y - L₁.starProjection y, x.1⟫_ℂ := by
            rw [← inner_sub_left, sub_sub_cancel]
        _ = ⟪y, x.1⟫_ℂ := by rw [L₁.starProjection_inner_eq_zero y x.1 x.2, sub_zero]
    have hi₂_adj : i₂.adjoint = π₂ := by
      refine ((ContinuousLinearMap.eq_adjoint_iff π₂ i₂).mpr fun y x ↦ ?_).symm
      calc ⟪(π₂ y : Y.1.space), (x : Y.1.space)⟫_ℂ
          = ⟪L₂.starProjection y, x.1⟫_ℂ := rfl
        _ = ⟪y, x.1⟫_ℂ - ⟪y - L₂.starProjection y, x.1⟫_ℂ := by
            rw [← inner_sub_left, sub_sub_cancel]
        _ = ⟪y, x.1⟫_ℂ := by rw [L₂.starProjection_inner_eq_zero y x.1 x.2, sub_zero]
    have hπ₁_adj : π₁.adjoint = i₁ := by rw [← hi₁_adj, ContinuousLinearMap.adjoint_adjoint]
    have hπ₂_adj : π₂.adjoint = i₂ := by rw [← hi₂_adj, ContinuousLinearMap.adjoint_adjoint]
    let ψ₁ : A →CP (L₁ →L[ℂ] L₁) := compCP (adjointActionCP π₁) Y.1.map
    let ψ₂ : A →CP (L₂ →L[ℂ] L₂) := compCP (adjointActionCP π₂) Y.1.map
    have hinv₁ : ∀ a : A, ∀ x ∈ L₁, Y.1.map a x ∈ L₁ := by
      rintro a _ ⟨v, rfl⟩
      exact ⟨X.1.map a v, congrArg (fun f : X.1.space →L[ℂ] Y.1.space ↦ f v)
        (T.toOCPHom.comm a)⟩
    have hinv₂ : ∀ a : A, ∀ y ∈ L₂, Y.1.map a y ∈ L₂ := by
      rintro a y hy _ ⟨v, rfl⟩
      have hcomm := congrArg (fun f : X.1.space →L[ℂ] Y.1.space ↦ ⟪f v, y⟫_ℂ)
        (T.toOCPHom.comm (star a))
      have h0 : ⟪T.toOCPHom.toCLM (X.1.map (star a) v), y⟫_ℂ = 0 := hy _ ⟨_, rfl⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h0] at hcomm
      rw [Y.1.map.map_star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left] at hcomm
      exact hcomm.symm
    have hP_sum : ∀ y : Y.1.space, i₁ (π₁ y) + i₂ (π₂ y) = y := fun y ↦
      @Submodule.starProjection_add_starProjection_orthogonal ℂ _ _ _ _ L₁ _ y
    let U : X.1.space ≃ₗᵢ[ℂ] L₁ :=
      LinearIsometryEquiv.ofSurjective
        ({ toLinearMap := (T.toOCPHom.toCLM.toLinearMap).codRestrict L₁ (fun v ↦ ⟨v, rfl⟩)
           norm_map' v := by
             change ‖T.toOCPHom.toCLM v‖ = ‖v‖
             simpa [dist_zero_right] using T.isometry.dist_eq v 0 } :
          X.1.space →ₗᵢ[ℂ] L₁)
        (fun ⟨_, v, rfl⟩ ↦ ⟨v, rfl⟩)
    have hU_eq : i₁ ∘L U.toLinearIsometry.toContinuousLinearMap = T.toOCPHom.toCLM :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have hU_eq' : U.toLinearIsometry.toContinuousLinearMap = π₁ ∘L T.toOCPHom.toCLM := by
      rw [← hU_eq, ← ContinuousLinearMap.comp_assoc]
      have hπi : π₁ ∘L i₁ = ContinuousLinearMap.id ℂ L₁ := by
        refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_
        exact L₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
      rw [hπi, ContinuousLinearMap.id_comp]
    refine ⟨L₁, L₂, hL₁_closed, hL₂_closed, L₁.inf_orthogonal_eq_bot,
      L₁.sup_orthogonal_of_hasOrthogonalProjection, fun x hx y hy ↦ hy x hx,
      ψ₁, ψ₂, U, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_
      dsimp only [ψ₁]
      rw [compCP_apply, Y.2, adjointActionCP_apply, hπ₁_adj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, one_apply_eq_self, one_apply_eq_self]
      exact L₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
    · refine ContinuousLinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      dsimp only [ψ₂]
      rw [compCP_apply, Y.2, adjointActionCP_apply, hπ₂_adj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, one_apply_eq_self, one_apply_eq_self]
      exact L₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
    · have hTTstar : T.toOCPHom.toCLM ∘L T.toOCPHom.toCLM.adjoint = i₁ ∘L π₁ := by
        have hTadjT : T.toOCPHom.toCLM.adjoint ∘L T.toOCPHom.toCLM = 1 :=
          (ContinuousLinearMap.isometry_iff_adjoint_comp_self T.toOCPHom.toCLM).mp T.isometry
        refine ContinuousLinearMap.ext fun y ↦ ?_
        rw [← hP_sum y, map_add, map_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        obtain ⟨v, hv⟩ := (π₁ y).2
        have h1 : T.toOCPHom.toCLM (T.toOCPHom.toCLM.adjoint (i₁ (π₁ y))) = i₁ (π₁ y) := by
          have hv' : (π₁ y : Y.1.space) = T.toOCPHom.toCLM v := hv.symm
          dsimp only [i₁, Submodule.coe_subtypeL]
          change T.toOCPHom.toCLM (T.toOCPHom.toCLM.adjoint ((π₁ y : Y.1.space))) = _
          rw [hv', ← ContinuousLinearMap.comp_apply (T.toOCPHom.toCLM.adjoint), hTadjT,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
          exact hv
        have h2 : T.toOCPHom.toCLM (T.toOCPHom.toCLM.adjoint (i₂ (π₂ y))) = 0 := by
          have hadj0 : T.toOCPHom.toCLM.adjoint (i₂ (π₂ y)) = 0 := by
            rw [← inner_self_eq_zero (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right]
            exact (π₂ y).2 _ ⟨_, rfl⟩
          rw [hadj0, map_zero]
        have hπ₁_i₁ : π₁ (i₁ (π₁ y)) = π₁ y :=
          L₁.orthogonalProjectionOnto_mem_subspace_eq_self (π₁ y)
        have hπ₁_i₂ : π₁ (i₂ (π₂ y)) = 0 :=
          L₁.orthogonalProjectionOnto_eq_zero_iff.mpr (π₂ y).2
        rw [h1, h2, add_zero, hπ₁_i₁, hπ₁_i₂, map_zero, add_zero]
      rw [hU_eq']
      calc (π₁ ∘L T.toOCPHom.toCLM) ∘L X.1.map a ∘L (π₁ ∘L T.toOCPHom.toCLM).adjoint
          = π₁ ∘L (T.toOCPHom.toCLM ∘L X.1.map a) ∘L (T.toOCPHom.toCLM.adjoint ∘L π₁.adjoint) := by
            simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
        _ = π₁ ∘L (Y.1.map a ∘L (T.toOCPHom.toCLM ∘L T.toOCPHom.toCLM.adjoint)) ∘L i₁ := by
            rw [T.toOCPHom.comm a, hπ₁_adj]; simp only [ContinuousLinearMap.comp_assoc]
        _ = π₁ ∘L Y.1.map a ∘L ((i₁ ∘L π₁) ∘L i₁) := by
            rw [hTTstar]; simp only [ContinuousLinearMap.comp_assoc]
        _ = π₁ ∘L Y.1.map a ∘L i₁ := by
            have hπi : π₁ ∘L i₁ = ContinuousLinearMap.id ℂ L₁ := by
              refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_
              exact L₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
            rw [ContinuousLinearMap.comp_assoc, hπi, ContinuousLinearMap.comp_id]
        _ = ψ₁ a := by
            dsimp only [ψ₁]
            rw [compCP_apply, adjointActionCP_apply, hπ₁_adj]
    · refine ContinuousLinearMap.ext fun y ↦ ?_
      dsimp only [ψ₁, ψ₂]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        compCP_apply, adjointActionCP_apply, hπ₁_adj, hπ₂_adj]
      have h1 : i₁ (π₁ (Y.1.map a (i₁ (π₁ y)))) = Y.1.map a (i₁ (π₁ y)) :=
        L₁.starProjection_eq_self_iff.mpr (hinv₁ a _ (π₁ y).2)
      have h2 : i₂ (π₂ (Y.1.map a (i₂ (π₂ y)))) = Y.1.map a (i₂ (π₂ y)) :=
        L₂.starProjection_eq_self_iff.mpr (hinv₂ a _ (π₂ y).2)
      rw [h1, h2, ← map_add, hP_sum y]
  · rintro ⟨L₁, L₂, hL₁, hL₂, _, _, horth, ψ₁, ψ₂, U, _, _, hconj, hdecomp⟩
    let _ : CompleteSpace L₁ := hL₁.completeSpace_coe
    let _ : CompleteSpace L₂ := hL₂.completeSpace_coe
    let T₀ : X.1.space →L[ℂ] Y.1.space :=
      L₁.subtypeL.comp U.toLinearIsometry.toContinuousLinearMap
    have hT_iso : Isometry T₀ := L₁.subtypeₗᵢ.isometry.comp U.isometry
    have hπ₁i₁ : L₁.orthogonalProjectionOnto.comp L₁.subtypeL = ContinuousLinearMap.id ℂ L₁ := by
      refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_
      exact L₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
    have hπ₂i₁ : L₂.orthogonalProjectionOnto.comp L₁.subtypeL = 0 := by
      refine ContinuousLinearMap.ext fun ⟨x, hx⟩ ↦ ?_
      exact L₂.orthogonalProjectionOnto_eq_zero_iff.mpr fun z hz ↦
        inner_eq_zero_symm.mpr (horth x hx z hz)
    refine ⟨⟨⟨T₀, fun a ↦ ?_⟩, hT_iso⟩⟩
    rw [hdecomp a, ContinuousLinearMap.add_comp]
    have hterm2 : (L₂.subtypeL ∘L ψ₂ a ∘L L₂.orthogonalProjectionOnto) ∘L T₀ = 0 := by
      dsimp only [T₀]
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc L₂.orthogonalProjectionOnto L₁.subtypeL, hπ₂i₁,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    rw [hterm2, add_zero]
    have hU_unit : U.toLinearIsometry.toContinuousLinearMap.adjoint ∘L
        U.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ X.1.space := by
      rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self
        U.toLinearIsometry.toContinuousLinearMap).mp U.isometry]
      rfl
    calc T₀ ∘L X.1.map a
        = L₁.subtypeL ∘L (U.toLinearIsometry.toContinuousLinearMap ∘L X.1.map a ∘L
            (U.toLinearIsometry.toContinuousLinearMap.adjoint ∘L
              U.toLinearIsometry.toContinuousLinearMap)) := by
          rw [hU_unit, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc]
      _ = L₁.subtypeL ∘L (ψ₁ a ∘L U.toLinearIsometry.toContinuousLinearMap) := by
          rw [← ContinuousLinearMap.comp_assoc (X.1.map a),
            ← ContinuousLinearMap.comp_assoc U.toLinearIsometry.toContinuousLinearMap, hconj a]
      _ = L₁.subtypeL ∘L ψ₁ a ∘L ((L₁.orthogonalProjectionOnto ∘L L₁.subtypeL) ∘L
            U.toLinearIsometry.toContinuousLinearMap) := by
          rw [hπ₁i₁, ContinuousLinearMap.id_comp]
      _ = (L₁.subtypeL ∘L ψ₁ a ∘L L₁.orthogonalProjectionOnto) ∘L T₀ := by
          simp only [ContinuousLinearMap.comp_assoc, T₀]

end RemarkAndExamples

section PullbackFunctors

universe u v

private theorem heq_ocpHom_of_toCLM {A : CAlg.{u}} {X₁ X₂ Y₁ Y₂ : OCP.{u, v} A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (T₁ : X₁ ⟶ Y₁) (T₂ : X₂ ⟶ Y₂)
    (hT : HEq T₁.toCLM T₂.toCLM) : HEq T₁ T₂ := by
  subst hX hY
  exact heq_of_eq (OCPHom.ext (eq_of_heq hT))

private theorem heq_opStHom_of_toCLM {A : CAlg.{u}} {X₁ X₂ Y₁ Y₂ : OpSt.{u, v} A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (T₁ : X₁ ⟶ Y₁) (T₂ : X₂ ⟶ Y₂)
    (hT : HEq T₁.toOCPHom.toCLM T₂.toOCPHom.toCLM) :
    HEq T₁ T₂ := by
  subst hX hY
  exact heq_of_eq (OpStHom.ext (OCPHom.ext (eq_of_heq hT)))

/-- Pullback functor $\mathbf{OCP}_f : \mathbf{OCP}(\mathcal{A}) \to \mathbf{OCP}(\mathcal{A}')$
for a $^*$-homomorphism $f : \mathcal{A}' \to \mathcal{A}$ (Lemma 2.32). -/
noncomputable def ocpMap {A' A : CAlg.{u}} (f : A' ⟶ A) : OCP.{u, v} A ⥤ OCP.{u, v} A' where
  obj X := ⟨X.space, compCP X.map (cpOfStarAlgHom f)⟩
  map {_X _Y} T := let f' : A' →⋆ₐ[ℂ] A := f; ⟨T.toCLM, fun a' ↦ T.comm (f' a')⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pullback functor $\mathbf{OpSt}_f : \mathbf{OpSt}(\mathcal{A}) \to
\mathbf{OpSt}(\mathcal{A}')$ (Lemma 2.32). -/
noncomputable def opStMap {A' A : CAlg.{u}} (f : A' ⟶ A) : OpSt.{u, v} A ⥤ OpSt.{u, v} A' where
  obj X := ⟨(ocpMap f).obj X.1, by
    change (compCP X.1.map (cpOfStarAlgHom f)) 1 = 1
    rw [compCP_apply, cpOfStarAlgHom_apply, map_one]
    exact X.2⟩
  map {X Y} T := ⟨(ocpMap f).map T.toOCPHom, T.isometry⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem opStMap_comp_toOCP {A' A : CAlg.{u}} (f : A' ⟶ A) :
    opStMap.{u, v} f ⋙ opStToOCP A' = opStToOCP A ⋙ ocpMap f :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    simp only [Functor.comp_obj, Functor.comp_map]
    rfl

/-- Contravariant functor $\mathbf{OCP} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Lemma 2.34). -/
@[implicit_reducible]
noncomputable def OCPFunctor : CAlg.{u}ᵒᵖ ⥤ Cat.{max u v, max u v + 1} where
  obj A := Cat.of (OCP.{u, v} A.unop)
  map {A B} f := (ocpMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun X ↦ ?_) (fun {X Y} T ↦ ?_)
    · cases X; congr 1
    · refine heq_ocpHom_of_toCLM ?_ ?_ _ _ HEq.rfl <;> (cases ‹_›; congr 1)
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun X ↦ ?_) (fun {X Y} T ↦ ?_)
    · cases X; congr 1
    · refine heq_ocpHom_of_toCLM ?_ ?_ _ _ HEq.rfl <;> (cases ‹_›; congr 1)

/-- Contravariant functor $\mathbf{OpSt} : \mathbf{C^*\text{-}Alg}^{\mathrm{op}} \to
\mathcal{CAT}$ (Lemma 2.34). -/
@[implicit_reducible]
noncomputable def OpStFunctor : CAlg.{u}ᵒᵖ ⥤ Cat.{max u v, max u v + 1} where
  obj A := Cat.of (OpSt.{u, v} A.unop)
  map {A B} f := (opStMap f.unop).toCatHom
  map_id _ := by
    apply Cat.ext
    refine Functor.hext (fun X ↦ ?_) (fun {X Y} T ↦ ?_)
    · rcases X with ⟨X, hX⟩; refine Subtype.ext ?_; cases X; congr 1
    · refine heq_opStHom_of_toCLM ?_ ?_ _ _ HEq.rfl <;>
        (rcases ‹_› with ⟨X₀, hX₀⟩; refine Subtype.ext ?_; cases X₀; congr 1)
  map_comp _ _ := by
    apply Cat.ext
    refine Functor.hext (fun X ↦ ?_) (fun {X Y} T ↦ ?_)
    · rcases X with ⟨X, hX⟩; refine Subtype.ext ?_; cases X; congr 1
    · refine heq_opStHom_of_toCLM ?_ ?_ _ _ HEq.rfl <;>
        (rcases ‹_› with ⟨X₀, hX₀⟩; refine Subtype.ext ?_; cases X₀; congr 1)

@[simp] theorem ocpFunctor_obj (A : CAlg.{u}ᵒᵖ) :
    (OCPFunctor.{u, v}.obj A : Type (max u v + 1)) = OCP.{u, v} A.unop := rfl

@[simp] theorem ocpFunctor_map {A B : CAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    OCPFunctor.{u, v}.map f = (ocpMap.{u, v} f.unop).toCatHom := rfl

@[simp] theorem opStFunctor_obj (A : CAlg.{u}ᵒᵖ) :
    (OpStFunctor.{u, v}.obj A : Type (max u v + 1)) = OpSt.{u, v} A.unop := rfl

@[simp] theorem opStFunctor_map {A B : CAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    OpStFunctor.{u, v}.map f = (opStMap.{u, v} f.unop).toCatHom := rfl

end PullbackFunctors

end Papers.arxiv_1807_02533
