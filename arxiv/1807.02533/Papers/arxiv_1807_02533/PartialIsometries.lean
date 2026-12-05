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

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1807_02533.UniversalProperties
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Dagger Structure and Partial Isometries Connecting Stinespring Dilations

Formalizes Section 6 (second half, from Definition 6.19 through Lemma 6.34) of
Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"* (`arXiv:1807.02533v2`,
*Compositionality* 1, Issue 2 (2019)):

- `DaggerCategory`, `instDaggerOCP`, `instDaggerAnRep`: dagger category structure on `OCP A` and
  `AnRep A`, together with non-dagger witnesses for `OpSt` and `PAnRep`
  (Definition 6.19, Proposition 6.20).
- `initialSpace`, `IsCoisometry`, Lemma 6.24 (parts (a)–(f)), and the 2×2 composition
  counterexample (Remark 6.26): basic, tensor-product, and isometric / co-isometric /
  finite-dim unitary extension theory for partial isometries on arbitrary Hilbert spaces
  (Definition 6.23, Lemma 6.24).
- `PartialIsometry`, `instPartialOrderPartialIsometry`, `IntertwiningPartialIsometry`,
  `IntertwiningExtends`: partial orders `≤` and `⊴` on partial isometries and intertwiners
  (Definition 6.27, Lemma 6.28).
- `connectingPartialIsometry`, `connectingStinespringReps`, `intertwiningOrders_iff`: the unique
  minimal intertwining partial isometry between any two Stinespring representations of the same
  OCP map, and equivalence of partial orders (Theorem 6.29,
  Lemma 6.34).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace

section DaggerCategories

universe u v

/-- A $^*$-category (dagger category): a category equipped with an involutive contravariant
endofunctor acting as the identity on objects (Definition 6.19). -/
class DaggerCategory (C : Type*) [Category C] where
  /-- The contravariant involutive dagger operation on morphisms. -/
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ X : C, dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f

/-- View the dagger operation of a `DaggerCategory` as a functor `Cᵒᵖ ⥤ C` satisfying
`x^* = x` (Definition 6.19). -/
def DaggerCategory.toFunctor (C : Type*) [Category C] [DaggerCategory C] : Cᵒᵖ ⥤ C where
  obj X := X.unop
  map f := DaggerCategory.dagger f.unop
  map_id X := DaggerCategory.dagger_id X.unop
  map_comp f g := DaggerCategory.dagger_comp g.unop f.unop

/-- Dagger morphism `T^*` in `OCP A` (Equation (6.21)). -/
noncomputable def OCPHom.adjoint {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) : Y ⟶ X where
  toCLM := T.toCLM.adjoint
  comm := opstHom_adjoint_comm T

@[simp] theorem ocpHom_adjoint_toCLM {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    (OCPHom.adjoint T).toCLM = T.toCLM.adjoint := rfl

/-- Proposition 6.20 (part 1): `OCP A` is a dagger category. -/
noncomputable instance instDaggerOCP (A : CAlg.{u}) : DaggerCategory (OCP.{u, v} A) where
  dagger := OCPHom.adjoint
  dagger_id _ := OCPHom.ext ContinuousLinearMap.adjoint_id
  dagger_comp f g := OCPHom.ext (ContinuousLinearMap.adjoint_comp g.toCLM f.toCLM)
  dagger_dagger f := OCPHom.ext (ContinuousLinearMap.adjoint_adjoint f.toCLM)

/-- Dagger morphism `(T^*, L^*)` in `AnRep A` (Equation (6.22)). -/
noncomputable def AnRepHom.adjoint {A : CAlg.{u}} {R S : AnRep.{u, v} A} (T : R ⟶ S) :
    S ⟶ R where
  baseHom := T.baseHom.adjoint
  hilbertHom := T.hilbertHom.adjoint
  intertwine a := by
    have h := congrArg ContinuousLinearMap.adjoint (T.intertwine (star a))
    have h1 : R.rep (star a) = (R.rep a).adjoint :=
      (map_star R.rep a).trans (ContinuousLinearMap.star_eq_adjoint (R.rep a))
    have h2 : S.rep (star a) = (S.rep a).adjoint :=
      (map_star S.rep a).trans (ContinuousLinearMap.star_eq_adjoint (S.rep a))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, h1, h2,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h
    exact h.symm
  anchor_comm := by
    have h := congrArg ContinuousLinearMap.adjoint T.anchor_adjoint_comm
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h
    exact h.symm
  anchor_adjoint_comm := by
    have h := congrArg ContinuousLinearMap.adjoint T.anchor_comm
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
    exact h.symm

@[simp] theorem anRepHom_adjoint_baseHom {A : CAlg.{u}} {R S : AnRep.{u, v} A} (T : R ⟶ S) :
    (AnRepHom.adjoint T).baseHom = T.baseHom.adjoint := rfl

@[simp] theorem anRepHom_adjoint_hilbertHom {A : CAlg.{u}} {R S : AnRep.{u, v} A} (T : R ⟶ S) :
    (AnRepHom.adjoint T).hilbertHom = T.hilbertHom.adjoint := rfl

/-- Proposition 6.20 (part 2): `AnRep A` is a dagger category. -/
noncomputable instance instDaggerAnRep (A : CAlg.{u}) : DaggerCategory (AnRep.{u, v} A) where
  dagger := AnRepHom.adjoint
  dagger_id _ := AnRepHom.ext ContinuousLinearMap.adjoint_id ContinuousLinearMap.adjoint_id
  dagger_comp f g := AnRepHom.ext (ContinuousLinearMap.adjoint_comp g.baseHom f.baseHom)
    (ContinuousLinearMap.adjoint_comp g.hilbertHom f.hilbertHom)
  dagger_dagger f := AnRepHom.ext (ContinuousLinearMap.adjoint_adjoint f.baseHom)
    (ContinuousLinearMap.adjoint_adjoint f.hilbertHom)

private noncomputable def scalarRepHom (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : ℂ →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun c := c • (1 : K →L[ℂ] K)
  map_one' := one_smul ℂ _
  map_mul' a b := by
    ext v
    change (a * b) • v = a • (b • v)
    rw [mul_smul]
  map_zero' := zero_smul ℂ _
  map_add' a b := add_smul a b _
  commutes' _ := rfl
  map_star' c := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [RCLike.star_def, mul_comm]

private theorem scalarRepHom_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (c : ℂ) : scalarRepHom K c = c • (1 : K →L[ℂ] K) := rfl

private noncomputable def inlComplexFin2 : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ![z, 0]
      map_add' := fun z w ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c z ↦ by
        ext i; fin_cases i <;> simp }

private theorem inlComplexFin2_isometry : Isometry inlComplexFin2 := by
  refine Isometry.of_dist_eq fun z w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖WithLp.toLp 2 ![z - w, (0 : ℂ)]‖ = ‖z - w‖
  rw [EuclideanSpace.norm_eq]
  simp

private theorem inlComplexFin2_adjoint_not_isometry : ¬ Isometry inlComplexFin2.adjoint := by
  intro h
  have h1 : ‖inlComplexFin2.adjoint (WithLp.toLp 2 ![0, (1 : ℂ)])‖ =
      ‖WithLp.toLp 2 ![0, (1 : ℂ)]‖ :=
    h.norm_map_of_map_zero (map_zero _) (WithLp.toLp 2 ![0, (1 : ℂ)])
  have h0 : inlComplexFin2.adjoint (WithLp.toLp 2 ![0, (1 : ℂ)]) = 0 := by
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪WithLp.toLp 2 ![z, 0], WithLp.toLp 2 ![0, (1 : ℂ)]⟫_ℂ = 0
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hnorm : ‖WithLp.toLp 2 ![0, (1 : ℂ)]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [h0, norm_zero, hnorm] at h1
  norm_num at h1

/-- Counterexample showing `OpSt A` and `PAnRep A` are not closed under the same dagger operation
because the adjoint of an isometry need not be an isometry (Proposition 6.20 note). -/
theorem exists_opStHom_and_pAnRepHom_adjoint_not_isometry :
    let A : CAlg.{0} := CAlg.of ℂ
    (∃ (X Y : OpSt.{0, 0} A) (T : X ⟶ Y), ¬ Isometry T.toOCPHom.toCLM.adjoint) ∧
      (∃ (R S : PAnRep.{0, 0} A) (T : R ⟶ S), ¬ Isometry T.toAnRepHom.hilbertHom.adjoint) := by
  let A : CAlg.{0} := CAlg.of ℂ
  let K₁ : Type := ℂ
  let K₂ : Type := EuclideanSpace ℂ (Fin 2)
  let X₁ : OCP.{0, 0} A := ⟨K₁, cpOfStarAlgHom (scalarRepHom K₁)⟩
  let X₂ : OCP.{0, 0} A := ⟨K₂, cpOfStarAlgHom (scalarRepHom K₂)⟩
  let R₁ : AnRep.{0, 0} A := ⟨K₁, K₁, scalarRepHom K₁, ContinuousLinearMap.id ℂ K₁⟩
  let R₂ : AnRep.{0, 0} A := ⟨K₂, K₂, scalarRepHom K₂, ContinuousLinearMap.id ℂ K₂⟩
  have hX₁ : X₁.IsOperatorState := by
    change cpOfStarAlgHom (scalarRepHom K₁) (1 : ℂ) = 1
    rw [cpOfStarAlgHom_apply, map_one]
  have hX₂ : X₂.IsOperatorState := by
    change cpOfStarAlgHom (scalarRepHom K₂) (1 : ℂ) = 1
    rw [cpOfStarAlgHom_apply, map_one]
  let T : X₁ ⟶ X₂ :=
    { toCLM := inlComplexFin2
      comm := fun a ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        change inlComplexFin2 ((cpOfStarAlgHom (scalarRepHom K₁) a) z) =
          (cpOfStarAlgHom (scalarRepHom K₂) a) (inlComplexFin2 z)
        rw [cpOfStarAlgHom_apply, cpOfStarAlgHom_apply, scalarRepHom_apply, scalarRepHom_apply]
        simp only [smul_apply, one_apply_eq_self]
        change inlComplexFin2 (a • z) = a • inlComplexFin2 z
        exact map_smul inlComplexFin2 a z }
  let L : R₁ ⟶ R₂ :=
    { baseHom := inlComplexFin2
      hilbertHom := inlComplexFin2
      intertwine := fun a ↦ by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        change inlComplexFin2 ((scalarRepHom K₁ a) z) = (scalarRepHom K₂ a) (inlComplexFin2 z)
        rw [scalarRepHom_apply, scalarRepHom_apply]
        simp only [smul_apply, one_apply_eq_self]
        change inlComplexFin2 (a • z) = a • inlComplexFin2 z
        exact map_smul inlComplexFin2 a z
      anchor_comm := rfl
      anchor_adjoint_comm := by
        simp [R₁, R₂, ContinuousLinearMap.adjoint_id] }
  refine ⟨⟨⟨X₁, hX₁⟩, ⟨X₂, hX₂⟩, ⟨T, inlComplexFin2_isometry⟩, inlComplexFin2_adjoint_not_isometry⟩,
    ⟨⟨R₁, isometry_id⟩, ⟨R₂, isometry_id⟩,
      ⟨L, inlComplexFin2_isometry, inlComplexFin2_isometry⟩,
      inlComplexFin2_adjoint_not_isometry⟩⟩

end DaggerCategories

section PartialIsometryProperties

/-- The initial space `(ker L)ᗮ` of a bounded linear map `L : H →L[ℂ] I`
(Definition 6.23). -/
noncomputable def initialSpace {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] (L : H →L[ℂ] I) : Submodule ℂ H :=
  L.kerᗮ

/-- A bounded linear map `L : H →L[ℂ] I` is a co-isometry iff `L^*` is an isometry
(Definition 6.23). -/
def IsCoisometry {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I] (L : H →L[ℂ] I) : Prop :=
  Isometry L.adjoint

@[simp] theorem isCoisometry_iff {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (L : H →L[ℂ] I) : IsCoisometry L ↔ Isometry L.adjoint := Iff.rfl

/-- Characterization matching Definition 6.23: `L` is a partial isometry
iff it is an isometry on `initialSpace L`. -/
theorem isPartialIsometry_iff_initialSpace {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] (L : H →L[ℂ] I) :
    L.IsPartialIsometry ↔ Isometry (L.comp (initialSpace L).subtypeL) := by
  rw [ContinuousLinearMap.isPartialIsometry_iff_norm_map]
  constructor
  · intro h
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ h x.1 x.2
  · intro h x hx
    exact h.norm_map_of_map_zero (map_zero _) ⟨x, hx⟩

/-- Lemma 6.24 (a): a partial isometry is an isometry on its initial space. -/
theorem isPartialIsometry_isometry_on_initialSpace {I J : Type*} [NormedAddCommGroup I]
    [InnerProductSpace ℂ I] [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] {L : I →L[ℂ] J} (hL : L.IsPartialIsometry) :
    Isometry (L.comp (initialSpace L).subtypeL) :=
  (isPartialIsometry_iff_initialSpace L).mp hL

/-- Lemma 6.24 (b1): every isometry is a partial isometry. -/
theorem isometry_isPartialIsometry {I J : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {L : I →L[ℂ] J} (hL : Isometry L) : L.IsPartialIsometry :=
  ContinuousLinearMap.isPartialIsometry_iff_norm_map.mpr
    fun x _ ↦ hL.norm_map_of_map_zero (map_zero L) x

/-- Lemma 6.24 (b2): every co-isometry is a partial isometry. -/
theorem isCoisometry_isPartialIsometry {I J : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {L : I →L[ℂ] J} (hL : IsCoisometry L) : L.IsPartialIsometry :=
  ContinuousLinearMap.isPartialIsometry_adjoint_iff.mp (isometry_isPartialIsometry hL)

/-- Lemma 6.24 (b3): every orthogonal (`*`-)projection is a partial isometry. -/
theorem isStarProjection_isPartialIsometry {I : Type*} [NormedAddCommGroup I]
    [InnerProductSpace ℂ I] [CompleteSpace I] {P : I →L[ℂ] I} (hP : IsStarProjection P) :
    P.IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, ← ContinuousLinearMap.star_eq_adjoint,
    hP.isSelfAdjoint.star_eq]
  simp only [← ContinuousLinearMap.mul_def, hP.isIdempotentElem.eq]

/-- Lemma 6.24 (b4): every unitary (`LinearIsometryEquiv`) is a partial
isometry. -/
theorem linearIsometryEquiv_isPartialIsometry {I J : Type*} [NormedAddCommGroup I]
    [InnerProductSpace ℂ I] [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] (U : I ≃ₗᵢ[ℂ] J) : (U : I →L[ℂ] J).IsPartialIsometry :=
  U.toLinearIsometry.isPartialIsometry_toContinuousLinearMap

/-- Lemma 6.24 (c), literal form: if `V` is a co-isometry, then `V† ∘ V` is a
partial isometry (in fact a `*`-projection). -/
theorem coisometry_adjoint_comp_self_isPartialIsometry {I J : Type*} [NormedAddCommGroup I]
    [InnerProductSpace ℂ I] [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] {V : I →L[ℂ] J} (hV : IsCoisometry V) :
    (V.adjoint.comp V).IsPartialIsometry := by
  have hVV : V.comp V.adjoint = ContinuousLinearMap.id ℂ J := by
    simpa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.isometry_iff_adjoint_comp_self V.adjoint).mp hV
  refine isStarProjection_isPartialIsometry ⟨?_, ?_⟩
  · change (V.adjoint.comp V).comp (V.adjoint.comp V) = V.adjoint.comp V
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc V, hVV,
      ContinuousLinearMap.id_comp]
  · change (V.adjoint.comp V).adjoint = V.adjoint.comp V
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Lemma 6.24 (c), two-isometry form used in Theorem 6.29:
for isometries `V : K →L[ℂ] I` and `W : K →L[ℂ] J`, the composite `W ∘ V† : I →L[ℂ] J` is a
partial isometry. -/
theorem isometry_comp_adjoint_isPartialIsometry {K I J : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {V : K →L[ℂ] I} {W : K →L[ℂ] J} (hV : Isometry V) (hW : Isometry W) :
    (W.comp V.adjoint).IsPartialIsometry := by
  have hV' : V.adjoint.comp V = ContinuousLinearMap.id ℂ K := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp hV]; rfl
  have hW' : W.adjoint.comp W = ContinuousLinearMap.id ℂ K := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self W).mp hW]; rfl
  rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc (W.comp V.adjoint),
    ContinuousLinearMap.comp_assoc W, ← ContinuousLinearMap.comp_assoc V.adjoint V, hV',
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc W,
    ← ContinuousLinearMap.comp_assoc W.adjoint W, hW', ContinuousLinearMap.id_comp]

/-- Lemma 6.24 (d): for `[Nontrivial H]`, `id_H ⊗̂ L` is a partial isometry
if and only if `L` is a partial isometry. -/
theorem isPartialIsometry_hilbertTensor_id_left_iff {H I J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (L : I →L[ℂ] J) :
    (HilbertTensor.mapL (ContinuousLinearMap.id ℂ H) L).IsPartialIsometry ↔
      L.IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.isPartialIsometry_iff,
    HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp]
  constructor
  · intro h
    obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
    have hnorm : ⟪h₀, h₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hh₀
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    have htmul := congrArg (fun T : HilbertTensor ℂ H I →L[ℂ] HilbertTensor ℂ H J ↦
      ⟪T (HilbertTensor.tmul ℂ h₀ x), HilbertTensor.tmul ℂ h₀ y⟫_ℂ) h
    simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
      HilbertTensor.inner_tmul] at htmul
    exact mul_left_cancel₀ hnorm htmul
  · intro h
    rw [h]

private noncomputable def lpEmbFun {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (f : lp (fun _ : ι₁ ↦ ℂ) 2) :
    ι₂ → ℂ :=
  Function.extend e (fun i ↦ f i) (0 : ι₂ → ℂ)

private lemma lpEmb_hasSum {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (f : lp (fun _ : ι₁ ↦ ℂ) 2) :
    HasSum (fun j : ι₂ ↦ ‖lpEmbFun e f j‖ ^ (2 : ENNReal).toReal)
      (∑' i : ι₁, ‖f i‖ ^ (2 : ENNReal).toReal) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hcomp : ∀ i : ι₁, lpEmbFun e f (e i) = f i := fun i ↦
    e.injective.extend_apply (fun k ↦ f k) (0 : ι₂ → ℂ) i
  refine (Function.Injective.hasSum_iff
    (f := fun j : ι₂ ↦ ‖lpEmbFun e f j‖ ^ (2 : ENNReal).toReal)
    e.injective fun j hj ↦ ?_).mp ?_
  · have hz : lpEmbFun e f j = 0 :=
      Function.extend_apply' (fun k ↦ f k) (0 : ι₂ → ℂ) j hj
    rw [hz, norm_zero, Real.zero_rpow h2.ne']
  · rw [show (fun j : ι₂ ↦ ‖lpEmbFun e f j‖ ^ (2 : ENNReal).toReal) ∘ e =
        fun i : ι₁ ↦ ‖f i‖ ^ (2 : ENNReal).toReal from
      funext fun i ↦ by dsimp only [Function.comp_apply]; rw [hcomp i]]
    exact ((lp.memℓp f).summable h2).hasSum

private noncomputable def lpEmb {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) :
    lp (fun _ : ι₁ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2 where
  toLinearMap :=
    { toFun := fun f ↦ ⟨(lpEmbFun e f : PreLp (fun _ : ι₂ ↦ ℂ)),
        memℓp_gen (lpEmb_hasSum e f).summable⟩
      map_add' := fun f₁ f₂ ↦ by
        ext j
        change lpEmbFun e (f₁ + f₂) j = lpEmbFun e f₁ j + lpEmbFun e f₂ j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          dsimp only [lpEmbFun]
          rw [e.injective.extend_apply, e.injective.extend_apply, e.injective.extend_apply,
            lp.coeFn_add, Pi.add_apply]
        · dsimp only [lpEmbFun]
          rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj,
            Function.extend_apply' _ _ _ hj, Pi.zero_apply, add_zero]
      map_smul' := fun c f ↦ by
        ext j
        change lpEmbFun e (c • f) j = c • lpEmbFun e f j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          dsimp only [lpEmbFun]
          rw [e.injective.extend_apply, e.injective.extend_apply, lp.coeFn_smul, Pi.smul_apply]
        · dsimp only [lpEmbFun]
          rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj,
            Pi.zero_apply, smul_zero] }
  norm_map' := fun f ↦ by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hhas := lpEmb_hasSum e f
    let y : lp (fun _ : ι₂ ↦ ℂ) 2 :=
      ⟨(lpEmbFun e f : PreLp (fun _ : ι₂ ↦ ℂ)), memℓp_gen (lpEmb_hasSum e f).summable⟩
    change ‖y‖ = ‖f‖
    refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum h2 y, lp.norm_rpow_eq_tsum h2 f]
    exact hhas.tsum_eq

private noncomputable def isometryOfEmbedding {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℂ E) (b₂ : HilbertBasis ι₂ ℂ F) (e : ι₁ ↪ ι₂) :
    E →ₗᵢ[ℂ] F :=
  b₂.repr.symm.toLinearIsometry.comp ((lpEmb e).comp b₁.repr.toLinearIsometry)

private noncomputable def pairMapL2 {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (f : A →L[ℂ] C) (g : B →L[ℂ] D) :
    WithLp 2 (A × B) →L[ℂ] WithLp 2 (C × D) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ C D).symm.toContinuousLinearMap ∘L
    (f.prodMap g) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ A B).toContinuousLinearMap

private theorem pairMapL2_apply {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (f : A →L[ℂ] C) (g : B →L[ℂ] D) (a : A) (b : B) :
    pairMapL2 f g (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (f a, g b) := rfl

private theorem pairMapL2_isometry {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {f : A →L[ℂ] C} {g : B →L[ℂ] D} (hf : Isometry f) (hg : Isometry g) :
    Isometry (pairMapL2 f g) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖f (WithLp.ofLp x).fst‖ ^ 2 + ‖g (WithLp.ofLp x).snd‖ ^ 2 =
    ‖(WithLp.ofLp x).fst‖ ^ 2 + ‖(WithLp.ofLp x).snd‖ ^ 2
  rw [hf.norm_map_of_map_zero (map_zero f), hg.norm_map_of_map_zero (map_zero g)]

private theorem pairMapL2_adjoint {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    (f : A →L[ℂ] C) (g : B →L[ℂ] D) :
    (pairMapL2 f g).adjoint = pairMapL2 f.adjoint g.adjoint := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rcases WithLp.equiv 2 (A × B) |>.symm.surjective x with ⟨⟨a, b⟩, rfl⟩
  rcases WithLp.equiv 2 (C × D) |>.symm.surjective y with ⟨⟨c, d⟩, rfl⟩
  change ⟪pairMapL2 f g (WithLp.toLp 2 (a, b)), WithLp.toLp 2 (c, d)⟫_ℂ =
    ⟪WithLp.toLp 2 (a, b), pairMapL2 f.adjoint g.adjoint (WithLp.toLp 2 (c, d))⟫_ℂ
  simp only [pairMapL2_apply, WithLp.prod_inner_apply, ContinuousLinearMap.adjoint_inner_right]

private noncomputable def initialEquivRange {I J : Type*}
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {L : I →L[ℂ] J} (hL : L.IsPartialIsometry) :
    initialSpace L ≃ₗᵢ[ℂ] L.range.topologicalClosure :=
  let _ : CompleteSpace (initialSpace L) :=
    L.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let iso : initialSpace L →ₗᵢ[ℂ] L.range.topologicalClosure :=
    { toLinearMap := (L.toLinearMap.comp (initialSpace L).subtype).codRestrict
        L.range.topologicalClosure (fun x ↦ Submodule.le_topologicalClosure _ ⟨x.1, rfl⟩)
      norm_map' := fun x ↦ hL.norm_map x.2 }
  have hsurj : Function.Surjective iso := fun ⟨y, hy⟩ ↦ by
    have hclosed : IsClosed (L.range : Set J) := hL.isClosed_range
    have hy' : y ∈ L.range := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hclosed.closure_eq] at hy
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    let P : I := (initialSpace L).starProjection z
    have hP : P ∈ initialSpace L := Submodule.starProjection_apply_mem _ z
    have hker : z - P ∈ L.ker := by
      have horth : z - P ∈ (initialSpace L)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal z
      have hkk : (initialSpace L)ᗮ = L.ker := by
        rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure]
        exact IsClosed.submodule_topologicalClosure_eq L.isClosed_ker
      exact hkk ▸ horth
    refine ⟨⟨P, hP⟩, Subtype.ext ?_⟩
    change L P = L z
    have h0 : L (z - P) = 0 := hker
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  LinearIsometryEquiv.ofSurjective iso hsurj

private theorem initialEquivRange_apply_coe {I J : Type*}
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {L : I →L[ℂ] J} (hL : L.IsPartialIsometry) (x : initialSpace L) :
    (initialEquivRange hL x : J) = L x.1 := rfl

/-- Lemma 6.24 (e): every partial isometry `L : I →L[ℂ] J` extends on its
initial space `initialSpace L` to either an isometry or a co-isometry `I →L[ℂ] J`. -/
theorem exists_isometry_or_coisometry_extends_partialIsometry {I J : Type*}
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (L : I →L[ℂ] J) (hL : L.IsPartialIsometry) :
    ∃ U : I →L[ℂ] J, (Isometry U ∨ IsCoisometry U) ∧ ∀ x ∈ initialSpace L, U x = L x := by
  let K₁ : Submodule ℂ I := initialSpace L
  let R₁ : Submodule ℂ J := L.range.topologicalClosure
  let _ : CompleteSpace K₁ := L.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let _ : CompleteSpace R₁ :=
    (Submodule.isClosed_topologicalClosure L.range).isComplete.completeSpace_coe
  let e₁ : K₁ ≃ₗᵢ[ℂ] R₁ := initialEquivRange hL
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ K₁ᗮ
  obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ R₁ᗮ
  have hagree : ∀ (W : K₁ᗮ →L[ℂ] R₁ᗮ) (x : I), x ∈ K₁ →
      ((R₁.orthogonalDecomposition.symm : WithLp 2 (↥R₁ × ↥R₁ᗮ) →L[ℂ] J) ∘L
        pairMapL2 (e₁ : K₁ →L[ℂ] R₁) W ∘L
        (K₁.orthogonalDecomposition : I →L[ℂ] WithLp 2 (↥K₁ × ↥K₁ᗮ))) x = L x := by
    intro W x hx
    have hK : K₁.orthogonalDecomposition x = WithLp.toLp 2 (⟨x, hx⟩, (0 : K₁ᗮ)) := by
      apply K₁.orthogonalDecomposition.symm.injective
      rw [LinearIsometryEquiv.symm_apply_apply, Submodule.orthogonalDecomposition_symm_apply]
      simp
    change R₁.orthogonalDecomposition.symm
      (pairMapL2 (e₁ : K₁ →L[ℂ] R₁) W (K₁.orthogonalDecomposition x)) = L x
    rw [hK, pairMapL2_apply, map_zero, Submodule.orthogonalDecomposition_symm_apply]
    change (e₁ ⟨x, hx⟩ : J) + 0 = L x
    rw [add_zero, initialEquivRange_apply_coe]
  rcases Function.Embedding.total (↥ι₁) (↥ι₂) with h | h
  · obtain ⟨emb⟩ := h
    let W : K₁ᗮ →ₗᵢ[ℂ] R₁ᗮ := isometryOfEmbedding b₁ b₂ emb
    let U : I →L[ℂ] J :=
      (R₁.orthogonalDecomposition.symm : WithLp 2 (↥R₁ × ↥R₁ᗮ) →L[ℂ] J) ∘L
        pairMapL2 (e₁ : K₁ →L[ℂ] R₁) W.toContinuousLinearMap ∘L
        (K₁.orthogonalDecomposition : I →L[ℂ] WithLp 2 (↥K₁ × ↥K₁ᗮ))
    refine ⟨U, Or.inl ?_, hagree W.toContinuousLinearMap⟩
    exact R₁.orthogonalDecomposition.symm.isometry.comp
      ((pairMapL2_isometry e₁.isometry W.isometry).comp K₁.orthogonalDecomposition.isometry)
  · obtain ⟨emb⟩ := h
    let V : R₁ᗮ →ₗᵢ[ℂ] K₁ᗮ := isometryOfEmbedding b₂ b₁ emb
    let U : I →L[ℂ] J :=
      (R₁.orthogonalDecomposition.symm : WithLp 2 (↥R₁ × ↥R₁ᗮ) →L[ℂ] J) ∘L
        pairMapL2 (e₁ : K₁ →L[ℂ] R₁) V.toContinuousLinearMap.adjoint ∘L
        (K₁.orthogonalDecomposition : I →L[ℂ] WithLp 2 (↥K₁ × ↥K₁ᗮ))
    refine ⟨U, Or.inr ?_, hagree V.toContinuousLinearMap.adjoint⟩
    change Isometry U.adjoint
    have hUadj : U.adjoint =
        (K₁.orthogonalDecomposition.symm : WithLp 2 (↥K₁ × ↥K₁ᗮ) →L[ℂ] I) ∘L
          pairMapL2 (e₁.symm : R₁ →L[ℂ] K₁) V.toContinuousLinearMap ∘L
          (R₁.orthogonalDecomposition : J →L[ℂ] WithLp 2 (↥R₁ × ↥R₁ᗮ)) := by
      dsimp only [U]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        pairMapL2_adjoint, ContinuousLinearMap.adjoint_adjoint,
        LinearIsometryEquiv.adjoint_eq_symm,
        LinearIsometryEquiv.adjoint_eq_symm,
        LinearIsometryEquiv.adjoint_eq_symm,
        LinearIsometryEquiv.symm_symm,
        ContinuousLinearMap.comp_assoc]
    rw [hUadj]
    exact K₁.orthogonalDecomposition.symm.isometry.comp
      ((pairMapL2_isometry e₁.symm.isometry V.isometry).comp R₁.orthogonalDecomposition.isometry)

/-- Lemma 6.24 (f): in equal finite dimensions, every partial isometry
`L : I →L[ℂ] J` extends on `initialSpace L` to a unitary (`LinearIsometryEquiv`) `I ≃ₗᵢ[ℂ] J`. -/
theorem exists_unitary_extends_partialIsometry_finDim {I J : Type*}
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I] [FiniteDimensional ℂ I]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] [FiniteDimensional ℂ J]
    (hdim : Module.finrank ℂ I = Module.finrank ℂ J)
    (L : I →L[ℂ] J) (hL : L.IsPartialIsometry) :
    ∃ U : I ≃ₗᵢ[ℂ] J, ∀ x ∈ initialSpace L, U x = L x := by
  let K₁ : Submodule ℂ I := initialSpace L
  let R₁ : Submodule ℂ J := L.range.topologicalClosure
  let _ : CompleteSpace K₁ := L.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let _ : CompleteSpace R₁ :=
    (Submodule.isClosed_topologicalClosure L.range).isComplete.completeSpace_coe
  let e₁ : K₁ ≃ₗᵢ[ℂ] R₁ := initialEquivRange hL
  have hKR : Module.finrank ℂ K₁ = Module.finrank ℂ R₁ := e₁.toLinearEquiv.finrank_eq
  have hI_sum : Module.finrank ℂ K₁ + Module.finrank ℂ K₁ᗮ = Module.finrank ℂ I :=
    K₁.finrank_add_finrank_orthogonal
  have hJ_sum : Module.finrank ℂ R₁ + Module.finrank ℂ R₁ᗮ = Module.finrank ℂ J :=
    R₁.finrank_add_finrank_orthogonal
  have hperp : Module.finrank ℂ K₁ᗮ = Module.finrank ℂ R₁ᗮ := by omega
  let bK := stdOrthonormalBasis ℂ K₁ᗮ
  let bR := (stdOrthonormalBasis ℂ R₁ᗮ).reindex (finCongr hperp.symm)
  let W : K₁ᗮ ≃ₗᵢ[ℂ] R₁ᗮ := bK.repr.trans bR.repr.symm
  let P : WithLp 2 (K₁ × K₁ᗮ) ≃ₗᵢ[ℂ] WithLp 2 (R₁ × R₁ᗮ) :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := (pairMapL2 (e₁ : K₁ →L[ℂ] R₁) (W : K₁ᗮ →L[ℂ] R₁ᗮ)).toLinearMap
        norm_map' := (pairMapL2_isometry e₁.isometry W.isometry).norm_map_of_map_zero
          (map_zero _) }
      fun y ↦ by
        rcases (WithLp.equiv 2 (R₁ × R₁ᗮ)).symm.surjective y with ⟨⟨r₁, r₂⟩, rfl⟩
        exact ⟨WithLp.toLp 2 (e₁.symm r₁, W.symm r₂), by
          change pairMapL2 (e₁ : K₁ →L[ℂ] R₁) (W : K₁ᗮ →L[ℂ] R₁ᗮ)
            (WithLp.toLp 2 (e₁.symm r₁, W.symm r₂)) = WithLp.toLp 2 (r₁, r₂)
          simp [pairMapL2_apply]⟩
  let U : I ≃ₗᵢ[ℂ] J :=
    K₁.orthogonalDecomposition.trans (P.trans R₁.orthogonalDecomposition.symm)
  refine ⟨U, fun x hx ↦ ?_⟩
  have hK : K₁.orthogonalDecomposition x = WithLp.toLp 2 (⟨x, hx⟩, (0 : K₁ᗮ)) := by
    apply K₁.orthogonalDecomposition.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, Submodule.orthogonalDecomposition_symm_apply]
    simp
  simp only [U, LinearIsometryEquiv.trans_apply, hK]
  have hP : P (WithLp.toLp 2 (⟨x, hx⟩, (0 : K₁ᗮ))) =
      WithLp.toLp 2 (e₁ ⟨x, hx⟩, (0 : R₁ᗮ)) := by
    change pairMapL2 (e₁ : K₁ →L[ℂ] R₁) (W : K₁ᗮ →L[ℂ] R₁ᗮ)
      (WithLp.toLp 2 (⟨x, hx⟩, (0 : K₁ᗮ))) = WithLp.toLp 2 (e₁ ⟨x, hx⟩, (0 : R₁ᗮ))
    simp [pairMapL2_apply]
  rw [hP, Submodule.orthogonalDecomposition_symm_apply]
  change (e₁ ⟨x, hx⟩ : J) + 0 = L x
  rw [add_zero, initialEquivRange_apply_coe]

/-- Remark 6.26: explicit 2×2 counterexample showing the
composition of two partial isometries need not be a partial isometry. -/
theorem exists_partialIsometry_comp_not_partialIsometry :
    ∃ (P Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      P.IsPartialIsometry ∧ Q.IsPartialIsometry ∧ ¬ (Q.comp P).IsPartialIsometry := by
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  let Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![(v 0 + v 1) / 2, (v 0 + v 1) / 2]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hP_proj : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · ext v i; fin_cases i <;> simp [ContinuousLinearMap.mul_def, P]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hQ_proj : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · ext v i
      fin_cases i <;> simp [ContinuousLinearMap.mul_def, Q]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [Q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, map_ofNat]
      ring
  refine ⟨P, Q, isStarProjection_isPartialIsometry hP_proj,
    isStarProjection_isPartialIsometry hQ_proj, fun hQP ↦ ?_⟩
  have hQP_adj : (Q.comp P).adjoint = P.comp Q := by
    rw [ContinuousLinearMap.adjoint_comp]
    have hP' : P.adjoint = P := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact hP_proj.isSelfAdjoint.star_eq
    have hQ' : Q.adjoint = Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact hQ_proj.isSelfAdjoint.star_eq
    rw [hP', hQ']
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heq := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T e₀) 0) hQP.comp_adjoint_comp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQP_adj] at heq
  simp [P, Q, e₀] at heq
  norm_num at heq

end PartialIsometryProperties

section PartialOrdersAndConnecting

universe u v

/-- Bundled partial isometry `L : H →L[ℂ] I` between complex Hilbert spaces
(Definition 6.27). -/
@[ext]
structure PartialIsometry (H I : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I] where
  /-- The underlying bounded linear operator `H →L[ℂ] I`. -/
  toCLM : H →L[ℂ] I
  isPartialIsometry : toCLM.IsPartialIsometry

/-- Helper proving `L.kerᗮ ≤ M.kerᗮ` whenever partial isometry `M` agrees with partial isometry
`L` on `L.kerᗮ` (Definition 6.27, Lemma 6.28). -/
theorem initialSpace_le_of_eqOn {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    {L M : H →L[ℂ] I} (hL : L.IsPartialIsometry) (hM : M.IsPartialIsometry)
    (hext : ∀ x ∈ initialSpace L, M x = L x) :
    initialSpace L ≤ initialSpace M := by
  intro x hx
  have hnorm : ‖M x‖ = ‖x‖ := (congrArg norm (hext x hx)).trans (hL.norm_map hx)
  let x₁ : H := M.kerᗮ.starProjection x
  let x₀ : H := x - x₁
  have hx₁ : x₁ ∈ M.kerᗮ := Submodule.starProjection_apply_mem _ x
  have hx₀ : x₀ ∈ M.ker := by
    have h1 : x₀ ∈ M.kerᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal_eq_closure,
      IsClosed.submodule_topologicalClosure_eq M.isClosed_ker] at h1
    exact h1
  have hMx : M x = M x₁ := by
    have hdecomp : x = x₁ + x₀ := by dsimp [x₀]; abel
    rw [hdecomp, map_add, show M x₀ = 0 from hx₀, add_zero]
  have hsq_M : ‖x₁‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← hM.norm_map hx₁, ← hMx, hnorm]
  have hpyth : ‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 = ‖x‖ ^ 2 := by
    have hdecomp : x = x₁ + x₀ := by dsimp [x₀]; abel
    have horth : ⟪x₁, x₀⟫_ℂ = 0 := by
      have hx₀' : x₀ ∈ M.kerᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
      exact hx₀' x₁ hx₁
    have hsum : ‖x₁‖ ^ 2 + ‖x₀‖ ^ 2 = ‖x₁ + x₀‖ ^ 2 := by
      simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x₁ x₀ horth).symm
    rwa [← hdecomp] at hsum
  have hx₀0 : x₀ = 0 := by
    have h0 : ‖x₀‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hxeq : x = x₁ := sub_eq_zero.mp hx₀0
  exact hxeq ▸ hx₁

/-- Lemma 6.28 (part 1): the extension relation `L ≤ M` (`∀ x ∈ initialSpace L,
M x = L x`) defines a `PartialOrder` on `PartialIsometry H I`. -/
noncomputable instance instPartialOrderPartialIsometry {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] : PartialOrder (PartialIsometry H I) where
  le L M := ∀ x ∈ initialSpace L.toCLM, M.toCLM x = L.toCLM x
  le_refl _ _ _ := rfl
  le_trans L M N hLM hMN x hx :=
    (hMN x (initialSpace_le_of_eqOn L.isPartialIsometry M.isPartialIsometry hLM hx)).trans
      (hLM x hx)
  le_antisymm L M hLM hML := by
    ext x
    have hker : L.toCLM.kerᗮ = M.toCLM.kerᗮ := le_antisymm
      (initialSpace_le_of_eqOn L.isPartialIsometry M.isPartialIsometry hLM)
      (initialSpace_le_of_eqOn M.isPartialIsometry L.isPartialIsometry hML)
    let x₁ : H := L.toCLM.kerᗮ.starProjection x
    let x₀ : H := x - x₁
    have hx₁L : x₁ ∈ L.toCLM.kerᗮ := Submodule.starProjection_apply_mem _ x
    have hx₀L : x₀ ∈ L.toCLM.ker := by
      have h1 : x₀ ∈ L.toCLM.kerᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        IsClosed.submodule_topologicalClosure_eq L.toCLM.isClosed_ker] at h1
      exact h1
    have hx₀M : x₀ ∈ M.toCLM.ker := by
      have h1 : x₀ ∈ M.toCLM.kerᗮᗮ := by
        rw [← hker]; exact Submodule.sub_starProjection_mem_orthogonal x
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        IsClosed.submodule_topologicalClosure_eq M.toCLM.isClosed_ker] at h1
      exact h1
    have hdecomp : x = x₁ + x₀ := by dsimp [x₀]; abel
    rw [hdecomp, map_add, map_add, show L.toCLM x₀ = 0 from hx₀L, show M.toCLM x₀ = 0 from hx₀M,
      add_zero, add_zero]
    exact hML x₁ (by rw [initialSpace, ← hker]; exact hx₁L)

/-- Bundled intertwining partial isometry between representations `(H, π)` and `(I, ρ)`
(Definition 6.27, Lemma 6.28). -/
@[ext]
structure IntertwiningPartialIsometry {A : CAlg.{u}} {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I)) where
  /-- The underlying partial isometry `H →L[ℂ] I`. -/
  toPI : PartialIsometry H I
  intertwine : ∀ a : A, toPI.toCLM.comp (π a) = (ρ a).comp toPI.toCLM

/-- Lemma 6.28 (part 2): intertwining extension `L ⊴ M` defines a `PartialOrder`
on `IntertwiningPartialIsometry π ρ`. -/
noncomputable instance instPartialOrderIntertwiningPartialIsometry {A : CAlg.{u}} {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I)) :
    PartialOrder (IntertwiningPartialIsometry π ρ) :=
  PartialOrder.lift IntertwiningPartialIsometry.toPI
    (fun _ _ h ↦ IntertwiningPartialIsometry.ext h)

/-- Predicate for intertwining extension `L ⊴ M` between partial isometries
(Definition 6.27). -/
def IntertwiningExtends {A : CAlg.{u}} {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I))
    (L M : PartialIsometry H I) : Prop :=
  L ≤ M ∧ (∀ a : A, L.toCLM.comp (π a) = (ρ a).comp L.toCLM) ∧
    (∀ a : A, M.toCLM.comp (π a) = (ρ a).comp M.toCLM)

private lemma linearIsometry_inner_of_partialIsometry {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] {M : H →L[ℂ] I} (hM : M.IsPartialIsometry)
    {x y : H} (hx : x ∈ initialSpace M) (hy : y ∈ initialSpace M) :
    ⟪M x, M y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let f : initialSpace M →ₗᵢ[ℂ] I :=
    { toLinearMap := (M.comp (initialSpace M).subtypeL).toLinearMap
      norm_map' := fun z ↦
        (isPartialIsometry_isometry_on_initialSpace hM).norm_map_of_map_zero (map_zero _) z }
  exact f.inner_map_map ⟨x, hx⟩ ⟨y, hy⟩

/-- Generating cyclic subspace $\mathrm{span}_{\mathbb{C}}\{\pi(a) V v : a \in \mathcal{A},
v \in \mathcal{K}\} \subseteq \mathcal{H}$ of a `StinespringRep`. -/
noncomputable def StinespringRep.cyclicSpan {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) : Submodule ℂ S.hilbert :=
  Submodule.span ℂ {ξ : S.hilbert | ∃ (a : A) (v : X.space), S.rep a (S.anchor v) = ξ}

/-- Closed cyclic subspace $\overline{\pi(\mathcal{A}) V(\mathcal{K})} \subseteq \mathcal{H}$
of a `StinespringRep` (Theorem 6.29). -/
noncomputable def StinespringRep.cyclicClosure {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) : Submodule ℂ S.hilbert :=
  S.cyclicSpan.topologicalClosure

theorem StinespringRep.rep_anchor_mem_cyclicSpan {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) (a : A) (v : X.space) :
    S.rep a (S.anchor v) ∈ S.cyclicSpan :=
  Submodule.subset_span ⟨a, v, rfl⟩

private theorem range_counitMap_eq_cyclicClosure {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S : StinespringRep X) :
    LinearMap.range S.counitMap.toLinearMap = S.cyclicClosure := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    refine X.map.denseRange_toStinespringSpace.induction_on w
      ((Submodule.isClosed_topologicalClosure S.cyclicSpan).preimage
        S.counitMap.continuous) fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      change S.counitMap (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) ∈ S.cyclicClosure
      rw [S.counitMap_toStinespringSpace_tmul]
      exact Submodule.le_topologicalClosure _ (S.rep_anchor_mem_cyclicSpan a v)
    | add x y hx hy =>
      change S.counitMap (X.map.toStinespringSpace (x + y)) ∈ S.cyclicClosure
      rw [map_add, map_add]
      exact add_mem hx hy
  · refine S.cyclicSpan.topologicalClosure_minimal ?_
      (show IsClosed ((LinearMap.range S.counitMap.toLinearMap : Submodule ℂ S.hilbert) :
          Set S.hilbert) from S.counitMap_isometry.isClosedEmbedding.isClosed_range)
    rw [StinespringRep.cyclicSpan, Submodule.span_le]
    rintro _ ⟨a, v, rfl⟩
    exact ⟨X.map.toStinespringSpace (a ⊗ₜ[ℂ] v), S.counitMap_toStinespringSpace_tmul a v⟩

/-- Predicate expressing that `M : S₁.hilbert →L[ℂ] S₂.hilbert` defines an anchored-representation
morphism `(id_K, M) : S₁.toAnRep ⟶ S₂.toAnRep` (Theorem 6.29 (i)). -/
def IsConnectingAnRepHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) (M : S₁.hilbert →L[ℂ] S₂.hilbert) : Prop :=
  (∀ a : A, M.comp (S₁.rep a) = (S₂.rep a).comp M) ∧
    M.comp S₁.anchor = S₂.anchor ∧
    S₁.anchor.adjoint = S₂.anchor.adjoint.comp M

@[simp] theorem isConnectingAnRepHom_iff {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) (M : S₁.hilbert →L[ℂ] S₂.hilbert) :
    IsConnectingAnRepHom S₁ S₂ M ↔
      ∃ 𝒯 : S₁.toAnRep ⟶ S₂.toAnRep,
        𝒯.baseHom = ContinuousLinearMap.id ℂ X.space ∧ 𝒯.hilbertHom = M := by
  constructor
  · rintro ⟨hint, hanc, hadj⟩
    refine ⟨⟨ContinuousLinearMap.id ℂ X.space, M, hint,
      hanc.trans (ContinuousLinearMap.comp_id S₂.anchor).symm,
      (ContinuousLinearMap.id_comp S₁.anchor.adjoint).trans hadj⟩, rfl, rfl⟩
  · rintro ⟨𝒯, hbase, rfl⟩
    refine ⟨𝒯.intertwine, ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
    · have h := congrArg (fun f : X.space →L[ℂ] S₂.hilbert ↦ f v) 𝒯.anchor_comm
      change 𝒯.hilbertHom (S₁.anchor v) = S₂.anchor (𝒯.baseHom v) at h
      have hb : (𝒯.baseHom : X.space →L[ℂ] X.space) v = v :=
        congrArg (fun f : X.space →L[ℂ] X.space ↦ f v) hbase
      exact h.trans (congrArg S₂.anchor hb)
    · have h := congrArg (fun f : S₁.hilbert →L[ℂ] X.space ↦ f x) 𝒯.anchor_adjoint_comm
      change 𝒯.baseHom (S₁.anchor.adjoint x) = S₂.anchor.adjoint (𝒯.hilbertHom x) at h
      have hb : (𝒯.baseHom : X.space →L[ℂ] X.space) (S₁.anchor.adjoint x) = S₁.anchor.adjoint x :=
        congrArg (fun f : X.space →L[ℂ] X.space ↦ f (S₁.anchor.adjoint x)) hbase
      exact hb.symm.trans h

/-- Explicit connecting partial isometry $L = m_{\rho, W} m_{\pi, V}^*$ between any two
Stinespring representations `S₁, S₂` of `X` (Theorem 6.29). -/
noncomputable def connectingPartialIsometry {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) : PartialIsometry S₁.hilbert S₂.hilbert where
  toCLM := S₂.counitMap.comp S₁.counitMap.adjoint
  isPartialIsometry :=
    isometry_comp_adjoint_isPartialIsometry S₁.counitMap_isometry S₂.counitMap_isometry

/-- The anchored-representation morphism `(id_K, connectingPartialIsometry S₁ S₂)` from
`S₁.toAnRep` to `S₂.toAnRep` (Theorem 6.29 (i)). -/
noncomputable def connectingAnRepHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) : S₁.toAnRep ⟶ S₂.toAnRep :=
  AnRepHom.adjoint (stineInitialMorphism S₁).toAnRepHom ≫ (stineInitialMorphism S₂).toAnRepHom

@[simp] theorem connectingAnRepHom_baseHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    (connectingAnRepHom S₁ S₂).baseHom = ContinuousLinearMap.id ℂ X.space := by
  change (ContinuousLinearMap.id ℂ X.space).comp (ContinuousLinearMap.id ℂ X.space).adjoint = _
  rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]

@[simp] theorem connectingAnRepHom_hilbertHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    (connectingAnRepHom S₁ S₂).hilbertHom = (connectingPartialIsometry S₁ S₂).toCLM := rfl

theorem connectingPartialIsometry_isConnectingAnRepHom {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    IsConnectingAnRepHom S₁ S₂ (connectingPartialIsometry S₁ S₂).toCLM :=
  (isConnectingAnRepHom_iff S₁ S₂ (connectingPartialIsometry S₁ S₂).toCLM).mpr
    ⟨connectingAnRepHom S₁ S₂, connectingAnRepHom_baseHom S₁ S₂, rfl⟩

theorem initialSpace_connectingPartialIsometry {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    initialSpace (connectingPartialIsometry S₁ S₂).toCLM = S₁.cyclicClosure := by
  have hker : (connectingPartialIsometry S₁ S₂).toCLM.ker =
      (LinearMap.range S₁.counitMap.toLinearMap)ᗮ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    change S₂.counitMap (S₁.counitMap.adjoint x) = 0 ↔ _
    rw [show S₂.counitMap (S₁.counitMap.adjoint x) = 0 ↔ S₁.counitMap.adjoint x = 0 from
      ⟨fun h ↦ S₂.counitMap_isometry.injective (h.trans (map_zero S₂.counitMap).symm),
        fun h ↦ h ▸ map_zero S₂.counitMap⟩]
    constructor
    · intro hx y ⟨w, hw⟩
      rw [← hw]
      change ⟪S₁.counitMap w, x⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right]
    · intro hx
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hx (S₁.counitMap w) ⟨w, rfl⟩
  rw [initialSpace, hker, Submodule.orthogonal_orthogonal_eq_closure,
    IsClosed.submodule_topologicalClosure_eq S₁.counitMap_isometry.isClosedEmbedding.isClosed_range,
    range_counitMap_eq_cyclicClosure S₁]

private theorem connectingPartialIsometry_apply_counitMap {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) (w : X.map.StinespringSpace) :
    (connectingPartialIsometry S₁ S₂).toCLM (S₁.counitMap w) = S₂.counitMap w := by
  have hadj : S₁.counitMap.adjoint.comp S₁.counitMap =
      ContinuousLinearMap.id ℂ X.map.StinespringSpace := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self S₁.counitMap).mp
      S₁.counitMap_isometry]
    rfl
  change S₂.counitMap ((S₁.counitMap.adjoint.comp S₁.counitMap) w) = S₂.counitMap w
  rw [hadj, ContinuousLinearMap.id_apply]

private theorem connectingAnRepHom_restriction_unitary {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    let C₁ := S₁.cyclicClosure
    let C₂ := S₂.cyclicClosure
    (∀ x ∈ C₁, (connectingPartialIsometry S₁ S₂).toCLM x ∈ C₂) ∧
    ∃ U : C₁ ≃ₗᵢ[ℂ] C₂,
      (∀ x : C₁, (U x : S₂.hilbert) = (connectingPartialIsometry S₁ S₂).toCLM x.1) ∧
      (∀ (a : A) (x : C₁),
        (connectingPartialIsometry S₁ S₂).toCLM (S₁.rep a x.1) =
          S₂.rep a ((connectingPartialIsometry S₁ S₂).toCLM x.1)) := by
  intro C₁ C₂
  have hL_range : ∀ x, (connectingPartialIsometry S₁ S₂).toCLM x ∈ C₂ := fun x ↦ by
    change (connectingPartialIsometry S₁ S₂).toCLM x ∈ S₂.cyclicClosure
    rw [← range_counitMap_eq_cyclicClosure S₂]
    exact ⟨S₁.counitMap.adjoint x, rfl⟩
  refine ⟨fun x _ ↦ hL_range x, ?_⟩
  let L := connectingPartialIsometry S₁ S₂
  have hL_iso := isPartialIsometry_isometry_on_initialSpace L.isPartialIsometry
  let iso : C₁ →ₗᵢ[ℂ] C₂ :=
    { toLinearMap := (L.toCLM.toLinearMap.comp C₁.subtype).codRestrict C₂ fun x ↦ hL_range x.1
      norm_map' := fun x ↦ by
        have hx : (x : S₁.hilbert) ∈ initialSpace L.toCLM := by
          rw [initialSpace_connectingPartialIsometry S₁ S₂]
          exact x.2
        exact hL_iso.norm_map_of_map_zero (map_zero _) ⟨x.1, hx⟩ }
  have hsurj : Function.Surjective iso := fun ⟨y, hy⟩ ↦ by
    have hy' : y ∈ LinearMap.range S₂.counitMap.toLinearMap :=
      (range_counitMap_eq_cyclicClosure S₂).symm ▸ hy
    obtain ⟨w, rfl⟩ := hy'
    have hxC₁ : S₁.counitMap w ∈ C₁ := by
      change S₁.counitMap w ∈ S₁.cyclicClosure
      rw [← range_counitMap_eq_cyclicClosure S₁]
      exact ⟨w, rfl⟩
    refine ⟨⟨S₁.counitMap w, hxC₁⟩, Subtype.ext ?_⟩
    exact connectingPartialIsometry_apply_counitMap S₁ S₂ w
  exact ⟨LinearIsometryEquiv.ofSurjective iso hsurj, fun _ ↦ rfl, fun a x ↦
    DFunLike.congr_fun ((connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1 a) x.1⟩

private theorem connecting_agree_on_cyclicClosure {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) {M : S₁.hilbert →L[ℂ] S₂.hilbert}
    (hM : IsConnectingAnRepHom S₁ S₂ M) :
    ∀ x ∈ S₁.cyclicClosure,
      M x = (connectingPartialIsometry S₁ S₂).toCLM x := by
  let L := connectingPartialIsometry S₁ S₂
  have hL := connectingPartialIsometry_isConnectingAnRepHom S₁ S₂
  have hgen : ∀ (a : A) (v : X.space),
      M (S₁.rep a (S₁.anchor v)) = L.toCLM (S₁.rep a (S₁.anchor v)) := fun a v ↦ by
    calc M (S₁.rep a (S₁.anchor v))
        = S₂.rep a (M (S₁.anchor v)) := DFunLike.congr_fun (hM.1 a) (S₁.anchor v)
      _ = S₂.rep a (S₂.anchor v) := congrArg (S₂.rep a) (DFunLike.congr_fun hM.2.1 v)
      _ = S₂.rep a (L.toCLM (S₁.anchor v)) :=
            congrArg (S₂.rep a) (DFunLike.congr_fun hL.2.1 v).symm
      _ = L.toCLM (S₁.rep a (S₁.anchor v)) :=
            (DFunLike.congr_fun (hL.1 a) (S₁.anchor v)).symm
  have hlin : (S₁.cyclicSpan : Set S₁.hilbert) ⊆
      {x : S₁.hilbert | M x = L.toCLM x} := by
    change S₁.cyclicSpan ≤ LinearMap.eqLocus M.toLinearMap L.toCLM.toLinearMap
    rw [StinespringRep.cyclicSpan, Submodule.span_le]
    rintro _ ⟨a, v, rfl⟩
    exact hgen a v
  have hclosed : IsClosed {x : S₁.hilbert | M x = L.toCLM x} :=
    isClosed_eq M.continuous L.toCLM.continuous
  exact fun x hx ↦ closure_minimal hlin hclosed hx

/-- Theorem 6.29: given any two Stinespring representations `S₁, S₂`
of `X = (K, φ)`, there exists a unique partial isometry `L : PartialIsometry S₁.hilbert S₂.hilbert`
(explicitly `connectingPartialIsometry S₁ S₂`) such that:
(i) `(id_K, L)` is a morphism `S₁.toAnRep ⟶ S₂.toAnRep` (`IsConnectingAnRepHom S₁ S₂ L.toCLM`),
(ii) `L` restricts to a unitary intertwiner from $\overline{\pi(\mathcal{A}) V(\mathcal{K})}$ onto
$\overline{\rho(\mathcal{A}) W(\mathcal{K})}$, and
(iii) every bounded linear map `M : S₁.hilbert →L[ℂ] S₂.hilbert` satisfying (i) agrees with `L`
on `(initialSpace L.toCLM) ⊓ (initialSpace M)` (and indeed on all of
$\overline{\pi(\mathcal{A}) V(\mathcal{K})}$, hence also satisfies (ii)). -/
theorem connectingStinespringReps {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) :
    let C₁ := S₁.cyclicClosure
    let C₂ := S₂.cyclicClosure
    ∃! L : PartialIsometry S₁.hilbert S₂.hilbert,
      IsConnectingAnRepHom S₁ S₂ L.toCLM ∧
      (∀ x ∈ C₁, L.toCLM x ∈ C₂) ∧
      (∃ U : C₁ ≃ₗᵢ[ℂ] C₂, (∀ x : C₁, (U x : S₂.hilbert) = L.toCLM x.1) ∧
        (∀ (a : A) (x : C₁), L.toCLM (S₁.rep a x.1) = S₂.rep a (L.toCLM x.1))) ∧
      (∀ M : S₁.hilbert →L[ℂ] S₂.hilbert, IsConnectingAnRepHom S₁ S₂ M →
        ∀ x ∈ initialSpace L.toCLM ⊓ initialSpace M, M x = L.toCLM x) ∧
      (∀ M : S₁.hilbert →L[ℂ] S₂.hilbert, IsConnectingAnRepHom S₁ S₂ M →
        ∀ x ∈ C₁, M x = L.toCLM x) := by
  intro C₁ C₂
  let L₀ := connectingPartialIsometry S₁ S₂
  let _ : CompleteSpace C₁ :=
    (Submodule.isClosed_topologicalClosure S₁.cyclicSpan).isComplete.completeSpace_coe
  refine ⟨L₀, ⟨connectingPartialIsometry_isConnectingAnRepHom S₁ S₂,
    (connectingAnRepHom_restriction_unitary S₁ S₂).1,
    (connectingAnRepHom_restriction_unitary S₁ S₂).2,
    fun M hM x hx ↦ ?_,
    fun M hM x hx ↦ connecting_agree_on_cyclicClosure S₁ S₂ hM x hx⟩, ?_⟩
  · have hxC₁ : x ∈ C₁ := by
      change x ∈ S₁.cyclicClosure
      rw [← initialSpace_connectingPartialIsometry S₁ S₂]
      exact hx.1
    exact connecting_agree_on_cyclicClosure S₁ S₂ hM x hxC₁
  · rintro L' ⟨hL'i, _, _, hL'iii, _⟩
    let _ : CompleteSpace (initialSpace L'.toCLM) :=
      L'.toCLM.ker.isClosed_orthogonal.isComplete.completeSpace_coe
    have hL'eqC₁ : ∀ x ∈ C₁, L'.toCLM x = L₀.toCLM x :=
      connecting_agree_on_cyclicClosure S₁ S₂ hL'i
    have hC₁_le : C₁ ≤ initialSpace L'.toCLM := by
      change S₁.cyclicClosure ≤ initialSpace L'.toCLM
      rw [← initialSpace_connectingPartialIsometry S₁ S₂]
      exact initialSpace_le_of_eqOn L₀.isPartialIsometry L'.isPartialIsometry
        (fun x hx ↦ hL'eqC₁ x (by
          change x ∈ S₁.cyclicClosure
          rw [← initialSpace_connectingPartialIsometry S₁ S₂]
          exact hx))
    let M : S₁.hilbert →L[ℂ] S₂.hilbert := (2 : ℂ) • L'.toCLM - L₀.toCLM
    have hL₀i : IsConnectingAnRepHom S₁ S₂ L₀.toCLM :=
      connectingPartialIsometry_isConnectingAnRepHom S₁ S₂
    have hMi : IsConnectingAnRepHom S₁ S₂ M := by
      refine ⟨fun a ↦ ?_, ?_, ?_⟩
      · change ((2 : ℂ) • L'.toCLM - L₀.toCLM).comp (S₁.rep a) =
          (S₂.rep a).comp ((2 : ℂ) • L'.toCLM - L₀.toCLM)
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, hL'i.1 a, hL₀i.1 a]
      · change ((2 : ℂ) • L'.toCLM - L₀.toCLM).comp S₁.anchor = S₂.anchor
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
          hL'i.2.1, hL₀i.2.1, two_smul, add_sub_cancel_right]
      · change S₁.anchor.adjoint = S₂.anchor.adjoint.comp ((2 : ℂ) • L'.toCLM - L₀.toCLM)
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul,
          ← hL'i.2.2, ← hL₀i.2.2, two_smul, add_sub_cancel_right]
    have hker_le : M.ker ≤ L'.toCLM.ker := by
      intro x hxM
      rw [LinearMap.mem_ker] at hxM ⊢
      change M x = 0 at hxM
      let x₁ : S₁.hilbert := C₁.starProjection x
      let x₂ : S₁.hilbert := x - x₁
      have hx₁ : x₁ ∈ C₁ := Submodule.starProjection_apply_mem _ x
      have hx₂_orth : x₂ ∈ C₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hx₂_kerL₀ : x₂ ∈ L₀.toCLM.ker := by
        have h1 : x₂ ∈ (initialSpace L₀.toCLM)ᗮ :=
          (initialSpace_connectingPartialIsometry S₁ S₂).symm ▸ hx₂_orth
        rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure,
          IsClosed.submodule_topologicalClosure_eq L₀.toCLM.isClosed_ker] at h1
        exact h1
      let x₂' : S₁.hilbert := (initialSpace L'.toCLM).starProjection x₂
      let x₂'' : S₁.hilbert := x₂ - x₂'
      have hx₂' : x₂' ∈ initialSpace L'.toCLM := Submodule.starProjection_apply_mem _ x₂
      have hx₂''_kerL' : x₂'' ∈ L'.toCLM.ker := by
        have h1 : x₂'' ∈ (initialSpace L'.toCLM)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal x₂
        rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure,
          IsClosed.submodule_topologicalClosure_eq L'.toCLM.isClosed_ker] at h1
        exact h1
      have hx₂''_orth : x₂'' ∈ C₁ᗮ := fun z hz ↦
        (Submodule.sub_starProjection_mem_orthogonal x₂) z (hC₁_le hz)
      have hx₂'_orth : x₂' ∈ C₁ᗮ := by
        have hsub : x₂' = x₂ - x₂'' := by dsimp [x₂'']; abel
        rw [hsub]
        exact C₁ᗮ.sub_mem hx₂_orth hx₂''_orth
      have hinner_x : ⟪x₁, x₂'⟫_ℂ = 0 := hx₂'_orth x₁ hx₁
      have hinner_L' : ⟪L'.toCLM x₁, (2 : ℂ) • L'.toCLM x₂'⟫_ℂ = 0 := by
        rw [inner_smul_right,
          linearIsometry_inner_of_partialIsometry L'.isPartialIsometry (hC₁_le hx₁) hx₂',
          hinner_x, mul_zero]
      have hMx_eq : M x = L'.toCLM x₁ + (2 : ℂ) • L'.toCLM x₂' := by
        have hx_sum : x = x₁ + (x₂' + x₂'') := by dsimp [x₁, x₂, x₂', x₂'']; abel
        have hL₀x : L₀.toCLM x = L'.toCLM x₁ := by
          have h1 : x = x₁ + x₂ := by dsimp [x₂]; abel
          rw [h1, map_add, show L₀.toCLM x₂ = 0 from hx₂_kerL₀, add_zero]
          exact (hL'eqC₁ x₁ hx₁).symm
        have hL'x : L'.toCLM x = L'.toCLM x₁ + L'.toCLM x₂' := by
          rw [hx_sum, map_add, map_add, show L'.toCLM x₂'' = 0 from hx₂''_kerL', add_zero]
        change (2 : ℂ) • L'.toCLM x - L₀.toCLM x = _
        rw [hL'x, hL₀x, smul_add, two_smul ℂ (L'.toCLM x₁)]
        abel
      have hnorm_sq : ‖x₁‖ ^ 2 + ‖(2 : ℂ) • L'.toCLM x₂'‖ ^ 2 = 0 := by
        have h1 : ‖L'.toCLM x₁ + (2 : ℂ) • L'.toCLM x₂'‖ ^ 2 =
            ‖L'.toCLM x₁‖ ^ 2 + ‖(2 : ℂ) • L'.toCLM x₂'‖ ^ 2 := by
          simpa only [sq] using
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_L'
        have h2 : ‖L'.toCLM x₁‖ = ‖x₁‖ := L'.isPartialIsometry.norm_map (hC₁_le hx₁)
        rw [← hMx_eq, hxM, norm_zero, sq, mul_zero, h2] at h1
        exact h1.symm
      have hx₁0 : x₁ = 0 := by
        have h0 : ‖x₁‖ ^ 2 = 0 := by
          linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖(2 : ℂ) • L'.toCLM x₂'‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hx₂'0 : x₂' = 0 := by
        have h0 : ‖(2 : ℂ) • L'.toCLM x₂'‖ ^ 2 = 0 := by
          linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖(2 : ℂ) • L'.toCLM x₂'‖]
        have h2 : (2 : ℂ) • L'.toCLM x₂' = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        have h3 : L'.toCLM x₂' = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
        have hnorm2 : ‖x₂'‖ = ‖L'.toCLM x₂'‖ :=
          (L'.isPartialIsometry.norm_map hx₂').symm
        rw [h3, norm_zero] at hnorm2
        exact norm_eq_zero.mp hnorm2
      have hx_eq : x = x₁ + x₂' + x₂'' := by dsimp [x₁, x₂, x₂', x₂'']; abel
      rw [hx_eq, hx₁0, hx₂'0, zero_add, zero_add]
      exact hx₂''_kerL'
    have hinit_le : initialSpace L'.toCLM ≤ initialSpace M :=
      Submodule.orthogonal_le hker_le
    have hM_agree : ∀ x ∈ initialSpace L'.toCLM, M x = L'.toCLM x := fun x hx ↦
      hL'iii M hMi x ⟨hx, hinit_le hx⟩
    ext x
    let p : S₁.hilbert := (initialSpace L'.toCLM).starProjection x
    let q : S₁.hilbert := x - p
    have hp : p ∈ initialSpace L'.toCLM := Submodule.starProjection_apply_mem _ x
    have hq_L' : q ∈ L'.toCLM.ker := by
      have h1 : q ∈ (initialSpace L'.toCLM)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure,
        IsClosed.submodule_topologicalClosure_eq L'.toCLM.isClosed_ker] at h1
      exact h1
    have hq_L₀ : q ∈ L₀.toCLM.ker := by
      have h1 : q ∈ (initialSpace L₀.toCLM)ᗮ := by
        rw [initialSpace_connectingPartialIsometry S₁ S₂]
        exact fun z hz ↦ (Submodule.sub_starProjection_mem_orthogonal x) z (hC₁_le hz)
      rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure,
        IsClosed.submodule_topologicalClosure_eq L₀.toCLM.isClosed_ker] at h1
      exact h1
    have hp_eq : L'.toCLM p = L₀.toCLM p := by
      have hMp := hM_agree p hp
      change (2 : ℂ) • L'.toCLM p - L₀.toCLM p = L'.toCLM p at hMp
      rw [two_smul, add_sub_assoc] at hMp
      have hsub : L'.toCLM p - L₀.toCLM p = 0 := by
        calc L'.toCLM p - L₀.toCLM p
            = (L'.toCLM p + (L'.toCLM p - L₀.toCLM p)) - L'.toCLM p := by abel
          _ = L'.toCLM p - L'.toCLM p := by rw [hMp]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp hsub
    have hdecomp : x = p + q := by dsimp [q]; abel
    rw [hdecomp, map_add, map_add, show L'.toCLM q = 0 from hq_L',
      show L₀.toCLM q = 0 from hq_L₀, add_zero, add_zero, hp_eq]

/-- Lemma 6.34: for $L = \text{connectingPartialIsometry } S_1 S_2$, the set
$\mathcal{P}(L)$ of partial isometries `M` extending `L` such that `(id_K, M)` is a morphism
`S₁.toAnRep ⟶ S₂.toAnRep` coincides with the set of intertwining extensions `L ⊴ M`
(`IntertwiningExtends S₁.rep S₂.rep L M`). -/
theorem intertwiningOrders_iff {A : CAlg.{u}} {X : OCP.{u, v} A}
    (S₁ S₂ : StinespringRep X) (M : PartialIsometry S₁.hilbert S₂.hilbert) :
    let L := connectingPartialIsometry S₁ S₂
    (L ≤ M ∧ IsConnectingAnRepHom S₁ S₂ M.toCLM) ↔
      IntertwiningExtends S₁.rep S₂.rep L M := by
  intro L
  have hLi := connectingPartialIsometry_isConnectingAnRepHom S₁ S₂
  constructor
  · rintro ⟨hLM, hMi⟩
    exact ⟨hLM, hLi.1, hMi.1⟩
  · rintro ⟨hLM, _, hMint⟩
    refine ⟨hLM, hMint, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      change M.toCLM (S₁.anchor v) = S₂.anchor v
      have hvC₁ : S₁.anchor v ∈ initialSpace L.toCLM := by
        rw [initialSpace_connectingPartialIsometry S₁ S₂]
        refine Submodule.le_topologicalClosure _ ?_
        have h1 : S₁.rep 1 (S₁.anchor v) = S₁.anchor v := by
          rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
        rw [← h1]
        exact S₁.rep_anchor_mem_cyclicSpan 1 v
      exact (hLM (S₁.anchor v) hvC₁).trans (DFunLike.congr_fun hLi.2.1 v)
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      change S₁.anchor.adjoint x = S₂.anchor.adjoint (M.toCLM x)
      let C₁ := S₁.cyclicClosure
      let _ : CompleteSpace C₁ :=
        (Submodule.isClosed_topologicalClosure S₁.cyclicSpan).isComplete.completeSpace_coe
      let _ : CompleteSpace (initialSpace M.toCLM) :=
        M.toCLM.ker.isClosed_orthogonal.isComplete.completeSpace_coe
      let x₁ : S₁.hilbert := C₁.starProjection x
      let x₂ : S₁.hilbert := x - x₁
      have hx₁ : x₁ ∈ C₁ := Submodule.starProjection_apply_mem _ x
      have hx₂ : x₂ ∈ C₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hx₁_init : x₁ ∈ initialSpace L.toCLM :=
        (initialSpace_connectingPartialIsometry S₁ S₂).symm ▸ hx₁
      have h1 : S₂.anchor.adjoint (M.toCLM x₁) = S₁.anchor.adjoint x₁ := by
        rw [hLM x₁ hx₁_init]
        exact (DFunLike.congr_fun hLi.2.2 x₁).symm
      have hC₁_le : C₁ ≤ initialSpace M.toCLM := by
        change S₁.cyclicClosure ≤ initialSpace M.toCLM
        rw [← initialSpace_connectingPartialIsometry S₁ S₂]
        exact initialSpace_le_of_eqOn L.isPartialIsometry M.isPartialIsometry hLM
      have hv_mem_C₁ : ∀ w : X.space, S₁.anchor w ∈ C₁ := fun w ↦ by
        refine Submodule.le_topologicalClosure _ ?_
        have h1w : S₁.rep 1 (S₁.anchor w) = S₁.anchor w := by
          rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
        rw [← h1w]
        exact S₁.rep_anchor_mem_cyclicSpan 1 w
      have hS₁_x₂ : S₁.anchor.adjoint x₂ = 0 := by
        refine ext_inner_left ℂ fun w ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        exact hx₂ (S₁.anchor w) (hv_mem_C₁ w)
      have hS₂_x₂ : S₂.anchor.adjoint (M.toCLM x₂) = 0 := by
        let x₂' : S₁.hilbert := (initialSpace M.toCLM).starProjection x₂
        let x₂'' : S₁.hilbert := x₂ - x₂'
        have hx₂' : x₂' ∈ initialSpace M.toCLM := Submodule.starProjection_apply_mem _ x₂
        have hx₂''_ker : x₂'' ∈ M.toCLM.ker := by
          have hker1 : x₂'' ∈ (initialSpace M.toCLM)ᗮ :=
            Submodule.sub_starProjection_mem_orthogonal x₂
          rw [initialSpace, Submodule.orthogonal_orthogonal_eq_closure,
            IsClosed.submodule_topologicalClosure_eq M.toCLM.isClosed_ker] at hker1
          exact hker1
        have hx₂'_orth : x₂' ∈ C₁ᗮ := fun z hz ↦ by
          have hx₂''_orth : x₂'' ∈ C₁ᗮ := fun u hu ↦
            (Submodule.sub_starProjection_mem_orthogonal x₂) u (hC₁_le hu)
          have hsub : x₂' = x₂ - x₂'' := by dsimp [x₂'']; abel
          rw [hsub]
          exact C₁ᗮ.sub_mem hx₂ hx₂''_orth z hz
        have hMx₂ : M.toCLM x₂ = M.toCLM x₂' := by
          have hdec : x₂ = x₂' + x₂'' := by dsimp [x₂'']; abel
          rw [hdec, map_add, show M.toCLM x₂'' = 0 from hx₂''_ker, add_zero]
        refine ext_inner_left ℂ fun w ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, hMx₂]
        have hSw : S₂.anchor w = M.toCLM (S₁.anchor w) := by
          have hw_init : S₁.anchor w ∈ initialSpace L.toCLM :=
            (initialSpace_connectingPartialIsometry S₁ S₂).symm ▸ hv_mem_C₁ w
          exact (DFunLike.congr_fun hLi.2.1 w).symm.trans (hLM (S₁.anchor w) hw_init).symm
        rw [hSw, linearIsometry_inner_of_partialIsometry M.isPartialIsometry
          (hC₁_le (hv_mem_C₁ w)) hx₂']
        exact hx₂'_orth (S₁.anchor w) (hv_mem_C₁ w)
      have hdecomp : x = x₁ + x₂ := by dsimp [x₂]; abel
      rw [hdecomp, map_add, map_add, map_add, h1, hS₁_x₂, hS₂_x₂, add_zero]

end PartialOrdersAndConnecting

end Papers.arxiv_1807_02533
