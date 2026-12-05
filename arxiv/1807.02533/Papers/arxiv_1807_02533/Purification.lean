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

public import Papers.arxiv_1807_02533.Commutants
public import Papers.arxiv_1807_02533.GNSComparison

/-!
# The Purification Postulate for Matrix Algebras

Formalizes the first half of the purification results in Section 7 (Definitions 7.13 and 7.15,
Postulate 7.17, finite dimensionality of minimal Stinespring spaces, Theorem 7.30, and
Remarks 7.36–7.37) of Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"*
(`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)):

- `IsStatePurification`, `StatePurification`, `statePurificationEquivStinespringRep`,
  `IsOCPPurification`, `isOCPPurification_iff_isStinespringDilation`: purifications of states and
  OCP maps identified with Stinespring representations.
- `UnitaryEquivReps`, `PurificationPostulateFor`,
  `PurificationPostulateFinDimFor`, `StatePurificationPostulateFinDimFor`,
  `purificationPostulate_existence`, `finiteDimensional_stinespringSpace`,
  `purificationPostulate_for_states`: Postulate 7.17, general
  Stinespring existence, finite dimensionality of minimal dilations, and reduction to states.
- `comp_adjoint_comp_self_eq_iff_eqOn_initialSpace`, `chiribellaPurification_connectingIso`,
  `chiribellaPurification`: Theorem 7.30 for all finite-dimensional matrix
  algebras `M_n(ℂ)` and finite-dimensional Hilbert spaces `ℂ^k`.
- `chiribellaPurification_not_unique`, `chiribellaPurification_isometry_or_coisometry`,
  `chiribellaPurification_unitary_of_finrank_eq`: non-uniqueness of the essential-uniqueness
  unitary and the isometry/co-isometry generalization when unitary equivalence is dropped.
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct

section PurificationDefinitions

universe u v

/-- A triple `(H, π, Ω)` is a purification of a linear functional `ω : A →ₗ[ℂ] ℂ` if `‖Ω‖ = 1`
and `⟪Ω, π(a)Ω⟫_ℂ = ω(a)` for all `a : A` (Definition 7.13). -/
def IsStatePurification {A : Type u} [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : Prop :=
  ‖Ω‖ = 1 ∧ ∀ a : A, ⟪Ω, π a Ω⟫_ℂ = ω a

@[simp] theorem isStatePurification_iff {A : Type u} [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) :
    IsStatePurification ω π Ω ↔ ‖Ω‖ = 1 ∧ ∀ a : A, ⟪Ω, π a Ω⟫_ℂ = ω a :=
  Iff.rfl

/-- Bundled purification `(H, π, Ω)` of a state `ω : StateObj A` (Definition 7.13). -/
structure StatePurification {A : CAlg.{0}} (ω : StateObj A) : Type 1 where
  /-- The purifying Hilbert space `H`. -/
  hilbert : Type
  /-- `NormedAddCommGroup` structure on `hilbert`. -/
  [instNormedAddCommGroup : NormedAddCommGroup hilbert]
  /-- `InnerProductSpace` structure on `hilbert`. -/
  [instInnerProductSpace : InnerProductSpace ℂ hilbert]
  /-- `CompleteSpace` structure on `hilbert`. -/
  [instCompleteSpace : CompleteSpace hilbert]
  /-- The unital `C*`-algebra representation `π : A →⋆ₐ[ℂ] B(H)`. -/
  rep : A →⋆ₐ[ℂ] (hilbert →L[ℂ] hilbert)
  /-- The purifying unit vector `Ω ∈ H`. -/
  vec : hilbert
  norm_vec : ‖vec‖ = 1
  expect_eq : ∀ a : A, ⟪vec, rep a vec⟫_ℂ = ω.toPositiveLinearMap a

instance {A : CAlg.{0}} {ω : StateObj A} (P : StatePurification ω) :
    NormedAddCommGroup P.hilbert :=
  P.instNormedAddCommGroup

instance {A : CAlg.{0}} {ω : StateObj A} (P : StatePurification ω) :
    InnerProductSpace ℂ P.hilbert :=
  P.instInnerProductSpace

instance {A : CAlg.{0}} {ω : StateObj A} (P : StatePurification ω) :
    CompleteSpace P.hilbert :=
  P.instCompleteSpace

theorem StatePurification.isStatePurification {A : CAlg.{0}} {ω : StateObj A}
    (P : StatePurification ω) :
    IsStatePurification ω.toPositiveLinearMap.toLinearMap P.rep P.vec :=
  ⟨P.norm_vec, P.expect_eq⟩

theorem isStatePurification_iff_isStinespringOf {A : CAlg.{0}} (ω : StateObj A)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) :
    IsStatePurification ω.toPositiveLinearMap.toLinearMap π Ω ↔
      (‖Ω‖ = 1 ∧ (⟨ℂ, H, π, pointedRepAnchor Ω⟩ : AnRep.{0, 0} A).IsStinespringOf
        ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩) := by
  rw [isStinespringOf_iff_dilation, CStarAlgebra.isStinespringDilation_iff]
  constructor
  · rintro ⟨hΩ, hexp⟩
    refine ⟨hΩ, fun a ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
    change (pointedRepAnchor Ω).adjoint (π a (pointedRepAnchor Ω z)) =
      cpOfPositiveFunctional ω.toPositiveLinearMap a z
    rw [pointedRepAnchor_apply, pointedRepAnchor_adjoint_apply, map_smul, inner_smul_right,
      cpOfPositiveFunctional_apply]
    have hexp' : ⟪Ω, π a Ω⟫_ℂ = ω.toPositiveLinearMap a := hexp a
    rw [hexp']
    simp [smul_eq_mul, mul_comm]
  · rintro ⟨hΩ, hdil⟩
    refine ⟨hΩ, fun a ↦ ?_⟩
    have h1 : ((pointedRepAnchor Ω).adjoint.comp ((π a).comp (pointedRepAnchor Ω))) 1 =
        cpOfPositiveFunctional ω.toPositiveLinearMap a 1 :=
      congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1) (hdil a)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      pointedRepAnchor_apply, pointedRepAnchor_adjoint_apply, one_smul,
      cpOfPositiveFunctional_apply_one] at h1
    exact h1

theorem anchor_one_norm_eq_one {A : CAlg.{0}} (ω : StateObj A)
    (S : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩) :
    ‖S.anchor 1‖ = 1 := by
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ ⟪(1 : ℂ), f 1⟫_ℂ) (S.compress_eq 1)
  have hrep1 : S.rep (1 : A) = ContinuousLinearMap.id ℂ S.hilbert := _root_.map_one S.rep
  change ⟪(1 : ℂ), S.anchor.adjoint ((S.rep 1) (S.anchor 1))⟫_ℂ =
    ⟪(1 : ℂ), cpOfPositiveFunctional ω.toPositiveLinearMap 1 1⟫_ℂ at h1
  rw [ContinuousLinearMap.adjoint_inner_right, hrep1, ContinuousLinearMap.id_apply,
    cpOfPositiveFunctional_apply_one, ω.map_one, inner_self_eq_norm_sq_to_K] at h1
  simp only [RCLike.inner_apply, map_one, mul_one] at h1
  have hsq : ‖S.anchor 1‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using h1)
  nlinarith [norm_nonneg (S.anchor 1)]

theorem anchor_one_expect_eq {A : CAlg.{0}} (ω : StateObj A)
    (S : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩) (a : A) :
    ⟪S.anchor 1, S.rep a (S.anchor 1)⟫_ℂ = ω.toPositiveLinearMap a := by
  have ha := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ ⟪(1 : ℂ), f 1⟫_ℂ) (S.compress_eq a)
  change ⟪(1 : ℂ), S.anchor.adjoint ((S.rep a) (S.anchor 1))⟫_ℂ =
    ⟪(1 : ℂ), cpOfPositiveFunctional ω.toPositiveLinearMap a 1⟫_ℂ at ha
  rw [ContinuousLinearMap.adjoint_inner_right, cpOfPositiveFunctional_apply_one] at ha
  simpa [RCLike.inner_apply] using ha

theorem statePurification_compress_eq {A : CAlg.{0}} {ω : StateObj A}
    (P : StatePurification ω) (a : A) :
    (pointedRepAnchor P.vec).adjoint.comp ((P.rep a).comp (pointedRepAnchor P.vec)) =
      cpOfPositiveFunctional ω.toPositiveLinearMap a :=
  ContinuousLinearMap.ext fun z ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pointedRepAnchor_apply,
      pointedRepAnchor_adjoint_apply, map_smul, inner_smul_right, P.expect_eq a,
      cpOfPositiveFunctional_apply]
    simp [smul_eq_mul, mul_comm]

/-- Equivalence identifying purifications of a state `ω` with Stinespring representations of
`(ℂ, ω̃)` (Definition 7.13). -/
noncomputable def statePurificationEquivStinespringRep {A : CAlg.{0}} (ω : StateObj A) :
    StatePurification ω ≃ StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩
    where
  toFun P :=
    { hilbert := P.hilbert
      rep := P.rep
      anchor := pointedRepAnchor P.vec
      compress_eq := statePurification_compress_eq P }
  invFun S :=
    { hilbert := S.hilbert
      rep := S.rep
      vec := S.anchor 1
      norm_vec := anchor_one_norm_eq_one ω S
      expect_eq := anchor_one_expect_eq ω S }
  left_inv P := by
    cases P
    simp [pointedRepAnchor_apply]
  right_inv S := by
    have hV : pointedRepAnchor (S.anchor 1) = S.anchor := ContinuousLinearMap.ext fun z ↦ by
      rw [pointedRepAnchor_apply, ← map_smul, smul_eq_mul, mul_one]
    have hEq : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {W V : ℂ →L[ℂ] H}
        (hW : ∀ a : A, W.adjoint.comp ((π a).comp W) =
          cpOfPositiveFunctional ω.toPositiveLinearMap a)
        (hV' : ∀ a : A, V.adjoint.comp ((π a).comp V) =
          cpOfPositiveFunctional ω.toPositiveLinearMap a),
        W = V →
        (StinespringRep.mk (X := ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩)
          (hilbert := H) π W hW) =
        (StinespringRep.mk (X := ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩)
          (hilbert := H) π V hV') := by
      rintro H _ _ _ π W V hW hV' rfl; rfl
    exact hEq _ S.compress_eq hV

/-- A purification of an OCP map `φ : A →CP B(K)` is a Hilbert space `H`, a unital
$^*$-homomorphism `π : A →⋆ₐ[ℂ] B(H)`, and `V : K →L[ℂ] H` satisfying `V^* π(a) V = φ(a)`
(Definition 7.15). -/
def IsOCPPurification {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : K →L[ℂ] H) : Prop :=
  ∀ a : A, V.adjoint.comp ((π a).comp V) = φ a

theorem isOCPPurification_iff_isStinespringDilation {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : K →L[ℂ] H) :
    IsOCPPurification φ π V ↔ CStarAlgebra.IsStinespringDilation φ.toLinearMap π V :=
  Iff.rfl

theorem isOCPPurification_iff_isStinespringOf {A : CAlg.{u}}
    {K H : Type (max u v)} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (K →L[ℂ] K)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : K →L[ℂ] H) :
    IsOCPPurification φ π V ↔
      (⟨K, H, π, V⟩ : AnRep.{u, v} A).IsStinespringOf ⟨K, φ⟩ :=
  (isStinespringOf_iff_dilation π V φ).symm

/-- Unitary equivalence of two unital $^*$-representations `(H, π)` and `(I, ρ)` of `A`. -/
def UnitaryEquivReps {A : Type u} [CStarAlgebra A]
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I)) : Prop :=
  ∃ W : H ≃ₗᵢ[ℂ] I, ∀ a : A,
    (W.toLinearIsometry.toContinuousLinearMap).comp (π a) =
      (ρ a).comp W.toLinearIsometry.toContinuousLinearMap

@[simp] theorem unitaryEquivReps_iff {A : Type u} [CStarAlgebra A]
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I)) :
    UnitaryEquivReps π ρ ↔
      ∃ W : H ≃ₗᵢ[ℂ] I, ∀ a : A,
        (W.toLinearIsometry.toContinuousLinearMap).comp (π a) =
          (ρ a).comp W.toLinearIsometry.toContinuousLinearMap :=
  Iff.rfl

theorem unitaryEquivReps_refl {A : Type u} [CStarAlgebra A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    UnitaryEquivReps π π :=
  ⟨LinearIsometryEquiv.refl ℂ H, fun _ ↦ rfl⟩

theorem unitaryEquivReps_symm {A : Type u} [CStarAlgebra A]
    {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (I →L[ℂ] I)}
    (h : UnitaryEquivReps π ρ) :
    UnitaryEquivReps ρ π := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W.symm, fun a ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
  apply W.injective
  have h1 := congrArg (fun f : H →L[ℂ] I ↦ f (W.symm y)) (hW a)
  change W (π a (W.symm y)) = ρ a (W (W.symm y)) at h1
  rw [W.apply_symm_apply] at h1
  change W (W.symm (ρ a y)) = W (π a (W.symm y))
  rw [W.apply_symm_apply]
  exact h1.symm

/-- The Purification Postulate for processes (Postulate 7.17) on a
given $C^*$-algebra `A` and Hilbert space `K`. -/
def PurificationPostulateFor (A : CAlg.{u}) (K : Type (max u v))
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] : Prop :=
  ∀ φ : A →CP (K →L[ℂ] K),
    Nonempty (StinespringRep.{u, v} (A := A) ⟨K, φ⟩) ∧
    ∀ (S₁ S₂ : StinespringRep.{u, v} (A := A) ⟨K, φ⟩),
      UnitaryEquivReps S₁.rep S₂.rep →
      ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
        (∀ a : A,
          (U.toLinearIsometry.toContinuousLinearMap).comp (S₁.rep a) =
            (S₂.rep a).comp U.toLinearIsometry.toContinuousLinearMap) ∧
        (U.toLinearIsometry.toContinuousLinearMap).comp S₁.anchor = S₂.anchor

/-- Finite-dimensional specialization of Postulate 7.17, requiring
existence of a finite-dimensional purification and essential uniqueness among finite-dimensional
purifications (Theorem 7.30, Corollary 7.38). -/
def PurificationPostulateFinDimFor (A : CAlg.{u}) (K : Type (max u v))
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] : Prop :=
  ∀ φ : A →CP (K →L[ℂ] K),
    (∃ S : StinespringRep.{u, v} (A := A) ⟨K, φ⟩, FiniteDimensional ℂ S.hilbert) ∧
    ∀ (S₁ S₂ : StinespringRep.{u, v} (A := A) ⟨K, φ⟩),
      [FiniteDimensional ℂ S₁.hilbert] → [FiniteDimensional ℂ S₂.hilbert] →
      UnitaryEquivReps S₁.rep S₂.rep →
      ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
        (∀ a : A,
          (U.toLinearIsometry.toContinuousLinearMap).comp (S₁.rep a) =
            (S₂.rep a).comp U.toLinearIsometry.toContinuousLinearMap) ∧
        (U.toLinearIsometry.toContinuousLinearMap).comp S₁.anchor = S₂.anchor

/-- The Purification Postulate for states (Postulate 7.17 discussion). -/
def StatePurificationPostulateFor (A : CAlg.{0}) : Prop :=
  ∀ ω : StateObj A,
    Nonempty (StatePurification ω) ∧
    ∀ (P₁ P₂ : StatePurification ω),
      UnitaryEquivReps P₁.rep P₂.rep →
      ∃ U : P₁.hilbert ≃ₗᵢ[ℂ] P₂.hilbert,
        (∀ a : A,
          (U.toLinearIsometry.toContinuousLinearMap).comp (P₁.rep a) =
            (P₂.rep a).comp U.toLinearIsometry.toContinuousLinearMap) ∧
        U P₁.vec = P₂.vec

/-- Finite-dimensional specialization of the Purification Postulate for states. -/
def StatePurificationPostulateFinDimFor (A : CAlg.{0}) : Prop :=
  ∀ ω : StateObj A,
    (∃ P : StatePurification ω, FiniteDimensional ℂ P.hilbert) ∧
    ∀ (P₁ P₂ : StatePurification ω),
      [FiniteDimensional ℂ P₁.hilbert] → [FiniteDimensional ℂ P₂.hilbert] →
      UnitaryEquivReps P₁.rep P₂.rep →
      ∃ U : P₁.hilbert ≃ₗᵢ[ℂ] P₂.hilbert,
        (∀ a : A,
          (U.toLinearIsometry.toContinuousLinearMap).comp (P₁.rep a) =
            (P₂.rep a).comp U.toLinearIsometry.toContinuousLinearMap) ∧
        U P₁.vec = P₂.vec

/-- General existence of purifications for every OCP map on any $C^*$-algebra `A` and Hilbert
space `K` via Stinespring's construction (Postulate 7.17). -/
theorem purificationPostulate_existence (A : CAlg.{u}) (K : Type (max u v))
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) :
    Nonempty (StinespringRep.{u, v} (A := A) ⟨K, φ⟩) :=
  ⟨stineRep A ⟨K, φ⟩⟩

/-- Minimality of Stinespring's construction implies finite dimensionality of `φ.StinespringSpace`
whenever `A` and `K` are finite dimensional (Theorem 7.30,
Corollary 7.38). -/
theorem finiteDimensional_stinespringSpace {A K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ K] (φ : A →CP (K →L[ℂ] K)) :
    FiniteDimensional ℂ φ.StinespringSpace := by
  let D := φ.stinespringDilation
  have hdense : DenseRange D.evalTensor :=
    D.isMinimal_iff_denseRange_evalTensor.mp φ.isMinimal_stinespringDilation
  have _ : FiniteDimensional ℂ (A ⊗[ℂ] K) := inferInstance
  have _ : FiniteDimensional ℂ (LinearMap.range D.evalTensor) :=
    FiniteDimensional.of_surjective D.evalTensor.rangeRestrict
      (LinearMap.surjective_rangeRestrict D.evalTensor)
  have hclosed : IsClosed (LinearMap.range D.evalTensor : Set D.Space) :=
    (LinearMap.range D.evalTensor).isClosed_of_finiteDimensional
  have hsurj : Function.Surjective D.evalTensor := by
    rw [← Set.range_eq_univ]
    have hcoe : (LinearMap.range D.evalTensor : Set D.Space) = Set.range D.evalTensor := rfl
    rw [← hcoe, ← hclosed.closure_eq, hcoe, hdense.closure_range]
  have hfinD : FiniteDimensional ℂ D.Space := FiniteDimensional.of_surjective D.evalTensor hsurj
  exact hfinD

/-- Finite-dimensional existence of purifications whenever `A` and `K` are finite dimensional. -/
theorem purificationPostulateFinDim_existence (A : CAlg.{u}) (K : Type (max u v))
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ K] (φ : A →CP (K →L[ℂ] K)) :
    ∃ S : StinespringRep.{u, v} (A := A) ⟨K, φ⟩, FiniteDimensional ℂ S.hilbert :=
  ⟨stineRep A ⟨K, φ⟩, finiteDimensional_stinespringSpace φ⟩

/-- The purification postulate for processes over `K = ℂ` implies the purification postulate
for states (Postulate 7.17). -/
theorem purificationPostulate_for_states {A : CAlg.{0}}
    (hproc : PurificationPostulateFor A ℂ) :
    StatePurificationPostulateFor A := by
  intro ω
  have h := hproc (cpOfPositiveFunctional ω.toPositiveLinearMap)
  refine ⟨⟨(statePurificationEquivStinespringRep ω).symm h.1.some⟩, fun P₁ P₂ hrep ↦ ?_⟩
  let S₁ : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩ :=
    { hilbert := P₁.hilbert
      rep := P₁.rep
      anchor := pointedRepAnchor P₁.vec
      compress_eq := statePurification_compress_eq P₁ }
  let S₂ : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩ :=
    { hilbert := P₂.hilbert
      rep := P₂.rep
      anchor := pointedRepAnchor P₂.vec
      compress_eq := statePurification_compress_eq P₂ }
  obtain ⟨U, hUrep, hUanc⟩ := h.2 S₁ S₂ hrep
  have hUvec : U P₁.vec = P₂.vec := by
    have h1 := congrArg (fun f : ℂ →L[ℂ] P₂.hilbert ↦ f 1) hUanc
    simpa [S₁, S₂, pointedRepAnchor_apply] using h1
  exact ⟨U, hUrep, hUvec⟩

/-- The finite-dimensional purification postulate for processes over `K = ℂ` implies the
finite-dimensional purification postulate for states (Postulate 7.17). -/
theorem purificationPostulateFinDim_for_states {A : CAlg.{0}}
    (hproc : PurificationPostulateFinDimFor A ℂ) :
    StatePurificationPostulateFinDimFor A := by
  intro ω
  have h := hproc (cpOfPositiveFunctional ω.toPositiveLinearMap)
  obtain ⟨S₀, hfin₀⟩ := h.1
  let P₀ : StatePurification ω :=
    { hilbert := S₀.hilbert
      rep := S₀.rep
      vec := S₀.anchor 1
      norm_vec := anchor_one_norm_eq_one ω S₀
      expect_eq := anchor_one_expect_eq ω S₀ }
  refine ⟨⟨P₀, hfin₀⟩, fun P₁ P₂ hfin₁ hfin₂ hrep ↦ ?_⟩
  let S₁ : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩ :=
    { hilbert := P₁.hilbert
      rep := P₁.rep
      anchor := pointedRepAnchor P₁.vec
      compress_eq := statePurification_compress_eq P₁ }
  let S₂ : StinespringRep.{0, 0} ⟨ℂ, cpOfPositiveFunctional ω.toPositiveLinearMap⟩ :=
    { hilbert := P₂.hilbert
      rep := P₂.rep
      anchor := pointedRepAnchor P₂.vec
      compress_eq := statePurification_compress_eq P₂ }
  obtain ⟨U, hUrep, hUanc⟩ := h.2 S₁ S₂ hrep
  have hUvec : U P₁.vec = P₂.vec := by
    have h1 := congrArg (fun f : ℂ →L[ℂ] P₂.hilbert ↦ f 1) hUanc
    simpa [S₁, S₂, pointedRepAnchor_apply] using h1
  exact ⟨U, hUrep, hUvec⟩

end PurificationDefinitions

section ChiribellaPurification

/-- A partial isometry `B` is extended by `A` on `initialSpace B` iff `A ∘ (B† ∘ B) = B`. -/
theorem comp_adjoint_comp_self_eq_iff_eqOn_initialSpace {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    {B : H →L[ℂ] I} (hB : B.IsPartialIsometry) (A : H →L[ℂ] I) :
    A.comp (B.adjoint.comp B) = B ↔ ∀ x ∈ initialSpace B, A x = B x := by
  constructor
  · intro h x hx
    have hBBx : B.adjoint (B x) = x := hB.adjoint_apply_apply hx
    have hx' := congrArg (fun f : H →L[ℂ] I ↦ f x) h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hBBx] at hx'
    exact hx'
  · intro h
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hmem : (B.adjoint.comp B) x ∈ initialSpace B := by
      change (B.adjoint.comp B) x ∈ B.kerᗮ
      rw [hB.adjoint_comp_self_eq_starProjection]
      exact Submodule.starProjection_apply_mem B.kerᗮ x
    rw [ContinuousLinearMap.comp_apply, h _ hmem, ContinuousLinearMap.comp_apply]
    exact hB.apply_adjoint_apply x

private lemma cstarMatrix_zero_subsingleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin 0) (Fin 0) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    Subsingleton H := by
  have h10 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by
    ext i; exact i.elim0
  have hid : (1 : H →L[ℂ] H) = 0 := by
    rw [← map_one π, h10, map_zero]
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := by
    calc x = (1 : H →L[ℂ] H) x := rfl
      _ = (0 : H →L[ℂ] H) x := congrArg (fun f : H →L[ℂ] H ↦ f x) hid
      _ = 0 := rfl
  have hy : y = 0 := by
    calc y = (1 : H →L[ℂ] H) y := rfl
      _ = (0 : H →L[ℂ] H) y := congrArg (fun f : H →L[ℂ] H ↦ f y) hid
      _ = 0 := rfl
  exact hx.trans hy.symm

private lemma lie_toCLM_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪e x, y⟫_ℂ = ⟪x, e.symm y⟫_ℂ
  rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

private theorem conj_isPartialIsometry {H₁ H₂ T₁ T₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup T₁] [InnerProductSpace ℂ T₁] [CompleteSpace T₁]
    [NormedAddCommGroup T₂] [InnerProductSpace ℂ T₂] [CompleteSpace T₂]
    (R : H₁ ≃ₗᵢ[ℂ] T₁) (S : H₂ ≃ₗᵢ[ℂ] T₂) {L : H₁ →L[ℂ] H₂} (hL : L.IsPartialIsometry) :
    (S.toLinearIsometry.toContinuousLinearMap.comp
      (L.comp R.symm.toLinearIsometry.toContinuousLinearMap)).IsPartialIsometry := by
  let Rclm : H₁ →L[ℂ] T₁ := R.toLinearIsometry.toContinuousLinearMap
  let Rsymm : T₁ →L[ℂ] H₁ := R.symm.toLinearIsometry.toContinuousLinearMap
  let Sclm : H₂ →L[ℂ] T₂ := S.toLinearIsometry.toContinuousLinearMap
  let Ssymm : T₂ →L[ℂ] H₂ := S.symm.toLinearIsometry.toContinuousLinearMap
  have hRR' : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ H₁ := by ext x; simp [Rclm, Rsymm]
  have hSS' : Ssymm.comp Sclm = ContinuousLinearMap.id ℂ H₂ := by ext x; simp [Sclm, Ssymm]
  have hRadj : Rsymm.adjoint = Rclm := lie_toCLM_adjoint R.symm
  have hSadj : Sclm.adjoint = Ssymm := lie_toCLM_adjoint S
  rw [ContinuousLinearMap.isPartialIsometry_iff]
  change (Sclm.comp (L.comp Rsymm)).comp
    ((Sclm.comp (L.comp Rsymm)).adjoint.comp (Sclm.comp (L.comp Rsymm))) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSadj, hRadj]
  calc (Sclm.comp (L.comp Rsymm)).comp
        ((Rclm.comp (L.adjoint.comp Ssymm)).comp (Sclm.comp (L.comp Rsymm)))
      = Sclm.comp (L.comp ((Rsymm.comp Rclm).comp
          (L.adjoint.comp ((Ssymm.comp Sclm).comp (L.comp Rsymm))))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = Sclm.comp ((L.comp (L.adjoint.comp L)).comp Rsymm) := by
          rw [hRR', ContinuousLinearMap.id_comp, hSS', ContinuousLinearMap.id_comp]
          simp only [ContinuousLinearMap.comp_assoc]
    _ = Sclm.comp (L.comp Rsymm) := by rw [hL.comp_adjoint_comp]

private theorem rep_eq_conj_of_iso {H T : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (R : H ≃ₗᵢ[ℂ] T) {π : H →L[ℂ] H} {σ : T →L[ℂ] T}
    (h : (R : H →L[ℂ] T) ∘L π ∘L (R.symm : T →L[ℂ] H) = σ) :
    π = R.symm.toLinearIsometry.toContinuousLinearMap.comp
      (σ.comp R.toLinearIsometry.toContinuousLinearMap) := by
  let Rclm : H →L[ℂ] T := R.toLinearIsometry.toContinuousLinearMap
  let Rsymm : T →L[ℂ] H := R.symm.toLinearIsometry.toContinuousLinearMap
  have hRR' : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ H := by ext x; simp [Rclm, Rsymm]
  have hRA : (R : H →L[ℂ] T) = Rclm := by ext x; rfl
  have hRA' : (R.symm : T →L[ℂ] H) = Rsymm := by ext x; rfl
  rw [← h, hRA, hRA']
  calc π = (Rsymm.comp Rclm).comp (π.comp (Rsymm.comp Rclm)) := by
          rw [hRR', ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    _ = Rsymm.comp ((Rclm ∘L π ∘L Rsymm).comp Rclm) := by
          simp only [ContinuousLinearMap.comp_assoc]

private theorem matrixRep_conj_intertwines {n p q : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (R : H₁ ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)))
    (S : H₂ ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q)))
    (hR : ∀ A, (R : _ →L[ℂ] _) ∘L π₁ A ∘L (R.symm : _ →L[ℂ] _) = matrixTensorLeftRep n p A)
    (hS : ∀ A, (S : _ →L[ℂ] _) ∘L π₂ A ∘L (S.symm : _ →L[ℂ] _) = matrixTensorLeftRep n q A)
    (M : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin q))
    (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    let Uclm : H₁ →L[ℂ] H₂ :=
      S.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M).comp
          R.toLinearIsometry.toContinuousLinearMap)
    Uclm.comp (π₁ A) = (π₂ A).comp Uclm := by
  let Rclm := R.toLinearIsometry.toContinuousLinearMap
  let Rsymm := R.symm.toLinearIsometry.toContinuousLinearMap
  let Sclm := S.toLinearIsometry.toContinuousLinearMap
  let Ssymm := S.symm.toLinearIsometry.toContinuousLinearMap
  have hRR : Rclm.comp Rsymm = ContinuousLinearMap.id ℂ _ := by ext x; simp [Rclm, Rsymm]
  have hSS : Sclm.comp Ssymm = ContinuousLinearMap.id ℂ _ := by ext x; simp [Sclm, Ssymm]
  have hidM_comm :
      (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M).comp (matrixTensorLeftRep n p A) =
        (matrixTensorLeftRep n q A).comp
          (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M) := by
    rw [matrixTensorLeftRep_apply, matrixTensorLeftRep_apply, ← HilbertTensor.mapL_comp,
      ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [rep_eq_conj_of_iso R (hR A), rep_eq_conj_of_iso S (hS A)]
  calc (Ssymm.comp ((HilbertTensor.mapL (.id ℂ _) M).comp Rclm)).comp
        (Rsymm.comp ((matrixTensorLeftRep n p A).comp Rclm))
      = Ssymm.comp ((HilbertTensor.mapL (.id ℂ _) M).comp
          (((Rclm.comp Rsymm).comp (matrixTensorLeftRep n p A)).comp Rclm)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = Ssymm.comp
          (((HilbertTensor.mapL (.id ℂ _) M).comp (matrixTensorLeftRep n p A)).comp Rclm) := by
          rw [hRR, ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
    _ = Ssymm.comp (((matrixTensorLeftRep n q A).comp
          (HilbertTensor.mapL (.id ℂ _) M)).comp Rclm) := by rw [hidM_comm]
    _ = Ssymm.comp ((matrixTensorLeftRep n q A).comp
          ((Sclm.comp Ssymm).comp ((HilbertTensor.mapL (.id ℂ _) M).comp Rclm))) := by
          rw [hSS, ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
    _ = (Ssymm.comp ((matrixTensorLeftRep n q A).comp Sclm)).comp
          (Ssymm.comp ((HilbertTensor.mapL (.id ℂ _) M).comp Rclm)) := by
          simp only [ContinuousLinearMap.comp_assoc]

private theorem matrixTensor_connecting_factor {k n p q : ℕ} (hn : 0 < n)
    {φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))}
    {S₁ S₂ : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩}
    (R : S₁.hilbert ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)))
    (S : S₂.hilbert ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q)))
    (hR : ∀ A, (R : _ →L[ℂ] _) ∘L S₁.rep A ∘L (R.symm : _ →L[ℂ] _) = matrixTensorLeftRep n p A)
    (hS : ∀ A, (S : _ →L[ℂ] _) ∘L S₂.rep A ∘L (S.symm : _ →L[ℂ] _) = matrixTensorLeftRep n q A) :
    ∃ P : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin q),
      P.IsPartialIsometry ∧
      S.toLinearIsometry.toContinuousLinearMap.comp
          ((connectingPartialIsometry S₁ S₂).toCLM.comp
            R.symm.toLinearIsometry.toContinuousLinearMap) =
        HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) P := by
  let Tp := HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))
  let Tq := HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q))
  let L := connectingPartialIsometry S₁ S₂
  let Rclm : S₁.hilbert →L[ℂ] Tp := R.toLinearIsometry.toContinuousLinearMap
  let Rsymm : Tp →L[ℂ] S₁.hilbert := R.symm.toLinearIsometry.toContinuousLinearMap
  let Sclm : S₂.hilbert →L[ℂ] Tq := S.toLinearIsometry.toContinuousLinearMap
  let Ssymm : Tq →L[ℂ] S₂.hilbert := S.symm.toLinearIsometry.toContinuousLinearMap
  let O : Tp →L[ℂ] Tq := Sclm.comp (L.toCLM.comp Rsymm)
  have hO_pi : O.IsPartialIsometry := conj_isPartialIsometry R S L.isPartialIsometry
  have hRR' : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ S₁.hilbert := by ext x; simp [Rclm, Rsymm]
  have hSS' : Ssymm.comp Sclm = ContinuousLinearMap.id ℂ S₂.hilbert := by ext x; simp [Sclm, Ssymm]
  have hLint := (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1
  have hO_int : ∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      O.comp (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ (EuclideanSpace ℂ (Fin p)))) =
        (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ (EuclideanSpace ℂ (Fin q)))).comp O := fun A ↦ by
    rw [← matrixTensorLeftRep_apply, ← matrixTensorLeftRep_apply, ← hR A, ← hS A]
    have hRA : (R : S₁.hilbert →L[ℂ] Tp) = Rclm := by ext x; rfl
    have hRA' : (R.symm : Tp →L[ℂ] S₁.hilbert) = Rsymm := by ext x; rfl
    have hSA : (S : S₂.hilbert →L[ℂ] Tq) = Sclm := by ext x; rfl
    have hSA' : (S.symm : Tq →L[ℂ] S₂.hilbert) = Ssymm := by ext x; rfl
    rw [hRA, hRA', hSA, hSA']
    dsimp only [O]
    calc (Sclm.comp (L.toCLM.comp Rsymm)).comp (Rclm.comp ((S₁.rep A).comp Rsymm))
        = Sclm.comp ((L.toCLM.comp ((Rsymm.comp Rclm).comp (S₁.rep A))).comp Rsymm) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Sclm.comp ((L.toCLM.comp (S₁.rep A)).comp Rsymm) := by
            rw [hRR', ContinuousLinearMap.id_comp]
      _ = Sclm.comp (((S₂.rep A).comp L.toCLM).comp Rsymm) := by rw [hLint A]
      _ = Sclm.comp ((S₂.rep A).comp ((Ssymm.comp Sclm).comp (L.toCLM.comp Rsymm))) := by
            rw [hSS', ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
      _ = (Sclm.comp ((S₂.rep A).comp Ssymm)).comp (Sclm.comp (L.toCLM.comp Rsymm)) := by
            simp only [ContinuousLinearMap.comp_assoc]
  obtain ⟨P, hOP, -⟩ := (intertwiner_matrixTensorLeft_eq hn O).mp hO_int
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0
  exact ⟨P, (isPartialIsometry_hilbertTensor_id_left_iff P).mp (hOP ▸ hO_pi), hOP⟩

private theorem matrixTensor_connecting_le_of_eqOn {n p q : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (R : H₁ ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)))
    (S : H₂ ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q)))
    {L : PartialIsometry H₁ H₂} {P M : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin q)}
    (hP_pi : P.IsPartialIsometry)
    (hO : S.toLinearIsometry.toContinuousLinearMap.comp
        (L.toCLM.comp R.symm.toLinearIsometry.toContinuousLinearMap) =
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) P)
    (hMP : ∀ y ∈ initialSpace P, M y = P y)
    (hU_pi : (S.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M).comp
        R.toLinearIsometry.toContinuousLinearMap)).IsPartialIsometry) :
    L ≤ ⟨S.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M).comp
        R.toLinearIsometry.toContinuousLinearMap), hU_pi⟩ := by
  let Rclm := R.toLinearIsometry.toContinuousLinearMap
  let Rsymm := R.symm.toLinearIsometry.toContinuousLinearMap
  let Sclm := S.toLinearIsometry.toContinuousLinearMap
  let Ssymm := S.symm.toLinearIsometry.toContinuousLinearMap
  let O := HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) P
  let idMclm := HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M
  let Uclm := Ssymm.comp (idMclm.comp Rclm)
  have hRR' : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ H₁ := by ext x; simp [Rclm, Rsymm]
  have hSS' : Ssymm.comp Sclm = ContinuousLinearMap.id ℂ H₂ := by ext x; simp [Sclm, Ssymm]
  have hRadj : Rsymm.adjoint = Rclm := lie_toCLM_adjoint R.symm
  have hSadj : Sclm.adjoint = Ssymm := lie_toCLM_adjoint S
  have hO' : Sclm.comp (L.toCLM.comp Rsymm) = O := hO
  have hMP_comp : M.comp (P.adjoint.comp P) = P :=
    (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace hP_pi M).mpr hMP
  have hL_from_O : L.toCLM = Ssymm.comp (O.comp Rclm) := by
    rw [← hO']
    calc L.toCLM = (Ssymm.comp Sclm).comp (L.toCLM.comp (Rsymm.comp Rclm)) := by
            rw [hSS', hRR', ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      _ = Ssymm.comp ((Sclm.comp (L.toCLM.comp Rsymm)).comp Rclm) := by
            simp only [ContinuousLinearMap.comp_assoc]
  have hOadj : O.adjoint.comp O = Rclm.comp ((L.toCLM.adjoint.comp L.toCLM).comp Rsymm) := by
    rw [← hO', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hSadj, hRadj]
    calc (Rclm.comp (L.toCLM.adjoint.comp Ssymm)).comp (Sclm.comp (L.toCLM.comp Rsymm))
        = Rclm.comp ((L.toCLM.adjoint.comp ((Ssymm.comp Sclm).comp L.toCLM)).comp Rsymm) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Rclm.comp ((L.toCLM.adjoint.comp L.toCLM).comp Rsymm) := by
            rw [hSS', ContinuousLinearMap.id_comp]
  have hidM_O : idMclm.comp (O.adjoint.comp O) = O := by
    dsimp only [O, idMclm]
    rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
      ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp,
      hMP_comp]
  have hLU_comp : Uclm.comp (L.toCLM.adjoint.comp L.toCLM) = L.toCLM := by
    calc Uclm.comp (L.toCLM.adjoint.comp L.toCLM)
        = (Ssymm.comp (idMclm.comp Rclm)).comp
            ((L.toCLM.adjoint.comp L.toCLM).comp (Rsymm.comp Rclm)) := by
            rw [hRR', ContinuousLinearMap.comp_id]
      _ = Ssymm.comp (idMclm.comp
            ((Rclm.comp ((L.toCLM.adjoint.comp L.toCLM).comp Rsymm)).comp Rclm)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Ssymm.comp (idMclm.comp ((O.adjoint.comp O).comp Rclm)) := by
            rw [hOadj]
      _ = Ssymm.comp ((idMclm.comp (O.adjoint.comp O)).comp Rclm) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Ssymm.comp (O.comp Rclm) := by rw [hidM_O]
      _ = L.toCLM := hL_from_O.symm
  exact (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace L.isPartialIsometry Uclm).mp hLU_comp

private theorem chiribellaPurification_essentialUniqueness_pos {k n : ℕ} (hn : 0 < n)
    (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (S₁ S₂ : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩)
    [FiniteDimensional ℂ S₁.hilbert] [FiniteDimensional ℂ S₂.hilbert]
    (hrep : UnitaryEquivReps S₁.rep S₂.rep) :
    ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
      connectingPartialIsometry S₁ S₂ ≤
        ⟨U.toLinearIsometry.toContinuousLinearMap, linearIsometryEquiv_isPartialIsometry U⟩ ∧
      IsConnectingAnRepHom S₁ S₂ U.toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨W₀, _⟩ := hrep
  obtain ⟨p, R, _, hR, _⟩ := finDimStinespringDilation_iso k n hn φ S₁
  obtain ⟨q, S, _, hS, _⟩ := finDimStinespringDilation_iso k n hn φ S₂
  have hpq : p = q :=
    finDimStinespringDilation_dim_eq_of_unitaryEquiv hn ((R.symm.trans W₀).trans S)
  subst hpq
  obtain ⟨P, hP_pi, hO⟩ := matrixTensor_connecting_factor hn R S hR hS
  obtain ⟨M, hMP⟩ := exists_unitary_extends_partialIsometry_finDim
    (I := EuclideanSpace ℂ (Fin p)) (J := EuclideanSpace ℂ (Fin p)) rfl P hP_pi
  let Mclm := M.toLinearIsometry.toContinuousLinearMap
  let idM := HilbertTensor.congrIsometry (.refl ℂ (EuclideanSpace ℂ (Fin n))) M
  let U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert := (R.trans idM).trans S.symm
  let Uclm := U.toLinearIsometry.toContinuousLinearMap
  have hU_eq : Uclm = S.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) Mclm).comp
        R.toLinearIsometry.toContinuousLinearMap) := by
    have h1 := HilbertTensor.toContinuousLinearMap_congrIsometry
      (.refl ℂ (EuclideanSpace ℂ (Fin n))) M
    have h2 : (idM : _ →L[ℂ] _) = idM.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
    have h3 : (M : _ →L[ℂ] _) = Mclm := by ext x; rfl
    have hidM : idM.toLinearIsometry.toContinuousLinearMap =
        HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) Mclm := by
      rw [← h2, ← h3]; simpa [idM] using h1
    rw [← hidM]; ext x; rfl
  have hLU : connectingPartialIsometry S₁ S₂ ≤
      ⟨Uclm, linearIsometryEquiv_isPartialIsometry U⟩ := by
    have hMP' : ∀ y ∈ initialSpace P, Mclm y = P y := fun y hy ↦ hMP y hy
    have hU_pi : Uclm.IsPartialIsometry := linearIsometryEquiv_isPartialIsometry U
    rw [hU_eq] at hU_pi
    have hle := matrixTensor_connecting_le_of_eqOn R S hP_pi hO hMP' hU_pi
    intro x hx
    change Uclm x = (connectingPartialIsometry S₁ S₂).toCLM x
    rw [hU_eq]
    exact hle x hx
  have hUint : ∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      Uclm.comp (S₁.rep A) = (S₂.rep A).comp Uclm := fun A ↦ by
    rw [hU_eq]; exact matrixRep_conj_intertwines R S hR hS Mclm A
  have hConn := (intertwiningOrders_iff S₁ S₂
    ⟨Uclm, linearIsometryEquiv_isPartialIsometry U⟩).mpr
    ⟨hLU, (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1, hUint⟩
  exact ⟨U, hLU, hConn.2⟩

/-- Explicit unitary-extension form of Theorem 7.30: for any matrix
algebra `M_n(ℂ)`, any finite-dimensional `ℂ^k`, and any two finite-dimensional Stinespring
representations `S₁, S₂` with unitarily equivalent representations, there exists a unitary
`U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert` extending `connectingPartialIsometry S₁ S₂` and giving an
anchored-representation isomorphism `(id_K, U) : S₁.toAnRep ⟶ S₂.toAnRep`. -/
theorem chiribellaPurification_connectingIso (k n : ℕ)
    (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (S₁ S₂ : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩)
    [FiniteDimensional ℂ S₁.hilbert] [FiniteDimensional ℂ S₂.hilbert]
    (hrep : UnitaryEquivReps S₁.rep S₂.rep) :
    ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
      connectingPartialIsometry S₁ S₂ ≤
        ⟨U.toLinearIsometry.toContinuousLinearMap, linearIsometryEquiv_isPartialIsometry U⟩ ∧
      IsConnectingAnRepHom S₁ S₂ U.toLinearIsometry.toContinuousLinearMap := by
  by_cases hn : 0 < n
  · exact chiribellaPurification_essentialUniqueness_pos hn φ S₁ S₂ hrep
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have _ : Subsingleton S₁.hilbert := cstarMatrix_zero_subsingleton S₁.rep
    have _ : Subsingleton S₂.hilbert := cstarMatrix_zero_subsingleton S₂.rep
    obtain ⟨U, hU⟩ := hrep
    refine ⟨U, fun x _ ↦ Subsingleton.elim _ _, hU,
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      ContinuousLinearMap.ext fun _ ↦ ?_⟩
    have hx₁ : ∀ z, S₁.anchor.adjoint z = 0 := fun z ↦ ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, Subsingleton.elim (S₁.anchor v) 0,
        inner_zero_left, inner_zero_right]
    have hx₂ : ∀ z, S₂.anchor.adjoint z = 0 := fun z ↦ ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, Subsingleton.elim (S₂.anchor v) 0,
        inner_zero_left, inner_zero_right]
    rw [ContinuousLinearMap.comp_apply, hx₁, hx₂]

private theorem finiteDimensional_stinespringSpace_of
    {A K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hfinA : FiniteDimensional ℂ A) [FiniteDimensional ℂ K] (φ : A →CP (K →L[ℂ] K)) :
    FiniteDimensional ℂ φ.StinespringSpace :=
  finiteDimensional_stinespringSpace φ

/-- Theorem 7.30: the purification postulate for OCP maps
(Postulate 7.17) holds whenever the algebra is a finite-dimensional
matrix algebra `M_n(ℂ)` and all Hilbert spaces are finite dimensional. -/
theorem chiribellaPurification (k n : ℕ) :
    PurificationPostulateFinDimFor
      (CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ)) (EuclideanSpace ℂ (Fin k)) := by
  intro φ
  let fMat : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ)).carrier :=
    { toFun := CStarMatrix.ofMatrix
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfinMat : FiniteDimensional ℂ (CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ)).carrier :=
    FiniteDimensional.of_surjective fMat CStarMatrix.ofMatrix.surjective
  refine ⟨⟨stineRep (CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ)) ⟨EuclideanSpace ℂ (Fin k), φ⟩,
      finiteDimensional_stinespringSpace_of hfinMat φ⟩, fun S₁ S₂ _ _ hrep ↦ ?_⟩
  obtain ⟨U, _, hConn⟩ := chiribellaPurification_connectingIso k n φ S₁ S₂ hrep
  exact ⟨U, hConn.1, hConn.2.1⟩

/-- Remark 7.36 (following Theorem 7.30): the unitary `U` in essential uniqueness
need not be unique. Explicit witness with `k = 1`, `n = 1`, `H = I = ℂ²`, `V = (id, 0)`. -/
theorem chiribellaPurification_not_unique :
    ∃ (φ : CStarMatrix (Fin 1) (Fin 1) ℂ →CP
        (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      (S : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin 1) (Fin 1) ℂ))
        ⟨EuclideanSpace ℂ (Fin 1), φ⟩)
      (_ : FiniteDimensional ℂ S.hilbert)
      (U₁ U₂ : S.hilbert ≃ₗᵢ[ℂ] S.hilbert),
      U₁ ≠ U₂ ∧
      ((∀ A, (U₁.toLinearIsometry.toContinuousLinearMap).comp (S.rep A) =
          (S.rep A).comp U₁.toLinearIsometry.toContinuousLinearMap) ∧
        (U₁.toLinearIsometry.toContinuousLinearMap).comp S.anchor = S.anchor) ∧
      ((∀ A, (U₂.toLinearIsometry.toContinuousLinearMap).comp (S.rep A) =
          (S.rep A).comp U₂.toLinearIsometry.toContinuousLinearMap) ∧
        (U₂.toLinearIsometry.toContinuousLinearMap).comp S.anchor = S.anchor) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let K := EuclideanSpace ℂ (Fin 1)
  let V : K →L[ℂ] H := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · rfl
        · change (0 : ℂ) = 0 + 0; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · rfl
        · change (0 : ℂ) = c * 0; ring }
  let π : CStarMatrix (Fin 1) (Fin 1) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    (scalarEndStarAlgHom 2).comp
      { toFun := fun A ↦ A 0 0
        map_one' := rfl
        map_mul' := fun A B ↦ by
          rw [CStarMatrix.mul_apply, Fin.sum_univ_one]
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl
        map_star' := fun A ↦ by simp [CStarMatrix.star_apply] }
  let φ : CStarMatrix (Fin 1) (Fin 1) ℂ →CP (K →L[ℂ] K) :=
    CStarAlgebra.compressionCP π.toNonUnitalStarAlgHom V
  let S : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin 1) (Fin 1) ℂ)) ⟨K, φ⟩ :=
    { hilbert := H
      rep := π
      anchor := V
      compress_eq := fun _ ↦ rfl }
  let U₁ : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.refl ℂ H
  let flip : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · rfl
        · change -(x.ofLp 1 + y.ofLp 1) = -x.ofLp 1 + -y.ofLp 1; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · rfl
        · change -(c * x.ofLp 1) = c * -x.ofLp 1; ring }
  let U₂ : H ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := flip
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [flip, WithLp.ofLp_toLp] }
      fun y ↦ ⟨flip y, by ext i; fin_cases i <;> simp [flip, WithLp.ofLp_toLp]⟩
  have hne : U₁ ≠ U₂ := fun h ↦ by
    have he := congrArg (fun f : H ≃ₗᵢ[ℂ] H ↦ (f (WithLp.toLp 2 ![0, (1 : ℂ)])).ofLp 1) h
    change ((1 : ℂ)) = -1 at he
    norm_num at he
  refine ⟨φ, S, inferInstance, U₁, U₂, hne, ⟨fun _ ↦ rfl, rfl⟩, ⟨fun A ↦ ?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change U₂ ((A 0 0) • x) = (A 0 0) • U₂ x
    exact map_smul U₂ (A 0 0) x
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    change flip (V z) = V z
    ext i
    fin_cases i <;> simp [V, flip, WithLp.ofLp_toLp]

/-- Remark 7.37 (following Theorem 7.30): dropping unitary equivalence
of `(H, π)` and `(I, ρ)` still yields an intertwining operator `U : S₁.hilbert →L[ℂ] S₂.hilbert`
that is either an isometry or a co-isometry and extends `connectingPartialIsometry S₁ S₂`. -/
theorem chiribellaPurification_isometry_or_coisometry (k n : ℕ)
    (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (S₁ S₂ : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩)
    [FiniteDimensional ℂ S₁.hilbert] [FiniteDimensional ℂ S₂.hilbert] :
    ∃ U : PartialIsometry S₁.hilbert S₂.hilbert,
      (Isometry U.toCLM ∨ IsCoisometry U.toCLM) ∧
      connectingPartialIsometry S₁ S₂ ≤ U ∧
      IsConnectingAnRepHom S₁ S₂ U.toCLM := by
  by_cases hn : 0 < n
  · obtain ⟨p, R, _, hR, _⟩ := finDimStinespringDilation_iso k n hn φ S₁
    obtain ⟨q, S, _, hS, _⟩ := finDimStinespringDilation_iso k n hn φ S₂
    obtain ⟨P, hP_pi, hO⟩ := matrixTensor_connecting_factor hn R S hR hS
    obtain ⟨M, hMiso, hMP⟩ := exists_isometry_or_coisometry_extends_partialIsometry P hP_pi
    let idMclm := HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M
    let Uclm := S.symm.toLinearIsometry.toContinuousLinearMap.comp
      (idMclm.comp R.toLinearIsometry.toContinuousLinearMap)
    have hidM_iso : Isometry idMclm ∨ IsCoisometry idMclm := by
      rcases hMiso with hm | hm
      · refine Or.inl ?_
        rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
        have hm' : M.adjoint.comp M = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin p)) := by
          rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self M).mp hm]; rfl
        dsimp only [idMclm]
        rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
          ContinuousLinearMap.id_comp, hm', HilbertTensor.mapL_id_id]
        rfl
      · refine Or.inr ?_
        rw [isCoisometry_iff, ContinuousLinearMap.isometry_iff_adjoint_comp_self,
          ContinuousLinearMap.adjoint_adjoint]
        have hm' : M.comp M.adjoint = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin q)) := by
          simpa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def] using
            (ContinuousLinearMap.isometry_iff_adjoint_comp_self M.adjoint).mp hm
        dsimp only [idMclm]
        rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
          ContinuousLinearMap.id_comp, hm', HilbertTensor.mapL_id_id]
        rfl
    have hU_iso : Isometry Uclm ∨ IsCoisometry Uclm := by
      rcases hidM_iso with hm | hm
      · exact Or.inl (S.symm.isometry.comp (hm.comp R.isometry))
      · refine Or.inr ?_
        have hUadj : Uclm.adjoint = R.symm.toLinearIsometry.toContinuousLinearMap.comp
            (idMclm.adjoint.comp S.toLinearIsometry.toContinuousLinearMap) := by
          dsimp only [Uclm]
          rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
            lie_toCLM_adjoint S.symm, lie_toCLM_adjoint R]
          simp only [LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]
        rw [isCoisometry_iff, hUadj]
        exact R.symm.isometry.comp (hm.comp S.isometry)
    have hU_pi : Uclm.IsPartialIsometry := by
      rcases hU_iso with h | h
      · exact isometry_isPartialIsometry h
      · exact isCoisometry_isPartialIsometry h
    have hLU := matrixTensor_connecting_le_of_eqOn R S hP_pi hO hMP hU_pi
    have hUint : ∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
        Uclm.comp (S₁.rep A) = (S₂.rep A).comp Uclm :=
      fun A ↦ matrixRep_conj_intertwines R S hR hS M A
    have hConn := (intertwiningOrders_iff S₁ S₂ ⟨Uclm, hU_pi⟩).mpr
      ⟨hLU, (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1, hUint⟩
    exact ⟨⟨Uclm, hU_pi⟩, hU_iso, hLU, hConn.2⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have _ : Subsingleton S₁.hilbert := cstarMatrix_zero_subsingleton S₁.rep
    have _ : Subsingleton S₂.hilbert := cstarMatrix_zero_subsingleton S₂.rep
    let Uclm : S₁.hilbert →L[ℂ] S₂.hilbert := 0
    have hUiso : Isometry Uclm := Isometry.of_dist_eq fun x y ↦ by
      rw [Subsingleton.elim x y]; simp
    refine ⟨⟨Uclm, isometry_isPartialIsometry hUiso⟩, Or.inl hUiso,
      fun x _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      ContinuousLinearMap.ext fun _ ↦ ?_⟩
    have hx₁ : ∀ z, S₁.anchor.adjoint z = 0 := fun z ↦ ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, Subsingleton.elim (S₁.anchor v) 0,
        inner_zero_left, inner_zero_right]
    have hx₂ : ∀ z, S₂.anchor.adjoint z = 0 := fun z ↦ ext_inner_left ℂ fun v ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, Subsingleton.elim (S₂.anchor v) 0,
        inner_zero_left, inner_zero_right]
    rw [ContinuousLinearMap.comp_apply, hx₁, hx₂]

/-- Equal finite-dimensional dilation spaces over `M_n(ℂ)` automatically have unitarily
equivalent representations and admit a unitary connecting isomorphism (Theorem 7.30,
Remark 7.37). -/
theorem chiribellaPurification_unitary_of_finrank_eq (k n : ℕ)
    (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (S₁ S₂ : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩)
    [FiniteDimensional ℂ S₁.hilbert] [FiniteDimensional ℂ S₂.hilbert]
    (hdim : Module.finrank ℂ S₁.hilbert = Module.finrank ℂ S₂.hilbert) :
    UnitaryEquivReps S₁.rep S₂.rep ∧
    ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
      connectingPartialIsometry S₁ S₂ ≤
        ⟨U.toLinearIsometry.toContinuousLinearMap, linearIsometryEquiv_isPartialIsometry U⟩ ∧
      IsConnectingAnRepHom S₁ S₂ U.toLinearIsometry.toContinuousLinearMap := by
  have hrep : UnitaryEquivReps S₁.rep S₂.rep := by
    by_cases hn : 0 < n
    · obtain ⟨p, R, _, hR, _⟩ := finDimStinespringDilation_iso k n hn φ S₁
      obtain ⟨q, S, _, hS, _⟩ := finDimStinespringDilation_iso k n hn φ S₂
      let b₁ := stdOrthonormalBasis ℂ S₁.hilbert
      let b₂ := (stdOrthonormalBasis ℂ S₂.hilbert).reindex (finCongr hdim.symm)
      let E₁₂ : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert := b₁.repr.trans b₂.repr.symm
      have hpq : p = q :=
        finDimStinespringDilation_dim_eq_of_unitaryEquiv hn ((R.symm.trans E₁₂).trans S)
      subst hpq
      let W : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert := R.trans S.symm
      refine ⟨W, fun A ↦ ?_⟩
      have hW_eq : W.toLinearIsometry.toContinuousLinearMap =
          S.symm.toLinearIsometry.toContinuousLinearMap.comp
            ((HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n)))
              (.id ℂ (EuclideanSpace ℂ (Fin p)))).comp
              R.toLinearIsometry.toContinuousLinearMap) := by
        rw [HilbertTensor.mapL_id_id, ContinuousLinearMap.id_comp]; ext x; rfl
      rw [hW_eq]
      exact matrixRep_conj_intertwines R S hR hS (.id ℂ (EuclideanSpace ℂ (Fin p))) A
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have _ : Subsingleton S₁.hilbert := cstarMatrix_zero_subsingleton S₁.rep
      have _ : Subsingleton S₂.hilbert := cstarMatrix_zero_subsingleton S₂.rep
      let W : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert :=
        LinearIsometryEquiv.ofSurjective
          { toLinearMap := (0 : S₁.hilbert →ₗ[ℂ] S₂.hilbert)
            norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
          fun y ↦ ⟨0, Subsingleton.elim _ _⟩
      exact ⟨W, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨hrep, chiribellaPurification_connectingIso k n φ S₁ S₂ hrep⟩

end ChiribellaPurification

end Papers.arxiv_1807_02533
