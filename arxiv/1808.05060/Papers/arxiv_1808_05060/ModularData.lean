module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Papers.arxiv_1808_05060.SimpleClassification
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.PID

/-!
# The `S` and `T` matrices of `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})`

This module proves Theorem 2.1 of arXiv:1808.05060v3 (Gruen and Morrison, *Computing Modular Data
for Pointed Fusion Categories*), following the derivation in Sections 2.3.2 and 2.3.3.

For a conjugacy class `K` of `G` with representative `a` and an irreducible `θ_a`-projective
representation `ρ_a` of the centralizer `C(a)`, write `(K, a, ρ_a)` for the corresponding simple
object, and for every `g ∈ K` fix `a_g` with `a = a_g g a_g⁻¹`. Theorem 2.1 states

* Equation (2.2): `T_{(K, a, ρ_a)} = χ_{ρ_a}(a) / χ_{ρ_a}(e)`;
* Equation (2.3): `S_{(K, a, ρ_a), (L, b, ψ_b)}` is `|G|⁻¹` times the sum over `g ∈ K` and
  `h ∈ L ∩ C(g)` of

  `(θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) θ_b(b_h, g) θ_b(b_h g, b_h⁻¹)`
  `  / (θ_g(a_g⁻¹, a_g) θ_h(b_h⁻¹, b_h)))^* χ^*_{ρ_a}(a_g h a_g⁻¹) χ^*_{ψ_b}(b_h g b_h⁻¹)`.

## Main statements

* `drinfeldCenter_modularData`: Theorem 2.1 for `Z(Vec_G^{ω⁻¹})`, as in the paper.
* `repDouble_modularData`: the same formulas for `Rep(D^ω G)`, where they are computed.
* `categoricalSMatrix_drinfeldCenter_reindex`, `drinfeldSMatrixNorm_reindex`,
  `drinfeldTwistScalar_reindex`, `drinfeldTMatrix_reindex`: Corollary 2.5, the `S` and `T`
  matrices of the two categories agree up to the reordering `repDoubleSimpleClassesEquivDrinfeld`
  of the simple objects.
* `sMatrixNorm_abelian_eq`, `drinfeldSMatrixNorm_abelian_eq`: the simplification of
  Equation (2.3) for abelian `G` in Section 3.2.

## Notation and definitions

* `conjScalar ω g h x` is `θ_{xgx⁻¹}(x, h) θ_{xgx⁻¹}(xh, x⁻¹) / θ_g(x⁻¹, x)`, so that the cocycle
  factor in Equation (2.3) is `conjScalar ω g h a_g * conjScalar ω h g b_h`.
* `twistScalar X`, `tMatrix ω`, `sMatrixNorm ω` are the twist, the diagonal `T`-matrix and the
  normalized `S`-matrix of `Rep(D^ω G)`, indexed by isomorphism classes of simple objects;
  `drinfeldTwistScalar`, `drinfeldTMatrix`, `drinfeldSMatrixNorm` are those of `Z(Vec_G^{ω⁻¹})`.
  The entry `S_{X, Y}` is `|G|⁻¹` times the Hopf link of `X^*` and `Y` (Figure 1 of the paper).

## Outline of the proof

1. The trace of `δ_g h̄` on a module `V` vanishes unless `g` and `h` commute, in which case it is
   the character `χ_{ρ_g}(h)` of the restriction of `V` to `C(g)`
   (`trace_action_basis_eq_zero_of_ne`, `trace_action_basis_eq_projectiveCharacter`).
   Equation (2.10) moves this to the representative `a` of the class of `g`
   (`trace_action_basis_conj`, `conjugate_projectiveCharacter`).
2. The twist is the action of `v⁻¹ = ∑_g δ_g ḡ`; taking traces on an irreducible induced module
   gives Equation (2.2) (`twist_induceFromCentralizer_eq_smul`).
3. The double braiding acts by `∑_{g, k} δ_{kgk⁻¹} k̄ ⊗ δ_k ḡ` (`doubleBraiding_repDouble_hom`),
   so the Hopf link is `∑_{gh = hg} tr(δ_g h̄) tr(δ_h ḡ)` (`hopfLink_repDouble_eq_smul`).
   Dualizing the first strand conjugates the traces (`hopfLink_dual_repDouble_eq_smul`), and
   step 1 turns the sum into Equation (2.3) (`hopfLink_dual_induceFromCentralizer_eq_smul`).
4. Theorem 2.4 transports both formulas to the Drinfeld center.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TensorProduct
open scoped Matrix
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

/-- `χ ρ g` is the projective character `χ_ρ(g) = tr(ρ(g))` of Definition 2.3. -/
local notation "χ" => projectiveCharacter

/-! ### The conjugation scalar of Equation (2.10) -/

section CocycleConjScalar

variable {G : Type*} [Group G] {M : Type*} [CommMonoid M]

/-- For a unitary 3-cocycle `ω`, `conjScalar ω g h x` has modulus `1`. -/
theorem IsUnitaryThreeCocycle.norm_conjScalar {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (g h x : G) :
    ‖(conjScalar ω g h x : ℂ)‖ = 1 := by
  rw [conjScalar_def]
  simp only [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    hω.norm_theta, mul_one, inv_one]

/-- For a unitary 3-cocycle `ω`, `(conjScalar ω g h x)^* = (conjScalar ω g h x)⁻¹`. -/
theorem IsUnitaryThreeCocycle.star_conjScalar {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) (g h x : G) :
    star (conjScalar ω g h x : ℂ) = ((conjScalar ω g h x)⁻¹ : ℂˣ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hω.norm_conjScalar g h x)]
  rfl

/-- For a unitary 3-cocycle `ω` and commuting `g` and `h`,
`(conjScalar ω h g x)^* = conjScalar ω g h x`. -/
theorem IsUnitaryThreeCocycle.star_conjScalar_swap {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) {g h : G} (hcomm : g * h = h * g) (x : G) :
    star (conjScalar ω h g x : ℂ) = (conjScalar ω g h x : ℂ) := by
  rw [hω.star_conjScalar, inv_eq_of_mul_eq_one_left (conjScalar_mul_swap ω hcomm x)]

end CocycleConjScalar

/-! ### Scalars of endomorphisms of simple objects -/

section SimpleScalars

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [HasKernels C]

/-- Every endomorphism of a simple object is a scalar (Schur's lemma). -/
private lemma eq_endScalar_smul_id {X : C} [Simple X] [FiniteDimensional ℂ (X ⟶ X)] (f : X ⟶ X) :
    f = TauCeti.endAlgEquivOfSimple ℂ X (End.of f) • 𝟙 X :=
  (TauCeti.endAlgEquivOfSimple_smul_id (End.of f)).symm

/-- The scalar of the endomorphism `c • 𝟙 X` of a simple object `X` is `c`. -/
theorem endScalar_smul_id (X : C) [Simple X] [FiniteDimensional ℂ (X ⟶ X)] (c : ℂ) :
    TauCeti.endAlgEquivOfSimple ℂ X (End.of (c • 𝟙 X)) = c :=
  (TauCeti.endAlgEquivOfSimple_apply_eq_iff _ c).mpr rfl

omit [HasKernels C] in
/-- A natural endomorphism of the identity functor that acts on `Y` by the scalar `c` acts by `c`
on every object isomorphic to `Y`. -/
private lemma app_eq_smul_id_of_iso {τ : 𝟭 C ⟶ 𝟭 C} {X Y : C} (e : X ≅ Y) {c : ℂ}
    (h : τ.app Y = c • 𝟙 Y) : τ.app X = c • 𝟙 X := by
  have hnat : τ.app X ≫ e.hom = e.hom ≫ τ.app Y := (τ.naturality e.hom).symm
  rw [← cancel_mono e.hom, hnat, h]
  simp

/-- Isomorphic objects have isomorphic right duals. -/
private def rightDualMapIso {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [RightRigidCategory D] {X Y : D} (e : X ≅ Y) : Xᘁ ≅ Yᘁ where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

/-- A sum over a finite type may be restricted to a subtype outside of which the summand
vanishes. -/
private lemma sum_eq_sum_subtype_of_eq_zero {ι : Type*} [Fintype ι] (p : ι → Prop)
    [Fintype {i // p i}] (F : ι → ℂ) (h : ∀ i, ¬ p i → F i = 0) :
    ∑ i, F i = ∑ i : {i // p i}, F i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) F]
  exact (Finset.sum_filter_of_ne fun i _ hi ↦ by_contra fun hp ↦ hi (h i hp)).symm

end SimpleScalars

/-! ### Elements of centralizers -/

section CentralizerHelpers

variable {G : Type} [Group G]

/-- An element `h` commuting with `g`, as an element of the centralizer `C(g)`. -/
def memCentralizerOfComm {g h : G} (hcomm : g * h = h * g) : Centralizer g :=
  ⟨h, Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact hcomm⟩

/-- The underlying group element of `memCentralizerOfComm hcomm`. -/
@[simp]
theorem memCentralizerOfComm_val {g h : G} (hcomm : g * h = h * g) :
    (memCentralizerOfComm hcomm).val = h := by rfl

/-- The element `a` of its own centralizer `C(a)`. -/
def selfCentralizer (a : G) : Centralizer a :=
  memCentralizerOfComm (rfl : a * a = a * a)

/-- The underlying group element of `selfCentralizer a`. -/
@[simp]
theorem selfCentralizer_val (a : G) : (selfCentralizer a).val = a := by rfl

/-- If `a = x g x⁻¹` and `h ∈ C(g)`, then `x h x⁻¹ ∈ C(a)`. With `x = a_g` this is the argument
`a_g h a_g⁻¹` of the character `χ_{ρ_a}` in Equation (2.3). -/
def conjToCentralizer {a g h x : G} (ha : a = x * g * x⁻¹) (hcomm : g * h = h * g) :
    Centralizer a :=
  memCentralizerOfComm (h := x * h * x⁻¹) <| ha ▸ ((Commute.conj_iff x).mpr hcomm).eq

/-- The underlying group element of `conjToCentralizer ha hcomm`. -/
@[simp]
theorem conjToCentralizer_val {a g h x : G} (ha : a = x * g * x⁻¹) (hcomm : g * h = h * g) :
    (conjToCentralizer ha hcomm).val = x * h * x⁻¹ := by rfl

end CentralizerHelpers

section TraceAndModularData

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-! ### Traces of the basis elements `δ_g h̄` (Equation (2.10)) -/

/-- The trace of `δ_g h̄` on a `D^ω G`-module vanishes when `g` and `h` do not commute: `δ_g h̄`
maps `V_{h⁻¹gh}` to `V_g`. -/
theorem trace_action_basis_eq_zero_of_ne (V : RepDouble G ω) {g h : G} (hne : g * h ≠ h * g) :
    LinearMap.trace ℂ V.carrier (V.action (basis g h)) = 0 := by
  have hne' : g ≠ h * g * h⁻¹ := fun heq ↦ hne (eq_mul_inv_iff_mul_eq.mp heq)
  have h₁ : V.action (basis g h) = V.proj g * V.action (basis g h) :=
    LinearMap.ext fun v ↦ (V.proj_action_basis_same g h v).symm
  have h₂ : V.action (basis g h) * V.proj g = 0 :=
    LinearMap.ext fun v ↦ by
      rw [mul_apply_eq_comp, V.action_basis_proj, ite_eq_right hne', LinearMap.zero_apply]
  rw [h₁, LinearMap.trace_mul_comm, h₂, map_zero]

/-- For commuting `g` and `h`, the trace of `δ_g h̄` on a `D^ω G`-module `V` is the character at
`h` of the `θ_g`-projective representation of `C(g)` on `V_g`: `δ_g h̄` maps `V` into `V_g`, where
it acts by `ρ_g(h)`. -/
theorem trace_action_basis_eq_projectiveCharacter (V : RepDouble G ω) {g h : G}
    (hcomm : g * h = h * g) :
    LinearMap.trace ℂ V.carrier (V.action (basis g h)) =
      projectiveCharacter (resToCentralizer V g) (memCentralizerOfComm hcomm) := by
  have hmem : ∀ v, V.action (basis g h) v ∈ LinearMap.range (V.proj g) := fun v ↦
    ⟨_, V.proj_action_basis_same g h v⟩
  rw [projectiveCharacter_def, ← LinearMap.trace_restrict_eq_of_forall_mem _ _ hmem]
  exact congrArg _ (LinearMap.ext fun v ↦ Subtype.ext
    (resToCentralizer_apply_val V g (memCentralizerOfComm hcomm) v).symm)

/-- **Equation (2.10)** for traces on a `D^ω G`-module `V`: if `g` and `h` commute and
`a = x g x⁻¹`, then
`tr(δ_g h̄) = (θ_a(x, h) θ_a(xh, x⁻¹) / θ_g(x⁻¹, x)) tr(δ_a (x h x⁻¹)‾)`.

The proof conjugates `δ_g h̄` by the invertible element `δ_a x̄` and uses cyclicity of the trace. -/
theorem trace_action_basis_conj (V : RepDouble G ω) {y h : G} (hcomm : y * h = h * y) (a_y : G) :
    let a := a_y * y * a_y⁻¹
    LinearMap.trace ℂ V.carrier (V.action (basis y h)) =
      (conjScalar ω y h a_y : ℂ) *
        LinearMap.trace ℂ V.carrier (V.action (basis a (a_y * h * a_y⁻¹))) := by
  intro a
  -- `δ_y h̄ = θ_y(a_y⁻¹, a_y)⁻¹ • δ_y a_y⁻¹‾ · (δ_a a_y‾ · δ_y h̄)`
  have h₁ : basis (ω := ω) y h =
      (((theta ω y a_y⁻¹ a_y)⁻¹ : ℂˣ) : ℂ) •
        (basis y a_y⁻¹ * (basis a a_y * basis y h)) := by
    rw [← mul_assoc, basis_mul_basis, ite_eq_left (by simp [a, mul_assoc]), inv_mul_cancel,
      smul_mul_assoc, basis_mul_basis, ite_eq_left (by group), theta_one_left, Units.val_one,
      one_smul, one_mul, smul_smul]
    simp
  -- `δ_a a_y‾ · δ_y h̄ · δ_y a_y⁻¹‾ = θ_a(a_y, h) θ_a(a_y h, a_y⁻¹) • δ_a (a_y h a_y⁻¹)‾`
  have h₂ : basis (ω := ω) a a_y * basis y h * basis y a_y⁻¹ =
      ((theta ω a a_y h * theta ω a (a_y * h) a_y⁻¹ : ℂˣ) : ℂ) •
        basis a (a_y * h * a_y⁻¹) := by
    have hcond : a = a_y * h * y * (a_y * h)⁻¹ := by
      rw [mul_assoc a_y h y, ← hcomm]; simp [a, mul_assoc]
    rw [basis_mul_basis, ite_eq_left (by simp [a, mul_assoc]), smul_mul_assoc, basis_mul_basis,
      ite_eq_left hcond, smul_smul, Units.val_mul, mul_comm]
  calc LinearMap.trace ℂ V.carrier (V.action (basis y h))
      = ((theta ω y a_y⁻¹ a_y)⁻¹ : ℂˣ) * LinearMap.trace ℂ V.carrier
          (V.action (basis y a_y⁻¹) * V.action (basis a a_y * basis y h)) := by
        conv_lhs => rw [h₁, map_smul, map_smul, map_mul, smul_eq_mul]
    _ = ((theta ω y a_y⁻¹ a_y)⁻¹ : ℂˣ) * LinearMap.trace ℂ V.carrier
          (V.action (basis a a_y * basis y h * basis y a_y⁻¹)) := by
        rw [LinearMap.trace_mul_comm, ← map_mul]
    _ = (conjScalar ω y h a_y : ℂ) *
          LinearMap.trace ℂ V.carrier (V.action (basis a (a_y * h * a_y⁻¹))) := by
        rw [h₂, map_smul, map_smul, smul_eq_mul, ← mul_assoc, conjScalar_def]
        simp only [Units.val_mul, a]
        ring

/-- **Equation (2.10)**: for a `D^ω G`-module `V`, `h ∈ C(y)` and `a = a_y y a_y⁻¹`,
`χ_{ρ_y}(h) = (θ_a(a_y, h) θ_a(a_y h, a_y⁻¹) / θ_y(a_y⁻¹, a_y)) χ_{ρ_a}(a_y h a_y⁻¹)`,
where `ρ_g` denotes the `θ_g`-projective representation of `C(g)` on `V_g`. -/
theorem conjugate_projectiveCharacter (V : RepDouble G ω) (y a_y : G) (h : Centralizer y) :
    let a := a_y * y * a_y⁻¹
    projectiveCharacter (resToCentralizer V y) h =
      (conjScalar ω y h.val a_y : ℂ) *
        projectiveCharacter (resToCentralizer V a)
          (conjToCentralizer (a := a) rfl
            (Subgroup.mem_centralizer_iff.mp h.property y (Set.mem_singleton y))) := by
  intro a
  have hyh : y * h.val = h.val * y :=
    Subgroup.mem_centralizer_iff.mp h.property y (Set.mem_singleton y)
  have h₁ := trace_action_basis_eq_projectiveCharacter V hyh
  have h₂ := trace_action_basis_eq_projectiveCharacter V
    ((Commute.conj_iff a_y).mpr hyh : a * (a_y * h.val * a_y⁻¹) = a_y * h.val * a_y⁻¹ * a)
  exact h₁.symm.trans ((trace_action_basis_conj V hyh a_y).trans (congrArg _ h₂))

/-- On the induced module `Ind ρ`, for `h ∈ C(a)`, the trace of `δ_a h̄` is `χ_ρ(h)`. -/
theorem trace_action_basis_induce_self (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) (h : Centralizer a) :
    LinearMap.trace ℂ (induceFromCentralizer ω a hρ).carrier
        ((induceFromCentralizer ω a hρ).action (basis a h.val)) =
      projectiveCharacter ρ h := by
  have hcomm : a * h.val = h.val * a :=
    Subgroup.mem_centralizer_iff.mp h.property a (Set.mem_singleton a)
  rw [trace_action_basis_eq_projectiveCharacter (induceFromCentralizer ω a hρ) hcomm]
  exact (congrFun (projectiveCharacter_eq_of_equiv (resInduceEquiv ω a hρ)) h).symm

/-- On the induced module `Ind ρ` from `C(a)`, the trace of `δ_g h̄` vanishes when `g` is not
conjugate to `a`: the module is supported on the conjugacy class of `a`. -/
theorem trace_action_basis_induce_eq_zero_of_not_conj (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) {g h : G}
    (hnot : ConjClasses.mk g ≠ ConjClasses.mk a) :
    LinearMap.trace ℂ (induceFromCentralizer ω a hρ).carrier
        ((induceFromCentralizer ω a hρ).action (basis g h)) = 0 := by
  have h0 : (induceFromCentralizer ω a hρ).action (basis g h) = 0 :=
    LinearMap.ext fun f ↦ by
      rw [← (induceFromCentralizer ω a hρ).proj_action_basis_same g h f,
        induceFromCentralizer_proj, dite_eq_right hnot, LinearMap.zero_apply]
  rw [h0, map_zero]

/-- On the induced module `Ind ρ` from `C(a)`, if `g` and `h` commute and `a = a_g g a_g⁻¹`, then
`tr(δ_g h̄) = (θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) / θ_g(a_g⁻¹, a_g)) χ_ρ(a_g h a_g⁻¹)`. -/
theorem trace_action_basis_induce_conj (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    {g h : G} (hcomm : g * h = h * g) (a_g : G) (ha : a = a_g * g * a_g⁻¹) :
    LinearMap.trace ℂ (induceFromCentralizer ω a hρ).carrier
        ((induceFromCentralizer ω a hρ).action (basis g h)) =
      (conjScalar ω g h a_g : ℂ) * projectiveCharacter ρ (conjToCentralizer ha hcomm) := by
  have h1 := trace_action_basis_conj (induceFromCentralizer ω a hρ) hcomm a_g
  dsimp only at h1
  rw [← ha] at h1
  rw [h1, ← conjToCentralizer_val ha hcomm,
    trace_action_basis_induce_self ω a hρ (conjToCentralizer ha hcomm)]

/-! ### The `T`-matrix: Equation (2.2) -/

/-- Hom spaces in `Z(Vec_G^{ω⁻¹})` are finite-dimensional over `ℂ`. -/
private lemma drinfeldCenter_finiteDimensional_hom
    (X Y : DrinfeldCenter G (invThreeCocycle ω)) : FiniteDimensional ℂ (X ⟶ Y) := by
  let ι : (X ⟶ Y) →ₗ[ℂ] (∀ g : G, (X.unrev.fst.deg g →ₗ[ℂ] Y.unrev.fst.deg g)) :=
    { toFun := fun f g ↦ (f.f.app g).hom.hom
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective ι fun f₁ f₂ h ↦ ?_
  apply Center.Hom.ext
  apply PointedGradedVec.hom_ext
  intro g
  apply FGModuleCat.hom_ext
  exact congrFun h g

/-- The twist `T_X` of a simple object of `Rep(D^ω G)`: the scalar by which the ribbon twist
`θ_X` acts. -/
def twistScalar (X : TauCeti.SimpleClasses (RepDouble G ω)) : ℂ :=
  TauCeti.endAlgEquivOfSimple ℂ X.repr
    (End.of ((TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app X.repr))

/-- The twist `T_X` of a simple object of `Z(Vec_G^{ω⁻¹})`: the scalar by which the ribbon
twist `θ_X` acts. -/
def drinfeldTwistScalar (X : TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) : ℂ :=
  letI : FiniteDimensional ℂ (X.repr ⟶ X.repr) :=
    drinfeldCenter_finiteDimensional_hom X.repr X.repr
  TauCeti.endAlgEquivOfSimple ℂ X.repr
    (End.of ((TauCeti.balancedOfBraidedPivotal
      (DrinfeldCenter G (invThreeCocycle ω))).twist.hom.app X.repr))

/-- The `T`-matrix of `Rep(D^ω G)`: the diagonal matrix of twists. -/
def tMatrix (ω : NormalizedThreeCocycle G ℂ)
    [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))] :
    Matrix (TauCeti.SimpleClasses (RepDouble G ω)) (TauCeti.SimpleClasses (RepDouble G ω)) ℂ :=
  Matrix.diagonal twistScalar

/-- The `T`-matrix of `Z(Vec_G^{ω⁻¹})`: the diagonal matrix of twists. -/
def drinfeldTMatrix (ω : NormalizedThreeCocycle G ℂ)
    [DecidableEq (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)))] :
    Matrix (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)))
      (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) ℂ :=
  Matrix.diagonal drinfeldTwistScalar

/-- The trace of `v⁻¹ = ∑_g δ_g ḡ` on the module induced from `(U, ρ)` is `|K| χ_ρ(a)`, where `K`
is the conjugacy class of `a`: the summand `tr(δ_g ḡ)` vanishes for `g ∉ K`, and for `g ∈ K` it
equals `χ_ρ(a)` by Equation (2.10), whose cocycle factor is trivial on the diagonal
(`conjScalar_self`). -/
private lemma trace_ribbonInv_induce (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) :
    LinearMap.trace ℂ (induceFromCentralizer ω a hρ).carrier
        ((induceFromCentralizer ω a hρ).action ribbonInv) =
      (Fintype.card (ConjClassType a) : ℂ) * projectiveCharacter ρ (selfCentralizer a) := by
  have hterm : ∀ g : G,
      LinearMap.trace ℂ (induceFromCentralizer ω a hρ).carrier
          ((induceFromCentralizer ω a hρ).action (basis g g)) =
        if ConjClasses.mk g = ConjClasses.mk a then projectiveCharacter ρ (selfCentralizer a)
        else 0 := by
    intro g
    split_ifs with hg
    · obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg)
      rw [trace_action_basis_induce_conj ω a hρ (rfl : g * g = g * g) x hx.symm, conjScalar_self,
        Units.val_one, one_mul]
      exact congrArg (projectiveCharacter ρ) (Subtype.ext hx)
    · exact trace_action_basis_induce_eq_zero_of_not_conj ω a hρ hg
  rw [TwistedDouble.ribbonInv_def, map_sum, map_sum, Finset.sum_congr rfl fun g _ ↦ hterm g,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype]

/-- **Theorem 2.1, Equation (2.2)**: on the simple module induced from an irreducible
`θ_a`-projective representation `ρ` of `C(a)`, the ribbon twist is the scalar
`χ_ρ(a) / χ_ρ(e)`.

Following Section 2.3.3, the twist is the action of `v⁻¹ = ∑_g δ_g ḡ`. It is a scalar `c` by
Schur's lemma, and comparing traces gives `c |K| χ_ρ(e) = |K| χ_ρ(a)`. -/
theorem twist_induceFromCentralizer_eq_smul (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hirr : TauCeti.IsIrreducibleProjectiveRep ρ) :
    let V := induceFromCentralizer ω a hρ
    (TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app V =
      (projectiveCharacter ρ (selfCentralizer a) / projectiveCharacter ρ 1) • 𝟙 V := by
  intro V
  have : Simple V := (induce_simple_iff_isIrreducible ω a hρ).mpr hirr
  -- The twist is a scalar `c`, so `v⁻¹` acts on `V` by `c`.
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      (TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app V = c • 𝟙 V :=
    ⟨_, eq_endScalar_smul_id (X := V) _⟩
  have hact : V.action ribbonInv = c • LinearMap.id := by
    have h := congrArg RepDouble.Hom.hom (hc.symm.trans (RepDouble.twist_repDouble_eq_ribbonInv V))
    simpa [RepDouble.ribbonInvHom_hom] using h.symm
  -- Comparing traces: `c * dim V = |K| χ_ρ(a)` and `dim V = |K| χ_ρ(e)`.
  have htr : c * (Module.finrank ℂ V.carrier : ℂ) =
      (Fintype.card (ConjClassType a) : ℂ) * projectiveCharacter ρ (selfCentralizer a) := by
    rw [← trace_ribbonInv_induce ω a hρ, hact, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hdim : (Module.finrank ℂ V.carrier : ℂ) =
      (Fintype.card (ConjClassType a) : ℂ) * projectiveCharacter ρ 1 := by
    rw [finrank_induceFromCentralizer ω a hρ, Nat.cast_mul, projectiveCharacter_one hρ]
  have hK : (Fintype.card (ConjClassType a) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩).ne'
  have hχ : projectiveCharacter ρ 1 ≠ 0 := by
    have : Nontrivial U := (TauCeti.isIrreducibleProjectiveRep_iff.mp hirr).left
    rw [projectiveCharacter_one hρ]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  suffices c = projectiveCharacter ρ (selfCentralizer a) / projectiveCharacter ρ 1 by
    rw [hc, this]
  rw [eq_div_iff hχ]
  apply mul_left_cancel₀ hK
  linear_combination htr - c * hdim

/-- **Theorem 2.1, Equation (2.2)** for `Rep(D^ω G)`: the twist of the simple object
`(K, a, ρ)` is `T = χ_ρ(a) / χ_ρ(e)`. -/
theorem twistScalar_induceFromCentralizer_eq (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hirr : TauCeti.IsIrreducibleProjectiveRep ρ) :
    have : Simple (induceFromCentralizer ω a hρ) :=
      (induce_simple_iff_isIrreducible ω a hρ).mpr hirr
    twistScalar (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω a hρ)) =
      projectiveCharacter ρ (selfCentralizer a) / projectiveCharacter ρ 1 := by
  intro hS
  rw [twistScalar, TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  exact app_eq_smul_id_of_iso (TauCeti.SimpleClasses.classOfReprIso _)
    (twist_induceFromCentralizer_eq_smul ω a hρ hirr)

/-- **Theorem 2.1, Equation (2.2)** in `Z(Vec_G^{ω⁻¹})`: on the image under the ribbon equivalence
of Theorem 2.4 of the simple module `(K, a, ρ)`, the twist is the scalar `χ_ρ(a) / χ_ρ(e)`. -/
theorem drinfeldCenter_twist_induce_eq_smul (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hirr : TauCeti.IsIrreducibleProjectiveRep ρ) :
    let V := induceFromCentralizer ω a hρ
    (TauCeti.balancedOfBraidedPivotal
        (DrinfeldCenter G (invThreeCocycle ω))).twist.hom.app (repDoubleToCenter.obj V) =
      (projectiveCharacter ρ (selfCentralizer a) / projectiveCharacter ρ 1) •
        𝟙 (repDoubleToCenter.obj V) := by
  intro V
  rw [← repDoubleToCenter_preserves_twist V, twist_induceFromCentralizer_eq_smul ω a hρ hirr,
    Functor.map_smul]
  exact congrArg ((projectiveCharacter ρ (selfCentralizer a) / projectiveCharacter ρ 1) • ·)
    (repDoubleToCenter.map_id V)

/-! ### The Hopf link in `Rep(D^ω G)` -/

/-- The double braiding in `Rep(D^ω G)` is the action of `R₂₁ R = ∑_{g, k} δ_{kgk⁻¹} k̄ ⊗ δ_k ḡ`:
`(β_{W, V} ∘ β_{V, W})(v ⊗ w) = ∑_{g, k} δ_{kgk⁻¹} k̄ · v ⊗ δ_k ḡ · w`. -/
theorem doubleBraiding_repDouble_hom (V W : RepDouble G ω) :
    ((β_ V W).hom ≫ (β_ W V).hom).hom =
      ∑ g : G, ∑ k : G,
        TensorProduct.map (V.action (basis (k * g * k⁻¹) k)) (W.action (basis k g)) := by
  -- It suffices to compare both sides on `v ⊗ w` with `v ∈ V_a` and `w ∈ W_b`.
  refine RepDouble.eq_of_proj₂ fun a b v w ↦ ?_
  rw [RepDouble.comp_hom, LinearMap.comp_apply, RepDouble.braiding_hom_hom,
    RepDouble.braiding_hom_hom, RepDouble.braidingHomLinear_proj]
  rw [← W.proj_action_basis_same (a * b * a⁻¹) a w, RepDouble.braidingHomLinear_proj,
    W.proj_action_basis_same]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul]
  -- On the right, only the summand `g = a`, `k = a b a⁻¹` is nonzero.
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (a * b * a⁻¹)]
    · rw [V.action_basis_proj_conj (a * b * a⁻¹) a v, W.action_basis_proj_conj a b w]
    · intro k _ hk
      rw [W.action_basis_proj, ite_eq_right hk, TensorProduct.tmul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro g _ hga
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k * g * k⁻¹ ≠ k * a * k⁻¹ := fun h ↦ hga (by simpa using h)
    rw [V.action_basis_proj, ite_eq_right hne, TensorProduct.zero_tmul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Hopf link of two `D^ω G`-modules (Section 2.3.2):
`tr(β_{W, V} ∘ β_{V, W}) = ∑_{g, h : gh = hg} tr_V(δ_g h̄) tr_W(δ_h ḡ)`. -/
theorem hopfLink_repDouble_eq_smul (V W : RepDouble G ω) :
    hopfLink V W =
      (∑ g : G, ∑ h ∈ Finset.univ.filter (fun h : G ↦ g * h = h * g),
        LinearMap.trace ℂ V.carrier (V.action (basis g h)) *
          LinearMap.trace ℂ W.carrier (W.action (basis h g))) • 𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [hopfLink_def, RepDouble.trace_repDouble_eq_smul, doubleBraiding_repDouble_hom]
  congr 1
  -- Unfold `(V ⊗ W).carrier` to `V.carrier ⊗[ℂ] W.carrier`.
  change LinearMap.trace ℂ (V.carrier ⊗[ℂ] W.carrier)
      (∑ g : G, ∑ k : G,
        TensorProduct.map (V.action (basis (k * g * k⁻¹) k)) (W.action (basis k g))) = _
  simp only [map_sum, LinearMap.trace_tensorProduct']
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  -- The summand for `(g, h)` vanishes unless `g` and `h` commute, and then `h g h⁻¹ = g`.
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs with hcomm
  · rw [← hcomm, mul_inv_cancel_right]
  · rw [trace_action_basis_eq_zero_of_ne W (Ne.symm hcomm), mul_zero]

/-- **Equation (2.6)** for traces on a `D^ω G`-module: for commuting `g` and `h` and unitary `ω`,
`tr(δ_g h⁻¹‾) = θ_g(h, h⁻¹) tr(δ_g h̄)^*`. -/
private lemma trace_action_basis_inv (hω : IsUnitaryThreeCocycle ω) (V : RepDouble G ω)
    {g h : G} (hcomm : g * h = h * g) :
    LinearMap.trace ℂ V.carrier (V.action (basis g h⁻¹)) =
      (theta ω g h h⁻¹ : ℂ) * star (LinearMap.trace ℂ V.carrier (V.action (basis g h))) := by
  have hβ : IsUnitaryTwoCocycle (thetaOnCentralizer ω g) :=
    isUnitaryTwoCocycle_iff.mpr ⟨inferInstance, fun x y ↦ by
      rw [thetaOnCentralizer_apply]; exact hω.norm_theta g x.val y.val⟩
  have hinv : memCentralizerOfComm (Commute.inv_right hcomm).eq =
      (memCentralizerOfComm hcomm)⁻¹ := Subtype.ext rfl
  rw [trace_action_basis_eq_projectiveCharacter V (Commute.inv_right hcomm).eq,
    trace_action_basis_eq_projectiveCharacter V hcomm, hinv,
    projectiveCharacter_inv hβ (resToCentralizer_isProjRep V g), thetaOnCentralizer_apply]
  rfl

/-- The contribution of a commuting pair `(g, h)` to the Hopf link of `V^*` and `W`: for unitary
`ω`, `tr_{V^*}(δ_g h̄) tr_W(δ_h ḡ) = tr_V(δ_{g⁻¹} h̄)^* tr_W(δ_h g⁻¹‾)^*`.

The module `V^*` is the dual space with `x` acting by the transpose of `S(x)`, and
`S(δ_g h̄) = (θ_{g⁻¹}(h, h⁻¹) γ_h(g, g⁻¹))⁻¹ δ_{h⁻¹g⁻¹h} h⁻¹‾`. Equation (2.6) on both factors
produces `θ_{g⁻¹}(h, h⁻¹) θ_h(g⁻¹, g)`, which cancels the coefficient of the antipode. -/
private lemma trace_dual_mul_trace (hω : IsUnitaryThreeCocycle ω) (V W : RepDouble G ω)
    {g h : G} (hcomm : g * h = h * g) :
    LinearMap.trace ℂ Vᘁ.carrier (Vᘁ.action (basis g h)) *
        LinearMap.trace ℂ W.carrier (W.action (basis h g)) =
      star (LinearMap.trace ℂ V.carrier (V.action (basis g⁻¹ h))) *
        star (LinearMap.trace ℂ W.carrier (W.action (basis h g⁻¹))) := by
  have hcomm' : g⁻¹ * h = h * g⁻¹ := (Commute.inv_left hcomm).eq
  have hdual : LinearMap.trace ℂ Vᘁ.carrier (Vᘁ.action (basis g h)) =
      (((theta ω g⁻¹ h h⁻¹ * gamma ω h g g⁻¹)⁻¹ : ℂˣ) : ℂ) *
        LinearMap.trace ℂ V.carrier (V.action (basis g⁻¹ h⁻¹)) := by
    -- Unfold the action on the dual module: the transpose of the action of the antipode.
    change LinearMap.trace ℂ (Module.Dual ℂ V.carrier)
        ((V.action (antipode (basis g h))).dualMap) = _
    rw [LinearMap.dualMap_def, LinearMap.trace_transpose', antipode_basis, map_smul, map_smul,
      smul_eq_mul, mul_assoc h⁻¹, hcomm', inv_mul_cancel_left]
  have hV := trace_action_basis_inv hω V hcomm'
  have hW := trace_action_basis_inv hω W hcomm'.symm
  rw [inv_inv] at hW
  have hγ : gamma ω h g g⁻¹ = theta ω h g⁻¹ g := by
    have h₁ := gamma_inv_self_eq_theta_of_comm ω hcomm'
    rw [inv_inv] at h₁
    exact h₁.trans (theta_inv_self_eq_self_inv_of_comm ω hcomm).symm
  rw [hdual, hV, hW, hγ, Units.val_inv_eq_inv_val, Units.val_mul]
  have hne₁ : (theta ω g⁻¹ h h⁻¹ : ℂ) ≠ 0 := Units.ne_zero _
  have hne₂ : (theta ω h g⁻¹ g : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

/-- The Hopf link of `V^*` and `W` (Figure 1 of the paper) for a unitary 3-cocycle:
`tr(β_{W, V^*} ∘ β_{V^*, W}) = ∑_{g, h : gh = hg} tr_V(δ_g h̄)^* tr_W(δ_h ḡ)^*`. -/
theorem hopfLink_dual_repDouble_eq_smul (hω : IsUnitaryThreeCocycle ω) (V W : RepDouble G ω) :
    hopfLink Vᘁ W =
      (∑ g : G, ∑ h ∈ Finset.univ.filter (fun h : G ↦ g * h = h * g),
        star (LinearMap.trace ℂ V.carrier (V.action (basis g h))) *
          star (LinearMap.trace ℂ W.carrier (W.action (basis h g)))) •
        𝟙 (𝟙_ (RepDouble G ω)) := by
  rw [hopfLink_repDouble_eq_smul Vᘁ W]
  congr 1
  -- Reindex the sum on the right by `g ↦ g⁻¹`.
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [Equiv.inv_apply]
  refine Finset.sum_congr (Finset.filter_congr fun h _ ↦ ?_) fun h hh ↦ ?_
  · exact (Commute.inv_left_iff (a := g) (b := h)).symm
  · exact trace_dual_mul_trace hω V W
      ((Commute.inv_left_iff (a := g) (b := h)).mp (Finset.mem_filter.mp hh).right)

/-- For a unitary 3-cocycle, the Hopf link of `V^*` and `W` is the complex conjugate of the Hopf
link of `V` and `W`. -/
theorem hopfLink_dual_eq_star_hopfLink (hω : IsUnitaryThreeCocycle ω) (V W : RepDouble G ω) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink Vᘁ W)) =
      star (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink V W))) := by
  rw [hopfLink_dual_repDouble_eq_smul hω V W, hopfLink_repDouble_eq_smul V W, endScalar_smul_id,
    endScalar_smul_id]
  simp [star_sum, star_mul']

/-! ### The `S`-matrix: Equation (2.3) -/

/-- The normalized `S`-matrix of `Rep(D^ω G)`, as in Theorem 2.1: `S_{X, Y}` is `|G|⁻¹` times the
Hopf link of `X^*` and `Y` (Figure 1 of the paper). -/
def sMatrixNorm (ω : NormalizedThreeCocycle G ℂ) :
    Matrix (TauCeti.SimpleClasses (RepDouble G ω)) (TauCeti.SimpleClasses (RepDouble G ω)) ℂ :=
  Matrix.of fun X Y ↦
    (Fintype.card G : ℂ)⁻¹ *
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink X.reprᘁ Y.repr))

/-- The entry `S_{X, Y}` of `sMatrixNorm ω`. -/
theorem sMatrixNorm_apply (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω X Y =
      (Fintype.card G : ℂ)⁻¹ *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink X.reprᘁ Y.repr)) := by
  unfold sMatrixNorm; rfl

/-- The normalized `S`-matrix of `Z(Vec_G^{ω⁻¹})`, as in Theorem 2.1: `S_{X, Y}` is `|G|⁻¹` times
the Hopf link of `X^*` and `Y` (Figure 1 of the paper). -/
def drinfeldSMatrixNorm (ω : NormalizedThreeCocycle G ℂ) :
    Matrix (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)))
      (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) ℂ :=
  letI : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
    simple_unit_drinfeldCenter (G := G) (ω := ω)
  Matrix.of fun X Y ↦
    (Fintype.card G : ℂ)⁻¹ *
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (DrinfeldCenter G (invThreeCocycle ω)))
        (End.of (hopfLink X.reprᘁ Y.repr))

/-- The entry `S_{X, Y}` of `drinfeldSMatrixNorm ω`. -/
theorem drinfeldSMatrixNorm_apply
    (X Y : TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :
    haveI : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
      simple_unit_drinfeldCenter (G := G) (ω := ω)
    drinfeldSMatrixNorm ω X Y =
      (Fintype.card G : ℂ)⁻¹ *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (DrinfeldCenter G (invThreeCocycle ω)))
          (End.of (hopfLink X.reprᘁ Y.repr)) := by
  unfold drinfeldSMatrixNorm; rfl

/-- For a unitary 3-cocycle, the normalized `S`-matrix is `|G|⁻¹` times the complex conjugate of
the categorical `S`-matrix (whose entries are the Hopf links of `X` and `Y`). -/
theorem sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix (hω : IsUnitaryThreeCocycle ω)
    (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    sMatrixNorm ω X Y =
      (Fintype.card G : ℂ)⁻¹ * star (categoricalSMatrix ℂ (RepDouble G ω) X Y) := by
  rw [sMatrixNorm_apply, categoricalSMatrix_apply, hopfLink_dual_eq_star_hopfLink hω]

/-- The normalized `S`-matrix is symmetric. -/
theorem sMatrixNorm_transpose (hω : IsUnitaryThreeCocycle ω) :
    (sMatrixNorm ω)ᵀ = sMatrixNorm ω := by
  ext X Y
  simp only [Matrix.transpose_apply,
    sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix hω, categoricalSMatrix_apply,
    hopfLink_symm]

/-- **Theorem 2.1, Equation (2.3)**, as a formula for the Hopf link: let `V` and `W` be the
modules induced from projective representations `ρ` of `C(a)` and `ψ` of `C(b)`, and choose
`a_g` with `a = a_g g a_g⁻¹` for `g` in the class `K` of `a` and `b_h` with `b = b_h h b_h⁻¹` for
`h` in the class `L` of `b`. Then the Hopf link of `V^*` and `W` is the sum over `g ∈ K` and
`h ∈ L ∩ C(g)` of

`(θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) θ_b(b_h, g) θ_b(b_h g, b_h⁻¹)`
`  / (θ_g(a_g⁻¹, a_g) θ_h(b_h⁻¹, b_h)))^* χ^*_ρ(a_g h a_g⁻¹) χ^*_ψ(b_h g b_h⁻¹)`.

By `hopfLink_dual_repDouble_eq_smul` the Hopf link is `∑_{gh = hg} tr_V(δ_g h̄)^* tr_W(δ_h ḡ)^*`.
The traces vanish unless `g ∈ K` and `h ∈ L`, and are then given by Equation (2.10). -/
theorem hopfLink_dual_induceFromCentralizer_eq_smul (hω : IsUnitaryThreeCocycle ω)
    (a b : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ψ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hψ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ψ)
    (a_ : ConjClassType a → G) (ha_ : ∀ g : ConjClassType a, a = a_ g * g.val * (a_ g)⁻¹)
    (b_ : ConjClassType b → G) (hb_ : ∀ h : ConjClassType b, b = b_ h * h.val * (b_ h)⁻¹) :
    let V := induceFromCentralizer ω a hρ
    let W := induceFromCentralizer ω b hψ
    hopfLink Vᘁ W =
      (∑ g : ConjClassType a,
        ∑ h : { h : ConjClassType b // g.val * h.val = h.val * g.val },
          star ((conjScalar ω g.val h.val.val (a_ g) *
              conjScalar ω h.val.val g.val (b_ h.val) : ℂˣ) : ℂ) *
            star (χ ρ (conjToCentralizer (ha_ g) h.property)) *
            star (χ ψ (conjToCentralizer (hb_ h.val) h.property.symm))) •
        𝟙 (𝟙_ (RepDouble G ω)) := by
  intro V W
  rw [hopfLink_dual_repDouble_eq_smul hω V W]
  congr 1
  -- Restrict the sum over `g` to the class of `a`.
  rw [sum_eq_sum_subtype_of_eq_zero (fun g ↦ ConjClasses.mk g = ConjClasses.mk a) _
    fun g hg ↦ Finset.sum_eq_zero fun h _ ↦ by
      rw [trace_action_basis_induce_eq_zero_of_not_conj ω a hρ hg, star_zero, zero_mul]]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  -- Restrict the sum over `h` to the class of `b`.
  rw [Finset.sum_filter, sum_eq_sum_subtype_of_eq_zero
    (fun h ↦ ConjClasses.mk h = ConjClasses.mk b) _ fun h hh ↦ by
      rw [trace_action_basis_induce_eq_zero_of_not_conj ω b hψ hh, star_zero, mul_zero, ite_self],
    ← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter _)
      (p := fun h : ConjClassType b ↦ g.val * h.val = h.val * g.val) (by simp)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  -- Evaluate the two traces by Equation (2.10).
  rw [trace_action_basis_induce_conj ω a hρ h.property (a_ g) (ha_ g),
    trace_action_basis_induce_conj ω b hψ h.property.symm (b_ h.val) (hb_ h.val)]
  simp only [Units.val_mul, star_mul']
  ring

/-- If `X` and `Y` are the classes of simple objects `V` and `W` and the Hopf link of `V^*` and
`W` is the scalar `c`, then `S_{X, Y} = |G|⁻¹ c`. -/
private lemma sMatrixNorm_eq_of_iso {X Y : TauCeti.SimpleClasses (RepDouble G ω)}
    {V W : RepDouble G ω} (eX : X.repr ≅ V) (eY : Y.repr ≅ W) {c : ℂ}
    (h : hopfLink Vᘁ W = c • 𝟙 (𝟙_ (RepDouble G ω))) :
    sMatrixNorm ω X Y = (Fintype.card G : ℂ)⁻¹ * c := by
  rw [sMatrixNorm_apply, hopfLink_eq_of_iso (rightDualMapIso eX) eY, h, endScalar_smul_id]

/-- **Theorem 2.1, Equation (2.3)** for `Rep(D^ω G)`: for the simple objects `(K, a, ρ)` and
`(L, b, ψ)` and any choice of `a_g` with `a = a_g g a_g⁻¹` (`g ∈ K`) and `b_h` with
`b = b_h h b_h⁻¹` (`h ∈ L`), the entry `S_{(K, a, ρ), (L, b, ψ)}` is `|G|⁻¹` times the sum over
`g ∈ K` and `h ∈ L ∩ C(g)` of

`(θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) θ_b(b_h, g) θ_b(b_h g, b_h⁻¹)`
`  / (θ_g(a_g⁻¹, a_g) θ_h(b_h⁻¹, b_h)))^* χ^*_ρ(a_g h a_g⁻¹) χ^*_ψ(b_h g b_h⁻¹)`. -/
theorem sMatrixNorm_induceFromCentralizer_eq (hω : IsUnitaryThreeCocycle ω)
    (a b : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ψ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hψ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ψ)
    (hirrρ : TauCeti.IsIrreducibleProjectiveRep ρ)
    (hirrψ : TauCeti.IsIrreducibleProjectiveRep ψ)
    (a_ : ConjClassType a → G) (ha_ : ∀ g : ConjClassType a, a = a_ g * g.val * (a_ g)⁻¹)
    (b_ : ConjClassType b → G) (hb_ : ∀ h : ConjClassType b, b = b_ h * h.val * (b_ h)⁻¹) :
    have : Simple (induceFromCentralizer ω a hρ) :=
      (induce_simple_iff_isIrreducible ω a hρ).mpr hirrρ
    have : Simple (induceFromCentralizer ω b hψ) :=
      (induce_simple_iff_isIrreducible ω b hψ).mpr hirrψ
    sMatrixNorm ω
        (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω a hρ))
        (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω b hψ)) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : ConjClassType a,
          ∑ h : { h : ConjClassType b // g.val * h.val = h.val * g.val },
            star ((conjScalar ω g.val h.val.val (a_ g) *
                conjScalar ω h.val.val g.val (b_ h.val) : ℂˣ) : ℂ) *
              star (χ ρ (conjToCentralizer (ha_ g) h.property)) *
              star (χ ψ (conjToCentralizer (hb_ h.val) h.property.symm)) := by
  intro hS₁ hS₂
  exact sMatrixNorm_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso _)
    (TauCeti.SimpleClasses.classOfReprIso _)
    (hopfLink_dual_induceFromCentralizer_eq_smul hω a b hρ hψ a_ ha_ b_ hb_)

/-- **Theorem 2.1, Equation (2.3)** in `Z(Vec_G^{ω⁻¹})`, as a formula for the Hopf link: the Hopf
link of the images under the ribbon equivalence of Theorem 2.4 of `V^*` and `W`, for `V` and `W`
as in `hopfLink_dual_induceFromCentralizer_eq_smul`, is given by the same sum. -/
theorem drinfeldCenter_hopfLink_dual_induce_eq_smul (hω : IsUnitaryThreeCocycle ω)
    (a b : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ψ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hψ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ψ)
    (a_ : ConjClassType a → G) (ha_ : ∀ g : ConjClassType a, a = a_ g * g.val * (a_ g)⁻¹)
    (b_ : ConjClassType b → G) (hb_ : ∀ h : ConjClassType b, b = b_ h * h.val * (b_ h)⁻¹) :
    let V := induceFromCentralizer ω a hρ
    let W := induceFromCentralizer ω b hψ
    hopfLink (repDoubleToCenter.obj V)ᘁ (repDoubleToCenter.obj W) =
      (∑ g : ConjClassType a,
        ∑ h : { h : ConjClassType b // g.val * h.val = h.val * g.val },
          star ((conjScalar ω g.val h.val.val (a_ g) *
              conjScalar ω h.val.val g.val (b_ h.val) : ℂˣ) : ℂ) *
            star (χ ρ (conjToCentralizer (ha_ g) h.property)) *
            star (χ ψ (conjToCentralizer (hb_ h.val) h.property.symm))) •
        𝟙 (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) := by
  intro V W
  have hdual : hopfLink (repDoubleToCenter.obj V)ᘁ (repDoubleToCenter.obj W) =
      hopfLink (repDoubleToCenter.obj Vᘁ) (repDoubleToCenter.obj W) :=
    hopfLink_eq_of_iso (repDoubleToCenter.mapRightDualIso V).symm (Iso.refl _)
  rw [hdual, repDoubleToCenter_preserves_hopfLink Vᘁ W,
    hopfLink_dual_induceFromCentralizer_eq_smul hω a b hρ hψ a_ ha_ b_ hb_,
    Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η]

/-! ### Corollary 2.5: the two categories have the same modular data -/

/-- The bijection between the simple objects of `Rep(D^ω G)` and of `Z(Vec_G^{ω⁻¹})` induced by
the equivalence of Theorem 2.4. This is the reordering of simple objects in Corollary 2.5. -/
def repDoubleSimpleClassesEquivDrinfeld (ω : NormalizedThreeCocycle G ℂ) :
    TauCeti.SimpleClasses (RepDouble G ω) ≃
      TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)) :=
  TauCeti.SimpleClasses.equiv (repDoubleEquivCenter (G := G) (ω := ω))

/-- The representative of the simple class of `Z(Vec_G^{ω⁻¹})` corresponding to `X` is isomorphic
to the image of the representative of `X` under `repDoubleToCenter`. -/
private def reprEquivIso (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    (repDoubleSimpleClassesEquivDrinfeld ω X).repr ≅ repDoubleToCenter.obj X.repr :=
  TauCeti.SimpleClasses.equivApplyReprIso (repDoubleEquivCenter (G := G) (ω := ω)) X ≪≫
    (repDoubleEquivCenterFunctorIso (G := G) (ω := ω)).app X.repr

/-- The equivalence of Theorem 2.4 preserves the scalar of the Hopf link. -/
private lemma repDoubleToCenter_scalar_hopfLink (V W : RepDouble G ω) :
    have : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
      simple_unit_drinfeldCenter (G := G) (ω := ω)
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (DrinfeldCenter G (invThreeCocycle ω)))
        (End.of (hopfLink (repDoubleToCenter.obj V) (repDoubleToCenter.obj W))) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (RepDouble G ω)) (End.of (hopfLink V W)) := by
  intro _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, hopfLink V W = c • 𝟙 (𝟙_ (RepDouble G ω)) :=
    ⟨_, eq_endScalar_smul_id _⟩
  rw [repDoubleToCenter_preserves_hopfLink V W, hc, endScalar_smul_id, Functor.map_smul,
    repDoubleToCenter.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]
  exact endScalar_smul_id _ c

/-- **Corollary 2.5** for the `S`-matrix: the categorical `S`-matrix of `Z(Vec_G^{ω⁻¹})`, with its
simple objects reordered along `repDoubleSimpleClassesEquivDrinfeld ω`, is the categorical
`S`-matrix of `Rep(D^ω G)`. -/
theorem categoricalSMatrix_drinfeldCenter_reindex :
    let _ : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
      simple_unit_drinfeldCenter (G := G) (ω := ω)
    Matrix.reindex (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (categoricalSMatrix ℂ (DrinfeldCenter G (invThreeCocycle ω))) =
    categoricalSMatrix ℂ (RepDouble G ω) := by
  have : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
    simple_unit_drinfeldCenter (G := G) (ω := ω)
  ext X Y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    categoricalSMatrix_apply]
  rw [hopfLink_eq_of_iso (reprEquivIso X) (reprEquivIso Y)]
  exact repDoubleToCenter_scalar_hopfLink X.repr Y.repr

/-- **Corollary 2.5** for the normalized `S`-matrix: `drinfeldSMatrixNorm ω`, with the simple
objects reordered along `repDoubleSimpleClassesEquivDrinfeld ω`, is `sMatrixNorm ω`. -/
theorem drinfeldSMatrixNorm_reindex :
    Matrix.reindex (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (drinfeldSMatrixNorm ω) = sMatrixNorm ω := by
  have : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
    simple_unit_drinfeldCenter (G := G) (ω := ω)
  ext X Y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    drinfeldSMatrixNorm_apply, sMatrixNorm_apply]
  congr 1
  rw [hopfLink_eq_of_iso (rightDualMapIso (reprEquivIso X)) (reprEquivIso Y),
    hopfLink_eq_of_iso (repDoubleToCenter.mapRightDualIso X.repr).symm (Iso.refl _)]
  exact repDoubleToCenter_scalar_hopfLink X.reprᘁ Y.repr

/-- Entrywise form of `drinfeldSMatrixNorm_reindex`. -/
private lemma drinfeldSMatrixNorm_equiv_apply (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    drinfeldSMatrixNorm ω (repDoubleSimpleClassesEquivDrinfeld ω X)
      (repDoubleSimpleClassesEquivDrinfeld ω Y) = sMatrixNorm ω X Y := by
  rw [← drinfeldSMatrixNorm_reindex (G := G) (ω := ω)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]

/-- **Corollary 2.5** for the twists: the simple object of `Z(Vec_G^{ω⁻¹})` corresponding to `X`
has the same twist as `X`. -/
theorem drinfeldTwistScalar_reindex (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    drinfeldTwistScalar (repDoubleSimpleClassesEquivDrinfeld ω X) = twistScalar X := by
  have := drinfeldCenter_finiteDimensional_hom (repDoubleSimpleClassesEquivDrinfeld ω X).repr
    (repDoubleSimpleClassesEquivDrinfeld ω X).repr
  have htw : (TauCeti.BalancedCategory.twist (C := RepDouble G ω)).hom.app X.repr =
      twistScalar X • 𝟙 X.repr := eq_endScalar_smul_id (X := X.repr) _
  rw [drinfeldTwistScalar, TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  refine app_eq_smul_id_of_iso (reprEquivIso X) ?_
  rw [← repDoubleToCenter_preserves_twist X.repr, htw, Functor.map_smul]
  exact congrArg (twistScalar X • ·) (repDoubleToCenter.map_id X.repr)

/-- **Corollary 2.5** for the `T`-matrix: the `T`-matrix of `Z(Vec_G^{ω⁻¹})`, with the simple
objects reordered along `repDoubleSimpleClassesEquivDrinfeld ω`, is the `T`-matrix of
`Rep(D^ω G)`. -/
theorem drinfeldTMatrix_reindex
    [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    [DecidableEq (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)))] :
    Matrix.reindex (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (repDoubleSimpleClassesEquivDrinfeld ω).symm
      (drinfeldTMatrix ω) = tMatrix ω := by
  ext X Y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    drinfeldTMatrix, tMatrix, Matrix.diagonal_apply, drinfeldTwistScalar_reindex,
    (repDoubleSimpleClassesEquivDrinfeld ω).apply_eq_iff_eq]

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1 for `Rep(D^ω G)`.** Let `ω` be a unitary 3-cocycle on a finite group `G`.
The simple objects of `Rep(D^ω G)` correspond (`simpleClassesEquivIrreps`) to triples
`(K, a, ρ)` with `K` a conjugacy class of `G` with representative `a = K.out` and `ρ` an
irreducible `θ_a`-projective representation of `C(a)`. For each `g ∈ K` let `a_g` satisfy
`a = a_g g a_g⁻¹`, and similarly `b_h` for a second triple `(L, b, ψ)`. Then

* Equation (2.2): `T_{(K, a, ρ)} = χ_ρ(a) / χ_ρ(e)`;
* Equation (2.3): `S_{(K, a, ρ), (L, b, ψ)}` is `|G|⁻¹` times the sum over `g ∈ K` and
  `h ∈ L ∩ C(g)` of

  `(θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) θ_b(b_h, g) θ_b(b_h g, b_h⁻¹)`
  `  / (θ_g(a_g⁻¹, a_g) θ_h(b_h⁻¹, b_h)))^* χ^*_ρ(a_g h a_g⁻¹) χ^*_ψ(b_h g b_h⁻¹)`.

In the statement, `a_ g` is `a_g`, `conjScalar ω g h (a_ g) * conjScalar ω h g (b_ h)` is the
quotient of values of `θ`, and `conjToCentralizer (ha_ g) _` is `a_g h a_g⁻¹` as an element of
`C(a)`. The paper states the theorem for `Z(Vec_G^{ω⁻¹})`; see `drinfeldCenter_modularData`. -/
theorem repDouble_modularData (hω : IsUnitaryThreeCocycle ω)
    (K L : ConjClasses G) (ρ : IrrepData ω K.out) (ψ : IrrepData ω L.out)
    (a_ : ConjClassType K.out → G)
    (ha_ : ∀ g : ConjClassType K.out, K.out = a_ g * g.val * (a_ g)⁻¹)
    (b_ : ConjClassType L.out → G)
    (hb_ : ∀ h : ConjClassType L.out, L.out = b_ h * h.val * (b_ h)⁻¹) :
    let X := (simpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ ρ⟩
    let Y := (simpleClassesEquivIrreps ω).symm ⟨L, Quotient.mk _ ψ⟩
    twistScalar X = χ ρ.rep (selfCentralizer K.out) / χ ρ.rep 1 ∧
    sMatrixNorm ω X Y =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : ConjClassType K.out,
          ∑ h : { h : ConjClassType L.out // g.val * h.val = h.val * g.val },
            star ((conjScalar ω g.val h.val.val (a_ g) *
                conjScalar ω h.val.val g.val (b_ h.val) : ℂˣ) : ℂ) *
              star (χ ρ.rep (conjToCentralizer (ha_ g) h.property)) *
              star (χ ψ.rep (conjToCentralizer (hb_ h.val) h.property.symm)) := by
  have : Simple (induceFromCentralizer ω K.out ρ.isProjRep) :=
    (induce_simple_iff_isIrreducible ω K.out ρ.isProjRep).mpr ρ.isIrreducible
  have : Simple (induceFromCentralizer ω L.out ψ.isProjRep) :=
    (induce_simple_iff_isIrreducible ω L.out ψ.isProjRep).mpr ψ.isIrreducible
  dsimp only
  rw [simpleClassesEquivIrreps_symm_mk ω K ρ, simpleClassesEquivIrreps_symm_mk ω L ψ]
  exact ⟨twistScalar_induceFromCentralizer_eq ω K.out ρ.isProjRep ρ.isIrreducible,
    sMatrixNorm_induceFromCentralizer_eq hω K.out L.out ρ.isProjRep ψ.isProjRep
      ρ.isIrreducible ψ.isIrreducible a_ ha_ b_ hb_⟩

/-- **Theorem 2.1.** Let `ω` be a unitary 3-cocycle on a finite group `G`. The simple objects of
`Z(Vec_G^{ω⁻¹})` correspond (`drinfeldSimpleClassesEquivIrreps`) to triples `(K, a, ρ)` with `K`
a conjugacy class of `G` with representative `a = K.out` and `ρ` an irreducible `θ_a`-projective
representation of `C(a)`. For each `g ∈ K` let `a_g` satisfy `a = a_g g a_g⁻¹`, and similarly
`b_h` for a second triple `(L, b, ψ)`. Then the entries of the `T` and `S` matrices of
`Z(Vec_G^{ω⁻¹})` are

* Equation (2.2): `T_{(K, a, ρ)} = χ_ρ(a) / χ_ρ(e)` (the `T`-matrix `drinfeldTMatrix` is diagonal
  by definition);
* Equation (2.3): `S_{(K, a, ρ), (L, b, ψ)}` is `|G|⁻¹` times the sum over `g ∈ K` and
  `h ∈ L ∩ C(g)` of

  `(θ_a(a_g, h) θ_a(a_g h, a_g⁻¹) θ_b(b_h, g) θ_b(b_h g, b_h⁻¹)`
  `  / (θ_g(a_g⁻¹, a_g) θ_h(b_h⁻¹, b_h)))^* χ^*_ρ(a_g h a_g⁻¹) χ^*_ψ(b_h g b_h⁻¹)`.

In the statement, `a_ g` is `a_g`, `conjScalar ω g h (a_ g) * conjScalar ω h g (b_ h)` is the
quotient of values of `θ`, and `conjToCentralizer (ha_ g) _` is `a_g h a_g⁻¹` as an element of
`C(a)`. The proof transports `repDouble_modularData` along the ribbon equivalence of
Theorem 2.4, using Corollary 2.5. -/
theorem drinfeldCenter_modularData (hω : IsUnitaryThreeCocycle ω)
    (K L : ConjClasses G) (ρ : IrrepData ω K.out) (ψ : IrrepData ω L.out)
    (a_ : ConjClassType K.out → G)
    (ha_ : ∀ g : ConjClassType K.out, K.out = a_ g * g.val * (a_ g)⁻¹)
    (b_ : ConjClassType L.out → G)
    (hb_ : ∀ h : ConjClassType L.out, L.out = b_ h * h.val * (b_ h)⁻¹) :
    let X := (drinfeldSimpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ ρ⟩
    let Y := (drinfeldSimpleClassesEquivIrreps ω).symm ⟨L, Quotient.mk _ ψ⟩
    drinfeldTwistScalar X = χ ρ.rep (selfCentralizer K.out) / χ ρ.rep 1 ∧
    drinfeldSMatrixNorm ω X Y =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : ConjClassType K.out,
          ∑ h : { h : ConjClassType L.out // g.val * h.val = h.val * g.val },
            star ((conjScalar ω g.val h.val.val (a_ g) *
                conjScalar ω h.val.val g.val (b_ h.val) : ℂˣ) : ℂ) *
              star (χ ρ.rep (conjToCentralizer (ha_ g) h.property)) *
              star (χ ψ.rep (conjToCentralizer (hb_ h.val) h.property.symm)) := by
  have hX : (drinfeldSimpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ ρ⟩ =
      repDoubleSimpleClassesEquivDrinfeld ω
        ((simpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ ρ⟩) :=
    drinfeldSimpleClassesEquivIrreps_symm_eq ω ⟨K, Quotient.mk _ ρ⟩
  have hY : (drinfeldSimpleClassesEquivIrreps ω).symm ⟨L, Quotient.mk _ ψ⟩ =
      repDoubleSimpleClassesEquivDrinfeld ω
        ((simpleClassesEquivIrreps ω).symm ⟨L, Quotient.mk _ ψ⟩) :=
    drinfeldSimpleClassesEquivIrreps_symm_eq ω ⟨L, Quotient.mk _ ψ⟩
  dsimp only
  rw [hX, hY, drinfeldTwistScalar_reindex, drinfeldSMatrixNorm_equiv_apply]
  exact repDouble_modularData hω K L ρ ψ a_ ha_ b_ hb_

end TraceAndModularData

/-! ### Abelian groups (Section 3.2) -/

section AbelianSimplification

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- **Section 3.2.** For an abelian group `G` every conjugacy class is a singleton and every
centralizer is `G`, so Equation (2.3) has a single summand, with trivial cocycle factor:
`S_{(a, ρ), (b, ψ)} = |G|⁻¹ χ^*_ρ(b) χ^*_ψ(a)`.

The factor `|G|⁻¹` is omitted in the display in Section 3.2 of the paper. -/
theorem sMatrixNorm_abelian_eq (hω : IsUnitaryThreeCocycle ω)
    (a b : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ψ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hψ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ψ)
    (hirrρ : TauCeti.IsIrreducibleProjectiveRep ρ)
    (hirrψ : TauCeti.IsIrreducibleProjectiveRep ψ) :
    have : Simple (induceFromCentralizer ω a hρ) :=
      (induce_simple_iff_isIrreducible ω a hρ).mpr hirrρ
    have : Simple (induceFromCentralizer ω b hψ) :=
      (induce_simple_iff_isIrreducible ω b hψ).mpr hirrψ
    sMatrixNorm ω
        (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω a hρ))
        (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω b hψ)) =
      (Fintype.card G : ℂ)⁻¹ *
        star (χ ρ (memCentralizerOfComm (mul_comm a b))) *
        star (χ ψ (memCentralizerOfComm (mul_comm b a))) := by
  intro hS₁ hS₂
  -- Conjugate elements of an abelian group are equal, so we may take `a_g = b_h = 1`.
  have huniq : ∀ {x y : G}, ConjClasses.mk y = ConjClasses.mk x → y = x := fun {x y} h ↦ by
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    simpa [mul_comm, mul_assoc] using hc
  have ha_ : ∀ g : ConjClassType a, a = (1 : G) * g.val * (1 : G)⁻¹ := fun g ↦ by
    simp [huniq g.property]
  have hb_ : ∀ h : ConjClassType b, b = (1 : G) * h.val * (1 : G)⁻¹ := fun h ↦ by
    simp [huniq h.property]
  rw [sMatrixNorm_induceFromCentralizer_eq hω a b hρ hψ hirrρ hirrψ
    (fun _ ↦ 1) ha_ (fun _ ↦ 1) hb_]
  -- The sum has the single term `g = a`, `h = b`.
  have hA : ∀ g : ConjClassType a, g = ⟨a, rfl⟩ := fun g ↦ Subtype.ext (huniq g.property)
  have hB : ∀ h : { h : ConjClassType b // a * h.val = h.val * a },
      h = ⟨⟨b, rfl⟩, mul_comm a b⟩ := fun h ↦ Subtype.ext (Subtype.ext (huniq h.val.property))
  rw [Fintype.sum_eq_single (⟨a, rfl⟩ : ConjClassType a) fun g hne ↦ absurd (hA g) hne,
    Fintype.sum_eq_single (⟨⟨b, rfl⟩, mul_comm a b⟩ :
      { h : ConjClassType b // a * h.val = h.val * a }) fun h hne ↦ absurd (hB h) hne]
  have hc : star ((conjScalar ω a b 1 * conjScalar ω b a 1 : ℂˣ) : ℂ) = 1 := by
    simp [conjScalar_def, theta_one_left, theta_one_right]
  dsimp only
  rw [hc, one_mul, ← mul_assoc ((Fintype.card G : ℂ)⁻¹)]
  congr 1
  · congr 1; congr 2; exact Subtype.ext (by simp)
  · congr 2; exact Subtype.ext (by simp)

/-- **Section 3.2** for `Z(Vec_G^{ω⁻¹})`: for an abelian group `G`,
`S_{(a, ρ), (b, ψ)} = |G|⁻¹ χ^*_ρ(b) χ^*_ψ(a)`. -/
theorem drinfeldSMatrixNorm_abelian_eq (hω : IsUnitaryThreeCocycle ω)
    (a b : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ψ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (hψ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ψ)
    (hirrρ : TauCeti.IsIrreducibleProjectiveRep ρ)
    (hirrψ : TauCeti.IsIrreducibleProjectiveRep ψ) :
    have : Simple (induceFromCentralizer ω a hρ) :=
      (induce_simple_iff_isIrreducible ω a hρ).mpr hirrρ
    have : Simple (induceFromCentralizer ω b hψ) :=
      (induce_simple_iff_isIrreducible ω b hψ).mpr hirrψ
    drinfeldSMatrixNorm ω
        (repDoubleSimpleClassesEquivDrinfeld ω
          (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω a hρ)))
        (repDoubleSimpleClassesEquivDrinfeld ω
          (TauCeti.SimpleClasses.classOf (induceFromCentralizer ω b hψ))) =
      (Fintype.card G : ℂ)⁻¹ *
        star (χ ρ (memCentralizerOfComm (mul_comm a b))) *
        star (χ ψ (memCentralizerOfComm (mul_comm b a))) := by
  intro hS₁ hS₂
  rw [drinfeldSMatrixNorm_equiv_apply]
  exact sMatrixNorm_abelian_eq hω a b hρ hψ hirrρ hirrψ

end AbelianSimplification

end Papers.arxiv_1808_05060
