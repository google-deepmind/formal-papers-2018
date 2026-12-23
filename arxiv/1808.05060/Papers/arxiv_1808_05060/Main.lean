module

public import Papers.arxiv_1808_05060.Automorphisms
public import Papers.arxiv_1808_05060.CenterEquivalence
public import Papers.arxiv_1808_05060.CenterEquivalenceMonoidal
public import Papers.arxiv_1808_05060.Cocycles
public import Papers.arxiv_1808_05060.GaloisSymmetry
public import Papers.arxiv_1808_05060.ModularData
public import Papers.arxiv_1808_05060.Modularity
public import Papers.arxiv_1808_05060.PointedPivotal
public import Papers.arxiv_1808_05060.PointedSpherical
public import Papers.arxiv_1808_05060.ProjectiveDecomp
public import Papers.arxiv_1808_05060.ProjectiveReps
public import Papers.arxiv_1808_05060.RepTwistedDouble
public import Papers.arxiv_1808_05060.RepTwistedDoubleRibbon
public import Papers.arxiv_1808_05060.SimpleClassification
public import Papers.arxiv_1808_05060.SimpleObjects
public import Papers.arxiv_1808_05060.TwistedDouble
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Computing modular data for pointed fusion categories

Entry point for the formalization of Angus Gruen and Kim Morrison, *Computing Modular Data for
Pointed Fusion Categories* (<https://arxiv.org/abs/1808.05060v3>,
LicenseRef-arXiv-nonexclusive-distrib-1.0). This module imports every module of the
formalization (Sections 2 and 3 and Appendices A and B of the paper) and checks the headline
theorems on two concrete examples, so that none of them holds vacuously.

## Where to find the results

* Theorem 2.1 (the `S` and `T` matrices): `drinfeldCenter_modularData`, `repDouble_modularData`.
* Theorem 2.4 and Corollary 2.5 (`Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` as ribbon categories):
  `repDoubleEquivCenter`, `repDoubleToCenter_preserves_twist`,
  `categoricalSMatrix_drinfeldCenter_reindex`, `drinfeldTMatrix_reindex`.
* Section 2.3.1 (classification of simple objects): `drinfeldSimpleClassesEquivIrreps`.
* Modularity: `isModularCategory_drinfeldCenter`, `isModularCategory_repDouble`.
* Theorem 3.1 and Corollary 3.2 (projective representations via a finite central extension):
  `exists_finiteGroupExtension_of_unitary`.
* Lemma 3.3 (Galois symmetry of the `S`-matrix): `galois_symmetry_sMatrix_intermediateField`.
* Lemma 3.4 (twisting by automorphisms of `G`): `pointedGradedVecAutEquiv`.

## The examples

1. `G = ℤ/2` with the nontrivial 3-cocycle `ω(1, 1, 1) = -1`
   (`AbelianThreeCocycle.zmodTwoTwistedOmega ℂ`). The simple object attached to the generator
   and the projective representation sending it to `i` is the semion: its twist is `i` and its
   diagonal `S`-matrix entry is `-1/2`.
2. `G = S_3`, realized as `Equiv.Perm (Fin 3)`, with the trivial 3-cocycle: a nonabelian group,
   and a nontrivial automorphism for Lemma 3.4.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Matrix

namespace Papers.arxiv_1808_05060

/-- The trivial 3-cocycle `ω = 1` on any group is unitary. -/
theorem isUnitaryThreeCocycle_trivial (G : Type*) [Group G] :
    IsUnitaryThreeCocycle (NormalizedThreeCocycle.trivial G ℂ) :=
  (isUnitaryThreeCocycle_iff _).mpr fun _ _ _ ↦ by simp [NormalizedThreeCocycle.trivial]

/-- Every projective representation on the one-dimensional space `ℂ` is irreducible. -/
private theorem isIrreducibleProjectiveRep_complex {H : Type*} (ρ : H → ℂ ≃ₗ[ℂ] ℂ) :
    TauCeti.IsIrreducibleProjectiveRep ρ :=
  TauCeti.isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ eq_bot_or_eq_top W⟩

/-! ### Example 1: the semion -/

section Semion

/-- The group `ℤ/2`, written multiplicatively. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- The generator of `ℤ/2`. -/
local notation "σ" => (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))

/-- The nontrivial 3-cocycle on `ℤ/2`, with `ω(σ, σ, σ) = -1`. -/
local notation "ω₋" => AbelianThreeCocycle.zmodTwoTwistedOmega ℂ

private theorem zmodTwo_cases (g : C₂) : g = 1 ∨ g = σ := by
  revert g
  decide

private theorem zmodTwo_gen_mul_self : σ * σ = 1 := by decide

private theorem zmodTwo_gen_inv : σ⁻¹ = σ :=
  inv_eq_of_mul_eq_one_right zmodTwo_gen_mul_self

/-- The cocycle `ω₋` is unitary: its values are `±1`. -/
theorem isUnitaryThreeCocycle_zmodTwoTwistedOmega : IsUnitaryThreeCocycle ω₋ :=
  (isUnitaryThreeCocycle_iff _).mpr fun g₁ g₂ g₃ ↦ by
    rcases zmodTwo_cases g₁ with rfl | rfl <;>
      rcases zmodTwo_cases g₂ with rfl | rfl <;>
      rcases zmodTwo_cases g₃ with rfl | rfl <;>
      simp [AbelianThreeCocycle.zmodTwoTwistedOmega_ω_one]

/-- The 2-cocycle `θ_σ` on `C(σ) = ℤ/2` has `θ_σ(σ, σ) = -1`. -/
private theorem theta_gen_gen : (theta ω₋ σ σ σ : ℂ) = -1 := by
  rw [theta_def, zmodTwo_gen_mul_self, zmodTwo_gen_inv]
  simp [zmodTwo_gen_mul_self, AbelianThreeCocycle.zmodTwoTwistedOmega_ω_one]

/-- The 2-cocycle `θ_σ` takes values in the square roots of unity. -/
private theorem semion_beta_pow_two (x y : Centralizer σ) :
    thetaOnCentralizer ω₋ σ x y ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, thetaOnCentralizer_apply]
  rcases zmodTwo_cases x.val with hx | hx <;> rcases zmodTwo_cases y.val with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · rw [hx, hy, theta_gen_gen]
    norm_num

/-- The 2-cocycle `θ_σ` is unitary. -/
private lemma semion_beta_unitary : IsUnitaryTwoCocycle (thetaOnCentralizer ω₋ σ) :=
  isUnitaryTwoCocycle_iff.mpr
    ⟨instIsFactorSetThetaOnCentralizer _ _, fun x y ↦ by
      rw [thetaOnCentralizer_apply]
      exact isUnitaryThreeCocycle_zmodTwoTwistedOmega.norm_theta _ x.val y.val⟩

/-- The semion: the `θ_σ`-projective representation of `C(σ) = ℤ/2` on `ℂ` in which `σ` acts
by `i`. It is projective and not linear because `i² = -1 = θ_σ(σ, σ)`. -/
private def semionProjRep : Centralizer σ → (ℂ ≃ₗ[ℂ] ℂ) :=
  fun x ↦
    if x.val = 1 then LinearEquiv.refl ℂ ℂ
    else LinearEquiv.smulOfUnit (Units.mk0 Complex.I Complex.I_ne_zero)

private theorem semionProjRep_one (v : ℂ) : semionProjRep 1 v = v := by
  simp [semionProjRep]

private theorem semionProjRep_gen (v : ℂ) :
    semionProjRep (selfCentralizer σ) v = Complex.I * v := by
  simp [semionProjRep, LinearEquiv.smulOfUnit_apply]

private theorem semionProjRep_isBeta :
    IsBetaProjectiveRep (thetaOnCentralizer ω₋ σ) semionProjRep where
  isFactorSet := inferInstance
  map_one := by ext; simp [semionProjRep]
  mul_apply x y v := by
    have hcases : ∀ z : Centralizer σ, z = 1 ∨ z = selfCentralizer σ := fun z ↦
      (zmodTwo_cases z.val).imp (fun h ↦ Subtype.ext h)
        (fun h ↦ Subtype.ext (h.trans (selfCentralizer_val _).symm))
    have hsq : selfCentralizer σ * selfCentralizer σ = 1 :=
      Subtype.ext (by rw [Subgroup.coe_mul, selfCentralizer_val, zmodTwo_gen_mul_self]; rfl)
    rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
    · simp [semionProjRep_one]
    · simp [semionProjRep_one]
    · simp [semionProjRep_one]
    · rw [hsq, semionProjRep_one, semionProjRep_gen, semionProjRep_gen, thetaOnCentralizer_apply,
        selfCentralizer_val, theta_gen_gen, ← mul_assoc, Complex.I_mul_I]
      simp

private theorem semionProjRep_irreducible : TauCeti.IsIrreducibleProjectiveRep semionProjRep :=
  isIrreducibleProjectiveRep_complex _

/-- `χ(σ) = i`. -/
private theorem semionProjRep_character_gen :
    projectiveCharacter semionProjRep (selfCentralizer σ) = Complex.I := by
  have hlin : (semionProjRep (selfCentralizer σ)).toLinearMap = Complex.I • LinearMap.id := by
    ext; simp [semionProjRep_gen]
  rw [projectiveCharacter_def, hlin, LinearMap.map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

/-- `χ(e) = 1`. -/
private theorem semionProjRep_character_one : projectiveCharacter semionProjRep 1 = 1 := by
  rw [projectiveCharacter_one semionProjRep_isBeta, Module.finrank_self, Nat.cast_one]

/-- The semion as an object of `Rep(D^ω G)`. -/
local notation "semion" => induceFromCentralizer ω₋ σ semionProjRep_isBeta

private theorem simple_semion : Simple semion :=
  (induce_simple_iff_isIrreducible ω₋ σ semionProjRep_isBeta).mpr semionProjRep_irreducible

/-- **Equation (2.2) on the semion.** Its twist is `χ(σ) / χ(e) = i`. -/
example : TauCeti.BalancedCategory.twist.hom.app semion = Complex.I • 𝟙 semion := by
  have h := twist_induceFromCentralizer_eq_smul ω₋ σ semionProjRep_isBeta semionProjRep_irreducible
  rwa [semionProjRep_character_gen, semionProjRep_character_one, div_one] at h

/-- **Equation (2.3) and Section 3.2 on the semion.** Its diagonal `S`-matrix entry is
`|G|⁻¹ (χ(σ)^*)² = -1/2`. -/
example :
    let _ : Simple semion := simple_semion
    sMatrixNorm ω₋ (TauCeti.SimpleClasses.classOf semion) (TauCeti.SimpleClasses.classOf semion) =
      -(1 / 2 : ℂ) := by
  have hs := sMatrixNorm_abelian_eq isUnitaryThreeCocycle_zmodTwoTwistedOmega σ σ
    semionProjRep_isBeta semionProjRep_isBeta semionProjRep_irreducible semionProjRep_irreducible
  have hmem : memCentralizerOfComm (mul_comm σ σ) = selfCentralizer σ :=
    Subtype.ext ((memCentralizerOfComm_val _).trans (selfCentralizer_val _).symm)
  have hcard : (Fintype.card C₂ : ℂ) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, Nat.cast_ofNat]
  dsimp only at hs ⊢
  rw [hs, hmem, semionProjRep_character_gen, hcard, Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Modularity for `(ℤ/2, ω₋)`.** Both `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` are modular, and the
normalized `S`-matrix is unitary. -/
example :
    let _ : Simple (𝟙_ (DrinfeldCenter C₂ (invThreeCocycle ω₋))) :=
      simple_unit_drinfeldCenter (G := C₂) (ω := ω₋)
    let _ : Finite (TauCeti.SimpleClasses (DrinfeldCenter C₂ (invThreeCocycle ω₋))) :=
      finite_simpleClasses_drinfeldCenter (G := C₂) (ω := ω₋)
    let _ : Fintype (TauCeti.SimpleClasses (DrinfeldCenter C₂ (invThreeCocycle ω₋))) :=
      Fintype.ofFinite _
    let _ : DecidableEq (TauCeti.SimpleClasses (RepDouble C₂ ω₋)) := Classical.decEq _
    IsModularCategory ℂ (RepDouble C₂ ω₋) ∧
    IsModularCategory ℂ (DrinfeldCenter C₂ (invThreeCocycle ω₋)) ∧
    sMatrixNorm ω₋ * (sMatrixNorm ω₋)ᴴ = 1 := by
  have hω := isUnitaryThreeCocycle_zmodTwoTwistedOmega
  intro _ _ _ _
  exact ⟨isModularCategory_repDouble hω, isModularCategory_drinfeldCenter hω,
    sMatrixNorm_mul_conjTranspose hω⟩

/-- **Theorem 3.1 and Corollary 3.2 for `θ_σ`.** There is a finite group `E` whose linear
representations contain the `θ_σ`-projective representations of `C(σ)`, compatibly with
irreducibility; and the semion lifts to an irreducible representation of the explicit extension
`FiniteGroupExtension`. -/
example :
    (liftToFiniteExtension semion_beta_pow_two semionProjRep semionProjRep_isBeta).IsIrreducible ∧
    ∃ (E : Type) (_ : Group E) (_ : Finite E)
      (f : ∀ {W : Type} [AddCommGroup W] [Module ℂ W],
        {ρ : Centralizer σ → W ≃ₗ[ℂ] W //
          IsBetaProjectiveRep (thetaOnCentralizer ω₋ σ) ρ} → Representation ℂ E W),
      (∀ {W : Type} [AddCommGroup W] [Module ℂ W], Function.Injective (@f W _ _)) ∧
      (∀ {W : Type} [AddCommGroup W] [Module ℂ W]
        (ρ : {ρ : Centralizer σ → W ≃ₗ[ℂ] W //
          IsBetaProjectiveRep (thetaOnCentralizer ω₋ σ) ρ}),
        TauCeti.IsIrreducibleProjectiveRep ρ.val ↔ (f ρ).IsIrreducible) :=
  ⟨(isIrreducible_iff_liftToFiniteExtension semion_beta_pow_two semionProjRep_isBeta).mp
      semionProjRep_irreducible,
    exists_finiteGroupExtension_of_unitary semion_beta_unitary⟩

/-- The representative of the conjugacy class of the identity of `ℤ/2` is the identity. -/
private lemma zmodTwo_conjClass_one_out : (ConjClasses.mk (1 : C₂)).out = 1 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (Quotient.out_eq (ConjClasses.mk (1 : C₂))))
  simpa [mul_comm, mul_assoc] using hc

/-- The trivial representation of `C(e) = ℤ/2`, which labels the unit object. -/
private def zmodTwoUnitIrrepData : IrrepData ω₋ (ConjClasses.mk (1 : C₂)).out where
  carrier := ℂ
  rep := fun _ ↦ LinearEquiv.refl ℂ ℂ
  isProjRep :=
    { isFactorSet := instIsFactorSetThetaOnCentralizer _ _
      map_one := rfl
      mul_apply := fun _ _ v ↦ by
        simp only [LinearEquiv.refl_apply, thetaOnCentralizer_apply,
          zmodTwo_conjClass_one_out, theta_one_index, Units.val_one, one_smul] }
  isIrreducible := isIrreducibleProjectiveRep_complex _

/-- In an abelian group the conjugating elements `a_g` of Theorem 2.1 may all be taken to be
the identity. -/
private lemma zmodTwo_conj_witness (a : C₂) (g : ConjClassType a) :
    a = (1 : C₂) * g.val * 1⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp g.property)
  have heq : g.val = a := by simpa [mul_comm, mul_assoc] using hc
  simpa using heq.symm

/-- **Theorem 2.1 and Corollary 2.5 for `(ℤ/2, ω₋)`.** The hypotheses of Theorem 2.1 are
satisfied by the unit object `(K, ρ) = ({e}, 1)`, in both `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})`,
and the `T`-matrices of the two categories agree. -/
example :
    let _ : DecidableEq (TauCeti.SimpleClasses (RepDouble C₂ ω₋)) := Classical.decEq _
    let _ : DecidableEq (TauCeti.SimpleClasses (DrinfeldCenter C₂ (invThreeCocycle ω₋))) :=
      Classical.decEq _
    let K : ConjClasses C₂ := ConjClasses.mk 1
    Matrix.reindex (repDoubleSimpleClassesEquivDrinfeld ω₋).symm
      (repDoubleSimpleClassesEquivDrinfeld ω₋).symm (drinfeldTMatrix ω₋) = tMatrix ω₋ ∧
    twistScalar ((simpleClassesEquivIrreps ω₋).symm ⟨K, Quotient.mk _ zmodTwoUnitIrrepData⟩) =
      projectiveCharacter zmodTwoUnitIrrepData.rep (selfCentralizer K.out) /
        projectiveCharacter zmodTwoUnitIrrepData.rep 1 ∧
    drinfeldTwistScalar
        ((drinfeldSimpleClassesEquivIrreps ω₋).symm ⟨K, Quotient.mk _ zmodTwoUnitIrrepData⟩) =
      projectiveCharacter zmodTwoUnitIrrepData.rep (selfCentralizer K.out) /
        projectiveCharacter zmodTwoUnitIrrepData.rep 1 := by
  have hω := isUnitaryThreeCocycle_zmodTwoTwistedOmega
  intro _ _ K
  exact ⟨drinfeldTMatrix_reindex,
    (repDouble_modularData hω K K zmodTwoUnitIrrepData zmodTwoUnitIrrepData
      (fun _ ↦ 1) (zmodTwo_conj_witness K.out) (fun _ ↦ 1) (zmodTwo_conj_witness K.out)).left,
    (drinfeldCenter_modularData hω K K zmodTwoUnitIrrepData zmodTwoUnitIrrepData
      (fun _ ↦ 1) (zmodTwo_conj_witness K.out) (fun _ ↦ 1) (zmodTwo_conj_witness K.out)).left⟩

/-- **Lemma 3.3 for `(ℤ/2, ω₋)`.** Complex conjugation permutes the rows of the `S`-matrix. -/
example (x : TauCeti.SimpleClasses (RepDouble C₂ ω₋)) :
    ∃! x', ∀ y, starRingEnd ℂ (sMatrixNorm ω₋ x y) = sMatrixNorm ω₋ x' y :=
  galois_symmetry_sMatrix isUnitaryThreeCocycle_zmodTwoTwistedOmega (starRingEnd ℂ) x

end Semion

/-! ### Example 2: the symmetric group `S_3` with the trivial cocycle -/

section SymmetricGroup

/-- The symmetric group `S_3`. -/
local notation "S₃" => Equiv.Perm (Fin 3)

/-- **Modularity, classification and Galois symmetry for `S_3`.** With the trivial cocycle,
`Rep(D(S_3))` and `Z(Vec_{S_3})` are modular, the simple objects are classified by pairs
`(K, [ρ])`, and complex conjugation permutes the rows of the `S`-matrix. -/
example :
    let ω := NormalizedThreeCocycle.trivial S₃ ℂ
    IsModularCategory ℂ (RepDouble S₃ ω) ∧
    (let _ : Simple (𝟙_ (DrinfeldCenter S₃ (invThreeCocycle ω))) :=
       simple_unit_drinfeldCenter (G := S₃) (ω := ω)
     let _ : Finite (TauCeti.SimpleClasses (DrinfeldCenter S₃ (invThreeCocycle ω))) :=
       finite_simpleClasses_drinfeldCenter (G := S₃) (ω := ω)
     let _ : Fintype (TauCeti.SimpleClasses (DrinfeldCenter S₃ (invThreeCocycle ω))) :=
       Fintype.ofFinite _
     IsModularCategory ℂ (DrinfeldCenter S₃ (invThreeCocycle ω))) ∧
    Nonempty (TauCeti.SimpleClasses (RepDouble S₃ ω) ≃
      (c : ConjClasses S₃) × IrrepClass ω c.out) ∧
    (∀ x : TauCeti.SimpleClasses (RepDouble S₃ ω),
      ∃! x', ∀ y, starRingEnd ℂ (sMatrixNorm ω x y) = sMatrixNorm ω x' y) :=
  have hω := isUnitaryThreeCocycle_trivial S₃
  ⟨isModularCategory_repDouble hω, isModularCategory_drinfeldCenter hω,
    ⟨simpleClassesEquivIrreps (NormalizedThreeCocycle.trivial S₃ ℂ)⟩,
    fun x ↦ galois_symmetry_sMatrix hω (starRingEnd ℂ) x⟩

/-- **Lemma 3.4 for a nontrivial automorphism of `S_3`.** Conjugation by the transposition
`(0 1)` is not the identity automorphism, and it induces a monoidal functor
`Vec_{S_3}^{θ^*(ω)} ⥤ Vec_{S_3}^ω`. -/
example :
    let ω := NormalizedThreeCocycle.trivial S₃ ℂ
    let θ : S₃ ≃* S₃ := MulAut.conj (Equiv.swap (0 : Fin 3) 1)
    θ ≠ MulEquiv.refl _ ∧ Nonempty ((pointedGradedVecAutFunctor (k := ℂ) ω θ).Monoidal) := by
  refine ⟨fun h ↦ ?_, ⟨instMonoidalPointedGradedVecAutFunctor _ _⟩⟩
  have h₁ := congrArg (fun f : S₃ ≃* S₃ ↦ f (Equiv.swap (1 : Fin 3) 2) (0 : Fin 3)) h
  revert h₁
  decide

end SymmetricGroup

end Papers.arxiv_1808_05060
