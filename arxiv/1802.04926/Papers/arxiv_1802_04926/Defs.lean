module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengfeng Ji, Debbie Leung, Thomas Vidick,
   "A three-player coherent state embezzlement game", arXiv:1802.04926,
   https://arxiv.org/abs/1802.04926, DOI: https://doi.org/10.22331/q-2020-10-26-349. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Naimark
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.Algebra.AlgState
public import CslibFrontier.Foundations.Quantum.Algebra.Involution
public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import Mathlib.LinearAlgebra.Matrix.Reindex
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Core definitions for the three-player coherent state embezzlement game

This module defines the basic quantum objects, operator and state approximation relations
(Definition `def:isometry`), and finite-dimensional three-player nonlocal games and strategies
used throughout the formalization of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main definitions

* `sigmaI`, `sigmaX`, `sigmaY`, `sigmaZ`: standard single-qubit Pauli observables on `Bool`.
* `ket0`, `ket1`, `ketPlus`, `ketMinus`, `eprState`, `eprMinusState`, `ghzState`: standard qubit,
  EPR, and 3-qubit GHZ states.
* `IsBinaryObs`, `IsAntiCommutingPair`, `IsPauliTriple`: algebraic properties of observables.
* `IsMatrixIsometry`, `IsOpIsometric`, `IsOpApprox`, `IsStateIsometric`, `IsStateApprox` and
  tripartite counterparts: Definition 2 (`def:isometry`).
* `ThreePlayerGame`, `ThreePlayerStrategy`, `ThreePlayerStrategy.dilate`: three-player seeded
  nonlocal games, general POVM strategies, winning probability, and Naimark dilation.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Standard single-qubit Pauli observables -/

/-- The identity observable `σ_i` on a single qubit (`Bool`). -/
@[expose] def sigmaI : Matrix Bool Bool ℂ := 1

/-- The Pauli `σ_x` observable on a single qubit, reusing `Cslib.Quantum.pauliX`. -/
@[expose] noncomputable def sigmaX : Matrix Bool Bool ℂ := Cslib.Quantum.pauliX

/-- The Pauli `σ_z` observable on a single qubit, reusing `Cslib.Quantum.pauliZ`. -/
@[expose] noncomputable def sigmaZ : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ

/-- The Pauli `σ_y = [[0, -i], [i, 0]]` observable on a single qubit. -/
@[expose] noncomputable def sigmaY : Matrix Bool Bool ℂ :=
  (-Complex.I) • (sigmaZ * sigmaX)

theorem sigmaI_apply (b c : Bool) : sigmaI b c = if b = c then 1 else 0 :=
  Matrix.one_apply

theorem sigmaX_apply (b c : Bool) : sigmaX b c = if b = !c then 1 else 0 := by
  simp [sigmaX]

theorem sigmaZ_apply (b c : Bool) :
    sigmaZ b c = if b = c then (if b then -1 else 1) else 0 := by
  simp [sigmaZ]

theorem sigmaI_kronecker {ι κ : Type*} (M : Matrix ι κ ℂ) :
    sigmaI ⊗ₖ M = (1 : Matrix Bool Bool ℂ) ⊗ₖ M := rfl

theorem kronecker_sigmaI {ι κ : Type*} (M : Matrix ι κ ℂ) :
    M ⊗ₖ sigmaI = M ⊗ₖ (1 : Matrix Bool Bool ℂ) := rfl

theorem sigmaI_kronecker_one {ι : Type*} [DecidableEq ι] :
    sigmaI ⊗ₖ (1 : Matrix ι ι ℂ) = 1 :=
  one_kronecker_one

theorem one_kronecker_sigmaI {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ) ⊗ₖ sigmaI = 1 :=
  one_kronecker_one

theorem sigmaI_mul {κ : Type*} (M : Matrix Bool κ ℂ) : sigmaI * M = M :=
  Matrix.one_mul M

theorem mul_sigmaI {ι : Type*} (M : Matrix ι Bool ℂ) : M * sigmaI = M :=
  Matrix.mul_one M

theorem sigmaY_apply (b c : Bool) :
    sigmaY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rw [sigmaY, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply]

theorem sigmaY_isHermitian : sigmaY.IsHermitian := by
  ext b c
  rw [conjTranspose_apply, sigmaY_apply, sigmaY_apply]
  cases b <;> cases c <;> simp

theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c <;> simp [sigmaY_apply]

theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = Complex.I • sigmaZ := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = -(Complex.I • sigmaZ) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.neg_apply, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = Complex.I • sigmaX := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = -(Complex.I • sigmaX) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.neg_apply, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = -(Complex.I • sigmaY) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.neg_apply, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = Complex.I • sigmaY := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply]
  cases b <;> cases c <;> simp [sigmaX, sigmaZ, pauliX_apply, pauliZ_apply, sigmaY_apply]

theorem sigmaY_mem_unitaryGroup : sigmaY ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, sigmaY_isHermitian.eq, sigmaY_mul_self]

theorem sigmaY_mulVec (v : Bool → ℂ) (b : Bool) :
    (sigmaY *ᵥ v) b = (if b then Complex.I else -Complex.I) * v (!b) := by
  rw [mulVec, dotProduct, Fintype.sum_bool]
  cases b <;> simp [sigmaY_apply]

/-! ### Standard qubit, EPR, and GHZ states -/

/-- The computational basis state `|0⟩`. -/
@[expose] noncomputable def ket0 : EuclideanSpace ℂ Bool := ket false

/-- The computational basis state `|1⟩`. -/
@[expose] noncomputable def ket1 : EuclideanSpace ℂ Bool := ket true

/-- The Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
@[expose] noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 + ket1)

/-- The Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
@[expose] noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 - ket1)

/-- The EPR state `|EPR⟩ = (|00⟩ + |11⟩) / √2`, reusing `Cslib.Quantum.bell`. -/
@[expose] noncomputable def eprState : EuclideanSpace ℂ (Bool × Bool) := Cslib.Quantum.bell

/-- The signed EPR state `|EPR⁻⟩ = (|00⟩ - |11⟩) / √2`. -/
@[expose] noncomputable def eprMinusState : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p =>
    if p.1 = p.2 then (if p.1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
    else 0

/-- The 3-qubit GHZ state `|GHZ⟩ = (|000⟩ + |111⟩) / √2`. -/
@[expose] noncomputable def ghzState : EuclideanSpace ℂ ((Bool × Bool) × Bool) :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = p.1.2 ∧ p.1.2 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem norm_ket0 : ‖ket0‖ = 1 := norm_ket false

theorem norm_ket1 : ‖ket1‖ = 1 := norm_ket true

theorem ket0_apply (b : Bool) : ket0.ofLp b = if b = false then 1 else 0 := by
  cases b <;> simp [ket0, ket_apply]

theorem ket1_apply (b : Bool) : ket1.ofLp b = if b = true then 1 else 0 := by
  cases b <;> simp [ket1, ket_apply]

theorem eprState_apply (p : Bool × Bool) :
    eprState.ofLp p = if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [eprState, bell_apply]

theorem ketPlus_apply (b : Bool) : ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketPlus, ket0, ket1, ket_apply]

theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b = if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketMinus, ket0, ket1, ket_apply]

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ b : Bool, ‖ketPlus.ofLp b‖ ^ 2 = 1 := by
    rw [Fintype.sum_bool]
    simp only [ketPlus_apply, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [h, Real.sqrt_one]

theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ b : Bool, ‖ketMinus.ofLp b‖ ^ 2 = 1 := by
    rw [Fintype.sum_bool]
    simp only [ketMinus_apply, ite_true, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [h, Real.sqrt_one]

theorem norm_eprState : ‖eprState‖ = 1 := norm_bell

theorem norm_eprMinusState : ‖eprMinusState‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ p : Bool × Bool, ‖eprMinusState.ofLp p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [eprMinusState, ite_true, ite_false, norm_neg, norm_zero, zero_pow two_ne_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt zero_le_two, Bool.true_eq_false, Bool.false_eq_true]
    norm_num
  rw [h, Real.sqrt_one]

theorem ghzState_apply (p : (Bool × Bool) × Bool) :
    ghzState.ofLp p =
      if p.1.1 = p.1.2 ∧ p.1.2 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := rfl

theorem norm_ghzState : ‖ghzState‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ p : (Bool × Bool) × Bool, ‖ghzState.ofLp p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ghzState_apply, and_self, ite_true, ite_false, norm_zero,
      zero_pow two_ne_zero, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two,
      Bool.true_eq_false, Bool.false_eq_true, and_false, false_and]
    norm_num
  rw [h, Real.sqrt_one]

/-! ### Algebraic observable predicates -/

/-- A binary `±1` observable is a Hermitian involution (`Oᴴ = O` and `O * O = 1`). -/
@[expose] def IsBinaryObs {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) : Prop :=
  O.IsHermitian ∧ O * O = 1

/-- An anti-commuting pair of binary observables (`X * Y = -(Y * X)`). -/
@[expose] def IsAntiCommutingPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) : Prop :=
  IsBinaryObs X ∧ IsBinaryObs Y ∧ X * Y = -(Y * X)

/-- A triple of binary observables satisfying the standard Pauli relations (`X * Y = i • Z`). -/
@[expose] def IsPauliTriple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℂ) : Prop :=
  IsBinaryObs X ∧ IsBinaryObs Y ∧ IsBinaryObs Z ∧ X * Y = Complex.I • Z

theorem IsBinaryObs.mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : IsBinaryObs O) : O ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hO.1.eq, hO.2]

theorem IsBinaryObs.mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : IsBinaryObs O) : O ∈ unitary (Matrix ι ι ℂ) :=
  hO.mem_unitaryGroup

theorem IsBinaryObs.isSelfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : IsBinaryObs O) : IsSelfAdjoint O :=
  hO.1.isSelfAdjoint

theorem IsBinaryObs.kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : IsBinaryObs A) (hB : IsBinaryObs B) : IsBinaryObs (A ⊗ₖ B) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hA.1.eq, hB.1.eq]
  · rw [← mul_kronecker_mul, hA.2, hB.2, one_kronecker_one]

theorem isBinaryObs_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsBinaryObs (1 : Matrix ι ι ℂ) :=
  ⟨isHermitian_one, Matrix.mul_one 1⟩

theorem isBinaryObs_sigmaX : IsBinaryObs sigmaX :=
  ⟨pauliX_isHermitian, pauliX_mul_self⟩

theorem isBinaryObs_sigmaY : IsBinaryObs sigmaY :=
  ⟨sigmaY_isHermitian, sigmaY_mul_self⟩

theorem isBinaryObs_sigmaZ : IsBinaryObs sigmaZ :=
  ⟨pauliZ_isHermitian, pauliZ_mul_self⟩

theorem isPauliTriple_sigma : IsPauliTriple sigmaX sigmaY sigmaZ :=
  ⟨isBinaryObs_sigmaX, isBinaryObs_sigmaY, isBinaryObs_sigmaZ, sigmaX_mul_sigmaY⟩

theorem IsPauliTriple.isAntiCommutingPair_XY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : IsAntiCommutingPair X Y := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hdag := congrArg Matrix.conjTranspose h.2.2.2
  rw [conjTranspose_mul, h.1.1.eq, h.2.1.1.eq, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, h.2.2.1.1.eq, neg_smul] at hdag
  rw [h.2.2.2, hdag, neg_neg]

theorem IsPauliTriple.mul_YZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : Y * Z = Complex.I • X := by
  have h1 : Y * (X * Y) = Complex.I • (Y * Z) := by
    rw [h.2.2.2, Matrix.mul_smul]
  have hanti := h.isAntiCommutingPair_XY.2.2
  have h2 : Y * (X * Y) = -X := by
    rw [← Matrix.mul_assoc, show Y * X = -(X * Y) by rw [hanti, neg_neg], neg_mul,
      Matrix.mul_assoc, h.2.1.2, Matrix.mul_one]
  rw [h2] at h1
  have h3 := congrArg ((-Complex.I) • ·) h1
  simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg] at h3
  rw [neg_smul, neg_neg] at h3
  exact h3.symm

theorem IsPauliTriple.mul_ZX {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : Z * X = Complex.I • Y := by
  have h1 : (X * Y) * X = Complex.I • (Z * X) := by
    rw [h.2.2.2, Matrix.smul_mul]
  have hanti := h.isAntiCommutingPair_XY.2.2
  have h2 : (X * Y) * X = -Y := by
    rw [Matrix.mul_assoc, show Y * X = -(X * Y) by rw [hanti, neg_neg], mul_neg,
      ← Matrix.mul_assoc, h.1.2, Matrix.one_mul]
  rw [h2] at h1
  have h3 := congrArg ((-Complex.I) • ·) h1
  simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg] at h3
  rw [neg_smul, neg_neg] at h3
  exact h3.symm

theorem IsPauliTriple.mul_XZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : X * Z = -(Complex.I • Y) := by
  have hdag := congrArg Matrix.conjTranspose h.mul_ZX
  rw [conjTranspose_mul, h.1.1.eq, h.2.2.1.1.eq, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, h.2.1.1.eq, neg_smul] at hdag
  exact hdag

theorem IsPauliTriple.isAntiCommutingPair_XZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : IsAntiCommutingPair X Z :=
  ⟨h.1, h.2.2.1, by rw [h.mul_XZ, h.mul_ZX]⟩

theorem IsPauliTriple.isAntiCommutingPair_YZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) : IsAntiCommutingPair Y Z := by
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  have hdag := congrArg Matrix.conjTranspose h.mul_YZ
  rw [conjTranspose_mul, h.2.1.1.eq, h.2.2.1.1.eq, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, h.1.1.eq, neg_smul] at hdag
  rw [h.mul_YZ, hdag, neg_neg]

/-! ### Tripartite operator embeddings and matrix isometries -/

/-- A matrix `V` is an isometry if `Vᴴ * V = 1`. -/
@[expose] def IsMatrixIsometry {ι ι' : Type*} [DecidableEq ι] [Fintype ι']
    (V : Matrix ι' ι ℂ) : Prop :=
  Vᴴ * V = 1

theorem IsMatrixIsometry.conjTranspose_mul_self {ι ι' : Type*} [DecidableEq ι] [Fintype ι']
    {V : Matrix ι' ι ℂ} (hV : IsMatrixIsometry V) : Vᴴ * V = 1 :=
  hV

theorem IsMatrixIsometry.comp {ι ι' ι'' : Type*} [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    {V : Matrix ι' ι ℂ} {W : Matrix ι'' ι' ℂ}
    (hW : IsMatrixIsometry W) (hV : IsMatrixIsometry V) : IsMatrixIsometry (W * V) := by
  rw [IsMatrixIsometry, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW,
    Matrix.one_mul, hV]

theorem IsMatrixIsometry.kronecker {ι₁ ι₁' ι₂ ι₂' : Type*}
    [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₂] [Fintype ι₂']
    {V₁ : Matrix ι₁' ι₁ ℂ} {V₂ : Matrix ι₂' ι₂ ℂ}
    (h₁ : IsMatrixIsometry V₁) (h₂ : IsMatrixIsometry V₂) :
    IsMatrixIsometry (V₁ ⊗ₖ V₂) := by
  rw [IsMatrixIsometry, conjTranspose_kronecker, ← mul_kronecker_mul, h₁, h₂, one_kronecker_one]

theorem IsMatrixIsometry.one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMatrixIsometry (1 : Matrix ι ι ℂ) := by
  rw [IsMatrixIsometry, conjTranspose_one, Matrix.mul_one]

theorem IsMatrixIsometry.of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : IsMatrixIsometry U := by
  simpa [IsMatrixIsometry, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU

private theorem isometry_compl_idempotent {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {V : Matrix ι' ι ℂ} (hV : IsMatrixIsometry V) :
    ((1 : Matrix ι' ι' ℂ) - V * Vᴴ)ᴴ * ((1 : Matrix ι' ι' ℂ) - V * Vᴴ) =
      (1 : Matrix ι' ι' ℂ) - V * Vᴴ := by
  have h1 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, h1]
  abel

/-- Embed an operator on player 1 into the 3-party space `(ι₁ × ι₂) × ι₃`. -/
@[expose] def tripleOp1 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ⊗ₖ (1 : Matrix ι₃ ι₃ ℂ)

/-- Embed an operator on player 2 into the 3-party space `(ι₁ × ι₂) × ι₃`. -/
@[expose] def tripleOp2 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (B : Matrix ι₂ ι₂ ℂ) : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix ι₃ ι₃ ℂ)

/-- Embed an operator on player 3 into the 3-party space `(ι₁ × ι₂) × ι₃`. -/
@[expose] def tripleOp3 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (C : Matrix ι₃ ι₃ ℂ) : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) ⊗ₖ C

/-- The 3-party Kronecker product `(A ⊗ₖ B) ⊗ₖ C`. -/
@[expose] def tripleKron {ι₁ ι₁' ι₂ ι₂' ι₃ ι₃' : Type*}
    (A : Matrix ι₁' ι₁ ℂ) (B : Matrix ι₂' ι₂ ℂ) (C : Matrix ι₃' ι₃ ℂ) :
    Matrix ((ι₁' × ι₂') × ι₃') ((ι₁ × ι₂) × ι₃) ℂ :=
  (A ⊗ₖ B) ⊗ₖ C

theorem tripleKron_mul_tripleKron {ι₁ ι₁' ι₁'' ι₂ ι₂' ι₂'' ι₃ ι₃' ι₃'' : Type*}
    [Fintype ι₁'] [Fintype ι₂'] [Fintype ι₃']
    (A : Matrix ι₁'' ι₁' ℂ) (A' : Matrix ι₁' ι₁ ℂ)
    (B : Matrix ι₂'' ι₂' ℂ) (B' : Matrix ι₂' ι₂ ℂ)
    (C : Matrix ι₃'' ι₃' ℂ) (C' : Matrix ι₃' ι₃ ℂ) :
    tripleKron A B C * tripleKron A' B' C' = tripleKron (A * A') (B * B') (C * C') := by
  simp only [tripleKron, ← mul_kronecker_mul]

theorem conjTranspose_tripleKron {ι₁ ι₁' ι₂ ι₂' ι₃ ι₃' : Type*}
    (A : Matrix ι₁' ι₁ ℂ) (B : Matrix ι₂' ι₂ ℂ) (C : Matrix ι₃' ι₃ ℂ) :
    (tripleKron A B C)ᴴ = tripleKron Aᴴ Bᴴ Cᴴ := by
  simp only [tripleKron, conjTranspose_kronecker]

theorem tripleOp1_eq_tripleKron {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) A = tripleKron A 1 1 := rfl

theorem tripleOp2_eq_tripleKron {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (B : Matrix ι₂ ι₂ ℂ) :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) B = tripleKron 1 B 1 := rfl

theorem tripleOp3_eq_tripleKron {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (C : Matrix ι₃ ι₃ ℂ) :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) C = tripleKron 1 1 C := rfl

theorem tripleOp1_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] (A B : Matrix ι₁ ι₁ ℂ) :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) A * tripleOp1 B = tripleOp1 (A * B) := by
  simp only [tripleOp1, ← mul_kronecker_mul, Matrix.mul_one]

theorem tripleOp2_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype ι₃] [DecidableEq ι₃] (A B : Matrix ι₂ ι₂ ℂ) :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) A * tripleOp2 B = tripleOp2 (A * B) := by
  simp only [tripleOp2, ← mul_kronecker_mul, Matrix.mul_one]

theorem tripleOp3_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype ι₃] (A B : Matrix ι₃ ι₃ ℂ) :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) A * tripleOp3 B = tripleOp3 (A * B) := by
  simp only [tripleOp3, ← mul_kronecker_mul, Matrix.mul_one]

theorem tripleOp1_one {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) (1 : Matrix ι₁ ι₁ ℂ) = 1 := by
  simp only [tripleOp1, one_kronecker_one]

theorem tripleOp2_one {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  simp only [tripleOp2, one_kronecker_one]

theorem tripleOp3_one {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) (1 : Matrix ι₃ ι₃ ℂ) = 1 := by
  simp only [tripleOp3, one_kronecker_one]

theorem tripleOp1_zero {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃] :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) (0 : Matrix ι₁ ι₁ ℂ) = 0 := by
  simp only [tripleOp1, zero_kronecker]

theorem tripleOp2_zero {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃] :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) (0 : Matrix ι₂ ι₂ ℂ) = 0 := by
  simp only [tripleOp2, kronecker_zero, zero_kronecker]

theorem tripleOp3_zero {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) (0 : Matrix ι₃ ι₃ ℂ) = 0 := by
  simp only [tripleOp3, kronecker_zero]

theorem tripleOp1_add {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A B : Matrix ι₁ ι₁ ℂ) :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) (A + B) = tripleOp1 A + tripleOp1 B := by
  simp only [tripleOp1, add_kronecker]

theorem tripleOp2_add {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (A B : Matrix ι₂ ι₂ ℂ) :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) (A + B) = tripleOp2 A + tripleOp2 B := by
  simp only [tripleOp2, kronecker_add, add_kronecker]

theorem tripleOp3_add {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (A B : Matrix ι₃ ι₃ ℂ) :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) (A + B) = tripleOp3 A + tripleOp3 B := by
  simp only [tripleOp3, kronecker_add]

theorem tripleOp1_sub {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A B : Matrix ι₁ ι₁ ℂ) :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) (A - B) = tripleOp1 A - tripleOp1 B := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleOp1]; ring

theorem tripleOp2_sub {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (A B : Matrix ι₂ ι₂ ℂ) :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) (A - B) = tripleOp2 A - tripleOp2 B := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleOp2]; ring

theorem tripleOp3_sub {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (A B : Matrix ι₃ ι₃ ℂ) :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) (A - B) = tripleOp3 A - tripleOp3 B := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleOp3]; ring

theorem tripleOp1_smul {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (c : ℂ) (A : Matrix ι₁ ι₁ ℂ) :
    tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) (c • A) = c • tripleOp1 A := by
  simp only [tripleOp1, smul_kronecker]

theorem tripleOp2_smul {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (c : ℂ) (A : Matrix ι₂ ι₂ ℂ) :
    tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) (c • A) = c • tripleOp2 A := by
  simp only [tripleOp2, kronecker_smul, smul_kronecker]

theorem tripleOp3_smul {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (c : ℂ) (A : Matrix ι₃ ι₃ ℂ) :
    tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) (c • A) = c • tripleOp3 A := by
  simp only [tripleOp3, kronecker_smul]

theorem conjTranspose_tripleOp1 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) :
    (tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) A)ᴴ = tripleOp1 Aᴴ := by
  simp only [tripleOp1, conjTranspose_kronecker, conjTranspose_one]

theorem conjTranspose_tripleOp2 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (A : Matrix ι₂ ι₂ ℂ) :
    (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) A)ᴴ = tripleOp2 Aᴴ := by
  simp only [tripleOp2, conjTranspose_kronecker, conjTranspose_one]

theorem conjTranspose_tripleOp3 {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₃ ι₃ ℂ) :
    (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) A)ᴴ = tripleOp3 Aᴴ := by
  simp only [tripleOp3, conjTranspose_kronecker, conjTranspose_one]

theorem tripleOp1_apply {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₂] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) (p q : (ι₁ × ι₂) × ι₃) :
    tripleOp1 A p q =
      A p.1.1 q.1.1 * (if p.1.2 = q.1.2 then 1 else 0) * (if p.2 = q.2 then 1 else 0) := by
  rcases p with ⟨⟨p₁, p₂⟩, p₃⟩; rcases q with ⟨⟨q₁, q₂⟩, q₃⟩
  simp only [tripleOp1, kronecker_apply, Matrix.one_apply]

theorem tripleOp2_apply {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₃]
    (B : Matrix ι₂ ι₂ ℂ) (p q : (ι₁ × ι₂) × ι₃) :
    tripleOp2 B p q =
      (if p.1.1 = q.1.1 then 1 else 0) * B p.1.2 q.1.2 * (if p.2 = q.2 then 1 else 0) := by
  rcases p with ⟨⟨p₁, p₂⟩, p₃⟩; rcases q with ⟨⟨q₁, q₂⟩, q₃⟩
  simp only [tripleOp2, kronecker_apply, Matrix.one_apply]

theorem tripleOp3_apply {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (C : Matrix ι₃ ι₃ ℂ) (p q : (ι₁ × ι₂) × ι₃) :
    tripleOp3 C p q =
      (if p.1.1 = q.1.1 then 1 else 0) * (if p.1.2 = q.1.2 then 1 else 0) * C p.2 q.2 := by
  rcases p with ⟨⟨p₁, p₂⟩, p₃⟩; rcases q with ⟨⟨q₁, q₂⟩, q₃⟩
  simp only [tripleOp3, kronecker_apply, Matrix.one_apply]

theorem IsMatrixIsometry.tripleKron {ι₁ ι₁' ι₂ ι₂' ι₃ ι₃' : Type*}
    [DecidableEq ι₁] [Fintype ι₁'] [DecidableEq ι₂] [Fintype ι₂']
    [DecidableEq ι₃] [Fintype ι₃']
    {V₁ : Matrix ι₁' ι₁ ℂ} {V₂ : Matrix ι₂' ι₂ ℂ} {V₃ : Matrix ι₃' ι₃ ℂ}
    (h₁ : IsMatrixIsometry V₁) (h₂ : IsMatrixIsometry V₂) (h₃ : IsMatrixIsometry V₃) :
    IsMatrixIsometry (Papers.arxiv_1802_04926.tripleKron V₁ V₂ V₃) :=
  (h₁.kronecker h₂).kronecker h₃

/-- Star-algebra embedding of player 1's operators into the 3-party matrix algebra. -/
noncomputable def tripleOp1Hom {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] :
    Matrix ι₁ ι₁ ℂ →⋆ₐ[ℂ] Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  (kroneckerOne (κ := ι₃)).comp (kroneckerOne (κ := ι₂))

/-- Star-algebra embedding of player 2's operators into the 3-party matrix algebra. -/
noncomputable def tripleOp2Hom {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] :
    Matrix ι₂ ι₂ ℂ →⋆ₐ[ℂ] Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  (kroneckerOne (κ := ι₃)).comp (oneKronecker (ι := ι₁))

/-- Star-algebra embedding of player 3's operators into the 3-party matrix algebra. -/
noncomputable def tripleOp3Hom {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] :
    Matrix ι₃ ι₃ ℂ →⋆ₐ[ℂ] Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  oneKronecker (ι := ι₁ × ι₂)

theorem tripleOp1Hom_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] (A : Matrix ι₁ ι₁ ℂ) :
    tripleOp1Hom (ι₂ := ι₂) (ι₃ := ι₃) A = tripleOp1 A := by
  simp only [tripleOp1Hom, StarAlgHom.comp_apply, kroneckerOne_apply, tripleOp1]

theorem tripleOp2Hom_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] (B : Matrix ι₂ ι₂ ℂ) :
    tripleOp2Hom (ι₁ := ι₁) (ι₃ := ι₃) B = tripleOp2 B := by
  simp only [tripleOp2Hom, StarAlgHom.comp_apply, kroneckerOne_apply, oneKronecker_apply, tripleOp2]

theorem tripleOp3Hom_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] (C : Matrix ι₃ ι₃ ℂ) :
    tripleOp3Hom (ι₁ := ι₁) (ι₂ := ι₂) C = tripleOp3 C := by
  simp only [tripleOp3Hom, oneKronecker_apply, tripleOp3, one_kronecker_one]

theorem commute_tripleOp1_tripleOp2 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    Commute (tripleOp1 (ι₃ := ι₃) A) (tripleOp2 (ι₃ := ι₃) B) := by
  change tripleKron A 1 1 * tripleKron 1 B 1 = tripleKron 1 B 1 * tripleKron A 1 1
  simp only [tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul]

theorem commute_tripleOp1_tripleOp3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₃ ι₃ ℂ) :
    Commute (tripleOp1 (ι₂ := ι₂) A) (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) C) := by
  change tripleKron A 1 1 * tripleKron 1 1 C = tripleKron 1 1 C * tripleKron A 1 1
  simp only [tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul]

theorem commute_tripleOp2_tripleOp3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (B : Matrix ι₂ ι₂ ℂ) (C : Matrix ι₃ ι₃ ℂ) :
    Commute (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) B) (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) C) := by
  change tripleKron 1 B 1 * tripleKron 1 1 C = tripleKron 1 1 C * tripleKron 1 B 1
  simp only [tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul]

/-! ### Definition 2 (`def:isometry`): δ-isometric and δ-equivalent operators and states -/

/-- Definition 2 (`def:isometry`): `R` and `S` are `δ`-isometric with respect to a bipartite state
`ψ ∈ ℂ^{ιA} ⊗ ℂ^{ιB}` via isometry `V : ℂ^{ιA} → ℂ^{ιA'}` if
`‖((R - Vᴴ S V) ⊗ I_B) ψ‖ ≤ δ`. -/
@[expose] def IsOpIsometric {ιA ιA' ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιA'] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (δ : ℝ)
    (R : Matrix ιA ιA ℂ) (S : Matrix ιA' ιA' ℂ) (V : Matrix ιA' ιA ℂ) : Prop :=
  IsMatrixIsometry V ∧
    ‖(WithLp.toLp 2 (((R - Vᴴ * S * V) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (ιA × ιB))‖ ≤ δ

/-- Definition 2 (`def:isometry`): `R` and `S` are `δ`-equivalent with respect to `ψ` (`V = I`),
i.e., `‖((R - S) ⊗ I_B) ψ‖ ≤ δ`. -/
@[expose] def IsOpApprox {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (δ : ℝ) (R S : Matrix ιA ιA ℂ) : Prop :=
  ‖(WithLp.toLp 2 (((R - S) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp) :
    EuclideanSpace ℂ (ιA × ιB))‖ ≤ δ

/-- Definition 2 (`def:isometry`): bipartite states `ψ` and `φ` are `δ`-isometric via local
isometries `VA`, `VB` if `‖φ - (VA ⊗ VB) ψ‖ ≤ δ`. -/
@[expose] def IsStateIsometric {ιA ιA' ιB ιB' : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιA'] [Fintype ιB] [DecidableEq ιB] [Fintype ιB']
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (φ : EuclideanSpace ℂ (ιA' × ιB')) (δ : ℝ)
    (VA : Matrix ιA' ιA ℂ) (VB : Matrix ιB' ιB ℂ) : Prop :=
  IsMatrixIsometry VA ∧ IsMatrixIsometry VB ∧
    ‖φ - WithLp.toLp 2 ((VA ⊗ₖ VB) *ᵥ ψ.ofLp)‖ ≤ δ

/-- Definition 2 (`def:isometry`): states `ψ` and `φ` are `δ`-equivalent (`VA = VB = I`),
i.e., `‖φ - ψ‖ ≤ δ`. -/
@[expose] def IsStateApprox {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) (δ : ℝ) : Prop :=
  ‖φ - ψ‖ ≤ δ

/-- Tripartite `δ`-isometry of states `ψ` and `φ` via local isometries `V₁, V₂, V₃`. -/
@[expose] def IsStateIsometric3 {ι₁ ι₁' ι₂ ι₂' ι₃ ι₃' : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁']
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂']
    [Fintype ι₃] [DecidableEq ι₃] [Fintype ι₃']
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (φ : EuclideanSpace ℂ ((ι₁' × ι₂') × ι₃'))
    (δ : ℝ) (V₁ : Matrix ι₁' ι₁ ℂ) (V₂ : Matrix ι₂' ι₂ ℂ) (V₃ : Matrix ι₃' ι₃ ℂ) : Prop :=
  IsMatrixIsometry V₁ ∧ IsMatrixIsometry V₂ ∧ IsMatrixIsometry V₃ ∧
    ‖φ - WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ ψ.ofLp)‖ ≤ δ

/-- Player-1 `δ`-isometry of operators `R` and `S` on a tripartite state `ψ`. -/
@[expose] def IsOpIsometric3₁ {ι₁ ι₁' ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₁']
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (δ : ℝ)
    (R : Matrix ι₁ ι₁ ℂ) (S : Matrix ι₁' ι₁' ℂ) (V : Matrix ι₁' ι₁ ℂ) : Prop :=
  IsMatrixIsometry V ∧
    ‖(WithLp.toLp 2 (tripleOp1 (R - Vᴴ * S * V) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤ δ

/-- Player-2 `δ`-isometry of operators `R` and `S` on a tripartite state `ψ`. -/
@[expose] def IsOpIsometric3₂ {ι₁ ι₂ ι₂' ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₂'] [Fintype ι₃] [DecidableEq ι₃]
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (δ : ℝ)
    (R : Matrix ι₂ ι₂ ℂ) (S : Matrix ι₂' ι₂' ℂ) (V : Matrix ι₂' ι₂ ℂ) : Prop :=
  IsMatrixIsometry V ∧
    ‖(WithLp.toLp 2 (tripleOp2 (R - Vᴴ * S * V) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤ δ

/-- Player-3 `δ`-isometry of operators `R` and `S` on a tripartite state `ψ`. -/
@[expose] def IsOpIsometric3₃ {ι₁ ι₂ ι₃ ι₃' : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃] [Fintype ι₃']
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (δ : ℝ)
    (R : Matrix ι₃ ι₃ ℂ) (S : Matrix ι₃' ι₃' ℂ) (V : Matrix ι₃' ι₃ ℂ) : Prop :=
  IsMatrixIsometry V ∧
    ‖(WithLp.toLp 2 (tripleOp3 (R - Vᴴ * S * V) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤ δ

theorem IsOpApprox.refl {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) {δ : ℝ} (hδ : 0 ≤ δ) (R : Matrix ιA ιA ℂ) :
    IsOpApprox ψ δ R R := by
  simpa [IsOpApprox] using hδ

theorem IsOpApprox.trans {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} {δ₁ δ₂ : ℝ} {R S T : Matrix ιA ιA ℂ}
    (h₁ : IsOpApprox ψ δ₁ R S) (h₂ : IsOpApprox ψ δ₂ S T) :
    IsOpApprox ψ (δ₁ + δ₂) R T := by
  rw [IsOpApprox] at h₁ h₂ ⊢
  have hsplit : ((R - T) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp =
      ((R - S) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp +
      ((S - T) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp := by
    rw [← add_mulVec, ← add_kronecker, sub_add_sub_cancel]
  have htoLp : (WithLp.toLp 2 (((R - T) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (ιA × ιB)) =
      WithLp.toLp 2 (((R - S) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (((S - T) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ.ofLp) := by
    ext p; exact congrFun hsplit p
  rw [htoLp]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- Any coisometry `Vᴴ` (where `Vᴴ * V = 1`) is norm-nonincreasing. -/
theorem norm_conjTranspose_isometry_mulVec_le {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] {V : Matrix ι' ι ℂ} (hV : IsMatrixIsometry V)
    (w : EuclideanSpace ℂ ι') :
    ‖(WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ ι)‖ ≤ ‖w‖ := by
  classical
  have h1 : ‖(WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 =
      (star w.ofLp ⬝ᵥ ((V * Vᴴ) *ᵥ w.ofLp)).re := by
    have := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ ι))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at this
    rw [← this, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose]
  have hidem := isometry_compl_idempotent hV
  have h2 : ‖w‖ ^ 2 - (star w.ofLp ⬝ᵥ ((V * Vᴴ) *ᵥ w.ofLp)).re =
      ‖(WithLp.toLp 2 (((1 : Matrix ι' ι' ℂ) - V * Vᴴ) *ᵥ w.ofLp) : EuclideanSpace ℂ ι')‖ ^ 2 := by
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (((1 : Matrix ι' ι' ℂ) - V * Vᴴ) *ᵥ w.ofLp) : EuclideanSpace ℂ ι'))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hidem, sub_mulVec, one_mulVec,
      dotProduct_sub, Complex.sub_re]
    have hw := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq w)
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hw
    rw [hw]
  have hsq : ‖(WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [sq_nonneg
      ‖(WithLp.toLp 2 (((1 : Matrix ι' ι' ℂ) - V * Vᴴ) *ᵥ w.ofLp) : EuclideanSpace ℂ ι')‖]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Vᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ ι), norm_nonneg w]

/-- Bounding `‖(R - Vᴴ S V) ψ‖` by the intertwining distance `‖(V R - S V) ψ‖` when `V` is an
isometry. -/
theorem norm_mulVec_sub_conj_le_intertwine {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] {V : Matrix ι' ι ℂ} (hV : IsMatrixIsometry V)
    (R : Matrix ι ι ℂ) (S : Matrix ι' ι' ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 ((R - Vᴴ * S * V) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ι)‖ ≤
      ‖(WithLp.toLp 2 ((V * R - S * V) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ι')‖ := by
  have hfac : R - Vᴴ * S * V = Vᴴ * (V * R - S * V) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Vᴴ V R, hV, Matrix.one_mul, Matrix.mul_assoc]
  rw [hfac, ← mulVec_mulVec]
  exact norm_conjTranspose_isometry_mulVec_le hV (WithLp.toLp 2 ((V * R - S * V) *ᵥ ψ.ofLp))

/-! ### Three-player seeded nonlocal games and quantum strategies -/

/-- A three-player nonlocal game with private referee randomness (`seed`). -/
@[ext]
structure ThreePlayerGame (R Q₁ Q₂ Q₃ A₁ A₂ A₃ : Type*) where
  /-- Distribution of the referee's private seed. -/
  seed : PMF R
  /-- The triple of questions sent to the three players on seed `r`. -/
  query : R → Q₁ × Q₂ × Q₃
  /-- Acceptance predicate on seed `r` and answers `(a₁, a₂, a₃)`. -/
  accepts : R → A₁ → A₂ → A₃ → Bool

/-- A finite-dimensional tensor-product quantum strategy for a three-player game. -/
structure ThreePlayerStrategy (Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃ : Type*)
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] where
  /-- The shared unit state on `(ℂ^{ι₁} ⊗ ℂ^{ι₂}) ⊗ ℂ^{ι₃}`. -/
  state : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)
  /-- The shared state has unit norm. -/
  norm_state : ‖state‖ = 1
  /-- Player 1's POVM on each question. -/
  meas₁ : Q₁ → POVM A₁ ι₁
  /-- Player 2's POVM on each question. -/
  meas₂ : Q₂ → POVM A₂ ι₂
  /-- Player 3's POVM on each question. -/
  meas₃ : Q₃ → POVM A₃ ι₃

namespace ThreePlayerStrategy

variable {Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃ : Type*}
  [Fintype A₁] [Fintype A₂] [Fintype A₃]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- Joint answer distribution on questions `(q₁, q₂, q₃)`. -/
noncomputable def answers (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) : PMF ((A₁ × A₂) × A₃) :=
  (((S.meas₁ q₁).kronecker (S.meas₂ q₂)).kronecker (S.meas₃ q₃)).measure S.state S.norm_state

/-- Outcome probability `⟨ψ | E₁ ⊗ E₂ ⊗ E₃ | ψ⟩`. -/
noncomputable def prob (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) : ℝ :=
  (((S.meas₁ q₁).kronecker (S.meas₂ q₂)).kronecker (S.meas₃ q₃)).prob S.state ((a₁, a₂), a₃)

theorem prob_eq (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) :
    S.prob q₁ q₂ q₃ a₁ a₂ a₃ =
      (star S.state.ofLp ⬝ᵥ
        (tripleKron ((S.meas₁ q₁).effect a₁) ((S.meas₂ q₂).effect a₂)
          ((S.meas₃ q₃).effect a₃) *ᵥ S.state.ofLp)).re := by
  simp only [prob, POVM.prob, POVM.kronecker, tripleKron]

theorem prob_nonneg (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) :
    0 ≤ S.prob q₁ q₂ q₃ a₁ a₂ a₃ :=
  POVM.prob_nonneg _ _ _

theorem answers_apply (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) :
    S.answers q₁ q₂ q₃ ((a₁, a₂), a₃) = ENNReal.ofReal (S.prob q₁ q₂ q₃ a₁ a₂ a₃) :=
  POVM.measure_apply _ _ _ _

theorem sum_prob (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) :
    ∑ a₁, ∑ a₂, ∑ a₃, S.prob q₁ q₂ q₃ a₁ a₂ a₃ = 1 := by
  have h := (((S.meas₁ q₁).kronecker (S.meas₂ q₂)).kronecker (S.meas₃ q₃)).sum_prob S.state
  rw [S.norm_state, one_pow, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

/-- Naimark dilation embedding `ψ ↦ ψ ⊗ |a₁₀⟩ ⊗ |a₂₀⟩ ⊗ |a₃₀⟩`. -/
@[expose] def dilateEmbed [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    Matrix (((ι₁ × A₁) × (ι₂ × A₂)) × (ι₃ × A₃)) ((ι₁ × ι₂) × ι₃) ℂ :=
  tripleKron (ancillaEmbed a₁₀) (ancillaEmbed a₂₀) (ancillaEmbed a₃₀)

theorem isMatrixIsometry_dilateEmbed [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    IsMatrixIsometry (dilateEmbed (ι₁ := ι₁) (ι₂ := ι₂) (ι₃ := ι₃) a₁₀ a₂₀ a₃₀) :=
  IsMatrixIsometry.tripleKron (conjTranspose_ancillaEmbed_mul a₁₀)
    (conjTranspose_ancillaEmbed_mul a₂₀) (conjTranspose_ancillaEmbed_mul a₃₀)

/-- Naimark dilation of a three-player strategy to a projective strategy with identical
correlations, multiplying each local dimension by `Fintype.card Aᵢ`. -/
noncomputable def dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ (ι₁ × A₁) (ι₂ × A₂) (ι₃ × A₃) where
  state := WithLp.toLp 2 (dilateEmbed a₁₀ a₂₀ a₃₀ *ᵥ S.state.ofLp)
  norm_state := by
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (isMatrixIsometry_dilateEmbed a₁₀ a₂₀ a₃₀), S.norm_state]
  meas₁ q₁ := (S.meas₁ q₁).dilate a₁₀
  meas₂ q₂ := (S.meas₂ q₂).dilate a₂₀
  meas₃ q₃ := (S.meas₃ q₃).dilate a₃₀

/-- The dilated strategy's shared state is `(E₁ ⊗ E₂ ⊗ E₃) |ψ⟩`. -/
theorem dilate_state [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    (S.dilate a₁₀ a₂₀ a₃₀).state.ofLp =
      tripleKron (ancillaEmbed a₁₀) (ancillaEmbed a₂₀) (ancillaEmbed a₃₀) *ᵥ S.state.ofLp := by
  rfl

/-- Player 1's dilated measurement on `q₁`. -/
theorem dilate_meas₁ [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₁ : Q₁) :
    (S.dilate a₁₀ a₂₀ a₃₀).meas₁ q₁ = (S.meas₁ q₁).dilate a₁₀ := by
  rfl

/-- Player 2's dilated measurement on `q₂`. -/
theorem dilate_meas₂ [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₂ : Q₂) :
    (S.dilate a₁₀ a₂₀ a₃₀).meas₂ q₂ = (S.meas₂ q₂).dilate a₂₀ := by
  rfl

/-- Player 3's dilated measurement on `q₃`. -/
theorem dilate_meas₃ [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₃ : Q₃) :
    (S.dilate a₁₀ a₂₀ a₃₀).meas₃ q₃ = (S.meas₃ q₃).dilate a₃₀ := by
  rfl

theorem isProjective_meas₁_dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₁ : Q₁) :
    ((S.dilate a₁₀ a₂₀ a₃₀).meas₁ q₁).toMeasurement.IsProjective :=
  (S.meas₁ q₁).isProjective_dilate a₁₀

theorem isProjective_meas₂_dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₂ : Q₂) :
    ((S.dilate a₁₀ a₂₀ a₃₀).meas₂ q₂).toMeasurement.IsProjective :=
  (S.meas₂ q₂).isProjective_dilate a₂₀

theorem isProjective_meas₃_dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₃ : Q₃) :
    ((S.dilate a₁₀ a₂₀ a₃₀).meas₃ q₃).toMeasurement.IsProjective :=
  (S.meas₃ q₃).isProjective_dilate a₃₀

theorem prob_dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃)
    (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) :
    (S.dilate a₁₀ a₂₀ a₃₀).prob q₁ q₂ q₃ a₁ a₂ a₃ = S.prob q₁ q₂ q₃ a₁ a₂ a₃ := by
  rw [prob_eq, prob_eq]
  change (star (dilateEmbed a₁₀ a₂₀ a₃₀ *ᵥ S.state.ofLp) ⬝ᵥ
    (tripleKron (((S.meas₁ q₁).dilate a₁₀).effect a₁) (((S.meas₂ q₂).dilate a₂₀).effect a₂)
      (((S.meas₃ q₃).dilate a₃₀).effect a₃) *ᵥ (dilateEmbed a₁₀ a₂₀ a₃₀ *ᵥ S.state.ofLp))).re = _
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, dilateEmbed,
    conjTranspose_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron,
    POVM.compress_dilate, POVM.compress_dilate, POVM.compress_dilate]

theorem answers_dilate [DecidableEq A₁] [DecidableEq A₂] [DecidableEq A₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) (q₁ : Q₁) (q₂ : Q₂) (q₃ : Q₃) :
    (S.dilate a₁₀ a₂₀ a₃₀).answers q₁ q₂ q₃ = S.answers q₁ q₂ q₃ := by
  ext ⟨⟨a₁, a₂⟩, a₃⟩
  rw [answers_apply, answers_apply, prob_dilate]

end ThreePlayerStrategy

namespace ThreePlayerGame

variable {R Q₁ Q₂ Q₃ A₁ A₂ A₃ : Type*} (G : ThreePlayerGame R Q₁ Q₂ Q₃ A₁ A₂ A₃)

/-- Acceptance predicate on `(seed, ((a₁, a₂), a₃))`. -/
@[expose] def AcceptsRound : R × ((A₁ × A₂) × A₃) → Prop
  | (r, ((a₁, a₂), a₃)) => G.accepts r a₁ a₂ a₃ = true

/-- Winning probability of a three-player answer kernel `ans`. -/
noncomputable def answersWinProb (ans : Q₁ → Q₂ → Q₃ → PMF ((A₁ × A₂) × A₃)) : ℝ :=
  ((G.seed.bind fun r =>
      let q := G.query r
      (ans q.1 q.2.1 q.2.2).map fun a => (r, a)).toOuterMeasure
    {z | G.AcceptsRound z}).toReal

theorem answersWinProb_nonneg (ans : Q₁ → Q₂ → Q₃ → PMF ((A₁ × A₂) × A₃)) :
    0 ≤ G.answersWinProb ans :=
  ENNReal.toReal_nonneg

theorem answersWinProb_le_one (ans : Q₁ → Q₂ → Q₃ → PMF ((A₁ × A₂) × A₃)) :
    G.answersWinProb ans ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem answersWinProb_eq_sum [Fintype R] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    (ans : Q₁ → Q₂ → Q₃ → PMF ((A₁ × A₂) × A₃)) :
    G.answersWinProb ans =
      ∑ r, (G.seed r).toReal * ∑ a₁, ∑ a₂, ∑ a₃,
        if G.accepts r a₁ a₂ a₃ = true then
          (ans (G.query r).1 (G.query r).2.1 (G.query r).2.2 ((a₁, a₂), a₃)).toReal
        else 0 := by
  rw [answersWinProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    ← Finset.univ_product_univ, Finset.sum_product,
    ← Finset.univ_product_univ, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun a₃ _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, AcceptsRound]

theorem answersWinProb_bind_seed {I : Type*} [Fintype I] (law : PMF I)
    (condSeed : I → PMF R) (ans : Q₁ → Q₂ → Q₃ → PMF ((A₁ × A₂) × A₃)) :
    ({ G with seed := law.bind condSeed }).answersWinProb ans =
      ∑ i, (law i).toReal * ({ G with seed := condSeed i }).answersWinProb ans := by
  unfold answersWinProb
  rw [PMF.bind_bind, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  rfl

/-- Winning probability of a quantum strategy in `G`. -/
noncomputable def winProb {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) : ℝ :=
  G.answersWinProb S.answers

theorem winProb_nonneg {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) : 0 ≤ G.winProb S :=
  G.answersWinProb_nonneg S.answers

theorem winProb_le_one {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) : G.winProb S ≤ 1 :=
  G.answersWinProb_le_one S.answers

theorem winProb_eq_sum [Fintype R] {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) :
    G.winProb S =
      ∑ r, (G.seed r).toReal * ∑ a₁, ∑ a₂, ∑ a₃,
        if G.accepts r a₁ a₂ a₃ = true then
          S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃
        else 0 := by
  rw [winProb, answersWinProb_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun a₃ _ => ?_
  split_ifs
  · rw [S.answers_apply, ENNReal.toReal_ofReal (S.prob_nonneg _ _ _ _ _ _)]
  · rfl

theorem winProb_dilate {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    G.winProb (S.dilate a₁₀ a₂₀ a₃₀) = G.winProb S := by
  rw [winProb, winProb]
  congr 1
  funext q₁ q₂ q₃
  exact S.answers_dilate a₁₀ a₂₀ a₃₀ q₁ q₂ q₃

/-- Rejection probability of a quantum strategy in `G` written as a finite sum. -/
theorem one_sub_winProb_eq_sum [Fintype R] {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃) :
    1 - G.winProb S =
      ∑ r, (G.seed r).toReal * ∑ a₁, ∑ a₂, ∑ a₃,
        if G.accepts r a₁ a₂ a₃ = true then 0
        else S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃ := by
  have hsum_seed : ∑ r, (G.seed r).toReal = 1 := by
    have h1 := G.seed.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun r _ => G.seed.apply_ne_top r), h1, ENNReal.toReal_one]
  rw [winProb_eq_sum]
  have h1 : (1 : ℝ) = ∑ r, (G.seed r).toReal *
      ∑ a₁, ∑ a₂, ∑ a₃, S.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃ := by
    simp_rw [S.sum_prob, mul_one, hsum_seed]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub]
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun a₃ _ => ?_
  split_ifs <;> ring

private theorem posSemidef_finset_sum {α ι : Type*}
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Perturbing the shared state of a three-player strategy changes its winning probability in any
game by at most `2 * ‖ψ₁ - ψ₂‖`. -/
theorem abs_winProb_sub_le_two_mul_norm_sub [Finite R] {ι₁ ι₂ ι₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S₁ S₂ : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (hm₁ : S₁.meas₁ = S₂.meas₁) (hm₂ : S₁.meas₂ = S₂.meas₂) (hm₃ : S₁.meas₃ = S₂.meas₃) :
    |G.winProb S₁ - G.winProb S₂| ≤ 2 * ‖S₁.state - S₂.state‖ := by
  classical
  have : Fintype R := Fintype.ofFinite R
  rw [winProb_eq_sum, winProb_eq_sum, ← Finset.sum_sub_distrib]
  have hsum_seed : ∑ r, (G.seed r).toReal = 1 := by
    have h1 := G.seed.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun r _ => G.seed.apply_ne_top r), h1, ENNReal.toReal_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r : R,
      |(G.seed r).toReal * (∑ a₁, ∑ a₂, ∑ a₃,
          if G.accepts r a₁ a₂ a₃ = true then
            S₁.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃
          else 0) -
        (G.seed r).toReal * (∑ a₁, ∑ a₂, ∑ a₃,
          if G.accepts r a₁ a₂ a₃ = true then
            S₂.prob (G.query r).1 (G.query r).2.1 (G.query r).2.2 a₁ a₂ a₃
          else 0)| ≤
      (G.seed r).toReal * (2 * ‖S₁.state - S₂.state‖) := by
    intro r
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let q := G.query r
    let M : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
      ∑ a₁, ∑ a₂, ∑ a₃,
        if G.accepts r a₁ a₂ a₃ = true then
          tripleKron ((S₁.meas₁ q.1).effect a₁) ((S₁.meas₂ q.2.1).effect a₂)
            ((S₁.meas₃ q.2.2).effect a₃)
        else 0
    have hM_psd : M.PosSemidef := by
      refine posSemidef_finset_sum _ _ fun a₁ _ => posSemidef_finset_sum _ _ fun a₂ _ =>
        posSemidef_finset_sum _ _ fun a₃ _ => ?_
      split_ifs
      · exact (((S₁.meas₁ q.1).posSemidef a₁).kronecker
          ((S₁.meas₂ q.2.1).posSemidef a₂)).kronecker ((S₁.meas₃ q.2.2).posSemidef a₃)
      · exact PosSemidef.zero
    have h1M_psd : (1 - M).PosSemidef := by
      have htot : (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) =
          ∑ a₁, ∑ a₂, ∑ a₃, tripleKron ((S₁.meas₁ q.1).effect a₁)
            ((S₁.meas₂ q.2.1).effect a₂) ((S₁.meas₃ q.2.2).effect a₃) := by
        have hk := (((S₁.meas₁ q.1).kronecker (S₁.meas₂ q.2.1)).kronecker
          (S₁.meas₃ q.2.2)).sum_effect
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hk
        simpa only [POVM.kronecker, tripleKron] using hk.symm
      have hdiff : (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) - M =
          ∑ a₁, ∑ a₂, ∑ a₃,
            if G.accepts r a₁ a₂ a₃ = true then 0
            else tripleKron ((S₁.meas₁ q.1).effect a₁) ((S₁.meas₂ q.2.1).effect a₂)
              ((S₁.meas₃ q.2.2).effect a₃) := by
        rw [htot]
        dsimp only [M]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun a₃ _ => ?_
        split_ifs
        · exact sub_self _
        · exact sub_zero _
      rw [hdiff]
      refine posSemidef_finset_sum _ _ fun a₁ _ => posSemidef_finset_sum _ _ fun a₂ _ =>
        posSemidef_finset_sum _ _ fun a₃ _ => ?_
      split_ifs
      · exact PosSemidef.zero
      · exact (((S₁.meas₁ q.1).posSemidef a₁).kronecker
          ((S₁.meas₂ q.2.1).posSemidef a₂)).kronecker ((S₁.meas₃ q.2.2).posSemidef a₃)
    have hsum_eq : ∀ ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃),
        (∑ a₁, ∑ a₂, ∑ a₃,
          if G.accepts r a₁ a₂ a₃ = true then
            (star ψ.ofLp ⬝ᵥ (tripleKron ((S₁.meas₁ q.1).effect a₁)
              ((S₁.meas₂ q.2.1).effect a₂) ((S₁.meas₃ q.2.2).effect a₃) *ᵥ ψ.ofLp)).re
          else 0) = (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re := by
      intro ψ
      simp only [M, sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun a₃ _ => ?_
      split_ifs
      · rfl
      · simp only [zero_mulVec, dotProduct_zero, Complex.zero_re]
    have h1 := hsum_eq S₁.state
    have h2 := hsum_eq S₂.state
    simp only [ThreePlayerStrategy.prob_eq, hm₁, hm₂, hm₃] at h1 h2 ⊢
    rw [show (∑ a₁, ∑ a₂, ∑ a₃, if G.accepts r a₁ a₂ a₃ = true then
          (star S₁.state.ofLp ⬝ᵥ (tripleKron ((S₂.meas₁ q.1).effect a₁)
            ((S₂.meas₂ q.2.1).effect a₂) ((S₂.meas₃ q.2.2).effect a₃) *ᵥ S₁.state.ofLp)).re
        else 0) = (star S₁.state.ofLp ⬝ᵥ (M *ᵥ S₁.state.ofLp)).re by
          simpa only [hm₁, hm₂, hm₃] using h1,
      show (∑ a₁, ∑ a₂, ∑ a₃, if G.accepts r a₁ a₂ a₃ = true then
          (star S₂.state.ofLp ⬝ᵥ (tripleKron ((S₂.meas₁ q.1).effect a₁)
            ((S₂.meas₂ q.2.1).effect a₂) ((S₂.meas₃ q.2.2).effect a₃) *ᵥ S₂.state.ofLp)).re
        else 0) = (star S₂.state.ofLp ⬝ᵥ (M *ᵥ S₂.state.ofLp)).re by
          simpa only [hm₁, hm₂, hm₃] using h2]
    let u := S₁.state
    let v := S₂.state
    let A := CFC.sqrt M
    have hM_nonneg : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM_psd
    have hAA : Aᴴ * A = M := by
      have hA_sa : Aᴴ = A := by
        simpa [Matrix.star_eq_conjTranspose] using (CFC.sqrt_nonneg M).isSelfAdjoint.star_eq
      rw [hA_sa, CFC.sqrt_mul_sqrt_self M hM_nonneg]
    have hform : ∀ x : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃),
        (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re =
          ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ^ 2 := by
      intro x
      have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
        (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)))
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
      rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hAA]
    have hnormA : ∀ x : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃),
        ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤ ‖x‖ := by
      intro x
      have hge := (Complex.nonneg_iff.mp (h1M_psd.dotProduct_mulVec_nonneg x.ofLp)).1
      rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at hge
      have hx := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq x)
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hx
      rw [hx, hform x] at hge
      nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)),
        norm_nonneg x]
    rw [hform u, hform v]
    let au : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := WithLp.toLp 2 (A *ᵥ u.ofLp)
    let av : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := WithLp.toLp 2 (A *ᵥ v.ofLp)
    have hau : ‖au‖ ≤ 1 := (hnormA u).trans_eq S₁.norm_state
    have hav : ‖av‖ ≤ 1 := (hnormA v).trans_eq S₂.norm_state
    have hdiff_eq : au - av = WithLp.toLp 2 (A *ᵥ (u - v).ofLp) := by
      ext p; change (A *ᵥ u.ofLp) p - (A *ᵥ v.ofLp) p = (A *ᵥ (u.ofLp - v.ofLp)) p
      rw [mulVec_sub]; rfl
    have hsub_le : |‖au‖ - ‖av‖| ≤ ‖u - v‖ := by
      calc |‖au‖ - ‖av‖| ≤ ‖au - av‖ := abs_norm_sub_norm_le au av
        _ = ‖(WithLp.toLp 2 (A *ᵥ (u - v).ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ := by
            rw [hdiff_eq]
        _ ≤ ‖u - v‖ := hnormA (u - v)
    have hsq_diff : |‖au‖ ^ 2 - ‖av‖ ^ 2| = (‖au‖ + ‖av‖) * |‖au‖ - ‖av‖| := by
      rw [show ‖au‖ ^ 2 - ‖av‖ ^ 2 = (‖au‖ + ‖av‖) * (‖au‖ - ‖av‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg au) (norm_nonneg av))]
    rw [hsq_diff]
    calc (‖au‖ + ‖av‖) * |‖au‖ - ‖av‖| ≤ (1 + 1) * ‖u - v‖ :=
          mul_le_mul (add_le_add hau hav) hsub_le (abs_nonneg _) (by norm_num)
      _ = 2 * ‖u - v‖ := by ring
  calc ∑ r, |(G.seed r).toReal * _ - (G.seed r).toReal * _|
      ≤ ∑ r, (G.seed r).toReal * (2 * ‖S₁.state - S₂.state‖) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = (∑ r, (G.seed r).toReal) * (2 * ‖S₁.state - S₂.state‖) := by rw [← Finset.sum_mul]
    _ = 2 * ‖S₁.state - S₂.state‖ := by rw [hsum_seed, one_mul]

end ThreePlayerGame

/-! ### Extending a projective POVM through an isometry -/

/-- Extend a POVM `M` on `ι` to `ι'` along an isometry `W : Matrix ι' ι ℂ`, placing the
complementary projection `1 - W * Wᴴ` on the distinguished outcome `a₀`. -/
noncomputable def povmExtendIsometry {A ι ι' : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (M : POVM A ι) (W : Matrix ι' ι ℂ) (hW : IsMatrixIsometry W) (a₀ : A) : POVM A ι' where
  effect a := W * M.effect a * Wᴴ + if a = a₀ then (1 - W * Wᴴ) else 0
  posSemidef a := by
    have h1 : (W * M.effect a * Wᴴ).PosSemidef := by
      have := (M.posSemidef a).mul_mul_conjTranspose_same W
      simpa only [Matrix.mul_assoc] using this
    split_ifs
    · have h2 : (1 - W * Wᴴ).PosSemidef := by
        rw [← isometry_compl_idempotent hW]
        exact posSemidef_conjTranspose_mul_self _
      exact h1.add h2
    · simpa using h1
  sum_effect := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have hsum : ∑ a, W * M.effect a * Wᴴ = W * (∑ a, M.effect a) * Wᴴ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum, M.sum_effect, Matrix.mul_one]
    abel

theorem povmExtendIsometry_mul {A ι ι' : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (M : POVM A ι) (W : Matrix ι' ι ℂ) (hW : IsMatrixIsometry W) (a₀ a : A) :
    (povmExtendIsometry M W hW a₀).effect a * W = W * M.effect a := by
  change (W * M.effect a * Wᴴ + if a = a₀ then 1 - W * Wᴴ else 0) * W = W * M.effect a
  rw [Matrix.add_mul, Matrix.mul_assoc (W * M.effect a) Wᴴ W, hW, Matrix.mul_one]
  split_ifs
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self, add_zero]
  · rw [Matrix.zero_mul, add_zero]

theorem povmExtendIsometry_compress {A ι ι' : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (M : POVM A ι) (W : Matrix ι' ι ℂ) (hW : IsMatrixIsometry W) (a₀ a : A) :
    Wᴴ * (povmExtendIsometry M W hW a₀).effect a * W = M.effect a := by
  rw [Matrix.mul_assoc, povmExtendIsometry_mul, ← Matrix.mul_assoc, hW, Matrix.one_mul]

theorem isProjective_povmExtendIsometry {A ι ι' : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {M : POVM A ι} (hM : M.toMeasurement.IsProjective)
    (W : Matrix ι' ι ℂ) (hW : IsMatrixIsometry W) (a₀ : A) :
    (povmExtendIsometry M W hW a₀).toMeasurement.IsProjective := by
  intro a
  have hMa : M.effect a * M.effect a = M.effect a := hM a
  change (W * M.effect a * Wᴴ + if a = a₀ then 1 - W * Wᴴ else 0) *
      (W * M.effect a * Wᴴ + if a = a₀ then 1 - W * Wᴴ else 0) =
    W * M.effect a * Wᴴ + if a = a₀ then 1 - W * Wᴴ else 0
  have h1 : (W * M.effect a * Wᴴ) * (W * M.effect a * Wᴴ) = W * M.effect a * Wᴴ := by
    calc (W * M.effect a * Wᴴ) * (W * M.effect a * Wᴴ)
        = W * M.effect a * (Wᴴ * W) * M.effect a * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (M.effect a * M.effect a) * Wᴴ := by
          rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * M.effect a * Wᴴ := by rw [hMa]
  have h2 : (W * M.effect a * Wᴴ) * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (W * M.effect a),
      ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, sub_self]
  have h3 : (1 - W * Wᴴ) * (W * M.effect a * Wᴴ) = 0 := by
    rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc W (M.effect a), Matrix.mul_assoc W Wᴴ,
      ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, sub_self]
  have h4 : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    have hhh := isometry_compl_idempotent hW
    rwa [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose] at hhh
  split_ifs
  · rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
  · simp only [add_zero, h1]

/-! ### Extracting a normalized ancilla state from a near-target-projection vector -/

/-- If a unit state `ψ ∈ ℂ^{Q} ⊗ ℂ^{J}` satisfies `‖(pureState φ ⊗ 1) ψ - ψ‖ ≤ δ` for a unit
vector `φ ∈ ℂ^{Q}`, then there exists a unit ancilla state `ψ' ∈ ℂ^{J}` such that
`‖prodState φ ψ' - ψ‖ ≤ 2 * δ`. -/
theorem exists_ancilla_of_norm_pureState_kronecker_sub_le {Q J : Type*}
    [Fintype Q] [Fintype J] [DecidableEq J] [Nonempty J]
    (φ : EuclideanSpace ℂ Q) (hφ : ‖φ‖ = 1)
    (ψ : EuclideanSpace ℂ (Q × J)) (hψ : ‖ψ‖ = 1) {δ : ℝ}
    (hδ : ‖(WithLp.toLp 2 (((pureState φ ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ ψ.ofLp) - ψ.ofLp) :
      EuclideanSpace ℂ (Q × J))‖ ≤ δ) :
    ∃ ψ' : EuclideanSpace ℂ J, ‖ψ'‖ = 1 ∧ ‖prodState φ ψ' - ψ‖ ≤ 2 * δ := by
  let χ : EuclideanSpace ℂ J := WithLp.toLp 2 fun j => ∑ q, star (φ.ofLp q) * ψ.ofLp (q, j)
  have hproj : (WithLp.toLp 2 ((pureState φ ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (Q × J)) = prodState φ χ := by
    ext ⟨q, j⟩
    rw [prodState_apply]
    change ((pureState φ ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ ψ.ofLp) (q, j) = φ.ofLp q * χ.ofLp j
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, pureState_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, χ, mul_assoc, ← Finset.mul_sum]
  have hdist : ‖prodState φ χ - ψ‖ ≤ δ := by
    convert hδ using 2
    rw [← hproj]
    ext p; rfl
  have hnorm_chi : ‖prodState φ χ‖ = ‖χ‖ := by
    rw [norm_prodState, hφ, one_mul]
  by_cases hχ : ‖χ‖ = 0
  · obtain ⟨j₀⟩ := ‹Nonempty J›
    refine ⟨ket j₀, norm_ket j₀, ?_⟩
    have h1 : 1 ≤ δ := by
      have := abs_norm_sub_norm_le (prodState φ χ) ψ
      rw [hnorm_chi, hχ, hψ] at this
      have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
      linarith
    calc ‖prodState φ (ket j₀) - ψ‖ ≤ ‖prodState φ (ket j₀)‖ + ‖ψ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_prodState, hφ, norm_ket, hψ]; norm_num
      _ ≤ 2 * δ := by linarith
  · have hpos : 0 < ‖χ‖ := lt_of_le_of_ne (norm_nonneg χ) (Ne.symm hχ)
    let ψ' : EuclideanSpace ℂ J := (((‖χ‖⁻¹ : ℝ) : ℂ)) • χ
    have hψ'_norm : ‖ψ'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    refine ⟨ψ', hψ'_norm, ?_⟩
    have hscale : ‖prodState φ ψ' - prodState φ χ‖ = |1 - ‖χ‖| := by
      have hsub : prodState φ ψ' - prodState φ χ =
          ((((‖χ‖⁻¹ : ℝ) - 1 : ℝ) : ℂ)) • prodState φ χ := by
        ext ⟨q, j⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, prodState_apply, ψ', smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_chi]
      have hmul : |‖χ‖⁻¹ - 1| * ‖χ‖ = |(‖χ‖⁻¹ - 1) * ‖χ‖| := by
        rw [abs_mul, abs_of_pos hpos]
      rw [hmul, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    have h1sub : |1 - ‖χ‖| ≤ δ := by
      have := abs_norm_sub_norm_le ψ (prodState φ χ)
      rw [hψ, hnorm_chi, norm_sub_rev] at this
      exact this.trans hdist
    calc ‖prodState φ ψ' - ψ‖
        = ‖(prodState φ ψ' - prodState φ χ) + (prodState φ χ - ψ)‖ := by abel_nf
      _ ≤ ‖prodState φ ψ' - prodState φ χ‖ + ‖prodState φ χ - ψ‖ := norm_add_le _ _
      _ = |1 - ‖χ‖| + ‖prodState φ χ - ψ‖ := by rw [hscale]
      _ ≤ δ + δ := add_le_add h1sub hdist
      _ = 2 * δ := by ring

/-! ### Reusable algebraic and approximation helpers for rigidity proofs -/

/-- Linearity of `tripleKron` under subtraction in the first slot. -/
theorem tripleKron_sub_left {m₁ n₁ m₂ n₂ m₃ n₃ : Type*}
    (A₁ B₁ : Matrix m₁ n₁ ℂ) (A₂ : Matrix m₂ n₂ ℂ) (A₃ : Matrix m₃ n₃ ℂ) :
    tripleKron (A₁ - B₁) A₂ A₃ = tripleKron A₁ A₂ A₃ - tripleKron B₁ A₂ A₃ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [tripleKron, kronecker_apply, Matrix.sub_apply]
  ring

/-- Linearity of `tripleKron` under subtraction in the second slot. -/
theorem tripleKron_sub_mid {m₁ n₁ m₂ n₂ m₃ n₃ : Type*}
    (A₁ : Matrix m₁ n₁ ℂ) (A₂ B₂ : Matrix m₂ n₂ ℂ) (A₃ : Matrix m₃ n₃ ℂ) :
    tripleKron A₁ (A₂ - B₂) A₃ = tripleKron A₁ A₂ A₃ - tripleKron A₁ B₂ A₃ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [tripleKron, kronecker_apply, Matrix.sub_apply]
  ring

/-- Linearity of `tripleKron` under subtraction in the third slot. -/
theorem tripleKron_sub_right {m₁ n₁ m₂ n₂ m₃ n₃ : Type*}
    (A₁ : Matrix m₁ n₁ ℂ) (A₂ : Matrix m₂ n₂ ℂ) (A₃ B₃ : Matrix m₃ n₃ ℂ) :
    tripleKron A₁ A₂ (A₃ - B₃) = tripleKron A₁ A₂ A₃ - tripleKron A₁ A₂ B₃ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [tripleKron, kronecker_apply, Matrix.sub_apply]
  ring

/-- A projective two-outcome POVM defines a binary observable `M.observable`. -/
theorem povm_projective_isBinaryObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM Bool κ) (hM : M.toMeasurement.IsProjective) : IsBinaryObs M.observable := by
  refine ⟨(M.posSemidef false).isHermitian.sub (M.posSemidef true).isHermitian, ?_⟩
  have h0 : M.effect false * M.effect false = M.effect false := hM false
  have h1 : M.effect true * M.effect true = M.effect true := hM true
  have hsum : M.effect false + M.effect true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using M.sum_effect
  have h01 : M.effect false * M.effect true = 0 := by
    have h := congrArg (M.effect false * ·) hsum
    rw [mul_add, Matrix.mul_one, h0] at h
    exact add_eq_left.mp h
  have h10 : M.effect true * M.effect false = 0 := by
    have h := congrArg (· * M.effect false) hsum
    rw [add_mul, Matrix.one_mul, h0] at h
    exact add_eq_left.mp h
  change (M.effect false - M.effect true) * (M.effect false - M.effect true) = 1
  rw [sub_mul, mul_sub, mul_sub, h0, h1, h01, h10, sub_zero, zero_sub, sub_neg_eq_add, hsum]

/-- Compressing a dilated binary POVM observable recovers the original observable. -/
theorem compress_dilate_observable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM Bool κ) :
    (ancillaEmbed false)ᴴ * (M.dilate false).observable * ancillaEmbed false = M.observable := by
  change (ancillaEmbed false)ᴴ * ((M.dilate false).effect false - (M.dilate false).effect true) *
    ancillaEmbed false = M.effect false - M.effect true
  rw [Matrix.mul_sub, Matrix.sub_mul, POVM.compress_dilate, POVM.compress_dilate]

/-- The `+1` eigenprojector `(1 + M)/2` of a binary observable is a contraction. -/
theorem signProj_false_contr {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : IsBinaryObs M) :
    star ((2⁻¹ : ℂ) • (1 + M)) * ((2⁻¹ : ℂ) • (1 + M)) ≤ 1 := by
  have hP : (2⁻¹ : ℂ) • (1 + M) = signProj M false := by simp [signProj, signVal]
  rw [hP, (isSelfAdjoint_signProj hM.isSelfAdjoint false).star_eq,
    signProj_mul_self hM.2 false]
  have h1 : 0 ≤ signProj M true :=
    nonneg_of_isSelfAdjoint_of_mul_self (isSelfAdjoint_signProj hM.isSelfAdjoint true)
      (signProj_mul_self hM.2 true)
  have hsum := signProj_add_signProj_not M false
  rw [Bool.not_false] at hsum
  rw [← sub_nonneg, ← hsum]
  simpa [add_sub_cancel_left] using h1

/-- If a binary observable has expectation `≥ 1 - η` on a unit vector `ψ`, then
`‖(M - 1) ψ‖ ≤ √(2 η)`. -/
theorem norm_sub_one_le_of_re_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {M : Matrix ι ι ℂ} (hM : IsBinaryObs M)
    {η : ℝ} (hη : 1 - η ≤ (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re) :
    (AlgState.vector ψ hψ).norm (M - 1) ≤ Real.sqrt (2 * η) := by
  have hsq : (AlgState.vector ψ hψ).norm (M - 1) ^ 2 =
      2 - 2 * (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re := by
    have h := (AlgState.vector ψ hψ).norm_sub_sq_eq_of_mul_self hM.isSelfAdjoint
      (IsSelfAdjoint.one _) hM.2 (Matrix.mul_one 1)
    rw [Matrix.mul_one, AlgState.vector_apply] at h
    exact h
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Right-multiplying a tripartite operator by local unitaries on factors whose left matrices
satisfy `(M * U)ᴴ * (M * U) = Mᴴ * M` preserves Euclidean norm. -/
theorem norm_tripleKron_right_unitary_eq {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (A : Matrix κ₁ ι₁ ℂ) (B : Matrix κ₂ ι₂ ℂ) (C : Matrix κ₃ ι₃ ℂ)
    (U₁ : Matrix ι₁ ι₁ ℂ) (U₂ : Matrix ι₂ ι₂ ℂ) (U₃ : Matrix ι₃ ι₃ ℂ)
    (h1 : (A * U₁)ᴴ * (A * U₁) = Aᴴ * A)
    (h2 : (B * U₂)ᴴ * (B * U₂) = Bᴴ * B)
    (h3 : (C * U₃)ᴴ * (C * U₃) = Cᴴ * C)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ (tripleKron U₁ U₂ U₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ =
    ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := by
  have hsq : ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ (tripleKron U₁ U₂ U₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 := by
    have hL := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (tripleKron A B C *ᵥ (tripleKron U₁ U₂ U₃ *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)))
    have hR := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (tripleKron A B C *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hL hR
    rw [← hL, ← hR, mulVec_mulVec, star_mulVec, star_mulVec, ← dotProduct_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, tripleKron_mul_tripleKron,
      conjTranspose_tripleKron, conjTranspose_tripleKron, tripleKron_mul_tripleKron,
      tripleKron_mul_tripleKron, h1, h2, h3]
  have hn1 : 0 ≤ ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ (tripleKron U₁ U₂ U₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖(WithLp.toLp 2 (tripleKron A B C *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := norm_nonneg _
  nlinarith

/-- Right-multiplying an isometry by a binary observable preserves `Wᴴ * W`. -/
theorem conj_iso_mul_bin {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {W : Matrix κ ι ℂ} {U : Matrix ι ι ℂ} (hW : IsMatrixIsometry W) (hU : IsBinaryObs U) :
    (W * U)ᴴ * (W * U) = Wᴴ * W := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul,
    hU.1.eq, hU.2]

/-- Elementary square-root comparison `a^2 = (1/2) b^2 ∧ 0 ≤ b ≤ c → a ≤ c`. -/
theorem le_of_sq_le_half_sq {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h1 : a ^ 2 = (1 / 2 : ℝ) * b ^ 2) (h2 : b ≤ c) (hb : 0 ≤ b) : a ≤ c := by
  have := pow_le_pow_left₀ hb h2 2
  nlinarith [sq_nonneg a, sq_nonneg c]

end Papers.arxiv_1802_04926
