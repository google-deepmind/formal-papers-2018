module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_1803_04916.ContinuousModel
public import Papers.arxiv_1803_04916.DiscreteModel

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hilbert Space Operators, Maassen–Uffink Bounds, and Non-Commutativity

Formalizes Sections 3.E and 4.D of Luca Curcuraci, *"On non-commutativity in quantum theory (II):
toy models for non-commutative kinematics"* (`arXiv:1803.04916v2`,
`b2.tex`), adapted from CC0 1.0
(`https://creativecommons.org/publicdomain/zero/1.0/`). Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Main declarations: `finrank_particleHilbertSpace_eq_sq`, `nonempty_unitaryEquiv_of_card_eq`,
`diagObservableOp`, `conjugatedObservableOp`, `isSelfAdjoint_diagObservableOp`,
`isSelfAdjoint_conjugatedObservableOp`, `diagObservableOp_eq_sum_rankOne`,
`conjugatedObservableOp_eq_sum_rankOne`, `bornPositionProb`, `bornVelocityProb`,
`maxBasisOverlap`, `neg_two_mul_log_maxBasisOverlap_le_basis_entropy`,
`basis_entropic_uncertainty_of_maxBasisOverlap_le`, `maxBasisOverlap_lt_one_of_basis_entropy_pos`,
`inner_commutator_diagObservableOp`, `diagObservableOp_conjugatedObservableOp_ne_comm`,
`diagObservableOp_conjugatedObservableOp_ne_comm_of_basis_entropy_pos`, `rotFin2PiDiv3`,
`rotFin2PiDiv3_entropic_uncertainty`, `exists_rotFin2_maxBasisOverlap_gt_exp_neg_half_binEntropy`,
`inner_conjugatedObservableOp_eq_sum_bornVelocityProb`,
`re_inner_conjugatedObservableOp_eq_sum_bornVelocityProb`, `quantumInterferenceTerm`,
`bornVelocityProb_eq_classical_add_quantumInterference`,
`quantumInterferenceTerm_eq_velocityInterference`, `discretizedPositionOp`,
`discretizedVelocityOp`, `prob_discretizedBoundedRV_eq_re_inner_rankOne`,
`discretizedPositionOp_discretizedVelocityOp_ne_comm`,
`discretizedPositionOp_discretizedVelocityOp_ne_comm_of_basis_entropy_pos`.

Source erratum (Section 3.E Eq. (21), `b2.tex` lines 793–800): Eq. (21) asserts
$\max_{x,v} |\langle x \mid v \rangle| \le e^{-D/2} < 1$ from $H(X_N) + H(V_N) \ge D > 0$.
While $D > 0$ forces $\max_{x,v} |\langle x \mid v \rangle| < 1$, Maassen–Uffink gives only the
converse. For `rotFin2PiDiv3`, basis states have $H_X + H_V = h_2(1/4) =: D > 0$ and all unit
states satisfy $H_X + H_V \ge 1/3$, yet $\max_{x,v} |\langle x \mid v \rangle| = \sqrt{3/4} >
e^{-D/2}, e^{-1/6}$.
-/

@[expose] public section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Papers.arxiv_1803_04916

/-! ### Dimension, Unitary Equivalence, and Self-Adjoint Observables -/

/-- When $\Omega_X$ has cardinality $M^2$, `EuclideanSpace ℂ Ω_X` has dimension $M^2$. -/
theorem finrank_particleHilbertSpace_eq_sq {Ω_X : Type*} [Fintype Ω_X] {M : ℕ}
    (hcard : Fintype.card Ω_X = M ^ 2) : Module.finrank ℂ (EuclideanSpace ℂ Ω_X) = M ^ 2 := by
  rw [finrank_euclideanSpace, hcard]

/-- Finite spaces $\Omega_V$ and $\Omega_X$ of equal cardinality are unitarily equivalent. -/
theorem nonempty_unitaryEquiv_of_card_eq {Ω_X Ω_V : Type*} [Fintype Ω_X] [Fintype Ω_V]
    (hcard : Fintype.card Ω_V = Fintype.card Ω_X) :
    Nonempty (EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) :=
  ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivOfCardEq hcard)⟩

section Observables
variable {Ω_X Ω_V : Type*} [Fintype Ω_X]

/-- Diagonal observable $\hat{X} = \sum_x \mathrm{val}(x) |x\rangle\langle x|$. -/
noncomputable def diagObservableOp (val : Ω_X → ℝ) :
    EuclideanSpace ℂ Ω_X →L[ℂ] EuclideanSpace ℂ Ω_X :=
  LinearMap.toContinuousLinearMap ⟨⟨fun ψ ↦ WithLp.toLp 2 (fun x ↦ (val x : ℂ) * ψ.ofLp x),
    fun _ _ ↦ by ext x; simp [mul_add]⟩, fun _ _ ↦ by ext x; simp [mul_left_comm]⟩
lemma diagObservableOp_def (val : Ω_X → ℝ) : diagObservableOp val =
    LinearMap.toContinuousLinearMap ⟨⟨fun ψ ↦ WithLp.toLp 2 (fun x ↦ (val x : ℂ) * ψ.ofLp x),
      fun _ _ ↦ by ext x; simp [mul_add]⟩, fun _ _ ↦ by ext x; simp [mul_left_comm]⟩ := rfl
@[simp, grind =] lemma diagObservableOp_apply (val : Ω_X → ℝ) (ψ : EuclideanSpace ℂ Ω_X)
    (x : Ω_X) : diagObservableOp val ψ x = (val x : ℂ) * ψ x := rfl
/-- Standard basis vector $|a\rangle$ is an eigenvector of `diagObservableOp val`. -/
@[simp, grind =] theorem diagObservableOp_single [DecidableEq Ω_X] (val : Ω_X → ℝ) (a : Ω_X) :
    diagObservableOp val (EuclideanSpace.single a 1) =
      (val a : ℂ) • EuclideanSpace.single a 1 := by
  ext x; simp only [diagObservableOp_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]
/-- Rank-one spectral decomposition of `diagObservableOp val`. -/
theorem diagObservableOp_eq_sum_rankOne [DecidableEq Ω_X] (val : Ω_X → ℝ) :
    diagObservableOp val = ∑ x : Ω_X, (val x : ℂ) •
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single x 1) (EuclideanSpace.single x 1) := by
  ext ψ a; simp [EuclideanSpace.inner_single_left, Pi.single_apply]
/-- For any real eigenvalue assignment `val`, `diagObservableOp val` is self-adjoint. -/
theorem isSelfAdjoint_diagObservableOp (val : Ω_X → ℝ) :
    IsSelfAdjoint (diagObservableOp val) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun ψ φ ↦ by
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, diagObservableOp_apply,
      RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

variable [Fintype Ω_V]
/-- Unitary-conjugated observable $\hat{U}\, \mathrm{diagObservableOp}\, \hat{U}^*$. -/
noncomputable def conjugatedObservableOp
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ) :
    EuclideanSpace ℂ Ω_X →L[ℂ] EuclideanSpace ℂ Ω_X :=
  (U.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L diagObservableOp val ∘L
    (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _)
lemma conjugatedObservableOp_def
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ) :
    conjugatedObservableOp U val = (U.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      diagObservableOp val ∘L (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _) := rfl
@[simp, grind =] lemma conjugatedObservableOp_apply
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ)
    (ψ : EuclideanSpace ℂ Ω_X) :
    conjugatedObservableOp U val ψ = U (diagObservableOp val (U.symm ψ)) := rfl
/-- Velocity basis vector $U |v\rangle$ is an eigenvector of `conjugatedObservableOp U val`. -/
theorem conjugatedObservableOp_basis [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ) (v : Ω_V) :
    conjugatedObservableOp U val (U (EuclideanSpace.single v 1)) =
      (val v : ℂ) • U (EuclideanSpace.single v 1) := by
  rw [conjugatedObservableOp_apply, U.symm_apply_apply, diagObservableOp_single, map_smul]
/-- The unitary-conjugated observable `conjugatedObservableOp U val` is self-adjoint. -/
theorem isSelfAdjoint_conjugatedObservableOp
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ) :
    IsSelfAdjoint (conjugatedObservableOp U val) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun ψ φ ↦ by
    simp only [ContinuousLinearMap.coe_coe, conjugatedObservableOp_apply]
    rw [U.inner_map_eq_flip, (isSelfAdjoint_diagObservableOp val).isSymmetric.apply_clm _ _]
    exact U.symm.inner_map_eq_flip ψ _
/-- Spectral expansion of `conjugatedObservableOp U val` in rank-one projections. -/
theorem conjugatedObservableOp_eq_sum_rankOne [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (val : Ω_V → ℝ) :
    conjugatedObservableOp U val = ∑ v : Ω_V, (val v : ℂ) • InnerProductSpace.rankOne ℂ
      (U (EuclideanSpace.single v 1)) (U (EuclideanSpace.single v 1)) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [conjugatedObservableOp_apply, diagObservableOp_eq_sum_rankOne, sum_apply, map_sum,
    sum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by
    simp only [smul_apply, InnerProductSpace.rankOne_apply, map_smul, U.inner_map_eq_flip]
end Observables

/-! ### Born Probabilities and Maassen–Uffink Uncertainty Bounds -/

/-- Born position probability $\mu_{X \mid \psi}(x) = \|\psi(x)\|^2$. -/
noncomputable def bornPositionProb {Ω_X : Type*} (ψ : EuclideanSpace ℂ Ω_X) (x : Ω_X) : ℝ :=
  ‖ψ x‖ ^ 2
lemma bornPositionProb_def {Ω_X : Type*} (ψ : EuclideanSpace ℂ Ω_X) (x : Ω_X) :
    bornPositionProb ψ x = ‖ψ x‖ ^ 2 := rfl
@[simp, grind =] lemma bornPositionProb_apply {Ω_X : Type*} (ψ : EuclideanSpace ℂ Ω_X)
    (x : Ω_X) : bornPositionProb ψ x = ‖ψ x‖ ^ 2 := rfl
/-- Born position probabilities are nonnegative. -/
theorem bornPositionProb_nonneg {Ω_X : Type*} (ψ : EuclideanSpace ℂ Ω_X) (x : Ω_X) :
    0 ≤ bornPositionProb ψ x := sq_nonneg _
/-- Representation of `bornPositionProb ψ x` as $|\langle x \mid \psi \rangle|^2$. -/
theorem bornPositionProb_eq_norm_inner_single_sq {Ω_X : Type*} [Fintype Ω_X] [DecidableEq Ω_X]
    (ψ : EuclideanSpace ℂ Ω_X) (x : Ω_X) :
    bornPositionProb ψ x = ‖⟪EuclideanSpace.single x 1, ψ⟫_ℂ‖ ^ 2 := by
  simp [bornPositionProb, EuclideanSpace.inner_single_left]
/-- `bornPositionProb ψ x` equals $\mathrm{Re}\, \langle \psi \mid \hat{P}_x \psi \rangle$. -/
theorem bornPositionProb_eq_re_inner_rankOne {Ω_X : Type*} [Fintype Ω_X] [DecidableEq Ω_X]
    (ψ : EuclideanSpace ℂ Ω_X) (x : Ω_X) :
    bornPositionProb ψ x = RCLike.re ⟪ψ, InnerProductSpace.rankOne ℂ
      (EuclideanSpace.single x 1) (EuclideanSpace.single x 1) ψ⟫_ℂ := by
  rw [InnerProductSpace.inner_right_rankOne_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  simp only [map_one, one_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    bornPositionProb]; rfl
/-- Born position probabilities sum over $\Omega_X$ to $\|\psi\|^2$. -/
theorem sum_bornPositionProb_eq_norm_sq {Ω_X : Type*} [Fintype Ω_X] (ψ : EuclideanSpace ℂ Ω_X) :
    ∑ x : Ω_X, bornPositionProb ψ x = ‖ψ‖ ^ 2 := (EuclideanSpace.norm_sq_eq ψ).symm
/-- In a position eigenstate $|a\rangle$, `bornPositionProb` is $\delta_{x, a}$. -/
theorem bornPositionProb_single {Ω_X : Type*} [DecidableEq Ω_X] (a x : Ω_X) :
    bornPositionProb (EuclideanSpace.single a 1) x = if x = a then 1 else 0 := by
  simp only [bornPositionProb_apply, PiLp.single_apply]; split_ifs <;> simp
/-- Shannon entropy of `bornPositionProb` vanishes in any position basis state $|a\rangle$. -/
theorem sum_negMulLog_bornPositionProb_single {Ω_X : Type*} [Fintype Ω_X] [DecidableEq Ω_X]
    (a : Ω_X) : ∑ x : Ω_X, Real.negMulLog (bornPositionProb (EuclideanSpace.single a 1) x) = 0 :=
  Finset.sum_eq_zero fun x _ ↦ by rw [bornPositionProb_single]; split_ifs <;> simp

section BornVelocity
variable {Ω_X Ω_V : Type*} [Fintype Ω_X] [Fintype Ω_V]
/-- Born velocity probability $\mu_{V \mid \psi}(v) = \|(U^{-1} \psi)(v)\|^2$. -/
noncomputable def bornVelocityProb (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) : ℝ := ‖(U.symm ψ) v‖ ^ 2
lemma bornVelocityProb_def (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) : bornVelocityProb U ψ v = ‖(U.symm ψ) v‖ ^ 2 := rfl
@[simp, grind =] lemma bornVelocityProb_apply
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (ψ : EuclideanSpace ℂ Ω_X)
    (v : Ω_V) : bornVelocityProb U ψ v = ‖(U.symm ψ) v‖ ^ 2 := rfl
/-- Born velocity probabilities are nonnegative. -/
theorem bornVelocityProb_nonneg (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) : 0 ≤ bornVelocityProb U ψ v := sq_nonneg _
/-- Representation of `bornVelocityProb U ψ v` as $|\langle w_v \mid \psi \rangle|^2$. -/
theorem bornVelocityProb_eq_norm_inner_basis_sq [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) :
    bornVelocityProb U ψ v = ‖⟪U (EuclideanSpace.single v 1), ψ⟫_ℂ‖ ^ 2 := by
  rw [U.inner_map_eq_flip, EuclideanSpace.inner_single_left]; simp [bornVelocityProb]
/-- `bornVelocityProb U ψ v` equals $\mathrm{Re}\,\langle\psi\mid\hat{P}_{w_v}\psi\rangle$. -/
theorem bornVelocityProb_eq_re_inner_rankOne [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) :
    bornVelocityProb U ψ v = RCLike.re ⟪ψ, InnerProductSpace.rankOne ℂ
      (U (EuclideanSpace.single v 1)) (U (EuclideanSpace.single v 1)) ψ⟫_ℂ := by
  rw [InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm ψ,
    U.inner_map_eq_flip, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    bornVelocityProb]; rfl
/-- Born velocity probabilities sum over $\Omega_V$ to $\|\psi\|^2$. -/
theorem sum_bornVelocityProb_eq_norm_sq (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) : ∑ v : Ω_V, bornVelocityProb U ψ v = ‖ψ‖ ^ 2 := by
  rw [← U.symm.norm_map ψ, EuclideanSpace.norm_sq_eq]; rfl
/-- In $|a\rangle$, `bornVelocityProb U` equals $|\langle a \mid w_v \rangle|^2$. -/
theorem bornVelocityProb_single [DecidableEq Ω_X] [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (a : Ω_X) (v : Ω_V) :
    bornVelocityProb U (EuclideanSpace.single a 1) v =
      ‖(U (EuclideanSpace.single v 1)) a‖ ^ 2 := by
  rw [bornVelocityProb_eq_norm_inner_basis_sq, EuclideanSpace.inner_single_right]; simp
/-- Every basis overlap satisfies $|\langle x \mid w_v \rangle| \le 1$. -/
theorem norm_basis_overlap_le_one [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (x : Ω_X) (v : Ω_V) :
    ‖(U (EuclideanSpace.single v 1)) x‖ ≤ 1 := by
  have hsq : ‖(U (EuclideanSpace.single v 1)) x‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun x' : Ω_X ↦ ‖(U (EuclideanSpace.single v 1)) x'‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)).trans_eq (by
      rw [← EuclideanSpace.norm_sq_eq, U.norm_map,
        EuclideanSpace.orthonormal_single.norm_eq_one v, one_pow])
  nlinarith [norm_nonneg ((U (EuclideanSpace.single v 1)) x)]
end BornVelocity

section MaxOverlap
variable {Ω_X Ω_V : Type*} [Fintype Ω_X] [Nonempty Ω_X] [Fintype Ω_V] [Nonempty Ω_V]
  [DecidableEq Ω_V]
/-- Maximum basis overlap $\max_{x, v} |\langle x \mid w_v \rangle|$. -/
noncomputable def maxBasisOverlap (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) : ℝ :=
  (Finset.univ : Finset (Ω_X × Ω_V)).sup' Finset.univ_nonempty
    (fun xv : Ω_X × Ω_V ↦ ‖(U (EuclideanSpace.single xv.2 1)) xv.1‖)
lemma maxBasisOverlap_def (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) :
    maxBasisOverlap U = (Finset.univ : Finset (Ω_X × Ω_V)).sup' Finset.univ_nonempty
      (fun xv : Ω_X × Ω_V ↦ ‖(U (EuclideanSpace.single xv.2 1)) xv.1‖) := rfl
/-- Every basis overlap $|\langle x \mid w_v \rangle|$ is bounded by `maxBasisOverlap U`. -/
theorem norm_basis_overlap_le_maxBasisOverlap
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (x : Ω_X) (v : Ω_V) :
    ‖(U (EuclideanSpace.single v 1)) x‖ ≤ maxBasisOverlap U :=
  Finset.le_sup' (f := fun xv : Ω_X × Ω_V ↦ ‖(U (EuclideanSpace.single xv.2 1)) xv.1‖)
    (Finset.mem_univ (x, v))
/-- The maximum basis overlap `maxBasisOverlap U` lies in $(0, 1]$. -/
theorem maxBasisOverlap_pos_and_le_one (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) :
    0 < maxBasisOverlap U ∧ maxBasisOverlap U ≤ 1 := by
  refine ⟨not_le.mp fun hle ↦ ?_, by rw [maxBasisOverlap_def, Finset.sup'_le_iff]; exact
    fun xv _ ↦ norm_basis_overlap_le_one U xv.1 xv.2⟩
  obtain ⟨v₀⟩ := ‹Nonempty Ω_V›
  have hsum : ∑ x : Ω_X, ‖(U (EuclideanSpace.single v₀ 1)) x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, U.norm_map,
      EuclideanSpace.orthonormal_single.norm_eq_one v₀, one_pow]
  simp [fun x ↦ le_antisymm ((norm_basis_overlap_le_maxBasisOverlap U x v₀).trans hle)
    (norm_nonneg _)] at hsum
end MaxOverlap

section MaassenUffink
variable {Ω_X Ω_V : Type*} [Fintype Ω_X] [Nonempty Ω_X] [DecidableEq Ω_X]
  [Fintype Ω_V] [Nonempty Ω_V] [DecidableEq Ω_V]
/-- Maassen–Uffink min-entropy basis bound: for any basis state $|a\rangle$, the Born entropy
sum is at least $-2 \log(\mathrm{maxBasisOverlap}\, U)$. -/
theorem neg_two_mul_log_maxBasisOverlap_le_basis_entropy
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (a : Ω_X) :
    -2 * Real.log (maxBasisOverlap U) ≤
      (∑ x : Ω_X, Real.negMulLog (bornPositionProb (EuclideanSpace.single a 1) x)) +
        ∑ v : Ω_V, Real.negMulLog (bornVelocityProb U (EuclideanSpace.single a 1) v) := by
  have hsum : ∑ v : Ω_V, bornVelocityProb U (EuclideanSpace.single a 1) v = 1 := by
    rw [sum_bornVelocityProb_eq_norm_sq, EuclideanSpace.orthonormal_single.norm_eq_one a, one_pow]
  rw [sum_negMulLog_bornPositionProb_single, zero_add,
    show -2 * Real.log (maxBasisOverlap U) = ∑ v : Ω_V, bornVelocityProb U
      (EuclideanSpace.single a 1) v * (-2 * Real.log (maxBasisOverlap U)) by
      rw [← Finset.sum_mul, hsum, one_mul]]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rcases eq_or_lt_of_le (bornVelocityProb_nonneg U (EuclideanSpace.single a 1) v) with h0 | hp
  · rw [← h0]; simp
  · have h1 := Real.log_le_log hp ((bornVelocityProb_single U a v).symm ▸
      pow_le_pow_left₀ (norm_nonneg _) (norm_basis_overlap_le_maxBasisOverlap U a v) 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h1; rw [Real.negMulLog]; nlinarith
/-- If `maxBasisOverlap U ≤ Real.exp (-D / 2)`, every position basis state $|a\rangle$
satisfies the entropic uncertainty relation with bound $D$. -/
theorem basis_entropic_uncertainty_of_maxBasisOverlap_le
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) {D : ℝ}
    (hU : maxBasisOverlap U ≤ Real.exp (-D / 2)) (a : Ω_X) :
    D ≤ (∑ x : Ω_X, Real.negMulLog (bornPositionProb (EuclideanSpace.single a 1) x)) +
      ∑ v : Ω_V, Real.negMulLog (bornVelocityProb U (EuclideanSpace.single a 1) v) := by
  have hlog := Real.log_le_log (maxBasisOverlap_pos_and_le_one U).1 hU; rw [Real.log_exp] at hlog
  exact (by linarith : D ≤ -2 * Real.log (maxBasisOverlap U)).trans
    (neg_two_mul_log_maxBasisOverlap_le_basis_entropy U a)
/-- Whenever the basis-state entropic uncertainty relation holds with $D > 0$, every overlap
satisfies $|\langle a \mid w_v \rangle| < 1$ and `maxBasisOverlap U < 1`. -/
theorem maxBasisOverlap_lt_one_of_basis_entropy_pos
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) {D : ℝ} (hD : 0 < D)
    (hent : ∀ a : Ω_X,
      D ≤ ∑ v : Ω_V, Real.negMulLog (bornVelocityProb U (EuclideanSpace.single a 1) v)) :
    (∀ (a : Ω_X) (v : Ω_V), ‖(U (EuclideanSpace.single v 1)) a‖ < 1) ∧ maxBasisOverlap U < 1 := by
  have hlt : ∀ (a : Ω_X) (v : Ω_V), ‖(U (EuclideanSpace.single v 1)) a‖ < 1 := fun a v₀ ↦
    lt_of_le_of_ne (norm_basis_overlap_le_one U a v₀) fun heq ↦ by
      have hp0 : bornVelocityProb U (EuclideanSpace.single a 1) v₀ = 1 := by
        rw [bornVelocityProb_single, heq, one_pow]
      have hsum : ∑ v : Ω_V, bornVelocityProb U (EuclideanSpace.single a 1) v = 1 := by
        rw [sum_bornVelocityProb_eq_norm_sq, EuclideanSpace.orthonormal_single.norm_eq_one a,
          one_pow]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hp0] at hsum
      have hrest := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        bornVelocityProb_nonneg U (EuclideanSpace.single a 1) v).mp (by linarith)
      have hz : ∑ v : Ω_V,
          Real.negMulLog (bornVelocityProb U (EuclideanSpace.single a 1) v) = 0 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ v₀)).symm.trans (by
          rw [hp0, Real.negMulLog_one, zero_add]
          exact Finset.sum_eq_zero fun v hv ↦ by rw [hrest v hv, Real.negMulLog_zero])
      linarith [hent a]
  exact ⟨hlt, by rw [maxBasisOverlap_def, Finset.sup'_lt_iff]; rintro ⟨a, v⟩ _; exact hlt a v⟩
end MaassenUffink

/-! ### Commutators and Entropic Uncertainty to Non-Commutativity -/

/-- Position-basis matrix element of $[\mathrm{diagObservableOp}(\mathrm{val}_X), T]$. -/
theorem inner_commutator_diagObservableOp {Ω_X : Type*} [Fintype Ω_X] [DecidableEq Ω_X]
    (valX : Ω_X → ℝ) (T : EuclideanSpace ℂ Ω_X →L[ℂ] EuclideanSpace ℂ Ω_X) (a a' : Ω_X) :
    ⟪EuclideanSpace.single a' 1,
      (diagObservableOp valX ∘L T - T ∘L diagObservableOp valX) (EuclideanSpace.single a 1)⟫_ℂ =
      ((valX a' : ℂ) - (valX a : ℂ)) * (T (EuclideanSpace.single a 1)) a' := by
  simp only [sub_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.sub_apply, diagObservableOp_apply, diagObservableOp_single,
    map_smul, PiLp.smul_apply, smul_eq_mul]; ring

/-- Non-commutativity of `diagObservableOp valX` and `conjugatedObservableOp U valV` from a
nonzero off-diagonal matrix element between distinct eigenvalues. -/
theorem diagObservableOp_conjugatedObservableOp_ne_comm
    {Ω_X Ω_V : Type*} [Fintype Ω_X] [DecidableEq Ω_X] [Fintype Ω_V]
    (valX : Ω_X → ℝ) (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (valV : Ω_V → ℝ)
    {a a' : Ω_X} (hval : valX a' ≠ valX a)
    (hoff : (conjugatedObservableOp U valV (EuclideanSpace.single a 1)) a' ≠ 0) :
    diagObservableOp valX ∘L conjugatedObservableOp U valV ≠
      conjugatedObservableOp U valV ∘L diagObservableOp valX := by
  intro hcomm
  have hz : ((valX a' : ℂ) - (valX a : ℂ)) *
      (conjugatedObservableOp U valV (EuclideanSpace.single a 1)) a' = 0 := by
    rw [← inner_commutator_diagObservableOp, hcomm, sub_self, zero_apply, inner_zero_right]
  exact hoff ((mul_eq_zero.mp hz).resolve_left fun h ↦
    hval (Complex.ofReal_inj.mp (sub_eq_zero.mp h)))

/-- Entropic uncertainty with $D > 0$ forces non-commutativity of `diagObservableOp valX` and
`conjugatedObservableOp U valV` whenever `valX` and `valV` are injective. -/
theorem diagObservableOp_conjugatedObservableOp_ne_comm_of_basis_entropy_pos
    {Ω_X Ω_V : Type*} [Fintype Ω_X] [Nonempty Ω_X] [DecidableEq Ω_X]
    [Fintype Ω_V] [Nonempty Ω_V] (valX : Ω_X → ℝ) (hvalX : Function.Injective valX)
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X) (valV : Ω_V → ℝ)
    (hvalV : Function.Injective valV) {D : ℝ} (hD : 0 < D) (hent : ∀ a : Ω_X,
      D ≤ ∑ v : Ω_V, Real.negMulLog (bornVelocityProb U (EuclideanSpace.single a 1) v)) :
    diagObservableOp valX ∘L conjugatedObservableOp U valV ≠
      conjugatedObservableOp U valV ∘L diagObservableOp valX := by
  classical
  intro hcomm; obtain ⟨a⟩ := ‹Nonempty Ω_X›
  let hatV := conjugatedObservableOp U valV
  have hoff : ∀ a' ≠ a, (hatV (EuclideanSpace.single a 1)) a' = 0 := fun a' hne ↦ by_contra
    fun h ↦ diagObservableOp_conjugatedObservableOp_ne_comm valX U valV
      (fun e ↦ hne (hvalX e)) h hcomm
  set c : ℂ := (hatV (EuclideanSpace.single a 1)) a
  have heig : hatV (EuclideanSpace.single a 1) = c • EuclideanSpace.single a 1 := by
    ext a'; simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases h : a' = a <;> simp [h, c, hoff a']
  let φ : EuclideanSpace ℂ Ω_V := U.symm (EuclideanSpace.single a 1)
  have hdiag : diagObservableOp valV φ = c • φ := by simpa only [hatV,
    conjugatedObservableOp_apply, U.symm_apply_apply, map_smul, φ] using congrArg U.symm heig
  have hns : ∑ v : Ω_V, ‖φ v‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq φ, U.symm.norm_map,
    EuclideanSpace.orthonormal_single.norm_eq_one a, one_pow]
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Ω_V, φ v₀ ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; simp [hall] at hns
  have hcoord : ∀ v : Ω_V, (valV v : ℂ) * φ v = c * φ v := fun v ↦ by
    simpa only [diagObservableOp_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun ψ : EuclideanSpace ℂ Ω_V ↦ ψ v) hdiag
  have hc : c = (valV v₀ : ℂ) := mul_right_cancel₀ hv₀ (hcoord v₀).symm
  have hφ0 : ∀ v ≠ v₀, φ v = 0 := fun v hne ↦ (mul_eq_zero.mp
    (sub_mul (valV v : ℂ) (valV v₀ : ℂ) (φ v) ▸ sub_eq_zero.mpr (hc ▸ hcoord v))).resolve_left
    (sub_ne_zero.mpr fun h ↦ hne (hvalV (Complex.ofReal_inj.mp h)))
  have hov_sq : ‖(U (EuclideanSpace.single v₀ 1)) a‖ ^ 2 = 1 := by rw [← bornVelocityProb_single U
    a v₀, bornVelocityProb_apply, ← hns, Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [hφ0 v hv])
    (fun h ↦ absurd (Finset.mem_univ v₀) h)]
  nlinarith [norm_nonneg ((U (EuclideanSpace.single v₀ 1)) a),
    (maxBasisOverlap_lt_one_of_basis_entropy_pos U hD hent).1 a v₀]

/-! ### Two-Dimensional Rotation Counterexample -/

private lemma sqrt34_sq_complex : (Real.sqrt (3 / 4) : ℂ) ^ 2 = 3 / 4 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The $\pi / 3$ rotation unitary on `EuclideanSpace ℂ (Fin 2)` witnessing the quantitative
basis-overlap counterexample with overlap $\sqrt{3 / 4}$. -/
noncomputable def rotFin2PiDiv3 :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (1 / 2 : ℂ) * ψ 0 - (Real.sqrt (3 / 4) : ℂ) * ψ 1
    else (Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1)
  invFun ψ := WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (1 / 2 : ℂ) * ψ 0 + (Real.sqrt (3 / 4) : ℂ) * ψ 1
    else -(Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1)
  map_add' ψ φ := by ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> (simp; ring)
  map_smul' c ψ := by ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> (simp; ring)
  left_inv ψ := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      { dsimp only; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring_nf; simp only [sqrt34_sq_complex]; ring }
  right_inv ψ := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      { dsimp only; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
        ring_nf; simp only [sqrt34_sq_complex]; ring }
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [← Complex.normSq_eq_norm_sq]
    have h1 : Complex.normSq ((1 / 2 : ℂ) * ψ 0 - (Real.sqrt (3 / 4) : ℂ) * ψ 1) +
        Complex.normSq ((Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1) =
        (1 / 4 + Real.sqrt (3 / 4) ^ 2) * (Complex.normSq (ψ 0) + Complex.normSq (ψ 1)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      norm_num; ring
    change Complex.normSq ((1 / 2 : ℂ) * ψ 0 - (Real.sqrt (3 / 4) : ℂ) * ψ 1) +
      Complex.normSq ((Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1) = _
    rw [h1, Real.sq_sqrt (by norm_num)]; ring

@[simp, grind =] lemma rotFin2PiDiv3_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    rotFin2PiDiv3 ψ i = if i = 0 then (1 / 2 : ℂ) * ψ 0 - (Real.sqrt (3 / 4) : ℂ) * ψ 1
      else (Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1 := rfl
@[simp, grind =] lemma rotFin2PiDiv3_symm_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    rotFin2PiDiv3.symm ψ i = if i = 0 then (1 / 2 : ℂ) * ψ 0 + (Real.sqrt (3 / 4) : ℂ) * ψ 1
      else -(Real.sqrt (3 / 4) : ℂ) * ψ 0 + (1 / 2 : ℂ) * ψ 1 := rfl

private lemma sum_negMulLog_fin2_eq_binEntropy {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    (∑ i : Fin 2, Real.negMulLog (‖u i‖ ^ 2)) =
      Real.binEntropy (min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2)) ∧
      0 ≤ min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) ∧ min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) ≤ 2⁻¹ := by
  have hsum : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by rw [← Fin.sum_univ_two
    (fun i : Fin 2 ↦ ‖u i‖ ^ 2), ← EuclideanSpace.norm_sq_eq u, hu, one_pow]
  rw [Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  by_cases hle : ‖u 0‖ ^ 2 ≤ ‖u 1‖ ^ 2
  · rw [min_eq_left hle, show (1 : ℝ) - ‖u 0‖ ^ 2 = ‖u 1‖ ^ 2 by linarith]
    exact ⟨rfl, sq_nonneg _, by linarith⟩
  · push Not at hle; rw [min_eq_right hle.le, show (1 : ℝ) - ‖u 1‖ ^ 2 = ‖u 0‖ ^ 2 by linarith,
      add_comm]; exact ⟨rfl, sq_nonneg _, by linarith⟩

private lemma abs_norm_sub_le {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) {z₁ z₂ w : ℂ}
    (hw : (c₁ : ℂ) * z₁ - (c₂ : ℂ) * z₂ = w) : |c₁ * ‖z₁‖ - c₂ * ‖z₂‖| ≤ ‖w‖ := by
  have h := abs_norm_sub_norm_le ((c₁ : ℂ) * z₁) ((c₂ : ℂ) * z₂)
  rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂, hw] at h

private lemma rotFin2_coord_bounds (ψ : EuclideanSpace ℂ (Fin 2)) :
    let φ := rotFin2PiDiv3.symm ψ
    |(1 / 2 : ℝ) * ‖ψ 0‖ - Real.sqrt (3 / 4) * ‖ψ 1‖| ≤ ‖φ 0‖ ∧
    |Real.sqrt (3 / 4) * ‖ψ 0‖ - (1 / 2 : ℝ) * ‖ψ 1‖| ≤ ‖φ 1‖ ∧
    |(1 / 2 : ℝ) * ‖φ 0‖ - Real.sqrt (3 / 4) * ‖φ 1‖| ≤ ‖ψ 0‖ ∧
    |Real.sqrt (3 / 4) * ‖φ 0‖ - (1 / 2 : ℝ) * ‖φ 1‖| ≤ ‖ψ 1‖ := by
  intro φ; have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs0 : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _
  have hψeq : rotFin2PiDiv3 φ = ψ := rotFin2PiDiv3.apply_symm_apply ψ
  refine ⟨?_, ?_, abs_norm_sub_le hc0 hs0 (by
    push_cast; exact congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) hψeq), ?_⟩
  · simpa only [norm_neg] using abs_norm_sub_le hc0 hs0 (z₁ := ψ 0) (z₂ := -ψ 1) (w := φ 0)
      (by push_cast; dsimp only [φ]; simp only [rotFin2PiDiv3_symm_apply, ↓reduceIte]; ring)
  · simpa only [norm_neg] using abs_norm_sub_le hs0 hc0 (z₁ := ψ 0) (z₂ := ψ 1) (w := -φ 1)
      (by push_cast; dsimp only [φ]
          simp only [rotFin2PiDiv3_symm_apply, Fin.reduceEq, ↓reduceIte]; ring)
  · simpa only [norm_neg] using abs_norm_sub_le hs0 hc0 (z₁ := φ 0) (z₂ := -φ 1) (w := ψ 1)
      (by push_cast; rw [← congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) hψeq]
          simp only [rotFin2PiDiv3_apply, Fin.reduceEq, ↓reduceIte]; ring)

private lemma min_sq_lower_of_rot_bound {u v : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1)
    (hv0 : |(1 / 2 : ℝ) * ‖u 0‖ - Real.sqrt (3 / 4) * ‖u 1‖| ≤ ‖v 0‖)
    (hv1 : |Real.sqrt (3 / 4) * ‖u 0‖ - (1 / 2 : ℝ) * ‖u 1‖| ≤ ‖v 1‖)
    (a s lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlo_sq : lo ^ 2 < 1 - a)
    (hhi_sq : a < hi ^ 2) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2 * lo - Real.sqrt (3 / 4) * hi)
    (hs2 : s ≤ Real.sqrt (3 / 4) * lo - 1 / 2 * hi)
    (hmin : min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) < a) : s ^ 2 ≤ min (‖v 0‖ ^ 2) (‖v 1‖ ^ 2) := by
  have hsum : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by rw [← Fin.sum_univ_two
    (fun i : Fin 2 ↦ ‖u i‖ ^ 2), ← EuclideanSpace.norm_sq_eq u, hu, one_pow]
  have hs0 : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _
  suffices h : s ≤ ‖v 0‖ ∧ s ≤ ‖v 1‖ from le_min (by nlinarith [h.1]) (by nlinarith [h.2])
  by_cases hle : ‖u 0‖ ^ 2 ≤ ‖u 1‖ ^ 2
  · rw [min_eq_left hle] at hmin
    have : ‖u 0‖ < hi ∧ lo < ‖u 1‖ := ⟨by nlinarith [norm_nonneg (u 0)],
      by nlinarith [norm_nonneg (u 1)]⟩
    exact ⟨(by nlinarith : s ≤ -(1 / 2 * ‖u 0‖ - Real.sqrt (3 / 4) * ‖u 1‖)).trans
      ((neg_le_abs _).trans hv0), (by nlinarith : s ≤
      -(Real.sqrt (3 / 4) * ‖u 0‖ - 1 / 2 * ‖u 1‖)).trans ((neg_le_abs _).trans hv1)⟩
  · push Not at hle; rw [min_eq_right hle.le] at hmin
    have : ‖u 1‖ < hi ∧ lo < ‖u 0‖ := ⟨by nlinarith [norm_nonneg (u 1)],
      by nlinarith [norm_nonneg (u 0)]⟩
    exact ⟨(by nlinarith : s ≤ 1 / 2 * ‖u 0‖ - Real.sqrt (3 / 4) * ‖u 1‖).trans
      ((le_abs_self _).trans hv0), (by nlinarith : s ≤
      Real.sqrt (3 / 4) * ‖u 0‖ - 1 / 2 * ‖u 1‖).trans ((le_abs_self _).trans hv1)⟩

private lemma one_div_pow_binEntropy_ge (a b : ℕ) (h2 : 2 ≤ 2 ^ a * 3 ^ b) :
    (a * Real.log 2 + b * Real.log 3) / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) +
      (((2 : ℝ) ^ a * (3 : ℝ) ^ b) - 1) / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ^ 2 ≤
      Real.binEntropy (1 / ((2 : ℝ) ^ a * (3 : ℝ) ^ b)) := by
  set n : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b
  have hn : (2 : ℝ) ≤ n := by
    simpa only [n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      Nat.cast_le (α := ℝ).mpr h2
  have hlog_ge : 1 / n ≤ Real.log (n / (n - 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := n / (n - 1))
      (div_pos (by linarith) (by linarith))
    rwa [show (1 : ℝ) - (n / (n - 1))⁻¹ = 1 / n by field_simp; ring] at h
  have hmul := mul_le_mul_of_nonneg_left hlog_ge
    (show (0 : ℝ) ≤ 1 - 1 / n by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
  have hlog_n : Real.log n = a * Real.log 2 + b * Real.log 3 := by
    rw [show n = (2 : ℝ) ^ a * (3 : ℝ) ^ b by rfl, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    show -(1 / n) * Real.log (1 / n) = (a * Real.log 2 + b * Real.log 3) / n by
      rw [one_div, Real.log_inv, hlog_n]; ring,
    show -(1 - 1 / n) * Real.log (1 - 1 / n) = (1 - 1 / n) * Real.log (n / (n - 1)) by
      rw [show (1 : ℝ) - 1 / n = (n / (n - 1))⁻¹ by field_simp, Real.log_inv]; ring]
  rw [show (1 - 1 / n) * (1 / n) = (n - 1) / n ^ 2 by field_simp] at hmul; linarith

private lemma binEntropy_add_ge_third {u v : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1)
    (hv0 : |(1 / 2 : ℝ) * ‖u 0‖ - Real.sqrt (3 / 4) * ‖u 1‖| ≤ ‖v 0‖)
    (hv1 : |Real.sqrt (3 / 4) * ‖u 0‖ - (1 / 2 : ℝ) * ‖u 1‖| ≤ ‖v 1‖)
    (hmu0 : 0 ≤ min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2)) (hmu_h : min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) ≤ 2⁻¹)
    (hmv0 : 0 ≤ min (‖v 0‖ ^ 2) (‖v 1‖ ^ 2)) (hmv_h : min (‖v 0‖ ^ 2) (‖v 1‖ ^ 2) ≤ 2⁻¹)
    (hmu : min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) < 1 / 24) :
    (1 / 3 : ℝ) ≤ Real.binEntropy (min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2)) +
      Real.binEntropy (min (‖v 0‖ ^ 2) (‖v 1‖ ^ 2)) := by
  have hs_lo : (8660 / 10000 : ℝ) < Real.sqrt (3 / 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : Real.sqrt (3 / 4) < 8661 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
  by_cases h32 : min (‖u 0‖ ^ 2) (‖u 1‖ ^ 2) < 1 / 32
  · have hm9 := min_sq_lower_of_rot_bound hu hv0 hv1 (1 / 32) (1 / 3) (9842 / 10000)
      (1768 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) h32
    have h1 := one_div_pow_binEntropy_ge 0 2 (by norm_num); norm_num at h1
    linarith [Real.log_three_gt_d9, Real.binEntropy_nonneg hmu0 (by linarith), hmono ⟨by norm_num,
      by norm_num⟩ ⟨hmv0, hmv_h⟩ ((by norm_num : (1 / 3 : ℝ) ^ 2 = 1 / 9) ▸ hm9)]
  · push Not at h32
    have hm16 := min_sq_lower_of_rot_bound hu hv0 hv1 (1 / 24) (1 / 4) (9789 / 10000)
      (2042 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) hmu
    have h1 := one_div_pow_binEntropy_ge 5 0 (by norm_num); norm_num at h1
    have h2 := one_div_pow_binEntropy_ge 4 0 (by norm_num); norm_num at h2
    linarith [Real.log_two_gt_d9, hmono ⟨by norm_num, by norm_num⟩ ⟨hmu0, hmu_h⟩ h32, hmono
      ⟨by norm_num, by norm_num⟩ ⟨hmv0, hmv_h⟩ ((by norm_num : (1 / 4 : ℝ) ^ 2 = 1 / 16) ▸ hm16)]

/-- Universal entropic uncertainty relation for `rotFin2PiDiv3`: every unit state $\psi$
satisfies $H_X(\psi) + H_V(\psi) \ge 1 / 3$. -/
theorem rotFin2PiDiv3_entropic_uncertainty (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) :
    (1 / 3 : ℝ) ≤ (∑ x : Fin 2, Real.negMulLog (bornPositionProb ψ x)) +
      ∑ v : Fin 2, Real.negMulLog (bornVelocityProb rotFin2PiDiv3 ψ v) := by
  let φ := rotFin2PiDiv3.symm ψ
  have hφ : ‖φ‖ = 1 := by rw [rotFin2PiDiv3.symm.norm_map ψ, hψ]
  obtain ⟨hp_eq, hp0, hp_half⟩ := sum_negMulLog_fin2_eq_binEntropy hψ
  obtain ⟨hq_eq, hq0, hq_half⟩ := sum_negMulLog_fin2_eq_binEntropy hφ
  simp only [bornPositionProb_apply, bornVelocityProb_apply]; rw [hp_eq, hq_eq]
  obtain ⟨hφ0, hφ1, hψ0, hψ1⟩ := rotFin2_coord_bounds ψ
  by_cases hp24 : min (‖ψ 0‖ ^ 2) (‖ψ 1‖ ^ 2) < 1 / 24
  · exact binEntropy_add_ge_third hψ hφ0 hφ1 hp0 hp_half hq0 hq_half hp24
  · push Not at hp24
    by_cases hq24 : min (‖φ 0‖ ^ 2) (‖φ 1‖ ^ 2) < 1 / 24
    · rw [add_comm]; exact binEntropy_add_ge_third hφ hψ0 hψ1 hq0 hq_half hp0 hp_half hq24
    · push Not at hq24
      have h1 := one_div_pow_binEntropy_ge 3 1 (by norm_num); norm_num at h1
      have hmono := Real.binEntropy_strictMonoOn.monotoneOn
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, hmono ⟨by norm_num, by norm_num⟩
        ⟨hp0, hp_half⟩ hp24, hmono ⟨by norm_num, by norm_num⟩ ⟨hq0, hq_half⟩ hq24]

/-- Counterexample to the quantitative converse bound: `rotFin2PiDiv3` has basis entropy
$D = h_2(1 / 4) > 0$, universal pure-state EUR $H_X + H_V \ge 1 / 3$, and
`maxBasisOverlap U` $= \sqrt{3 / 4} < 1$ exceeding both $e^{-D / 2}$ and $e^{-(1 / 3) / 2}$. -/
theorem exists_rotFin2_maxBasisOverlap_gt_exp_neg_half_binEntropy :
    ∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      let D := Real.binEntropy (1 / 4)
      0 < D ∧ (∀ a : Fin 2, (∑ x : Fin 2, Real.negMulLog (bornPositionProb
        (EuclideanSpace.single a 1) x)) + (∑ v : Fin 2, Real.negMulLog
          (bornVelocityProb U (EuclideanSpace.single a 1) v)) = D) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 → (1 / 3 : ℝ) ≤ (∑ x : Fin 2, Real.negMulLog
        (bornPositionProb ψ x)) + ∑ v : Fin 2, Real.negMulLog (bornVelocityProb U ψ v)) ∧
      maxBasisOverlap U = Real.sqrt (3 / 4) ∧ maxBasisOverlap U < 1 ∧
      Real.exp (-D / 2) < maxBasisOverlap U ∧
      Real.exp (-(1 / 3 : ℝ) / 2) < maxBasisOverlap U := by
  refine ⟨rotFin2PiDiv3, ?_⟩; intro D
  have hs0 : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _
  have h_sq : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have h00 : ‖(rotFin2PiDiv3 (EuclideanSpace.single 0 1)) 0‖ = 1 / 2 := by simp
  have h01 : ‖(rotFin2PiDiv3 (EuclideanSpace.single 0 1)) 1‖ = Real.sqrt (3 / 4) := by
    simp only [rotFin2PiDiv3_apply, Fin.reduceEq, ↓reduceIte, PiLp.single_apply, Fin.isValue,
      mul_zero, add_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0]
  have h10 : ‖(rotFin2PiDiv3 (EuclideanSpace.single 1 1)) 0‖ = Real.sqrt (3 / 4) := by
    simp only [rotFin2PiDiv3_apply, ↓reduceIte, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      mul_zero, zero_sub, mul_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0]
  have h11 : ‖(rotFin2PiDiv3 (EuclideanSpace.single 1 1)) 1‖ = 1 / 2 := by simp
  have h_basis_ent : ∀ a : Fin 2, (∑ x : Fin 2, Real.negMulLog (bornPositionProb
      (EuclideanSpace.single a 1) x)) + (∑ v : Fin 2, Real.negMulLog
        (bornVelocityProb rotFin2PiDiv3 (EuclideanSpace.single a 1) v)) = D := by
    rw [Fin.forall_fin_two]; constructor
    · rw [sum_negMulLog_bornPositionProb_single, zero_add, Fin.sum_univ_two,
        bornVelocityProb_single, bornVelocityProb_single, h00, h10, h_sq]
      dsimp [D]; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; norm_num
    · rw [sum_negMulLog_bornPositionProb_single, zero_add, Fin.sum_univ_two,
        bornVelocityProb_single, bornVelocityProb_single, h01, h11, h_sq]
      dsimp [D]; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]; norm_num
  have h_half_le : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm ▸ Real.sqrt_le_sqrt (by norm_num)
  have h_max : maxBasisOverlap rotFin2PiDiv3 = Real.sqrt (3 / 4) := by
    refine le_antisymm ?_ (h01 ▸ norm_basis_overlap_le_maxBasisOverlap rotFin2PiDiv3 1 0)
    rw [maxBasisOverlap_def, Finset.sup'_le_iff]
    suffices h : ∀ a v : Fin 2, ‖(rotFin2PiDiv3 (EuclideanSpace.single v 1)) a‖ ≤
      Real.sqrt (3 / 4) from fun xv _ ↦ h xv.1 xv.2
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨h00.trans_le h_half_le, h10.le⟩, ⟨h01.le, h11.trans_le h_half_le⟩⟩
  have h_exp_lt : Real.exp (-D / 2) < maxBasisOverlap rotFin2PiDiv3 := by
    rw [h_max]
    have h4D : -4 * D = Real.log (27 / 256) := by
      dsimp [D]; rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
        Real.negMulLog, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
        show -4 * (-(1 / 4) * Real.log (1 / 4) + -(3 / 4) * Real.log (3 / 4)) =
          Real.log (1 / 4) + Real.log ((3 / 4 : ℝ) ^ 3) by rw [Real.log_pow]; ring,
        ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hpow : (Real.exp (-D / 2)) ^ 8 = 27 / 256 ∧ (Real.sqrt (3 / 4)) ^ 8 = 81 / 256 :=
      ⟨by rw [← Real.exp_nat_mul, show (8 : ℕ) * (-D / 2) = -4 * D by push_cast; ring, h4D,
        Real.exp_log (by norm_num)], by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, h_sq]; norm_num⟩
    exact not_le.mp fun hge ↦ by linarith [pow_le_pow_left₀ hs0 hge 8]
  have h_exp_third_lt : Real.exp (-(1 / 3 : ℝ) / 2) < maxBasisOverlap rotFin2PiDiv3 := by
    rw [h_max]
    have hexp : (Real.exp (-(1 / 3 : ℝ) / 2)) ^ 6 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
    have hsqrt : (Real.sqrt (3 / 4)) ^ 6 = 27 / 64 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, h_sq]; norm_num
    have hinv : (Real.exp 1)⁻¹ < 27 / 64 := by
      nlinarith [mul_inv_cancel₀ (Real.exp_pos 1).ne', Real.exp_one_gt_d9, Real.exp_pos 1]
    exact not_le.mp fun hge ↦ by linarith [pow_le_pow_left₀ hs0 hge 6]
  exact ⟨Real.binEntropy_pos (by norm_num) (by norm_num), h_basis_ent,
    rotFin2PiDiv3_entropic_uncertainty, h_max,
    by rw [h_max, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    h_exp_lt, h_exp_third_lt⟩

/-! ### Expectation Values and Quantum Interference Bridge -/

section Interference
variable {Ω_X Ω_V : Type*} [Fintype Ω_X] [Fintype Ω_V]
/-- Quantum expectation value of `conjugatedObservableOp U valV` in state $\psi$. -/
theorem inner_conjugatedObservableOp_eq_sum_bornVelocityProb
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (valV : Ω_V → ℝ) (ψ : EuclideanSpace ℂ Ω_X) :
    ⟪ψ, conjugatedObservableOp U valV ψ⟫_ℂ =
      ∑ v : Ω_V, (valV v : ℂ) * (bornVelocityProb U ψ v : ℂ) := by
  rw [conjugatedObservableOp_apply, ← U.symm.inner_map_map, U.symm_apply_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [diagObservableOp_apply, RCLike.inner_apply,
    bornVelocityProb_apply, mul_right_comm, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
/-- Real-valued expectation $\mathrm{Re}\, \langle \psi \mid \hat{V}_N \psi \rangle$. -/
theorem re_inner_conjugatedObservableOp_eq_sum_bornVelocityProb
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (valV : Ω_V → ℝ) (ψ : EuclideanSpace ℂ Ω_X) :
    RCLike.re ⟪ψ, conjugatedObservableOp U valV ψ⟫_ℂ =
      ∑ v : Ω_V, valV v * bornVelocityProb U ψ v := by
  rw [inner_conjugatedObservableOp_eq_sum_bornVelocityProb,
    show (∑ v : Ω_V, (valV v : ℂ) * (bornVelocityProb U ψ v : ℂ)) =
      ((∑ v : Ω_V, valV v * bornVelocityProb U ψ v : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_re _

/-- Density-matrix trace identity: for any operator $A$ on $\mathcal{H}(X_N)$,
$\mathrm{Tr}(|\psi\rangle\langle\psi|\, A) = \langle \psi, A \psi \rangle$. -/
theorem trace_rankOne_comp_eq_inner (ψ : EuclideanSpace ℂ Ω_X)
    (A : EuclideanSpace ℂ Ω_X →L[ℂ] EuclideanSpace ℂ Ω_X) :
    LinearMap.trace ℂ (EuclideanSpace ℂ Ω_X)
      ((InnerProductSpace.rankOne ℂ ψ ψ ∘L A).toLinearMap) = ⟪ψ, A ψ⟫_ℂ := by
  classical
  let b := (EuclideanSpace.basisFun Ω_X ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ x : Ω_X, ⟪ψ, A (b x)⟫_ℂ * (b.repr ψ x) =
      ⟪ψ, A (∑ x : Ω_X, (b.repr ψ x) • b x)⟫_ℂ := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [hsum, b.sum_repr ψ]

/-- **Section 3.E trace expectation identity (`b2.tex`, line 820)**:
$\mathrm{Tr}(|\psi\rangle\langle\psi|\, \hat{V}_N) =
\sum_v v\, \mathrm{Tr}(|\psi\rangle\langle\psi|\, |w_v\rangle\langle w_v|) =
\sum_v v\, P_{\mathbf{S}_N}[V_N = v]$. -/
theorem trace_rankOne_comp_conjugatedObservableOp_eq_sum_bornVelocityProb [DecidableEq Ω_V]
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (valV : Ω_V → ℝ) (ψ : EuclideanSpace ℂ Ω_X) :
    LinearMap.trace ℂ (EuclideanSpace ℂ Ω_X)
        ((InnerProductSpace.rankOne ℂ ψ ψ ∘L conjugatedObservableOp U valV).toLinearMap) =
      ∑ v : Ω_V, (valV v : ℂ) *
        LinearMap.trace ℂ (EuclideanSpace ℂ Ω_X)
          ((InnerProductSpace.rankOne ℂ ψ ψ ∘L
            InnerProductSpace.rankOne ℂ (U (EuclideanSpace.single v 1))
              (U (EuclideanSpace.single v 1))).toLinearMap) ∧
    LinearMap.trace ℂ (EuclideanSpace ℂ Ω_X)
        ((InnerProductSpace.rankOne ℂ ψ ψ ∘L conjugatedObservableOp U valV).toLinearMap) =
      ∑ v : Ω_V, (valV v : ℂ) * (bornVelocityProb U ψ v : ℂ) := by
  have h1 := trace_rankOne_comp_eq_inner ψ (conjugatedObservableOp U valV)
  have h2 := h1.trans (inner_conjugatedObservableOp_eq_sum_bornVelocityProb U valV ψ)
  refine ⟨?_, h2⟩
  rw [h2]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [trace_rankOne_comp_eq_inner ψ
    (InnerProductSpace.rankOne ℂ (U (EuclideanSpace.single v 1)) (U (EuclideanSpace.single v 1)))]
  congr 1
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    bornVelocityProb_eq_norm_inner_basis_sq U ψ v,
    ← inner_conj_symm (U (EuclideanSpace.single v 1)) ψ, RCLike.norm_conj, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable [DecidableEq Ω_X] [DecidableEq Ω_V]
/-- Off-diagonal quantum interference term in `bornVelocityProb U ψ v`. -/
noncomputable def quantumInterferenceTerm (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) : ℝ :=
  RCLike.re (∑ x : Ω_X, ∑ x' ∈ Finset.univ.erase x, (ψ x * starRingEnd ℂ (ψ x')) *
    ((U (EuclideanSpace.single v 1)) x' * starRingEnd ℂ ((U (EuclideanSpace.single v 1)) x)))
lemma quantumInterferenceTerm_def (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) :
    quantumInterferenceTerm U ψ v = RCLike.re (∑ x : Ω_X, ∑ x' ∈ Finset.univ.erase x,
      (ψ x * starRingEnd ℂ (ψ x')) * ((U (EuclideanSpace.single v 1)) x' *
        starRingEnd ℂ ((U (EuclideanSpace.single v 1)) x))) := rfl

private lemma norm_sum_inner_sq_eq_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w ψ : ι → ℂ) :
    ‖∑ x : ι, ⟪w x, ψ x⟫_ℂ‖ ^ 2 = (∑ x : ι, ‖w x‖ ^ 2 * ‖ψ x‖ ^ 2) +
      RCLike.re (∑ x : ι, ∑ x' ∈ Finset.univ.erase x,
        (ψ x * starRingEnd ℂ (ψ x')) * (w x' * starRingEnd ℂ (w x))) := by
  have hnorm : ‖∑ x : ι, ⟪w x, ψ x⟫_ℂ‖ ^ 2 = RCLike.re ((∑ x : ι, ⟪w x, ψ x⟫_ℂ) *
      starRingEnd ℂ (∑ x' : ι, ⟪w x', ψ x'⟫_ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq]; simpa [mul_comm] using congrArg RCLike.re
      (Complex.normSq_eq_conj_mul_self (z := ∑ x : ι, ⟪w x, ψ x⟫_ℂ))
  rw [hnorm, map_sum, Finset.sum_mul, show (∑ x : ι, ⟪w x, ψ x⟫_ℂ *
      ∑ x' : ι, (starRingEnd ℂ) ⟪w x', ψ x'⟫_ℂ) =
      (∑ x : ι, ⟪w x, ψ x⟫_ℂ * (starRingEnd ℂ) ⟪w x, ψ x⟫_ℂ) + ∑ x : ι,
      ∑ x' ∈ Finset.univ.erase x, (ψ x * starRingEnd ℂ (ψ x')) * (w x' * starRingEnd ℂ (w x)) by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; congr 1
    exact Finset.sum_congr rfl fun x' _ ↦ by simp only [RCLike.inner_apply, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring, map_add, map_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show ⟪w x, ψ x⟫_ℂ * starRingEnd ℂ ⟪w x, ψ x⟫_ℂ = ((‖w x‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, RCLike.inner_apply, map_mul,
      Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; push_cast; ring]
  exact Complex.ofReal_re _

/-- Total-probability decomposition of `bornVelocityProb U ψ v` in the position basis. -/
theorem bornVelocityProb_eq_classical_add_quantumInterference
    (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) :
    bornVelocityProb U ψ v =
      (∑ x : Ω_X, ‖(U (EuclideanSpace.single v 1)) x‖ ^ 2 * bornPositionProb ψ x) +
        quantumInterferenceTerm U ψ v := by
  rw [bornVelocityProb_eq_norm_inner_basis_sq, PiLp.inner_apply, quantumInterferenceTerm_def]
  exact norm_sum_inner_sq_eq_add_offDiag (fun x ↦ (U (EuclideanSpace.single v 1)) x) ψ

/-- Identification of `quantumInterferenceTerm U ψ v` with `velocityInterference`. -/
theorem quantumInterferenceTerm_eq_velocityInterference
    {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable α]
    (P : Measure Ω) [IsFiniteMeasure P] (S_N : Ω → α) (X_N X_succ : Ω → ℤ)
    (s : α) (U : EuclideanSpace ℂ Ω_V ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω_X)
    (ψ : EuclideanSpace ℂ Ω_X) (v : Ω_V) (c : ℤ)
    (hV_prob : bornVelocityProb U ψ v =
      (condSpaceMeasure P S_N s).real (discreteVelocity X_N X_succ ⁻¹' {c}))
    (hX_trans : (∑ x : Ω_X, ‖(U (EuclideanSpace.single v 1)) x‖ ^ 2 * bornPositionProb ψ x) =
      ∑' a : ℤ, transitionProb P X_N X_succ (a + c) a *
        (condSpaceMeasure P S_N s).real (X_N ⁻¹' {a})) :
    quantumInterferenceTerm U ψ v = velocityInterference P S_N X_N X_succ s c := by
  linarith [bornVelocityProb_eq_classical_add_quantumInterference U ψ v,
    velocityInterference_eq_sub P S_N X_N X_succ s c]
end Interference

/-! ### Discretized Model B Operators and Non-Commutativity -/

/-- Discretized Model B position operator $\hat{X}_t(N, \Lambda)$ on
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def discretizedPositionOp (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  diagObservableOp (fun k : Fin N ↦ (k.1 + 1 : ℝ))
lemma discretizedPositionOp_def (N : ℕ) :
    discretizedPositionOp N = diagObservableOp (fun k : Fin N ↦ (k.1 + 1 : ℝ)) := rfl
@[simp, grind =] lemma discretizedPositionOp_apply (N : ℕ) (ψ : EuclideanSpace ℂ (Fin N))
    (k : Fin N) : discretizedPositionOp N ψ k = ((k.1 + 1 : ℝ) : ℂ) * ψ k := rfl
/-- The discretized Model B position operator `discretizedPositionOp N` is self-adjoint. -/
theorem isSelfAdjoint_discretizedPositionOp (N : ℕ) : IsSelfAdjoint (discretizedPositionOp N) :=
  isSelfAdjoint_diagObservableOp _
/-- Discretized Model B velocity operator $\hat{V}_t(N, \Gamma)$ via unitary equivalence $U$. -/
noncomputable def discretizedVelocityOp (N : ℕ)
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  conjugatedObservableOp U (fun j : Fin N ↦ (j.1 + 1 : ℝ))
lemma discretizedVelocityOp_def (N : ℕ)
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    discretizedVelocityOp N U = conjugatedObservableOp U (fun j : Fin N ↦ (j.1 + 1 : ℝ)) := rfl
@[simp, grind =] lemma discretizedVelocityOp_apply (N : ℕ)
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (ψ : EuclideanSpace ℂ (Fin N)) : discretizedVelocityOp N U ψ =
      U (diagObservableOp (fun j : Fin N ↦ (j.1 + 1 : ℝ)) (U.symm ψ)) := rfl
/-- The discretized Model B velocity operator `discretizedVelocityOp N U` is self-adjoint. -/
theorem isSelfAdjoint_discretizedVelocityOp (N : ℕ)
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    IsSelfAdjoint (discretizedVelocityOp N U) :=
  isSelfAdjoint_conjugatedObservableOp U _
/-- For pairwise disjoint partition bins $\Delta$, $P[X_t^\Delta|_\Lambda = \mathrm{bin}\, k] =
P[X_t|_\Lambda \in \Delta_k] = \mathrm{Re}\, \langle \psi \mid \hat{P}_k \psi \rangle$. -/
theorem prob_discretizedBoundedRV_eq_re_inner_rankOne {Ω : Type*} [MeasurableSpace Ω]
    (P_s : Measure Ω) {N : ℕ} (Λ : Set ℝ) (Δ : Fin N → Set ℝ)
    (hdisj : Pairwise (fun i j : Fin N ↦ Disjoint (Δ i) (Δ j)))
    (X_t : Ω → ℝ) (ψ : EuclideanSpace ℂ (Fin N)) (k : Fin N)
    (hψ : P_s.real (boundedRestriction Λ X_t ⁻¹' Δ k) = bornPositionProb ψ k) :
    P_s.real (discretizedBoundedRV N Λ Δ X_t ⁻¹' {PartitionOutcome.bin k}) =
      P_s.real (boundedRestriction Λ X_t ⁻¹' Δ k) ∧
      P_s.real (discretizedBoundedRV N Λ Δ X_t ⁻¹' {PartitionOutcome.bin k}) =
        RCLike.re ⟪ψ, InnerProductSpace.rankOne ℂ
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ψ⟫_ℂ := by
  have hpre : discretizedBoundedRV N Λ Δ X_t ⁻¹' {PartitionOutcome.bin k} =
      boundedRestriction Λ X_t ⁻¹' Δ k := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨mem_of_discretizedBoundedRV_eq_bin,
      discretizedBoundedRV_eq_bin_of_pairwiseDisjoint hdisj⟩
  rw [hpre]; exact ⟨rfl, hψ.trans (bornPositionProb_eq_re_inner_rankOne ψ k)⟩
/-- Non-commutativity of `discretizedPositionOp N` and `discretizedVelocityOp N U` from a
nonzero off-diagonal matrix element between distinct bins $k' \neq k$. -/
theorem discretizedPositionOp_discretizedVelocityOp_ne_comm (N : ℕ)
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    {k k' : Fin N} (hne : k' ≠ k)
    (hoff : (discretizedVelocityOp N U (EuclideanSpace.single k 1)) k' ≠ 0) :
    discretizedPositionOp N ∘L discretizedVelocityOp N U ≠
      discretizedVelocityOp N U ∘L discretizedPositionOp N :=
  diagObservableOp_conjugatedObservableOp_ne_comm (fun i : Fin N ↦ (i.1 + 1 : ℝ)) U
    (fun j : Fin N ↦ (j.1 + 1 : ℝ)) (fun hv ↦ hne (Fin.ext (Nat.cast_injective
      (add_right_cancel hv)))) hoff
/-- Whenever $0 < N$ and every position basis state satisfies the entropic uncertainty lower
bound $D > 0$, `discretizedPositionOp N` and `discretizedVelocityOp N U` do not commute. -/
theorem discretizedPositionOp_discretizedVelocityOp_ne_comm_of_basis_entropy_pos
    (N : ℕ) (hN : 0 < N) (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    {D : ℝ} (hD : 0 < D) (hent : ∀ k : Fin N,
      D ≤ ∑ j : Fin N, Real.negMulLog (bornVelocityProb U (EuclideanSpace.single k 1) j)) :
    discretizedPositionOp N ∘L discretizedVelocityOp N U ≠
      discretizedVelocityOp N U ∘L discretizedPositionOp N :=
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hinj : Function.Injective (fun i : Fin N ↦ (i.1 + 1 : ℝ)) :=
    fun _ _ hij ↦ Fin.ext (Nat.cast_injective (add_right_cancel hij))
  diagObservableOp_conjugatedObservableOp_ne_comm_of_basis_entropy_pos _ hinj U _ hinj hD hent

end Papers.arxiv_1803_04916
