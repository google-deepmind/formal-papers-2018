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

public import Papers.arxiv_1802_04926.Defs
public import Papers.arxiv_1802_04926.PauliTest
public import Papers.arxiv_1802_04926.EmbezzlementBound
public import Papers.arxiv_1802_04926.Game
public import Papers.arxiv_1802_04926.SoundnessAux
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Soundness Part (d) and Entropic Dimension Lower Bound (`lem:soundness`)

This module proves the eigenbasis-free coherent embezzlement reduction for Part (d) of `G_{3EMB}`
and derives the bipartite entropic dimension lower bound used across both cuts `(V, A) : B` and
`(V, B) : A` in Lemma 8 (`lem:soundness`) of Ji, Leung, and Vidick (`arXiv:1802.04926`).

## Main results

* `soundness_part_d_embezzle`: reduces Part (d) winning probability + Parts (b)–(c) closeness bounds
  to coherent embezzlement `(X₁V ⊗ X₁A ⊗ X₁B) |embBranch0 ψ'⟩ ≈ |embBranch1 ψ'⟩` with error
  `O(ε^{1/4})`.
* `dim_lower_bound_of_embezzle`: converts coherent embezzlement between `embBranch0 ψ'` and
  `embBranch1 ψ'` into a lower bound `2^(1/(4 δ)) ≤ 64 * dim` via
  `bipartite_embezzlement_rank_bound`.
* `swap23_embezzle_norm`: symmetry of the coherent embezzlement error under swapping `P_A` and
  `P_B`.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Auxiliary rank, entropy, and rpow helpers -/

private theorem rank_kronecker_le {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    (P ⊗ₖ Q).rank ≤ Fintype.card α * Q.rank := by
  classical
  let b := Module.finBasis ℂ (LinearMap.range Q.mulVecLin)
  let r := Module.finrank ℂ (LinearMap.range Q.mulVecLin)
  have hr : r = Q.rank := rfl
  let C : Matrix β (Fin r) ℂ := fun i k => (b k : β → ℂ) i
  let R : Matrix (Fin r) β ℂ := fun k j =>
    b.repr ⟨Q.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  have hQ : Q = C * R := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := b.sum_repr ⟨Q.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have hval := congrArg (fun v : LinearMap.range Q.mulVecLin => (v : β → ℂ) i) hsum
    have hQj : Q.mulVecLin (Pi.single j 1) i = Q i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [hQj] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [C, R]; ring
  have hPQ : P ⊗ₖ Q = (P ⊗ₖ C) * ((1 : Matrix α α ℂ) ⊗ₖ R) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, ← hQ]
  rw [hPQ]
  calc ((P ⊗ₖ C) * ((1 : Matrix α α ℂ) ⊗ₖ R)).rank
      ≤ ((1 : Matrix α α ℂ) ⊗ₖ R).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (α × Fin r) := Matrix.rank_le_card_height _
    _ = Fintype.card α * Q.rank := by rw [Fintype.card_prod, Fintype.card_fin, hr]

private theorem rpow_quarter_sq {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ε := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε]
  congr 1; norm_num

private theorem sqrt_sqrt_eq_rpow_quarter {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (Real.sqrt ε) = ε ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε]
  congr 1; norm_num


/-! ### Part (d): eigenbasis-free coherent embezzlement reduction -/

/-- Per-query rejection bound for the Part `(d)` marginal Pauli-test strategy on
`idealPostState ψ'`. -/
private theorem part_d_pauli_query_le {J₁ J₂ J₃ : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1)
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S₁.meas₃ q).toMeasurement.IsProjective)
    {δ_b : ℝ}
    (hb : ∀ w : MSQuestion,
      ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤ δ_b)
    (r : MSQuestion × MSQuestion × MSQuestion) :
    let S_d : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
        (Bool × Bool) (Bool × Bool) (Bool × Bool)
        ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃) :=
      { state := idealPostState ψ'
        norm_state := norm_idealPostState hψ'
        meas₁ := fun q => pvMarginalPOVM (S₁.meas₁ (true, q))
        meas₂ := fun q => S₁.meas₂ (true, q)
        meas₃ := fun q => S₁.meas₃ (true, q) }
    1 - (∑ v, ∑ a, ∑ b, if pauliTestAccepts r.1 r.2.1 r.2.2 v a b = true then
        S_d.prob r.1 r.2.1 r.2.2 v a b else 0) ≤
      4 * (1 - ∑ p, ∑ a, ∑ b, if game3EMB_d.accepts r p a b = true then
        S₁.prob (true, r.1) (true, r.2.1) (true, r.2.2) p a b else 0) + 4 * δ_b ^ 2 := by
  intro S_d
  let ψ'' := idealPostState ψ'
  have hSd_P1 : ∀ q, (S_d.meas₁ q).toMeasurement.IsProjective :=
    fun q => isProjective_pvMarginalPOVM _ (hP1 (true, q))
  have hSd_P2 : ∀ q, (S_d.meas₂ q).toMeasurement.IsProjective := fun q => hP2 (true, q)
  have hSd_P3 : ∀ q, (S_d.meas₃ q).toMeasurement.IsProjective := fun q => hP3 (true, q)
  rcases r with ⟨qV, qA, qB⟩
  let R : Matrix ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃))
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) ℂ :=
    ∑ v : Bool × Bool, ∑ a : Bool × Bool, ∑ b : Bool × Bool,
      if pauliTestAccepts qV qA qB v a b = false then
        tripleKron ((S_d.meas₁ qV).effect v) ((S_d.meas₂ qA).effect a) ((S_d.meas₃ qB).effect b)
      else 0
  have hR_H : R.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [R]; simp only [conjTranspose_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact ((((S_d.meas₁ qV).posSemidef v).kronecker
        ((S_d.meas₂ qA).posSemidef a)).kronecker
        ((S_d.meas₃ qB).posSemidef b)).isHermitian.eq
    · exact conjTranspose_zero
  have hR_sq : R * R = R := by
    have htm : ∀ v a b v' a' b',
        tripleKron ((S_d.meas₁ qV).effect v) ((S_d.meas₂ qA).effect a)
          ((S_d.meas₃ qB).effect b) *
        tripleKron ((S_d.meas₁ qV).effect v') ((S_d.meas₂ qA).effect a')
          ((S_d.meas₃ qB).effect b') =
        if v = v' ∧ a = a' ∧ b = b' then
          tripleKron ((S_d.meas₁ qV).effect v) ((S_d.meas₂ qA).effect a)
            ((S_d.meas₃ qB).effect b)
        else 0 := by
      intro v a b v' a' b'
      rw [tripleKron_mul_tripleKron]
      by_cases h : v = v' ∧ a = a' ∧ b = b'
      · rcases h with ⟨rfl, rfl, rfl⟩
        have h1 : (S_d.meas₁ qV).effect v * (S_d.meas₁ qV).effect v =
            (S_d.meas₁ qV).effect v := hSd_P1 qV v
        have h2 : (S_d.meas₂ qA).effect a * (S_d.meas₂ qA).effect a =
            (S_d.meas₂ qA).effect a := hSd_P2 qA a
        have h3 : (S_d.meas₃ qB).effect b * (S_d.meas₃ qB).effect b =
            (S_d.meas₃ qB).effect b := hSd_P3 qB b
        simp only [and_self, ite_true, h1, h2, h3]
      · simp only [h, ite_false]; simp only [not_and_or] at h
        rcases h with hv | ha | hb
        · rw [projective_effect_mul_of_ne _ (hSd_P1 qV) hv, tripleKron, zero_kronecker,
            zero_kronecker]
        · rw [projective_effect_mul_of_ne _ (hSd_P2 qA) ha, tripleKron, kronecker_zero,
            zero_kronecker]
        · rw [projective_effect_mul_of_ne _ (hSd_P3 qB) hb, tripleKron, kronecker_zero]
    dsimp only [R]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hacc
    · rw [Finset.sum_eq_single v (fun v' _ hv' => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            split_ifs <;> [rw [htm]; skip] <;> simp [Ne.symm hv']) (by simp)]
      rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun _ _ => by
            split_ifs <;> [rw [htm]; skip] <;> simp [Ne.symm ha']) (by simp)]
      rw [Finset.sum_eq_single b (fun b' _ hb' => by
            split_ifs <;> [rw [htm]; skip] <;> simp [Ne.symm hb']) (by simp)]
      simp [hacc, htm]
    · simp
  let P0 := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
    (pvBitUProj0 (S₁.meas₁ (true, qV)))
  have hP0_H : P0ᴴ = P0 := by
    dsimp only [P0]; rw [conjTranspose_tripleOp1, (pvBitUProj0_isHermitian _).eq]
  have hre_norm : ∀ u : EuclideanSpace ℂ
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)),
      ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re := fun u => by
    have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq u)
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h.symm
  have hrej_pauli : 1 - (∑ v, ∑ a, ∑ b, if pauliTestAccepts qV qA qB v a b = true then
        S_d.prob qV qA qB v a b else 0) =
      ‖(WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 := by
    rw [hre_norm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR_H.eq, hR_sq]
    have hsub : 1 - (∑ v, ∑ a, ∑ b, if pauliTestAccepts qV qA qB v a b = true then
          S_d.prob qV qA qB v a b else 0) =
        ∑ v, ∑ a, ∑ b, if pauliTestAccepts qV qA qB v a b = false then
          S_d.prob qV qA qB v a b else 0 := by
      rw [← S_d.sum_prob qV qA qB]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by cases pauliTestAccepts qV qA qB v a b <;> simp
    rw [hsub]
    dsimp only [R]
    simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by
        split_ifs
        · exact S_d.prob_eq ..
        · simp
  have hrej_d : 1 - (∑ p, ∑ a, ∑ b, if game3EMB_d.accepts (qV, qA, qB) p a b = true then
        S₁.prob (true, qV) (true, qA) (true, qB) p a b else 0) =
      ‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ ^ 2 := by
    rw [hre_norm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR_H.eq, hR_sq,
      star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hP0_H]
    have hP0RP0 : P0 * (R * P0) =
        ∑ v : Bool × Bool, ∑ a : Bool × Bool, ∑ b : Bool × Bool,
          if pauliTestAccepts qV qA qB v a b = false then
            tripleKron ((S₁.meas₁ (true, qV)).effect (false, v))
              ((S₁.meas₂ (true, qA)).effect a) ((S₁.meas₃ (true, qB)).effect b)
          else 0 := by
      dsimp only [R]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · dsimp only [P0, S_d]
        rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          ← (commute_pvBitUProj0_pvMarginalPOVM_effect _ (hP1 (true, qV)) v).eq,
          ← Matrix.mul_assoc, pvBitUProj0_mul_self _ (hP1 (true, qV)),
          pvBitUProj0_mul_pvMarginalPOVM_effect _ (hP1 (true, qV)) v]
      · simp
    rw [Matrix.mul_assoc, hP0RP0]
    have hsub : 1 - (∑ p, ∑ a, ∑ b, if game3EMB_d.accepts (qV, qA, qB) p a b = true then
          S₁.prob (true, qV) (true, qA) (true, qB) p a b else 0) =
        ∑ v, ∑ a, ∑ b, if pauliTestAccepts qV qA qB v a b = false then
          S₁.prob (true, qV) (true, qA) (true, qB) (false, v) a b else 0 := by
      rw [← S₁.sum_prob (true, qV) (true, qA) (true, qB)]
      simp_rw [Fintype.sum_prod_type (f := fun p : PVAnswer => _), Fintype.sum_bool,
        game3EMB_d_accepts, Bool.true_or, ite_true, Bool.false_or]
      rw [add_sub_add_left_eq_sub]
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by cases pauliTestAccepts qV qA qB v a b <;> simp
    rw [hsub]
    simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by
        split_ifs
        · exact S₁.prob_eq ..
        · simp
  rw [hrej_pauli, hrej_d]
  have hvec : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) -
      WithLp.toLp 2 (R *ᵥ ((WithLp.toLp 2 (P0 *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ'').ofLp) := by
    ext p
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, mulVec_sub,
      mulVec_smul]
    ring
  have htri : (Real.sqrt 2)⁻¹ * ‖(WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      ‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ + δ_b := by
    have h1 := congrArg norm hvec
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))] at h1
    rw [h1]
    have h2 := norm_proj_mulVec_le hR_H hR_sq
      ((WithLp.toLp 2 (P0 *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ'')
    have h2' : ‖(WithLp.toLp 2 (P0 *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ''‖ ≤ δ_b := hb qV
    have hns := norm_sub_le
      (WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (R *ᵥ ((WithLp.toLp 2 (P0 *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ'').ofLp))
    linarith
  have hmul : ‖(WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Real.sqrt 2 * (‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ +
        δ_b) := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have := mul_le_mul_of_nonneg_left htri hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  have hsq : ‖(WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ^ 2 ≤
      2 * (‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ + δ_b) ^ 2 := by
    calc ‖(WithLp.toLp 2 (R *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ^ 2
        ≤ (Real.sqrt 2 *
            (‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ + δ_b)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (R *ᵥ ψ''.ofLp) :
            EuclideanSpace ℂ _)]) hmul
      _ = 2 * (‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ +
            δ_b) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg
    (‖(WithLp.toLp 2 (R *ᵥ (P0 *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ - δ_b)]

/-- Auxiliary winning probability lower bound for the Part `(d)` marginal Pauli-test strategy on
`idealPostState ψ'`. -/
private theorem part_d_pauli_winProb_ge {J₁ J₂ J₃ : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1)
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S₁.meas₃ q).toMeasurement.IsProjective)
    {C₁ C₂ ε : ℝ} (hε0 : 0 ≤ ε)
    (hS1_d : 1 - C₁ * Real.sqrt ε ≤ game3EMB_d.winProb S₁)
    (hb : ∀ w : MSQuestion,
      ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤
        C₂ * ε ^ (1 / 4 : ℝ)) :
    1 - (4 * C₁ + 4 * C₂ ^ 2) * Real.sqrt ε ≤
      pauliTestGame.winProb
        { state := idealPostState ψ'
          norm_state := norm_idealPostState hψ'
          meas₁ := fun q => pvMarginalPOVM (S₁.meas₁ (true, q))
          meas₂ := fun q => S₁.meas₂ (true, q)
          meas₃ := fun q => S₁.meas₃ (true, q) } := by
  let S_d : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool)
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃) :=
    { state := idealPostState ψ'
      norm_state := norm_idealPostState hψ'
      meas₁ := fun q => pvMarginalPOVM (S₁.meas₁ (true, q))
      meas₂ := fun q => S₁.meas₂ (true, q)
      meas₃ := fun q => S₁.meas₃ (true, q) }
  let δ_b : ℝ := C₂ * ε ^ (1 / 4 : ℝ)
  have hδ_b_sq : δ_b ^ 2 = C₂ ^ 2 * Real.sqrt ε := by
    dsimp only [δ_b]; rw [mul_pow, rpow_quarter_sq hε0]
  have hsum_seed :
      ∑ r : MSQuestion × MSQuestion × MSQuestion, (pauliTestGame.seed r).toReal = 1 := by
    have h1 := pauliTestGame.seed.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun r _ => pauliTestGame.seed.apply_ne_top r), h1,
      ENNReal.toReal_one]
  have h1_sub :
      1 - pauliTestGame.winProb S_d ≤ 4 * (1 - game3EMB_d.winProb S₁) + 4 * δ_b ^ 2 := by
    rw [ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum]
    have hsd_eq : ∀ r, (game3EMB_d.seed r).toReal = (pauliTestGame.seed r).toReal := fun r => by
      rw [game3EMB_d_seed_toReal, pauliTestGame_seed]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, card_msQuestion,
        Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      norm_num
    simp_rw [hsd_eq]
    have hl : 1 - ∑ r, (pauliTestGame.seed r).toReal *
          ∑ v, ∑ a, ∑ b, (if pauliTestAccepts r.1 r.2.1 r.2.2 v a b = true then
            S_d.prob r.1 r.2.1 r.2.2 v a b else 0) =
        ∑ r, (pauliTestGame.seed r).toReal *
          (1 - ∑ v, ∑ a, ∑ b, if pauliTestAccepts r.1 r.2.1 r.2.2 v a b = true then
            S_d.prob r.1 r.2.1 r.2.2 v a b else 0) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_seed]
    have hr : 4 * (1 - ∑ r, (pauliTestGame.seed r).toReal *
          ∑ p, ∑ a, ∑ b, (if game3EMB_d.accepts r p a b = true then
            S₁.prob (true, r.1) (true, r.2.1) (true, r.2.2) p a b else 0)) + 4 * δ_b ^ 2 =
        ∑ r, (pauliTestGame.seed r).toReal *
          (4 * (1 - ∑ p, ∑ a, ∑ b, if game3EMB_d.accepts r p a b = true then
            S₁.prob (true, r.1) (true, r.2.1) (true, r.2.2) p a b else 0) + 4 * δ_b ^ 2) := by
      conv_rhs =>
        simp only [mul_add, Finset.sum_add_distrib]
        arg 2
        rw [← Finset.sum_mul, hsum_seed, one_mul]
      conv_rhs =>
        arg 1
        simp only [mul_left_comm _ (4 : ℝ), ← Finset.mul_sum, mul_sub, mul_one,
          Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hsum_seed, one_mul]; ring
    simp only [pauliTestGame_query, pauliTestGame_accepts, game3EMB_d_query]
    rw [hl, hr]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (part_d_pauli_query_le hψ' S₁ hP1 hP2 hP3 hb r)
        ENNReal.toReal_nonneg
  linarith [h1_sub, hδ_b_sq]

/-- Part (d) eigenbasis-free coherent embezzlement bound: reduces Part (d) winning probability
together with Parts (b)–(c) bounds to `‖(X₁V ⊗ X₁A ⊗ X₁B) |u₀⟩ - |u₁⟩‖ ≤ O(ε^{1/4})`. -/
theorem soundness_part_d_embezzle {J₁ J₂ J₃ : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1)
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S₁.meas₃ q).toMeasurement.IsProjective)
    {C₁ C₂ C₃ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε0 : 0 ≤ ε)
    (hS1_d : 1 - C₁ * Real.sqrt ε ≤ game3EMB_d.winProb S₁)
    (hb : ∀ w : MSQuestion,
      ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤
        C₂ * ε ^ (1 / 4 : ℝ))
    (hc : ‖(WithLp.toLp 2 (tripleOp1 (msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1 -
        (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ (idealPostState ψ').ofLp) :
      EuclideanSpace ℂ _)‖ ≤ C₃ * ε ^ (1 / 4 : ℝ)) :
    let X₁V := msObs (pvMarginalPOVM (S₁.meas₁ (true, .r1))) .r1 0
    let X₁A := msObs (S₁.meas₂ (true, .r1)) .r1 0
    let X₁B := msObs (S₁.meas₃ (true, .r1)) .r1 0
    IsBinaryObs X₁V ∧ IsBinaryObs X₁A ∧ IsBinaryObs X₁B ∧
      ‖(WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) : EuclideanSpace ℂ _) -
        embBranch1 ψ'‖ ≤
        (2100 * Real.sqrt (4 * C₁ + 4 * C₂ ^ 2) + 4 * C₃) * ε ^ (1 / 4 : ℝ) := by
  let ψ'' := idealPostState ψ'
  have hψ'' : ‖ψ''‖ = 1 := norm_idealPostState hψ'
  let S_d : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool)
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃) :=
    { state := ψ''
      norm_state := hψ''
      meas₁ := fun q => pvMarginalPOVM (S₁.meas₁ (true, q))
      meas₂ := fun q => S₁.meas₂ (true, q)
      meas₃ := fun q => S₁.meas₃ (true, q) }
  have hSd_P1 : ∀ q, (S_d.meas₁ q).toMeasurement.IsProjective :=
    fun q => isProjective_pvMarginalPOVM _ (hP1 (true, q))
  have hSd_P2 : ∀ q, (S_d.meas₂ q).toMeasurement.IsProjective := fun q => hP2 (true, q)
  have hSd_P3 : ∀ q, (S_d.meas₃ q).toMeasurement.IsProjective := fun q => hP3 (true, q)
  let C₄ : ℝ := 4 * C₁ + 4 * C₂ ^ 2
  have hC₄_pos : 0 < C₄ := by positivity
  let ε₂ : ℝ := C₄ * Real.sqrt ε
  have hSd_win : 1 - ε₂ ≤ pauliTestGame.winProb S_d :=
    part_d_pauli_winProb_ge hψ' S₁ hP1 hP2 hP3 hε0 hS1_d hb
  -- Extract anticommutation and X₁⊗X₁⊗X₁ stabilizer from S_d
  let X₁V := msObs (S_d.meas₁ .r1) .r1 0
  let Z₁V := msObs (S_d.meas₁ .r2) .r2 1
  let X₁A := msObs (S_d.meas₂ .r1) .r1 0
  let X₁B := msObs (S_d.meas₃ .r1) .r1 0
  have hX₁V : IsBinaryObs X₁V := isBinaryObs_msObs _ (hSd_P1 .r1) .r1 0
  have hZ₁V : IsBinaryObs Z₁V := isBinaryObs_msObs _ (hSd_P1 .r2) .r2 1
  have hX₁A : IsBinaryObs X₁A := isBinaryObs_msObs _ (hSd_P2 .r1) .r1 0
  have hX₁B : IsBinaryObs X₁B := isBinaryObs_msObs _ (hSd_P3 .r1) .r1 0
  refine ⟨hX₁V, hX₁A, hX₁B, ?_⟩
  let X := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃) X₁V
  let Z := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃) Z₁V
  let σZ2 := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
    (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))
  let W := tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) X₁A X₁B
  have hX_bin : IsBinaryObs X := (hX₁V.kronecker isBinaryObs_one).kronecker isBinaryObs_one
  have hZ_bin : IsBinaryObs Z := (hZ₁V.kronecker isBinaryObs_one).kronecker isBinaryObs_one
  have hσ_bin : IsBinaryObs σZ2 :=
    (((isBinaryObs_one.kronecker isBinaryObs_sigmaZ).kronecker isBinaryObs_one).kronecker
      isBinaryObs_one).kronecker isBinaryObs_one
  have hW_bin : IsBinaryObs W := (isBinaryObs_one.kronecker hX₁A).kronecker hX₁B
  have hZX_ac : ‖(WithLp.toLp 2 ((Z * X + X * Z) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      960 * Real.sqrt ε₂ := by
    have h := (pauliTest_ms_approx_relations₁ S_d hSd_P1 hSd_P2 hSd_P3 hSd_win).2.2.1
    rw [AlgState.norm_vector] at h
    exact h.trans_eq (by ring)
  have hWX_stab : ‖(WithLp.toLp 2 ((W * X - 1) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      30 * Real.sqrt ε₂ := by
    have h := pauliTest_stab_err S_d hSd_P1 hSd_P2 hSd_P3 hSd_win .r1 .r1 .r1
      (some 0) (some 0) (some 0) false (by decide)
    rw [AlgState.norm_vector] at h
    have hWX : W * X = tripleKron X₁V X₁A X₁B := by
      dsimp only [W, X]
      rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one]
    rw [hWX]
    simpa [msGroupObs_some, signVal] using h
  have hZ_sub_σ : ‖(WithLp.toLp 2 ((Z - σZ2) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      C₃ * ε ^ (1 / 4 : ℝ) := by
    have hsub : Z - σZ2 = tripleOp1 (Z₁V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) :=
      (tripleOp1_sub _ _).symm
    rw [hsub]; exact hc
  -- Replace Z by σZ2 in the anticommutator on ψ''
  have hσX_ac : ‖(WithLp.toLp 2 ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ ≤
      1020 * Real.sqrt ε₂ + 2 * C₃ * ε ^ (1 / 4 : ℝ) := by
    have hcommW : (Z - σZ2) * W = W * (Z - σZ2) := by
      dsimp only [Z, σZ2, W]
      rw [← tripleOp1_sub, tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron,
        tripleKron_mul_tripleKron]
      simp only [Matrix.mul_one, Matrix.one_mul]
    have hdecomp : (WithLp.toLp 2 ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((Z * X + X * Z) *ᵥ ψ''.ofLp) -
        WithLp.toLp 2 (X *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) -
        WithLp.toLp 2 (W *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) +
        WithLp.toLp 2 ((Z - σZ2) *ᵥ (X *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp))) := by
      ext p
      have hX_id : X * (W * X - 1) = W - X := by
        have hXW : X * W = W * X := by
          dsimp only [X, W]
          rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
          simp only [Matrix.mul_one, Matrix.one_mul]
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hXW, Matrix.mul_assoc, hX_bin.2,
          Matrix.mul_one]
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, mulVec_mulVec]
      rw [hX_id, ← hcommW]
      simp only [Matrix.mul_sub, Matrix.sub_mul, add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hdecomp]
    have h1 : ‖(WithLp.toLp 2 (X *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _)‖ ≤
        C₃ * ε ^ (1 / 4 : ℝ) := by
      rw [norm_bin_mulVec_eq hX_bin]; exact hZ_sub_σ
    have h2 : ‖(WithLp.toLp 2 (W *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _)‖ ≤
        C₃ * ε ^ (1 / 4 : ℝ) := by
      rw [norm_bin_mulVec_eq hW_bin]; exact hZ_sub_σ
    have h3 : ‖(WithLp.toLp 2 ((Z - σZ2) *ᵥ (X *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp))) :
        EuclideanSpace ℂ _)‖ ≤ 60 * Real.sqrt ε₂ := by
      have hb1 := norm_bin_sub_mulVec_le hZ_bin hσ_bin
        (WithLp.toLp 2 (X *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp)))
      rw [norm_bin_mulVec_eq hX_bin] at hb1
      linarith
    calc _ ≤ ‖(WithLp.toLp 2 ((Z * X + X * Z) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _) -
            WithLp.toLp 2 (X *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) -
            WithLp.toLp 2 (W *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp))‖ +
          ‖(WithLp.toLp 2 ((Z - σZ2) *ᵥ (X *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp))) :
            EuclideanSpace ℂ _)‖ := norm_add_le _ _
      _ ≤ (‖(WithLp.toLp 2 ((Z * X + X * Z) *ᵥ ψ''.ofLp) : EuclideanSpace ℂ _)‖ +
            ‖(WithLp.toLp 2 (X *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _)‖) +
          ‖(WithLp.toLp 2 (W *ᵥ ((Z - σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 ((Z - σZ2) *ᵥ (X *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp))) :
            EuclideanSpace ℂ _)‖ := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 1020 * Real.sqrt ε₂ + 2 * C₃ * ε ^ (1 / 4 : ℝ) := by linarith
  -- Spectral projectors P0_V2, P1_V2 of σZ2
  let P0_V2 := (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + σZ2)
  let P1_V2 := (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) - σZ2)
  have hP0_H : P0_V2.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hσ_bin.1.eq]
    simp [P0_V2]
  have hP1_H : P1_V2.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hσ_bin.1.eq]
    simp [P1_V2]
  have hP0_sq : P0_V2 * P0_V2 = P0_V2 := by
    dsimp only [P0_V2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hσ_bin.2]
    ext i j; simp; ring
  have hP1_sq : P1_V2 * P1_V2 = P1_V2 := by
    dsimp only [P1_V2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hσ_bin.2]
    ext i j; simp; ring
  have hP0_u0 : P0_V2 *ᵥ (embBranch0 ψ').ofLp = (embBranch0 ψ').ofLp := by
    dsimp only [P0_V2, σZ2]
    rw [smul_mulVec, add_mulVec, one_mulVec, pauliIZ_mulVec_embBranch0]
    ext p; simp; ring
  have hP0_u1 : P0_V2 *ᵥ (embBranch1 ψ').ofLp = 0 := by
    dsimp only [P0_V2, σZ2]
    rw [smul_mulVec, add_mulVec, one_mulVec, pauliIZ_mulVec_embBranch1]
    ext p; simp
  have hP1_u0 : P1_V2 *ᵥ (embBranch0 ψ').ofLp = 0 := by
    dsimp only [P1_V2, σZ2]
    rw [smul_mulVec, sub_mulVec, one_mulVec, pauliIZ_mulVec_embBranch0]
    ext p; simp
  have hP1_u1 : P1_V2 *ᵥ (embBranch1 ψ').ofLp = (embBranch1 ψ').ofLp := by
    dsimp only [P1_V2, σZ2]
    rw [smul_mulVec, sub_mulVec, one_mulVec, pauliIZ_mulVec_embBranch1]
    ext p; simp; ring
  have hP0_mul_ac : P0_V2 *ᵥ ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp) =
      ((Real.sqrt 2 : ℝ) : ℂ) • (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) := by
    have hP0σ : P0_V2 * σZ2 = P0_V2 := by
      dsimp only [P0_V2]; rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hσ_bin.2, add_comm]
    dsimp only [ψ'']; rw [idealPostState_eq]
    rw [WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_smul, add_mulVec]
    simp only [mulVec_add, ← mulVec_mulVec]
    rw [pauliIZ_mulVec_embBranch0, pauliIZ_mulVec_embBranch1, mulVec_neg, mulVec_neg,
      mulVec_mulVec _ P0_V2 σZ2, mulVec_mulVec _ P0_V2 σZ2, hP0σ]
    have h2inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
      rw [show (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one, one_mul]
    ext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) p +
          (P0_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) p +
          ((P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) p + -(P0_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) p))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) * (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) p := by ring
      _ = _ := by rw [h2inv]
  have hP1_mul_ac : P1_V2 *ᵥ ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp) =
      -((Real.sqrt 2 : ℝ) : ℂ) • (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) := by
    have hP1σ : P1_V2 * σZ2 = -P1_V2 := by
      dsimp only [P1_V2]
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hσ_bin.2, ← smul_neg, neg_sub]
    dsimp only [ψ'']; rw [idealPostState_eq]
    rw [WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_smul, add_mulVec]
    simp only [mulVec_add, ← mulVec_mulVec]
    rw [pauliIZ_mulVec_embBranch0, pauliIZ_mulVec_embBranch1, mulVec_neg, mulVec_neg,
      mulVec_mulVec _ P1_V2 σZ2, mulVec_mulVec _ P1_V2 σZ2, hP1σ, neg_mulVec, neg_mulVec]
    have h2inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
      rw [show (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one, one_mul]
    ext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-(P1_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) p +
          -(P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) p +
          ((P1_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) p + -(P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) p))
        = -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) * (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) p := by ring
      _ = _ := by rw [h2inv]
  let δ_ac : ℝ := 1020 * Real.sqrt ε₂ + 2 * C₃ * ε ^ (1 / 4 : ℝ)
  have hP0_Xu0 : Real.sqrt 2 *
      ‖(WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) : EuclideanSpace ℂ _)‖ ≤ δ_ac := by
    have h1 := norm_proj_mulVec_le hP0_H hP0_sq (WithLp.toLp 2 ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp))
    have h2 : (WithLp.toLp 2 (P0_V2 *ᵥ ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _) =
        ((Real.sqrt 2 : ℝ) : ℂ) •
          WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) := by
      ext p; exact congrFun hP0_mul_ac p
    rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at h1
    exact h1.trans hσX_ac
  have hP1_Xu1 : Real.sqrt 2 *
      ‖(WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)‖ ≤ δ_ac := by
    have h1 := norm_proj_mulVec_le hP1_H hP1_sq (WithLp.toLp 2 ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp))
    have h2 : (WithLp.toLp 2 (P1_V2 *ᵥ ((σZ2 * X + X * σZ2) *ᵥ ψ''.ofLp)) : EuclideanSpace ℂ _) =
        -((Real.sqrt 2 : ℝ) : ℂ) •
          WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) := by
      ext p; exact congrFun hP1_mul_ac p
    rw [h2, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at h1
    exact h1.trans hσX_ac
  -- Combine P1_V2 * (W * X - 1) ψ'' with hP0_Xu0 and hP1_Xu1
  have hfinal_id : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) : EuclideanSpace ℂ _) -
          embBranch1 ψ') =
      WithLp.toLp 2 (P1_V2 *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp)) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (W *ᵥ (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp))) -
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (W *ᵥ (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp))) := by
    have hWX : W * X = tripleKron X₁V X₁A X₁B := by
      dsimp only [W, X]
      rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one]
    have hP1W : P1_V2 * W = W * P1_V2 := by
      have hσW : σZ2 * W = W * σZ2 := by
        dsimp only [σZ2, W]
        rw [tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
        simp only [Matrix.mul_one, Matrix.one_mul]
      dsimp only [P1_V2]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hσW]
    have hP0_add_P1 : P0_V2 + P1_V2 = 1 := by
      dsimp only [P0_V2, P1_V2]; ext i j; simp; ring
    ext p
    have hP1_stab : (P1_V2 *ᵥ ((W * X - 1) *ᵥ ψ''.ofLp)) p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((W *ᵥ (P1_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp))) p +
            (W *ᵥ (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp))) p - (embBranch1 ψ').ofLp p) := by
      dsimp only [ψ'']; rw [idealPostState_eq]
      rw [WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_smul, sub_mulVec, one_mulVec,
        mulVec_sub]
      simp only [mulVec_add]
      rw [hP1_u0, hP1_u1]
      simp only [← mulVec_mulVec]
      rw [mulVec_mulVec _ P1_V2 W, mulVec_mulVec _ P1_V2 W, hP1W]
      simp only [← mulVec_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, zero_add, smul_eq_mul]
    have hsum_P : (W *ᵥ (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp))) p +
        (W *ᵥ (P1_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp))) p =
        (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) p := by
      rw [← Pi.add_apply, ← mulVec_add, ← add_mulVec, hP0_add_P1, one_mulVec, mulVec_mulVec, hWX]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    rw [hP1_stab, ← hsum_P]; ring
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnorm_lhs : (Real.sqrt 2)⁻¹ *
      ‖(WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) : EuclideanSpace ℂ _) -
        embBranch1 ψ'‖ ≤
      30 * Real.sqrt ε₂ + (Real.sqrt 2)⁻¹ *
        (‖(WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)‖) := by
    have h1 := congrArg norm hfinal_id
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt2_pos)] at h1
    rw [h1]
    have hA := (norm_proj_mulVec_le hP1_H hP1_sq
      (WithLp.toLp 2 ((W * X - 1) *ᵥ ψ''.ofLp))).trans hWX_stab
    have hB : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (WithLp.toLp 2 (W *ᵥ (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp))) : EuclideanSpace ℂ _)‖ =
        (Real.sqrt 2)⁻¹ *
        ‖(WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) : EuclideanSpace ℂ _)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt2_pos),
        norm_bin_mulVec_eq hW_bin]
    have hC : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (WithLp.toLp 2 (W *ᵥ (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp))) : EuclideanSpace ℂ _)‖ =
        (Real.sqrt 2)⁻¹ *
        ‖(WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt2_pos),
        norm_bin_mulVec_eq hW_bin]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [hB, hC]
    linarith
  have hmul_s2 : ‖(WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) :
      EuclideanSpace ℂ _) - embBranch1 ψ'‖ ≤
      Real.sqrt 2 * (30 * Real.sqrt ε₂) +
        (‖(WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)‖) := by
    have h := mul_le_mul_of_nonneg_left hnorm_lhs hsqrt2_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul, mul_add] at h
    rwa [← mul_assoc (Real.sqrt 2) (Real.sqrt 2)⁻¹, mul_inv_cancel₀ hsqrt2_pos.ne', one_mul] at h
  have hsum_P : ‖(WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) : EuclideanSpace ℂ _)‖ +
      ‖(WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)‖ ≤
      2 * δ_ac := by
    have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (P0_V2 *ᵥ (X *ᵥ (embBranch0 ψ').ofLp)) :
      EuclideanSpace ℂ _),
      norm_nonneg (WithLp.toLp 2 (P1_V2 *ᵥ (X *ᵥ (embBranch1 ψ').ofLp)) : EuclideanSpace ℂ _)]
  have hsqrt_ε₂ : Real.sqrt ε₂ = Real.sqrt C₄ * ε ^ (1 / 4 : ℝ) := by
    dsimp only [ε₂]; rw [Real.sqrt_mul hC₄_pos.le, sqrt_sqrt_eq_rpow_quarter hε0]
  have h30 : Real.sqrt 2 * (30 * Real.sqrt ε₂) ≤ 60 * Real.sqrt ε₂ := by
    nlinarith [Real.sqrt_nonneg ε₂]
  have htot : Real.sqrt 2 * (30 * Real.sqrt ε₂) + 2 * δ_ac ≤
      (2100 * Real.sqrt C₄ + 4 * C₃) * ε ^ (1 / 4 : ℝ) := by
    dsimp only [δ_ac]
    rw [hsqrt_ε₂] at h30 ⊢
    linarith
  linarith

/-! ### Entropic dimension lower bound across cuts `(V, A) : B` and `(V, B) : A` -/

private theorem partialTraceLeft_pureState_embBranch0 {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [Fintype J₂]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    partialTraceLeft (pureState (embBranch0 ψ')) =
      (pureState ket0 ⊗ₖ pureState ket0) ⊗ₖ partialTraceLeft (pureState ψ') := by
  ext ⟨⟨b₁, b₂⟩, j₃⟩ ⟨⟨b₁', b₂'⟩, j₃'⟩
  simp only [partialTraceLeft_apply, pureState_apply, embBranch0_ofLp, kronecker_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x₁; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  have hk0 : ket0.ofLp false = 1 := by simp [ket0_apply]
  have hk0t : ket0.ofLp true = 0 := by simp [ket0_apply]
  have hinner : ∀ (q₁ : Bool × Bool) (j₁ : J₁),
      ∑ q₂ : Bool × Bool, ∑ j₂ : J₂,
        (ket0.ofLp q₁.1 * ket0.ofLp q₁.2 * ket0.ofLp q₂.1 * ket0.ofLp q₂.2 *
          ket0.ofLp b₁ * ket0.ofLp b₂ * ψ'.ofLp ((j₁, j₂), j₃)) *
        star (ket0.ofLp q₁.1 * ket0.ofLp q₁.2 * ket0.ofLp q₂.1 * ket0.ofLp q₂.2 *
          ket0.ofLp b₁' * ket0.ofLp b₂' * ψ'.ofLp ((j₁, j₂), j₃')) =
        (ket0.ofLp q₁.1 * star (ket0.ofLp q₁.1)) * (ket0.ofLp q₁.2 * star (ket0.ofLp q₁.2)) *
        (ket0.ofLp b₁ * star (ket0.ofLp b₁') * (ket0.ofLp b₂ * star (ket0.ofLp b₂'))) *
        ∑ j₂ : J₂, ψ'.ofLp ((j₁, j₂), j₃) * star (ψ'.ofLp ((j₁, j₂), j₃')) := by
    intro q₁ j₁
    rw [Finset.sum_eq_single (false, false)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by
        rw [hk0]; simp only [star_one, star_mul']; ring
    · intro ⟨a₁, a₂⟩ _ hne
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      cases a₁ <;> cases a₂
      · exact absurd rfl hne
      · simp [hk0t]
      · simp [hk0t]
      · simp [hk0t]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (false, false)]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => by rw [hk0]; simp only [star_one, one_mul, mul_one]
  · intro ⟨v₁, v₂⟩ _ hne
    refine Finset.sum_eq_zero fun j₁ _ => ?_
    cases v₁ <;> cases v₂
    · exact absurd rfl hne
    · simp [hk0t]
    · simp [hk0t]
    · simp [hk0t]
  · simp

private theorem partialTraceLeft_pureState_embBranch1 {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [Fintype J₂]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    partialTraceLeft (pureState (embBranch1 ψ')) =
      (((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) ⊗ₖ pureState ket1) ⊗ₖ
        partialTraceLeft (pureState ψ') := by
  ext ⟨⟨b₁, b₂⟩, j₃⟩ ⟨⟨b₁', b₂'⟩, j₃'⟩
  simp only [partialTraceLeft_apply, pureState_apply, embBranch1_ofLp, kronecker_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x₁; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  have hk1 : ket1.ofLp true = 1 := by simp [ket1_apply]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hepr : ∑ a₁ : Bool, eprState.ofLp (a₁, b₁) * star (eprState.ofLp (a₁, b₁')) =
      (2 : ℂ)⁻¹ * (if b₁ = b₁' then 1 else 0) := by
    rw [Fintype.sum_bool]
    cases b₁ <;> cases b₁' <;> simp [eprState_apply, hsq]
  have hplus : ∑ v₁ : Bool, ketPlus.ofLp v₁ * star (ketPlus.ofLp v₁) = 1 := by
    rw [Fintype.sum_bool]; simp [ketPlus_apply]; ring_nf
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h2]; norm_num
  have hinner : ∀ (q₁ : Bool × Bool) (j₁ : J₁),
      ∑ q₂ : Bool × Bool, ∑ j₂ : J₂,
        (ketPlus.ofLp q₁.1 * ket1.ofLp q₁.2 * eprState.ofLp (q₂.1, b₁) * ket1.ofLp q₂.2 *
          ket1.ofLp b₂ * ψ'.ofLp ((j₁, j₂), j₃)) *
        star (ketPlus.ofLp q₁.1 * ket1.ofLp q₁.2 * eprState.ofLp (q₂.1, b₁') * ket1.ofLp q₂.2 *
          ket1.ofLp b₂' * ψ'.ofLp ((j₁, j₂), j₃')) =
        (ketPlus.ofLp q₁.1 * star (ketPlus.ofLp q₁.1)) * (ket1.ofLp q₁.2 * star (ket1.ofLp q₁.2)) *
        ((2 : ℂ)⁻¹ * (if b₁ = b₁' then 1 else 0) * (ket1.ofLp b₂ * star (ket1.ofLp b₂'))) *
        ∑ j₂ : J₂, ψ'.ofLp ((j₁, j₂), j₃) * star (ψ'.ofLp ((j₁, j₂), j₃')) := by
    intro q₁ j₁
    rw [Fintype.sum_prod_type]
    have hcol : ∀ a₁ : Bool,
        ∑ a₂ : Bool, ∑ j₂ : J₂,
          (ketPlus.ofLp q₁.1 * ket1.ofLp q₁.2 * eprState.ofLp (a₁, b₁) * ket1.ofLp a₂ *
            ket1.ofLp b₂ * ψ'.ofLp ((j₁, j₂), j₃)) *
          star (ketPlus.ofLp q₁.1 * ket1.ofLp q₁.2 * eprState.ofLp (a₁, b₁') * ket1.ofLp a₂ *
            ket1.ofLp b₂' * ψ'.ofLp ((j₁, j₂), j₃')) =
          (eprState.ofLp (a₁, b₁) * star (eprState.ofLp (a₁, b₁'))) *
          ((ketPlus.ofLp q₁.1 * star (ketPlus.ofLp q₁.1)) *
            (ket1.ofLp q₁.2 * star (ket1.ofLp q₁.2)) *
            (ket1.ofLp b₂ * star (ket1.ofLp b₂')) *
            ∑ j₂ : J₂, ψ'.ofLp ((j₁, j₂), j₃) * star (ψ'.ofLp ((j₁, j₂), j₃'))) := fun a₁ => by
      rw [Finset.sum_eq_single true (fun a₂ _ ha₂ => Finset.sum_eq_zero fun _ _ => by
        cases a₂ <;> simp_all [ket1_apply]) (by simp)]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by
        rw [hk1]; simp only [star_one, star_mul']; ring
    simp_rw [hcol, ← Finset.sum_mul, hepr]
    ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  have hcol1 : ∀ v₁ : Bool,
      ∑ v₂ : Bool, ∑ j₁ : J₁,
        (ketPlus.ofLp v₁ * star (ketPlus.ofLp v₁)) * (ket1.ofLp v₂ * star (ket1.ofLp v₂)) *
        ((2 : ℂ)⁻¹ * (if b₁ = b₁' then 1 else 0) * (ket1.ofLp b₂ * star (ket1.ofLp b₂'))) *
        ∑ j₂ : J₂, ψ'.ofLp ((j₁, j₂), j₃) * star (ψ'.ofLp ((j₁, j₂), j₃')) =
      (ketPlus.ofLp v₁ * star (ketPlus.ofLp v₁)) *
      (((2 : ℂ)⁻¹ * (if b₁ = b₁' then 1 else 0) * (ket1.ofLp b₂ * star (ket1.ofLp b₂'))) *
        ∑ j₁ : J₁, ∑ j₂ : J₂, ψ'.ofLp ((j₁, j₂), j₃) * star (ψ'.ofLp ((j₁, j₂), j₃'))) := by
    intro v₁
    rw [Finset.sum_eq_single true (fun v₂ _ hv₂ => Finset.sum_eq_zero fun _ _ => by
      cases v₂ <;> simp_all [ket1_apply]) (by simp)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => by rw [hk1]; simp only [star_one]; ring
  simp_rw [hcol1, ← Finset.sum_mul, hplus, one_mul, Fintype.sum_prod_type]

/-- Entropic dimension lower bound from approximate coherent embezzlement between
`embBranch0 ψ'` and `embBranch1 ψ'`. -/
theorem dim_lower_bound_of_embezzle {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)} (hψ' : ‖ψ'‖ = 1)
    {X₁V : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ}
    {X₁A : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ}
    {X₁B : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ}
    (hX₁V : IsBinaryObs X₁V) (hX₁A : IsBinaryObs X₁A) (hX₁B : IsBinaryObs X₁B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / (2 * Real.exp 1))
    (hclose : ‖(WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) :
        EuclideanSpace ℂ _) - embBranch1 ψ'‖ ≤ δ)
    {dim : ℕ} (hrank : (partialTraceLeft (pureState ψ')).rank ≤ 16 * dim) :
    Real.rpow 2 (1 / (4 * δ)) ≤ (64 * dim : ℝ) := by
  have hU : X₁V ⊗ₖ X₁A ∈ unitaryGroup (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) ℂ :=
    (hX₁V.kronecker hX₁A).mem_unitaryGroup
  have hV : X₁B ∈ unitaryGroup ((Bool × Bool) × J₃) ℂ := hX₁B.mem_unitaryGroup
  have hrank1 : (partialTraceLeft (pureState (embBranch1 ψ'))).rank ≤ 64 * dim := by
    rw [partialTraceLeft_pureState_embBranch1]
    calc (((((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) ⊗ₖ pureState ket1) ⊗ₖ
            partialTraceLeft (pureState ψ'))).rank
        ≤ Fintype.card (Bool × Bool) * (partialTraceLeft (pureState ψ')).rank :=
          rank_kronecker_le _ _
      _ = 4 * (partialTraceLeft (pureState ψ')).rank := by simp [Fintype.card_prod]
      _ ≤ 64 * dim := by omega
  have hdm0 : IsDensityMatrix (pureState ket0) := isDensityMatrix_pureState norm_ket0
  have hdm1 : IsDensityMatrix (pureState ket1) := isDensityMatrix_pureState norm_ket1
  have hdm_mix : IsDensityMatrix ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
    refine ⟨?_, ?_⟩
    · have h : (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) = (2⁻¹ : ℝ) • (1 : Matrix Bool Bool ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [h]; exact Matrix.PosSemidef.one.smul (by norm_num)
    · simp [Matrix.trace_smul, Matrix.trace_one]
  have hdm_ψ' : IsDensityMatrix (partialTraceLeft (pureState ψ')) :=
    (isDensityMatrix_pureState hψ').partialTraceLeft
  have hdm_kron : ∀ {α β : Type} [Fintype α] [Fintype β]
      {A : Matrix α α ℂ} {B : Matrix β β ℂ},
      IsDensityMatrix A → IsDensityMatrix B → IsDensityMatrix (A ⊗ₖ B) :=
    fun hA hB => ⟨hA.1.kronecker hB.1, by rw [Matrix.trace_kronecker, hA.2, hB.2, mul_one]⟩
  have hS : 1 ≤ vonNeumannEntropy (partialTraceLeft (pureState (embBranch1 ψ'))) -
      vonNeumannEntropy (partialTraceLeft (pureState (embBranch0 ψ'))) := by
    rw [partialTraceLeft_pureState_embBranch1, partialTraceLeft_pureState_embBranch0,
      vonNeumannEntropy_kronecker (hdm_kron hdm_mix hdm1) hdm_ψ',
      vonNeumannEntropy_kronecker hdm_mix hdm1,
      vonNeumannEntropy_kronecker (hdm_kron hdm0 hdm0) hdm_ψ',
      vonNeumannEntropy_kronecker hdm0 hdm0,
      vonNeumannEntropy_pureState norm_ket0, vonNeumannEntropy_pureState norm_ket1]
    have hmix_ent : vonNeumannEntropy ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) = 1 := by
      have hcard2 : (Fintype.card Bool : ℂ) = 2 := by simp
      rw [← hcard2, vonNeumannEntropy_maximallyMixed, Fintype.card_bool, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num)]
    linarith
  have hbound := bipartite_embezzlement_rank_bound (norm_embBranch0 hψ') (norm_embBranch1 hψ')
    hU hV hδ0 hδ1 hclose hrank1 hS
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound

/-- Symmetry of the coherent embezzlement norm error under swapping players 2 and 3. -/
theorem swap23_embezzle_norm {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
    (X₁V : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
    (X₁A : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ)
    (X₁B : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) :
    ‖(WithLp.toLp 2 (tripleKron X₁V X₁B X₁A *ᵥ (embBranch0 (swap23Vec ψ')).ofLp) :
        EuclideanSpace ℂ _) - embBranch1 (swap23Vec ψ')‖ =
      ‖(WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) :
        EuclideanSpace ℂ _) - embBranch1 ψ'‖ := by
  have heq : (WithLp.toLp 2 (tripleKron X₁V X₁B X₁A *ᵥ (embBranch0 (swap23Vec ψ')).ofLp) :
        EuclideanSpace ℂ _) - embBranch1 (swap23Vec ψ') =
      swap23Vec ((WithLp.toLp 2 (tripleKron X₁V X₁A X₁B *ᵥ (embBranch0 ψ').ofLp) :
        EuclideanSpace ℂ _) - embBranch1 ψ') := by
    ext ⟨⟨⟨q₁, j₁⟩, ⟨q₃, j₃⟩⟩, ⟨q₂, j₂⟩⟩
    simp only [WithLp.ofLp_sub, Pi.sub_apply, swap23Vec_ofLp]
    congr 1
    · simp only [mulVec, dotProduct, tripleKron]
      rw [← Equiv.sum_comp (swap23Equiv ((Bool × Bool) × J₁) ((Bool × Bool) × J₂)
        ((Bool × Bool) × J₃))]
      refine Finset.sum_congr rfl fun ⟨⟨⟨p₁, k₁⟩, ⟨p₂, k₂⟩⟩, ⟨p₃, k₃⟩⟩ _ => ?_
      simp only [swap23Equiv_apply, kronecker_apply, embBranch0_ofLp, swap23Vec_ofLp]
      ring
    · simp only [embBranch1_ofLp, swap23Vec_ofLp]
      have hepr_sym : eprState.ofLp (q₃.1, q₂.1) = eprState.ofLp (q₂.1, q₃.1) := by
        cases q₃.1 <;> cases q₂.1 <;> simp [eprState_apply]
      rw [hepr_sym]; ring
  rw [heq, norm_swap23Vec]


end Papers.arxiv_1802_04926
