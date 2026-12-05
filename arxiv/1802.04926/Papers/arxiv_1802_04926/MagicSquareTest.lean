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

public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Papers.arxiv_1802_04926.MagicSquareAlgebra
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.Algebra.Expect
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.PauliEPR
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Magic Square game and its rigidity (`thm:ms-rigid`)

This module formalizes Theorem 4 (`thm:ms-rigid`, Section 2.2) of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`), building on the
definitions and approximate Pauli-algebra lemmas in `MagicSquareAlgebra`.

## Main results

* `msGame_marginal₁`, `msGame_marginal₂`: uniform question marginals (item 1).
* `msGame_completeness`: probability-1 strategy from commuting anti-commuting pairs (item 3).
* `msGame_rigidity`: `O(√ε)` self-testing rigidity to `|EPR⟩⊗² ⊗ |ψ'⟩` and Pauli observables on
  `r₁, r₂, c₁, c₂` (item 4).
* `thm_ms_rigid`: combined statement of Theorem 4 (`thm:ms-rigid`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Item 1: Uniform marginals of `msGame` -/

/-- Player 1's marginal question distribution in `msGame` is uniform over `MSQuestion`. -/
theorem msGame_marginal₁ :
    msGame.questions.map Prod.fst = Cslib.Probability.PMF.uniformOfFintype MSQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [msGame_questions, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_msQuestion, Nat.cast_ofNat]
  rw [Finset.sum_eq_single q (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx])
    (by simp)]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, card_msQuestion, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Player 2's marginal question distribution in `msGame` is uniform over `MSQuestion`. -/
theorem msGame_marginal₂ :
    msGame.questions.map Prod.snd = Cslib.Probability.PMF.uniformOfFintype MSQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  simp only [msGame_questions, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_msQuestion, Nat.cast_ofNat]
  rw [Finset.sum_eq_single q (fun y _ hy => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy])
    (by simp)]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, card_msQuestion, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-! ### Item 3: Completeness for commuting anti-commuting pairs -/

private theorem mul_four_swap {ι : Type*} [Fintype ι]
    {A B C D : Matrix ι ι ℂ} (h : Commute B C) :
    (A * B) * (C * D) = (A * C) * (B * D) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B C, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc]

private theorem trace_eq_zero_of_anticomm_partner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : IsBinaryObs B) (hAB : A * B = -(B * A)) : A.trace = 0 := by
  have h1 : (B * A * B).trace = A.trace := by rw [trace_mul_cycle, hB.2, Matrix.one_mul]
  have h2 : B * A * B = -A := by
    rw [Matrix.mul_assoc, hAB, Matrix.mul_neg, ← Matrix.mul_assoc, hB.2, Matrix.one_mul]
  rw [h2, trace_neg] at h1
  have h3 : (2 : ℂ) * A.trace = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private theorem trace_pauliWord_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Z₁ X₂ Z₂ : Matrix ι ι ℂ}
    (h1 : IsAntiCommutingPair X₁ Z₁) (h2 : IsAntiCommutingPair X₂ Z₂)
    (cXX : Commute X₁ X₂) (cXZ : Commute X₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZZ : Commute Z₁ Z₂)
    (a b c d : Bool) (hne : (a, b, c, d) ≠ (false, false, false, false)) :
    ((if a then X₁ else 1) * (if b then Z₁ else 1) *
      (if c then X₂ else 1) * (if d then Z₂ else 1)).trace = 0 := by
  have hZX₁ : Z₁ * X₁ = -(X₁ * Z₁) := by rw [h1.2.2, neg_neg]
  have hZX₂ : Z₂ * X₂ = -(X₂ * Z₂) := by rw [h2.2.2, neg_neg]
  cases a <;> cases b <;> cases c <;> cases d
  · exact absurd rfl hne
  · apply trace_eq_zero_of_anticomm_partner h2.1
    simp [hZX₂]
  · apply trace_eq_zero_of_anticomm_partner h2.2.1
    simp [h2.2.2]
  · apply trace_eq_zero_of_anticomm_partner h2.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul]
    calc X₂ * Z₂ * X₂ = X₂ * (-(X₂ * Z₂)) := by rw [Matrix.mul_assoc, hZX₂]
      _ = -(X₂ * (X₂ * Z₂)) := by rw [Matrix.mul_neg]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp [hZX₁]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul, Matrix.mul_one]
    calc Z₁ * Z₂ * X₁ = Z₁ * (X₁ * Z₂) := by rw [Matrix.mul_assoc, ← cXZ.eq]
      _ = -(X₁ * (Z₁ * Z₂)) := by rw [← Matrix.mul_assoc, hZX₁, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul, Matrix.mul_one]
    calc Z₁ * X₂ * X₁ = Z₁ * (X₁ * X₂) := by rw [Matrix.mul_assoc, ← cXX.eq]
      _ = -(X₁ * (Z₁ * X₂)) := by rw [← Matrix.mul_assoc, hZX₁, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul]
    calc Z₁ * X₂ * Z₂ * X₁ = Z₁ * X₂ * (X₁ * Z₂) := by rw [Matrix.mul_assoc, ← cXZ.eq]
      _ = Z₁ * (X₁ * X₂) * Z₂ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X₂ X₁, ← cXX.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = -(X₁ * (Z₁ * X₂ * Z₂)) := by
          simp only [← Matrix.mul_assoc, hZX₁, neg_mul]
  · apply trace_eq_zero_of_anticomm_partner h1.2.1
    simp [h1.2.2]
  · apply trace_eq_zero_of_anticomm_partner h1.2.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * Z₂ * Z₁ = X₁ * (Z₁ * Z₂) := by rw [Matrix.mul_assoc, ← cZZ.eq]
      _ = -(Z₁ * (X₁ * Z₂)) := by rw [← Matrix.mul_assoc, h1.2.2, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.2.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * X₂ * Z₁ = X₁ * (Z₁ * X₂) := by rw [Matrix.mul_assoc, ← cZX.eq]
      _ = -(Z₁ * (X₁ * X₂)) := by rw [← Matrix.mul_assoc, h1.2.2, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.2.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * X₂ * Z₂ * Z₁ = X₁ * X₂ * (Z₁ * Z₂) := by rw [Matrix.mul_assoc, ← cZZ.eq]
      _ = X₁ * (Z₁ * X₂) * Z₂ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X₂ Z₁, ← cZX.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = -(Z₁ * (X₁ * X₂ * Z₂)) := by simp only [← Matrix.mul_assoc, h1.2.2, neg_mul]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * Z₁ * X₁ = X₁ * (-(X₁ * Z₁)) := by rw [Matrix.mul_assoc, hZX₁]
      _ = -(X₁ * (X₁ * Z₁)) := by rw [Matrix.mul_neg]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * Z₁ * Z₂ * X₁ = X₁ * Z₁ * (X₁ * Z₂) := by rw [Matrix.mul_assoc, ← cXZ.eq]
      _ = X₁ * (-(X₁ * Z₁)) * Z₂ := by
          rw [Matrix.mul_assoc X₁ Z₁, ← Matrix.mul_assoc Z₁ X₁, hZX₁, ← Matrix.mul_assoc]
      _ = -(X₁ * (X₁ * Z₁ * Z₂)) := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [Bool.false_eq_true, ite_true, ite_false, Matrix.mul_one]
    calc X₁ * Z₁ * X₂ * X₁ = X₁ * Z₁ * (X₁ * X₂) := by rw [Matrix.mul_assoc, ← cXX.eq]
      _ = X₁ * (-(X₁ * Z₁)) * X₂ := by
          rw [Matrix.mul_assoc X₁ Z₁, ← Matrix.mul_assoc Z₁ X₁, hZX₁, ← Matrix.mul_assoc]
      _ = -(X₁ * (X₁ * Z₁ * X₂)) := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]
  · apply trace_eq_zero_of_anticomm_partner h1.1
    simp only [ite_true]
    calc X₁ * Z₁ * X₂ * Z₂ * X₁ = X₁ * Z₁ * X₂ * (X₁ * Z₂) := by rw [Matrix.mul_assoc, ← cXZ.eq]
      _ = X₁ * Z₁ * (X₁ * X₂) * Z₂ := by
          rw [Matrix.mul_assoc (X₁ * Z₁), ← Matrix.mul_assoc X₂ X₁, ← cXX.eq,
            ← Matrix.mul_assoc]
      _ = X₁ * (-(X₁ * Z₁)) * X₂ * Z₂ := by
          rw [Matrix.mul_assoc X₁ Z₁, ← Matrix.mul_assoc Z₁ X₁, hZX₁, ← Matrix.mul_assoc]
      _ = -(X₁ * (X₁ * Z₁ * X₂ * Z₂)) := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]

private noncomputable def msHonestMeas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₁ Z₁ X₂ Z₂ : Matrix ι ι ℂ)
    (h1 : IsAntiCommutingPair X₁ Z₁) (h2 : IsAntiCommutingPair X₂ Z₂)
    (cXX : Commute X₁ X₂) (cXZ : Commute X₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZZ : Commute Z₁ Z₂) : MSQuestion → POVM (Bool × Bool) ι
  | .r1 => povmOfCommutingObs X₁ X₂ h1.1 h2.1 cXX
  | .r2 => povmOfCommutingObs Z₂ Z₁ h2.2.1 h1.2.1 cZZ.symm
  | .r3 => povmOfCommutingObs (X₁ * Z₂) (Z₁ * X₂) (h1.1.mul_of_commute h2.2.1 cXZ)
      (h1.2.1.mul_of_commute h2.1 cZX) (by
        change (X₁ * Z₂) * (Z₁ * X₂) = (Z₁ * X₂) * (X₁ * Z₂)
        calc (X₁ * Z₂) * (Z₁ * X₂) = (X₁ * Z₁) * (Z₂ * X₂) := mul_four_swap cZZ.symm
          _ = (-(Z₁ * X₁)) * (-(X₂ * Z₂)) := by
              rw [h1.2.2, show Z₂ * X₂ = -(X₂ * Z₂) by rw [h2.2.2, neg_neg]]
          _ = (Z₁ * X₁) * (X₂ * Z₂) := by simp
          _ = (Z₁ * X₂) * (X₁ * Z₂) := mul_four_swap cXX)
  | .c1 => povmOfCommutingObs X₁ Z₂ h1.1 h2.2.1 cXZ
  | .c2 => povmOfCommutingObs X₂ Z₁ h2.1 h1.2.1 cZX.symm
  | .c3 => povmOfCommutingObs (X₁ * X₂) (Z₂ * Z₁) (h1.1.mul_of_commute h2.1 cXX)
      (h2.2.1.mul_of_commute h1.2.1 cZZ.symm) (by
        change (X₁ * X₂) * (Z₂ * Z₁) = (Z₂ * Z₁) * (X₁ * X₂)
        calc (X₁ * X₂) * (Z₂ * Z₁) = (X₁ * X₂) * (Z₁ * Z₂) := by rw [cZZ.eq]
          _ = (X₁ * Z₁) * (X₂ * Z₂) := mul_four_swap cZX.symm
          _ = (-(Z₁ * X₁)) * (-(Z₂ * X₂)) := by rw [h1.2.2, h2.2.2]
          _ = (Z₁ * X₁) * (Z₂ * X₂) := by simp
          _ = (Z₁ * Z₂) * (X₁ * X₂) := mul_four_swap cXZ
          _ = (Z₂ * Z₁) * (X₁ * X₂) := by rw [cZZ.eq])

/-- Given two commuting anti-commuting pairs on each side, there is a unit eigenvalue-1
eigenstate of `msOperator` and a strategy winning `msGame` with probability 1 (`thm:ms-rigid`,
item 3). -/
theorem msGame_completeness {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {X₁₁ Z₁₁ X₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ} {X₂₁ Z₂₁ X₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ}
    (h11 : IsAntiCommutingPair X₁₁ Z₁₁) (h12 : IsAntiCommutingPair X₁₂ Z₁₂)
    (c1XX : Commute X₁₁ X₁₂) (c1XZ : Commute X₁₁ Z₁₂)
    (c1ZX : Commute Z₁₁ X₁₂) (c1ZZ : Commute Z₁₁ Z₁₂)
    (h21 : IsAntiCommutingPair X₂₁ Z₂₁) (h22 : IsAntiCommutingPair X₂₂ Z₂₂)
    (c2XX : Commute X₂₁ X₂₂) (c2XZ : Commute X₂₁ Z₂₂)
    (c2ZX : Commute Z₂₁ X₂₂) (c2ZZ : Commute Z₂₁ Z₂₂) :
    ∃ (ψ : EuclideanSpace ℂ (ι₁ × ι₂)), ‖ψ‖ = 1 ∧
      msOperator X₁₁ Z₁₁ X₁₂ Z₁₂ X₂₁ Z₂₁ X₂₂ Z₂₂ *ᵥ ψ.ofLp = ψ.ofLp ∧
      ∃ S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂,
        S.state = ψ ∧ msGame.quantumWinProb S = 1 := by
  let S₁ := X₁₁ ⊗ₖ X₂₁
  let S₂ := Z₁₁ ⊗ₖ Z₂₁
  let S₃ := X₁₂ ⊗ₖ X₂₂
  let S₄ := Z₁₂ ⊗ₖ Z₂₂
  have hS1_sq : S₁ * S₁ = 1 := by
    simp only [S₁, ← mul_kronecker_mul, h11.1.2, h21.1.2, one_kronecker_one]
  have hS2_sq : S₂ * S₂ = 1 := by
    simp only [S₂, ← mul_kronecker_mul, h11.2.1.2, h21.2.1.2, one_kronecker_one]
  have hS3_sq : S₃ * S₃ = 1 := by
    simp only [S₃, ← mul_kronecker_mul, h12.1.2, h22.1.2, one_kronecker_one]
  have hS4_sq : S₄ * S₄ = 1 := by
    simp only [S₄, ← mul_kronecker_mul, h12.2.1.2, h22.2.1.2, one_kronecker_one]
  have hS12 : Commute S₁ S₂ := by
    change S₁ * S₂ = S₂ * S₁
    simp only [S₁, S₂, ← mul_kronecker_mul, h11.2.2, h21.2.2]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  have hS34 : Commute S₃ S₄ := by
    change S₃ * S₄ = S₄ * S₃
    simp only [S₃, S₄, ← mul_kronecker_mul, h12.2.2, h22.2.2]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  have hS13 : Commute S₁ S₃ := by
    change S₁ * S₃ = S₃ * S₁; simp only [S₁, S₃, ← mul_kronecker_mul, c1XX.eq, c2XX.eq]
  have hS14 : Commute S₁ S₄ := by
    change S₁ * S₄ = S₄ * S₁; simp only [S₁, S₄, ← mul_kronecker_mul, c1XZ.eq, c2XZ.eq]
  have hS23 : Commute S₂ S₃ := by
    change S₂ * S₃ = S₃ * S₂; simp only [S₂, S₃, ← mul_kronecker_mul, c1ZX.eq, c2ZX.eq]
  have hS24 : Commute S₂ S₄ := by
    change S₂ * S₄ = S₄ * S₂; simp only [S₂, S₄, ← mul_kronecker_mul, c1ZZ.eq, c2ZZ.eq]
  let P := (16⁻¹ : ℂ) • ((1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄))
  have hS1P : S₁ * P = P := by
    simp only [P, Matrix.mul_smul, ← Matrix.mul_assoc,
      show S₁ * (1 + S₁) = 1 + S₁ by rw [mul_add, Matrix.mul_one, hS1_sq, add_comm]]
  have hS2P : S₂ * P = P := by
    have h21 : S₂ * (1 + S₁) = (1 + S₁) * S₂ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS12.eq.symm]
    simp only [P, Matrix.mul_smul]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h21,
      Matrix.mul_assoc (1 + S₁) S₂,
      show S₂ * (1 + S₂) = 1 + S₂ by rw [mul_add, Matrix.mul_one, hS2_sq, add_comm]]
  have hS3P : S₃ * P = P := by
    have h31 : S₃ * (1 + S₁) = (1 + S₁) * S₃ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS13.eq.symm]
    have h32 : S₃ * (1 + S₂) = (1 + S₂) * S₃ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS23.eq.symm]
    simp only [P, Matrix.mul_smul]; congr 1
    calc S₃ * ((1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄))
        = (S₃ * (1 + S₁)) * (1 + S₂) * (1 + S₃) * (1 + S₄) := by simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (S₃ * (1 + S₂)) * (1 + S₃) * (1 + S₄) := by
          rw [h31]; simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (1 + S₂) * (S₃ * (1 + S₃)) * (1 + S₄) := by
          rw [h32]; simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄) := by
          rw [show S₃ * (1 + S₃) = 1 + S₃ by rw [mul_add, Matrix.mul_one, hS3_sq, add_comm]]
  have hS4P : S₄ * P = P := by
    have h41 : S₄ * (1 + S₁) = (1 + S₁) * S₄ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS14.eq.symm]
    have h42 : S₄ * (1 + S₂) = (1 + S₂) * S₄ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS24.eq.symm]
    have h43 : S₄ * (1 + S₃) = (1 + S₃) * S₄ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hS34.eq.symm]
    simp only [P, Matrix.mul_smul]; congr 1
    calc S₄ * ((1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄))
        = (S₄ * (1 + S₁)) * (1 + S₂) * (1 + S₃) * (1 + S₄) := by simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (S₄ * (1 + S₂)) * (1 + S₃) * (1 + S₄) := by
          rw [h41]; simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (1 + S₂) * (S₄ * (1 + S₃)) * (1 + S₄) := by
          rw [h42]; simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (1 + S₂) * (1 + S₃) * (S₄ * (1 + S₄)) := by
          rw [h43]; simp only [Matrix.mul_assoc]
      _ = (1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄) := by
          rw [show S₄ * (1 + S₄) = 1 + S₄ by rw [mul_add, Matrix.mul_one, hS4_sq, add_comm]]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have ht0 : P.trace = 0 := by rw [hP0, trace_zero]
    have hexp : (1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          (if a then S₁ else 1) * (if b then S₂ else 1) *
          (if c then S₃ else 1) * (if d then S₄ else 1) := by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, Matrix.one_mul,
        Matrix.mul_one, Matrix.add_mul, Matrix.mul_add]
      abel
    have htr_term : ∀ a b c d : Bool, (a, b, c, d) ≠ (false, false, false, false) →
        ((if a then S₁ else 1) * (if b then S₂ else 1) *
          (if c then S₃ else 1) * (if d then S₄ else 1)).trace = 0 := by
      intro a b c d hne
      have hk : (if a then S₁ else 1) * (if b then S₂ else 1) *
          (if c then S₃ else 1) * (if d then S₄ else 1) =
          ((if a then X₁₁ else 1) * (if b then Z₁₁ else 1) *
            (if c then X₁₂ else 1) * (if d then Z₁₂ else 1)) ⊗ₖ
          ((if a then X₂₁ else 1) * (if b then Z₂₁ else 1) *
            (if c then X₂₂ else 1) * (if d then Z₂₂ else 1)) := by
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [S₁, S₂, S₃, S₄, ← mul_kronecker_mul]
      rw [hk, trace_kronecker, trace_pauliWord_eq_zero h11 h12 c1XX c1XZ c1ZX c1ZZ a b c d hne,
        zero_mul]
    have htrP : P.trace = (16⁻¹ : ℂ) * (Fintype.card (ι₁ × ι₂) : ℂ) := by
      rw [show P.trace = (16⁻¹ : ℂ) * ((1 + S₁) * (1 + S₂) * (1 + S₃) * (1 + S₄)).trace by
        simp [P]]
      rw [hexp, trace_sum]
      simp_rw [trace_sum]
      have hsum_id : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          ((if a then S₁ else 1) * (if b then S₂ else 1) *
            (if c then S₃ else 1) * (if d then S₄ else 1)).trace) =
          (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ).trace := by
        have hf : ∀ a b c d : Bool, (a ≠ false ∨ b ≠ false ∨ c ≠ false ∨ d ≠ false) →
            ((if a then S₁ else 1) * (if b then S₂ else 1) *
              (if c then S₃ else 1) * (if d then S₄ else 1)).trace = 0 := fun a b c d h =>
          htr_term a b c d (by cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢)
        rw [Finset.sum_eq_single false (fun a _ ha => Finset.sum_eq_zero fun b _ =>
              Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => hf a b c d (Or.inl ha))
            (by simp),
          Finset.sum_eq_single false (fun b _ hb => Finset.sum_eq_zero fun c _ =>
              Finset.sum_eq_zero fun d _ => hf false b c d (Or.inr (Or.inl hb))) (by simp),
          Finset.sum_eq_single false (fun c _ hc => Finset.sum_eq_zero fun d _ =>
              hf false false c d (Or.inr (Or.inr (Or.inl hc)))) (by simp),
          Finset.sum_eq_single false (fun d _ hd =>
              hf false false false d (Or.inr (Or.inr (Or.inr hd)))) (by simp)]
        simp
      rw [hsum_id, trace_one]
    rw [htrP] at ht0
    have hcard_ne : (Fintype.card (ι₁ × ι₂) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact absurd (mul_eq_zero.mp ht0) (by push Not; exact ⟨by norm_num, hcard_ne⟩)
  have hex : ∃ p, P *ᵥ Pi.single p (1 : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext i j
    have hj := congrFun (hall j) i
    simpa [mulVec_single, Matrix.col_apply] using hj
  obtain ⟨p₀, hp₀⟩ := hex
  let v : EuclideanSpace ℂ (ι₁ × ι₂) := WithLp.toLp 2 (P *ᵥ Pi.single p₀ (1 : ℂ))
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm fun h0 => hp₀ <| by
    have hv0 := norm_eq_zero.mp h0
    funext q; simpa [v] using congrArg (fun x : EuclideanSpace ℂ (ι₁ × ι₂) => x.ofLp q) hv0)
  let ψ : EuclideanSpace ℂ (ι₁ × ι₂) := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
      inv_mul_cancel₀ hv_pos.ne']
  have hstab : ∀ M, M * P = P → M *ᵥ ψ.ofLp = ψ.ofLp := fun M hM => by
    change M *ᵥ ((((‖v‖⁻¹ : ℝ) : ℂ)) • (P *ᵥ Pi.single p₀ 1)) = _
    rw [mulVec_smul, mulVec_mulVec, hM]; rfl
  have hψ_S1 := hstab S₁ hS1P
  have hψ_S2 := hstab S₂ hS2P
  have hψ_S3 := hstab S₃ hS3P
  have hψ_S4 := hstab S₄ hS4P
  have hψ_eig : msOperator X₁₁ Z₁₁ X₁₂ Z₁₂ X₂₁ Z₂₁ X₂₂ Z₂₂ *ᵥ ψ.ofLp = ψ.ofLp := by
    rw [msOperator_eq_mul]
    change (((2⁻¹ : ℂ) • (S₁ + S₂)) * ((2⁻¹ : ℂ) • (S₃ + S₄))) *ᵥ ψ.ofLp = ψ.ofLp
    have h34 : ((2⁻¹ : ℂ) • (S₃ + S₄)) *ᵥ ψ.ofLp = ψ.ofLp := by
      rw [smul_mulVec, add_mulVec, hψ_S3, hψ_S4,
        show ψ.ofLp + ψ.ofLp = (2 : ℂ) • ψ.ofLp by module, smul_smul,
        show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
    rw [← mulVec_mulVec, h34, smul_mulVec, add_mulVec, hψ_S1, hψ_S2,
      show ψ.ofLp + ψ.ofLp = (2 : ℂ) • ψ.ofLp by module, smul_smul,
      show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
  let S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂ :=
    { state := ψ
      norm_state := hψ_norm
      alice := msHonestMeas X₁₁ Z₁₁ X₁₂ Z₁₂ h11 h12 c1XX c1XZ c1ZX c1ZZ
      bob := msHonestMeas X₂₁ Z₂₁ X₂₂ Z₂₂ h21 h22 c2XX c2XZ c2ZX c2ZZ }
  have hobs_stab : ∀ (q₁ q₂ : MSQuestion) (k₁ k₂ : Fin 3),
      (q₁ = q₂ ∧ k₁ = k₂) ∨
      (msRowIdx q₁ = some k₂ ∧ msColIdx q₂ = some k₁) ∨
      (msColIdx q₁ = some k₂ ∧ msRowIdx q₂ = some k₁) →
      (msObs (S.alice q₁) q₁ k₁ ⊗ₖ msObs (S.bob q₂) q₂ k₂) *ᵥ ψ.ofLp = ψ.ofLp := by
    have hprod_stab : ∀ {A₁ A₂ : Matrix ι₁ ι₁ ℂ} {B₁ B₂ : Matrix ι₂ ι₂ ℂ},
        (A₁ ⊗ₖ B₁) *ᵥ ψ.ofLp = ψ.ofLp → (A₂ ⊗ₖ B₂) *ᵥ ψ.ofLp = ψ.ofLp →
        ((A₁ * A₂) ⊗ₖ (B₁ * B₂)) *ᵥ ψ.ofLp = ψ.ofLp := fun hA hB => by
      rw [mul_kronecker_mul, ← mulVec_mulVec, hB, hA]
    have hS14' : ((X₁₁ * Z₁₂) ⊗ₖ (X₂₁ * Z₂₂)) *ᵥ ψ.ofLp = ψ.ofLp := hprod_stab hψ_S1 hψ_S4
    have hS23' : ((Z₁₁ * X₁₂) ⊗ₖ (Z₂₁ * X₂₂)) *ᵥ ψ.ofLp = ψ.ofLp := hprod_stab hψ_S2 hψ_S3
    have hS13' : ((X₁₁ * X₁₂) ⊗ₖ (X₂₁ * X₂₂)) *ᵥ ψ.ofLp = ψ.ofLp := hprod_stab hψ_S1 hψ_S3
    have hS42' : ((Z₁₂ * Z₁₁) ⊗ₖ (Z₂₂ * Z₂₁)) *ᵥ ψ.ofLp = ψ.ofLp := hprod_stab hψ_S4 hψ_S2
    have hYY₁ : (X₁₁ * Z₁₂) * (Z₁₁ * X₁₂) = -((X₁₁ * X₁₂) * (Z₁₂ * Z₁₁)) := by
      have h1 : (X₁₁ * Z₁₂) * (Z₁₁ * X₁₂) = (X₁₁ * Z₁₁) * (Z₁₂ * X₁₂) := mul_four_swap c1ZZ.symm
      have h2 : (X₁₁ * X₁₂) * (Z₁₂ * Z₁₁) = (X₁₁ * Z₁₁) * (X₁₂ * Z₁₂) := by
        rw [c1ZZ.eq.symm]; exact mul_four_swap c1ZX.symm
      rw [h1, h2, show Z₁₂ * X₁₂ = -(X₁₂ * Z₁₂) by rw [h12.2.2, neg_neg], Matrix.mul_neg]
    have hYY₂ : (X₂₁ * Z₂₂) * (Z₂₁ * X₂₂) = -((X₂₁ * X₂₂) * (Z₂₂ * Z₂₁)) := by
      have h1 : (X₂₁ * Z₂₂) * (Z₂₁ * X₂₂) = (X₂₁ * Z₂₁) * (Z₂₂ * X₂₂) := mul_four_swap c2ZZ.symm
      have h2 : (X₂₁ * X₂₂) * (Z₂₂ * Z₂₁) = (X₂₁ * Z₂₁) * (X₂₂ * Z₂₂) := by
        rw [c2ZZ.eq.symm]; exact mul_four_swap c2ZX.symm
      rw [h1, h2, show Z₂₂ * X₂₂ = -(X₂₂ * Z₂₂) by rw [h22.2.2, neg_neg], Matrix.mul_neg]
    have hSYY : (((X₁₁ * Z₁₂) * (Z₁₁ * X₁₂)) ⊗ₖ ((X₂₁ * Z₂₂) * (Z₂₁ * X₂₂))) *ᵥ ψ.ofLp =
        ψ.ofLp := hprod_stab hS14' hS23'
    intro q₁ q₂ k₁ k₂ hcond
    have hk : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by fin_cases k <;> simp
    rcases hcond with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hk k₁ with rfl | rfl | rfl <;> cases q₁ <;>
        simp only [S, msHonestMeas, msObs_povmOfCommutingObs_zero, msObs_povmOfCommutingObs_one,
          msObs_povmOfCommutingObs_two, eq_self, ite_true, ite_false, reduceCtorEq,
          c1ZX.eq.symm, c2ZX.eq.symm, ← hYY₁, ← hYY₂] <;>
        first | exact hψ_S1 | exact hψ_S2 | exact hψ_S3 | exact hψ_S4
              | exact hS14' | exact hS23' | exact hS13' | exact hS42' | exact hSYY
    · rw [msRowIdx_eq_some_iff] at h1; rw [msColIdx_eq_some_iff] at h2
      subst h1 h2; rcases hk k₂ with rfl | rfl | rfl <;> rcases hk k₁ with rfl | rfl | rfl <;>
        simp only [S, msHonestMeas, msRow_zero, msRow_one, msRow_two, msCol_zero, msCol_one,
          msCol_two, msObs_povmOfCommutingObs_zero, msObs_povmOfCommutingObs_one,
          msObs_povmOfCommutingObs_two, eq_self, ite_true, ite_false, reduceCtorEq,
          c2ZX.eq.symm, ← hYY₂] <;>
        first | exact hψ_S1 | exact hψ_S2 | exact hψ_S3 | exact hψ_S4
              | exact hS14' | exact hS23' | exact hS13' | exact hS42' | exact hSYY
    · rw [msColIdx_eq_some_iff] at h1; rw [msRowIdx_eq_some_iff] at h2
      subst h1 h2; rcases hk k₁ with rfl | rfl | rfl <;> rcases hk k₂ with rfl | rfl | rfl <;>
        simp only [S, msHonestMeas, msRow_zero, msRow_one, msRow_two, msCol_zero, msCol_one,
          msCol_two, msObs_povmOfCommutingObs_zero, msObs_povmOfCommutingObs_one,
          msObs_povmOfCommutingObs_two, eq_self, ite_true, ite_false, reduceCtorEq,
          c1ZX.eq.symm, ← hYY₁] <;>
        first | exact hψ_S1 | exact hψ_S2 | exact hψ_S3 | exact hψ_S4
              | exact hS14' | exact hS23' | exact hS13' | exact hS42' | exact hSYY
  have hcell_prob : ∀ (q₁ q₂ : MSQuestion) (k₁ k₂ : Fin 3),
      (msObs (S.alice q₁) q₁ k₁ ⊗ₖ msObs (S.bob q₂) q₂ k₂) *ᵥ ψ.ofLp = ψ.ofLp →
      ∑ a : Bool × Bool, ∑ b : Bool × Bool,
        (if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then S.prob q₁ q₂ a b else 0) = 1 := by
    intro q₁ q₂ k₁ k₂ hst
    have hsum : ∑ a : Bool × Bool, ∑ b : Bool × Bool,
        (if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then
          (S.alice q₁).effect a ⊗ₖ (S.bob q₂).effect b else 0) =
        (2⁻¹ : ℂ) • (1 + msObs (S.alice q₁) q₁ k₁ ⊗ₖ msObs (S.bob q₂) q₂ k₂) := by
      have h1 : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) =
          (∑ a : Bool × Bool, (S.alice q₁).effect a) ⊗ₖ
            (∑ b : Bool × Bool, (S.bob q₂).effect b) := by
        rw [(S.alice q₁).sum_effect, (S.bob q₂).sum_effect, one_kronecker_one]
      rw [h1, msObs_eq_sum, msObs_eq_sum]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, kronecker_apply,
        smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases msLineBit q₁ k₁ a <;> cases msLineBit q₂ k₂ b <;> simp [signVal] <;> ring
    have hval := congrArg (fun M => (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re) hsum
    have hlhs : (star ψ.ofLp ⬝ᵥ ((∑ a : Bool × Bool, ∑ b : Bool × Bool,
        if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then
          (S.alice q₁).effect a ⊗ₖ (S.bob q₂).effect b else 0) *ᵥ ψ.ofLp)).re =
        ∑ a : Bool × Bool, ∑ b : Bool × Bool,
          if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then S.prob q₁ q₂ a b else 0 := by
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · simp
    rw [hlhs] at hval
    rw [hval, smul_mulVec, add_mulVec, one_mulVec, hst,
      show ψ.ofLp + ψ.ofLp = (2 : ℂ) • ψ.ofLp by module, smul_smul,
      show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_smul]
    have hn := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq ψ)
    simp only [hψ_norm, one_pow, Complex.ofReal_one, Complex.one_re] at hn
    exact hn
  refine ⟨ψ, hψ_norm, hψ_eig, S, rfl, ?_⟩
  rw [TwoProverGame.quantumWinProb_eq_sum]
  have hterm : ∀ q₁ q₂ : MSQuestion,
      ∑ a : Bool × Bool, ∑ b : Bool × Bool,
        (if msGame.accepts q₁ q₂ a b then S.prob q₁ q₂ a b else 0) = 1 := by
    intro q₁ q₂
    by_cases hq : q₁ = q₂
    · subst hq
      have h0 := hcell_prob q₁ q₁ 0 0 (hobs_stab q₁ q₁ 0 0 (Or.inl ⟨rfl, rfl⟩))
      have h1 := hcell_prob q₁ q₁ 1 1 (hobs_stab q₁ q₁ 1 1 (Or.inl ⟨rfl, rfl⟩))
      have htot := S.sum_prob q₁ q₁
      have hne0 : ∑ a : Bool × Bool, ∑ b : Bool × Bool,
          (if a.1 ≠ b.1 then S.prob q₁ q₁ a b else 0) = 0 := by
        have hsub : (∑ a, ∑ b, S.prob q₁ q₁ a b) -
            (∑ a, ∑ b, if msLineBit q₁ 0 a = msLineBit q₁ 0 b then S.prob q₁ q₁ a b else 0) =
            ∑ a, ∑ b, if a.1 ≠ b.1 then S.prob q₁ q₁ a b else 0 := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [msLineBit_zero]; by_cases h : a.1 = b.1 <;> simp [h]
        rw [← hsub, htot, h0, sub_self]
      have hne1 : ∑ a : Bool × Bool, ∑ b : Bool × Bool,
          (if a.2 ≠ b.2 then S.prob q₁ q₁ a b else 0) = 0 := by
        have hsub : (∑ a, ∑ b, S.prob q₁ q₁ a b) -
            (∑ a, ∑ b, if msLineBit q₁ 1 a = msLineBit q₁ 1 b then S.prob q₁ q₁ a b else 0) =
            ∑ a, ∑ b, if a.2 ≠ b.2 then S.prob q₁ q₁ a b else 0 := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [msLineBit_one]; by_cases h : a.2 = b.2 <;> simp [h]
        rw [← hsub, htot, h1, sub_self]
      have hacc : ∑ a : Bool × Bool, ∑ b : Bool × Bool,
          (if a ≠ b then S.prob q₁ q₁ a b else 0) = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact S.prob_nonneg ..
          · exact le_rfl)
        calc ∑ a, ∑ b, (if a ≠ b then S.prob q₁ q₁ a b else 0)
            ≤ ∑ a, ∑ b, ((if a.1 ≠ b.1 then S.prob q₁ q₁ a b else 0) +
                (if a.2 ≠ b.2 then S.prob q₁ q₁ a b else 0)) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
                rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
                by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
                  simp [h1, h2, S.prob_nonneg]
          _ = 0 := by simp_rw [Finset.sum_add_distrib]; linarith
      have hsub : (∑ a, ∑ b, S.prob q₁ q₁ a b) -
          (∑ a, ∑ b, if msGame.accepts q₁ q₁ a b then S.prob q₁ q₁ a b else 0) =
          ∑ a, ∑ b, if a ≠ b then S.prob q₁ q₁ a b else 0 := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [msGame_accepts, msAccepts_self]
        by_cases h : a = b <;> simp [h]
      linarith
    · cases h1 : msRowIdx q₁ with
      | some r =>
        cases h2 : msColIdx q₂ with
        | some c =>
          have heq : ∀ a b, msGame.accepts q₁ q₂ a b ↔ msLineBit q₁ c a = msLineBit q₂ r b :=
            fun a b => (msGame_accepts q₁ q₂ a b).trans (msAccepts_of_row_col h1 h2 a b)
          simpa only [heq] using hcell_prob q₁ q₂ c r (hobs_stab q₁ q₂ c r (Or.inr (Or.inl ⟨h1,
            h2⟩)))
        | none =>
          have htriv : ∀ a b, msGame.accepts q₁ q₂ a b := fun a b =>
            (msGame_accepts q₁ q₂ a b).mpr (msAccepts_of_row_noncol hq h1 h2 a b)
          simpa only [htriv, ite_true] using S.sum_prob q₁ q₂
      | none =>
        cases h1c : msColIdx q₁ with
        | some c =>
          cases h2r : msRowIdx q₂ with
          | some r =>
            have heq : ∀ a b, msGame.accepts q₁ q₂ a b ↔ msLineBit q₁ r a = msLineBit q₂ c b :=
              fun a b => (msGame_accepts q₁ q₂ a b).trans (msAccepts_of_col_row h1c h2r a b)
            simpa only [heq] using
              hcell_prob q₁ q₂ r c (hobs_stab q₁ q₂ r c (Or.inr (Or.inr ⟨h1c, h2r⟩)))
          | none =>
            have htriv : ∀ a b, msGame.accepts q₁ q₂ a b := fun a b =>
              (msGame_accepts q₁ q₂ a b).mpr (msAccepts_of_col_nonrow hq h1c h2r a b)
            simpa only [htriv, ite_true] using S.sum_prob q₁ q₂
        | none =>
          rcases msRowIdx_or_msColIdx_ne_none q₁ with h | h
          · exact absurd h1 h
          · exact absurd h1c h
  have hsum_eq : (∑ q₁ : MSQuestion, ∑ q₂ : MSQuestion, (msGame.questions (q₁, q₂)).toReal *
      ∑ a : Bool × Bool, ∑ b : Bool × Bool, if msGame.accepts q₁ q₂ a b then
        (star S.state.ofLp ⬝ᵥ (((S.alice q₁).effect a ⊗ₖ (S.bob q₂).effect b) *ᵥ S.state.ofLp)).re
      else 0) = ∑ q₁ : MSQuestion, ∑ q₂ : MSQuestion, (msGame.questions (q₁, q₂)).toReal :=
    Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by
      change (msGame.questions (q₁, q₂)).toReal * (∑ a, ∑ b,
        if msGame.accepts q₁ q₂ a b then S.prob q₁ q₂ a b else 0) = _
      rw [hterm q₁ q₂, mul_one]
  rw [hsum_eq]
  have h1 := msGame.questions.tsum_coe
  rw [tsum_fintype, Fintype.sum_prod_type] at h1
  simp_rw [← ENNReal.toReal_sum (fun y _ => msGame.questions.apply_ne_top _)]
  rw [← ENNReal.toReal_sum (fun x _ => ENNReal.sum_ne_top.mpr fun y _ =>
    msGame.questions.apply_ne_top (x, y)), h1, ENNReal.toReal_one]

/-! ### Item 4: Self-testing / rigidity of `msGame` -/

private theorem ms_pair_obs_err {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂)
    (hPA : ∀ q, (S.alice q).toMeasurement.IsProjective)
    (hPB : ∀ q, (S.bob q).toMeasurement.IsProjective)
    {ε : ℝ} (hwin : 1 - ε ≤ msGame.quantumWinProb S)
    (q₁ q₂ : MSQuestion) (k₁ k₂ : Fin 3)
    (himp : ∀ a b, msGame.accepts q₁ q₂ a b → msLineBit q₁ k₁ a = msLineBit q₂ k₂ b) :
    (AlgState.vector S.state S.norm_state).norm
      (kroneckerOne (msObs (S.alice q₁) q₁ k₁) - oneKronecker (msObs (S.bob q₂) q₂ k₂)) ≤
      12 * Real.sqrt ε := by
  let φ := AlgState.vector S.state S.norm_state
  let OA := msObs (S.alice q₁) q₁ k₁
  let OB := msObs (S.bob q₂) q₂ k₂
  have hOA := isBinaryObs_msObs (S.alice q₁) (hPA q₁) q₁ k₁
  have hOB := isBinaryObs_msObs (S.bob q₂) (hPB q₂) q₂ k₂
  have hq_prob : (msGame.questions (q₁, q₂)).toReal = (36 : ℝ)⁻¹ := by
    simp [msGame_questions, Cslib.Probability.PMF.uniformOfFintype_apply, card_msQuestion,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hwin_sum := TwoProverGame.quantumWinProb_eq_sum msGame S
  have hrej_le : 1 - (∑ a, ∑ b, if msGame.accepts q₁ q₂ a b then S.prob q₁ q₂ a b else 0) ≤
      36 * ε := by
    have hsum_q : ∑ x : MSQuestion, ∑ y : MSQuestion, (msGame.questions (x, y)).toReal = 1 := by
      have h1 := msGame.questions.tsum_coe
      rw [tsum_fintype, Fintype.sum_prod_type] at h1
      simp_rw [← ENNReal.toReal_sum (fun y _ => msGame.questions.apply_ne_top _)]
      rw [← ENNReal.toReal_sum (fun x _ => ENNReal.sum_ne_top.mpr fun y _ =>
        msGame.questions.apply_ne_top (x, y)), h1, ENNReal.toReal_one]
    have hterm_le : ∀ x y,
        ∑ a, ∑ b, (if msGame.accepts x y a b then S.prob x y a b else 0) ≤ 1 := fun x y => by
      calc ∑ a, ∑ b, (if msGame.accepts x y a b then S.prob x y a b else 0)
          ≤ ∑ a, ∑ b, S.prob x y a b := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            split_ifs
            · exact le_rfl
            · exact S.prob_nonneg ..
        _ = 1 := S.sum_prob x y
    have h1sub : 1 - msGame.quantumWinProb S = ∑ p : MSQuestion × MSQuestion,
        (msGame.questions p).toReal *
          (1 - ∑ a, ∑ b, if msGame.accepts p.1 p.2 a b then S.prob p.1 p.2 a b else 0) := by
      rw [hwin_sum, Fintype.sum_prod_type]
      have hrewrite : (1 : ℝ) = ∑ x, ∑ y, (msGame.questions (x, y)).toReal * 1 := by
        simp_rw [mul_one]; exact hsum_q.symm
      conv_lhs => rw [hrewrite]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      change (msGame.questions (x, y)).toReal * 1 -
        (msGame.questions (x, y)).toReal *
          (∑ a, ∑ b, if msGame.accepts x y a b then S.prob x y a b else 0) = _
      ring
    have hsingle := Finset.single_le_sum (f := fun p : MSQuestion × MSQuestion =>
      (msGame.questions p).toReal *
        (1 - ∑ a, ∑ b, if msGame.accepts p.1 p.2 a b then S.prob p.1 p.2 a b else 0))
      (fun p _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hterm_le p.1 p.2)))
      (mem_univ (q₁, q₂))
    rw [hq_prob] at hsingle
    linarith
  have hbit_ge : ∑ a, ∑ b, (if msGame.accepts q₁ q₂ a b then S.prob q₁ q₂ a b else 0) ≤
      ∑ a, ∑ b, (if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then S.prob q₁ q₂ a b else 0) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (himp a b h1) h2
      · exact S.prob_nonneg ..
      · exact le_rfl
  have hexp_eq : ∑ a, ∑ b,
      (if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then S.prob q₁ q₂ a b else 0) =
      (1 + (star S.state.ofLp ⬝ᵥ ((OA ⊗ₖ OB) *ᵥ S.state.ofLp)).re) / 2 := by
    have hsum : ∑ a : Bool × Bool, ∑ b : Bool × Bool,
        (if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then
          (S.alice q₁).effect a ⊗ₖ (S.bob q₂).effect b else 0) =
        (2⁻¹ : ℂ) • (1 + OA ⊗ₖ OB) := by
      have h1 : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) =
          (∑ a, (S.alice q₁).effect a) ⊗ₖ (∑ b, (S.bob q₂).effect b) := by
        rw [(S.alice q₁).sum_effect, (S.bob q₂).sum_effect, one_kronecker_one]
      rw [h1]
      dsimp only [OA, OB]
      rw [msObs_eq_sum, msObs_eq_sum]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, kronecker_apply,
        smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases msLineBit q₁ k₁ a <;> cases msLineBit q₂ k₂ b <;> simp [signVal] <;> ring
    have hval := congrArg (fun M => (star S.state.ofLp ⬝ᵥ (M *ᵥ S.state.ofLp)).re) hsum
    have hlhs : (star S.state.ofLp ⬝ᵥ ((∑ a, ∑ b,
        if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then
          (S.alice q₁).effect a ⊗ₖ (S.bob q₂).effect b else 0) *ᵥ S.state.ofLp)).re =
        ∑ a, ∑ b, if msLineBit q₁ k₁ a = msLineBit q₂ k₂ b then S.prob q₁ q₂ a b else 0 := by
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · simp
    rw [hlhs] at hval
    rw [hval]
    have hn := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq S.state)
    simp only [S.norm_state, one_pow, Complex.ofReal_one, Complex.one_re] at hn
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hn]
    ring
  have hnsq : φ.norm (kroneckerOne OA - oneKronecker OB) ^ 2 =
      2 - 2 * (star S.state.ofLp ⬝ᵥ ((OA ⊗ₖ OB) *ᵥ S.state.ofLp)).re := by
    have h := φ.norm_sub_sq_eq_of_mul_self (hOA.isSelfAdjoint.map (kroneckerOne (κ := ι₂)))
      (hOB.isSelfAdjoint.map (oneKronecker (ι := ι₁)))
      (by rw [← map_mul, hOA.2, map_one]) (by rw [← map_mul, hOB.2, map_one])
    simpa only [φ, kroneckerOne_apply, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, AlgState.vector_apply] using h
  have hle : φ.norm (kroneckerOne OA - oneKronecker OB) ^ 2 ≤ 144 * ε := by linarith
  exact Real.le_sqrt_of_sq_le hle |>.trans_eq (by
    rw [show (144 : ℝ) * ε = 12 ^ 2 * ε by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)])

private theorem ms_epr_projector_bound {J₁ J₂ : Type}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    (φ_ext : AlgState (Matrix (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂))
      (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) ℂ))
    {s : ℝ} (hs : 0 ≤ s)
    (hZ1 : φ_ext.norm (kroneckerOne (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 12 * s)
    (hZ2 : φ_ext.norm (kroneckerOne (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 12 * s)
    (hX1 : φ_ext.norm (kroneckerOne (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 812 * s)
    (hX2 : φ_ext.norm (kroneckerOne (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 812 * s) :
    φ_ext.norm (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) ≤ 1200 * s := by
  let φ_reg := φ_ext.comap (extractedRegisterEmbedding (Q := Bool × Bool) (J := J₁) (K := J₂))
    (OrderHomClass.mono _)
  have hpauli_prod : ∀ {M₁ M₂ : Matrix (Bool × Bool) (Bool × Bool) ℂ} {δ₁ δ₂ : ℝ},
      IsBinaryObs M₁ → IsBinaryObs M₂ → Commute M₁ M₂ →
      φ_reg.norm (kroneckerOne M₁ - oneKronecker M₁) ≤ δ₁ →
      φ_reg.norm (kroneckerOne M₂ - oneKronecker M₂) ≤ δ₂ →
      φ_reg.norm (kroneckerOne (M₁ * M₂) - oneKronecker (M₁ * M₂)) ≤ δ₁ + δ₂ := by
    intro M₁ M₂ δ₁ δ₂ hM₁ hM₂ hc h1 h2
    have hsplit : kroneckerOne (κ := Bool × Bool) (M₁ * M₂) - oneKronecker (M₁ * M₂) =
        kroneckerOne M₁ * (kroneckerOne M₂ - oneKronecker M₂) +
        oneKronecker M₂ * (kroneckerOne M₁ - oneKronecker M₁) := by
      simp only [kroneckerOne_apply, oneKronecker_apply, Matrix.mul_sub, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, hc.eq]; abel
    rw [hsplit]
    have ha : φ_reg.norm (kroneckerOne M₁ * (kroneckerOne M₂ - oneKronecker M₂)) ≤
        φ_reg.norm (kroneckerOne M₂ - oneKronecker M₂) :=
      AlgState.norm_mul_le_of_star_mul_self_le_one φ_reg
        (by rw [Matrix.star_eq_conjTranspose, kroneckerOne_apply, conjTranspose_kronecker,
          conjTranspose_one, hM₁.1.eq, ← mul_kronecker_mul, hM₁.2, Matrix.mul_one,
          one_kronecker_one]) _
    have hb : φ_reg.norm (oneKronecker M₂ * (kroneckerOne M₁ - oneKronecker M₁)) ≤
        φ_reg.norm (kroneckerOne M₁ - oneKronecker M₁) :=
      AlgState.norm_mul_le_of_star_mul_self_le_one φ_reg
        (by rw [Matrix.star_eq_conjTranspose, oneKronecker_apply, conjTranspose_kronecker,
          conjTranspose_one, hM₂.1.eq, ← mul_kronecker_mul, hM₂.2, Matrix.mul_one,
          one_kronecker_one]) _
    exact (φ_reg.norm_add_le _ _).trans (by linarith)
  have hreg_eq : ∀ M : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      φ_reg.norm (kroneckerOne M - oneKronecker M) =
      φ_ext.norm (kroneckerOne (M ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (M ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) := fun M => by
    rw [AlgState.norm_comap, map_sub, extractedRegisterEmbedding_left,
      extractedRegisterEmbedding_right]
  let φ_f2 := φ_reg.comap
    (reindexStarAlgEquiv ℂ ℂ (fin2FunEquivProd.prodCongr fin2FunEquivProd)).toStarAlgHom
    (OrderHomClass.mono _)
  have hepr := norm_sub_eprProjector_sq_le φ_f2
  have hre_epr : (reindexStarAlgEquiv ℂ ℂ (fin2FunEquivProd.prodCongr fin2FunEquivProd))
      (pureState (maxEntangled (Fin 2 → Bool))) = pureState (maxEntangled (Bool × Bool)) := by
    change Matrix.reindex _ _ _ = _
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;>
      simp [reindex_apply, submatrix_apply, pureState_apply, maxEntangled_apply,
        fin2FunEquivProd_symm_apply, hp, hq] <;> grind
  have hlhs : φ_f2.norm (pureState (maxEntangled (Fin 2 → Bool)) - 1) =
      φ_ext.norm (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) := by
    rw [AlgState.norm_comap, map_sub, map_one, AlgState.norm_comap, map_sub, map_one]
    change φ_ext.norm (extractedRegisterEmbedding ((reindexStarAlgEquiv ℂ ℂ
      (fin2FunEquivProd.prodCongr fin2FunEquivProd)) (pureState (maxEntangled (Fin 2 → Bool)))) -
      1) = _
    rw [hre_epr]; rfl
  rw [hlhs] at hepr
  have hre_k1 : ∀ M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      (reindexStarAlgEquiv ℂ ℂ (fin2FunEquivProd.prodCongr fin2FunEquivProd)) (kroneckerOne M) =
      kroneckerOne (Matrix.reindex fin2FunEquivProd fin2FunEquivProd M) := fun M => by
    change Matrix.reindex _ _ _ = _; ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : b = d <;> simp [reindex_apply, submatrix_apply, kroneckerOne_apply, h]
  have hre_1k : ∀ M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      (reindexStarAlgEquiv ℂ ℂ (fin2FunEquivProd.prodCongr fin2FunEquivProd)) (oneKronecker M) =
      oneKronecker (Matrix.reindex fin2FunEquivProd fin2FunEquivProd M) := fun M => by
    change Matrix.reindex _ _ _ = _; ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : a = c <;> simp [reindex_apply, submatrix_apply, oneKronecker_apply, h]
  have hX_all : ∀ a : Fin 2 → Bool,
      φ_f2.norm (kroneckerOne (pauliXPow a) - oneKronecker (pauliXPow a)) ≤ 1624 * s := by
    intro a
    rw [AlgState.norm_comap, map_sub]
    change φ_reg.norm ((reindexStarAlgEquiv ℂ ℂ _) (kroneckerOne (pauliXPow a)) -
      (reindexStarAlgEquiv ℂ ℂ _) (oneKronecker (pauliXPow a))) ≤ _
    rw [hre_k1, hre_1k, show a = ![a 0, a 1] by funext i; fin_cases i <;> rfl]
    match a 0, a 1 with
    | false, false =>
      have h00 : Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliXPow ![false, false]) =
        1 := by
        rw [show (![false, false] : Fin 2 → Bool) = 0 by funext i; fin_cases i <;> rfl,
          pauliXPow_zero]; ext p q; simp [reindex_apply, Matrix.one_apply]
      rw [h00, kroneckerOne_apply, oneKronecker_apply, one_kronecker_one, sub_self,
        φ_reg.norm_zero]; positivity
    | false, true => rw [reindex_pauliXPow_e1, hreg_eq]; linarith only [hX2, hs]
    | true, false => rw [reindex_pauliXPow_e0, hreg_eq]; linarith only [hX1, hs]
    | true, true =>
      have h11 : Matrix.reindex fin2FunEquivProd fin2FunEquivProd
          (pauliXPow ![true, true]) = pauliXI * pauliIX := by
        rw [show (![true, true] : Fin 2 → Bool) = ![true, false] + ![false, true] by
            funext i; fin_cases i <;> decide,
          ← pauliXPow_mul, ← Matrix.coe_reindexAlgEquiv ℂ ℂ fin2FunEquivProd, map_mul,
          Matrix.coe_reindexAlgEquiv, reindex_pauliXPow_e0, reindex_pauliXPow_e1]
      rw [h11]
      have hcX : Commute pauliXI pauliIX := by
        change (sigmaX ⊗ₖ sigmaI) * (sigmaI ⊗ₖ sigmaX) = (sigmaI ⊗ₖ sigmaX) * (sigmaX ⊗ₖ sigmaI)
        simp only [← mul_kronecker_mul, sigmaI_mul, mul_sigmaI]
      have hp := hpauli_prod (M₁ := pauliXI) (M₂ := pauliIX) (δ₁ := 812 * s) (δ₂ := 812 * s)
        (isBinaryObs_sigmaX.kronecker isBinaryObs_one)
        (isBinaryObs_one.kronecker isBinaryObs_sigmaX) hcX
        (by rw [hreg_eq]; exact hX1) (by rw [hreg_eq]; exact hX2)
      linarith only [hp]
  have hZ_all : ∀ b : Fin 2 → Bool,
      φ_f2.norm (kroneckerOne (pauliZPow b) - oneKronecker (pauliZPow b)) ≤ 24 * s := by
    intro b
    rw [AlgState.norm_comap, map_sub]
    change φ_reg.norm ((reindexStarAlgEquiv ℂ ℂ _) (kroneckerOne (pauliZPow b)) -
      (reindexStarAlgEquiv ℂ ℂ _) (oneKronecker (pauliZPow b))) ≤ _
    rw [hre_k1, hre_1k, show b = ![b 0, b 1] by funext i; fin_cases i <;> rfl]
    match b 0, b 1 with
    | false, false =>
      have h00 : Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliZPow ![false, false]) =
        1 := by
        rw [show (![false, false] : Fin 2 → Bool) = 0 by funext i; fin_cases i <;> rfl,
          pauliZPow_zero]; ext p q; simp [reindex_apply, Matrix.one_apply]
      rw [h00, kroneckerOne_apply, oneKronecker_apply, one_kronecker_one, sub_self,
        φ_reg.norm_zero]; positivity
    | false, true => rw [reindex_pauliZPow_e1, hreg_eq]; linarith only [hZ2, hs]
    | true, false => rw [reindex_pauliZPow_e0, hreg_eq]; linarith only [hZ1, hs]
    | true, true =>
      have h11 : Matrix.reindex fin2FunEquivProd fin2FunEquivProd
          (pauliZPow ![true, true]) = pauliZI * pauliIZ := by
        rw [show (![true, true] : Fin 2 → Bool) = ![true, false] + ![false, true] by
            funext i; fin_cases i <;> decide,
          ← pauliZPow_mul, ← Matrix.coe_reindexAlgEquiv ℂ ℂ fin2FunEquivProd, map_mul,
          Matrix.coe_reindexAlgEquiv, reindex_pauliZPow_e0, reindex_pauliZPow_e1]
      rw [h11]
      have hcZ : Commute pauliZI pauliIZ := by
        change (sigmaZ ⊗ₖ sigmaI) * (sigmaI ⊗ₖ sigmaZ) = (sigmaI ⊗ₖ sigmaZ) * (sigmaZ ⊗ₖ sigmaI)
        simp only [← mul_kronecker_mul, sigmaI_mul, mul_sigmaI]
      have hp := hpauli_prod (M₁ := pauliZI) (M₂ := pauliIZ) (δ₁ := 12 * s) (δ₂ := 12 * s)
        (isBinaryObs_sigmaZ.kronecker isBinaryObs_one)
        (isBinaryObs_one.kronecker isBinaryObs_sigmaZ) hcZ
        (by rw [hreg_eq]; exact hZ1) (by rw [hreg_eq]; exact hZ2)
      linarith only [hp]
  have hEX : (𝔼 a : Fin 2 → Bool,
      φ_f2.norm (kroneckerOne (pauliXPow a) - oneKronecker (pauliXPow a)) ^ 2) ≤ (1624 * s) ^ 2 :=
    (Finset.expect_le_expect fun a _ =>
      pow_le_pow_left₀ (φ_f2.norm_nonneg _) (hX_all a) 2).trans_eq (Fintype.expect_const _)
  have hEZ : (𝔼 b : Fin 2 → Bool,
      φ_f2.norm (kroneckerOne (pauliZPow b) - oneKronecker (pauliZPow b)) ^ 2) ≤ (24 * s) ^ 2 :=
    (Finset.expect_le_expect fun b _ =>
      pow_le_pow_left₀ (φ_f2.norm_nonneg _) (hZ_all b) 2).trans_eq (Fintype.expect_const _)
  have hsq_epr : φ_ext.norm (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K :=
    J₂) - 1) ^ 2 ≤
      (1200 * s) ^ 2 := by
    have h1 : (1 / 2 : ℝ) * ((1624 * s) ^ 2 + (24 * s) ^ 2) ≤ (1200 * s) ^ 2 := by
      nlinarith only [sq_nonneg s]
    linarith only [hepr, hEX, hEZ, h1]
  nlinarith only [hsq_epr,
    φ_ext.norm_nonneg (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1), hs]

private theorem ms_projective_rigidity {ε : ℝ} {κ₁ κ₂ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) κ₁ κ₂)
    (hPA : ∀ q, (S.alice q).toMeasurement.IsProjective)
    (hPB : ∀ q, (S.bob q).toMeasurement.IsProjective)
    (hwin : 1 - ε ≤ msGame.quantumWinProb S) :
    ∃ (J₁ J₂ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
      (_ : Fintype J₂) (_ : DecidableEq J₂)
      (W₁ : Matrix ((Bool × Bool) × J₁) κ₁ ℂ) (W₂ : Matrix ((Bool × Bool) × J₂) κ₂ ℂ)
      (ψ' : EuclideanSpace ℂ (J₁ × J₂)),
      IsMatrixIsometry W₁ ∧ IsMatrixIsometry W₂ ∧ ‖ψ'‖ = 1 ∧
      ‖twoEPRTargetState ψ' - WithLp.toLp 2 ((W₁ ⊗ₖ W₂) *ᵥ S.state.ofLp)‖ ≤ 5000 * Real.sqrt ε ∧
      W₁ * msObs (S.alice .r2) .r2 1 = (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁ ∧
      W₁ * msObs (S.alice .r2) .r2 0 = (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁ ∧
      W₂ * msObs (S.bob .r2) .r2 1 = (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂ ∧
      W₂ * msObs (S.bob .r2) .r2 0 = (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂ ∧
      ‖(WithLp.toLp 2 (((W₁ * msObs (S.alice .r1) .r1 0 - (pauliXI ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        400 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (((W₁ * msObs (S.alice .r1) .r1 1 - (pauliIX ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        400 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (S.bob .r1) .r1 0 - (pauliXI ⊗ₖ 1) * W₂)) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        400 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (S.bob .r1) .r1 1 - (pauliIX ⊗ₖ 1) * W₂)) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        400 * Real.sqrt ε := by
  let φ := AlgState.vector S.state S.norm_state
  let RA (r c : Fin 3) := kroneckerOne (κ := κ₂) (msObs (S.alice (msRow r)) (msRow r) c)
  let CA (r c : Fin 3) := kroneckerOne (κ := κ₂) (msObs (S.alice (msCol c)) (msCol c) r)
  let RB (r c : Fin 3) := oneKronecker (ι := κ₁) (msObs (S.bob (msRow r)) (msRow r) c)
  let CB (r c : Fin 3) := oneKronecker (ι := κ₁) (msObs (S.bob (msCol c)) (msCol c) r)
  have hRA_CB : ∀ r c, φ.norm (RA r c - CB r c) ≤ 12 * Real.sqrt ε := fun r c =>
    ms_pair_obs_err S hPA hPB hwin (msRow r) (msCol c) c r fun a b h =>
      (msAccepts_row_col r c a b).mp ((msGame_accepts ..).mp h)
  have hCA_CB : ∀ r c, φ.norm (CA r c - CB r c) ≤ 12 * Real.sqrt ε := fun r c =>
    ms_pair_obs_err S hPA hPB hwin (msCol c) (msCol c) r r fun a b h => by
      rw [(msAccepts_self (msCol c) a b).mp ((msGame_accepts ..).mp h)]
  have hRB_CA : ∀ r c, φ.norm (RB r c - CA r c) ≤ 12 * Real.sqrt ε := fun r c => by
    rw [φ.norm_sub_comm]
    exact ms_pair_obs_err S hPA hPB hwin (msCol c) (msRow r) r c fun a b h =>
      (msAccepts_col_row c r a b).mp ((msGame_accepts ..).mp h)
  have hCB_CA : ∀ r c, φ.norm (CB r c - CA r c) ≤ 12 * Real.sqrt ε := fun r c => by
    rw [φ.norm_sub_comm]; exact hCA_CB r c
  have hbin_k1 : ∀ {M : Matrix κ₁ κ₁ ℂ}, IsBinaryObs M → IsBinaryObs (kroneckerOne (κ := κ₂) M) :=
    fun hM => hM.kronecker isBinaryObs_one
  have hbin_1k : ∀ {M : Matrix κ₂ κ₂ ℂ}, IsBinaryObs M → IsBinaryObs (oneKronecker (ι := κ₁) M) :=
    fun hM => isBinaryObs_one.kronecker hM
  have hcomm_12 : ∀ (A : Matrix κ₁ κ₁ ℂ) (B : Matrix κ₂ κ₂ ℂ),
      Commute (kroneckerOne A) (oneKronecker B) := fun A B => by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hrelA := ms_approx_pauli_relations φ RA CA CB
    (fun r c => hbin_k1 (isBinaryObs_msObs _ (hPA _) _ _))
    (fun r c => hbin_k1 (isBinaryObs_msObs _ (hPA _) _ _))
    (fun r c => hbin_1k (isBinaryObs_msObs _ (hPB _) _ _))
    (fun r c₁ c₂ => (commute_msObs _ (hPA _) _ c₁ c₂).map (kroneckerOne (κ := κ₂)))
    (fun c r₁ r₂ => (commute_msObs _ (hPA _) _ r₁ r₂).map (kroneckerOne (κ := κ₂)))
    (fun r => by
      have h := msObs_triple_prod (S.alice (msRow r)) (hPA _) (msRow r)
      have hne : msRow r ≠ .c3 := by fin_cases r <;> decide
      simp only [hne, ite_false] at h; simp only [RA, ← map_mul, h, map_one])
    (by simp only [CA, msCol_zero, ← map_mul, msObs_triple_prod (S.alice .c1) (hPA _) .c1,
      reduceCtorEq, ite_false, map_one])
    (by simp only [CA, msCol_one, ← map_mul, msObs_triple_prod (S.alice .c2) (hPA _) .c2,
      reduceCtorEq, ite_false, map_one])
    (by simp only [CA, msCol_two, ← map_mul, msObs_triple_prod (S.alice .c3) (hPA _) .c3,
      ite_true, map_neg, map_one])
    (fun _ _ _ _ => hcomm_12 _ _) (fun _ _ _ _ => hcomm_12 _ _) hRA_CB hCA_CB
  have hrelB := ms_approx_pauli_relations φ RB CB CA
    (fun r c => hbin_1k (isBinaryObs_msObs _ (hPB _) _ _))
    (fun r c => hbin_1k (isBinaryObs_msObs _ (hPB _) _ _))
    (fun r c => hbin_k1 (isBinaryObs_msObs _ (hPA _) _ _))
    (fun r c₁ c₂ => (commute_msObs _ (hPB _) _ c₁ c₂).map (oneKronecker (ι := κ₁)))
    (fun c r₁ r₂ => (commute_msObs _ (hPB _) _ r₁ r₂).map (oneKronecker (ι := κ₁)))
    (fun r => by
      have h := msObs_triple_prod (S.bob (msRow r)) (hPB _) (msRow r)
      have hne : msRow r ≠ .c3 := by fin_cases r <;> decide
      simp only [hne, ite_false] at h; simp only [RB, ← map_mul, h, map_one])
    (by simp only [CB, msCol_zero, ← map_mul, msObs_triple_prod (S.bob .c1) (hPB _) .c1,
      reduceCtorEq, ite_false, map_one])
    (by simp only [CB, msCol_one, ← map_mul, msObs_triple_prod (S.bob .c2) (hPB _) .c2,
      reduceCtorEq, ite_false, map_one])
    (by simp only [CB, msCol_two, ← map_mul, msObs_triple_prod (S.bob .c3) (hPB _) .c3,
      ite_true, map_neg, map_one])
    (fun _ _ _ _ => (hcomm_12 _ _).symm) (fun _ _ _ _ => (hcomm_12 _ _).symm) hRB_CA hCB_CA
  simp only [RA, msRow_zero, msRow_one] at hrelA
  simp only [RB, msRow_zero, msRow_one] at hrelB
  let XA₁ := msObs (S.alice .r1) .r1 0; let XA₂ := msObs (S.alice .r1) .r1 1
  let ZA₂ := msObs (S.alice .r2) .r2 0; let ZA₁ := msObs (S.alice .r2) .r2 1
  let XB₁ := msObs (S.bob .r1) .r1 0; let XB₂ := msObs (S.bob .r1) .r1 1
  let ZB₂ := msObs (S.bob .r2) .r2 0; let ZB₁ := msObs (S.bob .r2) .r2 1
  obtain ⟨J₁, _, _, W₁, hW₁, hW₁Z₁, hW₁Z₂, hW₁X₁, hW₁X₂⟩ := exists_twoQubit_isometry
    (isBinaryObs_msObs _ (hPA .r1) .r1 0) (isBinaryObs_msObs _ (hPA .r1) .r1 1)
    (isBinaryObs_msObs _ (hPA .r2) .r2 1) (isBinaryObs_msObs _ (hPA .r2) .r2 0)
    (commute_msObs _ (hPA .r1) .r1 0 1) (commute_msObs _ (hPA .r2) .r2 1 0)
  obtain ⟨J₂, _, _, W₂, hW₂, hW₂Z₁, hW₂Z₂, hW₂X₁, hW₂X₂⟩ := exists_twoQubit_isometry
    (isBinaryObs_msObs _ (hPB .r1) .r1 0) (isBinaryObs_msObs _ (hPB .r1) .r1 1)
    (isBinaryObs_msObs _ (hPB .r2) .r2 1) (isBinaryObs_msObs _ (hPB .r2) .r2 0)
    (commute_msObs _ (hPB .r1) .r1 0 1) (commute_msObs _ (hPB .r2) .r2 1 0)
  let φA := φ.comap (kroneckerOne (κ := κ₂)) (OrderHomClass.mono _)
  let φB := φ.comap (oneKronecker (ι := κ₁)) (OrderHomClass.mono _)
  have hsq_bound : ∀ {a b c d s : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ s →
      a ^ 2 = (1 / 4 : ℝ) * (b ^ 2 + c ^ 2 + d ^ 2) →
      b ≤ 384 * s → c ≤ 144 * s → d ≤ 552 * s → a ≤ 400 * s := by
    intro a b c d s ha hb hc hd hs hsq h1 h2 h3
    have hb2 := pow_le_pow_left₀ hb h1 2
    have hc2 := pow_le_pow_left₀ hc h2 2
    have hd2 := pow_le_pow_left₀ hd h3 2
    nlinarith [sq_nonneg a, sq_nonneg (400 * s)]
  have hsq_bound' : ∀ {a b c d s : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ s →
      a ^ 2 = (1 / 4 : ℝ) * (b ^ 2 + c ^ 2 + d ^ 2) →
      b ≤ 144 * s → c ≤ 384 * s → d ≤ 552 * s → a ≤ 400 * s := fun ha hb hc hd hs hsq h1 h2 h3 =>
    hsq_bound ha hc hb hd hs (by linarith) h2 h1 h3
  have hsqA : ∀ (D : Matrix ((Bool × Bool) × J₁) κ₁ ℂ),
      ‖(WithLp.toLp 2 ((D ⊗ₖ W₂) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ^ 2 =
      (φA (Dᴴ * D)).re := fun D => by
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 ((D ⊗ₖ W₂) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂))))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      ← mul_kronecker_mul, hW₂]
    simp [φA, φ, AlgState.comap_apply, AlgState.vector_apply, kroneckerOne_apply]
  have hsqB : ∀ (D : Matrix ((Bool × Bool) × J₂) κ₂ ℂ),
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ D) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ^ 2 =
      (φB (Dᴴ * D)).re := fun D => by
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 ((W₁ ⊗ₖ D) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂))))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      ← mul_kronecker_mul, hW₁]
    simp [φB, φ, AlgState.comap_apply, AlgState.vector_apply, oneKronecker_apply]
  have hXA₁_err : ‖(WithLp.toLp 2 (((W₁ * XA₁ - (pauliXI ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ 400 * Real.sqrt ε := by
    have hsq := hsqA (W₁ * XA₁ - (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁)
    have hval := hW₁X₁ φA; dsimp only at hval
    rw [hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    exact hsq_bound (norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith [hrelA.2.2.1]) (by linarith [hrelA.1])
      (by linarith [hrelA.2.2.2.2.1])
  have hXA₂_err : ‖(WithLp.toLp 2 (((W₁ * XA₂ - (pauliIX ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ 400 * Real.sqrt ε := by
    have hsq := hsqA (W₁ * XA₂ - (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁)
    have hval := hW₁X₂ φA; dsimp only at hval
    rw [hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    exact hsq_bound' (norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith [hrelA.2.1]) (by linarith [hrelA.2.2.2.1])
      (by linarith [hrelA.2.2.2.2.2])
  have hXB₁_err : ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₁ - (pauliXI ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ 400 * Real.sqrt ε := by
    have hsq := hsqB (W₂ * XB₁ - (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂)
    have hval := hW₂X₁ φB; dsimp only at hval
    rw [hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    exact hsq_bound (norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith [hrelB.2.2.1]) (by linarith [hrelB.1])
      (by linarith [hrelB.2.2.2.2.1])
  have hXB₂_err : ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₂ - (pauliIX ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ 400 * Real.sqrt ε := by
    have hsq := hsqB (W₂ * XB₂ - (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂)
    have hval := hW₂X₂ φB; dsimp only at hval
    rw [hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    exact hsq_bound' (norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith [hrelB.2.1]) (by linarith [hrelB.2.2.2.1])
      (by linarith [hrelB.2.2.2.2.2])
  let ψ_ext : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :=
    WithLp.toLp 2 ((W₁ ⊗ₖ W₂) *ᵥ S.state.ofLp)
  have hψ_ext_norm : ‖ψ_ext‖ = 1 := by
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (hW₁.kronecker hW₂), S.norm_state]
  let φ_ext := AlgState.vector ψ_ext hψ_ext_norm
  have hnorm_W : ∀ M : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ,
      ‖(WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * M) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ = φ.norm M := fun M => by
    rw [← mulVec_mulVec, Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (hW₁.kronecker hW₂),
      AlgState.norm_vector]
  have hZ1_agree : φ_ext.norm (kroneckerOne (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 12 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (kroneckerOne (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp =
        ((W₁ ⊗ₖ W₂) * (kroneckerOne ZA₁ - oneKronecker ZB₁)) *ᵥ S.state.ofLp := by
      simp only [ψ_ext, ZA₁, ZB₁, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply,
        oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hW₁Z₁, hW₂Z₁]
    have hto : (WithLp.toLp 2 ((kroneckerOne (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne ZA₁ - oneKronecker ZB₁)) *ᵥ S.state.ofLp) := by
      ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    exact ms_pair_obs_err S hPA hPB hwin .r2 .r2 1 1 fun a b h => by
      rw [(msAccepts_self .r2 a b).mp ((msGame_accepts ..).mp h)]
  have hZ2_agree : φ_ext.norm (kroneckerOne (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 12 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (kroneckerOne (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp =
        ((W₁ ⊗ₖ W₂) * (kroneckerOne ZA₂ - oneKronecker ZB₂)) *ᵥ S.state.ofLp := by
      simp only [ψ_ext, ZA₂, ZB₂, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply,
        oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hW₁Z₂, hW₂Z₂]
    have hto : (WithLp.toLp 2 ((kroneckerOne (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne ZA₂ - oneKronecker ZB₂)) *ᵥ S.state.ofLp) := by
      ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    exact ms_pair_obs_err S hPA hPB hwin .r2 .r2 0 0 fun a b h => by
      rw [(msAccepts_self .r2 a b).mp ((msGame_accepts ..).mp h)]
  have hX1_agree : φ_ext.norm (kroneckerOne (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 812 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (WithLp.toLp 2 ((kroneckerOne (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₁ - oneKronecker XB₁)) *ᵥ S.state.ofLp) -
        WithLp.toLp 2 (((W₁ * XA₁ - (pauliXI ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) +
        WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₁ - (pauliXI ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp) := by
      ext ⟨⟨q₁, j₁⟩, ⟨q₂, j₂⟩⟩
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, ψ_ext, mulVec_mulVec]
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      simp only [Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply, oneKronecker_apply,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, kronecker_apply]
      ring
    rw [hvec]
    have hdiag : φ.norm (kroneckerOne XA₁ - oneKronecker XB₁) ≤ 12 * Real.sqrt ε :=
      ms_pair_obs_err S hPA hPB hwin .r1 .r1 0 0 fun a b h => by
        rw [(msAccepts_self .r1 a b).mp ((msGame_accepts ..).mp h)]
    have h1 := norm_add_le
      (WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₁ - oneKronecker XB₁)) *ᵥ S.state.ofLp) -
        WithLp.toLp 2 (((W₁ * XA₁ - (pauliXI ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₁ - (pauliXI ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp))
    have h2 := norm_sub_le
      (WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₁ - oneKronecker XB₁)) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 (((W₁ * XA₁ - (pauliXI ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp))
    rw [hnorm_W] at h2
    linarith
  have hX2_agree : φ_ext.norm (kroneckerOne (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
      oneKronecker (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) ≤ 812 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (WithLp.toLp 2 ((kroneckerOne (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) -
        oneKronecker (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₂ - oneKronecker XB₂)) *ᵥ S.state.ofLp) -
        WithLp.toLp 2 (((W₁ * XA₂ - (pauliIX ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) +
        WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₂ - (pauliIX ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp) := by
      ext ⟨⟨q₁, j₁⟩, ⟨q₂, j₂⟩⟩
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, ψ_ext, mulVec_mulVec]
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
      simp only [Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply, oneKronecker_apply,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, kronecker_apply]
      ring
    rw [hvec]
    have hdiag : φ.norm (kroneckerOne XA₂ - oneKronecker XB₂) ≤ 12 * Real.sqrt ε :=
      ms_pair_obs_err S hPA hPB hwin .r1 .r1 1 1 fun a b h => by
        rw [(msAccepts_self .r1 a b).mp ((msGame_accepts ..).mp h)]
    have h1 := norm_add_le
      (WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₂ - oneKronecker XB₂)) *ᵥ S.state.ofLp) -
        WithLp.toLp 2 (((W₁ * XA₂ - (pauliIX ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * XB₂ - (pauliIX ⊗ₖ 1) * W₂)) *ᵥ S.state.ofLp))
    have h2 := norm_sub_le
      (WithLp.toLp 2 (((W₁ ⊗ₖ W₂) * (kroneckerOne XA₂ - oneKronecker XB₂)) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 (((W₁ * XA₂ - (pauliIX ⊗ₖ 1) * W₁) ⊗ₖ W₂) *ᵥ S.state.ofLp))
    rw [hnorm_W] at h2
    linarith
  have hP_epr : φ_ext.norm (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) ≤
      1200 * Real.sqrt ε :=
    ms_epr_projector_bound φ_ext (Real.sqrt_nonneg ε) hZ1_agree hZ2_agree hX1_agree hX2_agree
  let e := Equiv.prodProdProdComm (Bool × Bool) J₁ (Bool × Bool) J₂
  let ψ_reg : EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (J₁ × J₂)) :=
    WithLp.toLp 2 (ψ_ext.ofLp ∘ e.symm)
  have hψ_reg_norm : ‖ψ_reg‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← hψ_ext_norm, EuclideanSpace.norm_eq]
    congr 1; exact Equiv.sum_comp e.symm (fun p => ‖ψ_ext.ofLp p‖ ^ 2)
  have hreg_err : ‖(WithLp.toLp 2 (((pureState (maxEntangled (Bool × Bool)) ⊗ₖ
      (1 : Matrix (J₁ × J₂) (J₁ × J₂) ℂ)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (J₁ × J₂)))‖ ≤
      1200 * Real.sqrt ε := by
    rw [← reindex_extractedEprProjection]
    have hcomp : ((Matrix.reindex e e (extractedEprProjection (Q := Bool × Bool) (J := J₁)
        (K := J₂)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) =
        ((extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) *ᵥ ψ_ext.ofLp) ∘
          e.symm := by
      ext q
      simp only [Pi.sub_apply, Function.comp_apply, sub_mulVec, one_mulVec]
      congr 1
      simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, ψ_reg, Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun p =>
        extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) (e.symm q) p * ψ_ext.ofLp p)
    have hnorm_eq : ‖(WithLp.toLp 2 ((Matrix.reindex e e (extractedEprProjection
        (Q := Bool × Bool) (J := J₁) (K := J₂)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (J₁ × J₂)))‖ =
        φ_ext.norm (extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) := by
      rw [AlgState.norm_vector, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp_rw [hcomp]
      exact Equiv.sum_comp e.symm (fun p =>
        ‖((extractedEprProjection (Q := Bool × Bool) (J := J₁) (K := J₂) - 1) *ᵥ ψ_ext.ofLp) p‖ ^ 2)
    rw [hnorm_eq]; exact hP_epr
  have : Nonempty (J₁ × J₂) := by
    by_contra h; rw [not_nonempty_iff] at h
    have : IsEmpty (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :=
      (Equiv.prodProdProdComm (Bool × Bool) J₁ (Bool × Bool) J₂).isEmpty
    have h0 : ‖ψ_ext‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    linarith [hψ_ext_norm]
  obtain ⟨ψ', hψ'_norm, hψ'_close⟩ :=
    exists_ancilla_of_norm_pureState_kronecker_sub_le (maxEntangled (Bool × Bool))
      norm_maxEntangled ψ_reg hψ_reg_norm hreg_err
  have hdist_eq : ‖twoEPRTargetState ψ' - ψ_ext‖ =
      ‖prodState (maxEntangled (Bool × Bool)) ψ' - ψ_reg‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp e (fun q =>
      ‖(prodState (maxEntangled (Bool × Bool)) ψ' - ψ_reg).ofLp q‖ ^ 2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖(twoEPRTargetState ψ').ofLp p - ψ_ext.ofLp p‖ ^ 2 =
      ‖(prodState (maxEntangled (Bool × Bool)) ψ').ofLp (e p) - ψ_ext.ofLp (e.symm (e p))‖ ^ 2
    rw [twoEPRTargetState_ofLp, e.symm_apply_apply]
  refine ⟨J₁, J₂, inferInstance, inferInstance, inferInstance, inferInstance, W₁, W₂, ψ',
    hW₁, hW₂, hψ'_norm, ?_, hW₁Z₁, hW₁Z₂, hW₂Z₁, hW₂Z₂, hXA₁_err, hXA₂_err, hXB₁_err, hXB₂_err⟩
  rw [hdist_eq]; linarith [Real.sqrt_nonneg ε]

/-- Soundness / self-testing rigidity of the Magic Square test (`thm:ms-rigid`, item 4): any
strategy winning `msGame` with probability `≥ 1 - ε` is `O(√ε)`-isometric to
`|EPR⟩₁ ⊗ |EPR⟩₂ ⊗ |ψ'⟩`, with the `r₁, r₂, c₁, c₂` observables `O(√ε)`-isometric to the
corresponding two-qubit Pauli observables. -/
theorem msGame_rigidity :
    ∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        (S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂),
        1 - ε ≤ msGame.quantumWinProb S →
        ∃ (J₁ J₂ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂)
          (V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ)
          (V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ)
          (ψ' : EuclideanSpace ℂ (J₁ × J₂)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric S.state (twoEPRTargetState ψ') (C * Real.sqrt ε) V₁ V₂ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r1) .r1 0) (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r1) .r1 1) (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r2) .r2 1) (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c1) .c1 0) (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c1) .c1 1) (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c2) .c2 0) (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c2) .c2 1) (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r1) .r1 0) (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r1) .r1 1) (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r2) .r2 1) (pauliZI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c1) .c1 0) (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c1) .c1 1) (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c2) .c2 0) (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c2) .c2 1)
            (pauliZI ⊗ₖ 1) V₂ := by
  refine ⟨5000, by norm_num, ?_⟩
  intro ε _hε ι₁ ι₂ _ _ _ _ S hwin
  let Sd := S.dilate (false, false) (false, false)
  have hwin_d : 1 - ε ≤ msGame.quantumWinProb Sd := by rwa [msGame.quantumWinProb_dilate]
  have hPA := fun q => S.isProjective_alice_dilate (false, false) (false, false) q
  have hPB := fun q => S.isProjective_bob_dilate (false, false) (false, false) q
  obtain ⟨J₁, J₂, _, _, _, _, W₁, W₂, ψ', hW₁, hW₂, hψ', hst,
    hW₁Z₁, hW₁Z₂, hW₂Z₁, hW₂Z₂, hXA₁, hXA₂, hXB₁, hXB₂⟩ :=
    ms_projective_rigidity Sd hPA hPB hwin_d
  let E₁ := ancillaEmbed (ι := ι₁) (false, false)
  let E₂ := ancillaEmbed (ι := ι₂) (false, false)
  let V₁ := W₁ * E₁; let V₂ := W₂ * E₂
  have hE₁ : IsMatrixIsometry E₁ := conjTranspose_ancillaEmbed_mul _
  have hE₂ : IsMatrixIsometry E₂ := conjTranspose_ancillaEmbed_mul _
  have hV₁ : IsMatrixIsometry V₁ := hW₁.comp hE₁
  have hV₂ : IsMatrixIsometry V₂ := hW₂.comp hE₂
  have hVst : (V₁ ⊗ₖ V₂) *ᵥ S.state.ofLp = (W₁ ⊗ₖ W₂) *ᵥ Sd.state.ofLp := by
    change ((W₁ * E₁) ⊗ₖ (W₂ * E₂)) *ᵥ S.state.ofLp =
      (W₁ ⊗ₖ W₂) *ᵥ ((E₁ ⊗ₖ E₂) *ᵥ S.state.ofLp)
    rw [mulVec_mulVec, ← mul_kronecker_mul]
  have hfac₁ : ∀ (q : MSQuestion) (k : Fin 3)
      (T : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ),
      msObs (S.alice q) q k - V₁ᴴ * T * V₁ =
        E₁ᴴ * (W₁ᴴ * (W₁ * msObs (Sd.alice q) q k - T * W₁)) * E₁ := fun q k T => by
    rw [← compress_dilate_msObs (S.alice q) q k, Matrix.mul_sub, ← Matrix.mul_assoc W₁ᴴ W₁, hW₁,
      Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [V₁, E₁, Sd, QuantumStrategy.dilate, conjTranspose_mul, Matrix.mul_assoc]
  have hfac₂ : ∀ (q : MSQuestion) (k : Fin 3)
      (T : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ),
      msObs (S.bob q) q k - V₂ᴴ * T * V₂ =
        E₂ᴴ * (W₂ᴴ * (W₂ * msObs (Sd.bob q) q k - T * W₂)) * E₂ := fun q k T => by
    rw [← compress_dilate_msObs (S.bob q) q k, Matrix.mul_sub, ← Matrix.mul_assoc W₂ᴴ W₂, hW₂,
      Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [V₂, E₂, Sd, QuantumStrategy.dilate, conjTranspose_mul, Matrix.mul_assoc]
  have hpull₁ : ∀ (q : MSQuestion) (k : Fin 3)
      (T : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) {δ : ℝ},
      ‖(WithLp.toLp 2 (((W₁ * msObs (Sd.alice q) q k - T * W₁) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ δ →
      IsOpIsometric S.state δ (msObs (S.alice q) q k) T V₁ := by
    intro q k T δ hδ
    refine ⟨hV₁, ?_⟩
    let v : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :=
      WithLp.toLp 2 (((W₁ * msObs (Sd.alice q) q k - T * W₁) ⊗ₖ W₂) *ᵥ Sd.state.ofLp)
    have htr : ((msObs (S.alice q) q k - V₁ᴴ * T * V₁) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ S.state.ofLp =
        (V₁ ⊗ₖ V₂)ᴴ *ᵥ v.ofLp := by
      rw [hfac₁ q k T]
      change ((E₁ᴴ * (W₁ᴴ * (W₁ * msObs (Sd.alice q) q k - T * W₁)) * E₁) ⊗ₖ 1) *ᵥ S.state.ofLp =
        (V₁ ⊗ₖ V₂)ᴴ *ᵥ (((W₁ * msObs (Sd.alice q) q k - T * W₁) ⊗ₖ W₂) *ᵥ
          ((E₁ ⊗ₖ E₂) *ᵥ S.state.ofLp))
      rw [mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker, ← mul_kronecker_mul,
        ← mul_kronecker_mul]
      have h2 : V₂ᴴ * W₂ * E₂ = 1 := by rw [Matrix.mul_assoc]; exact hV₂
      rw [h2]
      simp only [V₁, conjTranspose_mul, Matrix.mul_assoc]
    have hto : (WithLp.toLp 2 (((msObs (S.alice q) q k - V₁ᴴ * T * V₁) ⊗ₖ 1) *ᵥ S.state.ofLp) :
        EuclideanSpace ℂ (ι₁ × ι₂)) =
        WithLp.toLp 2 ((V₁ ⊗ₖ V₂)ᴴ *ᵥ v.ofLp) := by ext p; exact congrFun htr p
    rw [hto]
    exact (norm_conjTranspose_isometry_mulVec_le (hV₁.kronecker hV₂) v).trans hδ
  have hpull₂ : ∀ (q : MSQuestion) (k : Fin 3)
      (T : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ) {δ : ℝ},
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob q) q k - T * W₂)) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤ δ →
      IsOpIsometricRight S.state δ (msObs (S.bob q) q k) T V₂ := by
    intro q k T δ hδ
    refine ⟨hV₂, ?_⟩
    let v : EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :=
      WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob q) q k - T * W₂)) *ᵥ Sd.state.ofLp)
    have htr : ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (msObs (S.bob q) q k - V₂ᴴ * T * V₂)) *ᵥ S.state.ofLp =
        (V₁ ⊗ₖ V₂)ᴴ *ᵥ v.ofLp := by
      rw [hfac₂ q k T]
      change (1 ⊗ₖ (E₂ᴴ * (W₂ᴴ * (W₂ * msObs (Sd.bob q) q k - T * W₂)) * E₂)) *ᵥ S.state.ofLp =
        (V₁ ⊗ₖ V₂)ᴴ *ᵥ ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob q) q k - T * W₂)) *ᵥ
          ((E₁ ⊗ₖ E₂) *ᵥ S.state.ofLp))
      rw [mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker, ← mul_kronecker_mul,
        ← mul_kronecker_mul]
      have h1 : V₁ᴴ * W₁ * E₁ = 1 := by rw [Matrix.mul_assoc]; exact hV₁
      rw [h1]
      simp only [V₂, conjTranspose_mul, Matrix.mul_assoc]
    have hto : (WithLp.toLp 2 (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (msObs (S.bob q) q k - V₂ᴴ * T * V₂)) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ (ι₁ × ι₂)) =
        WithLp.toLp 2 ((V₁ ⊗ₖ V₂)ᴴ *ᵥ v.ofLp) := by ext p; exact congrFun htr p
    rw [hto]
    exact (norm_conjTranspose_isometry_mulVec_le (hV₁.kronecker hV₂) v).trans hδ
  have hrcA : ∀ (r c : Fin 3),
      ‖(WithLp.toLp 2 (((W₁ * (msObs (Sd.alice (msCol c)) (msCol c) r -
        msObs (Sd.alice (msRow r)) (msRow r) c)) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        24 * Real.sqrt ε := by
    intro r c
    have h1 := ms_pair_obs_err Sd hPA hPB hwin_d (msCol c) (msCol c) r r fun a b h => by
      rw [(msAccepts_self (msCol c) a b).mp ((msGame_accepts ..).mp h)]
    have h2 := ms_pair_obs_err Sd hPA hPB hwin_d (msRow r) (msCol c) c r fun a b h =>
      (msAccepts_row_col r c a b).mp ((msGame_accepts ..).mp h)
    have htr := (AlgState.vector Sd.state Sd.norm_state).norm_sub_le
      (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r))
      (kroneckerOne (msObs (Sd.alice (msRow r)) (msRow r) c) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r))
    rw [show (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r)) -
        (kroneckerOne (msObs (Sd.alice (msRow r)) (msRow r) c) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r)) =
        kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r -
          msObs (Sd.alice (msRow r)) (msRow r) c) by simp [map_sub]] at htr
    have hnorm : ‖(WithLp.toLp 2 (((W₁ * (msObs (Sd.alice (msCol c)) (msCol c) r -
        msObs (Sd.alice (msRow r)) (msRow r) c)) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ = (AlgState.vector Sd.state Sd.norm_state).norm
        (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r -
          msObs (Sd.alice (msRow r)) (msRow r) c)) := by
      have heq : ((W₁ * (msObs (Sd.alice (msCol c)) (msCol c) r -
          msObs (Sd.alice (msRow r)) (msRow r) c)) ⊗ₖ W₂) *ᵥ Sd.state.ofLp =
          (W₁ ⊗ₖ W₂) *ᵥ (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r -
            msObs (Sd.alice (msRow r)) (msRow r) c) *ᵥ Sd.state.ofLp) := by
        rw [mulVec_mulVec, kroneckerOne_apply, ← mul_kronecker_mul, Matrix.mul_one]
      have hto : (WithLp.toLp 2 (((W₁ * (msObs (Sd.alice (msCol c)) (msCol c) r -
          msObs (Sd.alice (msRow r)) (msRow r) c)) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) :
          EuclideanSpace ℂ _) =
          WithLp.toLp 2 ((W₁ ⊗ₖ W₂) *ᵥ (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r -
            msObs (Sd.alice (msRow r)) (msRow r) c) *ᵥ Sd.state.ofLp)) := by
        ext p; exact congrFun heq p
      rw [hto, Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (hW₁.kronecker hW₂),
        AlgState.norm_vector]
    rw [hnorm]; linarith
  have hrcB : ∀ (r c : Fin 3),
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * (msObs (Sd.bob (msCol c)) (msCol c) r -
        msObs (Sd.bob (msRow r)) (msRow r) c))) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)))‖ ≤
        24 * Real.sqrt ε := by
    intro r c
    have h1 := ms_pair_obs_err Sd hPA hPB hwin_d (msCol c) (msCol c) r r fun a b h => by
      rw [(msAccepts_self (msCol c) a b).mp ((msGame_accepts ..).mp h)]
    have h2 := ms_pair_obs_err Sd hPA hPB hwin_d (msCol c) (msRow r) r c fun a b h =>
      (msAccepts_col_row c r a b).mp ((msGame_accepts ..).mp h)
    have htr := (AlgState.vector Sd.state Sd.norm_state).norm_sub_le
      (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msRow r)) (msRow r) c))
      (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r))
    rw [show (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msRow r)) (msRow r) c)) -
        (kroneckerOne (msObs (Sd.alice (msCol c)) (msCol c) r) -
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r)) =
        oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r -
          msObs (Sd.bob (msRow r)) (msRow r) c) by simp [map_sub]] at htr
    have hnorm : ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * (msObs (Sd.bob (msCol c)) (msCol c) r -
        msObs (Sd.bob (msRow r)) (msRow r) c))) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ = (AlgState.vector Sd.state Sd.norm_state).norm
        (oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r -
          msObs (Sd.bob (msRow r)) (msRow r) c)) := by
      have heq : (W₁ ⊗ₖ (W₂ * (msObs (Sd.bob (msCol c)) (msCol c) r -
          msObs (Sd.bob (msRow r)) (msRow r) c))) *ᵥ Sd.state.ofLp =
          (W₁ ⊗ₖ W₂) *ᵥ (oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r -
            msObs (Sd.bob (msRow r)) (msRow r) c) *ᵥ Sd.state.ofLp) := by
        rw [mulVec_mulVec, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one]
      have hto : (WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * (msObs (Sd.bob (msCol c)) (msCol c) r -
          msObs (Sd.bob (msRow r)) (msRow r) c))) *ᵥ Sd.state.ofLp) :
          EuclideanSpace ℂ _) =
          WithLp.toLp 2 ((W₁ ⊗ₖ W₂) *ᵥ (oneKronecker (msObs (Sd.bob (msCol c)) (msCol c) r -
            msObs (Sd.bob (msRow r)) (msRow r) c) *ᵥ Sd.state.ofLp)) := by
        ext p; exact congrFun heq p
      rw [hto, Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (hW₁.kronecker hW₂),
        AlgState.norm_vector]
    rw [hnorm]; linarith
  have hcolA : ∀ (r c : Fin 3) (T : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ),
      ‖(WithLp.toLp 2 (((W₁ * msObs (Sd.alice (msRow r)) (msRow r) c - T * W₁) ⊗ₖ W₂) *ᵥ
        Sd.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 400 * Real.sqrt ε →
      IsOpIsometric S.state (5000 * Real.sqrt ε) (msObs (S.alice (msCol c)) (msCol c) r) T V₁ := by
    intro r c T hrow
    apply hpull₁ (msCol c) r T
    have hvec : (WithLp.toLp 2 (((W₁ * msObs (Sd.alice (msCol c)) (msCol c) r - T * W₁) ⊗ₖ W₂) *ᵥ
        Sd.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((W₁ * (msObs (Sd.alice (msCol c)) (msCol c) r -
          msObs (Sd.alice (msRow r)) (msRow r) c)) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) +
        WithLp.toLp 2 (((W₁ * msObs (Sd.alice (msRow r)) (msRow r) c - T * W₁) ⊗ₖ W₂) *ᵥ
          Sd.state.ofLp) := by
      ext ⟨p₁, p₂⟩
      simp only [WithLp.ofLp_add, Pi.add_apply, mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ => ?_
      simp only [kronecker_apply, Matrix.mul_sub, Matrix.sub_apply]; ring
    rw [hvec]; exact (norm_add_le _ _).trans (by linarith [hrcA r c, Real.sqrt_nonneg ε])
  have hcolB : ∀ (r c : Fin 3) (T : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ),
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob (msRow r)) (msRow r) c - T * W₂)) *ᵥ
        Sd.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 400 * Real.sqrt ε →
      IsOpIsometricRight S.state (5000 * Real.sqrt ε)
        (msObs (S.bob (msCol c)) (msCol c) r) T V₂ := by
    intro r c T hrow
    apply hpull₂ (msCol c) r T
    have hvec : (WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob (msCol c)) (msCol c) r - T * W₂)) *ᵥ
        Sd.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * (msObs (Sd.bob (msCol c)) (msCol c) r -
          msObs (Sd.bob (msRow r)) (msRow r) c))) *ᵥ Sd.state.ofLp) +
        WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob (msRow r)) (msRow r) c - T * W₂)) *ᵥ
          Sd.state.ofLp) := by
      ext ⟨p₁, p₂⟩
      simp only [WithLp.ofLp_add, Pi.add_apply, mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ => ?_
      simp only [kronecker_apply, Matrix.mul_sub, Matrix.sub_apply]; ring
    rw [hvec]; exact (norm_add_le _ _).trans (by linarith [hrcB r c, Real.sqrt_nonneg ε])
  have hZA : ∀ {q k T}, W₁ * msObs (Sd.alice q) q k = T * W₁ →
      ‖(WithLp.toLp 2 (((W₁ * msObs (Sd.alice q) q k - T * W₁) ⊗ₖ W₂) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 400 * Real.sqrt ε := fun h => by
    rw [sub_eq_zero.mpr h, zero_kronecker, zero_mulVec, WithLp.toLp_zero, norm_zero]; positivity
  have hZB : ∀ {q k T}, W₂ * msObs (Sd.bob q) q k = T * W₂ →
      ‖(WithLp.toLp 2 ((W₁ ⊗ₖ (W₂ * msObs (Sd.bob q) q k - T * W₂)) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 400 * Real.sqrt ε := fun h => by
    rw [sub_eq_zero.mpr h, kronecker_zero, zero_mulVec, WithLp.toLp_zero, norm_zero]; positivity
  have hsq : 400 * Real.sqrt ε ≤ 5000 * Real.sqrt ε := by linarith [Real.sqrt_nonneg ε]
  refine ⟨J₁, J₂, inferInstance, inferInstance, inferInstance, inferInstance, V₁, V₂, ψ', hψ',
    ⟨hV₁, hV₂, by rw [hVst]; exact hst⟩,
    hpull₁ .r1 0 _ (hXA₁.trans hsq), hpull₁ .r1 1 _ (hXA₂.trans hsq),
    hpull₁ .r2 0 _ ((hZA hW₁Z₂).trans hsq), hpull₁ .r2 1 _ ((hZA hW₁Z₁).trans hsq),
    hcolA 0 0 _ hXA₁, hcolA 1 0 _ (hZA hW₁Z₂), hcolA 0 1 _ hXA₂, hcolA 1 1 _ (hZA hW₁Z₁),
    hpull₂ .r1 0 _ (hXB₁.trans hsq), hpull₂ .r1 1 _ (hXB₂.trans hsq),
    hpull₂ .r2 0 _ ((hZB hW₂Z₂).trans hsq), hpull₂ .r2 1 _ ((hZB hW₂Z₁).trans hsq),
    hcolB 0 0 _ hXB₁, hcolB 1 0 _ (hZB hW₂Z₂), hcolB 0 1 _ hXB₂, hcolB 1 1 _ (hZB hW₂Z₁)⟩

/-- Theorem 4 (`thm:ms-rigid`, Coladangelo 2017 Theorem 5.9): the two-player Magic Square test has
uniform marginals over the 6-element set `MSQuestion`, 2-bit answers, completeness on commuting
anti-commuting pairs via `msOperator`, and `O(√ε)` self-testing rigidity to two EPR pairs and
Pauli observables on `r₁, r₂, c₁, c₂`. -/
theorem thm_ms_rigid :
    (msGame.questions.map Prod.fst = Cslib.Probability.PMF.uniformOfFintype MSQuestion ∧
      msGame.questions.map Prod.snd = Cslib.Probability.PMF.uniformOfFintype MSQuestion) ∧
    Fintype.card (Bool × Bool) = 4 ∧
    (∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
        {X₁₁ Z₁₁ X₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ} {X₂₁ Z₂₁ X₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ},
      IsAntiCommutingPair X₁₁ Z₁₁ → IsAntiCommutingPair X₁₂ Z₁₂ →
      Commute X₁₁ X₁₂ → Commute X₁₁ Z₁₂ → Commute Z₁₁ X₁₂ → Commute Z₁₁ Z₁₂ →
      IsAntiCommutingPair X₂₁ Z₂₁ → IsAntiCommutingPair X₂₂ Z₂₂ →
      Commute X₂₁ X₂₂ → Commute X₂₁ Z₂₂ → Commute Z₂₁ X₂₂ → Commute Z₂₁ Z₂₂ →
      ∃ ψ : EuclideanSpace ℂ (ι₁ × ι₂), ‖ψ‖ = 1 ∧
        msOperator X₁₁ Z₁₁ X₁₂ Z₁₂ X₂₁ Z₂₁ X₂₂ Z₂₂ *ᵥ ψ.ofLp = ψ.ofLp ∧
        ∃ S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂,
          S.state = ψ ∧ msGame.quantumWinProb S = 1) ∧
    (∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        (S : QuantumStrategy MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) ι₁ ι₂),
        1 - ε ≤ msGame.quantumWinProb S →
        ∃ (J₁ J₂ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂)
          (V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ)
          (V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ)
          (ψ' : EuclideanSpace ℂ (J₁ × J₂)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric S.state (twoEPRTargetState ψ') (C * Real.sqrt ε) V₁ V₂ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r1) .r1 0) (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r1) .r1 1) (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .r2) .r2 1) (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c1) .c1 0) (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c1) .c1 1) (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c2) .c2 0) (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric S.state (C * Real.sqrt ε) (msObs (S.alice .c2) .c2 1) (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r1) .r1 0) (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r1) .r1 1) (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .r2) .r2 1) (pauliZI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c1) .c1 0) (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c1) .c1 1) (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c2) .c2 0) (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometricRight S.state (C * Real.sqrt ε) (msObs (S.bob .c2) .c2 1)
            (pauliZI ⊗ₖ 1) V₂) :=
  ⟨⟨msGame_marginal₁, msGame_marginal₂⟩, by decide,
    fun h11 h12 c1XX c1XZ c1ZX c1ZZ h21 h22 c2XX c2XZ c2ZX c2ZZ =>
      msGame_completeness h11 h12 c1XX c1XZ c1ZX c1ZZ h21 h22 c2XX c2XZ c2ZX c2ZZ,
    msGame_rigidity⟩

end Papers.arxiv_1802_04926
