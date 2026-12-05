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

public import Papers.arxiv_1802_04926.SoundnessAux
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import Mathlib.Data.Fintype.Prod

/-!
# Soundness of `G_{3EMB}`: Parts (b) and (c) (`eq:r-1`, `eq:r-2`)

This module formalizes Parts (b) and (c) of the proof of Lemma 8 (`lem:soundness`, Section 4) of
Ji, Leung, and Vidick, *A three-player coherent state embezzlement game* (`arXiv:1802.04926`):
1. `part_b_proj_bounds`: from `1 - ε₁ ≤ game3EMB_b.winProb S₁` and approximate Pauli observables
   on `A, B`, deduces `‖(Π_{w,V}^0 ⊗ 1 ⊗ 1) |ψ_ideal⟩ - (1/√2) |ψ''_ideal⟩‖ ≤ √(48 ε₁) + 3 η`
   for every `w : MSQuestion`.
2. `part_c_z1_bound`: from `1 - ε₁ ≤ game3EMB_c.winProb S₁` and Part (b), deduces
   `‖(Z_{1,V} - σ_{z,V₂}) |ψ''_ideal⟩‖ ≤ 2 √2 · δ_b + √2 · (√(4 ε₁) + η)`.

## Main results

* `part_b_proj_bounds`: Part (b) soundness (`eq:r-1`).
* `part_c_z1_bound`: Part (c) soundness (`eq:r-2`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-- For a projective strategy, a conditional agreement test rejecting when `P` holds and binary
observables `A, B` disagree (`A, B, P` pairwise commuting, `P` an orthogonal projector) satisfies
`‖(A - B) P ψ‖² = 4 · (rejection probability)`. -/
private theorem norm_sq_bin_sub_proj_eq_four_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B P : Matrix ι ι ℂ} (hA : IsBinaryObs A) (hB : IsBinaryObs B)
    (hPh : P.IsHermitian) (hP2 : P * P = P)
    (hAB : Commute A B) (hAP : Commute A P) (hBP : Commute B P)
    (ψ : EuclideanSpace ℂ ι) :
    ‖(WithLp.toLp 2 (((A - B) * P) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 =
      4 * (star ψ.ofLp ⬝ᵥ (((2⁻¹ : ℂ) • ((1 - A * B) * P)) *ᵥ ψ.ofLp)).re := by
  have hsq := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
    (WithLp.toLp 2 (((A - B) * P) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ι))
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hsq
  rw [← hsq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hprod : ((A - B) * P)ᴴ * ((A - B) * P) =
      ((4 : ℝ) : ℂ) • ((2⁻¹ : ℂ) • ((1 - A * B) * P)) := by
    have hcomm : P * (A - B) = (A - B) * P := (hAP.sub_left hBP).eq.symm
    calc ((A - B) * P)ᴴ * ((A - B) * P)
        = P * (A - B) * ((A - B) * P) := by
          rw [conjTranspose_mul, conjTranspose_sub, hPh.eq, hA.1.eq, hB.1.eq]
      _ = (A - B) * P * ((A - B) * P) := by rw [hcomm]
      _ = (A - B) * (P * (A - B)) * P := by simp only [Matrix.mul_assoc]
      _ = (A - B) * ((A - B) * P) * P := by rw [hcomm]
      _ = ((A - B) * (A - B)) * (P * P) := by simp only [Matrix.mul_assoc]
      _ = ((A - B) * (A - B)) * P := by rw [hP2]
      _ = (2 • (1 - A * B)) * P := by
          congr 1
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA.2, hB.2, ← hAB.eq]
          module
      _ = ((4 : ℝ) : ℂ) • ((2⁻¹ : ℂ) • ((1 - A * B) * P)) := by
          rw [smul_smul, show ((4 : ℝ) : ℂ) * (2⁻¹ : ℂ) = 2 by norm_num, Matrix.smul_mul]
          simp [two_smul]
  rw [hprod, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Part (b) soundness (`eq:r-1`): for any projective strategy on `|GHZ⟩⊗² ⊗ |ψ'⟩` winning Part (b)
with probability `≥ 1 - ε₁` whose `A, B` observables on `(0, r₂)` and `(0, c₁)` are `η`-close to
ideal Paulis, `P_V`'s `u = 0` projector maps the state within `√(48 ε₁) + 3 η` of
`(1/√2) |ψ''_ideal⟩`. -/
theorem part_b_proj_bounds {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)}
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hst : S₁.state = twoGHZTargetState ψ')
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S₁.meas₃ q).toMeasurement.IsProjective)
    {ε₁ η : ℝ} (_hε₁ : 0 ≤ ε₁) (hη : 0 ≤ η)
    (hwin_b : 1 - ε₁ ≤ game3EMB_b.winProb S₁)
    (hZA₂ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 - (pauliIZ ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (hZA₁ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 1 - (pauliZI ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (hZAc : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 1 - (pauliIZ ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (hXAc : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 0 - (pauliXI ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (hXBc : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 - (pauliXI ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (w : MSQuestion) :
    ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤
      Real.sqrt (48 * ε₁) + 3 * η := by
  have hrej_query : ∀ r : Bool × MSQuestion,
      1 - ∑ p, ∑ a, ∑ b, (if game3EMB_b.accepts r p a b = true then
        S₁.prob (game3EMB_b.query r).1 (game3EMB_b.query r).2.1 (game3EMB_b.query r).2.2 p a b
      else 0) ≤ 12 * ε₁ := by
    intro r
    have hsum_r : ∑ r' : Bool × MSQuestion, (game3EMB_b.seed r').toReal = 1 := by
      have h1 := game3EMB_b.seed.tsum_coe
      rw [tsum_fintype] at h1
      rw [← ENNReal.toReal_sum (fun r' _ => game3EMB_b.seed.apply_ne_top r'), h1,
        ENNReal.toReal_one]
    have hterm_le : ∀ r' : Bool × MSQuestion,
        ∑ p, ∑ a, ∑ b, (if game3EMB_b.accepts r' p a b = true then
          S₁.prob (game3EMB_b.query r').1 (game3EMB_b.query r').2.1 (game3EMB_b.query r').2.2 p a b
        else 0) ≤ 1 := fun r' => by
      calc _ ≤ ∑ p, ∑ a, ∑ b,
              S₁.prob (game3EMB_b.query r').1 (game3EMB_b.query r').2.1 (game3EMB_b.query r').2.2
                p a b :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              by split_ifs; exacts [le_rfl, S₁.prob_nonneg ..]
        _ = 1 := S₁.sum_prob ..
    have h1sub : 1 - game3EMB_b.winProb S₁ = ∑ r' : Bool × MSQuestion,
        (game3EMB_b.seed r').toReal * (1 - ∑ p, ∑ a, ∑ b,
          if game3EMB_b.accepts r' p a b = true then
            S₁.prob (game3EMB_b.query r').1 (game3EMB_b.query r').2.1 (game3EMB_b.query r').2.2
              p a b
          else 0) := by
      rw [ThreePlayerGame.winProb_eq_sum]
      conv_lhs => rw [show (1 : ℝ) = ∑ r', (game3EMB_b.seed r').toReal * 1 by
        simp_rw [mul_one]; exact hsum_r.symm]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r' _ => by ring
    have hsingle := Finset.single_le_sum (f := fun r' : Bool × MSQuestion =>
        (game3EMB_b.seed r').toReal * (1 - ∑ p, ∑ a, ∑ b,
          if game3EMB_b.accepts r' p a b = true then
            S₁.prob (game3EMB_b.query r').1 (game3EMB_b.query r').2.1 (game3EMB_b.query r').2.2
              p a b
          else 0))
      (fun r' _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hterm_le r')))
      (Finset.mem_univ r)
    rw [game3EMB_b_seed_toReal] at hsingle
    linarith
  let PiV := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
    (pvBitUObs (S₁.meas₁ (true, w)))
  have hPiV : IsBinaryObs PiV :=
    ((isBinaryObs_pvBitUObs _ (hP1 _)).kronecker isBinaryObs_one).kronecker isBinaryObs_one
  -- Subtest (b.i): a.1 = false (A₂ = 0) checks a.2 = p.1
  let ZA2 := msObs (S₁.meas₂ (false, .r2)) .r2 0
  let ZA1 := msObs (S₁.meas₂ (false, .r2)) .r2 1
  let PA0 := (2⁻¹ : ℂ) • (1 + ZA2)
  have hZA2_bin : IsBinaryObs ZA2 := isBinaryObs_msObs _ (hP2 _) .r2 0
  have hZA1_bin : IsBinaryObs ZA1 := isBinaryObs_msObs _ (hP2 _) .r2 1
  have hPA0_h : PA0.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [PA0]
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hZA2_bin.1.eq]; simp
  have hPA0_2 : PA0 * PA0 = PA0 := by
    dsimp only [PA0]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hZA2_bin.2]
    ext i j; simp; ring
  have hbi_bound : ‖(WithLp.toLp 2 (((PiV - tripleOp2 ZA1) * tripleOp2 PA0) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt (48 * ε₁) := by
    have hrej := hrej_query (false, w)
    rw [game3EMB_b_query] at hrej
    simp only [Bool.false_eq_true, ite_false] at hrej
    have hsum_op : (2⁻¹ : ℂ) • ((1 - PiV * tripleOp2 ZA1) * tripleOp2 PA0) =
        ∑ p : PVAnswer, ∑ a : PABAnswer, ∑ b : PABAnswer,
          if game3EMB_b.accepts (false, w) p a b = true then 0
          else tripleKron ((S₁.meas₁ (true, w)).effect p)
            ((S₁.meas₂ (false, .r2)).effect a) ((S₁.meas₃ (false, .r2)).effect b) := by
      have hPA0_sum : PA0 = ∑ a : PABAnswer, if a.1 = false then
          (S₁.meas₂ (false, .r2)).effect a else 0 := by
        dsimp only [PA0, ZA2]
        rw [msObs_eq_sum, ← (S₁.meas₂ (false, .r2)).sum_effect, ← Finset.sum_add_distrib,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ => ?_
        cases a₁ <;> simp [msLineBit_zero, signVal]; module
      have hZA1_PA0 : ZA1 * PA0 = ∑ a : PABAnswer, if a.1 = false then
          (signVal a.2 : ℂ) • (S₁.meas₂ (false, .r2)).effect a else 0 := by
        dsimp only [ZA1]
        rw [hPA0_sum, msObs_eq_sum, Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with ha
        · rw [Finset.sum_eq_single a]
          · have hp : (S₁.meas₂ (false, .r2)).effect a * (S₁.meas₂ (false, .r2)).effect a =
                (S₁.meas₂ (false, .r2)).effect a := hP2 (false, .r2) a
            rw [hp]; rfl
          · intro a' _ ha'
            rw [projective_effect_mul_of_ne _ (hP2 (false, .r2)) ha', smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun _ _ => by simp
      have h1V : (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) =
          ∑ p, (S₁.meas₁ (true, w)).effect p := (S₁.meas₁ (true, w)).sum_effect.symm
      have h1B : (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) =
          ∑ b, (S₁.meas₃ (false, .r2)).effect b := (S₁.meas₃ (false, .r2)).sum_effect.symm
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have hmul2 : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) ZA1 *
          tripleOp2 PA0 = tripleOp2 (ZA1 * PA0) :=
        tripleOp2_mul ZA1 PA0
      have hmul1 : PiV * tripleOp2 (ZA1 * PA0) =
          tripleKron (pvBitUObs (S₁.meas₁ (true, w))) (ZA1 * PA0) 1 := by
        simp only [PiV, tripleOp1_eq_tripleKron, tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul]
      rw [hmul2, hmul1]
      change (2⁻¹ : ℂ) • (tripleKron 1 PA0 1 -
          tripleKron (pvBitUObs (S₁.meas₁ (true, w))) (ZA1 * PA0) 1) = _
      rw [h1V, h1B, pvBitUObs_eq_sum, hZA1_PA0, hPA0_sum]
      ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, tripleKron, kronecker_apply,
        smul_eq_mul]
      rw [sum_triple_mul, sum_triple_mul]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ =>
        Finset.sum_congr rfl fun b _ => ?_
      simp only [game3EMB_b_accepts, Bool.false_eq_true, ite_false]
      cases u <;> cases a₁ <;> cases a₂ <;> simp [signVal] <;> ring
    have hexp_eq : (star S₁.state.ofLp ⬝ᵥ
        (((2⁻¹ : ℂ) • ((1 - PiV * tripleOp2 ZA1) * tripleOp2 PA0)) *ᵥ S₁.state.ofLp)).re =
        1 - ∑ p, ∑ a, ∑ b, (if game3EMB_b.accepts (false, w) p a b = true then
          S₁.prob (true, w) (false, .r2) (false, .r2) p a b else 0) := by
      rw [hsum_op]
      have htot := S₁.sum_prob (true, w) (false, .r2) (false, .r2)
      rw [← htot, ← Finset.sum_sub_distrib]
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp
      · rw [sub_zero, S₁.prob_eq]
    have hPA0_h3 : (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) PA0).IsHermitian
        := by
      rw [Matrix.IsHermitian, conjTranspose_tripleOp2, hPA0_h.eq]
    have hnorm4 := norm_sq_bin_sub_proj_eq_four_mul (B := tripleOp2 ZA1) hPiV
      ((isBinaryObs_one.kronecker hZA1_bin).kronecker isBinaryObs_one) hPA0_h3
      (by rw [tripleOp2_mul, hPA0_2])
      (commute_tripleOp1_tripleOp2 _ _)
      (commute_tripleOp1_tripleOp2 _ _)
      (by change tripleOp2 ZA1 * tripleOp2 PA0 = tripleOp2 PA0 * tripleOp2 ZA1
          rw [tripleOp2_mul, tripleOp2_mul]
          congr 1; dsimp only [PA0]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            Matrix.one_mul, (commute_msObs _ (hP2 _) .r2 1 0).eq])
      S₁.state
    rw [hexp_eq] at hnorm4
    exact Real.le_sqrt_of_sq_le (by linarith)
  -- Subtest (b.ii): a.2 = true (A₂ = 1) checks xor a.1 b.1 = p.1
  let ZAc := msObs (S₁.meas₂ (false, .c1)) .c1 1
  let XAc := msObs (S₁.meas₂ (false, .c1)) .c1 0
  let XBc := msObs (S₁.meas₃ (false, .c1)) .c1 0
  let PA1 := (2⁻¹ : ℂ) • (1 - ZAc)
  have hZAc_bin : IsBinaryObs ZAc := isBinaryObs_msObs _ (hP2 _) .c1 1
  have hXAc_bin : IsBinaryObs XAc := isBinaryObs_msObs _ (hP2 _) .c1 0
  have hXBc_bin : IsBinaryObs XBc := isBinaryObs_msObs _ (hP3 _) .c1 0
  have hPA1_h : PA1.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [PA1]
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hZAc_bin.1.eq]; simp
  have hPA1_2 : PA1 * PA1 = PA1 := by
    dsimp only [PA1]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hZAc_bin.2]
    ext i j; simp; ring
  have hbii_bound : ‖(WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ
      S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ Real.sqrt (48 * ε₁) := by
    have hrej := hrej_query (true, w)
    rw [game3EMB_b_query] at hrej
    simp only [ite_true] at hrej
    have hsum_op : (2⁻¹ : ℂ) • ((1 - PiV * tripleKron 1 XAc XBc) * tripleOp2 PA1) =
        ∑ p : PVAnswer, ∑ a : PABAnswer, ∑ b : PABAnswer,
          if game3EMB_b.accepts (true, w) p a b = true then 0
          else tripleKron ((S₁.meas₁ (true, w)).effect p)
            ((S₁.meas₂ (false, .c1)).effect a) ((S₁.meas₃ (false, .c1)).effect b) := by
      have hPA1_sum : PA1 = ∑ a : PABAnswer, if a.2 = true then
          (S₁.meas₂ (false, .c1)).effect a else 0 := by
        dsimp only [PA1, ZAc]
        rw [msObs_eq_sum, ← (S₁.meas₂ (false, .c1)).sum_effect, ← Finset.sum_sub_distrib,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ => ?_
        cases a₂ <;> simp [msLineBit_one, signVal]; module
      have hXAc_PA1 : XAc * PA1 = ∑ a : PABAnswer, if a.2 = true then
          (signVal a.1 : ℂ) • (S₁.meas₂ (false, .c1)).effect a else 0 := by
        dsimp only [XAc]
        rw [hPA1_sum, msObs_eq_sum, Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with ha
        · rw [Finset.sum_eq_single a]
          · have hp : (S₁.meas₂ (false, .c1)).effect a * (S₁.meas₂ (false, .c1)).effect a =
                (S₁.meas₂ (false, .c1)).effect a := hP2 (false, .c1) a
            rw [hp]; rfl
          · intro a' _ ha'
            rw [projective_effect_mul_of_ne _ (hP2 (false, .c1)) ha', smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun _ _ => by simp
      have h1V : (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) =
          ∑ p, (S₁.meas₁ (true, w)).effect p := (S₁.meas₁ (true, w)).sum_effect.symm
      have h1B : (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) =
          ∑ b, (S₁.meas₃ (false, .c1)).effect b := (S₁.meas₃ (false, .c1)).sum_effect.symm
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have hmul2 : tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) XAc XBc *
          tripleOp2 PA1 = tripleKron 1 (XAc * PA1) XBc := by
        simp only [tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.mul_one]
      have hmul1 : PiV * tripleKron 1 (XAc * PA1) XBc =
          tripleKron (pvBitUObs (S₁.meas₁ (true, w))) (XAc * PA1) XBc := by
        simp only [PiV, tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.mul_one,
          Matrix.one_mul]
      rw [hmul2, hmul1]
      change (2⁻¹ : ℂ) • (tripleKron 1 PA1 1 -
          tripleKron (pvBitUObs (S₁.meas₁ (true, w))) (XAc * PA1) XBc) = _
      dsimp only [XBc]
      rw [h1V, h1B, pvBitUObs_eq_sum, hXAc_PA1, hPA1_sum, msObs_eq_sum]
      ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, tripleKron, kronecker_apply,
        smul_eq_mul]
      rw [sum_triple_mul, sum_triple_mul]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ =>
        Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ => ?_
      simp only [game3EMB_b_accepts, ite_true]
      cases u <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> simp [msLineBit_zero, signVal] <;> ring
    have hexp_eq : (star S₁.state.ofLp ⬝ᵥ
        (((2⁻¹ : ℂ) • ((1 - PiV * tripleKron 1 XAc XBc) * tripleOp2 PA1)) *ᵥ S₁.state.ofLp)).re =
        1 - ∑ p, ∑ a, ∑ b, (if game3EMB_b.accepts (true, w) p a b = true then
          S₁.prob (true, w) (false, .c1) (false, .c1) p a b else 0) := by
      rw [hsum_op]
      have htot := S₁.sum_prob (true, w) (false, .c1) (false, .c1)
      rw [← htot, ← Finset.sum_sub_distrib]
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp
      · rw [sub_zero, S₁.prob_eq]
    have hPA1_h3 : (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) PA1).IsHermitian
        := by
      rw [Matrix.IsHermitian, conjTranspose_tripleOp2, hPA1_h.eq]
    have hnorm4 := norm_sq_bin_sub_proj_eq_four_mul (B := tripleKron 1 XAc XBc) hPiV
      ((isBinaryObs_one.kronecker hXAc_bin).kronecker hXBc_bin) hPA1_h3
      (by rw [tripleOp2_mul, hPA1_2])
      (by change PiV * tripleKron 1 XAc XBc = tripleKron 1 XAc XBc * PiV
          simp only [PiV, tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.mul_one,
            Matrix.one_mul])
      (commute_tripleOp1_tripleOp2 _ _)
      (by change tripleKron 1 XAc XBc * tripleOp2 PA1 = tripleOp2 PA1 * tripleKron 1 XAc XBc
          simp only [tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.mul_one,
            Matrix.one_mul]
          congr 1; dsimp only [PA1]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.one_mul, (commute_msObs _ (hP2 _) .c1 0 1).eq])
      S₁.state
    rw [hexp_eq] at hnorm4
    exact Real.le_sqrt_of_sq_le (by linarith)
  -- Replace S₁'s A, B observables by ideal Paulis on the two branches
  let P0id : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ pureState ket0) ⊗ₖ (1 : Matrix J₂ J₂ ℂ)
  let P1id : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ :=
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ pureState ket1) ⊗ₖ (1 : Matrix J₂ J₂ ℂ)
  have hP0id_eq : P0id = (2⁻¹ : ℂ) • (1 + (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) := by
    have h1 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ pureState ket0) = (2⁻¹ : ℂ) • (1 + pauliIZ) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp [sigmaI_apply, sigmaZ_apply, pureState_apply, ket0_apply] <;> norm_num
    dsimp only [P0id]; rw [h1, smul_kronecker, add_kronecker, one_kronecker_one]
  have hP1id_eq : P1id = (2⁻¹ : ℂ) • (1 - (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) := by
    have h1 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ pureState ket1) = (2⁻¹ : ℂ) • (1 - pauliIZ) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp [sigmaI_apply, sigmaZ_apply, pureState_apply, ket1_apply] <;> norm_num
    dsimp only [P1id]; rw [h1, smul_kronecker, sub_kronecker_left, one_kronecker_one]
  have hP0_diff : ‖(WithLp.toLp 2 (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ η / 2 := by
    have heq : PA0 - P0id = ((2⁻¹ : ℝ) : ℂ) • (ZA2 - (pauliIZ ⊗ₖ 1)) := by
      rw [hP0id_eq]; dsimp only [PA0]; simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
      module
    have hvec : (WithLp.toLp 2 (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        ((2⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (tripleOp2 (ZA2 - (pauliIZ ⊗ₖ 1)) *ᵥ S₁.state.ofLp) := by
      ext p; change (tripleKron 1 (PA0 - P0id) 1 *ᵥ S₁.state.ofLp) p = _
      rw [heq, tripleKron, kronecker_smul, smul_kronecker, smul_mulVec]; rfl
    rw [hvec, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hP1_diff : ‖(WithLp.toLp 2 (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ η / 2 := by
    have heq : PA1 - P1id = -(((2⁻¹ : ℝ) : ℂ) • (ZAc - (pauliIZ ⊗ₖ 1))) := by
      rw [hP1id_eq]; dsimp only [PA1]; simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
      module
    have hvec : (WithLp.toLp 2 (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        -(((2⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (tripleOp2 (ZAc - (pauliIZ ⊗ₖ 1)) *ᵥ S₁.state.ofLp)) := by
      have hneg : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) (PA1 - P1id) =
          -(((2⁻¹ : ℝ) : ℂ) • tripleOp2 (ZAc - (pauliIZ ⊗ₖ 1))) := by
        rw [heq]; ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
        simp only [tripleOp2_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      ext p; rw [hneg, neg_mulVec, smul_mulVec]; rfl
    rw [hvec, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hPA0_proj_h : (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
      PA0).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_tripleOp2, hPA0_h.eq]
  have hPA0_proj_2 : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) PA0 *
      tripleOp2 PA0 = tripleOp2 PA0 := by
    rw [tripleOp2_mul, hPA0_2]
  have hPA1_proj_h : (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
      PA1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_tripleOp2, hPA1_h.eq]
  have hPA1_proj_2 : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) PA1 *
      tripleOp2 PA1 = tripleOp2 PA1 := by
    rw [tripleOp2_mul, hPA1_2]
  have hZI1_bin : IsBinaryObs (tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
      (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) :=
    (((isBinaryObs_sigmaZ.kronecker isBinaryObs_one).kronecker isBinaryObs_one).kronecker
      isBinaryObs_one).kronecker isBinaryObs_one
  have hXI1_bin : IsBinaryObs (tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
      (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) :=
    (((isBinaryObs_sigmaX.kronecker isBinaryObs_one).kronecker isBinaryObs_one).kronecker
      isBinaryObs_one).kronecker isBinaryObs_one
  have hXI2_bin : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
      (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) :=
    (isBinaryObs_one.kronecker
      ((isBinaryObs_sigmaX.kronecker isBinaryObs_one).kronecker isBinaryObs_one)).kronecker
      isBinaryObs_one
  have hXBc3_bin : IsBinaryObs (tripleOp3 (ι₁ := (Bool × Bool) × J₁) (ι₂ := (Bool × Bool) × J₂)
      XBc) := (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hXBc_bin
  let T0 := tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
    ((sigmaZ ⊗ₖ pureState ket0) ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
  let T1 := tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
    ((sigmaX ⊗ₖ pureState ket1) ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
    ((sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix J₃ J₃ ℂ))
  have hbranch0 : ‖(WithLp.toLp 2 ((PiV * tripleOp2 P0id - T0) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt (48 * ε₁) + 2 * η := by
    have hT0 : T0 = tripleOp2 P0id * tripleOp2 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) := by
      rw [tripleOp2_mul]; dsimp only [T0, P0id]; congr 1
      rw [← mul_kronecker_mul, Matrix.mul_one]
      congr 1
      simp only [pauliZI_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hcomm_ZA1_PA0 : ZA1 * PA0 = PA0 * ZA1 := by
      dsimp only [PA0]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, (commute_msObs _ (hP2 _) .r2 1 0).eq]
    have hvec : (WithLp.toLp 2 ((PiV * tripleOp2 P0id - T0) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((PiV - tripleOp2 ZA1) * tripleOp2 PA0) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp2 PA0 *ᵥ (tripleOp2 (ZA1 - (pauliZI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp1 (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
          (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) := by
      have hstab : tripleOp1 (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
            (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp) =
          tripleOp2 (PA0 - P0id) *ᵥ (tripleOp2 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
            S₁.state.ofLp) := by
        rw [mulVec_mulVec, mulVec_mulVec]
        have hc := (commute_tripleOp1_tripleOp2 (ι₃ := (Bool × Bool) × J₃)
          (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (PA0 - P0id)).eq
        rw [hc, ← mulVec_mulVec, hst, ← pauliZI_stabilizes_twoGHZTargetState, ← hst, mulVec_mulVec]
      ext p
      change ((PiV * tripleOp2 P0id - T0) *ᵥ S₁.state.ofLp) p = _
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hstab]
      rw [hT0, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [tripleOp2_sub, tripleOp2_mul, Matrix.sub_mul, Matrix.mul_sub, sub_mulVec,
        Pi.sub_apply, hcomm_ZA1_PA0]
      ring
    rw [hvec]
    have ht2 : ‖(WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) :
        EuclideanSpace ℂ _)‖ ≤ η / 2 := by
      rw [norm_bin_mulVec_eq hPiV (WithLp.toLp 2 (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp))]
      exact hP0_diff
    have ht3 : ‖(WithLp.toLp 2 (tripleOp2 PA0 *ᵥ
        (tripleOp2 (ZA1 - (pauliZI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ ≤ η :=
      (norm_proj_mulVec_le hPA0_proj_h hPA0_proj_2
        (WithLp.toLp 2 (tripleOp2 (ZA1 - (pauliZI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))).trans hZA₁
    have ht4 : ‖(WithLp.toLp 2 (tripleOp1 (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
        (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ ≤ η / 2 := by
      rw [norm_bin_mulVec_eq hZI1_bin (WithLp.toLp 2 (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp))]
      exact hP0_diff
    have ha1 := norm_add_le
      (WithLp.toLp 2 (((PiV - tripleOp2 ZA1) * tripleOp2 PA0) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp2 PA0 *ᵥ (tripleOp2 (ZA1 - (pauliZI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleOp1 (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
        (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)))
    have ha2 := norm_add_le
      (WithLp.toLp 2 (((PiV - tripleOp2 ZA1) * tripleOp2 PA0) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleOp2 PA0 *ᵥ (tripleOp2 (ZA1 - (pauliZI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)))
    have ha3 := norm_sub_le
      (WithLp.toLp 2 (((PiV - tripleOp2 ZA1) * tripleOp2 PA0) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA0 - P0id) *ᵥ S₁.state.ofLp)))
    linarith
  have hbranch1 : ‖(WithLp.toLp 2 ((PiV * tripleOp2 P1id - T1) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt (48 * ε₁) + 3 * η := by
    have hT1 : T1 = tripleOp2 P1id *
        tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
          (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) := by
      rw [tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron, Matrix.one_mul, Matrix.one_mul]
      dsimp only [T1, P1id]; congr 1
      · rw [← mul_kronecker_mul, Matrix.mul_one]
        congr 1
        simp only [pauliXI_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hcomm_XAc_PA1 : XAc * PA1 = PA1 * XAc := by
      dsimp only [PA1]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, (commute_msObs _ (hP2 _) .c1 0 1).eq]
    have hvec : (WithLp.toLp 2 ((PiV * tripleOp2 P1id - T1) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp3 XBc *ᵥ
          (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) +
        WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp2 (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
          (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) +
        WithLp.toLp 2 (tripleOp1 (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
          (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) := by
      have hstab : tripleOp1 (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
            (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp) =
          tripleOp2 (PA1 - P1id) *ᵥ
            (tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
              (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) *ᵥ
              S₁.state.ofLp) := by
        rw [mulVec_mulVec, mulVec_mulVec]
        have hc := (commute_tripleOp1_tripleOp2 (ι₃ := (Bool × Bool) × J₃)
          (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (PA1 - P1id)).eq
        rw [hc, ← mulVec_mulVec, hst, ← pauliXI_stabilizes_twoGHZTargetState, ← hst, mulVec_mulVec]
      ext p
      change ((PiV * tripleOp2 P1id - T1) *ᵥ S₁.state.ofLp) p = _
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hstab]
      rw [hT1, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        mulVec_mulVec]
      simp only [tripleOp2_sub, tripleOp3_sub, Matrix.sub_mul, Matrix.mul_sub, sub_mulVec,
        Pi.sub_apply]
      simp only [tripleOp2_eq_tripleKron, tripleOp3_eq_tripleKron, tripleKron_mul_tripleKron,
        Matrix.mul_one, Matrix.one_mul, hcomm_XAc_PA1]
      ring
    rw [hvec]
    have ht2 : ‖(WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) :
        EuclideanSpace ℂ _)‖ ≤ η / 2 := by
      rw [norm_bin_mulVec_eq hPiV (WithLp.toLp 2 (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp))]
      exact hP1_diff
    have ht3 : ‖(WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp3 XBc *ᵥ
        (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) : EuclideanSpace ℂ _)‖ ≤ η := by
      refine (norm_proj_mulVec_le hPA1_proj_h hPA1_proj_2
        (WithLp.toLp 2 (tripleOp3 XBc *ᵥ
          (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)))).trans ?_
      rw [norm_bin_mulVec_eq hXBc3_bin
        (WithLp.toLp 2 (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))]
      exact hXAc
    have ht4 : ‖(WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp2 (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
        (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) : EuclideanSpace ℂ _)‖ ≤ η := by
      refine (norm_proj_mulVec_le hPA1_proj_h hPA1_proj_2
        (WithLp.toLp 2 (tripleOp2 (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
          (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp)))).trans ?_
      rw [norm_bin_mulVec_eq hXI2_bin
        (WithLp.toLp 2 (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))]
      exact hXBc
    have ht5 : ‖(WithLp.toLp 2 (tripleOp1 (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
        (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)‖ ≤ η / 2 := by
      rw [norm_bin_mulVec_eq hXI1_bin (WithLp.toLp 2 (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp))]
      exact hP1_diff
    have ha1 := norm_add_le
      (WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp3 XBc *ᵥ
          (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) +
        WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp2 (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
          (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleOp1 (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ
        (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)))
    have ha2 := norm_add_le
      (WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) +
        WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp3 XBc *ᵥ
          (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp2 (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ
        (tripleOp3 (XBc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))))
    have ha3 := norm_add_le
      (WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ S₁.state.ofLp) -
        WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleOp2 PA1 *ᵥ (tripleOp3 XBc *ᵥ
        (tripleOp2 (XAc - (pauliXI ⊗ₖ 1)) *ᵥ S₁.state.ofLp))))
    have ha4 := norm_sub_le
      (WithLp.toLp 2 (((PiV - tripleKron 1 XAc XBc) * tripleOp2 PA1) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _)
      (WithLp.toLp 2 (PiV *ᵥ (tripleOp2 (PA1 - P1id) *ᵥ S₁.state.ofLp)))
    linarith
  -- Sum both branches and halve to obtain the u = 0 projector bound
  have hP01 : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) P0id +
      tripleOp2 P1id = 1 := by
    have hsum : P0id + P1id = 1 := by rw [hP0id_eq, hP1id_eq]; module
    rw [← tripleOp2_add, hsum, tripleOp2_one]
  have hT01 : T0 + T1 = idealRAB J₁ J₂ J₃ := rfl
  have hhalf : (WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ' =
      ((2⁻¹ : ℝ) : ℂ) •
        (WithLp.toLp 2 ((PiV * tripleOp2 P0id - T0) *ᵥ S₁.state.ofLp) +
          WithLp.toLp 2 ((PiV * tripleOp2 P1id - T1) *ᵥ S₁.state.ofLp)) := by
    have hrab : idealRAB J₁ J₂ J₃ *ᵥ S₁.state.ofLp = tripleOp1 (idealPiV J₁) *ᵥ S₁.state.ofLp := by
      rw [hst]; exact idealRAB_mulVec_twoGHZTargetState ψ'
    have hid : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (idealPostState ψ').ofLp =
        tripleOp1 ((2⁻¹ : ℂ) • (1 + idealPiV J₁)) *ᵥ S₁.state.ofLp := by
      rw [hst, idealPiV_proj0_mulVec_twoGHZTargetState]
    ext p
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    rw [show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (idealPostState ψ').ofLp p =
        (tripleOp1 ((2⁻¹ : ℂ) • (1 + idealPiV J₁)) *ᵥ S₁.state.ofLp) p from congrFun hid p]
    rw [← Pi.add_apply, ← add_mulVec,
      show (PiV * tripleOp2 P0id - T0) + (PiV * tripleOp2 P1id - T1) =
        PiV * (tripleOp2 P0id + tripleOp2 P1id) - (T0 + T1) by rw [Matrix.mul_add]; abel,
      hP01, Matrix.mul_one, hT01, sub_mulVec, hrab]
    rw [pvBitUProj0_eq_half_one_add]
    simp only [tripleOp1_smul, tripleOp1_add, tripleOp1_one,
      smul_mulVec, add_mulVec, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, PiV]
    simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [hhalf, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hadd := norm_add_le
    (WithLp.toLp 2 ((PiV * tripleOp2 P0id - T0) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)
    (WithLp.toLp 2 ((PiV * tripleOp2 P1id - T1) *ᵥ S₁.state.ofLp))
  linarith

/-- Auxiliary Part `(c)` pre-projection bound on `S₁.state`. -/
private theorem part_c_z1_on_state {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)}
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hst : S₁.state = twoGHZTargetState ψ')
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    {ε₁ η : ℝ}
    (hwin_c : 1 - ε₁ ≤ game3EMB_c.winProb S₁)
    (hZA₂ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 - (pauliIZ ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η) :
    ‖(WithLp.toLp 2 (tripleOp1 (msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1 -
        (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Real.sqrt (4 * ε₁) + η := by
  let Z1V := msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1
  let ZA2 := msObs (S₁.meas₂ (false, .r2)) .r2 0
  have hZ1V_bin : IsBinaryObs Z1V :=
    isBinaryObs_msObs _ (isProjective_pvMarginalPOVM _ (hP1 _)) .r2 1
  have hZA2_bin : IsBinaryObs ZA2 := isBinaryObs_msObs _ (hP2 _) .r2 0
  have hZ1V_sum : Z1V = ∑ p : PVAnswer, (signVal p.2.2 : ℂ) • (S₁.meas₁ (true, .r2)).effect p := by
    dsimp only [Z1V]
    rw [msObs_eq_sum]
    conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (signVal v.2 : ℂ) • ((S₁.meas₁ (true, .r2)).effect (false, v) +
        (S₁.meas₁ (true, .r2)).effect (true, v)) = _
    rw [smul_add]
  have hwin_a1 : 1 - ε₁ ≤ ∑ p, ∑ a, ∑ b,
      if a.1 = p.2.2 then S₁.prob (true, .r2) (false, .r2) (false, .r2) p a b else 0 := by
    rw [ThreePlayerGame.winProb_eq_sum] at hwin_c
    simp only [game3EMB_c_seed, game3EMB_c_query, game3EMB_c_accepts, Fintype.sum_unique,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul] at hwin_c
    refine hwin_c.trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · simp only [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact absurd h1.1 h2
    · exact S₁.prob_nonneg ..
    · exact le_rfl
  have hexp_eq : (∑ p, ∑ a, ∑ b,
        if a.1 = p.2.2 then S₁.prob (true, .r2) (false, .r2) (false, .r2) p a b else 0) =
      (1 + (star S₁.state.ofLp ⬝ᵥ (tripleKron Z1V ZA2 1 *ᵥ S₁.state.ofLp)).re) / 2 := by
    have hsum : (∑ p : PVAnswer, ∑ a : PABAnswer, ∑ b : PABAnswer,
          if a.1 = p.2.2 then tripleKron ((S₁.meas₁ (true, .r2)).effect p)
            ((S₁.meas₂ (false, .r2)).effect a) ((S₁.meas₃ (false, .r2)).effect b)
          else 0) = (2⁻¹ : ℂ) • (1 + tripleKron Z1V ZA2 1) := by
      have h1V : (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) =
          ∑ p, (S₁.meas₁ (true, .r2)).effect p := (S₁.meas₁ (true, .r2)).sum_effect.symm
      have h1A : (1 : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ) =
          ∑ a, (S₁.meas₂ (false, .r2)).effect a := (S₁.meas₂ (false, .r2)).sum_effect.symm
      have h1B : (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) =
          ∑ b, (S₁.meas₃ (false, .r2)).effect b := (S₁.meas₃ (false, .r2)).sum_effect.symm
      have h1tot : (1 : Matrix ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) ×
          ((Bool × Bool) × J₃)) _ ℂ) =
          tripleKron (∑ p, (S₁.meas₁ (true, .r2)).effect p)
            (∑ a, (S₁.meas₂ (false, .r2)).effect a) (∑ b, (S₁.meas₃ (false, .r2)).effect b) := by
        rw [← h1V, ← h1A, ← h1B, tripleKron, one_kronecker_one, one_kronecker_one]
      rw [h1tot, hZ1V_sum]
      dsimp only [ZA2]
      rw [msObs_eq_sum]
      conv_rhs => rw [show (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) =
        ∑ b, (S₁.meas₃ (false, .r2)).effect b from h1B]
      ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, tripleKron, kronecker_apply,
        smul_eq_mul]
      rw [sum_triple_mul, sum_triple_mul]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨u, v₁, v₂⟩ _ => Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ =>
        Finset.sum_congr rfl fun b _ => ?_
      cases v₂ <;> cases a₁ <;> simp [msLineBit_zero, signVal] <;> ring
    have hval := congrArg (fun X => (star S₁.state.ofLp ⬝ᵥ (X *ᵥ S₁.state.ofLp)).re) hsum
    have hlhs : (star S₁.state.ofLp ⬝ᵥ ((∑ p, ∑ a, ∑ b,
        if a.1 = p.2.2 then tripleKron ((S₁.meas₁ (true, .r2)).effect p)
          ((S₁.meas₂ (false, .r2)).effect a) ((S₁.meas₃ (false, .r2)).effect b) else 0) *ᵥ
        S₁.state.ofLp)).re =
        ∑ p, ∑ a, ∑ b, if a.1 = p.2.2 then
          S₁.prob (true, .r2) (false, .r2) (false, .r2) p a b else 0 := by
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact (S₁.prob_eq ..).symm
      · simp
    rw [hlhs] at hval
    rw [hval]
    have hn := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq S₁.state)
    simp only [S₁.norm_state, one_pow, Complex.ofReal_one, Complex.one_re] at hn
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, smul_mulVec, add_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hn]
    ring
  have hZ1_ZA2 : ‖(WithLp.toLp 2 ((tripleOp1 Z1V - tripleOp2 ZA2) *ᵥ S₁.state.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt (4 * ε₁) := by
    have hbin : IsBinaryObs (tripleKron Z1V ZA2
        (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ)) :=
      (hZ1V_bin.kronecker hZA2_bin).kronecker isBinaryObs_one
    have hre : 1 - 2 * ε₁ ≤ (star S₁.state.ofLp ⬝ᵥ (tripleKron Z1V ZA2 1 *ᵥ S₁.state.ofLp)).re := by
      linarith
    have hnorm := norm_sub_one_le_of_re_ge S₁.state S₁.norm_state hbin hre
    rw [AlgState.norm_vector] at hnorm
    have hZA2_3 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
        ZA2) := (isBinaryObs_one.kronecker hZA2_bin).kronecker isBinaryObs_one
    have heq : (WithLp.toLp 2 ((tripleOp1 Z1V - tripleOp2 ZA2) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp2 ZA2 *ᵥ ((tripleKron Z1V ZA2 1 - 1) *ᵥ S₁.state.ofLp)) := by
      ext p
      rw [mulVec_mulVec]
      have hm : tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃) ZA2 *
          (tripleKron Z1V ZA2 1 - 1) = tripleOp1 Z1V - tripleOp2 ZA2 := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        simp only [tripleOp1_eq_tripleKron, tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.one_mul, Matrix.mul_one, hZA2_bin.2]
      rw [hm]
    rw [heq, norm_bin_mulVec_eq hZA2_3
      (WithLp.toLp 2 ((tripleKron Z1V ZA2 1 - 1) *ᵥ S₁.state.ofLp))]
    simpa only [show (2 : ℝ) * (2 * ε₁) = 4 * ε₁ by ring] using hnorm
  have hvec : (WithLp.toLp 2 (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ
      S₁.state.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 ((tripleOp1 Z1V - tripleOp2 ZA2) *ᵥ S₁.state.ofLp) +
      WithLp.toLp 2 (tripleOp2 (ZA2 - (pauliIZ ⊗ₖ 1)) *ᵥ S₁.state.ofLp) := by
    ext p
    simp only [WithLp.ofLp_add, Pi.add_apply]
    change (tripleOp1 (Z1V - (pauliIZ ⊗ₖ 1)) *ᵥ S₁.state.ofLp) p = _
    have hst_iz : (tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ S₁.state.ofLp) p =
        (tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) *ᵥ S₁.state.ofLp) p := by
      rw [hst]; exact congrFun (pauliIZ_stabilizes_twoGHZTargetState ψ') p
    rw [tripleOp1_sub, tripleOp2_sub, sub_mulVec, sub_mulVec, sub_mulVec, Pi.sub_apply,
      Pi.sub_apply, Pi.sub_apply, hst_iz]
    ring
  rw [hvec]
  exact (norm_add_le _ _).trans (add_le_add hZ1_ZA2 hZA₂)

/-- Part (c) soundness (`eq:r-2`): for any projective strategy on `|GHZ⟩⊗² ⊗ |ψ'⟩` winning Part (c)
with probability `≥ 1 - ε₁`, `P_V`'s `v₂` observable on `(1, r₂)` acts within
`2 √2 · δ_b + √2 · (√(4 ε₁) + η)` of `σ_{z,V₂}` on `|ψ''_ideal⟩`. -/
theorem part_c_z1_bound {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)}
    (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃))
    (hst : S₁.state = twoGHZTargetState ψ')
    (hP1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective)
    {ε₁ η δ_b : ℝ}
    (hwin_c : 1 - ε₁ ≤ game3EMB_c.winProb S₁)
    (hZA₂ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 - (pauliIZ ⊗ₖ 1)) *ᵥ
        S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ η)
    (hb : ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, .r2))) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤ δ_b) :
    ‖(WithLp.toLp 2 (tripleOp1 (msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1 -
        (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ (idealPostState ψ').ofLp) :
      EuclideanSpace ℂ _)‖ ≤
      2 * Real.sqrt 2 * δ_b + Real.sqrt 2 * (Real.sqrt (4 * ε₁) + η) := by
  let Z1V := msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1
  let P0V := tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
    (pvBitUProj0 (S₁.meas₁ (true, .r2)))
  have hZ1V_bin : IsBinaryObs Z1V :=
    isBinaryObs_msObs _ (isProjective_pvMarginalPOVM _ (hP1 _)) .r2 1
  have hZ1_on_st : ‖(WithLp.toLp 2 (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ
      S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ Real.sqrt (4 * ε₁) + η :=
    part_c_z1_on_state S₁ hst hP1 hP2 hwin_c hZA₂
  -- Project onto u = 0 using P0V and rescale by √2
  let ψ'' := idealPostState ψ'
  let v0 : EuclideanSpace ℂ
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
    ((Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (P0V *ᵥ S₁.state.ofLp)
  have hv0_close : ‖v0 - ψ''‖ ≤ Real.sqrt 2 * δ_b := by
    have hsc : v0 - ψ'' = ((Real.sqrt 2 : ℝ) : ℂ) •
        (WithLp.toLp 2 (P0V *ᵥ S₁.state.ofLp) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ'') := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one, one_smul]
    rw [hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)
  have hZ1_bin3 : IsBinaryObs (tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
      Z1V) := (hZ1V_bin.kronecker isBinaryObs_one).kronecker isBinaryObs_one
  have hIZ2_bin3 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
      (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) :=
    (isBinaryObs_one.kronecker
      ((isBinaryObs_one.kronecker isBinaryObs_sigmaZ).kronecker isBinaryObs_one)).kronecker
      isBinaryObs_one
  have hP0V_h : P0V.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [P0V]
    rw [conjTranspose_tripleOp1, (pvBitUProj0_isHermitian _).eq]
  have hP0V_2 : P0V * P0V = P0V := by
    dsimp only [P0V]; rw [tripleOp1_mul, pvBitUProj0_mul_self _ (hP1 _)]
  have hsplit : (WithLp.toLp 2 (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ ψ''.ofLp) :
      EuclideanSpace ℂ _) =
      WithLp.toLp 2 (tripleOp1 Z1V *ᵥ (ψ'' - v0).ofLp) +
      ((Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (P0V *ᵥ
        (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp)) +
      WithLp.toLp 2 (tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (v0 - ψ'').ofLp) := by
    have hcomm_Z : P0V * tripleOp1 Z1V = tripleOp1 Z1V * P0V := by
      dsimp only [P0V]
      rw [tripleOp1_mul, tripleOp1_mul, (commute_pvBitUProj0_msObs _ (hP1 _) .r2 1).eq]
    have hcomm_IZ2 : P0V * tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) =
        tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * P0V :=
      (commute_tripleOp1_tripleOp2 _ _).eq
    have hdiff_op : tripleOp1 (ι₂ := (Bool × Bool) × J₂) (ι₃ := (Bool × Bool) × J₃)
        (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) =
        tripleOp1 Z1V - tripleOp1 (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) :=
      tripleOp1_sub _ _
    have h1_vec : tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ ψ''.ofLp =
        tripleOp1 Z1V *ᵥ ψ''.ofLp - tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ ψ''.ofLp := by
      rw [hdiff_op, sub_mulVec, pauliIZ_stabilizes_idealPostState ψ']
    have h2_vec : P0V *ᵥ (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp) =
        tripleOp1 Z1V *ᵥ (P0V *ᵥ S₁.state.ofLp) -
        tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (P0V *ᵥ S₁.state.ofLp) := by
      rw [hdiff_op, sub_mulVec, hst, ← pauliIZ_stabilizes_twoGHZTargetState ψ', ← hst,
        mulVec_sub, mulVec_mulVec, mulVec_mulVec, hcomm_Z, hcomm_IZ2, ← mulVec_mulVec,
        ← mulVec_mulVec]
    ext p
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (tripleOp1 (Z1V - (pauliIZ ⊗ₖ 1)) *ᵥ ψ''.ofLp) p = _
    rw [h1_vec, h2_vec]
    simp only [v0, WithLp.ofLp_sub, WithLp.ofLp_smul, mulVec_sub, mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  have ht1 : ‖(WithLp.toLp 2 (tripleOp1 Z1V *ᵥ (ψ'' - v0).ofLp) : EuclideanSpace ℂ _)‖ ≤
      Real.sqrt 2 * δ_b := by
    rw [norm_bin_mulVec_eq hZ1_bin3 (ψ'' - v0), norm_sub_rev]
    exact hv0_close
  have ht2 : ‖((Real.sqrt 2 : ℝ) : ℂ) • (WithLp.toLp 2 (P0V *ᵥ
      (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp)) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt 2 * (Real.sqrt (4 * ε₁) + η) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have hpr := norm_proj_mulVec_le hP0V_h hP0V_2
      (WithLp.toLp 2 (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp))
    exact mul_le_mul_of_nonneg_left (hpr.trans hZ1_on_st) (Real.sqrt_nonneg 2)
  have ht3 : ‖(WithLp.toLp 2 (tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (v0 - ψ'').ofLp) :
      EuclideanSpace ℂ _)‖ ≤ Real.sqrt 2 * δ_b := by
    rw [norm_bin_mulVec_eq hIZ2_bin3 (v0 - ψ'')]
    exact hv0_close
  have ha1 := norm_add_le
    (WithLp.toLp 2 (tripleOp1 Z1V *ᵥ (ψ'' - v0).ofLp) +
      ((Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (P0V *ᵥ
        (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp)) :
      EuclideanSpace ℂ _)
    (WithLp.toLp 2 (tripleOp2 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) *ᵥ (v0 - ψ'').ofLp))
  have ha2 := norm_add_le
    (WithLp.toLp 2 (tripleOp1 Z1V *ᵥ (ψ'' - v0).ofLp) : EuclideanSpace ℂ _)
    (((Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (P0V *ᵥ
      (tripleOp1 (Z1V - (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ S₁.state.ofLp)))
  linarith

end Papers.arxiv_1802_04926
