module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Rudi, Leonard Wossnig, Carlo
   Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini, "Approximating Hamiltonian
   dynamics with the Nyström method", arXiv:1804.02484, https://arxiv.org/abs/1804.02484, DOI:
   https://doi.org/10.22331/q-2020-02-20-234. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_1804_02484.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_1804_02484.MatrixBernstein
import Papers.arxiv_1804_02484.PsdAnalytic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Section 4 & Section 6: Lemma 3, Theorem 1 (`thm:main_psd`), and Theorem 3

This module formalizes the probabilistic Nyström analysis and main theorems of Section 4
(`sec:PSD`) and Section 6 (`sec:applications`) of `arXiv:1804.02484` completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Lemma 3** (`main.tex:564-603`): concrete `2 × 2` counterexample
  (`lemma3_literal_counterexample`) showing the unscaled lower bound `405 Tr(H)` fails when
  `Tr(H) < 1/405`, together with the sharp scale-invariant repair
  (`lemma_nystrom_probabilistic_bound_repaired`, `M ≥ 36 log(18/δ)`) and the literal statement
  whenever `1 ≤ Tr(H)` (`lemma_nystrom_probabilistic_bound_of_one_le_trace`).
* **Theorem 1** (`theorem_main_psd`, `main.tex:475-487`), proved **literally as stated** with no
  extra hypotheses on `H`, `ε`, `δ`, `t`, `K`, `M`.
* **Theorem 3** (`theorem_sample_based_hamiltonian_simulation`, `main.tex:839-850`) on
  `Cslib.Quantum.IsDensityMatrix ρ` plus explicit PSD time and memory complexity bounds.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

/-! ### Lemma 3: Counterexample to unscaled literal bound + sharp scale-invariant repair -/

section LemmaThree

/-- **Counterexample to the literal unscaled hypothesis of Lemma 3 (`main.tex:564-573`)**:
Take `n = 1` (`2 × 2` matrix), `H = (1/10000) • 1` (`Tr(H) = 1/5000`), `S = (1/100) • 1`,
`δ = 49/100 ∈ (0, 1]`, and `M = 1`. Then `M ≥ max(405 Tr(H), 67 Tr(H) log(Tr(H)/(2δ)))` and
`τ = (9 Tr(H) / M) log(M / (2δ)) > 0`, yet for **every** sample `s : Fin 1 → QubitIdx 1`,
`nystromBeta > 1/2`, so the probability of `nystromBeta ≤ 1/2` is `0 < 1 - δ`. -/
theorem lemma3_literal_counterexample :
    ∃ (H S : Matrix (QubitIdx 1) (QubitIdx 1) ℂ) (hH : H.PosSemidef)
      (hTr : 0 < H.trace.re) (δ : ℝ) (M : ℕ),
      H = S * Sᴴ ∧ 0 < δ ∧ δ ≤ 1 ∧
      max (405 * H.trace.re) (67 * H.trace.re * Real.log (H.trace.re / (2 * δ))) ≤ (M : ℝ) ∧
      let τ := (9 * H.trace.re / (M : ℝ)) * Real.log ((M : ℝ) / (2 * δ))
      0 < τ ∧
      ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure
        {s | nystromBeta hH S s τ ≤ 1 / 2}).toReal < 1 - δ := by
  let a : ℝ := 1 / 10000
  let H : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := (a : ℂ) • (1 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ)
  let S : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := ((1 / 100 : ℝ) : ℂ) • 1
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hH : H.PosSemidef := by
    simpa [H, Complex.real_smul] using
      (Matrix.PosDef.one (n := QubitIdx 1) (R := ℂ)).posSemidef.smul ha.le
  have hHS : H = S * Sᴴ := by
    ext i j
    simp only [H, S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, a]
    split_ifs <;> norm_num
  have hTr_eq : H.trace.re = 1 / 5000 := by
    simp only [H, Matrix.trace_smul, Matrix.trace_one, card_qubitIdx, smul_eq_mul, a]
    norm_num
  have hTr : 0 < H.trace.re := by rw [hTr_eq]; norm_num
  let δ : ℝ := 49 / 100
  refine ⟨H, S, hH, hTr, δ, 1, hHS, by norm_num [δ], by norm_num [δ], ?_, ?_, ?_⟩
  · rw [hTr_eq, max_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hlog_neg : Real.log ((1 / 5000 : ℝ) / (2 * δ)) ≤ 0 :=
      Real.log_nonpos (by norm_num [δ]) (by norm_num [δ])
    nlinarith
  · rw [hTr_eq]
    have hgt : (1 : ℝ) < (1 : ℝ) / (2 * δ) := by norm_num [δ]
    have hlog_pos : 0 < Real.log ((1 : ℝ) / (2 * δ)) := Real.log_pos hgt
    positivity
  · set τ := (9 * H.trace.re / ((1 : ℕ) : ℝ)) * Real.log (((1 : ℕ) : ℝ) / (2 * δ))
    have hτ_lt_a : τ < a := by
      have hlog_le : Real.log ((1 : ℝ) / (2 * δ)) ≤ (1 : ℝ) / (2 * δ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num [δ])
      simp only [τ, hTr_eq, Nat.cast_one, div_one]
      have hval : (1 : ℝ) / (2 * δ) - 1 = 1 / 49 := by norm_num [δ]
      rw [hval] at hlog_le
      have : 9 * (1 / 5000 : ℝ) * Real.log (1 / (2 * δ)) ≤ 9 * (1 / 5000) * (1 / 49) :=
        mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      linarith [show (9 : ℝ) * (1 / 5000) * (1 / 49) < a by norm_num [a]]
    have hτ_pos : 0 < τ := by
      simp only [τ, hTr_eq, Nat.cast_one, div_one]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num [δ]))
    have hemp : {s : Fin 1 → QubitIdx 1 | nystromBeta hH S s τ ≤ 1 / 2} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      let q₁ : QubitIdx 1 := fun i => !(s 0 i)
      have hq₁_ne : q₁ ≠ s 0 := by
        intro heq
        have h0 := congrFun heq 0
        simp only [q₁] at h0
        cases h : s 0 0 <;> simp [h] at h0
      let e : QubitIdx 1 → ℂ := Pi.single q₁ 1
      have hCe : psdFactorC S *ᵥ e = (a : ℂ) • e := by
        have hC : psdFactorC S = H := by
          rw [psdFactorC_eq, hHS]
          ext i j
          simp [S, Matrix.conjTranspose_smul]
        rw [hC]
        simp [H, Matrix.smul_mulVec]
      have hVe : selectionMatrix s *ᵥ (S *ᵥ e) = 0 := by
        have hSe : S *ᵥ e = ((1 / 100 : ℝ) : ℂ) • e := by
          simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hSe]
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp only [Matrix.mulVec, dotProduct, selectionMatrix_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, e, Pi.single_apply]
        rw [Finset.sum_eq_single q₁]
        · simp [hq₁_ne]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hCtilde_e : psdEmpiricalC H S s *ᵥ e = 0 := by
        rw [psdEmpiricalC_eq]
        simp only [← Matrix.mulVec_mulVec, hVe, Matrix.mulVec_zero]
      by_contra hle
      push Not at hle
      rw [nystromBeta_eq] at hle
      have hloew := (maxEig_le_iff_loewner (nystromDeviation_isHermitian hH S s τ)).mp hle
      let D := psdFactorC S + (τ : ℂ) • (1 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ)
      have hD : D.PosDef := psdFactorC_add_tau_posDef S hτ_pos
      let sqrtD := CFC.sqrt D
      have hsqrtD_psd : sqrtD.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
      have hsqrtD_unit : IsUnit sqrtD.det := Matrix.PosDef.isUnit_det_sqrt hD
      have hconj := hloew.conjTranspose_mul_mul_same sqrtD
      have hEq : sqrtDᴴ * ((1 / 2 : ℝ) • (1 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ) -
          nystromDeviation H S s τ) * sqrtD =
          (1 / 2 : ℝ) • D - (psdFactorC S - psdEmpiricalC H S s) := by
        rw [hsqrtD_psd.isHermitian.eq, nystromDeviation_eq]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
        congr 1
        calc
          sqrtD * (sqrtD⁻¹ * (psdFactorC S - psdEmpiricalC H S s) * sqrtD⁻¹) * sqrtD
              = (sqrtD * sqrtD⁻¹) * (psdFactorC S - psdEmpiricalC H S s) * (sqrtD⁻¹ * sqrtD) := by
                simp only [Matrix.mul_assoc]
          _ = psdFactorC S - psdEmpiricalC H S s := by
                rw [Matrix.mul_nonsing_inv sqrtD hsqrtD_unit,
                  Matrix.nonsing_inv_mul sqrtD hsqrtD_unit, Matrix.one_mul, Matrix.mul_one]
      rw [hEq] at hconj
      have hquad := (Complex.nonneg_iff.mp (hconj.dotProduct_mulVec_nonneg e)).1
      have heval : (((1 / 2 : ℝ) • D - (psdFactorC S - psdEmpiricalC H S s)) *ᵥ e) =
          ((((a + τ) / 2 - a : ℝ) : ℂ)) • e := by
        simp only [D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          hCe, hCtilde_e, sub_zero]
        ext i
        simp [Complex.real_smul]
        ring
      rw [heval, dotProduct_smul, smul_eq_mul] at hquad
      have hee : star e ⬝ᵥ e = 1 := by
        simp only [e, dotProduct, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hee, mul_one, Complex.ofReal_re] at hquad
      have hneg : (a + τ) / 2 - a < 0 := by
        rw [sub_lt_zero, div_lt_iff₀ (by norm_num), mul_two, add_comm]
        exact add_lt_add_left hτ_lt_a a
      exact not_le_of_gt hneg hquad
    have h0 : (iidSamplePMF 1 (psdDiagSamplePMF H hH hTr)).toOuterMeasure ∅ = 0 :=
      MeasureTheory.OuterMeasure.empty _
    rw [hemp, h0, ENNReal.toReal_zero]
    norm_num [δ]

/-- **Repaired Lemma 3 (`lemma:nystrom-probabilistic-bound`, `main.tex:564-603`)**:
Scale-invariant version: for any PSD `H = S * Sᴴ` with `0 < Tr(H)`, `δ ∈ (0, 1]`, and any
`M : ℕ` with `36 * log(18 / δ) ≤ M`, setting `τ = (9 Tr(H) / M) log(M / (2 δ))`, we have
`0 < τ` and `P(β(τ) ≤ 1/2) ≥ 1 - δ`. -/
theorem lemma_nystrom_probabilistic_bound_repaired {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : ℕ} {H S : Matrix ι ι ℂ} (hH : H.PosSemidef) (hHS : H = S * Sᴴ)
    (hTr : 0 < H.trace.re) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : 36 * Real.log (18 / δ) ≤ (M : ℝ)) :
    let τ := (9 * H.trace.re / (M : ℝ)) * Real.log ((M : ℝ) / (2 * δ))
    0 < τ ∧
      1 - δ ≤ ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure
        {s | nystromBeta hH S s τ ≤ 1 / 2}).toReal := by
  have h18 : (18 : ℝ) ≤ 18 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog18_gt_2 : (2 : ℝ) < Real.log (18 / δ) := by
    have he2 : Real.exp 2 < 18 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 3 * 3 := mul_lt_mul he (le_of_lt he) (Real.exp_pos 1) (by norm_num)
        _ < 18 := by norm_num
    calc
      (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 18 := Real.log_lt_log (Real.exp_pos 2) he2
      _ ≤ Real.log (18 / δ) := Real.log_le_log (by norm_num) h18
  have hM_gt_72 : (72 : ℝ) < (M : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let A : ℝ := Real.log ((M : ℝ) / (2 * δ))
  have hA_gt_3 : (3 : ℝ) < A := by
    have h36 : (36 : ℝ) < (M : ℝ) / (2 * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have he3 : Real.exp 3 < 36 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        _ < 3 * 3 * 3 := by
          have h2 : Real.exp 1 * Real.exp 1 < 3 * 3 :=
            mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
          exact mul_lt_mul h2 he.le (Real.exp_pos 1) (by norm_num)
        _ < 36 := by norm_num
    calc
      (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log 36 := Real.log_lt_log (Real.exp_pos 3) he3
      _ < Real.log ((M : ℝ) / (2 * δ)) := Real.log_lt_log (by norm_num) h36
  have hA_pos : 0 < A := by linarith
  have h18A_le_M : 18 * A ≤ (M : ℝ) := by
    have hsplit : A = Real.log ((M : ℝ) / 36) + Real.log (18 / δ) := by
      simp only [A]
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hδ0.ne']; ring
    have hlog1 : Real.log ((M : ℝ) / 36) ≤ (M : ℝ) / 36 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  set τ : ℝ := (9 * H.trace.re / (M : ℝ)) * A
  have hτ_pos : 0 < τ := by positivity
  refine ⟨hτ_pos, ?_⟩
  let p := psdDiagSamplePMF H hH hTr
  let C := psdFactorC S
  let D := C + (τ : ℂ) • (1 : Matrix ι ι ℂ)
  have hD : D.PosDef := psdFactorC_add_tau_posDef S hτ_pos
  let R : Matrix ι ι ℂ := (CFC.sqrt D)⁻¹
  have hsqrtD_psd : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hR_herm : R.IsHermitian := hsqrtD_psd.isHermitian.inv
  have hsqrtD_unit : IsUnit (CFC.sqrt D).det := Matrix.PosDef.isUnit_det_sqrt hD
  let sqMat : ι → Matrix ι ι ℂ := fun q =>
    Matrix.vecMulVec (fun i => Sᴴ i q) (fun i => star (Sᴴ i q))
  have hsqMat_eq : ∀ q : ι, sqMat q =
      (Matrix.of fun i (_ : Unit) => Sᴴ i q) * (Matrix.of fun i (_ : Unit) => Sᴴ i q)ᴴ := by
    intro q; ext i j
    simp [sqMat, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsqMat_psd : ∀ q : ι, (sqMat q).PosSemidef := fun q => by
    rw [hsqMat_eq q]
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (Matrix.of fun i (_ : Unit) => Sᴴ i q)ᴴ
  have hsqMat_norm : ∀ q : ι, (sqMat q).trace.re = (H q q).re := by
    intro q
    have hqq : H q q = ∑ i : ι, S q i * star (S q i) := by
      rw [hHS]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have htr : (sqMat q).trace = H q q := by
      rw [hqq]
      simp only [sqMat, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_star, mul_comm]
    rw [htr]
  have hsum_sqMat : ∑ q : ι, sqMat q = C := by
    ext i j
    simp only [C, psdFactorC_eq, Matrix.sum_apply, sqMat, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_star]
  have hsqMat_zero_of_diag_zero : ∀ q : ι, (H q q).re = 0 → sqMat q = 0 := fun q hq =>
    eq_zero_of_posSemidef_trace_re_eq_zero (hsqMat_psd q) ((hsqMat_norm q).trans hq)
  let Z : ι → Matrix ι ι ℂ := fun q =>
    ((H.trace.re / (H q q).re : ℝ) : ℂ) • sqMat q
  let X1 : ι → Matrix ι ι ℂ := fun q =>
    ((1 / (M : ℝ) : ℝ) : ℂ) • (R * (C - Z q) * R)
  have hX1_herm : ∀ q : ι, (X1 q).IsHermitian := fun q => by
    have hZ_herm : (Z q).IsHermitian := by
      have : Z q = (H.trace.re / (H q q).re) • sqMat q := by
        ext i j; simp [Z, Complex.real_smul]
      rw [this]
      exact isHermitian_smul_real (hsqMat_psd q).isHermitian _
    have hdiff : (C - Z q).IsHermitian := (psdFactorC_posSemidef S).isHermitian.sub hZ_herm
    have hRCR : (R * (C - Z q) * R).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hR_herm.eq, hdiff.eq, Matrix.mul_assoc]
    have : X1 q = (1 / (M : ℝ)) • (R * (C - Z q) * R) := by
      ext i j; simp [X1, Complex.real_smul]
    rw [this]
    exact isHermitian_smul_real hRCR _
  have hsum_X1 : ∀ s : Fin M → ι,
      ∑ j : Fin M, X1 (s j) = nystromDeviation H S s τ := by
    intro s
    have hemp_eq : psdEmpiricalC H S s =
        ∑ j : Fin M, ((1 / (M : ℝ) : ℝ) : ℂ) • Z (s j) := by
      ext i k
      simp only [psdEmpiricalC_eq, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Z, sqMat,
        Matrix.vecMulVec_apply, selectionMatrix_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, Matrix.of_apply, apply_ite star, star_one, star_zero, smul_eq_mul,
        star_star]
      calc
        ∑ x : ι, (∑ y : Fin M, (∑ z : Fin M, (∑ w : ι,
            star (S w i) * (if w = s z then 1 else 0)) *
            (if z = y then ↑(H.trace.re / (↑M * (H (s z) (s z)).re)) else 0)) *
            (if x = s y then 1 else 0)) * S x k
            = ∑ y : Fin M, star (S (s y) i) *
                ↑(H.trace.re / (↑M * (H (s y) (s y)).re)) * S (s y) k := by
              have hinner : ∀ x : ι,
                  (∑ y : Fin M, (∑ z : Fin M, (∑ w : ι,
                    star (S w i) * (if w = s z then 1 else 0)) *
                    (if z = y then ↑(H.trace.re / (↑M * (H (s z) (s z)).re)) else 0)) *
                    (if x = s y then 1 else 0)) * S x k =
                  ∑ y : Fin M, (star (S (s y) i) *
                    ↑(H.trace.re / (↑M * (H (s y) (s y)).re)) * S (s y) k) *
                    (if x = s y then 1 else 0) := by
                intro x
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                have hz : ∑ z : Fin M, (∑ w : ι, star (S w i) * (if w = s z then 1 else 0)) *
                    (if z = y then ↑(H.trace.re / (↑M * (H (s z) (s z)).re)) else 0) =
                    star (S (s y) i) * ↑(H.trace.re / (↑M * (H (s y) (s y)).re)) := by
                  rw [Finset.sum_eq_single y]
                  · simp only [↓reduceIte]
                    congr 1
                    rw [Finset.sum_eq_single (s y)]
                    · simp
                    · intro w _ hw; simp [hw]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro z _ hz; simp [hz]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hz]
                split_ifs with hx
                · subst hx; ring
                · simp
              simp only [hinner]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single (s y)]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ j : Fin M, ((1 / (M : ℝ) : ℝ) : ℂ) *
              (((H.trace.re / (H (s j) (s j)).re : ℝ) : ℂ) *
                (star (S (s j) i) * S (s j) k)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hdiv : (H.trace.re / ((M : ℝ) * (H (s j) (s j)).re) : ℝ) =
                  (1 / (M : ℝ)) * (H.trace.re / (H (s j) (s j)).re) := by
                ring
              rw [hdiv, Complex.ofReal_mul]
              ring
    rw [nystromDeviation_eq]
    change ∑ j : Fin M, ((1 / (M : ℝ) : ℝ) : ℂ) • (R * (C - Z (s j)) * R) =
      R * (C - psdEmpiricalC H S s) * R
    rw [hemp_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      ext i k
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hM_pos.ne')
      simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hE_Z : ∑ q : ι, (p q).toReal • Z q = C := by
    rw [← hsum_sqMat]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [psdDiagSamplePMF_apply_toReal]
    by_cases hq : (H q q).re = 0
    · rw [hq, zero_div, zero_smul, hsqMat_zero_of_diag_zero q hq]
    · ext i j
      simp only [Z, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      have h1 : (H q q).re / H.trace.re * (H.trace.re / (H q q).re) = 1 := by
        field_simp [hTr.ne', hq]
      rw [← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]
  have hmean : ∑ q : ι, (p q).toReal • X1 q = 0 := by
    have h2 : ∑ q : ι, (p q).toReal • X1 q =
        ((1 / (M : ℝ) : ℝ) : ℂ) • (R * ((∑ q : ι, (p q).toReal • C) -
          (∑ q : ι, (p q).toReal • Z q)) * R) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ext i j
      simp only [X1, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
        Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h2, ← Finset.sum_smul, sum_pmf_toReal, one_smul, hE_Z, sub_self, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero]
  have hRCR_psd : (R * C * R).PosSemidef := by
    have := (psdFactorC_posSemidef S).conjTranspose_mul_mul_same R
    simpa [hR_herm.eq] using this
  have hRCR_le_one : R * C * R ≤ (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff]
    have h1 : (1 : Matrix ι ι ℂ) - R * C * R = R * ((τ : ℂ) • (1 : Matrix ι ι ℂ)) * R := by
      have hD_id : R * D * R = 1 := by
        calc
          R * D * R = (R * CFC.sqrt D) * (CFC.sqrt D * R) := by
            conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
            simp only [Matrix.mul_assoc]
          _ = 1 := by
            simp only [R, Matrix.nonsing_inv_mul _ hsqrtD_unit,
              Matrix.mul_nonsing_inv _ hsqrtD_unit, Matrix.one_mul]
      calc
        (1 : Matrix ι ι ℂ) - R * C * R = R * D * R - R * C * R := by rw [hD_id]
        _ = R * (D - C) * R := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = R * ((τ : ℂ) • (1 : Matrix ι ι ℂ)) * R := by simp [D]
    rw [h1]
    have hτ1 : ((τ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      simpa [Complex.real_smul] using
        (Matrix.PosDef.one (n := ι) (R := ℂ)).posSemidef.smul hτ_pos.le
    simpa [hR_herm.eq] using hτ1.conjTranspose_mul_mul_same R
  have hbound : ∀ q ∈ p.support, maxEig (hX1_herm q) ≤ 1 / (M : ℝ) := by
    intro q _
    rw [maxEig_le_iff_loewner]
    have hZ_psd : (Z q).PosSemidef := by
      have hnn : 0 ≤ H.trace.re / (H q q).re :=
        div_nonneg hTr.le (posSemidef_diag_re_nonneg hH q)
      have : Z q = (H.trace.re / (H q q).re) • sqMat q := by
        ext i j; simp [Z, Complex.real_smul]
      rw [this]
      exact (hsqMat_psd q).smul hnn
    have hRZR : (R * Z q * R).PosSemidef := by
      simpa [hR_herm.eq] using hZ_psd.conjTranspose_mul_mul_same R
    have hsub : (1 / (M : ℝ)) • (1 : Matrix ι ι ℂ) - X1 q =
        (1 / (M : ℝ)) • (((1 : Matrix ι ι ℂ) - R * C * R) + R * Z q * R) := by
      have hX1_r : X1 q = (1 / (M : ℝ)) • (R * (C - Z q) * R) := by
        ext i j; simp [X1, Complex.real_smul]
      rw [hX1_r, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_add, smul_sub]
      abel
    rw [hsub]
    exact ((Matrix.le_iff.mp hRCR_le_one).add hRZR).smul (by positivity)
  let W : Matrix ι ι ℂ := (H.trace.re / ((M : ℝ) * τ)) • (R * C * R)
  have hW_psd : W.PosSemidef := hRCR_psd.smul (by positivity)
  have hR2_le : R * R ≤ (τ⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
    have hD_id : R * D * R = 1 := by
      calc
        R * D * R = (R * CFC.sqrt D) * (CFC.sqrt D * R) := by
          conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
          simp only [Matrix.mul_assoc]
        _ = 1 := by
          simp only [R, Matrix.nonsing_inv_mul _ hsqrtD_unit, Matrix.mul_nonsing_inv _ hsqrtD_unit,
            Matrix.one_mul]
    rw [Matrix.le_iff]
    have hsub : (τ⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - R * R = τ⁻¹ • (R * C * R) := by
      have h1 : (τ⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - R * R =
          τ⁻¹ • (R * D * R - (τ : ℝ) • (R * R)) := by
        rw [hD_id, smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      rw [h1]
      congr 1
      simp only [D, Matrix.mul_add, Matrix.add_mul]
      have hsm : R * ((τ : ℂ) • (1 : Matrix ι ι ℂ)) * R = (τ : ℝ) • (R * R) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      abel
    rw [hsub]
    exact hRCR_psd.smul (inv_nonneg.mpr hτ_pos.le)
  have hRZR_sq : ∀ q ∈ p.support,
      (R * Z q * R) * (R * Z q * R) ≤ (H.trace.re / τ) • (R * Z q * R) := by
    intro q hq
    have hq_pos : 0 < (H q q).re := (psdDiagSamplePMF_support_iff H hH hTr q).mp hq
    let u : Matrix ι Unit ℂ := Matrix.of fun i _ => Sᴴ i q
    have hu_sq : sqMat q = u * uᴴ := hsqMat_eq q
    let c := H.trace.re / (H q q).re
    have hc_pos : 0 < c := div_pos hTr hq_pos
    have hZ_eq : Z q = (c : ℂ) • (u * uᴴ) := by simp [Z, c, hu_sq]
    have hquad_le : (uᴴ * (R * R) * u) () () ≤ (((H q q).re / τ : ℝ) : ℂ) := by
      have h1 := (Matrix.le_iff.mp hR2_le).conjTranspose_mul_mul_same u
      have h2 := h1.diag_nonneg (i := ())
      have huu : (uᴴ * u) () () = ((H q q).re : ℂ) := by
        have := hsqMat_norm q
        rw [hu_sq, Matrix.trace_mul_comm] at this
        have him : ((uᴴ * u) () ()).im = 0 :=
          (Complex.nonneg_iff.mp
            ((Matrix.posSemidef_conjTranspose_mul_self u).diag_nonneg (i := ()))).2.symm
        apply Complex.ext
        · simpa [Matrix.trace, Matrix.diag] using this
        · simpa using him
      have hexp : (uᴴ * ((τ⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - R * R) * u) () () =
          (((H q q).re / τ : ℝ) : ℂ) - (uᴴ * (R * R) * u) () () := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.sub_apply, Matrix.smul_apply, huu, Complex.real_smul,
          div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [hexp, sub_nonneg] at h2
      exact h2
    have hα_real : (uᴴ * (R * R) * u) () () = (((uᴴ * (R * R) * u) () ()).re : ℂ) := by
      have hpsd : (uᴴ * (R * R) * u).PosSemidef := by
        have hRR : (R * R).PosSemidef := by
          simpa [hR_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self R
        exact hRR.conjTranspose_mul_mul_same u
      exact posSemidef_diag_eq_ofReal_re hpsd ()
    have hα_le : ((uᴴ * (R * R) * u) () ()).re ≤ (H q q).re / τ := by
      have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hquad_le)).1
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      linarith
    have hmul_eq : (R * Z q * R) * (R * Z q * R) =
        (c * ((uᴴ * (R * R) * u) () ()).re) • (R * Z q * R) := by
      rw [hZ_eq]
      have h1x1 : ∀ (M : Matrix Unit Unit ℂ),
          R * u * M * uᴴ * R = (M () ()) • (R * (u * uᴴ) * R) := by
        intro M
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.univ_unique,
          Finset.sum_singleton, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      calc
        (R * ((c : ℂ) • (u * uᴴ)) * R) * (R * ((c : ℂ) • (u * uᴴ)) * R)
            = ((c : ℂ) * (c : ℂ)) • (R * u * (uᴴ * (R * R) * u) * uᴴ * R) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        _ = ((c : ℂ) * (c : ℂ)) • (((uᴴ * (R * R) * u) () ()) • (R * (u * uᴴ) * R)) := by
              rw [h1x1]
        _ = (c * ((uᴴ * (R * R) * u) () ()).re) • (R * ((c : ℂ) • (u * uᴴ)) * R) := by
              rw [hα_real]
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              ext i j
              simp [Complex.real_smul]
              ring
    rw [hmul_eq, Matrix.le_iff, ← sub_smul]
    have hRZR_psd : (R * Z q * R).PosSemidef := by
      have hZ_psd : (Z q).PosSemidef := by
        rw [hZ_eq]
        have huu_psd : (u * uᴴ).PosSemidef := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            Matrix.posSemidef_conjTranspose_mul_self uᴴ
        have := huu_psd.smul hc_pos.le
        simpa [Complex.real_smul] using this
      simpa [hR_herm.eq] using hZ_psd.conjTranspose_mul_mul_same R
    have hcoeff : 0 ≤ H.trace.re / τ - c * ((uᴴ * (R * R) * u) () ()).re := by
      have hmul : c * ((uᴴ * (R * R) * u) () ()).re ≤ c * ((H q q).re / τ) :=
        mul_le_mul_of_nonneg_left hα_le hc_pos.le
      have hceq : c * ((H q q).re / τ) = H.trace.re / τ := by
        simp only [c]; field_simp [hq_pos.ne']
      linarith
    exact hRZR_psd.smul hcoeff
  have hvar_one : ∑ q : ι, (p q).toReal • (X1 q * X1 q) ≤
      (H.trace.re / ((M : ℝ) ^ 2 * τ)) • (R * C * R) := by
    have hE_RZR : ∑ q : ι, (p q).toReal • (R * Z q * R) = R * C * R := by
      rw [← hE_Z, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hexpand_sq : ∑ q : ι, (p q).toReal • ((R * (C - Z q) * R) * (R * (C - Z q) * R)) =
        (∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * Z q * R))) - (R * C * R) * (R * C * R) := by
      have hterm : ∀ q : ι,
          (R * (C - Z q) * R) * (R * (C - Z q) * R) =
            (R * C * R) * (R * C * R) - (R * C * R) * (R * Z q * R) -
            (R * Z q * R) * (R * C * R) + (R * Z q * R) * (R * Z q * R) := by
        intro q
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel
      simp only [hterm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sum_pmf_toReal, one_smul]
      have h1 : ∑ q : ι, (p q).toReal • ((R * C * R) * (R * Z q * R)) =
          (R * C * R) * (R * C * R) := by
        rw [← hE_RZR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [← Matrix.mul_smul]
      have h2 : ∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * C * R)) =
          (R * C * R) * (R * C * R) := by
        rw [← hE_RZR, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [← Matrix.smul_mul]
      rw [h1, h2]
      abel
    have hX1_sq : ∑ q : ι, (p q).toReal • (X1 q * X1 q) =
        ((1 / (M : ℝ) ^ 2 : ℝ)) •
          ∑ q : ι, (p q).toReal • ((R * (C - Z q) * R) * (R * (C - Z q) * R)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hX1_r : X1 q = (1 / (M : ℝ)) • (R * (C - Z q) * R) := by
        ext i j; simp [X1, Complex.real_smul]
      rw [hX1_r, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hX1_sq, hexpand_sq]
    have hsub_le : (∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * Z q * R))) -
        (R * C * R) * (R * C * R) ≤ (H.trace.re / τ) • (R * C * R) := by
      have h1 : ∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * Z q * R)) ≤
          (H.trace.re / τ) • (R * C * R) := by
        rw [← hE_RZR, Finset.smul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hq : q ∈ p.support
        · rw [smul_comm]
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (hRZR_sq q hq)).smul ENNReal.toReal_nonneg
        · have hp0 : p q = 0 := by simpa [PMF.mem_support_iff] using hq
          simp [hp0]
      have hsq_psd : ((R * C * R) * (R * C * R)).PosSemidef := by
        simpa [hRCR_psd.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self (R * C * R)
      rw [Matrix.le_iff] at h1 ⊢
      have heq : (H.trace.re / τ) • (R * C * R) -
          ((∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * Z q * R))) -
            (R * C * R) * (R * C * R)) =
          ((H.trace.re / τ) • (R * C * R) -
            ∑ q : ι, (p q).toReal • ((R * Z q * R) * (R * Z q * R))) +
          (R * C * R) * (R * C * R) := by abel
      rw [heq]
      exact h1.add hsq_psd
    rw [Matrix.le_iff] at hsub_le ⊢
    have hcoeff : (H.trace.re / ((M : ℝ) ^ 2 * τ)) • (R * C * R) =
        (1 / (M : ℝ) ^ 2) • ((H.trace.re / τ) • (R * C * R)) := by
      rw [smul_smul]; congr 1; ring
    rw [hcoeff, ← smul_sub]
    exact hsub_le.smul (by positivity)
  have hvar : ∑ _j : Fin M, ∑ q : ι, (p q).toReal • (X1 q * X1 q) ≤ W := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsmul : M • (∑ q : ι, (p q).toReal • (X1 q * X1 q)) =
        ((M : ℝ)) • (∑ q : ι, (p q).toReal • (X1 q * X1 q)) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsmul, Matrix.le_iff]
    have hW_eq : W = (M : ℝ) • ((H.trace.re / ((M : ℝ) ^ 2 * τ)) • (R * C * R)) := by
      rw [smul_smul]; simp only [W]; congr 1; field_simp [hM_pos.ne']
    rw [hW_eq, ← smul_sub]
    exact (Matrix.le_iff.mp hvar_one).smul hM_pos.le
  let v : ℝ := H.trace.re / ((M : ℝ) * τ)
  have hv_eq : v = 1 / (9 * A) := by
    simp only [v, τ]
    field_simp [hTr.ne', hM_pos.ne', hA_pos.ne']
  have hv_pos : 0 < v := by rw [hv_eq]; positivity
  have hRCR_norm_le_one : ‖R * C * R‖ ≤ 1 := by
    rw [hRCR_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hRCR_psd.eigenvalues_nonneg i)]
    exact (maxEig_le_iff hRCR_psd.isHermitian).mp
      ((maxEig_le_iff_loewner hRCR_psd.isHermitian).mpr (by
        simpa [one_smul] using Matrix.le_iff.mp hRCR_le_one)) i
  have hWv : ‖W‖ ≤ v := by
    have : W = (v : ℂ) • (R * C * R) := by
      ext i j; simp [W, v, Complex.real_smul]
    rw [this]
    calc
      ‖(v : ℂ) • (R * C * R)‖ ≤ ‖(v : ℂ)‖ * ‖R * C * R‖ := norm_smul_le _ _
      _ = v * ‖R * C * R‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left hRCR_norm_le_one hv_pos.le
      _ = v := mul_one v
  have htr_RCR : (R * C * R).trace.re ≤ H.trace.re / τ := by
    have htr_eq : (R * C * R).trace.re = ((R * R) * C).trace.re := by
      rw [Matrix.trace_mul_cycle]
    rw [htr_eq]
    have hdiff_nn : 0 ≤ (((τ⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - R * R) * C).trace.re := by
      have htr := (Matrix.le_iff.mp hR2_le).trace_mul_nonneg (psdFactorC_posSemidef S)
      exact (Complex.nonneg_iff.mp htr).1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul] at hdiff_nn
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hdiff_nn
    have htrC : C.trace.re = H.trace.re := by
      rw [show C = Sᴴ * S from psdFactorC_eq S, hHS, Matrix.trace_mul_comm]
    rw [htrC, inv_mul_eq_div] at hdiff_nn
    linarith
  have hW_tr_div : W.trace.re / v ≤ (M : ℝ) / (9 * A) := by
    have hWtr : W.trace.re = v * (R * C * R).trace.re := by
      simp only [W, v, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hWtr, mul_div_cancel_left₀ _ hv_pos.ne']
    have hTr_div : H.trace.re / τ = (M : ℝ) / (9 * A) := by
      simp only [τ]; field_simp [hTr.ne', hM_pos.ne', hA_pos.ne']
    rwa [← hTr_div]
  have hu_cond : Real.sqrt v + (1 / (M : ℝ)) / 3 ≤ 1 / 2 := by
    have hsqrt_le : Real.sqrt v ≤ 1 / 5 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [hv_eq]
      have : (25 : ℝ) ≤ 9 * A := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hL_le : (1 / (M : ℝ)) / 3 ≤ 1 / 200 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hbern := intrinsic_matrix_bernstein_upper (fun _ : Fin M => p) (fun _ => X1)
    (fun _ => hX1_herm) (fun _ => hmean) (L := 1 / (M : ℝ)) (by positivity)
    (fun _ => hbound) hW_psd hvar hv_pos hWv hu_cond
  have htail_le_δ : 4 * (W.trace.re / v) *
      Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3)) ≤ δ := by
    have hden_le : v + (1 / (M : ℝ)) * (1 / 2) / 3 ≤ 1 / (8 * A) := by
      rw [hv_eq]
      have hM_inv : 1 / (M : ℝ) ≤ 1 / (18 * A) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h18A_le_M
      have hstep : 1 / (9 * A) + (1 / (M : ℝ)) * (1 / 2) / 3 ≤
          1 / (9 * A) + (1 / (18 * A)) * (1 / 2) / 3 := by linarith
      have hsimp : 1 / (9 * A) + (1 / (18 * A)) * (1 / 2) / 3 = 13 / (108 * A) := by
        field_simp [hA_pos.ne']; ring
      have hcmp : 13 / (108 * A) ≤ 1 / (8 * A) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hexpo_ge : A ≤ ((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hden_le hA_pos.le
      have hrhs : A * (1 / (8 * A)) = (1 / 2 : ℝ) ^ 2 / 2 := by
        field_simp [hA_pos.ne']; norm_num
      linarith
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3)) ≤
        (2 * δ) / (M : ℝ) := by
      have hneg : -((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3) ≤ -A := by
        rw [neg_div]; linarith
      calc
        Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3))
            ≤ Real.exp (-A) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp A)⁻¹ := Real.exp_neg A
        _ = ((M : ℝ) / (2 * δ))⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = (2 * δ) / (M : ℝ) := inv_div _ _
    have hmul1 : 4 * (W.trace.re / v) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) / (v + (1 / (M : ℝ)) * (1 / 2) / 3)) ≤
        4 * ((M : ℝ) / (9 * A)) * ((2 * δ) / (M : ℝ)) := by
      have h1 : 0 ≤ W.trace.re / v := div_nonneg (posSemidef_trace_re_nonneg hW_psd) hv_pos.le
      gcongr
    have hsimp2 : 4 * ((M : ℝ) / (9 * A)) * ((2 * δ) / (M : ℝ)) = (8 / (9 * A)) * δ := by
      field_simp [hM_pos.ne', hA_pos.ne']; ring
    have hfrac_le : 8 / (9 * A) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfinal : (8 / (9 * A)) * δ ≤ δ := by nlinarith
    linarith
  let bad := {s : Fin M → ι |
    1 / 2 ≤ maxEig (isHermitian_finset_sum Finset.univ _ fun j _ => hX1_herm (s j))}
  let good := {s : Fin M → ι | nystromBeta hH S s τ ≤ 1 / 2}
  have hcompl_sub : goodᶜ ⊆ bad := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, good] at hs
    simp only [Set.mem_ofPred_eq, bad]
    have heq_eig : maxEig (isHermitian_finset_sum Finset.univ _ fun j _ => hX1_herm (s j)) =
        nystromBeta hH S s τ := by
      rw [nystromBeta_eq]
      have hsum_eq := hsum_X1 s
      generalize h1 : (isHermitian_finset_sum Finset.univ _ fun j _ => hX1_herm (s j)) = ha1
      generalize h2 : nystromDeviation_isHermitian hH S s τ = ha2
      clear h1 h2
      generalize ∑ j : Fin M, X1 (s j) = A1 at ha1 hsum_eq
      subst hsum_eq
      rfl
    linarith
  have hcompl_le : ((iidSamplePMF M p).toOuterMeasure goodᶜ).toReal ≤
      ((iidSamplePMF M p).toOuterMeasure bad).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((iidSamplePMF M p).toOuterMeasure.mono hcompl_sub)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (iidSamplePMF M p) good
  rw [iidSamplePMF_eq] at hcompl_le hadd ⊢
  linarith

/-- Literal statement of Lemma 3 (`main.tex:564-573`) under the scale normalization
`1 ≤ Tr(H)`. -/
theorem lemma_nystrom_probabilistic_bound_of_one_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : ℕ} {H S : Matrix ι ι ℂ} (hH : H.PosSemidef) (hHS : H = S * Sᴴ)
    (hTr1 : 1 ≤ H.trace.re) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : max (405 * H.trace.re) (67 * H.trace.re * Real.log (H.trace.re / (2 * δ))) ≤ (M : ℝ)) :
    let hTr : 0 < H.trace.re := lt_of_lt_of_le zero_lt_one hTr1
    let τ := (9 * H.trace.re / (M : ℝ)) * Real.log ((M : ℝ) / (2 * δ))
    0 < τ ∧
      1 - δ ≤ ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure
        {s | nystromBeta hH S s τ ≤ 1 / 2}).toReal := by
  have hTr : 0 < H.trace.re := lt_of_lt_of_le zero_lt_one hTr1
  have hM1 : 405 ≤ (M : ℝ) := by
    have := (le_max_left _ _).trans hM
    linarith
  have hM2 : 67 * Real.log (1 / (2 * δ)) ≤ (M : ℝ) := by
    have hlog_mono : Real.log (1 / (2 * δ)) ≤ Real.log (H.trace.re / (2 * δ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hTr1 (by positivity))
    have h := (le_max_right _ _).trans hM
    rcases le_total 0 (Real.log (1 / (2 * δ))) with hnn | hnp
    · have : 67 * Real.log (1 / (2 * δ)) ≤
          67 * H.trace.re * Real.log (H.trace.re / (2 * δ)) := by
        calc
          67 * Real.log (1 / (2 * δ)) ≤ 67 * 1 * Real.log (1 / (2 * δ)) := by linarith
          _ ≤ 67 * H.trace.re * Real.log (H.trace.re / (2 * δ)) := by nlinarith
      linarith
    · linarith
  have hM_rep : 36 * Real.log (18 / δ) ≤ (M : ℝ) := by
    have hsplit : Real.log (18 / δ) = Real.log 36 + Real.log (1 / (2 * δ)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp [hδ0.ne']; ring
    have hlog36 : Real.log 36 ≤ 4 := by
      have he4 : (36 : ℝ) < Real.exp 4 := by
        have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (25 / 4 : ℝ) < Real.exp 2 := by
          calc
            (25 / 4 : ℝ) = (5 / 2) * (5 / 2) := by norm_num
            _ < Real.exp 1 * Real.exp 1 := mul_lt_mul he he.le (by norm_num) (Real.exp_pos 1).le
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        calc
          (36 : ℝ) < (25 / 4) * (25 / 4) := by norm_num
          _ < Real.exp 2 * Real.exp 2 :=
            mul_lt_mul he2 he2.le (by norm_num) (Real.exp_pos 2).le
          _ = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      calc
        Real.log 36 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) he4.le
        _ = 4 := Real.log_exp 4
    rcases le_total (Real.log (1 / (2 * δ))) 6 with hle | hgt
    · rw [hsplit]; linarith
    · rw [hsplit]; linarith
  exact lemma_nystrom_probabilistic_bound_repaired hH hHS hTr hδ0 hδ1 hM_rep

end LemmaThree

/-! ### Theorem 1 (`thm:main_psd`) and Theorem 3 (`thm:sample_based_Ham_sim`) -/

section MainPsdTheorems

/-- Elementary factorial tail bound (no Stirling required):
for any `x ≥ 0` and `m : ℕ` with `e * x < m`, `x^m / m! ≤ exp(-(m - e * x))`. -/
theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : Real.exp 1 * x < (m : ℝ)) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp (-((m : ℝ) - Real.exp 1 * x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 ≤ Real.exp 1 * x := mul_nonneg (Real.exp_pos 1).le hx
    linarith
  have hfac : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
      have hsingle := Finset.single_le_sum (f := fun k => (m : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact hsingle.trans hsum
    have hexp_m : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_m, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hterm
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m), mul_comm]
    exact hterm
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hm_ne : m ≠ 0 := by
      intro h0; subst h0; simp at hm_pos
    rw [zero_pow hm_ne, zero_div]
    exact (Real.exp_pos _).le
  · let u := Real.exp 1 * x
    have hu_pos : 0 < u := mul_pos (Real.exp_pos 1) hx_pos
    have h1 : x ^ m / (m.factorial : ℝ) ≤ (u / (m : ℝ)) ^ m := by
      calc
        x ^ m / (m.factorial : ℝ) ≤ x ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
          div_le_div_of_nonneg_left (pow_nonneg hx m) (by positivity) hfac
        _ = (u / (m : ℝ)) ^ m := by
          simp only [u]
          rw [div_pow, div_div_eq_mul_div, ← mul_pow, mul_comm x (Real.exp 1), div_pow]
    have hlog_ineq : (m : ℝ) - u ≤ (m : ℝ) * Real.log ((m : ℝ) / u) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu_pos hm_pos)
      have hneg : Real.log (u / (m : ℝ)) = -Real.log ((m : ℝ) / u) := by
        rw [Real.log_div hu_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hu_pos.ne']; ring
      rw [hneg] at h
      have hmul := mul_le_mul_of_nonneg_left h hm_pos.le
      have hcancel : (m : ℝ) * (u / (m : ℝ) - 1) = u - (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    have h2 : (u / (m : ℝ)) ^ m ≤ Real.exp (-((m : ℝ) - u)) := by
      have hpos : 0 < u / (m : ℝ) := div_pos hu_pos hm_pos
      rw [← Real.exp_log (pow_pos hpos m), Real.log_pow, Real.exp_le_exp]
      have hneg : Real.log (u / (m : ℝ)) = -Real.log ((m : ℝ) / u) := by
        rw [Real.log_div hu_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hu_pos.ne']; ring
      rw [hneg]
      linarith
    exact h1.trans h2

/-- **Theorem 1 (`thm:main_psd`, `main.tex:475-487`) — literally as stated**:
For `ε, δ ∈ (0, 1]`, `K, M ∈ ℕ`, `t > 0`, nonzero PSD Hamiltonian `H` (`0 < Tr(H)`), and unit
quantum state `‖ψ‖ = 1`: whenever
`K ≥ e * t * ‖H‖ + log(2 / ε)` and
`M ≥ max(405 * Tr(H), (72 * Tr(H) * t / ε) * log(36 * Tr(H) * t / (ε * δ)))`,
we have `‖ψ(t) - ψ̂_{K,M}(t)‖ ≤ ε` with probability at least `1 - δ`. -/
theorem theorem_main_psd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (hTr : 0 < H.trace.re)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ε δ t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    {K M : ℕ}
    (hK : Real.exp 1 * t * ‖H‖ + Real.log (2 / ε) ≤ (K : ℝ))
    (hM : max (405 * H.trace.re)
        ((72 * H.trace.re * t / ε) * Real.log (36 * H.trace.re * t / (ε * δ))) ≤ (M : ℝ)) :
    1 - δ ≤ ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure
      {s | ‖trueState H t ψ - psdApproxState H s K t ψ‖ ≤ ε}).toReal := by
  have htrunc_le : (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ ε / 2 := by
    have hlog2 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hK1 : Real.exp 1 * (t * ‖H‖) < ((K + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h1 := pow_div_factorial_le_exp (mul_nonneg ht.le (norm_nonneg H)) hK1
    have h2 : -(((K + 1 : ℕ) : ℝ) - Real.exp 1 * (t * ‖H‖)) ≤ -Real.log (2 / ε) := by
      push_cast; linarith
    calc
      (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ)
          ≤ Real.exp (-(((K + 1 : ℕ) : ℝ) - Real.exp 1 * (t * ‖H‖))) := h1
      _ ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr h2
      _ = (2 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 2 := inv_div _ _
  by_cases hsmall : t * ‖H‖ ≤ ε / 2
  · have hall : {s : Fin M → ι | ‖trueState H t ψ - psdApproxState H s K t ψ‖ ≤ ε} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hlem1 := lemma_base_decomposition hH.isHermitian s K ht hψ
      obtain ⟨hHhat_le, hdiff_le⟩ := norm_psdNystromH_le hH s
      have hpow_le : (t * ‖psdNystromH H s‖) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤
          (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hHhat_le ht.le) _
      have ht_diff : t * ‖H - psdNystromH H s‖ ≤ t * ‖H‖ :=
        mul_le_mul_of_nonneg_left hdiff_le ht.le
      linarith
    rw [hall]
    have h1 : ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure Set.univ).toReal =
        1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp [sum_pmf_toReal]
    rw [h1]
    linarith
  · push Not at hsmall
    have hnorm_le_tr : ‖H‖ ≤ H.trace.re := by
      rw [hH.isHermitian.l2_opNorm_eq_norm_eigenvalues]
      have ht_sum := congrArg Complex.re hH.isHermitian.trace_eq_sum_eigenvalues
      simp only [Complex.re_sum] at ht_sum
      rw [ht_sum]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hH.eigenvalues_nonneg i)).mpr
        fun i => ?_
      rw [Real.norm_of_nonneg (hH.eigenvalues_nonneg i)]
      exact Finset.single_le_sum (fun j _ => hH.eigenvalues_nonneg j) (Finset.mem_univ i)
    let X : ℝ := 36 * H.trace.re * t / ε
    have hX_gt_18 : (18 : ℝ) < X := by
      simp only [X]
      rw [lt_div_iff₀ hε0]
      have : t * ‖H‖ ≤ H.trace.re * t := by nlinarith
      linarith
    have hM_X : 2 * X * Real.log (X / δ) ≤ (M : ℝ) := by
      have h := (le_max_right _ _).trans hM
      have heq1 : 72 * H.trace.re * t / ε = 2 * X := by simp only [X]; ring
      have heq2 : 36 * H.trace.re * t / (ε * δ) = X / δ := by
        simp only [X]; field_simp [hε0.ne', hδ0.ne']
      rwa [heq1, heq2] at h
    have hM_rep : 36 * Real.log (18 / δ) ≤ (M : ℝ) := by
      have hlog : Real.log (18 / δ) ≤ Real.log (X / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hX_gt_18.le hδ0.le)
      have hlog_nn : 0 ≤ Real.log (18 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      nlinarith
    let S : Matrix ι ι ℂ := CFC.sqrt H
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
    have hHS : H = S * Sᴴ := by
      rw [hS_psd.isHermitian.eq]
      exact (CFC.sqrt_mul_sqrt_self H hH.nonneg).symm
    obtain ⟨hτ_pos, hprob⟩ :=
      lemma_nystrom_probabilistic_bound_repaired hH hHS hTr hδ0 hδ1 hM_rep
    set τ : ℝ := (9 * H.trace.re / (M : ℝ)) * Real.log ((M : ℝ) / (2 * δ))
    have h2tτ_le : 2 * t * τ ≤ ε / 2 := by
      have hlogX_gt_2 : (2 : ℝ) < Real.log (X / δ) := by
        have h18d : (18 : ℝ) < X / δ := by rw [lt_div_iff₀ hδ0]; linarith
        have he2 : Real.exp 2 < 18 := by
          have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          calc
            Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
            _ < 18 := by norm_num
        calc
          (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ < Real.log 18 := Real.log_lt_log (Real.exp_pos 2) he2
          _ < Real.log (X / δ) := Real.log_lt_log (by norm_num) h18d
      let M0 : ℝ := 2 * X * Real.log (X / δ)
      have hM0_gt : 2 * Real.exp 1 * δ < M0 := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have : (72 : ℝ) < M0 := by simp only [M0]; nlinarith
        nlinarith
      have hanti : Real.log ((M : ℝ) / (2 * δ)) / (M : ℝ) ≤ Real.log (M0 / (2 * δ)) / M0 := by
        let f : ℝ → ℝ := fun y => Real.log (y / (2 * δ)) / y
        have hf' : ∀ y : ℝ, 0 < y →
            HasDerivAt f ((1 - Real.log (y / (2 * δ))) / y ^ 2) y := by
          intro y hy
          have h1 : HasDerivAt (fun z : ℝ => Real.log (z / (2 * δ))) (1 / y) y := by
            have hd : HasDerivAt (fun z : ℝ => z / (2 * δ)) (1 / (2 * δ)) y := by
              simpa using (hasDerivAt_id y).div_const (2 * δ)
            have hl := HasDerivAt.comp (h₂ := Real.log) (h := fun z : ℝ => z / (2 * δ)) y
              (Real.hasDerivAt_log (div_ne_zero hy.ne' (by positivity))) hd
            have hval : (y / (2 * δ))⁻¹ * (1 / (2 * δ)) = 1 / y := by
              field_simp [hy.ne', hδ0.ne']
            rw [hval] at hl
            exact hl
          have hq : HasDerivAt (fun z : ℝ => Real.log (z / (2 * δ)) / z)
              ((1 / y * y - Real.log (y / (2 * δ)) * 1) / y ^ 2) y :=
            h1.div (hasDerivAt_id y) hy.ne'
          convert hq using 1
          field_simp [hy.ne']
        have hanti_on : AntitoneOn f (Set.Ici (2 * Real.exp 1 * δ)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
          · refine ContinuousOn.div ?_ continuousOn_id fun y hy => ?_
            · refine ContinuousOn.log (continuousOn_id.div_const _) fun y hy => ?_
              have hy' : 2 * Real.exp 1 * δ ≤ y := Set.mem_Ici.mp hy
              have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy'
              exact (div_pos hpos (by positivity)).ne'
            · have hy' : 2 * Real.exp 1 * δ ≤ y := Set.mem_Ici.mp hy
              exact (lt_of_lt_of_le (by positivity) hy').ne'
          · intro y hy
            rw [interior_Ici] at hy
            have hy_pos : 0 < y := lt_trans (by positivity) (Set.mem_Ioi.mp hy)
            exact (hf' y hy_pos).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Ici] at hy
            have hy' : 2 * Real.exp 1 * δ < y := Set.mem_Ioi.mp hy
            have hy_pos : 0 < y := lt_trans (by positivity) hy'
            rw [(hf' y hy_pos).deriv]
            have hge : Real.exp 1 ≤ y / (2 * δ) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have hlog_ge : 1 ≤ Real.log (y / (2 * δ)) := by
              calc
                (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log (y / (2 * δ)) := Real.log_le_log (Real.exp_pos 1) hge
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg y)
        exact hanti_on hM0_gt.le (hM0_gt.le.trans hM_X) hM_X
      have hat_M0 : Real.log (M0 / (2 * δ)) / M0 ≤ 1 / X := by
        have hM0_div : M0 / (2 * δ) = (X / δ) * Real.log (X / δ) := by
          simp only [M0]; field_simp [hδ0.ne']
        rw [hM0_div, Real.log_mul (by positivity) (by linarith)]
        have hloglog : Real.log (Real.log (X / δ)) ≤ Real.log (X / δ) :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have hM0_pos : 0 < M0 := lt_trans (by positivity) hM0_gt
        rw [div_le_div_iff₀ hM0_pos (by linarith)]
        simp only [M0]
        nlinarith
      have hcomb : Real.log ((M : ℝ) / (2 * δ)) / (M : ℝ) ≤ 1 / X := hanti.trans hat_M0
      have hlhs_eq :
          2 * t * τ = (18 * H.trace.re * t) * (Real.log ((M : ℝ) / (2 * δ)) / (M : ℝ)) := by
        simp only [τ]; ring
      rw [hlhs_eq]
      calc
        (18 * H.trace.re * t) * (Real.log ((M : ℝ) / (2 * δ)) / (M : ℝ))
            ≤ (18 * H.trace.re * t) * (1 / X) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = ε / 2 := by
              simp only [X]; field_simp [hε0.ne', hTr.ne', ht.ne']; ring
    have hsub : {s : Fin M → ι | nystromBeta hH S s τ ≤ 1 / 2} ⊆
        {s : Fin M → ι | ‖trueState H t ψ - psdApproxState H s K t ψ‖ ≤ ε} := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      have hlem1 := lemma_base_decomposition hH.isHermitian s K ht hψ
      obtain ⟨_, hlem2_diff, hlem2_norm⟩ := lemma_nystrom_analytic_bound hH hHS s hτ_pos
      have hdiff_le : ‖H - psdNystromH H s‖ ≤ 2 * τ := by
        have h1 : τ / (1 - nystromBeta hH S s τ) ≤ τ / (1 / 2) :=
          div_le_div_of_nonneg_left hτ_pos.le (by norm_num) (by linarith)
        linarith
      have hpow_le : (t * ‖psdNystromH H s‖) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤
          (t * ‖H‖) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hlem2_norm ht.le) _
      have ht_diff : t * ‖H - psdNystromH H s‖ ≤ 2 * t * τ := by
        have := mul_le_mul_of_nonneg_left hdiff_le ht.le
        linarith
      linarith
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((iidSamplePMF M (psdDiagSamplePMF H hH hTr)).toOuterMeasure.mono hsub)
    exact hprob.trans hmono

/-- **Theorem 3 (`thm:sample_based_Ham_sim`, `main.tex:839-850`)**:
Classical sample-based Hamiltonian simulation for a density matrix `ρ`
(`Cslib.Quantum.IsDensityMatrix ρ`, so `ρ ≥ 0` and `Tr(ρ) = 1`). Directly specializes Theorem 1
with `Tr(ρ) = 1` and `‖ρ‖ ≤ 1`. -/
theorem theorem_sample_based_hamiltonian_simulation {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ψ : EuclideanSpace ℂ (QubitIdx n)} (hψ : ‖ψ‖ = 1)
    {ε δ t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 < t)
    {K M : ℕ}
    (hK : Real.exp 1 * t + Real.log (2 / ε) ≤ (K : ℝ))
    (hM : max 405 ((72 * t / ε) * Real.log (36 * t / (ε * δ))) ≤ (M : ℝ)) :
    let hTr : 0 < ρ.trace.re := by rw [hρ.trace_eq_one]; simp
    1 - δ ≤ ((iidSamplePMF M (psdDiagSamplePMF ρ hρ.posSemidef hTr)).toOuterMeasure
      {s | ‖trueState ρ t ψ - psdApproxState ρ s K t ψ‖ ≤ ε}).toReal := by
  have hTr_eq : ρ.trace.re = 1 := by rw [hρ.trace_eq_one]; simp
  have hTr : 0 < ρ.trace.re := by rw [hTr_eq]; norm_num
  have hnorm_le_one : ‖ρ‖ ≤ 1 := by
    rw [hρ.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    have ht_sum := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht_sum
    simp only [hTr_eq, Complex.re_sum] at hre
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (QubitIdx n)))
    have h0 : hρ.posSemidef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hρ.posSemidef.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [h0, hre]
    exact Finset.single_le_sum (fun i _ => hρ.posSemidef.eigenvalues_nonneg i) (Finset.mem_univ _)
  have hK' : Real.exp 1 * t * ‖ρ‖ + Real.log (2 / ε) ≤ (K : ℝ) := by
    have : Real.exp 1 * t * ‖ρ‖ ≤ Real.exp 1 * t * 1 :=
      mul_le_mul_of_nonneg_left hnorm_le_one (by positivity)
    linarith
  have hM' : max (405 * ρ.trace.re)
      ((72 * ρ.trace.re * t / ε) * Real.log (36 * ρ.trace.re * t / (ε * δ))) ≤ (M : ℝ) := by
    simpa [hTr_eq] using hM
  exact theorem_main_psd hρ.posSemidef hTr hψ hε0 hε1 hδ0 hδ1 ht hK' hM'

/-! ### PSD time and memory complexity expressions (lines 467–470, 488, 845) -/

/-- Exact arithmetic time-cost proxy `s * M^2 + K * M^2 + M^3` for Algorithm 2 (`main.tex`,
Section 4, line 467). -/
def psdTimeCost (s K M : ℕ) : ℕ :=
  s * M ^ 2 + K * M ^ 2 + M ^ 3

/-- Exact memory-cost proxy `M^2` for storing `B, D` in Algorithm 2 (`main.tex`, line 469). -/
def psdMemoryCost (M : ℕ) : ℕ :=
  M ^ 2

/-- Quadratic memory scaling bound for Theorem 1 (`main.tex`, line 488):
if `M ≤ C * (Tr(H) * t / ε) * L`, then `M^2 ≤ C^2 * (t^2 * Tr(H)^2 / ε^2) * L^2`. -/
theorem psdMemoryCost_le {M : ℕ} {C trH t ε L : ℝ} (hM : (M : ℝ) ≤ C * (trH * t / ε) * L) :
    (psdMemoryCost M : ℝ) ≤ C ^ 2 * (t ^ 2 * trH ^ 2 / ε ^ 2) * L ^ 2 := by
  unfold psdMemoryCost
  push_cast
  have hsq : (M : ℝ) ^ 2 ≤ (C * (trH * t / ε) * L) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2
  calc
    (M : ℝ) ^ 2 ≤ (C * (trH * t / ε) * L) ^ 2 := hsq
    _ = C ^ 2 * (t ^ 2 * trH ^ 2 / ε ^ 2) * L ^ 2 := by ring

/-- Density-matrix specialization (`Tr(ρ) = 1`) of the memory and row-sparse Gram time bounds
(`main.tex`, Theorem 3, line 845). -/
theorem densityMatrix_memory_and_gram_cost_le {s M : ℕ} {C t ε L : ℝ}
    (hM : (M : ℝ) ≤ C * (t / ε) * L) :
    (psdMemoryCost M : ℝ) ≤ C ^ 2 * (t ^ 2 / ε ^ 2) * L ^ 2 ∧
      ((s * M ^ 2 : ℕ) : ℝ) ≤ C ^ 2 * ((s : ℝ) * t ^ 2 / ε ^ 2) * L ^ 2 := by
  have hmem : (psdMemoryCost M : ℝ) ≤ C ^ 2 * (t ^ 2 / ε ^ 2) * L ^ 2 := by
    have h := psdMemoryCost_le (C := C) (trH := 1) (t := t) (ε := ε) (L := L) (by simpa using hM)
    simpa using h
  refine ⟨hmem, ?_⟩
  have hgram : ((s * M ^ 2 : ℕ) : ℝ) = (s : ℝ) * (psdMemoryCost M : ℝ) := by
    simp [psdMemoryCost]
  rw [hgram]
  have hmul := mul_le_mul_of_nonneg_left hmem (Nat.cast_nonneg s)
  linarith [show (s : ℝ) * (C ^ 2 * (t ^ 2 / ε ^ 2) * L ^ 2) =
    C ^ 2 * ((s : ℝ) * t ^ 2 / ε ^ 2) * L ^ 2 by ring]

end MainPsdTheorems

end Papers.arxiv_1804_02484
