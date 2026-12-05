/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, Y-M Lai, M Sayli, R Thul,
   "Networks of piecewise linear neural mass models", arXiv:1801.08366 (v1),
   https://arxiv.org/abs/1801.08366v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_08366.Defs

import PaperLib.Analysis.ODE.SemisimpleFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Single-Node Piecewise Linear Wilson-Cowan Model: Trajectories and Orbit Patching

Regional affine decomposition, closed-form trajectory (Eq. (2.5)), and eight-piece periodic orbit
patching with the nine boundary and closure equations for a single piecewise linear Wilson-Cowan
node, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1801_08366.pwlPieceMatrix`, `Papers.arxiv_1801_08366.pwlPieceShift`,
  `Papers.arxiv_1801_08366.InPWLOrbitRegion`,
  `Papers.arxiv_1801_08366.eq_pwlEq25Sol_of_mem_stripU`: regional affine ODEs and closed-form
  matrix-exponential trajectory on `0 ≤ U ≤ ε, V ≤ 0` (Eq. (2.5)).
* `Papers.arxiv_1801_08366.IsPWLPeriodicOrbitConditions`,
  `Papers.arxiv_1801_08366.pwlPeriodicOrbit`,
  `Papers.arxiv_1801_08366.continuous_pwlPeriodicOrbit`,
  `Papers.arxiv_1801_08366.isWCTransformedSol_pwlPeriodicOrbit_of_mem_Ioo`: eight-piece periodic
  orbit patching, nine self-consistency boundary equations, continuity, and piecewise ODE
  satisfaction.

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`, Section 2):
  - Eq. (2.5): `eq_pwlEq25Sol_of_mem_stripU`.
  - Section 2 patching & 9 boundary equations: `IsPWLPeriodicOrbitConditions`,
    `pwlPeriodicOrbit`, `continuous_pwlPeriodicOrbit`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_1801_08366

/-! ### 1. Regional Affine Reduction and Closed-Form Trajectory (Eq. 2.5) -/

section RegionalAffine

/-- On the closed ramp `[0, ε]` (`0 < ε`), `pwlF ε x = ε⁻¹ * x` (including endpoints). -/
theorem pwlF_of_mem_Icc {ε x : ℝ} (hε : 0 < ε) (h0 : 0 ≤ x) (hx : x ≤ ε) :
    pwlF ε x = ε⁻¹ * x := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  · rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [pwlF_of_le hε le_rfl, inv_mul_cancel₀ hε.ne']
    · exact pwlF_of_mem_Ioo h0' hx'

/-- Regional drift matrix `A_k` (`k = 0, …, 7`) visited sequentially by an eight-piece
periodic orbit starting on `U ≥ ε, V = 0`. -/
def pwlPieceMatrix (wuu wvu wuv wvv τ ε : ℝ) (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℝ :=
  match k with
  | 0 | 4 => wcGainMatrixMinus wuu wvu wuv wvv τ ε
  | 2 | 6 => wcGainMatrixPlus wuu wvu wuv wvv τ ε
  | 1 | 3 | 5 | 7 => wcTransformedMatrix wuu wvu wuv wvv τ

theorem pwlPieceMatrix_def (wuu wvu wuv wvv τ ε : ℝ) (k : Fin 8) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε k =
      match k with
      | 0 | 4 => wcGainMatrixMinus wuu wvu wuv wvv τ ε
      | 2 | 6 => wcGainMatrixPlus wuu wvu wuv wvv τ ε
      | 1 | 3 | 5 | 7 => wcTransformedMatrix wuu wvu wuv wvv τ := by rfl

@[simp] theorem pwlPieceMatrix_zero (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 0 = wcGainMatrixMinus wuu wvu wuv wvv τ ε := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_one (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 1 = wcTransformedMatrix wuu wvu wuv wvv τ := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_two (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 2 = wcGainMatrixPlus wuu wvu wuv wvv τ ε := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_three (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 3 = wcTransformedMatrix wuu wvu wuv wvv τ := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_four (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 4 = wcGainMatrixMinus wuu wvu wuv wvv τ ε := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_five (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 5 = wcTransformedMatrix wuu wvu wuv wvv τ := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_six (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 6 = wcGainMatrixPlus wuu wvu wuv wvv τ ε := by
  rw [pwlPieceMatrix_def]

@[simp] theorem pwlPieceMatrix_seven (wuu wvu wuv wvv τ ε : ℝ) :
    pwlPieceMatrix wuu wvu wuv wvv τ ε 7 = wcTransformedMatrix wuu wvu wuv wvv τ := by
  rw [pwlPieceMatrix_def]

/-- Constant affine forcing vector `b_k` on each of the eight phase-plane regions. -/
def pwlPieceShift (wuu wvu wuv wvv Iu Iv τ : ℝ) (k : Fin 8) : Fin 2 → ℝ :=
  (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
      (match k with
      | 0 | 7 => ![1, 0]
      | 1 => ![1, 1]
      | 2 | 3 => ![0, 1]
      | 4 | 5 | 6 => 0) -
    wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ ![Iu, Iv]

theorem pwlPieceShift_def (wuu wvu wuv wvv Iu Iv τ : ℝ) (k : Fin 8) :
    pwlPieceShift wuu wvu wuv wvv Iu Iv τ k =
      (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
          (match k with
          | 0 | 7 => ![1, 0]
          | 1 => ![1, 1]
          | 2 | 3 => ![0, 1]
          | 4 | 5 | 6 => 0) -
        wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ ![Iu, Iv] := by rfl

/-- Closed phase-plane region `R_k` (`k = 0, …, 7`) traversed during piece `k + 1` of an
eight-piece periodic orbit starting at `(U₀, 0)` with `U₀ ≥ ε`. -/
def InPWLOrbitRegion (ε : ℝ) (k : Fin 8) (y : Fin 2 → ℝ) : Prop :=
  match k with
  | 0 => ε ≤ y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ ε
  | 1 => ε ≤ y 0 ∧ ε ≤ y 1
  | 2 => 0 ≤ y 0 ∧ y 0 ≤ ε ∧ ε ≤ y 1
  | 3 => y 0 ≤ 0 ∧ ε ≤ y 1
  | 4 => y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ ε
  | 5 => y 0 ≤ 0 ∧ y 1 ≤ 0
  | 6 => 0 ≤ y 0 ∧ y 0 ≤ ε ∧ y 1 ≤ 0
  | 7 => ε ≤ y 0 ∧ y 1 ≤ 0

theorem inPWLOrbitRegion_def (ε : ℝ) (k : Fin 8) (y : Fin 2 → ℝ) :
    InPWLOrbitRegion ε k y =
      match k with
      | 0 => ε ≤ y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ ε
      | 1 => ε ≤ y 0 ∧ ε ≤ y 1
      | 2 => 0 ≤ y 0 ∧ y 0 ≤ ε ∧ ε ≤ y 1
      | 3 => y 0 ≤ 0 ∧ ε ≤ y 1
      | 4 => y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ ε
      | 5 => y 0 ≤ 0 ∧ y 1 ≤ 0
      | 6 => 0 ≤ y 0 ∧ y 0 ≤ ε ∧ y 1 ≤ 0
      | 7 => ε ≤ y 0 ∧ y 1 ≤ 0 := by rfl

private lemma ramp_vec_single0 (a ε : ℝ) (y : Fin 2 → ℝ) :
    (![ε⁻¹ * y 0, a] : Fin 2 → ℝ) = ![0, a] + ε⁻¹ • (Matrix.single 0 0 1 *ᵥ y) := by
  ext i; fin_cases i <;> simp [Matrix.single, Matrix.mulVec, dotProduct]

private lemma ramp_vec_single1 (a ε : ℝ) (y : Fin 2 → ℝ) :
    (![a, ε⁻¹ * y 1] : Fin 2 → ℝ) = ![a, 0] + ε⁻¹ • (Matrix.single 1 1 1 *ᵥ y) := by
  ext i; fin_cases i <;> simp [Matrix.single, Matrix.mulVec, dotProduct]

/-- Regional affine vector field identity on each of the eight phase-plane regions. -/
theorem pwlRHS_eq_pieceAffine {wuu wvu wuv wvv Iu Iv τ ε : ℝ} (hε : 0 < ε)
    {k : Fin 8} {y : Fin 2 → ℝ} (hy : InPWLOrbitRegion ε k y) :
    wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) +
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![pwlF ε (y 0), pwlF ε (y 1)] =
      pwlPieceMatrix wuu wvu wuv wvv τ ε k *ᵥ y + pwlPieceShift wuu wvu wuv wvv Iu Iv τ k := by
  let A := wcTransformedMatrix wuu wvu wuv wvv τ
  have hsub : A *ᵥ (y - ![Iu, Iv]) = A *ᵥ y - A *ᵥ ![Iu, Iv] := Matrix.mulVec_sub A y ![Iu, Iv]
  have h0 : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  fin_cases k
  · obtain ⟨hU, hV0, hVε⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, wcGainMatrixMinus_def]; dsimp only
    rw [hsub, pwlF_of_le hε hU, pwlF_of_mem_Icc hε hV0 hVε, ramp_vec_single1,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]; abel
  · obtain ⟨hU, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, hsub, pwlF_of_le hε hU, pwlF_of_le hε hV]
    dsimp only; abel
  · obtain ⟨hU0, hUε, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, wcGainMatrixPlus_def]; dsimp only
    rw [hsub, pwlF_of_mem_Icc hε hU0 hUε, pwlF_of_le hε hV, ramp_vec_single0,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]; abel
  · obtain ⟨hU, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, hsub, pwlF_of_nonpos hU, pwlF_of_le hε hV]
    dsimp only; abel
  · obtain ⟨hU, hV0, hVε⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, wcGainMatrixMinus_def]; dsimp only
    rw [hsub, pwlF_of_nonpos hU, pwlF_of_mem_Icc hε hV0 hVε, ramp_vec_single1, h0, zero_add,
      Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_zero, zero_sub]; abel
  · obtain ⟨hU, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def]; dsimp only
    rw [hsub, pwlF_of_nonpos hU, pwlF_of_nonpos hV, h0, Matrix.mulVec_zero, add_zero]; abel
  · obtain ⟨hU0, hUε, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, wcGainMatrixPlus_def]; dsimp only
    rw [hsub, pwlF_of_mem_Icc hε hU0 hUε, pwlF_of_nonpos hV, ramp_vec_single0, h0, zero_add,
      Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_zero, zero_sub]; abel
  · obtain ⟨hU, hV⟩ := hy
    rw [pwlPieceMatrix_def, pwlPieceShift_def, hsub, pwlF_of_le hε hU, pwlF_of_nonpos hV]
    dsimp only; abel

/-- On any of the eight regions `InPWLOrbitRegion ε k`, the transformed piecewise linear ODE
reduces to the constant-coefficient affine system `y'(t) = A_k y(t) + b_k`. -/
theorem isWCTransformedSol_pwlF_iff_of_inPWLOrbitRegion {wuu wvu wuv wvv Iu Iv τ ε : ℝ}
    (hε : 0 < ε) {k : Fin 8} {y : ℝ → Fin 2 → ℝ} {t : ℝ} (hy : InPWLOrbitRegion ε k (y t)) :
    IsWCTransformedSol (pwlF ε) wuu wvu wuv wvv Iu Iv τ y t ↔
      HasDerivAt y
        (pwlPieceMatrix wuu wvu wuv wvv τ ε k *ᵥ y t + pwlPieceShift wuu wvu wuv wvv Iu Iv τ k)
        t := by
  rw [isWCTransformedSol_def, pwlRHS_eq_pieceAffine hε hy]

/-- Closed-form matrix-exponential solution on the strip `0 ≤ U ≤ ε, V ≤ 0`:
`y(t) = exp(A_+(ε) t) y(0) - A_+(ε)⁻¹ (exp(A_+(ε) t) - I₂) A [Iu, Iv]ᵀ`. -/
theorem eq_pwlEq25Sol_of_mem_stripU {wuu wvu wuv wvv Iu Iv τ ε : ℝ} (hε : 0 < ε)
    (hAplus : IsUnit (wcGainMatrixPlus wuu wvu wuv wvv τ ε))
    {J : Set ℝ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    {y : ℝ → Fin 2 → ℝ} {y₀ : Fin 2 → ℝ} (hy0 : y 0 = y₀)
    (hsol : ∀ s ∈ J, IsWCTransformedSol (pwlF ε) wuu wvu wuv wvv Iu Iv τ y s)
    (hreg : ∀ s ∈ J, 0 ≤ y s 0 ∧ y s 0 ≤ ε ∧ y s 1 ≤ 0)
    {t : ℝ} (ht : t ∈ J) :
    y t = NormedSpace.exp (t • wcGainMatrixPlus wuu wvu wuv wvv τ ε) *ᵥ y₀ -
      (wcGainMatrixPlus wuu wvu wuv wvv τ ε)⁻¹ *ᵥ
        ((NormedSpace.exp (t • wcGainMatrixPlus wuu wvu wuv wvv τ ε) - 1) *ᵥ
          (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ ![Iu, Iv])) := by
  have hderiv : ∀ s ∈ J, HasDerivWithinAt y
      (pwlPieceMatrix wuu wvu wuv wvv τ ε 6 *ᵥ y s +
        pwlPieceShift wuu wvu wuv wvv Iu Iv τ 6) J s := fun s hs ↦
    ((isWCTransformedSol_pwlF_iff_of_inPWLOrbitRegion hε (k := 6) (hreg s hs)).mp
      (hsol s hs)).hasDerivWithinAt
  have heq := eq_affineExpSol_of_hasDerivWithinAt hAplus
    (pwlPieceShift wuu wvu wuv wvv Iu Iv τ 6) y₀ hJ h0 hy0 hderiv ht
  rw [heq, affineExpSol_def, pwlPieceShift_def]; dsimp only
  rw [Matrix.mulVec_zero, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_neg, ← sub_eq_add_neg]

end RegionalAffine

/-! ### 2. Eight-Piece Periodic Orbit Patching and Nine Closure Equations -/

section PeriodicOrbitPatching

/-- Total period `Δ = ∑_{i=1}^8 Δ_i` of an eight-piece periodic orbit. -/
def pwlPeriod (Δ : Fin 8 → ℝ) : ℝ := ∑ i : Fin 8, Δ i

theorem pwlPeriod_def (Δ : Fin 8 → ℝ) : pwlPeriod Δ = ∑ i : Fin 8, Δ i := by rfl

theorem pwlPeriod_pos {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i) : 0 < pwlPeriod Δ :=
  Finset.sum_pos (fun i _ ↦ hΔ i) Finset.univ_nonempty

/-- Cumulative switching instants `t_0 = 0`, `t_{k+1} = t_k + Δ_k`. -/
def pwlSwitchTime (Δ : Fin 8 → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => pwlSwitchTime Δ k + if h : k < 8 then Δ ⟨k, h⟩ else 0

theorem pwlSwitchTime_def (Δ : Fin 8 → ℝ) : pwlSwitchTime Δ = fun
    | 0 => 0 | k + 1 => pwlSwitchTime Δ k + if h : k < 8 then Δ ⟨k, h⟩ else 0 := by
  funext n; cases n
  · exact pwlSwitchTime.eq_1 Δ
  · exact pwlSwitchTime.eq_2 Δ _

@[simp] theorem pwlSwitchTime_zero (Δ : Fin 8 → ℝ) : pwlSwitchTime Δ 0 = 0 := pwlSwitchTime.eq_1 Δ

theorem pwlSwitchTime_succ_fin (Δ : Fin 8 → ℝ) (k : Fin 8) :
    pwlSwitchTime Δ (k.1 + 1) = pwlSwitchTime Δ k.1 + Δ k := by simp [pwlSwitchTime, k.2]

theorem pwlSwitchTime_eight (Δ : Fin 8 → ℝ) : pwlSwitchTime Δ 8 = pwlPeriod Δ := by
  rw [pwlPeriod_def, Fin.sum_univ_eight]; simp [pwlSwitchTime]

theorem pwlSwitchTime_lt_succ {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i) (k : Fin 8) :
    pwlSwitchTime Δ k.1 < pwlSwitchTime Δ (k.1 + 1) := by
  rw [pwlSwitchTime_succ_fin]; linarith [hΔ k]
/-- Initial state at the start of piece `k` (`k = 0, …, 8`), propagated recursively from
`(U₀, 0)` so that initial data in each region equals final data from the preceding region. -/
def pwlPieceStart (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => ![U₀, 0]
  | k + 1 => if h : k < 8 then
      affineExpSol (pwlPieceMatrix wuu wvu wuv wvv τ ε ⟨k, h⟩)
        (pwlPieceShift wuu wvu wuv wvv Iu Iv τ ⟨k, h⟩)
        (pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k) (Δ ⟨k, h⟩)
    else pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k

theorem pwlPieceStart_def (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ) :
    pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ = fun
      | 0 => ![U₀, 0]
      | k + 1 => if h : k < 8 then
          affineExpSol (pwlPieceMatrix wuu wvu wuv wvv τ ε ⟨k, h⟩)
            (pwlPieceShift wuu wvu wuv wvv Iu Iv τ ⟨k, h⟩)
            (pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k) (Δ ⟨k, h⟩)
        else pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k := by
  funext n; cases n
  · exact pwlPieceStart.eq_1 wuu wvu wuv wvv Iu Iv τ ε Δ U₀
  · exact pwlPieceStart.eq_2 wuu wvu wuv wvv Iu Iv τ ε Δ U₀ _

@[simp] theorem pwlPieceStart_zero (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ) :
    pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 0 = ![U₀, 0] :=
  pwlPieceStart.eq_1 wuu wvu wuv wvv Iu Iv τ ε Δ U₀

/-- Local-time trajectory on piece `k : Fin 8` for `s ∈ [0, Δ k]`. -/
def pwlPieceOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (k : Fin 8) (s : ℝ) : Fin 2 → ℝ :=
  affineExpSol (pwlPieceMatrix wuu wvu wuv wvv τ ε k)
    (pwlPieceShift wuu wvu wuv wvv Iu Iv τ k)
    (pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k.1) s

theorem pwlPieceOrbit_def (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (k : Fin 8) (s : ℝ) : pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k s =
    affineExpSol (pwlPieceMatrix wuu wvu wuv wvv τ ε k)
      (pwlPieceShift wuu wvu wuv wvv Iu Iv τ k)
      (pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k.1) s := by rfl

@[simp] theorem pwlPieceOrbit_zero (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (k : Fin 8) : pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k 0 =
    pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k.1 := by simp [pwlPieceOrbit_def]

theorem pwlPieceOrbit_duration (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (k : Fin 8) : pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (Δ k) =
    pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (k.1 + 1) := by
  simp [pwlPieceOrbit_def, pwlPieceStart, k.2]

/-- The nine self-consistency boundary and closure equations determining `(Δ₁, …, Δ₈, U₀)`
starting from `(U₀, 0)`:
`V̄(Δ₁)=ε, Ū(Δ₂)=ε, Ū(Δ₃)=0, V̄(Δ₄)=ε, V̄(Δ₅)=0, Ū(Δ₆)=0, Ū(Δ₇)=ε, V̄(Δ₈)=0, Ū(Δ₈)=U₀`. -/
def IsPWLPeriodicOrbitConditions (wuu wvu wuv wvv Iu Iv τ ε : ℝ)
    (Δ : Fin 8 → ℝ) (U₀ : ℝ) : Prop :=
  pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 0 (Δ 0) 1 = ε ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 1 (Δ 1) 0 = ε ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 2 (Δ 2) 0 = 0 ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 3 (Δ 3) 1 = ε ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 4 (Δ 4) 1 = 0 ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 5 (Δ 5) 0 = 0 ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 6 (Δ 6) 0 = ε ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 7 (Δ 7) 1 = 0 ∧
    pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 7 (Δ 7) 0 = U₀

theorem isPWLPeriodicOrbitConditions_def (wuu wvu wuv wvv Iu Iv τ ε : ℝ)
    (Δ : Fin 8 → ℝ) (U₀ : ℝ) :
    IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀ =
      (pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 0 (Δ 0) 1 = ε ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 1 (Δ 1) 0 = ε ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 2 (Δ 2) 0 = 0 ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 3 (Δ 3) 1 = ε ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 4 (Δ 4) 1 = 0 ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 5 (Δ 5) 0 = 0 ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 6 (Δ 6) 0 = ε ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 7 (Δ 7) 1 = 0 ∧
        pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 7 (Δ 7) 0 = U₀) := by rfl

/-- The last two closure conditions `V̄(Δ₈) = 0` and `Ū(Δ₈) = U₀` close the orbit at `![U₀, 0]`. -/
theorem pwlPieceStart_eight_eq_of_conditions {wuu wvu wuv wvv Iu Iv τ ε : ℝ}
    {Δ : Fin 8 → ℝ} {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀) :
    pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 8 = ![U₀, 0] := by
  obtain ⟨_, _, _, _, _, _, _, hV8, hU8⟩ := hcond
  have h8 := (pwlPieceOrbit_duration wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 7).symm
  change pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 8 = _ at h8
  rw [h8]; ext i; fin_cases i <;> assumption

/-- Piece index `k : Fin 8` covering time `t ∈ [0, Δ]`. -/
def pwlPieceIndex (Δ : Fin 8 → ℝ) (t : ℝ) : Fin 8 :=
  if t < pwlSwitchTime Δ 1 then 0 else if t < pwlSwitchTime Δ 2 then 1
  else if t < pwlSwitchTime Δ 3 then 2 else if t < pwlSwitchTime Δ 4 then 3
  else if t < pwlSwitchTime Δ 5 then 4 else if t < pwlSwitchTime Δ 6 then 5
  else if t < pwlSwitchTime Δ 7 then 6 else 7

theorem pwlPieceIndex_def (Δ : Fin 8 → ℝ) (t : ℝ) : pwlPieceIndex Δ t =
    if t < pwlSwitchTime Δ 1 then 0 else if t < pwlSwitchTime Δ 2 then 1
    else if t < pwlSwitchTime Δ 3 then 2 else if t < pwlSwitchTime Δ 4 then 3
    else if t < pwlSwitchTime Δ 5 then 4 else if t < pwlSwitchTime Δ 6 then 5
    else if t < pwlSwitchTime Δ 7 then 6 else 7 := by rfl

/-- Patched eight-piece trajectory on `[0, pwlPeriod Δ]`. -/
def pwlBaseOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (t : ℝ) : Fin 2 → ℝ :=
  let k := pwlPieceIndex Δ t
  pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (t - pwlSwitchTime Δ k.1)

theorem pwlBaseOrbit_def (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ) (t : ℝ) :
    pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t =
      let k := pwlPieceIndex Δ t
      pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (t - pwlSwitchTime Δ k.1) := by rfl

private lemma pwlSwitchTime_mono {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i)
    {a b : ℕ} (hab : a ≤ b) :
    pwlSwitchTime Δ a ≤ pwlSwitchTime Δ b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
      simp only [pwlSwitchTime]; split_ifs with hlt
      · exact ih.trans (le_add_of_nonneg_right (hΔ ⟨_, hlt⟩).le)
      · exact ih.trans (le_add_of_nonneg_right le_rfl)

private lemma pwlPieceIndex_eq_of_mem_Ico {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i)
    (k : Fin 8) {t : ℝ}
    (hlo : pwlSwitchTime Δ k.1 ≤ t) (hlt : t < pwlSwitchTime Δ (k.1 + 1)) :
    pwlPieceIndex Δ t = k := by
  have hge : ∀ m : ℕ, m ≤ k.1 → ¬ t < pwlSwitchTime Δ m := fun m hm ↦
    not_lt.mpr ((pwlSwitchTime_mono hΔ hm).trans hlo)
  fin_cases k <;> dsimp only at hlo hlt hge ⊢
  · simp only [pwlPieceIndex_def, hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hge 3 (by decide),
      hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hge 3 (by decide),
      hge 4 (by decide), hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hge 3 (by decide),
      hge 4 (by decide), hge 5 (by decide), hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hge 3 (by decide),
      hge 4 (by decide), hge 5 (by decide), hge 6 (by decide), hlt, ↓reduceIte]; rfl
  · simp only [pwlPieceIndex_def, hge 1 (by decide), hge 2 (by decide), hge 3 (by decide),
      hge 4 (by decide), hge 5 (by decide), hge 6 (by decide), hge 7 (by decide), ↓reduceIte]; rfl

/-- On each closed segment `[t_k, t_{k+1}]`, `pwlBaseOrbit` agrees with piece `k`. -/
theorem pwlBaseOrbit_eq_pieceOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) (U₀ : ℝ) (k : Fin 8) {t : ℝ}
    (ht : t ∈ Set.Icc (pwlSwitchTime Δ k.1) (pwlSwitchTime Δ (k.1 + 1))) :
    pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t =
      pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (t - pwlSwitchTime Δ k.1) := by
  obtain ⟨hlo, hhi⟩ := ht
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · by_cases hk7 : k.1 < 7
    · let k' : Fin 8 := ⟨k.1 + 1, Nat.succ_lt_succ hk7⟩
      have hidx : pwlPieceIndex Δ (pwlSwitchTime Δ (k.1 + 1)) = k' :=
        pwlPieceIndex_eq_of_mem_Ico hΔ k' le_rfl (pwlSwitchTime_lt_succ hΔ k')
      rw [pwlBaseOrbit_def, hidx]; dsimp only
      rw [sub_self, pwlPieceOrbit_zero, pwlSwitchTime_succ_fin, add_sub_cancel_left,
        pwlPieceOrbit_duration]
    · have hk_eq : k = 7 := Fin.ext (by omega)
      subst hk_eq
      have h7 : (7 : Fin 8).1 + 1 = 8 := rfl
      rw [h7]
      have hge : ∀ m : ℕ, m ≤ 7 → ¬ pwlSwitchTime Δ 8 < pwlSwitchTime Δ m := fun m hm ↦
        not_lt.mpr (pwlSwitchTime_mono hΔ (by omega))
      have hidx : pwlPieceIndex Δ (pwlSwitchTime Δ 8) = 7 := by
        rw [pwlPieceIndex_def]
        simp only [hge 1 (by omega), hge 2 (by omega), hge 3 (by omega), hge 4 (by omega),
          hge 5 (by omega), hge 6 (by omega), hge 7 (by omega), ↓reduceIte]
      rw [pwlBaseOrbit_def]; dsimp only; rw [hidx]
  · rw [pwlBaseOrbit_def, pwlPieceIndex_eq_of_mem_Ico hΔ k hlo hlt]

theorem pwlBaseOrbit_zero (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) (U₀ : ℝ) :
    pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ 0 = ![U₀, 0] := by
  have hmem : (0 : ℝ) ∈ Set.Icc (pwlSwitchTime Δ 0) (pwlSwitchTime Δ 1) :=
    ⟨le_rfl, (pwlSwitchTime_lt_succ hΔ 0).le⟩
  rw [pwlBaseOrbit_eq_pieceOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ U₀ 0 hmem]; simp

theorem pwlBaseOrbit_period (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀) :
    pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (pwlPeriod Δ) = ![U₀, 0] := by
  have h8 : pwlSwitchTime Δ ((7 : Fin 8).1 + 1) = pwlPeriod Δ := pwlSwitchTime_eight Δ
  rw [← h8, pwlBaseOrbit_eq_pieceOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ U₀ 7
    ⟨(pwlSwitchTime_lt_succ hΔ 7).le, le_rfl⟩, pwlSwitchTime_succ_fin, add_sub_cancel_left,
    pwlPieceOrbit_duration]
  exact pwlPieceStart_eight_eq_of_conditions hcond

private lemma continuous_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v :=
  Differentiable.continuous fun t ↦ ⟨_, Matrix.hasDerivAt_exp_smul_mulVec M v t⟩

private lemma continuous_affineExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b y₀ : ι → ℝ) :
    Continuous (affineExpSol M b y₀) := by
  have hmul : Continuous (fun v : ι → ℝ ↦ M⁻¹ *ᵥ v) := by
    rw [continuous_pi_iff]; intro i; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hfun : affineExpSol M b y₀ = fun t : ℝ ↦ NormedSpace.exp (t • M) *ᵥ y₀ +
      M⁻¹ *ᵥ (NormedSpace.exp (t • M) *ᵥ b - (1 : Matrix ι ι ℝ) *ᵥ b) := by
    funext t; rw [affineExpSol_def, Matrix.sub_mulVec]
  rw [hfun]
  exact (continuous_exp_smul_mulVec M y₀).add
    (hmul.comp ((continuous_exp_smul_mulVec M b).sub continuous_const))

/-- `pwlBaseOrbit` is continuous on the fundamental period interval `[0, pwlPeriod Δ]`. -/
theorem continuousOn_pwlBaseOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) (U₀ : ℝ) :
    ContinuousOn (pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
      (Set.Icc 0 (pwlPeriod Δ)) := by
  have hseg : ∀ k : Fin 8, ContinuousOn (pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
      (Set.Icc (pwlSwitchTime Δ k.1) (pwlSwitchTime Δ (k.1 + 1))) := fun k ↦
    ((continuous_affineExpSol _ _ _).comp (continuous_id.sub continuous_const)).continuousOn.congr
      fun t ht ↦ pwlBaseOrbit_eq_pieceOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ U₀ k ht
  have hprefix : ∀ n : ℕ, n ≤ 8 → ContinuousOn (pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
      (Set.Icc (pwlSwitchTime Δ 0) (pwlSwitchTime Δ n)) := by
    intro n hn
    induction n with
    | zero => rw [Set.Icc_self]; exact continuousOn_singleton _ _
    | succ m ih =>
        rw [← Set.Icc_union_Icc_eq_Icc (pwlSwitchTime_mono hΔ (Nat.zero_le m))
          (pwlSwitchTime_mono hΔ (Nat.le_succ m))]
        exact (ih (Nat.le_of_succ_le hn)).union_of_isClosed
          (hseg ⟨m, Nat.lt_of_succ_le hn⟩) isClosed_Icc isClosed_Icc
  simpa [pwlSwitchTime_zero, pwlSwitchTime_eight] using hprefix 8 le_rfl

/-- Periodic extension of the eight-piece trajectory `(Ū(t), V̄(t))` to all `t : ℝ`. -/
def pwlPeriodicOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ)
    (t : ℝ) : Fin 2 → ℝ :=
  let T := pwlPeriod Δ
  pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (Int.fract (t / T) * T)

theorem pwlPeriodicOrbit_def (wuu wvu wuv wvv Iu Iv τ ε : ℝ) (Δ : Fin 8 → ℝ) (U₀ : ℝ) (t : ℝ) :
    pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t =
      let T := pwlPeriod Δ
      pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (Int.fract (t / T) * T) := by rfl

/-- Periodicity `(Ū(t + Δ), V̄(t + Δ)) = (Ū(t), V̄(t))` for all `t : ℝ`. -/
theorem pwlPeriodicOrbit_add_period (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) (U₀ : ℝ) (t : ℝ) :
    pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (t + pwlPeriod Δ) =
      pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t := by
  simp only [pwlPeriodicOrbit_def, add_div, div_self (pwlPeriod_pos hΔ).ne', Int.fract_add_one]

private lemma pwlPeriodicOrbit_eq_shift_on_Icc (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
    (m : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((m : ℝ) * pwlPeriod Δ) (((m + 1 : ℤ) : ℝ) * pwlPeriod Δ)) :
    pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ s =
      pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ (s - (m : ℝ) * pwlPeriod Δ) := by
  have hT : 0 < pwlPeriod Δ := pwlPeriod_pos hΔ
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hdiv : (((m + 1 : ℤ) : ℝ) * pwlPeriod Δ) / pwlPeriod Δ = ((m + 1 : ℤ) : ℝ) :=
      mul_div_cancel_right₀ _ hT.ne'
    have hdiff : ((m + 1 : ℤ) : ℝ) * pwlPeriod Δ - (m : ℝ) * pwlPeriod Δ = pwlPeriod Δ := by
      push_cast; ring
    simp only [pwlPeriodicOrbit_def, hdiv, Int.fract_intCast, zero_mul, hdiff]
    rw [pwlBaseOrbit_zero wuu wvu wuv wvv Iu Iv τ ε hΔ U₀,
      pwlBaseOrbit_period wuu wvu wuv wvv Iu Iv τ ε hΔ hcond]
  · have hfloor : ⌊s / pwlPeriod Δ⌋ = m := by
      rw [Int.floor_eq_iff]
      refine ⟨(le_div_iff₀ hT).mpr hs.1, (div_lt_iff₀ hT).mpr ?_⟩
      have hcast : (((m + 1 : ℤ) : ℝ)) = (m : ℝ) + 1 := by push_cast; rfl
      rwa [hcast] at hlt
    have hfr : Int.fract (s / pwlPeriod Δ) * pwlPeriod Δ = s - (m : ℝ) * pwlPeriod Δ := by
      rw [Int.fract, hfloor, sub_mul, div_mul_cancel₀ _ hT.ne']
    simp only [pwlPeriodicOrbit_def, hfr]

/-- On `[0, pwlPeriod Δ]`, `pwlPeriodicOrbit` coincides with `pwlBaseOrbit`. -/
theorem pwlPeriodicOrbit_eq_baseOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (pwlPeriod Δ)) :
    pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t =
      pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ t := by
  simpa using pwlPeriodicOrbit_eq_shift_on_Icc wuu wvu wuv wvv Iu Iv τ ε hΔ hcond 0
    (by simpa using ht)

/-- Global continuity of the patched eight-piece periodic orbit on `ℝ`. -/
theorem continuous_pwlPeriodicOrbit (wuu wvu wuv wvv Iu Iv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : ∀ i : Fin 8, 0 < Δ i) {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀) :
    Continuous (pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀) := by
  have hT : 0 < pwlPeriod Δ := pwlPeriod_pos hΔ
  have hcontBase := continuousOn_pwlBaseOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ U₀
  have hcontShift : ∀ m : ℤ,
      ContinuousOn (pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
        (Set.Icc ((m : ℝ) * pwlPeriod Δ) (((m + 1 : ℤ) : ℝ) * pwlPeriod Δ)) := fun m ↦
    (hcontBase.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
      dsimp only [Pi.sub_apply, id_eq]
      have hcast : (((m + 1 : ℤ) : ℝ)) = (m : ℝ) + 1 := by push_cast; rfl
      have hhi : s ≤ ((m : ℝ) + 1) * pwlPeriod Δ := hcast ▸ hs.2
      exact ⟨sub_nonneg.mpr hs.1, by linarith⟩).congr fun s hs ↦
      pwlPeriodicOrbit_eq_shift_on_Icc wuu wvu wuv wvv Iu Iv τ ε hΔ hcond m hs
  rw [continuous_iff_continuousAt]
  intro t
  set n : ℤ := ⌊t / pwlPeriod Δ⌋
  have hn_le : (n : ℝ) * pwlPeriod Δ ≤ t := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hn_lt : t < (((n + 1 : ℤ) : ℝ)) * pwlPeriod Δ := by
    have hcast : (((n + 1 : ℤ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast]; exact (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  rcases lt_or_eq_of_le hn_le with hgt | heq
  · exact (hcontShift n).continuousAt (Icc_mem_nhds hgt hn_lt)
  · have hcast : ((((n - 1) + 1 : ℤ) : ℝ)) = (n : ℝ) := by norm_cast; omega
    have hcongrL : ContinuousOn (pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
        (Set.Icc (((n - 1 : ℤ) : ℝ) * pwlPeriod Δ) ((n : ℝ) * pwlPeriod Δ)) := by
      have hsh := hcontShift (n - 1); rwa [hcast] at hsh
    have hltL : (((n - 1 : ℤ) : ℝ)) * pwlPeriod Δ < (n : ℝ) * pwlPeriod Δ :=
      mul_lt_mul_of_pos_right (by push_cast; linarith) hT
    have hltR : (n : ℝ) * pwlPeriod Δ < (((n + 1 : ℤ) : ℝ)) * pwlPeriod Δ := heq ▸ hn_lt
    rw [← heq, ← continuousWithinAt_univ, ← Set.Iic_union_Ici]
    exact ((hcongrL.continuousWithinAt ⟨hltL.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE hltL)).union
      (((hcontShift n).continuousWithinAt ⟨le_rfl, hltR.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hltR))

/-- On each open segment `(t_k, t_{k+1})` where the trajectory stays in `InPWLOrbitRegion ε k`,
`pwlPeriodicOrbit` solves `IsWCTransformedSol (pwlF ε)`. -/
theorem isWCTransformedSol_pwlPeriodicOrbit_of_mem_Ioo {wuu wvu wuv wvv Iu Iv τ ε : ℝ}
    (hε : 0 < ε) {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i) {U₀ : ℝ}
    (hcond : IsPWLPeriodicOrbitConditions wuu wvu wuv wvv Iu Iv τ ε Δ U₀)
    (k : Fin 8) (hk : IsUnit (pwlPieceMatrix wuu wvu wuv wvv τ ε k))
    (hreg : ∀ s ∈ Set.Icc 0 (Δ k),
      InPWLOrbitRegion ε k (pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k s))
    {t : ℝ} (ht : t ∈ Set.Ioo (pwlSwitchTime Δ k.1) (pwlSwitchTime Δ (k.1 + 1))) :
    IsWCTransformedSol (pwlF ε) wuu wvu wuv wvv Iu Iv τ
      (pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀) t := by
  have hk_nonneg : 0 ≤ pwlSwitchTime Δ k.1 := by
    simpa [pwlSwitchTime_zero] using pwlSwitchTime_mono hΔ (Nat.zero_le k.1)
  have hk_le : pwlSwitchTime Δ (k.1 + 1) ≤ pwlPeriod Δ := by
    rw [← pwlSwitchTime_eight Δ]; exact pwlSwitchTime_mono hΔ k.2
  have hsub_mem : t - pwlSwitchTime Δ k.1 ∈ Set.Icc 0 (Δ k) := by
    rw [pwlSwitchTime_succ_fin] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv_piece : HasDerivAt
      (fun s ↦ pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (s - pwlSwitchTime Δ k.1))
      (pwlPieceMatrix wuu wvu wuv wvv τ ε k *ᵥ
          pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (t - pwlSwitchTime Δ k.1) +
        pwlPieceShift wuu wvu wuv wvv Iu Iv τ k) t := by
    have hd := (hasDerivAt_affineExpSol hk (pwlPieceShift wuu wvu wuv wvv Iu Iv τ k)
      (pwlPieceStart wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k.1) (t - pwlSwitchTime Δ k.1)).scomp t
      ((hasDerivAt_id' t).sub_const (pwlSwitchTime Δ k.1))
    simp only [Function.comp_def, one_smul] at hd
    exact hd
  have hev : pwlPeriodicOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ =ᶠ[𝓝 t]
      fun s ↦ pwlPieceOrbit wuu wvu wuv wvv Iu Iv τ ε Δ U₀ k (s - pwlSwitchTime Δ k.1) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [pwlPeriodicOrbit_eq_baseOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ hcond
        ⟨hk_nonneg.trans hs.1.le, hs.2.le.trans hk_le⟩,
      pwlBaseOrbit_eq_pieceOrbit wuu wvu wuv wvv Iu Iv τ ε hΔ U₀ k ⟨hs.1.le, hs.2.le⟩]
  rw [isWCTransformedSol_pwlF_iff_of_inPWLOrbitRegion hε
    (by rw [hev.self_of_nhds]; exact hreg _ hsub_mem), hev.self_of_nhds]
  exact hderiv_piece.congr_of_eventuallyEq hev

end PeriodicOrbitPatching

end Papers.arxiv_1801_08366
