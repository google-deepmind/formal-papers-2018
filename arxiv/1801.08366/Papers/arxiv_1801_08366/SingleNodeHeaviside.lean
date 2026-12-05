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

public import PaperLib.Analysis.ODE.Filippov
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1801_08366.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Single-Node Wilson-Cowan Model with Heaviside Firing Rate

Formalization of Section 4 (4.1 and 4.2) of Coombes, Lai, Sayli, and Thul (`arXiv:1801.08366v1`):
switching manifolds, quadrants, nullclines, fixed points, Filippov convex sliding (with a repair
and counterexample to Eq. (4.17)), quadrant matrix-exponential trajectories, saltation matrices and
their `ε → 0⁺` limits, and nonsmooth Floquet exponents.

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`):
  - Eq. (4.1): `heavSigma1`, `heavSigma2`, `Dpp`, `Dpm`, `Dmm`, `Dmp`.
  - Eqs. (4.3)–(4.4): `uNullcline_*_iff`, `vNullcline_*_iff`, and fixed point
    `heavFixedPointMM_properties`.
  - Eq. (4.5): `mem_convexHull_pair_iff`.
  - Eq. (4.6): `bpp`, `bpm`, `bmm`, `bmp`, `heavFieldPP/PM/MM/MP`.
  - Eq. (4.7): `heavSlidingWeight_eq`.
  - Eq. (4.8): `heavQuadrantSol`, `eq_heavQuadrantSol_of_isWCTransformedSol`.
  - Eq. (4.9): `saltationMatrix`, `saltationMatrix_mulVec`, `det_saltationMatrix`.
  - Eqs. (4.10)–(4.11): `integral_strip_const_eq`, `tendsto_integral_strip_perturbation`,
    `tendsto_exp_strip_linear`, `tendsto_exp_strip_linear_eq_saltationK1`.
  - Eqs. (4.12)–(4.13): `saltationK1`..`saltationK4`,
    `saltationMatrix_eq_saltationK1`..`saltationMatrix_eq_saltationK4`.
  - Eqs. (4.14)–(4.16): `heavMonodromy`, `heavMonodromy_mulVec_eq_self`,
    `det_heavMonodromy`, `heavFloquetExponent`, `heavFloquetExponent_eq`.
  - Section 4.2, Eq. (4.17): `slidingV1`, `slidingV2`, `heavSlidingDecay_eq`,
    `heavSlidingVec_eq`, `sec42_sliding_erratum_counterexample`.

## Formalization Notes

* In Section 4.2 (`EJAM_2018_preprint.tex`, lines 694–700, Eq. (4.17)), the printed sliding ODE
  along `U = 0` writes `V`-drift `A_{22} - A_{11} w^{uv} / w^{uu}` and offset
  `b_s = -A_{12} I_u - A_{22} I_v + (A_{11} I_u + A_{12} I_v) w^{uv} / w^{uu}`. Applying Eq. (4.7)
  in Filippov's formula yields `A_{22} - A_{12} w^{uv} / w^{uu} = -τ⁻¹` and
  `b_s = -A_{21} I_u - A_{22} I_v + (A_{11} I_u + A_{12} I_v) w^{uv} / w^{uu}`
  (`heavSlidingVec_eq`, refuted in printed form by `sec42_sliding_erratum_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1801_08366

open Filter MeasureTheory Set Topology
open scoped Matrix Polynomial

/-! ### 1. Switching Manifolds, Quadrants, Nullclines & Fixed Point -/

section QuadrantsAndNullclines

/-- Switching manifold `Σ₁ = {(U, V) | U = 0}`. -/
def heavSigma1 : Set (Fin 2 → ℝ) := {y | y 0 = 0}

theorem heavSigma1_def : heavSigma1 = {y : Fin 2 → ℝ | y 0 = 0} := by rfl

@[simp] theorem mem_heavSigma1_iff {y : Fin 2 → ℝ} : y ∈ heavSigma1 ↔ y 0 = 0 := Iff.rfl

/-- Switching manifold `Σ₂ = {(U, V) | V = 0}`. -/
def heavSigma2 : Set (Fin 2 → ℝ) := {y | y 1 = 0}

theorem heavSigma2_def : heavSigma2 = {y : Fin 2 → ℝ | y 1 = 0} := by rfl

@[simp] theorem mem_heavSigma2_iff {y : Fin 2 → ℝ} : y ∈ heavSigma2 ↔ y 1 = 0 := Iff.rfl

/-- Closed first quadrant `D_{++} = {(U, V) | U ≥ 0, V ≥ 0}`. -/
def Dpp : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1}

theorem Dpp_def : Dpp = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1} := by rfl

@[simp] theorem mem_Dpp_iff {y : Fin 2 → ℝ} : y ∈ Dpp ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 := Iff.rfl

/-- Closed fourth quadrant `D_{+-} = {(U, V) | U ≥ 0, V ≤ 0}`. -/
def Dpm : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ y 1 ≤ 0}

theorem Dpm_def : Dpm = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 1 ≤ 0} := by rfl

@[simp] theorem mem_Dpm_iff {y : Fin 2 → ℝ} : y ∈ Dpm ↔ 0 ≤ y 0 ∧ y 1 ≤ 0 := Iff.rfl

/-- Closed third quadrant `D_{--} = {(U, V) | U ≤ 0, V ≤ 0}`. -/
def Dmm : Set (Fin 2 → ℝ) := {y | y 0 ≤ 0 ∧ y 1 ≤ 0}

theorem Dmm_def : Dmm = {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ y 1 ≤ 0} := by rfl

@[simp] theorem mem_Dmm_iff {y : Fin 2 → ℝ} : y ∈ Dmm ↔ y 0 ≤ 0 ∧ y 1 ≤ 0 := Iff.rfl

/-- Closed second quadrant `D_{-+} = {(U, V) | U ≤ 0, V ≥ 0}`. -/
def Dmp : Set (Fin 2 → ℝ) := {y | y 0 ≤ 0 ∧ 0 ≤ y 1}

theorem Dmp_def : Dmp = {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ 0 ≤ y 1} := by rfl

@[simp] theorem mem_Dmp_iff {y : Fin 2 → ℝ} : y ∈ Dmp ↔ y 0 ≤ 0 ∧ 0 ≤ y 1 := Iff.rfl

/-- Affine offset vector `b_{++} = [w^{uu} - w^{vu}/τ, w^{uv} - w^{vv}/τ]ᵀ`. -/
def bpp (wuu wvu wuv wvv τ : ℝ) : Fin 2 → ℝ := ![wuu - wvu / τ, wuv - wvv / τ]

theorem bpp_def (wuu wvu wuv wvv τ : ℝ) :
    bpp wuu wvu wuv wvv τ = ![wuu - wvu / τ, wuv - wvv / τ] := by rfl

/-- Affine offset vector `b_{+-} = [w^{uu}, w^{uv}]ᵀ`. -/
def bpm (wuu wuv : ℝ) : Fin 2 → ℝ := ![wuu, wuv]

theorem bpm_def (wuu wuv : ℝ) : bpm wuu wuv = ![wuu, wuv] := by rfl

/-- Affine offset vector `b_{--} = [0, 0]ᵀ`. -/
def bmm : Fin 2 → ℝ := ![0, 0]

theorem bmm_def : bmm = (![0, 0] : Fin 2 → ℝ) := by rfl

/-- Affine offset vector `b_{-+} = [-w^{vu}/τ, -w^{vv}/τ]ᵀ`. -/
def bmp (wvu wvv τ : ℝ) : Fin 2 → ℝ := ![-wvu / τ, -wvv / τ]

theorem bmp_def (wvu wvv τ : ℝ) : bmp wvu wvv τ = ![-wvu / τ, -wvv / τ] := by rfl

/-- `b_{++}` equals `(W J) *ᵥ [1, 1]ᵀ`. -/
theorem bpp_eq_mulVec (wuu wvu wuv wvv τ : ℝ) :
    bpp wuu wvu wuv wvv τ = (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![1, 1] := by
  ext i
  fin_cases i <;> simp [bpp_def, wcWeightMatrix_def, wcScaleMatrix_def] <;> ring

/-- `b_{+-}` equals `(W J) *ᵥ [1, 0]ᵀ`. -/
theorem bpm_eq_mulVec (wuu wvu wuv wvv τ : ℝ) :
    bpm wuu wuv = (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![1, 0] := by
  ext i
  fin_cases i <;> simp [bpm_def, wcWeightMatrix_def, wcScaleMatrix_def]

/-- `b_{--}` equals `(W J) *ᵥ [0, 0]ᵀ`. -/
theorem bmm_eq_mulVec (wuu wvu wuv wvv τ : ℝ) :
    bmm = (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![0, 0] := by
  ext i
  fin_cases i <;> simp [bmm_def, Matrix.mulVec, dotProduct]

/-- `b_{-+}` equals `(W J) *ᵥ [0, 1]ᵀ`. -/
theorem bmp_eq_mulVec (wuu wvu wuv wvv τ : ℝ) :
    bmp wvu wvv τ = (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![0, 1] := by
  ext i
  fin_cases i <;> simp [bmp_def, wcWeightMatrix_def, wcScaleMatrix_def] <;> ring

/-- Regional vector field `F_{++}(y) = A (y - [I_u, I_v]ᵀ) + b_{++}` on `D_{++}`. -/
def heavFieldPP (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bpp wuu wvu wuv wvv τ

theorem heavFieldPP_def (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    heavFieldPP wuu wvu wuv wvv Iu Iv τ y =
      wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bpp wuu wvu wuv wvv τ := by rfl

/-- Regional vector field `F_{+-}(y) = A (y - [I_u, I_v]ᵀ) + b_{+-}` on `D_{+-}`. -/
def heavFieldPM (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bpm wuu wuv

theorem heavFieldPM_def (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    heavFieldPM wuu wvu wuv wvv Iu Iv τ y =
      wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bpm wuu wuv := by rfl

/-- Regional vector field `F_{--}(y) = A (y - [I_u, I_v]ᵀ) + b_{--}` on `D_{--}`. -/
def heavFieldMM (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bmm

theorem heavFieldMM_def (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    heavFieldMM wuu wvu wuv wvv Iu Iv τ y =
      wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bmm := by rfl

/-- Regional vector field `F_{-+}(y) = A (y - [I_u, I_v]ᵀ) + b_{-+}` on `D_{-+}`. -/
def heavFieldMP (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bmp wvu wvv τ

theorem heavFieldMP_def (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    heavFieldMP wuu wvu wuv wvv Iu Iv τ y =
      wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv]) + bmp wvu wvv τ := by rfl

private lemma linear_nullcline_iff {a c d Iu Iv U V : ℝ} (ha : a ≠ 0) :
    c * (U - Iu) + a * (V - Iv) + d = 0 ↔ V = Iv - c * (U - Iu) / a + (-d) / a := by
  constructor
  · intro h
    have hmul : a * (V + c * (U - Iu) / a) = a * (Iv + (-d) / a) := by
      calc a * (V + c * (U - Iu) / a) = a * V + c * (U - Iu) := by
            rw [mul_add, mul_div_cancel₀ _ ha]
        _ = a * Iv + (-d) := by linarith
        _ = a * (Iv + (-d) / a) := by rw [mul_add, mul_div_cancel₀ _ ha]
    have heq : V + c * (U - Iu) / a = Iv + (-d) / a := mul_left_cancel₀ ha hmul
    linarith
  · intro hV; rw [hV]; field_simp [ha]; ring

/-- `U`-nullcline equation in `D_{++}` when `A_{01} ≠ 0`. -/
theorem uNullcline_pp_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 0 1 ≠ 0) :
    heavFieldPP wuu wvu wuv wvv Iu Iv τ ![U, V] 0 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 +
        (-wuu + wvu / τ) / wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by
  simp only [heavFieldPP_def, bpp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- `U`-nullcline equation in `D_{+-}` when `A_{01} ≠ 0`. -/
theorem uNullcline_pm_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 0 1 ≠ 0) :
    heavFieldPM wuu wvu wuv wvv Iu Iv τ ![U, V] 0 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 +
        (-wuu) / wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by
  simp only [heavFieldPM_def, bpm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact linear_nullcline_iff hA

/-- `U`-nullcline equation in `D_{--}` when `A_{01} ≠ 0`. -/
theorem uNullcline_mm_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 0 1 ≠ 0) :
    heavFieldMM wuu wvu wuv wvv Iu Iv τ ![U, V] 0 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by
  simp only [heavFieldMM_def, bmm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- `U`-nullcline equation in `D_{-+}` when `A_{01} ≠ 0`. -/
theorem uNullcline_mp_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 0 1 ≠ 0) :
    heavFieldMP wuu wvu wuv wvv Iu Iv τ ![U, V] 0 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 +
        (wvu / τ) / wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by
  simp only [heavFieldMP_def, bmp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- `V`-nullcline equation in `D_{++}` when `A_{11} ≠ 0`. -/
theorem vNullcline_pp_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 1 1 ≠ 0) :
    heavFieldPP wuu wvu wuv wvv Iu Iv τ ![U, V] 1 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 1 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 1 1 +
        (-wuv + wvv / τ) / wcTransformedMatrix wuu wvu wuv wvv τ 1 1 := by
  simp only [heavFieldPP_def, bpp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- `V`-nullcline equation in `D_{+-}` when `A_{11} ≠ 0`. -/
theorem vNullcline_pm_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 1 1 ≠ 0) :
    heavFieldPM wuu wvu wuv wvv Iu Iv τ ![U, V] 1 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 1 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 1 1 +
        (-wuv) / wcTransformedMatrix wuu wvu wuv wvv τ 1 1 := by
  simp only [heavFieldPM_def, bpm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact linear_nullcline_iff hA

/-- `V`-nullcline equation in `D_{--}` when `A_{11} ≠ 0`. -/
theorem vNullcline_mm_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 1 1 ≠ 0) :
    heavFieldMM wuu wvu wuv wvv Iu Iv τ ![U, V] 1 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 1 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 1 1 := by
  simp only [heavFieldMM_def, bmm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- `V`-nullcline equation in `D_{-+}` when `A_{11} ≠ 0`. -/
theorem vNullcline_mp_iff {wuu wvu wuv wvv Iu Iv τ U V : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 1 1 ≠ 0) :
    heavFieldMP wuu wvu wuv wvv Iu Iv τ ![U, V] 1 = 0 ↔
      V = Iv - wcTransformedMatrix wuu wvu wuv wvv τ 1 0 * (U - Iu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 1 1 +
        (wvv / τ) / wcTransformedMatrix wuu wvu wuv wvv τ 1 1 := by
  simp only [heavFieldMP_def, bmp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [linear_nullcline_iff hA]; ring_nf

/-- When `I_u < 0` and `I_v < 0`, `(I_u, I_v)` lies in `D_{--}`, is the unique zero of
`F_{--}` under `|W| ≠ 0` and `τ ≠ 0`, solves the Heaviside ODE, and has Jacobian `A` with
eigenvalues `-1` and `-τ⁻¹`. -/
theorem heavFixedPointMM_properties {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) (hIu : Iu < 0) (hIv : Iv < 0) :
    ![Iu, Iv] ∈ Dmm ∧
      (∀ y : Fin 2 → ℝ, heavFieldMM wuu wvu wuv wvv Iu Iv τ y = 0 ↔ y = ![Iu, Iv]) ∧
      (∀ t : ℝ, IsWCTransformedSol heavisideH wuu wvu wuv wvv Iu Iv τ (fun _ ↦ ![Iu, Iv]) t) ∧
      (wcTransformedMatrix wuu wvu wuv wvv τ).charpoly =
        (Polynomial.X + 1) * (Polynomial.X + Polynomial.C τ⁻¹) := by
  have hzero : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨⟨hIu.le, hIv.le⟩, ?_, ?_, charpoly_wcTransformedMatrix hW⟩
  · intro y
    have huA : IsUnit (wcTransformedMatrix wuu wvu wuv wvv τ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_wcTransformedMatrix hW hτ)
    refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; simp [heavFieldMM_def, bmm_def, hzero]⟩
    rw [heavFieldMM_def, bmm_def, hzero, add_zero] at hy
    have h0 : y - ![Iu, Iv] = 0 := by
      calc y - ![Iu, Iv] = ((wcTransformedMatrix wuu wvu wuv wvv τ)⁻¹ *
            wcTransformedMatrix wuu wvu wuv wvv τ) *ᵥ (y - ![Iu, Iv]) := by
              rw [Matrix.nonsing_inv_mul _ huA, Matrix.one_mulVec]
        _ = (wcTransformedMatrix wuu wvu wuv wvv τ)⁻¹ *ᵥ
            (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y - ![Iu, Iv])) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h0
  · intro t
    rw [isWCTransformedSol_def, sub_self, Matrix.mulVec_zero, zero_add]
    have hH : ![heavisideH ((![Iu, Iv] : Fin 2 → ℝ) 0),
        heavisideH ((![Iu, Iv] : Fin 2 → ℝ) 1)] = ![0, 0] := by
      simp [heavisideH_of_nonpos hIu.le, heavisideH_of_nonpos hIv.le]
    rw [hH, hzero, Matrix.mulVec_zero]
    exact hasDerivAt_const t _

end QuadrantsAndNullclines

/-! ### 2. Filippov Convex Extension & Section 4.2 Sliding Orbit (with Eq. (4.17) Repair) -/

section FilippovSliding

/-- Filippov's closed convex hull `κ • v₁ + (1 - κ) • v₂` (`κ ∈ [0, 1]`) equals
`convexHull ℝ {v₁, v₂}`. -/
theorem mem_convexHull_pair_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (v₁ v₂ w : E) :
    w ∈ convexHull ℝ ({v₁, v₂} : Set E) ↔
      ∃ κ ∈ Set.Icc (0 : ℝ) 1, w = κ • v₁ + (1 - κ) • v₂ := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨1 - θ, ⟨sub_nonneg.mpr h1, by linarith⟩, ?_⟩
    rw [sub_sub_cancel]
  · rintro ⟨κ, ⟨h0, h1⟩, rfl⟩
    refine ⟨1 - κ, ⟨sub_nonneg.mpr h1, by linarith⟩, ?_⟩
    dsimp only; rw [sub_sub_cancel]

private lemma proj0_heavFieldMM (wuu wvu wuv wvv Iu Iv τ V : ℝ) :
    LinearMap.proj (R := ℝ) (0 : Fin 2) (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) =
      -wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * V -
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv := by
  simp only [LinearMap.proj_apply, heavFieldMM_def, bmm_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma proj0_heavFieldPM (wuu wvu wuv wvv Iu Iv τ V : ℝ) :
    LinearMap.proj (R := ℝ) (0 : Fin 2) (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V]) =
      -wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * V -
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv + wuu := by
  simp only [LinearMap.proj_apply, heavFieldPM_def, bpm_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Filippov sliding weight `κ₂(V)` along `U = 0` when `w^{uu} ≠ 0`. -/
theorem heavSlidingWeight_eq {wuu wvu wuv wvv Iu Iv τ V : ℝ} (hw : wuu ≠ 0) :
    ODE.filippovWeight (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) =
      (wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu -
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * V +
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv) / wuu := by
  rw [ODE.filippovWeight_def, proj0_heavFieldMM, proj0_heavFieldPM]
  have hden :
      (-wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
          wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * V -
          wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv) -
        (-wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
          wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * V -
          wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv + wuu) = -wuu := by ring
  rw [hden]; field_simp [hw]; ring

/-- Lower sliding endpoint `V₁ = (A_{00} I_u + A_{01} I_v - w^{uu}) / A_{01}` along `U = 0`. -/
def slidingV1 (wuu wvu wuv wvv Iu Iv τ : ℝ) : ℝ :=
  let A := wcTransformedMatrix wuu wvu wuv wvv τ
  (A 0 0 * Iu + A 0 1 * Iv - wuu) / A 0 1

theorem slidingV1_def (wuu wvu wuv wvv Iu Iv τ : ℝ) :
    slidingV1 wuu wvu wuv wvv Iu Iv τ =
      (wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv - wuu) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by rfl

/-- Upper sliding endpoint `V₂ = V₁ + w^{uu} / A_{01}` along `U = 0`. -/
def slidingV2 (wuu wvu wuv wvv Iu Iv τ : ℝ) : ℝ :=
  slidingV1 wuu wvu wuv wvv Iu Iv τ + wuu / wcTransformedMatrix wuu wvu wuv wvv τ 0 1

theorem slidingV2_def (wuu wvu wuv wvv Iu Iv τ : ℝ) :
    slidingV2 wuu wvu wuv wvv Iu Iv τ =
      slidingV1 wuu wvu wuv wvv Iu Iv τ + wuu / wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by rfl

private lemma slidingV2_eq {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (hA : wcTransformedMatrix wuu wvu wuv wvv τ 0 1 ≠ 0) :
    slidingV2 wuu wvu wuv wvv Iu Iv τ =
      (wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv) /
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 := by
  rw [slidingV2_def, slidingV1_def]
  field_simp [hA]; ring

/-- Under `0 < A_{01}` and `0 < w^{uu}`, the Filippov sliding weight `κ₂(V)` lies in `[0, 1]`
if and only if `V ∈ [V₁, V₂]`. -/
theorem heavSlidingWeight_mem_Icc_iff {wuu wvu wuv wvv Iu Iv τ V : ℝ}
    (hA : 0 < wcTransformedMatrix wuu wvu wuv wvv τ 0 1) (hw : 0 < wuu) :
    ODE.filippovWeight (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) ∈ Set.Icc (0 : ℝ) 1 ↔
      V ∈ Set.Icc (slidingV1 wuu wvu wuv wvv Iu Iv τ) (slidingV2 wuu wvu wuv wvv Iu Iv τ) := by
  rw [heavSlidingWeight_eq hw.ne', Set.mem_Icc, Set.mem_Icc, slidingV2_eq hA.ne', slidingV1_def]
  set A00 := wcTransformedMatrix wuu wvu wuv wvv τ 0 0
  set A01 := wcTransformedMatrix wuu wvu wuv wvv τ 0 1
  constructor
  · rintro ⟨h0, h1⟩
    have hnum0 : 0 ≤ A00 * Iu - A01 * V + A01 * Iv :=
      ((div_nonneg_iff.mp h0).resolve_right fun h ↦ not_lt.mpr h.2 hw).1
    have hnum1 : A00 * Iu - A01 * V + A01 * Iv ≤ wuu := (div_le_one hw).mp h1
    exact ⟨(div_le_iff₀ hA).mpr (by linarith), (le_div_iff₀ hA).mpr (by linarith)⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : A00 * Iu + A01 * Iv - wuu ≤ V * A01 := (div_le_iff₀ hA).mp hlo
    have hhi' : V * A01 ≤ A00 * Iu + A01 * Iv := (le_div_iff₀ hA).mp hhi
    exact ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith)⟩

/-- Under `0 < A_{01}`, `(0, V)` lies in the Filippov escaping sliding regime along `U = 0`
if and only if `V ∈ (V₁, V₂)`. -/
theorem isFilippovEscaping_heav_iff {wuu wvu wuv wvv Iu Iv τ V : ℝ}
    (hA : 0 < wcTransformedMatrix wuu wvu wuv wvv τ 0 1) :
    ODE.IsFilippovEscaping (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) ↔
      V ∈ Set.Ioo (slidingV1 wuu wvu wuv wvv Iu Iv τ) (slidingV2 wuu wvu wuv wvv Iu Iv τ) := by
  rw [ODE.isFilippovEscaping_iff, proj0_heavFieldPM, proj0_heavFieldMM, Set.mem_Ioo,
    slidingV2_eq hA.ne', slidingV1_def, div_lt_iff₀ hA, lt_div_iff₀ hA]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Algebraic sliding decay identity `A_{11} - A_{01} w^{uv} / w^{uu} = -τ⁻¹` when
`|W| ≠ 0` and `w^{uu} ≠ 0`. -/
theorem heavSlidingDecay_eq {wuu wvu wuv wvv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hw : wuu ≠ 0) :
    wcTransformedMatrix wuu wvu wuv wvv τ 1 1 -
        wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * wuv / wuu = -τ⁻¹ := by
  rw [wcTransformedMatrix_eq hW, wcDet_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hd : wvu * wuv - wuu * wvv ≠ 0 := by rwa [wcDet_def] at hW
  field_simp [hd, hw]; ring

/-- Repaired Filippov sliding vector field along `U = 0` when `w^{uu} ≠ 0`:
`F_s(0, V) = [0, (A_{11} - A_{01} w^{uv}/w^{uu}) V + b_s]ᵀ` with
`b_s = -A_{10} I_u - A_{11} I_v + (A_{00} I_u + A_{01} I_v) w^{uv}/w^{uu}`. -/
theorem heavSlidingVec_eq {wuu wvu wuv wvv Iu Iv τ V : ℝ} (hw : wuu ≠ 0) :
    ODE.filippovSlidingVec (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) =
      ![0, (wcTransformedMatrix wuu wvu wuv wvv τ 1 1 -
          wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * wuv / wuu) * V +
        (-wcTransformedMatrix wuu wvu wuv wvv τ 1 0 * Iu -
          wcTransformedMatrix wuu wvu wuv wvv τ 1 1 * Iv +
          (wcTransformedMatrix wuu wvu wuv wvv τ 0 0 * Iu +
            wcTransformedMatrix wuu wvu wuv wvv τ 0 1 * Iv) * wuv / wuu)] := by
  rw [ODE.filippovSlidingVec_def, heavSlidingWeight_eq hw]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heavFieldPM_def,
      heavFieldMM_def, bpm_def, bmm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.sub_apply] <;>
    (field_simp [hw]; ring)

private lemma fig5_A_eq :
    wcTransformedMatrix 1 2 1 (1 / 4) (3 / 5) =
      Matrix.of ![![-(37 / 21), 16 / 21], ![-(2 / 21), -(19 / 21)]] := by
  have hW : wcDet 1 2 1 (1 / 4) ≠ 0 := by norm_num [wcDet_def]
  rw [wcTransformedMatrix_eq hW]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [wcDet_def]

/-- Counterexample refuting the printed Section 4.2 sliding ODE formula at the benchmark parameters
(`τ = 3/5`, `I_u = -1/20`, `I_v = -3/10`, `w^{uu} = 1`, `w^{vu} = 2`, `w^{uv} = 1`, `w^{vv} = 1/4`)
and interior sliding point `V = -1/5 ∈ (V₁, V₂)`: true `V`-drift slope is `-5/3 = -τ⁻¹` and sliding
velocity is `[0, -1/12]ᵀ`, whereas the printed formula gives `+18/21` and `-229/420`. -/
theorem sec42_sliding_erratum_counterexample :
    let wuu : ℝ := 1; let wvu : ℝ := 2; let wuv : ℝ := 1; let wvv : ℝ := 1 / 4
    let Iu : ℝ := -(1 / 20); let Iv : ℝ := -(3 / 10); let τ : ℝ := 3 / 5; let V : ℝ := -(1 / 5)
    let A := wcTransformedMatrix wuu wvu wuv wvv τ
    let printedSlope := A 1 1 - A 0 0 * wuv / wuu
    let printedConst := -A 0 1 * Iu - A 1 1 * Iv + (A 0 0 * Iu + A 0 1 * Iv) * wuv / wuu
    V ∈ Set.Ioo (slidingV1 wuu wvu wuv wvv Iu Iv τ) (slidingV2 wuu wvu wuv wvv Iu Iv τ) ∧
      ODE.IsFilippovEscaping (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) ∧
      A 1 1 - A 0 1 * wuv / wuu = -(5 / 3) ∧ printedSlope = 18 / 21 ∧
      ODE.filippovSlidingVec (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) = ![0, -(1 / 12)] ∧
      printedSlope * V + printedConst = -(229 / 420) ∧
      ODE.filippovSlidingVec (LinearMap.proj (0 : Fin 2))
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ ![0, V])
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ ![0, V]) 1 ≠ printedSlope * V + printedConst := by
  dsimp only
  have hW : wcDet 1 2 1 (1 / 4) ≠ 0 := by norm_num [wcDet_def]
  have hA01 : 0 < wcTransformedMatrix 1 2 1 (1 / 4) (3 / 5) 0 1 := by rw [fig5_A_eq]; norm_num
  have hVmem : -(1 / 5 : ℝ) ∈ Set.Ioo (slidingV1 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5))
      (slidingV2 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5)) := by
    rw [Set.mem_Ioo, slidingV2_def, slidingV1_def, fig5_A_eq]; norm_num
  refine ⟨hVmem, (isFilippovEscaping_heav_iff hA01).mpr hVmem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heavSlidingDecay_eq hW (by norm_num)]; norm_num
  · rw [fig5_A_eq]; norm_num
  · rw [heavSlidingVec_eq (by norm_num), fig5_A_eq]; ext i; fin_cases i <;> norm_num
  · rw [fig5_A_eq]; norm_num
  · rw [heavSlidingVec_eq (by norm_num), fig5_A_eq]; norm_num

end FilippovSliding

/-! ### 3. Quadrant Matrix-Exponential Solution -/

section QuadrantMatrixExp

/-- Closed-form matrix-exponential trajectory on a quadrant with constant Heaviside state
`(hU, hV)`. -/
def heavQuadrantSol (wuu wvu wuv wvv Iu Iv τ hU hV : ℝ)
    (y₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  let A := wcTransformedMatrix wuu wvu wuv wvv τ
  let W := wcWeightMatrix wuu wvu wuv wvv
  let J := wcScaleMatrix τ
  NormedSpace.exp (t • A) *ᵥ y₀ +
    (1 - NormedSpace.exp (t • A)) *ᵥ (![Iu, Iv] - A⁻¹ *ᵥ ((W * J) *ᵥ ![hU, hV]))

theorem heavQuadrantSol_def (wuu wvu wuv wvv Iu Iv τ hU hV : ℝ) (y₀ : Fin 2 → ℝ) (t : ℝ) :
    heavQuadrantSol wuu wvu wuv wvv Iu Iv τ hU hV y₀ t =
      let A := wcTransformedMatrix wuu wvu wuv wvv τ
      let W := wcWeightMatrix wuu wvu wuv wvv
      let J := wcScaleMatrix τ
      NormedSpace.exp (t • A) *ᵥ y₀ +
        (1 - NormedSpace.exp (t • A)) *ᵥ (![Iu, Iv] - A⁻¹ *ᵥ ((W * J) *ᵥ ![hU, hV])) := by rfl

@[simp] theorem heavQuadrantSol_zero (wuu wvu wuv wvv Iu Iv τ hU hV : ℝ) (y₀ : Fin 2 → ℝ) :
    heavQuadrantSol wuu wvu wuv wvv Iu Iv τ hU hV y₀ 0 = y₀ := by
  simp [heavQuadrantSol_def, NormedSpace.exp_zero]

/-- Equivalence between `heavQuadrantSol` and `affineExpSol` when `|W| ≠ 0` and `τ ≠ 0`. -/
theorem heavQuadrantSol_eq_affineExpSol {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) (hU hV : ℝ) (y₀ : Fin 2 → ℝ) (t : ℝ) :
    heavQuadrantSol wuu wvu wuv wvv Iu Iv τ hU hV y₀ t =
      affineExpSol (wcTransformedMatrix wuu wvu wuv wvv τ)
        (-wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ ![Iu, Iv] +
          (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![hU, hV]) y₀ t := by
  set A := wcTransformedMatrix wuu wvu wuv wvv τ
  set W := wcWeightMatrix wuu wvu wuv wvv
  set J := wcScaleMatrix τ
  have huA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_wcTransformedMatrix hW hτ)
  have hcomm : A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A :=
    ((Commute.refl A).smul_right t).exp_right.eq
  have hcomm_inv : A⁻¹ * (NormedSpace.exp (t • A) - 1) = (NormedSpace.exp (t • A) - 1) * A⁻¹ := by
    calc A⁻¹ * (NormedSpace.exp (t • A) - 1)
          = A⁻¹ * ((NormedSpace.exp (t • A) - 1) * (A * A⁻¹)) := by
              rw [Matrix.mul_nonsing_inv _ huA, Matrix.mul_one]
      _ = A⁻¹ * (((NormedSpace.exp (t • A) - 1) * A) * A⁻¹) := by
              rw [Matrix.mul_assoc]
      _ = A⁻¹ * ((A * (NormedSpace.exp (t • A) - 1)) * A⁻¹) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
      _ = ((A⁻¹ * A) * (NormedSpace.exp (t • A) - 1)) * A⁻¹ := by
              simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp (t • A) - 1) * A⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ huA, Matrix.one_mul]
  rw [heavQuadrantSol_def, affineExpSol_def]
  dsimp only; congr 1
  change (1 - NormedSpace.exp (t • A)) *ᵥ (![Iu, Iv] - A⁻¹ *ᵥ ((W * J) *ᵥ ![hU, hV])) =
    A⁻¹ *ᵥ ((NormedSpace.exp (t • A) - 1) *ᵥ (-A *ᵥ ![Iu, Iv] + (W * J) *ᵥ ![hU, hV]))
  have hpart1 : (1 - NormedSpace.exp (t • A)) *ᵥ ![Iu, Iv] =
      A⁻¹ *ᵥ ((NormedSpace.exp (t • A) - 1) *ᵥ (-A *ᵥ ![Iu, Iv])) := by
    calc (1 - NormedSpace.exp (t • A)) *ᵥ ![Iu, Iv]
          = -(NormedSpace.exp (t • A) - 1) *ᵥ ![Iu, Iv] := by rw [← neg_sub]
      _ = (-(NormedSpace.exp (t • A) - 1) * (A⁻¹ * A)) *ᵥ ![Iu, Iv] := by
            rw [Matrix.nonsing_inv_mul _ huA, Matrix.mul_one]
      _ = ((NormedSpace.exp (t • A) - 1) * A⁻¹ * (-A)) *ᵥ ![Iu, Iv] := by
            congr 1; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = (A⁻¹ * (NormedSpace.exp (t • A) - 1) * (-A)) *ᵥ ![Iu, Iv] := by rw [← hcomm_inv]
      _ = A⁻¹ *ᵥ ((NormedSpace.exp (t • A) - 1) *ᵥ (-A *ᵥ ![Iu, Iv])) := by
            simp only [← Matrix.mulVec_mulVec]
  have hpart2 : -((1 - NormedSpace.exp (t • A)) *ᵥ (A⁻¹ *ᵥ ((W * J) *ᵥ ![hU, hV]))) =
      A⁻¹ *ᵥ ((NormedSpace.exp (t • A) - 1) *ᵥ ((W * J) *ᵥ ![hU, hV])) := by
    calc -((1 - NormedSpace.exp (t • A)) *ᵥ (A⁻¹ *ᵥ ((W * J) *ᵥ ![hU, hV])))
          = ((NormedSpace.exp (t • A) - 1) * A⁻¹) *ᵥ ((W * J) *ᵥ ![hU, hV]) := by
              rw [← neg_sub (NormedSpace.exp (t • A)) 1, Matrix.neg_mulVec, neg_neg,
                Matrix.mulVec_mulVec]
      _ = (A⁻¹ * (NormedSpace.exp (t • A) - 1)) *ᵥ ((W * J) *ᵥ ![hU, hV]) := by rw [← hcomm_inv]
      _ = A⁻¹ *ᵥ ((NormedSpace.exp (t • A) - 1) *ᵥ ((W * J) *ᵥ ![hU, hV])) := by
            rw [← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub, sub_eq_add_neg, hpart1, hpart2, ← Matrix.mulVec_add, ← Matrix.mulVec_add]

/-- Uniqueness of the matrix-exponential quadrant solution on any order-connected interval `J`
containing `0` where `heavisideH (y s 0) = hU` and `heavisideH (y s 1) = hV`. -/
theorem eq_heavQuadrantSol_of_isWCTransformedSol {wuu wvu wuv wvv Iu Iv τ hU hV : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {y : ℝ → Fin 2 → ℝ} (y₀ : Fin 2 → ℝ) (hy0 : y 0 = y₀)
    (hH : ∀ s ∈ J, heavisideH (y s 0) = hU ∧ heavisideH (y s 1) = hV)
    (hy : ∀ s ∈ J, IsWCTransformedSol heavisideH wuu wvu wuv wvv Iu Iv τ y s)
    {t : ℝ} (ht : t ∈ J) :
    y t = heavQuadrantSol wuu wvu wuv wvv Iu Iv τ hU hV y₀ t := by
  rw [heavQuadrantSol_eq_affineExpSol hW hτ]
  refine eq_affineExpSol_of_hasDerivWithinAt (isUnit_wcTransformedMatrix hW hτ) _ y₀ hJ h0 hy0
    (fun s hs ↦ ?_) ht
  have hsol := hy s hs
  rw [isWCTransformedSol_def] at hsol
  obtain ⟨hU', hV'⟩ := hH s hs
  convert hsol.hasDerivWithinAt (s := J) using 1
  rw [hU', hV', Matrix.mulVec_sub, Matrix.neg_mulVec]; abel

end QuadrantMatrixExp

/-! ### 4. Saltation Matrices, Equivalence & Exact `ε → 0⁺` Limit -/

section SaltationMatrices

/-- General saltation matrix `K = I + (n ⬝ᵥ v⁻)⁻¹ (v⁺ - v⁻) nᵀ` across a switching manifold
with normal `n`. -/
def saltationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vMinus vPlus n : ι → ℝ) : Matrix ι ι ℝ :=
  1 + (n ⬝ᵥ vMinus)⁻¹ • Matrix.vecMulVec (vPlus - vMinus) n

theorem saltationMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (vMinus vPlus n : ι → ℝ) :
    saltationMatrix vMinus vPlus n =
      1 + (n ⬝ᵥ vMinus)⁻¹ • Matrix.vecMulVec (vPlus - vMinus) n := by rfl

/-- Velocity transport identity `K v⁻ = v⁺` across a transverse switching (`n ⬝ᵥ v⁻ ≠ 0`). -/
theorem saltationMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vMinus vPlus n : ι → ℝ} (hn : n ⬝ᵥ vMinus ≠ 0) :
    saltationMatrix vMinus vPlus n *ᵥ vMinus = vPlus := by
  rw [saltationMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
    add_sub_cancel]

/-- Perturbations tangent to the switching manifold (`n ⬝ᵥ w = 0`) are fixed by `K`. -/
theorem saltationMatrix_mulVec_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vMinus vPlus : ι → ℝ) {n w : ι → ℝ} (hw : n ⬝ᵥ w = 0) :
    saltationMatrix vMinus vPlus n *ᵥ w = w := by
  rw [saltationMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hw, op_smul_eq_smul, zero_smul, smul_zero, add_zero]

/-- Saltation matrix `K₁ = I₂ - udot⁻¹ W J diag(1, 0)` for `D_{++} → D_{-+}` across `U = 0`. -/
def saltationK1 (wuu wvu wuv wvv τ udot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - udot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)

theorem saltationK1_def (wuu wvu wuv wvv τ udot : ℝ) :
    saltationK1 wuu wvu wuv wvv τ udot =
      1 - udot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
        Matrix.single 0 0 1) := by rfl

/-- Saltation matrix `K₂ = I₂ - vdot⁻¹ W J diag(0, 1)` for `D_{-+} → D_{--}` across `V = 0`. -/
def saltationK2 (wuu wvu wuv wvv τ vdot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - vdot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 1 1 1)

theorem saltationK2_def (wuu wvu wuv wvv τ vdot : ℝ) :
    saltationK2 wuu wvu wuv wvv τ vdot =
      1 - vdot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
        Matrix.single 1 1 1) := by rfl

/-- Saltation matrix `K₃ = I₂ + udot⁻¹ W J diag(1, 0)` for `D_{--} → D_{+-}` across `U = 0`. -/
def saltationK3 (wuu wvu wuv wvv τ udot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + udot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)

theorem saltationK3_def (wuu wvu wuv wvv τ udot : ℝ) :
    saltationK3 wuu wvu wuv wvv τ udot =
      1 + udot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
        Matrix.single 0 0 1) := by rfl

/-- Saltation matrix `K₄ = I₂ + vdot⁻¹ W J diag(0, 1)` for `D_{+-} → D_{++}` across `V = 0`. -/
def saltationK4 (wuu wvu wuv wvv τ vdot : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + vdot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 1 1 1)

theorem saltationK4_def (wuu wvu wuv wvv τ vdot : ℝ) :
    saltationK4 wuu wvu wuv wvv τ vdot =
      1 + vdot⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
        Matrix.single 1 1 1) := by rfl

private lemma vecMulVec_mulVec_single0 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.vecMulVec (M *ᵥ ![1, 0]) ![1, 0] = M * Matrix.single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]

private lemma vecMulVec_mulVec_single1 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.vecMulVec (M *ᵥ ![0, 1]) ![0, 1] = M * Matrix.single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]

/-- Equivalence of `saltationMatrix` across `D_{++} → D_{-+}` with `K₁`. -/
theorem saltationMatrix_eq_saltationK1 (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    saltationMatrix (heavFieldPP wuu wvu wuv wvv Iu Iv τ y)
        (heavFieldMP wuu wvu wuv wvv Iu Iv τ y) ![1, 0] =
      saltationK1 wuu wvu wuv wvv τ (heavFieldPP wuu wvu wuv wvv Iu Iv τ y 0) := by
  have hdiff : heavFieldMP wuu wvu wuv wvv Iu Iv τ y - heavFieldPP wuu wvu wuv wvv Iu Iv τ y =
      -((wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![1, 0]) := by
    rw [heavFieldMP_def, heavFieldPP_def, bmp_eq_mulVec, bpp_eq_mulVec, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub, ← Matrix.mulVec_neg]; congr 1
    ext i; fin_cases i <;> simp
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ heavFieldPP wuu wvu wuv wvv Iu Iv τ y =
      heavFieldPP wuu wvu wuv wvv Iu Iv τ y 0 := by simp [dotProduct, Fin.sum_univ_two]
  rw [saltationMatrix_def, saltationK1_def, hdot, hdiff, Matrix.neg_vecMulVec,
    vecMulVec_mulVec_single0, smul_neg, ← sub_eq_add_neg]

/-- Equivalence of `saltationMatrix` across `D_{-+} → D_{--}` with `K₂`. -/
theorem saltationMatrix_eq_saltationK2 (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    saltationMatrix (heavFieldMP wuu wvu wuv wvv Iu Iv τ y)
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ y) ![0, 1] =
      saltationK2 wuu wvu wuv wvv τ (heavFieldMP wuu wvu wuv wvv Iu Iv τ y 1) := by
  have hdiff : heavFieldMM wuu wvu wuv wvv Iu Iv τ y - heavFieldMP wuu wvu wuv wvv Iu Iv τ y =
      -((wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![0, 1]) := by
    rw [heavFieldMM_def, heavFieldMP_def, bmm_eq_mulVec, bmp_eq_mulVec, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub, ← Matrix.mulVec_neg]; congr 1
    ext i; fin_cases i <;> simp
  have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ heavFieldMP wuu wvu wuv wvv Iu Iv τ y =
      heavFieldMP wuu wvu wuv wvv Iu Iv τ y 1 := by simp [dotProduct, Fin.sum_univ_two]
  rw [saltationMatrix_def, saltationK2_def, hdot, hdiff, Matrix.neg_vecMulVec,
    vecMulVec_mulVec_single1, smul_neg, ← sub_eq_add_neg]

/-- Equivalence of `saltationMatrix` across `D_{--} → D_{+-}` with `K₃`. -/
theorem saltationMatrix_eq_saltationK3 (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    saltationMatrix (heavFieldMM wuu wvu wuv wvv Iu Iv τ y)
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ y) ![1, 0] =
      saltationK3 wuu wvu wuv wvv τ (heavFieldMM wuu wvu wuv wvv Iu Iv τ y 0) := by
  have hdiff : heavFieldPM wuu wvu wuv wvv Iu Iv τ y - heavFieldMM wuu wvu wuv wvv Iu Iv τ y =
      (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![1, 0] := by
    rw [heavFieldPM_def, heavFieldMM_def, bpm_eq_mulVec, bmm_eq_mulVec, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub]; congr 1
    ext i; fin_cases i <;> simp
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ heavFieldMM wuu wvu wuv wvv Iu Iv τ y =
      heavFieldMM wuu wvu wuv wvv Iu Iv τ y 0 := by simp [dotProduct, Fin.sum_univ_two]
  rw [saltationMatrix_def, saltationK3_def, hdot, hdiff, vecMulVec_mulVec_single0]

/-- Equivalence of `saltationMatrix` across `D_{+-} → D_{++}` with `K₄`. -/
theorem saltationMatrix_eq_saltationK4 (wuu wvu wuv wvv Iu Iv τ : ℝ) (y : Fin 2 → ℝ) :
    saltationMatrix (heavFieldPM wuu wvu wuv wvv Iu Iv τ y)
        (heavFieldPP wuu wvu wuv wvv Iu Iv τ y) ![0, 1] =
      saltationK4 wuu wvu wuv wvv τ (heavFieldPM wuu wvu wuv wvv Iu Iv τ y 1) := by
  have hdiff : heavFieldPP wuu wvu wuv wvv Iu Iv τ y - heavFieldPM wuu wvu wuv wvv Iu Iv τ y =
      (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![0, 1] := by
    rw [heavFieldPP_def, heavFieldPM_def, bpp_eq_mulVec, bpm_eq_mulVec, add_sub_add_left_eq_sub,
      ← Matrix.mulVec_sub]; congr 1
    ext i; fin_cases i <;> simp
  have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ heavFieldPM wuu wvu wuv wvv Iu Iv τ y =
      heavFieldPM wuu wvu wuv wvv Iu Iv τ y 1 := by simp [dotProduct, Fin.sum_univ_two]
  rw [saltationMatrix_def, saltationK4_def, hdot, hdiff, vecMulVec_mulVec_single1]

/-- Rank-one strip generator `M₁ = W J diag(1, 0)` satisfies `M₁² = w^{uu} • M₁`. -/
theorem rankOneStripMatrix_sq (wuu wvu wuv wvv τ : ℝ) :
    (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) ^ 2 =
      wuu • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, wcWeightMatrix_apply, wcScaleMatrix_apply,
      Matrix.single_apply]; ring

private lemma pow_rankOneStripMatrix (wuu wvu wuv wvv τ : ℝ) (k : ℕ) :
    (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) ^ (k + 1) =
      (wuu ^ k) • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, ← sq, rankOneStripMatrix_sq, smul_smul, pow_succ']
      ring_nf

/-- Closed-form matrix exponential of `s • (W J diag(1, 0))` for `w^{uu} ≠ 0`:
`exp(s M₁) = I₂ + ((exp(s w^{uu}) - 1) / w^{uu}) • M₁`. -/
theorem exp_smul_rankOneStripMatrix {wuu wvu wuv wvv τ : ℝ} (hw : wuu ≠ 0) (s : ℝ) :
    NormedSpace.exp
        (s • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)) =
      1 + ((Real.exp (s * wuu) - 1) / wuu) •
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) := by
  set M := wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1
  ext i j
  have hsum1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (s * wuu) ^ k) (Real.exp (s * wuu)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (s * wuu)
  have hsum2 : HasSum (fun m : ℕ ↦ ((m + 1).factorial⁻¹ : ℚ) • (s * wuu) ^ (m + 1))
      (Real.exp (s * wuu) - 1) := by
    simpa using (hasSum_nat_add_iff'
      (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (s * wuu) ^ k) 1).mpr hsum1
  have hsum3 := hsum2.mul_right (wuu⁻¹ * M i j)
  have hsumM := (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • M) ^ k) i j) 1).mpr
    (Matrix.exp_series_hasSum_exp_apply (s • M) i j)
  have hterm :
      (fun m : ℕ ↦ ((m + 1).factorial⁻¹ : ℚ) • (s * wuu) ^ (m + 1) * (wuu⁻¹ * M i j)) =
      (fun m : ℕ ↦ ((m + 1).factorial⁻¹ : ℚ) • ((s • M) ^ (m + 1)) i j) := by
    funext m
    rw [smul_pow, pow_rankOneStripMatrix]
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def, mul_pow]
    field_simp [hw]; ring
  rw [hterm] at hsum3
  have heq := hsumM.unique hsum3
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Matrix.one_apply, sub_eq_iff_eq_add] at heq
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, heq]
  ring

/-- When `w^{uu} = 0`, `M₁² = 0` and `exp(s M₁) = I₂ + s • M₁`. -/
theorem exp_smul_rankOneStripMatrix_of_zero {wuu wvu wuv wvv τ : ℝ} (hw : wuu = 0) (s : ℝ) :
    NormedSpace.exp
        (s • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)) =
      1 + s • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) := by
  set M := wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1
  ext i j
  have hsumM := (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • M) ^ k) i j) 2).mpr
    (Matrix.exp_series_hasSum_exp_apply (s • M) i j)
  have hzero : (fun m : ℕ ↦ ((m + 2).factorial⁻¹ : ℚ) • ((s • M) ^ (m + 2)) i j) = 0 := by
    funext m
    have hp : M ^ (m + 2) = 0 := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_rankOneStripMatrix, hw,
        zero_pow (Nat.succ_ne_zero m), zero_smul]
    simp [smul_pow, hp]
  rw [hzero] at hsumM
  have heq := hsumM.unique hasSum_zero
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at heq
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, heq]

/-- For a constant perturbation `δY₀` and any `ε ≠ 0`, `udot ≠ 0`, the strip integral over
`[T, T - ε / udot]` equals `K₁ δY₀ - δY₀` identically. -/
theorem integral_strip_const_eq (wuu wvu wuv wvv τ T : ℝ)
    {ε udot : ℝ} (hε : ε ≠ 0) (hudot : udot ≠ 0) (δY₀ : Fin 2 → ℝ) :
    (∫ _t in T..(T + (-ε / udot)),
        (ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)) *ᵥ δY₀) =
      saltationK1 wuu wvu wuv wvv τ udot *ᵥ δY₀ - δY₀ := by
  rw [intervalIntegral.integral_const, add_sub_cancel_left, Matrix.smul_mulVec, smul_smul,
    show (-ε / udot) * ε⁻¹ = -udot⁻¹ by field_simp [hε, hudot],
    saltationK1_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    sub_sub_cancel_left, neg_smul]

/-- For any continuous perturbation `δY`, the strip integral over `[T, T - ε / udot]`
converges as `ε → 0⁺` to `K₁ δY(T) - δY(T)`. -/
theorem tendsto_integral_strip_perturbation (wuu wvu wuv wvv τ T udot : ℝ)
    {δY : ℝ → Fin 2 → ℝ} (hδY : Continuous δY) :
    Tendsto
      (fun ε ↦ ∫ t in T..(T + (-ε / udot)),
        (ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)) *ᵥ δY t)
      (𝓝[>] 0)
      (𝓝 (saltationK1 wuu wvu wuv wvv τ udot *ᵥ δY T - δY T)) := by
  set M := wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1
  let g : ℝ → Fin 2 → ℝ := fun t ↦ M *ᵥ δY t
  have hg : Continuous g := by
    rw [continuous_pi_iff]; intro i; simp only [g, Matrix.mulVec, dotProduct]; fun_prop
  let F : ℝ → Fin 2 → ℝ := fun x ↦ ∫ t in T..x, g t
  have hF : HasDerivAt F (g T) T :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable T T)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hh : HasDerivAt (fun ε : ℝ ↦ T + (-ε / udot)) (-udot⁻¹) 0 := by
    have hd : HasDerivAt (fun ε : ℝ ↦ (-udot⁻¹) * ε) (-udot⁻¹) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-udot⁻¹)
    convert hd.const_add T using 1; ext ε; ring
  have hcomp : HasDerivAt (fun ε : ℝ ↦ F (T + (-ε / udot))) ((-udot⁻¹) • g T) 0 := by
    simpa [Function.comp_def] using hF.scomp_of_eq (0 : ℝ) hh (by simp)
  have hslope := hcomp.tendsto_slope_zero
  simp only [F, g, zero_add, neg_zero, zero_div, add_zero, intervalIntegral.integral_same,
    sub_zero] at hslope
  have hlim : (-udot⁻¹) • (M *ᵥ δY T) = saltationK1 wuu wvu wuv wvv τ udot *ᵥ δY T - δY T := by
    rw [saltationK1_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      sub_sub_cancel_left, neg_smul]
  rw [← hlim]
  refine (hslope.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hfun : (fun t ↦ (ε⁻¹ • M) *ᵥ δY t) = (fun t ↦ ε⁻¹ • (M *ᵥ δY t)) := by
    funext t; rw [Matrix.smul_mulVec]
  rw [hfun, intervalIntegral.integral_smul]

/-- Exact `ε → 0⁺` matrix-exponential limit along the linearized strip transit time
`t₁(ε) = -ε / udot`. -/
theorem tendsto_exp_strip_linear (wuu wvu wuv wvv τ : ℝ) {udot : ℝ} (hudot : udot ≠ 0) :
    Tendsto
      (fun ε ↦ NormedSpace.exp ((-ε / udot) •
        (ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) +
          wcTransformedMatrix wuu wvu wuv wvv τ)))
      (𝓝[>] 0)
      (𝓝 (NormedSpace.exp ((-udot⁻¹) •
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)))) := by
  set M := wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1
  set A := wcTransformedMatrix wuu wvu wuv wvv τ
  have hcont : Continuous
      (fun ε : ℝ ↦ NormedSpace.exp ((-udot⁻¹) • M + (-ε / udot) • A)) := by
    open scoped Matrix.Norms.Operator in
    have hinner : Continuous (fun ε : ℝ ↦ (-udot⁻¹) • M + (-ε / udot) • A) :=
      continuous_const.add ((continuous_neg.div_const udot).smul continuous_const)
    exact NormedSpace.exp_continuous.comp hinner
  have h0 : Tendsto (fun ε : ℝ ↦ NormedSpace.exp ((-udot⁻¹) • M + (-ε / udot) • A))
      (𝓝[>] 0) (𝓝 (NormedSpace.exp ((-udot⁻¹) • M))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  congr 1
  rw [smul_add, smul_smul, show (-ε / udot) * ε⁻¹ = -udot⁻¹ by field_simp [hε.ne', hudot]]

/-- When `w^{uu} = 0`, the `ε → 0⁺` matrix-exponential limit along `t₁(ε) = -ε / udot` coincides
with `K₁`. -/
theorem tendsto_exp_strip_linear_eq_saltationK1 {wuu wvu wuv wvv τ udot : ℝ}
    (hw : wuu = 0) (hudot : udot ≠ 0) :
    Tendsto
      (fun ε ↦ NormedSpace.exp ((-ε / udot) •
        (ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) +
          wcTransformedMatrix wuu wvu wuv wvv τ)))
      (𝓝[>] 0)
      (𝓝 (saltationK1 wuu wvu wuv wvv τ udot)) := by
  have h := tendsto_exp_strip_linear wuu wvu wuv wvv τ hudot
  rwa [exp_smul_rankOneStripMatrix_of_zero hw, neg_smul, ← sub_eq_add_neg,
    ← saltationK1_def] at h

end SaltationMatrices

/-! ### 5. Saltation Determinants, Monodromy & Nonsmooth Floquet Exponent -/

section NonsmoothFloquet

/-- Determinant identity `det K = (n ⬝ᵥ v⁺) / (n ⬝ᵥ v⁻)` via `Matrix.det_add_vecMulVec`. -/
theorem det_saltationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {vMinus vPlus n : ι → ℝ} (hn : n ⬝ᵥ vMinus ≠ 0) :
    (saltationMatrix vMinus vPlus n).det = (n ⬝ᵥ vPlus) / (n ⬝ᵥ vMinus) := by
  rw [saltationMatrix_def, (Matrix.smul_vecMulVec _ _ _).symm,
    Matrix.det_add_vecMulVec isUnit_one]
  simp only [Matrix.det_one, one_mul, inv_one, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sub]
  field_simp [hn]; ring

/-- Determinant of `K₁` across `D_{++} → D_{-+}`. -/
theorem det_saltationK1 {wuu wvu wuv wvv Iu Iv τ : ℝ} {y : Fin 2 → ℝ}
    (hu : heavFieldPP wuu wvu wuv wvv Iu Iv τ y 0 ≠ 0) :
    (saltationK1 wuu wvu wuv wvv τ (heavFieldPP wuu wvu wuv wvv Iu Iv τ y 0)).det =
      heavFieldMP wuu wvu wuv wvv Iu Iv τ y 0 / heavFieldPP wuu wvu wuv wvv Iu Iv τ y 0 := by
  rw [← saltationMatrix_eq_saltationK1 wuu wvu wuv wvv Iu Iv τ y,
    det_saltationMatrix (by simpa [dotProduct, Fin.sum_univ_two] using hu)]
  simp [dotProduct, Fin.sum_univ_two]

/-- Determinant of `K₂` across `D_{-+} → D_{--}`. -/
theorem det_saltationK2 {wuu wvu wuv wvv Iu Iv τ : ℝ} {y : Fin 2 → ℝ}
    (hv : heavFieldMP wuu wvu wuv wvv Iu Iv τ y 1 ≠ 0) :
    (saltationK2 wuu wvu wuv wvv τ (heavFieldMP wuu wvu wuv wvv Iu Iv τ y 1)).det =
      heavFieldMM wuu wvu wuv wvv Iu Iv τ y 1 / heavFieldMP wuu wvu wuv wvv Iu Iv τ y 1 := by
  rw [← saltationMatrix_eq_saltationK2 wuu wvu wuv wvv Iu Iv τ y,
    det_saltationMatrix (by simpa [dotProduct, Fin.sum_univ_two] using hv)]
  simp [dotProduct, Fin.sum_univ_two]

/-- Determinant of `K₃` across `D_{--} → D_{+-}`. -/
theorem det_saltationK3 {wuu wvu wuv wvv Iu Iv τ : ℝ} {y : Fin 2 → ℝ}
    (hu : heavFieldMM wuu wvu wuv wvv Iu Iv τ y 0 ≠ 0) :
    (saltationK3 wuu wvu wuv wvv τ (heavFieldMM wuu wvu wuv wvv Iu Iv τ y 0)).det =
      heavFieldPM wuu wvu wuv wvv Iu Iv τ y 0 / heavFieldMM wuu wvu wuv wvv Iu Iv τ y 0 := by
  rw [← saltationMatrix_eq_saltationK3 wuu wvu wuv wvv Iu Iv τ y,
    det_saltationMatrix (by simpa [dotProduct, Fin.sum_univ_two] using hu)]
  simp [dotProduct, Fin.sum_univ_two]

/-- Determinant of `K₄` across `D_{+-} → D_{++}`. -/
theorem det_saltationK4 {wuu wvu wuv wvv Iu Iv τ : ℝ} {y : Fin 2 → ℝ}
    (hv : heavFieldPM wuu wvu wuv wvv Iu Iv τ y 1 ≠ 0) :
    (saltationK4 wuu wvu wuv wvv τ (heavFieldPM wuu wvu wuv wvv Iu Iv τ y 1)).det =
      heavFieldPP wuu wvu wuv wvv Iu Iv τ y 1 / heavFieldPM wuu wvu wuv wvv Iu Iv τ y 1 := by
  rw [← saltationMatrix_eq_saltationK4 wuu wvu wuv wvv Iu Iv τ y,
    det_saltationMatrix (by simpa [dotProduct, Fin.sum_univ_two] using hv)]
  simp [dotProduct, Fin.sum_univ_two]

/-- Nonsmooth monodromy matrix
`Γ = K₄ e^{A Δ_{+-}} K₃ e^{A Δ_{--}} K₂ e^{A Δ_{-+}} K₁ e^{A Δ_{++}}`. -/
def heavMonodromy (wuu wvu wuv wvv τ
    Δpp Δmp Δmm Δpm udot_pp vdot_mp udot_mm vdot_pm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := wcTransformedMatrix wuu wvu wuv wvv τ
  saltationK4 wuu wvu wuv wvv τ vdot_pm * NormedSpace.exp (Δpm • A) *
    saltationK3 wuu wvu wuv wvv τ udot_mm * NormedSpace.exp (Δmm • A) *
    saltationK2 wuu wvu wuv wvv τ vdot_mp * NormedSpace.exp (Δmp • A) *
    saltationK1 wuu wvu wuv wvv τ udot_pp * NormedSpace.exp (Δpp • A)

theorem heavMonodromy_def (wuu wvu wuv wvv τ
    Δpp Δmp Δmm Δpm udot_pp vdot_mp udot_mm vdot_pm : ℝ) :
    heavMonodromy wuu wvu wuv wvv τ Δpp Δmp Δmm Δpm udot_pp vdot_mp udot_mm vdot_pm =
      let A := wcTransformedMatrix wuu wvu wuv wvv τ
      saltationK4 wuu wvu wuv wvv τ vdot_pm * NormedSpace.exp (Δpm • A) *
        saltationK3 wuu wvu wuv wvv τ udot_mm * NormedSpace.exp (Δmm • A) *
        saltationK2 wuu wvu wuv wvv τ vdot_mp * NormedSpace.exp (Δmp • A) *
        saltationK1 wuu wvu wuv wvv τ udot_pp * NormedSpace.exp (Δpp • A) := by rfl

/-- Unit Floquet multiplier along a 4-crossing periodic orbit: `Γ *ᵥ F_{++}(y₀) = F_{++}(y₀)`. -/
theorem heavMonodromy_mulVec_eq_self {wuu wvu wuv wvv Iu Iv τ Δpp Δmp Δmm Δpm : ℝ}
    {y₀ y₁ y₂ y₃ : Fin 2 → ℝ}
    (hu₁ : heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0 ≠ 0)
    (hv₂ : heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1 ≠ 0)
    (hu₃ : heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0 ≠ 0)
    (hv₄ : heavFieldPM wuu wvu wuv wvv Iu Iv τ y₀ 1 ≠ 0)
    (hflow_pp : NormedSpace.exp (Δpp • wcTransformedMatrix wuu wvu wuv wvv τ) *ᵥ
      heavFieldPP wuu wvu wuv wvv Iu Iv τ y₀ = heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁)
    (hflow_mp : NormedSpace.exp (Δmp • wcTransformedMatrix wuu wvu wuv wvv τ) *ᵥ
      heavFieldMP wuu wvu wuv wvv Iu Iv τ y₁ = heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂)
    (hflow_mm : NormedSpace.exp (Δmm • wcTransformedMatrix wuu wvu wuv wvv τ) *ᵥ
      heavFieldMM wuu wvu wuv wvv Iu Iv τ y₂ = heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃)
    (hflow_pm : NormedSpace.exp (Δpm • wcTransformedMatrix wuu wvu wuv wvv τ) *ᵥ
      heavFieldPM wuu wvu wuv wvv Iu Iv τ y₃ = heavFieldPM wuu wvu wuv wvv Iu Iv τ y₀) :
    heavMonodromy wuu wvu wuv wvv τ Δpp Δmp Δmm Δpm
        (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)
        (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1)
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0)
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₀ 1) *ᵥ
      heavFieldPP wuu wvu wuv wvv Iu Iv τ y₀ = heavFieldPP wuu wvu wuv wvv Iu Iv τ y₀ := by
  have hk1 : saltationK1 wuu wvu wuv wvv τ (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0) *ᵥ
      heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ = heavFieldMP wuu wvu wuv wvv Iu Iv τ y₁ := by
    rw [← saltationMatrix_eq_saltationK1 wuu wvu wuv wvv Iu Iv τ y₁]
    exact saltationMatrix_mulVec (by simpa [dotProduct, Fin.sum_univ_two] using hu₁)
  have hk2 : saltationK2 wuu wvu wuv wvv τ (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1) *ᵥ
      heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ = heavFieldMM wuu wvu wuv wvv Iu Iv τ y₂ := by
    rw [← saltationMatrix_eq_saltationK2 wuu wvu wuv wvv Iu Iv τ y₂]
    exact saltationMatrix_mulVec (by simpa [dotProduct, Fin.sum_univ_two] using hv₂)
  have hk3 : saltationK3 wuu wvu wuv wvv τ (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0) *ᵥ
      heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ = heavFieldPM wuu wvu wuv wvv Iu Iv τ y₃ := by
    rw [← saltationMatrix_eq_saltationK3 wuu wvu wuv wvv Iu Iv τ y₃]
    exact saltationMatrix_mulVec (by simpa [dotProduct, Fin.sum_univ_two] using hu₃)
  have hk4 : saltationK4 wuu wvu wuv wvv τ (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₀ 1) *ᵥ
      heavFieldPM wuu wvu wuv wvv Iu Iv τ y₀ = heavFieldPP wuu wvu wuv wvv Iu Iv τ y₀ := by
    rw [← saltationMatrix_eq_saltationK4 wuu wvu wuv wvv Iu Iv τ y₀]
    exact saltationMatrix_mulVec (by simpa [dotProduct, Fin.sum_univ_two] using hv₄)
  rw [heavMonodromy_def]; dsimp only
  simp only [← Matrix.mulVec_mulVec, hflow_pp, hk1, hflow_mp, hk2, hflow_mm, hk3, hflow_pm, hk4]

/-- Determinant formula for the nonsmooth monodromy matrix `Γ`. -/
theorem det_heavMonodromy {wuu wvu wuv wvv Iu Iv τ Δpp Δmp Δmm Δpm : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) {y₁ y₂ y₃ y₄ : Fin 2 → ℝ}
    (hu₁ : heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0 ≠ 0)
    (hv₂ : heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1 ≠ 0)
    (hu₃ : heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0 ≠ 0)
    (hv₄ : heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1 ≠ 0) :
    (heavMonodromy wuu wvu wuv wvv τ Δpp Δmp Δmm Δpm
        (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)
        (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1)
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0)
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1)).det =
      ((heavFieldPP wuu wvu wuv wvv Iu Iv τ y₄ 1 / heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1) *
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₃ 0 / heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0) *
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₂ 1 / heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1) *
        (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₁ 0 / heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)) *
        Real.exp (-(1 + τ⁻¹) * (Δpp + Δmp + Δmm + Δpm)) := by
  rw [heavMonodromy_def]; dsimp only
  simp only [Matrix.det_mul, Matrix.det_exp, Matrix.trace_smul, smul_eq_mul,
    trace_wcTransformedMatrix hW, det_saltationK1 hu₁, det_saltationK2 hv₂, det_saltationK3 hu₃,
    det_saltationK4 hv₄, ← Real.exp_eq_exp_ℝ]
  rw [show ∀ a b c d e f g h : ℝ,
      a * b * c * d * e * f * g * h = (a * c * e * g) * (b * d * f * h) by intros; ring]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- Nonsmooth Floquet exponent `σ = Δ⁻¹ log(det Γ)` for period `Δ` and monodromy determinant
`det Γ`. -/
def heavFloquetExponent (Δ detΓ : ℝ) : ℝ := Δ⁻¹ * Real.log detΓ

theorem heavFloquetExponent_def (Δ detΓ : ℝ) :
    heavFloquetExponent Δ detΓ = Δ⁻¹ * Real.log detΓ := by rfl

/-- Closed-form nonsmooth Floquet exponent formula for a 4-crossing periodic orbit of period
`Δ = Δ_{++} + Δ_{-+} + Δ_{--} + Δ_{+-} ≠ 0`. -/
theorem heavFloquetExponent_eq {wuu wvu wuv wvv Iu Iv τ Δpp Δmp Δmm Δpm : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hΔ : Δpp + Δmp + Δmm + Δpm ≠ 0)
    {y₁ y₂ y₃ y₄ : Fin 2 → ℝ}
    (hu₁ : heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0 ≠ 0)
    (hv₂ : heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1 ≠ 0)
    (hu₃ : heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0 ≠ 0)
    (hv₄ : heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1 ≠ 0)
    (hprod : 0 <
      (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₄ 1 / heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1) *
        (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₃ 0 / heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0) *
        (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₂ 1 / heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1) *
        (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₁ 0 / heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)) :
    heavFloquetExponent (Δpp + Δmp + Δmm + Δpm)
        (heavMonodromy wuu wvu wuv wvv τ Δpp Δmp Δmm Δpm
          (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)
          (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1)
          (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0)
          (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1)).det =
      -(1 + τ⁻¹) + (Δpp + Δmp + Δmm + Δpm)⁻¹ *
        Real.log
          ((heavFieldPP wuu wvu wuv wvv Iu Iv τ y₄ 1 /
              heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1) *
            (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₃ 0 /
              heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0) *
            (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₂ 1 /
              heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1) *
            (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₁ 0 /
              heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)) := by
  rw [heavFloquetExponent_def, det_heavMonodromy hW hu₁ hv₂ hu₃ hv₄,
    Real.log_mul hprod.ne' (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hΔ]; ring

/-- Non-vacuity witness for the single-node Heaviside Floquet exponent formula at the benchmark
parameters (`w^{uu} = 1`, `w^{vu} = 2`, `w^{uv} = 1`, `w^{vv} = 1/4`, `τ = 3/5`, `I_u = -1/20`,
`I_v = -3/10`) across four correctly oriented transverse switching points. -/
theorem fig5_singleNodeHeaviside_witness :
    let wuu : ℝ := 1; let wvu : ℝ := 2; let wuv : ℝ := 1; let wvv : ℝ := 1 / 4
    let Iu : ℝ := -(1 / 20); let Iv : ℝ := -(3 / 10); let τ : ℝ := 3 / 5
    let y₁ : Fin 2 → ℝ := ![0, 1]; let y₂ : Fin 2 → ℝ := ![-(1 / 2), 0]
    let y₃ : Fin 2 → ℝ := ![0, -(1 / 10)]; let y₄ : Fin 2 → ℝ := ![2, 0]
    heavFloquetExponent 4
        (heavMonodromy wuu wvu wuv wvv τ 1 1 1 1
          (heavFieldPP wuu wvu wuv wvv Iu Iv τ y₁ 0)
          (heavFieldMP wuu wvu wuv wvv Iu Iv τ y₂ 1)
          (heavFieldMM wuu wvu wuv wvv Iu Iv τ y₃ 0)
          (heavFieldPM wuu wvu wuv wvv Iu Iv τ y₄ 1)).det =
      -(8 / 3) + (1 / 4 : ℝ) * Real.log (1064903 / 488613) := by
  dsimp only
  have hW : wcDet 1 2 1 (1 / 4) ≠ 0 := by norm_num [wcDet_def]
  have hv :
      heavFieldPP 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![0, 1] 0 = -(601 / 420) ∧
      heavFieldMP 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![0, 1] 0 = -(1021 / 420) ∧
      heavFieldMP 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![-(1 / 2), 0] 1 = -(271 / 420) ∧
      heavFieldMM 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![-(1 / 2), 0] 1 = -(8 / 35) ∧
      heavFieldMM 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![0, -(1 / 10)] 0 = 9 / 140 ∧
      heavFieldPM 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![0, -(1 / 10)] 0 = 149 / 140 ∧
      heavFieldPM 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![2, 0] 1 = 8 / 15 ∧
      heavFieldPP 1 2 1 (1 / 4) (-(1 / 20)) (-(3 / 10)) (3 / 5) ![2, 0] 1 = 7 / 60 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [heavFieldPP_def, heavFieldMP_def, heavFieldMM_def, heavFieldPM_def, bpp_def,
        bmp_def, bmm_def, bpm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
        Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      rw [fig5_A_eq] <;>
      simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  have heq := heavFloquetExponent_eq (Δpp := 1) (Δmp := 1) (Δmm := 1) (Δpm := 1)
    hW (by norm_num) (by rw [h1]; norm_num) (by rw [h3]; norm_num)
    (by rw [h5]; norm_num) (by rw [h7]; norm_num)
    (by rw [h1, h2, h3, h4, h5, h6, h7, h8]; norm_num)
  rw [show (1 : ℝ) + 1 + 1 + 1 = 4 by norm_num] at heq
  rw [heq, h1, h2, h3, h4, h5, h6, h7, h8]; norm_num

end NonsmoothFloquet

end Papers.arxiv_1801_08366
