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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Set.Basic

import PaperLib.Analysis.ODE.SemisimpleFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Shared Definitions for Piecewise Linear and Heaviside Wilson-Cowan Models

Core firing-rate nonlinearities, coordinate transformation matrices, single-node ODE predicates,
and affine matrix-exponential ODE solvers shared across `Papers.arxiv_1801_08366`.

## Main declarations

* `Papers.arxiv_1801_08366.pwlF`, `Papers.arxiv_1801_08366.heavisideH`: piecewise linear
  and Heaviside firing-rate functions.
* `Papers.arxiv_1801_08366.wcWeightMatrix`, `Papers.arxiv_1801_08366.wcScaleMatrix`,
  `Papers.arxiv_1801_08366.wcTransformedMatrix`,
  `Papers.arxiv_1801_08366.wcGainMatrixPlus`,
  `Papers.arxiv_1801_08366.wcGainMatrixMinus`,
  `Papers.arxiv_1801_08366.wcGainMatrixBoth`: transformation matrix `W`, timescale matrix `J`,
  `A = -W J W⁻¹`, and piecewise-linear gain matrices `A_+(ε)`, `A_-(ε)`, `A_{++}(ε)`.
* `Papers.arxiv_1801_08366.wcToUV`, `Papers.arxiv_1801_08366.wcFromUV`,
  `Papers.arxiv_1801_08366.isWCSol_iff_isWCTransformedSol`: exact coordinate transformation
  between `(u, v)` and `(U, V)` coordinates.
* `Papers.arxiv_1801_08366.hasDerivAt_affineExpSol`,
  `Papers.arxiv_1801_08366.eq_affineExpSol_of_hasDerivWithinAt`: closed-form solution and
  uniqueness for constant-coefficient affine matrix ODEs `y'(t) = M y(t) + b`.

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`):
  - Eq. (2.1): `IsWCSol`.
  - Eq. (2.2): `pwlF`.
  - Eq. (2.3): `wcWeightMatrix`, `wcScaleMatrix`, `wcTransformedMatrix`.
  - Eq. (2.4): `IsWCTransformedSol`, `isWCSol_iff_isWCTransformedSol`.
  - Eqs. (2.6) & (2.9): `wcGainMatrixPlus`, `wcGainMatrixMinus`, `trace_wcGainMatrixPlus`,
    `trace_wcGainMatrixMinus`.
  - Fig. 2 caption: `trace_wcGainMatrixBoth_eq_zero_iff`.
  - Eq. (4.2): `wcTransformedMatrix_eq`, `charpoly_wcTransformedMatrix`.

## Formalization Notes

None in the shared definitions of Section 2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_1801_08366

/-! ### 1. Firing Rate Nonlinearities: Piecewise Linear and Heaviside -/

section FiringRates

/-- Piecewise linear firing rate function `F(x)` with threshold width `ε`. -/
def pwlF (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < ε then ε⁻¹ * x else 1

theorem pwlF_def (ε x : ℝ) :
    pwlF ε x = if x ≤ 0 then 0 else if x < ε then ε⁻¹ * x else 1 := by rfl

@[simp]
theorem pwlF_of_nonpos {ε x : ℝ} (hx : x ≤ 0) : pwlF ε x = 0 := by
  simp [pwlF_def, hx]

@[simp]
theorem pwlF_of_mem_Ioo {ε x : ℝ} (h0 : 0 < x) (hε : x < ε) : pwlF ε x = ε⁻¹ * x := by
  simp [pwlF_def, not_le.mpr h0, hε]

@[simp]
theorem pwlF_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : pwlF ε x = 1 := by
  simp [pwlF_def, not_le.mpr (lt_of_lt_of_le hε hx), not_lt.mpr hx]

/-- When `0 < ε`, `pwlF ε x` equals the clamped ramp `max 0 (min 1 (ε⁻¹ * x))`. -/
theorem pwlF_eq_max_min {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    pwlF ε x = max 0 (min 1 (ε⁻¹ * x)) := by
  by_cases hx0 : x ≤ 0
  · have hmul : ε⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) hx0
    rw [pwlF_of_nonpos hx0, min_eq_right (hmul.trans zero_le_one), max_eq_left hmul]
  · have hxpos : 0 < x := not_le.mp hx0
    by_cases hxε : x < ε
    · have h1 : ε⁻¹ * x < 1 := (inv_mul_lt_one₀ hε).mpr hxε
      have h0 : 0 ≤ ε⁻¹ * x := mul_nonneg (inv_nonneg.mpr hε.le) hxpos.le
      rw [pwlF_of_mem_Ioo hxpos hxε, min_eq_right h1.le, max_eq_right h0]
    · have hle : ε ≤ x := not_lt.mp hxε
      have h1 : 1 ≤ ε⁻¹ * x := by
        rw [← inv_mul_cancel₀ hε.ne']
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
      rw [pwlF_of_le hε hle, min_eq_left h1, max_eq_right zero_le_one]

/-- Continuity of the piecewise linear firing rate for `0 < ε`. -/
theorem continuous_pwlF {ε : ℝ} (hε : 0 < ε) : Continuous (pwlF ε) := by
  have hfun : pwlF ε = fun x ↦ max 0 (min 1 (ε⁻¹ * x)) := funext (pwlF_eq_max_min hε)
  rw [hfun]
  fun_prop

theorem hasDerivAt_pwlF_of_lt_zero {ε x : ℝ} (hx : x < 0) :
    HasDerivAt (pwlF ε) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact pwlF_of_nonpos (le_of_lt hy)

theorem hasDerivAt_pwlF_of_mem_Ioo {ε x : ℝ} (h0 : 0 < x) (hε : x < ε) :
    HasDerivAt (pwlF ε) ε⁻¹ x := by
  refine (((hasDerivAt_id' x).const_mul ε⁻¹).congr_deriv (mul_one ε⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 hε] with y hy
  exact pwlF_of_mem_Ioo hy.1 hy.2

theorem hasDerivAt_pwlF_of_gt {ε x : ℝ} (hε : 0 < ε) (hx : ε < x) :
    HasDerivAt (pwlF ε) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact pwlF_of_le hε (le_of_lt hy)

/-- Heaviside firing rate function `H(x)` (`0` for `x ≤ 0`, `1` for `0 < x`). -/
def heavisideH (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heavisideH_def (x : ℝ) : heavisideH x = if 0 < x then 1 else 0 := by rfl

@[simp]
theorem heavisideH_of_nonpos {x : ℝ} (hx : x ≤ 0) : heavisideH x = 0 := by
  simp [heavisideH_def, not_lt.mpr hx]

@[simp]
theorem heavisideH_of_pos {x : ℝ} (hx : 0 < x) : heavisideH x = 1 := by
  simp [heavisideH_def, hx]

/-- Pointwise convergence `pwlF ε x → heavisideH x` as `ε → 0⁺` for every `x ≠ 0`. -/
theorem tendsto_pwlF_heavisideH {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε ↦ pwlF ε x) (𝓝[>] 0) (𝓝 (heavisideH x)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [heavisideH_of_nonpos hneg.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (pwlF_of_nonpos hneg.le).symm
  · rw [heavisideH_of_pos hpos]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    exact (pwlF_of_le hε.1 hε.2.le).symm

end FiringRates

/-! ### 2. Coordinate Matrices `W`, `J`, `A = -W J W⁻¹`, and Gain Matrices -/

section NodeMatrices

/-- Coupling matrix `W = [[w^{uu}, -w^{vu}], [w^{uv}, -w^{vv}]]` for a Wilson-Cowan node. -/
def wcWeightMatrix (wuu wvu wuv wvv : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![wuu, -wvu], ![wuv, -wvv]]

theorem wcWeightMatrix_def (wuu wvu wuv wvv : ℝ) :
    wcWeightMatrix wuu wvu wuv wvv = Matrix.of ![![wuu, -wvu], ![wuv, -wvv]] := by rfl

@[simp]
theorem wcWeightMatrix_apply (wuu wvu wuv wvv : ℝ) (i j : Fin 2) :
    wcWeightMatrix wuu wvu wuv wvv i j = ![![wuu, -wvu], ![wuv, -wvv]] i j := by rfl

/-- Determinant `|W| = w^{vu} w^{uv} - w^{uu} w^{vv}` of `wcWeightMatrix`. -/
def wcDet (wuu wvu wuv wvv : ℝ) : ℝ :=
  wvu * wuv - wuu * wvv

theorem wcDet_def (wuu wvu wuv wvv : ℝ) :
    wcDet wuu wvu wuv wvv = wvu * wuv - wuu * wvv := by rfl

@[simp]
theorem det_wcWeightMatrix (wuu wvu wuv wvv : ℝ) :
    (wcWeightMatrix wuu wvu wuv wvv).det = wcDet wuu wvu wuv wvv := by
  rw [wcWeightMatrix_def, Matrix.det_fin_two, wcDet_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem isUnit_wcWeightMatrix_iff (wuu wvu wuv wvv : ℝ) :
    IsUnit (wcWeightMatrix wuu wvu wuv wvv) ↔ wcDet wuu wvu wuv wvv ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wcWeightMatrix, isUnit_iff_ne_zero]

/-- Explicit adjugate-divided inverse of `W` when `|W| ≠ 0`. -/
theorem inv_wcWeightMatrix {wuu wvu wuv wvv : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcWeightMatrix wuu wvu wuv wvv)⁻¹ =
      (wcDet wuu wvu wuv wvv)⁻¹ • Matrix.of ![![-wvv, wvu], ![-wuv, wuu]] := by
  have hd : wvu * wuv - wuu * wvv ≠ 0 := hW
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [wcWeightMatrix_def, wcDet_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, ↓reduceIte]
  · change wuu * ((wvu * wuv - wuu * wvv)⁻¹ * -wvv) +
        -wvu * ((wvu * wuv - wuu * wvv)⁻¹ * -wuv) = 1
    rw [show wuu * ((wvu * wuv - wuu * wvv)⁻¹ * -wvv) +
        -wvu * ((wvu * wuv - wuu * wvv)⁻¹ * -wuv) =
        (wvu * wuv - wuu * wvv) * (wvu * wuv - wuu * wvv)⁻¹ by ring,
      mul_inv_cancel₀ hd]
  · change wuu * ((wvu * wuv - wuu * wvv)⁻¹ * wvu) +
        -wvu * ((wvu * wuv - wuu * wvv)⁻¹ * wuu) = 0
    ring
  · change wuv * ((wvu * wuv - wuu * wvv)⁻¹ * -wvv) +
        -wvv * ((wvu * wuv - wuu * wvv)⁻¹ * -wuv) = 0
    ring
  · change wuv * ((wvu * wuv - wuu * wvv)⁻¹ * wvu) +
        -wvv * ((wvu * wuv - wuu * wvv)⁻¹ * wuu) = 1
    rw [show wuv * ((wvu * wuv - wuu * wvv)⁻¹ * wvu) +
        -wvv * ((wvu * wuv - wuu * wvv)⁻¹ * wuu) =
        (wvu * wuv - wuu * wvv) * (wvu * wuv - wuu * wvv)⁻¹ by ring,
      mul_inv_cancel₀ hd]

/-- Relative timescale diagonal matrix `J = diag(1, τ⁻¹)`. -/
def wcScaleMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, τ⁻¹]]

theorem wcScaleMatrix_def (τ : ℝ) :
    wcScaleMatrix τ = Matrix.of ![![1, 0], ![0, τ⁻¹]] := by rfl

@[simp]
theorem wcScaleMatrix_apply (τ : ℝ) (i j : Fin 2) :
    wcScaleMatrix τ i j = ![![1, 0], ![0, τ⁻¹]] i j := by rfl

@[simp]
theorem trace_wcScaleMatrix (τ : ℝ) : (wcScaleMatrix τ).trace = 1 + τ⁻¹ := by
  simp [wcScaleMatrix_def, Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem det_wcScaleMatrix (τ : ℝ) : (wcScaleMatrix τ).det = τ⁻¹ := by
  rw [wcScaleMatrix_def, Matrix.det_fin_two]
  simp

theorem isUnit_wcScaleMatrix {τ : ℝ} (hτ : τ ≠ 0) : IsUnit (wcScaleMatrix τ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wcScaleMatrix, isUnit_iff_ne_zero]
  exact inv_ne_zero hτ

/-- Transformed drift matrix `A = -W J W⁻¹`. -/
def wcTransformedMatrix (wuu wvu wuv wvv τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
    (wcWeightMatrix wuu wvu wuv wvv)⁻¹)

theorem wcTransformedMatrix_def (wuu wvu wuv wvv τ : ℝ) :
    wcTransformedMatrix wuu wvu wuv wvv τ =
      -(wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
        (wcWeightMatrix wuu wvu wuv wvv)⁻¹) := by rfl

/-- Explicit entrywise formula for `A = -W J W⁻¹` matching Eq. (4.2). -/
theorem wcTransformedMatrix_eq {wuu wvu wuv wvv τ : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    wcTransformedMatrix wuu wvu wuv wvv τ =
      (-(wcDet wuu wvu wuv wvv)⁻¹) •
        Matrix.of ![![wvu * wuv * τ⁻¹ - wuu * wvv, wuu * wvu * (1 - τ⁻¹)],
          ![wvv * wuv * (τ⁻¹ - 1), wuv * wvu - wuu * wvv * τ⁻¹]] := by
  rw [wcTransformedMatrix_def, inv_wcWeightMatrix hW]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wcWeightMatrix_def, wcScaleMatrix_def] <;>
    ring

/-- Trace identity `Tr(A) = -(1 + τ⁻¹)`. -/
@[simp]
theorem trace_wcTransformedMatrix {wuu wvu wuv wvv τ : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcTransformedMatrix wuu wvu wuv wvv τ).trace = -(1 + τ⁻¹) := by
  have hu : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  rw [wcTransformedMatrix_def, Matrix.trace_neg, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, trace_wcScaleMatrix]

/-- Determinant identity `det(A) = τ⁻¹`. -/
@[simp]
theorem det_wcTransformedMatrix {wuu wvu wuv wvv τ : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcTransformedMatrix wuu wvu wuv wvv τ).det = τ⁻¹ := by
  have hdetW : (wcWeightMatrix wuu wvu wuv wvv).det ≠ 0 := by
    rw [det_wcWeightMatrix]; exact hW
  rw [wcTransformedMatrix_def, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    det_wcScaleMatrix]
  field_simp [hdetW]

/-- Characteristic polynomial `charpoly(A) = (X + 1) * (X + C τ⁻¹)` (eigenvalues `-1`, `-τ⁻¹`). -/
theorem charpoly_wcTransformedMatrix {wuu wvu wuv wvv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcTransformedMatrix wuu wvu wuv wvv τ).charpoly =
      (Polynomial.X + 1) * (Polynomial.X + Polynomial.C τ⁻¹) := by
  rw [Matrix.charpoly_fin_two, trace_wcTransformedMatrix hW, det_wcTransformedMatrix hW]
  simp only [map_neg, map_add, map_one]
  ring

theorem isUnit_wcTransformedMatrix {wuu wvu wuv wvv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) :
    IsUnit (wcTransformedMatrix wuu wvu wuv wvv τ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wcTransformedMatrix hW, isUnit_iff_ne_zero]
  exact inv_ne_zero hτ

theorem inv_wcTransformedMatrix_mul_weight_mul_scale {wuu wvu wuv wvv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) :
    (wcTransformedMatrix wuu wvu wuv wvv τ)⁻¹ * wcWeightMatrix wuu wvu wuv wvv *
      wcScaleMatrix τ = -wcWeightMatrix wuu wvu wuv wvv := by
  have huW : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  have hA : wcTransformedMatrix wuu wvu wuv wvv τ * (-wcWeightMatrix wuu wvu wuv wvv) =
      wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ := by
    rw [wcTransformedMatrix_def, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ huW, Matrix.mul_one]
  have huA : IsUnit (wcTransformedMatrix wuu wvu wuv wvv τ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_wcTransformedMatrix hW hτ)
  have hmul := congrArg (fun M ↦ (wcTransformedMatrix wuu wvu wuv wvv τ)⁻¹ * M) hA
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huA, Matrix.one_mul,
    ← Matrix.mul_assoc] at hmul
  exact hmul.symm

/-- First switching-strip Jacobian `A_+(ε) = A + ε⁻¹ W J diag(1, 0)`. -/
def wcGainMatrixPlus (wuu wvu wuv wvv τ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ +
    ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1)

theorem wcGainMatrixPlus_def (wuu wvu wuv wvv τ ε : ℝ) :
    wcGainMatrixPlus wuu wvu wuv wvv τ ε =
      wcTransformedMatrix wuu wvu wuv wvv τ +
        ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1) := by rfl

/-- Second switching-strip Jacobian `A_-(ε) = A + ε⁻¹ W J diag(0, 1)`. -/
def wcGainMatrixMinus (wuu wvu wuv wvv τ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ +
    ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 1 1 1)

theorem wcGainMatrixMinus_def (wuu wvu wuv wvv τ ε : ℝ) :
    wcGainMatrixMinus wuu wvu wuv wvv τ ε =
      wcTransformedMatrix wuu wvu wuv wvv τ +
        ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 1 1 1) := by rfl

/-- Central linear-region Jacobian `A_{++}(ε) = A + ε⁻¹ W J`. -/
def wcGainMatrixBoth (wuu wvu wuv wvv τ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  wcTransformedMatrix wuu wvu wuv wvv τ +
    ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ)

theorem wcGainMatrixBoth_def (wuu wvu wuv wvv τ ε : ℝ) :
    wcGainMatrixBoth wuu wvu wuv wvv τ ε =
      wcTransformedMatrix wuu wvu wuv wvv τ +
        ε⁻¹ • (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) := by rfl

@[simp]
theorem trace_wcGainMatrixPlus {wuu wvu wuv wvv τ ε : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcGainMatrixPlus wuu wvu wuv wvv τ ε).trace = -(1 + τ⁻¹) + ε⁻¹ * wuu := by
  rw [wcGainMatrixPlus_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_wcTransformedMatrix hW]
  have htr : (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 0 0 1).trace =
      wuu := by
    simp [Matrix.trace, Fin.sum_univ_two, wcWeightMatrix_def, wcScaleMatrix_def,
      Matrix.single, Matrix.vecHead, Matrix.vecTail]
  rw [htr]

@[simp]
theorem trace_wcGainMatrixMinus {wuu wvu wuv wvv τ ε : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcGainMatrixMinus wuu wvu wuv wvv τ ε).trace = -(1 + τ⁻¹) - ε⁻¹ * τ⁻¹ * wvv := by
  rw [wcGainMatrixMinus_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_wcTransformedMatrix hW]
  have htr : (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ * Matrix.single 1 1 1).trace =
      -(τ⁻¹ * wvv) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      wcWeightMatrix_def, wcScaleMatrix_def, Matrix.single, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, and_self,
      ↓reduceIte, and_false, false_and, mul_zero, mul_one, add_zero, zero_add]
    ring
  rw [htr]
  ring

@[simp]
theorem trace_wcGainMatrixBoth {wuu wvu wuv wvv τ ε : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0) :
    (wcGainMatrixBoth wuu wvu wuv wvv τ ε).trace = -(1 + τ⁻¹) + ε⁻¹ * (wuu - τ⁻¹ * wvv) := by
  rw [wcGainMatrixBoth_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_wcTransformedMatrix hW]
  have htr : (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ).trace = wuu - τ⁻¹ * wvv := by
    simp [Matrix.trace, Fin.sum_univ_two, wcWeightMatrix_def, wcScaleMatrix_def]
    ring
  rw [htr]

/-- Hopf trace-zero condition in the central active PWL region (Fig. 2):
`Tr A_{++}(ε) = 0 ↔ τ = (wvv + ε) / (wuu - ε)`. -/
theorem trace_wcGainMatrixBoth_eq_zero_iff {wuu wvu wuv wvv τ ε : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) (hε : ε ≠ 0) (hw : wuu - ε ≠ 0) :
    (wcGainMatrixBoth wuu wvu wuv wvv τ ε).trace = 0 ↔ τ = (wvv + ε) / (wuu - ε) := by
  rw [trace_wcGainMatrixBoth hW]
  constructor
  · intro h
    have hmul : (-(1 + τ⁻¹) + ε⁻¹ * (wuu - τ⁻¹ * wvv)) * (ε * τ) = 0 := by rw [h, zero_mul]
    have hlin : τ * (wuu - ε) = wvv + ε := by
      have hsimp : (-(1 + τ⁻¹) + ε⁻¹ * (wuu - τ⁻¹ * wvv)) * (ε * τ) =
          τ * (wuu - ε) - (wvv + ε) := by
        field_simp [hτ, hε]
        ring
      linarith
    exact eq_div_of_mul_eq hw hlin
  · intro h
    rw [h]
    have hτ' : (wvv + ε) / (wuu - ε) ≠ 0 := h ▸ hτ
    have hwv : wvv + ε ≠ 0 := fun h0 ↦ hτ' (by simp [h0])
    field_simp [hε, hw, hwv]
    ring

end NodeMatrices

/-! ### 3. Coordinate Transformation `(u, v) ↔ (U, V)` and ODE Equivalence -/

section CoordinateTransform

/-- Forward affine change of variables `(u, v) ↦ (U, V) = W (u, v) + (Iu, Iv)`. -/
def wcToUV (wuu wvu wuv wvv Iu Iv : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  wcWeightMatrix wuu wvu wuv wvv *ᵥ x + ![Iu, Iv]

theorem wcToUV_def (wuu wvu wuv wvv Iu Iv : ℝ) (x : Fin 2 → ℝ) :
    wcToUV wuu wvu wuv wvv Iu Iv x =
      wcWeightMatrix wuu wvu wuv wvv *ᵥ x + ![Iu, Iv] := by rfl

@[simp]
theorem wcToUV_zero (wuu wvu wuv wvv Iu Iv : ℝ) (x : Fin 2 → ℝ) :
    wcToUV wuu wvu wuv wvv Iu Iv x 0 = Iu + wuu * x 0 - wvu * x 1 := by
  simp [wcToUV_def, wcWeightMatrix_def, dotProduct, Fin.sum_univ_two]
  ring

@[simp]
theorem wcToUV_one (wuu wvu wuv wvv Iu Iv : ℝ) (x : Fin 2 → ℝ) :
    wcToUV wuu wvu wuv wvv Iu Iv x 1 = Iv + wuv * x 0 - wvv * x 1 := by
  simp [wcToUV_def, wcWeightMatrix_def, dotProduct, Fin.sum_univ_two]
  ring

/-- Inverse affine change of variables `(U, V) ↦ W⁻¹ ((U, V) - (Iu, Iv))`. -/
def wcFromUV (wuu wvu wuv wvv Iu Iv : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (wcWeightMatrix wuu wvu wuv wvv)⁻¹ *ᵥ (y - ![Iu, Iv])

theorem wcFromUV_def (wuu wvu wuv wvv Iu Iv : ℝ) (y : Fin 2 → ℝ) :
    wcFromUV wuu wvu wuv wvv Iu Iv y =
      (wcWeightMatrix wuu wvu wuv wvv)⁻¹ *ᵥ (y - ![Iu, Iv]) := by rfl

theorem wcFromUV_zero {wuu wvu wuv wvv Iu Iv : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (y : Fin 2 → ℝ) :
    wcFromUV wuu wvu wuv wvv Iu Iv y 0 =
      (wvu * (y 1 - Iv) - wvv * (y 0 - Iu)) / wcDet wuu wvu wuv wvv := by
  rw [wcFromUV_def, inv_wcWeightMatrix hW]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem wcFromUV_one {wuu wvu wuv wvv Iu Iv : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (y : Fin 2 → ℝ) :
    wcFromUV wuu wvu wuv wvv Iu Iv y 1 =
      (wuu * (y 1 - Iv) - wuv * (y 0 - Iu)) / wcDet wuu wvu wuv wvv := by
  rw [wcFromUV_def, inv_wcWeightMatrix hW]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

@[simp]
theorem wcFromUV_wcToUV {wuu wvu wuv wvv Iu Iv : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (x : Fin 2 → ℝ) :
    wcFromUV wuu wvu wuv wvv Iu Iv (wcToUV wuu wvu wuv wvv Iu Iv x) = x := by
  have hu : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  rw [wcFromUV_def, wcToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

@[simp]
theorem wcToUV_wcFromUV {wuu wvu wuv wvv Iu Iv : ℝ} (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (y : Fin 2 → ℝ) :
    wcToUV wuu wvu wuv wvv Iu Iv (wcFromUV wuu wvu wuv wvv Iu Iv y) = y := by
  have hu : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  rw [wcToUV_def, wcFromUV_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_add_cancel]

/-- Wilson-Cowan single-node ODE (Eq. 2.1) at time `t` for firing rate `f` on `(u, v)`. -/
def IsWCSol (f : ℝ → ℝ) (wuu wvu wuv wvv Iu Iv τ : ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ) : Prop :=
  ∃ dx : Fin 2 → ℝ, HasDerivAt x dx t ∧
    dx 0 = -(x t 0) + f (Iu + wuu * x t 0 - wvu * x t 1) ∧
    τ * dx 1 = -(x t 1) + f (Iv + wuv * x t 0 - wvv * x t 1)

theorem isWCSol_def (f : ℝ → ℝ) (wuu wvu wuv wvv Iu Iv τ : ℝ) (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    IsWCSol f wuu wvu wuv wvv Iu Iv τ x t =
      (∃ dx : Fin 2 → ℝ, HasDerivAt x dx t ∧
        dx 0 = -(x t 0) + f (Iu + wuu * x t 0 - wvu * x t 1) ∧
        τ * dx 1 = -(x t 1) + f (Iv + wuv * x t 0 - wvv * x t 1)) := by rfl

/-- Transformed Wilson-Cowan single-node ODE (Eq. 2.4) at time `t` on `(U, V)`. -/
def IsWCTransformedSol (f : ℝ → ℝ) (wuu wvu wuv wvv Iu Iv τ : ℝ)
    (y : ℝ → Fin 2 → ℝ) (t : ℝ) : Prop :=
  HasDerivAt y
    (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv]) +
      (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![f (y t 0), f (y t 1)]) t

theorem isWCTransformedSol_def (f : ℝ → ℝ) (wuu wvu wuv wvv Iu Iv τ : ℝ)
    (y : ℝ → Fin 2 → ℝ) (t : ℝ) :
    IsWCTransformedSol f wuu wvu wuv wvv Iu Iv τ y t =
      HasDerivAt y
        (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv]) +
          (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
            ![f (y t 0), f (y t 1)]) t := by rfl

private lemma hasDerivAt_mulVec_const {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {x : ℝ → ι → ℝ} {dx : ι → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ dx) t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hx j).const_mul (M i j)

/-- Exact equivalence between the original Wilson-Cowan ODE (Eq. 2.1) and the transformed
ODE (Eq. 2.4) under `|W| ≠ 0` and `τ ≠ 0`. -/
theorem isWCSol_iff_isWCTransformedSol (f : ℝ → ℝ) {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) (hτ : τ ≠ 0) (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    IsWCSol f wuu wvu wuv wvv Iu Iv τ x t ↔
      IsWCTransformedSol f wuu wvu wuv wvv Iu Iv τ
        (fun s ↦ wcToUV wuu wvu wuv wvv Iu Iv (x s)) t := by
  have huW : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  let W := wcWeightMatrix wuu wvu wuv wvv
  let J := wcScaleMatrix τ
  let A := wcTransformedMatrix wuu wvu wuv wvv τ
  let Ivec : Fin 2 → ℝ := ![Iu, Iv]
  constructor
  · rintro ⟨dx, hx, h0, h1⟩
    have hUV : HasDerivAt (fun s ↦ wcToUV wuu wvu wuv wvv Iu Iv (x s)) (W *ᵥ dx) t :=
      (hasDerivAt_mulVec_const W hx).add_const Ivec
    have hdx_eq : dx = -(J *ᵥ x t) + J *ᵥ ![f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 0),
        f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 1)] := by
      ext i
      fin_cases i
      · simpa [J, wcScaleMatrix_def, dotProduct, Fin.sum_univ_two] using h0
      · have h1' : dx 1 = τ⁻¹ * (-(x t 1) + f (Iv + wuv * x t 0 - wvv * x t 1)) := by
          rw [← h1]
          field_simp [hτ]
        simp [J, wcScaleMatrix_def, dotProduct, Fin.sum_univ_two, h1']
        ring
    have hWdx : W *ᵥ dx = A *ᵥ (wcToUV wuu wvu wuv wvv Iu Iv (x t) - Ivec) +
        (W * J) *ᵥ ![f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 0),
          f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 1)] := by
      rw [hdx_eq, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, wcToUV_def, add_sub_cancel_right]
      congr 1
      dsimp only [A, W, J]
      have hAW : wcTransformedMatrix wuu wvu wuv wvv τ * wcWeightMatrix wuu wvu wuv wvv =
          -(wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) := by
        rw [wcTransformedMatrix_def, Matrix.neg_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ huW, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hAW, Matrix.neg_mulVec]
    rw [isWCTransformedSol_def]
    dsimp only [A, W, J, Ivec] at hWdx
    rw [← hWdx]
    exact hUV
  · intro hy
    have hinv := hasDerivAt_mulVec_const W⁻¹ (hy.sub_const Ivec)
    have hx_eq : (fun s ↦ W⁻¹ *ᵥ (wcToUV wuu wvu wuv wvv Iu Iv (x s) - Ivec)) = x := by
      funext s
      exact wcFromUV_wcToUV hW (x s)
    rw [hx_eq] at hinv
    have hmul : W⁻¹ *ᵥ (A *ᵥ (wcToUV wuu wvu wuv wvv Iu Iv (x t) - Ivec) +
        (W * J) *ᵥ ![f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 0),
          f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 1)]) =
        -(J *ᵥ x t) + J *ᵥ ![f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 0),
          f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 1)] := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc W⁻¹ W J, Matrix.nonsing_inv_mul _ huW, Matrix.one_mul]
      congr 1
      dsimp only [A, W, J]
      have hWAW : (wcWeightMatrix wuu wvu wuv wvv)⁻¹ *
          wcTransformedMatrix wuu wvu wuv wvv τ * wcWeightMatrix wuu wvu wuv wvv =
          -wcScaleMatrix τ := by
        rw [wcTransformedMatrix_def, Matrix.mul_neg, Matrix.neg_mul]
        congr 1
        calc
          (wcWeightMatrix wuu wvu wuv wvv)⁻¹ *
              (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ *
                (wcWeightMatrix wuu wvu wuv wvv)⁻¹) *
              wcWeightMatrix wuu wvu wuv wvv
              = ((wcWeightMatrix wuu wvu wuv wvv)⁻¹ * wcWeightMatrix wuu wvu wuv wvv) *
                  wcScaleMatrix τ *
                  ((wcWeightMatrix wuu wvu wuv wvv)⁻¹ * wcWeightMatrix wuu wvu wuv wvv) := by
                    simp only [Matrix.mul_assoc]
          _ = wcScaleMatrix τ := by
                rw [Matrix.nonsing_inv_mul _ huW, Matrix.one_mul, Matrix.mul_one]
      rw [wcToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec, hWAW, Matrix.neg_mulVec]
    dsimp only [A, W, J, Ivec] at hinv hmul
    refine ⟨_, hinv, ?_, ?_⟩
    · have h0 := congrFun hmul 0
      simpa [wcScaleMatrix_def, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hmul 1
      have h1simp : (-(wcScaleMatrix τ *ᵥ x t) +
          wcScaleMatrix τ *ᵥ ![f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 0),
            f (wcToUV wuu wvu wuv wvv Iu Iv (x t) 1)]) 1 =
          -(τ⁻¹ * x t 1) + τ⁻¹ * f (Iv + wuv * x t 0 - wvv * x t 1) := by
        simp only [wcScaleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wcToUV_one,
          Pi.add_apply, Pi.neg_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
      rw [h1, h1simp]
      field_simp [hτ]

end CoordinateTransform

/-! ### 4. Affine Matrix-Exponential ODE Solver and Uniqueness -/

section AffineMatrixODE

/-- Closed-form trajectory for the affine ODE `y'(t) = M y(t) + b` when `M` is invertible:
`y(t) = exp(t M) y₀ + M⁻¹ (exp(t M) - I) b`. -/
def affineExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b y₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • M) *ᵥ y₀ + M⁻¹ *ᵥ ((NormedSpace.exp (t • M) - 1) *ᵥ b)

theorem affineExpSol_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b y₀ : ι → ℝ) (t : ℝ) :
    affineExpSol M b y₀ t =
      NormedSpace.exp (t • M) *ᵥ y₀ +
        M⁻¹ *ᵥ ((NormedSpace.exp (t • M) - 1) *ᵥ b) := by rfl

@[simp]
theorem affineExpSol_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b y₀ : ι → ℝ) :
    affineExpSol M b y₀ 0 = y₀ := by
  simp [affineExpSol_def, NormedSpace.exp_zero]

/-- Derivative identity: `t ↦ affineExpSol M b y₀ t` satisfies `y'(t) = M y(t) + b`
whenever `M` is invertible. -/
theorem hasDerivAt_affineExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (b y₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (affineExpSol M b y₀) (M *ᵥ affineExpSol M b y₀ t + b) t := by
  have huM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 := Matrix.hasDerivAt_exp_smul_mulVec M y₀ t
  have h2 := Matrix.hasDerivAt_exp_smul_mulVec M b t
  have h2' : HasDerivAt (fun s : ℝ ↦ M⁻¹ *ᵥ ((NormedSpace.exp (s • M) - 1) *ᵥ b))
      (M⁻¹ *ᵥ (M *ᵥ (NormedSpace.exp (t • M) *ᵥ b))) t := by
    have hsub := h2.sub_const ((1 : Matrix ι ι ℝ) *ᵥ b)
    have hfun : (fun s : ℝ ↦ (NormedSpace.exp (s • M) - 1) *ᵥ b) =
        (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ b - (1 : Matrix ι ι ℝ) *ᵥ b) := by
      funext s; rw [Matrix.sub_mulVec]
    rw [← hfun] at hsub
    exact hasDerivAt_mulVec_const M⁻¹ hsub
  have hsum := h1.add h2'
  have hderiv : M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) +
        M⁻¹ *ᵥ (M *ᵥ (NormedSpace.exp (t • M) *ᵥ b)) =
      M *ᵥ affineExpSol M b y₀ t + b := by
    calc
      M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) +
          M⁻¹ *ᵥ (M *ᵥ (NormedSpace.exp (t • M) *ᵥ b))
          = M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) +
              (M⁻¹ * M) *ᵥ (NormedSpace.exp (t • M) *ᵥ b) := by
              conv_lhs => rhs; rw [Matrix.mulVec_mulVec]
      _ = M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) + NormedSpace.exp (t • M) *ᵥ b := by
              rw [Matrix.nonsing_inv_mul _ huM, Matrix.one_mulVec]
      _ = M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) +
              ((NormedSpace.exp (t • M) - 1) *ᵥ b + b) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
      _ = M *ᵥ (NormedSpace.exp (t • M) *ᵥ y₀) +
              (M * M⁻¹) *ᵥ ((NormedSpace.exp (t • M) - 1) *ᵥ b) + b := by
              rw [Matrix.mul_nonsing_inv _ huM, Matrix.one_mulVec, add_assoc]
      _ = M *ᵥ affineExpSol M b y₀ t + b := by
              rw [affineExpSol_def, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  rw [hderiv] at hsum
  exact hsum

/-- Uniqueness on an order-connected interval `J` containing `0`: any trajectory satisfying
`HasDerivWithinAt y (M *ᵥ y s + b) J s` with `y 0 = y₀` coincides with `affineExpSol` on `J`. -/
theorem eq_affineExpSol_of_hasDerivWithinAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (b y₀ : ι → ℝ) {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {y : ℝ → ι → ℝ} (hy0 : y 0 = y₀)
    (hy : ∀ s ∈ J, HasDerivWithinAt y (M *ᵥ y s + b) J s) {t : ℝ} (ht : t ∈ J) :
    y t = affineExpSol M b y₀ t := by
  let z : ℝ → ι → ℝ := fun s ↦ y s - affineExpSol M b y₀ s
  have hz0 : z 0 = 0 := by simp [z, hy0]
  have hzd : ∀ s ∈ J, HasDerivWithinAt z (M *ᵥ z s) J s := by
    intro s hs
    have hd := (hy s hs).sub (hasDerivAt_affineExpSol hM b y₀ s).hasDerivWithinAt
    convert hd using 1
    simp [z, Matrix.mulVec_sub]
  have hderiv :
      ∀ s ∈ J, HasDerivWithinAt (fun r ↦ NormedSpace.exp (r • (-M)) *ᵥ z r) 0 J s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro i
    let w : ℝ → ι → ℝ := fun r ↦ NormedSpace.exp (r • -(Mᵀ)) *ᵥ Pi.single i 1
    have hw : ∀ r : ℝ, HasDerivAt w ((-(Mᵀ)) *ᵥ w r) r :=
      fun r ↦ Matrix.hasDerivAt_exp_smul_mulVec (-(Mᵀ)) (Pi.single i 1) r
    have hEq : (fun r ↦ (NormedSpace.exp (r • (-M)) *ᵥ z r) i) = fun r ↦ w r ⬝ᵥ z r := by
      funext r
      have hexpT : (NormedSpace.exp (r • (-M)))ᵀ = NormedSpace.exp (r • -(Mᵀ)) := by
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg]
      calc
        (NormedSpace.exp (r • (-M)) *ᵥ z r) i
            = Pi.single i (1 : ℝ) ⬝ᵥ (NormedSpace.exp (r • (-M)) *ᵥ z r) := by
                rw [dotProduct, Finset.sum_eq_single i
                  (fun j _ hj ↦ by simp [hj])
                  (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]
        _ = (Pi.single i (1 : ℝ) ᵥ* NormedSpace.exp (r • (-M))) ⬝ᵥ z r := by
                rw [Matrix.dotProduct_mulVec]
        _ = ((NormedSpace.exp (r • (-M)))ᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ z r := by
                rw [Matrix.mulVec_transpose]
        _ = w r ⬝ᵥ z r := by rw [hexpT]
    rw [hEq]
    have hzd_coord : ∀ j : ι, HasDerivWithinAt (fun r ↦ z r j) ((M *ᵥ z s) j) J s :=
      hasDerivWithinAt_pi.mp (hzd s hs)
    have hdot : HasDerivWithinAt (fun r ↦ ∑ j : ι, w r j * z r j)
        (∑ j : ι, (((-(Mᵀ)) *ᵥ w s) j * z s j + w s j * (M *ᵥ z s) j)) J s :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hasDerivAt_pi.mp (hw s) j).hasDerivWithinAt).mul (hzd_coord j)
    have hzero : (∑ j : ι, (((-(Mᵀ)) *ᵥ w s) j * z s j + w s j * (M *ᵥ z s) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hneg : (-(Mᵀ)) *ᵥ w s = -(Mᵀ *ᵥ w s) := Matrix.neg_mulVec (w s) Mᵀ
      change ((-(Mᵀ)) *ᵥ w s) ⬝ᵥ z s + w s ⬝ᵥ (M *ᵥ z s) = 0
      rw [hneg, neg_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, neg_add_cancel]
    simpa only [Pi.zero_apply] using hzero ▸ hdot
  have hu_const :
      NormedSpace.exp (t • (-M)) *ᵥ z t = NormedSpace.exp ((0 : ℝ) • (-M)) *ᵥ z 0 := by
    have hfun : ∀ i : ι, (NormedSpace.exp (t • (-M)) *ᵥ z t) i =
        (NormedSpace.exp ((0 : ℝ) • (-M)) *ᵥ z 0) i := by
      intro i
      rcases le_total 0 t with h0t | ht0
      · have hIcc : Set.Icc (0 : ℝ) t ⊆ J := hJ.out h0 ht
        have hcont :
            ContinuousOn (fun r ↦ (NormedSpace.exp (r • (-M)) *ᵥ z r) i) (Set.Icc 0 t) :=
          fun r hr ↦
            ((hasDerivWithinAt_pi.mp (hderiv r (hIcc hr)) i).continuousWithinAt).mono hIcc
        have hright : ∀ r ∈ Set.Ico (0 : ℝ) t,
            HasDerivWithinAt (fun r ↦ (NormedSpace.exp (r • (-M)) *ᵥ z r) i) 0 (Set.Ici r) r :=
          fun r hr ↦
            (hasDerivWithinAt_pi.mp (hderiv r (hIcc (Set.Ico_subset_Icc_self hr)))
              i).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Icc_mem_nhdsGE hr.2)
                ((Set.Icc_subset_Icc_left hr.1).trans hIcc))
        exact constant_of_has_deriv_right_zero hcont hright t (Set.right_mem_Icc.mpr h0t)
      · have hIcc : Set.Icc t (0 : ℝ) ⊆ J := hJ.out ht h0
        have hcont :
            ContinuousOn (fun r ↦ (NormedSpace.exp (r • (-M)) *ᵥ z r) i) (Set.Icc t 0) :=
          fun r hr ↦
            ((hasDerivWithinAt_pi.mp (hderiv r (hIcc hr)) i).continuousWithinAt).mono hIcc
        have hright : ∀ r ∈ Set.Ico t (0 : ℝ),
            HasDerivWithinAt (fun r ↦ (NormedSpace.exp (r • (-M)) *ᵥ z r) i) 0 (Set.Ici r) r :=
          fun r hr ↦
            (hasDerivWithinAt_pi.mp (hderiv r (hIcc (Set.Ico_subset_Icc_self hr)))
              i).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Icc_mem_nhdsGE hr.2)
                ((Set.Icc_subset_Icc_left hr.1).trans hIcc))
        exact (constant_of_has_deriv_right_zero hcont hright 0 (Set.right_mem_Icc.mpr ht0)).symm
    exact funext hfun
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hz0] at hu_const
  have hu_exp : IsUnit (NormedSpace.exp (t • M)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have hz_eq : z t = 0 := by
    calc
      z t = (NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M))) *ᵥ z t := by
            rw [smul_neg, Matrix.exp_neg, Matrix.mul_nonsing_inv _ hu_exp, Matrix.one_mulVec]
      _ = NormedSpace.exp (t • M) *ᵥ (NormedSpace.exp (t • (-M)) *ᵥ z t) := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu_const, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hz_eq

end AffineMatrixODE

section ParameterWitness

/-- Non-degeneracy witness for the benchmark parameters of Fig. 1 and Fig. 2
(`ε = 0.04`, `τ = 0.6`, `w^{uu} = 1`, `w^{vu} = 2`, `w^{uv} = 1`, `w^{vv} = 0.25`):
`|W| = 7/4 ≠ 0`, `A` is invertible with trace `-8/3`, and the Hopf condition
`Tr A_{++}(ε) = 0` gives `τ_Hopf = 29/96`. -/
theorem fig1Params_witness (τ : ℝ) :
    wcDet 1 2 1 (1 / 4) = 7 / 4 ∧
      (wcTransformedMatrix 1 2 1 (1 / 4) (3 / 5)).trace = -(8 / 3) ∧
      ((wcGainMatrixBoth 1 2 1 (1 / 4) τ (1 / 25)).trace = 0 ↔
        τ = 29 / 96) := by
  have hW : wcDet 1 2 1 (1 / 4) = 7 / 4 := by norm_num [wcDet_def]
  have hWne : wcDet 1 2 1 (1 / 4) ≠ 0 := by rw [hW]; norm_num
  refine ⟨hW, ?_, ?_⟩
  · rw [trace_wcTransformedMatrix hWne]; norm_num
  · by_cases hτ : τ = 0
    · subst hτ; norm_num [trace_wcGainMatrixBoth hWne]
    · rw [trace_wcGainMatrixBoth_eq_zero_iff hWne hτ (by norm_num) (by norm_num)]
      norm_num

end ParameterWitness

end Papers.arxiv_1801_08366
