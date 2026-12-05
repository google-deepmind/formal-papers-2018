module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein,
   "Adaptive Newton-Type Schemes Based on Projections", arXiv:1809.04337v2,
   https://arxiv.org/abs/1809.04337. Original paper copyright (c) 2018 Mario Amrein,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1809_04337.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Benchmark Systems and Jacobian Regularity

Formalization of the three two-dimensional nonlinear benchmark systems analyzed in Section 4
(Examples 4.1–4.3) of Mario Amrein's *Adaptive Newton-Type Schemes Based on Projections*
(`arXiv:1809.04337v2`), built on `Papers.arxiv_1809_04337.Defs`.

## Main declarations

- **Example 4.1 (`z^3 - 1` on `ℂ ≃ ℝ²`)**: `ex1ComplexFun`, `ex1Fun`,
  `complexEquivEuclid2_ex1ComplexFun`, `ex1ComplexFun_eq_zero_iff`, `ex1Fun_eq_zero_iff`,
  `ex1Fun_zeros_pairwise_ne`, `ex1JacMatrix`, `hasFDerivAt_ex1Fun`, `det_ex1JacMatrix`,
  `isInvertible_fderiv_ex1Fun_iff`, `ex1JacMatrix_roots_regular`.
- **Example 4.2 (`(exp(x^2 + y^2) - 3, x + y - sin(3(x + y)))`)**: `ex2Fun`, `ex2JacMatrix`,
  `hasFDerivAt_ex2Fun`, `det_ex2JacMatrix`, `det_ex2JacMatrix_eq_zero_iff`,
  `exists_six_regular_zeros_ex2Fun`.
- **Example 4.3 (`(-x^2 + y + 3, -xy - x + 4)`)**: `ex3Fun`, `ex3Fun_eq_zero_iff`,
  `ex3JacMatrix`, `hasFDerivAt_ex3Fun`, `det_ex3JacMatrix`, `det_ex3JacMatrix_eq_zero_iff`,
  `ex3JacMatrix_root_regular`, `ex3JacMatrix_root_charpoly_pos`.

## Source correspondence

- `arXiv:1809.04337v2`, Section 4:
  - Example 4.1: `ex1ComplexFun`, `ex1Fun`, `complexEquivEuclid2_ex1ComplexFun`,
    `ex1ComplexFun_eq_zero_iff`, `ex1Fun_eq_zero_iff`, `ex1JacMatrix`, `hasFDerivAt_ex1Fun`,
    `det_ex1JacMatrix`, `isInvertible_fderiv_ex1Fun_iff`, `ex1JacMatrix_roots_regular`.
  - Example 4.2 (Eq. (19)): `ex2Fun`, `ex2JacMatrix`,
    `hasFDerivAt_ex2Fun`, `det_ex2JacMatrix`, `det_ex2JacMatrix_eq_zero_iff`,
    `exists_six_regular_zeros_ex2Fun`.
  - Example 4.3 (Eq. (20)): `ex3Fun`, `ex3Fun_eq_zero_iff`,
    `ex3JacMatrix`, `hasFDerivAt_ex3Fun`, `det_ex3JacMatrix`, `det_ex3JacMatrix_eq_zero_iff`,
    `ex3JacMatrix_root_regular`, `ex3JacMatrix_root_charpoly_pos`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1809_04337

/-! ### Private Differentiability Helper on `EuclideanSpace ℝ (Fin 2)` -/

section Helper

private noncomputable def coordCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.proj (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).prod
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)

private noncomputable def euclid2CLM : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
      | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem euclid2CLM_apply (a b : ℝ) : euclid2CLM (a, b) = euclid2 a b := by
  ext i
  fin_cases i <;> rfl

private theorem hasFDerivAt_euclid2 (f₁ f₂ : ℝ → ℝ → ℝ) {a₀₀ a₀₁ a₁₀ a₁₁ x y : ℝ}
    (hf₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ f₁ p.1 p.2)
      (a₀₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₀₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hf₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ f₂ p.1 p.2)
      (a₁₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ euclid2 (f₁ (v 0) (v 1)) (f₂ (v 0) (v 1)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => a₀₀
          | 0, 1 => a₀₁
          | 1, 0 => a₁₀
          | 1, 1 => a₁₁))
      (euclid2 x y) := by
  have hpair :
      HasFDerivAt (fun p : ℝ × ℝ ↦ (f₁ p.1 p.2, f₂ p.1 p.2))
        ((a₀₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₀₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (a₁₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₁ • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (x, y) := hf₁.prodMk hf₂
  have hcomp1 :
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (f₁ (v 0) (v 1), f₂ (v 0) (v 1)))
        (((a₀₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₀₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (a₁₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          coordCLM)
        (euclid2 x y) := by
    convert hpair.comp (euclid2 x y) coordCLM.hasFDerivAt using 1
    rfl
  have hcomp2 := euclid2CLM.hasFDerivAt.comp (euclid2 x y) hcomp1
  have hfun :
      (euclid2CLM ∘ fun v : EuclideanSpace ℝ (Fin 2) ↦ (f₁ (v 0) (v 1), f₂ (v 0) (v 1))) =
        fun v : EuclideanSpace ℝ (Fin 2) ↦ euclid2 (f₁ (v 0) (v 1)) (f₂ (v 0) (v 1)) := by
    ext v : 1
    exact euclid2CLM_apply _ _
  rw [hfun] at hcomp2
  convert hcomp2 using 1
  ext w i
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> rfl

end Helper

/-! ### 1. Example 4.1: Cubic Roots of Unity `z^3 - 1 = 0` -/

section Example1

/-- Complex polynomial map `z ↦ z^3 - 1` from Example 4.1. -/
@[expose] def ex1ComplexFun (z : ℂ) : ℂ := z ^ 3 - 1

/-- Function-level defining formula for `ex1ComplexFun`. -/
theorem ex1ComplexFun_def : ex1ComplexFun = fun z ↦ z ^ 3 - 1 := rfl

/-- Pointwise evaluation formula for `ex1ComplexFun`. -/
@[simp, grind =]
theorem ex1ComplexFun_apply (z : ℂ) : ex1ComplexFun z = z ^ 3 - 1 := rfl

/-- Real two-dimensional form of `z ↦ z^3 - 1` on `EuclideanSpace ℝ (Fin 2)` from Example 4.1. -/
@[expose] def ex1Fun (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 ((v 0) ^ 3 - 3 * (v 0) * (v 1) ^ 2 - 1) (3 * (v 0) ^ 2 * (v 1) - (v 1) ^ 3)

/-- Function-level defining formula for `ex1Fun`. -/
theorem ex1Fun_def :
    ex1Fun = fun v ↦
      euclid2 ((v 0) ^ 3 - 3 * (v 0) * (v 1) ^ 2 - 1) (3 * (v 0) ^ 2 * (v 1) - (v 1) ^ 3) := rfl

/-- Pointwise evaluation formula for `ex1Fun`. -/
@[simp, grind =]
theorem ex1Fun_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ex1Fun v =
      euclid2 ((v 0) ^ 3 - 3 * (v 0) * (v 1) ^ 2 - 1) (3 * (v 0) ^ 2 * (v 1) - (v 1) ^ 3) := rfl

/-- Coordinate evaluation formula for `ex1Fun (euclid2 x y)`. -/
theorem ex1Fun_euclid2 (x y : ℝ) :
    ex1Fun (euclid2 x y) = euclid2 (x ^ 3 - 3 * x * y ^ 2 - 1) (3 * x ^ 2 * y - y ^ 3) := rfl

/-- Under `complexEquivEuclid2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`, `ex1ComplexFun` intertwines
with `ex1Fun`. -/
theorem complexEquivEuclid2_ex1ComplexFun (z : ℂ) :
    complexEquivEuclid2 (ex1ComplexFun z) = ex1Fun (complexEquivEuclid2 z) := by
  rw [complexEquivEuclid2_apply, complexEquivEuclid2_apply, ex1Fun_euclid2, euclid2_ext_iff]
  have hz3 : z ^ 3 = z * (z * z) := by ring
  rw [ex1ComplexFun_apply, hz3]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im]
  constructor <;> ring

/-- Exact zero set characterization for `ex1ComplexFun` on `ℂ`: the three cube roots of unity. -/
theorem ex1ComplexFun_eq_zero_iff (z : ℂ) :
    ex1ComplexFun z = 0 ↔
      z = 1 ∨
        z = (-1 + Real.sqrt 3 * Complex.I) / 2 ∨
          z = (-1 - Real.sqrt 3 * Complex.I) / 2 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hfac :
      ex1ComplexFun z =
        (z - 1) * (z - (-1 + Real.sqrt 3 * Complex.I) / 2) *
          (z - (-1 - Real.sqrt 3 * Complex.I) / 2) := by
    rw [ex1ComplexFun_apply]
    calc
      z ^ 3 - 1
        = (z - 1) * ((z + 1 / 2) ^ 2 - (3 / 4 : ℂ) * (-1)) := by ring
      _ = (z - 1) * ((z + 1 / 2) ^ 2 - (((Real.sqrt 3 : ℝ) : ℂ) / 2) ^ 2 * Complex.I ^ 2) := by
          rw [div_pow, hsq, Complex.I_sq]
          ring
      _ = (z - 1) * (z - (-1 + Real.sqrt 3 * Complex.I) / 2) *
            (z - (-1 - Real.sqrt 3 * Complex.I) / 2) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- Exact zero set characterization for `ex1Fun` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ex1Fun_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ex1Fun v = 0 ↔
      v = euclid2 1 0 ∨
        v = euclid2 (-1 / 2) (Real.sqrt 3 / 2) ∨
          v = euclid2 (-1 / 2) (-Real.sqrt 3 / 2) := by
  have hv : v = complexEquivEuclid2 (complexEquivEuclid2.symm v) :=
    (complexEquivEuclid2.apply_symm_apply v).symm
  have hr1 : complexEquivEuclid2 1 = euclid2 1 0 := by
    rw [complexEquivEuclid2_apply]
    simp
  have hr2 : complexEquivEuclid2 ((-1 + Real.sqrt 3 * Complex.I) / 2) =
      euclid2 (-1 / 2) (Real.sqrt 3 / 2) := by
    rw [complexEquivEuclid2_apply, euclid2_ext_iff]
    simp [div_eq_mul_inv]
  have hr3 : complexEquivEuclid2 ((-1 - Real.sqrt 3 * Complex.I) / 2) =
      euclid2 (-1 / 2) (-Real.sqrt 3 / 2) := by
    rw [complexEquivEuclid2_apply, euclid2_ext_iff]
    simp [div_eq_mul_inv, sub_eq_add_neg]
  conv_lhs => rw [hv, ← complexEquivEuclid2_ex1ComplexFun]
  rw [LinearIsometryEquiv.map_eq_zero_iff, ex1ComplexFun_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by rw [hv, h, hr1])
    · exact Or.inr (Or.inl (by rw [hv, h, hr2]))
    · exact Or.inr (Or.inr (by rw [hv, h, hr3]))
  · rintro (h | h | h)
    · left
      apply complexEquivEuclid2.injective
      rw [← hv, h, hr1]
    · right; left
      apply complexEquivEuclid2.injective
      rw [← hv, h, hr2]
    · right; right
      apply complexEquivEuclid2.injective
      rw [← hv, h, hr3]

/-- The three roots of `ex1Fun` are pairwise distinct. -/
theorem ex1Fun_zeros_pairwise_ne :
    euclid2 1 0 ≠ euclid2 (-1 / 2) (Real.sqrt 3 / 2) ∧
      euclid2 1 0 ≠ euclid2 (-1 / 2) (-Real.sqrt 3 / 2) ∧
        euclid2 (-1 / 2) (Real.sqrt 3 / 2) ≠ euclid2 (-1 / 2) (-Real.sqrt 3 / 2) := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [euclid2_ext_iff] at h <;> linarith [h.1, h.2]

/-- Explicit `2 × 2` Jacobian matrix of `ex1Fun` at `(x, y)`. -/
@[expose] def ex1JacMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 * (x ^ 2 - y ^ 2)
    | 0, 1 => -6 * x * y
    | 1, 0 => 6 * x * y
    | 1, 1 => 3 * (x ^ 2 - y ^ 2)

/-- Function-level defining formula for `ex1JacMatrix`. -/
theorem ex1JacMatrix_def (x y : ℝ) :
    ex1JacMatrix x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 3 * (x ^ 2 - y ^ 2)
        | 0, 1 => -6 * x * y
        | 1, 0 => 6 * x * y
        | 1, 1 => 3 * (x ^ 2 - y ^ 2) := rfl

/-- `(0, 0)` entry of `ex1JacMatrix x y`. -/
@[simp]
theorem ex1JacMatrix_zero_zero (x y : ℝ) : ex1JacMatrix x y 0 0 = 3 * (x ^ 2 - y ^ 2) := rfl

/-- `(0, 1)` entry of `ex1JacMatrix x y`. -/
@[simp]
theorem ex1JacMatrix_zero_one (x y : ℝ) : ex1JacMatrix x y 0 1 = -6 * x * y := rfl

/-- `(1, 0)` entry of `ex1JacMatrix x y`. -/
@[simp]
theorem ex1JacMatrix_one_zero (x y : ℝ) : ex1JacMatrix x y 1 0 = 6 * x * y := rfl

/-- `(1, 1)` entry of `ex1JacMatrix x y`. -/
@[simp]
theorem ex1JacMatrix_one_one (x y : ℝ) : ex1JacMatrix x y 1 1 = 3 * (x ^ 2 - y ^ 2) := rfl

/-- Total Fréchet derivative of `ex1Fun` at `euclid2 x y`. -/
theorem hasFDerivAt_ex1Fun (x y : ℝ) :
    HasFDerivAt ex1Fun (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1JacMatrix x y)) (euclid2 x y) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fst (x, y) := fst.hasFDerivAt
  have hy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) snd (x, y) := snd.hasFDerivAt
  have hf₁ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 3 - 3 * p.1 * p.2 ^ 2 - 1)
        ((3 * (x ^ 2 - y ^ 2)) • fst + (-6 * x * y) • snd) (x, y) := by
    have h1 := ((hx.pow 3).sub ((hx.const_mul 3).mul (hy.pow 2))).sub_const 1
    convert h1 using 1
    ext <;> simp [fst, snd] <;> ring
  have hf₂ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ 3 * p.1 ^ 2 * p.2 - p.2 ^ 3)
        ((6 * x * y) • fst + (3 * (x ^ 2 - y ^ 2)) • snd) (x, y) := by
    have h2 := (((hx.pow 2).const_mul 3).mul hy).sub (hy.pow 3)
    convert h2 using 1
    ext <;> simp [fst, snd] <;> ring
  exact hasFDerivAt_euclid2 (fun a b ↦ a ^ 3 - 3 * a * b ^ 2 - 1)
    (fun a b ↦ 3 * a ^ 2 * b - b ^ 3) hf₁ hf₂

/-- Closed-form determinant of `ex1JacMatrix x y`. -/
theorem det_ex1JacMatrix (x y : ℝ) : (ex1JacMatrix x y).det = 9 * (x ^ 2 + y ^ 2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [ex1JacMatrix_zero_zero, ex1JacMatrix_zero_one, ex1JacMatrix_one_zero,
    ex1JacMatrix_one_one]
  ring

/-- The Jacobian of `ex1Fun` is invertible at `(x, y)` if and only if `(x, y) ≠ (0, 0)`. -/
theorem isInvertible_fderiv_ex1Fun_iff (x y : ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1JacMatrix x y)).IsInvertible ↔ euclid2 x y ≠ 0 := by
  rw [isInvertible_toEuclideanCLM_iff_det_ne_zero, det_ex1JacMatrix, ne_eq, mul_eq_zero,
    sq_eq_zero_iff]
  have h9 : (9 : ℝ) ≠ 0 := by norm_num
  have hsum : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hsum, ← euclid2_zero_zero, ne_eq, euclid2_ext_iff]
  tauto

/-- Each of the three roots of `ex1Fun` is regular (`det = 9 ≠ 0` and invertible Jacobian). -/
theorem ex1JacMatrix_roots_regular :
    (ex1JacMatrix 1 0).det = 9 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1JacMatrix 1 0)).IsInvertible ∧
      (ex1JacMatrix (-1 / 2) (Real.sqrt 3 / 2)).det = 9 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1JacMatrix (-1 / 2) (Real.sqrt 3 / 2))).IsInvertible ∧
      (ex1JacMatrix (-1 / 2) (-Real.sqrt 3 / 2)).det = 9 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1JacMatrix (-1 / 2) (-Real.sqrt 3 / 2))).IsInvertible := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hunit : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    calc
      (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = (1 + Real.sqrt 3 ^ 2) / 4 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have hd1 : (ex1JacMatrix 1 0).det = 9 := by
    rw [det_ex1JacMatrix]
    norm_num
  have hd2 : (ex1JacMatrix (-1 / 2) (Real.sqrt 3 / 2)).det = 9 := by
    rw [det_ex1JacMatrix, hunit]
    norm_num
  have hd3 : (ex1JacMatrix (-1 / 2) (-Real.sqrt 3 / 2)).det = 9 := by
    rw [det_ex1JacMatrix]
    have hunit' : (-1 / 2 : ℝ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = 1 := by linarith
    rw [hunit']
    norm_num
  refine ⟨hd1, ?_, hd2, ?_, hd3, ?_⟩
  · rw [isInvertible_toEuclideanCLM_iff_det_ne_zero, hd1]
    norm_num
  · rw [isInvertible_toEuclideanCLM_iff_det_ne_zero, hd2]
    norm_num
  · rw [isInvertible_toEuclideanCLM_iff_det_ne_zero, hd3]
    norm_num

end Example1

/-! ### 2. Example 4.2: Exponential-Trigonometric Benchmark System -/

section Example2

/-- Two-dimensional benchmark map `(x, y) ↦ (exp(x^2 + y^2) - 3, x + y - sin(3(x + y)))` from
Example 4.2 (Eq. (19)). -/
@[expose] noncomputable def ex2Fun (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 (Real.exp ((v 0) ^ 2 + (v 1) ^ 2) - 3)
    ((v 0) + (v 1) - Real.sin (3 * ((v 0) + (v 1))))

/-- Function-level defining formula for `ex2Fun`. -/
theorem ex2Fun_def :
    ex2Fun = fun v ↦
      euclid2 (Real.exp ((v 0) ^ 2 + (v 1) ^ 2) - 3)
        ((v 0) + (v 1) - Real.sin (3 * ((v 0) + (v 1)))) := rfl

/-- Pointwise evaluation formula for `ex2Fun`. -/
@[simp, grind =]
theorem ex2Fun_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ex2Fun v =
      euclid2 (Real.exp ((v 0) ^ 2 + (v 1) ^ 2) - 3)
        ((v 0) + (v 1) - Real.sin (3 * ((v 0) + (v 1)))) := rfl

/-- Coordinate evaluation formula for `ex2Fun (euclid2 x y)`. -/
theorem ex2Fun_euclid2 (x y : ℝ) :
    ex2Fun (euclid2 x y) =
      euclid2 (Real.exp (x ^ 2 + y ^ 2) - 3) (x + y - Real.sin (3 * (x + y))) := rfl

/-- Explicit `2 × 2` Jacobian matrix of `ex2Fun` at `(x, y)`. -/
@[expose] noncomputable def ex2JacMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * x * Real.exp (x ^ 2 + y ^ 2)
    | 0, 1 => 2 * y * Real.exp (x ^ 2 + y ^ 2)
    | 1, 0 => 1 - 3 * Real.cos (3 * (x + y))
    | 1, 1 => 1 - 3 * Real.cos (3 * (x + y))

/-- Function-level defining formula for `ex2JacMatrix`. -/
theorem ex2JacMatrix_def (x y : ℝ) :
    ex2JacMatrix x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 2 * x * Real.exp (x ^ 2 + y ^ 2)
        | 0, 1 => 2 * y * Real.exp (x ^ 2 + y ^ 2)
        | 1, 0 => 1 - 3 * Real.cos (3 * (x + y))
        | 1, 1 => 1 - 3 * Real.cos (3 * (x + y)) := rfl

/-- `(0, 0)` entry of `ex2JacMatrix x y`. -/
@[simp]
theorem ex2JacMatrix_zero_zero (x y : ℝ) :
    ex2JacMatrix x y 0 0 = 2 * x * Real.exp (x ^ 2 + y ^ 2) := rfl

/-- `(0, 1)` entry of `ex2JacMatrix x y`. -/
@[simp]
theorem ex2JacMatrix_zero_one (x y : ℝ) :
    ex2JacMatrix x y 0 1 = 2 * y * Real.exp (x ^ 2 + y ^ 2) := rfl

/-- `(1, 0)` entry of `ex2JacMatrix x y`. -/
@[simp]
theorem ex2JacMatrix_one_zero (x y : ℝ) :
    ex2JacMatrix x y 1 0 = 1 - 3 * Real.cos (3 * (x + y)) := rfl

/-- `(1, 1)` entry of `ex2JacMatrix x y`. -/
@[simp]
theorem ex2JacMatrix_one_one (x y : ℝ) :
    ex2JacMatrix x y 1 1 = 1 - 3 * Real.cos (3 * (x + y)) := rfl

/-- Total Fréchet derivative of `ex2Fun` at `euclid2 x y`. -/
theorem hasFDerivAt_ex2Fun (x y : ℝ) :
    HasFDerivAt ex2Fun (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2JacMatrix x y)) (euclid2 x y) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fst (x, y) := fst.hasFDerivAt
  have hy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) snd (x, y) := snd.hasFDerivAt
  have hf₁ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (p.1 ^ 2 + p.2 ^ 2) - 3)
        ((2 * x * Real.exp (x ^ 2 + y ^ 2)) • fst +
          (2 * y * Real.exp (x ^ 2 + y ^ 2)) • snd) (x, y) := by
    have h1 := ((hx.pow 2).add (hy.pow 2)).exp.sub_const 3
    convert h1 using 1
    ext <;> simp [fst, snd] <;> ring
  have hf₂ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2 - Real.sin (3 * (p.1 + p.2)))
        ((1 - 3 * Real.cos (3 * (x + y))) • fst +
          (1 - 3 * Real.cos (3 * (x + y))) • snd) (x, y) := by
    have hsum := hx.add hy
    have h2 := hsum.sub (hsum.const_mul 3).sin
    convert h2 using 1
    ext <;> simp [fst, snd] <;> ring
  exact hasFDerivAt_euclid2 (fun a b ↦ Real.exp (a ^ 2 + b ^ 2) - 3)
    (fun a b ↦ a + b - Real.sin (3 * (a + b))) hf₁ hf₂

/-- Closed-form determinant of `ex2JacMatrix x y`. -/
theorem det_ex2JacMatrix (x y : ℝ) :
    (ex2JacMatrix x y).det =
      2 * (x - y) * Real.exp (x ^ 2 + y ^ 2) * (1 - 3 * Real.cos (3 * (x + y))) := by
  rw [Matrix.det_fin_two]
  simp only [ex2JacMatrix_zero_zero, ex2JacMatrix_zero_one, ex2JacMatrix_one_zero,
    ex2JacMatrix_one_one]
  ring

/-- Exact characterization of the singular locus `{det J_f(x, y) = 0}` in Example 4.2: the
diagonal `y = x` together with the parallel lines `y = -x ± arccos(1/3)/3 + 2πk/3`. -/
theorem det_ex2JacMatrix_eq_zero_iff (x y : ℝ) :
    (ex2JacMatrix x y).det = 0 ↔
      y = x ∨
        ∃ k : ℤ,
          y = -x + Real.arccos (1 / 3) / 3 + 2 * Real.pi * k / 3 ∨
            y = -x - Real.arccos (1 / 3) / 3 + 2 * Real.pi * k / 3 := by
  rw [det_ex2JacMatrix]
  have hexp : Real.exp (x ^ 2 + y ^ 2) ≠ 0 := Real.exp_ne_zero _
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hcos_arccos : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hprod :
      2 * (x - y) * Real.exp (x ^ 2 + y ^ 2) * (1 - 3 * Real.cos (3 * (x + y))) = 0 ↔
        y = x ∨ Real.cos (3 * (x + y)) = Real.cos (Real.arccos (1 / 3)) := by
    rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, hcos_arccos]
    constructor
    · rintro (((h | h) | h) | h)
      · exact False.elim (h2 h)
      · exact Or.inl (by linarith)
      · exact False.elim (hexp h)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (Or.inl (Or.inr (by linarith)))
      · exact Or.inr (by linarith)
  rw [hprod, Real.cos_eq_cos_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, h | h⟩
    · refine ⟨-k, Or.inl ?_⟩
      push_cast
      linarith
    · refine ⟨k, Or.inr ?_⟩
      linarith
  · rintro ⟨k, h | h⟩
    · refine ⟨-k, Or.inl ?_⟩
      push_cast
      linarith
    · refine ⟨k, Or.inr ?_⟩
      linarith

private noncomputable def gEx2 (s : ℝ) : ℝ := s - Real.sin (3 * s)

private theorem hasDerivAt_gEx2 (s : ℝ) : HasDerivAt gEx2 (1 - 3 * Real.cos (3 * s)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 s := by
    simpa using (hasDerivAt_id s).const_mul 3
  convert h1.sub h2.sin using 1
  · ext t
    simp [gEx2, mul_comm]
  · ring

private theorem deriv_gEx2 (s : ℝ) : deriv gEx2 s = 1 - 3 * Real.cos (3 * s) :=
  (hasDerivAt_gEx2 s).deriv

private theorem continuous_gEx2 : Continuous gEx2 :=
  continuous_id.sub (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private theorem gEx2_neg (s : ℝ) : gEx2 (-s) = -gEx2 s := by
  simp only [gEx2, mul_neg, Real.sin_neg]
  ring

private theorem exists_unique_pos_root_gEx2 :
    ∃ sStar ∈ Set.Ioo (Real.arccos (1 / 3) / 3) 1,
      ∀ s : ℝ, gEx2 s = 0 ↔ s = 0 ∨ s = sStar ∨ s = -sStar := by
  set s₁ := Real.arccos (1 / 3) / 3
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hs₁_pos : 0 < s₁ := by
    have hac : 0 < Real.arccos (1 / 3) :=
      Real.arccos_pos.mpr (by norm_num : (1 / 3 : ℝ) < 1)
    dsimp only [s₁]
    linarith
  have hs₁_lt_one : s₁ < 1 := by
    have hac : Real.arccos (1 / 3) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 3)
    dsimp only [s₁]
    linarith
  have hcos_s₁ : Real.cos (3 * s₁) = 1 / 3 := by
    have h3s : 3 * s₁ = Real.arccos (1 / 3) := by dsimp [s₁]; ring
    rw [h3s]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_anti : StrictAntiOn (fun t : ℝ ↦ Real.cos (3 * t)) (Set.Icc 0 1) := by
    intro a ha b hb hab
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · linarith
  have hg_anti : StrictAntiOn gEx2 (Set.Icc 0 s₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 s₁) continuous_gEx2.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [deriv_gEx2]
    have hlt : Real.cos (3 * s₁) < Real.cos (3 * t) :=
      hcos_anti ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 hs₁_lt_one)⟩
        ⟨le_of_lt hs₁_pos, le_of_lt hs₁_lt_one⟩ ht.2
    linarith
  have hg_mono : StrictMonoOn gEx2 (Set.Icc s₁ 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s₁ 1) continuous_gEx2.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [deriv_gEx2]
    have hlt : Real.cos (3 * t) < Real.cos (3 * s₁) :=
      hcos_anti ⟨le_of_lt hs₁_pos, le_of_lt hs₁_lt_one⟩
        ⟨le_of_lt (lt_trans hs₁_pos ht.1), le_of_lt ht.2⟩ ht.1
    linarith
  have hg0 : gEx2 0 = 0 := by simp [gEx2]
  have hgs₁_neg : gEx2 s₁ < 0 := by
    rw [← hg0]
    exact hg_anti ⟨le_rfl, le_of_lt hs₁_pos⟩ ⟨le_of_lt hs₁_pos, le_rfl⟩ hs₁_pos
  have hg1_pos : 0 < gEx2 1 := by
    have hsin3 : Real.sin 3 < 1 := by
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith : (Real.pi - 3 : ℝ) < Real.pi / 2)
      rw [Real.sin_pi_sub, Real.sin_pi_div_two] at hlt
      exact hlt
    dsimp [gEx2]
    simp only [mul_one]
    linarith
  obtain ⟨sStar, hsStar_mem, hsStar_root⟩ :=
    intermediate_value_Icc (le_of_lt hs₁_lt_one) continuous_gEx2.continuousOn
      ⟨le_of_lt hgs₁_neg, le_of_lt hg1_pos⟩
  have hsStar_ne_s₁ : sStar ≠ s₁ := by
    intro h
    rw [h] at hsStar_root
    linarith
  have hsStar_ne_one : sStar ≠ 1 := by
    intro h
    rw [h] at hsStar_root
    linarith
  have hsStar_ioo : sStar ∈ Set.Ioo s₁ 1 :=
    ⟨lt_of_le_of_ne hsStar_mem.1 (Ne.symm hsStar_ne_s₁), lt_of_le_of_ne hsStar_mem.2 hsStar_ne_one⟩
  have hpos_iff : ∀ s : ℝ, 0 < s → (gEx2 s = 0 ↔ s = sStar) := by
    intro s hs
    constructor
    · intro hgs
      by_cases hle1 : s ≤ s₁
      · have hlt := hg_anti ⟨le_rfl, le_of_lt hs₁_pos⟩ ⟨le_of_lt hs, hle1⟩ hs
        linarith
      · push Not at hle1
        by_cases hle2 : s ≤ 1
        · exact hg_mono.injOn ⟨le_of_lt hle1, hle2⟩ hsStar_mem (hgs.trans hsStar_root.symm)
        · push Not at hle2
          have hsin : Real.sin (3 * s) ≤ 1 := Real.sin_le_one _
          dsimp [gEx2] at hgs
          linarith
    · rintro rfl
      exact hsStar_root
  refine ⟨sStar, hsStar_ioo, fun s ↦ ?_⟩
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hneg_pos : 0 < -s := neg_pos.mpr hs_neg
    have hiff : gEx2 s = 0 ↔ gEx2 (-s) = 0 := by
      rw [gEx2_neg]
      exact neg_eq_zero.symm
    rw [hiff, hpos_iff (-s) hneg_pos]
    constructor
    · intro h
      exact Or.inr (Or.inr (by linarith))
    · rintro (h | h | h)
      · linarith
      · linarith [hsStar_ioo.1]
      · linarith
  · simp [hg0]
  · rw [hpos_iff s hs_pos]
    constructor
    · intro h
      exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · linarith
      · exact h
      · linarith [hsStar_ioo.1]

/-- Existence and exact characterization of the six regular zeros of `ex2Fun` inside
`[-1.5, 1.5]^2` in Example 4.2. -/
theorem exists_six_regular_zeros_ex2Fun :
    ∃ sStar ∈ Set.Ioo (0 : ℝ) 1,
      (∀ s : ℝ, s - Real.sin (3 * s) = 0 ↔ s = 0 ∨ s = sStar ∨ s = -sStar) ∧
      (∀ s ∈ ({0, sStar, -sStar} : Set ℝ), 0 < 2 * Real.log 3 - s ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        ex2Fun v = 0 ↔
          ∃ s ∈ ({0, sStar, -sStar} : Set ℝ), ∃ σ ∈ ({(1 : ℝ), -1} : Set ℝ),
            v = euclid2 ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2)
              ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2)) ∧
      (∀ s₁ ∈ ({0, sStar, -sStar} : Set ℝ), ∀ σ₁ ∈ ({(1 : ℝ), -1} : Set ℝ),
        ∀ s₂ ∈ ({0, sStar, -sStar} : Set ℝ), ∀ σ₂ ∈ ({(1 : ℝ), -1} : Set ℝ),
          euclid2 ((s₁ + σ₁ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2)) / 2)
              ((s₁ - σ₁ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2)) / 2) =
            euclid2 ((s₂ + σ₂ * Real.sqrt (2 * Real.log 3 - s₂ ^ 2)) / 2)
              ((s₂ - σ₂ * Real.sqrt (2 * Real.log 3 - s₂ ^ 2)) / 2) →
            s₁ = s₂ ∧ σ₁ = σ₂) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ex2Fun v = 0 →
        |v 0| ≤ 3 / 2 ∧ |v 1| ≤ 3 / 2 ∧ (ex2JacMatrix (v 0) (v 1)).det ≠ 0) := by
  obtain ⟨sStar, hsStar_ioo, hsStar_roots⟩ := exists_unique_pos_root_gEx2
  have hs₁_pos : 0 < Real.arccos (1 / 3) / 3 := by
    have hac : 0 < Real.arccos (1 / 3) :=
      Real.arccos_pos.mpr (by norm_num : (1 / 3 : ℝ) < 1)
    linarith
  have hsStar_mem : sStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hs₁_pos hsStar_ioo.1, hsStar_ioo.2⟩
  have hlog_gt_one : 1 < Real.log 3 := by
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 < 9 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlog2 : (2 : ℝ) < Real.log 9 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [h9, Real.log_pow] at hlog2
    norm_num at hlog2
    linarith
  have hlog_lt_two : Real.log 3 < 2 := by
    have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      nlinarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hdisc_pos : ∀ s ∈ ({0, sStar, -sStar} : Set ℝ), 0 < 2 * Real.log 3 - s ^ 2 := by
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · linarith
    · nlinarith [hsStar_mem.1, hsStar_mem.2]
    · nlinarith [hsStar_mem.1, hsStar_mem.2]
  have hzero_iff :
      ∀ v : EuclideanSpace ℝ (Fin 2),
        ex2Fun v = 0 ↔
          ∃ s ∈ ({0, sStar, -sStar} : Set ℝ), ∃ σ ∈ ({(1 : ℝ), -1} : Set ℝ),
            v = euclid2 ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2)
              ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) := by
    intro v
    rw [ex2Fun_apply, ← euclid2_zero_zero, euclid2_ext_iff, sub_eq_zero]
    have hexp_eq :
        Real.exp ((v 0) ^ 2 + (v 1) ^ 2) = 3 ↔ (v 0) ^ 2 + (v 1) ^ 2 = Real.log 3 := by
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_injective.eq_iff
    rw [hexp_eq]
    change (v 0) ^ 2 + (v 1) ^ 2 = Real.log 3 ∧ gEx2 (v 0 + v 1) = 0 ↔ _
    rw [hsStar_roots]
    constructor
    · rintro ⟨hnorm, hs_mem⟩
      have hs_set : v 0 + v 1 ∈ ({0, sStar, -sStar} : Set ℝ) := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs_mem
      have hdisc := hdisc_pos (v 0 + v 1) hs_set
      have hdiff_sq : (v 0 - v 1) ^ 2 = Real.sqrt (2 * Real.log 3 - (v 0 + v 1) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hdisc)]
        linarith
      rw [sq_eq_sq_iff_eq_or_eq_neg] at hdiff_sq
      refine ⟨v 0 + v 1, hs_set, ?_⟩
      rcases hdiff_sq with hpos | hneg
      · refine ⟨1, by simp, ?_⟩
        conv_lhs => rw [← euclid2_eta v]
        rw [euclid2_ext_iff]
        constructor <;> linarith
      · refine ⟨-1, by simp, ?_⟩
        conv_lhs => rw [← euclid2_eta v]
        rw [euclid2_ext_iff]
        constructor <;> linarith
    · rintro ⟨s, hs_set, σ, hσ_set, rfl⟩
      have hdisc := hdisc_pos s hs_set
      have hsq : Real.sqrt (2 * Real.log 3 - s ^ 2) ^ 2 = 2 * Real.log 3 - s ^ 2 :=
        Real.sq_sqrt (le_of_lt hdisc)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs_set hσ_set
      have hσ_sq : σ ^ 2 = 1 := by
        rcases hσ_set with rfl | rfl <;> norm_num
      simp only [euclid2_zero, euclid2_one]
      refine ⟨?_, ?_⟩
      · calc
          ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2 +
              ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2
            = (s ^ 2 + σ ^ 2 * Real.sqrt (2 * Real.log 3 - s ^ 2) ^ 2) / 2 := by ring
          _ = (s ^ 2 + 1 * (2 * Real.log 3 - s ^ 2)) / 2 := by rw [hσ_sq, hsq]
          _ = Real.log 3 := by ring
      · have hsum :
            (s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 +
              (s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 = s := by ring
        rw [hsum]
        exact hs_set
  have hinj :
      ∀ s₁ ∈ ({0, sStar, -sStar} : Set ℝ), ∀ σ₁ ∈ ({(1 : ℝ), -1} : Set ℝ),
        ∀ s₂ ∈ ({0, sStar, -sStar} : Set ℝ), ∀ σ₂ ∈ ({(1 : ℝ), -1} : Set ℝ),
          euclid2 ((s₁ + σ₁ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2)) / 2)
              ((s₁ - σ₁ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2)) / 2) =
            euclid2 ((s₂ + σ₂ * Real.sqrt (2 * Real.log 3 - s₂ ^ 2)) / 2)
              ((s₂ - σ₂ * Real.sqrt (2 * Real.log 3 - s₂ ^ 2)) / 2) →
            s₁ = s₂ ∧ σ₁ = σ₂ := by
    intro s₁ hs₁ σ₁ _ s₂ _ σ₂ _ heq
    rw [euclid2_ext_iff] at heq
    have hs_eq : s₁ = s₂ := by linarith [heq.1, heq.2]
    subst hs_eq
    have hdisc := hdisc_pos s₁ hs₁
    have hsqrt_ne : Real.sqrt (2 * Real.log 3 - s₁ ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hdisc)
    have hmul : σ₁ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2) =
        σ₂ * Real.sqrt (2 * Real.log 3 - s₁ ^ 2) := by linarith [heq.1, heq.2]
    exact ⟨rfl, mul_right_cancel₀ hsqrt_ne hmul⟩
  have hcos_anti : StrictAntiOn (fun t : ℝ ↦ Real.cos (3 * t)) (Set.Icc 0 1) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    intro a ha b hb hab
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · linarith
  have hs₁_lt_one : Real.arccos (1 / 3) / 3 < 1 := by
    have hac : Real.arccos (1 / 3) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 3)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hcos_sStar_ne : 1 - 3 * Real.cos (3 * sStar) ≠ 0 := by
    have hcos_s₁ : Real.cos (3 * (Real.arccos (1 / 3) / 3)) = 1 / 3 := by
      have h3s : 3 * (Real.arccos (1 / 3) / 3) = Real.arccos (1 / 3) := by ring
      rw [h3s]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    have hlt := hcos_anti ⟨le_of_lt hs₁_pos, le_of_lt hs₁_lt_one⟩
      ⟨le_of_lt hsStar_mem.1, le_of_lt hsStar_mem.2⟩ hsStar_ioo.1
    linarith
  have hbox_reg :
      ∀ v : EuclideanSpace ℝ (Fin 2), ex2Fun v = 0 →
        |v 0| ≤ 3 / 2 ∧ |v 1| ≤ 3 / 2 ∧ (ex2JacMatrix (v 0) (v 1)).det ≠ 0 := by
    intro v hv
    rcases (hzero_iff v).mp hv with ⟨s, hs_set, σ, hσ_set, rfl⟩
    have hdisc := hdisc_pos s hs_set
    have hsq : Real.sqrt (2 * Real.log 3 - s ^ 2) ^ 2 = 2 * Real.log 3 - s ^ 2 :=
      Real.sq_sqrt (le_of_lt hdisc)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs_set hσ_set
    have hσ_sq : σ ^ 2 = 1 := by
      rcases hσ_set with rfl | rfl <;> norm_num
    have hσ_ne : σ ≠ 0 := by
      rcases hσ_set with rfl | rfl <;> norm_num
    simp only [euclid2_zero, euclid2_one]
    have hnorm :
        ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2 +
          ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2 = Real.log 3 := by
      calc
        ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2 +
            ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2
          = (s ^ 2 + σ ^ 2 * Real.sqrt (2 * Real.log 3 - s ^ 2) ^ 2) / 2 := by ring
        _ = (s ^ 2 + 1 * (2 * Real.log 3 - s ^ 2)) / 2 := by rw [hσ_sq, hsq]
        _ = Real.log 3 := by ring
    have hb0 : |(s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2)]
    have hb1 : |(s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2| ≤ 3 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2)]
    refine ⟨hb0, hb1, ?_⟩
    rw [det_ex2JacMatrix]
    have hdiff :
        (s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 -
          (s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 =
        σ * Real.sqrt (2 * Real.log 3 - s ^ 2) := by ring
    have hsum :
        (s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 +
          (s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2 = s := by ring
    rw [hdiff, hsum]
    have hsqrt_ne : Real.sqrt (2 * Real.log 3 - s ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hdisc)
    have hexp_ne :
        Real.exp (((s + σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2 +
          ((s - σ * Real.sqrt (2 * Real.log 3 - s ^ 2)) / 2) ^ 2) ≠ 0 :=
      Real.exp_ne_zero _
    have hcos_ne : 1 - 3 * Real.cos (3 * s) ≠ 0 := by
      rcases hs_set with rfl | rfl | rfl
      · norm_num
      · exact hcos_sStar_ne
      · have hneg : Real.cos (3 * -sStar) = Real.cos (3 * sStar) := by
          rw [mul_neg, Real.cos_neg]
        rw [hneg]
        exact hcos_sStar_ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hσ_ne hsqrt_ne))
      hexp_ne) hcos_ne
  exact ⟨sStar, hsStar_mem, hsStar_roots, hdisc_pos, hzero_iff, hinj, hbox_reg⟩

end Example2

/-! ### 3. Example 4.3: Unique Root System and Local Attractor Properties -/

section Example3

/-- Two-dimensional polynomial map `(x, y) ↦ (-x^2 + y + 3, -xy - x + 4)` from Example 4.3
(Eq. (20)). -/
@[expose] def ex3Fun (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  euclid2 (-(v 0) ^ 2 + (v 1) + 3) (-(v 0) * (v 1) - (v 0) + 4)

/-- Function-level defining formula for `ex3Fun`. -/
theorem ex3Fun_def :
    ex3Fun = fun v ↦ euclid2 (-(v 0) ^ 2 + (v 1) + 3) (-(v 0) * (v 1) - (v 0) + 4) := rfl

/-- Pointwise evaluation formula for `ex3Fun`. -/
@[simp, grind =]
theorem ex3Fun_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ex3Fun v = euclid2 (-(v 0) ^ 2 + (v 1) + 3) (-(v 0) * (v 1) - (v 0) + 4) := rfl

/-- Coordinate evaluation formula for `ex3Fun (euclid2 x y)`. -/
theorem ex3Fun_euclid2 (x y : ℝ) :
    ex3Fun (euclid2 x y) = euclid2 (-x ^ 2 + y + 3) (-x * y - x + 4) := rfl

/-- `ex3Fun` has the unique real zero `(2, 1)`. -/
theorem ex3Fun_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ex3Fun v = 0 ↔ v = euclid2 2 1 := by
  rw [ex3Fun_apply, ← euclid2_zero_zero, euclid2_ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : v 1 - (v 0) ^ 2 + 3 = 0 := by linarith
    have hcubic : (v 0 - 2) * ((v 0 + 1) ^ 2 + 1) = 0 := by
      linear_combination -h2 - (v 0) * hy
    have hquad_pos : 0 < (v 0 + 1) ^ 2 + 1 := by positivity
    have hx : v 0 = 2 := by
      rcases mul_eq_zero.mp hcubic with hx2 | hq
      · linarith
      · linarith
    have hy1 : v 1 = 1 := by
      rw [hx] at hy
      linarith
    rw [← euclid2_eta v, euclid2_ext_iff]
    exact ⟨hx, hy1⟩
  · rintro rfl
    simp only [euclid2_zero, euclid2_one]
    constructor <;> norm_num

/-- Explicit `2 × 2` Jacobian matrix of `ex3Fun` at `(x, y)`. -/
@[expose] def ex3JacMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 * x
    | 0, 1 => 1
    | 1, 0 => -(y + 1)
    | 1, 1 => -x

/-- Function-level defining formula for `ex3JacMatrix`. -/
theorem ex3JacMatrix_def (x y : ℝ) :
    ex3JacMatrix x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -2 * x
        | 0, 1 => 1
        | 1, 0 => -(y + 1)
        | 1, 1 => -x := rfl

/-- `(0, 0)` entry of `ex3JacMatrix x y`. -/
@[simp]
theorem ex3JacMatrix_zero_zero (x y : ℝ) : ex3JacMatrix x y 0 0 = -2 * x := rfl

/-- `(0, 1)` entry of `ex3JacMatrix x y`. -/
@[simp]
theorem ex3JacMatrix_zero_one (x y : ℝ) : ex3JacMatrix x y 0 1 = 1 := rfl

/-- `(1, 0)` entry of `ex3JacMatrix x y`. -/
@[simp]
theorem ex3JacMatrix_one_zero (x y : ℝ) : ex3JacMatrix x y 1 0 = -(y + 1) := rfl

/-- `(1, 1)` entry of `ex3JacMatrix x y`. -/
@[simp]
theorem ex3JacMatrix_one_one (x y : ℝ) : ex3JacMatrix x y 1 1 = -x := rfl

/-- Total Fréchet derivative of `ex3Fun` at `euclid2 x y`. -/
theorem hasFDerivAt_ex3Fun (x y : ℝ) :
    HasFDerivAt ex3Fun (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex3JacMatrix x y)) (euclid2 x y) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fst (x, y) := fst.hasFDerivAt
  have hy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) snd (x, y) := snd.hasFDerivAt
  have hf₁ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 + 3)
        ((-2 * x) • fst + (1 : ℝ) • snd) (x, y) := by
    have h1 := (((hx.pow 2).neg).add hy).add_const 3
    convert h1 using 1
    ext <;> simp [fst, snd]
  have hf₂ :
      HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 * p.2 - p.1 + 4)
        ((-(y + 1)) • fst + (-x) • snd) (x, y) := by
    have h2 := (((hx.neg.mul hy).sub hx)).add_const 4
    convert h2 using 1
    ext <;> simp [fst, snd]
    ring
  exact hasFDerivAt_euclid2 (fun a b ↦ -a ^ 2 + b + 3) (fun a b ↦ -a * b - a + 4) hf₁ hf₂

/-- Closed-form determinant of `ex3JacMatrix x y`. -/
theorem det_ex3JacMatrix (x y : ℝ) : (ex3JacMatrix x y).det = 2 * x ^ 2 + y + 1 := by
  rw [Matrix.det_fin_two]
  simp only [ex3JacMatrix_zero_zero, ex3JacMatrix_zero_one, ex3JacMatrix_one_zero,
    ex3JacMatrix_one_one]
  ring

/-- The singular locus of `ex3JacMatrix` is the parabola `y = -2 x^2 - 1`. -/
theorem det_ex3JacMatrix_eq_zero_iff (x y : ℝ) :
    (ex3JacMatrix x y).det = 0 ↔ y = -2 * x ^ 2 - 1 := by
  rw [det_ex3JacMatrix]
  constructor <;> intro h <;> linarith

/-- Regularity and local Hurwitz stability (`det = 10 > 0`, `trace = -6 < 0`) of the Jacobian of
`ex3Fun` at the unique root `(2, 1)`. -/
theorem ex3JacMatrix_root_regular :
    (ex3JacMatrix 2 1).det = 10 ∧
      (ex3JacMatrix 2 1).trace = -6 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (ex3JacMatrix 2 1)).IsInvertible := by
  have hd : (ex3JacMatrix 2 1).det = 10 := by
    rw [det_ex3JacMatrix]
    norm_num
  have htr : (ex3JacMatrix 2 1).trace = -6 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, ex3JacMatrix_zero_zero, ex3JacMatrix_one_one]
    norm_num
  refine ⟨hd, htr, ?_⟩
  rw [isInvertible_toEuclideanCLM_iff_det_ne_zero, hd]
  norm_num

/-- The characteristic polynomial `λ^2 - tr(J) λ + det(J) = (λ + 3)^2 + 1` of `ex3JacMatrix 2 1`
is strictly positive for every real `λ`, confirming complex-conjugate eigenvalues `-3 ± i` with
negative real part and nonzero imaginary part (spiral attractor). -/
theorem ex3JacMatrix_root_charpoly_pos (lam : ℝ) :
    0 < lam ^ 2 - (ex3JacMatrix 2 1).trace * lam + (ex3JacMatrix 2 1).det := by
  rcases ex3JacMatrix_root_regular with ⟨hd, htr, _⟩
  rw [hd, htr]
  nlinarith [sq_nonneg (lam + 3)]

end Example3

end Papers.arxiv_1809_04337
