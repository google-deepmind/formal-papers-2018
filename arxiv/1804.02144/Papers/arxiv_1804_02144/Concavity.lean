module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazim Shakhatreh, Abdallah Khreishah,
   "Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices", arXiv:1804.02144
   (v1), https://arxiv.org/abs/1804.02144. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_1804_02144.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Concavity of the Reduced 2D UAV Placement Objective (Theorem 2)

Formalizes Section III (Theorem 2, Equations (11)–(19), and Figure 4) of Hazim Shakhatreh and
Abdallah Khreishah,
*Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices* (`arXiv:1804.02144v1`).

## Main declarations

- `Papers.arxiv_1804_02144.kernelObj`: single-user inverse-squared-distance objective kernel
  `((X_u - x_i)^2 + (Y_u - y_i)^2 + z_min^2)⁻¹` (Equation (11)).
- `Papers.arxiv_1804_02144.kernelDerivX`, `Papers.arxiv_1804_02144.kernelDerivY`,
  `Papers.arxiv_1804_02144.kernelDerivXX`, `Papers.arxiv_1804_02144.kernelDerivYY`,
  `Papers.arxiv_1804_02144.kernelDerivXY`: explicit first and second partial derivatives of
  `kernelObj` (Equations (13) and (16)).
- `Papers.arxiv_1804_02144.kernelHessianDet_eq`,
  `Papers.arxiv_1804_02144.kernelDerivXX_nonpos_of_cond_a`,
  `Papers.arxiv_1804_02144.kernelDerivYY_nonpos_of_cond_b`,
  `Papers.arxiv_1804_02144.kernelHessianDet_nonneg_of_cond_c`,
  `Papers.arxiv_1804_02144.cond_c_implies_cond_ab`,
  `Papers.arxiv_1804_02144.hessianQuadForm_nonpos`: negative semidefiniteness of the 2×2
  Hessian under the altitude condition `z_min^2 ≥ 3 ((X_u - x_i)^2 + (Y_u - y_i)^2)`
  (Equations (12), (14)–(15), and (17)–(19)).
- `Papers.arxiv_1804_02144.hasDerivAt_kernelObj_line`,
  `Papers.arxiv_1804_02144.hasDerivAt_kernelDeriv_line`,
  `Papers.arxiv_1804_02144.concaveOn_kernelObj`: second-derivative test along line segments
  establishing concavity of `kernelObj` whenever `z_min ≥ √3 d_max`.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.theorem2_concaveOn_reducedObjective`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.theorem2_concaveOn_lifetimeAtZMin`: Theorem 2,
  concavity of the reduced 2D objective (10) and total lifetime at `z_min` when
  `z_min > √3 d_max` (and weakly for `z_min ≥ √3 d_max`).

## Source correspondence

- `bare_conf.tex` (`arXiv:1804.02144v1`): Section III (`L222-310`, Theorem 2,
  Equations (11)–(19), Figure 4).
-/

@[expose] public section

namespace Papers.arxiv_1804_02144

open scoped BigOperators

/-! ### Single-User Objective Kernel and Partial Derivatives (Eqs. (11), (13), (16)) -/

/-- Single-user inverse-squared-distance kernel
`f(X_u, Y_u) = 1 / ((X_u - x_i)^2 + (Y_u - y_i)^2 + z_min^2)` (Equation (11)). -/
noncomputable def kernelObj (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2)

/-- Definitional unfolding of `kernelObj`. -/
theorem kernelObj_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelObj p zMin xy = 1 / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) := rfl

/-- First partial derivative `∂f / ∂X_u = -2(X_u - x_i) / D^2` (Equation (13)). -/
noncomputable def kernelDerivX (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * (xy 0 - p 0) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 2

/-- Definitional unfolding of `kernelDerivX`. -/
theorem kernelDerivX_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivX p zMin xy =
      -2 * (xy 0 - p 0) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 := rfl

/-- First partial derivative `∂f / ∂Y_u = -2(Y_u - y_i) / D^2`. -/
noncomputable def kernelDerivY (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * (xy 1 - p 1) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 2

/-- Definitional unfolding of `kernelDerivY`. -/
theorem kernelDerivY_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivY p zMin xy =
      -2 * (xy 1 - p 1) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 := rfl

/-- Second partial derivative
`∂²f / ∂X_u² = (6(X_u - x_i)^2 - 2(Y_u - y_i)^2 - 2z_min^2) / D^3` (Equation (13)). -/
noncomputable def kernelDerivXX (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (6 * (xy 0 - p 0) ^ 2 - 2 * (xy 1 - p 1) ^ 2 - 2 * zMin ^ 2) /
    ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3

/-- Definitional unfolding of `kernelDerivXX`. -/
theorem kernelDerivXX_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivXX p zMin xy =
      (6 * (xy 0 - p 0) ^ 2 - 2 * (xy 1 - p 1) ^ 2 - 2 * zMin ^ 2) /
        ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3 := rfl

/-- Second partial derivative
`∂²f / ∂Y_u² = (6(Y_u - y_i)^2 - 2(X_u - x_i)^2 - 2z_min^2) / D^3`. -/
noncomputable def kernelDerivYY (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (6 * (xy 1 - p 1) ^ 2 - 2 * (xy 0 - p 0) ^ 2 - 2 * zMin ^ 2) /
    ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3

/-- Definitional unfolding of `kernelDerivYY`. -/
theorem kernelDerivYY_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivYY p zMin xy =
      (6 * (xy 1 - p 1) ^ 2 - 2 * (xy 0 - p 0) ^ 2 - 2 * zMin ^ 2) /
        ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3 := rfl

/-- Mixed second partial derivative
`∂²f / (∂X_u ∂Y_u) = 8(X_u - x_i)(Y_u - y_i) / D^3` (Equation (16)). -/
noncomputable def kernelDerivXY (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  8 * (xy 0 - p 0) * (xy 1 - p 1) /
    ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3

/-- Definitional unfolding of `kernelDerivXY`. -/
theorem kernelDerivXY_def (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivXY p zMin xy =
      8 * (xy 0 - p 0) * (xy 1 - p 1) /
        ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 3 := rfl

private theorem denom_pos_of_ne_zero (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    0 < (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 := by
  positivity

/-- Quotient-rule expansion of `∂²f / ∂X_u²` matching the intermediate steps of Equation (13). -/
theorem kernelDerivXX_eq_quotient (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivXX p zMin xy =
      (-2 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 +
        8 * (xy 0 - p 0) ^ 2 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2)) /
        ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 4 := by
  have hD : (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 ≠ 0 :=
    (denom_pos_of_ne_zero p hz xy).ne'
  rw [kernelDerivXX_def]
  field_simp
  ring

/-! ### Hessian Determinant and Negative Semidefiniteness (Eqs. (12), (14)–(15), (17)–(19)) -/

/-- Closed-form determinant of the 2×2 Hessian of `kernelObj` (Equation (17)):
`(∂²f/∂X_u²)(∂²f/∂Y_u²) - (∂²f/(∂X_u ∂Y_u))^2` equals
`(-12(X_u - x_i)^2 - 12(Y_u - y_i)^2 + 4z_min^2) / D^5`. -/
theorem kernelHessianDet_eq (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    kernelDerivXX p zMin xy * kernelDerivYY p zMin xy - (kernelDerivXY p zMin xy) ^ 2 =
      (-12 * (xy 0 - p 0) ^ 2 - 12 * (xy 1 - p 1) ^ 2 + 4 * zMin ^ 2) /
        ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2) ^ 5 := by
  have hD : (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 ≠ 0 :=
    (denom_pos_of_ne_zero p hz xy).ne'
  rw [kernelDerivXX_def, kernelDerivYY_def, kernelDerivXY_def]
  field_simp
  ring

/-- Hessian condition (a) (Equation (14)): `∂²f / ∂X_u² ≤ 0` when
`z_min^2 ≥ 3(X_u - x_i)^2 - (Y_u - y_i)^2`. -/
theorem kernelDerivXX_nonpos_of_cond_a (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2))
    (ha : 3 * (xy 0 - p 0) ^ 2 - (xy 1 - p 1) ^ 2 ≤ zMin ^ 2) :
    kernelDerivXX p zMin xy ≤ 0 := by
  have hD : 0 < (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 :=
    denom_pos_of_ne_zero p hz xy
  rw [kernelDerivXX_def]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hD.le 3)

/-- Hessian condition (b) (Equation (15)): `∂²f / ∂Y_u² ≤ 0` when
`z_min^2 ≥ 3(Y_u - y_i)^2 - (X_u - x_i)^2`. -/
theorem kernelDerivYY_nonpos_of_cond_b (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2))
    (hb : 3 * (xy 1 - p 1) ^ 2 - (xy 0 - p 0) ^ 2 ≤ zMin ^ 2) :
    kernelDerivYY p zMin xy ≤ 0 := by
  have hD : 0 < (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 :=
    denom_pos_of_ne_zero p hz xy
  rw [kernelDerivYY_def]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hD.le 3)

/-- Hessian condition (c) (Equation (18)): determinant is nonnegative when
`z_min^2 ≥ 3((X_u - x_i)^2 + (Y_u - y_i)^2)`. -/
theorem kernelHessianDet_nonneg_of_cond_c (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2))
    (hc : 3 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2) ≤ zMin ^ 2) :
    0 ≤ kernelDerivXX p zMin xy * kernelDerivYY p zMin xy - (kernelDerivXY p zMin xy) ^ 2 := by
  have hD : 0 < (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + zMin ^ 2 :=
    denom_pos_of_ne_zero p hz xy
  rw [kernelHessianDet_eq p hz xy]
  exact div_nonneg (by linarith) (pow_nonneg hD.le 5)

/-- Implication among the three second-order conditions (Equation (19)): condition (c) implies
both conditions (a) and (b). -/
theorem cond_c_implies_cond_ab (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2))
    (hc : 3 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2) ≤ zMin ^ 2) :
    3 * (xy 0 - p 0) ^ 2 - (xy 1 - p 1) ^ 2 ≤ zMin ^ 2 ∧
      3 * (xy 1 - p 1) ^ 2 - (xy 0 - p 0) ^ 2 ≤ zMin ^ 2 := by
  constructor <;> nlinarith [sq_nonneg (xy 0 - p 0), sq_nonneg (xy 1 - p 1)]

/-- Negative semidefiniteness of the 2×2 Hessian quadratic form of `kernelObj` (Equation (12))
under condition (c). -/
theorem hessianQuadForm_nonpos (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2))
    (hc : 3 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2) ≤ zMin ^ 2) (vx vy : ℝ) :
    kernelDerivXX p zMin xy * vx ^ 2 + 2 * kernelDerivXY p zMin xy * vx * vy +
      kernelDerivYY p zMin xy * vy ^ 2 ≤ 0 := by
  obtain ⟨ha, hb⟩ := cond_c_implies_cond_ab p zMin xy hc
  have hxx : kernelDerivXX p zMin xy ≤ 0 := kernelDerivXX_nonpos_of_cond_a p hz xy ha
  have hyy : kernelDerivYY p zMin xy ≤ 0 := kernelDerivYY_nonpos_of_cond_b p hz xy hb
  have hdet :
      0 ≤ kernelDerivXX p zMin xy * kernelDerivYY p zMin xy - (kernelDerivXY p zMin xy) ^ 2 :=
    kernelHessianDet_nonneg_of_cond_c p hz xy hc
  by_cases hxx0 : kernelDerivXX p zMin xy = 0
  · have hxy0 : kernelDerivXY p zMin xy = 0 := by
      have hsq : (kernelDerivXY p zMin xy) ^ 2 ≤ 0 := by
        rw [hxx0, zero_mul, zero_sub] at hdet
        linarith
      nlinarith [sq_nonneg (kernelDerivXY p zMin xy)]
    rw [hxx0, hxy0]
    nlinarith [sq_nonneg vy]
  · have hneg : 0 < -kernelDerivXX p zMin xy :=
      neg_pos.mpr (lt_of_le_of_ne hxx hxx0)
    have hscaled :
        (-kernelDerivXX p zMin xy) *
          (kernelDerivXX p zMin xy * vx ^ 2 + 2 * kernelDerivXY p zMin xy * vx * vy +
            kernelDerivYY p zMin xy * vy ^ 2) ≤ 0 := by
      have hid :
          (-kernelDerivXX p zMin xy) *
            (kernelDerivXX p zMin xy * vx ^ 2 + 2 * kernelDerivXY p zMin xy * vx * vy +
              kernelDerivYY p zMin xy * vy ^ 2) =
          -((kernelDerivXX p zMin xy * vx + kernelDerivXY p zMin xy * vy) ^ 2 +
            (kernelDerivXX p zMin xy * kernelDerivYY p zMin xy -
              (kernelDerivXY p zMin xy) ^ 2) * vy ^ 2) := by
        ring
      rw [hid]
      nlinarith [sq_nonneg (kernelDerivXX p zMin xy * vx + kernelDerivXY p zMin xy * vy),
        sq_nonneg vy]
    exact nonpos_of_mul_nonpos_right hscaled hneg

/-! ### Line-Restriction Derivatives and Concavity of `kernelObj` -/

private theorem seg_coord_zero (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (a + t • (b - a)) 0 = a 0 + t * (b 0 - a 0) := by
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private theorem seg_coord_one (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (a + t • (b - a)) 1 = a 1 + t * (b 1 - a 1) := by
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private theorem hasDerivAt_seg_dx (p a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ (a + s • (b - a)) 0 - p 0) (b 0 - a 0) t := by
  have h1 : HasDerivAt (fun s ↦ (a 0 - p 0) + s * (b 0 - a 0)) (b 0 - a 0) t := by
    simpa using ((hasDerivAt_id t).mul_const (b 0 - a 0)).const_add (a 0 - p 0)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have h0 : (a + s • (b - a)) 0 = a 0 + s * (b 0 - a 0) := seg_coord_zero a b s
  rw [h0]
  ring

private theorem hasDerivAt_seg_dy (p a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ (a + s • (b - a)) 1 - p 1) (b 1 - a 1) t := by
  have h1 : HasDerivAt (fun s ↦ (a 1 - p 1) + s * (b 1 - a 1)) (b 1 - a 1) t := by
    simpa using ((hasDerivAt_id t).mul_const (b 1 - a 1)).const_add (a 1 - p 1)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have h1' : (a + s • (b - a)) 1 = a 1 + s * (b 1 - a 1) := seg_coord_one a b s
  rw [h1']
  ring

private theorem hasDerivAt_seg_denom (p : EuclideanSpace ℝ (Fin 2)) (zMin : ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ((a + s • (b - a)) 0 - p 0) ^ 2 + ((a + s • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2)
      (2 * ((a + t • (b - a)) 0 - p 0) * (b 0 - a 0) +
        2 * ((a + t • (b - a)) 1 - p 1) * (b 1 - a 1)) t := by
  have hx2 := (hasDerivAt_seg_dx p a b t).pow 2
  have hy2 := (hasDerivAt_seg_dy p a b t).pow 2
  simpa [Nat.cast_ofNat, mul_assoc] using (hx2.add hy2).add_const (zMin ^ 2)

/-- First derivative of `t ↦ kernelObj p zMin (a + t • (b - a))` along any line segment. -/
theorem hasDerivAt_kernelObj_line (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ kernelObj p zMin (a + s • (b - a)))
      (kernelDerivX p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivY p zMin (a + t • (b - a)) * (b 1 - a 1)) t := by
  have hD_ne :
      ((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2 ≠ 0 :=
    (denom_pos_of_ne_zero p hz (a + t • (b - a))).ne'
  have hinv := (hasDerivAt_seg_denom p zMin a b t).inv hD_ne
  have heq :
      -(2 * ((a + t • (b - a)) 0 - p 0) * (b 0 - a 0) +
        2 * ((a + t • (b - a)) 1 - p 1) * (b 1 - a 1)) /
        (((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 =
      kernelDerivX p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivY p zMin (a + t • (b - a)) * (b 1 - a 1) := by
    rw [kernelDerivX_def, kernelDerivY_def]
    field_simp
    ring
  rw [heq] at hinv
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [kernelObj_def, one_div]
  rfl

private theorem hasDerivAt_kernelDerivX_line (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ}
    (hz : zMin ≠ 0) (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ kernelDerivX p zMin (a + s • (b - a)))
      (kernelDerivXX p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivXY p zMin (a + t • (b - a)) * (b 1 - a 1)) t := by
  have hD_ne :
      ((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2 ≠ 0 :=
    (denom_pos_of_ne_zero p hz (a + t • (b - a))).ne'
  have hD2_ne :
      (((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hD_ne
  have hnum :
      HasDerivAt (fun s ↦ -2 * ((a + s • (b - a)) 0 - p 0)) (-2 * (b 0 - a 0)) t :=
    (hasDerivAt_seg_dx p a b t).const_mul (-2)
  have hden2 := (hasDerivAt_seg_denom p zMin a b t).pow 2
  have hprod := hnum.mul (hden2.inv hD2_ne)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply, Pi.inv_apply] at hprod
  have heq :
      -2 * (b 0 - a 0) *
        ((((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2)⁻¹ +
      -2 * ((a + t • (b - a)) 0 - p 0) *
        (-(2 * (((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 1 *
          (2 * ((a + t • (b - a)) 0 - p 0) * (b 0 - a 0) +
            2 * ((a + t • (b - a)) 1 - p 1) * (b 1 - a 1))) /
        ((((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2) ^ 2) =
      kernelDerivXX p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivXY p zMin (a + t • (b - a)) * (b 1 - a 1) := by
    rw [kernelDerivXX_def, kernelDerivXY_def]
    field_simp
    ring
  rw [heq] at hprod
  refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [kernelDerivX_def, div_eq_mul_inv]
  rfl

private theorem hasDerivAt_kernelDerivY_line (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ}
    (hz : zMin ≠ 0) (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ kernelDerivY p zMin (a + s • (b - a)))
      (kernelDerivXY p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivYY p zMin (a + t • (b - a)) * (b 1 - a 1)) t := by
  have hD_ne :
      ((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2 ≠ 0 :=
    (denom_pos_of_ne_zero p hz (a + t • (b - a))).ne'
  have hD2_ne :
      (((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hD_ne
  have hnum :
      HasDerivAt (fun s ↦ -2 * ((a + s • (b - a)) 1 - p 1)) (-2 * (b 1 - a 1)) t :=
    (hasDerivAt_seg_dy p a b t).const_mul (-2)
  have hden2 := (hasDerivAt_seg_denom p zMin a b t).pow 2
  have hprod := hnum.mul (hden2.inv hD2_ne)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply, Pi.inv_apply] at hprod
  have heq :
      -2 * (b 1 - a 1) *
        ((((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2)⁻¹ +
      -2 * ((a + t • (b - a)) 1 - p 1) *
        (-(2 * (((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 1 *
          (2 * ((a + t • (b - a)) 0 - p 0) * (b 0 - a 0) +
            2 * ((a + t • (b - a)) 1 - p 1) * (b 1 - a 1))) /
        ((((a + t • (b - a)) 0 - p 0) ^ 2 + ((a + t • (b - a)) 1 - p 1) ^ 2 + zMin ^ 2) ^ 2) ^ 2) =
      kernelDerivXY p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivYY p zMin (a + t • (b - a)) * (b 1 - a 1) := by
    rw [kernelDerivXY_def, kernelDerivYY_def]
    field_simp
    ring
  rw [heq] at hprod
  refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [kernelDerivY_def, div_eq_mul_inv]
  rfl

/-- Second derivative of `t ↦ kernelObj p zMin (a + t • (b - a))` along any line segment, equal to
the Hessian quadratic form evaluated at `v = b - a`. -/
theorem hasDerivAt_kernelDeriv_line (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : zMin ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ kernelDerivX p zMin (a + s • (b - a)) * (b 0 - a 0) +
        kernelDerivY p zMin (a + s • (b - a)) * (b 1 - a 1))
      (kernelDerivXX p zMin (a + t • (b - a)) * (b 0 - a 0) ^ 2 +
        2 * kernelDerivXY p zMin (a + t • (b - a)) * (b 0 - a 0) * (b 1 - a 1) +
        kernelDerivYY p zMin (a + t • (b - a)) * (b 1 - a 1) ^ 2) t := by
  have hx := (hasDerivAt_kernelDerivX_line p hz a b t).mul_const (b 0 - a 0)
  have hy := (hasDerivAt_kernelDerivY_line p hz a b t).mul_const (b 1 - a 1)
  have hsum := hx.add hy
  have heq :
      (kernelDerivXX p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivXY p zMin (a + t • (b - a)) * (b 1 - a 1)) * (b 0 - a 0) +
      (kernelDerivXY p zMin (a + t • (b - a)) * (b 0 - a 0) +
        kernelDerivYY p zMin (a + t • (b - a)) * (b 1 - a 1)) * (b 1 - a 1) =
      kernelDerivXX p zMin (a + t • (b - a)) * (b 0 - a 0) ^ 2 +
        2 * kernelDerivXY p zMin (a + t • (b - a)) * (b 0 - a 0) * (b 1 - a 1) +
        kernelDerivYY p zMin (a + t • (b - a)) * (b 1 - a 1) ^ 2 := by
    ring
  rwa [heq] at hsum

private theorem cond_c_of_norm_le {p xy : EuclideanSpace ℝ (Fin 2)} {dMax zMin : ℝ}
    (hd : 0 ≤ dMax) (hxy : ‖xy - p‖ ≤ dMax) (hz_le : Real.sqrt 3 * dMax ≤ zMin) :
    3 * ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2) ≤ zMin ^ 2 := by
  have hnorm_sq : (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 = ‖xy - p‖ ^ 2 := by
    rw [norm_sq_fin2]
    simp [PiLp.sub_apply]
  have h1 : ‖xy - p‖ ^ 2 ≤ dMax ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hd]; exact hxy)
  have h2 : (Real.sqrt 3 * dMax) ^ 2 ≤ zMin ^ 2 :=
    sq_le_sq.mpr (by
      have hlhs : 0 ≤ Real.sqrt 3 * dMax := by positivity
      rw [abs_of_nonneg hlhs, abs_of_nonneg (hlhs.trans hz_le)]
      exact hz_le)
  have h3 : (Real.sqrt 3 * dMax) ^ 2 = 3 * dMax ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- Concavity of the single-user kernel `kernelObj p zMin` (Equation (11)) on any convex set `S`
whose points lie within distance `dMax` of `p`, provided `0 < zMin` and `√3 dMax ≤ zMin`. -/
theorem concaveOn_kernelObj (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ} (hz : 0 < zMin)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ} (hd : 0 ≤ dMax)
    (hbound : ∀ xy ∈ S, ‖xy - p‖ ≤ dMax) (hz_le : Real.sqrt 3 * dMax ≤ zMin) :
    ConcaveOn ℝ S (kernelObj p zMin) := by
  refine ⟨hS, fun a ha b hb α β hα hβ hαβ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ kernelObj p zMin (a + t • (b - a))
  have hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hasDerivAt_kernelObj_line p hz.ne' a b t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_kernelObj_line p hz.ne' a b t).hasDerivWithinAt)
      (fun t _ ↦ (hasDerivAt_kernelDeriv_line p hz.ne' a b t).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hcomb : (1 - t) • a + t • b = a + t • (b - a) := by module
    have hpt : a + t • (b - a) ∈ S := by
      rw [← hcomb]
      exact hS ha hb (sub_nonneg.mpr ht_mem.2) ht_mem.1 (sub_add_cancel 1 t)
    exact hessianQuadForm_nonpos p hz.ne' (a + t • (b - a))
      (cond_c_of_norm_le hd (hbound _ hpt) hz_le) (b 0 - a 0) (b 1 - a 1)
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
  have hstep := hg_conc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    hα hβ hαβ
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hstep
  have h0 : g 0 = kernelObj p zMin a := by simp [g]
  have h1 : g 1 = kernelObj p zMin b := by simp [g]
  have hmid : a + β • (b - a) = α • a + β • b := by
    have hα_eq : α = 1 - β := by linarith
    rw [hα_eq]
    module
  have hval : g β = kernelObj p zMin (α • a + β • b) := by
    dsimp [g]
    rw [hmid]
  rw [h0, h1, hval] at hstep
  simpa [smul_eq_mul] using hstep

/-- Strict-inequality corollary of `concaveOn_kernelObj` for `√3 dMax < zMin`. -/
theorem concaveOn_kernelObj_of_lt (p : EuclideanSpace ℝ (Fin 2)) {zMin : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ} (hd : 0 ≤ dMax)
    (hbound : ∀ xy ∈ S, ‖xy - p‖ ≤ dMax) (hz_lt : Real.sqrt 3 * dMax < zMin) :
    ConcaveOn ℝ S (kernelObj p zMin) := by
  have hz : 0 < zMin := lt_of_le_of_lt (by positivity) hz_lt
  exact concaveOn_kernelObj p hz hS hd hbound hz_lt.le

/-! ### Theorem 2: Concavity of the Reduced 2D Objective (Eq. (10)) -/

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-- Representation of `net.reducedObjective` as the energy-weighted sum of single-user
`kernelObj` terms. -/
theorem reducedObjective_eq_sum_kernelObj (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    net.reducedObjective xy = ∑ i : I, net.energy i * kernelObj (net.userPos i) net.zMin xy := by
  rw [reducedObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelObj_def, div_eq_mul_inv, one_div]

private theorem concaveOn_finset_sum {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun xy ↦ ∑ i ∈ s, w i * f i xy) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using concaveOn_const (0 : ℝ) hS
  | insert a s ha ih =>
    have hwa : ConcaveOn ℝ S (fun xy ↦ w a * f a xy) :=
      (hf a (Finset.mem_insert_self a s)).smul (hw a (Finset.mem_insert_self a s))
    have hsum : ConcaveOn ℝ S (fun xy ↦ ∑ i ∈ s, w i * f i xy) :=
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd := hwa.add hsum
    refine ⟨hS, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
    have hstep := hadd.2 hx hy hα hβ hαβ
    simpa [Finset.sum_insert ha] using hstep

/-- Theorem 2 (weak altitude threshold `z_min ≥ √3 d_max`): the reduced 2D objective
`net.reducedObjective` (Equation (10)) is concave on any convex set `S` whose horizontal distance
to every user is bounded by `dMax`. -/
theorem theorem2_concaveOn_reducedObjective_of_le {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ}
    (hd : 0 ≤ dMax) (hbound : ∀ i : I, ∀ xy ∈ S, ‖xy - net.userPos i‖ ≤ dMax)
    (hz_le : Real.sqrt 3 * dMax ≤ net.zMin) :
    ConcaveOn ℝ S net.reducedObjective := by
  have hsum :
      ConcaveOn ℝ S (fun xy ↦ ∑ i : I, net.energy i * kernelObj (net.userPos i) net.zMin xy) :=
    concaveOn_finset_sum Finset.univ hS (fun i _ ↦ (h.energy_pos i).le) fun i _ ↦
      concaveOn_kernelObj (net.userPos i) h.zMin_pos hS hd (hbound i) hz_le
  refine ⟨hS, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  rw [net.reducedObjective_eq_sum_kernelObj x, net.reducedObjective_eq_sum_kernelObj y,
    net.reducedObjective_eq_sum_kernelObj (α • x + β • y)]
  exact hsum.2 hx hy hα hβ hαβ

/-- Theorem 2 (strict altitude threshold `z_min > √3 d_max`, matching Theorem 2 in the source):
the reduced 2D objective `net.reducedObjective` (Equation (10)) is concave on `S`. -/
theorem theorem2_concaveOn_reducedObjective {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ}
    (hd : 0 ≤ dMax) (hbound : ∀ i : I, ∀ xy ∈ S, ‖xy - net.userPos i‖ ≤ dMax)
    (hz_lt : Real.sqrt 3 * dMax < net.zMin) :
    ConcaveOn ℝ S net.reducedObjective :=
  net.theorem2_concaveOn_reducedObjective_of_le h hS hd hbound hz_lt.le

/-- Theorem 2 for the maximum achievable lifetime `net.lifetimeAtZMin` (Equation (9)) under the
weak altitude threshold `z_min ≥ √3 d_max`. -/
theorem theorem2_concaveOn_lifetimeAtZMin_of_le {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ}
    (hd : 0 ≤ dMax) (hbound : ∀ i : I, ∀ xy ∈ S, ‖xy - net.userPos i‖ ≤ dMax)
    (hz_le : Real.sqrt 3 * dMax ≤ net.zMin) :
    ConcaveOn ℝ S net.lifetimeAtZMin := by
  have hK_inv : 0 ≤ net.pathLossFactor⁻¹ := inv_nonneg.mpr (net.pathLossFactor_pos h).le
  have hscaled := (net.theorem2_concaveOn_reducedObjective_of_le h hS hd hbound hz_le).smul hK_inv
  refine ⟨hS, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  rw [net.lifetimeAtZMin_eq_inv_mul_reducedObjective x,
    net.lifetimeAtZMin_eq_inv_mul_reducedObjective y,
    net.lifetimeAtZMin_eq_inv_mul_reducedObjective (α • x + β • y)]
  simpa [smul_eq_mul] using hscaled.2 hx hy hα hβ hαβ

/-- Theorem 2 for the maximum achievable lifetime `net.lifetimeAtZMin` (Equation (9)) under the
strict altitude threshold `z_min > √3 d_max`. -/
theorem theorem2_concaveOn_lifetimeAtZMin {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Convex ℝ S) {dMax : ℝ}
    (hd : 0 ≤ dMax) (hbound : ∀ i : I, ∀ xy ∈ S, ‖xy - net.userPos i‖ ≤ dMax)
    (hz_lt : Real.sqrt 3 * dMax < net.zMin) :
    ConcaveOn ℝ S net.lifetimeAtZMin :=
  net.theorem2_concaveOn_lifetimeAtZMin_of_le h hS hd hbound hz_lt.le

end UAVPlacementNetwork

end Papers.arxiv_1804_02144
