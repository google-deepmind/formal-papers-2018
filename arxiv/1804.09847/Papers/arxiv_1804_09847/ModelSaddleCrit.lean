module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.ModelOscillatory

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Point `c₀` and Sharp Bounds on `G₁ - G₂`

This module locates the unique positive minimizer `saddleCritC0` (`c₀ ∈ (1.283, 1.284)`) of
`modelG y = Real.log (Real.cosh y) / y - Real.tanh y`, computes the improper integral
`∫ y : ℝ, modelG (t * q ^ y) = -1 / Real.log q`, and proves the sharp lower and upper bounds on
`G1 Fq t - G2 Fq t` (equivalently `-C1 Fq t`) for `1 ≤ t ≤ q`.

## Main declarations

* `Papers.arxiv_1804_09847.modelG`, `Papers.arxiv_1804_09847.modelGH`: auxiliary function
  `log(cosh y)/y - tanh y` and the numerator of its derivative.
* `Papers.arxiv_1804_09847.saddleCritC0`: unique positive root of `modelGH`, with
  `1.283 < saddleCritC0 ∧ saddleCritC0 < 1.284`.
* `Papers.arxiv_1804_09847.G1_sub_G2_gt`, `Papers.arxiv_1804_09847.G1_sub_G2_lt`,
  `Papers.arxiv_1804_09847.C1_pos_of_mem_Icc`: sharp lower and upper bounds on `G1 - G2` and
  positivity of `C1` on `[1, q]`.

## Source correspondence

* Section 4 (`Theorem 1.3`): exact bounds on `C1(t) = G2(t) - G1(t)` and `c₀ ∈
  (1.283, 1.284)`.

## Implementation notes

In the source proof of `Theorem 1.3`, the intermediate bound comparing the integral over
`ℝ` with `∑_{l ≠ 0} modelG (t q^l)` fails for large `q`; here we compare the integral with the sum
excluding the two terms surrounding the global minimum of `y ↦ modelG (t q^y)`, yielding the exact
claimed inequality for every finite field `Fq`.
-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Auxiliary function `g(y) = log(cosh y) / y - tanh y` for `y > 0`. -/
@[expose] noncomputable def modelG (y : ℝ) : ℝ :=
  Real.log (Real.cosh y) / y - Real.tanh y

/-- Auxiliary numerator `h(y) = y tanh y - log(cosh y) - y² / cosh² y` of `y² g'(y)`. -/
@[expose] noncomputable def modelGH (y : ℝ) : ℝ :=
  y * Real.tanh y - Real.log (Real.cosh y) - y ^ 2 / Real.cosh y ^ 2

theorem modelG_def (y : ℝ) : modelG y = Real.log (Real.cosh y) / y - Real.tanh y := rfl

theorem modelGH_def (y : ℝ) :
    modelGH y = y * Real.tanh y - Real.log (Real.cosh y) - y ^ 2 / Real.cosh y ^ 2 := rfl

private lemma continuous_tanh' : Continuous Real.tanh := by
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun u => (Real.cosh_pos u).ne')

private lemma continuous_modelGH : Continuous modelGH :=
  ((continuous_id.mul continuous_tanh').sub
    (Real.continuous_cosh.log fun u => (Real.cosh_pos u).ne')).sub
    ((continuous_pow 2).div (Real.continuous_cosh.pow 2)
      fun u => pow_ne_zero 2 (Real.cosh_pos u).ne')

theorem hasDerivAt_modelG {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt modelG (modelGH y / y ^ 2) y := by
  have hc : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh y) y := by
    have h := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
    rwa [← Real.tanh_eq_sinh_div_cosh] at h
  have hd := (hc.fun_div (hasDerivAt_id y) hy).fun_sub (hasDerivAt_tanh y)
  refine hd.congr_deriv ?_
  simp only [id_eq, modelGH]
  have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  field_simp [hy, hc0]

theorem hasDerivAt_modelGH (y : ℝ) :
    HasDerivAt modelGH (y / Real.cosh y ^ 2 * (2 * y * Real.tanh y - 1)) y := by
  have hc : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh y) y := by
    have h := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
    rwa [← Real.tanh_eq_sinh_div_cosh] at h
  have h1 : HasDerivAt (fun x => x * Real.tanh x)
      (1 * Real.tanh y + y * (Real.cosh y ^ 2)⁻¹) y :=
    (hasDerivAt_id y).fun_mul (hasDerivAt_tanh y)
  have h2 : HasDerivAt (fun x => x ^ 2 / Real.cosh x ^ 2)
      ((2 * y * Real.cosh y ^ 2 - y ^ 2 * (2 * Real.cosh y * Real.sinh y)) /
        (Real.cosh y ^ 2) ^ 2) y := by
    have hp : HasDerivAt (fun x => x ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hcp : HasDerivAt (fun x => Real.cosh x ^ 2) (2 * Real.cosh y * Real.sinh y) y := by
      have h := (Real.hasDerivAt_cosh y).pow 2
      convert h using 1; ring
    exact hp.fun_div hcp (pow_ne_zero 2 (Real.cosh_pos y).ne')
  refine ((h1.fun_sub hc).fun_sub h2).congr_deriv ?_
  have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  rw [Real.tanh_eq_sinh_div_cosh y]
  field_simp [hc0]; ring

private lemma modelGH_eq_of_u {y : ℝ} :
    let u := Real.exp (-2 * y)
    modelGH y = Real.log 2 - 2 * y * u / (1 + u) - Real.log (1 + u) -
      4 * y ^ 2 * u / (1 + u) ^ 2 := by
  intro u
  have hu1 : 0 < 1 + u := by dsimp only [u]; positivity
  have hm_u : Real.exp y * u = Real.exp (-y) := by
    dsimp only [u]; rw [← Real.exp_add]; ring_nf
  have htanh : Real.tanh y = 1 - 2 * u / (1 + u) := by
    rw [Real.tanh_eq]
    have hd1 : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
    rw [div_eq_iff hd1]
    calc Real.exp y - Real.exp (-y)
        = Real.exp y - Real.exp y * u := by rw [hm_u]
      _ = (1 - 2 * u / (1 + u)) * (Real.exp y + Real.exp y * u) := by
          field_simp [hu1.ne']; ring
      _ = (1 - 2 * u / (1 + u)) * (Real.exp y + Real.exp (-y)) := by rw [hm_u]
  have hlog : Real.log (Real.cosh y) = y - Real.log 2 + Real.log (1 + u) := by
    have hcosh : Real.cosh y = Real.exp y * ((1 + u) / 2) := by
      rw [Real.cosh_eq]
      calc (Real.exp y + Real.exp (-y)) / 2
          = (Real.exp y + Real.exp y * u) / 2 := by rw [hm_u]
        _ = Real.exp y * ((1 + u) / 2) := by ring
    rw [hcosh, Real.log_mul (Real.exp_pos y).ne' (by positivity),
      Real.log_div hu1.ne' two_ne_zero, Real.log_exp]
    ring
  have hm : Real.exp y * (1 + u) = Real.exp y + Real.exp (-y) := by
    rw [mul_add, mul_one, hm_u]
  have hm2 : Real.exp (2 * y) * u = 1 := by dsimp only [u]; rw [← Real.exp_add]; simp
  have hsq : (Real.exp y * (1 + u)) ^ 2 = Real.exp (2 * y) * (1 + u) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hcosh_sq : Real.cosh y ^ 2 = Real.exp (2 * y) * (1 + u) ^ 2 / 4 := by
    rw [Real.cosh_eq, ← hm, div_pow, hsq]; norm_num
  have hsech : y ^ 2 / Real.cosh y ^ 2 = 4 * y ^ 2 * u / (1 + u) ^ 2 := by
    rw [hcosh_sq, div_eq_div_iff (by positivity) (by positivity)]
    calc y ^ 2 * (1 + u) ^ 2
        = y ^ 2 * (Real.exp (2 * y) * u) * (1 + u) ^ 2 := by rw [hm2, mul_one]
      _ = 4 * y ^ 2 * u * (Real.exp (2 * y) * (1 + u) ^ 2 / 4) := by ring
  rw [modelGH, htanh, hlog, hsech]; ring

private lemma modelG_eq_of_u {y : ℝ} (hy : y ≠ 0) :
    let u := Real.exp (-2 * y)
    modelG y = -Real.log 2 / y + Real.log (1 + u) / y + 2 * u / (1 + u) := by
  intro u
  have hu1 : 0 < 1 + u := by dsimp only [u]; positivity
  have hm_u : Real.exp y * u = Real.exp (-y) := by
    dsimp only [u]; rw [← Real.exp_add]; ring_nf
  have htanh : Real.tanh y = 1 - 2 * u / (1 + u) := by
    rw [Real.tanh_eq]
    have hd1 : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
    rw [div_eq_iff hd1]
    calc Real.exp y - Real.exp (-y)
        = Real.exp y - Real.exp y * u := by rw [hm_u]
      _ = (1 - 2 * u / (1 + u)) * (Real.exp y + Real.exp y * u) := by
          field_simp [hu1.ne']; ring
      _ = (1 - 2 * u / (1 + u)) * (Real.exp y + Real.exp (-y)) := by rw [hm_u]
  have hlog : Real.log (Real.cosh y) = y - Real.log 2 + Real.log (1 + u) := by
    have hcosh : Real.cosh y = Real.exp y * ((1 + u) / 2) := by
      rw [Real.cosh_eq]
      calc (Real.exp y + Real.exp (-y)) / 2
          = (Real.exp y + Real.exp y * u) / 2 := by rw [hm_u]
        _ = Real.exp y * ((1 + u) / 2) := by ring
    rw [hcosh, Real.log_mul (Real.exp_pos y).ne' (by positivity),
      Real.log_div hu1.ne' two_ne_zero, Real.log_exp]
    ring
  rw [modelG, hlog, htanh]
  field_simp [hy, hu1.ne']; ring

private lemma log_one_add_poly_bounds {u : ℝ} (hu0 : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) ∧
      Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hcont : ContinuousOn (fun v : ℝ => Real.log (1 + v)) (Set.Ici 0) :=
    fun x hx => (Real.continuousAt_log (by linarith [hx.out] : 1 + x ≠ 0)).comp
      (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
  have hd_lo : ∀ x : ℝ, 0 ≤ x → HasDerivAt
      (fun v => Real.log (1 + v) - (v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4))
      (x ^ 4 / (1 + x)) x := fun x hx => by
    have hpos : 0 < 1 + x := by linarith
    have hl := (Real.hasDerivAt_log hpos.ne').comp x
      ((hasDerivAt_const x 1).fun_add (hasDerivAt_id x))
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    have h3 := (hasDerivAt_pow 3 x).div_const 3
    have h4 := (hasDerivAt_pow 4 x).div_const 4
    have hp := (((hasDerivAt_id x).fun_sub h2).fun_add h3).fun_sub h4
    refine (hl.fun_sub hp).congr_deriv ?_
    simp only [zero_add]
    field_simp [hpos.ne']; ring
  have hd_hi : ∀ x : ℝ, 0 ≤ x → HasDerivAt
      (fun v => Real.log (1 + v) - (v - v ^ 2 / 2 + v ^ 3 / 3))
      (-(x ^ 3 / (1 + x))) x := fun x hx => by
    have hpos : 0 < 1 + x := by linarith
    have hl := (Real.hasDerivAt_log hpos.ne').comp x
      ((hasDerivAt_const x 1).fun_add (hasDerivAt_id x))
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    have h3 := (hasDerivAt_pow 3 x).div_const 3
    have hp := ((hasDerivAt_id x).fun_sub h2).fun_add h3
    refine (hl.fun_sub hp).congr_deriv ?_
    simp only [zero_add]
    field_simp [hpos.ne']; ring
  have hm_lo : MonotoneOn
      (fun v => Real.log (1 + v) - (v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (hcont.sub (by fun_prop))
      (fun x hx => (hd_lo x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => div_nonneg (pow_nonneg (interior_subset hx) 4)
        (by linarith [show (0 : ℝ) ≤ x from interior_subset hx]))
  have hm_hi : AntitoneOn
      (fun v => Real.log (1 + v) - (v - v ^ 2 / 2 + v ^ 3 / 3)) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (hcont.sub (by fun_prop))
      (fun x hx => (hd_hi x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => neg_nonpos.mpr (div_nonneg (pow_nonneg (interior_subset hx) 3)
        (by linarith [show (0 : ℝ) ≤ x from interior_subset hx])))
  have h1 := hm_lo (by simp : (0 : ℝ) ∈ Set.Ici 0) hu0 hu0
  have h2 := hm_hi (by simp : (0 : ℝ) ∈ Set.Ici 0) hu0 hu0
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_two_1283_gt : (0.076842 : ℝ) < Real.exp (-2 * 1.283) := by
  have he1 : Real.exp (-1) > (0.36787944116 : ℝ) := Real.exp_neg_one_gt_d9
  have he2 : Real.exp (-0.566) > 0.56779207 := by
    have hb := Real.exp_bound (x := -0.566) (by norm_num) (n := 12) (by omega)
    rw [Nat.succ_eq_add_one] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [(abs_sub_le_iff.mp hb).2]
  have hmul : Real.exp (-2 * 1.283) = Real.exp (-1) * Real.exp (-1) * Real.exp (-0.566) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hmul]
  nlinarith [Real.exp_pos (-1), Real.exp_pos (-0.566)]

private lemma exp_neg_two_1284_lt : Real.exp (-2 * 1.284) < (0.076689 : ℝ) := by
  have he1 : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
  have he2 : Real.exp (-0.568) < 0.56665764 := by
    have hb := Real.exp_bound (x := -0.568) (by norm_num) (n := 10) (by omega)
    rw [Nat.succ_eq_add_one] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [(abs_sub_le_iff.mp hb).1]
  have hmul : Real.exp (-2 * 1.284) = Real.exp (-1) * Real.exp (-1) * Real.exp (-0.568) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hmul]
  nlinarith [Real.exp_pos (-1), Real.exp_pos (-0.568)]

private lemma u_div_one_add_mono {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma u_div_one_add_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a / (1 + a) ^ 2 ≤ b / (1 + b) ^ 2 := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hab1 : a * b ≤ 1 := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos ha1) (sq_pos_of_pos hb1)]
  nlinarith

theorem modelGH_1283_neg : modelGH 1.283 < 0 := by
  rw [modelGH_eq_of_u]
  set u := Real.exp (-2 * (1.283 : ℝ))
  have hu0 : 0 < u := Real.exp_pos _
  have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hu_lo : (0.076842 : ℝ) < u := exp_neg_two_1283_gt
  have h1 : (0.076842 : ℝ) / (1 + 0.076842) ≤ u / (1 + u) :=
    u_div_one_add_mono (by norm_num) hu_lo.le
  have h2 : (0.076842 : ℝ) / (1 + 0.076842) ^ 2 ≤ u / (1 + u) ^ 2 :=
    u_div_one_add_sq_mono (by norm_num) hu_lo.le hu_lt1.le
  have h3 : Real.log (1 + (0.076842 : ℝ)) ≤ Real.log (1 + u) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h4 := (log_one_add_poly_bounds (u := (0.076842 : ℝ)) (by norm_num)).1
  have hln2 := Real.log_two_lt_d9
  have h2y : 2 * (1.283 : ℝ) * (0.076842 : ℝ) / (1 + 0.076842) ≤ 2 * 1.283 * u / (1 + u) := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 * 1.283)
  have h4y : 4 * (1.283 : ℝ) ^ 2 * (0.076842 : ℝ) / (1 + 0.076842) ^ 2 ≤
      4 * 1.283 ^ 2 * u / (1 + u) ^ 2 := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4 * 1.283 ^ 2)
  linarith

theorem modelGH_1284_pos : 0 < modelGH 1.284 := by
  rw [modelGH_eq_of_u]
  set u := Real.exp (-2 * (1.284 : ℝ))
  have hu0 : 0 < u := Real.exp_pos _
  have hu_hi : u < (0.076689 : ℝ) := exp_neg_two_1284_lt
  have h1 : u / (1 + u) ≤ (0.076689 : ℝ) / (1 + 0.076689) :=
    u_div_one_add_mono (by linarith) hu_hi.le
  have h2 : u / (1 + u) ^ 2 ≤ (0.076689 : ℝ) / (1 + 0.076689) ^ 2 :=
    u_div_one_add_sq_mono hu0.le hu_hi.le (by norm_num)
  have h3 : Real.log (1 + u) ≤ Real.log (1 + (0.076689 : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h4 := (log_one_add_poly_bounds (u := (0.076689 : ℝ)) (by norm_num)).2
  have hln2 := Real.log_two_gt_d9
  have h2y : 2 * (1.284 : ℝ) * u / (1 + u) ≤ 2 * 1.284 * (0.076689 : ℝ) / (1 + 0.076689) := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 * 1.284)
  have h4y : 4 * (1.284 : ℝ) ^ 2 * u / (1 + u) ^ 2 ≤
      4 * 1.284 ^ 2 * (0.076689 : ℝ) / (1 + 0.076689) ^ 2 := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4 * 1.284 ^ 2)
  linarith

private lemma strictMonoOn_two_mul_tanh :
    StrictMonoOn (fun y : ℝ => 2 * y * Real.tanh y - 1) (Set.Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * y * Real.tanh y - 1)
      (2 * Real.tanh x + 2 * x * (Real.cosh x ^ 2)⁻¹) x := fun x => by
    have hm := ((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_tanh x)
    exact (hm.sub_const 1).congr_deriv (by simp)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (((continuous_const.mul continuous_id).mul continuous_tanh').sub continuous_const).continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
  have hx0 : 0 < x := by simpa [interior_Ici] using hx
  have ht : 0 ≤ Real.tanh x := tanh_nonneg_of_nonneg hx0.le
  have h2 : 0 < 2 * x * (Real.cosh x ^ 2)⁻¹ := by positivity
  linarith

private lemma two_mul_tanh_one_gt_one : 1 < 2 * (1 : ℝ) * Real.tanh 1 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.tanh_eq, Real.exp_neg]
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : (1 / 2 : ℝ) < (Real.exp 1 - (Real.exp 1)⁻¹) / (Real.exp 1 + (Real.exp 1)⁻¹) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ hp.ne'
    field_simp [hp.ne']
    nlinarith
  linarith

private lemma exists_tanh_half_eq :
    ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ < 1 ∧ 2 * y₀ * Real.tanh y₀ - 1 = 0 := by
  have hcont_t : ContinuousOn (fun y : ℝ => 2 * y * Real.tanh y - 1) (Set.Icc 0 1) :=
    (((continuous_const.mul continuous_id).mul continuous_tanh').sub continuous_const).continuousOn
  have h0_t : 2 * (0 : ℝ) * Real.tanh 0 - 1 = -1 := by simp
  have h1_t : 0 < 2 * (1 : ℝ) * Real.tanh 1 - 1 := by linarith [two_mul_tanh_one_gt_one]
  obtain ⟨y₀, ⟨hy0_ge, hy0_le⟩, hy0_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont_t (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (2 * 0 * Real.tanh 0 - 1)
      (2 * 1 * Real.tanh 1 - 1))
  have hy0_pos : 0 < y₀ := lt_of_le_of_ne hy0_ge (fun h => by subst h; simp at hy0_eq)
  have hy0_lt : y₀ < 1 := lt_of_le_of_ne hy0_le (fun h => by subst h; linarith)
  exact ⟨y₀, hy0_pos, hy0_lt, hy0_eq⟩

private lemma modelGH_strict_on_split {y₀ : ℝ} (hy0_pos : 0 < y₀)
    (hy0_eq : 2 * y₀ * Real.tanh y₀ - 1 = 0) :
    StrictAntiOn modelGH (Set.Icc 0 y₀) ∧ StrictMonoOn modelGH (Set.Ici y₀) := by
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 y₀) continuous_modelGH.continuousOn
      (fun x _ => (hasDerivAt_modelGH x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hlt := strictMonoOn_two_mul_tanh (Set.mem_Ici.mpr hx.1.le)
      (Set.mem_Ici.mpr hy0_pos.le) hx.2
    exact mul_neg_of_pos_of_neg (div_pos hx.1 (sq_pos_of_pos (Real.cosh_pos x))) (by linarith)
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici y₀) continuous_modelGH.continuousOn
      (fun x _ => (hasDerivAt_modelGH x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hxy : y₀ < x := Set.mem_Ioi.mp hx
    have hx0 : 0 < x := by linarith [hy0_pos]
    have hgt := strictMonoOn_two_mul_tanh (Set.mem_Ici.mpr hy0_pos.le)
      (Set.mem_Ici.mpr hx0.le) hxy
    exact mul_pos (div_pos hx0 (sq_pos_of_pos (Real.cosh_pos x))) (by linarith)

theorem existsUnique_saddleCritC0 :
    ∃! c : ℝ, 0 < c ∧ modelGH c = 0 := by
  obtain ⟨y₀, hy0_pos, hy0_lt, hy0_eq⟩ := exists_tanh_half_eq
  obtain ⟨hanti, hmono⟩ := modelGH_strict_on_split hy0_pos hy0_eq
  have h_neg_on_0_y0 : ∀ y : ℝ, 0 < y → y ≤ y₀ → modelGH y < 0 := fun y hy0 hyy0 => by
    have h0 : modelGH 0 = 0 := by simp [modelGH]
    rw [← h0]; exact hanti ⟨le_rfl, hy0_pos.le⟩ ⟨hy0.le, hyy0⟩ hy0
  obtain ⟨c, ⟨hc1, hc2⟩, hceq⟩ := intermediate_value_Icc (by norm_num : (1.283 : ℝ) ≤ 1.284)
    continuous_modelGH.continuousOn ⟨modelGH_1283_neg.le, modelGH_1284_pos.le⟩
  refine ⟨c, ⟨by linarith, hceq⟩, fun y ⟨hy_pos, hy_eq⟩ => ?_⟩
  by_cases hy_le : y ≤ y₀
  · exact absurd hy_eq (h_neg_on_0_y0 y hy_pos hy_le).ne
  · have hy_gt : y₀ < y := lt_of_not_ge hy_le
    have hc_gt : y₀ < c := by linarith
    rcases lt_trichotomy y c with hlt | rfl | hgt
    · exact absurd (hmono hy_gt.le hc_gt.le hlt) (by linarith)
    · rfl
    · exact absurd (hmono hc_gt.le hy_gt.le hgt) (by linarith)

/-- Unique positive root `c₀` of `(log (cosh y) / y - tanh y)'`, satisfying
`1.283 < saddleCritC0 < 1.284`. -/
noncomputable def saddleCritC0 : ℝ := Classical.choose existsUnique_saddleCritC0

theorem saddleCritC0_pos : 0 < saddleCritC0 :=
  (Classical.choose_spec existsUnique_saddleCritC0).1.1

theorem modelGH_saddleCritC0 : modelGH saddleCritC0 = 0 :=
  (Classical.choose_spec existsUnique_saddleCritC0).1.2

theorem saddleCritC0_eq_of_pos_of_modelGH_eq_zero {y : ℝ} (hy : 0 < y) (hy0 : modelGH y = 0) :
    y = saddleCritC0 :=
  (Classical.choose_spec existsUnique_saddleCritC0).2 y ⟨hy, hy0⟩

theorem saddleCritC0_mem_Ioo : 1.283 < saddleCritC0 ∧ saddleCritC0 < 1.284 := by
  obtain ⟨c, ⟨hc1, hc2⟩, hceq⟩ := intermediate_value_Icc (by norm_num : (1.283 : ℝ) ≤ 1.284)
    continuous_modelGH.continuousOn ⟨modelGH_1283_neg.le, modelGH_1284_pos.le⟩
  have hce : c = saddleCritC0 := saddleCritC0_eq_of_pos_of_modelGH_eq_zero (by linarith) hceq
  subst hce
  refine ⟨lt_of_le_of_ne hc1 (fun h => by rw [← h] at hceq; linarith [modelGH_1283_neg]),
    lt_of_le_of_ne hc2 (fun h => by rw [h] at hceq; linarith [modelGH_1284_pos])⟩

private lemma modelGH_sign_cases :
    (∀ y : ℝ, 0 < y → y < saddleCritC0 → modelGH y < 0) ∧
      (∀ y : ℝ, saddleCritC0 < y → 0 < modelGH y) := by
  obtain ⟨y₀, hy0_pos, hy0_lt, hy0_eq⟩ := exists_tanh_half_eq
  obtain ⟨hanti, hmono⟩ := modelGH_strict_on_split hy0_pos hy0_eq
  have hy0_lt_c : y₀ < saddleCritC0 := by linarith [saddleCritC0_mem_Ioo.1]
  have h_neg_on_0_y0 : ∀ y : ℝ, 0 < y → y ≤ y₀ → modelGH y < 0 := fun y hy0 hyy0 => by
    have h0 : modelGH 0 = 0 := by simp [modelGH]
    rw [← h0]; exact hanti ⟨le_rfl, hy0_pos.le⟩ ⟨hy0.le, hyy0⟩ hy0
  refine ⟨fun y hy0 hyc => ?_, fun y hyc => ?_⟩
  · by_cases hyy0 : y ≤ y₀
    · exact h_neg_on_0_y0 y hy0 hyy0
    · have := hmono (lt_of_not_ge hyy0).le hy0_lt_c.le hyc
      linarith [modelGH_saddleCritC0]
  · have := hmono hy0_lt_c.le (by linarith : y₀ ≤ y) hyc
    linarith [modelGH_saddleCritC0]

theorem continuousOn_modelG_Ioi : ContinuousOn modelG (Set.Ioi 0) :=
  ((Real.continuous_cosh.log fun u => (Real.cosh_pos u).ne').continuousOn.div
    continuousOn_id fun _ hx => ne_of_gt hx).sub continuous_tanh'.continuousOn

theorem strictAntiOn_modelG : StrictAntiOn modelG (Set.Ioc 0 saddleCritC0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 saddleCritC0)
    (continuousOn_modelG_Ioi.mono fun _ hx => hx.1)
    (fun x hx => (hasDerivAt_modelG (interior_subset hx).1.ne').hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  exact div_neg_of_neg_of_pos (modelGH_sign_cases.1 x hx.1 hx.2) (sq_pos_of_pos hx.1)

theorem strictMonoOn_modelG : StrictMonoOn modelG (Set.Ici saddleCritC0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici saddleCritC0)
    (continuousOn_modelG_Ioi.mono fun _ hx => lt_of_lt_of_le saddleCritC0_pos hx)
    (fun x hx => (hasDerivAt_modelG (lt_of_lt_of_le saddleCritC0_pos
      (interior_subset hx)).ne').hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans saddleCritC0_pos hx
  exact div_pos (modelGH_sign_cases.2 x hx) (sq_pos_of_pos hx0)

theorem modelG_saddleCritC0_le {y : ℝ} (hy : 0 < y) : modelG saddleCritC0 ≤ modelG y := by
  rcases le_total y saddleCritC0 with hle | hle
  · exact strictAntiOn_modelG.antitoneOn ⟨hy, hle⟩ ⟨saddleCritC0_pos, le_rfl⟩ hle
  · exact strictMonoOn_modelG.monotoneOn le_rfl hle hle

theorem tendsto_modelG_nhdsGT_zero : Tendsto modelG (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log (Real.cosh y) / y) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => y / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (eventually_nhdsWithin_of_forall fun y hy =>
        div_nonneg (Real.log_nonneg (Real.one_le_cosh y)) hy.le)
      (eventually_nhdsWithin_of_forall fun y hy => by
        rw [div_le_div_iff₀ hy two_pos]
        linarith [log_cosh_le_half_sq y])
  have h2 : Tendsto Real.tanh (𝓝[>] 0) (𝓝 0) := by
    have hc := continuous_tanh'.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using hc
  rw [show modelG = fun y => Real.log (Real.cosh y) / y - Real.tanh y from funext modelG_def]
  simpa using h1.sub h2

theorem tendsto_modelG_atTop : Tendsto modelG atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log (Real.cosh y) / y) atTop (𝓝 1) := by
    have hlo : ∀ y : ℝ, 0 < y → 1 - Real.log 2 / y ≤ Real.log (Real.cosh y) / y := fun y hy => by
      have hcosh : Real.exp y / 2 ≤ Real.cosh y := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
      have hl : y - Real.log 2 ≤ Real.log (Real.cosh y) := by
        calc y - Real.log 2 = Real.log (Real.exp y / 2) := by
              rw [Real.log_div (Real.exp_pos y).ne' two_ne_zero, Real.log_exp]
          _ ≤ Real.log (Real.cosh y) := Real.log_le_log (by positivity) hcosh
      calc 1 - Real.log 2 / y = (y - Real.log 2) / y := by field_simp [hy.ne']
        _ ≤ Real.log (Real.cosh y) / y := div_le_div_of_nonneg_right hl hy.le
    have hhi : ∀ y : ℝ, 0 < y → Real.log (Real.cosh y) / y ≤ 1 := fun y hy => by
      have hcosh : Real.cosh y ≤ Real.exp y := by
        rw [Real.cosh_eq]
        have : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hl : Real.log (Real.cosh y) ≤ y := by
        calc Real.log (Real.cosh y) ≤ Real.log (Real.exp y) :=
              Real.log_le_log (Real.cosh_pos y) hcosh
          _ = y := Real.log_exp y
      exact (div_le_one hy).mpr hl
    have htlo : Tendsto (fun y : ℝ => 1 - Real.log 2 / y) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at htlo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo tendsto_const_nhds
      ((eventually_gt_atTop 0).mono hlo) ((eventually_gt_atTop 0).mono hhi)
  have h2 : Tendsto Real.tanh atTop (𝓝 1) := by
    have he : Tendsto (fun y : ℝ => 1 - 2 * Real.exp (-2 * y) / (1 + Real.exp (-2 * y)))
        atTop (𝓝 (1 - 2 * 0 / (1 + 0))) := by
      have hexp : Tendsto (fun y : ℝ => Real.exp (-2 * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      exact tendsto_const_nhds.sub
        ((hexp.const_mul 2).div (tendsto_const_nhds.add hexp) (by norm_num))
    rw [mul_zero, zero_div, sub_zero] at he
    refine he.congr' (eventually_atTop.2 ⟨0, fun y _ => ?_⟩)
    rw [Real.tanh_eq]
    have hm : Real.exp y * Real.exp (-2 * y) = Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    have hd1 : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
    have hd2 : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
    rw [eq_comm, div_eq_iff hd1]
    calc Real.exp y - Real.exp (-y) = Real.exp y - Real.exp y * Real.exp (-2 * y) := by rw [hm]
      _ = (1 - 2 * Real.exp (-2 * y) / (1 + Real.exp (-2 * y))) *
            (Real.exp y + Real.exp y * Real.exp (-2 * y)) := by field_simp [hd2]; ring
      _ = (1 - 2 * Real.exp (-2 * y) / (1 + Real.exp (-2 * y))) *
            (Real.exp y + Real.exp (-y)) := by rw [hm]
  rw [show modelG = fun y => Real.log (Real.cosh y) / y - Real.tanh y from funext modelG_def]
  simpa using h1.sub h2

theorem modelG_neg {y : ℝ} (hy : 0 < y) : modelG y < 0 := by
  rcases le_total y saddleCritC0 with hle | hle
  · have h_mid : modelG y < modelG (y / 2) :=
      strictAntiOn_modelG ⟨by positivity, by linarith⟩ ⟨hy, hle⟩ (by linarith)
    have h_le_lim : modelG (y / 2) ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_modelG_nhdsGT_zero ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < y / 2)] with z ⟨hz0, hz2⟩
      exact strictAntiOn_modelG.antitoneOn ⟨hz0, by linarith⟩ ⟨by positivity, by linarith⟩ hz2.le
    linarith
  · have h_mid : modelG y < modelG (2 * y) :=
      strictMonoOn_modelG hle (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hle, hy]))
        (by linarith [hy])
    have h_le_lim : modelG (2 * y) ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_modelG_atTop ?_
      filter_upwards [eventually_ge_atTop (2 * y)] with z hz
      exact strictMonoOn_modelG.monotoneOn
        (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hle, hy]))
        (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hle, hy, hz])) hz
    linarith

theorem modelG_one_lt_modelG_two : modelG 1 < modelG 2 := by
  have he1_lo : (0.367879441 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have he1_hi : Real.exp (-1) < (0.367879442 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  have he2_lo : (0.135335 : ℝ) < Real.exp (-2 * (1 : ℝ)) := by
    rw [show (-2 * (1 : ℝ)) = (-1) + (-1) by norm_num, Real.exp_add]; nlinarith
  have he2_hi : Real.exp (-2 * (1 : ℝ)) < (0.135336 : ℝ) := by
    rw [show (-2 * (1 : ℝ)) = (-1) + (-1) by norm_num, Real.exp_add]; nlinarith
  have he4_lo : (0.018315 : ℝ) < Real.exp (-2 * (2 : ℝ)) := by
    rw [show (-2 * (2 : ℝ)) = (-2 * 1) + (-2 * 1) by norm_num, Real.exp_add]; nlinarith
  have he4_hi : Real.exp (-2 * (2 : ℝ)) < (0.018316 : ℝ) := by
    rw [show (-2 * (2 : ℝ)) = (-2 * 1) + (-2 * 1) by norm_num, Real.exp_add]; nlinarith
  have hg1 : modelG 1 < -0.32 := by
    rw [modelG_eq_of_u one_ne_zero]
    set u := Real.exp (-2 * (1 : ℝ))
    have hu0 : 0 < u := Real.exp_pos _
    have hlog_le : Real.log (1 + u) ≤ (0.135336 : ℝ) - (0.135336 : ℝ) ^ 2 / 2 +
        (0.135336 : ℝ) ^ 3 / 3 := by
      calc Real.log (1 + u) ≤ Real.log (1 + (0.135336 : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ ≤ _ := (log_one_add_poly_bounds (u := (0.135336 : ℝ)) (by norm_num)).2
    have hdiv_le : u / (1 + u) ≤ (0.135336 : ℝ) / (1 + 0.135336) :=
      u_div_one_add_mono (by linarith) he2_hi.le
    have h2div_le : 2 * u / (1 + u) ≤ 2 * (0.135336 : ℝ) / (1 + 0.135336) := by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hdiv_le two_pos.le
    have hln2 := Real.log_two_gt_d9
    rw [div_one, div_one]
    linarith
  have hg2 : (-0.31 : ℝ) < modelG 2 := by
    rw [modelG_eq_of_u two_ne_zero]
    set u := Real.exp (-2 * (2 : ℝ))
    have hlog_ge : (0.018315 : ℝ) - (0.018315 : ℝ) ^ 2 / 2 + (0.018315 : ℝ) ^ 3 / 3 -
        (0.018315 : ℝ) ^ 4 / 4 ≤ Real.log (1 + u) := by
      calc _ ≤ Real.log (1 + (0.018315 : ℝ)) :=
            (log_one_add_poly_bounds (u := (0.018315 : ℝ)) (by norm_num)).1
        _ ≤ Real.log (1 + u) := Real.log_le_log (by norm_num) (by linarith)
    have hdiv_ge : (0.018315 : ℝ) / (1 + 0.018315) ≤ u / (1 + u) :=
      u_div_one_add_mono (by norm_num) he4_lo.le
    have h2div_ge : 2 * (0.018315 : ℝ) / (1 + 0.018315) ≤ 2 * u / (1 + u) := by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hdiv_ge two_pos.le
    have hlog_half : Real.log (1 + u) / 2 ≥
        ((0.018315 : ℝ) - (0.018315 : ℝ) ^ 2 / 2 + (0.018315 : ℝ) ^ 3 / 3 -
          (0.018315 : ℝ) ^ 4 / 4) / 2 := by linarith
    have hln2 := Real.log_two_lt_d9
    linarith
  linarith

theorem modelG_le_of_mem_Icc {q t : ℝ} (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q) :
    modelG t ≤ modelG q := by
  have hc2 : saddleCritC0 ≤ 2 := by linarith [saddleCritC0_mem_Ioo.2]
  rcases le_total t saddleCritC0 with htc | hct
  · have h1 : modelG t ≤ modelG 1 := strictAntiOn_modelG.antitoneOn
      ⟨zero_lt_one, by linarith [saddleCritC0_mem_Ioo.1]⟩
      ⟨by linarith, htc⟩ ht1
    have h2 : modelG 2 ≤ modelG q := strictMonoOn_modelG.monotoneOn hc2 (hc2.trans hq) hq
    linarith [modelG_one_lt_modelG_two]
  · exact strictMonoOn_modelG.monotoneOn hct (hct.trans htq) htq

theorem integrable_and_integral_modelG_comp {t q : ℝ} (ht : 0 < t) (hq : 1 < q) :
    Integrable (fun y : ℝ => modelG (t * q ^ y)) ∧
      (∫ y : ℝ, modelG (t * q ^ y)) = -1 / Real.log q := by
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq
  let F : ℝ → ℝ := fun y => -(Real.log (Real.cosh (t * q ^ y)) / (t * q ^ y)) / Real.log q
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (modelG (t * q ^ y)) y := fun y => by
    set u := t * q ^ y
    have hqy : 0 < q ^ y := Real.rpow_pos_of_pos hq0 y
    have hu : 0 < u := mul_pos ht hqy
    have hu_deriv : HasDerivAt (fun x : ℝ => t * q ^ x) (u * Real.log q) y := by
      have hr : HasDerivAt (fun x : ℝ => q ^ x) (q ^ y * Real.log q) y := by
        simpa using (hasDerivAt_const y q).rpow (hasDerivAt_id y) hq0
      exact (hr.const_mul t).congr_deriv (by dsimp only [u]; ring)
    have hcosh_deriv : HasDerivAt (fun x : ℝ => Real.log (Real.cosh x)) (Real.tanh u) u := by
      have h := (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at h
    have hratio : HasDerivAt (fun x : ℝ => Real.log (Real.cosh x) / x)
        ((u * Real.tanh u - Real.log (Real.cosh u)) / u ^ 2) u :=
      (hcosh_deriv.fun_div (hasDerivAt_id u) hu.ne').congr_deriv (by simp; ring)
    have hcomp := (hratio.comp y hu_deriv).neg.div_const (Real.log q)
    refine hcomp.congr_deriv ?_
    rw [modelG]
    field_simp [hu.ne', hlq.ne']; ring
  have hcont : Continuous (fun y : ℝ => modelG (t * q ^ y)) := by
    refine continuousOn_modelG_Ioi.comp_continuous ?_ fun y =>
      mul_pos ht (Real.rpow_pos_of_pos hq0 y)
    exact continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hq0.ne')
  have hFTC : ∀ a b : ℝ, (∫ y in a..b, modelG (t * q ^ y)) = F b - F a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF_deriv y)
      (hcont.intervalIntegrable a b)
  have hF_bounds : ∀ y : ℝ, -1 / Real.log q ≤ F y ∧ F y ≤ 0 := fun y => by
    have hu : 0 < t * q ^ y := mul_pos ht (Real.rpow_pos_of_pos hq0 y)
    have h0 : 0 ≤ Real.log (Real.cosh (t * q ^ y)) / (t * q ^ y) :=
      div_nonneg (Real.log_nonneg (Real.one_le_cosh _)) hu.le
    have h1 : Real.log (Real.cosh (t * q ^ y)) / (t * q ^ y) ≤ 1 := by
      have hc : Real.cosh (t * q ^ y) ≤ Real.exp (t * q ^ y) := by
        rw [Real.cosh_eq]
        have : Real.exp (-(t * q ^ y)) ≤ Real.exp (t * q ^ y) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hl : Real.log (Real.cosh (t * q ^ y)) ≤ t * q ^ y :=
        (Real.log_le_log (Real.cosh_pos _) hc).trans_eq (Real.log_exp _)
      exact (div_le_one hu).mpr hl
    refine ⟨?_, ?_⟩
    · dsimp only [F]
      exact div_le_div_of_nonneg_right (neg_le_neg h1) hlq.le
    · dsimp only [F]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) hlq.le
  have hint : Integrable (fun y : ℝ => modelG (t * q ^ y)) := by
    refine integrable_of_intervalIntegral_norm_bounded (1 / Real.log q) (l := atTop)
      (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ))
      (fun n => (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop ?_
    filter_upwards with n
    have hneg_eq : (fun y : ℝ => ‖modelG (t * q ^ y)‖) = fun y => -modelG (t * q ^ y) := by
      ext y
      rw [Real.norm_eq_abs, abs_of_neg (modelG_neg (mul_pos ht (Real.rpow_pos_of_pos hq0 y)))]
    rw [hneg_eq, intervalIntegral.integral_neg, hFTC (-(n : ℝ)) (n : ℝ)]
    have hb1 := hF_bounds (-(n : ℝ))
    have hb2 := hF_bounds (n : ℝ)
    have hlo : -(1 / Real.log q) ≤ F (n : ℝ) := by
      calc -(1 / Real.log q) = -1 / Real.log q := by ring
        _ ≤ F (n : ℝ) := hb2.1
    linarith [hb1.2, hlo]
  have hlim_neg : Tendsto (fun a : ℝ => F a) atBot (𝓝 0) := by
    have hpow_neg : Tendsto (fun a : ℝ => t * q ^ a) atBot (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => Real.exp (Real.log q * a)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlq)
      have h2 := h1.const_mul t
      rw [mul_zero] at h2
      refine h2.congr fun a => by rw [Real.rpow_def_of_pos hq0]
    have hlim_u : Tendsto (fun u : ℝ => -(Real.log (Real.cosh u) / u) / Real.log q)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.log (Real.cosh u) / u) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝 0) := by
          have hc := (continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using hc
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
          (eventually_nhdsWithin_of_forall fun u hu =>
            div_nonneg (Real.log_nonneg (Real.one_le_cosh u)) hu.le)
          (eventually_nhdsWithin_of_forall fun u hu => by
            rw [div_le_div_iff₀ hu two_pos]; linarith [log_cosh_le_half_sq u])
      have hlim := (h1.neg.div_const (Real.log q))
      rw [neg_zero, zero_div] at hlim
      exact hlim
    exact hlim_u.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpow_neg, Filter.Eventually.of_forall fun a => mul_pos ht (Real.rpow_pos_of_pos hq0 a)⟩)
  have hlim_pos : Tendsto (fun b : ℝ => F b) atTop (𝓝 (-1 / Real.log q)) := by
    have hpow_pos : Tendsto (fun b : ℝ => t * q ^ b) atTop atTop := by
      have h1 : Tendsto (fun b : ℝ => Real.exp (Real.log q * b)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlq)
      have h2 := h1.const_mul_atTop ht
      refine h2.congr fun b => by rw [Real.rpow_def_of_pos hq0]
    have hlim_u : Tendsto (fun u : ℝ => -(Real.log (Real.cosh u) / u) / Real.log q)
        atTop (𝓝 (-1 / Real.log q)) := by
      have h1 : Tendsto (fun u : ℝ => Real.log (Real.cosh u) / u) atTop (𝓝 1) := by
        have hlo : ∀ u : ℝ, 0 < u →
            1 - Real.log 2 / u ≤ Real.log (Real.cosh u) / u := fun u hu => by
          have hc : Real.exp u / 2 ≤ Real.cosh u := by
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
          have hl : u - Real.log 2 ≤ Real.log (Real.cosh u) := by
            calc u - Real.log 2 = Real.log (Real.exp u / 2) := by
                  rw [Real.log_div (Real.exp_pos u).ne' two_ne_zero, Real.log_exp]
              _ ≤ Real.log (Real.cosh u) := Real.log_le_log (by positivity) hc
          calc 1 - Real.log 2 / u = (u - Real.log 2) / u := by field_simp [hu.ne']
            _ ≤ Real.log (Real.cosh u) / u := div_le_div_of_nonneg_right hl hu.le
        have hhi : ∀ u : ℝ, 0 < u → Real.log (Real.cosh u) / u ≤ 1 := fun u hu => by
          have hc : Real.cosh u ≤ Real.exp u := by
            rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
          exact (div_le_one hu).mpr
            ((Real.log_le_log (Real.cosh_pos u) hc).trans_eq (Real.log_exp _))
        have htlo : Tendsto (fun u : ℝ => 1 - Real.log 2 / u) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
        rw [sub_zero] at htlo
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htlo tendsto_const_nhds
          ((eventually_gt_atTop 0).mono hlo) ((eventually_gt_atTop 0).mono hhi)
      exact h1.neg.div_const (Real.log q)
    exact hlim_u.comp hpow_pos
  have hint_lim : Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), modelG (t * q ^ y))
      atTop (𝓝 (∫ y : ℝ, modelG (t * q ^ y))) :=
    intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hFTC_lim : Tendsto (fun n : ℕ => F (n : ℝ) - F (-(n : ℝ))) atTop
      (𝓝 (-1 / Real.log q - 0)) :=
    (hlim_pos.comp tendsto_natCast_atTop_atTop).sub
      (hlim_neg.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hFTC_lim' : Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), modelG (t * q ^ y))
      atTop (𝓝 (-1 / Real.log q)) := by
    rw [sub_zero] at hFTC_lim
    exact hFTC_lim.congr fun n => (hFTC (-(n : ℝ)) (n : ℝ)).symm
  exact ⟨hint, tendsto_nhds_unique hint_lim hFTC_lim'⟩

private lemma sum_integral_adjacent_Ico_int {f : ℝ → ℝ} (hf : Continuous f) {A B : ℤ}
    (hAB : A ≤ B) :
    (∑ l ∈ Finset.Ico A B, ∫ y in (l : ℝ)..((l + 1 : ℤ) : ℝ), f y) =
      ∫ y in (A : ℝ)..(B : ℝ), f y := by
  let m : ℕ := (B - A).toNat
  have hm : A + (m : ℤ) = B := by dsimp only [m]; omega
  have h1 : (∑ l ∈ Finset.Ico A B, ∫ y in (l : ℝ)..((l + 1 : ℤ) : ℝ), f y) =
      ∑ k ∈ Finset.range m, ∫ y in ((A + k : ℤ) : ℝ)..((A + (k + 1 : ℕ) : ℤ) : ℝ), f y := by
    refine Finset.sum_bij (fun l _ => (l - A).toNat) (fun l hl => ?_)
      (fun a ha b hb hab => ?_) (fun k hk => ⟨A + k, ?_, ?_⟩) (fun l hl => ?_)
    · rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; dsimp only [m]; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; dsimp only [m] at hk; omega
    · simp
    · rw [Finset.mem_Ico] at hl
      have hl1 : A + ((l - A).toNat : ℤ) = l := by omega
      have hl2 : A + (((l - A).toNat + 1 : ℕ) : ℤ) = l + 1 := by omega
      rw [hl1, hl2]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := m)
    (f := f) (a := fun k : ℕ => ((A + k : ℤ) : ℝ)) fun k _ => hf.intervalIntegrable _ _
  rw [h1, h2]
  simp only [Nat.cast_zero, add_zero, ← hm, Int.cast_add, Int.cast_natCast]

private lemma tsum_int_split_neg_nat {f : ℤ → ℝ} (hf : Summable f) :
    (∑' l : ℤ, f l) = f 0 + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) +
      ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  have h01 := summable_int_iff_summable_nat_and_neg.mp hf
  have hn_sum : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) :=
    ((summable_nat_add_iff 1).mpr h01.2).congr fun m => by congr 1
  have hsplit := tsum_of_nat_of_neg_add_one h01.1 hn_sum
  have hp0 : (∑' n : ℕ, f n) = f 0 + ∑' m : ℕ, f (m + 1 : ℕ) := by
    rw [← h01.1.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp only [Nat.cast_zero]
  have hneg : (∑' n : ℕ, f (-(↑n + 1))) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) :=
    tsum_congr fun m => by congr 1
  rw [hsplit, hp0, hneg]

private lemma tendsto_Ico_symm_sum {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ => ∑ l ∈ Finset.Ico (-(n : ℤ)) (n + 1 : ℤ), f l)
      atTop (𝓝 (∑' l : ℤ, f l)) := by
  have hco : ∀ n : ℕ, (∑ l ∈ Finset.Ico (-(n : ℤ)) (n + 1 : ℤ), f l) =
      (∑ m ∈ Finset.range (n + 1), f m) + ∑ m ∈ Finset.range n, f (-((m + 1 : ℕ) : ℤ)) := by
    intro n
    have h1 : Finset.Ico (-(n : ℤ)) (n + 1 : ℤ) =
        Finset.Ico (-(n : ℤ)) 0 ∪ Finset.Ico 0 (n + 1 : ℤ) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [h1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have s1 : ∑ l ∈ Finset.Ico 0 (n + 1 : ℤ), f l = ∑ m ∈ Finset.range (n + 1), f m := by
      refine Finset.sum_bij (fun l _ => l.toNat) (fun l hl => ?_) (fun a ha b hb hab => ?_)
        (fun m hm => ⟨(m : ℤ), ?_, by simp⟩) (fun l hl => ?_)
      · rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico] at hl; congr 1; exact (Int.toNat_of_nonneg hl.1).symm
    have s2 : ∑ l ∈ Finset.Ico (-(n : ℤ)) 0, f l =
        ∑ m ∈ Finset.range n, f (-((m + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun l _ => (-l - 1).toNat) (fun l hl => ?_)
        (fun a ha b hb hab => ?_) (fun m hm => ⟨-((m + 1 : ℕ) : ℤ), ?_, by omega⟩)
        (fun l hl => ?_)
      · rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico] at hl; congr 1; omega
    rw [s1, s2, add_comm]
  have h01 := summable_int_iff_summable_nat_and_neg.mp hf
  have hp := h01.1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hn_sum : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) :=
    ((summable_nat_add_iff 1).mpr h01.2).congr fun m => by congr 1
  have hn := hn_sum.hasSum.tendsto_sum_nat
  have hts : (∑' l : ℤ, f l) =
      (∑' m : ℕ, f m) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
    have hz := tsum_of_nat_of_neg_add_one h01.1 hn_sum
    refine hz.trans ?_
    congr 1
  rw [hts]
  exact (hp.add hn).congr fun n => (hco n).symm

private lemma integral_lt_tsum_sub_min_of_unimodal {h : ℝ → ℝ} (yc m0 : ℝ)
    (h_cont : Continuous h)
    (h_anti : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → y₂ ≤ yc → h y₂ ≤ h y₁)
    (h_mono : ∀ y₁ y₂ : ℝ, yc ≤ y₁ → y₁ ≤ y₂ → h y₁ ≤ h y₂)
    (h_mono_strict : ∀ y₁ y₂ : ℝ, yc ≤ y₁ → y₁ < y₂ → h y₁ < h y₂)
    (hm0 : ∀ l : ℤ, m0 ≤ h (l : ℝ))
    (hs_sum : Summable (fun l : ℤ => h (l : ℝ)))
    (h_int : Integrable h) :
    (∫ y : ℝ, h y) < (∑' l : ℤ, h (l : ℝ)) - m0 := by
  let k0 : ℤ := ⌊yc⌋
  have hk0_le : (k0 : ℝ) ≤ yc := Int.floor_le yc
  have hyc_lt : yc < (k0 : ℝ) + 1 := Int.lt_floor_add_one yc
  have h_mid1 : (∫ y in (k0 : ℝ)..yc, h y) ≤ (yc - k0) * h k0 := by
    calc (∫ y in (k0 : ℝ)..yc, h y)
        ≤ ∫ _ in (k0 : ℝ)..yc, h k0 :=
          intervalIntegral.integral_mono_on hk0_le (h_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun y hy => h_anti k0 y hy.1 hy.2
      _ = (yc - k0) * h k0 := by simp [smul_eq_mul]
  have h_mid2 : (∫ y in yc..((k0 : ℝ) + 1), h y) < ((k0 : ℝ) + 1 - yc) * h (k0 + 1) := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hyc_lt h_cont.continuousOn continuousOn_const
      (fun y hy => h_mono y (k0 + 1) hy.1.le hy.2)
      ⟨yc, ⟨le_rfl, hyc_lt.le⟩, h_mono_strict yc (k0 + 1) le_rfl hyc_lt⟩
    simpa [smul_eq_mul] using hlt
  set δ : ℝ := ((k0 : ℝ) + 1 - yc) * h (k0 + 1) - ∫ y in yc..((k0 : ℝ) + 1), h y
  have hδ_pos : 0 < δ := sub_pos.mpr h_mid2
  have hsum_step : ∀ (A B : ℤ), A ≤ k0 → k0 + 1 ≤ B →
      (∫ y in (A : ℝ)..(B : ℝ), h y) ≤
        (∑ l ∈ Finset.Ico A (B + 1), h (l : ℝ)) - m0 - δ := by
    intro A B hA hB
    have h_left : (∫ y in (A : ℝ)..(k0 : ℝ), h y) ≤ ∑ l ∈ Finset.Ico A k0, h (l : ℝ) := by
      rw [← sum_integral_adjacent_Ico_int h_cont hA]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      have hl_le : ((l + 1 : ℤ) : ℝ) ≤ yc := by
        have h1 : l + 1 ≤ k0 := hl.2
        exact ((Int.cast_le (R := ℝ)).mpr h1).trans hk0_le
      calc (∫ y in (l : ℝ)..((l + 1 : ℤ) : ℝ), h y)
          ≤ ∫ _ in (l : ℝ)..((l + 1 : ℤ) : ℝ), h (l : ℝ) :=
            intervalIntegral.integral_mono_on (by push_cast; linarith)
              (h_cont.intervalIntegrable _ _) intervalIntegrable_const
              fun y hy => h_anti l y hy.1 (hy.2.trans hl_le)
        _ = h (l : ℝ) := by push_cast; simp
    have h_right : (∫ y in ((k0 : ℝ) + 1)..(B : ℝ), h y) ≤
        ∑ l ∈ Finset.Ico (k0 + 1) B, h ((l : ℝ) + 1) := by
      rw [show ((k0 : ℝ) + 1) = ((k0 + 1 : ℤ) : ℝ) by push_cast; ring,
        ← sum_integral_adjacent_Ico_int h_cont hB]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      have hl_ge : yc ≤ (l : ℝ) := by
        have h1 : k0 + 1 ≤ l := hl.1
        have h2 : ((k0 + 1 : ℤ) : ℝ) ≤ (l : ℝ) := (Int.cast_le (R := ℝ)).mpr h1
        push_cast at h2; linarith
      calc (∫ y in (l : ℝ)..((l + 1 : ℤ) : ℝ), h y)
          ≤ ∫ _ in (l : ℝ)..((l + 1 : ℤ) : ℝ), h ((l : ℝ) + 1) :=
            intervalIntegral.integral_mono_on (by push_cast; linarith)
              (h_cont.intervalIntegrable _ _) intervalIntegrable_const
              fun y hy => by push_cast at hy ⊢; exact h_mono y ((l : ℝ) + 1) (hl_ge.trans hy.1) hy.2
        _ = h ((l : ℝ) + 1) := by push_cast; simp
    have h_split : (∫ y in (A : ℝ)..(B : ℝ), h y) =
        (∫ y in (A : ℝ)..(k0 : ℝ), h y) + (∫ y in (k0 : ℝ)..yc, h y) +
          (∫ y in yc..((k0 : ℝ) + 1), h y) + (∫ y in ((k0 : ℝ) + 1)..(B : ℝ), h y) := by
      have i1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (h_cont.intervalIntegrable (A : ℝ) (k0 : ℝ)) (h_cont.intervalIntegrable (k0 : ℝ) yc)
      have i2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (h_cont.intervalIntegrable (A : ℝ) yc) (h_cont.intervalIntegrable yc ((k0 : ℝ) + 1))
      have i3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (h_cont.intervalIntegrable (A : ℝ) ((k0 : ℝ) + 1))
        (h_cont.intervalIntegrable ((k0 : ℝ) + 1) (B : ℝ))
      linarith
    have h_sum_right_shift :
        (∑ l ∈ Finset.Ico (k0 + 1) B, h ((l : ℝ) + 1)) =
          ∑ m ∈ Finset.Ico (k0 + 2) (B + 1), h (m : ℝ) := by
      refine Finset.sum_bij (fun l _ => l + 1) (fun l hl => ?_) (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by omega⟩) (fun l _ => by push_cast; rfl)
      · rw [Finset.mem_Ico] at hl ⊢; omega
      · rw [Finset.mem_Ico] at hm ⊢; omega
    have h_sum_split : (∑ l ∈ Finset.Ico A (B + 1), h (l : ℝ)) =
        (∑ l ∈ Finset.Ico A k0, h (l : ℝ)) + h k0 + h ((k0 : ℝ) + 1) +
          (∑ m ∈ Finset.Ico (k0 + 2) (B + 1), h (m : ℝ)) := by
      have h1 : Finset.Ico A (B + 1) = Finset.Ico A k0 ∪ Finset.Ico k0 (B + 1) :=
        (Finset.Ico_union_Ico_eq_Ico hA (by omega)).symm
      have h2 : Finset.Ico k0 (B + 1) = Finset.Ico k0 (k0 + 2) ∪ Finset.Ico (k0 + 2) (B + 1) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hd1 : Disjoint (Finset.Ico A k0) (Finset.Ico k0 (B + 1)) :=
        Finset.Ico_disjoint_Ico_consecutive A k0 (B + 1)
      have hd2 : Disjoint (Finset.Ico k0 (k0 + 2)) (Finset.Ico (k0 + 2) (B + 1)) :=
        Finset.Ico_disjoint_Ico_consecutive k0 (k0 + 2) (B + 1)
      have hpair : ∑ l ∈ Finset.Ico k0 (k0 + 2), h (l : ℝ) = h k0 + h ((k0 : ℝ) + 1) := by
        have hset : Finset.Ico k0 (k0 + 2) = {k0, k0 + 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_pair (by omega)]
        push_cast; rfl
      rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, hpair]; ring
    have h_conv : m0 ≤ ((k0 : ℝ) + 1 - yc) * h k0 + (yc - k0) * h ((k0 : ℝ) + 1) := by
      have hk0_ge : m0 ≤ h k0 := hm0 k0
      have hk1_ge : m0 ≤ h ((k0 + 1 : ℤ) : ℝ) := hm0 (k0 + 1)
      push_cast at hk1_ge
      nlinarith
    have h_mid2_eq : (∫ y in yc..((k0 : ℝ) + 1), h y) =
        ((k0 : ℝ) + 1 - yc) * h ((k0 : ℝ) + 1) - δ := by dsimp only [δ]; ring
    linarith
  have hlim_int : Tendsto (fun n : ℕ => ∫ y in (-(n : ℝ))..(n : ℝ), h y)
      atTop (𝓝 (∫ y : ℝ, h y)) :=
    intervalIntegral_tendsto_integral h_int
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_sum := tendsto_Ico_symm_sum hs_sum
  have hle_lim : (∫ y : ℝ, h y) ≤ (∑' l : ℤ, h (l : ℝ)) - m0 - δ := by
    refine le_of_tendsto_of_tendsto hlim_int ((hlim_sum.sub_const m0).sub_const δ) ?_
    filter_upwards [eventually_ge_atTop (k0.natAbs + 1)] with n hn
    have hA : -(n : ℤ) ≤ k0 := by omega
    have hB : k0 + 1 ≤ (n : ℤ) := by omega
    simpa [Int.cast_neg, Int.cast_natCast] using hsum_step (-(n : ℤ)) (n : ℤ) hA hB
  linarith

private lemma summable_modelG_comp_zpow {Fq : Type*} [Field Fq] [Finite Fq]
    {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℤ => modelG (t * (Nat.card Fq : ℝ) ^ l)) := by
  have hs1 := (summable_G1_series (Fq := Fq) ht).sub (summable_G2_series (Fq := Fq) ht)
  refine hs1.congr fun l => ?_
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hu : t * (Nat.card Fq : ℝ) ^ l ≠ 0 := by positivity
  by_cases hlt : t * (Nat.card Fq : ℝ) ^ l < 1
  · simp only [modelG, modelF_of_lt_one hlt, modelFDeriv_of_lt_one hlt]
  · have hge : 1 ≤ t * (Nat.card Fq : ℝ) ^ l := le_of_not_gt hlt
    simp only [modelG, modelF_of_one_le hge, modelFDeriv_of_one_le hge]
    rw [sub_div, div_self hu]; ring

private lemma G1_sub_G2_eq_tsum_modelG {Fq : Type*} [Field Fq] [Finite Fq]
    {t : ℝ} (ht : 0 < t) :
    G1 Fq t - G2 Fq t = ∑' l : ℤ, modelG (t * (Nat.card Fq : ℝ) ^ l) :=
  G1_sub_G2_eq_tsum ht

theorem G1_sub_G2_gt {Fq : Type*} [Field Fq] [Finite Fq] {t : ℝ} (ht : 0 < t) :
    -(1 / Real.log (Nat.card Fq)) + modelG saddleCritC0 < G1 Fq t - G2 Fq t := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  let h : ℝ → ℝ := fun y => modelG (t * q ^ y)
  have h_cont : Continuous h :=
    continuousOn_modelG_Ioi.comp_continuous
      (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hq0.ne'))
      fun y => mul_pos ht (Real.rpow_pos_of_pos hq0 y)
  let yc : ℝ := Real.log (saddleCritC0 / t) / Real.log q
  have hyc_val : t * q ^ yc = saddleCritC0 := by
    rw [Real.rpow_def_of_pos hq0]
    dsimp only [yc]
    rw [mul_div_cancel₀ _ hlq.ne', Real.exp_log (div_pos saddleCritC0_pos ht)]
    field_simp [ht.ne']
  have h_anti : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → y₂ ≤ yc → h y₂ ≤ h y₁ := fun y₁ y₂ h12 h2c => by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hpow : t * q ^ y₁ < t * q ^ y₂ :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hq1 hlt) ht
      have hle2 : t * q ^ y₂ ≤ saddleCritC0 := by
        rw [← hyc_val]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le h2c) ht.le
      exact (strictAntiOn_modelG
        ⟨mul_pos ht (Real.rpow_pos_of_pos hq0 y₁), hpow.le.trans hle2⟩
        ⟨mul_pos ht (Real.rpow_pos_of_pos hq0 y₂), hle2⟩ hpow).le
  have h_mono : ∀ y₁ y₂ : ℝ, yc ≤ y₁ → y₁ ≤ y₂ → h y₁ ≤ h y₂ := fun y₁ y₂ hc1 h12 => by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hpow : t * q ^ y₁ < t * q ^ y₂ :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hq1 hlt) ht
      have hle1 : saddleCritC0 ≤ t * q ^ y₁ := by
        rw [← hyc_val]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le hc1) ht.le
      exact (strictMonoOn_modelG hle1 (hle1.trans hpow.le) hpow).le
  have h_mono_strict : ∀ y₁ y₂ : ℝ, yc ≤ y₁ → y₁ < y₂ → h y₁ < h y₂ := fun y₁ y₂ hc1 hlt => by
    have hpow : t * q ^ y₁ < t * q ^ y₂ :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hq1 hlt) ht
    have hle1 : saddleCritC0 ≤ t * q ^ y₁ := by
      rw [← hyc_val]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le hc1) ht.le
    exact strictMonoOn_modelG hle1 (hle1.trans hpow.le) hpow
  have hm0 : ∀ l : ℤ, modelG saddleCritC0 ≤ h (l : ℝ) := fun l =>
    modelG_saddleCritC0_le (mul_pos ht (Real.rpow_pos_of_pos hq0 (l : ℝ)))
  have hs_sum : Summable (fun l : ℤ => h (l : ℝ)) :=
    (summable_modelG_comp_zpow (Fq := Fq) ht).congr fun l => by
      dsimp only [h, q]; rw [Real.rpow_intCast]
  obtain ⟨h_int, h_int_eq⟩ := integrable_and_integral_modelG_comp ht hq1
  have hlt := integral_lt_tsum_sub_min_of_unimodal yc (modelG saddleCritC0)
    h_cont h_anti h_mono h_mono_strict hm0 hs_sum h_int
  have hts_eq : (∑' l : ℤ, h (l : ℝ)) = G1 Fq t - G2 Fq t := by
    rw [G1_sub_G2_eq_tsum_modelG ht]
    refine tsum_congr fun l => ?_
    dsimp only [h, q]; rw [Real.rpow_intCast]
  rw [h_int_eq, hts_eq] at hlt
  have hneg : -(1 / Real.log q) = -1 / Real.log q := by ring
  linarith

theorem G1_sub_G2_lt {Fq : Type*} [Field Fq] [Finite Fq] {t : ℝ}
    (ht1 : 1 ≤ t) (htq : t ≤ (Nat.card Fq : ℝ)) :
    G1 Fq t - G2 Fq t < modelG (Nat.card Fq : ℝ) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq0 : 0 < q := by linarith
  have ht : 0 < t := by linarith
  have hs_sum := summable_modelG_comp_zpow (Fq := Fq) ht
  have hsplit := tsum_int_split_neg_nat hs_sum
  have hpos_neg : (∑' m : ℕ, modelG (t * q ^ ((m + 1 : ℕ) : ℤ))) < 0 := by
    have hs_pos : Summable (fun m : ℕ => modelG (t * q ^ ((m + 1 : ℕ) : ℤ))) :=
      ((summable_int_iff_summable_nat_and_neg.mp hs_sum).1 |>
        (summable_nat_add_iff 1).mpr).congr fun m => by rfl
    have hs_split : (∑' m : ℕ, modelG (t * q ^ ((m + 1 : ℕ) : ℤ))) =
        modelG (t * q ^ ((1 : ℕ) : ℤ)) +
          ∑' m : ℕ, modelG (t * q ^ ((m + 1 + 1 : ℕ) : ℤ)) := by
      rw [← hs_pos.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add]
    have h0_lt : modelG (t * q ^ ((1 : ℕ) : ℤ)) < 0 := modelG_neg (by positivity)
    have htail : (∑' m : ℕ, modelG (t * q ^ ((m + 1 + 1 : ℕ) : ℤ))) ≤ 0 :=
      tsum_nonpos fun m => (modelG_neg (by positivity)).le
    linarith
  have hneg_nonpos : (∑' m : ℕ, modelG (t * q ^ (-((m + 1 : ℕ) : ℤ)))) ≤ 0 :=
    tsum_nonpos fun m => (modelG_neg (by positivity)).le
  have h0_le : modelG (t * q ^ (0 : ℤ)) ≤ modelG q := by
    rw [zpow_zero, mul_one]
    exact modelG_le_of_mem_Icc hq2 ht1 htq
  rw [G1_sub_G2_eq_tsum_modelG ht, hsplit]
  linarith

theorem C1_pos_of_mem_Icc {Fq : Type*} [Field Fq] [Finite Fq] {t : ℝ}
    (ht1 : 1 ≤ t) (htq : t ≤ (Nat.card Fq : ℝ)) :
    0 < C1 Fq t := by
  have hq0 : (0 : ℝ) < (Nat.card Fq : ℝ) := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hlt := G1_sub_G2_lt (Fq := Fq) ht1 htq
  have hgq : modelG (Nat.card Fq : ℝ) < 0 := modelG_neg hq0
  rw [C1_def]
  linarith

theorem C1_neg_bounds_of_pos {Fq : Type*} [Field Fq] [Finite Fq] (r : ℝ) :
    -(1 / Real.log (Nat.card Fq)) + modelG saddleCritC0 <
        -C1 Fq (fracLogQ Fq r) ∧
      -C1 Fq (fracLogQ Fq r) < modelG (Nat.card Fq : ℝ) := by
  obtain ⟨h1, hq⟩ := fracLogQ_mem_Ico (Fq := Fq) r
  have hrpos : 0 < fracLogQ Fq r := by linarith
  rw [C1_def, neg_sub]
  exact ⟨G1_sub_G2_gt hrpos, G1_sub_G2_lt h1 hq.le⟩

end Papers.arxiv_1804_09847

