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

public import Papers.arxiv_1804_09847.RandomModelMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Oscillatory Model Functions `f`, `G₁`, and `G₂`

This module defines and analyzes the auxiliary functions `modelF` (`f`), `modelFDeriv` (`f'`),
the oscillatory periodic coefficients `G1`, `G2`, `C0`, `C1`, and their `log_q`-periodic
extensions `G1Periodic`, `G2Periodic` appearing in the random Euler product distribution over
`𝔽_q[T]`.

## Main declarations

* `Papers.arxiv_1804_09847.modelF`, `Papers.arxiv_1804_09847.modelFDeriv`: piecewise
  auxiliary function and its right derivative, with uniform Taylor and exponential tail bounds.
* `Papers.arxiv_1804_09847.G1`, `Papers.arxiv_1804_09847.G2`,
  `Papers.arxiv_1804_09847.C0`, `Papers.arxiv_1804_09847.C1`,
  `Papers.arxiv_1804_09847.fracLogQ`, `Papers.arxiv_1804_09847.G1Periodic`,
  `Papers.arxiv_1804_09847.G2Periodic`: convergent oscillatory series, continuity across
  `q`-powers, boundedness, and Lipschitz estimates in `log_q`.

## Source correspondence

* Section 4 (`Eq. (4.3)`, `Eq. (4.7)`, `Eq. (4.9)`) and Section 4.1
  (`Lemma 4.3`).

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Auxiliary Functions `modelF` and `modelFDeriv` -/

section ModelFSection

/-- Auxiliary function `f(t)` equal to `log (cosh t)` on `t < 1` and `log (cosh t) - t` on
`t ≥ 1`. -/
@[expose] noncomputable def modelF (t : ℝ) : ℝ :=
  if t < 1 then Real.log (Real.cosh t) else Real.log (Real.cosh t) - t

/-- Derivative of `modelF` (taking the right-derivative `tanh t - 1` at `t = 1`). -/
@[expose] noncomputable def modelFDeriv (t : ℝ) : ℝ :=
  if t < 1 then Real.tanh t else Real.tanh t - 1

/-- Definitional unfolding of `modelF`. -/
theorem modelF_def (t : ℝ) :
    modelF t = if t < 1 then Real.log (Real.cosh t) else Real.log (Real.cosh t) - t := rfl

/-- Definitional unfolding of `modelFDeriv`. -/
theorem modelFDeriv_def (t : ℝ) :
    modelFDeriv t = if t < 1 then Real.tanh t else Real.tanh t - 1 := rfl

@[simp, grind =]
theorem modelF_of_lt_one {t : ℝ} (ht : t < 1) :
    modelF t = Real.log (Real.cosh t) := by rw [modelF_def, ite_eq_left ht]

@[simp, grind =]
theorem modelF_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    modelF t = Real.log (Real.cosh t) - t := by rw [modelF_def, ite_eq_right (not_lt_of_ge ht)]

@[simp, grind =]
theorem modelFDeriv_of_lt_one {t : ℝ} (ht : t < 1) :
    modelFDeriv t = Real.tanh t := by rw [modelFDeriv_def, ite_eq_left ht]

@[simp, grind =]
theorem modelFDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    modelFDeriv t = Real.tanh t - 1 := by rw [modelFDeriv_def, ite_eq_right (not_lt_of_ge ht)]

theorem modelF_of_one_le_eq {t : ℝ} (ht : 1 ≤ t) :
    modelF t = -Real.log 2 + Real.log (1 + Real.exp (-2 * t)) := by
  rw [modelF_of_one_le ht, Real.cosh_eq]
  have h1 : Real.exp t + Real.exp (-t) = Real.exp t * (1 + Real.exp (-2 * t)) := by
    rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
  have h2 : (Real.exp t + Real.exp (-t)) / 2 =
      Real.exp t * ((1 + Real.exp (-2 * t)) / 2) := by
    rw [h1]; ring
  have hp1 : 0 < 1 + Real.exp (-2 * t) := by positivity
  rw [h2, Real.log_mul (Real.exp_pos t).ne' (by positivity),
    Real.log_div hp1.ne' two_ne_zero, Real.log_exp]
  ring

theorem modelFDeriv_of_one_le_eq {t : ℝ} (ht : 1 ≤ t) :
    modelFDeriv t = -(2 * Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
  rw [modelFDeriv_of_one_le ht, Real.tanh_eq]
  have hden : Real.exp t + Real.exp (-t) ≠ 0 := (by positivity : 0 < Real.exp t + Real.exp (-t)).ne'
  have hden2 : 1 + Real.exp (-2 * t) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-2 * t)).ne'
  have hm : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hnum : (Real.exp t - Real.exp (-t) - (Real.exp t + Real.exp (-t))) *
      (1 + Real.exp (-2 * t)) = -(2 * Real.exp (-2 * t)) * (Real.exp t + Real.exp (-t)) := by
    have hm' : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by rw [mul_comm, hm]
    calc (Real.exp t - Real.exp (-t) - (Real.exp t + Real.exp (-t))) * (1 + Real.exp (-2 * t))
        = -2 * Real.exp (-t) - 2 * (Real.exp (-t) * Real.exp (-2 * t)) := by ring
      _ = -(2 * (Real.exp (-2 * t) * Real.exp t)) - 2 * (Real.exp (-t) * Real.exp (-2 * t)) := by
          rw [hm']; ring
      _ = -(2 * Real.exp (-2 * t)) * (Real.exp t + Real.exp (-t)) := by ring
  rw [sub_one_div_eq_sub_div _ _ hden, div_eq_div_iff hden hden2]
  exact hnum
where
  sub_one_div_eq_sub_div (a b : ℝ) (hb : b ≠ 0) : a / b - 1 = (a - b) / b := by
    field_simp [hb]

private lemma log_cosh_nonneg (t : ℝ) : 0 ≤ Real.log (Real.cosh t) :=
  Real.log_nonneg (Real.one_le_cosh t)

theorem log_cosh_le_half_sq (t : ℝ) : Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by
  calc Real.log (Real.cosh t) ≤ Real.log (Real.exp (t ^ 2 / 2)) :=
        Real.log_le_log (Real.cosh_pos t) (Real.cosh_le_exp_half_sq t)
    _ = t ^ 2 / 2 := Real.log_exp _

theorem one_add_half_sq_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => Real.cosh u - (1 + u ^ 2 / 2))
      (Real.sinh x - x) x := fun x =>
    ((Real.hasDerivAt_cosh x).fun_sub ((hasDerivAt_const x 1).fun_add
      ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
  have hderiv2 : ∀ x : ℝ, HasDerivAt (fun u => Real.sinh u - u) (Real.cosh x - 1) x := fun x =>
    (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id x)
  have hsin_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sinh x - x := fun x hx => by
    have h0 : Real.sinh 0 - 0 = 0 := by simp
    have hm : MonotoneOn (fun u => Real.sinh u - u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ => by
        rw [(hderiv2 u).deriv]; linarith [Real.one_le_cosh u]
    exact h0 ▸ hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hmain : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cosh x - (1 + x ^ 2 / 2) := fun x hx => by
    have h0 : Real.cosh 0 - (1 + (0 : ℝ) ^ 2 / 2) = 0 := by simp
    have hm : MonotoneOn (fun u => Real.cosh u - (1 + u ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu => by
        rw [(hderiv u).deriv]; exact hsin_nonneg u (interior_subset hu)
    exact h0 ▸ hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  by_cases hx : 0 ≤ t
  · linarith [hmain t hx]
  · have := hmain (-t) (by linarith)
    rw [Real.cosh_neg, neg_sq] at this
    linarith

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun v => Real.log (1 + v) - (v - v ^ 2 / 2))
      ((1 + x)⁻¹ - (1 - x)) x := fun x hx => by
    have hl := (Real.hasDerivAt_log (by linarith : 1 + x ≠ 0)).comp x
      ((hasDerivAt_const x 1).fun_add (hasDerivAt_id x))
    have hp := (hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
    exact (hl.fun_sub hp).congr_deriv (by ring)
  have hcont : ContinuousOn (fun v : ℝ => Real.log (1 + v) - (v - v ^ 2 / 2)) (Set.Ici 0) :=
    fun x hx => ((Real.continuousAt_log (by linarith [hx.out] : 1 + x ≠ 0)).comp
      (continuousAt_const.add continuousAt_id)).sub (by fun_prop) |>.continuousWithinAt
  have hm : MonotoneOn (fun v => Real.log (1 + v) - (v - v ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => by
      have hx0 : 0 ≤ x := interior_subset hx
      have hpos : 0 < 1 + x := by linarith
      have hsub : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by
        field_simp [hpos.ne']; ring
      rw [hsub]; exact div_nonneg (sq_nonneg x) hpos.le
  have h0 : Real.log (1 + (0 : ℝ)) - ((0 : ℝ) - (0 : ℝ) ^ 2 / 2) = 0 := by norm_num
  linarith [hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu]

theorem abs_modelF_sub_half_sq_le {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1) :
    |modelF t - t ^ 2 / 2| ≤ t ^ 4 / 8 := by
  rw [modelF_of_lt_one ht1]
  have hup : Real.log (Real.cosh t) - t ^ 2 / 2 ≤ 0 := sub_nonpos.mpr (log_cosh_le_half_sq t)
  have hlo : -(t ^ 4 / 8) ≤ Real.log (Real.cosh t) - t ^ 2 / 2 := by
    have hlog1 : Real.log (1 + t ^ 2 / 2) ≤ Real.log (Real.cosh t) :=
      Real.log_le_log (by positivity) (one_add_half_sq_le_cosh t)
    have hlog2 : t ^ 2 / 2 - (t ^ 2 / 2) ^ 2 / 2 ≤ Real.log (1 + t ^ 2 / 2) :=
      sub_sq_div_two_le_log_one_add (by positivity)
    nlinarith
  rw [abs_le]
  exact ⟨hlo, hup.trans (by positivity)⟩

/-- Boundedness of `modelF` on `[0, ∞)`: `-log 2 ≤ modelF t ≤ 1 / 2`. -/
theorem modelF_bound_on_nonneg {t : ℝ} (ht : 0 ≤ t) :
    -Real.log 2 ≤ modelF t ∧ modelF t ≤ 1 / 2 := by
  by_cases h1 : t < 1
  · rw [modelF_of_lt_one h1]
    have h0 := log_cosh_nonneg t
    have h2 := log_cosh_le_half_sq t
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact ⟨by linarith, h2.trans (by nlinarith)⟩
  · have hge : 1 ≤ t := le_of_not_gt h1
    rw [modelF_of_one_le_eq hge]
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlo : 0 ≤ Real.log (1 + Real.exp (-2 * t)) := Real.log_nonneg (by linarith)
    have hup : Real.log (1 + Real.exp (-2 * t)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩

theorem abs_modelF_le_one {t : ℝ} (ht : 0 ≤ t) : |modelF t| ≤ 1 := by
  obtain ⟨hlo, hup⟩ := modelF_bound_on_nonneg ht
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have heq : Real.tanh = fun u => Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hc0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hc0]; linarith

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun u => (Real.cosh_pos u).ne')

theorem tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq]
  refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem tanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  rw [Real.tanh_eq, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-t)]

theorem tanh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t := by
  have h0 : Real.tanh 0 - 0 = 0 := by simp
  have hd : ∀ x : ℝ, HasDerivAt (fun u => Real.tanh u - u) ((Real.cosh x ^ 2)⁻¹ - 1) x := fun x =>
    (hasDerivAt_tanh x).fun_sub (hasDerivAt_id x)
  have hm : AntitoneOn (fun u => Real.tanh u - u) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuous_tanh.sub continuous_id).continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) fun u _ => by
      have hc : 1 ≤ Real.cosh u ^ 2 := one_le_pow₀ (Real.one_le_cosh u)
      linarith [inv_le_one_of_one_le₀ hc]
  have hle := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  linarith

theorem abs_modelFDeriv_sub_self_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |modelFDeriv t - t| ≤ t ^ 2 := by
  rw [modelFDeriv_of_lt_one ht1]
  have hle : Real.tanh t ≤ t := tanh_le_self ht0
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => u - Real.tanh u - u ^ 3 / 3)
      (1 - (Real.cosh x ^ 2)⁻¹ - x ^ 2) x := fun x => by
    have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * x ^ 2 / 3) x :=
      (hasDerivAt_pow 3 x).div_const 3
    exact (((hasDerivAt_id x).fun_sub (hasDerivAt_tanh x)).fun_sub hp).congr_deriv (by ring)
  have hcont : Continuous (fun u : ℝ => u - Real.tanh u - u ^ 3 / 3) :=
    (continuous_id.sub continuous_tanh).sub (by fun_prop)
  have hm : AntitoneOn (fun u => u - Real.tanh u - u ^ 3 / 3) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont.continuousOn
      (fun u _ => (hderiv u).hasDerivWithinAt) fun u hu => by
      have hu0 : 0 ≤ u := interior_subset hu
      have hid : 1 - (Real.cosh u ^ 2)⁻¹ = Real.tanh u ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_pow]
        have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
        have hc0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
        field_simp [hc0]; linarith
      rw [hid]
      have htu : |Real.tanh u| ≤ |u| := by
        rw [abs_of_nonneg (tanh_nonneg_of_nonneg hu0), abs_of_nonneg hu0]
        exact tanh_le_self hu0
      linarith [sq_le_sq.mpr htu]
  have h0 : (0 : ℝ) - Real.tanh 0 - (0 : ℝ) ^ 3 / 3 = 0 := by simp
  have hsub := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht0 ht0
  have ht3 : t ^ 3 / 3 ≤ t ^ 2 := by nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem abs_modelFDeriv_le_two_exp {t : ℝ} (ht : 1 ≤ t) :
    |modelFDeriv t| ≤ 2 * Real.exp (-2 * t) := by
  rw [modelFDeriv_of_one_le_eq ht, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-2 * t)),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-2 * t))]
  exact div_le_self (by positivity) (by linarith [Real.exp_pos (-2 * t)])

theorem abs_modelFDeriv_le_one {t : ℝ} (ht : 0 ≤ t) : |modelFDeriv t| ≤ 1 := by
  by_cases h1 : t < 1
  · rw [modelFDeriv_of_lt_one h1, abs_of_nonneg (tanh_nonneg_of_nonneg ht)]
    exact (tanh_lt_one t).le
  · have hge : 1 ≤ t := le_of_not_gt h1
    rw [modelFDeriv_of_one_le hge, abs_of_nonpos (by linarith [tanh_lt_one t]), neg_sub]
    linarith [tanh_nonneg_of_nonneg ht]

end ModelFSection

/-! ### 2. Oscillatory Series `G1`, `G2`, Periodicity, Continuity, and Lipschitz Bounds -/

section G1G2Section

/-- Oscillatory coefficient `G₁(t)` in the asymptotic expansion of `L(r)`. -/
@[expose] noncomputable def G1 (Fq : Type*) (t : ℝ) : ℝ :=
  1 / 2 - Real.log t / Real.log (Nat.card Fq) +
    ∑' l : ℤ, modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l)

/-- Oscillatory coefficient `G₂(t)` in the asymptotic expansion of `L'(r)`. -/
@[expose] noncomputable def G2 (Fq : Type*) (t : ℝ) : ℝ :=
  1 / 2 - Real.log t / Real.log (Nat.card Fq) +
    ∑' l : ℤ, modelFDeriv (t * (Nat.card Fq : ℝ) ^ l)

/-- Periodic coefficient `C₀(t) = G₂(t)` in the tail asymptotic. -/
@[expose] noncomputable def C0 (Fq : Type*) (t : ℝ) : ℝ := G2 Fq t

/-- Periodic coefficient `C₁(t) = G₂(t) - G₁(t)` in the tail asymptotic. -/
@[expose] noncomputable def C1 (Fq : Type*) (t : ℝ) : ℝ := G2 Fq t - G1 Fq t

/-- Fractional base-`q` power `q ^ {log_q r}` lying in `[1, q)` for `r > 0`. -/
@[expose] noncomputable def fracLogQ (Fq : Type*) (r : ℝ) : ℝ :=
  (Nat.card Fq : ℝ) ^ Int.fract (Real.log r / Real.log (Nat.card Fq))

/-- `1`-periodic extension of `G₁` in `log_q r`: `r ↦ G₁(q ^ {log_q r})`. -/
@[expose] noncomputable def G1Periodic (Fq : Type*) (r : ℝ) : ℝ := G1 Fq (fracLogQ Fq r)

/-- `1`-periodic extension of `G₂` in `log_q r`: `r ↦ G₂(q ^ {log_q r})`. -/
@[expose] noncomputable def G2Periodic (Fq : Type*) (r : ℝ) : ℝ := G2 Fq (fracLogQ Fq r)

theorem G1_def (Fq : Type*) (t : ℝ) :
    G1 Fq t = 1 / 2 - Real.log t / Real.log (Nat.card Fq) +
      ∑' l : ℤ, modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l) := rfl

theorem G2_def (Fq : Type*) (t : ℝ) :
    G2 Fq t = 1 / 2 - Real.log t / Real.log (Nat.card Fq) +
      ∑' l : ℤ, modelFDeriv (t * (Nat.card Fq : ℝ) ^ l) := rfl

theorem C0_def (Fq : Type*) (t : ℝ) : C0 Fq t = G2 Fq t := rfl

theorem C1_def (Fq : Type*) (t : ℝ) : C1 Fq t = G2 Fq t - G1 Fq t := rfl

theorem fracLogQ_def (Fq : Type*) (r : ℝ) :
    fracLogQ Fq r = (Nat.card Fq : ℝ) ^ Int.fract (Real.log r / Real.log (Nat.card Fq)) := rfl

variable {Fq : Type*} [Field Fq] [Finite Fq]

theorem two_le_card_fq_real : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card Fq)

private lemma card_fq_pos_real : (0 : ℝ) < (Nat.card Fq : ℝ) := by
  linarith [two_le_card_fq_real (Fq := Fq)]

private lemma log_card_fq_pos : 0 < Real.log (Nat.card Fq) :=
  Real.log_pos (by linarith [two_le_card_fq_real (Fq := Fq)])

theorem fracLogQ_mem_Ico (r : ℝ) :
    1 ≤ fracLogQ Fq r ∧ fracLogQ Fq r < (Nat.card Fq : ℝ) := by
  have hq1 : (1 : ℝ) < (Nat.card Fq : ℝ) := by linarith [two_le_card_fq_real (Fq := Fq)]
  rw [fracLogQ]
  refine ⟨Real.one_le_rpow hq1.le (Int.fract_nonneg _), ?_⟩
  simpa using Real.rpow_lt_rpow_of_exponent_lt hq1 (Int.fract_lt_one _)

theorem fracLogQ_q_mul {r : ℝ} (hr : 0 < r) :
    fracLogQ Fq ((Nat.card Fq : ℝ) * r) = fracLogQ Fq r := by
  have hq0 : (Nat.card Fq : ℝ) ≠ 0 := (card_fq_pos_real (Fq := Fq)).ne'
  have hlq0 : Real.log (Nat.card Fq) ≠ 0 := (log_card_fq_pos (Fq := Fq)).ne'
  rw [fracLogQ, fracLogQ, Real.log_mul hq0 hr.ne', add_div, div_self hlq0,
    show (1 : ℝ) + Real.log r / Real.log (Nat.card Fq) =
      Real.log r / Real.log (Nat.card Fq) + ((1 : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

theorem fracLogQ_eq_self {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) :
    fracLogQ Fq t = t := by
  have hq : (0 : ℝ) < (Nat.card Fq : ℝ) := card_fq_pos_real
  have hlq : 0 < Real.log (Nat.card Fq) := log_card_fq_pos
  have ht0 : 0 < t := by linarith
  have hdiv0 : 0 ≤ Real.log t / Real.log (Nat.card Fq) :=
    div_nonneg (Real.log_nonneg ht1) hlq.le
  have hdiv1 : Real.log t / Real.log (Nat.card Fq) < 1 :=
    (div_lt_one hlq).mpr (Real.log_lt_log ht0 htq)
  rw [fracLogQ, Int.fract_eq_self.mpr ⟨hdiv0, hdiv1⟩, Real.rpow_def_of_pos hq,
    mul_div_cancel₀ _ hlq.ne', Real.exp_log ht0]

theorem G1Periodic_q_mul {r : ℝ} (hr : 0 < r) :
    G1Periodic Fq ((Nat.card Fq : ℝ) * r) = G1Periodic Fq r := by
  rw [G1Periodic, G1Periodic, fracLogQ_q_mul hr]

theorem G2Periodic_q_mul {r : ℝ} (hr : 0 < r) :
    G2Periodic Fq ((Nat.card Fq : ℝ) * r) = G2Periodic Fq r := by
  rw [G2Periodic, G2Periodic, fracLogQ_q_mul hr]

theorem G1Periodic_eq_self {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) :
    G1Periodic Fq t = G1 Fq t := by rw [G1Periodic, fracLogQ_eq_self ht1 htq]

theorem G2Periodic_eq_self {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) :
    G2Periodic Fq t = G2 Fq t := by rw [G2Periodic, fracLogQ_eq_self ht1 htq]

theorem summable_norm_G1_series {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℤ => ‖modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l)‖) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · have hg : Summable (fun n : ℕ => t⁻¹ * (q⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqinv).mul_left t⁻¹
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
    have hu : 0 ≤ t * q ^ (n : ℤ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * q ^ (n : ℤ))]
    calc |modelF (t * q ^ (n : ℤ))| / (t * q ^ (n : ℤ))
        ≤ 1 / (t * q ^ (n : ℤ)) := by gcongr; exact abs_modelF_le_one hu
      _ = t⁻¹ * (q⁻¹) ^ n := by rw [zpow_natCast, inv_pow]; ring
  · have hg : Summable (fun n : ℕ => t * (q⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqinv).mul_left t
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
    have hu : 0 < t * q ^ (-(n : ℤ)) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu]
    by_cases h1 : t * q ^ (-(n : ℤ)) < 1
    · rw [modelF_of_lt_one h1, abs_of_nonneg (log_cosh_nonneg _)]
      calc Real.log (Real.cosh (t * q ^ (-(n : ℤ)))) / (t * q ^ (-(n : ℤ)))
          ≤ ((t * q ^ (-(n : ℤ))) ^ 2 / 2) / (t * q ^ (-(n : ℤ))) := by
            gcongr; exact log_cosh_le_half_sq _
        _ = (t / 2) * (q⁻¹) ^ n := by
            rw [zpow_neg, zpow_natCast, inv_pow]
            field_simp [ht.ne', pow_ne_zero n hq0.ne']
        _ ≤ t * (q⁻¹) ^ n := by gcongr; linarith
    · have hge : 1 ≤ t * q ^ (-(n : ℤ)) := le_of_not_gt h1
      calc |modelF (t * q ^ (-(n : ℤ)))| / (t * q ^ (-(n : ℤ)))
          ≤ 1 / (t * q ^ (-(n : ℤ))) := by gcongr; exact abs_modelF_le_one hu.le
        _ ≤ 1 := div_le_one_of_le₀ hge hu.le
        _ ≤ t * q ^ (-(n : ℤ)) := hge
        _ = t * (q⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]

theorem summable_G1_series {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℤ => modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l)) :=
  (summable_norm_G1_series ht).of_norm

theorem summable_norm_G2_series {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℤ => ‖modelFDeriv (t * (Nat.card Fq : ℝ) ^ l)‖) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · have hg : Summable (fun n : ℕ => (2 * t⁻¹) * (q⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqinv).mul_left (2 * t⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
    have hu : 0 < t * q ^ (n : ℤ) := by positivity
    rw [Real.norm_eq_abs]
    by_cases h1 : t * q ^ (n : ℤ) < 1
    · calc |modelFDeriv (t * q ^ (n : ℤ))| ≤ 1 := abs_modelFDeriv_le_one hu.le
        _ ≤ 1 / (t * q ^ (n : ℤ)) := (one_le_div hu).mpr h1.le
        _ ≤ 2 / (t * q ^ (n : ℤ)) := by gcongr; norm_num
        _ = (2 * t⁻¹) * (q⁻¹) ^ n := by rw [zpow_natCast, inv_pow]; ring
    · have hge : 1 ≤ t * q ^ (n : ℤ) := le_of_not_gt h1
      have hexp : Real.exp (-2 * (t * q ^ (n : ℤ))) ≤ 1 / (t * q ^ (n : ℤ)) := by
        have h : 1 + 2 * (t * q ^ (n : ℤ)) ≤ Real.exp (2 * (t * q ^ (n : ℤ))) := by
          linarith [Real.add_one_le_exp (2 * (t * q ^ (n : ℤ)))]
        rw [show -2 * (t * q ^ (n : ℤ)) = -(2 * (t * q ^ (n : ℤ))) by ring, Real.exp_neg]
        calc (Real.exp (2 * (t * q ^ (n : ℤ))))⁻¹ ≤ (1 + 2 * (t * q ^ (n : ℤ)))⁻¹ :=
              inv_anti₀ (by positivity) h
          _ ≤ (t * q ^ (n : ℤ))⁻¹ := inv_anti₀ hu (by linarith)
          _ = 1 / (t * q ^ (n : ℤ)) := (one_div _).symm
      calc |modelFDeriv (t * q ^ (n : ℤ))|
          ≤ 2 * Real.exp (-2 * (t * q ^ (n : ℤ))) := abs_modelFDeriv_le_two_exp hge
        _ ≤ 2 * (1 / (t * q ^ (n : ℤ))) := by gcongr
        _ = (2 * t⁻¹) * (q⁻¹) ^ n := by rw [zpow_natCast, inv_pow]; ring
  · have hg : Summable (fun n : ℕ => t * (q⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hqinv).mul_left t
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
    have hu : 0 < t * q ^ (-(n : ℤ)) := by positivity
    rw [Real.norm_eq_abs]
    by_cases h1 : t * q ^ (-(n : ℤ)) < 1
    · rw [modelFDeriv_of_lt_one h1, abs_of_nonneg (tanh_nonneg_of_nonneg hu.le)]
      calc Real.tanh (t * q ^ (-(n : ℤ))) ≤ t * q ^ (-(n : ℤ)) := tanh_le_self hu.le
        _ = t * (q⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
    · have hge : 1 ≤ t * q ^ (-(n : ℤ)) := le_of_not_gt h1
      calc |modelFDeriv (t * q ^ (-(n : ℤ)))| ≤ 1 := abs_modelFDeriv_le_one hu.le
        _ ≤ t * q ^ (-(n : ℤ)) := hge
        _ = t * (q⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]

theorem summable_G2_series {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℤ => modelFDeriv (t * (Nat.card Fq : ℝ) ^ l)) :=
  (summable_norm_G2_series ht).of_norm

theorem G1_q_mul {t : ℝ} (ht : 0 < t) :
    G1 Fq ((Nat.card Fq : ℝ) * t) = G1 Fq t - 1 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : q ≠ 0 := (card_fq_pos_real (Fq := Fq)).ne'
  have hlq0 : Real.log q ≠ 0 := (log_card_fq_pos (Fq := Fq)).ne'
  have htsum :
      (∑' l : ℤ, modelF ((q * t) * q ^ l) / ((q * t) * q ^ l)) =
        ∑' l : ℤ, modelF (t * q ^ l) / (t * q ^ l) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun l : ℤ => modelF (t * q ^ l) / (t * q ^ l))]
    refine tsum_congr fun l => ?_
    rw [Equiv.coe_addRight, show (q * t) * q ^ l = t * q ^ (l + 1) by
      rw [zpow_add_one₀ hq0]; ring]
  rw [G1_def, G1_def, Real.log_mul hq0 ht.ne', add_div, div_self hlq0, htsum]
  ring

theorem G2_q_mul {t : ℝ} (ht : 0 < t) :
    G2 Fq ((Nat.card Fq : ℝ) * t) = G2 Fq t - 1 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : q ≠ 0 := (card_fq_pos_real (Fq := Fq)).ne'
  have hlq0 : Real.log q ≠ 0 := (log_card_fq_pos (Fq := Fq)).ne'
  have htsum :
      (∑' l : ℤ, modelFDeriv ((q * t) * q ^ l)) =
        ∑' l : ℤ, modelFDeriv (t * q ^ l) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun l : ℤ => modelFDeriv (t * q ^ l))]
    refine tsum_congr fun l => ?_
    rw [Equiv.coe_addRight, show (q * t) * q ^ l = t * q ^ (l + 1) by
      rw [zpow_add_one₀ hq0]; ring]
  rw [G2_def, G2_def, Real.log_mul hq0 ht.ne', add_div, div_self hlq0, htsum]
  ring

theorem G1_sub_G2_q_mul {t : ℝ} (ht : 0 < t) :
    G1 Fq ((Nat.card Fq : ℝ) * t) - G2 Fq ((Nat.card Fq : ℝ) * t) = G1 Fq t - G2 Fq t := by
  rw [G1_q_mul ht, G2_q_mul ht]; ring

theorem G1_sub_G2_eq_tsum {t : ℝ} (ht : 0 < t) :
    G1 Fq t - G2 Fq t =
      ∑' l : ℤ, (Real.log (Real.cosh (t * (Nat.card Fq : ℝ) ^ l)) / (t * (Nat.card Fq : ℝ) ^ l) -
        Real.tanh (t * (Nat.card Fq : ℝ) ^ l)) := by
  rw [G1_def, G2_def]
  have h1 := summable_G1_series (Fq := Fq) ht
  have h2 := summable_G2_series (Fq := Fq) ht
  have hsub :
      (1 / 2 - Real.log t / Real.log (Nat.card Fq) +
          ∑' l : ℤ, modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l)) -
        (1 / 2 - Real.log t / Real.log (Nat.card Fq) +
          ∑' l : ℤ, modelFDeriv (t * (Nat.card Fq : ℝ) ^ l)) =
        (∑' l : ℤ, modelF (t * (Nat.card Fq : ℝ) ^ l) / (t * (Nat.card Fq : ℝ) ^ l)) -
          (∑' l : ℤ, modelFDeriv (t * (Nat.card Fq : ℝ) ^ l)) := by ring
  rw [hsub, ← h1.tsum_sub h2]
  refine tsum_congr fun l => ?_
  have hu : t * (Nat.card Fq : ℝ) ^ l ≠ 0 := by
    have : 0 < (Nat.card Fq : ℝ) := card_fq_pos_real
    positivity
  by_cases hlt : t * (Nat.card Fq : ℝ) ^ l < 1
  · rw [modelF_of_lt_one hlt, modelFDeriv_of_lt_one hlt]
  · have hge : 1 ≤ t * (Nat.card Fq : ℝ) ^ l := le_of_not_gt hlt
    rw [modelF_of_one_le hge, modelFDeriv_of_one_le hge, sub_div, div_self hu]
    ring

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    (∑' l : ℤ, f l) = f 0 + (∑' m : ℕ, f (m + 1 : ℕ)) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  have h01 := summable_int_iff_summable_nat_and_neg.mp hf
  have hnat : Summable (fun n : ℕ => f n) := h01.1
  have hm : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    ((summable_nat_add_iff 1).mpr h01.2).congr fun n => rfl
  have hz := tsum_of_nat_of_neg_add_one hnat hm
  have hsplit : (∑' n : ℕ, f n) = f 0 + ∑' m : ℕ, f (m + 1 : ℕ) := by
    rw [← hnat.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp only [Nat.cast_zero]
  have hneg_eq : (∑' n : ℕ, f (-(↑n + 1))) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) :=
    tsum_congr fun n => by congr 1
  rw [hz, hsplit, hneg_eq]

private noncomputable def G1Smooth (Fq : Type*) (t : ℝ) : ℝ :=
  -1 / 2 - Real.log t / Real.log (Nat.card Fq) + Real.log (Real.cosh t) / t +
    (∑' m : ℕ, (Real.log (Real.cosh (t * (Nat.card Fq : ℝ) ^ (m + 1))) /
        (t * (Nat.card Fq : ℝ) ^ (m + 1)) - 1)) +
    ∑' m : ℕ, Real.log (Real.cosh (t / (Nat.card Fq : ℝ) ^ (m + 1))) /
      (t / (Nat.card Fq : ℝ) ^ (m + 1))

private noncomputable def G2Smooth (Fq : Type*) (t : ℝ) : ℝ :=
  -1 / 2 - Real.log t / Real.log (Nat.card Fq) + Real.tanh t +
    (∑' m : ℕ, (Real.tanh (t * (Nat.card Fq : ℝ) ^ (m + 1)) - 1)) +
    ∑' m : ℕ, Real.tanh (t / (Nat.card Fq : ℝ) ^ (m + 1))

private lemma summable_G1Smooth_pos {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ =>
      Real.log (Real.cosh (t * (Nat.card Fq : ℝ) ^ (m + 1))) /
        (t * (Nat.card Fq : ℝ) ^ (m + 1)) - 1) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdom : Summable (fun m : ℕ => (Real.log 2 / (t * q)) * (q⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have hu : 0 < t * q ^ (m + 1) := by positivity
  have heq : Real.log (Real.cosh (t * q ^ (m + 1))) / (t * q ^ (m + 1)) - 1 =
      (-Real.log 2 + Real.log (1 + Real.exp (-2 * (t * q ^ (m + 1))))) /
        (t * q ^ (m + 1)) := by
    have hcosh : Real.cosh (t * q ^ (m + 1)) =
        Real.exp (t * q ^ (m + 1)) * ((1 + Real.exp (-2 * (t * q ^ (m + 1)))) / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1))) =
          Real.exp (t * q ^ (m + 1)) * (1 + Real.exp (-2 * (t * q ^ (m + 1)))) := by
        rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
      rw [h1]; ring
    rw [hcosh, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_div (by positivity : 1 + Real.exp (-2 * (t * q ^ (m + 1))) ≠ 0) two_ne_zero,
      Real.log_exp]
    field_simp [hu.ne']; ring
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hu]
  have hnum_le : |-Real.log 2 + Real.log (1 + Real.exp (-2 * (t * q ^ (m + 1))))| ≤
      Real.log 2 := by
    have hexp_pos : 0 < Real.exp (-2 * (t * q ^ (m + 1))) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * (t * q ^ (m + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hlo : 0 ≤ Real.log (1 + Real.exp (-2 * (t * q ^ (m + 1)))) :=
      Real.log_nonneg (by linarith)
    have hhi : Real.log (1 + Real.exp (-2 * (t * q ^ (m + 1)))) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  calc |-Real.log 2 + Real.log (1 + Real.exp (-2 * (t * q ^ (m + 1))))| / (t * q ^ (m + 1))
      ≤ Real.log 2 / (t * q ^ (m + 1)) := by gcongr
    _ = (Real.log 2 / (t * q)) * (q⁻¹) ^ m := by rw [pow_succ', inv_pow]; ring

private lemma summable_G1Smooth_neg {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ =>
      Real.log (Real.cosh (t / (Nat.card Fq : ℝ) ^ (m + 1))) /
        (t / (Nat.card Fq : ℝ) ^ (m + 1))) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdom : Summable (fun m : ℕ => (t / (2 * q)) * (q⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have hu : 0 < t / q ^ (m + 1) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu, abs_of_nonneg (log_cosh_nonneg _)]
  calc Real.log (Real.cosh (t / q ^ (m + 1))) / (t / q ^ (m + 1))
      ≤ ((t / q ^ (m + 1)) ^ 2 / 2) / (t / q ^ (m + 1)) := by
        gcongr; exact log_cosh_le_half_sq _
    _ = (t / q ^ (m + 1)) / 2 := by field_simp [hu.ne']
    _ = (t / (2 * q)) * (q⁻¹) ^ m := by rw [pow_succ', inv_pow]; ring

private lemma G1Smooth_eq_G1_of_mem_Ico {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) :
    G1Smooth Fq t = G1 Fq t := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have ht0 : 0 < t := by linarith
  have hs := tsum_int_split_zero (summable_G1_series (Fq := Fq) ht0)
  rw [G1_def, hs]
  have h0 : modelF (t * q ^ (0 : ℤ)) / (t * q ^ (0 : ℤ)) = Real.log (Real.cosh t) / t - 1 := by
    rw [zpow_zero, mul_one, modelF_of_one_le ht1, sub_div, div_self ht0.ne']
  have hpos : ∀ m : ℕ, modelF (t * q ^ ((m + 1 : ℕ) : ℤ)) / (t * q ^ ((m + 1 : ℕ) : ℤ)) =
      Real.log (Real.cosh (t * q ^ (m + 1))) / (t * q ^ (m + 1)) - 1 := fun m => by
    have hq1 : 1 ≤ q ^ (m + 1) := one_le_pow₀ (by linarith [two_le_card_fq_real (Fq := Fq)])
    have hge : 1 ≤ t * q ^ ((m + 1 : ℕ) : ℤ) := by rw [zpow_natCast]; nlinarith
    rw [modelF_of_one_le hge, zpow_natCast, sub_div, div_self (by positivity)]
  have hneg : ∀ m : ℕ,
      modelF (t * q ^ (-((m + 1 : ℕ) : ℤ))) / (t * q ^ (-((m + 1 : ℕ) : ℤ))) =
        Real.log (Real.cosh (t / q ^ (m + 1))) / (t / q ^ (m + 1)) := fun m => by
    have hqm : q ≤ q ^ (m + 1) :=
      le_self_pow₀ (by linarith [two_le_card_fq_real (Fq := Fq)]) (Nat.succ_ne_zero m)
    have hlt : t * q ^ (-((m + 1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    rw [modelF_of_lt_one hlt, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hpos_sum : (∑' m : ℕ, modelF (t * q ^ ((m + 1 : ℕ) : ℤ)) / (t * q ^ ((m + 1 : ℕ) : ℤ))) =
      ∑' m : ℕ, (Real.log (Real.cosh (t * q ^ (m + 1))) / (t * q ^ (m + 1)) - 1) :=
    tsum_congr hpos
  have hneg_sum : (∑' m : ℕ, modelF (t * q ^ (-((m + 1 : ℕ) : ℤ))) /
      (t * q ^ (-((m + 1 : ℕ) : ℤ)))) =
      ∑' m : ℕ, Real.log (Real.cosh (t / q ^ (m + 1))) / (t / q ^ (m + 1)) :=
    tsum_congr hneg
  change G1Smooth Fq t = _
  rw [G1Smooth]
  dsimp only [q] at h0 hpos_sum hneg_sum
  rw [h0, hpos_sum, hneg_sum]
  ring

private lemma G1Smooth_at_card_fq :
    G1Smooth Fq (Nat.card Fq : ℝ) = G1 Fq 1 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : q ≠ 0 := (card_fq_pos_real (Fq := Fq)).ne'
  have hq1 : (1 : ℝ) < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hlq0 : Real.log q ≠ 0 := (log_card_fq_pos (Fq := Fq)).ne'
  have hs := tsum_int_split_zero (summable_G1_series (Fq := Fq) zero_lt_one)
  rw [G1_def, Real.log_one, zero_div, sub_zero, hs]
  have hs1pos : Summable (fun m : ℕ =>
      Real.log (Real.cosh (q ^ (m + 1))) / q ^ (m + 1) - 1) := by
    have h01 := (summable_int_iff_summable_nat_and_neg.mp
      (summable_G1_series (Fq := Fq) zero_lt_one)).1
    refine ((summable_nat_add_iff 1).mpr h01).congr fun m => ?_
    have hge : 1 ≤ q ^ (m + 1) := one_le_pow₀ hq1.le
    dsimp only [q] at hge ⊢
    rw [one_mul, zpow_natCast, modelF_of_one_le hge, sub_div, div_self (by positivity)]
  have hpos_eq :
      (∑' m : ℕ, modelF ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ)) / ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ))) =
        (Real.log (Real.cosh q) / q - 1) +
          ∑' m : ℕ, (Real.log (Real.cosh (q * q ^ (m + 1))) / (q * q ^ (m + 1)) - 1) := by
    have heq1 :
        (fun m : ℕ => modelF ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ)) /
            ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ))) =
          fun m : ℕ => Real.log (Real.cosh (q ^ (m + 1))) / q ^ (m + 1) - 1 := by
      ext m
      have hge : 1 ≤ q ^ (m + 1) := one_le_pow₀ hq1.le
      rw [one_mul, zpow_natCast, modelF_of_one_le hge, sub_div, div_self (by positivity)]
    rw [heq1, ← hs1pos.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_one]
    congr 1; refine tsum_congr fun m => ?_; rw [show q * q ^ (m + 1) = q ^ (m + 1 + 1) by ring]
  have hs1neg : Summable (fun m : ℕ =>
      Real.log (Real.cosh (q / q ^ (m + 1))) / (q / q ^ (m + 1))) :=
    summable_G1Smooth_neg (Fq := Fq) (card_fq_pos_real (Fq := Fq))
  have hneg_eq :
      (∑' m : ℕ, Real.log (Real.cosh (q / q ^ (m + 1))) / (q / q ^ (m + 1))) =
        Real.log (Real.cosh 1) +
          ∑' m : ℕ, modelF ((1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ))) /
            ((1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ))) := by
    rw [← hs1neg.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_one, div_self hq0, div_one]
    congr 1; refine tsum_congr fun m => ?_
    have hlt : (1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ)) < 1 := by
      rw [one_mul, zpow_neg, zpow_natCast, inv_lt_one_iff₀]
      exact Or.inr (one_lt_pow₀ hq1 (Nat.succ_ne_zero m))
    have heq : q / q ^ (m + 1 + 1) = (1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [one_mul, zpow_neg, zpow_natCast, pow_succ']; field_simp [hq0]
    rw [heq, modelF_of_lt_one hlt]
  have h0 : modelF ((1 : ℝ) * q ^ (0 : ℤ)) / ((1 : ℝ) * q ^ (0 : ℤ)) =
      Real.log (Real.cosh 1) - 1 := by
    rw [zpow_zero, mul_one, modelF_of_one_le le_rfl, div_one]
  rw [G1Smooth]
  dsimp only [q] at hlq0 h0 hpos_eq hneg_eq
  rw [div_self hlq0, h0, hpos_eq, hneg_eq]; ring

private lemma summable_G2Smooth_pos {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => Real.tanh (t * (Nat.card Fq : ℝ) ^ (m + 1)) - 1) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdom : Summable (fun m : ℕ => (2 / (t * q)) * (q⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have hu : 0 < t * q ^ (m + 1) := by positivity
  have heq : Real.tanh (t * q ^ (m + 1)) - 1 =
      -(2 * Real.exp (-2 * (t * q ^ (m + 1)))) / (1 + Real.exp (-2 * (t * q ^ (m + 1)))) := by
    rw [Real.tanh_eq]
    have h1 : Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1))) ≠ 0 := by positivity
    have h2 : 1 + Real.exp (-2 * (t * q ^ (m + 1))) ≠ 0 := by positivity
    have hm : Real.exp (t * q ^ (m + 1)) * Real.exp (-2 * (t * q ^ (m + 1))) =
        Real.exp (-(t * q ^ (m + 1))) := by rw [← Real.exp_add]; ring_nf
    have hm' : Real.exp (-2 * (t * q ^ (m + 1))) * Real.exp (t * q ^ (m + 1)) =
        Real.exp (-(t * q ^ (m + 1))) := by rw [mul_comm, hm]
    have hnum : (Real.exp (t * q ^ (m + 1)) - Real.exp (-(t * q ^ (m + 1))) -
        (Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1))))) *
        (1 + Real.exp (-2 * (t * q ^ (m + 1)))) =
        -(2 * Real.exp (-2 * (t * q ^ (m + 1)))) *
          (Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1)))) := by
      calc (Real.exp (t * q ^ (m + 1)) - Real.exp (-(t * q ^ (m + 1))) -
              (Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1))))) *
              (1 + Real.exp (-2 * (t * q ^ (m + 1))))
          = -2 * Real.exp (-(t * q ^ (m + 1))) -
              2 * (Real.exp (-(t * q ^ (m + 1))) * Real.exp (-2 * (t * q ^ (m + 1)))) := by ring
        _ = -(2 * (Real.exp (-2 * (t * q ^ (m + 1))) * Real.exp (t * q ^ (m + 1)))) -
              2 * (Real.exp (-(t * q ^ (m + 1))) * Real.exp (-2 * (t * q ^ (m + 1)))) := by
            rw [hm']; ring
        _ = -(2 * Real.exp (-2 * (t * q ^ (m + 1)))) *
              (Real.exp (t * q ^ (m + 1)) + Real.exp (-(t * q ^ (m + 1)))) := by ring
    have hsub1 : ∀ a b : ℝ, b ≠ 0 → a / b - 1 = (a - b) / b := fun a b hb => by field_simp [hb]
    rw [hsub1 _ _ h1, div_eq_div_iff h1 h2]; exact hnum
  rw [heq, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-2 * (t * q ^ (m + 1)))),
    abs_of_pos (by positivity : 0 < 1 + Real.exp (-2 * (t * q ^ (m + 1))))]
  have hexp : Real.exp (-2 * (t * q ^ (m + 1))) ≤ 1 / (t * q ^ (m + 1)) := by
    have h : 1 + 2 * (t * q ^ (m + 1)) ≤ Real.exp (2 * (t * q ^ (m + 1))) := by
      linarith [Real.add_one_le_exp (2 * (t * q ^ (m + 1)))]
    rw [show -2 * (t * q ^ (m + 1)) = -(2 * (t * q ^ (m + 1))) by ring, Real.exp_neg]
    calc (Real.exp (2 * (t * q ^ (m + 1))))⁻¹ ≤ (1 + 2 * (t * q ^ (m + 1)))⁻¹ :=
          inv_anti₀ (by positivity) h
      _ ≤ (t * q ^ (m + 1))⁻¹ := inv_anti₀ hu (by linarith)
      _ = 1 / (t * q ^ (m + 1)) := (one_div _).symm
  calc 2 * Real.exp (-2 * (t * q ^ (m + 1))) / (1 + Real.exp (-2 * (t * q ^ (m + 1))))
      ≤ 2 * Real.exp (-2 * (t * q ^ (m + 1))) :=
        div_le_self (by positivity) (by linarith [Real.exp_pos (-2 * (t * q ^ (m + 1)))])
    _ ≤ 2 * (1 / (t * q ^ (m + 1))) := by gcongr
    _ = (2 / (t * q)) * (q⁻¹) ^ m := by rw [pow_succ', inv_pow]; ring

private lemma summable_G2Smooth_neg {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => Real.tanh (t / (Nat.card Fq : ℝ) ^ (m + 1))) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdom : Summable (fun m : ℕ => (t / q) * (q⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have hu : 0 < t / q ^ (m + 1) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (tanh_nonneg_of_nonneg hu.le)]
  calc Real.tanh (t / q ^ (m + 1)) ≤ t / q ^ (m + 1) := tanh_le_self hu.le
    _ = (t / q) * (q⁻¹) ^ m := by rw [pow_succ', inv_pow]; ring

private lemma G2Smooth_eq_G2_of_mem_Ico {t : ℝ} (ht1 : 1 ≤ t) (htq : t < (Nat.card Fq : ℝ)) :
    G2Smooth Fq t = G2 Fq t := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : 0 < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have ht0 : 0 < t := by linarith
  have hs := tsum_int_split_zero (summable_G2_series (Fq := Fq) ht0)
  rw [G2_def, hs]
  have h0 : modelFDeriv (t * q ^ (0 : ℤ)) = Real.tanh t - 1 := by
    rw [zpow_zero, mul_one, modelFDeriv_of_one_le ht1]
  have hpos : ∀ m : ℕ, modelFDeriv (t * q ^ ((m + 1 : ℕ) : ℤ)) =
      Real.tanh (t * q ^ (m + 1)) - 1 := fun m => by
    have hq1 : 1 ≤ q ^ (m + 1) := one_le_pow₀ (by linarith [two_le_card_fq_real (Fq := Fq)])
    have hge : 1 ≤ t * q ^ ((m + 1 : ℕ) : ℤ) := by rw [zpow_natCast]; nlinarith
    rw [modelFDeriv_of_one_le hge, zpow_natCast]
  have hneg : ∀ m : ℕ, modelFDeriv (t * q ^ (-((m + 1 : ℕ) : ℤ))) =
      Real.tanh (t / q ^ (m + 1)) := fun m => by
    have hqm : q ≤ q ^ (m + 1) :=
      le_self_pow₀ (by linarith [two_le_card_fq_real (Fq := Fq)]) (Nat.succ_ne_zero m)
    have hlt : t * q ^ (-((m + 1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    rw [modelFDeriv_of_lt_one hlt, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hpos_sum : (∑' m : ℕ, modelFDeriv (t * q ^ ((m + 1 : ℕ) : ℤ))) =
      ∑' m : ℕ, (Real.tanh (t * q ^ (m + 1)) - 1) := tsum_congr hpos
  have hneg_sum : (∑' m : ℕ, modelFDeriv (t * q ^ (-((m + 1 : ℕ) : ℤ)))) =
      ∑' m : ℕ, Real.tanh (t / q ^ (m + 1)) := tsum_congr hneg
  change G2Smooth Fq t = _
  rw [G2Smooth]
  dsimp only [q] at h0 hpos_sum hneg_sum
  rw [h0, hpos_sum, hneg_sum]; ring

private lemma G2Smooth_at_card_fq :
    G2Smooth Fq (Nat.card Fq : ℝ) = G2 Fq 1 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq0 : q ≠ 0 := (card_fq_pos_real (Fq := Fq)).ne'
  have hq1 : (1 : ℝ) < q := by linarith [two_le_card_fq_real (Fq := Fq)]
  have hlq0 : Real.log q ≠ 0 := (log_card_fq_pos (Fq := Fq)).ne'
  have hs := tsum_int_split_zero (summable_G2_series (Fq := Fq) zero_lt_one)
  rw [G2_def, Real.log_one, zero_div, sub_zero, hs]
  have hs1pos : Summable (fun m : ℕ => Real.tanh (q ^ (m + 1)) - 1) := by
    have h01 := (summable_int_iff_summable_nat_and_neg.mp
      (summable_G2_series (Fq := Fq) zero_lt_one)).1
    refine ((summable_nat_add_iff 1).mpr h01).congr fun m => ?_
    have hge : 1 ≤ q ^ (m + 1) := one_le_pow₀ hq1.le
    dsimp only [q] at hge ⊢
    rw [one_mul, zpow_natCast, modelFDeriv_of_one_le hge]
  have hpos_eq :
      (∑' m : ℕ, modelFDeriv ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ))) =
        (Real.tanh q - 1) + ∑' m : ℕ, (Real.tanh (q * q ^ (m + 1)) - 1) := by
    have heq1 :
        (fun m : ℕ => modelFDeriv ((1 : ℝ) * q ^ ((m + 1 : ℕ) : ℤ))) =
          fun m : ℕ => Real.tanh (q ^ (m + 1)) - 1 := by
      ext m
      have hge : 1 ≤ q ^ (m + 1) := one_le_pow₀ hq1.le
      rw [one_mul, zpow_natCast, modelFDeriv_of_one_le hge]
    rw [heq1, ← hs1pos.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_one]
    congr 1; refine tsum_congr fun m => ?_; rw [show q * q ^ (m + 1) = q ^ (m + 1 + 1) by ring]
  have hs1neg : Summable (fun m : ℕ => Real.tanh (q / q ^ (m + 1))) :=
    summable_G2Smooth_neg (Fq := Fq) (card_fq_pos_real (Fq := Fq))
  have hneg_eq :
      (∑' m : ℕ, Real.tanh (q / q ^ (m + 1))) =
        Real.tanh 1 + ∑' m : ℕ, modelFDeriv ((1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ))) := by
    rw [← hs1neg.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_one, div_self hq0]
    congr 1; refine tsum_congr fun m => ?_
    have hlt : (1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ)) < 1 := by
      rw [one_mul, zpow_neg, zpow_natCast, inv_lt_one_iff₀]
      exact Or.inr (one_lt_pow₀ hq1 (Nat.succ_ne_zero m))
    have heq : q / q ^ (m + 1 + 1) = (1 : ℝ) * q ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [one_mul, zpow_neg, zpow_natCast, pow_succ']; field_simp [hq0]
    rw [heq, modelFDeriv_of_lt_one hlt]
  have h0 : modelFDeriv ((1 : ℝ) * q ^ (0 : ℤ)) = Real.tanh 1 - 1 := by
    rw [zpow_zero, mul_one, modelFDeriv_of_one_le le_rfl]
  rw [G2Smooth]
  dsimp only [q] at hlq0 h0 hpos_eq hneg_eq
  rw [div_self hlq0, h0, hpos_eq, hneg_eq]; ring

private lemma abs_add_four (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma hasDerivAt_G1Smooth_of_mem_Ioo {t : ℝ} (ht0 : 1 / 2 < t)
    (ht1 : t < (Nat.card Fq : ℝ) + 1) :
    ∃ d : ℝ, HasDerivAt (G1Smooth Fq) d t ∧ |d| ≤ 2 / Real.log (Nat.card Fq) + 12 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have htpos : 0 < t := by linarith
  have hg1 : ∀ u : ℝ, u ≠ 0 →
      HasDerivAt (fun x => Real.log (Real.cosh x) / x)
        ((u * Real.tanh u - Real.log (Real.cosh u)) / u ^ 2) u := fun u hu => by
    have hc : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh u) u := by
      have h := (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at h
    exact (hc.fun_div (hasDerivAt_id u) hu).congr_deriv (by simp; ring)
  have hg1_bd : ∀ u : ℝ, 0 < u →
      |(u * Real.tanh u - Real.log (Real.cosh u)) / u ^ 2| ≤ min 2 (2 / u ^ 2) := fun u hu => by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hu)]
    have hnonneg : 0 ≤ u * Real.tanh u - Real.log (Real.cosh u) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun v => v * Real.tanh v - Real.log (Real.cosh v))
          (x / Real.cosh x ^ 2) x := fun x => by
        have hc : HasDerivAt (fun v => Real.log (Real.cosh v)) (Real.tanh x) x := by
          have h := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
          rwa [← Real.tanh_eq_sinh_div_cosh] at h
        exact (((hasDerivAt_id x).fun_mul (hasDerivAt_tanh x)).fun_sub hc).congr_deriv
          (by simp only [id_eq]; ring)
      have h0 : (0 : ℝ) * Real.tanh 0 - Real.log (Real.cosh 0) = 0 := by norm_num
      have hcont : Continuous (fun v => v * Real.tanh v - Real.log (Real.cosh v)) :=
        (continuous_id.mul continuous_tanh).sub ((Real.continuous_cosh).log
          (fun v => (Real.cosh_pos v).ne'))
      have hmono : MonotoneOn (fun v => v * Real.tanh v - Real.log (Real.cosh v)) (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) fun x hx =>
            div_nonneg (interior_subset hx) (sq_nonneg _)
      exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu.le hu.le
    rw [abs_of_nonneg hnonneg]
    refine le_min ?_ ?_
    · have hle : u * Real.tanh u - Real.log (Real.cosh u) ≤ u ^ 2 := by
        calc u * Real.tanh u - Real.log (Real.cosh u)
            ≤ u * u - 0 := sub_le_sub (mul_le_mul_of_nonneg_left (tanh_le_self hu.le) hu.le)
              (log_cosh_nonneg u)
          _ = u ^ 2 := by ring
      exact (div_le_one (sq_pos_of_pos hu)).mpr (by linarith [sq_nonneg u]) |>.trans (by norm_num)
    · have hle : u * Real.tanh u - Real.log (Real.cosh u) ≤ Real.log 2 := by
        have htanh : Real.tanh u ≤ 1 := (tanh_lt_one u).le
        have hcosh : u - Real.log 2 ≤ Real.log (Real.cosh u) := by
          rw [Real.cosh_eq]
          have h1 : Real.exp u / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
            linarith [Real.exp_pos (-u)]
          calc u - Real.log 2 = Real.log (Real.exp u / 2) := by
                rw [Real.log_div (Real.exp_pos u).ne' two_ne_zero, Real.log_exp]
            _ ≤ Real.log ((Real.exp u + Real.exp (-u)) / 2) := Real.log_le_log (by positivity) h1
        nlinarith
      have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      exact div_le_div_of_nonneg_right (hle.trans hlog2) (sq_nonneg u)
  let upos : ℕ → ℝ := fun m => (8 / q) * (q⁻¹) ^ m
  have hupos : HasSum upos ((8 / q) * (1 - q⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have hderiv_pos : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      HasDerivAt (fun x => Real.log (Real.cosh (x * q ^ (m + 1))) / (x * q ^ (m + 1)) - 1)
        (q ^ (m + 1) * ((y * q ^ (m + 1) * Real.tanh (y * q ^ (m + 1)) -
          Real.log (Real.cosh (y * q ^ (m + 1)))) / (y * q ^ (m + 1)) ^ 2)) y := by
    intro m y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hlin : HasDerivAt (fun x : ℝ => x * q ^ (m + 1)) (1 * q ^ (m + 1)) y :=
      (hasDerivAt_id y).mul_const (q ^ (m + 1))
    have hcomp := (hg1 (y * q ^ (m + 1)) (by positivity)).comp y hlin
    exact (hcomp.sub_const 1).congr_deriv (by ring)
  have hbd_pos : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      ‖q ^ (m + 1) * ((y * q ^ (m + 1) * Real.tanh (y * q ^ (m + 1)) -
        Real.log (Real.cosh (y * q ^ (m + 1)))) / (y * q ^ (m + 1)) ^ 2)‖ ≤ upos m := by
    intro m y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := (hg1_bd (y * q ^ (m + 1)) (by positivity)).trans (min_le_right _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < q ^ (m + 1))]
    have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
    have h2y : 2 / y ^ 2 ≤ 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hmul : q ^ (m + 1) * (2 / (y * q ^ (m + 1)) ^ 2) = (2 / y ^ 2) / q ^ (m + 1) := by
      field_simp [hy0.ne', hq0.ne']
    have hdiv_up : (2 / y ^ 2) / q ^ (m + 1) ≤ upos m := by
      calc (2 / y ^ 2) / q ^ (m + 1) ≤ 8 / q ^ (m + 1) := by gcongr
        _ = upos m := by dsimp only [upos]; rw [pow_succ', inv_pow]; ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hmul.symm ▸ hdiv_up)
  have hd_sum_pos := hasDerivAt_tsum_of_isPreconnected hupos.summable isOpen_Ioo isPreconnected_Ioo
    hderiv_pos hbd_pos (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Ioo (1 / 2) (q + 1))
    (summable_G1Smooth_pos (Fq := Fq) zero_lt_one) ⟨ht0, ht1⟩
  let uneg : ℕ → ℝ := fun m => 2 * q⁻¹ * (q⁻¹) ^ m
  have huneg : HasSum uneg (2 * q⁻¹ * (1 - q⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have hderiv_neg : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      HasDerivAt (fun x => Real.log (Real.cosh (x / q ^ (m + 1))) / (x / q ^ (m + 1)))
        ((q ^ (m + 1))⁻¹ * ((y / q ^ (m + 1) * Real.tanh (y / q ^ (m + 1)) -
          Real.log (Real.cosh (y / q ^ (m + 1)))) / (y / q ^ (m + 1)) ^ 2)) y := by
    intro m y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hlin : HasDerivAt (fun x : ℝ => x / q ^ (m + 1)) (1 / q ^ (m + 1)) y :=
      (hasDerivAt_id y).div_const (q ^ (m + 1))
    have hcomp := (hg1 (y / q ^ (m + 1)) (by positivity)).comp y hlin
    exact hcomp.congr_deriv (by ring)
  have hbd_neg : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      ‖(q ^ (m + 1))⁻¹ * ((y / q ^ (m + 1) * Real.tanh (y / q ^ (m + 1)) -
        Real.log (Real.cosh (y / q ^ (m + 1)))) / (y / q ^ (m + 1)) ^ 2)‖ ≤ uneg m := by
    intro m y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := (hg1_bd (y / q ^ (m + 1)) (by positivity)).trans (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (q ^ (m + 1))⁻¹)]
    calc (q ^ (m + 1))⁻¹ * |(y / q ^ (m + 1) * Real.tanh (y / q ^ (m + 1)) -
          Real.log (Real.cosh (y / q ^ (m + 1)))) / (y / q ^ (m + 1)) ^ 2|
        ≤ (q ^ (m + 1))⁻¹ * 2 := by gcongr
      _ = uneg m := by dsimp only [uneg]; rw [pow_succ', inv_pow]; ring
  have hd_sum_neg := hasDerivAt_tsum_of_isPreconnected huneg.summable isOpen_Ioo isPreconnected_Ioo
    hderiv_neg hbd_neg (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Ioo (1 / 2) (q + 1))
    (summable_G1Smooth_neg (Fq := Fq) zero_lt_one) ⟨ht0, ht1⟩
  have hmain : HasDerivAt (fun x => -1 / 2 - Real.log x / Real.log q + Real.log (Real.cosh x) / x)
      (-(t⁻¹ / Real.log q) + (t * Real.tanh t - Real.log (Real.cosh t)) / t ^ 2) t := by
    have hl := (Real.hasDerivAt_log htpos.ne').div_const (Real.log q)
    exact (((hasDerivAt_const t (-1 / 2 : ℝ)).fun_sub hl).fun_add
      (hg1 t htpos.ne')).congr_deriv (by ring)
  refine ⟨_, (hmain.fun_add hd_sum_pos).fun_add hd_sum_neg, ?_⟩
  have h1 : |-(t⁻¹ / Real.log q)| ≤ 2 / Real.log q := by
    rw [abs_neg, abs_div, abs_of_pos (inv_pos.mpr htpos), abs_of_pos (log_card_fq_pos (Fq := Fq))]
    have htinv : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ htpos (by norm_num)]; linarith
    gcongr
  have h2 : |(t * Real.tanh t - Real.log (Real.cosh t)) / t ^ 2| ≤ 2 :=
    (hg1_bd t htpos).trans (min_le_left _ _)
  have h3 : |∑' m : ℕ, q ^ (m + 1) * ((t * q ^ (m + 1) * Real.tanh (t * q ^ (m + 1)) -
      Real.log (Real.cosh (t * q ^ (m + 1)))) / (t * q ^ (m + 1)) ^ 2)| ≤ 8 := by
    have hs_norm : Summable (fun m : ℕ => ‖q ^ (m + 1) * ((t * q ^ (m + 1) *
        Real.tanh (t * q ^ (m + 1)) - Real.log (Real.cosh (t * q ^ (m + 1)))) /
        (t * q ^ (m + 1)) ^ 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => hbd_pos m t ⟨ht0, ht1⟩) hupos.summable
    calc |∑' m : ℕ, _| ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' m : ℕ, upos m := hs_norm.tsum_le_tsum (fun m => hbd_pos m t ⟨ht0, ht1⟩) hupos.summable
      _ = (8 / q) * (1 - q⁻¹)⁻¹ := hupos.tsum_eq
      _ = 8 / (q - 1) := by field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
      _ ≤ 8 := div_le_self (by norm_num) (by linarith)
  have h4 : |∑' m : ℕ, (q ^ (m + 1))⁻¹ * ((t / q ^ (m + 1) * Real.tanh (t / q ^ (m + 1)) -
      Real.log (Real.cosh (t / q ^ (m + 1)))) / (t / q ^ (m + 1)) ^ 2)| ≤ 2 := by
    have hs_norm : Summable (fun m : ℕ => ‖(q ^ (m + 1))⁻¹ * ((t / q ^ (m + 1) *
        Real.tanh (t / q ^ (m + 1)) - Real.log (Real.cosh (t / q ^ (m + 1)))) /
        (t / q ^ (m + 1)) ^ 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => hbd_neg m t ⟨ht0, ht1⟩) huneg.summable
    calc |∑' m : ℕ, _| ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' m : ℕ, uneg m := hs_norm.tsum_le_tsum (fun m => hbd_neg m t ⟨ht0, ht1⟩) huneg.summable
      _ = 2 * q⁻¹ * (1 - q⁻¹)⁻¹ := huneg.tsum_eq
      _ = 2 / (q - 1) := by field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
      _ ≤ 2 := div_le_self (by norm_num) (by linarith)
  have htri := abs_add_four (-(t⁻¹ / Real.log q))
    ((t * Real.tanh t - Real.log (Real.cosh t)) / t ^ 2)
    (∑' m : ℕ, q ^ (m + 1) * ((t * q ^ (m + 1) * Real.tanh (t * q ^ (m + 1)) -
      Real.log (Real.cosh (t * q ^ (m + 1)))) / (t * q ^ (m + 1)) ^ 2))
    (∑' m : ℕ, (q ^ (m + 1))⁻¹ * ((t / q ^ (m + 1) * Real.tanh (t / q ^ (m + 1)) -
      Real.log (Real.cosh (t / q ^ (m + 1)))) / (t / q ^ (m + 1)) ^ 2))
  linarith

private lemma hasDerivAt_G2Smooth_of_mem_Ioo {t : ℝ} (ht0 : 1 / 2 < t)
    (ht1 : t < (Nat.card Fq : ℝ) + 1) :
    ∃ d : ℝ, HasDerivAt (G2Smooth Fq) d t ∧ |d| ≤ 2 / Real.log (Nat.card Fq) + 6 := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq0 : 0 < q := by linarith
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have htpos : 0 < t := by linarith
  have hsech_bd : ∀ u : ℝ, 0 < u → |(Real.cosh u ^ 2)⁻¹| ≤ min 1 (u ^ 2)⁻¹ := fun u hu => by
    rw [abs_of_pos (by positivity)]
    have hc1 : 1 ≤ Real.cosh u ^ 2 := one_le_pow₀ (Real.one_le_cosh u)
    have hcu : u ≤ Real.cosh u := by
      have hsq : 0 ≤ (u - 1) ^ 2 / 2 := by positivity
      have hexp : 1 + u ^ 2 / 2 - u = (u - 1) ^ 2 / 2 + 1 / 2 := by ring
      linarith [one_add_half_sq_le_cosh u]
    exact le_min (inv_le_one_of_one_le₀ hc1)
      (inv_anti₀ (sq_pos_of_pos hu) (sq_le_sq' (by linarith) hcu))
  let upos : ℕ → ℝ := fun m => (4 / q) * (q⁻¹) ^ m
  have hupos : HasSum upos ((4 / q) * (1 - q⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have hderiv_pos : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      HasDerivAt (fun x => Real.tanh (x * q ^ (m + 1)) - 1)
        (q ^ (m + 1) * (Real.cosh (y * q ^ (m + 1)) ^ 2)⁻¹) y := fun m y _ => by
    have hlin : HasDerivAt (fun x : ℝ => x * q ^ (m + 1)) (1 * q ^ (m + 1)) y :=
      (hasDerivAt_id y).mul_const (q ^ (m + 1))
    have h := (hasDerivAt_tanh (y * q ^ (m + 1))).comp y hlin
    exact (h.sub_const 1).congr_deriv (by ring)
  have hbd_pos : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      ‖q ^ (m + 1) * (Real.cosh (y * q ^ (m + 1)) ^ 2)⁻¹‖ ≤ upos m := fun m y hy => by
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := (hsech_bd (y * q ^ (m + 1)) (by positivity)).trans (min_le_right _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < q ^ (m + 1))]
    have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
    have h1y : 1 / y ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hmul : q ^ (m + 1) * ((y * q ^ (m + 1)) ^ 2)⁻¹ = (1 / y ^ 2) / q ^ (m + 1) := by
      field_simp [hy0.ne', hq0.ne']
    have hdiv_up : (1 / y ^ 2) / q ^ (m + 1) ≤ upos m := by
      calc (1 / y ^ 2) / q ^ (m + 1) ≤ 4 / q ^ (m + 1) := by gcongr
        _ = upos m := by dsimp only [upos]; rw [pow_succ', inv_pow]; ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hmul.symm ▸ hdiv_up)
  have hd_sum_pos := hasDerivAt_tsum_of_isPreconnected hupos.summable isOpen_Ioo isPreconnected_Ioo
    hderiv_pos hbd_pos (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Ioo (1 / 2) (q + 1))
    (summable_G2Smooth_pos (Fq := Fq) zero_lt_one) ⟨ht0, ht1⟩
  let uneg : ℕ → ℝ := fun m => q⁻¹ * (q⁻¹) ^ m
  have huneg : HasSum uneg (q⁻¹ * (1 - q⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hqinv).mul_left _
  have hderiv_neg : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      HasDerivAt (fun x => Real.tanh (x / q ^ (m + 1)))
        ((q ^ (m + 1))⁻¹ * (Real.cosh (y / q ^ (m + 1)) ^ 2)⁻¹) y := fun m y _ => by
    have hlin : HasDerivAt (fun x : ℝ => x / q ^ (m + 1)) (1 / q ^ (m + 1)) y :=
      (hasDerivAt_id y).div_const (q ^ (m + 1))
    have h := (hasDerivAt_tanh (y / q ^ (m + 1))).comp y hlin
    exact h.congr_deriv (by ring)
  have hbd_neg : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Ioo (1 / 2) (q + 1) →
      ‖(q ^ (m + 1))⁻¹ * (Real.cosh (y / q ^ (m + 1)) ^ 2)⁻¹‖ ≤ uneg m := fun m y hy => by
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := (hsech_bd (y / q ^ (m + 1)) (by positivity)).trans (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (q ^ (m + 1))⁻¹)]
    calc (q ^ (m + 1))⁻¹ * |(Real.cosh (y / q ^ (m + 1)) ^ 2)⁻¹|
        ≤ (q ^ (m + 1))⁻¹ * 1 := by gcongr
      _ = uneg m := by dsimp only [uneg]; rw [pow_succ', inv_pow]; ring
  have hd_sum_neg := hasDerivAt_tsum_of_isPreconnected huneg.summable isOpen_Ioo isPreconnected_Ioo
    hderiv_neg hbd_neg (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Ioo (1 / 2) (q + 1))
    (summable_G2Smooth_neg (Fq := Fq) zero_lt_one) ⟨ht0, ht1⟩
  have hmain : HasDerivAt (fun x => -1 / 2 - Real.log x / Real.log q + Real.tanh x)
      (-(t⁻¹ / Real.log q) + (Real.cosh t ^ 2)⁻¹) t := by
    have hl := (Real.hasDerivAt_log htpos.ne').div_const (Real.log q)
    exact (((hasDerivAt_const t (-1 / 2 : ℝ)).fun_sub hl).fun_add
      (hasDerivAt_tanh t)).congr_deriv (by ring)
  refine ⟨_, (hmain.fun_add hd_sum_pos).fun_add hd_sum_neg, ?_⟩
  have h1 : |-(t⁻¹ / Real.log q)| ≤ 2 / Real.log q := by
    rw [abs_neg, abs_div, abs_of_pos (inv_pos.mpr htpos), abs_of_pos (log_card_fq_pos (Fq := Fq))]
    have htinv : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ htpos (by norm_num)]; linarith
    gcongr
  have h2 : |(Real.cosh t ^ 2)⁻¹| ≤ 1 := (hsech_bd t htpos).trans (min_le_left _ _)
  have h3 : |∑' m : ℕ, q ^ (m + 1) * (Real.cosh (t * q ^ (m + 1)) ^ 2)⁻¹| ≤ 4 := by
    have hs_norm : Summable (fun m : ℕ => ‖q ^ (m + 1) * (Real.cosh (t * q ^ (m + 1)) ^ 2)⁻¹‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => hbd_pos m t ⟨ht0, ht1⟩) hupos.summable
    calc |∑' m : ℕ, _| ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' m : ℕ, upos m := hs_norm.tsum_le_tsum (fun m => hbd_pos m t ⟨ht0, ht1⟩) hupos.summable
      _ = (4 / q) * (1 - q⁻¹)⁻¹ := hupos.tsum_eq
      _ = 4 / (q - 1) := by field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
      _ ≤ 4 := div_le_self (by norm_num) (by linarith)
  have h4 : |∑' m : ℕ, (q ^ (m + 1))⁻¹ * (Real.cosh (t / q ^ (m + 1)) ^ 2)⁻¹| ≤ 1 := by
    have hs_norm : Summable (fun m : ℕ =>
        ‖(q ^ (m + 1))⁻¹ * (Real.cosh (t / q ^ (m + 1)) ^ 2)⁻¹‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => hbd_neg m t ⟨ht0, ht1⟩) huneg.summable
    calc |∑' m : ℕ, _| ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' m : ℕ, uneg m := hs_norm.tsum_le_tsum (fun m => hbd_neg m t ⟨ht0, ht1⟩) huneg.summable
      _ = q⁻¹ * (1 - q⁻¹)⁻¹ := huneg.tsum_eq
      _ = 1 / (q - 1) := by field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
      _ ≤ 1 := div_le_self (by norm_num) (by linarith)
  have htri := abs_add_four (-(t⁻¹ / Real.log q)) ((Real.cosh t ^ 2)⁻¹)
    (∑' m : ℕ, q ^ (m + 1) * (Real.cosh (t * q ^ (m + 1)) ^ 2)⁻¹)
    (∑' m : ℕ, (q ^ (m + 1))⁻¹ * (Real.cosh (t / q ^ (m + 1)) ^ 2)⁻¹)
  linarith

theorem tendsto_G1_nhdsWithin_Iio :
    Tendsto (G1 Fq) (𝓝[<] (Nat.card Fq : ℝ)) (𝓝 (G1 Fq 1)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  obtain ⟨d, hd, _⟩ := hasDerivAt_G1Smooth_of_mem_Ioo (Fq := Fq) (t := q)
    (by linarith) (by linarith)
  have hcont : ContinuousAt (G1Smooth Fq) q := hd.continuousAt
  have htend : Tendsto (G1Smooth Fq) (𝓝[<] q) (𝓝 (G1 Fq 1)) := by
    rw [← G1Smooth_at_card_fq (Fq := Fq)]
    exact hcont.continuousWithinAt
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < q)] with t ⟨ht1, htq⟩
  exact G1Smooth_eq_G1_of_mem_Ico ht1.le htq

theorem tendsto_G2_nhdsWithin_Iio :
    Tendsto (G2 Fq) (𝓝[<] (Nat.card Fq : ℝ)) (𝓝 (G2 Fq 1)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  obtain ⟨d, hd, _⟩ := hasDerivAt_G2Smooth_of_mem_Ioo (Fq := Fq) (t := q)
    (by linarith) (by linarith)
  have hcont : ContinuousAt (G2Smooth Fq) q := hd.continuousAt
  have htend : Tendsto (G2Smooth Fq) (𝓝[<] q) (𝓝 (G2 Fq 1)) := by
    rw [← G2Smooth_at_card_fq (Fq := Fq)]
    exact hcont.continuousWithinAt
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < q)] with t ⟨ht1, htq⟩
  exact G2Smooth_eq_G2_of_mem_Ico ht1.le htq

private lemma continuousOn_G1Smooth : ContinuousOn (G1Smooth Fq) (Set.Icc 1 (Nat.card Fq : ℝ)) := by
  intro t ht
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  obtain ⟨d, hd, _⟩ := hasDerivAt_G1Smooth_of_mem_Ioo (Fq := Fq) (t := t)
    (by linarith [ht.1]) (by linarith [ht.2])
  exact hd.continuousAt.continuousWithinAt

private lemma continuousOn_G2Smooth : ContinuousOn (G2Smooth Fq) (Set.Icc 1 (Nat.card Fq : ℝ)) := by
  intro t ht
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  obtain ⟨d, hd, _⟩ := hasDerivAt_G2Smooth_of_mem_Ioo (Fq := Fq) (t := t)
    (by linarith [ht.1]) (by linarith [ht.2])
  exact hd.continuousAt.continuousWithinAt

private lemma abs_fract_comp_sub_le {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |F x - F y| ≤ K * |x - y|)
    (hF10 : F 1 = F 0) (x₁ x₂ : ℝ) :
    |F (Int.fract x₁) - F (Int.fract x₂)| ≤ K * |x₁ - x₂| := by
  suffices h : ∀ a b : ℝ, a ≤ b → |F (Int.fract a) - F (Int.fract b)| ≤ K * (b - a) by
    rcases le_total x₁ x₂ with hle | hle
    · rw [abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h x₁ x₂ hle
    · rw [abs_sub_comm (F (Int.fract x₁)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h x₂ x₁ hle
  intro a b hab
  have ha0 : 0 ≤ Int.fract a := Int.fract_nonneg a
  have ha1 : Int.fract a ≤ 1 := (Int.fract_lt_one a).le
  have hb0 : 0 ≤ Int.fract b := Int.fract_nonneg b
  have hb1 : Int.fract b ≤ 1 := (Int.fract_lt_one b).le
  by_cases h1 : 1 ≤ b - a
  · calc |F (Int.fract a) - F (Int.fract b)| ≤ K * |Int.fract a - Int.fract b| :=
          hF _ _ ha0 ha1 hb0 hb1
      _ ≤ K * 1 := by gcongr; rw [abs_le]; constructor <;> linarith
      _ ≤ K * (b - a) := by gcongr
  · have hlt : b - a < 1 := lt_of_not_ge h1
    have hfl_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
    rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_lt
    · have hsub : Int.fract a - Int.fract b = a - b := by
        simp only [Int.fract, hfl_eq]; ring
      calc |F (Int.fract a) - F (Int.fract b)| ≤ K * |Int.fract a - Int.fract b| :=
            hF _ _ ha0 ha1 hb0 hb1
        _ = K * (b - a) := by rw [hsub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    · have hfl_succ : ⌊b⌋ = ⌊a⌋ + 1 := by
        have hlt2 : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by
          have ha_lt : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
          have hb_ge : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
          linarith
        have hlt2' : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast hlt2
        omega
      have hsum : (1 - Int.fract a) + Int.fract b = b - a := by
        simp only [Int.fract, hfl_succ]; push_cast; ring
      calc |F (Int.fract a) - F (Int.fract b)|
          = |(F (Int.fract a) - F 1) + (F 0 - F (Int.fract b))| := by rw [hF10]; ring_nf
        _ ≤ |F (Int.fract a) - F 1| + |F 0 - F (Int.fract b)| := abs_add_le _ _
        _ ≤ K * |Int.fract a - 1| + K * |0 - Int.fract b| :=
            add_le_add (hF _ _ ha0 ha1 zero_le_one le_rfl)
              (hF _ _ (by positivity) zero_le_one hb0 hb1)
        _ = K * (1 - Int.fract a) + K * Int.fract b := by
            rw [abs_of_nonpos (by linarith), neg_sub, zero_sub, abs_neg, abs_of_nonneg hb0]
        _ = K * (b - a) := by rw [← mul_add, hsum]

private lemma mvt_Icc_bound {g : ℝ → ℝ} {a b C : ℝ} (_hab : a ≤ b) (_hC : 0 ≤ C)
    (hd : ∀ x ∈ Set.Icc a b, ∃ d, HasDerivAt g d x ∧ |d| ≤ C) :
    ∀ x y : ℝ, a ≤ x → x ≤ b → a ≤ y → y ≤ b → |g x - g y| ≤ C * |x - y| := by
  suffices h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → |g v - g u| ≤ C * (v - u) by
    intro x y hx1 hx2 hy1 hy2
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (g x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h x y hx1 hxy hy2
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hy1 hyx hx2
  intro u v hu huv hv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hc : ContinuousOn g (Set.Icc u v) := fun z hz =>
      let ⟨_, hdz, _⟩ := hd z ⟨hu.trans hz.1, hz.2.trans hv⟩
      hdz.continuousAt.continuousWithinAt
    let df : ℝ → ℝ := fun z =>
      if hz : z ∈ Set.Ioo u v then Classical.choose (hd z ⟨hu.trans hz.1.le, hz.2.le.trans hv⟩)
      else 0
    have hdiff : ∀ z ∈ Set.Ioo u v, HasDerivAt g (df z) z := fun z hz => by
      dsimp only [df]; split_ifs
      exact (Classical.choose_spec (hd z ⟨hu.trans hz.1.le, hz.2.le.trans hv⟩)).1
    have hbd : ∀ z ∈ Set.Ioo u v, |df z| ≤ C := fun z hz => by
      dsimp only [df]; split_ifs
      exact (Classical.choose_spec (hd z ⟨hu.trans hz.1.le, hz.2.le.trans hv⟩)).2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g df hlt hc hdiff
    have hsub : g v - g u = df c * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hc_eq]; field_simp [hne]
    rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hbd c hc_mem) (sub_pos.mpr hlt).le

private lemma abs_periodic_sub_le {G GSmooth : ℝ → ℝ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hmvt : ∀ x y : ℝ, 1 ≤ x → x ≤ (Nat.card Fq : ℝ) → 1 ≤ y → y ≤ (Nat.card Fq : ℝ) →
      |GSmooth x - GSmooth y| ≤ Cg * |x - y|)
    (hEnd : GSmooth (Nat.card Fq : ℝ) = GSmooth 1)
    (hEq : ∀ t : ℝ, 1 ≤ t → t < (Nat.card Fq : ℝ) → GSmooth t = G t) :
    ∃ K : ℝ, 0 < K ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      |G (fracLogQ Fq r₁) - G (fracLogQ Fq r₂)| ≤ K * |Real.log r₁ - Real.log r₂| := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hlq : 0 < Real.log q := log_card_fq_pos
  let K : ℝ := Cg * q
  refine ⟨max 1 K, by positivity, fun r₁ r₂ _ _ => ?_⟩
  have hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |GSmooth (q ^ x) - GSmooth (q ^ y)| ≤ (K * Real.log q) * |x - y| := by
    intro x y hx0 hx1 hy0 hy1
    have hqx1 : 1 ≤ q ^ x := Real.one_le_rpow (by linarith) hx0
    have hqxq : q ^ x ≤ q := Real.rpow_le_self_of_one_le (by linarith) hx1
    have hqy1 : 1 ≤ q ^ y := Real.one_le_rpow (by linarith) hy0
    have hqyq : q ^ y ≤ q := Real.rpow_le_self_of_one_le (by linarith) hy1
    have hp : |q ^ x - q ^ y| ≤ (q * Real.log q) * |x - y| :=
      mvt_Icc_bound (g := fun u => q ^ u) (a := 0) (b := 1) zero_le_one
        (by positivity : 0 ≤ q * Real.log q) (fun u hu => by
          have hd : HasDerivAt (fun v : ℝ => q ^ v) (q ^ u * Real.log q) u := by
            simpa using (hasDerivAt_const u q).rpow (hasDerivAt_id u) (by linarith)
          refine ⟨_, hd, ?_⟩
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) hu.2) hlq.le)
        x y hx0 hx1 hy0 hy1
    calc |GSmooth (q ^ x) - GSmooth (q ^ y)|
        ≤ Cg * |q ^ x - q ^ y| := hmvt _ _ hqx1 hqxq hqy1 hqyq
      _ ≤ Cg * ((q * Real.log q) * |x - y|) := by gcongr
      _ = (K * Real.log q) * |x - y| := by dsimp only [K]; ring
  have hF10 : GSmooth (q ^ (1 : ℝ)) = GSmooth (q ^ (0 : ℝ)) := by
    rw [Real.rpow_one, Real.rpow_zero, hEnd]
  have hper1 : G (fracLogQ Fq r₁) = GSmooth (q ^ Int.fract (Real.log r₁ / Real.log q)) := by
    obtain ⟨h1, hq⟩ := fracLogQ_mem_Ico (Fq := Fq) r₁
    rw [← hEq _ h1 hq]; rfl
  have hper2 : G (fracLogQ Fq r₂) = GSmooth (q ^ Int.fract (Real.log r₂ / Real.log q)) := by
    obtain ⟨h1, hq⟩ := fracLogQ_mem_Ico (Fq := Fq) r₂
    rw [← hEq _ h1 hq]; rfl
  rw [hper1, hper2]
  have hlip := abs_fract_comp_sub_le (by positivity) hF hF10
    (Real.log r₁ / Real.log q) (Real.log r₂ / Real.log q)
  have hdiv : |Real.log r₁ / Real.log q - Real.log r₂ / Real.log q| =
      |Real.log r₁ - Real.log r₂| / Real.log q := by
    rw [← sub_div, abs_div, abs_of_pos hlq]
  rw [hdiv] at hlip
  calc |GSmooth (q ^ Int.fract (Real.log r₁ / Real.log q)) -
        GSmooth (q ^ Int.fract (Real.log r₂ / Real.log q))|
      ≤ (K * Real.log q) * (|Real.log r₁ - Real.log r₂| / Real.log q) := hlip
    _ = K * |Real.log r₁ - Real.log r₂| := by field_simp [hlq.ne']
    _ ≤ max 1 K * |Real.log r₁ - Real.log r₂| := by gcongr; exact le_max_right _ _

theorem abs_G1Periodic_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      |G1Periodic Fq r₁ - G1Periodic Fq r₂| ≤ K * |Real.log r₁ - Real.log r₂| := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hlq : 0 < Real.log q := log_card_fq_pos
  have hmvt := mvt_Icc_bound (g := G1Smooth Fq) (a := 1) (b := q) (by linarith)
    (by positivity : 0 ≤ 2 / Real.log q + 12)
    fun x hx => hasDerivAt_G1Smooth_of_mem_Ioo (by linarith [hx.1]) (by linarith [hx.2])
  have hEnd : G1Smooth Fq q = G1Smooth Fq 1 := by
    rw [G1Smooth_at_card_fq, G1Smooth_eq_G1_of_mem_Ico le_rfl (by linarith)]
  exact abs_periodic_sub_le (by positivity) hmvt hEnd fun _ h1 hq =>
    G1Smooth_eq_G1_of_mem_Ico h1 hq

theorem abs_G2Periodic_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      |G2Periodic Fq r₁ - G2Periodic Fq r₂| ≤ K * |Real.log r₁ - Real.log r₂| := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hlq : 0 < Real.log q := log_card_fq_pos
  have hmvt := mvt_Icc_bound (g := G2Smooth Fq) (a := 1) (b := q) (by linarith)
    (by positivity : 0 ≤ 2 / Real.log q + 6)
    fun x hx => hasDerivAt_G2Smooth_of_mem_Ioo (by linarith [hx.1]) (by linarith [hx.2])
  have hEnd : G2Smooth Fq q = G2Smooth Fq 1 := by
    rw [G2Smooth_at_card_fq, G2Smooth_eq_G2_of_mem_Ico le_rfl (by linarith)]
  exact abs_periodic_sub_le (by positivity) hmvt hEnd fun _ h1 hq =>
    G2Smooth_eq_G2_of_mem_Ico h1 hq

theorem continuousOn_G1Periodic : ContinuousOn (G1Periodic Fq) (Set.Ioi 0) := by
  obtain ⟨K, hKpos, hK⟩ := abs_G1Periodic_sub_le (Fq := Fq)
  intro r hr
  have hr0 : 0 < r := hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont : ContinuousAt Real.log r := Real.continuousAt_log hr0.ne'
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hcont (ε / K) (div_pos hε hKpos)
  refine ⟨min (r / 2) δ, lt_min (by positivity) hδ, fun y hy hyd => ?_⟩
  have hy0 : 0 < y := hy
  have hlog : |Real.log y - Real.log r| < ε / K :=
    hδ_bound (lt_of_lt_of_le hyd (min_le_right _ _))
  calc dist (G1Periodic Fq y) (G1Periodic Fq r)
      = |G1Periodic Fq y - G1Periodic Fq r| := Real.dist_eq _ _
    _ ≤ K * |Real.log y - Real.log r| := hK y r hy0 hr0
    _ < K * (ε / K) := by gcongr
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

theorem continuousOn_G2Periodic : ContinuousOn (G2Periodic Fq) (Set.Ioi 0) := by
  obtain ⟨K, hKpos, hK⟩ := abs_G2Periodic_sub_le (Fq := Fq)
  intro r hr
  have hr0 : 0 < r := hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont : ContinuousAt Real.log r := Real.continuousAt_log hr0.ne'
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hcont (ε / K) (div_pos hε hKpos)
  refine ⟨min (r / 2) δ, lt_min (by positivity) hδ, fun y hy hyd => ?_⟩
  have hy0 : 0 < y := hy
  have hlog : |Real.log y - Real.log r| < ε / K :=
    hδ_bound (lt_of_lt_of_le hyd (min_le_right _ _))
  calc dist (G2Periodic Fq y) (G2Periodic Fq r)
      = |G2Periodic Fq y - G2Periodic Fq r| := Real.dist_eq _ _
    _ ≤ K * |Real.log y - Real.log r| := hK y r hy0 hr0
    _ < K * (ε / K) := by gcongr
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

theorem bounded_G1_on_Ico :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → t ≤ (Nat.card Fq : ℝ) → |G1 Fq t| ≤ M := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (1 : ℝ) ≤ q))
    (continuousOn_G1Smooth (Fq := Fq)).abs
  refine ⟨max 1 (|G1Smooth Fq x_max| + |G1 Fq q|), by positivity, fun t ht1 htq => ?_⟩
  by_cases hlt : t < q
  · rw [← G1Smooth_eq_G1_of_mem_Ico ht1 hlt]
    exact (hx_max ⟨ht1, htq⟩).trans
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_right _ _))
  · have heq : t = q := le_antisymm htq (le_of_not_gt hlt)
    subst heq
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_right _ _)

theorem bounded_G2_on_Ico :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → t ≤ (Nat.card Fq : ℝ) → |G2 Fq t| ≤ M := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (1 : ℝ) ≤ q))
    (continuousOn_G2Smooth (Fq := Fq)).abs
  refine ⟨max 1 (|G2Smooth Fq x_max| + |G2 Fq q|), by positivity, fun t ht1 htq => ?_⟩
  by_cases hlt : t < q
  · rw [← G2Smooth_eq_G2_of_mem_Ico ht1 hlt]
    exact (hx_max ⟨ht1, htq⟩).trans
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_right _ _))
  · have heq : t = q := le_antisymm htq (le_of_not_gt hlt)
    subst heq
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_right _ _)

end G1G2Section

end Papers.arxiv_1804_09847


