module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Doyle, Shikhin Sethi, "Conway's
   doughnuts", arXiv:1804.04024 (v1), https://arxiv.org/abs/1804.04024. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   the companion `README.md`.
-/

public import Papers.arxiv_1804_04024.Doughnuts
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymptotics of Conway's Doughnut Hole Boundary

This module formalizes Section 6 (*Asymptotics*) of Peter Doyle and Shikhin Sethi,
*Conway's doughnuts* (`arXiv:1804.04024v1`): fixing a Euclidean triangle `\Delta(A, B, C)` with
angle `A` at the origin in `\mathbb{C}` and taking `n`-doughnut corner fans with angles
`(A/n, B/n, C/n)`, the polygonal boundary of the doughnut hole near the vertex of angle `A`,
properly renormalized by its bisector radius `r_{n, \lfloor n/2 \rfloor}`, converges to the curve
`\mathrm{Im}(z^{\tau/(2A)}) = 1` (`\tau = 2\pi`).

We also formalize the two explicit algebraic special cases noted in the paper:
- Right angle `A = \tau/4 = \pi/2`: the hyperbola `2xy = 1`.
- 60-degree angle `A = \tau/6 = \pi/3`: the "monkey hyperbola" `3x^2 y - y^3 = 1`.

## Main declarations

- `cornerFanRadius`: closed-form radius of the `k`-th corner-fan vertex at angle `A`.
- `cornerFanComplex`: complex coordinate of the `k`-th corner-fan vertex in `\mathbb{C}`, proven
  to match `corner_fan_exists`.
- `renormCornerVertex`: corner-fan vertex renormalized by the bisector radius at
  `\lfloor n/2 \rfloor`.
- `asymptoticLimitPoint`: limiting curve point `(\sin(t\pi))^{-A/\pi} e^{itA}` satisfying
  `\mathrm{Im}(z^{\tau/(2A)}) = 1`.
- `doughnut_hole_asymptotics`: convergence of `renormCornerVertex` to `asymptoticLimitPoint` and
  convergence `\mathrm{Im}((z_{n, k_n})^{\tau/(2A)}) \to 1` whenever `k_n / n \to t \in (0, 1)`.
- `asymptotic_curve_right_angle`: `\mathrm{Im}(z^{\tau/(2A)}) = 1 \iff 2xy = 1` for `A = \tau/4`.
- `asymptotic_curve_sixty_deg`: `\mathrm{Im}(z^{\tau/(2A)}) = 1 \iff 3x^2 y - y^3 = 1` for
  `A = \tau/6`.

## Source correspondence

- `dough.tex` Section 6 (*Asymptotics*, lines 449--468; Figure 9).
-/

public section

namespace Papers.arxiv_1804_04024

open Filter Topology
open scoped EuclideanGeometry

/-- Real finrank of `ℂ` as a local `Fact` instance for complex-plane asymptotics. -/
local instance instFinrankRealComplexAsymptotics : Fact (Module.finrank ℝ ℂ = 2) :=
  Complex.finrank_real_complex_fact

/-- Standard complex orientation as a local `Module.Oriented` instance for complex asymptotics. -/
noncomputable local instance instOrientedComplexAsymptotics : Module.Oriented ℝ ℂ (Fin 2) :=
  ⟨Complex.orientation⟩

/-! ### Complex Polar Formula for Corner-Fan Vertices -/

/-- Radius `r_{n, k}` of the `k`-th vertex of the `n`-doughnut corner fan at angle `A`,
normalized to unit initial edge length `L = 1`. -/
noncomputable def cornerFanRadius (A B : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k,
    Real.sin ((B + (j : ℝ) * Real.pi) / n) / Real.sin ((A + B + (j : ℝ) * Real.pi) / n)

theorem cornerFanRadius_def (A B : ℝ) (n k : ℕ) :
    cornerFanRadius A B n k =
      ∏ j ∈ Finset.range k,
        Real.sin ((B + (j : ℝ) * Real.pi) / n) / Real.sin ((A + B + (j : ℝ) * Real.pi) / n) := by
  rfl

/-- Complex coordinate of the `k`-th corner-fan vertex at angle `A` with `V_A = 0` and
`V_B = L`. -/
noncomputable def cornerFanComplex (A B L : ℝ) (n k : ℕ) : ℂ :=
  ((L * cornerFanRadius A B n k : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) * (A / n) : ℝ) : ℂ) * Complex.I)

theorem cornerFanComplex_def (A B L : ℝ) (n k : ℕ) :
    cornerFanComplex A B L n k =
      ((L * cornerFanRadius A B n k : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * (A / n) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Renormalized `k`-th corner-fan vertex in `ℂ`, obtained by dividing by the bisector radius
`L * cornerFanRadius A B n (n / 2)` (independent of `k` and `L`). -/
noncomputable def renormCornerVertex (A B : ℝ) (n k : ℕ) : ℂ :=
  ((cornerFanRadius A B n k / cornerFanRadius A B n (n / 2) : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) * (A / n) : ℝ) : ℂ) * Complex.I)

theorem renormCornerVertex_def (A B : ℝ) (n k : ℕ) :
    renormCornerVertex A B n k =
      ((cornerFanRadius A B n k / cornerFanRadius A B n (n / 2) : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * (A / n) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Point on the limiting curve `\mathrm{Im}(z^{\tau/(2A)}) = 1` at normalized angle parameter
`t \in (0, 1)`. -/
noncomputable def asymptoticLimitPoint (A t : ℝ) : ℂ :=
  (((Real.sin (t * Real.pi)) ^ (-(A / Real.pi)) : ℝ) : ℂ) *
    Complex.exp (((t * A : ℝ) : ℂ) * Complex.I)

theorem asymptoticLimitPoint_def (A t : ℝ) :
    asymptoticLimitPoint A t =
      (((Real.sin (t * Real.pi)) ^ (-(A / Real.pi)) : ℝ) : ℂ) *
        Complex.exp (((t * A : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma sin_corner_denom_eq {A B C : ℝ} (hsum : A + B + C = Real.pi)
    {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    Real.sin (C / n + ((n - 1 - j : ℕ) : ℝ) * Real.pi / n) =
      Real.sin ((A + B + (j : ℝ) * Real.pi) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have harg : C / n + ((n - 1 - j : ℕ) : ℝ) * Real.pi / n =
      Real.pi - (A + B + (j : ℝ) * Real.pi) / n := by
    rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]
    have hC : C = Real.pi - A - B := by linarith
    rw [hC]; field_simp [hn_pos.ne']; ring
  rw [harg, Real.sin_pi_sub]

/-- Every vertex `Q k` of the geometric corner fan from `corner_fan_exists` in `ℂ` with
`V_A = 0` and `V_B = L > 0` equals `cornerFanComplex A B L n k`. -/
theorem corner_fan_eq_cornerFanComplex {A B C L : ℝ} (hvalid : IsValidTriangleAngles A B C)
    (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    {Q : Fin (n + 1) → ℂ} (hQ0 : Q 0 = (L : ℂ))
    (hfan : ∀ j : Fin n, HasTriangleShape (0 : ℂ) (Q j.castSucc) (Q j.succ)
      (A / n) (B / n + (j.1 : ℝ) * Real.pi / n)
      (C / n + ((n - 1 - j.1 : ℕ) : ℝ) * Real.pi / n))
    (k : Fin (n + 1)) :
    Q k = cornerFanComplex A B L n k.1 := by
  have hdist : ‖Q k‖ = L * cornerFanRadius A B n k.1 := by
    have hd := corner_fan_dist_eq hQ0 hfan k
    rw [dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hL.le] at hd
    rw [hd, cornerFanRadius_def]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ k.isLt)
    rw [sin_corner_denom_eq hvalid.sum_eq_pi hn hjlt]
    congr 1; rw [add_div]
  have hQne : Q k ≠ 0 := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [hQ0]; exact Complex.ofReal_ne_zero.mpr hL.ne'
    · exact (hfan j).ne₃₁
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hang := corner_fan_oangle_eq hQ0 hfan k
  have ho : Complex.orientation.oangle (L : ℂ) (Q k) =
      (((k.1 : ℝ) * (A / n) : ℝ) : Real.Angle) := by
    change Complex.orientation.oangle ((L : ℂ) -ᵥ 0) (Q k -ᵥ 0) = _ at hang
    simpa only [vsub_eq_sub, sub_zero] using hang
  have hrot := (Complex.orientation.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
    hLne hQne (((k.1 : ℝ) * (A / n) : ℝ) : Real.Angle)).mp ho
  rw [Complex.rotation, Complex.norm_real, Real.norm_of_nonneg hL.le, hdist,
    Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I] at hrot
  rw [hrot, cornerFanComplex_def, Complex.real_smul]
  push_cast
  field_simp [hLne]

/-- Dividing `cornerFanComplex A B L n k` by the positive scalar
`L * cornerFanRadius A B n (n / 2)` yields `renormCornerVertex A B n k`. -/
theorem cornerFanComplex_div_bisector {A B L : ℝ} (hL : 0 < L) (n k : ℕ) :
    cornerFanComplex A B L n k / ((L * cornerFanRadius A B n (n / 2) : ℝ) : ℂ) =
      renormCornerVertex A B n k := by
  rw [cornerFanComplex_def, renormCornerVertex_def]
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp [hLne]

theorem cornerFanRadius_pos {A B C : ℝ} (hvalid : IsValidTriangleAngles A B C)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    0 < cornerFanRadius A B n k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [cornerFanRadius_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hjlt : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjlt
  have h1 : 0 < (B + (j : ℝ) * Real.pi) / n := by
    apply div_pos _ hn_pos
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [hvalid.pos₂, Real.pi_pos]
  have h1' : (B + (j : ℝ) * Real.pi) / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    nlinarith [hvalid.lt_pi₂, Real.pi_pos, hj1]
  have h2 : 0 < (A + B + (j : ℝ) * Real.pi) / n := by
    apply div_pos _ hn_pos
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [hvalid.pos₁, hvalid.pos₂, Real.pi_pos]
  have h2' : (A + B + (j : ℝ) * Real.pi) / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hAB : A + B < Real.pi := by linarith [hvalid.pos₃, hvalid.sum_eq_pi]
    nlinarith [Real.pi_pos, hj1]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 h1') (Real.sin_pos_of_pos_of_lt_pi h2 h2')

/-! ### Elementary Telescoping MVT Estimate for `\log \sin` -/

private lemma hasDerivAt_log_sin {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    HasDerivAt (fun u ↦ Real.log (Real.sin u)) (Real.cos x / Real.sin x) x :=
  (Real.hasDerivAt_sin x).log (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'

private lemma hasDerivAt_cos_div_sin {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    HasDerivAt (fun u ↦ Real.cos u / Real.sin u) (-(1 / Real.sin x ^ 2)) x := by
  have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
  have h := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
  convert h using 1
  have hpyth := Real.sin_sq_add_cos_sq x
  field_simp [hs]
  linarith

private lemma sin_ge_of_mem_Icc {δ x : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2)
    (hx : x ∈ Set.Icc δ (Real.pi - δ)) :
    Real.sin δ ≤ Real.sin x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hx.1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hx.2])

private lemma abs_cot_sub_le {δ ξ η : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)
    (hξ : ξ ∈ Set.Icc δ (Real.pi - δ)) (hη : η ∈ Set.Icc δ (Real.pi - δ)) :
    |Real.cos ξ / Real.sin ξ - Real.cos η / Real.sin η| ≤
      (1 / Real.sin δ ^ 2) * |ξ - η| := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hbound : ∀ u ∈ Set.Icc δ (Real.pi - δ),
      ‖-(1 / Real.sin u ^ 2)‖ ≤ 1 / Real.sin δ ^ 2 := fun u hu ↦ by
    have hsu : Real.sin δ ≤ Real.sin u := sin_ge_of_mem_Icc hδ0 hδ.le hu
    have hsu0 : 0 < Real.sin u := lt_of_lt_of_le hsinδ hsu
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hsinδ) (sq_le_sq' (by linarith) hsu)
  have hderiv : ∀ u ∈ Set.Icc δ (Real.pi - δ),
      HasDerivWithinAt (fun t ↦ Real.cos t / Real.sin t) (-(1 / Real.sin u ^ 2))
        (Set.Icc δ (Real.pi - δ)) u := fun u hu ↦
    (hasDerivAt_cos_div_sin (by linarith [hu.1]) (by linarith [hu.2])).hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_Icc δ (Real.pi - δ)) hη hξ

private lemma log_sin_step_error {A δ x : ℝ} (hA0 : 0 < A) (hApi : A < Real.pi)
    (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) {n : ℕ} (hn : 1 ≤ n)
    (hxlo : δ ≤ x) (hxhi : x + Real.pi / n ≤ Real.pi - δ) :
    |(Real.log (Real.sin (x + A / n)) - Real.log (Real.sin x)) -
        (A / Real.pi) * (Real.log (Real.sin (x + Real.pi / n)) - Real.log (Real.sin x))| ≤
      A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hA_step : 0 < A / n := div_pos hA0 hn_pos
  have hpi_step : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hlt_A : x < x + A / n := by linarith
  have hlt_pi : x < x + Real.pi / n := by linarith
  have hsub_A : Set.Icc x (x + A / n) ⊆ Set.Icc δ (Real.pi - δ) := fun u hu ↦
    ⟨by linarith [hu.1], by
      have : A / n < Real.pi / n := div_lt_div_of_pos_right hApi hn_pos
      linarith [hu.2]⟩
  have hsub_pi : Set.Icc x (x + Real.pi / n) ⊆ Set.Icc δ (Real.pi - δ) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmvt_A : ∃ ξ ∈ Set.Ioo x (x + A / n),
      Real.cos ξ / Real.sin ξ =
        (Real.log (Real.sin (x + A / n)) - Real.log (Real.sin x)) / (x + A / n - x) :=
    exists_hasDerivAt_eq_slope (fun u ↦ Real.log (Real.sin u)) (fun u ↦ Real.cos u / Real.sin u)
      hlt_A
      (fun u hu ↦ (hasDerivAt_log_sin (by linarith [(hsub_A hu).1])
        (by linarith [(hsub_A hu).2])).continuousAt.continuousWithinAt)
      (fun u hu ↦ hasDerivAt_log_sin (by linarith [(hsub_A ⟨hu.1.le, hu.2.le⟩).1])
        (by linarith [(hsub_A ⟨hu.1.le, hu.2.le⟩).2]))
  have hmvt_pi : ∃ η ∈ Set.Ioo x (x + Real.pi / n),
      Real.cos η / Real.sin η =
        (Real.log (Real.sin (x + Real.pi / n)) - Real.log (Real.sin x)) / (x + Real.pi / n - x) :=
    exists_hasDerivAt_eq_slope (fun u ↦ Real.log (Real.sin u)) (fun u ↦ Real.cos u / Real.sin u)
      hlt_pi
      (fun u hu ↦ (hasDerivAt_log_sin (by linarith [(hsub_pi hu).1])
        (by linarith [(hsub_pi hu).2])).continuousAt.continuousWithinAt)
      (fun u hu ↦ hasDerivAt_log_sin (by linarith [(hsub_pi ⟨hu.1.le, hu.2.le⟩).1])
        (by linarith [(hsub_pi ⟨hu.1.le, hu.2.le⟩).2]))
  rcases hmvt_A with ⟨ξ, hξ, hξ_eq⟩
  rcases hmvt_pi with ⟨η, hη, hη_eq⟩
  have hdiff_A : Real.log (Real.sin (x + A / n)) - Real.log (Real.sin x) =
      (A / n) * (Real.cos ξ / Real.sin ξ) := by
    have hne : x + A / n - x ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp hξ_eq
    linarith [show x + A / n - x = A / n by ring]
  have hdiff_pi : Real.log (Real.sin (x + Real.pi / n)) - Real.log (Real.sin x) =
      (Real.pi / n) * (Real.cos η / Real.sin η) := by
    have hne : x + Real.pi / n - x ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp hη_eq
    linarith [show x + Real.pi / n - x = Real.pi / n by ring]
  have hrew : (Real.log (Real.sin (x + A / n)) - Real.log (Real.sin x)) -
      (A / Real.pi) * (Real.log (Real.sin (x + Real.pi / n)) - Real.log (Real.sin x)) =
      (A / n) * (Real.cos ξ / Real.sin ξ - Real.cos η / Real.sin η) := by
    rw [hdiff_A, hdiff_pi]
    field_simp [Real.pi_pos.ne', hn_pos.ne']
  rw [hrew, abs_mul, abs_of_pos hA_step]
  have hcot := abs_cot_sub_le hδ0 hδ (hsub_A ⟨hξ.1.le, hξ.2.le⟩) (hsub_pi ⟨hη.1.le, hη.2.le⟩)
  have hdist_ξη : |ξ - η| ≤ Real.pi / n := by
    have hlt' : A / n < Real.pi / n := div_lt_div_of_pos_right hApi hn_pos
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
  have hsinδ_pos : 0 < Real.sin δ ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith))
  calc
    A / n * |Real.cos ξ / Real.sin ξ - Real.cos η / Real.sin η|
      ≤ A / n * ((1 / Real.sin δ ^ 2) * |ξ - η|) :=
        mul_le_mul_of_nonneg_left hcot hA_step.le
    _ ≤ A / n * ((1 / Real.sin δ ^ 2) * (Real.pi / n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdist_ξη (by positivity)) hA_step.le
    _ = A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2) := by ring

private lemma log_ratio_radius_error {A B C δ : ℝ} (hvalid : IsValidTriangleAngles A B C)
    (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) {n p q : ℕ} (hn : 1 ≤ n) (hpq : p ≤ q) (hqn : q ≤ n)
    (hplo : δ ≤ (B + (p : ℝ) * Real.pi) / n)
    (hqhi : (B + (q : ℝ) * Real.pi) / n ≤ Real.pi - δ) :
    |Real.log (cornerFanRadius A B n q / cornerFanRadius A B n p) +
        (A / Real.pi) *
          (Real.log (Real.sin ((B + (q : ℝ) * Real.pi) / n)) -
            Real.log (Real.sin ((B + (p : ℝ) * Real.pi) / n)))| ≤
      A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let x : ℕ → ℝ := fun j ↦ (B + (j : ℝ) * Real.pi) / n
  have hrat : cornerFanRadius A B n q / cornerFanRadius A B n p =
      ∏ j ∈ Finset.Ico p q, Real.sin (x j) / Real.sin (x j + A / n) := by
    have hp_ne : cornerFanRadius A B n p ≠ 0 :=
      (cornerFanRadius_pos hvalid hn (le_trans hpq hqn)).ne'
    rw [cornerFanRadius_def] at hp_ne
    rw [cornerFanRadius_def, cornerFanRadius_def]
    have hsplit : Finset.range q = Finset.range p ∪ Finset.Ico p q := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range p) (Finset.Ico p q) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj, mul_div_cancel_left₀ _ hp_ne]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; congr 1; simp only [x]; ring
  have hx_bounds : ∀ j ∈ Finset.Ico p q, δ ≤ x j ∧ x j + Real.pi / n ≤ Real.pi - δ := by
    intro j hj
    have hj_lo : p ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_hi : j < q := (Finset.mem_Ico.mp hj).2
    refine ⟨?_, ?_⟩
    · simp only [x]
      have : (p : ℝ) ≤ j := Nat.cast_le.mpr hj_lo
      have h1 : (B + (p : ℝ) * Real.pi) / n ≤ (B + (j : ℝ) * Real.pi) / n :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn_pos.le
      linarith
    · simp only [x]
      have hj1 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj_hi
      have h1 : (B + (j : ℝ) * Real.pi) / n + Real.pi / n ≤
          (B + (q : ℝ) * Real.pi) / n := by
        rw [← add_div]; apply div_le_div_of_nonneg_right _ hn_pos.le
        nlinarith [Real.pi_pos]
      linarith
  have hsin_ne : ∀ j ∈ Finset.Ico p q, Real.sin (x j) ≠ 0 ∧ Real.sin (x j + A / n) ≠ 0 := by
    intro j hj
    obtain ⟨hxlo, hxhi⟩ := hx_bounds j hj
    have hltA : A / n < Real.pi / n := div_lt_div_of_pos_right hvalid.lt_pi₁ hn_pos
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [div_pos Real.pi_pos hn_pos])).ne',
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [div_pos hvalid.pos₁ hn_pos])
        (by linarith)).ne'⟩
  have hlog_eq : Real.log (cornerFanRadius A B n q / cornerFanRadius A B n p) =
      -∑ j ∈ Finset.Ico p q, (Real.log (Real.sin (x j + A / n)) - Real.log (Real.sin (x j))) := by
    rw [hrat, Real.log_prod]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hsin1, hsin2⟩ := hsin_ne j hj
      rw [Real.log_div hsin1 hsin2]; ring
    · intro j hj
      obtain ⟨hsin1, hsin2⟩ := hsin_ne j hj
      exact div_ne_zero hsin1 hsin2
  have htele : Real.log (Real.sin (x q)) - Real.log (Real.sin (x p)) =
      ∑ j ∈ Finset.Ico p q,
        (Real.log (Real.sin (x j + Real.pi / n)) - Real.log (Real.sin (x j))) := by
    have hstep : ∀ j : ℕ, x (j + 1) = x j + Real.pi / n := fun j ↦ by
      simp only [x]; push_cast; ring
    simp_rw [← hstep]
    exact (Finset.sum_Ico_sub (fun j ↦ Real.log (Real.sin (x j))) hpq).symm
  have hcomb : Real.log (cornerFanRadius A B n q / cornerFanRadius A B n p) +
      (A / Real.pi) * (Real.log (Real.sin (x q)) - Real.log (Real.sin (x p))) =
      -∑ j ∈ Finset.Ico p q,
        ((Real.log (Real.sin (x j + A / n)) - Real.log (Real.sin (x j))) -
          (A / Real.pi) *
            (Real.log (Real.sin (x j + Real.pi / n)) - Real.log (Real.sin (x j)))) := by
    rw [hlog_eq, htele, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show (B + (q : ℝ) * Real.pi) / n = x q from rfl,
    show (B + (p : ℝ) * Real.pi) / n = x p from rfl, hcomb, abs_neg]
  calc
    |∑ j ∈ Finset.Ico p q,
        ((Real.log (Real.sin (x j + A / n)) - Real.log (Real.sin (x j))) -
          (A / Real.pi) *
            (Real.log (Real.sin (x j + Real.pi / n)) - Real.log (Real.sin (x j))))|
      ≤ ∑ j ∈ Finset.Ico p q,
          |(Real.log (Real.sin (x j + A / n)) - Real.log (Real.sin (x j))) -
            (A / Real.pi) *
              (Real.log (Real.sin (x j + Real.pi / n)) - Real.log (Real.sin (x j)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ico p q, (A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hxlo, hxhi⟩ := hx_bounds j hj
        exact log_sin_step_error hvalid.pos₁ hvalid.lt_pi₁ hδ0 hδ hn hxlo hxhi
    _ = ((q - p : ℕ) : ℝ) * (A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2)) := by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2)) := by
        have hqp : ((q - p : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le q p).trans hqn
        have hpos : 0 ≤ A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ) ^ 2) := by
          have := hvalid.pos₁; have := Real.pi_pos; positivity
        exact mul_le_mul_of_nonneg_right hqp hpos
    _ = A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']

/-! ### Main Asymptotics Theorem and Limiting Curve Identities -/

/-- On the limiting point `asymptoticLimitPoint A t` (`0 < t < 1`), the imaginary part of
`z^{\tau/(2A)}` equals `1`. -/
theorem asymptoticLimitPoint_cpow_im {A t : ℝ} (hA0 : 0 < A) (hApi : A < Real.pi)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((asymptoticLimitPoint A t) ^ (((2 * Real.pi) / (2 * A) : ℝ) : ℂ)).im = 1 := by
  have hs_pos : 0 < Real.sin (t * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  set r : ℝ := (Real.sin (t * Real.pi)) ^ (-(A / Real.pi))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hs_pos _
  set θ : ℝ := t * A
  have hθ_lo : -Real.pi < θ := by nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi := by nlinarith
  have hz : asymptoticLimitPoint A t = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := rfl
  have hz_ne : asymptoticLimitPoint A t ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log (asymptoticLimitPoint A t) =
      (Real.log r : ℂ) + (θ : ℂ) * Complex.I := by
    have hnorm : ‖asymptoticLimitPoint A t‖ = r := by
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : (asymptoticLimitPoint A t).arg = θ := by
      rw [hz, Complex.arg_real_mul _ hr_pos, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨hθ_lo, hθ_hi⟩]
    rw [Complex.log, hnorm, harg]
  have hexp_eq : (2 * Real.pi) / (2 * A) = Real.pi / A := by field_simp
  rw [hexp_eq, Complex.cpow_def_of_ne_zero hz_ne, hlog]
  have hmul : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * ((Real.pi / A : ℝ) : ℂ) =
      ((Real.log r * (Real.pi / A) : ℝ) : ℂ) + ((θ * (Real.pi / A) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add]
  have hre_eq : Real.log r * (Real.pi / A) = -Real.log (Real.sin (t * Real.pi)) := by
    simp only [r, Real.log_rpow hs_pos]
    field_simp [hA0.ne', Real.pi_pos.ne']
  have him_eq : θ * (Real.pi / A) = t * Real.pi := by
    simp only [θ]; field_simp [hA0.ne']
  rw [Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im, zero_mul, add_zero,
    Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_add, hre_eq, him_eq, Real.exp_neg,
    Real.exp_log hs_pos, inv_mul_cancel₀ hs_pos.ne']

/-- **Section 6 (Asymptotics)**: For any valid triangle angles `A, B, C` and any sequence of
doughnut-hole corner indices `k_n` with `k_n / n \to t \in (0, 1)`, the renormalized corner
vertices `renormCornerVertex A B n (k_n)` converge to `asymptoticLimitPoint A t` on the curve
`\mathrm{Im}(z^{\tau/(2A)}) = 1`, and `\mathrm{Im}((z_{n, k_n})^{\tau/(2A)}) \to 1`. -/
theorem doughnut_hole_asymptotics {A B C t : ℝ} (hvalid : IsValidTriangleAngles A B C)
    (ht0 : 0 < t) (ht1 : t < 1) {k : ℕ → ℕ}
    (hk_le : ∀ᶠ n in atTop, k n ≤ n)
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (nhds t)) :
    Tendsto (fun n : ℕ ↦ renormCornerVertex A B n (k n)) atTop
      (nhds (asymptoticLimitPoint A t)) ∧
    Tendsto (fun n : ℕ ↦
        ((renormCornerVertex A B n (k n)) ^ (((2 * Real.pi) / (2 * A) : ℝ) : ℂ)).im)
      atTop (nhds 1) := by
  have hm_lim : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / n) atTop (nhds (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    have hdiv2 : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by decide : 0 < 2)
    rw [Real.dist_eq, abs_lt]
    have h1 : 1 / (n : ℝ) < ε := by
      have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      have hinv : 1 / ε < n := lt_of_lt_of_le hN hNn
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hinv; linarith
    constructor
    · have h2 : -(1 / (n : ℝ)) < ((n / 2 : ℕ) : ℝ) / n - 1 / 2 := by
        rw [div_sub_div _ _ hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
          show -(1 / (n : ℝ)) = (-1 : ℝ) / n by ring,
          div_lt_div_iff₀ hn_pos (by positivity)]
        nlinarith
      linarith
    · have : ((n / 2 : ℕ) : ℝ) / n - 1 / 2 ≤ 0 := by
        rw [div_sub_div _ _ hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
  let x : ℕ → ℕ → ℝ := fun n j ↦ (B + (j : ℝ) * Real.pi) / n
  have hxk_lim : Tendsto (fun n : ℕ ↦ x n (k n)) atTop (nhds (t * Real.pi)) := by
    have hB0 : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / n) * Real.pi) atTop (nhds (t * Real.pi)) :=
      hk_lim.mul_const Real.pi
    have hsum := hB0.add hmul
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x]; field_simp [hn0]
  have hxm_lim : Tendsto (fun n : ℕ ↦ x n (n / 2)) atTop (nhds (Real.pi / 2)) := by
    have hB0 : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (((n / 2 : ℕ) : ℝ) / n) * Real.pi) atTop
        (nhds ((1 / 2) * Real.pi)) := hm_lim.mul_const Real.pi
    have hsum := hB0.add hmul
    rw [zero_add, one_div_mul_eq_div] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [x]; field_simp [hn0]
  set δ : ℝ := min (min (t * Real.pi) ((1 - t) * Real.pi)) (Real.pi / 2) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    have h1 : 0 < t * Real.pi := mul_pos ht0 Real.pi_pos
    have h2 : 0 < (1 - t) * Real.pi := mul_pos (by linarith) Real.pi_pos
    have h3 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hmin : 0 < min (min (t * Real.pi) ((1 - t) * Real.pi)) (Real.pi / 2) :=
      lt_min (lt_min h1 h2) h3
    linarith [hδ_def]
  have hδ_half : δ < Real.pi / 2 := by
    have hle : min (min (t * Real.pi) ((1 - t) * Real.pi)) (Real.pi / 2) ≤ Real.pi / 2 :=
      min_le_right _ _
    linarith [Real.pi_pos, hδ_def]
  have hδ_tlo : δ < t * Real.pi := by
    have hle : min (min (t * Real.pi) ((1 - t) * Real.pi)) (Real.pi / 2) ≤ t * Real.pi :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [mul_pos ht0 Real.pi_pos, hδ_def]
  have hδ_thi : t * Real.pi < Real.pi - δ := by
    have hle : min (min (t * Real.pi) ((1 - t) * Real.pi)) (Real.pi / 2) ≤ (1 - t) * Real.pi :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [mul_pos (show 0 < 1 - t by linarith) Real.pi_pos, hδ_def]
  have hxk_in : ∀ᶠ n in atTop, δ ≤ x n (k n) ∧ x n (k n) ≤ Real.pi - δ := by
    have h1 := (hxk_lim.eventually (Ioi_mem_nhds hδ_tlo)).mono fun n hn ↦ hn.le
    have h2 := (hxk_lim.eventually (Iio_mem_nhds hδ_thi)).mono fun n hn ↦ hn.le
    exact h1.and h2
  have hxm_in : ∀ᶠ n in atTop, δ ≤ x n (n / 2) ∧ x n (n / 2) ≤ Real.pi - δ := by
    have h1 := (hxm_lim.eventually (Ioi_mem_nhds hδ_half)).mono fun n hn ↦ hn.le
    have h2 := (hxm_lim.eventually (Iio_mem_nhds (by linarith : Real.pi / 2 < Real.pi - δ))).mono
      fun n hn ↦ hn.le
    exact h1.and h2
  have hlog_err_tendsto :
      Tendsto (fun n : ℕ ↦
        Real.log (cornerFanRadius A B n (k n) / cornerFanRadius A B n (n / 2)) +
          (A / Real.pi) * (Real.log (Real.sin (x n (k n))) - Real.log (Real.sin (x n (n / 2)))))
        atTop (nhds 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ A * Real.pi / (Real.sin δ ^ 2 * (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (A * Real.pi / Real.sin δ ^ 2) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact h1.congr fun n ↦ by ring
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 2, hk_le, hxk_in, hxm_in] with n hn hkn hxk hxm
    rw [Real.norm_eq_abs]
    by_cases hcmp : n / 2 ≤ k n
    · exact log_ratio_radius_error hvalid hδ0 hδ_half (by omega) hcmp hkn hxm.1 hxk.2
    · have hcmp' : k n ≤ n / 2 := Nat.le_of_not_ge hcmp
      have hrev := log_ratio_radius_error hvalid hδ0 hδ_half (by omega) hcmp' (Nat.div_le_self n 2)
        hxk.1 hxm.2
      have hrk : cornerFanRadius A B n (k n) ≠ 0 :=
        (cornerFanRadius_pos hvalid (by omega) hkn).ne'
      have hrm : cornerFanRadius A B n (n / 2) ≠ 0 :=
        (cornerFanRadius_pos hvalid (by omega) (Nat.div_le_self n 2)).ne'
      have hneg : Real.log (cornerFanRadius A B n (k n) / cornerFanRadius A B n (n / 2)) +
          (A / Real.pi) * (Real.log (Real.sin (x n (k n))) - Real.log (Real.sin (x n (n / 2)))) =
          -(Real.log (cornerFanRadius A B n (n / 2) / cornerFanRadius A B n (k n)) +
            (A / Real.pi) *
              (Real.log (Real.sin (x n (n / 2))) - Real.log (Real.sin (x n (k n))))) := by
        rw [Real.log_div hrk hrm, Real.log_div hrm hrk]; ring
      rw [hneg, abs_neg]
      exact hrev
  have hsint_pos : 0 < Real.sin (t * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hlog_sin_k : Tendsto (fun n : ℕ ↦ Real.log (Real.sin (x n (k n)))) atTop
      (nhds (Real.log (Real.sin (t * Real.pi)))) :=
    (Real.continuousAt_log hsint_pos.ne').tendsto.comp
      (Real.continuous_sin.continuousAt.tendsto.comp hxk_lim)
  have hlog_sin_m : Tendsto (fun n : ℕ ↦ Real.log (Real.sin (x n (n / 2)))) atTop (nhds 0) := by
    have h := (Real.continuousAt_log (by rw [Real.sin_pi_div_two]; norm_num)).tendsto.comp
      (Real.continuous_sin.continuousAt.tendsto.comp hxm_lim)
    simpa only [Function.comp_def, Real.sin_pi_div_two, Real.log_one] using h
  have hlog_rat_lim :
      Tendsto (fun n : ℕ ↦ Real.log (cornerFanRadius A B n (k n) / cornerFanRadius A B n (n / 2)))
        atTop (nhds (-(A / Real.pi) * Real.log (Real.sin (t * Real.pi)))) := by
    have hsub := hlog_err_tendsto.sub ((hlog_sin_k.sub hlog_sin_m).const_mul (A / Real.pi))
    have hlim_eq : 0 - A / Real.pi * (Real.log (Real.sin (t * Real.pi)) - 0) =
        -(A / Real.pi) * Real.log (Real.sin (t * Real.pi)) := by ring
    rw [hlim_eq] at hsub
    exact hsub.congr fun n ↦ by ring
  have hrad_lim :
      Tendsto (fun n : ℕ ↦ cornerFanRadius A B n (k n) / cornerFanRadius A B n (n / 2))
        atTop (nhds ((Real.sin (t * Real.pi)) ^ (-(A / Real.pi)))) := by
    have hexp := Real.continuous_exp.tendsto _ |>.comp hlog_rat_lim
    rw [show Real.exp (-(A / Real.pi) * Real.log (Real.sin (t * Real.pi))) =
        (Real.sin (t * Real.pi)) ^ (-(A / Real.pi)) by
      rw [Real.rpow_def_of_pos hsint_pos, mul_comm]] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hk_le] with n hn hkn
    exact Real.exp_log (div_pos (cornerFanRadius_pos hvalid (by omega) hkn)
      (cornerFanRadius_pos hvalid (by omega) (Nat.div_le_self n 2)))
  have hang_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (A / n)) atTop (nhds (t * A)) := by
    have h := hk_lim.mul_const A
    exact h.congr fun n ↦ by ring
  have hz_lim : Tendsto (fun n : ℕ ↦ renormCornerVertex A B n (k n)) atTop
      (nhds (asymptoticLimitPoint A t)) := by
    simp only [renormCornerVertex_def, asymptoticLimitPoint_def]
    have h1 := Complex.continuous_ofReal.tendsto _ |>.comp hrad_lim
    have h2 := Complex.continuous_exp.tendsto _ |>.comp
      ((Complex.continuous_ofReal.tendsto _ |>.comp hang_lim).mul_const Complex.I)
    exact h1.mul h2
  refine ⟨hz_lim, ?_⟩
  have hslit : asymptoticLimitPoint A t ∈ Complex.slitPlane := by
    right
    rw [asymptoticLimitPoint_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add]
    have hrpos : 0 < (Real.sin (t * Real.pi)) ^ (-(A / Real.pi)) :=
      Real.rpow_pos_of_pos hsint_pos _
    have hsinA : 0 < Real.sin (t * A) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hvalid.pos₁)
        (lt_trans (by nlinarith [hvalid.pos₁]) hvalid.lt_pi₁)
    exact (mul_pos hrpos hsinA).ne'
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (z ^ (((2 * Real.pi) / (2 * A) : ℝ) : ℂ)).im)
      (asymptoticLimitPoint A t) :=
    Complex.continuous_im.continuousAt.comp
      (continuousAt_cpow_const hslit)
  have him_lim := hcont.tendsto.comp hz_lim
  rwa [asymptoticLimitPoint_cpow_im hvalid.pos₁ hvalid.lt_pi₁ ht0 ht1] at him_lim

/-! ### Explicit Cartesian Equations for Right Angle and 60-Degree Angle -/

/-- For a right angle `A = \tau / 4 = \pi / 2`, the asymptotic curve
`\mathrm{Im}(z^{\tau/(2A)}) = 1` is the rectangular hyperbola `2xy = 1`. -/
theorem asymptotic_curve_right_angle (z : ℂ) :
    (z ^ (((2 * Real.pi) / (2 * (Real.pi / 2)) : ℝ) : ℂ)).im = 1 ↔
      2 * z.re * z.im = 1 := by
  have hexp : ((2 * Real.pi) / (2 * (Real.pi / 2)) : ℝ) = ((2 : ℕ) : ℝ) := by
    push_cast; field_simp [Real.pi_pos.ne']
  rw [hexp, Complex.ofReal_natCast, Complex.cpow_natCast, sq, Complex.mul_im]
  constructor <;> intro h <;> linarith

/-- For a 60-degree angle `A = \tau / 6 = \pi / 3`, the asymptotic curve
`\mathrm{Im}(z^{\tau/(2A)}) = 1` is the "monkey hyperbola" `3x^2 y - y^3 = 1`. -/
theorem asymptotic_curve_sixty_deg (z : ℂ) :
    (z ^ (((2 * Real.pi) / (2 * (Real.pi / 3)) : ℝ) : ℂ)).im = 1 ↔
      3 * z.re ^ 2 * z.im - z.im ^ 3 = 1 := by
  have hexp : ((2 * Real.pi) / (2 * (Real.pi / 3)) : ℝ) = ((3 : ℕ) : ℝ) := by
    push_cast; field_simp [Real.pi_pos.ne']
  rw [hexp, Complex.ofReal_natCast, Complex.cpow_natCast, pow_three, Complex.mul_im,
    Complex.mul_re, Complex.mul_im]
  constructor <;> intro h <;> linarith

end Papers.arxiv_1804_04024
