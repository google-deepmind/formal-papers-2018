module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meurig T. Gallagher, Debajyoti Choudhuri,
   David J. Smith, "Sharp quadrature error bounds for the nearest-neighbor discretization of the
   regularized stokeslet boundary integral equation", arXiv:1806.01560 (v1),
   https://arxiv.org/abs/1806.01560. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1806_01560.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Quadrature Error Bounds for the Nearest-Neighbor Regularized Stokeslet Method

This module formalizes the radial near-singular kernel derivative bounds, mean-value estimates,
single- and multi-annulus radial quadrature error bounds on `[0, 1]`, neglected inner-disk integral
evaluation, and regime error bounds for the nearest-neighbor discretization of the three-dimensional
regularized stokeslet boundary integral equation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1806_01560.hasDerivAt_nearSingularKernel`: exact radial derivative of
  `nearSingularKernel ε`.
- `Papers.arxiv_1806_01560.abs_deriv_nearSingularKernel_le_global`: sharp global derivative bound
  `2 / (3 * √3) * ε ^ (-2 : ℝ)`.
- `Papers.arxiv_1806_01560.abs_deriv_nearSingularKernel_le_of_ge`: monotone decay derivative bound
  `|K^ε'(r)| ≤ |K^ε'(a)| ≤ a ^ (-2 : ℝ)` on `[a, ∞)` for `a ≥ ε / √2`.
- `Papers.arxiv_1806_01560.abs_deriv_nearSingularKernel_le_inv_sq`: `ε`-independent far-field
  derivative bound `|K^ε'(r)| ≤ a ^ (-2 : ℝ)` for all `0 < a ≤ r`.
- `Papers.arxiv_1806_01560.abs_nearSingularKernel_sub_le`: mean-value Lipschitz estimate for
  `nearSingularKernel ε` on `[a, b]`.
- `Papers.arxiv_1806_01560.annular_quadrature_cell_error_le` and
  `Papers.arxiv_1806_01560.multi_annulus_quadrature_error_le`: single- and multi-annulus radial
  quadrature error bounds.
- `Papers.arxiv_1806_01560.innerDiskKernelIntegral_eq` and
  `Papers.arxiv_1806_01560.innerDiskKernelIntegral_le`: exact evaluation and `2 * π * δ` bound for
  the neglected inner-disk integral (Equation (11)).
- `Papers.arxiv_1806_01560.erratum_eq11_unit_upper_limit_ne`: counterexample to the printed upper
  radial limit `1` in Equation (11).
- `Papers.arxiv_1806_01560.previous_three_region_bound`: full-disk `[0, 1]` three-region quadrature
  error estimate parametrized by `h_f ∈ (ε, 1)` (Section 2.1).
- `Papers.arxiv_1806_01560.disjoint_first_annulus_bound`,
  `Papers.arxiv_1806_01560.disjoint_nth_annulus_bound`,
  `Papers.arxiv_1806_01560.disjoint_quadrature_error_bound`, and
  `Papers.arxiv_1806_01560.disjoint_total_error_bound`: full-disk `[0, 1]` disjoint-case (`δ > 0`)
  annular, quadrature, and total error bounds `E_1` (Section 2.2, Equation (12)).
- `Papers.arxiv_1806_01560.contained_nth_annulus_bound`,
  `Papers.arxiv_1806_01560.contained_param_quadrature_error_bound`,
  `Papers.arxiv_1806_01560.contained_param_error_bound`,
  `Papers.arxiv_1806_01560.contained_optimal_param_eq`,
  `Papers.arxiv_1806_01560.contained_quadrature_error_bound`, and
  `Papers.arxiv_1806_01560.contained_total_error_bound`: full-disk `[0, 1]` contained-case (`δ = 0`)
  parameterized and optimal (`λ = √(ε h_q)`) error bounds `E_2` (Section 2.3, Equations (13)–(14)).
- `Papers.arxiv_1806_01560.general_mixed_error_bound`: combined disjoint and contained full-disk
  error bound proportional to `E_1 + E_2` (Section 3, Section 5.3).

## Source correspondence

- `main_v4.tex` (`arXiv:1806.01560v1`):
  - Section 2.1 (lines 114–120): `hasDerivAt_nearSingularKernel`,
    `abs_deriv_nearSingularKernel_le_global`, `abs_deriv_nearSingularKernel_le_of_ge`,
    `abs_deriv_nearSingularKernel_le_inv_sq`, `abs_nearSingularKernel_sub_le`,
    `annular_quadrature_cell_error_le`, `multi_annulus_quadrature_error_le`,
    `previous_three_region_bound`.
  - Section 2.2 (lines 123–138), Equation (11) (line 126), Equation (12) (line 136):
    `innerDiskKernelIntegral_eq`, `innerDiskKernelIntegral_le`, `erratum_eq11_unit_upper_limit_ne`,
    `disjoint_first_annulus_bound`, `disjoint_nth_annulus_bound`,
    `disjoint_quadrature_error_bound`, `disjoint_total_error_bound`.
  - Section 2.3 (lines 140–150), Equations (13)–(14) (lines 143, 147):
    `contained_nth_annulus_bound`, `contained_param_quadrature_error_bound`,
    `contained_param_error_bound`, `contained_optimal_param_eq`,
    `contained_quadrature_error_bound`, `contained_total_error_bound`.
  - Section 3 (line 215) and Section 5.3 (line 323): `general_mixed_error_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_01560

/-! ### Helper lemmas for radial square roots, derivatives, and partitions -/

private lemma add_sq_pos {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 < r ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hε.ne')

private lemma sqrt_add_sq_pos {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 < Real.sqrt (r ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (add_sq_pos hε r)

private lemma hasDerivAt_sqrt_add_sq {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + ε ^ 2))
      (r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt x)
      (1 / (2 * Real.sqrt (r ^ 2 + ε ^ 2))) (r ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_sqrt (add_sq_pos hε r).ne'
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + ε ^ 2))
      (1 / (2 * Real.sqrt (r ^ 2 + ε ^ 2)) * (2 * r)) r := h2.comp r h1
  convert h3 using 1
  have hs : Real.sqrt (r ^ 2 + ε ^ 2) ≠ 0 := (sqrt_add_sq_pos hε r).ne'
  field_simp

private lemma continuous_nearSingularKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (nearSingularKernel ε) := by
  have hfun : nearSingularKernel ε = fun r ↦ (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ := by
    ext r
    exact nearSingularKernel_def ε r
  rw [hfun]
  refine Continuous.inv₀ ?_ (fun r ↦ (sqrt_add_sq_pos hε r).ne')
  exact Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)

private lemma two_div_three_sqrt_three_le_one : 2 / (3 * Real.sqrt 3) ≤ 1 := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : 0 < 3 * Real.sqrt 3 := by positivity
  rw [div_le_one hpos]
  linarith

private lemma sum_range_eq_sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {K : ℕ} (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) :
    ∑ k ∈ Finset.range (idx K), f k =
      ∑ j ∈ Finset.range K, ∑ t ∈ Finset.range (idx (j + 1) - idx j), f (idx j + t) := by
  induction K with
  | zero => simp [hidx0]
  | succ K ih =>
    have hle : idx K ≤ idx (K + 1) := hidx_mono (Nat.le_succ K)
    rw [Finset.sum_range_succ, ← ih]
    conv_lhs => rw [← Nat.add_sub_of_le hle]
    rw [Finset.sum_range_add]

private lemma pos_of_partition_step_le {a b hq : ℝ} (hab : a < b)
    {m : ℕ} (p : ℕ → ℝ) (hp0 : p 0 = a) (hpm : p m = b)
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq) :
    0 < hq := by
  have hsum : ∑ k ∈ Finset.range m, (p (k + 1) - p k) = b - a := by
    rw [Finset.sum_range_sub p m, hp0, hpm]
  have hle : b - a ≤ (m : ℝ) * hq := by
    calc
      b - a = ∑ k ∈ Finset.range m, (p (k + 1) - p k) := hsum.symm
      _ ≤ ∑ _k ∈ Finset.range m, hq := Finset.sum_le_sum hhq
      _ = (m : ℝ) * hq := by simp
  have hm_ne : m ≠ 0 := by
    intro hm0
    subst hm0
    simp at hle
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  by_contra hhq_le
  push Not at hhq_le
  nlinarith

/-! ### Radial kernel derivative and mean-value bounds -/

/-- The near-singular radial kernel `K^ε(r) = (r^2 + ε^2)^{-1/2}` is differentiable everywhere for
`ε > 0`, with derivative `-r (r^2 + ε^2)^{-3/2}`. -/
theorem hasDerivAt_nearSingularKernel {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (nearSingularKernel ε) (-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3) r := by
  have hfun : nearSingularKernel ε = fun x ↦ (Real.sqrt (x ^ 2 + ε ^ 2))⁻¹ := by
    ext x
    exact nearSingularKernel_def ε x
  rw [hfun]
  have hs : Real.sqrt (r ^ 2 + ε ^ 2) ≠ 0 := (sqrt_add_sq_pos hε r).ne'
  convert (hasDerivAt_sqrt_add_sq hε r).inv hs using 1
  field_simp

/-- Sharp global bound `|K^ε'(r)| ≤ (2 / (3√3)) ε^{-2}` for all `r ∈ ℝ` and `ε > 0`. -/
theorem abs_deriv_nearSingularKernel_le_global {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ 2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ) := by
  have hs_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := sqrt_add_sq_pos hε r
  have hs_sq : Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (add_sq_pos hε r).le
  have hrpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε.le, Real.rpow_two]
  rw [hrpow]
  have h_lhs_nonneg : 0 ≤ |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| := abs_nonneg _
  have h_rhs_nonneg : 0 ≤ 2 / (3 * Real.sqrt 3) * (ε ^ 2)⁻¹ := by positivity
  rw [← sq_le_sq₀ h_lhs_nonneg h_rhs_nonneg, sq_abs]
  have h_lhs_sq : (-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2 =
      r ^ 2 / (r ^ 2 + ε ^ 2) ^ 3 := by
    calc
      (-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2
          = r ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2) ^ 2) ^ 3 := by ring
      _ = r ^ 2 / (r ^ 2 + ε ^ 2) ^ 3 := by rw [hs_sq]
  have h_rhs_sq : (2 / (3 * Real.sqrt 3) * (ε ^ 2)⁻¹) ^ 2 = 4 / (27 * ε ^ 4) := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (2 / (3 * Real.sqrt 3) * (ε ^ 2)⁻¹) ^ 2
          = 4 / (9 * Real.sqrt 3 ^ 2 * ε ^ 4) := by ring
      _ = 4 / (27 * ε ^ 4) := by rw [hs3]; ring
  rw [h_lhs_sq, h_rhs_sq, div_le_div_iff₀ (pow_pos (add_sq_pos hε r) 3) (by positivity)]
  have h_amgm : 0 ≤ (2 * r ^ 2 - ε ^ 2) ^ 2 * (r ^ 2 + 4 * ε ^ 2) := by positivity
  linarith [show 4 * (r ^ 2 + ε ^ 2) ^ 3 - r ^ 2 * (27 * ε ^ 4) =
    (2 * r ^ 2 - ε ^ 2) ^ 2 * (r ^ 2 + 4 * ε ^ 2) by ring]

/-- Beyond the inflection point `a ≥ ε / √2`, the magnitude `|K^ε'(r)|` is decreasing on
`[a, ∞)` and bounded by `|K^ε'(a)| ≤ a^{-2}`. -/
theorem abs_deriv_nearSingularKernel_le_of_ge {ε a r : ℝ} (hε : 0 < ε)
    (ha : ε / Real.sqrt 2 ≤ a) (har : a ≤ r) :
    |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3 ∧
      a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3 ≤ a ^ (-2 : ℝ) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha_pos : 0 < a := lt_of_lt_of_le (div_pos hε hs2_pos) ha
  have hr_pos : 0 < r := lt_of_lt_of_le ha_pos har
  have h_eps_le : ε ^ 2 ≤ 2 * a ^ 2 := by
    have h1 : ε ≤ a * Real.sqrt 2 := (div_le_iff₀ hs2_pos).mp ha
    have h2 : ε ^ 2 ≤ (a * Real.sqrt 2) ^ 2 := (sq_le_sq₀ hε.le (by positivity)).mpr h1
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (a * Real.sqrt 2) ^ 2 = 2 * a ^ 2 := by
      calc
        (a * Real.sqrt 2) ^ 2 = a ^ 2 * Real.sqrt 2 ^ 2 := by ring
        _ = 2 * a ^ 2 := by rw [hs2]; ring
    linarith
  have hsa_pos : 0 < Real.sqrt (a ^ 2 + ε ^ 2) := sqrt_add_sq_pos hε a
  have hsr_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := sqrt_add_sq_pos hε r
  have hsa_sq : Real.sqrt (a ^ 2 + ε ^ 2) ^ 2 = a ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (add_sq_pos hε a).le
  have hsr_sq : Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (add_sq_pos hε r).le
  refine ⟨?_, ?_⟩
  · have h_lhs_nonneg : 0 ≤ |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| := abs_nonneg _
    have h_rhs_nonneg : 0 ≤ a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3 := by positivity
    rw [← sq_le_sq₀ h_lhs_nonneg h_rhs_nonneg, sq_abs]
    have h_lhs_sq : (-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2 =
        r ^ 2 / (r ^ 2 + ε ^ 2) ^ 3 := by
      calc
        (-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2
            = r ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2) ^ 2) ^ 3 := by ring
        _ = r ^ 2 / (r ^ 2 + ε ^ 2) ^ 3 := by rw [hsr_sq]
    have h_rhs_sq : (a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2 =
        a ^ 2 / (a ^ 2 + ε ^ 2) ^ 3 := by
      calc
        (a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3) ^ 2
            = a ^ 2 / (Real.sqrt (a ^ 2 + ε ^ 2) ^ 2) ^ 3 := by ring
        _ = a ^ 2 / (a ^ 2 + ε ^ 2) ^ 3 := by rw [hsa_sq]
    rw [h_lhs_sq, h_rhs_sq,
      div_le_div_iff₀ (pow_pos (add_sq_pos hε r) 3) (pow_pos (add_sq_pos hε a) 3)]
    have hRA : 0 ≤ r ^ 2 - a ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ ha_pos.le hr_pos.le).mpr har)
    have hA : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hR : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hE : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h2AE : 0 ≤ 2 * a ^ 2 - ε ^ 2 := sub_nonneg.mpr h_eps_le
    have h_poly : 0 ≤ (r ^ 2 - a ^ 2) *
        (a ^ 2 * r ^ 2 * (r ^ 2 - a ^ 2) +
          a ^ 2 * (r ^ 2 - a ^ 2) * (2 * a ^ 2 + 3 * ε ^ 2) +
          (2 * a ^ 2 - ε ^ 2) * (a ^ 2 + ε ^ 2) ^ 2) := by positivity
    linarith [show a ^ 2 * (r ^ 2 + ε ^ 2) ^ 3 - r ^ 2 * (a ^ 2 + ε ^ 2) ^ 3 =
      (r ^ 2 - a ^ 2) *
        (a ^ 2 * r ^ 2 * (r ^ 2 - a ^ 2) +
          a ^ 2 * (r ^ 2 - a ^ 2) * (2 * a ^ 2 + 3 * ε ^ 2) +
          (2 * a ^ 2 - ε ^ 2) * (a ^ 2 + ε ^ 2) ^ 2) by ring]
  · rw [Real.rpow_neg ha_pos.le, Real.rpow_two]
    have h_le : a ≤ Real.sqrt (a ^ 2 + ε ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq ha_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have h_inv : (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos h_le
    calc
      a * (Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ ^ 3 ≤ a * (a⁻¹) ^ 3 := by gcongr
      _ = (a ^ 2)⁻¹ := by field_simp

/-- `ε`-independent radial derivative bound: for every `ε : ℝ` and all `0 < a ≤ r`,
`|K^ε'(r)| ≤ r^{-2} ≤ a^{-2}`, regardless of the relative sizes of `a` and `ε`. -/
theorem abs_deriv_nearSingularKernel_le_inv_sq (ε : ℝ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ a ^ (-2 : ℝ) := by
  have hr : 0 < r := lt_of_lt_of_le ha har
  have hsqrt_ge : r ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hpow_le : (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3 ≤ r⁻¹ ^ 3 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hsqrt_ge) 3
  have habs : |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| =
      r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos hr, abs_of_nonneg (by positivity)]
  rw [habs, Real.rpow_neg ha.le, Real.rpow_two]
  calc
    r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3 ≤ r * r⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_left hpow_le hr.le
    _ = (r ^ 2)⁻¹ := by field_simp
    _ ≤ (a ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le har 2)

/-- Mean-value Lipschitz bound `|K^ε(r₁) - K^ε(r₂)| ≤ M₁ |r₁ - r₂|` on `[a, b]`. -/
theorem abs_nearSingularKernel_sub_le {ε a b M₁ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ r ∈ Set.Icc a b, |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M₁)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Icc a b) (hr₂ : r₂ ∈ Set.Icc a b) :
    |nearSingularKernel ε r₁ - nearSingularKernel ε r₂| ≤ M₁ * |r₁ - r₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hasDerivAt_nearSingularKernel hε r).hasDerivWithinAt)
    (fun r hr ↦ by simpa [Real.norm_eq_abs] using hM₁ r hr)
    (convex_Icc a b) hr₂ hr₁
  simpa [Real.norm_eq_abs] using h

/-! ### Single- and multi-annulus radial quadrature error and neglected inner-disk integral -/

/-- Radial cell quadrature error bound on an annulus `[a, b]` partitioned into `m` radial cells
`[p k, p (k + 1)]` of radial width at most `h_q`: if `|K^ε'(r)| ≤ M₁` on `[a, b]`, then the
area-weighted quadrature error is bounded by `π (b^2 - a^2) M₁ h_q`. -/
theorem annular_quadrature_cell_error_le {ε a b M₁ hq : ℝ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hM₁ : ∀ r ∈ Set.Icc a b, |-r * (Real.sqrt (r ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M₁)
    {m : ℕ} (p : ℕ → ℝ) (hp_mono : Monotone p)
    (hp0 : p 0 = a) (hpm : p m = b)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in a..b, nearSingularKernel ε u * u| ≤
      Real.pi * (b ^ 2 - a ^ 2) * M₁ * hq := by
  have hM₁_nonneg : 0 ≤ M₁ :=
    le_trans (abs_nonneg _) (hM₁ a ⟨le_rfl, hab⟩)
  have hp_sub_Icc : ∀ k ∈ Finset.range m, Set.Icc (p k) (p (k + 1)) ⊆ Set.Icc a b := by
    intro k hk u hu
    have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
    refine ⟨?_, ?_⟩
    · calc
        a = p 0 := hp0.symm
        _ ≤ p k := hp_mono (Nat.zero_le k)
        _ ≤ u := hu.1
    · calc
        u ≤ p (k + 1) := hu.2
        _ ≤ p m := hp_mono hkm
        _ = b := hpm
  have hcont_g : Continuous (fun u : ℝ ↦ nearSingularKernel ε u * u) :=
    (continuous_nearSingularKernel hε).mul continuous_id
  have h_outer :
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in a..b, nearSingularKernel ε u * u =
        2 * Real.pi * ∫ u in a..b, nearSingularKernel ε u * u := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h_split_g :
      ∫ u in a..b, nearSingularKernel ε u * u =
        ∑ k ∈ Finset.range m, ∫ u in p k..p (k + 1), nearSingularKernel ε u * u := by
    rw [← hp0, ← hpm]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hcont_g.intervalIntegrable _ _)
  have h_cell : ∀ k ∈ Finset.range m,
      |w k * nearSingularKernel ε (r k) -
        2 * Real.pi * ∫ u in p k..p (k + 1), nearSingularKernel ε u * u| ≤
          w k * M₁ * hq := by
    intro k hk
    have hpk_le : p k ≤ p (k + 1) := hp_mono (Nat.le_succ k)
    have hrk_ab : r k ∈ Set.Icc a b := hp_sub_Icc k hk (hr k hk)
    have hw_mul : w k * nearSingularKernel ε (r k) =
        2 * Real.pi * ∫ u in p k..p (k + 1), nearSingularKernel ε (r k) * u := by
      rw [hw k hk, mul_assoc, mul_comm (∫ u in p k..p (k + 1), u),
        ← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable (fun u ↦ nearSingularKernel ε (r k) * u)
        MeasureTheory.volume (p k) (p (k + 1)) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u ↦ nearSingularKernel ε u * u)
        MeasureTheory.volume (p k) (p (k + 1)) :=
      hcont_g.intervalIntegrable _ _
    have h_diff :
        w k * nearSingularKernel ε (r k) -
          2 * Real.pi * ∫ u in p k..p (k + 1), nearSingularKernel ε u * u =
        2 * Real.pi * ∫ u in p k..p (k + 1),
          (nearSingularKernel ε (r k) - nearSingularKernel ε u) * u := by
      rw [hw_mul, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
      refine congrArg (2 * Real.pi * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
      ring
    rw [h_diff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h_ptwise : ∀ u ∈ Set.Icc (p k) (p (k + 1)),
        |(nearSingularKernel ε (r k) - nearSingularKernel ε u) * u| ≤ (M₁ * hq) * u := by
      intro u hu
      have hu_ab : u ∈ Set.Icc a b := hp_sub_Icc k hk hu
      have hu_nonneg : 0 ≤ u := le_trans ha hu_ab.1
      rw [abs_mul, abs_of_nonneg hu_nonneg]
      have h_lip := abs_nearSingularKernel_sub_le hε hM₁ hrk_ab hu_ab
      have h_dist : |r k - u| ≤ hq := by
        rw [abs_le]
        constructor <;> linarith [(hr k hk).1, (hr k hk).2, hu.1, hu.2, hhq k hk]
      have h_bound : |nearSingularKernel ε (r k) - nearSingularKernel ε u| ≤ M₁ * hq :=
        le_trans h_lip (mul_le_mul_of_nonneg_left h_dist hM₁_nonneg)
      exact mul_le_mul_of_nonneg_right h_bound hu_nonneg
    have h_int_abs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun u ↦ (nearSingularKernel ε (r k) - nearSingularKernel ε u) * u)
      (μ := MeasureTheory.volume) hpk_le
    have hint_diff : IntervalIntegrable
        (fun u ↦ (nearSingularKernel ε (r k) - nearSingularKernel ε u) * u)
        MeasureTheory.volume (p k) (p (k + 1)) := by
      simpa only [sub_mul] using hint1.sub hint2
    have h_int_mono := intervalIntegral.integral_mono_on
      (f := fun u ↦ |(nearSingularKernel ε (r k) - nearSingularKernel ε u) * u|)
      (g := fun u ↦ M₁ * hq * u)
      hpk_le hint_diff.abs
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      h_ptwise
    calc
      2 * Real.pi *
          |∫ u in p k..p (k + 1),
            (nearSingularKernel ε (r k) - nearSingularKernel ε u) * u|
          ≤ 2 * Real.pi *
              ∫ u in p k..p (k + 1), (M₁ * hq) * u := by
            gcongr
            exact le_trans h_int_abs h_int_mono
      _ = w k * M₁ * hq := by
            rw [intervalIntegral.integral_const_mul, hw k hk]
            ring
  have h_sum_w : ∑ k ∈ Finset.range m, w k = Real.pi * (b ^ 2 - a ^ 2) := by
    have h1 : ∑ k ∈ Finset.range m, w k =
        2 * Real.pi * ∑ k ∈ Finset.range m, ∫ u in p k..p (k + 1), u := by
      rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
    have hid : ∫ u in a..b, u = b ^ 2 / 2 - a ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ u ^ 2 / 2) (f' := fun u : ℝ ↦ u)
        (fun x _ ↦ by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1
          simp)
        (continuous_id.intervalIntegrable a b)
    rw [h1, intervalIntegral.sum_integral_adjacent_intervals (f := fun u : ℝ ↦ u)
      (fun k _ ↦ continuous_id.intervalIntegrable _ _), hp0, hpm, hid]
    ring
  rw [h_outer, h_split_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range m, (w k * nearSingularKernel ε (r k) -
        2 * Real.pi * ∫ u in p k..p (k + 1), nearSingularKernel ε u * u)|
        ≤ ∑ k ∈ Finset.range m, |w k * nearSingularKernel ε (r k) -
            2 * Real.pi * ∫ u in p k..p (k + 1), nearSingularKernel ε u * u| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, w k * M₁ * hq := Finset.sum_le_sum h_cell
    _ = (∑ k ∈ Finset.range m, w k) * M₁ * hq := by
          simp_rw [mul_assoc]
          rw [← Finset.sum_mul]
    _ = Real.pi * (b ^ 2 - a ^ 2) * M₁ * hq := by rw [h_sum_w]

/-- Composite multi-annulus radial quadrature error bound over `K` adjacent annuli
`[R j, R (j + 1)]` (`j = 0, ..., K - 1`) covering `[R 0, R K]`: composes
`annular_quadrature_cell_error_le` across all `K` annuli for any radial partition `p` aligned with
the annulus endpoints `R j = p (idx j)`. -/
theorem multi_annulus_quadrature_error_le {ε hq : ℝ} (hε : 0 < ε)
    {K m : ℕ} (R : ℕ → ℝ) (hR0 : 0 ≤ R 0)
    (M : ℕ → ℝ)
    (hM : ∀ j ∈ Finset.range K, ∀ u ∈ Set.Icc (R j) (R (j + 1)),
      |-u * (Real.sqrt (u ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M j)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxK : idx K = m)
    (halign : ∀ j ≤ K, p (idx j) = R j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in R 0..R K, nearSingularKernel ε u * u| ≤
      ∑ j ∈ Finset.range K, Real.pi * (R (j + 1) ^ 2 - R j ^ 2) * M j * hq := by
  have hcont_g : Continuous (fun u : ℝ ↦ nearSingularKernel ε u * u) :=
    (continuous_nearSingularKernel hε).mul continuous_id
  have hsum_quad :
      ∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) =
        ∑ j ∈ Finset.range K,
          ∑ t ∈ Finset.range (idx (j + 1) - idx j),
            w (idx j + t) * nearSingularKernel ε (r (idx j + t)) := by
    rw [← hidxK]
    exact sum_range_eq_sum_blocks (fun k ↦ w k * nearSingularKernel ε (r k)) idx hidx_mono hidx0
  have hint_split :
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in R 0..R K, nearSingularKernel ε u * u =
        ∑ j ∈ Finset.range K,
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in R j..R (j + 1), nearSingularKernel ε u * u := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← Finset.mul_sum,
      intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hcont_g.intervalIntegrable _ _)]
  rw [hsum_quad, hint_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjK : j < K := Finset.mem_range.mp hj
  have hR_nonneg : 0 ≤ R j := by
    calc
      0 ≤ R 0 := hR0
      _ = p (idx 0) := (halign 0 (Nat.zero_le K)).symm
      _ ≤ p (idx j) := hp_mono (hidx_mono (Nat.zero_le j))
      _ = R j := halign j hjK.le
  have hR_le : R j ≤ R (j + 1) := by
    rw [← halign j hjK.le, ← halign (j + 1) hjK]
    exact hp_mono (hidx_mono (Nat.le_succ j))
  have hshift_mem : ∀ t ∈ Finset.range (idx (j + 1) - idx j), idx j + t ∈ Finset.range m := by
    intro t ht
    rw [Finset.mem_range] at ht ⊢
    have hle1 : idx j ≤ idx (j + 1) := hidx_mono (Nat.le_succ j)
    have hle2 : idx (j + 1) ≤ m := hidxK ▸ hidx_mono hjK
    omega
  have hpm_j : p (idx j + (idx (j + 1) - idx j)) = R (j + 1) := by
    rw [Nat.add_sub_of_le (hidx_mono (Nat.le_succ j)), halign (j + 1) hjK]
  exact annular_quadrature_cell_error_le hε hR_nonneg hR_le (hM j hj)
    (fun t ↦ p (idx j + t)) (hp_mono.comp fun _ _ h ↦ Nat.add_le_add_left h _)
    (by simpa using halign j hjK.le) hpm_j
    (fun t ↦ r (idx j + t)) (fun t ht ↦ by
      simpa [Nat.add_assoc] using hr (idx j + t) (hshift_mem t ht))
    (fun t ht ↦ by
      simpa [Nat.add_assoc] using hhq (idx j + t) (hshift_mem t ht))
    (fun t ↦ w (idx j + t)) (fun t ht ↦ by
      simpa [Nat.add_assoc] using hw (idx j + t) (hshift_mem t ht))

/-- Exact evaluation of the neglected inner-disk integral (Equation (11))
`∫_0^{2π} ∫_0^δ K^ε(r) r dr dθ = 2π (√(δ^2 + ε^2) - ε)` for `ε > 0` and `δ ≥ 0`. -/
theorem innerDiskKernelIntegral_eq {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..δ, nearSingularKernel ε r * r =
      2 * Real.pi * (Real.sqrt (δ ^ 2 + ε ^ 2) - ε) := by
  have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + ε ^ 2)) (nearSingularKernel ε r * r) r := by
    intro r _
    convert hasDerivAt_sqrt_add_sq hε r using 1
    rw [nearSingularKernel_def]
    ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ nearSingularKernel ε r * r)
      MeasureTheory.volume 0 δ :=
    ((continuous_nearSingularKernel hε).mul continuous_id).intervalIntegrable 0 δ
  have h_inner : ∫ r in (0 : ℝ)..δ, nearSingularKernel ε r * r =
      Real.sqrt (δ ^ 2 + ε ^ 2) - ε := by
    rw [← Set.uIcc_of_le hδ] at hderiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sqrt_sq hε.le]
  rw [h_inner, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Linear upper bound `2π δ` on the neglected inner-disk integral (Equation (11)) for all
`ε > 0` and `δ ≥ 0`. -/
theorem innerDiskKernelIntegral_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..δ, nearSingularKernel ε r * r ≤
      2 * Real.pi * δ := by
  rw [innerDiskKernelIntegral_eq hε hδ]
  have hsqrt : Real.sqrt (δ ^ 2 + ε ^ 2) ≤ δ + ε := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ δ + ε)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  nlinarith

private lemma innerDiskKernelIntegral_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..δ, nearSingularKernel ε r * r := by
  rw [innerDiskKernelIntegral_eq hε hδ]
  have hsqrt : ε ≤ Real.sqrt (δ ^ 2 + ε ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt)

/-- Counterexample showing that replacing the upper radial limit `δ` by `1` in Equation (11) fails
at `δ = 1 / 2`, `ε = 1`. -/
theorem erratum_eq11_unit_upper_limit_ne :
    ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..(1 : ℝ), nearSingularKernel 1 r * r ≠
      2 * Real.pi * (Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) - 1) := by
  rw [innerDiskKernelIntegral_eq zero_lt_one zero_le_one]
  intro h
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) := by
    linarith [mul_left_cancel₀ hpi h]
  have h2 : (1 : ℝ) ^ 2 + 1 ^ 2 = (1 / 2 : ℝ) ^ 2 + 1 ^ 2 := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) h1
    rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
  norm_num at h2

/-! ### Full-disk `[0, 1]` three-region, disjoint, contained, and general error bounds -/

/-- Full-disk `[0, 1]` previous three-region quadrature error bound (Section 2.1): for
`0 < ε < h_f < 1` and any radial quadrature partition of `[0, 1]` aligned with the three regions
`[0, h_f]`, `[h_f, √h_f]`, `[√h_f, 1]` with cell width at most `h_q`, the quadrature error over
`[0, 1]` is bounded by `π (ε^{-2} h_f^2 h_q + h_f^{-1} h_q + h_f^{-1} h_q)`. -/
theorem previous_three_region_bound {ε hf hq : ℝ} (hε : 0 < ε) (hεf : ε < hf) (hhf1 : hf < 1)
    {m : ℕ} (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidx3 : idx 3 = m)
    (halign : ∀ j ≤ 3, p (idx j) = threeRegionRadius hf j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| ≤
      Real.pi * (ε ^ (-2 : ℝ) * hf ^ 2 * hq + hf⁻¹ * hq + hf⁻¹ * hq) := by
  have hhf : 0 < hf := lt_trans hε hεf
  have hsq : Real.sqrt hf ^ 2 = hf := Real.sq_sqrt hhf.le
  have hsqrt_pos : 0 < Real.sqrt hf := Real.sqrt_pos.mpr hhf
  have hhf_lt_sqrt : hf < Real.sqrt hf := by
    have hsq_lt : hf ^ 2 < Real.sqrt hf ^ 2 := by rw [hsq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq_lt
  have hhq_pos : 0 < hq := pos_of_partition_step_le zero_lt_one p
    (by simpa [hidx0] using halign 0 (by omega))
    (by simpa [hidx3] using halign 3 (by omega)) hhq
  let M : ℕ → ℝ := fun j ↦ match j with
    | 0 => 2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)
    | 1 => hf ^ (-2 : ℝ)
    | _ => (Real.sqrt hf) ^ (-2 : ℝ)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hε_div : ε / Real.sqrt 2 ≤ hf := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hM : ∀ j ∈ Finset.range 3, ∀ u ∈ Set.Icc (threeRegionRadius hf j)
      (threeRegionRadius hf (j + 1)),
      |-u * (Real.sqrt (u ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M j := by
    intro j hj u hu
    have hj3 : j < 3 := Finset.mem_range.mp hj
    interval_cases j
    · exact abs_deriv_nearSingularKernel_le_global hε u
    · rw [threeRegionRadius_one] at hu
      exact (abs_deriv_nearSingularKernel_le_of_ge hε hε_div hu.1).1.trans
        (abs_deriv_nearSingularKernel_le_of_ge hε hε_div hu.1).2
    · rw [threeRegionRadius_two] at hu
      have hsqrt_ge : ε / Real.sqrt 2 ≤ Real.sqrt hf := hε_div.trans hhf_lt_sqrt.le
      exact (abs_deriv_nearSingularKernel_le_of_ge hε hsqrt_ge hu.1).1.trans
        (abs_deriv_nearSingularKernel_le_of_ge hε hsqrt_ge hu.1).2
  have hmulti := multi_annulus_quadrature_error_le hε (threeRegionRadius hf) (by simp) M hM
    p hp_mono idx hidx_mono hidx0 hidx3 halign r hr hhq w hw
  have hsum_eval :
      ∑ j ∈ Finset.range 3,
          Real.pi * (threeRegionRadius hf (j + 1) ^ 2 - threeRegionRadius hf j ^ 2) * M j * hq =
        Real.pi * (hf ^ 2 - 0 ^ 2) * (2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)) * hq +
          Real.pi * ((Real.sqrt hf) ^ 2 - hf ^ 2) * hf ^ (-2 : ℝ) * hq +
          Real.pi * (1 ^ 2 - (Real.sqrt hf) ^ 2) * (Real.sqrt hf) ^ (-2 : ℝ) * hq := by
    simp [Finset.sum_range_succ, M]
  have h_reg1 :
      Real.pi * (hf ^ 2 - 0 ^ 2) * (2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)) * hq ≤
        Real.pi * (ε ^ (-2 : ℝ) * hf ^ 2 * hq) := by
    have h_const : 2 / (3 * Real.sqrt 3) ≤ 1 := two_div_three_sqrt_three_le_one
    have h_nonneg : 0 ≤ Real.pi * hf ^ 2 * ε ^ (-2 : ℝ) * hq := by positivity
    calc
      Real.pi * (hf ^ 2 - 0 ^ 2) * (2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)) * hq
          = (2 / (3 * Real.sqrt 3)) * (Real.pi * hf ^ 2 * ε ^ (-2 : ℝ) * hq) := by ring
      _ ≤ 1 * (Real.pi * hf ^ 2 * ε ^ (-2 : ℝ) * hq) :=
          mul_le_mul_of_nonneg_right h_const h_nonneg
      _ = Real.pi * (ε ^ (-2 : ℝ) * hf ^ 2 * hq) := by ring
  have h_reg2 :
      Real.pi * ((Real.sqrt hf) ^ 2 - hf ^ 2) * hf ^ (-2 : ℝ) * hq ≤
        Real.pi * (hf⁻¹ * hq) := by
    rw [hsq, Real.rpow_neg hhf.le, Real.rpow_two]
    have h_area : hf - hf ^ 2 ≤ hf := by nlinarith [sq_nonneg hf]
    have h_nonneg : 0 ≤ Real.pi * (hf ^ 2)⁻¹ * hq := by positivity
    calc
      Real.pi * (hf - hf ^ 2) * (hf ^ 2)⁻¹ * hq
          = (hf - hf ^ 2) * (Real.pi * (hf ^ 2)⁻¹ * hq) := by ring
      _ ≤ hf * (Real.pi * (hf ^ 2)⁻¹ * hq) :=
          mul_le_mul_of_nonneg_right h_area h_nonneg
      _ = Real.pi * (hf⁻¹ * hq) := by field_simp
  have h_reg3 :
      Real.pi * (1 ^ 2 - (Real.sqrt hf) ^ 2) * (Real.sqrt hf) ^ (-2 : ℝ) * hq ≤
        Real.pi * (hf⁻¹ * hq) := by
    rw [Real.rpow_neg (Real.sqrt_nonneg hf), Real.rpow_two, hsq]
    have h_area : 1 ^ 2 - hf ≤ 1 := by linarith
    have h_nonneg : 0 ≤ Real.pi * hf⁻¹ * hq := by positivity
    calc
      Real.pi * (1 ^ 2 - hf) * hf⁻¹ * hq
          = (1 ^ 2 - hf) * (Real.pi * hf⁻¹ * hq) := by ring
      _ ≤ 1 * (Real.pi * hf⁻¹ * hq) :=
          mul_le_mul_of_nonneg_right h_area h_nonneg
      _ = Real.pi * (hf⁻¹ * hq) := by ring
  have hbound :
      Real.pi * (hf ^ 2 - 0 ^ 2) * (2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)) * hq +
        Real.pi * ((Real.sqrt hf) ^ 2 - hf ^ 2) * hf ^ (-2 : ℝ) * hq +
        Real.pi * (1 ^ 2 - (Real.sqrt hf) ^ 2) * (Real.sqrt hf) ^ (-2 : ℝ) * hq ≤
        Real.pi * (ε ^ (-2 : ℝ) * hf ^ 2 * hq + hf⁻¹ * hq + hf⁻¹ * hq) := by
    linarith
  rw [threeRegionRadius_zero, threeRegionRadius_three, hsum_eval] at hmulti
  exact hmulti.trans hbound

/-- First-annulus error bound `π (h_q^2 - δ^2) δ^{-2} h_q ≤ π (h_q / δ)^2 h_q` in the disjoint
regime `0 < δ < h_q` (Section 2.2). -/
theorem disjoint_first_annulus_bound {δ hq : ℝ} (hδ : 0 < δ) (hδq : δ < hq) :
    Real.pi * (hq ^ 2 - δ ^ 2) * δ ^ (-2 : ℝ) * hq ≤ Real.pi * (hq / δ) ^ 2 * hq := by
  have hhq : 0 < hq := lt_trans hδ hδq
  rw [Real.rpow_neg hδ.le, Real.rpow_two]
  have h_area : hq ^ 2 - δ ^ 2 ≤ hq ^ 2 := by nlinarith [sq_nonneg δ]
  have h_nonneg : 0 ≤ Real.pi * (δ ^ 2)⁻¹ * hq := by positivity
  calc
    Real.pi * (hq ^ 2 - δ ^ 2) * (δ ^ 2)⁻¹ * hq
        = (hq ^ 2 - δ ^ 2) * (Real.pi * (δ ^ 2)⁻¹ * hq) := by ring
    _ ≤ hq ^ 2 * (Real.pi * (δ ^ 2)⁻¹ * hq) :=
        mul_le_mul_of_nonneg_right h_area h_nonneg
    _ = Real.pi * (hq / δ) ^ 2 * hq := by field_simp

/-- Geometric annulus error bound `π (h_q^{2 φ_n} - h_q^{2 φ_{n-1}}) h_q^{-2 φ_{n-1}} h_q ≤
π h_q^{1 - 2 / P}` for `2 ≤ n ≤ P + 1` in the disjoint regime (Section 2.2). -/
theorem disjoint_nth_annulus_bound {hq : ℝ} (hhq0 : 0 < hq)
    {P n : ℕ} (hP : 3 < P) (hn1 : 2 ≤ n) :
    Real.pi * ((hq ^ annulusExponent P n) ^ 2 - (hq ^ annulusExponent P (n - 1)) ^ 2) *
        (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq ≤
      Real.pi * hq ^ (1 - 2 / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_exp_diff : annulusExponent P n - annulusExponent P (n - 1) = -1 / (P : ℝ) := by
    rw [annulusExponent_def, annulusExponent_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  have h_area :
      (hq ^ annulusExponent P n) ^ 2 - (hq ^ annulusExponent P (n - 1)) ^ 2 ≤
        (hq ^ annulusExponent P n) ^ 2 := by
    nlinarith [sq_nonneg (hq ^ annulusExponent P (n - 1))]
  have h_nonneg : 0 ≤ Real.pi * (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq := by
    have : 0 < (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hhq0 _) _
    positivity
  have h_rpow :
      (hq ^ annulusExponent P n) ^ 2 * (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq =
        hq ^ (1 - 2 / (P : ℝ)) := by
    have h1 : (hq ^ annulusExponent P n) ^ 2 = hq ^ (2 * annulusExponent P n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhq0.le]
      ring_nf
    have h2 : (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) =
        hq ^ (-2 * annulusExponent P (n - 1)) := by
      rw [← Real.rpow_mul hhq0.le]
      ring_nf
    rw [h1, h2]
    nth_rw 3 [← Real.rpow_one hq]
    rw [← Real.rpow_add hhq0, ← Real.rpow_add hhq0]
    congr 1
    linarith [show 2 * annulusExponent P n + -2 * annulusExponent P (n - 1) + 1 =
      2 * (annulusExponent P n - annulusExponent P (n - 1)) + 1 by ring,
      show 2 * (-1 / (P : ℝ)) + 1 = 1 - 2 / (P : ℝ) by ring]
  calc
    Real.pi * ((hq ^ annulusExponent P n) ^ 2 - (hq ^ annulusExponent P (n - 1)) ^ 2) *
        (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq
        = ((hq ^ annulusExponent P n) ^ 2 - (hq ^ annulusExponent P (n - 1)) ^ 2) *
            (Real.pi * (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq) := by ring
    _ ≤ (hq ^ annulusExponent P n) ^ 2 *
          (Real.pi * (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq) :=
        mul_le_mul_of_nonneg_right h_area h_nonneg
    _ = Real.pi * ((hq ^ annulusExponent P n) ^ 2 *
          (hq ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq) := by ring
    _ = Real.pi * hq ^ (1 - 2 / (P : ℝ)) := by rw [h_rpow]

/-- Full-disk `[0, 1]` disjoint-case radial quadrature error bound (Section 2.2): neglecting the
empty inner disk `[0, δ)` and applying radial quadrature of mesh width at most `h_q` across the
`1 + P` annuli `[δ, h_q]` and `[h_q^{φ_j}, h_q^{φ_{j+1}}]` (`j = 1, ..., P`) gives an
`ε`-independent quadrature error bounded by `2π δ + π (h_q / δ)^2 h_q + P π h_q^{1 - 2 / P}`. -/
theorem disjoint_quadrature_error_bound {ε hq δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδq : δ < hq) {P m : ℕ} (hP : 3 < P)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = disjointAnnulusRadius hq δ P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| ≤
      2 * Real.pi * δ + Real.pi * (hq / δ) ^ 2 * hq +
        (P : ℝ) * (Real.pi * hq ^ (1 - 2 / (P : ℝ))) := by
  have hhq0 : 0 < hq := lt_trans hδ hδq
  have hP0 : P ≠ 0 := by omega
  have hcont_g : Continuous (fun u : ℝ ↦ nearSingularKernel ε u * u) :=
    (continuous_nearSingularKernel hε).mul continuous_id
  have hsplit :
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u =
        (∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..δ, nearSingularKernel ε u * u) +
        (∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in δ..(1 : ℝ), nearSingularKernel ε u * u) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_add]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 δ) (hcont_g.intervalIntegrable δ 1)).symm
  have hinner_abs :
      |∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..δ, nearSingularKernel ε u * u| ≤
        2 * Real.pi * δ := by
    rw [abs_of_nonneg (innerDiskKernelIntegral_nonneg hε hδ.le)]
    exact innerDiskKernelIntegral_le hε hδ.le
  let R : ℕ → ℝ := disjointAnnulusRadius hq δ P
  let M : ℕ → ℝ := fun j ↦ (R j) ^ (-2 : ℝ)
  have hR_pos : ∀ j, 0 < R j := fun j ↦ by
    by_cases hj : j = 0
    · simpa [R, hj] using hδ
    · rw [show R j = hq ^ annulusExponent P j from disjointAnnulusRadius_of_ne_zero hq δ P hj]
      exact Real.rpow_pos_of_pos hhq0 _
  have hM : ∀ j ∈ Finset.range (P + 1), ∀ u ∈ Set.Icc (R j) (R (j + 1)),
      |-u * (Real.sqrt (u ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M j := fun j _ u hu ↦
    abs_deriv_nearSingularKernel_le_inv_sq ε (hR_pos j) hu.1
  have hR0_eq : R 0 = δ := disjointAnnulusRadius_zero hq δ P
  have houter := multi_annulus_quadrature_error_le hε R (hR0_eq ▸ hδ.le) M hM
    p hp_mono idx hidx_mono hidx0 hidxP halign r hr hhq w hw
  have hR_end : R (P + 1) = 1 := disjointAnnulusRadius_succ_self hq δ hP0
  rw [hR0_eq, hR_end] at houter
  have hsum_ann :
      ∑ j ∈ Finset.range (P + 1), Real.pi * (R (j + 1) ^ 2 - R j ^ 2) * M j * hq ≤
        Real.pi * (hq / δ) ^ 2 * hq + (P : ℝ) * (Real.pi * hq ^ (1 - 2 / (P : ℝ))) := by
    rw [Finset.sum_range_succ']
    have hfirst :
        Real.pi * (R 1 ^ 2 - R 0 ^ 2) * M 0 * hq ≤ Real.pi * (hq / δ) ^ 2 * hq := by
      simpa [R, M, disjointAnnulusRadius_zero, disjointAnnulusRadius_one] using
        disjoint_first_annulus_bound hδ hδq
    have hrest :
        ∑ j ∈ Finset.range P, Real.pi * (R (j + 2) ^ 2 - R (j + 1) ^ 2) * M (j + 1) * hq ≤
          (P : ℝ) * (Real.pi * hq ^ (1 - 2 / (P : ℝ))) := by
      calc
        ∑ j ∈ Finset.range P, Real.pi * (R (j + 2) ^ 2 - R (j + 1) ^ 2) * M (j + 1) * hq
            ≤ ∑ _j ∈ Finset.range P, Real.pi * hq ^ (1 - 2 / (P : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hstep := disjoint_nth_annulus_bound hhq0 hP (n := j + 2) (by omega)
              have hR1 : R (j + 1) = hq ^ annulusExponent P (j + 1) :=
                disjointAnnulusRadius_of_ne_zero hq δ P (by omega)
              have hR2 : R (j + 2) = hq ^ annulusExponent P (j + 2) :=
                disjointAnnulusRadius_of_ne_zero hq δ P (by omega)
              simpa [M, hR1, hR2] using hstep
        _ = (P : ℝ) * (Real.pi * hq ^ (1 - 2 / (P : ℝ))) := by simp
    linarith
  have htri :
      |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| ≤
        |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in δ..(1 : ℝ), nearSingularKernel ε u * u| +
        |∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..δ, nearSingularKernel ε u * u| := by
    rw [hsplit, show ∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
        ((∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..δ, nearSingularKernel ε u * u) +
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in δ..(1 : ℝ), nearSingularKernel ε u * u) =
        (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in δ..(1 : ℝ), nearSingularKernel ε u * u) -
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..δ, nearSingularKernel ε u * u by ring]
    exact abs_sub _ _
  linarith

/-- Total disjoint-case error bound (Equation (12)): combining the full-disk `[0, 1]` disjoint
radial quadrature error with regularization error `|e_reg| ≤ ε` and force-discretization error
`|e_force| ≤ h_f` yields a total error bounded by `2π E_1`, valid for all `ε > 0` regardless of
the relative sizes of `δ` and `ε`. -/
theorem disjoint_total_error_bound {ε hf hq δ e_reg e_force : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδq : δ < hq) (hhq1 : hq < 1) {P m : ℕ} (hP : 3 < P)
    (hreg : |e_reg| ≤ ε) (hforce : |e_force| ≤ hf)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = disjointAnnulusRadius hq δ P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |e_reg + e_force +
      (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)| ≤
      2 * Real.pi * disjointErrorBound ε hf hq δ P := by
  rw [disjointErrorBound_def]
  have hhq0 : 0 < hq := lt_trans hδ hδq
  have hhf : 0 ≤ hf := (abs_nonneg e_force).trans hforce
  have hP_ge : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hquad := disjoint_quadrature_error_bound hε hδ hδq hP p hp_mono idx hidx_mono hidx0 hidxP
    halign r hr hhq w hw
  have h_delta_le_first : δ ≤ (hq / δ) ^ 2 * hq := by
    have h_ratio : 1 ≤ hq / δ := (one_le_div hδ).mpr hδq.le
    have h_sq : 1 ≤ (hq / δ) ^ 2 := by nlinarith
    nlinarith
  have h_delta_le_ann : δ ≤ (P : ℝ) * hq ^ (1 - 2 / (P : ℝ)) := by
    have h_exp : 1 - 2 / (P : ℝ) ≤ 1 := by
      have : 0 < 2 / (P : ℝ) := div_pos (by norm_num) hP_pos
      linarith
    have h_rpow : hq ≤ hq ^ (1 - 2 / (P : ℝ)) := by
      nth_rw 1 [← Real.rpow_one hq]
      exact Real.rpow_le_rpow_of_exponent_ge hhq0 hhq1.le h_exp
    have h_rpow_nonneg : 0 ≤ hq ^ (1 - 2 / (P : ℝ)) := Real.rpow_nonneg hhq0.le _
    nlinarith
  have htri :
      |e_reg + e_force +
        (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)| ≤
        |e_reg| + |e_force| +
        |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- Geometric annulus error bound in the contained regime (Section 2.3): for `λ > 0`, `h_q ≥ 0`,
`P > 3`, and `2 ≤ n`, `π (λ^{2 φ_n} - λ^{2 φ_{n-1}}) λ^{-2 φ_{n-1}} h_q ≤ π λ^{-2 / P} h_q`. -/
theorem contained_nth_annulus_bound {lam hq : ℝ} (hlam : 0 < lam) (hhq : 0 ≤ hq)
    {P n : ℕ} (hP : 3 < P) (hn : 2 ≤ n) :
    Real.pi * ((lam ^ annulusExponent P n) ^ 2 - (lam ^ annulusExponent P (n - 1)) ^ 2) *
        (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq ≤
      Real.pi * lam ^ (-2 / (P : ℝ)) * hq := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_exp_diff : annulusExponent P n - annulusExponent P (n - 1) = -1 / (P : ℝ) := by
    rw [annulusExponent_def, annulusExponent_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring
  have h_area :
      (lam ^ annulusExponent P n) ^ 2 - (lam ^ annulusExponent P (n - 1)) ^ 2 ≤
        (lam ^ annulusExponent P n) ^ 2 := by
    nlinarith [sq_nonneg (lam ^ annulusExponent P (n - 1))]
  have h_nonneg : 0 ≤ Real.pi * (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq := by
    have : 0 < (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hlam _) _
    positivity
  have h_rpow :
      (lam ^ annulusExponent P n) ^ 2 * (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) =
        lam ^ (-2 / (P : ℝ)) := by
    have h1 : (lam ^ annulusExponent P n) ^ 2 = lam ^ (2 * annulusExponent P n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      ring_nf
    have h2 : (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) =
        lam ^ (-2 * annulusExponent P (n - 1)) := by
      rw [← Real.rpow_mul hlam.le]
      ring_nf
    rw [h1, h2, ← Real.rpow_add hlam]
    congr 1
    linarith [show 2 * annulusExponent P n + -2 * annulusExponent P (n - 1) =
      2 * (annulusExponent P n - annulusExponent P (n - 1)) by ring,
      show 2 * (-1 / (P : ℝ)) = -2 / (P : ℝ) by ring]
  calc
    Real.pi * ((lam ^ annulusExponent P n) ^ 2 - (lam ^ annulusExponent P (n - 1)) ^ 2) *
        (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq
        = ((lam ^ annulusExponent P n) ^ 2 - (lam ^ annulusExponent P (n - 1)) ^ 2) *
            (Real.pi * (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq) := by ring
    _ ≤ (lam ^ annulusExponent P n) ^ 2 *
          (Real.pi * (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ) * hq) :=
        mul_le_mul_of_nonneg_right h_area h_nonneg
    _ = Real.pi * ((lam ^ annulusExponent P n) ^ 2 *
          (lam ^ annulusExponent P (n - 1)) ^ (-2 : ℝ)) * hq := by ring
    _ = Real.pi * lam ^ (-2 / (P : ℝ)) * hq := by rw [h_rpow]

/-- Full-disk `[0, 1]` parameterized contained-case radial quadrature error bound (Section 2.3):
for any splitting scale `λ ∈ (ε / √2, 1)` and `P > 3`, any radial quadrature partition of `[0, 1]`
aligned with `[0, λ]` and the `P` geometric annuli `[λ^{φ_j}, λ^{φ_{j+1}}]` (`j = 1, ..., P`) of
cell width at most `h_q` satisfies
`|Q - ∫_0^{2π} ∫_0^1 K^ε(u) u du dθ| ≤ π (ε^{-2} λ^2 h_q + P λ^{-2 / P} h_q)`. -/
theorem contained_param_quadrature_error_bound {ε hq lam : ℝ} (hε : 0 < ε)
    (hlam0 : ε / Real.sqrt 2 < lam) (hlam1 : lam < 1) {P m : ℕ} (hP : 3 < P)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = containedAnnulusRadius lam P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| ≤
      Real.pi * (ε ^ (-2 : ℝ) * lam ^ 2 * hq + (P : ℝ) * lam ^ (-2 / (P : ℝ)) * hq) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_pos : 0 < lam := lt_trans (div_pos hε hs2_pos) hlam0
  have hP0 : P ≠ 0 := by omega
  have hhq_pos : 0 < hq := pos_of_partition_step_le zero_lt_one p
    (by simpa [hidx0, containedAnnulusRadius_zero] using halign 0 (Nat.zero_le _))
    (by simpa [hidxP, containedAnnulusRadius_succ_self lam hP0] using halign (P + 1) le_rfl) hhq
  let R : ℕ → ℝ := containedAnnulusRadius lam P
  let M : ℕ → ℝ := fun j ↦
    if j = 0 then 2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ) else (R j) ^ (-2 : ℝ)
  have hM : ∀ j ∈ Finset.range (P + 1), ∀ u ∈ Set.Icc (R j) (R (j + 1)),
      |-u * (Real.sqrt (u ^ 2 + ε ^ 2))⁻¹ ^ 3| ≤ M j := by
    intro j _ u hu
    by_cases hj : j = 0
    · simp only [M, hj, ↓reduceIte]
      exact abs_deriv_nearSingularKernel_le_global hε u
    · simp only [M, hj, ↓reduceIte]
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      have hexp_le : annulusExponent P j ≤ 1 := by
        rw [annulusExponent_def]
        have hnum : (0 : ℝ) ≤ (j : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          linarith
        have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
        have : 0 ≤ ((j : ℝ) - 1) / (P : ℝ) := div_nonneg hnum hP_pos.le
        linarith
      have hlam_le_R : lam ≤ R j := by
        rw [show R j = lam ^ annulusExponent P j from containedAnnulusRadius_of_ne_zero lam P hj]
        nth_rw 1 [← Real.rpow_one lam]
        exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam1.le hexp_le
      have hge : ε / Real.sqrt 2 ≤ R j := hlam0.le.trans hlam_le_R
      exact (abs_deriv_nearSingularKernel_le_of_ge hε hge hu.1).1.trans
        (abs_deriv_nearSingularKernel_le_of_ge hε hge hu.1).2
  have hR0_eq : R 0 = 0 := containedAnnulusRadius_zero lam P
  have hR_end : R (P + 1) = 1 := containedAnnulusRadius_succ_self lam hP0
  have hmulti := multi_annulus_quadrature_error_le hε R (by simp [hR0_eq]) M hM
    p hp_mono idx hidx_mono hidx0 hidxP halign r hr hhq w hw
  rw [hR0_eq, hR_end] at hmulti
  have hsum_ann :
      ∑ j ∈ Finset.range (P + 1), Real.pi * (R (j + 1) ^ 2 - R j ^ 2) * M j * hq ≤
        Real.pi * (ε ^ (-2 : ℝ) * lam ^ 2 * hq + (P : ℝ) * lam ^ (-2 / (P : ℝ)) * hq) := by
    rw [Finset.sum_range_succ']
    have hinner :
        Real.pi * (R 1 ^ 2 - R 0 ^ 2) * M 0 * hq ≤ Real.pi * (ε ^ (-2 : ℝ) * lam ^ 2 * hq) := by
      simp only [R, M, containedAnnulusRadius_zero, containedAnnulusRadius_one, ↓reduceIte]
      have h_const : 2 / (3 * Real.sqrt 3) ≤ 1 := two_div_three_sqrt_three_le_one
      have h_nonneg : 0 ≤ Real.pi * lam ^ 2 * ε ^ (-2 : ℝ) * hq := by positivity
      calc
        Real.pi * (lam ^ 2 - 0 ^ 2) * (2 / (3 * Real.sqrt 3) * ε ^ (-2 : ℝ)) * hq
            = (2 / (3 * Real.sqrt 3)) * (Real.pi * lam ^ 2 * ε ^ (-2 : ℝ) * hq) := by ring
        _ ≤ 1 * (Real.pi * lam ^ 2 * ε ^ (-2 : ℝ) * hq) :=
            mul_le_mul_of_nonneg_right h_const h_nonneg
        _ = Real.pi * (ε ^ (-2 : ℝ) * lam ^ 2 * hq) := by ring
    have hrest :
        ∑ j ∈ Finset.range P, Real.pi * (R (j + 2) ^ 2 - R (j + 1) ^ 2) * M (j + 1) * hq ≤
          (P : ℝ) * (Real.pi * lam ^ (-2 / (P : ℝ)) * hq) := by
      calc
        ∑ j ∈ Finset.range P, Real.pi * (R (j + 2) ^ 2 - R (j + 1) ^ 2) * M (j + 1) * hq
            ≤ ∑ _j ∈ Finset.range P, Real.pi * lam ^ (-2 / (P : ℝ)) * hq := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hstep := contained_nth_annulus_bound hlam_pos hhq_pos.le hP (n := j + 2)
                (by omega)
              have hR1 : R (j + 1) = lam ^ annulusExponent P (j + 1) :=
                containedAnnulusRadius_of_ne_zero lam P (by omega)
              have hR2 : R (j + 2) = lam ^ annulusExponent P (j + 2) :=
                containedAnnulusRadius_of_ne_zero lam P (by omega)
              simpa [M, hR1, hR2] using hstep
        _ = (P : ℝ) * (Real.pi * lam ^ (-2 / (P : ℝ)) * hq) := by simp
    linarith
  exact hmulti.trans hsum_ann

/-- Parameterized contained-case total error bound (Equation (13)) for any splitting scale
`λ ∈ (ε / √2, 1)`: combining the full-disk `[0, 1]` contained quadrature error with
`|e_reg| ≤ ε` and `|e_force| ≤ h_f` yields total error at most
`π * containedParamErrorBound ε hf hq lam P`. -/
theorem contained_param_error_bound {ε hf hq lam e_reg e_force : ℝ} (hε : 0 < ε)
    (hlam0 : ε / Real.sqrt 2 < lam) (hlam1 : lam < 1) {P m : ℕ} (hP : 3 < P)
    (hreg : |e_reg| ≤ ε) (hforce : |e_force| ≤ hf)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = containedAnnulusRadius lam P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |e_reg + e_force +
      (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)| ≤
      Real.pi * containedParamErrorBound ε hf hq lam P := by
  rw [containedParamErrorBound_def]
  have hhf : 0 ≤ hf := (abs_nonneg e_force).trans hforce
  have hquad := contained_param_quadrature_error_bound hε hlam0 hlam1 hP p hp_mono idx hidx_mono
    hidx0 hidxP halign r hr hhq w hw
  have htri :
      |e_reg + e_force +
        (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)| ≤
        |e_reg| + |e_force| +
        |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- Substituting the balancing scale `λ = √(ε h_q)` into `containedParamErrorBound` (Equation (13))
yields the optimal contained error bound `E_2` (Equation (14)). -/
theorem contained_optimal_param_eq {ε hf hq : ℝ} (hε : 0 < ε) (hhq : 0 < hq)
    {P : ℕ} (hP : 3 < P) :
    containedParamErrorBound ε hf hq (Real.sqrt (ε * hq)) P = containedErrorBound ε hf hq P := by
  rw [containedParamErrorBound_def, containedErrorBound_def]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_prod : 0 < ε * hq := mul_pos hε hhq
  have h_term1 : ε ^ (-2 : ℝ) * (Real.sqrt (ε * hq)) ^ 2 * hq = ε⁻¹ * hq ^ 2 := by
    rw [Real.sq_sqrt h_prod.le, Real.rpow_neg hε.le, Real.rpow_two]
    field_simp
  have h_term2 :
      (P : ℝ) * (Real.sqrt (ε * hq)) ^ (-2 / (P : ℝ)) * hq =
        (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_prod.le]
    have h_exp : (1 / 2 : ℝ) * (-2 / (P : ℝ)) = -1 / (P : ℝ) := by field_simp
    rw [h_exp, Real.mul_rpow hε.le hhq.le]
    calc
      (P : ℝ) * (ε ^ (-1 / (P : ℝ)) * hq ^ (-1 / (P : ℝ))) * hq
          = (P : ℝ) * ε ^ (-1 / (P : ℝ)) * (hq ^ (-1 / (P : ℝ)) * hq ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
      _ = (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ)) := by
            rw [← Real.rpow_add hhq]
            congr 2
            ring
  rw [h_term1, h_term2]

/-- Optimal full-disk `[0, 1]` contained-case radial quadrature error bound at `λ = √(ε h_q)`
(Section 2.3, Equation (14)). -/
theorem contained_quadrature_error_bound {ε hq : ℝ} (hε : 0 < ε)
    (hhq0 : ε / 2 < hq) (hhq1 : ε * hq < 1) {P m : ℕ} (hP : 3 < P)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = containedAnnulusRadius (Real.sqrt (ε * hq)) P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u| ≤
      Real.pi * (ε⁻¹ * hq ^ 2 + (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ))) := by
  have hhq_pos : 0 < hq := lt_trans (half_pos hε) hhq0
  have hlam0 : ε / Real.sqrt 2 < Real.sqrt (ε * hq) := by
    have h_sq_lt : (ε / Real.sqrt 2) ^ 2 < Real.sqrt (ε * hq) ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hε hhq_pos).le, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h_sq_lt
  have hlam1 : Real.sqrt (ε * hq) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (mul_pos hε hhq_pos).le hhq1
  have hparam := contained_param_quadrature_error_bound hε hlam0 hlam1 hP p hp_mono idx hidx_mono
    hidx0 hidxP halign r hr hhq w hw
  have heq := contained_optimal_param_eq (hf := 0) hε hhq_pos hP
  rw [containedParamErrorBound_def, containedErrorBound_def] at heq
  have hterms :
      ε ^ (-2 : ℝ) * Real.sqrt (ε * hq) ^ 2 * hq +
          (P : ℝ) * Real.sqrt (ε * hq) ^ (-2 / (P : ℝ)) * hq =
        ε⁻¹ * hq ^ 2 + (P : ℝ) * ε ^ (-1 / (P : ℝ)) * hq ^ (1 - 1 / (P : ℝ)) := by
    linarith
  rwa [hterms] at hparam

/-- Optimal contained-case total error bound at `λ = √(ε h_q)` (Equation (14)), bounded by
`π E_2`: combines the full-disk `[0, 1]` contained quadrature error with `|e_reg| ≤ ε` and
`|e_force| ≤ h_f`. -/
theorem contained_total_error_bound {ε hf hq e_reg e_force : ℝ} (hε : 0 < ε)
    (hhq0 : ε / 2 < hq) (hhq1 : ε * hq < 1) {P m : ℕ} (hP : 3 < P)
    (hreg : |e_reg| ≤ ε) (hforce : |e_force| ≤ hf)
    (p : ℕ → ℝ) (hp_mono : Monotone p)
    (idx : ℕ → ℕ) (hidx_mono : Monotone idx) (hidx0 : idx 0 = 0) (hidxP : idx (P + 1) = m)
    (halign : ∀ j ≤ P + 1, p (idx j) = containedAnnulusRadius (Real.sqrt (ε * hq)) P j)
    (r : ℕ → ℝ) (hr : ∀ k ∈ Finset.range m, r k ∈ Set.Icc (p k) (p (k + 1)))
    (hhq : ∀ k ∈ Finset.range m, p (k + 1) - p k ≤ hq)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.range m, w k = 2 * Real.pi * ∫ u in p k..p (k + 1), u) :
    |e_reg + e_force +
      (∑ k ∈ Finset.range m, w k * nearSingularKernel ε (r k) -
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)| ≤
      Real.pi * containedErrorBound ε hf hq P := by
  have hhq_pos : 0 < hq := lt_trans (half_pos hε) hhq0
  have hlam0 : ε / Real.sqrt 2 < Real.sqrt (ε * hq) := by
    have h_sq_lt : (ε / Real.sqrt 2) ^ 2 < Real.sqrt (ε * hq) ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hε hhq_pos).le, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h_sq_lt
  have hlam1 : Real.sqrt (ε * hq) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (mul_pos hε hhq_pos).le hhq1
  rw [← contained_optimal_param_eq hε hhq_pos hP]
  exact contained_param_error_bound hε hlam0 hlam1 hP hreg hforce p hp_mono idx hidx_mono
    hidx0 hidxP halign r hr hhq w hw

/-- General/mixed regime error bound (Section 3, line 215; Section 5.3, line 323): composing the
full-disk `[0, 1]` disjoint-component error (`E_1`) and contained-component error (`E_2`) bounds
the combined error by `2π (E_1 + E_2)`. -/
theorem general_mixed_error_bound {ε hf hq δ e_reg₁ e_force₁ e_reg₂ e_force₂ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδq : δ < hq) (hhq1 : hq < 1) (hhq_cont : ε / 2 < hq) (hεhq : ε * hq < 1)
    {P m₁ m₂ : ℕ} (hP : 3 < P)
    (hreg₁ : |e_reg₁| ≤ ε) (hforce₁ : |e_force₁| ≤ hf)
    (hreg₂ : |e_reg₂| ≤ ε) (hforce₂ : |e_force₂| ≤ hf)
    (p₁ : ℕ → ℝ) (hp₁_mono : Monotone p₁)
    (idx₁ : ℕ → ℕ) (hidx₁_mono : Monotone idx₁) (hidx₁0 : idx₁ 0 = 0) (hidx₁P : idx₁ (P + 1) = m₁)
    (halign₁ : ∀ j ≤ P + 1, p₁ (idx₁ j) = disjointAnnulusRadius hq δ P j)
    (r₁ : ℕ → ℝ) (hr₁ : ∀ k ∈ Finset.range m₁, r₁ k ∈ Set.Icc (p₁ k) (p₁ (k + 1)))
    (hhq₁ : ∀ k ∈ Finset.range m₁, p₁ (k + 1) - p₁ k ≤ hq)
    (w₁ : ℕ → ℝ) (hw₁ : ∀ k ∈ Finset.range m₁, w₁ k = 2 * Real.pi * ∫ u in p₁ k..p₁ (k + 1), u)
    (p₂ : ℕ → ℝ) (hp₂_mono : Monotone p₂)
    (idx₂ : ℕ → ℕ) (hidx₂_mono : Monotone idx₂) (hidx₂0 : idx₂ 0 = 0) (hidx₂P : idx₂ (P + 1) = m₂)
    (halign₂ : ∀ j ≤ P + 1, p₂ (idx₂ j) = containedAnnulusRadius (Real.sqrt (ε * hq)) P j)
    (r₂ : ℕ → ℝ) (hr₂ : ∀ k ∈ Finset.range m₂, r₂ k ∈ Set.Icc (p₂ k) (p₂ (k + 1)))
    (hhq₂ : ∀ k ∈ Finset.range m₂, p₂ (k + 1) - p₂ k ≤ hq)
    (w₂ : ℕ → ℝ) (hw₂ : ∀ k ∈ Finset.range m₂, w₂ k = 2 * Real.pi * ∫ u in p₂ k..p₂ (k + 1), u) :
    |(e_reg₁ + e_force₁ +
        (∑ k ∈ Finset.range m₁, w₁ k * nearSingularKernel ε (r₁ k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)) +
      (e_reg₂ + e_force₂ +
        (∑ k ∈ Finset.range m₂, w₂ k * nearSingularKernel ε (r₂ k) -
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u))| ≤
      2 * Real.pi * (disjointErrorBound ε hf hq δ P + containedErrorBound ε hf hq P) := by
  have h1 := disjoint_total_error_bound hε hδ hδq hhq1 hP hreg₁ hforce₁ p₁ hp₁_mono idx₁ hidx₁_mono
    hidx₁0 hidx₁P halign₁ r₁ hr₁ hhq₁ w₁ hw₁
  have h2 := contained_total_error_bound hε hhq_cont hεhq hP hreg₂ hforce₂ p₂ hp₂_mono idx₂
    hidx₂_mono hidx₂0 hidx₂P halign₂ r₂ hr₂ hhq₂ w₂ hw₂
  have hhq0 : 0 < hq := lt_trans hδ hδq
  have hhf : 0 ≤ hf := (abs_nonneg e_force₂).trans hforce₂
  have hE2_nonneg : 0 ≤ containedErrorBound ε hf hq P := by
    rw [containedErrorBound_def]
    have ha : 0 ≤ ε ^ (-1 / (P : ℝ)) := Real.rpow_nonneg hε.le _
    have hb : 0 ≤ hq ^ (1 - 1 / (P : ℝ)) := Real.rpow_nonneg hhq0.le _
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  exact (abs_add_le _ _).trans (by nlinarith)

end Papers.arxiv_1806_01560
