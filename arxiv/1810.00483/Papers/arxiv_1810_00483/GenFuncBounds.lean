module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Gorodetsky, "Mean values of arithmetic
   functions in short intervals and in arithmetic progressions in the large-degree limit",
   arXiv:1810.00483 (v2), https://arxiv.org/abs/1810.00483, DOI: https://doi.org/10.1112/mtk.12032.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_1810_00483.AnalyticLemmas
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating-Function Coefficient Bounds (`genFuncZ` and `paperGenFuncZ`)

This module formalizes the parametric and specialized generating functions `genFuncZ` and
`paperGenFuncZ`, coefficientwise exponential comparison and saddle-point inequalities, binomial
coefficient upper bounds, explicit saddle-point bounds, and uniform $r = O(n)$ subexponential
coefficient bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1810_00483.genFuncZ`, `Papers.arxiv_1810_00483.paperGenFuncZ`,
  `Papers.arxiv_1810_00483.paperGenFuncZ20`: generating functions $Z_{c_1, c_2}(u)$,
  $Z_{10, 10}(u)$, and the `v2` Lemma 5.8 specialization $Z_{20, 20}(u)$.
- `Papers.arxiv_1810_00483.coeff_exp_subst_nonneg`,
  `Papers.arxiv_1810_00483.coeff_exp_subst_le_of_le`,
  `Papers.arxiv_1810_00483.coeff_exp_subst_mul_pow_le_exp_tsum`: coefficient non-negativity,
  monotonicity, and saddle-point bounds for formal exponentials.
- `Papers.arxiv_1810_00483.abs_coeff_genFuncZ_le_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_genFuncZ_le_nat_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_genFuncZ_le_exp`,
  `Papers.arxiv_1810_00483.abs_coeff_genFuncZ_le_subexp`: parametric binomial, explicit
  saddle-point, and uniform $r = O(n)$ subexponential bounds.
- `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ20_le_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ20_le_nat_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ20_le_exp`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ20_le_subexp`: Lemma 5.8 specialization
  ($c_1 = c_2 = 20$).
- `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ_le_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ_le_nat_choose`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ_le_exp`,
  `Papers.arxiv_1810_00483.abs_coeff_paperGenFuncZ_le_subexp`: sharper specialization
  ($c_1 = c_2 = 10$).

## Source correspondence

Source file: `MeanValue.tex` (`arXiv:1810.00483v2`):

- Section 5.5 (Lemma 5.8, lines 670–727): `genFuncZ`, `paperGenFuncZ20`, `paperGenFuncZ`,
  `abs_coeff_genFuncZ_le_choose`, `abs_coeff_genFuncZ_le_nat_choose`,
  `abs_coeff_genFuncZ_le_exp`, `abs_coeff_genFuncZ_le_subexp`,
  `abs_coeff_paperGenFuncZ20_le_choose`, `abs_coeff_paperGenFuncZ20_le_nat_choose`,
  `abs_coeff_paperGenFuncZ20_le_exp`, `abs_coeff_paperGenFuncZ20_le_subexp`,
  `abs_coeff_paperGenFuncZ_le_choose`, `abs_coeff_paperGenFuncZ_le_nat_choose`,
  `abs_coeff_paperGenFuncZ_le_exp`, `abs_coeff_paperGenFuncZ_le_subexp`.
-/

@[expose] public section

namespace Papers.arxiv_1810_00483

open Finset
open scoped Nat PowerSeries

/-! ### Section 5.5: Generating-function coefficient bounds -/

section GenFuncBounds

/-- Parametric generating function
$Z_{c_1, c_2}(u) = \exp\bigl(\sum_{1 \le k \le L} \frac{c_1 t^k}{k} u^k +
\sum_{k > L} c_2 (r + 1) \frac{t^{k/2}}{k} u^k\bigr)$ with $L = \lfloor 2 \log_t r \rfloor$. -/
noncomputable def genFuncZ (c₁ c₂ t r : ℝ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (PowerSeries.mk fun k ↦
    if k = 0 then 0
    else if k ≤ Nat.floor (2 * Real.log r / Real.log t) then c₁ * t ^ k / (k : ℝ)
    else c₂ * (r + 1) * t ^ ((k : ℝ) / 2) / (k : ℝ))

/-- Definitional unfolding of `genFuncZ`. -/
theorem genFuncZ_def (c₁ c₂ t r : ℝ) :
    genFuncZ c₁ c₂ t r = (PowerSeries.exp ℝ).subst (PowerSeries.mk fun k ↦
      if k = 0 then 0
      else if k ≤ Nat.floor (2 * Real.log r / Real.log t) then c₁ * t ^ k / (k : ℝ)
      else c₂ * (r + 1) * t ^ ((k : ℝ) / 2) / (k : ℝ)) := rfl

/-- The generating function $Z(u)$ specializing `genFuncZ` to $c_1 = c_2 = 10$. -/
noncomputable def paperGenFuncZ (t r : ℝ) : PowerSeries ℝ := genFuncZ 10 10 t r

/-- Definitional unfolding of `paperGenFuncZ`. -/
theorem paperGenFuncZ_def (t r : ℝ) : paperGenFuncZ t r = genFuncZ 10 10 t r := rfl

/-- The generating function $Z(u)$ from Lemma 5.8 (`arXiv:1810.00483v2`), specializing
`genFuncZ` to $c_1 = c_2 = 20$. -/
noncomputable def paperGenFuncZ20 (t r : ℝ) : PowerSeries ℝ := genFuncZ 20 20 t r

/-- Definitional unfolding of `paperGenFuncZ20`. -/
theorem paperGenFuncZ20_def (t r : ℝ) : paperGenFuncZ20 t r = genFuncZ 20 20 t r := rfl

private lemma coeff_pow_nonneg_of_nonneg {f : PowerSeries ℝ}
    (hf : ∀ k, 0 ≤ PowerSeries.coeff k f) (j n : ℕ) : 0 ≤ PowerSeries.coeff n (f ^ j) := by
  induction j generalizing n with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) (hf p.2)

private lemma coeff_pow_le_of_le {f₁ f₂ : PowerSeries ℝ}
    (hf₁ : ∀ k, 0 ≤ PowerSeries.coeff k f₁)
    (hle : ∀ k, PowerSeries.coeff k f₁ ≤ PowerSeries.coeff k f₂) (j n : ℕ) :
    PowerSeries.coeff n (f₁ ^ j) ≤ PowerSeries.coeff n (f₂ ^ j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact sum_le_sum fun p _ ↦ mul_le_mul (ih p.1) (hle p.2) (hf₁ p.2)
      (coeff_pow_nonneg_of_nonneg (fun k ↦ le_trans (hf₁ k) (hle k)) j p.1)

/-- Non-negativity of coefficients of `(PowerSeries.exp ℝ).subst g`. -/
theorem coeff_exp_subst_nonneg {g : PowerSeries ℝ} (hg0 : PowerSeries.constantCoeff g = 0)
    (hg : ∀ k, 0 ≤ PowerSeries.coeff k g) (n : ℕ) :
    0 ≤ PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g) := by
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg0 n]
  exact sum_nonneg fun j _ ↦ by
    rw [PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast]
    exact mul_nonneg (by positivity) (coeff_pow_nonneg_of_nonneg hg j n)

/-- Coefficientwise monotonicity of `(PowerSeries.exp ℝ).subst`. -/
theorem coeff_exp_subst_le_of_le {g₁ g₂ : PowerSeries ℝ}
    (hg₁0 : PowerSeries.constantCoeff g₁ = 0) (hg₂0 : PowerSeries.constantCoeff g₂ = 0)
    (hg₁ : ∀ k, 0 ≤ PowerSeries.coeff k g₁)
    (hle : ∀ k, PowerSeries.coeff k g₁ ≤ PowerSeries.coeff k g₂) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g₁) ≤
      PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g₂) := by
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg₁0 n, PowerSeries.coeff_subst_eq_sum_range _ hg₂0 n]
  exact sum_le_sum fun j _ ↦ by
    rw [PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul, eq_ratCast]
    exact mul_le_mul_of_nonneg_left (coeff_pow_le_of_le hg₁ hle j n) (by positivity)

private lemma partial_sum_mul_le {f₁ f₂ : PowerSeries ℝ}
    (hf₁ : ∀ k, 0 ≤ PowerSeries.coeff k f₁) (hf₂ : ∀ k, 0 ≤ PowerSeries.coeff k f₂)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    ∑ m ∈ range (N + 1), PowerSeries.coeff m (f₁ * f₂) * R ^ m ≤
      (∑ u ∈ range (N + 1), PowerSeries.coeff u f₁ * R ^ u) *
        (∑ v ∈ range (N + 1), PowerSeries.coeff v f₂ * R ^ v) := by
  have hsum : ∀ m, (∑ p ∈ antidiagonal m,
        PowerSeries.coeff p.1 f₁ * PowerSeries.coeff p.2 f₂) * R ^ m =
      ∑ p ∈ antidiagonal m,
        (PowerSeries.coeff p.1 f₁ * R ^ p.1) * (PowerSeries.coeff p.2 f₂ * R ^ p.2) := fun m ↦ by
    rw [sum_mul]; exact sum_congr rfl fun p hp ↦ by rw [← mem_antidiagonal.mp hp, pow_add]; ring
  simp_rw [PowerSeries.coeff_mul, hsum]
  have hbij : ∑ x ∈ (range (N + 1)).sigma antidiagonal,
        (PowerSeries.coeff x.2.1 f₁ * R ^ x.2.1) * (PowerSeries.coeff x.2.2 f₂ * R ^ x.2.2) =
      ∑ p ∈ ((range (N + 1)).sigma antidiagonal).image (fun x : (m : ℕ) × ℕ × ℕ ↦ x.2),
        (PowerSeries.coeff p.1 f₁ * R ^ p.1) * (PowerSeries.coeff p.2 f₂ * R ^ p.2) := by
    let f : ℕ × ℕ → ℝ := fun p ↦
      (PowerSeries.coeff p.1 f₁ * R ^ p.1) * (PowerSeries.coeff p.2 f₂ * R ^ p.2)
    refine (Finset.sum_image (f := f) (g := fun x : (m : ℕ) × ℕ × ℕ ↦ x.2)
      fun x hx y hy hxy ↦ ?_).symm
    simp only [mem_coe, mem_sigma, mem_range, mem_antidiagonal] at hx hy
    dsimp only at hxy
    exact Sigma.ext (by rw [← hx.2, ← hy.2, hxy]) (heq_of_eq hxy)
  rw [sum_sigma', hbij, sum_mul_sum, ← sum_product']
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ ?_)
  · obtain ⟨⟨m, p⟩, hmp, rfl⟩ := mem_image.mp hp
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hmp
    simp only [mem_product, mem_range]; omega
  · exact mul_nonneg (mul_nonneg (hf₁ _) (pow_nonneg hR _)) (mul_nonneg (hf₂ _) (pow_nonneg hR _))

private lemma coeff_pow_mul_pow_le_tsum_pow {g : PowerSeries ℝ}
    (hg : ∀ k, 0 ≤ PowerSeries.coeff k g) {R : ℝ} (hR : 0 ≤ R)
    (hsumm : Summable (fun k ↦ PowerSeries.coeff k g * R ^ k)) (j n : ℕ) :
    PowerSeries.coeff n (g ^ j) * R ^ n ≤ (∑' k, PowerSeries.coeff k g * R ^ k) ^ j := by
  have hpartial : ∀ k, ∑ m ∈ range (n + 1), PowerSeries.coeff m (g ^ k) * R ^ m ≤
      (∑ m ∈ range (n + 1), PowerSeries.coeff m g * R ^ m) ^ k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, sum_range_succ',
        sum_eq_zero fun x _ ↦ by simp [PowerSeries.coeff_one], zero_add]
      simp [PowerSeries.coeff_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (partial_sum_mul_le (fun m ↦ coeff_pow_nonneg_of_nonneg hg k m) hg hR n).trans
        (mul_le_mul_of_nonneg_right ih (sum_nonneg fun v _ ↦ mul_nonneg (hg v) (pow_nonneg hR v)))
  have hsingle := single_le_sum (fun m _ ↦ mul_nonneg (coeff_pow_nonneg_of_nonneg hg j m)
    (pow_nonneg hR m)) (mem_range.mpr (Nat.lt_succ_self n))
  have htsum_ge := hsumm.sum_le_tsum (range (n + 1)) fun k _ ↦ mul_nonneg (hg k) (pow_nonneg hR k)
  exact (hsingle.trans (hpartial j)).trans (pow_le_pow_left₀
    (sum_nonneg fun m _ ↦ mul_nonneg (hg m) (pow_nonneg hR m)) htsum_ge j)

/-- Saddle-point coefficient upper bound for formal exponentials. -/
theorem coeff_exp_subst_mul_pow_le_exp_tsum {g : PowerSeries ℝ}
    (hg0 : PowerSeries.constantCoeff g = 0) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    {R : ℝ} (hR : 0 ≤ R) (hsumm : Summable (fun k ↦ PowerSeries.coeff k g * R ^ k))
    (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g) * R ^ n ≤
      Real.exp (∑' k, PowerSeries.coeff k g * R ^ k) := by
  set S := ∑' k, PowerSeries.coeff k g * R ^ k
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg0 n, sum_mul]
  calc ∑ j ∈ range (n + 1),
        (PowerSeries.coeff j (PowerSeries.exp ℝ) • PowerSeries.coeff n (g ^ j)) * R ^ n
      = ∑ j ∈ range (n + 1), (j.factorial : ℝ)⁻¹ * (PowerSeries.coeff n (g ^ j) * R ^ n) :=
        sum_congr rfl fun j _ ↦ by
          rw [PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast]; push_cast; ring
    _ ≤ ∑ j ∈ range (n + 1), S ^ j / (j.factorial : ℝ) := sum_le_sum fun j _ ↦ by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (coeff_pow_mul_pow_le_tsum_pow hg hR hsumm j n)
          (by positivity)
    _ ≤ Real.exp S := Real.sum_le_exp_of_nonneg
        (tsum_nonneg fun k ↦ mul_nonneg (hg k) (pow_nonneg hR k)) (n + 1)

private lemma sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (Real.sqrt t) ^ k = t ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul ht]
  congr 1; ring

private lemma rpow_half_le_of_le_floor {t r : ℝ} (ht : 1 < t) (hr : 1 < r) {k : ℕ}
    (hk : k ≤ Nat.floor (2 * Real.log r / Real.log t)) : t ^ ((k : ℝ) / 2) ≤ r := by
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hkL : (k : ℝ) ≤ 2 * Real.log r / Real.log t := le_trans (by exact_mod_cast hk)
    (Nat.floor_le (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hr.le)) hlogt.le))
  have hexp : ((k : ℝ) / 2) * Real.log t ≤ Real.log r :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkL zero_le_two) hlogt.le).trans_eq
      (by field_simp)
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log (by linarith))

private lemma genFuncZ_eq_rescale_tilde (c₁ c₂ t r : ℝ) (ht : 0 < t) :
    genFuncZ c₁ c₂ t r = PowerSeries.rescale (Real.sqrt t)
      ((PowerSeries.exp ℝ).subst (PowerSeries.mk fun k ↦ if k = 0 then 0
        else if k ≤ Nat.floor (2 * Real.log r / Real.log t) then c₁ * t ^ ((k : ℝ) / 2) / (k : ℝ)
        else c₂ * (r + 1) / (k : ℝ))) := by
  rw [genFuncZ_def, subst_rescale_exp_eq (Real.sqrt t) (by simp)]
  congr 1; ext k; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with hk0 hkL
  · simp
  · have hmul : (Real.sqrt t) ^ k * t ^ ((k : ℝ) / 2) = t ^ k := by
      rw [sqrt_pow_eq_rpow ht.le k, ← Real.rpow_add ht, ← Real.rpow_natCast t k]; congr 1; ring
    rw [← mul_div_assoc, ← mul_assoc, mul_comm ((Real.sqrt t) ^ k) c₁, mul_assoc c₁, hmul]
  · rw [sqrt_pow_eq_rpow ht.le k]; ring

private lemma coeff_genFuncZ_nonneg {c₁ c₂ t : ℝ} (r : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 0 < t) (hr : 0 ≤ r + 1) (n : ℕ) : 0 ≤ PowerSeries.coeff n (genFuncZ c₁ c₂ t r) := by
  rw [genFuncZ_def]; refine coeff_exp_subst_nonneg (by simp) (fun k ↦ ?_) n
  rw [PowerSeries.coeff_mk]; split_ifs
  · exact le_rfl
  · positivity
  · exact div_nonneg (mul_nonneg (mul_nonneg hc₂ hr) (Real.rpow_nonneg ht.le _)) (Nat.cast_nonneg _)

private lemma ascPochhammer_eval_real_nonneg {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval w := by
  induction n with | zero => simp | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma ring_multichoose_real_eq (w : ℝ) (n : ℕ) :
    Ring.multichoose w n = (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval w := by
  change (n.factorial : ℚ≥0)⁻¹ • Polynomial.smeval (ascPochhammer ℕ n) w = _
  have h1 : Polynomial.smeval (ascPochhammer ℕ n) w = (ascPochhammer ℝ n).eval w := by
    induction n with
    | zero => simp [Polynomial.smeval_one]
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ascPochhammer_succ_eval, ih,
        Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
        nsmul_eq_mul, mul_one]
  rw [h1, NNRat.smul_def]; simp

private lemma ring_choose_mono_of_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) (n : ℕ) :
    Ring.choose (w₁ + (n : ℝ) - 1) n ≤ Ring.choose (w₂ + (n : ℝ) - 1) n := by
  rw [← Ring.multichoose_eq, ← Ring.multichoose_eq,
    ring_multichoose_real_eq w₁ n, ring_multichoose_real_eq w₂ n]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_eval_real_nonneg (le_trans hw₁ hw) k)

/-- **Binomial coefficient bound for `genFuncZ`**: for $c_1, c_2 \ge 0$, $t \ge 2$, $r \ge 2$,
and $n \in \mathbb{N}$,
$\bigl| [u^n] Z_{c_1, c_2}(u) \bigr| \le t^{n/2} \binom{\max(c_1, c_2)(r+1) + n - 1}{n}$. -/
theorem abs_coeff_genFuncZ_le_choose {c₁ c₂ t r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 2 ≤ t) (hr : 2 ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (genFuncZ c₁ c₂ t r)| ≤
      t ^ ((n : ℝ) / 2) * Ring.choose (max c₁ c₂ * (r + 1) + (n : ℝ) - 1) n := by
  have ht0 : 0 < t := by linarith
  have hc0 : 0 ≤ max c₁ c₂ := le_max_of_le_left hc₁
  rw [abs_of_nonneg (coeff_genFuncZ_nonneg r hc₁ hc₂ ht0 (by linarith) n),
    genFuncZ_eq_rescale_tilde c₁ c₂ t r ht0, PowerSeries.coeff_rescale, sqrt_pow_eq_rpow ht0.le n]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
  set w : ℝ := max c₁ c₂ * (r + 1)
  let g₁ : PowerSeries ℝ := PowerSeries.mk fun k ↦ if k = 0 then 0
    else if k ≤ Nat.floor (2 * Real.log r / Real.log t) then c₁ * t ^ ((k : ℝ) / 2) / (k : ℝ)
    else c₂ * (r + 1) / (k : ℝ)
  let g₂ : PowerSeries ℝ := PowerSeries.mk fun k ↦
    if k = 0 then 0 else w * algebraMap ℚ ℝ (k : ℚ)⁻¹ * 1 ^ k
  have hg₁_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k g₁ := fun k ↦ by
    rw [PowerSeries.coeff_mk]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
    · positivity
  have hg_le : ∀ k, PowerSeries.coeff k g₁ ≤ PowerSeries.coeff k g₂ := fun k ↦ by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; split_ifs with hk0 hkL
    · exact le_rfl
    · have hnum : c₁ * t ^ ((k : ℝ) / 2) ≤ w :=
        (mul_le_mul (le_max_left _ _) (rpow_half_le_of_le_floor (by linarith) (by linarith) hkL)
          (Real.rpow_nonneg ht0.le _) hc0).trans (by dsimp [w]; gcongr; linarith)
      rw [one_pow, mul_one, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    · rw [one_pow, mul_one, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by linarith)) (by positivity)
  have hcomp := coeff_exp_subst_le_of_le (by simp [g₁]) (by simp [g₂]) hg₁_nonneg hg_le n
  have hexp_eq : (PowerSeries.exp ℝ).subst g₂ = oneSubXPowSeries 1 1 le_rfl (-w) := by
    rw [oneSubXPowSeries_neg_eq_subst_exp 1 1 le_rfl w]; congr 1; ext k; simp [g₂]
  rwa [hexp_eq, coeff_oneSubXPowSeries_one_neg] at hcomp

/-- Natural-number binomial bound for `genFuncZ` when $c_1, c_2, r \in \mathbb{N}$ and $n \ge 1$. -/
theorem abs_coeff_genFuncZ_le_nat_choose {c₁ c₂ r : ℕ} {t : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    |PowerSeries.coeff n (genFuncZ c₁ c₂ t r)| ≤
      t ^ ((n : ℝ) / 2) * (Nat.choose (max c₁ c₂ * (r + 1) + n - 1) n : ℝ) := by
  have h := abs_coeff_genFuncZ_le_choose (c₁ := (c₁ : ℝ)) (c₂ := (c₂ : ℝ)) (t := t)
    (r := (r : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ht (by exact_mod_cast hr) n
  have hcast : max (c₁ : ℝ) (c₂ : ℝ) * ((r : ℝ) + 1) + (n : ℝ) - 1 =
      ((max c₁ c₂ * (r + 1) + n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_add_left_of_le hn), Nat.cast_add, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_max]
  rwa [hcast, Ring.choose_natCast] at h

private lemma log_div_le_of_ge {u : ℝ} (hu : 9.9 ≤ u) : Real.log u ≤ 0.233 * u := by
  have h10 := Real.log_le_sub_one_of_pos (show 0 < u / 10 by linarith)
  have hlog10 : Real.log 10 < 2.3026 := by
    rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  rw [show Real.log u = Real.log 10 + Real.log (u / 10) by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf]; linarith

private lemma log_20000_gt : 9.903 < Real.log 20000 := by
  rw [show (20000 : ℝ) = 2 ^ 5 * 5 ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma log_six_fifths_lt : Real.log (6 / 5 : ℝ) < 0.18233 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

private lemma saddle_x_lt_one {t r : ℝ} (ht : 2 ≤ t) (hr20 : 20000 ≤ r)
    (hrt : t ^ (Real.log t ^ 2) ≤ r) :
    Real.log t * Real.log (Real.log r) / Real.log r < 1 := by
  set v := Real.log t; set u := Real.log r
  have hv_pos : 0 < v := Real.log_pos (by linarith)
  have hu_ge := lt_of_lt_of_le log_20000_gt (Real.log_le_log (by norm_num) hr20)
  rw [div_lt_one (by linarith)]
  rcases le_or_gt v 4.2 with hv4 | hv4
  · have hlu := log_div_le_of_ge (by linarith : 9.9 ≤ u); nlinarith
  · have hv3_le : v ^ 3 ≤ u := by
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hrt
      rw [Real.log_rpow (by linarith)] at hlog; simpa [v, pow_succ, mul_comm] using hlog
    have hlu : Real.log u ≤ 3 * Real.log v + u / v ^ 3 - 1 := by
      have hdiv := Real.log_le_sub_one_of_pos (show 0 < u / v ^ 3 by positivity)
      rw [show Real.log u = 3 * Real.log v + Real.log (u / v ^ 3) by
        rw [show (3 : ℝ) * Real.log v = Real.log (v ^ 3) by rw [Real.log_pow]; norm_num,
          ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp]; linarith
    have hlv := Real.log_le_sub_one_of_pos hv_pos
    have hmul : v * Real.log u ≤ 3 * v * (v - 1) + u / v ^ 2 - v := by
      have h1 : v * (u / v ^ 3) = u / v ^ 2 := by field_simp
      nlinarith
    have h15 : (15 / 16 : ℝ) < 1 - 1 / v ^ 2 := by
      linarith [one_div_lt_one_div_of_lt (by norm_num) (by nlinarith : 16 < v ^ 2)]
    have hu_gap : (1 - 1 / v ^ 2) * u > 3 * v ^ 2 := by
      have h1 : (15 / 16 : ℝ) * v ^ 3 < (1 - 1 / v ^ 2) * u :=
        (mul_lt_mul_of_pos_right h15 (by positivity)).trans_le
          (mul_le_mul_of_nonneg_left hv3_le (by linarith))
      nlinarith
    linarith [show u - u / v ^ 2 = (1 - 1 / v ^ 2) * u by ring]

private lemma saddle_R_gt {t r : ℝ} (ht : 2 ≤ t) (hr20 : 20000 ≤ r) :
    1.2 / Real.sqrt t < Real.exp (-(Real.log t * Real.log (Real.log r) / Real.log r)) := by
  set u := Real.log r
  have hu_ge : 9.903 < u := lt_of_lt_of_le log_20000_gt (Real.log_le_log (by norm_num) hr20)
  have hlu : Real.log u / u ≤ 0.233 :=
    (div_le_iff₀ (by linarith)).mpr (log_div_le_of_ge (by linarith))
  have hlogt : 0.693147 < Real.log t :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) ht)
  have hexp_gt : Real.log (6 / 5 : ℝ) < Real.log t / 2 - Real.log t * Real.log u / u := by
    have : Real.log t * (1 / 2 - Real.log u / u) > 0.693147 * (1 / 2 - 0.233) := by nlinarith
    linarith [log_six_fifths_lt,
      show Real.log t / 2 - Real.log t * Real.log u / u = Real.log t * (1 / 2 - Real.log u / u) by
        ring]
  have hsqrt : Real.sqrt t = Real.exp (Real.log t / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith)), show (1.2 : ℝ) = 6 / 5 by norm_num,
    ← Real.exp_log (by norm_num : (0 : ℝ) < 6 / 5),
    show Real.exp (-(Real.log t * Real.log u / u)) * Real.sqrt t =
      Real.exp (Real.log t / 2 - Real.log t * Real.log u / u) by
      rw [hsqrt, ← Real.exp_add]; ring_nf]
  exact Real.exp_lt_exp.mpr hexp_gt

private lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - 0.5 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  linarith [mul_le_mul_of_nonneg_left Real.exp_neg_one_lt_half.le hx0]

private lemma sum_Icc_one_pow_le {y : ℝ} (hy1 : 1 < y) (L : ℕ) :
    ∑ k ∈ Icc 1 L, y ^ k ≤ y ^ L / (1 - 1 / y) := by
  rw [le_div_iff₀ (by rw [sub_pos, div_lt_one (by linarith)]; exact hy1), mul_comm]
  cases L with
  | zero => simp
  | succ L' =>
    have hIcc : Icc 1 (L' + 1) = (range (L' + 1)).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIcc, sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), sub_mul, one_mul, mul_sum,
      ← sum_sub_distrib]
    have h1y : ∑ j ∈ range (L' + 1), (y ^ (j + 1) - 1 / y * y ^ (j + 1)) =
        ∑ j ∈ range (L' + 1), (y ^ (j + 1) - y ^ j) :=
      sum_congr rfl fun j _ ↦ by rw [pow_succ']; field_simp
    rw [h1y, sum_range_sub (fun j ↦ y ^ j) (L' + 1)]; simp

/-- **Explicit saddle-point bound for `genFuncZ`**: for $c_1, c_2 \ge 0$, $t \ge 2$,
$r \ge \max(20000, t^{\log^2 t})$, and $n \in \mathbb{N}$,
$\bigl| [u^n] Z_{c_1, c_2}(u) \bigr| \le t^{n/2} t^{n \log \log r / \log r}
\exp\bigl((6 c_1 + c_2) \frac{r+1}{(\log r)^2} t\bigr)$. -/
theorem abs_coeff_genFuncZ_le_exp {c₁ c₂ t r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 2 ≤ t) (hr : max 20000 (t ^ (Real.log t ^ 2)) ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (genFuncZ c₁ c₂ t r)| ≤
      t ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
        Real.exp ((6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t) := by
  have hr20 := le_trans (le_max_left _ _) hr; have hrt := le_trans (le_max_right _ _) hr
  have ht0 : 0 < t := by linarith
  have hr1 : 0 ≤ r + 1 := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  have hu_ge := lt_of_lt_of_le log_20000_gt (Real.log_le_log (by norm_num) hr20)
  have hloglogr : 1 < Real.log (Real.log r) := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by linarith)))
  set x : ℝ := Real.log t * Real.log (Real.log r) / Real.log r
  set R : ℝ := Real.exp (-x)
  have hx_pos : 0 < x := by positivity
  have hx_lt1 := saddle_x_lt_one ht hr20 hrt; have hR_gt := saddle_R_gt ht hr20
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_lt1 : R < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hR_le_half := exp_neg_le_one_sub_half hx_pos.le hx_lt1.le
  set L : ℕ := Nat.floor (2 * Real.log r / Real.log t)
  have hL_gt := Nat.lt_floor_add_one (2 * Real.log r / Real.log t)
  have hprod_ge1 : 1 ≤ ((L : ℝ) + 1) * (1 - R) := by
    have h1 := mul_le_mul hL_gt.le (by linarith : 0.5 * x ≤ 1 - R) (by positivity) (by positivity)
    linarith [show (2 * Real.log r / Real.log t) * (0.5 * x) = Real.log (Real.log r) by
      dsimp [x]; field_simp; ring]
  rw [abs_of_nonneg (coeff_genFuncZ_nonneg r hc₁ hc₂ ht0 hr1 n),
    genFuncZ_eq_rescale_tilde c₁ c₂ t r ht0, PowerSeries.coeff_rescale, sqrt_pow_eq_rpow ht0.le n]
  let g : PowerSeries ℝ := PowerSeries.mk fun k ↦
    if k = 0 then 0 else if k ≤ L then c₁ * t ^ ((k : ℝ) / 2) / (k : ℝ) else c₂ * (r + 1) / (k : ℝ)
  have hg_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k g := fun k ↦ by
    rw [PowerSeries.coeff_mk]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg ht0.le _)) (Nat.cast_nonneg _)
    · exact div_nonneg (mul_nonneg hc₂ hr1) (Nat.cast_nonneg _)
  have hsumm : Summable (fun k ↦ PowerSeries.coeff k g * R ^ k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hg_nonneg k) (pow_nonneg hR_pos.le k))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one hR_pos.le hR_lt1).mul_left
        (c₂ * (r + 1) + c₁ * t ^ ((L : ℝ) / 2)))
    have hL_pos : 0 ≤ t ^ ((L : ℝ) / 2) := Real.rpow_nonneg ht0.le _
    rw [PowerSeries.coeff_mk]; split_ifs with hk0 hkL
    · rw [zero_mul]; positivity
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hdiv : c₁ * t ^ ((k : ℝ) / 2) / (k : ℝ) ≤ c₁ * t ^ ((L : ℝ) / 2) :=
        (div_le_self (by positivity) hk1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr)) hc₁)
      exact mul_le_mul_of_nonneg_right (hdiv.trans (by linarith [mul_nonneg hc₂ hr1]))
        (pow_nonneg hR_pos.le k)
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact mul_le_mul_of_nonneg_right ((div_le_self (mul_nonneg hc₂ hr1) hk1).trans
        (by linarith [mul_nonneg hc₁ hL_pos])) (pow_nonneg hR_pos.le k)
  have hbound_coeff : PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g) ≤
      Real.exp (∑' k, PowerSeries.coeff k g * R ^ k) * (R ^ n)⁻¹ :=
    (le_mul_inv_iff₀ (pow_pos hR_pos n)).mpr
      (coeff_exp_subst_mul_pow_le_exp_tsum (by simp [g]) hg_nonneg hR_pos.le hsumm n)
  have hsplit_tsum : ∑' k, PowerSeries.coeff k g * R ^ k = (∑ k ∈ Icc 1 L, PowerSeries.coeff k g *
      R ^ k) + ∑' j : ℕ, PowerSeries.coeff (j + (L + 1)) g * R ^ (j + (L + 1)) := by
    have hsplit := (hsumm.sum_add_tsum_nat_add (L + 1)).symm
    rw [show range (L + 1) = insert 0 (Icc 1 L) by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp)] at hsplit
    simpa [g] using hsplit
  have hhead_le : ∑ k ∈ Icc 1 L, PowerSeries.coeff k g * R ^ k ≤ 6 * c₁ * (r + 1) * R ^ L := by
    set y : ℝ := R * Real.sqrt t
    have hy : 1.2 < y := by rwa [div_lt_iff₀ (Real.sqrt_pos.mpr ht0)] at hR_gt
    have hy1 : 1 < y := by linarith
    have h6_const : 1 / (1 - 1 / y) ≤ 6 := by
      rw [one_div_le (by rw [sub_pos, div_lt_one (by linarith)]; exact hy1) (by norm_num)]
      linarith [one_div_lt_one_div_of_lt (by norm_num) hy]
    have htL := rpow_half_le_of_le_floor (by linarith : 1 < t) (by linarith : 1 < r)
      (le_rfl : L ≤ Nat.floor (2 * Real.log r / Real.log t))
    have hyL : y ^ L ≤ (r + 1) * R ^ L := by
      rw [mul_pow, sqrt_pow_eq_rpow ht0.le L, mul_comm (R ^ L)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR_pos.le L)
    calc ∑ k ∈ Icc 1 L, PowerSeries.coeff k g * R ^ k
        ≤ ∑ k ∈ Icc 1 L, c₁ * y ^ k := sum_le_sum fun k hk ↦ by
          rw [mem_Icc] at hk
          rw [PowerSeries.coeff_mk, ite_eq_right (by omega : k ≠ 0), ite_eq_left hk.2, mul_pow,
            sqrt_pow_eq_rpow ht0.le k]
          have h1 := div_le_self (mul_nonneg hc₁ (Real.rpow_nonneg ht0.le ((k : ℝ) / 2)))
            (by exact_mod_cast hk.1 : (1 : ℝ) ≤ k)
          exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hR_pos.le k)).trans_eq (by ring)
      _ = c₁ * ∑ k ∈ Icc 1 L, y ^ k := (mul_sum _ _ _).symm
      _ ≤ c₁ * (1 / (1 - 1 / y)) * y ^ L :=
          (mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le hy1 L) hc₁).trans_eq (by ring)
      _ ≤ c₁ * 6 * ((r + 1) * R ^ L) := mul_le_mul (by gcongr) hyL (by positivity) (by positivity)
      _ = 6 * c₁ * (r + 1) * R ^ L := by ring
  have htail_le : ∑' j : ℕ, PowerSeries.coeff (j + (L + 1)) g * R ^ (j + (L + 1)) ≤
      c₂ * (r + 1) * R ^ L := by
    have hgeom := ((summable_geometric_of_lt_one hR_pos.le hR_lt1).mul_left
      (R ^ L)).mul_left (c₂ * (r + 1) / ((L : ℝ) + 1))
    have hterm_le : ∀ j : ℕ, PowerSeries.coeff (j + (L + 1)) g * R ^ (j + (L + 1)) ≤
        (c₂ * (r + 1) / ((L : ℝ) + 1)) * (R ^ L * R ^ j) := fun j ↦ by
      rw [PowerSeries.coeff_mk, ite_eq_right (by omega : j + (L + 1) ≠ 0),
        ite_eq_right (by omega : ¬ j + (L + 1) ≤ L)]
      have hR_le : R ^ (j + (L + 1)) ≤ R ^ L * R ^ j := by
        rw [add_comm j (L + 1), pow_add, pow_add, pow_one]
        simpa using (by gcongr : R ^ L * R * R ^ j ≤ R ^ L * 1 * R ^ j)
      exact mul_le_mul (div_le_div_of_nonneg_left (mul_nonneg hc₂ hr1) (by positivity)
        (by push_cast; linarith)) hR_le (pow_nonneg hR_pos.le _) (by positivity)
    have htsum_bound := Summable.tsum_le_tsum hterm_le (hgeom.of_nonneg_of_le (fun j ↦ by
      rw [PowerSeries.coeff_mk, ite_eq_right (by omega : j + (L + 1) ≠ 0),
        ite_eq_right (by omega : ¬ j + (L + 1) ≤ L)]
      exact mul_nonneg (div_nonneg (mul_nonneg hc₂ hr1) (Nat.cast_nonneg _))
        (pow_nonneg hR_pos.le _)) hterm_le) hgeom
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hR_pos.le hR_lt1] at htsum_bound
    exact (htsum_bound.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)).trans
      ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hprod_ge1)
        (mul_nonneg (mul_nonneg hc₂ hr1) (pow_nonneg hR_pos.le L))).trans_eq (mul_one _))
  have hRL_le : R ^ L ≤ t / (Real.log r) ^ 2 := by
    have hexp_le : -x * (L : ℝ) ≤ -2 * Real.log (Real.log r) + x := by
      have : -x * (L : ℝ) ≤ -x * (2 * Real.log r / Real.log t - 1) := by nlinarith
      linarith [show -x * (2 * Real.log r / Real.log t - 1) = -2 * Real.log (Real.log r) + x by
        dsimp [x]; field_simp; ring]
    have hx_le_logt : x ≤ Real.log t := by
      have h1 : Real.log (Real.log r) ≤ 0.233 * Real.log r := log_div_le_of_ge (by linarith)
      have h2 : Real.log (Real.log r) / Real.log r ≤ 1 := (div_le_one hlogr).mpr (by linarith)
      exact (show x = Real.log t * (Real.log (Real.log r) / Real.log r) by dsimp [x]; ring).trans_le
        ((mul_le_mul_of_nonneg_left h2 hlogt.le).trans_eq (mul_one _))
    calc R ^ L = Real.exp (-x * L) := by dsimp [R]; rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-2 * Real.log (Real.log r) + x) := Real.exp_le_exp.mpr hexp_le
      _ = ((Real.log r) ^ 2)⁻¹ * Real.exp x := by
          rw [show -2 * Real.log (Real.log r) + x = -(2 * Real.log (Real.log r)) + x by ring,
            Real.exp_add, Real.exp_neg, show (2 : ℝ) * Real.log (Real.log r) =
            Real.log ((Real.log r) ^ 2) by rw [Real.log_pow]; norm_num]
          rw [Real.exp_log (by positivity)]
      _ ≤ ((Real.log r) ^ 2)⁻¹ * Real.exp (Real.log t) := by gcongr
      _ = t / (Real.log r) ^ 2 := by rw [Real.exp_log ht0, div_eq_inv_mul]
  have htsum_final : ∑' k, PowerSeries.coeff k g * R ^ k ≤
      (6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t := by
    rw [hsplit_tsum]
    calc (∑ k ∈ Icc 1 L, PowerSeries.coeff k g * R ^ k) +
          ∑' j : ℕ, PowerSeries.coeff (j + (L + 1)) g * R ^ (j + (L + 1))
        ≤ (6 * c₁ + c₂) * (r + 1) * R ^ L := (add_le_add hhead_le htail_le).trans_eq (by ring)
      _ ≤ (6 * c₁ + c₂) * (r + 1) * (t / (Real.log r) ^ 2) :=
          mul_le_mul_of_nonneg_left hRL_le (mul_nonneg (by linarith) hr1)
      _ = (6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t := by ring
  have hR_inv : (R ^ n)⁻¹ = t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) := by
    rw [show (R ^ n)⁻¹ = Real.exp ((n : ℝ) * x) by
      dsimp [R]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring, Real.rpow_def_of_pos ht0]
    congr 1; dsimp [x]; ring
  calc t ^ ((n : ℝ) / 2) * PowerSeries.coeff n ((PowerSeries.exp ℝ).subst g)
      ≤ t ^ ((n : ℝ) / 2) * (R ^ n)⁻¹ * Real.exp (∑' k, PowerSeries.coeff k g * R ^ k) :=
        (mul_le_mul_of_nonneg_left hbound_coeff (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)
    _ ≤ t ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
          Real.exp ((6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t) := by rw [hR_inv]; gcongr

private lemma log_le_ratio_mul {u a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log u ≤ (max 0 (Real.log u) / Real.log a) * Real.log b := by
  have ha0 := Real.log_pos ha; have hle := Real.log_le_log (by linarith) hab
  exact (le_max_right 0 (Real.log u)).trans
    ((div_mul_cancel₀ (max 0 (Real.log u)) ha0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hle (by positivity)))

private lemma log_log_three_pos : 0 < Real.log (Real.log 3) :=
  Real.log_pos (by linarith [Real.log_three_gt_d9])

private lemma subexp_case_large {c₁ c₂ t B : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 2 ≤ t) (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hrM : max 20000 (t ^ (Real.log t ^ 2)) ≤ r) (hr_sq : Real.sqrt (n : ℝ) ≤ r)
    (hrB : r ≤ B * (n : ℝ)) :
    t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
        Real.exp ((6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t) ≤
      t ^ ((4 * (max 0 (Real.log (1 + max 0 (Real.log B) / Real.log 3)) / Real.log (Real.log 3) +
          1) + (6 * c₁ + c₂) * (B + 1) * t / (Real.log (Real.log 3) * Real.log t) * 4) *
        ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) := by
  have ht0 : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hll3 := log_log_three_pos; have hr20 := le_trans (le_max_left _ _) hrM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
  have hlogn2_gt1 := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hn2_ge3)
  have hlln2_pos := Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hn2_ge3)
  have hlogr_ge9 := lt_of_lt_of_le log_20000_gt (Real.log_le_log (by norm_num) hr20)
  have hlogr_pos : 0 < Real.log r := by linarith
  have hlogr_ge_quarter : Real.log ((n : ℝ) + 2) / 4 ≤ Real.log r := by
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hlog5 := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : n + 2 ≤ 5) : (n : ℝ) + 2 ≤ 5)
      linarith [Real.log_five_lt_d9]
    · have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hr4_ge : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ r := by
        have h2 : ((n : ℝ) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; norm_num
        exact (Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)).trans
          (h2.le.trans hr_sq)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hr4_ge
      rw [Real.log_rpow (by positivity)] at hlog; linarith
  have hlogr_upper :
      Real.log r ≤ (1 + max 0 (Real.log B) / Real.log 3) * Real.log ((n : ℝ) + 2) := by
    have hlog1 : Real.log r ≤ Real.log B + Real.log ((n : ℝ) + 2) :=
      (Real.log_le_log (by linarith) (hrB.trans (by gcongr; linarith))).trans_eq
        (Real.log_mul (by linarith) (by positivity))
    linarith [log_le_ratio_mul (u := B) (by norm_num : (1 : ℝ) < 3) hn2_ge3]
  have hll_upper : Real.log (Real.log r) ≤
      (max 0 (Real.log (1 + max 0 (Real.log B) / Real.log 3)) / Real.log (Real.log 3) + 1) *
        Real.log (Real.log ((n : ℝ) + 2)) := by
    have hpos_fac : 0 < 1 + max 0 (Real.log B) / Real.log 3 := by positivity
    have hlog2 : Real.log (Real.log r) ≤
        Real.log (1 + max 0 (Real.log B) / Real.log 3) + Real.log (Real.log ((n : ℝ) + 2)) :=
      (Real.log_le_log hlogr_pos hlogr_upper).trans_eq (Real.log_mul hpos_fac.ne' (by linarith))
    linarith [log_le_ratio_mul (u := 1 + max 0 (Real.log B) / Real.log 3)
      hlog3 (Real.log_le_log (by norm_num) hn2_ge3)]
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  set C_num : ℝ := 4 * (max 0 (Real.log (1 + max 0 (Real.log B) / Real.log 3)) /
    Real.log (Real.log 3) + 1)
  set C_exp : ℝ := (6 * c₁ + c₂) * (B + 1) * t / (Real.log (Real.log 3) * Real.log t) * 4
  have hterm1 : (n : ℝ) * Real.log (Real.log r) / Real.log r ≤ C_num * Φ := by
    have hden : (Real.log r)⁻¹ ≤ 4 * (Real.log ((n : ℝ) + 2))⁻¹ := by
      have h := inv_anti₀ (by linarith : 0 < Real.log ((n : ℝ) + 2) / 4) hlogr_ge_quarter
      rw [inv_div, div_eq_mul_inv] at h; linarith
    have hdiv : Real.log (Real.log r) / Real.log r ≤
        C_num * (Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)) :=
      (div_eq_mul_inv (Real.log (Real.log r)) (Real.log r)).symm ▸
        (mul_le_mul hll_upper hden (inv_nonneg.mpr hlogr_pos.le)
          (mul_nonneg (by positivity) (hll3.le.trans hlln2_pos))).trans_eq
          (by dsimp [C_num]; rw [div_eq_mul_inv]; ring)
    exact ((show (n : ℝ) * Real.log (Real.log r) / Real.log r =
      (n : ℝ) * (Real.log (Real.log r) / Real.log r) by ring).trans_le
      (mul_le_mul_of_nonneg_left hdiv hn_pos.le)).trans_eq (by dsimp [Φ]; ring)
  have hterm2 : (6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t ≤ C_exp * Real.log t * Φ := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr1_le : r + 1 ≤ (B + 1) * (n : ℝ) := by linarith
    have h1_lr : 1 ≤ Real.log r := by linarith
    have hlogr_sq : Real.log ((n : ℝ) + 2) / 4 ≤ (Real.log r) ^ 2 :=
      hlogr_ge_quarter.trans (by nlinarith)
    have hdiv_le : (r + 1) / (Real.log r) ^ 2 ≤ (B + 1) / Real.log (Real.log 3) * 4 * Φ := by
      have h3_le : Real.log ((n : ℝ) + 2) * Real.log (Real.log 3) / 4 ≤
          (Real.log r) ^ 2 * Real.log (Real.log ((n : ℝ) + 2)) := by
        have := mul_le_mul hlogr_sq hlln2_pos hll3.le (by positivity); linarith
      rw [div_le_iff₀ (by positivity)]
      have hll3_ne := hll3.ne'; have hln2_ne : Real.log ((n : ℝ) + 2) ≠ 0 := by linarith
      have hstep1 := mul_le_mul_of_nonneg_right hr1_le
        (mul_nonneg hll3.le (by positivity : 0 ≤ Real.log ((n : ℝ) + 2)))
      have hstep2 : ((B + 1) * (n : ℝ)) * (Real.log (Real.log 3) * Real.log ((n : ℝ) + 2)) ≤
          ((B + 1) / Real.log (Real.log 3) * 4 * Φ * (Real.log r) ^ 2) *
            (Real.log (Real.log 3) * Real.log ((n : ℝ) + 2)) := by
        have := mul_le_mul_of_nonneg_left h3_le (show 0 ≤ (B + 1) * 4 * (n : ℝ) by positivity)
        have hstep3 : (B + 1) * 4 * ((Real.log r) ^ 2 * Real.log (Real.log ((n : ℝ) + 2))) *
            (n : ℝ) = ((B + 1) / Real.log (Real.log 3) * 4 * Φ * (Real.log r) ^ 2) *
              (Real.log (Real.log 3) * Real.log ((n : ℝ) + 2)) := by dsimp [Φ]; field_simp
        linarith
      exact le_of_mul_le_mul_right (hstep1.trans hstep2) (by positivity)
    have hmul_eq : C_exp * Real.log t * Φ =
        (6 * c₁ + c₂) * t * ((B + 1) / Real.log (Real.log 3) * 4 * Φ) := by
      dsimp [C_exp]; have h1 := hlogt.ne'; have h3 := hll3.ne'; field_simp
    rw [hmul_eq, show (6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t =
      (6 * c₁ + c₂) * t * ((r + 1) / (Real.log r) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right hterm1 hlogt.le
  linarith [show Real.log t * ((C_num + C_exp) * Φ) =
    C_num * Φ * Real.log t + C_exp * Real.log t * Φ by ring]

private lemma subexp_case_small {C M t : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (ht : 2 ≤ t)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr2 : 2 ≤ r) (hr_lt : r < max M (Real.sqrt (n : ℝ))) :
    Ring.choose (C * (r + 1) + (n : ℝ) - 1) n ≤
      t ^ ((C * (M + 2) + 1) * (max 0 (Real.log ((C * (M + 2) + 2))) / Real.log 3 + 1) * 28 /
        (Real.log (Real.log 3) * Real.log t) *
        ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) := by
  have ht0 : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hll3 := log_log_three_pos; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hlogn2_gt1 := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hn2_ge3)
  have hlln2_pos := Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hn2_ge3)
  set A : ℝ := C * (M + 2) + 1
  have hA1 : 1 ≤ A := by linarith [mul_nonneg hC (by linarith : 0 ≤ M + 2)]
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have hr_le : r ≤ M + Real.sqrt (n : ℝ) := by
    rcases lt_max_iff.mp hr_lt with hrM | hrsq <;> linarith [Real.sqrt_nonneg (n : ℝ)]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1_r
  have hCr_nn : 0 ≤ C * (r + 1) := mul_nonneg hC (by linarith)
  have hr_bound : C * (r + 1) + 1 ≤ A * Real.sqrt (n : ℝ) := by
    have h1 : r + 1 ≤ (M + 2) * Real.sqrt (n : ℝ) := by nlinarith
    exact ((by gcongr; linarith : C * (r + 1) + 1 ≤ C * ((M + 2) * Real.sqrt (n : ℝ)) +
      1 * Real.sqrt (n : ℝ)).trans_eq (by dsimp [A]; ring))
  set k : ℕ := Nat.ceil (C * (r + 1))
  have hk_le_real := (Nat.ceil_lt_add_one hCr_nn).le.trans hr_bound
  have hchoose_le :
      Ring.choose (C * (r + 1) + (n : ℝ) - 1) n ≤ ((Nat.choose (k + n) k : ℕ) : ℝ) := by
    have h1 := ring_choose_mono_of_nonneg hCr_nn (Nat.le_ceil (C * (r + 1))) n
    rw [show (k : ℝ) + (n : ℝ) - 1 = ((k + n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ k + n), Nat.cast_add, Nat.cast_one],
      Ring.choose_natCast] at h1
    have hch_mono := Nat.choose_le_choose n (by omega : k + n - 1 ≤ k + n)
    rw [← Nat.choose_symm_add] at hch_mono; exact h1.trans (by exact_mod_cast hch_mono)
  have hpow_le : ((Nat.choose (k + n) k : ℕ) : ℝ) ≤ ((A + 1) * (n : ℝ)) ^ k := by
    have hsqn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := ((mul_one _).symm.trans_le
      (mul_le_mul_of_nonneg_left hsqrt_ge1 (Real.sqrt_nonneg _))).trans_eq
      (Real.mul_self_sqrt hn_pos.le)
    have hkn_le : (k : ℝ) + (n : ℝ) ≤ (A + 1) * (n : ℝ) := by nlinarith
    exact (by exact_mod_cast Nat.choose_le_pow (k + n) k :
      ((Nat.choose (k + n) k : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ k).trans
      ((by push_cast; rfl : ((k + n : ℕ) : ℝ) ^ k = ((k : ℝ) + (n : ℝ)) ^ k).trans_le
        (pow_le_pow_left₀ (by positivity) hkn_le k))
  have hAn_gt1 : 1 < (A + 1) * (n : ℝ) := by nlinarith
  have hlog_An : Real.log ((A + 1) * (n : ℝ)) ≤
      (max 0 (Real.log (A + 1)) / Real.log 3 + 1) * Real.log ((n : ℝ) + 2) := by
    rw [Real.log_mul (by linarith) hn_pos.ne']
    have h2 := Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)
    linarith [log_le_ratio_mul (u := A + 1) (by norm_num : (1 : ℝ) < 3) hn2_ge3]
  have hlog_n2_sq :
      Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) ≤ 28 / Real.log (Real.log 3) * Φ := by
    have hq : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos
        (show 0 < (n : ℝ) + 2 by positivity) (1 / 4 : ℝ))
      rw [Real.log_rpow (show 0 < (n : ℝ) + 2 by positivity)] at h1; linarith
    have hsq_q : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ 16 * Real.sqrt ((n : ℝ) + 2) :=
      (pow_le_pow_left₀ (by linarith) hq 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 2) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num)
    have h3n : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt 3 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have hrt3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq_n : Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ 28 * (n : ℝ) := by
      calc Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2
          ≤ Real.sqrt (n : ℝ) * (16 * (Real.sqrt 3 * Real.sqrt (n : ℝ))) := by gcongr; linarith
        _ = (16 * Real.sqrt 3) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (16 * Real.sqrt 3) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ ≤ 28 * (n : ℝ) := by gcongr; linarith
    have hdiv_ln : Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) ≤
        28 * (n : ℝ) / Real.log ((n : ℝ) + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [show Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) =
        Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 by ring]
    have hll_fac : 28 * (n : ℝ) / Real.log ((n : ℝ) + 2) =
        28 / Real.log (Real.log 3) *
          ((n : ℝ) * Real.log (Real.log 3) / Real.log ((n : ℝ) + 2)) := by
      have := hll3.ne'; field_simp
    exact (hdiv_ln.trans_eq hll_fac).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlln2_pos hn_pos.le) (by linarith))
      (by positivity))
  refine (hchoose_le.trans hpow_le).trans ?_
  rw [← Real.rpow_natCast ((A + 1) * (n : ℝ)) k, Real.rpow_def_of_pos (by linarith),
    Real.rpow_def_of_pos ht0]
  apply Real.exp_le_exp.mpr
  have h1 : (k : ℝ) * Real.log ((A + 1) * (n : ℝ)) ≤ A * (max 0 (Real.log (A + 1)) /
      Real.log 3 + 1) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2)) :=
    (mul_le_mul hk_le_real hlog_An (Real.log_pos hAn_gt1).le (by positivity)).trans_eq (by ring)
  have hmul_eq : Real.log t * (A * (max 0 (Real.log (A + 1)) / Real.log 3 + 1) * 28 /
      (Real.log (Real.log 3) * Real.log t) * Φ) =
      A * (max 0 (Real.log (A + 1)) / Real.log 3 + 1) * (28 / Real.log (Real.log 3) * Φ) := by
    have h1' := hlogt.ne'; have h2' := hll3.ne'; field_simp
  rw [show C * (M + 2) + 2 = A + 1 by dsimp [A]; ring,
    mul_comm (Real.log ((A + 1) * (n : ℝ))) (k : ℝ), hmul_eq]
  exact h1.trans (mul_le_mul_of_nonneg_left hlog_n2_sq (by positivity))

/-- **Uniform $r = O(n)$ subexponential bound for `genFuncZ`**: for $c_1, c_2 \ge 0$, $t \ge 2$,
and $B \ge 1$, there exists $K > 0$ depending only on $c_1, c_2, t, B$ such that for all
$n \ge 1$ and $2 \le r \le B n$,
$\bigl| [u^n] Z_{c_1, c_2}(u) \bigr| \le t^{n/2 + K \frac{n \log \log(n+2)}{\log(n+2)}}$. -/
theorem abs_coeff_genFuncZ_le_subexp {c₁ c₂ t B : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ht : 2 ≤ t) (hB : 1 ≤ B) :
    ∃ K > 0, ∀ (n : ℕ) (r : ℝ), 1 ≤ n → 2 ≤ r → r ≤ B * (n : ℝ) →
      |PowerSeries.coeff n (genFuncZ c₁ c₂ t r)| ≤
        t ^ ((n : ℝ) / 2 +
          K * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) := by
  have ht0 : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hll3 := log_log_three_pos
  set M : ℝ := max 20000 (t ^ (Real.log t ^ 2))
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set C : ℝ := max c₁ c₂; have hC0 : 0 ≤ C := le_max_of_le_left hc₁
  set K₁ : ℝ := 4 * (max 0 (Real.log (1 + max 0 (Real.log B) / Real.log 3)) /
    Real.log (Real.log 3) + 1) +
    (6 * c₁ + c₂) * (B + 1) * t / (Real.log (Real.log 3) * Real.log t) * 4
  set K₂ : ℝ := (C * (M + 2) + 1) * (max 0 (Real.log (C * (M + 2) + 2)) / Real.log 3 + 1) * 28 /
    (Real.log (Real.log 3) * Real.log t)
  refine ⟨max 1 (max K₁ K₂), by positivity, fun n r hn hr2 hrB ↦ ?_⟩
  set K : ℝ := max 1 (max K₁ K₂)
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
  have hlogn2_gt1 := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hn2_ge3)
  have hlln2_pos := lt_of_lt_of_le hll3 (Real.log_le_log (by linarith)
    (Real.log_le_log (by norm_num) hn2_ge3))
  have hΦ_pos : 0 ≤ Φ := by positivity
  rw [Real.rpow_add ht0]
  by_cases hbig : max M (Real.sqrt (n : ℝ)) ≤ r
  · have hmain := abs_coeff_genFuncZ_le_exp hc₁ hc₂ ht (le_trans (le_max_left _ _) hbig) n
    have hcase := subexp_case_large hc₁ hc₂ ht hB hn (le_trans (le_max_left _ _) hbig)
      (le_trans (le_max_right _ _) hbig) hrB
    have hmono : t ^ (K₁ * Φ) ≤ t ^ (K * Φ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hΦ_pos)
    exact (by simpa [mul_assoc] using hmain : |PowerSeries.coeff n (genFuncZ c₁ c₂ t r)| ≤
      t ^ ((n : ℝ) / 2) * (t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
        Real.exp ((6 * c₁ + c₂) * (r + 1) / (Real.log r) ^ 2 * t))).trans
      (mul_le_mul_of_nonneg_left (hcase.trans hmono) (Real.rpow_nonneg ht0.le _))
  · have hmain := abs_coeff_genFuncZ_le_choose hc₁ hc₂ ht hr2 n
    have hcase := subexp_case_small hC0 hM_pos ht hn hr2 (lt_of_not_ge hbig)
    have hmono : t ^ (K₂ * Φ) ≤ t ^ (K * Φ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hΦ_pos)
    exact hmain.trans (mul_le_mul_of_nonneg_left (hcase.trans hmono) (Real.rpow_nonneg ht0.le _))

/-- Binomial coefficient bound for `paperGenFuncZ` (real `r`). -/
theorem abs_coeff_paperGenFuncZ_le_choose {t r : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (paperGenFuncZ t r)| ≤
      t ^ ((n : ℝ) / 2) * Ring.choose (10 * (r + 1) + (n : ℝ) - 1) n := by
  simpa [paperGenFuncZ_def] using abs_coeff_genFuncZ_le_choose (c₁ := 10) (c₂ := 10)
    (by norm_num) (by norm_num) ht hr n

/-- Binomial coefficient bound for `paperGenFuncZ` (natural `r`). -/
theorem abs_coeff_paperGenFuncZ_le_nat_choose {r : ℕ} {t : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    |PowerSeries.coeff n (paperGenFuncZ t r)| ≤
      t ^ ((n : ℝ) / 2) * (Nat.choose (10 * (r + 1) + n - 1) n : ℝ) := by
  simpa [paperGenFuncZ_def] using
    abs_coeff_genFuncZ_le_nat_choose (c₁ := 10) (c₂ := 10) (r := r) ht hr hn

/-- Explicit saddle-point bound for `paperGenFuncZ`. -/
theorem abs_coeff_paperGenFuncZ_le_exp {t r : ℝ} (ht : 2 ≤ t)
    (hr : max 20000 (t ^ (Real.log t ^ 2)) ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (paperGenFuncZ t r)| ≤
      t ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
        Real.exp (70 * (r + 1) / (Real.log r) ^ 2 * t) := by
  have h := abs_coeff_genFuncZ_le_exp (c₁ := 10) (c₂ := 10) (by norm_num) (by norm_num) ht hr n
  rw [paperGenFuncZ_def]; norm_num at h ⊢; exact h

/-- Uniform $r = O(n)$ subexponential bound for `paperGenFuncZ`. -/
theorem abs_coeff_paperGenFuncZ_le_subexp {t B : ℝ} (ht : 2 ≤ t) (hB : 1 ≤ B) :
    ∃ K > 0, ∀ (n : ℕ) (r : ℝ), 1 ≤ n → 2 ≤ r → r ≤ B * (n : ℝ) →
      |PowerSeries.coeff n (paperGenFuncZ t r)| ≤
        t ^ ((n : ℝ) / 2 +
          K * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) := by
  simpa [paperGenFuncZ_def] using
    abs_coeff_genFuncZ_le_subexp (c₁ := 10) (c₂ := 10) (by norm_num) (by norm_num) ht hB

/-- Binomial coefficient bound for `paperGenFuncZ20` (Lemma 5.8, real `r`). -/
theorem abs_coeff_paperGenFuncZ20_le_choose {t r : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (paperGenFuncZ20 t r)| ≤
      t ^ ((n : ℝ) / 2) * Ring.choose (20 * (r + 1) + (n : ℝ) - 1) n := by
  simpa [paperGenFuncZ20_def] using abs_coeff_genFuncZ_le_choose (c₁ := 20) (c₂ := 20)
    (by norm_num) (by norm_num) ht hr n

/-- Binomial coefficient bound for `paperGenFuncZ20` (Lemma 5.8, natural `r`). -/
theorem abs_coeff_paperGenFuncZ20_le_nat_choose {r : ℕ} {t : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    |PowerSeries.coeff n (paperGenFuncZ20 t r)| ≤
      t ^ ((n : ℝ) / 2) * (Nat.choose (20 * (r + 1) + n - 1) n : ℝ) := by
  simpa [paperGenFuncZ20_def] using
    abs_coeff_genFuncZ_le_nat_choose (c₁ := 20) (c₂ := 20) (r := r) ht hr hn

/-- Explicit saddle-point bound for `paperGenFuncZ20` (Lemma 5.8, constant `140`). -/
theorem abs_coeff_paperGenFuncZ20_le_exp {t r : ℝ} (ht : 2 ≤ t)
    (hr : max 200000 (t ^ (Real.log t ^ 2)) ≤ r) (n : ℕ) :
    |PowerSeries.coeff n (paperGenFuncZ20 t r)| ≤
      t ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) * Real.log (Real.log r) / Real.log r) *
        Real.exp (140 * (r + 1) / (Real.log r) ^ 2 * t) := by
  have hr' : max 20000 (t ^ (Real.log t ^ 2)) ≤ r :=
    le_trans (max_le_max_right _ (by norm_num)) hr
  have h := abs_coeff_genFuncZ_le_exp (c₁ := 20) (c₂ := 20) (by norm_num) (by norm_num) ht hr' n
  rw [paperGenFuncZ20_def]; norm_num at h ⊢; exact h

/-- Uniform $r = O(n)$ subexponential bound for `paperGenFuncZ20` (Lemma 5.8). -/
theorem abs_coeff_paperGenFuncZ20_le_subexp {t B : ℝ} (ht : 2 ≤ t) (hB : 1 ≤ B) :
    ∃ K > 0, ∀ (n : ℕ) (r : ℝ), 1 ≤ n → 2 ≤ r → r ≤ B * (n : ℝ) →
      |PowerSeries.coeff n (paperGenFuncZ20 t r)| ≤
        t ^ ((n : ℝ) / 2 +
          K * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) := by
  simpa [paperGenFuncZ20_def] using
    abs_coeff_genFuncZ_le_subexp (c₁ := 20) (c₂ := 20) (by norm_num) (by norm_num) ht hB

end GenFuncBounds

end Papers.arxiv_1810_00483
