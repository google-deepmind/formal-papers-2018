module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gilbert–Mosteller Indifference Numbers and Single-Threshold Poisson Limit

This module formalizes the Gilbert–Mosteller indifference-number theory (Eq. (1)) and the
single-threshold Poisson asymptotic limit (Eq. (3)) from Section 1 of Marcos Costa Santos Carreira,
*The pre-commitment best-choice problem: exact finite-n formulas* (`arXiv:1805.11556v2`,
`PreCommitment.tex`, lines 53–87).

## Main declarations

- **Gilbert–Mosteller indifference polynomial & equation (Eq. (1))**:
  - `Papers.arxiv_1805_11556.gmIndiffPoly`, `gmIndiffPoly_eq_sum_sub`: the Gilbert–Mosteller
    winning-probability polynomial with `m` future draws remaining and its simplified integral
    representation `∑ l ∈ Finset.Icc 1 m, (k ^ (m - l) - k ^ m) / l`.
  - `Papers.arxiv_1805_11556.gmIndiffDiff`, `Papers.arxiv_1805_11556.gmIndiffScaledDiff`: the
    indifference difference `gmIndiffPoly m k - k ^ m` and scaled difference
    `gmIndiffDiff m k / k ^ m`, with strict antitonicity `strictAntiOn_gmIndiffScaledDiff` on
    `(0, ∞)` and unique root theorem `existsUnique_gmIndiffDiff_eq_zero`.
- **Indifference numbers, monotonicity & numerical enclosures (Section 1, Eq. (1))**:
  - `Papers.arxiv_1805_11556.gmIndiffNumber`, `gmIndiffNumber_strictMono`,
    `strictMonoOn_gmIndiffNumber`, `monotone_gmIndiffNumber`.
  - `Papers.arxiv_1805_11556.gmDecisionNumbers`, `strictAnti_gmDecisionNumbers`,
    `gmDecisionNumbers_last`.
  - Exact closed forms `gmIndiffNumber_one` (`0`), `gmIndiffNumber_two` (`1 / 2`),
    `gmIndiffNumber_three` (`(1 + Real.sqrt 6) / 5`), and certified enclosures
    `abs_gmIndiffNumber_three_sub`, `abs_gmIndiffNumber_four_sub`,
    `abs_gmIndiffNumber_five_sub`.
- **Single-threshold Poisson limit (Eq. (3))**:
  - `Papers.arxiv_1805_11556.gmSingleKAsymp`, `summable_gmSingleKAsymp`,
    `gmSingleKAsymp_zero`, `gmSingleKAsymp_nonneg`, `gmSingleKAsymp_pos`.
  - `gmSingleKAsymp_eq_exp_mul_integral`, `gmSingleKAsymp_eq_integral_sub`: exact integral
    representations `exp (-μ) * ∫ t in 0..μ, (exp t - 1) / t` and
    `∫ u in 0..μ, (exp (-u) - exp (-μ)) / (μ - u)`.
  - `gmSingleKAsymp_ge_partialSum`, `gmSingleKAsymp_le_partialSum_add_tail`,
    `abs_gmSingleKAsymp_sub_1503`: general geometric-tail bounds and certified numerical enclosure
    `|gmSingleKAsymp 1.503 - 0.51735| < 1e-4`.

## Source correspondence

- `PreCommitment.tex` (`arXiv:1805.11556v2`):
  - Section 1, Eq. (1) (lines 57–68): `gmIndiffPoly`, `gmIndiffDiff`,
    `existsUnique_gmIndiffDiff_eq_zero`, `gmIndiffNumber`, `gmDecisionNumbers`,
    `gmIndiffNumber_one`, `gmIndiffNumber_two`, `gmIndiffNumber_three`,
    `abs_gmIndiffNumber_three_sub`. (Note: lines 57–68 write `i = n - r` before Eq. (1) while
    listing the 1-based values `d₁ = 0`, `d₂ = 1 / 2`, `d₃ = 0.68990`; `gmIndiffNumber i` adopts
    this 1-based indexing directly.)
  - Section 1, Eq. (3) (lines 84–87): `gmSingleKAsymp`, `gmSingleKAsymp_eq_exp_mul_integral`,
    `abs_gmSingleKAsymp_sub_1503`.
-/

public section

open Finset MeasureTheory Real Set
open scoped Interval

namespace Papers.arxiv_1805_11556

/-! ### Gilbert–Mosteller indifference polynomial and algebraic identity -/

/-- The Gilbert–Mosteller indifference winning-probability polynomial with `m` future draws
remaining after the current draw at threshold `k`, namely
`∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (1 - k) ^ j / j`. -/
noncomputable def gmIndiffPoly (m : ℕ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (1 - k) ^ j / j

theorem gmIndiffPoly_def (m : ℕ) (k : ℝ) :
    gmIndiffPoly m k =
      ∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (1 - k) ^ j / j := by rfl

@[simp, grind =]
theorem gmIndiffPoly_zero (k : ℝ) : gmIndiffPoly 0 k = 0 := by
  simp [gmIndiffPoly_def]

@[simp, grind =]
theorem gmIndiffPoly_eval_one (m : ℕ) : gmIndiffPoly m 1 = 0 := by
  rw [gmIndiffPoly_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  simp [zero_pow (by omega : j ≠ 0)]

/-- Evaluation of `gmIndiffPoly m` at `k = 0` for `m ≥ 1`: `gmIndiffPoly m 0 = 1 / m`. -/
theorem gmIndiffPoly_eval_zero {m : ℕ} (hm : 1 ≤ m) : gmIndiffPoly m 0 = 1 / m := by
  rw [gmIndiffPoly_def]
  rw [Finset.sum_eq_single m]
  · simp [Nat.choose_self]
  · intro j hj hjm
    have hlt : j < m := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjm
    simp [zero_pow (by omega : m - j ≠ 0)]
  · intro hm_mem
    exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hm_mem

/-- Nonnegativity of `gmIndiffPoly m k` for thresholds `k ∈ [0, 1]`. -/
theorem gmIndiffPoly_nonneg {m : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    0 ≤ gmIndiffPoly m k := by
  rw [gmIndiffPoly_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1k : 0 ≤ 1 - k := sub_nonneg.mpr hk1
  positivity

private lemma gmIndiffPoly_integrand_eq {m : ℕ} {k x : ℝ} (hx : x ≠ k) :
    (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (x - k) ^ (j - 1)) =
      ∑ l ∈ Finset.Icc 1 m, k ^ (m - l) * x ^ (l - 1) := by
  have hxk : x - k ≠ 0 := sub_ne_zero.mpr hx
  apply mul_right_cancel₀ hxk
  rw [Finset.sum_mul, Finset.sum_mul]
  have hL :
      (∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (x - k) ^ (j - 1) * (x - k)) =
        x ^ m - k ^ m := by
    have hterm :
        ∀ j ∈ Finset.Icc 1 m,
          (m.choose j : ℝ) * k ^ (m - j) * (x - k) ^ (j - 1) * (x - k) =
            (x - k) ^ j * k ^ (m - j) * (m.choose j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [mul_assoc _ ((x - k) ^ (j - 1)), ← pow_succ, Nat.sub_add_cancel hj1]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hbin := (add_pow (x - k) k m).symm
    rw [sub_add_cancel] at hbin
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)] at hbin
    have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
      ext j
      simp
    rw [hIco] at hbin
    simp only [pow_zero, tsub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hbin
    linarith
  have hR :
      (∑ l ∈ Finset.Icc 1 m, k ^ (m - l) * x ^ (l - 1) * (x - k)) = x ^ m - k ^ m := by
    have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
      ext l
      simp
    rw [hIco]
    have hshift :
        (∑ l ∈ Finset.Ico 1 (m + 1), k ^ (m - l) * x ^ (l - 1) * (x - k)) =
          ∑ r ∈ Finset.range m, x ^ r * k ^ (m - 1 - r) * (x - k) := by
      rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : 1 + r - 1 = r := by omega
      have h2 : m - (1 + r) = m - 1 - r := by omega
      rw [h1, h2, mul_comm (k ^ (m - 1 - r)) (x ^ r)]
    rw [hshift, ← Finset.sum_mul, geom_sum₂_mul]
  rw [hL, hR]

/-- Exact algebraic representation of the Gilbert–Mosteller indifference polynomial, obtained by
integrating `(x ^ m - k ^ m) / (x - k)` over `[k, 1]`. -/
theorem gmIndiffPoly_eq_sum_sub (m : ℕ) (k : ℝ) :
    gmIndiffPoly m k = ∑ l ∈ Finset.Icc 1 m, (k ^ (m - l) - k ^ m) / l := by
  have hL :
      gmIndiffPoly m k =
        ∫ x in k..1, ∑ j ∈ Finset.Icc 1 m, (m.choose j : ℝ) * k ^ (m - j) * (x - k) ^ (j - 1) := by
    rw [intervalIntegral.integral_finsetSum
      fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
    rw [gmIndiffPoly_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_cast : (↑(j - 1) : ℝ) + 1 = j := by exact_mod_cast Nat.sub_add_cancel hj1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (j - 1)) k, sub_self,
      integral_pow, Nat.sub_add_cancel hj1, hj_cast, zero_pow (by omega : j ≠ 0), sub_zero]
    ring
  have hR :
      (∑ l ∈ Finset.Icc 1 m, (k ^ (m - l) - k ^ m) / l) =
        ∫ x in k..1, ∑ l ∈ Finset.Icc 1 m, k ^ (m - l) * x ^ (l - 1) := by
    rw [intervalIntegral.integral_finsetSum
      fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
    have hl_cast : (↑(l - 1) : ℝ) + 1 = l := by exact_mod_cast Nat.sub_add_cancel hl1
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hl1, hl_cast,
      one_pow, mul_div_assoc', mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hlm]
  rw [hL, hR]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ k :=
    compl_mem_ae_iff.mpr (measure_singleton k)
  filter_upwards [hne] with x hx _
  exact gmIndiffPoly_integrand_eq hx

/-! ### Indifference difference, scaled difference, existence and uniqueness -/

/-- Difference `gmIndiffPoly m k - k ^ m`, whose unique root in `(0, 1)` for `m ≥ 1` gives the
Gilbert–Mosteller indifference number with `m` future draws remaining. -/
noncomputable def gmIndiffDiff (m : ℕ) (k : ℝ) : ℝ := gmIndiffPoly m k - k ^ m

theorem gmIndiffDiff_def (m : ℕ) (k : ℝ) :
    gmIndiffDiff m k = gmIndiffPoly m k - k ^ m := by rfl

theorem gmIndiffDiff_eq_sum_sub (m : ℕ) (k : ℝ) :
    gmIndiffDiff m k = (∑ l ∈ Finset.Icc 1 m, (k ^ (m - l) - k ^ m) / l) - k ^ m := by
  rw [gmIndiffDiff_def, gmIndiffPoly_eq_sum_sub]

theorem gmIndiffDiff_eq_zero_iff (m : ℕ) (k : ℝ) :
    gmIndiffDiff m k = 0 ↔ gmIndiffPoly m k = k ^ m := by
  rw [gmIndiffDiff_def, sub_eq_zero]

/-- Evaluation of `gmIndiffDiff m` at `k = 0` for `m ≥ 1`: `gmIndiffDiff m 0 = 1 / m`. -/
theorem gmIndiffDiff_eval_zero {m : ℕ} (hm : 1 ≤ m) : gmIndiffDiff m 0 = 1 / m := by
  rw [gmIndiffDiff_def, gmIndiffPoly_eval_zero hm, zero_pow (by omega), sub_zero]

/-- Positivity of `gmIndiffDiff m` at `k = 0` for `m ≥ 1`. -/
theorem gmIndiffDiff_eval_zero_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gmIndiffDiff m 0 := by
  rw [gmIndiffDiff_eval_zero hm]
  positivity

@[simp, grind =]
theorem gmIndiffDiff_eval_one (m : ℕ) : gmIndiffDiff m 1 = -1 := by
  simp [gmIndiffDiff_def]

/-- Continuity of `gmIndiffDiff m` on `ℝ`. -/
theorem continuous_gmIndiffDiff (m : ℕ) : Continuous (gmIndiffDiff m) := by
  unfold gmIndiffDiff gmIndiffPoly
  fun_prop

/-- Scaled indifference difference `∑ l ∈ Finset.Icc 1 m, (k⁻¹ ^ l - 1) / l - 1`, equal to
`gmIndiffDiff m k / k ^ m` for `k ≠ 0` and strictly antitone on `(0, ∞)` for `m ≥ 1`. -/
noncomputable def gmIndiffScaledDiff (m : ℕ) (k : ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 m, (k⁻¹ ^ l - 1) / l) - 1

theorem gmIndiffScaledDiff_def (m : ℕ) (k : ℝ) :
    gmIndiffScaledDiff m k = (∑ l ∈ Finset.Icc 1 m, (k⁻¹ ^ l - 1) / l) - 1 := by rfl

/-- Factorization `gmIndiffDiff m k = k ^ m * gmIndiffScaledDiff m k` away from `k = 0`. -/
theorem gmIndiffDiff_eq_pow_mul_scaledDiff {m : ℕ} {k : ℝ} (hk : k ≠ 0) :
    gmIndiffDiff m k = k ^ m * gmIndiffScaledDiff m k := by
  rw [gmIndiffDiff_eq_sum_sub, gmIndiffScaledDiff_def, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
  have hk_pow : k ^ m * k⁻¹ ^ l = k ^ (m - l) := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (pow_sub₀ k hk hlm).symm
  rw [mul_div_assoc', mul_sub, mul_one, hk_pow]

theorem gmIndiffDiff_eq_zero_iff_scaledDiff {m : ℕ} {k : ℝ} (hk : k ≠ 0) :
    gmIndiffDiff m k = 0 ↔ gmIndiffScaledDiff m k = 0 := by
  rw [gmIndiffDiff_eq_pow_mul_scaledDiff hk, mul_eq_zero]
  simp [pow_ne_zero m hk]

theorem gmIndiffDiff_pos_iff_scaledDiff {m : ℕ} {k : ℝ} (hk : 0 < k) :
    0 < gmIndiffDiff m k ↔ 0 < gmIndiffScaledDiff m k := by
  rw [gmIndiffDiff_eq_pow_mul_scaledDiff hk.ne', mul_pos_iff_of_pos_left (pow_pos hk m)]

theorem gmIndiffDiff_neg_iff_scaledDiff {m : ℕ} {k : ℝ} (hk : 0 < k) :
    gmIndiffDiff m k < 0 ↔ gmIndiffScaledDiff m k < 0 := by
  rw [gmIndiffDiff_eq_pow_mul_scaledDiff hk.ne', mul_neg_iff]
  have hpos : 0 < k ^ m := pow_pos hk m
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 hpos.not_gt),
    fun h ↦ Or.inl ⟨hpos, h⟩⟩

/-- For `m ≥ 1`, the scaled difference `gmIndiffScaledDiff m` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_gmIndiffScaledDiff {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (gmIndiffScaledDiff m) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [gmIndiffScaledDiff_def, gmIndiffScaledDiff_def, sub_lt_sub_iff_right]
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
  have hpow : b⁻¹ ^ l < a⁻¹ ^ l := pow_lt_pow_left₀ hinv (inv_pos.mpr hb).le (by omega)
  exact div_lt_div_of_pos_right (sub_lt_sub_right hpow 1) hl_pos

/-- For `m ≥ 1`, the Gilbert–Mosteller indifference equation `gmIndiffPoly m k = k ^ m` has a
unique solution `k ∈ (0, 1)`. -/
theorem existsUnique_gmIndiffDiff_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∃! k ∈ Set.Ioo (0 : ℝ) 1, gmIndiffPoly m k = k ^ m := by
  have hcont : ContinuousOn (gmIndiffDiff m) (Set.Icc 0 1) :=
    (continuous_gmIndiffDiff m).continuousOn
  have hval : (0 : ℝ) ∈ Set.Icc (gmIndiffDiff m 1) (gmIndiffDiff m 0) := by
    rw [gmIndiffDiff_eval_one, gmIndiffDiff_eval_zero hm]
    exact ⟨by norm_num, by positivity⟩
  obtain ⟨k, hk_Icc, hk_eq⟩ := intermediate_value_Icc' zero_le_one hcont hval
  have hk0 : k ≠ 0 := by
    rintro rfl
    linarith [gmIndiffDiff_eval_zero_pos hm]
  have hk1 : k ≠ 1 := by
    rintro rfl
    linarith [gmIndiffDiff_eval_one m]
  have hk_Ioo : k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hk_Icc.1 hk0.symm, lt_of_le_of_ne hk_Icc.2 hk1⟩
  refine ⟨k, ⟨hk_Ioo, (gmIndiffDiff_eq_zero_iff m k).mp hk_eq⟩, fun k' ⟨hk'_Ioo, hk'_eq⟩ ↦ ?_⟩
  have hk_scaled : gmIndiffScaledDiff m k = 0 :=
    (gmIndiffDiff_eq_zero_iff_scaledDiff hk0).mp hk_eq
  have hk'_scaled : gmIndiffScaledDiff m k' = 0 :=
    (gmIndiffDiff_eq_zero_iff_scaledDiff hk'_Ioo.1.ne').mp
      ((gmIndiffDiff_eq_zero_iff m k').mpr hk'_eq)
  exact ((strictAntiOn_gmIndiffScaledDiff hm).injOn hk'_Ioo.1 hk_Ioo.1
    (hk'_scaled.trans hk_scaled.symm))

/-- For `m ≥ 1`, the Gilbert–Mosteller indifference equation `gmIndiffPoly m k = k ^ m` also has a
unique solution on the closed interval `[0, 1]`. -/
theorem existsUnique_gmIndiffDiff_eq_zero_Icc {m : ℕ} (hm : 1 ≤ m) :
    ∃! k ∈ Set.Icc (0 : ℝ) 1, gmIndiffPoly m k = k ^ m := by
  obtain ⟨k, ⟨hk_Ioo, hk_eq⟩, hk_uniq⟩ := existsUnique_gmIndiffDiff_eq_zero hm
  refine ⟨k, ⟨Set.Ioo_subset_Icc_self hk_Ioo, hk_eq⟩, fun k' ⟨hk'_Icc, hk'_eq⟩ ↦ ?_⟩
  have hk'0 : k' ≠ 0 := by
    rintro rfl
    have h0 := (gmIndiffDiff_eq_zero_iff m 0).mpr hk'_eq
    linarith [gmIndiffDiff_eval_zero_pos hm]
  have hk'1 : k' ≠ 1 := by
    rintro rfl
    have h1 := (gmIndiffDiff_eq_zero_iff m 1).mpr hk'_eq
    linarith [gmIndiffDiff_eval_one m]
  exact hk_uniq k' ⟨⟨lt_of_le_of_ne hk'_Icc.1 hk'0.symm, lt_of_le_of_ne hk'_Icc.2 hk'1⟩, hk'_eq⟩

/-! ### Gilbert–Mosteller indifference numbers and decision numbers -/

/-- The `i`-th Gilbert–Mosteller indifference number `k_i` indexed by the total number of rounds
remaining including the current round: `0` for `i ≤ 1`, and for `i ≥ 2` the unique root
`k ∈ (0, 1)` of `gmIndiffPoly (i - 1) k = k ^ (i - 1)`. -/
noncomputable def gmIndiffNumber (i : ℕ) : ℝ :=
  if h : 2 ≤ i then (existsUnique_gmIndiffDiff_eq_zero (by omega : 1 ≤ i - 1)).choose else 0

theorem gmIndiffNumber_def (i : ℕ) :
    gmIndiffNumber i =
      if h : 2 ≤ i then (existsUnique_gmIndiffDiff_eq_zero (by omega : 1 ≤ i - 1)).choose
      else 0 := by
  rfl

/-- Characterization of `gmIndiffNumber i = 0` for `i ≤ 1`. -/
theorem gmIndiffNumber_of_le_one {i : ℕ} (hi : i ≤ 1) : gmIndiffNumber i = 0 := by
  rw [gmIndiffNumber_def]
  split_ifs with h
  · omega
  · rfl

@[simp, grind =]
theorem gmIndiffNumber_zero : gmIndiffNumber 0 = 0 := gmIndiffNumber_of_le_one (by omega)

@[simp, grind =]
theorem gmIndiffNumber_one : gmIndiffNumber 1 = 0 := gmIndiffNumber_of_le_one le_rfl

/-- For `i ≥ 2`, `gmIndiffNumber i` lies in the open unit interval `(0, 1)`. -/
theorem gmIndiffNumber_mem_Ioo {i : ℕ} (hi : 2 ≤ i) :
    gmIndiffNumber i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [gmIndiffNumber_def]
  split_ifs
  exact (existsUnique_gmIndiffDiff_eq_zero (by omega : 1 ≤ i - 1)).choose_spec.1.1

/-- Positivity of `gmIndiffNumber i` for `i ≥ 2`. -/
theorem gmIndiffNumber_pos {i : ℕ} (hi : 2 ≤ i) : 0 < gmIndiffNumber i :=
  (gmIndiffNumber_mem_Ioo hi).1

/-- Strict upper bound `gmIndiffNumber i < 1` for `i ≥ 2`. -/
theorem gmIndiffNumber_lt_one {i : ℕ} (hi : 2 ≤ i) : gmIndiffNumber i < 1 :=
  (gmIndiffNumber_mem_Ioo hi).2

/-- Nonnegativity of `gmIndiffNumber i` for all `i : ℕ`. -/
theorem gmIndiffNumber_nonneg (i : ℕ) : 0 ≤ gmIndiffNumber i := by
  rcases le_or_gt i 1 with hi | hi
  · simp [gmIndiffNumber_of_le_one hi]
  · exact (gmIndiffNumber_pos hi).le

theorem gmIndiffNumber_pos_iff (i : ℕ) : 0 < gmIndiffNumber i ↔ 2 ≤ i := by
  constructor
  · intro hpos
    by_contra hlt
    have hi1 : i ≤ 1 := by omega
    rw [gmIndiffNumber_of_le_one hi1] at hpos
    exact lt_irrefl 0 hpos
  · exact gmIndiffNumber_pos

theorem gmIndiffNumber_eq_zero_iff (i : ℕ) : gmIndiffNumber i = 0 ↔ i ≤ 1 := by
  constructor
  · intro h0
    by_contra hi
    have hi2 : 2 ≤ i := by omega
    linarith [gmIndiffNumber_pos hi2]
  · exact gmIndiffNumber_of_le_one

/-- For `i ≥ 2`, `gmIndiffNumber i` solves the Gilbert–Mosteller indifference equation
`gmIndiffPoly (i - 1) k = k ^ (i - 1)`. -/
theorem gmIndiffPoly_gmIndiffNumber {i : ℕ} (hi : 2 ≤ i) :
    gmIndiffPoly (i - 1) (gmIndiffNumber i) = gmIndiffNumber i ^ (i - 1) := by
  rw [gmIndiffNumber_def]
  split_ifs
  exact (existsUnique_gmIndiffDiff_eq_zero (by omega : 1 ≤ i - 1)).choose_spec.1.2

/-- For `i ≥ 2`, `gmIndiffDiff (i - 1) (gmIndiffNumber i) = 0`. -/
theorem gmIndiffDiff_gmIndiffNumber {i : ℕ} (hi : 2 ≤ i) :
    gmIndiffDiff (i - 1) (gmIndiffNumber i) = 0 :=
  (gmIndiffDiff_eq_zero_iff (i - 1) (gmIndiffNumber i)).mpr (gmIndiffPoly_gmIndiffNumber hi)

/-- For `i ≥ 2`, `gmIndiffScaledDiff (i - 1) (gmIndiffNumber i) = 0`. -/
theorem gmIndiffScaledDiff_gmIndiffNumber {i : ℕ} (hi : 2 ≤ i) :
    gmIndiffScaledDiff (i - 1) (gmIndiffNumber i) = 0 :=
  (gmIndiffDiff_eq_zero_iff_scaledDiff (gmIndiffNumber_pos hi).ne').mp
    (gmIndiffDiff_gmIndiffNumber hi)

theorem gmIndiffNumber_eq_iff {i : ℕ} (hi : 2 ≤ i) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    gmIndiffNumber i = k ↔ gmIndiffPoly (i - 1) k = k ^ (i - 1) := by
  constructor
  · rintro rfl
    exact gmIndiffPoly_gmIndiffNumber hi
  · intro hpoly
    obtain ⟨r, ⟨hr_Icc, hr_eq⟩, hr_uniq⟩ :=
      existsUnique_gmIndiffDiff_eq_zero_Icc (by omega : 1 ≤ i - 1)
    have h1 := hr_uniq (gmIndiffNumber i)
      ⟨Set.Ioo_subset_Icc_self (gmIndiffNumber_mem_Ioo hi), gmIndiffPoly_gmIndiffNumber hi⟩
    have h2 := hr_uniq k ⟨hk, hpoly⟩
    exact h1.trans h2.symm

/-- Lower-bound bracketing criterion for `gmIndiffNumber i` via positivity of `gmIndiffDiff`. -/
theorem lt_gmIndiffNumber_of_gmIndiffDiff_pos {i : ℕ} (hi : 2 ≤ i) {a : ℝ} (ha : 0 < a)
    (hdiff : 0 < gmIndiffDiff (i - 1) a) : a < gmIndiffNumber i := by
  have hscaled_pos : 0 < gmIndiffScaledDiff (i - 1) a :=
    (gmIndiffDiff_pos_iff_scaledDiff ha).mp hdiff
  have hlt : gmIndiffScaledDiff (i - 1) (gmIndiffNumber i) < gmIndiffScaledDiff (i - 1) a := by
    rw [gmIndiffScaledDiff_gmIndiffNumber hi]
    exact hscaled_pos
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact lt_irrefl _ hlt
  · exact (strictAntiOn_gmIndiffScaledDiff (by omega : 1 ≤ i - 1)
      (gmIndiffNumber_pos hi) ha hgt).not_gt hlt

/-- Upper-bound bracketing criterion for `gmIndiffNumber i` via negativity of `gmIndiffDiff`. -/
theorem gmIndiffNumber_lt_of_gmIndiffDiff_neg {i : ℕ} (hi : 2 ≤ i) {b : ℝ} (hb : 0 < b)
    (hdiff : gmIndiffDiff (i - 1) b < 0) : gmIndiffNumber i < b := by
  have hscaled_neg : gmIndiffScaledDiff (i - 1) b < 0 :=
    (gmIndiffDiff_neg_iff_scaledDiff hb).mp hdiff
  have hlt : gmIndiffScaledDiff (i - 1) b < gmIndiffScaledDiff (i - 1) (gmIndiffNumber i) := by
    rw [gmIndiffScaledDiff_gmIndiffNumber hi]
    exact hscaled_neg
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact lt_irrefl _ hlt
  · exact (strictAntiOn_gmIndiffScaledDiff (by omega : 1 ≤ i - 1)
      hb (gmIndiffNumber_pos hi) hgt).not_gt hlt

/-- Below the indifference number (`0 ≤ k < gmIndiffNumber i`), `gmIndiffDiff (i - 1) k > 0`. -/
theorem gmIndiffDiff_pos_of_lt_gmIndiffNumber {i : ℕ} (hi : 2 ≤ i) {k : ℝ} (hk0 : 0 ≤ k)
    (hk : k < gmIndiffNumber i) : 0 < gmIndiffDiff (i - 1) k := by
  rcases eq_or_lt_of_le hk0 with rfl | hk_pos
  · exact gmIndiffDiff_eval_zero_pos (by omega : 1 ≤ i - 1)
  · rw [gmIndiffDiff_pos_iff_scaledDiff hk_pos, ← gmIndiffScaledDiff_gmIndiffNumber hi]
    exact strictAntiOn_gmIndiffScaledDiff (by omega : 1 ≤ i - 1) hk_pos (gmIndiffNumber_pos hi) hk

/-- Above the indifference number (`gmIndiffNumber i < k`), `gmIndiffDiff (i - 1) k < 0`. -/
theorem gmIndiffDiff_neg_of_gmIndiffNumber_lt {i : ℕ} (hi : 2 ≤ i) {k : ℝ}
    (hk : gmIndiffNumber i < k) : gmIndiffDiff (i - 1) k < 0 := by
  have hk_pos : 0 < k := (gmIndiffNumber_pos hi).trans hk
  rw [gmIndiffDiff_neg_iff_scaledDiff hk_pos, ← gmIndiffScaledDiff_gmIndiffNumber hi]
  exact strictAntiOn_gmIndiffScaledDiff (by omega : 1 ≤ i - 1) (gmIndiffNumber_pos hi) hk_pos hk

/-- The Gilbert–Mosteller indifference numbers `k_i` are strictly increasing for `1 ≤ i < j`. -/
theorem gmIndiffNumber_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    gmIndiffNumber i < gmIndiffNumber j := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [gmIndiffNumber_one]
    exact gmIndiffNumber_pos hij
  · set k := gmIndiffNumber i
    have hk_mem := gmIndiffNumber_mem_Ioo hi2
    have hsub : i - 1 < j - 1 := by omega
    have hsplit :
        Finset.Icc 1 (j - 1) = Finset.Icc 1 (i - 1) ∪ Finset.Ioc (i - 1) (j - 1) := by
      ext l
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Ioc (i - 1) (j - 1)) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      exact absurd (Finset.mem_Icc.mp hl1).2 (Finset.mem_Ioc.mp hl2).1.not_ge
    have hscaled :
        gmIndiffScaledDiff (j - 1) k =
          gmIndiffScaledDiff (i - 1) k +
            ∑ l ∈ Finset.Ioc (i - 1) (j - 1), (k⁻¹ ^ l - 1) / l := by
      rw [gmIndiffScaledDiff_def, gmIndiffScaledDiff_def, hsplit, Finset.sum_union hdisj]
      ring
    have htail_pos : 0 < ∑ l ∈ Finset.Ioc (i - 1) (j - 1), (k⁻¹ ^ l - 1) / l := by
      refine Finset.sum_pos (fun l hl ↦ ?_) ⟨j - 1, Finset.mem_Ioc.mpr ⟨hsub, le_rfl⟩⟩
      have hl1 : 1 ≤ l := by
        have := (Finset.mem_Ioc.mp hl).1
        omega
      have hk_inv : 1 < k⁻¹ := one_lt_inv₀ hk_mem.1 |>.mpr hk_mem.2
      have hpow : 1 < k⁻¹ ^ l := one_lt_pow₀ hk_inv (by omega)
      positivity
    have hpos_scaled : 0 < gmIndiffScaledDiff (j - 1) k := by
      rw [hscaled, gmIndiffScaledDiff_gmIndiffNumber hi2, zero_add]
      exact htail_pos
    exact lt_gmIndiffNumber_of_gmIndiffDiff_pos (by omega) hk_mem.1
      ((gmIndiffDiff_pos_iff_scaledDiff hk_mem.1).mpr hpos_scaled)

/-- `gmIndiffNumber` is strictly monotone on `Set.Ici 1`. -/
theorem strictMonoOn_gmIndiffNumber : StrictMonoOn gmIndiffNumber (Set.Ici 1) :=
  fun _ hi _ _ hij ↦ gmIndiffNumber_strictMono hi hij

/-- `gmIndiffNumber` is monotone on all of `ℕ`. -/
theorem monotone_gmIndiffNumber : Monotone gmIndiffNumber := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases le_or_gt i 1 with hi1 | hi1
    · rw [gmIndiffNumber_of_le_one hi1]
      exact gmIndiffNumber_nonneg j
    · exact (gmIndiffNumber_strictMono hi1.le hlt).le

/-- Decision numbers for the `n`-round Gilbert–Mosteller game, reversing `gmIndiffNumber` via
`r ↦ gmIndiffNumber (n - r)` on `Fin n`. -/
noncomputable def gmDecisionNumbers (n : ℕ) (r : Fin n) : ℝ := gmIndiffNumber (n - r)

theorem gmDecisionNumbers_def (n : ℕ) (r : Fin n) :
    gmDecisionNumbers n r = gmIndiffNumber (n - r) := by rfl

@[simp, grind =]
theorem gmDecisionNumbers_apply (n : ℕ) (r : Fin n) :
    gmDecisionNumbers n r = gmIndiffNumber (n - r) := by rfl

/-- The decision numbers `gmDecisionNumbers n` are strictly antitone on `Fin n`. -/
theorem strictAnti_gmDecisionNumbers (n : ℕ) : StrictAnti (gmDecisionNumbers n) := by
  intro r s hrs
  rw [gmDecisionNumbers_apply, gmDecisionNumbers_apply]
  have hr : 1 ≤ n - s.val := Nat.sub_pos_of_lt s.isLt
  have hlt : n - s.val < n - r.val := by
    have hrn : r.val < s.val := hrs
    have hsn : s.val < n := s.isLt
    omega
  exact gmIndiffNumber_strictMono hr hlt

/-- The final-round decision number in an `(n + 1)`-round game is `0`. -/
theorem gmDecisionNumbers_last (n : ℕ) : gmDecisionNumbers (n + 1) (Fin.last n) = 0 := by
  simp [gmDecisionNumbers_apply]

/-- Nonnegativity of decision numbers `gmDecisionNumbers n r`. -/
theorem gmDecisionNumbers_nonneg (n : ℕ) (r : Fin n) : 0 ≤ gmDecisionNumbers n r :=
  gmIndiffNumber_nonneg (n - r)

/-- Positivity of non-final decision numbers `gmDecisionNumbers n r` for `r.val + 1 < n`. -/
theorem gmDecisionNumbers_pos {n : ℕ} {r : Fin n} (hr : r.val + 1 < n) :
    0 < gmDecisionNumbers n r := by
  rw [gmDecisionNumbers_apply]
  exact gmIndiffNumber_pos (by omega)

/-- Strict upper bound `gmDecisionNumbers n r < 1`. -/
theorem gmDecisionNumbers_lt_one (n : ℕ) (r : Fin n) : gmDecisionNumbers n r < 1 := by
  rw [gmDecisionNumbers_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.sub_pos_of_lt r.isLt)) with h1 | h2
  · rw [← h1, gmIndiffNumber_one]
    exact one_pos
  · exact gmIndiffNumber_lt_one h2

/-! ### Exact closed forms and certified enclosures -/

private lemma gmIndiffDiff_one (k : ℝ) : gmIndiffDiff 1 k = 1 - 2 * k := by
  rw [gmIndiffDiff_eq_sum_sub]
  simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero, pow_one, Nat.cast_one,
    div_one]
  ring

private lemma gmIndiffDiff_two (k : ℝ) :
    gmIndiffDiff 2 k = 1 / 2 + k - 5 / 2 * k ^ 2 := by
  rw [gmIndiffDiff_eq_sum_sub, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  ring

private lemma gmIndiffDiff_three (k : ℝ) :
    gmIndiffDiff 3 k = 1 / 3 + k / 2 + k ^ 2 - 17 / 6 * k ^ 3 := by
  rw [gmIndiffDiff_eq_sum_sub, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  ring

private lemma gmIndiffDiff_four (k : ℝ) :
    gmIndiffDiff 4 k = 1 / 4 + k / 3 + k ^ 2 / 2 + k ^ 3 - 37 / 12 * k ^ 4 := by
  rw [gmIndiffDiff_eq_sum_sub, Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  ring

/-- Exact value `d₂ = 1 / 2` (Section 1, Eq. (1)). -/
theorem gmIndiffNumber_two : gmIndiffNumber 2 = 1 / 2 := by
  rw [gmIndiffNumber_eq_iff (by decide : 2 ≤ 2) ⟨by norm_num, by norm_num⟩,
    ← gmIndiffDiff_eq_zero_iff, gmIndiffDiff_one]
  norm_num

/-- Exact closed form `d₃ = (1 + √6) / 5` (Section 1, Eq. (1)). -/
theorem gmIndiffNumber_three : gmIndiffNumber 3 = (1 + Real.sqrt 6) / 5 := by
  have hsqrt_gt : 2 < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmem : (1 + Real.sqrt 6) / 5 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [gmIndiffNumber_eq_iff (by decide : 2 ≤ 3) hmem, ← gmIndiffDiff_eq_zero_iff, gmIndiffDiff_two]
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma gmIndiffNumber_abs_lt_of_bracket {i : ℕ} (hi : 2 ≤ i) {a b v tol : ℝ}
    (ha : 0 < a) (hdiff_a : 0 < gmIndiffDiff (i - 1) a)
    (hb : 0 < b) (hdiff_b : gmIndiffDiff (i - 1) b < 0)
    (hav : v - tol < a) (hbv : b < v + tol) :
    |gmIndiffNumber i - v| < tol := by
  have hlt := lt_gmIndiffNumber_of_gmIndiffDiff_pos hi ha hdiff_a
  have hgt := gmIndiffNumber_lt_of_gmIndiffDiff_neg hi hb hdiff_b
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure for `d₃ ≈ 0.68989795` (Section 1, Eq. (1)). -/
theorem abs_gmIndiffNumber_three_sub : |gmIndiffNumber 3 - 0.68989795| < 1e-7 := by
  refine gmIndiffNumber_abs_lt_of_bracket (by decide : 2 ≤ 3) (a := 0.6898979) (b := 0.6898980)
    (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num)
  · rw [show (3 - 1 : ℕ) = 2 by rfl, gmIndiffDiff_two]
    norm_num
  · rw [show (3 - 1 : ℕ) = 2 by rfl, gmIndiffDiff_two]
    norm_num

/-- Certified numerical enclosure for `d₄ ≈ 0.77584507`. -/
theorem abs_gmIndiffNumber_four_sub : |gmIndiffNumber 4 - 0.77584507| < 1e-7 := by
  refine gmIndiffNumber_abs_lt_of_bracket (by decide : 2 ≤ 4) (a := 0.7758450) (b := 0.7758451)
    (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num)
  · rw [show (4 - 1 : ℕ) = 3 by rfl, gmIndiffDiff_three]
    norm_num
  · rw [show (4 - 1 : ℕ) = 3 by rfl, gmIndiffDiff_three]
    norm_num

/-- Certified numerical enclosure for `d₅ ≈ 0.82458958`. -/
theorem abs_gmIndiffNumber_five_sub : |gmIndiffNumber 5 - 0.82458958| < 1e-7 := by
  refine gmIndiffNumber_abs_lt_of_bracket (by decide : 2 ≤ 5) (a := 0.8245895) (b := 0.8245896)
    (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num)
  · rw [show (5 - 1 : ℕ) = 4 by rfl, gmIndiffDiff_four]
    norm_num
  · rw [show (5 - 1 : ℕ) = 4 by rfl, gmIndiffDiff_four]
    norm_num

/-! ### Single-threshold Poisson asymptotic series -/

/-- Gilbert–Mosteller single-threshold asymptotic winning probability series
`∑' i : ℕ, if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i)`. -/
noncomputable def gmSingleKAsymp (μ : ℝ) : ℝ :=
  ∑' i : ℕ, if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i)

theorem gmSingleKAsymp_def (μ : ℝ) :
    gmSingleKAsymp μ =
      ∑' i : ℕ, if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i) := by
  rfl

private lemma summable_pow_div_factorial_mul (μ : ℝ) :
    Summable fun i : ℕ ↦ μ ^ (i + 1) / (((i + 1).factorial : ℝ) * (i + 1)) := by
  refine .of_norm_bounded
    ((Real.summable_pow_div_factorial |μ|).comp_injective Nat.succ_injective) fun i ↦ ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_pow]
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfac_pos : (0 : ℝ) < ((i + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [abs_of_pos (mul_pos hfac_pos (by linarith))]
  rw [div_le_div_iff₀ (mul_pos hfac_pos (by linarith)) hfac_pos]
  calc |μ| ^ (i + 1) * ((i + 1).factorial : ℝ)
      = |μ| ^ (i + 1) * ((i + 1).factorial : ℝ) * 1 := (mul_one _).symm
    _ ≤ |μ| ^ (i + 1) * ((i + 1).factorial : ℝ) * ((i : ℝ) + 1) := by gcongr
    _ = |μ| ^ (i + 1) * (((i + 1).factorial : ℝ) * ((i : ℝ) + 1)) := by ring

/-- Summability of the single-threshold Poisson asymptotic series defining `gmSingleKAsymp μ`. -/
theorem summable_gmSingleKAsymp (μ : ℝ) :
    Summable fun i : ℕ ↦ if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i) := by
  rw [← summable_nat_add_iff 1]
  have hterm :
      (fun i : ℕ ↦
        if i + 1 = 0 then 0
        else Real.exp (-μ) * μ ^ (i + 1) /
          (((i + 1).factorial : ℝ) * ((i + 1 : ℕ) : ℝ))) =
        fun i : ℕ ↦ Real.exp (-μ) * (μ ^ (i + 1) / (((i + 1).factorial : ℝ) * (i + 1))) := by
    ext i
    simp [mul_div_assoc]
  rw [hterm]
  exact (summable_pow_div_factorial_mul μ).const_smul (Real.exp (-μ))

/-- Factored form of `gmSingleKAsymp μ` with `Real.exp (-μ)` pulled out and indices shifted
by `1`. -/
theorem gmSingleKAsymp_eq_exp_mul_tsum (μ : ℝ) :
    gmSingleKAsymp μ =
      Real.exp (-μ) * ∑' i : ℕ, μ ^ (i + 1) / (((i + 1).factorial : ℝ) * (i + 1)) := by
  rw [gmSingleKAsymp_def, (summable_gmSingleKAsymp μ).tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.cast_add,
    Nat.cast_one]
  simp_rw [mul_div_assoc]
  exact (summable_pow_div_factorial_mul μ).tsum_mul_left (Real.exp (-μ))

@[simp, grind =]
theorem gmSingleKAsymp_zero : gmSingleKAsymp 0 = 0 := by
  rw [gmSingleKAsymp_eq_exp_mul_tsum]
  simp

/-- Nonnegativity of `gmSingleKAsymp μ` for `0 ≤ μ`. -/
theorem gmSingleKAsymp_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ gmSingleKAsymp μ := by
  rw [gmSingleKAsymp_eq_exp_mul_tsum]
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ by positivity)

/-- Strict positivity of `gmSingleKAsymp μ` for `0 < μ`. -/
theorem gmSingleKAsymp_pos {μ : ℝ} (hμ : 0 < μ) : 0 < gmSingleKAsymp μ := by
  rw [gmSingleKAsymp_eq_exp_mul_tsum]
  refine mul_pos (Real.exp_pos _) ?_
  exact (summable_pow_div_factorial_mul μ).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private lemma exp_sub_one_div_eq_tsum {t : ℝ} (ht : t ≠ 0) :
    (Real.exp t - 1) / t = ∑' i : ℕ, t ^ i / ((i + 1).factorial : ℝ) := by
  have hexp : Real.exp t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) t
  have hexp1 : Real.exp t - 1 = ∑' i : ℕ, t ^ (i + 1) / ((i + 1).factorial : ℝ) := by
    rw [hexp, (Real.summable_pow_div_factorial t).tsum_eq_zero_add]
    simp
  rw [hexp1, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [pow_succ', mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

/-- Exact integral representation `gmSingleKAsymp μ = exp (-μ) * ∫ t in 0..μ, (exp t - 1) / t`. -/
theorem gmSingleKAsymp_eq_exp_mul_integral (μ : ℝ) :
    gmSingleKAsymp μ = Real.exp (-μ) * ∫ t in (0 : ℝ)..μ, (Real.exp t - 1) / t := by
  let K : TopologicalSpace.Compacts ℝ := ⟨[[(0 : ℝ), μ]], isCompact_uIcc⟩
  let f : ℕ → C(ℝ, ℝ) := fun i ↦ ⟨fun t ↦ t ^ i / ((i + 1).factorial : ℝ), by fun_prop⟩
  have hf_sum : Summable fun i : ℕ ↦ ‖(f i).restrict K‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (Real.summable_pow_div_factorial |μ|)
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have ht_uIcc : (t : ℝ) ∈ [[(0 : ℝ), μ]] := t.property
    have ht_abs : |(t : ℝ)| ≤ |μ| := by
      rcases le_total 0 μ with hμ | hμ
      · rw [uIcc_of_le hμ] at ht_uIcc
        rw [abs_of_nonneg ht_uIcc.1, abs_of_nonneg hμ]
        exact ht_uIcc.2
      · rw [uIcc_of_ge hμ] at ht_uIcc
        rw [abs_of_nonpos ht_uIcc.2, abs_of_nonpos hμ]
        exact neg_le_neg ht_uIcc.1
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, Real.norm_eq_abs, f, abs_div,
      abs_pow]
    have hfac_pos : (0 : ℝ) < ((i + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_le : (i.factorial : ℝ) ≤ ((i + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ i)
    rw [abs_of_pos hfac_pos]
    calc |(t : ℝ)| ^ i / ((i + 1).factorial : ℝ)
        ≤ |μ| ^ i / ((i + 1).factorial : ℝ) := by gcongr
      _ ≤ |μ| ^ i / (i.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) i)
            (Nat.cast_pos.mpr (Nat.factorial_pos i)) hfac_le
  have htsum_int := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum
  have hLHS :
      (∑' i : ℕ, ∫ t in (0 : ℝ)..μ, f i t) =
        ∑' i : ℕ, μ ^ (i + 1) / (((i + 1).factorial : ℝ) * (i + 1)) := by
    refine tsum_congr fun i ↦ ?_
    simp only [f, ContinuousMap.coe_mk, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero i), sub_zero]
    rw [div_div, mul_comm ((i : ℝ) + 1)]
  have hRHS :
      (∫ t in (0 : ℝ)..μ, ∑' i : ℕ, f i t) = ∫ t in (0 : ℝ)..μ, (Real.exp t - 1) / t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne] with t ht _
    exact (exp_sub_one_div_eq_tsum ht).symm
  rw [gmSingleKAsymp_eq_exp_mul_tsum, ← hLHS, htsum_int, hRHS]

/-- Translated integral representation
`gmSingleKAsymp μ = ∫ u in 0..μ, (exp (-u) - exp (-μ)) / (μ - u)`. -/
theorem gmSingleKAsymp_eq_integral_sub (μ : ℝ) :
    gmSingleKAsymp μ = ∫ u in (0 : ℝ)..μ, (Real.exp (-u) - Real.exp (-μ)) / (μ - u) := by
  rw [gmSingleKAsymp_eq_exp_mul_integral]
  have hsub :
      (∫ u in (0 : ℝ)..μ, (Real.exp (μ - u) - 1) / (μ - u)) =
        ∫ t in (0 : ℝ)..μ, (Real.exp t - 1) / t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ (Real.exp t - 1) / t) μ, sub_self,
      sub_zero]
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add]
  ring_nf

/-! ### General tail bounds and certified enclosure at `μ = 1.503` -/

private lemma gmSingleKAsymp_partialSum_eq (μ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range N,
      if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i)) =
      Real.exp (-μ) * ∑ i ∈ Finset.Ico 1 N, μ ^ i / ((i.factorial : ℝ) * i) := by
  rw [← Nat.Ico_zero_eq_range N, Finset.sum_eq_sum_Ico_succ_bot hN]
  simp only [↓reduceIte, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by
    have := (Finset.mem_Ico.mp hi).1
    omega
  simp [hi0, mul_div_assoc]

/-- Lower bound on `gmSingleKAsymp μ` by its first `N - 1` positive terms for `0 ≤ μ`. -/
theorem gmSingleKAsymp_ge_partialSum {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    Real.exp (-μ) * ∑ i ∈ Finset.Ico 1 N, μ ^ i / ((i.factorial : ℝ) * i) ≤
      gmSingleKAsymp μ := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.Ico_eq_empty (by decide : ¬ (1 < 0)), Finset.sum_empty, mul_zero]
    exact gmSingleKAsymp_nonneg hμ
  · rw [gmSingleKAsymp_def, ← gmSingleKAsymp_partialSum_eq μ (Nat.pos_of_ne_zero hN)]
    exact (summable_gmSingleKAsymp μ).sum_le_tsum (Finset.range N) fun i _ ↦ by
      split_ifs <;> positivity

/-- Upper bound on `gmSingleKAsymp μ` for `0 ≤ μ`, `1 ≤ N`, and `μ < N + 1` using a geometric
series bound on the tail `i ≥ N`. -/
theorem gmSingleKAsymp_le_partialSum_add_tail {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (hN : 1 ≤ N)
    (hμN : μ < N + 1) :
    gmSingleKAsymp μ ≤
      Real.exp (-μ) *
        ((∑ i ∈ Finset.Ico 1 N, μ ^ i / ((i.factorial : ℝ) * i)) +
          μ ^ N / ((N.factorial : ℝ) * N * (1 - μ / (N + 1)))) := by
  rw [gmSingleKAsymp_def]
  let g : ℕ → ℝ := fun i ↦ if i = 0 then 0 else Real.exp (-μ) * μ ^ i / ((i.factorial : ℝ) * i)
  have hsplit := (summable_gmSingleKAsymp μ).sum_add_tsum_nat_add N
  change (∑ i ∈ Finset.range N, g i) + (∑' k : ℕ, g (k + N)) = ∑' i : ℕ, g i at hsplit
  have hhead :
      (∑ i ∈ Finset.range N, g i) =
        Real.exp (-μ) * ∑ i ∈ Finset.Ico 1 N, μ ^ i / ((i.factorial : ℝ) * i) :=
    gmSingleKAsymp_partialSum_eq μ hN
  let r : ℝ := μ / (N + 1)
  have hr_eq : r = μ / (N + 1) := rfl
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hμN
  have hgeom_sum :
      Summable fun k : ℕ ↦
        Real.exp (-μ) * (μ ^ N / ((N.factorial : ℝ) * N)) * r ^ k :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have htail_le :
      (∑' k : ℕ, g (k + N)) ≤
        Real.exp (-μ) * (μ ^ N / ((N.factorial : ℝ) * N * (1 - r))) := by
    have hterm :
        ∀ k : ℕ,
          g (k + N) ≤ Real.exp (-μ) * (μ ^ N / ((N.factorial : ℝ) * N)) * r ^ k := by
      intro k
      have hkN0 : k + N ≠ 0 := by omega
      simp only [g, hkN0, ↓reduceIte]
      have hfac :
          (N.factorial : ℝ) * ((N : ℝ) + 1) ^ k ≤ ((k + N).factorial : ℝ) := by
        rw [add_comm k N]
        exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := N) (n := k)
      have hN_le : (N : ℝ) ≤ (k : ℝ) + N := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden :
          (N.factorial : ℝ) * N * (N + 1 : ℝ) ^ k ≤
            ((k + N).factorial : ℝ) * ((k + N : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        calc (N.factorial : ℝ) * N * (N + 1 : ℝ) ^ k
            = (N.factorial : ℝ) * (N + 1 : ℝ) ^ k * N := by ring
          _ ≤ ((k + N).factorial : ℝ) * ((k : ℝ) + N) :=
              mul_le_mul hfac hN_le (by positivity) (by positivity)
      have hden_pos : (0 : ℝ) < (N.factorial : ℝ) * N * (N + 1 : ℝ) ^ k := by positivity
      calc Real.exp (-μ) * μ ^ (k + N) / (((k + N).factorial : ℝ) * ((k + N : ℕ) : ℝ))
          ≤ Real.exp (-μ) * μ ^ (k + N) / ((N.factorial : ℝ) * N * (N + 1 : ℝ) ^ k) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
        _ = Real.exp (-μ) * (μ ^ N / ((N.factorial : ℝ) * N)) * r ^ k := by
            rw [add_comm k N, pow_add, hr_eq, div_pow]
            field_simp
    have hsum_g : Summable (fun k : ℕ ↦ g (k + N)) :=
      (summable_nat_add_iff N).mpr (summable_gmSingleKAsymp μ)
    refine le_trans (hsum_g.tsum_le_tsum hterm hgeom_sum) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
    rw [mul_assoc, ← div_eq_mul_inv, div_div]
  linarith [hsplit, hhead, htail_le]

/-- Certified numerical enclosure for Eq. (3) at `μ = 1.503`:
`|gmSingleKAsymp 1.503 - 0.51735| < 1e-4`. -/
theorem abs_gmSingleKAsymp_sub_1503 : |gmSingleKAsymp 1.503 - 0.51735| < 1e-4 := by
  have hexp_split : Real.exp (-1.503) = Real.exp (-1) * Real.exp (-0.503) := by
    rw [← Real.exp_add]
    norm_num
  have h503 := Real.exp_bound (x := -0.503) (by norm_num) (n := 6) (by decide)
  have h503_lo :
      (∑ m ∈ Finset.range 6, (-0.503 : ℝ) ^ m / m.factorial) -
        (0.503 : ℝ) ^ 6 * (7 / (Nat.factorial 6 * 6)) ≤ Real.exp (-0.503) := by
    have h1 := (abs_sub_le_iff.mp h503).2
    norm_num at h1 ⊢
    linarith
  have h503_hi :
      Real.exp (-0.503) ≤
        (∑ m ∈ Finset.range 6, (-0.503 : ℝ) ^ m / m.factorial) +
          (0.503 : ℝ) ^ 6 * (7 / (Nat.factorial 6 * 6)) := by
    have h1 := (abs_sub_le_iff.mp h503).1
    norm_num at h1 ⊢
    linarith
  have hexp_lo : 0.222444 < Real.exp (-1.503) := by
    rw [hexp_split]
    have h1 : (0.36787944116 : ℝ) < Real.exp (-1) := Real.exp_neg_one_gt_d9
    have h2 : (0.604666 : ℝ) < Real.exp (-0.503) := by
      refine lt_of_lt_of_le ?_ h503_lo
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmul := mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)
    linarith
  have hexp_hi : Real.exp (-1.503) < 0.222465 := by
    rw [hexp_split]
    have h1 : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
    have h2 : Real.exp (-0.503) < (0.60472 : ℝ) := by
      refine lt_of_le_of_lt h503_hi ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hmul := mul_lt_mul'' h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  have hge := gmSingleKAsymp_ge_partialSum (by norm_num : (0 : ℝ) ≤ 1.503) 9
  have hle := gmSingleKAsymp_le_partialSum_add_tail (by norm_num : (0 : ℝ) ≤ 1.503)
    (by decide : 1 ≤ 9) (by norm_num : (1.503 : ℝ) < 9 + 1)
  have hs_lo :
      (2.32556 : ℝ) < ∑ i ∈ Finset.Ico (1 : ℕ) 9, (1.503 : ℝ) ^ i / ((i.factorial : ℝ) * i) := by
    have hIco : Finset.Ico (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIco]
    norm_num [Nat.factorial]
  have hs_hi :
      (∑ i ∈ Finset.Ico (1 : ℕ) 9, (1.503 : ℝ) ^ i / ((i.factorial : ℝ) * i)) +
          (1.503 : ℝ) ^ 9 / ((Nat.factorial 9 : ℝ) * 9 * (1 - 1.503 / (9 + 1))) <
        2.32558 := by
    have hIco : Finset.Ico (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIco]
    norm_num [Nat.factorial]
  have hval_lo : 0.51730 < gmSingleKAsymp 1.503 := by
    have hmul :
        0.222444 * 2.32556 <
          Real.exp (-1.503) *
            ∑ i ∈ Finset.Ico (1 : ℕ) 9, (1.503 : ℝ) ^ i / ((i.factorial : ℝ) * i) :=
      mul_lt_mul' hexp_lo.le hs_lo (by norm_num) (by positivity)
    linarith
  have hval_hi : gmSingleKAsymp 1.503 < 0.51737 := by
    have hmul :
        Real.exp (-1.503) *
            ((∑ i ∈ Finset.Ico (1 : ℕ) 9, (1.503 : ℝ) ^ i / ((i.factorial : ℝ) * i)) +
              (1.503 : ℝ) ^ 9 / ((Nat.factorial 9 : ℝ) * 9 * (1 - 1.503 / (9 + 1)))) <
          0.222465 * 2.32558 :=
      mul_lt_mul'' hexp_hi hs_hi (Real.exp_pos _).le (by
        refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
        positivity)
    linarith
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_1805_11556
