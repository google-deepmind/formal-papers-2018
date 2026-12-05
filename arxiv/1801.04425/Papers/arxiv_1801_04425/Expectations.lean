module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.PairBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3 (Expectations and Long-Pair Decay)

This module completes Section 3.1 (Claim 2 and Theorem `cyril2` parts (a) and (b)) and its
Levenshtein edit-distance extension in Section 3.3 (`main.tex:409`) of Ayad, Charalampopoulos,
Iliopoulos, and Pissis (`arXiv:1801.04425`).

## Main results

* `choose_ratio_le_three_halves`: Claim 2 (`main.tex:315-319`).
* `choose_le_choose_six_mul_pow`, `choose_six_mul_edit_factor_le`, `tail_sum_edit_bound`:
  geometric tail bounds with `3^k` absorbed into `(2/3)^(5k)` (`main.tex:321-333, 409`).
* `expected_longPairs_hamming_decay`, `expected_longPairs_edit_decay`: arbitrary `O(n^{-d})`
  tail decay (`main.tex:333`).
* `theorem_cyril2_a_hamming`, `theorem_cyril2_a_edit`: Theorem `cyril2` (a) (`main.tex:285, 409`).
* `theorem_cyril2_b_hamming`, `theorem_cyril2_b_edit`: Theorem `cyril2` (b) (`main.tex:287, 409`).
-/

public section

namespace Papers.arxiv_1801_04425

section ClaimTwoAndTail

/-- Claim 2 (`main.tex:315-319`): letting `r_{m,k} = C(m, k)`, for `1 ≤ k` and `6 * k ≤ m`
we have `r_{m,k} / r_{m-1,k} ≤ 3 / 2`. -/
theorem choose_ratio_le_three_halves {m k : ℕ} (hk : 1 ≤ k) (hmk : 6 * k ≤ m) :
    (m.choose k : ℝ) / ((m - 1).choose k : ℝ) ≤ 3 / 2 := by
  have hsub : (m - k) * m.choose k = m * (m - 1).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m - 1)
    have hfac1 : m.factorial = m * (m - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have hfac2 : (m - k).factorial = (m - k) * (m - 1 - k).factorial := by
      rw [show m - k = (m - 1 - k) + 1 by omega, Nat.factorial_succ]
    have hpos : 0 < k.factorial * (m - 1 - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - 1 - k))
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc
      ((m - k) * m.choose k) * (k.factorial * (m - 1 - k).factorial)
          = m.choose k * k.factorial * ((m - k) * (m - 1 - k).factorial) := by ring
      _ = m.choose k * k.factorial * (m - k).factorial := by rw [← hfac2]
      _ = m.factorial := h1
      _ = m * (m - 1).factorial := hfac1
      _ = m * ((m - 1).choose k * k.factorial * (m - 1 - k).factorial) := by rw [← h2]
      _ = (m * (m - 1).choose k) * (k.factorial * (m - 1 - k).factorial) := by ring
  have hden_pos : (0 : ℝ) < ((m - 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ m - 1)
  rw [div_le_iff₀ hden_pos]
  have hsubR : ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) = (m : ℝ) * ((m - 1).choose k : ℝ) := by
    exact_mod_cast hsub
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by
    have : 0 < m - k := by omega
    exact_mod_cast this
  have hineq : (m : ℝ) ≤ (3 / 2 : ℝ) * ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (6 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmk
    linarith
  have hmul : ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) ≤
      ((m - k : ℕ) : ℝ) * ((3 / 2 : ℝ) * ((m - 1).choose k : ℝ)) := by
    rw [hsubR]
    have := mul_le_mul_of_nonneg_right hineq hden_pos.le
    linarith
  exact le_of_mul_le_mul_left hmul hmk_pos

/-- Iterated Claim 2 (`main.tex:324`): for `1 ≤ k` and `6 * k ≤ m`,
`C(m, k) ≤ C(6k, k) * (3 / 2) ^ (m - 6k)`. -/
theorem choose_le_choose_six_mul_pow {m k : ℕ} (hk : 1 ≤ k) (hmk : 6 * k ≤ m) :
    (m.choose k : ℝ) ≤ ((6 * k).choose k : ℝ) * (3 / 2 : ℝ) ^ (m - 6 * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [show 6 * k + d - 6 * k = d by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    have hrat := choose_ratio_le_three_halves (m := 6 * k + d + 1) hk (by omega)
    have hden_pos : (0 : ℝ) < ((6 * k + d).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 6 * k + d)
    rw [show 6 * k + d + 1 - 1 = 6 * k + d by omega, div_le_iff₀ hden_pos] at hrat
    rw [show 6 * k + (d + 1) = 6 * k + d + 1 by omega, pow_succ]
    calc
      ((6 * k + d + 1).choose k : ℝ) ≤ (3 / 2 : ℝ) * ((6 * k + d).choose k : ℝ) := hrat
      _ ≤ (3 / 2 : ℝ) * (((6 * k).choose k : ℝ) * (3 / 2 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
      _ = ((6 * k).choose k : ℝ) * ((3 / 2 : ℝ) ^ d * (3 / 2 : ℝ)) := by ring

/-- Elementary exponential bound `C(6k, k) * 3^k * (2/3)^(5k) ≤ 6^k`, validating that the
edit-distance factor `3^k` is absorbed into `(2/3)^(5k)` (`main.tex:326, 409`). -/
theorem choose_six_mul_edit_factor_le (k : ℕ) :
    ((6 * k).choose k : ℝ) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (5 * k) ≤ (6 : ℝ) ^ k := by
  -- From `(1 + 1/5)^(6k) ≥ C(6k, k) * (1/5)^k`, we get `C(6k, k) ≤ (6^6 / 5^5)^k`.
  have hbinom_term : ((6 * k).choose k : ℝ) * (1 / 5 : ℝ) ^ k ≤ (6 / 5 : ℝ) ^ (6 * k) := by
    have h := add_pow (1 / 5 : ℝ) (1 : ℝ) (6 * k)
    have hsum : (1 / 5 : ℝ) + 1 = 6 / 5 := by norm_num
    rw [hsum] at h
    rw [h]
    have hmem : k ∈ Finset.range (6 * k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => (1 / 5 : ℝ) ^ j * (1 : ℝ) ^ (6 * k - j) *
        ((6 * k).choose j : ℝ)) (fun j _ => by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hchoose_le : ((6 * k).choose k : ℝ) ≤ (46656 / 3125 : ℝ) ^ k := by
    have h1 : (6 / 5 : ℝ) ^ (6 * k) = ((6 / 5 : ℝ) ^ 6) ^ k := by rw [pow_mul]
    have h2 : ((6 * k).choose k : ℝ) ≤ ((6 / 5 : ℝ) ^ 6) ^ k * (5 : ℝ) ^ k := by
      have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
      have := mul_le_mul_of_nonneg_right hbinom_term (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ k)
      rw [h1] at this
      have hcancel : ((6 * k).choose k : ℝ) * (1 / 5 : ℝ) ^ k * (5 : ℝ) ^ k =
          ((6 * k).choose k : ℝ) := by
        rw [mul_assoc, ← mul_pow]; norm_num
      linarith
    rw [← mul_pow] at h2
    have hnum : (6 / 5 : ℝ) ^ 6 * 5 = 46656 / 3125 := by norm_num
    rwa [hnum] at h2
  have hpow5 : (2 / 3 : ℝ) ^ (5 * k) = (32 / 243 : ℝ) ^ k := by
    rw [pow_mul]; norm_num
  rw [hpow5]
  calc
    ((6 * k).choose k : ℝ) * (3 : ℝ) ^ k * (32 / 243 : ℝ) ^ k
        ≤ (46656 / 3125 : ℝ) ^ k * (3 : ℝ) ^ k * (32 / 243 : ℝ) ^ k := by gcongr
    _ = ((46656 / 3125 : ℝ) * 3 * (32 / 243 : ℝ)) ^ k := by rw [← mul_pow, ← mul_pow]
    _ ≤ (6 : ℝ) ^ k := by
      gcongr
      norm_num

/-- Key base-reduction inequality: for every `σ ≥ 2`, `(3 / (2 * σ))^3 ≤ σ⁻¹`. -/
private theorem three_div_two_sigma_cube_le {σ : ℕ} (hσ : 2 ≤ σ) :
    (3 / (2 * (σ : ℝ))) ^ 3 ≤ ((σ : ℝ))⁻¹ := by
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hσ_pos]
  nlinarith [sq_nonneg ((σ : ℝ) - 2)]

/-- Finite geometric series bound for ratio `r ≤ 3 / 4`: `∑_{j < M} r^j ≤ 4`. -/
private theorem geom_sum_le_four {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ j ≤ 4 := by
  have h1 : (1 - r) * ∑ j ∈ Finset.range M, r ^ j = 1 - r ^ M := by
    have := geom_sum_mul_neg r M
    linarith
  have hpos : (1 / 4 : ℝ) ≤ 1 - r := by linarith
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range M, r ^ j := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
  have hrM : 0 ≤ r ^ M := pow_nonneg hr0 M
  nlinarith

/-- Master tail-sum bound (`main.tex:321-333, 409`): for any alphabet size `σ ≥ 2` and any
desired polynomial decay degree `d : ℕ`, choosing `c = d + 5` and
`α = (3 * c + 6) * Real.logb 2 σ + 1`, for every `n ≥ 4` and `1 ≤ k ≤ log_2 n / log_2(log_2 n)`,
setting `m₀ = Nat.ceil (α * Real.logb σ n)` satisfies `6 * k ≤ m₀` and
`∑_{m=m₀}^{n} n^2 * C(m, k) * 3^k / σ^(m - k) ≤ 4 / n^d`. -/
theorem tail_sum_edit_bound {σ : ℕ} (hσ : 2 ≤ σ) (d : ℕ) :
    let α : ℝ := ((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1
    1 ≤ α ∧
    ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
      (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
      let m₀ := Nat.ceil (α * Real.logb σ n)
      6 * k ≤ m₀ ∧
      ∑ m ∈ Finset.Icc m₀ n,
          (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) ≤
        4 / ((n : ℝ) ^ d) := by
  intro α
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by linarith
  have hlog2σ_ge1 : (1 : ℝ) ≤ Real.logb 2 σ := by
    have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    calc
      (1 : ℝ) = Real.logb 2 2 := h2.symm
      _ ≤ Real.logb 2 σ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hσR
  have hα_ge1 : 1 ≤ α := by
    have hnn : 0 ≤ ((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ := by positivity
    dsimp [α]; linarith
  refine ⟨hα_ge1, ?_⟩
  intro n k hn hk hk_le m₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2n_ge2 : (2 : ℝ) ≤ Real.logb 2 n := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    calc
      (2 : ℝ) = Real.logb 2 4 := h4.symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (by exact_mod_cast hn)
  have hloglogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    calc
      (1 : ℝ) = Real.logb 2 2 := h2.symm
      _ ≤ Real.logb 2 (Real.logb 2 n) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hlog2n_ge2
  -- From `k ≤ log_2 n / log_2(log_2 n)` and `log_2(log_2 n) ≥ 1`, we get `k ≤ log_2 n`.
  have hk_log2n : (k : ℝ) ≤ Real.logb 2 n :=
    hk_le.trans (div_le_self (by linarith) hloglogn_ge1)
  -- Change of base: `log_2 n = (log_2 σ) * (log_σ n)`.
  have hbase : Real.logb 2 n = Real.logb 2 σ * Real.logb σ n := by
    simp only [Real.logb]
    have hlogσ_ne : Real.log (σ : ℝ) ≠ 0 := (Real.log_pos hσ_gt1).ne'
    field_simp
  have hlogσn_pos : 0 < Real.logb σ n := by
    have : 0 < Real.logb 2 σ * Real.logb σ n := by linarith
    exact pos_of_mul_pos_right this (by linarith)
  have hk_logσn : (k : ℝ) ≤ Real.logb 2 σ * Real.logb σ n := by
    rwa [← hbase]
  -- Lower bound on `m₀`: `m₀ ≥ 6 * k` AND `(m₀ - k : ℝ) ≥ 3 * c * Real.logb σ n`.
  set c := d + 5
  have hm₀_ge : α * Real.logb σ n ≤ (m₀ : ℝ) := Nat.le_ceil _
  have h6k_le_m₀ : 6 * k ≤ m₀ := by
    have hR : (6 * k : ℝ) ≤ (m₀ : ℝ) := by
      have h1 : (6 * k : ℝ) ≤ 6 * (Real.logb 2 σ * Real.logb σ n) := by linarith
      have h2 : 6 * Real.logb 2 σ ≤ α := by
        dsimp only [α]; push_cast; nlinarith
      nlinarith
    exact_mod_cast hR
  refine ⟨h6k_le_m₀, ?_⟩
  have hm₀_sub_k : 3 * (c : ℝ) * Real.logb σ n ≤ ((m₀ - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have hα_ge : (3 * (c : ℝ) + 1) * Real.logb 2 σ ≤ α := by
      dsimp only [α, c]; push_cast; nlinarith
    have h1 : (3 * (c : ℝ) + 1) * Real.logb 2 σ * Real.logb σ n ≤ (m₀ : ℝ) := by
      nlinarith
    have h2 : 3 * (c : ℝ) * Real.logb σ n ≤ 3 * (c : ℝ) * Real.logb 2 σ * Real.logb σ n := by
      have hc0 : (0 : ℝ) ≤ 3 * (c : ℝ) * Real.logb σ n := by positivity
      nlinarith
    nlinarith
  -- Step 1: Bound `6 ^ k ≤ n ^ 3` using `6 ≤ 2^3` and `k ≤ log_2 n`.
  have h6k_le_n3 : (6 : ℝ) ^ k ≤ (n : ℝ) ^ 3 := by
    have h1 : (6 : ℝ) ^ k ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ k := by gcongr; norm_num
    have h2 : ((2 : ℝ) ^ (3 : ℕ)) ^ k = (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) := by
      rw [← pow_mul, Real.rpow_natCast]
    have h3 : (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * Real.logb 2 n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith
    have h4 : (2 : ℝ) ^ (3 * Real.logb 2 n) = (n : ℝ) ^ 3 := by
      rw [mul_comm (3 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  -- Step 2: Bound `(3 / (2 * σ)) ^ (m₀ - k) ≤ 1 / n ^ c`.
  set r : ℝ := 3 / (2 * (σ : ℝ))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le34 : r ≤ 3 / 4 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr_le1 : r ≤ 1 := by linarith
  have hrcube : r ^ (3 : ℕ) ≤ ((σ : ℝ))⁻¹ := three_div_two_sigma_cube_le hσ
  have hr_decay : r ^ (m₀ - k) ≤ 1 / ((n : ℝ) ^ c) := by
    calc
      r ^ (m₀ - k) = r ^ (((m₀ - k : ℕ) : ℝ)) := (Real.rpow_natCast r (m₀ - k)).symm
      _ ≤ r ^ (3 * (c : ℝ) * Real.logb σ n) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hm₀_sub_k
      _ = (r ^ ((3 : ℕ) : ℝ)) ^ ((c : ℝ) * Real.logb σ n) := by
        rw [← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
      _ = (r ^ (3 : ℕ)) ^ ((c : ℝ) * Real.logb σ n) := by rw [Real.rpow_natCast]
      _ ≤ (((σ : ℝ))⁻¹) ^ ((c : ℝ) * Real.logb σ n) :=
        Real.rpow_le_rpow (by positivity) hrcube (by positivity)
      _ = (((σ : ℝ) ^ (Real.logb σ n))⁻¹) ^ (c : ℕ) := by
        rw [Real.inv_rpow (by positivity), mul_comm (c : ℝ), Real.rpow_mul (by positivity),
          Real.rpow_natCast, inv_pow]
      _ = 1 / ((n : ℝ) ^ c) := by
        rw [Real.rpow_logb (by positivity) hσ_gt1.ne' hn_pos, inv_pow, one_div]
  -- Step 3: Bound every term for `m ∈ Icc m₀ n` by `n^2 * 6^k * r^(m - k)`.
  have hterm : ∀ m ∈ Finset.Icc m₀ n,
      (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) ≤
        (n : ℝ) ^ 2 * (6 : ℝ) ^ k * r ^ (m - k) := by
    intro m hm
    have hm_ge : m₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have h6k_m : 6 * k ≤ m := h6k_le_m₀.trans hm_ge
    have hch := choose_le_choose_six_mul_pow hk h6k_m
    have h6f := choose_six_mul_edit_factor_le k
    have hpow_rewrite : (3 / 2 : ℝ) ^ (m - 6 * k) / ((σ : ℝ) ^ (m - k)) =
        (2 / 3 : ℝ) ^ (5 * k) * r ^ (m - k) := by
      have hsplit : m - k = 5 * k + (m - 6 * k) := by omega
      have hr_def : r = (3 / 2 : ℝ) / (σ : ℝ) := by dsimp [r]; ring
      have hpow_r : ∀ t : ℕ, r ^ t = (3 / 2 : ℝ) ^ t / (σ : ℝ) ^ t := fun t => by
        rw [hr_def, div_pow]
      have hcancel : (2 / 3 : ℝ) ^ (5 * k) * (3 / 2 : ℝ) ^ (5 * k) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsplit, pow_add r, hpow_r, hpow_r, pow_add (σ : ℝ)]
      calc
        (3 / 2 : ℝ) ^ (m - 6 * k) / ((σ : ℝ) ^ (5 * k) * (σ : ℝ) ^ (m - 6 * k))
            = ((2 / 3 : ℝ) ^ (5 * k) * (3 / 2 : ℝ) ^ (5 * k)) *
                (3 / 2 : ℝ) ^ (m - 6 * k) / ((σ : ℝ) ^ (5 * k) * (σ : ℝ) ^ (m - 6 * k)) := by
              rw [hcancel, one_mul]
        _ = (2 / 3 : ℝ) ^ (5 * k) * ((3 / 2 : ℝ) ^ (5 * k) / (σ : ℝ) ^ (5 * k) *
              ((3 / 2 : ℝ) ^ (m - 6 * k) / (σ : ℝ) ^ (m - 6 * k))) := by ring
    calc
      (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))
          ≤ (n : ℝ) ^ 2 * (((6 * k).choose k : ℝ) * (3 / 2 : ℝ) ^ (m - 6 * k)) * (3 : ℝ) ^ k /
              ((σ : ℝ) ^ (m - k)) := by gcongr
      _ = (n : ℝ) ^ 2 * (((6 * k).choose k : ℝ) * (3 : ℝ) ^ k) *
            ((3 / 2 : ℝ) ^ (m - 6 * k) / ((σ : ℝ) ^ (m - k))) := by ring
      _ = (n : ℝ) ^ 2 * (((6 * k).choose k : ℝ) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (5 * k)) *
            r ^ (m - k) := by rw [hpow_rewrite]; ring
      _ ≤ (n : ℝ) ^ 2 * (6 : ℝ) ^ k * r ^ (m - k) := by gcongr
  -- Step 4: Sum the geometric series over `Icc m₀ n`.
  have hsum_geom : ∑ m ∈ Finset.Icc m₀ n, r ^ (m - k) ≤ 4 * r ^ (m₀ - k) := by
    by_cases hle : m₀ ≤ n
    · have hbij : ∑ m ∈ Finset.Icc m₀ n, r ^ (m - k) =
          ∑ j ∈ Finset.range (n + 1 - m₀), r ^ (m₀ - k + j) := by
        refine Finset.sum_bij (fun m _ => m - m₀) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ hEq
          have h1 := Finset.mem_Icc.mp hm₁
          have h2 := Finset.mem_Icc.mp hm₂
          omega
        · intro j hj
          have := Finset.mem_range.mp hj
          exact ⟨m₀ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have := Finset.mem_Icc.mp hm
          congr 1; omega
      rw [hbij]
      have hfactor : ∑ j ∈ Finset.range (n + 1 - m₀), r ^ (m₀ - k + j) =
          r ^ (m₀ - k) * ∑ j ∈ Finset.range (n + 1 - m₀), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => pow_add r (m₀ - k) j
      rw [hfactor]
      have h4 := geom_sum_le_four hr_pos.le hr_le34 (n + 1 - m₀)
      nlinarith [pow_nonneg hr_pos.le (m₀ - k)]
    · have hempty : Finset.Icc m₀ n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  calc
    ∑ m ∈ Finset.Icc m₀ n,
        (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))
        ≤ ∑ m ∈ Finset.Icc m₀ n, (n : ℝ) ^ 2 * (6 : ℝ) ^ k * r ^ (m - k) :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ 2 * (6 : ℝ) ^ k * ∑ m ∈ Finset.Icc m₀ n, r ^ (m - k) := by
          rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) ^ 2 * (6 : ℝ) ^ k * (4 * r ^ (m₀ - k)) := by gcongr
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 * (4 * (1 / ((n : ℝ) ^ c))) := by gcongr
    _ = 4 / ((n : ℝ) ^ d) := by
          have hc_eq : (n : ℝ) ^ c = (n : ℝ) ^ d * (n : ℝ) ^ 5 := by
            dsimp [c]; rw [← pow_add]
          rw [hc_eq]
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp

/-- Arbitrary polynomial decay for the expected number of long edit-distance pairs
(`main.tex:287, 333, 336-341, 409`): for every `σ ≥ 2` and decay degree `d : ℕ`, there exists
`α ≥ 1` such that for all `n ≥ 4` and `1 ≤ k ≤ log_2 n / log_2(log_2 n)`,
`E[longPairsEdit k ⌈α log_σ n⌉ x] ≤ 4 / n^d`. -/
theorem expected_longPairs_edit_decay {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) (d : ℕ) :
    ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        stringExpect σ n
            (fun x => (longPairsEdit k (Nat.ceil (α * Real.logb σ n)) x : ℝ)) ≤
          4 / ((n : ℝ) ^ d) := by
  have htail := tail_sum_edit_bound hσ d
  refine ⟨((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1, htail.1, ?_⟩
  intro n k hn hk hk_le
  obtain ⟨h6k, hsum⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil ((((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1) * Real.logb σ n)
  let pairs := (Finset.range n ×ˢ Finset.range n).filter fun p => ¬ exclWindow p.1 k p.2
  have hexp : stringExpect σ n (fun x => (longPairsEdit k m₀ x : ℝ)) =
      ∑ p ∈ pairs, stringProb σ n
        (fun x => m₀ ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
    stringExpect_sum_indicators pairs _
  rw [hexp]
  have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : pairs.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_range] at hle
    have hR : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hR
    linarith
  by_cases hm₀_le : m₀ ≤ n
  · have hmem : m₀ ∈ Finset.Icc m₀ n := Finset.mem_Icc.mpr ⟨le_rfl, hm₀_le⟩
    have hsingle : (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) ≤
        4 / ((n : ℝ) ^ d) :=
      (Finset.single_le_sum (f := fun m =>
        (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)))
        (fun _ _ => by positivity) hmem).trans hsum
    calc
      ∑ p ∈ pairs, stringProb σ n
          (fun x => m₀ ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2))
          ≤ ∑ _p ∈ pairs, (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpf := Finset.mem_filter.mp hp
            have hpr := Finset.mem_product.mp hpf.1
            exact prob_lcpEdit_ge_le (by omega) (Finset.mem_range.mp hpr.1)
              (Finset.mem_range.mp hpr.2) hpf.2 (by omega)
      _ = (pairs.card : ℝ) * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by gcongr
      _ = (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by ring
      _ ≤ 4 / ((n : ℝ) ^ d) := hsingle
  · -- If `m₀ > n`, no suffix has length `≥ m₀`, so `longPairsEdit = 0`.
    have hzero : ∀ p ∈ pairs, stringProb σ n
        (fun x => m₀ ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)) = 0 := by
      intro p _
      rw [stringProb_eq_card_div]
      have hempty : (Finset.univ.filter fun x : Fin n → Fin σ =>
          m₀ ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hle := lcpEdit_le_length_left k ((toWord x).drop p.1) ((toWord x).drop p.2)
        simp only [List.length_drop, length_toWord] at hle
        omega
      rw [hempty]; simp
    rw [Finset.sum_eq_zero hzero]
    positivity

/-- Arbitrary polynomial decay for the expected number of long Hamming pairs
(`main.tex:287, 333, 336-341`): for every `σ ≥ 2` and decay degree `d : ℕ`, there exists
`α ≥ 1` such that for all `n ≥ 4` and `1 ≤ k ≤ log_2 n / log_2(log_2 n)`,
`E[longPairsHamming k ⌈α log_σ n⌉ x] ≤ 4 / n^d`. -/
theorem expected_longPairs_hamming_decay {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) (d : ℕ) :
    ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        stringExpect σ n
            (fun x => (longPairsHamming k (Nat.ceil (α * Real.logb σ n)) x : ℝ)) ≤
          4 / ((n : ℝ) ^ d) := by
  have htail := tail_sum_edit_bound hσ d
  refine ⟨((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1, htail.1, ?_⟩
  intro n k hn hk hk_le
  obtain ⟨h6k, hsum⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil ((((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1) * Real.logb σ n)
  let pairs := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2
  have hexp : stringExpect σ n (fun x => (longPairsHamming k m₀ x : ℝ)) =
      ∑ p ∈ pairs, stringProb σ n
        (fun x => m₀ ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
    stringExpect_sum_indicators pairs _
  rw [hexp]
  have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : pairs.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_range] at hle
    have hR : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hR
    linarith
  by_cases hm₀_le : m₀ ≤ n
  · have hmem : m₀ ∈ Finset.Icc m₀ n := Finset.mem_Icc.mpr ⟨le_rfl, hm₀_le⟩
    have hsingle : (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) ≤
        4 / ((n : ℝ) ^ d) :=
      (Finset.single_le_sum (f := fun m =>
        (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)))
        (fun _ _ => by positivity) hmem).trans hsum
    have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc
      ∑ p ∈ pairs, stringProb σ n
          (fun x => m₀ ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2))
          ≤ ∑ _p ∈ pairs, (m₀.choose k : ℝ) / ((σ : ℝ) ^ (m₀ - k)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpf := Finset.mem_filter.mp hp
            have hpr := Finset.mem_product.mp hpf.1
            exact prob_lcpHamming_ge_le hpf.2 (Finset.mem_range.mp hpr.2) (by omega)
      _ = (pairs.card : ℝ) * ((m₀.choose k : ℝ) / ((σ : ℝ) ^ (m₀ - k))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
            have hch : (m₀.choose k : ℝ) / ((σ : ℝ) ^ (m₀ - k)) ≤
                (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by
              gcongr
              exact le_mul_of_one_le_right (by positivity) h3k
            calc
              (pairs.card : ℝ) * ((m₀.choose k : ℝ) / ((σ : ℝ) ^ (m₀ - k)))
                  ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) / ((σ : ℝ) ^ (m₀ - k))) := by gcongr
              _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
                gcongr
      _ = (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by ring
      _ ≤ 4 / ((n : ℝ) ^ d) := hsingle
  · have hzero : ∀ p ∈ pairs, stringProb σ n
        (fun x => m₀ ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)) = 0 := by
      intro p _
      rw [stringProb_eq_card_div]
      have hempty : (Finset.univ.filter fun x : Fin n → Fin σ =>
          m₀ ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hle := lcpHamming_le_min_length k ((toWord x).drop p.1) ((toWord x).drop p.2)
        simp only [List.length_drop, length_toWord] at hle
        omega
      rw [hempty]; simp
    rw [Finset.sum_eq_zero hzero]
    positivity

/-- Theorem `cyril2` (b) under Hamming distance (`main.tex:280-289, 336-341`):
there exists a constant `α ≥ 1` such that the expected number of suffix pairs with Hamming
`k`-error LCP at least `⌈α log_σ n⌉` is `O(1)` (specifically `≤ 4`). -/
theorem theorem_cyril2_b_hamming {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ α : ℝ, 1 ≤ α ∧ ∃ C > 0,
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        stringExpect σ n
            (fun x => (longPairsHamming k (Nat.ceil (α * Real.logb σ n)) x : ℝ)) ≤ C := by
  obtain ⟨α, hα, hbound⟩ := expected_longPairs_hamming_decay (σ := σ) hσ 0
  refine ⟨α, hα, 4, by norm_num, ?_⟩
  intro n k hn hk hk_le
  simpa using hbound hn hk hk_le

/-- Theorem `cyril2` (b) under Levenshtein edit distance (`main.tex:287, 409`):
there exists a constant `α ≥ 1` such that the expected number of non-window suffix pairs with
edit `k`-error LCP at least `⌈α log_σ n⌉` is `O(1)` (specifically `≤ 4`). -/
theorem theorem_cyril2_b_edit {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ α : ℝ, 1 ≤ α ∧ ∃ C > 0,
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        stringExpect σ n
            (fun x => (longPairsEdit k (Nat.ceil (α * Real.logb σ n)) x : ℝ)) ≤ C := by
  obtain ⟨α, hα, hbound⟩ := expected_longPairs_edit_decay (σ := σ) hσ 0
  refine ⟨α, hα, 4, by norm_num, ?_⟩
  intro n k hn hk hk_le
  simpa using hbound hn hk hk_le

/-- Theorem `cyril2` (a) under Levenshtein edit distance (`main.tex:285, 409`):
the expected length of the maximal edit `k`-error LCP between non-window suffixes of a random
length-`n` string over an alphabet of size `σ > 1` is `O(log_σ n)`. -/
theorem theorem_cyril2_a_edit {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ C > 0, ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
      (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
      stringExpect σ n (fun x => (maxLcpEdit k x : ℝ)) ≤ C * Real.logb σ n := by
  have htail := tail_sum_edit_bound hσ 0
  set α : ℝ := ((3 * (0 + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by linarith
  have hlogσ4_pos : 0 < Real.logb σ (4 : ℝ) := Real.logb_pos hσ_gt1 (by norm_num)
  refine ⟨α + 5 / Real.logb σ (4 : ℝ),
    by linarith [htail.1, div_pos (by norm_num : (0 : ℝ) < 5) hlogσ4_pos], ?_⟩
  intro n k hn hk hk_le
  obtain ⟨h6k, hsum⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil (α * Real.logb σ n)
  have hmax_le : ∀ x : Fin n → Fin σ, maxLcpEdit k x ≤ n := by
    intro x
    unfold maxLcpEdit
    refine Finset.sup_le fun p _ => ?_
    exact (lcpEdit_le_length_left k _ _).trans (by simp)
  rw [stringExpect_nat_eq_sum_prob (maxLcpEdit k) hmax_le]
  -- Split `Icc 1 n` into `m < m₀` (bounded by `1` each) and `m ≥ m₀` (tail sum `≤ 4`).
  have hsplit : ∑ m ∈ Finset.Icc 1 n, stringProb σ n (fun x => m ≤ maxLcpEdit k x) ≤
      ((m₀ - 1 : ℕ) : ℝ) + ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpEdit k x) := by
    have hunion : Finset.Icc 1 n ⊆ Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ n := by
      intro m hm
      have := Finset.mem_Icc.mp hm
      by_cases hlt : m < m₀
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
    calc
      ∑ m ∈ Finset.Icc 1 n, stringProb σ n (fun x => m ≤ maxLcpEdit k x)
          ≤ ∑ m ∈ Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ n,
              stringProb σ n (fun x => m ≤ maxLcpEdit k x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => stringProb_nonneg σ n _
      _ = (∑ m ∈ Finset.Icc 1 (m₀ - 1), stringProb σ n (fun x => m ≤ maxLcpEdit k x)) +
            ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpEdit k x) :=
        Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega)
      _ ≤ ((m₀ - 1 : ℕ) : ℝ) +
            ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpEdit k x) := by
        gcongr
        calc
          ∑ m ∈ Finset.Icc 1 (m₀ - 1), stringProb σ n (fun x => m ≤ maxLcpEdit k x)
              ≤ ∑ _m ∈ Finset.Icc 1 (m₀ - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => stringProb_le_one σ n _
          _ = ((m₀ - 1 : ℕ) : ℝ) := by simp
  -- Bound each tail probability via union bound over non-window pairs.
  have htail_prob : ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpEdit k x) ≤ 4 := by
    let pairs := (Finset.range n ×ˢ Finset.range n).filter fun p => ¬ exclWindow p.1 k p.2
    have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : pairs.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Finset.card_range] at hle
      have hR : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hR; linarith
    have hpt : ∀ m ∈ Finset.Icc m₀ n,
        stringProb σ n (fun x => m ≤ maxLcpEdit k x) ≤
          (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
      intro m hm
      have hm_ge : m₀ ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : 1 ≤ m := by omega
      have himp : ∀ x : Fin n → Fin σ, m ≤ maxLcpEdit k x →
          ∃ p ∈ pairs, m ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2) := by
        intro x hx
        by_cases hne : pairs.Nonempty
        · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup pairs hne
            (fun p => lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2))
          exact ⟨p, hp, by simpa [maxLcpEdit, pairs, hpeq] using hx⟩
        · have hemp : pairs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have h0 : maxLcpEdit k x = 0 := by simp [maxLcpEdit, pairs, hemp]
          omega
      calc
        stringProb σ n (fun x => m ≤ maxLcpEdit k x)
            ≤ stringProb σ n (fun x => ∃ p ∈ pairs,
                m ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
          stringProb_mono himp
        _ ≤ ∑ p ∈ pairs, stringProb σ n
              (fun x => m ≤ lcpEdit k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
          stringProb_exists_le_sum pairs _
        _ ≤ ∑ _p ∈ pairs, (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpf := Finset.mem_filter.mp hp
          have hpr := Finset.mem_product.mp hpf.1
          exact prob_lcpEdit_ge_le (by omega) (Finset.mem_range.mp hpr.1)
            (Finset.mem_range.mp hpr.2) hpf.2 (by omega)
        _ = (pairs.card : ℝ) * ((m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))) := by gcongr
        _ = (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by ring
    calc
      ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpEdit k x)
          ≤ ∑ m ∈ Finset.Icc m₀ n,
              (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) :=
        Finset.sum_le_sum hpt
      _ ≤ 4 / ((n : ℝ) ^ 0) := hsum
      _ = 4 := by simp
  have hlogσn_ge : Real.logb σ (4 : ℝ) ≤ Real.logb σ n :=
    Real.logb_le_logb_of_le hσ_gt1 (by norm_num) (by exact_mod_cast hn)
  have hm₀_lt : ((m₀ - 1 : ℕ) : ℝ) ≤ α * Real.logb σ n + 1 := by
    have hceil := Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by
      have : 0 ≤ α := by linarith [htail.1]
      have : 0 ≤ Real.logb σ n := by linarith
      positivity)
    have hle : ((m₀ - 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Nat.sub_le m₀ 1
    linarith
  have h5_le : (5 : ℝ) ≤ (5 / Real.logb σ (4 : ℝ)) * Real.logb σ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogσ4_pos]
    linarith
  linarith

/-- Theorem `cyril2` (a) under Hamming distance (`main.tex:280-285, 290-335`):
the expected length of the maximal Hamming `k`-error LCP between a pair of distinct suffixes of
a random length-`n` string over an alphabet of size `σ > 1` is `O(log_σ n)`. -/
theorem theorem_cyril2_a_hamming {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ C > 0, ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
      (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
      stringExpect σ n (fun x => (maxLcpHamming k x : ℝ)) ≤ C * Real.logb σ n := by
  have htail := tail_sum_edit_bound hσ 0
  set α : ℝ := ((3 * (0 + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by linarith
  have hlogσ4_pos : 0 < Real.logb σ (4 : ℝ) := Real.logb_pos hσ_gt1 (by norm_num)
  refine ⟨α + 5 / Real.logb σ (4 : ℝ),
    by linarith [htail.1, div_pos (by norm_num : (0 : ℝ) < 5) hlogσ4_pos], ?_⟩
  intro n k hn hk hk_le
  obtain ⟨h6k, hsum⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil (α * Real.logb σ n)
  have hmax_le : ∀ x : Fin n → Fin σ, maxLcpHamming k x ≤ n := by
    intro x
    unfold maxLcpHamming
    refine Finset.sup_le fun p _ => ?_
    exact (lcpHamming_le_min_length k _ _).trans ((min_le_left _ _).trans (by simp))
  rw [stringExpect_nat_eq_sum_prob (maxLcpHamming k) hmax_le]
  have hsplit : ∑ m ∈ Finset.Icc 1 n, stringProb σ n (fun x => m ≤ maxLcpHamming k x) ≤
      ((m₀ - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpHamming k x) := by
    have hunion : Finset.Icc 1 n ⊆ Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ n := by
      intro m hm
      have := Finset.mem_Icc.mp hm
      by_cases hlt : m < m₀
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
    calc
      ∑ m ∈ Finset.Icc 1 n, stringProb σ n (fun x => m ≤ maxLcpHamming k x)
          ≤ ∑ m ∈ Finset.Icc 1 (m₀ - 1) ∪ Finset.Icc m₀ n,
              stringProb σ n (fun x => m ≤ maxLcpHamming k x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => stringProb_nonneg σ n _
      _ = (∑ m ∈ Finset.Icc 1 (m₀ - 1), stringProb σ n (fun x => m ≤ maxLcpHamming k x)) +
            ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpHamming k x) :=
        Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 => by
          simp only [Finset.mem_Icc] at h1 h2; omega)
      _ ≤ ((m₀ - 1 : ℕ) : ℝ) +
            ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpHamming k x) := by
        gcongr
        calc
          ∑ m ∈ Finset.Icc 1 (m₀ - 1), stringProb σ n (fun x => m ≤ maxLcpHamming k x)
              ≤ ∑ _m ∈ Finset.Icc 1 (m₀ - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => stringProb_le_one σ n _
          _ = ((m₀ - 1 : ℕ) : ℝ) := by simp
  have htail_prob : ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpHamming k x) ≤ 4 := by
    let pairs := (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2
    have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : pairs.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Finset.card_range] at hle
      have hR : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hR; linarith
    have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hpt : ∀ m ∈ Finset.Icc m₀ n,
        stringProb σ n (fun x => m ≤ maxLcpHamming k x) ≤
          (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
      intro m hm
      have hm_ge : m₀ ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : 1 ≤ m := by omega
      have himp : ∀ x : Fin n → Fin σ, m ≤ maxLcpHamming k x →
          ∃ p ∈ pairs, m ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2) := by
        intro x hx
        by_cases hne : pairs.Nonempty
        · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup pairs hne
            (fun p => lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2))
          exact ⟨p, hp, by simpa [maxLcpHamming, pairs, hpeq] using hx⟩
        · have hemp : pairs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have h0 : maxLcpHamming k x = 0 := by simp [maxLcpHamming, pairs, hemp]
          omega
      calc
        stringProb σ n (fun x => m ≤ maxLcpHamming k x)
            ≤ stringProb σ n (fun x => ∃ p ∈ pairs,
                m ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
          stringProb_mono himp
        _ ≤ ∑ p ∈ pairs, stringProb σ n
              (fun x => m ≤ lcpHamming k ((toWord x).drop p.1) ((toWord x).drop p.2)) :=
          stringProb_exists_le_sum pairs _
        _ ≤ ∑ _p ∈ pairs, (m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpf := Finset.mem_filter.mp hp
          have hpr := Finset.mem_product.mp hpf.1
          exact prob_lcpHamming_ge_le hpf.2 (Finset.mem_range.mp hpr.2) (by omega)
        _ = (pairs.card : ℝ) * ((m.choose k : ℝ) / ((σ : ℝ) ^ (m - k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))) := by
          have hch : (m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)) ≤
              (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) h3k
          calc
            (pairs.card : ℝ) * ((m.choose k : ℝ) / ((σ : ℝ) ^ (m - k)))
                ≤ (n : ℝ) ^ 2 * ((m.choose k : ℝ) / ((σ : ℝ) ^ (m - k))) := by gcongr
            _ ≤ (n : ℝ) ^ 2 * ((m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k))) := by gcongr
        _ = (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by ring
    calc
      ∑ m ∈ Finset.Icc m₀ n, stringProb σ n (fun x => m ≤ maxLcpHamming k x)
          ≤ ∑ m ∈ Finset.Icc m₀ n,
              (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) :=
        Finset.sum_le_sum hpt
      _ ≤ 4 / ((n : ℝ) ^ 0) := hsum
      _ = 4 := by simp
  have hlogσn_ge : Real.logb σ (4 : ℝ) ≤ Real.logb σ n :=
    Real.logb_le_logb_of_le hσ_gt1 (by norm_num) (by exact_mod_cast hn)
  have hm₀_lt : ((m₀ - 1 : ℕ) : ℝ) ≤ α * Real.logb σ n + 1 := by
    have hceil := Nat.ceil_lt_add_one (a := α * Real.logb σ n) (by
      have : 0 ≤ α := by linarith [htail.1]
      have : 0 ≤ Real.logb σ n := by linarith
      positivity)
    have hle : ((m₀ - 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Nat.sub_le m₀ 1
    linarith
  have h5_le : (5 : ℝ) ≤ (5 / Real.logb σ (4 : ℝ)) * Real.logb σ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogσ4_pos]
    linarith
  linarith

end ClaimTwoAndTail

end Papers.arxiv_1801_04425

