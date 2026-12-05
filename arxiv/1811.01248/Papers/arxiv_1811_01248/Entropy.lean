module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Empirical Entropy of Strings, Tries, and Compression-Boosting Inequalities

This module formalizes the empirical entropy definitions and information-theoretic
inequalities of Sections 2 and 4 of Dmitry Kosolobov and Nikita Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.zeroOrderEntropyCost`: the total zeroth-order empirical
  entropy cost `|t| · H₀(t) = ∑ c, n_c · log₂ (|t| / n_c)` of a string `t`.
* `Papers.arxiv_1811_01248.zeroOrderEntropy`: the zeroth-order empirical entropy
  `H₀(t)` of a string `t`.
* `Papers.arxiv_1811_01248.contextSubstring`: the context substring `t_w` of letters
  immediately following occurrences of `w ∈ (Option α)^k` in `$^k t`.
* `Papers.arxiv_1811_01248.kthOrderEntropyCost`, `kthOrderEntropy`: the `k`th-order
  empirical entropy `H_k(t)` of a string `t`.

## Main results

* `Papers.arxiv_1811_01248.lemma_entropies`: Lemma 1 (`lemma:entropies`, `main.tex:99-101`):
  `|t| H₀(t) ≥ ∑ i, |t_i| H₀(t_i)` for `t = t_1 ⋯ t_ℓ`.
* `Papers.arxiv_1811_01248.zeroOrderEntropy_le_logb_card` and
  `Papers.arxiv_1811_01248.kthOrderEntropy_antitone`:
  `log₂ σ ≥ H₀(t) ≥ H₁(t) ≥ ⋯` (`main.tex:97, 106`).
* `Papers.arxiv_1811_01248.lemma_fixed_length`: Lemma 5 (`lemma:fixed_length`,
  `main.tex:211-215`): fixed-block partition entropy bound
  `∑ |s'_i| H₀(s'_i) ≤ ∑ |s_j| H₀(s_j) + (ℓ - 1) · b`.
* `Papers.arxiv_1811_01248.logb_two_choose_le` and
  `Papers.arxiv_1811_01248.logb_two_exp_one_lt`:
  `log₂ C(n, k) ≤ k log₂(n/k) + k log₂ e` and `log₂ e < 1.443`.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset

/-! ## Elementary base-2 logarithm and binomial inequalities -/

/-- Base-2 logarithm concavity tangent bound (`main.tex:205, 228`):
`log₂ (x + d) ≤ log₂ x + d · log₂ e / x` for `x > 0` and `x + d > 0`. -/
theorem logb_two_add_le {x d : ℝ} (hx : 0 < x) (hxd : 0 < x + d) :
    Real.logb 2 (x + d) ≤ Real.logb 2 x + d * Real.logb 2 (Real.exp 1) / x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < (x + d) / x := div_pos hxd hx
  have hln := Real.log_le_sub_one_of_pos hratio
  have hln_eq : Real.log ((x + d) / x) = Real.log (x + d) - Real.log x :=
    Real.log_div hxd.ne' hx.ne'
  rw [hln_eq] at hln
  have hsub : (x + d) / x - 1 = d / x := by field_simp [hx.ne']; ring
  rw [hsub] at hln
  simp only [Real.logb, Real.log_exp]
  rw [show d * (1 / Real.log 2) / x = (d / x) / Real.log 2 by ring, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- `log₂ e < 1.443` (`main.tex:176, 198`). -/
theorem logb_two_exp_one_lt : Real.logb 2 (Real.exp 1) < 1.443 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.log_exp, div_lt_iff₀ hlog2]
  have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- `log₂ e > 0`. -/
theorem logb_two_exp_one_pos : 0 < Real.logb 2 (Real.exp 1) := by
  rw [Real.logb, Real.log_exp]
  exact div_pos one_pos (Real.log_pos (by norm_num))

/-- Elementary binomial upper bound `C(n, k) ≤ (e · n / k)^k` for `1 ≤ k ≤ n`. -/
theorem choose_le_exp_mul_div_pow {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hpow : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
    have hterm := single_le_sum (f := fun i => (k : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem
    exact hterm.trans hsum
  have hchoose : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hdesc : Nat.choose n k * Nat.factorial k = Nat.descFactorial n k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hle : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
    exact_mod_cast hdesc.trans_le hle
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hchoose
  have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow]; field_simp [hk_pos.ne']
  have h3 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (Nat.choose n k : ℝ)
      ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := h1
    _ = ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := h2
    _ ≤ Real.exp (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ k := by gcongr
    _ = (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k := by rw [h3]
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, mul_div_assoc]

/-- Base-2 logarithm upper bound for binomial coefficients (`main.tex:198, 226`):
`log₂ C(n, k) ≤ k · log₂ (n / k) + k · log₂ e` for `1 ≤ k ≤ n`. -/
theorem logb_two_choose_le {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    Real.logb 2 (Nat.choose n k) ≤
      (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + (k : ℝ) * Real.logb 2 (Real.exp 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hch_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hle := choose_le_exp_mul_div_pow hk hkn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hch_pos hle
  rw [Real.logb_pow, mul_div_assoc,
    Real.logb_mul (Real.exp_pos 1).ne' (div_pos hn_pos hk_pos).ne'] at hlog
  linarith

private theorem choose_mul_choose_le (a b k₁ k₂ : ℕ) :
    Nat.choose a k₁ * Nat.choose b k₂ ≤ Nat.choose (a + b) (k₁ + k₂) := by
  induction a generalizing k₁ k₂ with
  | zero =>
    cases k₁ with
    | zero => simp
    | succ k₁ => simp
  | succ a ih =>
    cases k₁ with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact Nat.choose_le_choose k₂ (Nat.le_add_left b (a + 1))
    | succ k₁ =>
      rw [Nat.choose_succ_succ a k₁, Nat.add_right_comm, Nat.succ_add,
        Nat.choose_succ_succ (a + b) (k₁ + k₂), Nat.add_mul]
      have h2 := ih (k₁ + 1) k₂
      rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega] at h2
      exact Nat.add_le_add (ih k₁ k₂) h2

/-- Product of binomial coefficients is bounded by the combined binomial coefficient
(from Vandermonde's identity). -/
theorem prod_choose_le_choose_sum {ι : Type*} (s : Finset ι) (b k : ι → ℕ) :
    ∏ i ∈ s, Nat.choose (b i) (k i) ≤ Nat.choose (∑ i ∈ s, b i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (choose_mul_choose_le _ _ _ _)

/-- Sum of `log₂ C(b_i, k_i)` is bounded by `log₂ C(∑ b_i, ∑ k_i)` (`main.tex:226`). -/
theorem sum_logb_two_choose_le {ι : Type*} (s : Finset ι) (b k : ι → ℕ)
    (hbk : ∀ i ∈ s, k i ≤ b i) :
    ∑ i ∈ s, Real.logb 2 (Nat.choose (b i) (k i)) ≤
      Real.logb 2 (Nat.choose (∑ i ∈ s, b i) (∑ i ∈ s, k i)) := by
  have hpos : ∀ i ∈ s, (Nat.choose (b i) (k i) : ℝ) ≠ 0 := fun i hi =>
    (Nat.cast_pos.mpr (Nat.choose_pos (hbk i hi))).ne'
  have hprod_pos : (0 : ℝ) < ∏ i ∈ s, (Nat.choose (b i) (k i) : ℝ) :=
    Finset.prod_pos fun i hi => Nat.cast_pos.mpr (Nat.choose_pos (hbk i hi))
  have hsum_eq : ∑ i ∈ s, Real.logb 2 (Nat.choose (b i) (k i)) =
      Real.logb 2 (∏ i ∈ s, (Nat.choose (b i) (k i) : ℝ)) := by
    simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Real.log_prod hpos]
  rw [hsum_eq]
  have hle : (∏ i ∈ s, (Nat.choose (b i) (k i) : ℝ)) ≤
      (Nat.choose (∑ i ∈ s, b i) (∑ i ∈ s, k i) : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_choose_le_choose_sum s b k
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hle

/-! ## Zeroth-order empirical entropy -/

section ZeroOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The unnormalized term `m · log₂ (n / m)` with the convention `0 · log₂ (n / 0) = 0`. -/
noncomputable def entropyTerm (n m : ℕ) : ℝ :=
  if m = 0 then 0 else (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ))

theorem entropyTerm_zero_right (n : ℕ) : entropyTerm n 0 = 0 := by
  simp [entropyTerm]

theorem entropyTerm_eq_of_pos {n m : ℕ} (hm : 0 < m) :
    entropyTerm n m = (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
  simp [entropyTerm, hm.ne']

theorem entropyTerm_nonneg {n m : ℕ} (hmn : m ≤ n) : 0 ≤ entropyTerm n m := by
  unfold entropyTerm
  split_ifs with hm
  · exact le_rfl
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hmn)
    exact mul_nonneg hm_pos.le (Real.logb_nonneg (by norm_num) h1)

/-- The unnormalized zeroth-order empirical entropy cost `|t| · H₀(t)` of a string `t`
over a finite alphabet `α` (`main.tex:97`). -/
noncomputable def zeroOrderEntropyCost (t : List α) : ℝ :=
  ∑ c : α, entropyTerm t.length (t.count c)

theorem zeroOrderEntropyCost_eq_sum (t : List α) :
    zeroOrderEntropyCost t = ∑ c : α, entropyTerm t.length (t.count c) := by
  rw [zeroOrderEntropyCost]

/-- The zeroth-order empirical entropy `H₀(t)` of a string `t` (`main.tex:97`),
defined as `0` for the empty string and `zeroOrderEntropyCost t / t.length` otherwise. -/
noncomputable def zeroOrderEntropy (t : List α) : ℝ :=
  if t.length = 0 then 0 else zeroOrderEntropyCost t / (t.length : ℝ)

theorem length_mul_zeroOrderEntropy (t : List α) :
    (t.length : ℝ) * zeroOrderEntropy t = zeroOrderEntropyCost t := by
  unfold zeroOrderEntropy
  split_ifs with h
  · have hnil : t = [] := List.eq_nil_of_length_eq_zero h
    subst hnil
    simp [zeroOrderEntropyCost, entropyTerm]
  · have hpos : (t.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    exact mul_div_cancel₀ _ hpos

theorem zeroOrderEntropyCost_nil : zeroOrderEntropyCost ([] : List α) = 0 := by
  simp [zeroOrderEntropyCost, entropyTerm]

theorem zeroOrderEntropy_nil : zeroOrderEntropy ([] : List α) = 0 := by
  simp [zeroOrderEntropy]

theorem zeroOrderEntropyCost_nonneg (t : List α) : 0 ≤ zeroOrderEntropyCost t :=
  Finset.sum_nonneg fun _ _ => entropyTerm_nonneg (List.count_le_length)

theorem zeroOrderEntropy_nonneg (t : List α) : 0 ≤ zeroOrderEntropy t := by
  unfold zeroOrderEntropy
  split_ifs
  · exact le_rfl
  · exact div_nonneg (zeroOrderEntropyCost_nonneg t) (Nat.cast_nonneg _)

/-- Permutation invariance: `|t| H₀(t)` depends only on letter counts. -/
theorem zeroOrderEntropyCost_perm {t₁ t₂ : List α} (h : t₁.Perm t₂) :
    zeroOrderEntropyCost t₁ = zeroOrderEntropyCost t₂ := by
  unfold zeroOrderEntropyCost
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.length_eq, h.count_eq]

/-- Sum of letter counts equals string length. -/
theorem sum_count_eq_length (t : List α) : ∑ c : α, t.count c = t.length := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib, ih]
    have h1 : ∑ x : α, (if a = x then 1 else 0) = 1 := by
      simp
    rw [h1]

omit [DecidableEq α] in
/-- Gibbs' inequality in unnormalized form for nonnegative integer counts (`main.tex:103`). -/
theorem sum_entropyTerm_le_gibbs {n m : ℕ} (f g : α → ℕ)
    (hf : ∑ c : α, f c = m) (hg : ∑ c : α, g c = n)
    (hsupp : ∀ c : α, f c ≠ 0 → g c ≠ 0) :
    ∑ c : α, entropyTerm m (f c) ≤
      ∑ c : α, if f c = 0 then 0 else (f c : ℝ) * Real.logb 2 ((n : ℝ) / (g c : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    have hf0 : ∀ c : α, f c = 0 := fun c =>
      Nat.eq_zero_of_le_zero (hf ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c))
    simp [entropyTerm, hf0]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn_pos : (0 : ℝ) < n := by
    obtain ⟨c₀, _, hc₀⟩ : ∃ c ∈ (Finset.univ : Finset α), f c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ c : α, f c = 0 := Finset.sum_eq_zero hall
      exact hm (hf ▸ hzero)
    have hgc : 0 < g c₀ := Nat.pos_of_ne_zero (hsupp c₀ hc₀)
    have hle : g c₀ ≤ n := hg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c₀)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hgc hle)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices hdiff : ∑ c : α, (entropyTerm m (f c) -
      if f c = 0 then 0 else (f c : ℝ) * Real.logb 2 ((n : ℝ) / (g c : ℝ))) ≤ 0 by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hterm : ∀ c : α,
      entropyTerm m (f c) -
        (if f c = 0 then 0 else (f c : ℝ) * Real.logb 2 ((n : ℝ) / (g c : ℝ))) ≤
      ((m : ℝ) / (n : ℝ) * (g c : ℝ) - (f c : ℝ)) / Real.log 2 := by
    intro c
    by_cases hfc : f c = 0
    · simp only [entropyTerm, hfc, ↓reduceIte, sub_self, Nat.cast_zero, sub_zero]
      positivity
    · have hfc_pos : (0 : ℝ) < f c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfc)
      have hgc_pos : (0 : ℝ) < g c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hsupp c hfc))
      simp only [entropyTerm, hfc, ↓reduceIte, Real.logb]
      have harg : 0 < ((m : ℝ) * (g c : ℝ)) / ((n : ℝ) * (f c : ℝ)) := by positivity
      have hln := Real.log_le_sub_one_of_pos harg
      have hlog_eq : Real.log ((m : ℝ) / (f c : ℝ)) - Real.log ((n : ℝ) / (g c : ℝ)) =
          Real.log (((m : ℝ) * (g c : ℝ)) / ((n : ℝ) * (f c : ℝ))) := by
        rw [Real.log_div hm_pos.ne' hfc_pos.ne', Real.log_div hn_pos.ne' hgc_pos.ne',
          Real.log_div (mul_pos hm_pos hgc_pos).ne' (mul_pos hn_pos hfc_pos).ne',
          Real.log_mul hm_pos.ne' hgc_pos.ne', Real.log_mul hn_pos.ne' hfc_pos.ne']
        ring
      have hstep : (f c : ℝ) * (Real.log ((m : ℝ) / (f c : ℝ)) / Real.log 2) -
          (f c : ℝ) * (Real.log ((n : ℝ) / (g c : ℝ)) / Real.log 2) =
          (f c : ℝ) * Real.log (((m : ℝ) * (g c : ℝ)) / ((n : ℝ) * (f c : ℝ))) / Real.log 2 := by
        rw [← hlog_eq]; ring
      rw [hstep]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      have hmul := mul_le_mul_of_nonneg_left hln hfc_pos.le
      have hrhs : (f c : ℝ) * (((m : ℝ) * (g c : ℝ)) / ((n : ℝ) * (f c : ℝ)) - 1) =
          (m : ℝ) / (n : ℝ) * (g c : ℝ) - (f c : ℝ) := by
        field_simp [hn_pos.ne', hfc_pos.ne']
      linarith
  calc ∑ c : α, (entropyTerm m (f c) -
        if f c = 0 then 0 else (f c : ℝ) * Real.logb 2 ((n : ℝ) / (g c : ℝ)))
      ≤ ∑ c : α, ((m : ℝ) / (n : ℝ) * (g c : ℝ) - (f c : ℝ)) / Real.log 2 :=
        Finset.sum_le_sum fun c _ => hterm c
    _ = (∑ c : α, ((m : ℝ) / (n : ℝ) * (g c : ℝ) - (f c : ℝ))) / Real.log 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hfR : ∑ c : α, (f c : ℝ) = (m : ℝ) := by exact_mod_cast hf
        have hgR : ∑ c : α, (g c : ℝ) = (n : ℝ) := by exact_mod_cast hg
        rw [hfR, hgR, div_mul_cancel₀ _ hn_pos.ne', sub_self, zero_div]

/-- Two-part superadditivity of `|t| H₀(t)`:
`|t₁| H₀(t₁) + |t₂| H₀(t₂) ≤ |t₁ ++ t₂| H₀(t₁ ++ t₂)`. -/
theorem zeroOrderEntropyCost_append_ge (t₁ t₂ : List α) :
    zeroOrderEntropyCost t₁ + zeroOrderEntropyCost t₂ ≤ zeroOrderEntropyCost (t₁ ++ t₂) := by
  have h1 := sum_entropyTerm_le_gibbs (fun c => t₁.count c) (fun c => (t₁ ++ t₂).count c)
    (sum_count_eq_length t₁) (sum_count_eq_length (t₁ ++ t₂)) (by
      intro c hc; rw [List.count_append]; omega)
  have h2 := sum_entropyTerm_le_gibbs (fun c => t₂.count c) (fun c => (t₁ ++ t₂).count c)
    (sum_count_eq_length t₂) (sum_count_eq_length (t₁ ++ t₂)) (by
      intro c hc; rw [List.count_append]; omega)
  have hcombine : ∀ c : α,
      (if t₁.count c = 0 then 0
        else (t₁.count c : ℝ) *
          Real.logb 2 (((t₁ ++ t₂).length : ℝ) / ((t₁ ++ t₂).count c : ℝ))) +
      (if t₂.count c = 0 then 0
        else (t₂.count c : ℝ) *
          Real.logb 2 (((t₁ ++ t₂).length : ℝ) / ((t₁ ++ t₂).count c : ℝ))) =
      entropyTerm (t₁ ++ t₂).length ((t₁ ++ t₂).count c) := by
    intro c
    simp only [entropyTerm, List.count_append]
    by_cases hc1 : t₁.count c = 0 <;> by_cases hc2 : t₂.count c = 0
    · simp [hc1, hc2]
    · simp [hc1, hc2]
    · simp [hc1, hc2]
    · have hne : t₁.count c + t₂.count c ≠ 0 := by omega
      simp only [hc1, hc2, hne, ↓reduceIte, Nat.cast_add]
      ring
  calc zeroOrderEntropyCost t₁ + zeroOrderEntropyCost t₂
      ≤ (∑ c : α, if t₁.count c = 0 then 0
          else (t₁.count c : ℝ) *
            Real.logb 2 (((t₁ ++ t₂).length : ℝ) / ((t₁ ++ t₂).count c : ℝ))) +
        (∑ c : α, if t₂.count c = 0 then 0
          else (t₂.count c : ℝ) *
            Real.logb 2 (((t₁ ++ t₂).length : ℝ) / ((t₁ ++ t₂).count c : ℝ))) :=
        add_le_add h1 h2
    _ = ∑ c : α, entropyTerm (t₁ ++ t₂).length ((t₁ ++ t₂).count c) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hcombine c

/-- **Lemma 1** (`lemma:entropies`, `main.tex:99-101`, after Kärkkäinen–Puglisi Lemma 3):
For any strings `t₁, …, t_ℓ` and their concatenation `t = t₁ ⋯ t_ℓ`,
`|t| H₀(t) ≥ ∑_{i=1}^ℓ |t_i| H₀(t_i)`. -/
theorem lemma_entropies (ts : List (List α)) :
    (ts.map fun s => (s.length : ℝ) * zeroOrderEntropy s).sum ≤
      ((ts.flatten).length : ℝ) * zeroOrderEntropy ts.flatten := by
  simp only [length_mul_zeroOrderEntropy]
  induction ts with
  | nil => simp [zeroOrderEntropyCost_nil]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons]
    have hadd := add_le_add_right ih (zeroOrderEntropyCost s)
    linarith [zeroOrderEntropyCost_append_ge s rest.flatten]

/-- Upper bound `|t| H₀(t) ≤ |t| log₂ |α|` (`main.tex:97`). -/
theorem zeroOrderEntropyCost_le_mul_logb_card (t : List α) :
    zeroOrderEntropyCost t ≤ (t.length : ℝ) * Real.logb 2 (Fintype.card α) := by
  by_cases hα : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    cases t with
    | nil => simp [zeroOrderEntropyCost_nil]
    | cons a _ => exact isEmptyElim a
  have h := sum_entropyTerm_le_gibbs (n := Fintype.card α) (fun c => t.count c)
    (fun _ : α => (1 : ℕ)) (sum_count_eq_length t) (by simp) (fun _ _ => one_ne_zero)
  calc zeroOrderEntropyCost t
      ≤ ∑ c : α, if t.count c = 0 then 0
          else (t.count c : ℝ) * Real.logb 2 ((Fintype.card α : ℝ) / ((1 : ℕ) : ℝ)) := h
    _ = ∑ c : α, (t.count c : ℝ) * Real.logb 2 (Fintype.card α) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · simp [hc]
        · simp
    _ = (∑ c : α, (t.count c : ℝ)) * Real.logb 2 (Fintype.card α) := by rw [← Finset.sum_mul]
    _ = (t.length : ℝ) * Real.logb 2 (Fintype.card α) := by
        have hlen : ∑ c : α, (t.count c : ℝ) = (t.length : ℝ) := by
          exact_mod_cast sum_count_eq_length t
        rw [hlen]

/-- `H₀(t) ≤ log₂ |α|` (`main.tex:97`). -/
theorem zeroOrderEntropy_le_logb_card [Nonempty α] (t : List α) :
    zeroOrderEntropy t ≤ Real.logb 2 (Fintype.card α) := by
  unfold zeroOrderEntropy
  split_ifs with h
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := α))
  · have hpos : (0 : ℝ) < t.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    exact (div_le_iff₀ hpos).mpr (by
      rw [mul_comm]; exact zeroOrderEntropyCost_le_mul_logb_card t)

/-- Binary merge upper bound: merging two strings increases `|t| H₀(t)` by at most `|t₁ ++ t₂|`. -/
theorem zeroOrderEntropyCost_append_le (t₁ t₂ : List α) :
    zeroOrderEntropyCost (t₁ ++ t₂) ≤
      zeroOrderEntropyCost t₁ + zeroOrderEntropyCost t₂ + ((t₁ ++ t₂).length : ℝ) := by
  by_cases h1 : t₁.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h1
    subst hnil; simp [zeroOrderEntropyCost_nil]
  by_cases h2 : t₂.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h2
    subst hnil; simp [zeroOrderEntropyCost_nil]
  have h1_pos : (0 : ℝ) < t₁.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  have h2_pos : (0 : ℝ) < t₂.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
  set n₁ : ℕ := t₁.length
  set n₂ : ℕ := t₂.length
  set n : ℕ := (t₁ ++ t₂).length
  have hn_eq : n = n₁ + n₂ := List.length_append
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Per-symbol inequality: (a+b) log₂(n/(a+b)) - a log₂(n₁/a) - b log₂(n₂/b)
  -- ≤ a log₂(n/n₁) + b log₂(n/n₂)
  have hsym : ∀ c : α,
      entropyTerm n ((t₁ ++ t₂).count c) -
        entropyTerm n₁ (t₁.count c) - entropyTerm n₂ (t₂.count c) ≤
      (t₁.count c : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
      (t₂.count c : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) := by
    intro c
    set a := t₁.count c
    set b := t₂.count c
    have hab : (t₁ ++ t₂).count c = a + b := List.count_append
    rw [hab]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [entropyTerm, ha, hb]
    · have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      simp only [entropyTerm, ha, hb, zero_add, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero,
        zero_add]
      rw [Real.logb_div hn_pos.ne' hb_pos.ne', Real.logb_div h2_pos.ne' hb_pos.ne',
        Real.logb_div hn_pos.ne' h2_pos.ne']
      linarith
    · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      simp only [entropyTerm, ha, hb, add_zero, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero,
        add_zero]
      rw [Real.logb_div hn_pos.ne' ha_pos.ne', Real.logb_div h1_pos.ne' ha_pos.ne',
        Real.logb_div hn_pos.ne' h1_pos.ne']
      linarith
    · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      have hab_ne : a + b ≠ 0 := by omega
      have hab_pos : (0 : ℝ) < (a + b : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hab_ne)
      simp only [entropyTerm, ha, hb, hab_ne, ↓reduceIte]
      have hlog_a : Real.logb 2 (a : ℝ) ≤ Real.logb 2 ((a + b : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) ha_pos (by exact_mod_cast Nat.le_add_right a b)
      have hlog_b : Real.logb 2 (b : ℝ) ≤ Real.logb 2 ((a + b : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hb_pos (by exact_mod_cast Nat.le_add_left b a)
      rw [Real.logb_div hn_pos.ne' hab_pos.ne', Real.logb_div h1_pos.ne' ha_pos.ne',
        Real.logb_div h2_pos.ne' hb_pos.ne', Real.logb_div hn_pos.ne' h1_pos.ne',
        Real.logb_div hn_pos.ne' h2_pos.ne', Nat.cast_add]
      have hma : (a : ℝ) * Real.logb 2 (a : ℝ) ≤ (a : ℝ) * Real.logb 2 ((a : ℝ) + (b : ℝ)) := by
        rw [← Nat.cast_add]; exact mul_le_mul_of_nonneg_left hlog_a ha_pos.le
      have hmb : (b : ℝ) * Real.logb 2 (b : ℝ) ≤ (b : ℝ) * Real.logb 2 ((a : ℝ) + (b : ℝ)) := by
        rw [← Nat.cast_add]; exact mul_le_mul_of_nonneg_left hlog_b hb_pos.le
      linarith
  have hsum_diff : zeroOrderEntropyCost (t₁ ++ t₂) -
      zeroOrderEntropyCost t₁ - zeroOrderEntropyCost t₂ ≤
      (n₁ : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
      (n₂ : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) := by
    unfold zeroOrderEntropyCost
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc ∑ c : α, (entropyTerm n ((t₁ ++ t₂).count c) -
            entropyTerm n₁ (t₁.count c) - entropyTerm n₂ (t₂.count c))
        ≤ ∑ c : α, ((t₁.count c : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
            (t₂.count c : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ))) :=
          Finset.sum_le_sum fun c _ => hsym c
      _ = (∑ c : α, (t₁.count c : ℝ)) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
          (∑ c : α, (t₂.count c : ℝ)) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (n₁ : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
          (n₂ : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) := by
          have hc1 : ∑ c : α, (t₁.count c : ℝ) = (n₁ : ℝ) := by
            exact_mod_cast sum_count_eq_length t₁
          have hc2 : ∑ c : α, (t₂.count c : ℝ) = (n₂ : ℝ) := by
            exact_mod_cast sum_count_eq_length t₂
          rw [hc1, hc2]
  -- Binary entropy of (n₁/n, n₂/n) is ≤ 1, i.e. n₁ log₂(n/n₁) + n₂ log₂(n/n₂) ≤ n.
  have hbin : (n₁ : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
      (n₂ : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) ≤ (n : ℝ) := by
    let binStr : List Bool := List.replicate n₁ true ++ List.replicate n₂ false
    have hlen_bin : binStr.length = n := by simp [binStr, hn_eq]
    have hcnt_t : binStr.count true = n₁ := by
      simp [binStr, List.count_replicate]
    have hcnt_f : binStr.count false = n₂ := by
      simp [binStr, List.count_replicate]
    have hub := zeroOrderEntropyCost_le_mul_logb_card binStr
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one,
      hlen_bin] at hub
    have hcost_bin : zeroOrderEntropyCost binStr =
        (n₁ : ℝ) * Real.logb 2 ((n : ℝ) / (n₁ : ℝ)) +
        (n₂ : ℝ) * Real.logb 2 ((n : ℝ) / (n₂ : ℝ)) := by
      simp [zeroOrderEntropyCost, hlen_bin, hcnt_t, hcnt_f, entropyTerm, h1, h2]
    linarith
  linarith

/-- Merging a list of `k` substrings into one string increases `|t| H₀(t)` by at most
`(k - 1) · |t|`. -/
theorem zeroOrderEntropyCost_flatten_le (ws : List (List α)) :
    zeroOrderEntropyCost ws.flatten ≤
      (ws.map zeroOrderEntropyCost).sum +
        ((ws.length - 1 : ℕ) : ℝ) * (ws.flatten.length : ℝ) := by
  induction ws with
  | nil => simp [zeroOrderEntropyCost_nil]
  | cons w rest ih =>
    cases rest with
    | nil => simp
    | cons w₂ rest₂ =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have hmerge := zeroOrderEntropyCost_append_le w (w₂ ++ rest₂.flatten)
      have hlen_le : ((w₂ ++ rest₂.flatten).length : ℝ) ≤
          ((w ++ (w₂ ++ rest₂.flatten)).length : ℝ) := by
        simp only [List.length_append, Nat.cast_add]; linarith
      have hmul_le : ((rest₂.length : ℕ) : ℝ) * ((w₂ ++ rest₂.flatten).length : ℝ) ≤
          ((rest₂.length : ℕ) : ℝ) * ((w ++ (w₂ ++ rest₂.flatten)).length : ℝ) :=
        mul_le_mul_of_nonneg_left hlen_le (Nat.cast_nonneg _)
      have hcast : (((rest₂.length + 1 : ℕ) : ℝ)) = (rest₂.length : ℝ) + 1 := by push_cast; ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hcast]
      linarith

end ZeroOrder

/-! ## Lemma 5 (`lemma:fixed_length`): fixed-block partition entropy bound -/

section FixedLength

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Split a list of substrings at a cut position `p` into a prefix list and a suffix list
whose flattenings are `take p` and `drop p` of the original flattening, increasing the total
piece count by at most `1`. -/
private def splitPieces (p : ℕ) : List (List α) → List (List α) × List (List α)
  | [] => ([], [])
  | w :: ws =>
    if p = 0 then
      ([], w :: ws)
    else if p < w.length then
      ([w.take p], w.drop p :: ws)
    else
      let (l, r) := splitPieces (p - w.length) ws
      (w :: l, r)

private theorem splitPieces_spec (p : ℕ) (ws : List (List α)) :
    let (l, r) := splitPieces p ws
    l.flatten = ws.flatten.take p ∧
    r.flatten = ws.flatten.drop p ∧
    (l.map zeroOrderEntropyCost).sum + (r.map zeroOrderEntropyCost).sum ≤
      (ws.map zeroOrderEntropyCost).sum ∧
    l.length + r.length ≤ ws.length + 1 ∧
    (l = [] → r.length ≤ ws.length) ∧
    (r = [] → l.length ≤ ws.length) := by
  induction ws generalizing p with
  | nil => simp [splitPieces]
  | cons w ws ih =>
    unfold splitPieces
    split_ifs with h0 hlt
    · subst h0; simp
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
      refine ⟨?_, ?_, ?_, by omega, by simp, by simp⟩
      · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      · rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      · have hsplit : zeroOrderEntropyCost (w.take p) + zeroOrderEntropyCost (w.drop p) ≤
            zeroOrderEntropyCost w := by
          have := zeroOrderEntropyCost_append_ge (w.take p) (w.drop p)
          rwa [List.take_append_drop] at this
        linarith
    · have hge : w.length ≤ p := Nat.le_of_not_lt hlt
      have hih := ih (p - w.length)
      rcases hsp : splitPieces (p - w.length) ws with ⟨l, r⟩
      rw [hsp] at hih
      rcases hih with ⟨hlf, hrf, hcost, hlen, _, hr_nil⟩
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨?_, ?_, ?_, by omega, by simp, ?_⟩
      · rw [hlf, List.take_append, List.take_of_length_le hge]
      · rw [hrf, List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
      · linarith
      · intro hr0; have := hr_nil hr0; omega

/-- Refine a partition `ps` of `s` along the boundaries of a second partition `ps'` of `s`.
Returns a list of sub-partitions `rs` with `rs.length = ps'.length`, where each `rs[i]` is a
refinement of `ps'[i]`. -/
private def refinePartitions : List (List α) → List (List α) → List (List (List α))
  | _, [] => []
  | ps, [_] => [ps]
  | ps, s' :: s₂ :: rest =>
    let (l, r) := splitPieces s'.length ps
    l :: refinePartitions r (s₂ :: rest)

private theorem refinePartitions_spec (ps ps' : List (List α))
    (heq : ps.flatten = ps'.flatten) :
    ∃ hlen : (refinePartitions ps ps').length = ps'.length,
      (∀ i (hi : i < ps'.length),
        ((refinePartitions ps ps')[i]'(hlen.symm ▸ hi)).flatten = ps'[i]) ∧
      ((refinePartitions ps ps').map fun r => (r.map zeroOrderEntropyCost).sum).sum ≤
        (ps.map zeroOrderEntropyCost).sum ∧
      ((refinePartitions ps ps').map fun r => r.length - 1).sum ≤ ps.length - 1 := by
  induction ps' generalizing ps with
  | nil =>
    refine ⟨rfl, fun i hi => by simp at hi, ?_, by simp [refinePartitions]⟩
    simp only [refinePartitions, List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      exact zeroOrderEntropyCost_nonneg s
  | cons s' tail ih =>
    cases tail with
    | nil =>
      refine ⟨rfl, ?_, by simp [refinePartitions], by simp [refinePartitions]⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [refinePartitions] using heq
    | cons s₂ rest =>
      rcases hsp : splitPieces s'.length ps with ⟨l, r⟩
      have hspec := splitPieces_spec s'.length ps
      rw [hsp] at hspec
      rcases hspec with ⟨hlf, hrf, hcost_sp, hlen_sp, hl_nil, hr_nil⟩
      have hrf_eq : r.flatten = (s₂ :: rest).flatten := by
        rw [hrf, heq, List.flatten_cons, List.drop_left]
      obtain ⟨hlen_ih, hflat_ih, hcost_ih, hcnt_ih⟩ := ih r hrf_eq
      have hlf_eq : l.flatten = s' := by
        rw [hlf, heq, List.flatten_cons, List.take_left]
      have hdef : refinePartitions ps (s' :: s₂ :: rest) =
          l :: refinePartitions r (s₂ :: rest) := by
        simp [refinePartitions, hsp]
      have hlen : (refinePartitions ps (s' :: s₂ :: rest)).length = (s' :: s₂ :: rest).length := by
        simp [hdef, hlen_ih]
      refine ⟨hlen, ?_, ?_, ?_⟩
      · intro i hi
        simp only [hdef]
        cases i with
        | zero => simpa using hlf_eq
        | succ j =>
          have hj : j < (s₂ :: rest).length := by simp at hi ⊢; omega
          simpa using hflat_ih j hj
      · simp only [hdef, List.map_cons, List.sum_cons]
        linarith
      · simp only [hdef, List.map_cons, List.sum_cons]
        cases l with
        | nil =>
          have := hl_nil rfl
          simp only [List.length_nil, Nat.zero_sub, zero_add]
          omega
        | cons x xs =>
          cases r with
          | nil =>
            have hle := hr_nil rfl
            simp only [List.length_nil, Nat.zero_sub] at hcnt_ih
            have hrem0 : ((refinePartitions [] (s₂ :: rest)).map fun y => y.length - 1).sum = 0 :=
              Nat.eq_zero_of_le_zero hcnt_ih
            rw [hrem0, add_zero]
            omega
          | cons y ys =>
            simp only [List.length_cons] at hlen_sp hcnt_ih ⊢
            omega

private theorem sum_map_le_sum_map_of_getElem {β γ : Type*} (l₁ : List β) (l₂ : List γ)
    (f : β → ℝ) (g : γ → ℝ) (hlen : l₁.length = l₂.length)
    (h : ∀ i (hi : i < l₁.length), f l₁[i] ≤ g (l₂[i]'(hlen ▸ hi))) :
    (l₁.map f).sum ≤ (l₂.map g).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.map_cons, List.sum_cons]
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hrest := ih l₂ (by simpa using hlen) fun i hi => by
        have hstep := h (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using hstep
      linarith

/-- **Lemma 5** (`lemma:fixed_length`, `main.tex:211-215`, after Kärkkäinen–Puglisi Lemma 4):
Let `s = s₁ ⋯ s_ℓ` be a partition of `s` into `ℓ` substrings (`ps`), and let
`s = s'₁ ⋯ s'_t` be another partition (`ps'`) in which every substring has length at most `b`.
Then `∑_{i=1}^t |s'_i| H₀(s'_i) ≤ ∑_{i=1}^ℓ |s_i| H₀(s_i) + (ℓ - 1) · b`. -/
theorem lemma_fixed_length (ps ps' : List (List α)) (b : ℕ)
    (heq : ps.flatten = ps'.flatten)
    (hb : ∀ s' ∈ ps', s'.length ≤ b) :
    (ps'.map fun s' => (s'.length : ℝ) * zeroOrderEntropy s').sum ≤
      (ps.map fun s => (s.length : ℝ) * zeroOrderEntropy s).sum +
        ((ps.length - 1 : ℕ) : ℝ) * (b : ℝ) := by
  simp only [length_mul_zeroOrderEntropy]
  set rs := refinePartitions ps ps'
  obtain ⟨hlen, hflat, hcost, hcnt⟩ := refinePartitions_spec ps ps' heq
  have hstep : (ps'.map zeroOrderEntropyCost).sum ≤
      (rs.map fun r => (r.map zeroOrderEntropyCost).sum +
        ((r.length - 1 : ℕ) : ℝ) * (b : ℝ)).sum := by
    refine sum_map_le_sum_map_of_getElem ps' rs _ _ hlen.symm fun i hi => ?_
    have hi_rs : i < rs.length := hlen.symm ▸ hi
    have hfl : rs[i].flatten = ps'[i] := hflat i hi
    have hmerge := zeroOrderEntropyCost_flatten_le rs[i]
    rw [hfl] at hmerge
    have hlen_le : (ps'[i].length : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast hb ps'[i] (List.getElem_mem hi)
    have hmul : ((rs[i].length - 1 : ℕ) : ℝ) * (ps'[i].length : ℝ) ≤
        ((rs[i].length - 1 : ℕ) : ℝ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hlen_le (Nat.cast_nonneg _)
    linarith
  have hsplit_sum : ∀ (L : List (List (List α))),
      (L.map fun r => (r.map zeroOrderEntropyCost).sum +
        ((r.length - 1 : ℕ) : ℝ) * (b : ℝ)).sum =
      (L.map fun r => (r.map zeroOrderEntropyCost).sum).sum +
        (((L.map fun r => r.length - 1).sum : ℕ) : ℝ) * (b : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]; ring
  rw [hsplit_sum rs] at hstep
  have hcntR : (((rs.map fun r => r.length - 1).sum : ℕ) : ℝ) * (b : ℝ) ≤
      ((ps.length - 1 : ℕ) : ℝ) * (b : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (Nat.cast_nonneg _)
  exact hstep.trans (add_le_add hcost hcntR)

end FixedLength

/-! ## `k`th-order empirical entropy of strings and monotonicity (`main.tex:97, 106`) -/

section KthOrderString

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The extended prefix `$^k ++ t` with `none` representing the sentinel `$ = σ`. -/
def paddedString (k : ℕ) (t : List α) : List (Option α) :=
  List.replicate k none ++ t.map some

/-- The length-`k` context ending immediately before position `i` of `t` inside `$^k t`. -/
def stringContext (k : ℕ) (t : List α) (i : ℕ) : Fin k → Option α :=
  fun j => (paddedString k t)[i + j.val]?.getD none

/-- The context substring `t_w` formed by concatenating all letters `t[i]` whose
preceding length-`k` context in `$^k t` equals `w` (`main.tex:97`). -/
def contextSubstring (k : ℕ) (t : List α) (w : Fin k → Option α) : List α :=
  (List.finRange t.length).filterMap fun i =>
    if stringContext k t i.val = w then some t[i.val] else none

/-- Total `k`th-order empirical entropy cost `|t| · H_k(t) = ∑_w |t_w| H₀(t_w)`. -/
noncomputable def kthOrderEntropyCost (k : ℕ) (t : List α) : ℝ :=
  ∑ w : Fin k → Option α, zeroOrderEntropyCost (contextSubstring k t w)

/-- The `k`th-order empirical entropy `H_k(t)` of a string `t` (`main.tex:97`). -/
noncomputable def kthOrderEntropy (k : ℕ) (t : List α) : ℝ :=
  if t.length = 0 then 0 else kthOrderEntropyCost k t / (t.length : ℝ)

/-- Every position `i < |t|` contributes to the unique context `stringContext k t i`,
so `∑_w |t_w| = |t|`. -/
theorem sum_length_contextSubstring (k : ℕ) (t : List α) :
    ∑ w : Fin k → Option α, (contextSubstring k t w).length = t.length := by
  have hlen : ∀ w : Fin k → Option α,
      (contextSubstring k t w).length =
        (Finset.univ.filter fun i : Fin t.length => stringContext k t i.val = w).card := by
    intro w
    unfold contextSubstring
    have hmap : ((List.finRange t.length).filterMap fun i =>
        if stringContext k t i.val = w then some t[i.val] else none).length =
        ((List.finRange t.length).filter fun i =>
          decide (stringContext k t i.val = w)).length := by
      induction (List.finRange t.length) with
      | nil => simp
      | cons a l ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : stringContext k t a.val = w
        · simp [h, ih]
        · simp [h, ih]
    rw [hmap]
    have hcard : ((List.finRange t.length).filter fun i =>
        decide (stringContext k t i.val = w)).length =
        (Finset.univ.filter fun i : Fin t.length => stringContext k t i.val = w).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    exact hcard
  simp_rw [hlen]
  rw [← Finset.card_biUnion (by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂))]
  have hunion : Finset.univ.biUnion
      (fun w : Fin k → Option α => Finset.univ.filter fun i : Fin t.length =>
        stringContext k t i.val = w) = Finset.univ := by
    ext i; simp
  rw [hunion, Finset.card_fin]

/-- For `k = 0`, `H_0(t)` agrees with `zeroOrderEntropy t`. -/
theorem kthOrderEntropyCost_zero (t : List α) :
    kthOrderEntropyCost 0 t = zeroOrderEntropyCost t := by
  unfold kthOrderEntropyCost
  have huniq : (Finset.univ : Finset (Fin 0 → Option α)) = {Fin.elim0} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim v Fin.elim0
  rw [huniq, Finset.sum_singleton]
  have hsub : contextSubstring 0 t Fin.elim0 = t := by
    unfold contextSubstring
    have hall : ∀ i : Fin t.length, stringContext 0 t i.val = Fin.elim0 := fun _ =>
      Subsingleton.elim _ _
    simp only [hall, ↓reduceIte]
    have hfm : ∀ (l : List (Fin t.length)),
        l.filterMap (fun i => some t[i.val]) = l.map (fun i => t[i.val]) := by
      intro l; induction l with | nil => rfl | cons a l ih => simp [ih]
    rw [hfm]
    simp
  rw [hsub]

theorem kthOrderEntropy_zero (t : List α) :
    kthOrderEntropy 0 t = zeroOrderEntropy t := by
  simp [kthOrderEntropy, zeroOrderEntropy, kthOrderEntropyCost_zero]

/-- For a length-`k` context `w`, the `k`-context substring `t_w` is a permutation of the
concatenation of the `(k + 1)`-context substrings `t_{a w}` over `a : Option α`
(`main.tex:106`). -/
theorem contextSubstring_perm_flatten_cons (k : ℕ) (t : List α) (w : Fin k → Option α) :
    (contextSubstring k t w).Perm
      ((Finset.univ.toList).map fun a : Option α =>
        contextSubstring (k + 1) t (Fin.cons a w)).flatten := by
  rw [List.perm_iff_count]
  intro c
  have hctx_tail : ∀ i : Fin t.length,
      Fin.tail (stringContext (k + 1) t i.val) = stringContext k t i.val := by
    intro i
    funext j
    simp only [Fin.tail, stringContext, Fin.val_succ, paddedString]
    have hrep : List.replicate (k + 1) (none : Option α) =
        none :: List.replicate k none := List.replicate_succ
    rw [hrep, List.cons_append]
    have hidx : i.val + (j.val + 1) = (i.val + j.val) + 1 := by omega
    rw [hidx, List.getElem?_cons_succ]
  have hcount_sub : ∀ (m : ℕ) (u : Fin m → Option α),
      (contextSubstring m t u).count c =
        (Finset.univ.filter fun i : Fin t.length =>
          stringContext m t i.val = u ∧ t[i.val] = c).card := by
    intro m u
    unfold contextSubstring
    have haux : ∀ (l : List (Fin t.length)), l.Nodup →
        (l.filterMap fun i =>
            if stringContext m t i.val = u then some t[i.val] else none).count c =
          (l.toFinset.filter fun i => stringContext m t i.val = u ∧ t[i.val] = c).card := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.filterMap_cons, List.toFinset_cons]
        have hnot : a ∉ l.toFinset := by simpa using hnd.1
        split_ifs with h1
        · simp only [List.count_cons, beq_iff_eq]
          rw [ih hnd.2]
          by_cases h2 : t[a.val] = c
          · rw [ite_eq_left h2, Finset.filter_insert, ite_eq_left ⟨h1, h2⟩,
              Finset.card_insert_of_notMem (by simp [hnot])]
          · rw [ite_eq_right h2, Finset.filter_insert, ite_eq_right (by tauto), add_zero]
        · rw [ih hnd.2, Finset.filter_insert, ite_eq_right (by tauto)]
    have h := haux (List.finRange t.length) (List.nodup_finRange _)
    simpa [List.toFinset_finRange] using h
  rw [hcount_sub k w, List.count_flatten, List.map_map]
  have hsum_list : ∀ (l : List (Option α)), l.Nodup →
      (l.map (List.count c ∘ fun a => contextSubstring (k + 1) t (Fin.cons a w))).sum =
        ∑ a ∈ l.toFinset, (contextSubstring (k + 1) t (Fin.cons a w)).count c := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
  rw [hsum_list _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset, hcount_sub (k + 1)]
  rw [← Finset.card_biUnion (by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have h0 := congrFun (hi₁.1.symm.trans hi₂.1) 0
    simp only [Fin.cons_zero] at h0
    exact hne h0)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨hctx, hc⟩
    refine ⟨stringContext (k + 1) t i.val 0, ?_, hc⟩
    rw [← hctx, ← hctx_tail i]
    exact (Fin.cons_self_tail _).symm
  · rintro ⟨a, hctx, hc⟩
    refine ⟨?_, hc⟩
    rw [← hctx_tail i, hctx, Fin.tail_cons]

/-- Monotonicity of string empirical entropy (`main.tex:106`): `H_{k+1}(t) ≤ H_k(t)`. -/
theorem kthOrderEntropyCost_succ_le (k : ℕ) (t : List α) :
    kthOrderEntropyCost (k + 1) t ≤ kthOrderEntropyCost k t := by
  unfold kthOrderEntropyCost
  have hbij : ∑ u : Fin (k + 1) → Option α,
        zeroOrderEntropyCost (contextSubstring (k + 1) t u) =
      ∑ w : Fin k → Option α, ∑ a : Option α,
        zeroOrderEntropyCost (contextSubstring (k + 1) t (Fin.cons a w)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun u _ => (Fin.tail u, u 0)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ h
      have h1 : Fin.tail u₁ = Fin.tail u₂ := congrArg Prod.fst h
      have h2 : u₁ 0 = u₂ 0 := congrArg Prod.snd h
      rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h1, h2]
    · intro ⟨w, a⟩ _
      exact ⟨Fin.cons a w, Finset.mem_univ _, by simp⟩
    · intro u _
      simp [Fin.cons_self_tail]
  rw [hbij]
  refine Finset.sum_le_sum fun w _ => ?_
  have hperm := contextSubstring_perm_flatten_cons k t w
  rw [zeroOrderEntropyCost_perm hperm]
  have hent := lemma_entropies ((Finset.univ.toList).map fun a : Option α =>
    contextSubstring (k + 1) t (Fin.cons a w))
  simp only [length_mul_zeroOrderEntropy, List.map_map] at hent
  have hsum : (((Finset.univ : Finset (Option α)).toList).map
      (zeroOrderEntropyCost ∘ fun a => contextSubstring (k + 1) t (Fin.cons a w))).sum =
      ∑ a : Option α, zeroOrderEntropyCost (contextSubstring (k + 1) t (Fin.cons a w)) := by
    have haux : ∀ (l : List (Option α)), l.Nodup →
        (l.map (zeroOrderEntropyCost ∘ fun a =>
            contextSubstring (k + 1) t (Fin.cons a w))).sum =
          ∑ a ∈ l.toFinset,
            zeroOrderEntropyCost (contextSubstring (k + 1) t (Fin.cons a w)) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    have h0 := haux (Finset.univ : Finset (Option α)).toList (Finset.nodup_toList _)
    rw [Finset.toList_toFinset] at h0
    exact h0
  exact hsum ▸ hent

/-- `H_k(t)` is antitone in `k`: `k₁ ≤ k₂ → H_{k₂}(t) ≤ H_{k₁}(t)` (`main.tex:97, 106`). -/
theorem kthOrderEntropy_antitone (t : List α) : Antitone (fun k => kthOrderEntropy k t) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold kthOrderEntropy
  split_ifs with h
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (kthOrderEntropyCost_succ_le k t) (Nat.cast_nonneg _)

/-- `H_k(t) ≤ log₂ |α|` for all `k` (`main.tex:97`). -/
theorem kthOrderEntropy_le_logb_card [Nonempty α] (k : ℕ) (t : List α) :
    kthOrderEntropy k t ≤ Real.logb 2 (Fintype.card α) := by
  have h1 : kthOrderEntropy k t ≤ kthOrderEntropy 0 t :=
    kthOrderEntropy_antitone t (Nat.zero_le k)
  rw [kthOrderEntropy_zero] at h1
  exact h1.trans (zeroOrderEntropy_le_logb_card t)

end KthOrderString

end Papers.arxiv_1811_01248
