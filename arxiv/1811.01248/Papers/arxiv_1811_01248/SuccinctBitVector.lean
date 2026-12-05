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

public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseSmall
public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Succinct Bitvectors with `O(1)` Select and Partial Rank (Lemma 2)

This module unifies the four regimes of succinct bitvector encoding (`m = 0`, Regime-1 dense,
small-`m` sparse, and large-`m` sparse) behind a 2-bit tag dispatcher, defining the fixed closed
Word-RAM query expressions `rrrSelectExpr`, `rrrPartialRankExpr`, and `rrrAccessExpr` and proving
Lemma 2 (`lemma:rrr`, `main.tex:171-174`) of Dmitry Kosolobov and Nikita Sivukhin, *Compressed
Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.rrrConst`: universal additive constant across all four regimes.
* `Papers.arxiv_1811_01248.rrrOverhead`: explicit non-asymptotic overhead
  `7·10⁸ · m · (log₂(L + 4))² / √(L + 4) + 60 · log₂(log₂(n + 16) + 4) + rrrConst`.
* `Papers.arxiv_1811_01248.rrrSelectExpr`: fixed `O(1)` Word-RAM `select` expression.
* `Papers.arxiv_1811_01248.rrrPartialRankExpr`: fixed `O(1)` Word-RAM `partialRank` expression.
* `Papers.arxiv_1811_01248.rrrAccessExpr`: fixed `O(1)` Word-RAM `access` expression (via
  `partialRank`).

## Main results

* `Papers.arxiv_1811_01248.rrrOverhead_sublinear`: `o(m)` decay of the non-`log log n` overhead
  as `m → ∞`.
* `Papers.arxiv_1811_01248.lemma_rrr_explicit`: universal non-asymptotic encoding theorem for
  every bit array `f : Fin n → Bool`.
* `Papers.arxiv_1811_01248.lemma_rrr`: Lemma 2 (`lemma:rrr`, `main.tex:171-174`) in asymptotic
  form (`log₂ C(n, m) + o(m)` whenever `log log n = o(m)`).
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Unified 2-bit dispatcher expressions and explicit overhead -/

private def regRrrTag : ℕ := 140

/-- Universal additive constant absorbing all finite-threshold regimes of Lemma 2. -/
def rrrConst : ℕ :=
  sparseSmallConst + 10 * denseSmallConst + 16

/-- Explicit non-asymptotic space overhead for Lemma 2 on a length-`n` bitvector with `m` ones. -/
noncomputable def rrrOverhead (n m : ℕ) : ℝ :=
  700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
    Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
  60 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) +
  (rrrConst : ℝ)

theorem rrrOverhead_eq (n m : ℕ) :
    rrrOverhead n m =
      700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
      60 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) +
      (rrrConst : ℝ) := by rfl

/-- Fixed Word-RAM expression answering `select` (`1 ≤ k ≤ popcount f`) across all four regimes
(`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = k`). -/
def rrrSelectExpr : RamExpr :=
  RamExpr.letIn regRrrTag (.readBits (.var regDenseBase) (.const 2))
    (RamExpr.letIn regDenseBase (eAdd (.var regDenseBase) (.const 2))
      (.ite (.eq (.var regRrrTag) (.const 1)) denseSelectExpr
        (.ite (.eq (.var regRrrTag) (.const 2)) sparseSmallSelectExpr
          (.ite (.eq (.var regRrrTag) (.const 3)) sparseLargeSelectExpr (.const 0)))))

/-- Fixed Word-RAM expression answering `partialRank` (`pos < n`) across all four regimes
(`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = pos`). -/
def rrrPartialRankExpr : RamExpr :=
  RamExpr.letIn regRrrTag (.readBits (.var regDenseBase) (.const 2))
    (RamExpr.letIn regDenseBase (eAdd (.var regDenseBase) (.const 2))
      (.ite (.eq (.var regRrrTag) (.const 1)) densePartialRankExpr
        (.ite (.eq (.var regRrrTag) (.const 2)) sparseSmallPartialRankExpr
          (.ite (.eq (.var regRrrTag) (.const 3)) sparseLargePartialRankExpr (.const 0)))))

/-- Fixed Word-RAM expression answering `access` (`pos < n`, returning `1` iff `f pos = true`)
simulated via `rrrPartialRankExpr` (`main.tex:176, 313`). -/
def rrrAccessExpr : RamExpr :=
  .ite (.eq rrrPartialRankExpr (.const 0)) (.const 0) (.const 1)

/-! ## Analytic `o(m)` decay lemma for `rrrOverhead` -/

/-- Elementary inequality `(log₂ x)² / √x ≤ 64 / x^(1/4)` for all `x ≥ 1`. -/
theorem logb_sq_div_sqrt_le_div_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    (Real.logb 2 x) ^ 2 / Real.sqrt x ≤ 64 / Real.sqrt (Real.sqrt x) := by
  set s := Real.sqrt x
  set q := Real.sqrt s
  set r := Real.sqrt q
  have hx_pos : (0 : ℝ) < x := by linarith
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr hx_pos
  have hq_pos : (0 : ℝ) < q := Real.sqrt_pos.mpr hs_pos
  have hr_pos : (0 : ℝ) < r := Real.sqrt_pos.mpr hq_pos
  have hr8 : r ^ 8 = x := by
    have h1 : r ^ 2 = q := Real.sq_sqrt hq_pos.le
    have h2 : q ^ 2 = s := Real.sq_sqrt hs_pos.le
    have h3 : s ^ 2 = x := Real.sq_sqrt hx_pos.le
    calc r ^ 8 = ((r ^ 2) ^ 2) ^ 2 := by ring
      _ = (q ^ 2) ^ 2 := by rw [h1]
      _ = s ^ 2 := by rw [h2]
      _ = x := h3
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h1; exact h1
  have hlog_x : Real.log x = 8 * Real.log r := by
    rw [← hr8, Real.log_pow]; ring
  have hlog_r : Real.log r ≤ r / Real.exp 1 := by
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hr_pos he)
    rw [Real.log_div hr_pos.ne' he.ne', Real.log_exp] at h1
    linarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogb_le : Real.logb 2 x ≤ 8 * r := by
    rw [Real.logb, hlog_x]
    have h1 : 8 * Real.log r ≤ 8 * (r / Real.exp 1) := by linarith
    have h2 : 8 * (r / Real.exp 1) ≤ 8 * r * Real.log 2 := by
      have h3 : (1 : ℝ) ≤ Real.exp 1 * Real.log 2 := by nlinarith only [he_ge, hlog2_ge]
      have h4 : 1 / Real.exp 1 ≤ Real.log 2 := (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)
      have h5 : r / Real.exp 1 = r * (1 / Real.exp 1) := by ring
      rw [h5]; nlinarith only [h4, hr_pos]
    exact (div_le_iff₀ hlog2_pos).mpr (h1.trans h2)
  have hlogb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hsq : (Real.logb 2 x) ^ 2 ≤ 64 * q := by
    calc (Real.logb 2 x) ^ 2
        ≤ (8 * r) ^ 2 := pow_le_pow_left₀ hlogb_nn hlogb_le 2
      _ = 64 * r ^ 2 := by ring
      _ = 64 * q := by rw [Real.sq_sqrt hq_pos.le]
  rw [div_le_div_iff₀ hs_pos hq_pos]
  have hq2 : q * q = s := Real.mul_self_sqrt hs_pos.le
  calc (Real.logb 2 x) ^ 2 * q
      ≤ (64 * q) * q := mul_le_mul_of_nonneg_right hsq hq_pos.le
    _ = 64 * (q * q) := by ring
    _ = 64 * s := by rw [hq2]

/-- The main non-`log log n` overhead of `rrrOverhead` is `o(m)` as `m → ∞`. -/
theorem rrrOverhead_sublinear :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 m : ℝ) + 4) + (rrrConst : ℝ) ≤ ε * (m : ℝ) := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * 700000000 * 64 / ε)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 * (rrrConst : ℝ) / ε)
  set K := max (max K₁ K₂) 1
  set M₀ := max (2 ^ (K ^ 4)) K
  refine ⟨M₀, fun m hm => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_ge_pow : 2 ^ (K ^ 4) ≤ m := (le_max_left _ _).trans hm
  have hm_ge_K : K ≤ m := (le_max_right _ _).trans hm
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega) hm_ge_K
  have hlog_ge : K ^ 4 ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hm_ge_pow
  have hL4_ge : (K : ℝ) ^ 4 ≤ (Nat.log 2 m : ℝ) + 4 := by
    have : (K : ℝ) ^ 4 ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hlog_ge
    linarith
  have hq_ge : (K : ℝ) ≤ Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) := by
    have h1 : (K : ℝ) ^ 2 ≤ Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      calc ((K : ℝ) ^ 2) ^ 2 = (K : ℝ) ^ 4 := by ring
        _ ≤ (Nat.log 2 m : ℝ) + 4 := hL4_ge
    rw [Real.le_sqrt hK_pos.le (Real.sqrt_nonneg _)]
    exact h1
  have h1 : 700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 m : ℝ) + 4) ≤ (ε / 2) * (m : ℝ) := by
    have hdiv := logb_sq_div_sqrt_le_div_fourth_root
      (x := (Nat.log 2 m : ℝ) + 4) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)])
    have hdiv2 : 64 / Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) ≤ 64 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hq_ge
    have hK1_le : (K₁ : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_max_left K₁ K₂).trans (le_max_left _ 1)
    have hK_gt : 2 * 700000000 * 64 / ε < (K : ℝ) := lt_of_lt_of_le hK₁ hK1_le
    have hcoeff : 700000000 * (64 / (K : ℝ)) ≤ ε / 2 := by
      have hmul := (div_lt_iff₀ hε).mp hK_gt
      rw [show 700000000 * (64 / (K : ℝ)) = (700000000 * 64) / (K : ℝ) by ring]
      rw [div_le_iff₀ hK_pos]
      linarith
    have h2 : (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 m : ℝ) + 4) ≤ 64 / (K : ℝ) := hdiv.trans hdiv2
    rw [mul_div_assoc]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 700000000 * (m : ℝ))
    have h4 : 700000000 * (m : ℝ) * (64 / (K : ℝ)) = (700000000 * (64 / (K : ℝ))) * (m : ℝ) := by
      ring
    have h5 := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have h2 : (rrrConst : ℝ) ≤ (ε / 2) * (m : ℝ) := by
    have hK2_le : (K₂ : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_max_right K₁ K₂).trans (le_max_left _ 1)
    have hm_R : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_K
    have hK_gt : 2 * (rrrConst : ℝ) / ε < (m : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le hK₂ hK2_le) hm_R
    have hmul := (div_lt_iff₀ hε).mp hK_gt
    linarith
  linarith

/-! ## Helper dispatcher lemma and Lemma 2 (`lemma_rrr_explicit` & `lemma_rrr`) -/

private theorem evalRrrDispatch {w S_work base hb tag arg res : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {e1 e2 e3 : RamExpr}
    (hw : 2 ≤ w) (htag : tag < 4) (_harg_w : arg < 2 ^ w)
    (hsTag : HasSlice enc base (encodeNat 2 tag))
    (henc : enc.length + 16 < 2 ^ w)
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = hb) (eArg : env regDenseArg = arg)
    (hBranch : ∀ env' : ℕ → ℕ,
      env' regDenseBase = base + 2 → env' regDenseHb = hb → env' regDenseArg = arg →
      (tag = 0 → res = 0) ∧
      (tag = 1 → ∃ t, evalExpr w enc S_work scratch text env' e1 = some (res, t)) ∧
      (tag = 2 → ∃ t, evalExpr w enc S_work scratch text env' e2 = some (res, t)) ∧
      (tag = 3 → ∃ t, evalExpr w enc S_work scratch text env' e3 = some (res, t))) :
    ∃ t, evalExpr w enc S_work scratch text env
      (RamExpr.letIn regRrrTag (.readBits (.var regDenseBase) (.const 2))
        (RamExpr.letIn regDenseBase (eAdd (.var regDenseBase) (.const 2))
          (.ite (.eq (.var regRrrTag) (.const 1)) e1
            (.ite (.eq (.var regRrrTag) (.const 2)) e2
              (.ite (.eq (.var regRrrTag) (.const 3)) e3 (.const 0)))))) = some (res, t) := by
  have hw1 : 1 ≤ w := by omega
  have h4_w : 4 ≤ 2 ^ w :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw)
  have hbase_w : base < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hsTag.le_length (by omega))
  have hbase2_w : base + 2 < 2 ^ w := by
    have := hsTag.le_length; rw [length_encodeNat] at this; omega
  have evTag := evalExpr_readBits
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text) eBase hbase_w)
    (evalDenseConst env 2 (by omega)) hw
    (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
  rw [hasSlice_readBits_encodeNat hsTag htag] at evTag
  set e0 := Function.update env regRrrTag tag
  have heB0 : e0 regDenseBase = base := by
    dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eBase
  have evB2 := evalExpr_eAdd
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text) heB0 hbase_w)
    (evalDenseConst e0 2 (by omega)) hbase2_w
  set e1' := Function.update e0 regDenseBase (base + 2)
  have hTag1 : e1' regRrrTag = tag := by
    dsimp only [e1']; rw [Function.update_of_ne (by decide)]; simp [e0]
  have hHb1 : e1' regDenseHb = hb := by
    dsimp only [e1', e0]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact eHb
  have hArg1 : e1' regDenseArg = arg := by
    dsimp only [e1', e0]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact eArg
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hBranch e1' (by simp [e1']) hHb1 hArg1
  have evTag1 :=
    evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      hTag1 (by omega)
  have evEq1 := evalExpr_eq hw1 evTag1 (evalDenseConst e1' 1 (by omega))
  have evEq2 := evalExpr_eq hw1 evTag1 (evalDenseConst e1' 2 (by omega))
  have evEq3 := evalExpr_eq hw1 evTag1 (evalDenseConst e1' 3 (by omega))
  by_cases h1 : tag = 1
  · simp only [h1, ↓reduceIte] at evEq1
    obtain ⟨_, ev⟩ := hb1 h1
    exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evB2 (evalExpr_ite_true evEq1 (by norm_num) ev))⟩
  · simp only [h1, ↓reduceIte] at evEq1
    by_cases h2 : tag = 2
    · simp only [h2, ↓reduceIte] at evEq2
      obtain ⟨_, ev⟩ := hb2 h2
      exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evB2
        (evalExpr_ite_false evEq1 (evalExpr_ite_true evEq2 (by norm_num) ev)))⟩
    · simp only [h2, ↓reduceIte] at evEq2
      by_cases h3 : tag = 3
      · simp only [h3, ↓reduceIte] at evEq3
        obtain ⟨_, ev⟩ := hb3 h3
        exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evB2
          (evalExpr_ite_false evEq1 (evalExpr_ite_false evEq2
            (evalExpr_ite_true evEq3 (by norm_num) ev))))⟩
      · simp only [h3, ↓reduceIte] at evEq3
        have h0 : tag = 0 := by omega
        have hr0 : res = 0 := hb0 h0
        rw [hr0]
        exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evB2
          (evalExpr_ite_false evEq1 (evalExpr_ite_false evEq2
            (evalExpr_ite_false evEq3 (evalDenseConst e1' 0 (Nat.two_pow_pos _))))))⟩

private theorem evalRrrAccess_of_partialRank {n w S_work pos : ℕ} {enc : List Bool}
    {f : Fin n → Bool} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    (hw1 : 1 ≤ w) (hpos : pos < n)
    (hpr : ∃ t ≤ rrrPartialRankExpr.stepBound,
      evalExpr w enc S_work scratch text env rrrPartialRankExpr =
        some (partialRankVal f ⟨pos, hpos⟩, t)) :
    ∃ t ≤ rrrAccessExpr.stepBound,
      evalExpr w enc S_work scratch text env rrrAccessExpr =
        some (if f ⟨pos, hpos⟩ then 1 else 0, t) := by
  obtain ⟨t, _, ht⟩ := hpr
  have evEq := evalExpr_eq hw1 ht (evalDenseConst env 0 (Nat.two_pow_pos _))
  unfold rrrAccessExpr
  cases hf : f ⟨pos, hpos⟩
  · have hpr0 : partialRankVal f ⟨pos, hpos⟩ = 0 := by
      have h1 : partialRank1 f ⟨pos, hpos⟩ = none := by rw [partialRank1_apply, hf]; simp
      exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp h1
    rw [hpr0] at evEq; simp only [↓reduceIte] at evEq
    have ev := evalExpr_ite_true (f := .const 1) evEq (by norm_num)
      (evalDenseConst env 0 (Nat.two_pow_pos _))
    exact ⟨_, evalExpr_steps_le ev, by simpa only [Bool.false_eq_true, ↓reduceIte] using ev⟩
  · have hpr_pos : 1 ≤ partialRankVal f ⟨pos, hpos⟩ := by
      have hr1 : 1 ≤ rank1 f pos := rank1_pos_of_true f hf
      have h1 : partialRank1 f ⟨pos, hpos⟩ = some (rank1 f pos) := by
        rw [partialRank1_apply, hf]; simp
      have h2 := (((partialRankVal_eq_iff f ⟨pos, hpos⟩ (rank1 f pos)).1).mp h1).2
      omega
    have hne : partialRankVal f ⟨pos, hpos⟩ ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at evEq
    have ev := evalExpr_ite_false (t := .const 0) evEq
      (evalDenseConst env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
    exact ⟨_, evalExpr_steps_le ev, by simpa only [↓reduceIte] using ev⟩

/-- Universal non-asymptotic version of Lemma 2 (`lemma:rrr`, `main.tex:171-174`): every bit array
`f : Fin n → Bool` has an encoding occupying at most `log₂ C(n, m) + rrrOverhead n m` bits and
supporting `select`, `partialRank`, and `access` in universal constant Word-RAM steps. -/
theorem lemma_rrr_explicit {n : ℕ} (f : Fin n → Bool) :
    ∃ payload : List Bool,
      ((payload.length : ℝ) ≤
        Real.logb 2 (Nat.choose n (popcount f) : ℝ) + rrrOverhead n (popcount f)) ∧
      (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
        2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w →
        enc.length + 16 < 2 ^ w →
        HasSlice enc base payload →
        (∀ env : ℕ → ℕ,
          env regDenseBase = base → env regDenseHb = denseHb n →
          (∀ k, 1 ≤ k → k ≤ popcount f → env regDenseArg = k →
            ∃ t ≤ rrrSelectExpr.stepBound,
              evalExpr w enc S_work scratch text env rrrSelectExpr = some (selPos f k, t)) ∧
          (∀ pos (hpos : pos < n), env regDenseArg = pos →
            ∃ t ≤ rrrPartialRankExpr.stepBound,
              evalExpr w enc S_work scratch text env rrrPartialRankExpr =
                some (partialRankVal f ⟨pos, hpos⟩, t)) ∧
          (∀ pos (hpos : pos < n), env regDenseArg = pos →
            ∃ t ≤ rrrAccessExpr.stepBound,
              evalExpr w enc S_work scratch text env rrrAccessExpr =
                some (if f ⟨pos, hpos⟩ then 1 else 0, t)))) := by
  set m := popcount f
  have hconst_R : (rrrConst : ℝ) = (sparseSmallConst : ℝ) + 10 * (denseSmallConst : ℝ) + 16 := by
    dsimp only [rrrConst]; push_cast; ring
  have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) := by
    have hlogn_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 16) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hE_nn : 0 ≤ (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by positivity
  have hw_facts : ∀ {w : ℕ}, 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w →
      2 ≤ w ∧ n + 16 < 2 ^ w ∧ 64 * (n + 16) ^ 4 ≤ 2 ^ w := fun {w} hw => by
    have hw2 : 2 ≤ w := by
      have : 2 ^ 2 ≤ 2 ^ w := le_trans (by norm_num : 4 ≤ 2 ^ 44 * 16 ^ 6)
        (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
    have hn_w : n + 16 < 2 ^ w := by
      have h1 : n + 16 ≤ (n + 16) ^ 6 := Nat.le_self_pow (by norm_num) _
      have h2 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
        have : 0 < (n + 16) ^ 6 := by positivity
        omega
      omega
    exact ⟨hw2, hn_w, hw_dense_of_le le_rfl hw⟩
  by_cases hm0 : m = 0
  · -- Regime 0 (`m = 0`): tag `0`
    refine ⟨encodeNat 2 0, ?_, ?_⟩
    · rw [length_encodeNat, hm0, Nat.choose_zero_right, Nat.cast_one, Real.logb_one]
      dsimp only [rrrOverhead]
      have h1 : (0 : ℝ) ≤ (sparseSmallConst : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ 700000000 * (0 : ℝ) * (Real.logb 2 ((Nat.log 2 0 : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 0 : ℝ) + 4) := by positivity
      simp only [Nat.cast_zero, hconst_R]
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb
      obtain ⟨hw2, hn_w, _⟩ := hw_facts hw
      have hpr : ∀ pos (hpos : pos < n), env regDenseArg = pos →
          ∃ t ≤ rrrPartialRankExpr.stepBound,
            evalExpr w enc S_work scratch text env rrrPartialRankExpr =
              some (partialRankVal f ⟨pos, hpos⟩, t) := by
        intro pos hpos eArg
        have hf0 : f ⟨pos, hpos⟩ = false := by
          by_contra hne
          have hft : f ⟨pos, hpos⟩ = true := by cases h : f ⟨pos, hpos⟩ <;> simp_all
          have h1 : 1 ≤ rank1 f pos := rank1_pos_of_true f hft
          have h2 : rank1 f pos ≤ popcount f := rank1_le_popcount f pos
          dsimp only [m] at hm0; omega
        have hpr0 : partialRankVal f ⟨pos, hpos⟩ = 0 := by
          have h1 : partialRank1 f ⟨pos, hpos⟩ = none := by rw [partialRank1_apply, hf0]; simp
          exact ((partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2).mp h1
        obtain ⟨t, ht⟩ := evalRrrDispatch (tag := 0) (res := partialRankVal f ⟨pos, hpos⟩)
          hw2 (by norm_num) (by omega) hs henc eBase eHb eArg
          (fun _ _ _ _ => ⟨fun _ => hpr0, fun h => by omega, fun h => by omega,
            fun h => by omega⟩)
        exact ⟨t, evalExpr_steps_le ht, ht⟩
      refine ⟨fun k hk1 hk2 _ => by omega, hpr, fun pos hpos eArg =>
        evalRrrAccess_of_partialRank (by omega) hpos (hpr pos hpos eArg)⟩
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_le_n : m ≤ n := by
      rw [show m = popcount f from rfl, popcount_eq_card_filter]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    by_cases hdense : n ≤ m * (Nat.log 2 m + 2) ^ 18
    · -- Regime 1 (Dense): tag `1`
      obtain ⟨hlen_d, hq_d⟩ := dense_bitvector_exists (M_ref := m) f le_rfl hm_le_n hdense
      refine ⟨encodeNat 2 1 ++ encodeDense m f, ?_, ?_⟩
      · rw [List.length_append, length_encodeNat, Nat.cast_add]
        dsimp only [rrrOverhead]
        have h1 : (0 : ℝ) ≤ (sparseSmallConst : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
        have h3 : 1000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 m : ℝ) + 4) ≤
            700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
              Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by
          have : 1000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
              Real.sqrt ((Nat.log 2 m : ℝ) + 4) =
              1000000 * ((m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
                Real.sqrt ((Nat.log 2 m : ℝ) + 4)) := by ring
          have : 700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
              Real.sqrt ((Nat.log 2 m : ℝ) + 4) =
              700000000 * ((m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
                Real.sqrt ((Nat.log 2 m : ℝ) + 4)) := by ring
          linarith
        norm_num at hlen_d ⊢
        linarith
      · intro w S_work base enc scratch text hw henc hs env eBase eHb
        obtain ⟨hw2, hn_w, hw_d⟩ := hw_facts hw
        have hsTag : HasSlice enc base (encodeNat 2 1) := hasSlice_left hs
        have hsBody : HasSlice enc (base + 2) (encodeDense m f) := by
          have := hasSlice_right hs; rwa [length_encodeNat] at this
        have hsel : ∀ k, 1 ≤ k → k ≤ m → env regDenseArg = k →
            ∃ t ≤ rrrSelectExpr.stepBound,
              evalExpr w enc S_work scratch text env rrrSelectExpr = some (selPos f k, t) := by
          intro k hk1 hk2 eArg
          obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
            (tag := 1) (res := selPos f k)
            hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
            (fun env' eB' eH' eA' => ⟨fun h => by omega, fun _ => by
              obtain ⟨t', _, ht'⟩ := (hq_d hw_d henc hsBody eB' eH').2.2 k hk1 hk2 eA'
              exact ⟨t', ht'⟩, fun h => by omega, fun h => by omega⟩)
          exact ⟨t, evalExpr_steps_le ht, ht⟩
        have hpr : ∀ pos (hpos : pos < n), env regDenseArg = pos →
            ∃ t ≤ rrrPartialRankExpr.stepBound,
              evalExpr w enc S_work scratch text env rrrPartialRankExpr =
                some (partialRankVal f ⟨pos, hpos⟩, t) := by
          intro pos hpos eArg
          obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
            (tag := 1) (res := partialRankVal f ⟨pos, hpos⟩)
            hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
            (fun env' eB' eH' eA' => ⟨fun h => by omega, fun _ => by
              obtain ⟨t', _, ht'⟩ := (hq_d hw_d henc hsBody eB' eH').2.1 pos hpos eA'
              exact ⟨t', ht'⟩, fun h => by omega, fun h => by omega⟩)
          exact ⟨t, evalExpr_steps_le ht, ht⟩
        exact ⟨hsel, hpr, fun pos hpos eArg =>
          evalRrrAccess_of_partialRank (by omega) hpos (hpr pos hpos eArg)⟩
    · have hn_gt : m * (Nat.log 2 m + 2) ^ 18 < n := by omega
      have hmn : m < n := by
        have h1 : 1 ≤ (Nat.log 2 m + 2) ^ 18 := Nat.one_le_pow 18 _ (by omega)
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right m h1) hn_gt
      by_cases hsm : Nat.log 2 m < denseThresholdL
      · -- Regime 2 (Sparse Small): tag `2`
        obtain ⟨body, hlen_s, hq_s⟩ := exists_sparseSmall_encoding f hm1 hmn hsm
        refine ⟨encodeNat 2 2 ++ body, ?_, ?_⟩
        · rw [List.length_append, length_encodeNat, Nat.cast_add]
          dsimp only [rrrOverhead]
          have hlog_le : Real.logb 2 ((Nat.log 2 (n + 16) : ℝ) + 4) ≤
              Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            have h1 : (Nat.log 2 (n + 16) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 16) := by
              simpa [Nat.cast_add] using nat_log_le_logb_two (n + 16) (by omega)
            linarith
          have h2 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ 700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
              Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by positivity
          norm_num at hlen_s ⊢
          linarith
        · intro w S_work base enc scratch text hw henc hs env eBase eHb
          obtain ⟨hw2, hn_w, _⟩ := hw_facts hw
          have hsTag : HasSlice enc base (encodeNat 2 2) := hasSlice_left hs
          have hsBody : HasSlice enc (base + 2) body := by
            have := hasSlice_right hs; rwa [length_encodeNat] at this
          have hsel : ∀ k, 1 ≤ k → k ≤ m → env regDenseArg = k →
              ∃ t ≤ rrrSelectExpr.stepBound,
                evalExpr w enc S_work scratch text env rrrSelectExpr = some (selPos f k, t) := by
            intro k hk1 hk2 eArg
            obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
              (tag := 2) (res := selPos f k)
              hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
              (fun env' eB' eH' eA' => ⟨fun h => by omega, fun h => by omega, fun _ => by
                obtain ⟨t', _, ht'⟩ := (hq_s hw henc hsBody eB' eH').1 k hk1 hk2 eA'
                exact ⟨t', ht'⟩, fun h => by omega⟩)
            exact ⟨t, evalExpr_steps_le ht, ht⟩
          have hpr : ∀ pos (hpos : pos < n), env regDenseArg = pos →
              ∃ t ≤ rrrPartialRankExpr.stepBound,
                evalExpr w enc S_work scratch text env rrrPartialRankExpr =
                  some (partialRankVal f ⟨pos, hpos⟩, t) := by
            intro pos hpos eArg
            obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
              (tag := 2) (res := partialRankVal f ⟨pos, hpos⟩)
              hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
              (fun env' eB' eH' eA' => ⟨fun h => by omega, fun h => by omega, fun _ => by
                obtain ⟨t', _, ht'⟩ := (hq_s hw henc hsBody eB' eH').2 pos hpos eA'
                exact ⟨t', ht'⟩, fun h => by omega⟩)
            exact ⟨t, evalExpr_steps_le ht, ht⟩
          exact ⟨hsel, hpr, fun pos hpos eArg =>
            evalRrrAccess_of_partialRank (by omega) hpos (hpr pos hpos eArg)⟩
      · -- Regime 3 (Sparse Large): tag `3`
        have hm_large : denseThresholdL ≤ Nat.log 2 m := by omega
        obtain ⟨body, hlen_l, hq_l⟩ := exists_sparseLarge_encoding f hm_large hn_gt
        refine ⟨encodeNat 2 3 ++ body, ?_, ?_⟩
        · rw [List.length_append, length_encodeNat, Nat.cast_add]
          dsimp only [rrrOverhead]
          have h1 : (0 : ℝ) ≤ (sparseSmallConst : ℝ) := Nat.cast_nonneg _
          norm_num at hlen_l ⊢
          linarith
        · intro w S_work base enc scratch text hw henc hs env eBase eHb
          obtain ⟨hw2, hn_w, _⟩ := hw_facts hw
          have hsTag : HasSlice enc base (encodeNat 2 3) := hasSlice_left hs
          have hsBody : HasSlice enc (base + 2) body := by
            have := hasSlice_right hs; rwa [length_encodeNat] at this
          have hsel : ∀ k, 1 ≤ k → k ≤ m → env regDenseArg = k →
              ∃ t ≤ rrrSelectExpr.stepBound,
                evalExpr w enc S_work scratch text env rrrSelectExpr = some (selPos f k, t) := by
            intro k hk1 hk2 eArg
            obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
              (tag := 3) (res := selPos f k)
              hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
              (fun env' eB' eH' eA' => ⟨fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => by
                  obtain ⟨t', _, ht'⟩ := (hq_l hw henc hsBody env' eB' eH').1 k hk1 hk2 eA'
                  exact ⟨t', ht'⟩⟩)
            exact ⟨t, evalExpr_steps_le ht, ht⟩
          have hpr : ∀ pos (hpos : pos < n), env regDenseArg = pos →
              ∃ t ≤ rrrPartialRankExpr.stepBound,
                evalExpr w enc S_work scratch text env rrrPartialRankExpr =
                  some (partialRankVal f ⟨pos, hpos⟩, t) := by
            intro pos hpos eArg
            obtain ⟨t, ht⟩ := evalRrrDispatch (S_work := S_work) (scratch := scratch) (text := text)
              (tag := 3) (res := partialRankVal f ⟨pos, hpos⟩)
              hw2 (by norm_num) (by omega) hsTag henc eBase eHb eArg
              (fun env' eB' eH' eA' => ⟨fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => by
                  obtain ⟨t', _, ht'⟩ := (hq_l hw henc hsBody env' eB' eH').2 pos hpos eA'
                  exact ⟨t', ht'⟩⟩)
            exact ⟨t, evalExpr_steps_le ht, ht⟩
          exact ⟨hsel, hpr, fun pos hpos eArg =>
            evalRrrAccess_of_partialRank (by omega) hpos (hpr pos hpos eArg)⟩

/-- **Lemma 2 (`lemma:rrr`, `main.tex:171-174`)**: Every bit array of length `n` with `m` ones has
an encoding occupying `log₂ C(n, m) + err(n, m)` bits (`err(n, m) = o(m)` whenever
`log log n = o(m)`) that supports `select`, `partialRank`, and `access` in universal constant
Word-RAM time `C_q`. -/
theorem lemma_rrr :
    ∃ (C_q : ℕ) (err : ℕ → ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ n m : ℕ, M₀ ≤ m →
        Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) ≤ ε * (m : ℝ) →
        err n m ≤ 61 * ε * (m : ℝ)) ∧
      (∀ {n : ℕ} (f : Fin n → Bool),
        ∃ payload : List Bool,
          ((payload.length : ℝ) ≤
            Real.logb 2 (Nat.choose n (popcount f) : ℝ) + err n (popcount f)) ∧
          (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
            2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w →
            enc.length + 16 < 2 ^ w →
            HasSlice enc base payload →
            (∀ env : ℕ → ℕ,
              env regDenseBase = base → env regDenseHb = denseHb n →
              (∀ k, 1 ≤ k → k ≤ popcount f → env regDenseArg = k →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env rrrSelectExpr = some (selPos f k, t)) ∧
              (∀ pos (hpos : pos < n), env regDenseArg = pos →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env rrrPartialRankExpr =
                    some (partialRankVal f ⟨pos, hpos⟩, t)) ∧
              (∀ pos (hpos : pos < n), env regDenseArg = pos →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env rrrAccessExpr =
                    some (if f ⟨pos, hpos⟩ then 1 else 0, t))))) := by
  refine ⟨max (max rrrSelectExpr.stepBound rrrPartialRankExpr.stepBound) rrrAccessExpr.stepBound,
    rrrOverhead, ?_, ?_⟩
  · intro ε hε
    obtain ⟨M₀, hM₀⟩ := rrrOverhead_sublinear ε hε
    refine ⟨M₀, fun n m hm hll => ?_⟩
    have h1 := hM₀ m hm
    dsimp only [rrrOverhead]
    linarith
  · intro n f
    obtain ⟨payload, hspace, hq⟩ := lemma_rrr_explicit f
    refine ⟨payload, hspace, fun hw henc hs env eBase eHb => ?_⟩
    obtain ⟨hsel, hpr, hacc⟩ := hq hw henc hs env eBase eHb
    refine ⟨fun k hk1 hk2 eArg => ?_, fun pos hpos eArg => ?_, fun pos hpos eArg => ?_⟩
    · obtain ⟨t, ht1, ht2⟩ := hsel k hk1 hk2 eArg
      exact ⟨t, ht1.trans ((le_max_left _ _).trans (le_max_left _ _)), ht2⟩
    · obtain ⟨t, ht1, ht2⟩ := hpr pos hpos eArg
      exact ⟨t, ht1.trans ((le_max_right _ _).trans (le_max_left _ _)), ht2⟩
    · obtain ⟨t, ht1, ht2⟩ := hacc pos hpos eArg
      exact ⟨t, ht1.trans (le_max_right _ _), ht2⟩

end Papers.arxiv_1811_01248
