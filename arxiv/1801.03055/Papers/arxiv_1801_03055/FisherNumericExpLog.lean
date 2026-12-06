module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_03055.FisherNumericInterval
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Soundness of Certified Fixed-Point `exp` and `log` Evaluators

Proves soundness of the adaptive-squaring `Real.exp` (`ivExpPt`, `ivExpFast`) and `Real.log`
(`ivLogAux`, `ivLog2Val`, `ivLogRat`) evaluators together with lower-endpoint nonnegativity
lemmas for interval combinators.
-/

public section

namespace Papers.arxiv_1801_03055

open Filter

section ExpLogIntervalSoundness

/-- Real Horner evaluator matching `expHornerPos` and `expHornerNeg`. -/
@[expose] noncomputable def expHornerReal (y : ℝ) : ℕ → ℝ → ℝ
  | 0, acc => acc
  | k + 1, acc => expHornerReal y k (1 + (y / (k + 1 : ℝ)) * acc)

private lemma expHornerReal_eq (y : ℝ) :
    ∀ (k : ℕ) (acc : ℝ),
      expHornerReal y k acc =
        (∑ m ∈ Finset.range k, y ^ m / (m.factorial : ℝ)) +
          (y ^ k / (k.factorial : ℝ)) * acc
  | 0, acc => by simp [expHornerReal]
  | k + 1, acc => by
      rw [expHornerReal, expHornerReal_eq y k, Finset.sum_range_succ, Nat.factorial_succ]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
      ring

private lemma memIv_expHornerPos {yLo yHi : ℤ} {y : ℝ} (hy_nn : 0 ≤ yLo)
    (hy : MemIv y ⟨yLo, yHi⟩) :
    ∀ (k : ℕ) {lo hi : ℤ} {acc : ℝ}, 0 ≤ lo → 0 ≤ acc → MemIv acc ⟨lo, hi⟩ →
      MemIv (expHornerReal y k acc) (expHornerPos yLo yHi k lo hi)
  | 0, _, _, _, _, _, hacc => by rw [expHornerPos_zero]; exact hacc
  | k + 1, lo, hi, acc, hlo, hacc_nn, hacc => by
      dsimp only [expHornerReal]
      rw [expHornerPos_succ]
      dsimp only
      rw [MemIv_def] at hy hacc
      dsimp only at hy hacc
      have hd_pos : 0 < Int.ofNat (k + 1) * ivScale :=
        mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) ivScale_int_pos
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hy0 : (0 : ℝ) ≤ (yLo : ℝ) / ivScale :=
        div_nonneg (by exact_mod_cast hy_nn) ivScale_pos.le
      have hlo0 : (0 : ℝ) ≤ (lo : ℝ) / ivScale :=
        div_nonneg (by exact_mod_cast hlo) ivScale_pos.le
      have hdiv_lo : (floorDiv (yLo * lo) (Int.ofNat (k + 1) * ivScale) : ℝ) / ivScale ≤
          ((yLo : ℝ) / ivScale / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) := by
        have h1 := div_le_div_of_nonneg_right (floorDiv_le_div (a := yLo * lo) hd_pos)
          ivScale_pos.le
        convert h1 using 1
        simp only [Int.ofNat_eq_natCast]; push_cast
        field_simp [ivScale_pos.ne', hk_pos.ne']
      have hdiv_hi : ((yHi : ℝ) / ivScale / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale) ≤
          (ceilDiv (yHi * hi) (Int.ofNat (k + 1) * ivScale) : ℝ) / ivScale := by
        have h1 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := yHi * hi) hd_pos)
          ivScale_pos.le
        convert h1 using 1
        simp only [Int.ofNat_eq_natCast]; push_cast
        field_simp [ivScale_pos.ne', hk_pos.ne']
      have hy_nonneg : 0 ≤ y := hy0.trans hy.1
      have hmul_lo : ((yLo : ℝ) / ivScale / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) ≤
          (y / (k + 1 : ℝ)) * acc :=
        mul_le_mul (div_le_div_of_nonneg_right hy.1 hk_pos.le) hacc.1 hlo0
          (div_nonneg hy_nonneg hk_pos.le)
      have hmul_hi : (y / (k + 1 : ℝ)) * acc ≤
          ((yHi : ℝ) / ivScale / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale) :=
        mul_le_mul (div_le_div_of_nonneg_right hy.2 hk_pos.le) hacc.2 hacc_nn
          (div_nonneg (hy_nonneg.trans hy.2) hk_pos.le)
      have hlo'_nn : 0 ≤ ivScale + floorDiv (yLo * lo) (Int.ofNat (k + 1) * ivScale) := by
        have hprod_nn : 0 ≤ yLo * lo := mul_nonneg hy_nn hlo
        have hfl_nn : 0 ≤ floorDiv (yLo * lo) (Int.ofNat (k + 1) * ivScale) := by
          rw [floorDiv_def]
          exact Int.ediv_nonneg hprod_nn hd_pos.le
        linarith [ivScale_int_pos]
      have hacc'_nn : 0 ≤ 1 + (y / (k + 1 : ℝ)) * acc := by
        have : 0 ≤ (y / (k + 1 : ℝ)) * acc := mul_nonneg (div_nonneg hy_nonneg hk_pos.le) hacc_nn
        linarith
      refine memIv_expHornerPos hy_nn hy k hlo'_nn hacc'_nn ⟨?_, ?_⟩
      · simp only [Int.cast_add, add_div, div_self ivScale_pos.ne']
        linarith [hdiv_lo, hmul_lo]
      · simp only [Int.cast_add, add_div, div_self ivScale_pos.ne']
        linarith [hdiv_hi, hmul_hi]

private lemma memIv_expHornerNeg {yLo yHi : ℤ} {y : ℝ} (hy_lo : -ivScale ≤ 4 * yLo)
    (hy_hi : yHi ≤ 0) (hy : MemIv y ⟨yLo, yHi⟩) :
    ∀ (k : ℕ) {lo hi : ℤ} {acc : ℝ}, 0 ≤ lo → hi ≤ 2 * ivScale → MemIv acc ⟨lo, hi⟩ →
      MemIv (expHornerReal y k acc) (expHornerNeg yLo yHi k lo hi)
  | 0, _, _, _, _, _, hacc => by rw [expHornerNeg_zero]; exact hacc
  | k + 1, lo, hi, acc, hlo, hhi, hacc => by
      dsimp only [expHornerReal]
      rw [expHornerNeg_succ]
      dsimp only
      rw [MemIv_def] at hy hacc
      dsimp only at hy hacc
      have hd_pos : 0 < Int.ofNat (k + 1) * ivScale :=
        mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) ivScale_int_pos
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hy_le0 : y ≤ 0 := le_trans hy.2
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hy_hi) ivScale_pos.le)
      have hlo_nn : (0 : ℝ) ≤ (lo : ℝ) / ivScale :=
        div_nonneg (by exact_mod_cast hlo) ivScale_pos.le
      have hacc_nn : 0 ≤ acc := hlo_nn.trans hacc.1
      have hdiv_lo : (floorDiv (yLo * hi) (Int.ofNat (k + 1) * ivScale) : ℝ) / ivScale ≤
          ((yLo : ℝ) / ivScale / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale) := by
        have h1 := div_le_div_of_nonneg_right (floorDiv_le_div (a := yLo * hi) hd_pos)
          ivScale_pos.le
        convert h1 using 1
        simp only [Int.ofNat_eq_natCast]; push_cast
        field_simp [ivScale_pos.ne', hk_pos.ne']
      have hdiv_hi : ((yHi : ℝ) / ivScale / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) ≤
          (ceilDiv (yHi * lo) (Int.ofNat (k + 1) * ivScale) : ℝ) / ivScale := by
        have h1 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := yHi * lo) hd_pos)
          ivScale_pos.le
        convert h1 using 1
        simp only [Int.ofNat_eq_natCast]; push_cast
        field_simp [ivScale_pos.ne', hk_pos.ne']
      have hmul_lo : ((yLo : ℝ) / ivScale / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale) ≤
          (y / (k + 1 : ℝ)) * acc := by
        have hhi_nn : 0 ≤ (hi : ℝ) / ivScale := hacc_nn.trans hacc.2
        have hy_lo_le : (yLo : ℝ) / ivScale / (k + 1 : ℝ) ≤ y / (k + 1 : ℝ) :=
          div_le_div_of_nonneg_right hy.1 hk_pos.le
        have hy_div_le : y / (k + 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy_le0 hk_pos.le
        calc
          ((yLo : ℝ) / ivScale / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale)
              ≤ (y / (k + 1 : ℝ)) * ((hi : ℝ) / ivScale) :=
                mul_le_mul_of_nonneg_right hy_lo_le hhi_nn
          _ ≤ (y / (k + 1 : ℝ)) * acc := mul_le_mul_of_nonpos_left hacc.2 hy_div_le
      have hmul_hi : (y / (k + 1 : ℝ)) * acc ≤
          ((yHi : ℝ) / ivScale / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) := by
        have hy_div_hi : y / (k + 1 : ℝ) ≤ (yHi : ℝ) / ivScale / (k + 1 : ℝ) :=
          div_le_div_of_nonneg_right hy.2 hk_pos.le
        have hy_div_le0 : y / (k + 1 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy_le0 hk_pos.le
        calc
          (y / (k + 1 : ℝ)) * acc ≤ (y / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) :=
                mul_le_mul_of_nonpos_left hacc.1 hy_div_le0
          _ ≤ ((yHi : ℝ) / ivScale / (k + 1 : ℝ)) * ((lo : ℝ) / ivScale) :=
                mul_le_mul_of_nonneg_right hy_div_hi hlo_nn
      have hlo_le_hi : lo ≤ hi := by
        have : (lo : ℝ) / ivScale ≤ (hi : ℝ) / ivScale := hacc.1.trans hacc.2
        exact_mod_cast (div_le_div_iff_of_pos_right ivScale_pos).mp this
      have hlo'_nn : 0 ≤ ivScale + floorDiv (yLo * hi) (Int.ofNat (k + 1) * ivScale) := by
        have hhi_nn : 0 ≤ hi := hlo.trans hlo_le_hi
        have hhi_r : (hi : ℝ) ≤ 2 * (ivScale : ℝ) := by exact_mod_cast hhi
        have hhi_r0 : 0 ≤ (hi : ℝ) := by exact_mod_cast hhi_nn
        have hy_r : -(ivScale : ℝ) ≤ 4 * (yLo : ℝ) := by exact_mod_cast hy_lo
        have hp_r : -(ivScale : ℝ) * (ivScale : ℝ) / 2 ≤ ((yLo * hi : ℤ) : ℝ) := by
          push_cast; nlinarith
        have hdiv_lb : -(ivScale : ℝ) / 2 ≤
            ((yLo * hi : ℤ) : ℝ) / ((Int.ofNat (k + 1) * ivScale : ℤ) : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
          simp only [Int.ofNat_eq_natCast]; push_cast at hp_r ⊢
          have hS2 : (0 : ℝ) ≤ (ivScale : ℝ) * (ivScale : ℝ) / 2 := by positivity [ivScale_pos]
          have hmul : (-(ivScale : ℝ) / 2) * (((k : ℝ) + 1) * ivScale) ≤
              -(ivScale : ℝ) * ivScale / 2 := by nlinarith
          linarith
        have hsub := div_sub_one_lt_floorDiv (a := yLo * hi) hd_pos
        have hf_r : (-(ivScale : ℝ) / 2) - 1 <
            (floorDiv (yLo * hi) (Int.ofNat (k + 1) * ivScale) : ℝ) := by
          push_cast at hdiv_lb hsub ⊢
          linarith
        have hhalf : (ivScale : ℝ) / 2 = ((ivScale / 2 : ℤ) : ℝ) := by
          rw [ivScale_def]; norm_num
        rw [show -(ivScale : ℝ) / 2 = -((ivScale / 2 : ℤ) : ℝ) by linarith] at hf_r
        have hf_int : -(ivScale / 2) - 1 <
            floorDiv (yLo * hi) (Int.ofNat (k + 1) * ivScale) := by exact_mod_cast hf_r
        have hiv2 : (2 : ℤ) ≤ ivScale / 2 := by rw [ivScale_def]; norm_num
        omega
      have hhi'_le : ivScale + ceilDiv (yHi * lo) (Int.ofNat (k + 1) * ivScale) ≤ 2 * ivScale := by
        have h_nonpos : yHi * lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy_hi hlo
        have hceil_le : ceilDiv (yHi * lo) (Int.ofNat (k + 1) * ivScale) ≤ 0 := by
          rw [ceilDiv_def, neg_nonpos]
          exact Int.ediv_nonneg (by linarith) hd_pos.le
        linarith [ivScale_int_pos]
      refine memIv_expHornerNeg hy_lo hy_hi hy k hlo'_nn hhi'_le ⟨?_, ?_⟩
      · simp only [Int.cast_add, add_div, div_self ivScale_pos.ne']
        linarith [hdiv_lo, hmul_lo]
      · simp only [Int.cast_add, add_div, div_self ivScale_pos.ne']
        linarith [hdiv_hi, hmul_hi]

private lemma memIv_sqIter :
    ∀ (k : ℕ) {lo hi : ℤ} {x : ℝ}, 0 ≤ lo → MemIv x ⟨lo, hi⟩ →
      MemIv (x ^ (2 ^ k)) (sqIter k lo hi)
  | 0, _, _, _, _, hx => by rw [sqIter_zero, pow_zero, pow_one]; exact hx
  | k + 1, lo, hi, x, hlo, hx => by
      have hx_sq : MemIv (x ^ 2) ⟨floorDiv (lo * lo) ivScale, ceilDiv (hi * hi) ivScale⟩ := by
        have h := memIv_mulNN hlo hlo hx hx
        rw [ivMulNN_def, ← sq] at h
        exact h
      have hlo' : 0 ≤ floorDiv (lo * lo) ivScale := by
        rw [floorDiv_def]
        exact Int.ediv_nonneg (mul_self_nonneg lo) ivScale_int_pos.le
      have hrec := memIv_sqIter k hlo' hx_sq
      rw [sqIter_succ, show x ^ (2 ^ (k + 1)) = (x ^ 2) ^ (2 ^ k) by rw [pow_succ', pow_mul]]
      exact hrec

private lemma memIv_ivExpPtAux {num den : ℤ} {k pow2 : ℕ} (hden : 0 < den)
    (hpow : pow2 = 2 ^ k) (hb : 8 * num.natAbs ≤ pow2 * den.natAbs) :
    MemIv (Real.exp ((num : ℝ) / den)) (ivExpPtAux num den k pow2) := by
  rw [ivExpPtAux_def]
  dsimp only
  set D : ℤ := Int.ofNat pow2 * den
  have hp_pos : 0 < pow2 := by rw [hpow]; exact pow_pos (by decide) k
  have hden_pos : 0 < D := mul_pos (Int.natCast_pos.mpr hp_pos) hden
  have hden_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hden_pos
  let y_r : ℝ := (num : ℝ) / (D : ℝ)
  have hy_abs : |y_r| ≤ 1 / 8 := by
    dsimp only [y_r]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hden_rpos.ne')]
    have hna : |(num : ℝ)| = (num.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hdn : (den.natAbs : ℤ) = den := Int.natAbs_of_nonneg hden.le
    have hda_z : |D| = ((pow2 * den.natAbs : ℕ) : ℤ) := by
      rw [abs_of_pos hden_pos]
      dsimp only [D]
      rw [Int.ofNat_eq_natCast, Int.natCast_mul, hdn]
    have hda : |(D : ℝ)| = ((pow2 * den.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_abs, hda_z, Int.cast_natCast]
    rw [hna, hda]
    have hb' : (8 * num.natAbs : ℝ) ≤ ((pow2 * den.natAbs : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at hb' ⊢; linarith
  have hy_iv : MemIv y_r (ivFromRat num D) := memIv_ivFromRat hden_pos
  have hexp_taylor :
      |Real.exp y_r - expHornerReal y_r 8 1| ≤ 3 / (ivScale : ℝ) := by
    have hsum : expHornerReal y_r 8 1 = ∑ m ∈ Finset.range 9, y_r ^ m / (m.factorial : ℝ) := by
      rw [expHornerReal_eq, Finset.sum_range_succ (n := 8)]; ring
    rw [hsum]
    have hbd := Real.exp_bound (le_trans hy_abs (by norm_num)) (n := 9) (by norm_num)
    refine hbd.trans ?_
    have h9 : |y_r| ^ 9 ≤ (1 / 8 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 9
    have hfac9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
    have hcoef : ((↑(9 : ℕ).succ : ℝ) / (↑(9 : ℕ).factorial * 9)) ≤ 10 / (362880 * 9) := by
      rw [hfac9]; norm_num
    calc
      |y_r| ^ 9 * (↑(9 : ℕ).succ / (↑(9 : ℕ).factorial * 9))
          ≤ (1 / 8 : ℝ) ^ 9 * (10 / (362880 * 9)) :=
            mul_le_mul h9 hcoef (by positivity) (by positivity)
      _ ≤ 3 / (ivScale : ℝ) := by rw [ivScale_def]; norm_num
  have hacc : MemIv (expHornerReal y_r 8 1)
      (if bleInt 0 num then expHornerPos (ivFromRat num D).lo
          (ivFromRat num D).hi 8 ivScale ivScale
        else expHornerNeg (ivFromRat num D).lo
          (ivFromRat num D).hi 8 ivScale ivScale) := by
    split_ifs with hnum
    · rw [bleInt_iff] at hnum
      have hyLo_nn : 0 ≤ (ivFromRat num D).lo := by
        rw [ivFromRat_def, floorDiv_def]
        dsimp only
        exact Int.ediv_nonneg (mul_nonneg hnum ivScale_int_pos.le) hden_pos.le
      exact memIv_expHornerPos hyLo_nn hy_iv 8 ivScale_int_pos.le zero_le_one
        ⟨by simp [div_self ivScale_pos.ne'], by simp [div_self ivScale_pos.ne']⟩
    · rw [bleInt_iff] at hnum
      push Not at hnum
      have hyLo_lb : -ivScale ≤ 4 * (ivFromRat num D).lo := by
        have hsub := div_sub_one_lt_floorDiv (a := num * ivScale) hden_pos
        have hy_lb : -(1 / 8 : ℝ) ≤ y_r := (abs_le.mp hy_abs).1
        dsimp only [y_r] at hy_lb
        have hlo_r : -(ivScale : ℝ) / 8 - 1 < ((ivFromRat num D).lo : ℝ) := by
          have h1 := (le_div_iff₀ hden_rpos).mp hy_lb
          have h2 : -(ivScale : ℝ) / 8 ≤ ((num * ivScale : ℤ) : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hden_rpos]
            push_cast; nlinarith [ivScale_pos]
          rw [ivFromRat_def]
          dsimp only
          linarith
        have hlo_r4 : -(ivScale : ℝ) ≤ 4 * ((ivFromRat num D).lo : ℝ) := by
          have : (4 : ℝ) ≤ (ivScale : ℝ) / 2 := by rw [ivScale_def]; norm_num
          linarith
        exact_mod_cast hlo_r4
      have hyHi_le0 : (ivFromRat num D).hi ≤ 0 := by
        rw [ivFromRat_def]
        dsimp only
        rw [ceilDiv_def, neg_nonpos]
        exact Int.ediv_nonneg (by nlinarith [ivScale_int_pos]) hden_pos.le
      exact memIv_expHornerNeg hyLo_lb hyHi_le0 hy_iv 8 ivScale_int_pos.le
        (by linarith [ivScale_int_pos])
        ⟨by simp [div_self ivScale_pos.ne'], by simp [div_self ivScale_pos.ne']⟩
  set acc := if bleInt 0 num then expHornerPos (ivFromRat num D).lo
      (ivFromRat num D).hi 8 ivScale ivScale
    else expHornerNeg (ivFromRat num D).lo
      (ivFromRat num D).hi 8 ivScale ivScale
  have hexp_mem : MemIv (Real.exp y_r) ⟨maxInt 0 (acc.lo - 3), acc.hi + 3⟩ := by
    rw [MemIv_def]
    dsimp only
    rw [maxInt_eq, Int.cast_max, Int.cast_zero]
    have hdiff := abs_le.mp hexp_taylor
    constructor
    · by_cases hm : (0 : ℤ) ≤ acc.lo - 3
      · have hm_r : (0 : ℝ) ≤ ((acc.lo - 3 : ℤ) : ℝ) := by exact_mod_cast hm
        rw [max_eq_right hm_r, Int.cast_sub, Int.cast_ofNat]
        have : ((acc.lo : ℝ) - 3) / ivScale = (acc.lo : ℝ) / ivScale - 3 / ivScale := by ring
        linarith [hacc.1, hdiff.1]
      · push Not at hm
        have hm_r : ((acc.lo - 3 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hm.le
        rw [max_eq_left hm_r, zero_div]
        exact (Real.exp_pos _).le
    · have : ((acc.hi + 3 : ℤ) : ℝ) / ivScale = (acc.hi : ℝ) / ivScale + 3 / ivScale := by
        push_cast; ring
      linarith [hacc.2, hdiff.2]
  have hsq := memIv_sqIter k (by rw [maxInt_eq]; exact le_max_left 0 _) hexp_mem
  have hpow_eq : Real.exp y_r ^ (2 ^ k) = Real.exp ((num : ℝ) / den) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y_r, D]
    rw [← hpow, Int.ofNat_eq_natCast]
    push_cast
    have hp_ne : (pow2 : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    field_simp [hp_ne, hden_ne]
  rwa [hpow_eq] at hsq

/-- Soundness of `ivExpPt`. -/
theorem memIv_ivExpPt {num den : ℤ} {q : Iv} (hq : ivExpPt num den = some q) :
    0 < den ∧ MemIv (Real.exp ((num : ℝ) / den)) q := by
  rw [ivExpPt_def] at hq
  dsimp only at hq
  split_ifs at hq with hden h0 h4 h8
  · cases hq
    have hden' : 0 < den := (bltInt_iff 0 den).mp hden
    exact ⟨hden', memIv_ivExpPtAux (k := 0) (pow2 := 1) hden' rfl
      (by rw [one_mul]; exact Nat.ble_eq.mp h0)⟩
  · cases hq
    have hden' : 0 < den := (bltInt_iff 0 den).mp hden
    exact ⟨hden', memIv_ivExpPtAux (k := 4) (pow2 := 16) hden' (by decide)
      (Nat.ble_eq.mp h4)⟩
  · cases hq
    have hden' : 0 < den := (bltInt_iff 0 den).mp hden
    exact ⟨hden', memIv_ivExpPtAux (k := 8) (pow2 := 256) hden' (by decide)
      (Nat.ble_eq.mp h8)⟩

/-- Soundness of `ivExpFast`. -/
theorem memIv_ivExpFast {x : ℝ} {a q : Iv} (hx : MemIv x a) (hq : ivExpFast a = some q) :
    MemIv (Real.exp x) q := by
  rw [ivExpFast_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · simp only [Bool.and_eq_true, bleInt_iff] at hcond
    rcases hcond with ⟨ha_le, h2d⟩
    cases he0 : ivExpPt a.lo ivScale with
    | none => simp [he0] at hq
    | some e0 =>
        simp only [he0, Option.some.injEq] at hq
        subst hq
        have he0_mem := (memIv_ivExpPt he0).2
        have he0_pos : 0 < Real.exp ((a.lo : ℝ) / ivScale) := Real.exp_pos _
        set δ := x - (a.lo : ℝ) / ivScale
        have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hx.1
        have hδ_le : δ ≤ ((a.hi - a.lo : ℤ) : ℝ) / ivScale := by
          have : ((a.hi - a.lo : ℤ) : ℝ) / ivScale =
              (a.hi : ℝ) / ivScale - (a.lo : ℝ) / ivScale := by push_cast; ring
          linarith [hx.2]
        have hδ_half : δ ≤ 1 / 2 := by
          have : 2 * ((a.hi - a.lo : ℤ) : ℝ) ≤ (ivScale : ℝ) := by exact_mod_cast h2d
          have : ((a.hi - a.lo : ℤ) : ℝ) / ivScale ≤ 1 / 2 := by
            rw [div_le_iff₀ ivScale_pos]; linarith
          linarith
        have hexp_δ : Real.exp δ ≤ 1 + 2 * δ := by
          have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
          have h1_pos : 0 < 1 - δ := by linarith
          have hexp_inv : Real.exp δ = (Real.exp (-δ))⁻¹ := by rw [Real.exp_neg, inv_inv]
          rw [hexp_inv]
          refine (inv_anti₀ h1_pos h1).trans ?_
          rw [inv_le_iff_one_le_mul₀' h1_pos]
          nlinarith [sq_nonneg δ]
        have hx_split : Real.exp x = Real.exp ((a.lo : ℝ) / ivScale) * Real.exp δ := by
          rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
        constructor
        · rw [hx_split]
          exact he0_mem.1.trans (le_mul_of_one_le_right he0_pos.le (Real.one_le_exp hδ_nn))
        · rw [hx_split]
          have hexp_mul : Real.exp ((a.lo : ℝ) / ivScale) * Real.exp δ ≤
              ((e0.hi : ℝ) / ivScale) * (1 + 2 * (((a.hi - a.lo : ℤ) : ℝ) / ivScale)) :=
            mul_le_mul he0_mem.2 (hexp_δ.trans (by linarith)) (Real.exp_pos _).le
              (he0_pos.le.trans he0_mem.2)
          have hceil := div_le_div_of_nonneg_right
            (div_le_ceilDiv (a := e0.hi * (ivScale + 2 * (a.hi - a.lo))) ivScale_int_pos)
            ivScale_pos.le
          have heq : ((e0.hi * (ivScale + 2 * (a.hi - a.lo)) : ℤ) : ℝ) / ivScale / ivScale =
              ((e0.hi : ℝ) / ivScale) * (1 + 2 * (((a.hi - a.lo : ℤ) : ℝ) / ivScale)) := by
            push_cast; field_simp [ivScale_pos.ne']
          rw [heq] at hceil
          exact hexp_mul.trans hceil

/-- Real Horner evaluator matching `logHornerLoop`. -/
@[expose] noncomputable def logHornerReal (t2 : ℝ) : ℕ → ℝ → ℝ
  | 0, acc => acc
  | j + 1, acc => logHornerReal t2 j ((1 / (2 * (j : ℝ) + 1)) + t2 * acc)

private lemma logHornerReal_eq (t2 : ℝ) :
    ∀ (j : ℕ) (acc : ℝ),
      logHornerReal t2 j acc =
        (∑ i ∈ Finset.range j, t2 ^ i / (2 * (i : ℝ) + 1)) + t2 ^ j * acc
  | 0, acc => by simp [logHornerReal]
  | j + 1, acc => by
      rw [logHornerReal, logHornerReal_eq t2 j, Finset.sum_range_succ]
      ring

private lemma memIv_ivRecipOdd (j : ℕ) (hj : j < 9) :
    MemIv (1 / (2 * (j : ℝ) + 1)) ⟨(ivRecipOdd j).1, (ivRecipOdd j).2⟩ := by
  have h : j ∈ Finset.range 9 := Finset.mem_range.mpr hj
  fin_cases h <;> rw [ivRecipOdd_def, MemIv_def, ivScale_def] <;> norm_num

private lemma memIv_logHornerLoop {t2Lo t2Hi : ℤ} {t2 : ℝ} (ht2_nn : 0 ≤ t2Lo)
    (ht2 : MemIv t2 ⟨t2Lo, t2Hi⟩) :
    ∀ (j : ℕ) (_hj : j ≤ 9) {lo hi : ℤ} {acc : ℝ}, 0 ≤ lo → 0 ≤ acc → MemIv acc ⟨lo, hi⟩ →
      MemIv (logHornerReal t2 j acc) (logHornerLoop t2Lo t2Hi j lo hi)
  | 0, _, _, _, _, _, _, hacc => by rw [logHornerLoop_zero]; exact hacc
  | j + 1, hj, lo, hi, acc, hlo, hacc_nn, hacc => by
      dsimp only [logHornerReal]
      rw [logHornerLoop_succ]
      dsimp only
      have hj9 : j < 9 := hj
      have hr := memIv_ivRecipOdd j hj9
      have hmul := memIv_mulNN ht2_nn hlo ht2 hacc
      have hadd := memIv_add hr hmul
      have hlo' : 0 ≤ (ivRecipOdd j).1 + floorDiv (t2Lo * lo) ivScale := by
        have hfl : 0 ≤ floorDiv (t2Lo * lo) ivScale := by
          rw [floorDiv_def]
          exact Int.ediv_nonneg (mul_nonneg ht2_nn hlo) ivScale_int_pos.le
        have hrec_nn : 0 ≤ (ivRecipOdd j).1 := by
          have hm : j ∈ Finset.range 9 := Finset.mem_range.mpr hj9
          fin_cases hm <;> rw [ivRecipOdd_def] <;> norm_num
        linarith
      have hacc' : 0 ≤ 1 / (2 * (j : ℝ) + 1) + t2 * acc :=
        add_nonneg (by positivity) (mul_nonneg (nonneg_of_memIv ht2_nn ht2) hacc_nn)
      exact memIv_logHornerLoop ht2_nn ht2 j (Nat.le_of_lt hj9) hlo' hacc' hadd

private lemma log_one_add_div_one_sub_bound {t : ℝ} (ht : |t| ≤ 1 / 5) :
    |Real.log ((1 + t) / (1 - t)) - 2 * ∑ j ∈ Finset.range 10, t ^ (2 * j + 1) / (2 * j + 1)| ≤
      1 / (ivScale : ℝ) := by
  let f : ℝ → ℝ := fun s ↦
    Real.log ((1 + s) / (1 - s)) - 2 * ∑ j ∈ Finset.range 10, s ^ (2 * j + 1) / (2 * j + 1)
  let f' : ℝ → ℝ := fun s ↦ 2 * s ^ 20 / (1 - s ^ 2)
  have hf_deriv : ∀ s ∈ Set.Icc (-(1 / 5 : ℝ)) (1 / 5), HasDerivAt f (f' s) s := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have hs2 : 0 < 1 - s := by linarith [hs.2]
    have hlog1 : HasDerivAt (fun r ↦ Real.log (1 + r)) (1 / (1 + s)) s :=
      (((hasDerivAt_id s).const_add 1).log hs1.ne').congr_deriv (by simp)
    have hlog2 : HasDerivAt (fun r ↦ Real.log (1 - r)) (-(1 / (1 - s))) s :=
      (((hasDerivAt_id s).const_sub 1).log hs2.ne').congr_deriv (by simp [neg_div])
    have hlog : HasDerivAt (fun r ↦ Real.log ((1 + r) / (1 - r)))
        (1 / (1 + s) + 1 / (1 - s)) s := by
      refine (hlog1.sub hlog2).congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
      filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : -1 < s) (by linarith [hs.2] : s < 1)]
        with r hr
      exact Real.log_div (by linarith [hr.1]) (by linarith [hr.2])
    have hsum : HasDerivAt
        (fun r ↦ 2 * ∑ j ∈ Finset.range 10, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (2 * ∑ j ∈ Finset.range 10, s ^ (2 * j)) s := by
      have hterm : ∀ j ∈ Finset.range 10, HasDerivAt
          (fun r : ℝ ↦ r ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) (s ^ (2 * j)) s := by
        intro j _
        have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        simpa [Nat.cast_add, Nat.cast_mul] using
          (((hasDerivAt_pow (2 * j + 1) s).div_const (2 * (j : ℝ) + 1)).congr_deriv (by
            push_cast; field_simp [hpos]))
      exact (HasDerivAt.fun_sum hterm).const_mul 2
    refine (hlog.sub hsum).congr_deriv ?_
    have hgeom : (∑ j ∈ Finset.range 10, s ^ (2 * j)) * (1 - s ^ 2) = 1 - s ^ 20 := by
      have h := geom_sum_mul (s ^ 2) 10
      simp only [← pow_mul] at h
      norm_num at h
      linarith
    have hs2_ne : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hpow2 : (∑ j ∈ Finset.range 10, s ^ (2 * j)) = (1 - s ^ 20) / (1 - s ^ 2) :=
      (eq_div_iff hs2_ne).mpr hgeom
    dsimp only [f']
    rw [hpow2]
    field_simp [hs1.ne', hs2.ne', hs2_ne]
    ring
  have hf0 : f 0 = 0 := by simp [f]
  change |f t| ≤ 1 / (ivScale : ℝ)
  have hf'_le : ∀ c : ℝ, |c| ≤ 1 / 5 → |f' c| ≤ (2 * (1 / 5 : ℝ) ^ 20) / (24 / 25) := by
    intro c hc_abs
    dsimp only [f']
    have hc2 : c ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
    have hden : (24 / 25 : ℝ) ≤ 1 - c ^ 2 := by norm_num at hc2 ⊢; linarith
    have hnum : 2 * c ^ 20 ≤ 2 * (1 / 5 : ℝ) ^ 20 := by
      rw [show c ^ 20 = (c ^ 2) ^ 10 by ring,
        show (1 / 5 : ℝ) ^ 20 = ((1 / 5 : ℝ) ^ 2) ^ 10 by ring]
      gcongr
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
    exact div_le_div₀ (by positivity) hnum (by norm_num) hden
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_neg
      (fun r hr ↦ (hf_deriv r ⟨by linarith [hr.1, (abs_le.mp ht).1],
        by linarith [hr.2]⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ hf_deriv r ⟨by linarith [hr.1, (abs_le.mp ht).1],
        by linarith [hr.2]⟩)
    have hft : f t = t * f' c := by
      have ht_ne : (0 : ℝ) - t ≠ 0 := by linarith
      rw [hf0, zero_sub] at hslope
      have := congrArg (· * (0 - t)) hslope
      rw [div_mul_cancel₀ _ ht_ne] at this
      linarith
    have hc_abs : |c| ≤ 1 / 5 :=
      abs_le.mpr ⟨by linarith [hc.1, (abs_le.mp ht).1], by linarith [hc.2]⟩
    have hf'_bd := hf'_le c hc_abs
    rw [hft, abs_mul, abs_of_neg ht_neg]
    calc
      -t * |f' c| ≤ (1 / 5) * ((2 * (1 / 5 : ℝ) ^ 20) / (24 / 25)) := by
            have : -t ≤ 1 / 5 := by linarith [(abs_le.mp ht).1]
            gcongr
      _ ≤ 1 / (ivScale : ℝ) := by rw [ivScale_def]; norm_num
  · rw [hf0, abs_zero]; positivity [ivScale_pos]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_pos
      (fun r hr ↦ (hf_deriv r ⟨by linarith [hr.1],
        by linarith [hr.2, (abs_le.mp ht).2]⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ hf_deriv r ⟨by linarith [hr.1],
        by linarith [hr.2, (abs_le.mp ht).2]⟩)
    have hft : f t = t * f' c := by
      have ht_ne : t - 0 ≠ 0 := by linarith
      rw [hf0, sub_zero] at hslope
      have := congrArg (· * (t - 0)) hslope
      rw [div_mul_cancel₀ _ ht_ne] at this
      linarith
    have hc_abs : |c| ≤ 1 / 5 :=
      abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2, (abs_le.mp ht).2]⟩
    have hf'_bd := hf'_le c hc_abs
    rw [hft, abs_mul, abs_of_pos ht_pos]
    calc
      t * |f' c| ≤ (1 / 5) * ((2 * (1 / 5 : ℝ) ^ 20) / (24 / 25)) := by
            have : t ≤ 1 / 5 := (abs_le.mp ht).2
            gcongr
      _ ≤ 1 / (ivScale : ℝ) := by rw [ivScale_def]; norm_num

/-- Soundness of `ivLogAux`. -/
theorem memIv_ivLogAux {num den : ℤ} {q : Iv} (hq : ivLogAux num den = some q) :
    0 < den ∧ |(num : ℝ) / den| ≤ 1 / 5 ∧
      MemIv (Real.log ((1 + (num : ℝ) / den) / (1 - (num : ℝ) / den))) q := by
  rw [ivLogAux_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · cases hq
    simp only [Bool.and_eq_true, bltInt_iff, Nat.ble_eq] at hcond
    rcases hcond with ⟨hden, h5⟩
    let t_r : ℝ := (num : ℝ) / den
    have ht_abs : |t_r| ≤ 1 / 5 := by
      dsimp only [t_r]
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (by exact_mod_cast hden.ne'))]
      have hna : |(num : ℝ)| = (num.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hda : |(den : ℝ)| = (den.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hna, hda]
      have h5' : (5 * num.natAbs : ℝ) ≤ (den.natAbs : ℝ) := by exact_mod_cast h5
      linarith
    have ht_iv := memIv_ivFromRat (den := den) hden (num := num)
    have ht2_iv := memIv_sq ht_iv
    have ht2_lo_nn : 0 ≤ (ivSq (ivFromRat num den)).lo := by
      rw [ivSq_def]
      split_ifs with h1 h2
      · rw [floorDiv_def]; exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
      · rw [floorDiv_def]; exact Int.ediv_nonneg (mul_self_nonneg _) ivScale_int_pos.le
      · exact le_rfl
    have hacc9 : MemIv (1 / (19 : ℝ)) ⟨5263157894736, 5263157894737⟩ := by
      rw [MemIv_def, ivScale_def]
      norm_num
    have hacc := memIv_logHornerLoop ht2_lo_nn ht2_iv 9 le_rfl (by norm_num) (by norm_num) hacc9
    have hacc_eq : logHornerReal (t_r ^ 2) 9 (1 / 19) =
        ∑ j ∈ Finset.range 10, (t_r ^ 2) ^ j / (2 * (j : ℝ) + 1) := by
      rw [logHornerReal_eq, Finset.sum_range_succ (n := 9)]
      norm_num [div_eq_mul_inv]
    rw [hacc_eq] at hacc
    set accIv := logHornerLoop (ivSq (ivFromRat num den)).lo (ivSq (ivFromRat num den)).hi
      9 5263157894736 5263157894737
    set valIv := ivMul (ivFromRat num den) accIv
    have hmul : MemIv (t_r * ∑ j ∈ Finset.range 10, (t_r ^ 2) ^ j / (2 * (j : ℝ) + 1)) valIv :=
      memIv_mul ht_iv hacc
    have hmul_eq : t_r * (∑ j ∈ Finset.range 10, (t_r ^ 2) ^ j / (2 * (j : ℝ) + 1)) =
        ∑ j ∈ Finset.range 10, t_r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, pow_add, pow_one]; ring
    rw [hmul_eq] at hmul
    rw [MemIv_def] at hmul
    have hdiff := abs_le.mp (log_one_add_div_one_sub_bound ht_abs)
    refine ⟨hden, ht_abs, ?_, ?_⟩
    · dsimp only
      have : ((2 * valIv.lo - 1 : ℤ) : ℝ) / ivScale =
          2 * ((valIv.lo : ℝ) / ivScale) - 1 / ivScale := by
        push_cast; ring
      linarith [hmul.1, hdiff.1]
    · dsimp only
      have : ((2 * valIv.hi + 1 : ℤ) : ℝ) / ivScale =
          2 * ((valIv.hi : ℝ) / ivScale) + 1 / ivScale := by
        push_cast; ring
      linarith [hmul.2, hdiff.2]

/-- Soundness of `ivLog2Val`. -/
theorem memIv_ivLog2Val : MemIv (Real.log 2) ivLog2Val := by
  have hchk := ivLog2Check_eq_true
  rw [ivLog2Check_def] at hchk
  cases hl1 : ivLogAux 1 5 with
  | none => simp [hl1] at hchk
  | some l1 =>
      cases hl2 : ivLogAux 1 7 with
      | none => simp [hl1, hl2] at hchk
      | some l2 =>
          simp only [hl1, hl2, decide_eq_true_eq] at hchk
          have hm1 : MemIv (Real.log ((1 + (1 : ℝ) / 5) / (1 - (1 : ℝ) / 5))) l1 :=
            by simpa using (memIv_ivLogAux hl1).2.2
          have hm2 : MemIv (Real.log ((1 + (1 : ℝ) / 7) / (1 - (1 : ℝ) / 7))) l2 :=
            by simpa using (memIv_ivLogAux hl2).2.2
          have hlog_eq : Real.log ((1 + (1 : ℝ) / 5) / (1 - (1 : ℝ) / 5)) +
              Real.log ((1 + (1 : ℝ) / 7) / (1 - (1 : ℝ) / 7)) = Real.log 2 := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]
            congr 1; norm_num
          rw [← hchk, ← hlog_eq]
          exact memIv_add hm1 hm2

private lemma normRat2Loop_spec :
    ∀ (n : ℕ) (k num den : ℤ), 0 < num → 0 < den →
      let (k', rNum, rDen) := normRat2Loop n k num den
      0 < rNum ∧ 0 < rDen ∧
        (2 : ℝ) ^ k' * ((rNum : ℝ) / rDen) = (2 : ℝ) ^ k * ((num : ℝ) / den)
  | 0, k, num, den, hn, hd => by rw [normRat2Loop_zero]; exact ⟨hn, hd, rfl⟩
  | n + 1, k, num, den, hn, hd => by
      rw [normRat2Loop_succ]
      dsimp only
      split_ifs with h1 h2
      · have hrec := normRat2Loop_spec n (k - 1) (2 * num) den (by linarith) hd
        rcases hrec with ⟨hrn, hrd, heq⟩
        refine ⟨hrn, hrd, ?_⟩
        rw [heq, show k - 1 = k + (-1 : ℤ) by ring, zpow_add₀ (by norm_num), zpow_neg_one]
        push_cast; ring
      · have hrec := normRat2Loop_spec n (k + 1) num (2 * den) hn (by linarith)
        rcases hrec with ⟨hrn, hrd, heq⟩
        refine ⟨hrn, hrd, ?_⟩
        rw [heq, zpow_add₀ (by norm_num), zpow_one]
        push_cast; ring
      · exact ⟨hn, hd, rfl⟩

/-- Soundness of `ivLogRat`. -/
theorem memIv_ivLogRat {num den : ℤ} {q : Iv} (hq : ivLogRat num den = some q) :
    0 < num ∧ 0 < den ∧ MemIv (Real.log ((num : ℝ) / den)) q := by
  rw [ivLogRat_def] at hq
  dsimp only at hq
  by_cases hpos : (bltInt 0 num && bltInt 0 den) = true
  · simp only [hpos, ↓reduceIte] at hq
    simp only [Bool.and_eq_true, bltInt_iff] at hpos
    rcases hpos with ⟨hnum, hden⟩
    have hloop := normRat2Loop_spec 25 0 num den hnum hden
    cases hnr : normRat2Loop 25 0 num den with
    | mk k pair =>
        rcases pair with ⟨rNum, rDen⟩
        rw [hnr] at hloop hq
        dsimp only at hq hloop
        rcases hloop with ⟨hrn, hrd, heq⟩
        rw [zpow_zero, one_mul] at heq
        by_cases hrange :
            (bleInt (2 * rDen) (3 * rNum) && bleInt (3 * rNum) (4 * rDen)) = true
        · simp only [hrange, ↓reduceIte] at hq
          cases hl : ivLogAux (rNum - rDen) (rNum + rDen) with
          | none => simp [hl] at hq
          | some lr =>
              simp only [hl] at hq
              have hlr := (memIv_ivLogAux hl).2.2
              have ht_eq : (1 + ((rNum - rDen : ℤ) : ℝ) / (rNum + rDen : ℤ)) /
                  (1 - ((rNum - rDen : ℤ) : ℝ) / (rNum + rDen : ℤ)) = (rNum : ℝ) / rDen := by
                have hsum : (rNum : ℝ) + rDen ≠ 0 := by
                  exact_mod_cast (by linarith : rNum + rDen ≠ 0)
                have hr_ne : (rDen : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
                push_cast; field_simp [hsum, hr_ne]; ring
              rw [ht_eq] at hlr
              have hl2 := memIv_ivLog2Val
              have hlog_eq : (k : ℝ) * Real.log 2 + Real.log ((rNum : ℝ) / rDen) =
                  Real.log ((num : ℝ) / den) := by
                rw [← Real.log_zpow (2 : ℝ) k,
                  ← Real.log_mul (zpow_pos (by norm_num) k).ne'
                    (div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)).ne', heq]
              refine ⟨hnum, hden, ?_⟩
              rw [← hlog_eq]
              by_cases hk : 0 ≤ k
              · have hkb : bleInt 0 k = true := (bleInt_iff 0 k).mpr hk
                simp only [hkb, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk
                have hklog :
                    MemIv ((k : ℝ) * Real.log 2) ⟨k * ivLog2Val.lo, k * ivLog2Val.hi⟩ := by
                  rw [MemIv_def]
                  rw [MemIv_def] at hl2
                  constructor
                  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl2.1 hk_r
                  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl2.2 hk_r
                exact memIv_add hklog hlr
              · have hkb : ¬ (bleInt 0 k = true) := fun ht ↦ hk ((bleInt_iff 0 k).mp ht)
                simp only [hkb, Option.some.injEq] at hq
                subst hq
                have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
                have hklog :
                    MemIv ((k : ℝ) * Real.log 2) ⟨k * ivLog2Val.hi, k * ivLog2Val.lo⟩ := by
                  rw [MemIv_def]
                  rw [MemIv_def] at hl2
                  constructor
                  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hl2.2 hk_r
                  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hl2.1 hk_r
                exact memIv_add hklog hlr
        · simp [hrange] at hq
  · simp [hpos] at hq

/-- Helper extracting positivity and ordering from `ivDivPos`. -/
theorem ivDivPos_pos {a b q : Iv} (hq : ivDivPos a b = some q) : 0 < b.lo ∧ b.lo ≤ b.hi := by
  rw [ivDivPos_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · simp only [Bool.and_eq_true, bltInt_iff, bleInt_iff] at hcond
    exact hcond

/-- Nonnegativity of `ivDivPos` lower endpoint when numerator is nonnegative. -/
theorem ivDivPos_nonneg_lo {a b q : Iv} (ha : 0 ≤ a.lo) (hq : ivDivPos a b = some q) :
    0 ≤ q.lo := by
  have hb := ivDivPos_pos hq
  rw [ivDivPos_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · cases hq
    rw [minInt_eq, floorDiv_def]
    exact le_min (Int.ediv_nonneg (mul_nonneg ha ivScale_int_pos.le) hb.1.le)
      (Int.ediv_nonneg (mul_nonneg ha ivScale_int_pos.le) (hb.1.le.trans hb.2))

/-- Nonnegativity of `ivMulNN` lower endpoint. -/
theorem ivMulNN_nonneg_lo {a b : Iv} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    0 ≤ (ivMulNN a b).lo := by
  rw [ivMulNN_def, floorDiv_def]
  exact Int.ediv_nonneg (mul_nonneg ha hb) ivScale_int_pos.le

/-- Nonnegativity of `ivMulC` lower endpoint. -/
theorem ivMulC_nonneg_lo {c : ℤ} (hc : 0 ≤ c) {a : Iv} (ha : 0 ≤ a.lo) :
    0 ≤ (ivMulC c a).lo := by
  rw [ivMulC_def, floorDiv_def]
  exact Int.ediv_nonneg (mul_nonneg hc ha) ivScale_int_pos.le

private theorem sqIter_nonneg_lo :
    ∀ (k : ℕ) {lo hi : ℤ}, 0 ≤ lo → 0 ≤ (sqIter k lo hi).lo
  | 0, _, _, hlo => by rw [sqIter_zero]; exact hlo
  | k + 1, lo, _hi, _hlo => by
      rw [sqIter_succ, floorDiv_def]
      exact sqIter_nonneg_lo k (Int.ediv_nonneg (mul_self_nonneg lo) ivScale_int_pos.le)

/-- Nonnegativity of `ivExpPt` lower endpoint. -/
theorem ivExpPt_nonneg_lo {num den : ℤ} {q : Iv} (hq : ivExpPt num den = some q) :
    0 ≤ q.lo := by
  rw [ivExpPt_def] at hq
  dsimp only at hq
  split_ifs at hq with hden h0 h4 h8 <;> cases hq <;>
    exact sqIter_nonneg_lo _ (by rw [maxInt_eq]; exact le_max_left 0 _)

/-- Nonnegativity of `ivExpFast` lower endpoint. -/
theorem ivExpFast_nonneg_lo {a q : Iv} (hq : ivExpFast a = some q) : 0 ≤ q.lo := by
  rw [ivExpFast_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · cases he0 : ivExpPt a.lo ivScale with
    | none => simp [he0] at hq
    | some e0 =>
        simp only [he0, Option.some.injEq] at hq
        rw [← hq]
        dsimp only
        exact ivExpPt_nonneg_lo he0

end ExpLogIntervalSoundness

end Papers.arxiv_1801_03055
