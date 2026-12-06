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

public import Papers.arxiv_1801_03055.FisherNumericCore
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of `10^14`-Scaled Fixed-Point Interval Arithmetic

Proves soundness of the pure `Init` interval operations (`ivFromRat`, `ivAdd`, `ivSub`, `ivNeg`,
`ivUnion`, `ivInter`, `ivMulNN`, `ivMulC`, `ivMul`, `ivDivPos`, `ivSq`, `ivMaxAbs`) with respect
to real interval enclosure `MemIv x a : Prop`.
-/

public section

namespace Papers.arxiv_1801_03055

section FixedPointIntervalSoundness

/-- Real enclosure predicate: `x ∈ [a.lo / 10^14, a.hi / 10^14]`. -/
@[expose] def MemIv (x : ℝ) (a : Iv) : Prop :=
  (a.lo : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ) / (ivScale : ℝ)

/-- Unfolding equation for `MemIv`. -/
theorem MemIv_def (x : ℝ) (a : Iv) :
    MemIv x a = ((a.lo : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ) / (ivScale : ℝ)) := rfl

/-- Real positivity of `ivScale`. -/
lemma ivScale_pos : (0 : ℝ) < (ivScale : ℝ) := by rw [ivScale_def]; norm_num

/-- Integer positivity of `ivScale`. -/
lemma ivScale_int_pos : (0 : ℤ) < ivScale := by rw [ivScale_def]; norm_num

/-- Correctness of `bleInt`. -/
theorem bleInt_iff (a b : ℤ) : bleInt a b = true ↔ a ≤ b := by
  rw [bleInt_def]
  cases h : b - a with
  | ofNat n =>
      have hsub : (b - a : ℤ) = (n : ℤ) := h
      constructor
      · intro _; linarith [Int.natCast_nonneg n]
      · intro _; rfl
  | negSucc n =>
      have hsub : (b - a : ℤ) = -(n + 1 : ℤ) := h
      constructor
      · intro hf; exact absurd hf Bool.false_ne_true
      · intro hab; exfalso; linarith [Int.natCast_nonneg n]

/-- Correctness of `bltInt`. -/
theorem bltInt_iff (a b : ℤ) : bltInt a b = true ↔ a < b := by
  rw [bltInt_def, bleInt_iff]
  omega

/-- `minInt` equals `min`. -/
theorem minInt_eq (a b : ℤ) : minInt a b = min a b := by
  rw [minInt_def]
  by_cases h : a ≤ b
  · have hb : bleInt a b = true := (bleInt_iff a b).mpr h
    simp [hb, min_eq_left h]
  · have hb : bleInt a b = false := Bool.eq_false_iff.mpr fun ht ↦ h ((bleInt_iff a b).mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

/-- `maxInt` equals `max`. -/
theorem maxInt_eq (a b : ℤ) : maxInt a b = max a b := by
  rw [maxInt_def]
  by_cases h : a ≤ b
  · have hb : bleInt a b = true := (bleInt_iff a b).mpr h
    simp [hb, max_eq_right h]
  · have hb : bleInt a b = false := Bool.eq_false_iff.mpr fun ht ↦ h ((bleInt_iff a b).mp ht)
    simp [hb, max_eq_left (le_of_not_ge h)]

/-- Floor division lower-bound inequality in `ℝ`. -/
theorem floorDiv_le_div {a b : ℤ} (hb : 0 < b) : (floorDiv a b : ℝ) ≤ (a : ℝ) / b := by
  rw [floorDiv_def, le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- Strict one-ULP lower bound on `floorDiv`. -/
theorem div_sub_one_lt_floorDiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b - 1 < (floorDiv a b : ℝ) := by
  rw [floorDiv_def, sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hb)]
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_lt_of_pos a hb
  have hlt : a < (a / b + 1) * b := by linarith
  exact_mod_cast hlt

/-- Ceiling division upper-bound inequality in `ℝ`. -/
theorem div_le_ceilDiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  rw [ceilDiv_def, div_le_iff₀ (by exact_mod_cast hb)]
  have h := Int.ediv_mul_le (-a) hb.ne'
  have hle : a ≤ (-((-a) / b)) * b := by linarith
  exact_mod_cast hle

/-- Nonnegativity from `MemIv`. -/
theorem nonneg_of_memIv {x : ℝ} {a : Iv} (ha : 0 ≤ a.lo) (hx : MemIv x a) : 0 ≤ x :=
  le_trans (div_nonneg (by exact_mod_cast ha) ivScale_pos.le) hx.1

/-- Positivity from `MemIv`. -/
theorem pos_of_memIv {x : ℝ} {a : Iv} (ha : 0 < a.lo) (hx : MemIv x a) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast ha) ivScale_pos) hx.1

/-- Soundness of `ivFromRat`. -/
theorem memIv_ivFromRat {num den : ℤ} (hden : 0 < den) :
    MemIv ((num : ℝ) / den) (ivFromRat num den) := by
  have hlo := floorDiv_le_div (a := num * ivScale) hden
  have hhi := div_le_ceilDiv (a := num * ivScale) hden
  constructor
  · rw [ivFromRat_def, div_le_div_iff₀ ivScale_pos (by exact_mod_cast hden)]
    calc
      (floorDiv (num * ivScale) den : ℝ) * den
          ≤ ((num * ivScale : ℤ) : ℝ) / den * den := by gcongr
      _ = (num : ℝ) * (ivScale : ℝ) := by
            push_cast; field_simp [show (den : ℝ) ≠ 0 by exact_mod_cast hden.ne']
  · rw [ivFromRat_def, div_le_div_iff₀ (by exact_mod_cast hden) ivScale_pos]
    calc
      (num : ℝ) * (ivScale : ℝ)
          = ((num * ivScale : ℤ) : ℝ) / den * den := by
            push_cast; field_simp [show (den : ℝ) ≠ 0 by exact_mod_cast hden.ne']
      _ ≤ (ceilDiv (num * ivScale) den : ℝ) * den := by gcongr

/-- Soundness of `ivAdd`. -/
theorem memIv_add {x y : ℝ} {a b : Iv} (hx : MemIv x a) (hy : MemIv y b) :
    MemIv (x + y) (ivAdd a b) := by
  constructor <;> simp only [ivAdd_def, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Soundness of `ivSub`. -/
theorem memIv_sub {x y : ℝ} {a b : Iv} (hx : MemIv x a) (hy : MemIv y b) :
    MemIv (x - y) (ivSub a b) := by
  constructor <;> simp only [ivSub_def, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Soundness of `ivNeg`. -/
theorem memIv_neg {x : ℝ} {a : Iv} (hx : MemIv x a) : MemIv (-x) (ivNeg a) := by
  constructor <;> simp only [ivNeg_def, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

/-- Left inclusion for `ivUnion`. -/
theorem memIv_union_left {x : ℝ} {a b : Iv} (hx : MemIv x a) : MemIv x (ivUnion a b) := by
  rw [ivUnion_def]
  dsimp [MemIv]
  rw [minInt_eq, maxInt_eq]
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left a.lo b.lo)
      ivScale_pos.le) hx.1
  · exact le_trans hx.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left a.hi b.hi)
      ivScale_pos.le)

/-- Right inclusion for `ivUnion`. -/
theorem memIv_union_right {x : ℝ} {a b : Iv} (hx : MemIv x b) : MemIv x (ivUnion a b) := by
  rw [ivUnion_def]
  dsimp [MemIv]
  rw [minInt_eq, maxInt_eq]
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right a.lo b.lo)
      ivScale_pos.le) hx.1
  · exact le_trans hx.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right a.hi b.hi)
      ivScale_pos.le)

/-- Soundness of `ivInter`. -/
theorem memIv_inter {x : ℝ} {a b c : Iv} (hx : MemIv x a) (hy : MemIv x b)
    (hc : ivInter a b = some c) : MemIv x c := by
  rw [ivInter_def] at hc
  dsimp only at hc
  split_ifs at hc with h
  · cases hc
    dsimp [MemIv]
    rw [maxInt_eq, minInt_eq]
    constructor
    · by_cases h1 : a.lo ≤ b.lo
      · rw [max_eq_right h1]; exact hy.1
      · rw [max_eq_left (le_of_not_ge h1)]; exact hx.1
    · by_cases h1 : a.hi ≤ b.hi
      · rw [min_eq_left h1]; exact hx.2
      · rw [min_eq_right (le_of_not_ge h1)]; exact hy.2

/-- Soundness of `ivMulNN`. -/
theorem memIv_mulNN {x y : ℝ} {a b : Iv} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo)
    (hx : MemIv x a) (hy : MemIv y b) : MemIv (x * y) (ivMulNN a b) := by
  have ha0 : (0 : ℝ) ≤ (a.lo : ℝ) / ivScale := div_nonneg (by exact_mod_cast ha) ivScale_pos.le
  have hb0 : (0 : ℝ) ≤ (b.lo : ℝ) / ivScale := div_nonneg (by exact_mod_cast hb) ivScale_pos.le
  have hS : (ivScale : ℝ) ≠ 0 := ivScale_pos.ne'
  constructor
  · have h1 := floorDiv_le_div (a := a.lo * b.lo) ivScale_int_pos
    have h2 : (a.lo : ℝ) / ivScale * ((b.lo : ℝ) / ivScale) ≤ x * y :=
      mul_le_mul hx.1 hy.1 hb0 (ha0.trans hx.1)
    have h3 : ((floorDiv (a.lo * b.lo) ivScale : ℤ) : ℝ) / ivScale ≤
        ((a.lo * b.lo : ℤ) : ℝ) / ivScale / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((a.lo * b.lo : ℤ) : ℝ) / ivScale / ivScale =
        (a.lo : ℝ) / ivScale * ((b.lo : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    exact h3.trans h2
  · have h1 := div_le_ceilDiv (a := a.hi * b.hi) ivScale_int_pos
    have h2 : x * y ≤ (a.hi : ℝ) / ivScale * ((b.hi : ℝ) / ivScale) :=
      mul_le_mul hx.2 hy.2 (hb0.trans hy.1) (ha0.trans hx.1 |>.trans hx.2)
    have h3 : ((a.hi * b.hi : ℤ) : ℝ) / ivScale / ivScale ≤
        ((ceilDiv (a.hi * b.hi) ivScale : ℤ) : ℝ) / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((a.hi * b.hi : ℤ) : ℝ) / ivScale / ivScale =
        (a.hi : ℝ) / ivScale * ((b.hi : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    exact h2.trans h3

/-- Soundness of `ivMulC` for `0 ≤ c`. -/
theorem memIv_mulC {c : ℤ} (hc : 0 ≤ c) {x : ℝ} {a : Iv} (hx : MemIv x a) :
    MemIv (((c : ℝ) / ivScale) * x) (ivMulC c a) := by
  have hc0 : (0 : ℝ) ≤ (c : ℝ) / ivScale := div_nonneg (by exact_mod_cast hc) ivScale_pos.le
  have hS : (ivScale : ℝ) ≠ 0 := ivScale_pos.ne'
  constructor
  · have h1 := floorDiv_le_div (a := c * a.lo) ivScale_int_pos
    have h3 : (floorDiv (c * a.lo) ivScale : ℝ) / ivScale ≤
        ((c * a.lo : ℤ) : ℝ) / ivScale / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((c * a.lo : ℤ) : ℝ) / ivScale / ivScale =
        ((c : ℝ) / ivScale) * ((a.lo : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hx.1 hc0)
  · have h1 := div_le_ceilDiv (a := c * a.hi) ivScale_int_pos
    have h3 : ((c * a.hi : ℤ) : ℝ) / ivScale / ivScale ≤
        (ceilDiv (c * a.hi) ivScale : ℝ) / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((c * a.hi : ℤ) : ℝ) / ivScale / ivScale =
        ((c : ℝ) / ivScale) * ((a.hi : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    exact (mul_le_mul_of_nonneg_left hx.2 hc0).trans h3

private lemma div_min_eq {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

private lemma div_max_eq {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left (le_of_not_ge h),
      max_eq_left (div_le_div_of_nonneg_right (le_of_not_ge h) hc)]

private lemma mul_between_corners {x y a0 a1 b0 b1 : ℝ} (hx : a0 ≤ x ∧ x ≤ a1)
    (hy : b0 ≤ y ∧ y ≤ b1) :
    min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) ≤ x * y ∧
      x * y ≤ max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) := by
  have hx' : min (a0 * y) (a1 * y) ≤ x * y ∧ x * y ≤ max (a0 * y) (a1 * y) := by
    by_cases h : 0 ≤ y
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 h),
        le_trans (mul_le_mul_of_nonneg_right hx.2 h) (le_max_right _ _)⟩
    · have hy_le : y ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy_le),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy_le) (le_max_left _ _)⟩
  have h0 : min (a0 * b0) (a0 * b1) ≤ a0 * y ∧ a0 * y ≤ max (a0 * b0) (a0 * b1) := by
    by_cases h : 0 ≤ a0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
    · have ha_le : a0 ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ha_le),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ha_le) (le_max_left _ _)⟩
  have h1 : min (a1 * b0) (a1 * b1) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b0) (a1 * b1) := by
    by_cases h : 0 ≤ a1
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
    · have ha_le : a1 ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ha_le),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ha_le) (le_max_left _ _)⟩
  constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) h0.1) (le_trans (min_le_right _ _) h1.1))
      hx'.1
  · exact le_trans hx'.2
      (max_le (le_trans h0.2 (le_max_left _ _)) (le_trans h1.2 (le_max_right _ _)))

/-- Soundness of `ivMul`. -/
theorem memIv_mul {x y : ℝ} {a b : Iv} (hx : MemIv x a) (hy : MemIv y b) :
    MemIv (x * y) (ivMul a b) := by
  have hS2 : (0 : ℝ) < (ivScale : ℝ) ^ 2 := sq_pos_of_pos ivScale_pos
  have hc := mul_between_corners hx hy
  rw [ivMul_def]
  dsimp [MemIv]
  simp only [minInt_eq, maxInt_eq]
  have hmin : (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℝ) /
      (ivScale : ℝ) ^ 2 =
      min (min (((a.lo : ℝ) / ivScale) * ((b.lo : ℝ) / ivScale))
        (((a.lo : ℝ) / ivScale) * ((b.hi : ℝ) / ivScale)))
        (min (((a.hi : ℝ) / ivScale) * ((b.lo : ℝ) / ivScale))
        (((a.hi : ℝ) / ivScale) * ((b.hi : ℝ) / ivScale))) := by
    simp only [div_min_eq hS2.le]; ring_nf
  have hmax : (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℝ) /
      (ivScale : ℝ) ^ 2 =
      max (max (((a.lo : ℝ) / ivScale) * ((b.lo : ℝ) / ivScale))
        (((a.lo : ℝ) / ivScale) * ((b.hi : ℝ) / ivScale)))
        (max (((a.hi : ℝ) / ivScale) * ((b.lo : ℝ) / ivScale))
        (((a.hi : ℝ) / ivScale) * ((b.hi : ℝ) / ivScale))) := by
    simp only [div_max_eq hS2.le]; ring_nf
  constructor
  · have h1 := floorDiv_le_div
      (a := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
      ivScale_int_pos
    have h2 : (floorDiv (min (min (a.lo * b.lo) (a.lo * b.hi))
        (min (a.hi * b.lo) (a.hi * b.hi))) ivScale : ℝ) / ivScale ≤
        (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℝ) /
          (ivScale : ℝ) ^ 2 := by
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right (by push_cast at h1 ⊢; exact h1) ivScale_pos.le
    linarith [h2, hmin, hc.1]
  · have h1 := div_le_ceilDiv
      (a := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
      ivScale_int_pos
    have h2 : (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℝ) /
          (ivScale : ℝ) ^ 2 ≤
        (ceilDiv (max (max (a.lo * b.lo) (a.lo * b.hi))
          (max (a.hi * b.lo) (a.hi * b.hi))) ivScale : ℝ) / ivScale := by
      rw [sq, ← div_div]
      exact div_le_div_of_nonneg_right (by push_cast at h1 ⊢; exact h1) ivScale_pos.le
    linarith [h2, hmax, hc.2]

/-- Soundness of `ivDivPos`. -/
theorem memIv_divPos {x y : ℝ} {a b q : Iv} (hx : MemIv x a) (hy : MemIv y b)
    (hq : ivDivPos a b = some q) : 0 < y ∧ MemIv (x / y) q := by
  rw [ivDivPos_def] at hq
  dsimp only at hq
  split_ifs at hq with hcond
  · cases hq
    simp only [Bool.and_eq_true, bltInt_iff, bleInt_iff] at hcond
    rcases hcond with ⟨hb_pos, hb_le⟩
    have hblo_pos : 0 < (b.lo : ℝ) / ivScale := div_pos (by exact_mod_cast hb_pos) ivScale_pos
    have hbhi_pos : 0 < b.hi := lt_of_lt_of_le hb_pos hb_le
    have hy_pos : 0 < y := lt_of_lt_of_le hblo_pos hy.1
    refine ⟨hy_pos, ?_, ?_⟩
    · dsimp [MemIv]
      rw [minInt_eq]
      have h1 := div_le_div_of_nonneg_right (floorDiv_le_div (a := a.lo * ivScale) hb_pos)
        ivScale_pos.le
      have h2 := div_le_div_of_nonneg_right (floorDiv_le_div (a := a.lo * ivScale) hbhi_pos)
        ivScale_pos.le
      have heq1 : ((a.lo * ivScale : ℤ) : ℝ) / b.lo / ivScale =
          ((a.lo : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale) := by
        push_cast; field_simp [ivScale_pos.ne', show (b.lo : ℝ) ≠ 0 by exact_mod_cast hb_pos.ne']
      have heq2 : ((a.lo * ivScale : ℤ) : ℝ) / b.hi / ivScale =
          ((a.lo : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale) := by
        push_cast; field_simp [ivScale_pos.ne', show (b.hi : ℝ) ≠ 0 by exact_mod_cast hbhi_pos.ne']
      rw [heq1] at h1; rw [heq2] at h2
      have hmin : min (((a.lo : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale))
          (((a.lo : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale)) ≤ x / y := by
        have hx1 : (a.lo : ℝ) / ivScale / y ≤ x / y := div_le_div_of_nonneg_right hx.1 hy_pos.le
        by_cases ha : 0 ≤ (a.lo : ℝ) / ivScale
        · exact le_trans (min_le_right _ _)
            (le_trans (div_le_div_of_nonneg_left ha hy_pos hy.2) hx1)
        · have ha' : 0 ≤ -((a.lo : ℝ) / ivScale) := by linarith
          have hdiv : (-((a.lo : ℝ) / ivScale)) / y ≤
              (-((a.lo : ℝ) / ivScale)) / ((b.lo : ℝ) / ivScale) :=
            div_le_div_of_nonneg_left ha' hblo_pos hy.1
          have hdiv' : ((a.lo : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale) ≤
              ((a.lo : ℝ) / ivScale) / y := by
            rw [← neg_le_neg_iff]
            simpa [neg_div] using hdiv
          exact le_trans (min_le_left _ _) (le_trans hdiv' hx1)
      have hmin_int : (min (floorDiv (a.lo * ivScale) b.lo)
          (floorDiv (a.lo * ivScale) b.hi) : ℝ) / ivScale ≤
          min (((a.lo : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale))
            (((a.lo : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale)) := by
        rw [div_min_eq ivScale_pos.le]
        exact min_le_min h1 h2
      rw [Int.cast_min]
      exact hmin_int.trans hmin
    · dsimp [MemIv]
      rw [maxInt_eq]
      have h1 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := a.hi * ivScale) hb_pos)
        ivScale_pos.le
      have h2 := div_le_div_of_nonneg_right (div_le_ceilDiv (a := a.hi * ivScale) hbhi_pos)
        ivScale_pos.le
      have heq1 : ((a.hi * ivScale : ℤ) : ℝ) / b.lo / ivScale =
          ((a.hi : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale) := by
        push_cast; field_simp [ivScale_pos.ne', show (b.lo : ℝ) ≠ 0 by exact_mod_cast hb_pos.ne']
      have heq2 : ((a.hi * ivScale : ℤ) : ℝ) / b.hi / ivScale =
          ((a.hi : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale) := by
        push_cast; field_simp [ivScale_pos.ne', show (b.hi : ℝ) ≠ 0 by exact_mod_cast hbhi_pos.ne']
      rw [heq1] at h1; rw [heq2] at h2
      have hmax : x / y ≤ max (((a.hi : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale))
          (((a.hi : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale)) := by
        have hx2 : x / y ≤ (a.hi : ℝ) / ivScale / y := div_le_div_of_nonneg_right hx.2 hy_pos.le
        by_cases ha : 0 ≤ (a.hi : ℝ) / ivScale
        · exact le_trans hx2 (le_trans (div_le_div_of_nonneg_left ha hblo_pos hy.1)
            (le_max_left _ _))
        · have ha' : 0 ≤ -((a.hi : ℝ) / ivScale) := by linarith
          have hdiv : (-((a.hi : ℝ) / ivScale)) / ((b.hi : ℝ) / ivScale) ≤
              (-((a.hi : ℝ) / ivScale)) / y :=
            div_le_div_of_nonneg_left ha' hy_pos hy.2
          have hdiv' : ((a.hi : ℝ) / ivScale) / y ≤
              ((a.hi : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale) := by
            rw [← neg_le_neg_iff]
            simpa [neg_div] using hdiv
          exact le_trans hx2 (le_trans hdiv' (le_max_right _ _))
      have hmax_int : max (((a.hi : ℝ) / ivScale) / ((b.lo : ℝ) / ivScale))
            (((a.hi : ℝ) / ivScale) / ((b.hi : ℝ) / ivScale)) ≤
          (max (ceilDiv (a.hi * ivScale) b.lo) (ceilDiv (a.hi * ivScale) b.hi) : ℝ) /
            ivScale := by
        rw [div_max_eq ivScale_pos.le]
        exact max_le_max h1 h2
      rw [Int.cast_max]
      exact hmax.trans hmax_int

/-- Soundness of `ivSq`. -/
theorem memIv_sq {x : ℝ} {a : Iv} (hx : MemIv x a) : MemIv (x ^ 2) (ivSq a) := by
  rw [ivSq_def]
  split_ifs with h1 h2
  · rw [bleInt_iff] at h1
    rw [sq]; exact memIv_mulNN h1 h1 hx hx
  · rw [bleInt_iff] at h2
    have hneg : MemIv (-x) ⟨-a.hi, -a.lo⟩ := memIv_neg hx
    have h := memIv_mulNN (by linarith : 0 ≤ -a.hi) (by linarith : 0 ≤ -a.hi) hneg hneg
    simpa [ivMulNN_def, sq] using h
  · rw [bleInt_iff] at h1 h2
    push Not at h1 h2
    dsimp [MemIv]
    rw [maxInt_eq]
    have habs : |x| ≤ max (-(a.lo : ℝ) / ivScale) ((a.hi : ℝ) / ivScale) := by
      rw [abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (by simpa [neg_div, neg_neg] using hx.1)
      · exact le_trans hx.2 (le_max_right _ _)
    have hsq_le : x ^ 2 ≤ (max (-(a.lo : ℝ) / ivScale) ((a.hi : ℝ) / ivScale)) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) habs 2
    have hmax_sq : (max (-(a.lo : ℝ) / ivScale) ((a.hi : ℝ) / ivScale)) ^ 2 =
        ((max (a.lo * a.lo) (a.hi * a.hi) : ℤ) : ℝ) / (ivScale : ℝ) ^ 2 := by
      rw [Int.cast_max, Int.cast_mul, Int.cast_mul]
      by_cases hm : -(a.lo : ℝ) / ivScale ≤ (a.hi : ℝ) / ivScale
      · have hm2 : (a.lo : ℝ) * a.lo ≤ (a.hi : ℝ) * a.hi := by
          have hlo0 : 0 ≤ -(a.lo : ℝ) := by exact_mod_cast (show 0 ≤ -a.lo by linarith)
          have hle := (div_le_div_iff_of_pos_right ivScale_pos).mp hm
          nlinarith
        rw [max_eq_right hm, max_eq_right hm2]
        ring
      · push Not at hm
        have hm2 : (a.hi : ℝ) * a.hi ≤ (a.lo : ℝ) * a.lo := by
          have hhi0 : 0 ≤ (a.hi : ℝ) := by exact_mod_cast (show 0 ≤ a.hi by linarith)
          have hlt := (div_lt_div_iff_of_pos_right ivScale_pos).mp hm
          nlinarith
        rw [max_eq_left hm.le, max_eq_left hm2]
        ring
    have hceil := div_le_div_of_nonneg_right
      (div_le_ceilDiv (a := max (a.lo * a.lo) (a.hi * a.hi)) ivScale_int_pos) ivScale_pos.le
    rw [div_div, ← sq (ivScale : ℝ)] at hceil
    refine ⟨by simp [sq_nonneg x], ?_⟩
    exact hsq_le.trans (hmax_sq ▸ hceil)

/-- Soundness of `ivMaxAbs`. -/
theorem ivMaxAbs_bound {x : ℝ} {a : Iv} (hx : MemIv x a) :
    |x| ≤ (ivMaxAbs a : ℝ) / ivScale := by
  rw [ivMaxAbs_def, maxInt_eq, abs_le]
  have h1 : (a.lo.natAbs : ℤ) = |a.lo| := Int.natCast_natAbs a.lo
  have h2 : (a.hi.natAbs : ℤ) = |a.hi| := Int.natCast_natAbs a.hi
  have hm : (max (a.lo.natAbs : ℤ) (a.hi.natAbs : ℤ) : ℤ) = max |a.lo| |a.hi| := by
    rw [h1, h2]
  have hlo : -((max (a.lo.natAbs : ℤ) (a.hi.natAbs : ℤ) : ℤ) : ℝ) ≤ (a.lo : ℝ) := by
    rw [hm]; exact_mod_cast le_trans (neg_le_neg (le_max_left |a.lo| |a.hi|)) (neg_abs_le a.lo)
  have hhi : (a.hi : ℝ) ≤ ((max (a.lo.natAbs : ℤ) (a.hi.natAbs : ℤ) : ℤ) : ℝ) := by
    rw [hm]; exact_mod_cast le_trans (le_abs_self a.hi) (le_max_right |a.lo| |a.hi|)
  change -(↑(max (a.lo.natAbs : ℤ) (a.hi.natAbs : ℤ)) / ↑ivScale) ≤ x ∧
    x ≤ ↑(max (a.lo.natAbs : ℤ) (a.hi.natAbs : ℤ)) / ↑ivScale
  constructor
  · exact le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right hlo ivScale_pos.le) hx.1
  · exact le_trans hx.2 (div_le_div_of_nonneg_right hhi ivScale_pos.le)

/-- Soundness of `ivMulNN` for nonnegative real operands whenever `0 ≤ a.lo`
(allowing `b.lo < 0`). -/
theorem memIv_mulNN_of_nonneg {x y : ℝ} {a b : Iv} (ha : 0 ≤ a.lo) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : MemIv x a) (hy : MemIv y b) : MemIv (x * y) (ivMulNN a b) := by
  have ha0 : (0 : ℝ) ≤ (a.lo : ℝ) / ivScale := div_nonneg (by exact_mod_cast ha) ivScale_pos.le
  have hS : (ivScale : ℝ) ≠ 0 := ivScale_pos.ne'
  rw [ivMulNN_def]
  constructor
  · have h1 := floorDiv_le_div (a := a.lo * b.lo) ivScale_int_pos
    have h3 : ((floorDiv (a.lo * b.lo) ivScale : ℤ) : ℝ) / ivScale ≤
        ((a.lo * b.lo : ℤ) : ℝ) / ivScale / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((a.lo * b.lo : ℤ) : ℝ) / ivScale / ivScale =
        (a.lo : ℝ) / ivScale * ((b.lo : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    by_cases hb : 0 ≤ b.lo
    · have hb0 : (0 : ℝ) ≤ (b.lo : ℝ) / ivScale := div_nonneg (by exact_mod_cast hb) ivScale_pos.le
      exact h3.trans (mul_le_mul hx.1 hy.1 hb0 hx0)
    · have hbn : (b.lo : ℝ) / ivScale ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hb)) ivScale_pos.le
      exact h3.trans ((mul_nonpos_of_nonneg_of_nonpos ha0 hbn).trans (mul_nonneg hx0 hy0))
  · have h1 := div_le_ceilDiv (a := a.hi * b.hi) ivScale_int_pos
    have h2 : x * y ≤ (a.hi : ℝ) / ivScale * ((b.hi : ℝ) / ivScale) :=
      mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)
    have h3 : ((a.hi * b.hi : ℤ) : ℝ) / ivScale / ivScale ≤
        ((ceilDiv (a.hi * b.hi) ivScale : ℤ) : ℝ) / ivScale :=
      div_le_div_of_nonneg_right h1 ivScale_pos.le
    rw [show ((a.hi * b.hi : ℤ) : ℝ) / ivScale / ivScale =
        (a.hi : ℝ) / ivScale * ((b.hi : ℝ) / ivScale) by push_cast; field_simp [hS]] at h3
    exact h2.trans h3

end FixedPointIntervalSoundness

end Papers.arxiv_1801_03055
