module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, "Fast Random Integer
   Generation in an Interval", arXiv:1805.10941v1, https://arxiv.org/abs/1805.10941v1, DOI:
   https://doi.org/10.1145/3230636. Original paper copyright (c) 2018 Daniel Lemire, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1805_10941.ExistingAlgorithms
import CslibFrontier.Probability.BitString
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avoiding Division: Lemma 2, Algorithm 5, and Table 1 Remainder Analysis

This module formalizes Section 4 (`sec:avoiding`), Table 1 (`table:expected`), and the
`nearlydivisionless` C implementation in Appendix A (`main.tex:737-750`) of Daniel Lemire,
*Fast Random Integer Generation in an Interval* (`arXiv:1805.10941`).

## Main definitions

- `Papers.arxiv_1805_10941.divisionlessSpec`: Algorithm 5 (`algo:divisionless`,
  `main.tex:501-519`) as a `Cslib.Probability.BlockRejectionSpec (Fin s)`.
- `Papers.arxiv_1805_10941.divisionlessRun`: instrumented word-stream execution of Algorithm 5
  tracking `(output, remainderCount)` (excluding power-of-two divisions/remainders).

## Main results

- `Papers.arxiv_1805_10941.card_mul_div_mod_ge`,
  `Papers.arxiv_1805_10941.naiveMulShift_unbiased_iff`: Lemma 2 (`lemma:ouralgo`,
  `main.tex:481-484`), showing that for every `y ∈ [0, s)`, there are exactly `⌊2^L / s⌋` values
  `x ∈ [0, 2^L)` with `(x * s) / 2^L = y` and `(x * s) % 2^L ≥ 2^L % s`, and characterization
  of when naive multiply-and-shift is unbiased (`main.tex:203-205`).
- `Papers.arxiv_1805_10941.card_mul_div_mod_lt`,
  `Papers.arxiv_1805_10941.card_mul_mod_lt`: exact counting theorem showing that for any
  `s ≤ 2^L`, exactly `s` words `x ∈ [0, 2^L)` satisfy `(x * s) % 2^L < s`.
- `Papers.arxiv_1805_10941.divisionlessSpec_generates`,
  `Papers.arxiv_1805_10941.divisionlessSpec_same_trial_law`,
  `Papers.arxiv_1805_10941.divisionlessSpec_expectedWords_lt_two`: unbiasedness, identical
  geometric word-consumption law to Algorithms 3 and 4, and `< 2` expected words
  (`main.tex:486-487, 539-540`).
- `Papers.arxiv_1805_10941.divisionlessRun_remainders_eq`,
  `Papers.arxiv_1805_10941.divisionlessRun_remainders_le_one`,
  `Papers.arxiv_1805_10941.divisionlessRun_fst_eq_decodeTrials`,
  `Papers.arxiv_1805_10941.divisionless_prob_zero_remainders`,
  `Papers.arxiv_1805_10941.divisionless_expected_remainders`,
  `Papers.arxiv_1805_10941.divisionless_expected_remainders_tendsto_zero`,
  `Papers.arxiv_1805_10941.table1_expected_remainders_comparison`: exact division-count
  distribution (`0` with probability `(2^L - s) / 2^L`, `1` with probability `s / 2^L`, max `1`,
  expectation `s / 2^L → 0`), exact preservation of output by the `if l < s` guard, and Table 1
  comparison (`main.tex:542-559`).
- `Papers.arxiv_1805_10941.nearlydivisionless_bitVec_mul`: exact `2 * L`-bit full-width
  multiplication equivalence for Appendix A (`main.tex:737-750`).
-/

public section

open scoped ENNReal
open Cslib.BitString Cslib.Probability Filter Topology

namespace Papers.arxiv_1805_10941

/-! ### Lemma 2 (`lemma:ouralgo`, `main.tex:481-484`) -/

/-- Lemma 2 (`lemma:ouralgo`, `main.tex:481-484`): for any `L s y : ℕ` with `y < s`, there are
exactly `2^L / s` values `x ∈ [0, 2^L)` satisfying `(x * s) / 2^L = y` and
`2^L % s ≤ (x * s) % 2^L`. -/
theorem card_mul_div_mod_ge (L s y : ℕ) (hy : y < s) :
    ((Finset.range (2 ^ L)).filter
        (fun x : ℕ => (x * s) / 2 ^ L = y ∧ 2 ^ L % s ≤ (x * s) % 2 ^ L)).card =
      2 ^ L / s := by
  have hs : 0 < s := Nat.zero_lt_of_lt hy
  have h2pos : 0 < 2 ^ L := by positivity
  let a : ℕ := y * 2 ^ L + 2 ^ L % s
  let b : ℕ := (y + 1) * 2 ^ L
  have hab : a ≤ b := by
    have hmod_le : 2 ^ L % s ≤ 2 ^ L := Nat.mod_le _ _
    dsimp only [a, b]
    rw [Nat.add_mul, one_mul]
    omega
  have hsub : b - a = 2 ^ L - 2 ^ L % s := by
    dsimp only [a, b]
    rw [Nat.add_mul, one_mul]
    omega
  have hbij :
      ((Finset.range (2 ^ L)).filter
          (fun x : ℕ => (x * s) / 2 ^ L = y ∧ 2 ^ L % s ≤ (x * s) % 2 ^ L)).card =
        ((Finset.Ico a b).filter (fun m : ℕ => s ∣ m)).card := by
    refine Finset.card_bij
      (fun x _ => x * s)
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ heq => Nat.eq_of_mul_eq_mul_right hs heq)
      (fun m hm => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hdm := Nat.div_add_mod (x * s) (2 ^ L)
      have hmod_lt : (x * s) % 2 ^ L < 2 ^ L := Nat.mod_lt _ h2pos
      rw [hx.2.1] at hdm
      refine ⟨⟨?_, ?_⟩, dvd_mul_left s x⟩
      · dsimp only [a]
        nlinarith
      · dsimp only [b]
        nlinarith
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      obtain ⟨⟨ha, hb⟩, ⟨x, hmx⟩⟩ := hm
      have hxm : x * s = m := by rw [Nat.mul_comm, hmx]
      have hxlt : x < 2 ^ L := by
        have hys : y + 1 ≤ s := hy
        have hle_sb : b ≤ s * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) hys
        have hlt_s2L : x * s < 2 ^ L * s := by
          rw [hxm, Nat.mul_comm (2 ^ L) s]
          exact hb.trans_le hle_sb
        exact Nat.lt_of_mul_lt_mul_right hlt_s2L
      refine ⟨x, ?_, hxm⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hxlt, ?_, ?_⟩
      · rw [hxm]
        have hlo : y * 2 ^ L ≤ m := by
          dsimp only [a] at ha
          omega
        have hhi : m < (y + 1) * 2 ^ L := hb
        have h1 : y ≤ m / 2 ^ L := (Nat.le_div_iff_mul_le h2pos).mpr hlo
        have h2 : m / 2 ^ L < y + 1 := (Nat.div_lt_iff_lt_mul h2pos).mpr hhi
        omega
      · rw [hxm]
        have hlo : y * 2 ^ L ≤ m := by
          dsimp only [a] at ha
          omega
        have hhi : m < (y + 1) * 2 ^ L := hb
        have hdiv : m / 2 ^ L = y := by
          have h1 : y ≤ m / 2 ^ L := (Nat.le_div_iff_mul_le h2pos).mpr hlo
          have h2 : m / 2 ^ L < y + 1 := (Nat.div_lt_iff_lt_mul h2pos).mpr hhi
          omega
        have hdm := Nat.div_add_mod m (2 ^ L)
        rw [hdiv] at hdm
        dsimp only [a] at ha
        nlinarith
  rw [hbij]
  have hdvd : s ∣ b - a := by
    rw [hsub]
    exact ⟨2 ^ L / s, by have := Nat.div_add_mod (2 ^ L) s; omega⟩
  rw [card_multiples_Ico_nat hab hs hdvd, hsub]
  have hdm := Nat.div_add_mod (2 ^ L) s
  have hmul : 2 ^ L - 2 ^ L % s = s * (2 ^ L / s) := by omega
  rw [hmul, Nat.mul_div_cancel_left _ hs]

/-- `Fin (2^L)` form of Lemma 2 (`lemma:ouralgo`, `main.tex:481-484`). -/
theorem card_fin_mul_div_mod_ge (L s y : ℕ) (hy : y < s) :
    (Finset.univ.filter
        (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y ∧ 2 ^ L % s ≤ (x.val * s) % 2 ^ L)).card =
      2 ^ L / s := by
  have hbij :
      (Finset.univ.filter
          (fun x : Fin (2 ^ L) =>
            (x.val * s) / 2 ^ L = y ∧ 2 ^ L % s ≤ (x.val * s) % 2 ^ L)).card =
        ((Finset.range (2 ^ L)).filter
            (fun x : ℕ => (x * s) / 2 ^ L = y ∧ 2 ^ L % s ≤ (x * s) % 2 ^ L)).card := by
    refine Finset.card_bij
      (fun x _ => x.val)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [Finset.mem_filter, Finset.mem_range, x.isLt, hx])
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩)
  rw [hbij, card_mul_div_mod_ge L s y hy]

/-- Naive multiply-and-shift `x ↦ (x * s) / 2^L` from a uniform `L`-bit integer in `[0, 2^L)`
is unbiased on `[0, s)` if and only if `s` divides `2^L` (`main.tex:203-205`). -/
theorem naiveMulShift_unbiased_iff (L s : ℕ) [NeZero s] :
    (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun x : Fin (2 ^ L) =>
        (⟨(x.val * s) / 2 ^ L, mul_div_two_pow_lt x.isLt (NeZero.pos s)⟩ : Fin s)) =
      PMF.uniformOfFintype (Fin s) ↔ s ∣ 2 ^ L := by
  have hs : 0 < s := NeZero.pos s
  have happly (y : Fin s) :
      ((PMF.uniformOfFintype (Fin (2 ^ L))).map (fun x : Fin (2 ^ L) =>
          (⟨(x.val * s) / 2 ^ L, mul_div_two_pow_lt x.isLt hs⟩ : Fin s))) y =
        ((Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y.val)).card : ℝ≥0∞) *
          ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
    classical
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite, Finset.sum_const,
      nsmul_eq_mul, mul_zero, add_zero]
    congr 1
    have hcongr :
        Finset.univ.filter (fun x : Fin (2 ^ L) =>
            y = ⟨(x.val * s) / 2 ^ L, mul_div_two_pow_lt x.isLt hs⟩) =
          Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y.val) := by
      ext x
      simp [Fin.ext_iff, eq_comm]
    exact congrArg (fun t : Finset (Fin (2 ^ L)) => (t.card : ℝ≥0∞)) hcongr
  constructor
  · intro heq
    let y0 : Fin s := ⟨0, hs⟩
    have hy0 := congrArg (fun p : PMF (Fin s) => p y0) heq
    rw [happly y0, PMF.uniformOfFintype_apply, Fintype.card_fin] at hy0
    set c := (Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y0.val)).card
    have hmul_enn : (c : ℝ≥0∞) * (s : ℝ≥0∞) = ((2 ^ L : ℕ) : ℝ≥0∞) := by
      have h1 := congrArg (fun z : ℝ≥0∞ => z * (s : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)) hy0
      have h2ne0 : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hsne0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      have hL :
          (c : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞) =
            (c : ℝ≥0∞) * (s : ℝ≥0∞) := by
        calc
          (c : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)
              = (c : ℝ≥0∞) * (s : ℝ≥0∞) * (((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ L : ℕ) : ℝ≥0∞)) := by
                  ring
          _ = (c : ℝ≥0∞) * (s : ℝ≥0∞) * 1 := by
                  rw [ENNReal.inv_mul_cancel h2ne0 (ENNReal.natCast_ne_top _)]
          _ = (c : ℝ≥0∞) * (s : ℝ≥0∞) := mul_one _
      have hR :
          (s : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞) = ((2 ^ L : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.inv_mul_cancel hsne0 (ENNReal.natCast_ne_top _), one_mul]
      rw [hL, hR] at h1
      exact h1
    have hmul_nat : c * s = 2 ^ L := by exact_mod_cast hmul_enn
    exact ⟨c, by rw [Nat.mul_comm, hmul_nat]⟩
  · intro hdvd
    have hmod0 : 2 ^ L % s = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    ext y
    rw [happly y, PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hcard :
        (Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y.val)).card =
          2 ^ L / s := by
      have hcongr :
          Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) / 2 ^ L = y.val) =
            Finset.univ.filter (fun x : Fin (2 ^ L) =>
              (x.val * s) / 2 ^ L = y.val ∧ 2 ^ L % s ≤ (x.val * s) % 2 ^ L) := by
        ext x
        simp [hmod0]
      rw [hcongr, card_fin_mul_div_mod_ge L s y.val y.isLt]
    rw [hcard]
    set q := 2 ^ L / s
    have hpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hs
    have hmul : s * q = 2 ^ L := Nat.mul_div_cancel' hdvd
    rw [← hmul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hs.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _),
      mul_one]

/-! ### Exact counting for the `if (l < s)` fast-path guard (`main.tex:543-544`, Table 1) -/

/-- For `s ≤ 2^L` and each `y < s`, there is a unique `x ∈ [0, 2^L)` with `(x * s) / 2^L = y` and
`(x * s) % 2^L < s`. -/
theorem card_mul_div_mod_lt {L s y : ℕ} (hsle : s ≤ 2 ^ L) (hy : y < s) :
    ((Finset.range (2 ^ L)).filter
        (fun x : ℕ => (x * s) / 2 ^ L = y ∧ (x * s) % 2 ^ L < s)).card = 1 := by
  have hs : 0 < s := Nat.zero_lt_of_lt hy
  have h2pos : 0 < 2 ^ L := by positivity
  let a : ℕ := y * 2 ^ L
  let b : ℕ := y * 2 ^ L + s
  have hab : a ≤ b := Nat.le_add_right _ _
  have hsub : b - a = s := Nat.add_sub_cancel_left _ _
  have hbij :
      ((Finset.range (2 ^ L)).filter
          (fun x : ℕ => (x * s) / 2 ^ L = y ∧ (x * s) % 2 ^ L < s)).card =
        ((Finset.Ico a b).filter (fun m : ℕ => s ∣ m)).card := by
    refine Finset.card_bij
      (fun x _ => x * s)
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ heq => Nat.eq_of_mul_eq_mul_right hs heq)
      (fun m hm => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hdm := Nat.div_add_mod (x * s) (2 ^ L)
      rw [hx.2.1] at hdm
      refine ⟨⟨?_, ?_⟩, dvd_mul_left s x⟩
      · dsimp only [a]; rw [Nat.mul_comm y]; omega
      · dsimp only [b]; rw [Nat.mul_comm y]; omega
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      obtain ⟨⟨ha, hb⟩, ⟨x, hmx⟩⟩ := hm
      have hxm : x * s = m := by rw [Nat.mul_comm, hmx]
      have hb_le : b ≤ (y + 1) * 2 ^ L := by
        dsimp only [b]
        rw [Nat.add_mul, one_mul]
        omega
      have hxlt : x < 2 ^ L := by
        have hys : y + 1 ≤ s := hy
        have hle_s2L : (y + 1) * 2 ^ L ≤ s * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) hys
        have hlt_s2L : x * s < 2 ^ L * s := by
          rw [hxm, Nat.mul_comm (2 ^ L) s]
          exact hb.trans_le (hb_le.trans hle_s2L)
        exact Nat.lt_of_mul_lt_mul_right hlt_s2L
      refine ⟨x, ?_, hxm⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hdiv : m / 2 ^ L = y := by
        have h1 : y ≤ m / 2 ^ L := (Nat.le_div_iff_mul_le h2pos).mpr ha
        have h2 : m / 2 ^ L < y + 1 := (Nat.div_lt_iff_lt_mul h2pos).mpr (hb.trans_le hb_le)
        omega
      refine ⟨hxlt, by rw [hxm]; exact hdiv, ?_⟩
      rw [hxm]
      have hdm := Nat.div_add_mod m (2 ^ L)
      rw [hdiv] at hdm
      dsimp only [b] at hb
      nlinarith
  rw [hbij]
  have hdvd : s ∣ b - a := by rw [hsub]
  rw [card_multiples_Ico_nat hab hs hdvd, hsub, Nat.div_self hs]

/-- Exact count of `L`-bit words triggering the division branch `l < s` (`main.tex:543-544`,
Table 1): for every `s ≤ 2^L`, exactly `s` integers `x ∈ [0, 2^L)` satisfy
`(x * s) % 2^L < s`. -/
theorem card_mul_mod_lt {L s : ℕ} (hsle : s ≤ 2 ^ L) :
    ((Finset.range (2 ^ L)).filter (fun x : ℕ => (x * s) % 2 ^ L < s)).card = s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · have hs : 0 < s := Nat.pos_of_ne_zero hs0
    let S := (Finset.range (2 ^ L)).filter (fun x : ℕ => (x * s) % 2 ^ L < s)
    have hmaps : ∀ x ∈ S, (x * s) / 2 ^ L ∈ Finset.range s := fun x hx => by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact mul_div_two_pow_lt hx.1 hs
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => (x * s) / 2 ^ L) hmaps
    rw [hpart]
    have hfiber : ∀ y ∈ Finset.range s,
        (S.filter (fun x : ℕ => (x * s) / 2 ^ L = y)).card = 1 := fun y hy => by
      have hrew : S.filter (fun x : ℕ => (x * s) / 2 ^ L = y) =
          (Finset.range (2 ^ L)).filter
            (fun x : ℕ => (x * s) / 2 ^ L = y ∧ (x * s) % 2 ^ L < s) := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_range]
        tauto
      rw [hrew]
      exact card_mul_div_mod_lt hsle (Finset.mem_range.mp hy)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- `Fin (2^L)` count of words with `(x.val * s) % 2^L < s`. -/
theorem card_fin_mul_mod_lt {L s : ℕ} (hsle : s ≤ 2 ^ L) :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) % 2 ^ L < s)).card = s := by
  have hbij :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) % 2 ^ L < s)).card =
        ((Finset.range (2 ^ L)).filter (fun x : ℕ => (x * s) % 2 ^ L < s)).card := by
    refine Finset.card_bij
      (fun x _ => x.val)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [Finset.mem_filter, Finset.mem_range, x.isLt, hx])
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩)
  rw [hbij, card_mul_mod_lt hsle]

/-- `Fin (2^L)` count of words taking the zero-division fast path `s ≤ (x.val * s) % 2^L`. -/
theorem card_fin_mul_mod_ge {L s : ℕ} (hsle : s ≤ 2 ^ L) :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => s ≤ (x.val * s) % 2 ^ L)).card = 2 ^ L - s := by
  have hunion :
      Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) % 2 ^ L < s) ∪
          Finset.univ.filter (fun x : Fin (2 ^ L) => s ≤ (x.val * s) % 2 ^ L) =
        Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge _ _
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) % 2 ^ L < s))
        (Finset.univ.filter (fun x : Fin (2 ^ L) => s ≤ (x.val * s) % 2 ^ L)) := by
    rw [Finset.disjoint_filter]
    intro x _ hlt hge
    omega
  have hsum := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_fin_mul_mod_lt hsle, Finset.card_univ,
    Fintype.card_fin] at hsum
  omega

/-! ### Algorithm 5 (`algo:divisionless`, `main.tex:501-519`): Block-rejection model -/

/-- Algorithm 5 (`algo:divisionless`, `main.tex:501-519`): Lemire's nearly-divisionless
block-rejection specification. Each trial reads an `L`-bit word `x`, forms `m = x * s` and
`l = m % 2^L`; if `l < s`, it checks `l < (2^L - s) % s` and rejects if so, otherwise outputting
`m / 2^L`. -/
def divisionlessSpec (L s : ℕ) : BlockRejectionSpec (Fin s) where
  width := L
  attempt w :=
    let x := binaryValue w
    let m := x * s
    let l := m % 2 ^ L
    if hlt : m / 2 ^ L < s then
      if l < s then
        let t := (2 ^ L - s) % s
        if l < t then none else some ⟨m / 2 ^ L, hlt⟩
      else
        some ⟨m / 2 ^ L, hlt⟩
    else
      none

/-- The block width of `divisionlessSpec L s` is `L`. -/
@[simp]
theorem divisionlessSpec_width (L s : ℕ) :
    (divisionlessSpec L s).width = L := by
  rfl

/-- Single-trial output mass of Algorithm 5 (`main.tex:481-487`): by Lemma 2, each `y : Fin s`
is accepted by exactly `2^L / s` words in `[0, 2^L)`. -/
theorem divisionlessSpec_singleLaw_some {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) (y : Fin s) :
    (divisionlessSpec L s).singleLaw (some y) =
      ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let g : ℕ → Option (Fin s) := fun x =>
    let m := x * s
    let l := m % 2 ^ L
    if hlt : m / 2 ^ L < s then
      if l < s then
        let t := (2 ^ L - s) % s
        if l < t then none else some ⟨m / 2 ^ L, hlt⟩
      else
        some ⟨m / 2 ^ L, hlt⟩
    else
      none
  rw [blockRejectionSpec_singleLaw_eq_uniform_fin (divisionlessSpec L s) g rfl (fun _ => rfl),
    PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_zero, add_zero]
  congr 1
  have ht : (2 ^ L - s) % s = 2 ^ L % s := two_pow_sub_mod_eq hsle
  have ht_lt : 2 ^ L % s < s := Nat.mod_lt _ hs
  have hfilt :
      Finset.univ.filter (fun x : Fin (2 ^ L) => some y = g x.val) =
        Finset.univ.filter (fun x : Fin (2 ^ L) =>
          (x.val * s) / 2 ^ L = y.val ∧ 2 ^ L % s ≤ (x.val * s) % 2 ^ L) := by
    ext x
    have hxlt : (x.val * s) / 2 ^ L < s := mul_div_two_pow_lt x.isLt hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hxlt, ↓reduceDIte, ht]
    by_cases hls : (x.val * s) % 2 ^ L < s
    · simp only [hls, ↓reduceIte]
      by_cases hlt : (x.val * s) % 2 ^ L < 2 ^ L % s
      · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
        intro h
        omega
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Fin.ext_iff, Nat.le_of_not_lt hlt,
          and_true, eq_comm]
    · have hge : 2 ^ L % s ≤ (x.val * s) % 2 ^ L := by omega
      simp only [hls, ↓reduceIte, Option.some.injEq, Fin.ext_iff, hge, and_true, eq_comm]
  have hcard :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => some y = g x.val)).card = 2 ^ L / s := by
    rw [← card_fin_mul_div_mod_ge L s y.val y.isLt]
    exact congrArg Finset.card (by convert hfilt)
  exact congrArg Nat.cast hcard

/-- Single-trial acceptance probability of Algorithm 5 equals `acceptProbENNReal L s`
(`main.tex:539-540`). -/
theorem divisionlessSpec_acceptProb {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) :
    (divisionlessSpec L s).acceptProb = acceptProbENNReal L s :=
  (acceptProb_and_singleLaw_of_uniform_fibers _
    (divisionlessSpec_singleLaw_some (NeZero.pos s) hsle)).1

/-- Unbiasedness of Algorithm 5 (`algo:divisionless`, `main.tex:486-487`): for `0 < L` and
`s ∈ [1, 2^L]`, Algorithm 5 generates the uniform distribution on `Fin s`. -/
theorem divisionlessSpec_generates {L s : ℕ} [NeZero s] (hL : 0 < L) (hsle : s ≤ 2 ^ L) :
    (divisionlessSpec L s).toDDGTree.Generates (PMF.uniformOfFintype (Fin s)) :=
  toDDGTree_generates_of_uniform_fibers _ hL rfl hsle
    (divisionlessSpec_singleLaw_some (NeZero.pos s) hsle)

/-- Stopping-trial law of Algorithm 5 is the same geometric distribution `geomOneBasedPMF`
as Algorithms 3 and 4 (`main.tex:539-540`). -/
theorem divisionlessSpec_stopping_eq_geom {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) (k : ℕ) :
    (divisionlessSpec L s).runTrials k none -
        (divisionlessSpec L s).runTrials (k + 1) none =
      geomOneBasedPMF (acceptProbUnit (NeZero.pos s) hsle) (k + 1) :=
  blockRejectionSpec_stopping_eq_geom _ (NeZero.pos s) hsle (divisionlessSpec_acceptProb hsle) k

/-- Algorithm 5 has the exact same `t`-trial continuation probability as Algorithms 3 and 4
(`main.tex:539-540`). -/
theorem divisionlessSpec_same_trial_law {L s : ℕ} [NeZero s] (hsle : s ≤ 2 ^ L) (t : ℕ) :
    (divisionlessSpec L s).runTrials t none =
        (openbsdSpec L s (NeZero.pos s)).runTrials t none ∧
      (divisionlessSpec L s).runTrials t none =
        (javaSpec L s (NeZero.pos s)).runTrials t none := by
  have hs := NeZero.pos s
  have hd := blockRejectionSpec_rejectProb_eq_ofReal (divisionlessSpec L s) hs hsle
    (divisionlessSpec_acceptProb hsle)
  have ho := blockRejectionSpec_rejectProb_eq_ofReal (openbsdSpec L s hs) hs hsle
    (openbsdSpec_acceptProb hsle)
  have hj := blockRejectionSpec_rejectProb_eq_ofReal (javaSpec L s hs) hs hsle
    (javaSpec_acceptProb hsle)
  simp only [BlockRejectionSpec.runTrials_none, hd, ho, hj, and_self]

/-- Expected number of `L`-bit words consumed by Algorithm 5 equals `(acceptProbENNReal L s)⁻¹`
and is strictly less than `2` (`main.tex:539-540`). -/
theorem divisionlessSpec_expectedWords_lt_two {L s : ℕ} [NeZero s] (hL : 0 < L)
    (hsle : s ≤ 2 ^ L) :
    (divisionlessSpec L s).toDDGTree.expectedFlips / (L : ℝ≥0∞) =
        (acceptProbENNReal L s)⁻¹ ∧
      (divisionlessSpec L s).toDDGTree.expectedFlips / (L : ℝ≥0∞) < 2 :=
  ⟨blockRejectionSpec_expectedWords_eq _ hL rfl (divisionlessSpec_acceptProb hsle),
    blockRejectionSpec_expectedWords_lt_two _ hL rfl (NeZero.pos s) hsle
      (divisionlessSpec_acceptProb hsle)⟩

/-! ### Instrumented execution of Algorithm 5 and non-power-of-two remainder count -/

/-- Auxiliary `while (l < t)` loop of Algorithm 5 (`main.tex:510-514`), entered only after `t`
has been computed once (incurring `1` non-power-of-two remainder, with zero additional
non-power-of-two remainders inside the loop). -/
def divisionlessWhileLoop (L s t curM curL : ℕ) : List ℕ → Option (Fin s) × ℕ
  | [] =>
    if curL < t then (none, 1)
    else if h : curM / 2 ^ L < s then (some ⟨curM / 2 ^ L, h⟩, 1) else (none, 1)
  | x' :: xs' =>
    if curL < t then
      let m' := x' * s
      divisionlessWhileLoop L s t m' (m' % 2 ^ L) xs'
    else
      if h : curM / 2 ^ L < s then (some ⟨curM / 2 ^ L, h⟩, 1) else (none, 1)

/-- Instrumented execution of Algorithm 5 (`algo:divisionless`, `main.tex:501-519`) on a stream of
`L`-bit words, returning `(output, nonPowerOfTwoRemainderCount)`. -/
def divisionlessRun (L s : ℕ) : List ℕ → Option (Fin s) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let m := x * s
    let l := m % 2 ^ L
    if l < s then
      let t := (2 ^ L - s) % s
      divisionlessWhileLoop L s t m l xs
    else
      if h : m / 2 ^ L < s then (some ⟨m / 2 ^ L, h⟩, 0) else (none, 0)

/-- The `while` loop inside Algorithm 5 always reports `1` total non-power-of-two remainder. -/
private theorem divisionlessWhileLoop_snd (L s t curM curL : ℕ) (rest : List ℕ) :
    (divisionlessWhileLoop L s t curM curL rest).2 = 1 := by
  induction rest generalizing curM curL with
  | nil =>
    simp only [divisionlessWhileLoop]
    split_ifs <;> rfl
  | cons x' xs' ih =>
    simp only [divisionlessWhileLoop]
    split_ifs with hlt
    · exact ih _ _
    · rfl
    · rfl

/-- On any nonempty word stream `x :: xs`, Algorithm 5 performs `1` non-power-of-two remainder if
`(x * s) % 2^L < s`, and `0` remainders otherwise (`main.tex:543-544`). -/
theorem divisionlessRun_remainders_eq (L s x : ℕ) (xs : List ℕ) :
    (divisionlessRun L s (x :: xs)).2 = if (x * s) % 2 ^ L < s then 1 else 0 := by
  simp only [divisionlessRun]
  split_ifs with hls
  · exact divisionlessWhileLoop_snd L s ((2 ^ L - s) % s) (x * s) ((x * s) % 2 ^ L) xs
  · rfl
  · rfl

/-- Maximal remainder bound for Algorithm 5 (`main.tex:544`, Table 1): on every input word stream,
Algorithm 5 performs at most `1` non-power-of-two remainder computation. -/
theorem divisionlessRun_remainders_le_one (L s : ℕ) (words : List ℕ) :
    (divisionlessRun L s words).2 ≤ 1 := by
  cases words with
  | nil => simp [divisionlessRun]
  | cons x xs =>
    rw [divisionlessRun_remainders_eq]
    split_ifs <;> omega

/-- Decode `t` consecutive `L`-bit blocks of a bit string into a list of `t` natural numbers. -/
def bitChunks (L : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | t + 1, bits => binaryValue (bits.take L) :: bitChunks L t (bits.drop L)

/-- Helper connecting `divisionlessWhileLoop` to `divisionlessSpec.decodeTrials`. -/
private theorem divisionlessWhileLoop_fst_eq {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (t : ℕ) (bits : List Bool) :
    let x := binaryValue (bits.take L)
    let m := x * s
    let l := m % 2 ^ L
    (divisionlessWhileLoop L s ((2 ^ L - s) % s) m l (bitChunks L t (bits.drop L))).1 =
      (divisionlessSpec L s).decodeTrials (t + 1) bits := by
  have ht : (2 ^ L - s) % s = 2 ^ L % s := two_pow_sub_mod_eq hsle
  have ht_lt : (2 ^ L - s) % s < s := ht ▸ Nat.mod_lt _ hs
  induction t generalizing bits with
  | zero =>
    have hdiv : binaryValue (bits.take L) * s / 2 ^ L < s :=
      mul_div_two_pow_lt
        ((binaryValue_lt_two_pow _).trans_le
          (Nat.pow_le_pow_right (by decide) (List.length_take_le L bits))) hs
    simp only [bitChunks, divisionlessWhileLoop, BlockRejectionSpec.decodeTrials_succ,
      BlockRejectionSpec.decodeTrials_zero, divisionlessSpec, hdiv, ↓reduceDIte]
    by_cases hlt : binaryValue (bits.take L) * s % 2 ^ L < (2 ^ L - s) % s
    · have hls : binaryValue (bits.take L) * s % 2 ^ L < s := hlt.trans ht_lt
      simp [hlt, hls]
    · by_cases hls : binaryValue (bits.take L) * s % 2 ^ L < s <;> simp [hlt, hls]
  | succ t ih =>
    have hdiv : binaryValue (bits.take L) * s / 2 ^ L < s :=
      mul_div_two_pow_lt
        ((binaryValue_lt_two_pow _).trans_le
          (Nat.pow_le_pow_right (by decide) (List.length_take_le L bits))) hs
    dsimp only
    rw [BlockRejectionSpec.decodeTrials_succ, divisionlessSpec_width]
    simp only [bitChunks, divisionlessWhileLoop]
    change (if binaryValue (bits.take L) * s % 2 ^ L < (2 ^ L - s) % s then
        divisionlessWhileLoop L s ((2 ^ L - s) % s)
          (binaryValue ((bits.drop L).take L) * s)
          (binaryValue ((bits.drop L).take L) * s % 2 ^ L)
          (bitChunks L t ((bits.drop L).drop L))
      else if h : binaryValue (bits.take L) * s / 2 ^ L < s then
        (some ⟨binaryValue (bits.take L) * s / 2 ^ L, h⟩, 1)
      else (none, 1)).1 = _
    by_cases hlt : binaryValue (bits.take L) * s % 2 ^ L < (2 ^ L - s) % s
    · have hls : binaryValue (bits.take L) * s % 2 ^ L < s := hlt.trans ht_lt
      simp only [hlt, ↓reduceIte]
      have hat : (divisionlessSpec L s).attempt (bits.take L) = none := by
        simp [divisionlessSpec, hdiv, hls, hlt]
      rw [hat]
      exact ih (bits.drop L)
    · simp only [hlt, ↓reduceIte, hdiv, ↓reduceDIte]
      have hat :
          (divisionlessSpec L s).attempt (bits.take L) =
            some ⟨binaryValue (bits.take L) * s / 2 ^ L, hdiv⟩ := by
        by_cases hls : binaryValue (bits.take L) * s % 2 ^ L < s <;>
          simp [divisionlessSpec, hdiv, hls, hlt]
      rw [hat]

/-- Exact faithfulness of the `if l < s` fast-path guard (`main.tex:508-515`): for `0 < s ≤ 2^L`
and any bit string `bits`, the output of the instrumented Algorithm 5 (`divisionlessRun`) on `t`
consecutive `L`-bit words agrees identically with `(divisionlessSpec L s).decodeTrials t bits`.
-/
theorem divisionlessRun_fst_eq_decodeTrials {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L)
    (t : ℕ) (bits : List Bool) :
    (divisionlessRun L s (bitChunks L t bits)).1 =
      (divisionlessSpec L s).decodeTrials t bits := by
  cases t with
  | zero => simp [bitChunks, divisionlessRun]
  | succ t =>
    simp only [bitChunks, divisionlessRun]
    by_cases hls : binaryValue (bits.take L) * s % 2 ^ L < s
    · simp only [hls, ↓reduceIte]
      exact divisionlessWhileLoop_fst_eq hs hsle t bits
    · have hdiv : binaryValue (bits.take L) * s / 2 ^ L < s :=
        mul_div_two_pow_lt
          ((binaryValue_lt_two_pow _).trans_le
            (Nat.pow_le_pow_right (by decide) (List.length_take_le L bits))) hs
      simp only [hls, ↓reduceIte, BlockRejectionSpec.decodeTrials_succ, divisionlessSpec, hdiv,
        ↓reduceDIte]

/-- Probability of using zero non-power-of-two remainders in Algorithm 5 (`main.tex:543`):
over a uniform initial `L`-bit word, Algorithm 5 uses `0` remainders with probability
`(2^L - s) / 2^L`. -/
theorem divisionless_prob_zero_remainders {L s : ℕ} (hsle : s ≤ 2 ^ L) (xs : List ℕ) :
    ((PMF.uniformOfFintype (Fin (2 ^ L))).map
        (fun x : Fin (2 ^ L) => (divisionlessRun L s (x.val :: xs)).2)) 0 =
      ((2 ^ L - s : ℕ) : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [divisionlessRun_remainders_eq, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, div_eq_mul_inv]
  congr 1
  have hcongr :
      Finset.univ.filter
          (fun x : Fin (2 ^ L) => 0 = if (x.val * s) % 2 ^ L < s then 1 else 0) =
        Finset.univ.filter (fun x : Fin (2 ^ L) => s ≤ (x.val * s) % 2 ^ L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : (x.val * s) % 2 ^ L < s
    · simp [hlt, Nat.not_le.mpr hlt]
    · simp [hlt, Nat.le_of_not_lt hlt]
  exact congrArg Nat.cast (by rw [hcongr, card_fin_mul_mod_ge hsle])

/-- Probability of using exactly one non-power-of-two remainder in Algorithm 5 (`main.tex:544`):
over a uniform initial `L`-bit word, Algorithm 5 uses `1` remainder with probability `s / 2^L`. -/
theorem divisionless_prob_one_remainder {L s : ℕ} (hsle : s ≤ 2 ^ L) (xs : List ℕ) :
    ((PMF.uniformOfFintype (Fin (2 ^ L))).map
        (fun x : Fin (2 ^ L) => (divisionlessRun L s (x.val :: xs)).2)) 1 =
      (s : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [divisionlessRun_remainders_eq, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, div_eq_mul_inv]
  congr 1
  have hcongr :
      Finset.univ.filter
          (fun x : Fin (2 ^ L) => 1 = if (x.val * s) % 2 ^ L < s then 1 else 0) =
        Finset.univ.filter (fun x : Fin (2 ^ L) => (x.val * s) % 2 ^ L < s) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : (x.val * s) % 2 ^ L < s
    · simp [hlt]
    · simp [hlt]
  exact congrArg Nat.cast (by rw [hcongr, card_fin_mul_mod_lt hsle])

/-- Expected number of non-power-of-two remainder computations in Algorithm 5 (`main.tex:555`,
Table 1): for every `s ≤ 2^L`, the expected number of remainders equals `s / 2^L`. -/
theorem divisionless_expected_remainders {L s : ℕ} (hsle : s ≤ 2 ^ L) (xs : List ℕ) :
    ∑ x : Fin (2 ^ L),
        (PMF.uniformOfFintype (Fin (2 ^ L)) x).toReal *
          ((divisionlessRun L s (x.val :: xs)).2 : ℝ) =
      (s : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
  have hterm (x : Fin (2 ^ L)) :
      (PMF.uniformOfFintype (Fin (2 ^ L)) x).toReal *
          ((divisionlessRun L s (x.val :: xs)).2 : ℝ) =
        if (x.val * s) % 2 ^ L < s then (((2 ^ L : ℕ) : ℝ))⁻¹ else 0 := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, divisionlessRun_remainders_eq,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    card_fin_mul_mod_lt hsle, div_eq_mul_inv]

/-- Asymptotic small-interval behavior of Algorithm 5 (Table 1, `main.tex:555`): for any fixed `s`,
as `L → ∞` (`s ≪ 2^L`), the expected number of remainders `s / 2^L` converges to `0`. -/
theorem divisionless_expected_remainders_tendsto_zero (s : ℕ) :
    Tendsto (fun L : ℕ => (s : ℝ) / ((2 ^ L : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun L : ℕ => (s : ℝ) * (1 / 2 : ℝ) ^ L) atTop (𝓝 0) := by
    simpa using hhalf.const_mul (s : ℝ)
  refine hmul.congr fun L => ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

/-- Table 1 comparison (`main.tex:547-559`): for every `0 < s ≤ 2^L`, the expected remainders of
Algorithm 5 (`s / 2^L`), Algorithm 4 (`2^L / (2^L - (2^L mod s))`), and Algorithm 3 (`2`) satisfy
`s / 2^L ≤ 1 ≤ 2^L / (2^L - (2^L mod s)) < 2`, with strict inequality `s / 2^L < 1` whenever
`s < 2^L`. -/
theorem table1_expected_remainders_comparison {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    (s : ℝ) / ((2 ^ L : ℕ) : ℝ) ≤ 1 ∧
      1 ≤ (acceptProbReal L s)⁻¹ ∧
      (acceptProbReal L s)⁻¹ < 2 ∧
      (s < 2 ^ L → (s : ℝ) / ((2 ^ L : ℕ) : ℝ) < 1) := by
  have h2pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hmem := acceptProbReal_mem_unitInterval hs hsle
  have hpos := acceptProbReal_pos hs hsle
  refine ⟨?_, ?_, inv_acceptProbReal_lt_two hs hsle, ?_⟩
  · rw [div_le_one h2pos]
    exact_mod_cast hsle
  · exact one_le_inv₀ hpos |>.mpr hmem.2
  · intro hslt
    rw [div_lt_one h2pos]
    exact_mod_cast hslt

/-! ### Appendix A `BitVec` full-width multiplication equivalence (`main.tex:737-750`) -/

/-- Exact `2 * L`-bit unsigned multiplication equivalence for Appendix A (`main.tex:739-749`):
for `L`-bit unsigned integers `x, s : BitVec L`, extending to `2 * L` bits and multiplying
produces `x.toNat * s.toNat` without overflow, its low `L` bits equal `(x.toNat * s.toNat) % 2^L`,
and its high `L` bits equal `(x.toNat * s.toNat) / 2^L`. -/
theorem nearlydivisionless_bitVec_mul {L : ℕ} (x s : BitVec L) :
    let m : BitVec (2 * L) := x.setWidth (2 * L) * s.setWidth (2 * L)
    m.toNat = x.toNat * s.toNat ∧
      (m.setWidth L).toNat = (x.toNat * s.toNat) % 2 ^ L ∧
      ((m >>> L).setWidth L).toNat = (x.toNat * s.toNat) / 2 ^ L := by
  have hprod_lt : x.toNat * s.toNat < 2 ^ (2 * L) := by
    have hx := x.isLt
    have hs := s.isLt
    have hpow : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by
      rw [← pow_add, two_mul]
    rw [← hpow]
    exact Nat.mul_lt_mul'' hx hs
  have hx_ext : (x.setWidth (2 * L)).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]
    have hle : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (x.isLt.trans_le hle)
  have hs_ext : (s.setWidth (2 * L)).toNat = s.toNat := by
    rw [BitVec.toNat_setWidth]
    have hle : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (s.isLt.trans_le hle)
  have hm_toNat : (x.setWidth (2 * L) * s.setWidth (2 * L)).toNat = x.toNat * s.toNat := by
    rw [BitVec.toNat_mul, hx_ext, hs_ext, Nat.mod_eq_of_lt hprod_lt]
  refine ⟨hm_toNat, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, hm_toNat]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hm_toNat, Nat.shiftRight_eq_div_pow]
    have hdiv_lt : (x.toNat * s.toNat) / 2 ^ L < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
      rwa [hpow]
    exact Nat.mod_eq_of_lt hdiv_lt

/-! ### Non-vacuity witness on intended 64-bit parameters -/

/-- Intended-domain joint non-vacuity witness for Lemma 2 and Algorithm 5 at 64-bit word size
`L = 64`, `s = 1000`. -/
theorem divisionless_nonvacuity_64bit :
    (divisionlessSpec 64 1000).toDDGTree.Generates (PMF.uniformOfFintype (Fin 1000)) ∧
      ((PMF.uniformOfFintype (Fin (2 ^ 64))).map
          (fun x : Fin (2 ^ 64) => (divisionlessRun 64 1000 [x.val]).2)) 1 =
        (1000 : ℝ≥0∞) / ((2 ^ 64 : ℕ) : ℝ≥0∞) ∧
      (1000 : ℝ) / ((2 ^ 64 : ℕ) : ℝ) < 1 := by
  have hL : 0 < 64 := by decide
  have hs : 0 < 1000 := by decide
  have hsle : 1000 ≤ 2 ^ 64 := by decide
  have hslt : 1000 < 2 ^ 64 := by decide
  exact ⟨divisionlessSpec_generates hL hsle, divisionless_prob_one_remainder hsle [],
    (table1_expected_remainders_comparison hs hsle).2.2.2 hslt⟩

end Papers.arxiv_1805_10941
