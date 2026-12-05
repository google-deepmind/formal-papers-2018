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

public import Cslib.Probability.PMF
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Counting, Arithmetic Identities, and Geometric Trial Distribution

This module formalizes Section 2 (`sec:math`) and foundational arithmetic properties from
Sections 1, 3, and 4 of Daniel Lemire, *Fast Random Integer Generation in an Interval*
(`arXiv:1805.10941`).

## Main results

- `Papers.arxiv_1805_10941.card_mod_eq_Ico_int`,
  `Papers.arxiv_1805_10941.card_multiples_Ico_int`,
  `Papers.arxiv_1805_10941.card_mod_eq_Ico_nat`,
  `Papers.arxiv_1805_10941.card_multiples_Ico_nat`: Lemma 1 (`lemma:tech1`, `main.tex:242-243`),
  counting integers in `[a, b)` with a prescribed remainder modulo `s` when `s ∣ b - a`.
- `Papers.arxiv_1805_10941.card_fin_mod_eq` and
  `Papers.arxiv_1805_10941.naiveMod_unbiased_iff`: remainder multiplicity in `[0, 2^L)` and
  characterization of when naive modulo reduction is unbiased (`main.tex:188, 230-233`).
- `Papers.arxiv_1805_10941.powerOfTwo_div_unbiased`: exact division by `2^L / s` when
  `s ∣ 2^L` (`main.tex:299`).
- `Papers.arxiv_1805_10941.mul_div_two_pow_lt`,
  `Papers.arxiv_1805_10941.bitShift_eq_div_two_pow`,
  `Papers.arxiv_1805_10941.bitAnd_eq_mod_two_pow`,
  `Papers.arxiv_1805_10941.two_pow_sub_mod_eq`,
  `Papers.arxiv_1805_10941.bitVec_neg_umod_eq`: multiply-and-shift range, bit-operation
  identities, and unsigned-arithmetic threshold identity (`main.tex:203, 352, 452, 509, 718, 742`).
- `Papers.arxiv_1805_10941.geomOneBasedPMF`,
  `Papers.arxiv_1805_10941.geomOneBased_expectation_eq_inv`: 1-based geometric distribution
  and its mean `1 / p` (`main.tex:290`), built directly on `ProbabilityTheory.geometricMeasure`.
- `Papers.arxiv_1805_10941.acceptProbReal_gt_half`,
  `Papers.arxiv_1805_10941.inv_acceptProbReal_lt_two`: universal acceptance probability
  `p = 1 - (2^L mod s) / 2^L > 1 / 2` and expected word count `1 / p < 2` (`main.tex:336`).
-/

public section

open scoped ENNReal
open Cslib.Probability MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1805_10941

/-! ### Lemma 1: Remainders and multiples in an interval `[a, b)` -/

/-- Lemma 1 (`lemma:tech1`, `main.tex:242-243`, integer form): for any integers `a ≤ b`,
positive integer `s`, and remainder `r < s`, if `s` divides `b - a`, then there are exactly
`(b - a) / s` integers in `[a, b)` congruent to `r` modulo `s`. -/
theorem card_mod_eq_Ico_int {a b : ℤ} {s r : ℕ} (hab : a ≤ b) (hs : 0 < s) (hr : r < s)
    (hdvd : (s : ℤ) ∣ b - a) :
    (((Finset.Ico a b).filter (fun x : ℤ => x % (s : ℤ) = (r : ℤ))).card : ℤ) =
      (b - a) / (s : ℤ) := by
  obtain ⟨q, hq⟩ := hdvd
  have hsZ : (0 : ℤ) < s := Nat.cast_pos.mpr hs
  have hq0 : 0 ≤ q := by nlinarith
  obtain ⟨qn, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
  have hdiv : (b - a) / (s : ℤ) = (qn : ℤ) := by
    rw [hq, Int.mul_ediv_cancel_left _ hsZ.ne']
  rw [hdiv]
  suffices hcard : ((Finset.Ico a b).filter (fun x : ℤ => x % (s : ℤ) = (r : ℤ))).card = qn by
    exact_mod_cast hcard
  let shift : ℤ := ((r : ℤ) - a) % (s : ℤ)
  have hshift_nonneg : 0 ≤ shift := Int.emod_nonneg _ hsZ.ne'
  have hshift_lt : shift < (s : ℤ) := Int.emod_lt_of_pos _ hsZ
  have hbij :
      Finset.card ((Finset.Ico a b).filter (fun x : ℤ => x % (s : ℤ) = (r : ℤ))) =
        (Finset.range qn).card := by
    refine Finset.card_bij
      (fun x _ => ((x - a) / (s : ℤ)).toNat)
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_range]
      have hx0 : 0 ≤ (x - a) / (s : ℤ) := Int.ediv_nonneg (by omega) hsZ.le
      have hxlt : (x - a) / (s : ℤ) < (qn : ℤ) := by
        rw [Int.ediv_lt_iff_lt_mul hsZ]
        linarith
      omega
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      have h10 : 0 ≤ (x₁ - a) / (s : ℤ) := Int.ediv_nonneg (by omega) hsZ.le
      have h20 : 0 ≤ (x₂ - a) / (s : ℤ) := Int.ediv_nonneg (by omega) hsZ.le
      have hdiv_eq : (x₁ - a) / (s : ℤ) = (x₂ - a) / (s : ℤ) := by omega
      have hmod_eq : (x₁ - a) % (s : ℤ) = (x₂ - a) % (s : ℤ) := by
        rw [Int.sub_emod, hx₁.2, ← hx₂.2, ← Int.sub_emod]
      have hsub : x₁ - a = x₂ - a := by
        have e1 := Int.mul_ediv_add_emod (x₁ - a) (s : ℤ)
        have e2 := Int.mul_ediv_add_emod (x₂ - a) (s : ℤ)
        rw [← e1, ← e2, hdiv_eq, hmod_eq]
      linarith
    · simp only [Finset.mem_range] at hk
      refine ⟨a + (k : ℤ) * (s : ℤ) + shift, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        have h1 : (a + (k : ℤ) * (s : ℤ) + shift) % (s : ℤ) = (a + shift) % (s : ℤ) := by
          have : a + (k : ℤ) * (s : ℤ) + shift = (a + shift) + (s : ℤ) * (k : ℤ) := by ring
          rw [this, Int.add_mul_emod_self_left]
        rw [h1]
        have h2 : (a + ((r : ℤ) - a) % (s : ℤ)) % (s : ℤ) = (r : ℤ) % (s : ℤ) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          ring_nf
        rw [h2, Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)]
      · have hsub : a + (k : ℤ) * (s : ℤ) + shift - a = shift + (s : ℤ) * (k : ℤ) := by ring
        rw [hsub, Int.add_mul_ediv_left _ _ hsZ.ne', Int.ediv_eq_zero_of_lt hshift_nonneg hshift_lt]
        simp
  simpa using hbij

/-- Lemma 1 (`lemma:tech1`, `main.tex:242-243`, integer multiples specialization): for integers
`a ≤ b` and positive integer `s` dividing `b - a`, there are exactly `(b - a) / s` multiples
of `s` in `[a, b)`. -/
theorem card_multiples_Ico_int {a b : ℤ} {s : ℕ} (hab : a ≤ b) (hs : 0 < s)
    (hdvd : (s : ℤ) ∣ b - a) :
    (((Finset.Ico a b).filter (fun x : ℤ => (s : ℤ) ∣ x)).card : ℤ) =
      (b - a) / (s : ℤ) := by
  have hfilter :
      (Finset.Ico a b).filter (fun x : ℤ => (s : ℤ) ∣ x) =
        (Finset.Ico a b).filter (fun x : ℤ => x % (s : ℤ) = ((0 : ℕ) : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, Int.dvd_iff_emod_eq_zero, Nat.cast_zero]
  rw [hfilter]
  exact card_mod_eq_Ico_int hab hs hs hdvd

/-- Lemma 1 (`lemma:tech1`, `main.tex:242-243`, natural-number remainder form): for natural
numbers `a ≤ b`, positive `s`, and `r < s`, if `s ∣ b - a`, then there are exactly `(b - a) / s`
natural numbers in `[a, b)` with remainder `r` modulo `s`. -/
theorem card_mod_eq_Ico_nat {a b s r : ℕ} (hab : a ≤ b) (hs : 0 < s) (hr : r < s)
    (hdvd : s ∣ b - a) :
    ((Finset.Ico a b).filter (fun x : ℕ => x % s = r)).card = (b - a) / s := by
  have hcast_dvd : (s : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by omega⟩
  have hint := card_mod_eq_Ico_int (a := (a : ℤ)) (b := (b : ℤ)) (s := s) (r := r)
    (Int.ofNat_le.mpr hab) hs hr hcast_dvd
  have hcard_eq :
      ((Finset.Ico a b).filter (fun x : ℕ => x % s = r)).card =
        ((Finset.Ico (a : ℤ) (b : ℤ)).filter (fun x : ℤ => x % (s : ℤ) = (r : ℤ))).card := by
    refine Finset.card_bij
      (fun x _ => (x : ℤ))
      (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => Int.ofNat.inj h)
      (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact_mod_cast hx.2
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hy
      refine ⟨y.toNat, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hy0 : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
      have hmod : ((y.toNat % s : ℕ) : ℤ) = (r : ℤ) := by
        rw [Int.natCast_emod, hy0, hy.2]
      exact_mod_cast hmod
  have hdiv_cast : (((b - a) / s : ℕ) : ℤ) = ((b : ℤ) - (a : ℤ)) / (s : ℤ) := by
    rw [← Int.ofNat_sub hab, Int.natCast_ediv]
  omega

/-- Lemma 1 (`lemma:tech1`, `main.tex:242-243`, natural-number multiples form): for natural
numbers `a ≤ b` and positive `s` dividing `b - a`, there are exactly `(b - a) / s` multiples
of `s` in `[a, b)`. -/
theorem card_multiples_Ico_nat {a b s : ℕ} (hab : a ≤ b) (hs : 0 < s) (hdvd : s ∣ b - a) :
    ((Finset.Ico a b).filter (fun x : ℕ => s ∣ x)).card = (b - a) / s := by
  have hfilter :
      (Finset.Ico a b).filter (fun x : ℕ => s ∣ x) =
        (Finset.Ico a b).filter (fun x : ℕ => x % s = 0) := by
    ext x
    simp [Nat.dvd_iff_mod_eq_zero]
  rw [hfilter]
  exact card_mod_eq_Ico_nat hab hs hs hdvd

/-! ### Remainder distribution in `[0, 2^L)`, naive modulo bias, and power-of-two division -/

/-- Exact count of `L`-bit integers `x ∈ [0, 2^L)` with `x % s = r` (`main.tex:230-233`):
each remainder `r < 2^L % s` occurs `2^L / s + 1` times, while each remainder
`2^L % s ≤ r < s` occurs `2^L / s` times. -/
theorem card_fin_mod_eq (L s r : ℕ) (hs : 0 < s) (hr : r < s) :
    (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % s = r)).card =
      2 ^ L / s + if r < 2 ^ L % s then 1 else 0 := by
  let M : ℕ := 2 ^ L - 2 ^ L % s
  have hMle : M ≤ 2 ^ L := Nat.sub_le _ _
  have hMdvd : s ∣ M - 0 := by
    simp only [Nat.sub_zero, M]
    exact ⟨2 ^ L / s, by have := Nat.div_add_mod (2 ^ L) s; omega⟩
  have hMdiv : M / s = 2 ^ L / s := by
    have hEq : M = s * (2 ^ L / s) := by
      have := Nat.div_add_mod (2 ^ L) s
      omega
    rw [hEq, Nat.mul_div_cancel_left _ hs]
  have hrange :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % s = r)).card =
        ((Finset.Ico 0 (2 ^ L)).filter (fun x : ℕ => x % s = r)).card := by
    refine Finset.card_bij
      (fun x _ => x.val)
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [hx])
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    exact ⟨⟨y, hy.1.2⟩, by simp [hy.2], rfl⟩
  rw [hrange]
  have hsplit : Finset.Ico 0 (2 ^ L) = Finset.Ico 0 M ∪ Finset.Ico M (2 ^ L) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M) hMle).symm
  have hdisj : Disjoint (Finset.Ico 0 M) (Finset.Ico M (2 ^ L)) :=
    Finset.Ico_disjoint_Ico_consecutive 0 M (2 ^ L)
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  have hfirst : ((Finset.Ico 0 M).filter (fun x : ℕ => x % s = r)).card = 2 ^ L / s := by
    rw [card_mod_eq_Ico_nat (Nat.zero_le M) hs hr hMdvd, Nat.sub_zero, hMdiv]
  have htail :
      ((Finset.Ico M (2 ^ L)).filter (fun x : ℕ => x % s = r)).card =
        if r < 2 ^ L % s then 1 else 0 := by
    have hMmod : M % s = 0 := by
      rw [← Nat.dvd_iff_mod_eq_zero]
      simpa using hMdvd
    split_ifs with hlt
    · have hsingle : (Finset.Ico M (2 ^ L)).filter (fun x : ℕ => x % s = r) = {M + r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxr⟩
          have hrem : (x - M) % s = r := by
            have h1 : x = M + (x - M) := (Nat.add_sub_cancel' hx1).symm
            rw [h1, Nat.add_mod, hMmod, Nat.zero_add, Nat.mod_mod] at hxr
            exact hxr
          have hlt' : x - M < s := by
            have : 2 ^ L % s < s := Nat.mod_lt _ hs
            omega
          rw [Nat.mod_eq_of_lt hlt'] at hrem
          omega
        · rintro rfl
          have hmod_le : 2 ^ L % s ≤ 2 ^ L := Nat.mod_le _ _
          refine ⟨⟨by omega, by dsimp only [M]; omega⟩, ?_⟩
          rw [Nat.add_mod, hMmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      rw [hsingle, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxr
      simp only [Finset.mem_Ico] at hx
      have h1 : x = M + (x - M) := (Nat.add_sub_cancel' hx.1).symm
      rw [h1, Nat.add_mod, hMmod, Nat.zero_add, Nat.mod_mod] at hxr
      have hlt' : x - M < 2 ^ L % s := by omega
      have hlt_s : x - M < s := hlt'.trans (Nat.mod_lt _ hs)
      rw [Nat.mod_eq_of_lt hlt_s] at hxr
      omega
  rw [hfirst, htail]

/-- Naive modulo reduction `x ↦ x mod s` from a uniform `L`-bit integer in `[0, 2^L)` is
unbiased on `[0, s)` if and only if `s` divides `2^L` (`main.tex:188, 230-233`). -/
theorem naiveMod_unbiased_iff (L s : ℕ) [NeZero s] :
    (PMF.uniformOfFintype (Fin (2 ^ L))).map (fun x : Fin (2 ^ L) =>
        (⟨x.val % s, Nat.mod_lt x.val (NeZero.pos s)⟩ : Fin s)) =
      PMF.uniformOfFintype (Fin s) ↔ s ∣ 2 ^ L := by
  have hs : 0 < s := NeZero.pos s
  have happly (y : Fin s) :
      ((PMF.uniformOfFintype (Fin (2 ^ L))).map
          (fun x : Fin (2 ^ L) => (⟨x.val % s, Nat.mod_lt x.val hs⟩ : Fin s))) y =
        ((2 ^ L / s + if y.val < 2 ^ L % s then 1 else 0 : ℕ) : ℝ≥0∞) *
          ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
    classical
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite,
      Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    have hcongr :
        Finset.univ.filter (fun x : Fin (2 ^ L) => y = ⟨x.val % s, Nat.mod_lt x.val hs⟩) =
          Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % s = y.val) := by
      ext x
      simp [Fin.ext_iff, eq_comm]
    rw [hcongr, card_fin_mod_eq L s y.val hs y.isLt]
  constructor
  · intro heq
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hmod
    have h0lt : 0 < 2 ^ L % s := Nat.pos_of_ne_zero hmod
    have hmod_lt : 2 ^ L % s < s := Nat.mod_lt _ hs
    have hy0 := congrArg (fun p : PMF (Fin s) => p ⟨0, hs⟩) heq
    have hy1 := congrArg (fun p : PMF (Fin s) => p ⟨2 ^ L % s, hmod_lt⟩) heq
    rw [happly, PMF.uniformOfFintype_apply] at hy0 hy1
    have h01 :
        ((2 ^ L / s + 1 : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ =
          ((2 ^ L / s : ℕ) : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
      simpa [h0lt] using hy0.trans hy1.symm
    have hinv_ne0 : ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hinv_ne_top : ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity))
    have hnat : ((2 ^ L / s + 1 : ℕ) : ℝ≥0∞) = ((2 ^ L / s : ℕ) : ℝ≥0∞) :=
      (ENNReal.mul_left_inj hinv_ne0 hinv_ne_top).mp h01
    have : 2 ^ L / s + 1 = 2 ^ L / s := Nat.cast_injective hnat
    omega
  · intro hdvd
    ext y
    rw [happly, PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hmod0 : 2 ^ L % s = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    simp only [hmod0, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    set q := 2 ^ L / s
    have hpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hs
    have hmul : s * q = 2 ^ L := Nat.mul_div_cancel' hdvd
    rw [← hmul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hs.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _),
      mul_one]

/-- Helper bound: if `s ∣ 2^L` and `x < 2^L`, then `x / (2^L / s) < s`. -/
theorem div_two_pow_div_lt {L s x : ℕ} (hs : 0 < s) (hdvd : s ∣ 2 ^ L) (hx : x < 2 ^ L) :
    x / (2 ^ L / s) < s := by
  have hpos : 0 < 2 ^ L / s := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hs
  rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_div_cancel' hdvd]
  exact hx

/-- When `s` divides `2^L` (a power of two), dividing a uniform `L`-bit integer `x ∈ [0, 2^L)`
by `2^L / s` produces a uniform integer in `[0, s)` (`main.tex:299`). -/
theorem powerOfTwo_div_unbiased (L s : ℕ) [NeZero s] (hdvd : s ∣ 2 ^ L) :
    (PMF.uniformOfFintype (Fin (2 ^ L))).map
        (fun x : Fin (2 ^ L) =>
          (⟨x.val / (2 ^ L / s), div_two_pow_div_lt (NeZero.pos s) hdvd x.isLt⟩ : Fin s)) =
      PMF.uniformOfFintype (Fin s) := by
  have hs : 0 < s := NeZero.pos s
  have hpos : 0 < 2 ^ L / s := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hs
  have hmul : (2 ^ L / s) * s = 2 ^ L := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  ext y
  classical
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_zero, add_zero]
  have hcongr :
      Finset.univ.filter (fun x : Fin (2 ^ L) =>
          y = ⟨x.val / (2 ^ L / s), div_two_pow_div_lt hs hdvd x.isLt⟩) =
        Finset.univ.filter (fun x : Fin (2 ^ L) => x.val / (2 ^ L / s) = y.val) := by
    ext x
    simp [Fin.ext_iff, eq_comm]
  rw [hcongr]
  have hcard :
      (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val / (2 ^ L / s) = y.val)).card =
        2 ^ L / s := by
    have hbij :
        (Finset.univ.filter (fun x : Fin (2 ^ L) => x.val / (2 ^ L / s) = y.val)).card =
          (Finset.range (2 ^ L / s)).card := by
      refine Finset.card_bij
        (fun x _ => x.val % (2 ^ L / s))
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x.val hpos))
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun r hr => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        apply Fin.ext
        have e1 := Nat.div_add_mod x₁.val (2 ^ L / s)
        have e2 := Nat.div_add_mod x₂.val (2 ^ L / s)
        rw [hx₁] at e1
        rw [hx₂] at e2
        omega
      · simp only [Finset.mem_range] at hr
        have hlt : y.val * (2 ^ L / s) + r < 2 ^ L := by
          have : (y.val + 1) * (2 ^ L / s) ≤ s * (2 ^ L / s) :=
            Nat.mul_le_mul_right _ y.isLt
          nlinarith [Nat.mul_div_cancel' hdvd]
        refine ⟨⟨y.val * (2 ^ L / s) + r, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_comm y.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm y.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simpa using hbij
  rw [hcard]
  set q := 2 ^ L / s
  have hmul' : q * s = 2 ^ L := hmul
  rw [← hmul', Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hpos.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _),
    one_mul]

/-! ### Multiply-and-shift range and bit-level arithmetic identities -/

/-- For any `x ∈ [0, 2^L)` and `s > 0`, the multiply-and-shift value `(x * s) / 2^L` lies in
`[0, s)` (`main.tex:203, 468-469`). -/
theorem mul_div_two_pow_lt {L x s : ℕ} (hx : x < 2 ^ L) (hs : 0 < s) :
    (x * s) / 2 ^ L < s := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rw [Nat.mul_comm s (2 ^ L)]
  exact Nat.mul_lt_mul_of_pos_right hx hs

/-- Logical right shift by `k` bits equals integer division by `2^k` (`main.tex:452`). -/
theorem bitShift_eq_div_two_pow (x k : ℕ) : x >>> k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

/-- Bitwise AND with `2^k - 1` equals the remainder modulo `2^k` (`main.tex:452`). -/
theorem bitAnd_eq_mod_two_pow (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

/-- Unsigned subtraction threshold identity (`main.tex:352, 509`): for `0 < s ≤ 2^L`,
`(2^L - s) % s = 2^L % s`. -/
theorem two_pow_sub_mod_eq {L s : ℕ} (hs : s ≤ 2 ^ L) :
    (2 ^ L - s) % s = 2 ^ L % s := by
  have h : 2 ^ L = (2 ^ L - s) + s := (Nat.sub_add_cancel hs).symm
  conv_rhs => rw [h]
  rw [Nat.add_mod_right]

/-- Machine-word unsigned negation threshold identity (`main.tex:718, 742`): for an `L`-bit
unsigned integer `s` with `0 < s.toNat`, `((-s) % s).toNat = 2^L % s.toNat`. -/
theorem bitVec_neg_umod_eq {L : ℕ} (s : BitVec L) (hs : 0 < s.toNat) :
    ((-s) % s).toNat = 2 ^ L % s.toNat := by
  rw [BitVec.toNat_umod, BitVec.toNat_neg]
  have hlt : 2 ^ L - s.toNat < 2 ^ L := by omega
  rw [Nat.mod_eq_of_lt hlt]
  exact two_pow_sub_mod_eq s.isLt.le

/-! ### Universal acceptance probability `p = 1 - (2^L mod s) / 2^L > 1 / 2` -/

/-- Single-trial acceptance probability `p = 1 - (2^L mod s) / 2^L` as a real number
(`main.tex:336, 443`). -/
noncomputable def acceptProbReal (L s : ℕ) : ℝ :=
  1 - ((2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ)

/-- Formula for `acceptProbReal L s` as `1 - (2^L % s) / 2^L`. -/
theorem acceptProbReal_eq_one_sub (L s : ℕ) :
    acceptProbReal L s = 1 - ((2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
  rfl

/-- Single-trial acceptance probability `p = (2^L - (2^L mod s)) / 2^L` in `ℝ≥0∞`. -/
noncomputable def acceptProbENNReal (L s : ℕ) : ℝ≥0∞ :=
  ((2 ^ L - 2 ^ L % s : ℕ) : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞)

/-- Formula for `acceptProbENNReal L s` as `(2^L - 2^L % s) / 2^L`. -/
theorem acceptProbENNReal_eq_div (L s : ℕ) :
    acceptProbENNReal L s = ((2 ^ L - 2 ^ L % s : ℕ) : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
  rfl

/-- Equivalent fractional form `acceptProbReal L s = (2^L - 2^L % s) / 2^L`. -/
theorem acceptProbReal_eq_div (L s : ℕ) :
    acceptProbReal L s = ((2 ^ L - 2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
  unfold acceptProbReal
  have hle : 2 ^ L % s ≤ 2 ^ L := Nat.mod_le _ _
  have h2pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  rw [Nat.cast_sub hle]
  field_simp [h2pos.ne']

/-- Exact divisibility bound: for `0 < s ≤ 2^L`, `2 * (2^L % s) < 2^L`. -/
theorem two_mul_mod_two_pow_lt {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    2 * (2 ^ L % s) < 2 ^ L := by
  by_cases hhalf : 2 * s ≤ 2 ^ L
  · have hmod : 2 ^ L % s < s := Nat.mod_lt _ hs
    omega
  · have hq : 2 ^ L / s = 1 := by
      have h1 : 1 ≤ 2 ^ L / s := Nat.div_pos hsle hs
      have h2 : 2 ^ L / s < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdivmod := Nat.div_add_mod (2 ^ L) s
    rw [hq, mul_one] at hdivmod
    omega

/-- For any `0 < s ≤ 2^L`, the acceptance probability strictly exceeds `1 / 2`
(`main.tex:336`). -/
theorem acceptProbReal_gt_half {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    (1 / 2 : ℝ) < acceptProbReal L s := by
  rw [acceptProbReal_eq_div]
  have h2pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hbound : 2 * (2 ^ L % s) < 2 ^ L := two_mul_mod_two_pow_lt hs hsle
  have hle : 2 ^ L % s ≤ 2 ^ L := Nat.mod_le _ _
  rw [div_lt_div_iff₀ (by norm_num) h2pos, one_mul, Nat.cast_sub hle]
  have hcast : (2 : ℝ) * ((2 ^ L % s : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hbound
  linarith

/-- For any `0 < s ≤ 2^L`, the acceptance probability lies in `(0, 1]`. -/
theorem acceptProbReal_mem_unitInterval {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    acceptProbReal L s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by linarith [acceptProbReal_gt_half hs hsle], ?_⟩
  unfold acceptProbReal
  have hnn : (0 : ℝ) ≤ ((2 ^ L % s : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ) := by positivity
  linarith

/-- For any `0 < s ≤ 2^L`, the acceptance probability is strictly positive. -/
theorem acceptProbReal_pos {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    0 < acceptProbReal L s := by
  linarith [acceptProbReal_gt_half hs hsle]

/-- Package `acceptProbReal L s` as a `unitInterval` element for `0 < s ≤ 2^L`. -/
noncomputable def acceptProbUnit {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) : unitInterval :=
  ⟨acceptProbReal L s, acceptProbReal_mem_unitInterval hs hsle⟩

/-- Coercion of `acceptProbUnit` to `ℝ` equals `acceptProbReal`. -/
@[simp]
theorem coe_acceptProbUnit {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    ((acceptProbUnit hs hsle : unitInterval) : ℝ) = acceptProbReal L s := by
  rfl

/-- The `unitInterval`-valued acceptance probability is nonzero for `0 < s ≤ 2^L`. -/
theorem acceptProbUnit_ne_zero {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    acceptProbUnit hs hsle ≠ 0 := by
  intro h
  have h0 : acceptProbReal L s = 0 := congrArg Subtype.val h
  linarith [acceptProbReal_pos hs hsle]

/-- Compatibility between `acceptProbENNReal` and `acceptProbReal`. -/
theorem acceptProbENNReal_eq_ofReal (L s : ℕ) :
    acceptProbENNReal L s = ENNReal.ofReal (acceptProbReal L s) := by
  rw [acceptProbReal_eq_div, acceptProbENNReal,
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Expected number of random words `1 / p` equals `2^L / (2^L - (2^L mod s))`
(`main.tex:336, 443, 540`). -/
theorem inv_acceptProbReal_eq_div (L s : ℕ) :
    (acceptProbReal L s)⁻¹ = ((2 ^ L : ℕ) : ℝ) / ((2 ^ L - 2 ^ L % s : ℕ) : ℝ) := by
  rw [acceptProbReal_eq_div, inv_div]

/-- Expected number of random words `1 / p` is strictly less than `2` irrespective of
`s ∈ [1, 2^L]` (`main.tex:336`). -/
theorem inv_acceptProbReal_lt_two {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    (acceptProbReal L s)⁻¹ < 2 := by
  have hp : (1 / 2 : ℝ) < acceptProbReal L s := acceptProbReal_gt_half hs hsle
  have hp0 : 0 < acceptProbReal L s := by linarith
  rw [inv_lt_iff_one_lt_mul₀ hp0]
  linarith

/-- Expected number of random words in `ℝ≥0∞` equals `2^L / (2^L - 2^L % s)` and is
strictly less than `2`. -/
theorem inv_acceptProbENNReal_lt_two {L s : ℕ} (hs : 0 < s) (hsle : s ≤ 2 ^ L) :
    (acceptProbENNReal L s)⁻¹ < 2 := by
  rw [acceptProbENNReal_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (acceptProbReal_pos hs hsle)]
  have hlt := inv_acceptProbReal_lt_two hs hsle
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt

/-! ### 1-based geometric distribution and its mean `1 / p` (`main.tex:290`) -/

/-- The 1-based geometric distribution with success probability `p ∈ (0, 1]` taking value
`k ∈ {1, 2, ...}` with probability `(1 - p) ^ (k - 1) * p` (`main.tex:290`), defined directly
by shifting Mathlib's `ProbabilityTheory.geometricMeasure`. -/
noncomputable def geomOneBasedPMF (p : unitInterval) : PMF ℕ :=
  ((ProbabilityTheory.geometricMeasure p).toPMF).map (· + 1)

/-- Probability mass of `geomOneBasedPMF` at `0` is `0`. -/
@[simp]
theorem geomOneBasedPMF_apply_zero (p : unitInterval) :
    geomOneBasedPMF p 0 = 0 := by
  unfold geomOneBasedPMF
  rw [PMF.map_apply]
  simp

/-- Probability mass of `geomOneBasedPMF` at `k + 1` is `(1 - p) ^ k * p` for `p ≠ 0`
(`main.tex:290`). -/
theorem geomOneBasedPMF_apply_succ (p : unitInterval) (hp : p ≠ 0) (k : ℕ) :
    geomOneBasedPMF p (k + 1) = ENNReal.ofReal ((1 - (p : ℝ)) ^ k * (p : ℝ)) := by
  unfold geomOneBasedPMF
  rw [PMF.map_apply, tsum_eq_single k]
  · simp [Measure.toPMF_apply, ProbabilityTheory.geometricMeasure_singleton hp]
  · intro n hn
    simp [hn.symm]

/-- Real-valued probability mass of `geomOneBasedPMF` at `k + 1` (`main.tex:290`). -/
theorem geomOneBasedPMF_toReal_succ (p : unitInterval) (hp : p ≠ 0) (k : ℕ) :
    (geomOneBasedPMF p (k + 1)).toReal = (1 - (p : ℝ)) ^ k * (p : ℝ) := by
  rw [geomOneBasedPMF_apply_succ p hp k,
    ENNReal.toReal_ofReal (ProbabilityTheory.geometricMeasure_nonneg p k)]

/-- The mean of the 1-based geometric distribution with success probability `p ≠ 0` is `1 / p`
(`main.tex:290`). -/
theorem geomOneBased_expectation_eq_inv (p : unitInterval) (hp : p ≠ 0) :
    ∑' k : ℕ, (k : ℝ) * (geomOneBasedPMF p k).toReal = (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hp_le : (p : ℝ) ≤ 1 := p.2.2
  set q : ℝ := 1 - (p : ℝ)
  have hq_nonneg : 0 ≤ q := by linarith
  have hq_lt : q < 1 := by linarith
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_nonneg]
    exact hq_lt
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hq_norm
  have h0 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq_nonneg hq_lt
  have hsum_succ :
      HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (geomOneBasedPMF p (n + 1)).toReal) (p : ℝ)⁻¹ := by
    have hadd := (h1.add h0).mul_right (p : ℝ)
    have hval : (q / (1 - q) ^ 2 + (1 - q)⁻¹) * (p : ℝ) = (p : ℝ)⁻¹ := by
      have h1q : 1 - q = (p : ℝ) := by simp [q]
      rw [h1q]
      field_simp [hp_pos.ne']
      simp [q]
    rw [hval] at hadd
    refine hadd.congr_fun fun n => ?_
    rw [geomOneBasedPMF_toReal_succ p hp n]
    push_cast
    ring
  have hsum0 : Summable (fun k : ℕ => (k : ℝ) * (geomOneBasedPMF p k).toReal) :=
    (summable_nat_add_iff 1).mp hsum_succ.summable
  rw [hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact hsum_succ.tsum_eq

/-! ### Non-vacuity witness on intended 32-bit and 64-bit parameters -/

/-- Intended-domain non-vacuity witness for Lemma 1 and the acceptance probability bound at
32-bit word size `L = 32`, `s = 100`. -/
theorem modularCounting_nonvacuity_32bit :
    (1 / 2 : ℝ) < acceptProbReal 32 100 ∧ (acceptProbReal 32 100)⁻¹ < 2 ∧
      ((Finset.Ico 0 (2 ^ 32 - 2 ^ 32 % 100)).filter (fun x : ℕ => x % 100 = 7)).card =
        2 ^ 32 / 100 := by
  have hs : 0 < 100 := by decide
  have hsle : 100 ≤ 2 ^ 32 := by decide
  refine ⟨acceptProbReal_gt_half hs hsle, inv_acceptProbReal_lt_two hs hsle, ?_⟩
  have hdvd : 100 ∣ 2 ^ 32 - 2 ^ 32 % 100 - 0 := by decide
  have h := card_mod_eq_Ico_nat (Nat.zero_le _) hs (by decide : 7 < 100) hdvd
  simpa using h

end Papers.arxiv_1805_10941
