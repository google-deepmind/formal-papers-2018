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

public import Papers.arxiv_1811_01248.SuccinctBitVectorTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense-Regime Succinct Bitvector Encoder and Compositional Layout

This module defines the self-delimiting Regime-1 succinct bitvector encoder `encodeDense`
(combining a small-scale flat-table branch with the large-scale `r`-ary Four-Russians superblock
and 3-level select-block tree branch), and proves exact `HasSlice` layout framing and 3-level
select-tree predecessor-search correctness.

## Main definitions

* `Papers.arxiv_1811_01248.selPos`: totalized 1-based `select1` position.
* `Papers.arxiv_1811_01248.denseIsSmall`: regime cutoff (`n = 0 ∨ M_ref = 0 ∨ log₂ M_ref < 2^26`).
* `Papers.arxiv_1811_01248.encodeDenseSmall`: flat-table encoder for the small branch.
* `Papers.arxiv_1811_01248.encodeDenseSelTree`: fixed-size 3-level `r`-ary capped prefix-sum
  tree for dense select-blocks.
* `Papers.arxiv_1811_01248.encodeDenseLarge`, `encodeDense`: large-scale and unified Regime-1
  encoders.
* `Papers.arxiv_1811_01248.DenseSmallLayout`, `DenseLargeLayout`: compositional `HasSlice`
  framing structures for Word-RAM query evaluation.

## Main results

* `Papers.arxiv_1811_01248.sparseSelBlocks_length_mul_le`: exact telescoping bound
  `(sparseSelBlocks p f).length * p.r ^ 3 ≤ n / p.S_top`.
* `Papers.arxiv_1811_01248.denseSelTree_pred_digits`: exact 3-level `predSearch` recovery of
  base-`r` superblock digits inside a dense select-block.
* `Papers.arxiv_1811_01248.denseSmallLayout_of_hasSlice`, `denseLargeLayout_of_hasSlice`:
  framing extraction from any outer bit-arena `HasSlice`.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Totalized `select1` position and monotonicity -/

/-- Totalized 1-based `select1` position (returns `0` when out of range). -/
def selPos {n : ℕ} (f : Fin n → Bool) (k : ℕ) : ℕ :=
  ((select1 f k).map Fin.val).getD 0

/-- For every `1 ≤ k ≤ popcount f`, `select1 f k` succeeds. -/
theorem select1_exists_of_le {n : ℕ} (f : Fin n → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) :
    ∃ x : Fin n, select1 f k = some x := by
  have hk2' : k ≤ slicePopcount f 0 n := by rwa [slicePopcount_zero_full f le_rfl]
  obtain ⟨x, _, hfull⟩ := select1_bitSlice f 0 n k hk1 hk2'
  have h0 : slicePopcount f 0 0 = 0 :=
    Nat.eq_zero_of_le_zero ((slicePopcount_le_min f 0 0).trans (min_le_left _ _))
  rw [h0, Nat.zero_add] at hfull
  exact ⟨⟨0 + x.val, by have := x.isLt; omega⟩, hfull⟩

/-- Within range `1 ≤ k ≤ popcount f`, `selPos f k < n`. -/
theorem selPos_lt {n : ℕ} (f : Fin n → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) :
    selPos f k < n := by
  obtain ⟨x, hx⟩ := select1_exists_of_le f hk1 hk2
  simp [selPos, hx]

/-- Within range `1 ≤ k ≤ popcount f`, `select1 f k = some ⟨selPos f k, ...⟩`. -/
theorem select1_eq_some_selPos {n : ℕ} (f : Fin n → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) :
    select1 f k = some ⟨selPos f k, selPos_lt f hk1 hk2⟩ := by
  obtain ⟨x, hx⟩ := select1_exists_of_le f hk1 hk2
  have hval : selPos f k = x.val := by simp [selPos, hx]
  simpa [Fin.ext_iff, hval] using hx

/-- Monotonicity of `selPos` on `[1, popcount f]`. -/
theorem selPos_mono {n : ℕ} (f : Fin n → Bool) {k₁ k₂ : ℕ}
    (h1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ popcount f) :
    selPos f k₁ ≤ selPos f k₂ := by
  obtain ⟨x₁, hx₁⟩ := select1_exists_of_le f h1 (h12.trans h2)
  obtain ⟨x₂, hx₂⟩ := select1_exists_of_le f (h1.trans h12) h2
  have hval₁ : selPos f k₁ = x₁.val := by simp [selPos, hx₁]
  have hval₂ : selPos f k₂ = x₂.val := by simp [selPos, hx₂]
  rw [hval₁, hval₂]
  have hp₁ := (select1_eq_some_iff f k₁ x₁).mp hx₁
  have hp₂ := (select1_eq_some_iff f k₂ x₂).mp hx₂
  by_contra hlt
  push Not at hlt
  have hstrict : rank1 f x₂.val < rank1 f x₁.val := rank1_strictMono_on_ones f hlt hp₁.1
  omega

/-- Strict rank-vs-position bridge: if `pos ≤ selPos f k` then `slicePopcount f 0 pos < k`. -/
theorem slicePopcount_lt_of_le_selPos {n : ℕ} (f : Fin n → Bool) {k pos : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) (hle : pos ≤ selPos f k) :
    slicePopcount f 0 pos < k := by
  obtain ⟨x, hx⟩ := select1_exists_of_le f hk1 hk2
  have hval : selPos f k = x.val := by simp [selPos, hx]
  have hp := (select1_eq_some_iff f k x).mp hx
  rw [slicePopcount_eq_card, ← hp.2, rank1_eq_card_filter]
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Nat.zero_add] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro hsub
    have hx_mem : x ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ x.val ∧ f i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hp.1⟩
    have hx_in := hsub hx_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_in
    omega

/-- Upper rank-vs-position bridge: if `selPos f k < pos` then `k ≤ slicePopcount f 0 pos`. -/
theorem le_slicePopcount_of_selPos_lt {n : ℕ} (f : Fin n → Bool) {k pos : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f) (hlt : selPos f k < pos) :
    k ≤ slicePopcount f 0 pos := by
  obtain ⟨x, hx⟩ := select1_exists_of_le f hk1 hk2
  have hval : selPos f k = x.val := by simp [selPos, hx]
  have hp := (select1_eq_some_iff f k x).mp hx
  rw [slicePopcount_eq_card, ← hp.2, rank1_eq_card_filter]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Nat.zero_add] at hi ⊢
  exact ⟨by omega, hi.2⟩

/-! ## Header geometry and small-branch flat-table encoder -/

/-- Fixed number of `B_ptr`-bit header words shared by both Regime-1 branches. -/
def denseHeaderLen : ℕ := 24

/-- Predicate selecting the finite small-scale flat-table branch. -/
def denseIsSmall (n M_ref : ℕ) : Bool :=
  decide (n = 0 ∨ M_ref = 0 ∨ Nat.log 2 M_ref < denseThresholdL)

/-- Pointer width used in the small-scale branch. -/
def smallBptr (n : ℕ) : ℕ :=
  2 * Nat.log 2 (n + 16) + 12

/-- Flat-table encoder for the small-scale branch (`header[0] = 1`). -/
def encodeDenseSmall {n : ℕ} (f : Fin n → Bool) : List Bool :=
  let hb := denseHb n
  let B_ptr := smallBptr n
  let offRankArr := hb + denseHeaderLen * B_ptr
  let rankArr := encodeArray B_ptr ((List.range n).map fun i => rank1 f i)
  let offSelArr := offRankArr + rankArr.length
  let selArr := encodeArray B_ptr ((List.range (popcount f + 1)).map fun k => selPos f k)
  let hdr := [1, n, offRankArr, offSelArr] ++ List.replicate 20 0
  encodeNat hb B_ptr ++ encodeArray B_ptr hdr ++ rankArr ++ selArr

/-- Maximum length `n` reachable inside the small-scale branch under `n ≤ M_ref * (L+2)^18`. -/
def denseSmallNMax : ℕ :=
  2 ^ denseThresholdL * (denseThresholdL + 2) ^ 18

/-- Universal finite additive constant bounding `encodeDenseSmall` whenever `denseIsSmall` holds. -/
def denseSmallConst : ℕ :=
  denseHb denseSmallNMax + (2 * denseSmallNMax + 26) * smallBptr denseSmallNMax + 16

theorem denseHb_mono {a b : ℕ} (hab : a ≤ b) : denseHb a ≤ denseHb b := by
  rw [denseHb_eq, denseHb_eq]
  have h1 : Nat.log 2 (a + 16) ≤ Nat.log 2 (b + 16) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (4 * Nat.log 2 (a + 16) + 64) ≤ Nat.log 2 (4 * Nat.log 2 (b + 16) + 64) :=
    Nat.log_mono_right (by omega)
  omega

theorem smallBptr_mono {a b : ℕ} (hab : a ≤ b) : smallBptr a ≤ smallBptr b := by
  dsimp [smallBptr]
  have h1 : Nat.log 2 (a + 16) ≤ Nat.log 2 (b + 16) := Nat.log_mono_right (by omega)
  omega

theorem denseHb_le_w {n w : ℕ} (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    denseHb n ≤ w := by
  have hlog4 : 4 ≤ Nat.log 2 (n + 16) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hpow : 2 ^ (4 * Nat.log 2 (n + 16) + 6) ≤ 2 ^ w := by
    have hle : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
    have h4 : (2 ^ Nat.log 2 (n + 16)) ^ 4 ≤ (n + 16) ^ 4 := Nat.pow_le_pow_left hle 4
    have heq : 2 ^ (4 * Nat.log 2 (n + 16) + 6) = 64 * (2 ^ Nat.log 2 (n + 16)) ^ 4 := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 4 _]; ring
    rw [heq]; exact (Nat.mul_le_mul_left 64 h4).trans hw
  have h4w : 4 * Nat.log 2 (n + 16) + 6 ≤ w :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have haux : ∀ x, 4 ≤ x → 4 * x + 64 < 2 ^ (4 * x + 4) := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hx4 : x = 3
      · subst hx4; norm_num
      · have hih := ih (by omega)
        have hstep : 2 ^ (4 * (x + 1) + 4) = 16 * 2 ^ (4 * x + 4) := by
          have : 4 * (x + 1) + 4 = (4 * x + 4) + 4 := by omega
          rw [this, Nat.pow_add]; ring
        omega
  have hlt := haux (Nat.log 2 (n + 16)) hlog4
  have hloglt : Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) < 4 * Nat.log 2 (n + 16) + 4 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
  rw [denseHb_eq]; omega

theorem smallBptr_le_w {n w : ℕ} (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    smallBptr n ≤ w := by
  have hlog4 : 4 ≤ Nat.log 2 (n + 16) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hpow : 2 ^ (4 * Nat.log 2 (n + 16) + 6) ≤ 2 ^ w := by
    have hle : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
    have h4 : (2 ^ Nat.log 2 (n + 16)) ^ 4 ≤ (n + 16) ^ 4 := Nat.pow_le_pow_left hle 4
    have heq : 2 ^ (4 * Nat.log 2 (n + 16) + 6) = 64 * (2 ^ Nat.log 2 (n + 16)) ^ 4 := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 4 _]; ring
    rw [heq]; exact (Nat.mul_le_mul_left 64 h4).trans hw
  have h4w : 4 * Nat.log 2 (n + 16) + 6 ≤ w :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  dsimp [smallBptr]; omega

theorem smallBptr_lt_two_pow_denseHb (n : ℕ) : smallBptr n < 2 ^ denseHb n := by
  rw [denseHb_eq]; dsimp [smallBptr]
  have hlt : 4 * Nat.log 2 (n + 16) + 64 < 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) :=
    lt_two_pow_log_succ _
  have hle : 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) ≤
      2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem length_encodeDenseSmall {n : ℕ} (f : Fin n → Bool) :
    (encodeDenseSmall f).length =
      denseHb n + (denseHeaderLen + n + popcount f + 1) * smallBptr n := by
  simp only [encodeDenseSmall, List.length_append, length_encodeNat, length_encodeArray,
    List.length_cons, List.length_nil, List.length_replicate, List.length_map, List.length_range,
    denseHeaderLen]
  ring

theorem length_encodeDenseSmall_lt_two_pow_smallBptr {n : ℕ} (f : Fin n → Bool) :
    (encodeDenseSmall f).length + 16 < 2 ^ smallBptr n := by
  rw [length_encodeDenseSmall]
  have hpop : popcount f ≤ n := by
    rw [popcount_eq_card_filter]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set lg := Nat.log 2 (n + 16)
  set a := 2 ^ lg
  have ha_ge : 16 ≤ a := by
    have h4 : 4 ≤ lg := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
    exact le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) h4)
  have hn_lt : n + 16 < 2 * a := by
    have := lt_two_pow_log_succ (n + 16)
    simpa [lg, a, Nat.pow_succ, Nat.mul_comm] using this
  have hlg_lt : lg < a := add_one_le_two_pow lg
  have hhb_le : denseHb n ≤ smallBptr n := by
    rw [denseHb_eq]; dsimp [smallBptr]
    have hpow2 : 2 ^ (2 * lg + 10) = 1024 * a * a := by
      dsimp [a]; rw [Nat.pow_add, two_mul, Nat.pow_add]; ring
    have hlt : 4 * lg + 64 < 2 ^ (2 * lg + 10) := by rw [hpow2]; nlinarith
    have hlog := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
    change Nat.log 2 (4 * lg + 64) + 2 ≤ 2 * lg + 12
    omega
  have hpow : 2 ^ smallBptr n = 4096 * a ^ 2 := by
    dsimp [smallBptr, a, lg]
    rw [Nat.pow_add, two_mul, Nat.pow_add, sq]; ring
  have hB : smallBptr n = 2 * lg + 12 := rfl
  have hlen_le : denseHb n + (denseHeaderLen + n + popcount f + 1) * smallBptr n + 16 ≤
      (2 * n + 26) * (2 * lg + 12) + 16 := by
    have hd : denseHeaderLen = 24 := rfl
    nlinarith
  rw [hpow]
  nlinarith

theorem two_pow_smallBptr_lt_two_pow_w {n w : ℕ} (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) :
    2 ^ smallBptr n < 2 ^ w := by
  have hle : 2 ^ Nat.log 2 (n + 16) ≤ n + 16 := two_pow_log_le (by omega)
  have hsq : (2 ^ Nat.log 2 (n + 16)) ^ 2 ≤ (n + 16) ^ 2 := Nat.pow_le_pow_left hle 2
  have h16 : 256 ≤ (n + 16) ^ 2 := by nlinarith
  have hpow : 2 ^ smallBptr n = 4096 * (2 ^ Nat.log 2 (n + 16)) ^ 2 := by
    dsimp [smallBptr]; rw [Nat.pow_add, two_mul, Nat.pow_add, sq]; ring
  have h4 : (n + 16) ^ 4 = (n + 16) ^ 2 * (n + 16) ^ 2 := by ring
  nlinarith

theorem length_encodeDenseSmall_le_const {n M_ref : ℕ} (f : Fin n → Bool)
    (hsmall : denseIsSmall n M_ref = true)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    (encodeDenseSmall f).length ≤ denseSmallConst := by
  have hn_max : n ≤ denseSmallNMax := by
    simp only [denseIsSmall, decide_eq_true_eq] at hsmall
    rcases hsmall with rfl | rfl | hlt
    · exact Nat.zero_le _
    · rw [Nat.zero_mul] at hn_le; exact (Nat.eq_zero_of_le_zero hn_le) ▸ Nat.zero_le _
    · by_cases hM0 : M_ref = 0
      · subst hM0; rw [Nat.zero_mul] at hn_le
        exact (Nat.eq_zero_of_le_zero hn_le) ▸ Nat.zero_le _
      · have hM_lt : M_ref < 2 ^ denseThresholdL :=
          (Nat.log_lt_iff_lt_pow (by norm_num) hM0).mp hlt
        have hL_le : Nat.log 2 M_ref + 2 ≤ denseThresholdL + 2 := by omega
        calc n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18 := hn_le
          _ ≤ 2 ^ denseThresholdL * (denseThresholdL + 2) ^ 18 :=
            Nat.mul_le_mul hM_lt.le (Nat.pow_le_pow_left hL_le 18)
  rw [length_encodeDenseSmall]
  have hpop : popcount f ≤ n := by
    rw [popcount_eq_card_filter]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hhb := denseHb_mono hn_max
  have hbp := smallBptr_mono hn_max
  dsimp [denseSmallConst, denseHeaderLen]
  nlinarith

/-- Framing summary for the small-scale branch inside an outer bit-arena `enc` at offset `base`. -/
structure DenseSmallLayout {n : ℕ} (enc : List Bool) (base : ℕ) (f : Fin n → Bool) : Prop where
  /-- Header `B_ptr` field. -/
  hbptr : readBits enc base (denseHb n) = smallBptr n
  /-- Header array (`24` words of width `smallBptr n`). -/
  hhdr : HasSlice enc (base + denseHb n) (encodeArray (smallBptr n)
    ([1, n, denseHb n + denseHeaderLen * smallBptr n,
      denseHb n + (denseHeaderLen + n) * smallBptr n] ++ List.replicate 20 0))
  /-- Rank lookup array (`n` words of width `smallBptr n`). -/
  hrank : HasSlice enc (base + denseHb n + denseHeaderLen * smallBptr n)
    (encodeArray (smallBptr n) ((List.range n).map fun i => rank1 f i))
  /-- Select lookup array (`popcount f + 1` words of width `smallBptr n`). -/
  hsel : HasSlice enc (base + denseHb n + (denseHeaderLen + n) * smallBptr n)
    (encodeArray (smallBptr n) ((List.range (popcount f + 1)).map fun k => selPos f k))

theorem denseSmallLayout_of_hasSlice {n : ℕ} {enc : List Bool} {base : ℕ} {f : Fin n → Bool}
    (hs : HasSlice enc base (encodeDenseSmall f)) :
    DenseSmallLayout enc base f := by
  dsimp only [encodeDenseSmall] at hs
  set hb := denseHb n
  set B_ptr := smallBptr n
  set rankArr := encodeArray B_ptr ((List.range n).map fun i => rank1 f i)
  set selArr := encodeArray B_ptr ((List.range (popcount f + 1)).map fun k => selPos f k)
  set hdr := [1, n, hb + denseHeaderLen * B_ptr, hb + denseHeaderLen * B_ptr + rankArr.length] ++
    List.replicate 20 0
  have hs1 := hasSlice_left hs
  have hs12 := hasSlice_left hs1
  have hnat := hasSlice_left hs12
  have hhdr_sl := hasSlice_right hs12
  have hrank_sl := hasSlice_right hs1
  have hsel_sl := hasSlice_right hs
  have hlen_nat : (encodeNat hb B_ptr).length = hb := length_encodeNat hb B_ptr
  have hlen_hdr : (encodeArray B_ptr hdr).length = denseHeaderLen * B_ptr := by
    simp [hdr, length_encodeArray, denseHeaderLen]
  have hlen_rank : rankArr.length = n * B_ptr := by simp [rankArr, length_encodeArray]
  have hadd1 : hb + denseHeaderLen * B_ptr + rankArr.length =
      hb + (denseHeaderLen + n) * B_ptr := by rw [hlen_rank]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasSlice_readBits_encodeNat hnat (smallBptr_lt_two_pow_denseHb n)
  · rw [hlen_nat] at hhdr_sl
    simpa only [hdr, hadd1] using hhdr_sl
  · rw [List.length_append, hlen_nat, hlen_hdr, ← Nat.add_assoc] at hrank_sl
    exact hrank_sl
  · have hpos : base + (encodeNat hb B_ptr ++ encodeArray B_ptr hdr ++ rankArr).length =
        base + hb + (denseHeaderLen + n) * B_ptr := by
      simp only [List.length_append, hlen_nat, hlen_hdr, hlen_rank]; ring
    rwa [hpos] at hsel_sl

/-! ## Large-branch superblock & select-block directory definitions -/

/-- Number of superblocks `Q = n / S_top + 1` covering `[0, n)`. -/
def denseNumQ (p : DenseParams) (n : ℕ) : ℕ :=
  n / p.S_top + 1

/-- Number of select-blocks of size `p.G` covering `[1, popcount f]`. -/
def denseNumSelBlocks {n : ℕ} (p : DenseParams) (f : Fin n → Bool) : ℕ :=
  (popcount f + p.G - 1) / p.G

/-- First superblock spanned by select-block `b`. -/
def selBlockStartSb {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (b : ℕ) : ℕ :=
  selPos f (b * p.G + 1) / p.S_top

/-- Last superblock spanned by select-block `b`. -/
def selBlockEndSb {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (b : ℕ) : ℕ :=
  selPos f (min ((b + 1) * p.G) (popcount f)) / p.S_top

/-- Whether select-block `b` spans at least `r^3` superblock boundaries (sparse branch). -/
def isSparseSelBlock {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (b : ℕ) : Bool :=
  decide (p.r ^ 3 ≤ selBlockEndSb p f b - selBlockStartSb p f b)

/-- Ordered list of sparse select-block indices. -/
def sparseSelBlocks {n : ℕ} (p : DenseParams) (f : Fin n → Bool) : List ℕ :=
  (List.range (denseNumSelBlocks p f)).filter (isSparseSelBlock p f)

/-- Ordered list of dense select-block indices. -/
def denseSelBlocks {n : ℕ} (p : DenseParams) (f : Fin n → Bool) : List ℕ :=
  (List.range (denseNumSelBlocks p f)).filter (fun b => !(isSparseSelBlock p f b))

/-- Index of select-block `b` inside either `sparseSelBlocks` or `denseSelBlocks`. -/
def selBlockDataIdx {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (b : ℕ) : ℕ :=
  ((List.range b).filter fun j => isSparseSelBlock p f j == isSparseSelBlock p f b).length

theorem selBlock_mono_bounds {n : ℕ} (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b < denseNumSelBlocks p f) (hG : 0 < p.G) :
    selBlockStartSb p f b ≤ selBlockEndSb p f b ∧
      selBlockEndSb p f b ≤ n / p.S_top := by
  have hkLo_le : b * p.G + 1 ≤ popcount f := by
    dsimp [denseNumSelBlocks] at hb
    have hmul : (b + 1) * p.G ≤ popcount f + p.G - 1 :=
      (Nat.mul_le_mul_right p.G hb).trans (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hkLo_hi : b * p.G + 1 ≤ min ((b + 1) * p.G) (popcount f) := by
    rw [le_min_iff]; exact ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, hkLo_le⟩
  have hmono : selPos f (b * p.G + 1) ≤ selPos f (min ((b + 1) * p.G) (popcount f)) :=
    selPos_mono f (by omega) hkLo_hi (min_le_right _ _)
  have hlt : selPos f (min ((b + 1) * p.G) (popcount f)) < n :=
    selPos_lt f (by omega) (min_le_right _ _)
  exact ⟨Nat.div_le_div_right hmono, Nat.div_le_div_right hlt.le⟩

theorem selBlockEnd_le_next_start {n : ℕ} (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b + 1 < denseNumSelBlocks p f) (hG : 0 < p.G) :
    selBlockEndSb p f b ≤ selBlockStartSb p f (b + 1) := by
  have hkNext : (b + 1) * p.G + 1 ≤ popcount f := by
    dsimp [denseNumSelBlocks] at hb
    have hmul : (b + 2) * p.G ≤ popcount f + p.G - 1 :=
      (Nat.mul_le_mul_right p.G hb).trans (Nat.div_mul_le_self _ _)
    have : (b + 2) * p.G = (b + 1) * p.G + p.G := by ring
    omega
  have hle : min ((b + 1) * p.G) (popcount f) ≤ (b + 1) * p.G + 1 :=
    (min_le_left _ _).trans (Nat.le_succ _)
  have hge1 : 1 ≤ min ((b + 1) * p.G) (popcount f) := by
    rw [le_min_iff]; exact ⟨by nlinarith, by omega⟩
  exact Nat.div_le_div_right (selPos_mono f hge1 hle hkNext)

/-- Exact telescoping bound: `(sparseSelBlocks p f).length * p.r ^ 3 ≤ n / p.S_top`. -/
theorem sparseSelBlocks_length_mul_le {n : ℕ} (p : DenseParams) (f : Fin n → Bool)
    (hG : 0 < p.G) :
    (sparseSelBlocks p f).length * p.r ^ 3 ≤ n / p.S_top := by
  set m := denseNumSelBlocks p f
  have htele : ∀ k ≤ m,
      ∑ b ∈ Finset.range k, (selBlockEndSb p f b - selBlockStartSb p f b) ≤
        if k = 0 then 0 else selBlockEndSb p f (k - 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hih := ih (by omega)
        simp only [hk0, ↓reduceIte] at hih
        have hstep := selBlockEnd_le_next_start p f (b := k - 1) (by omega) hG
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub] at hstep
        have hle := (selBlock_mono_bounds p f (b := k) (by omega) hG).1
        omega
  have hcount : (sparseSelBlocks p f).length * p.r ^ 3 ≤
      ∑ b ∈ Finset.range m, (selBlockEndSb p f b - selBlockStartSb p f b) := by
    have hlen : (sparseSelBlocks p f).length =
        ((Finset.range m).filter fun b => isSparseSelBlock p f b = true).card := by
      dsimp [sparseSelBlocks, m]
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1; ext b; simp
    rw [hlen, ← smul_eq_mul, ← Finset.sum_const]
    calc ∑ _b ∈ (Finset.range m).filter (fun b => isSparseSelBlock p f b = true), p.r ^ 3
        ≤ ∑ b ∈ (Finset.range m).filter (fun b => isSparseSelBlock p f b = true),
            (selBlockEndSb p f b - selBlockStartSb p f b) :=
          Finset.sum_le_sum fun b hb => by
            have hsp := (Finset.mem_filter.mp hb).2
            simpa [isSparseSelBlock] using hsp
      _ ≤ ∑ b ∈ Finset.range m, (selBlockEndSb p f b - selBlockStartSb p f b) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases hm0 : m = 0
  · simp [sparseSelBlocks, m, hm0]
  · have htop := htele m le_rfl
    simp only [hm0, ↓reduceIte] at htop
    have hle := (selBlock_mono_bounds p f (b := m - 1) (by omega) hG).2
    exact hcount.trans (htop.trans hle)

private theorem filter_range_getElem_eq {m b : ℕ} (pred : ℕ → Bool)
    (hb : b < m) (hp : pred b = true) :
    let idx := ((List.range b).filter pred).length
    ∃ hlt : idx < ((List.range m).filter pred).length,
      ((List.range m).filter pred)[idx]'hlt = b := by
  have hsplit : List.range m =
      List.range b ++ b :: (List.range (m - (b + 1))).map (· + (b + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro t ht1 ht2
      simp only [List.getElem_range]
      by_cases h1 : t < b
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        by_cases h2 : t = b
        · subst h2; simp
        · have hne : t - b ≠ 0 := by omega
          simp only [List.getElem_cons, hne, ↓reduceDIte, List.getElem_map, List.getElem_range]
          omega
  have hf : (List.range m).filter pred = (List.range b).filter pred ++
      b :: ((List.range (m - (b + 1))).map (· + (b + 1))).filter pred := by
    rw [hsplit, List.filter_append, List.filter_cons, hp]; simp
  refine ⟨by rw [hf]; simp, ?_⟩
  simp only [hf, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]

theorem sparseSelBlocks_getElem_dataIdx {n : ℕ} (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b < denseNumSelBlocks p f) (hsp : isSparseSelBlock p f b = true) :
    ∃ hlt : selBlockDataIdx p f b < (sparseSelBlocks p f).length,
      (sparseSelBlocks p f)[selBlockDataIdx p f b]'hlt = b := by
  have hidx : selBlockDataIdx p f b = ((List.range b).filter (isSparseSelBlock p f)).length := by
    dsimp [selBlockDataIdx]; congr 1; apply List.filter_congr; intro j _; simp [hsp]
  rw [hidx]
  exact filter_range_getElem_eq (isSparseSelBlock p f) hb hsp

theorem denseSelBlocks_getElem_dataIdx {n : ℕ} (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b < denseNumSelBlocks p f) (hd : isSparseSelBlock p f b = false) :
    ∃ hlt : selBlockDataIdx p f b < (denseSelBlocks p f).length,
      (denseSelBlocks p f)[selBlockDataIdx p f b]'hlt = b := by
  have hidx : selBlockDataIdx p f b =
      ((List.range b).filter (fun j => !(isSparseSelBlock p f j))).length := by
    dsimp [selBlockDataIdx]; congr 1; apply List.filter_congr; intro j _
    cases isSparseSelBlock p f j <;> simp [hd]
  rw [hidx]
  exact filter_range_getElem_eq (fun j => !(isSparseSelBlock p f j)) hb (by simp [hd])

/-! ## Capped 3-level `r`-ary select-block tree (`encodeDenseSelTree`) -/

/-- Capped relative superblock popcount from `sb₀` spanning `t` superblocks. -/
def denseSelRelCnt {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (sb₀ t : ℕ) : ℕ :=
  min (p.G + p.S_top) (slicePopcount f (sb₀ * p.S_top) (t * p.S_top))

/-- Fixed-size 3-level `r`-ary tree of capped prefix sums for a dense select-block starting at
superblock `sb₀`. Total bit length is `(1 + r + r²) * (r * B_cnt)`. -/
def encodeDenseSelTree {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (sb₀ : ℕ) : List Bool :=
  let lvl0 := encodeArray p.B_cnt ((List.range p.r).map fun j =>
    denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))
  let lvl1 := ((List.range p.r).map fun i₀ =>
    encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + (j + 1) * p.r))).flatten
  let lvl2 := ((List.range p.r).map fun i₀ =>
    ((List.range p.r).map fun i₁ =>
      encodeArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + i₁ * p.r + (j + 1)))).flatten).flatten
  lvl0 ++ lvl1 ++ lvl2

/-- Bit length of a single dense select-block tree. -/
def denseSelTreeBits (p : DenseParams) : ℕ :=
  (1 + p.r + p.r ^ 2) * (p.r * p.B_cnt)

/-- Length of a flattened map of uniform-length bitlists. -/
theorem length_flatten_map_const {α : Type*} (l : List α) (g : α → List Bool) (c : ℕ)
    (hc : ∀ x ∈ l, (g x).length = c) :
    (l.map g).flatten.length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [hc x List.mem_cons_self, ih fun y hy => hc y (List.mem_cons_of_mem x hy)]
    ring

theorem length_encodeDenseSelTree {n : ℕ} (p : DenseParams) (f : Fin n → Bool) (sb₀ : ℕ) :
    (encodeDenseSelTree p f sb₀).length = denseSelTreeBits p := by
  dsimp only [encodeDenseSelTree, denseSelTreeBits]
  have h0 : (encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))).length = p.r * p.B_cnt := by
    simp [length_encodeArray]
  have h1 : (((List.range p.r).map fun i₀ =>
      encodeArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + (j + 1) * p.r))).flatten).length =
      p.r * (p.r * p.B_cnt) := by
    rw [length_flatten_map_const _ _ (p.r * p.B_cnt) (fun _ _ => by simp [length_encodeArray]),
      List.length_range]
  have h2 : (((List.range p.r).map fun i₀ =>
      ((List.range p.r).map fun i₁ =>
        encodeArray p.B_cnt ((List.range p.r).map fun j =>
          denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + i₁ * p.r + (j + 1)))).flatten).flatten).length =
      p.r * (p.r * (p.r * p.B_cnt)) := by
    rw [length_flatten_map_const _ _ (p.r * (p.r * p.B_cnt)) (fun _ _ => by
      rw [length_flatten_map_const _ _ (p.r * p.B_cnt) (fun _ _ => by simp [length_encodeArray]),
        List.length_range]), List.length_range]
  rw [List.length_append, List.length_append, h0, h1, h2]
  ring

theorem denseSelRelCnt_lt_two_pow_B_cnt {n L : ℕ} (hL : denseThresholdL ≤ L)
    (f : Fin n → Bool) (sb₀ t : ℕ) :
    denseSelRelCnt (mkDenseParams L) f sb₀ t < 2 ^ (mkDenseParams L).B_cnt := by
  set p := mkDenseParams L
  have hle : denseSelRelCnt p f sb₀ t ≤ p.G + p.S_top := min_le_left _ _
  have hS : p.S_top ≤ L ^ 22 := denseParams_S_top_le L
  have hG : p.G = L ^ 3 := mkDenseParams_G L
  have hL_ge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hG_le : L ^ 3 ≤ L ^ 22 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hLlt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have h22 : L ^ 22 < 2 ^ (22 * (Nat.log 2 L + 1)) := by
    calc L ^ 22 < (2 ^ (Nat.log 2 L + 1)) ^ 22 := Nat.pow_lt_pow_left hLlt (by norm_num)
      _ = 2 ^ (22 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow : 2 * 2 ^ (22 * (Nat.log 2 L + 1)) ≤ 2 ^ p.B_cnt := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [mkDenseParams_B_cnt]; omega
  omega

/-- Framing of Levels 0, 1, and 2 inside `encodeDenseSelTree`. -/
theorem hasSlice_encodeDenseSelTree_lvl0 {n : ℕ} {enc : List Bool} {off : ℕ}
    (p : DenseParams) (f : Fin n → Bool) (sb₀ : ℕ)
    (hs : HasSlice enc off (encodeDenseSelTree p f sb₀)) :
    HasSlice enc off (encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))) :=
  hasSlice_left (hasSlice_left hs)

theorem hasSlice_encodeDenseSelTree_lvl1 {n : ℕ} {enc : List Bool} {off : ℕ}
    (p : DenseParams) (f : Fin n → Bool) (sb₀ : ℕ) {i₀ : ℕ} (hi₀ : i₀ < p.r)
    (hs : HasSlice enc off (encodeDenseSelTree p f sb₀)) :
    HasSlice enc (off + (1 + i₀) * (p.r * p.B_cnt))
      (encodeArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + (j + 1) * p.r))) := by
  have hs1 := hasSlice_right (hasSlice_left hs)
  have hlen0 : (encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))).length = p.r * p.B_cnt := by
    simp [length_encodeArray]
  rw [hlen0] at hs1
  have hget := hasSlice_flatten_get hs1 (i := i₀) (by simp [hi₀])
  have hsum : ((((List.range p.r).map fun i => encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ (i * p.r ^ 2 + (j + 1) * p.r))).take i₀).map List.length).sum =
      i₀ * (p.r * p.B_cnt) := by
    rw [List.map_take, List.map_map]
    have hcongr : (List.range p.r).map (List.length ∘ fun i => encodeArray p.B_cnt
        ((List.range p.r).map fun j =>
          denseSelRelCnt p f sb₀ (i * p.r ^ 2 + (j + 1) * p.r))) =
        List.replicate p.r (p.r * p.B_cnt) := by
      apply List.ext_getElem <;> simp [length_encodeArray]
    rw [hcongr, List.take_replicate, min_eq_left hi₀.le, List.sum_replicate, smul_eq_mul]
  have hpos : off + p.r * p.B_cnt + i₀ * (p.r * p.B_cnt) =
      off + (1 + i₀) * (p.r * p.B_cnt) := by ring
  simpa only [hsum, hpos, List.getElem_map, List.getElem_range] using hget

theorem hasSlice_encodeDenseSelTree_lvl2 {n : ℕ} {enc : List Bool} {off : ℕ}
    (p : DenseParams) (f : Fin n → Bool) (sb₀ : ℕ) {i₀ i₁ : ℕ} (hi₀ : i₀ < p.r) (hi₁ : i₁ < p.r)
    (hs : HasSlice enc off (encodeDenseSelTree p f sb₀)) :
    HasSlice enc (off + (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt))
      (encodeArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + i₁ * p.r + (j + 1)))) := by
  have hs2 := hasSlice_right hs
  have hlen01 : (encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2)) ++
      ((List.range p.r).map fun i =>
        encodeArray p.B_cnt ((List.range p.r).map fun j =>
          denseSelRelCnt p f sb₀ (i * p.r ^ 2 + (j + 1) * p.r))).flatten).length =
      (1 + p.r) * (p.r * p.B_cnt) := by
    rw [List.length_append, length_encodeArray, List.length_map, List.length_range,
      length_flatten_map_const _ _ (p.r * p.B_cnt) (fun _ _ => by simp [length_encodeArray]),
      List.length_range]
    ring
  rw [hlen01] at hs2
  have hget0 := hasSlice_flatten_get hs2 (i := i₀) (by simp [hi₀])
  have hsum0 : ((((List.range p.r).map fun i => ((List.range p.r).map fun j₁ =>
      encodeArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i * p.r ^ 2 + j₁ * p.r + (j + 1)))).flatten).take i₀).map
        List.length).sum = i₀ * (p.r * (p.r * p.B_cnt)) := by
    rw [List.map_take, List.map_map]
    have hcongr : (List.range p.r).map (List.length ∘ fun i => ((List.range p.r).map fun j₁ =>
        encodeArray p.B_cnt ((List.range p.r).map fun j =>
          denseSelRelCnt p f sb₀ (i * p.r ^ 2 + j₁ * p.r + (j + 1)))).flatten) =
        List.replicate p.r (p.r * (p.r * p.B_cnt)) := by
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
        rw [length_flatten_map_const _ _ (p.r * p.B_cnt) (fun _ _ => by simp [length_encodeArray]),
          List.length_range]
    rw [hcongr, List.take_replicate, min_eq_left hi₀.le, List.sum_replicate, smul_eq_mul]
  rw [hsum0] at hget0
  simp only [List.getElem_map, List.getElem_range] at hget0
  have hget1 := hasSlice_flatten_get hget0 (i := i₁) (by simp [hi₁])
  have hsum1 : ((((List.range p.r).map fun j₁ => encodeArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + j₁ * p.r + (j + 1)))).take i₁).map List.length).sum =
      i₁ * (p.r * p.B_cnt) := by
    rw [List.map_take, List.map_map]
    have hcongr : (List.range p.r).map (List.length ∘ fun j₁ => encodeArray p.B_cnt
        ((List.range p.r).map fun j =>
          denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + j₁ * p.r + (j + 1)))) =
        List.replicate p.r (p.r * p.B_cnt) := by
      apply List.ext_getElem <;> simp [length_encodeArray]
    rw [hcongr, List.take_replicate, min_eq_left hi₁.le, List.sum_replicate, smul_eq_mul]
  have hpos : off + (1 + p.r) * (p.r * p.B_cnt) + i₀ * (p.r * (p.r * p.B_cnt)) +
      i₁ * (p.r * p.B_cnt) = off + (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt) := by ring
  simpa only [hsum1, hpos, List.getElem_map, List.getElem_range] using hget1

/-- Correctness of 3-level `predSearch` on `encodeDenseSelTree`: recovers exact base-`r` digits. -/
theorem denseSelTree_pred_digits {n L : ℕ} (hL : denseThresholdL ≤ L)
    (f : Fin n → Bool) {b k : ℕ}
    (_hb : b < denseNumSelBlocks (mkDenseParams L) f)
    (hdense : isSparseSelBlock (mkDenseParams L) f b = false)
    (hkLo : b * (mkDenseParams L).G + 1 ≤ k)
    (hkHi : k ≤ min ((b + 1) * (mkDenseParams L).G) (popcount f)) :
    let p := mkDenseParams L
    let sb₀ := selBlockStartSb p f b
    let baseRank := slicePopcount f 0 (sb₀ * p.S_top)
    let k_rel := k - baseRank
    let sb := selPos f k / p.S_top
    let d := sb - sb₀
    let i₀ := d / p.r ^ 2
    let i₁ := (d / p.r) % p.r
    let i₂ := d % p.r
    baseRank < k ∧ k_rel ≤ p.G + p.S_top ∧
      sb₀ ≤ sb ∧ d < p.r ^ 3 ∧ i₀ < p.r ∧ i₁ < p.r ∧ i₂ < p.r ∧
      sb = sb₀ + i₀ * p.r ^ 2 + i₁ * p.r + i₂ ∧
      predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))) k_rel = i₀ ∧
      predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + (j + 1) * p.r))) k_rel = i₁ ∧
      predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
        denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + i₁ * p.r + (j + 1)))) k_rel = i₂ := by
  set p := mkDenseParams L
  set sb₀ := selBlockStartSb p f b
  set baseRank := slicePopcount f 0 (sb₀ * p.S_top)
  set k_rel := k - baseRank
  set sb := selPos f k / p.S_top
  set d := sb - sb₀
  set i₀ := d / p.r ^ 2
  set i₁ := (d / p.r) % p.r
  set i₂ := d % p.r
  have hr_pos : 0 < p.r := denseParams_r_pos hL
  have hS_pos : 0 < p.S_top := by rw [mkDenseParams_S_top]; exact Nat.pow_pos hr_pos
  have hk_le_pop : k ≤ popcount f := hkHi.trans (min_le_right _ _)
  have hkLo_le_pop : b * p.G + 1 ≤ popcount f := hkLo.trans hk_le_pop
  have hsb0_le : sb₀ * p.S_top ≤ selPos f (b * p.G + 1) := Nat.div_mul_le_self _ _
  have hsb0_hi : selPos f (b * p.G + 1) < (sb₀ + 1) * p.S_top := by
    have h1 := Nat.lt_div_mul_add (a := selPos f (b * p.G + 1)) hS_pos
    rw [Nat.add_mul, Nat.one_mul]; exact h1
  have hbase_lt_lo : baseRank < b * p.G + 1 :=
    slicePopcount_lt_of_le_selPos f (by omega) hkLo_le_pop hsb0_le
  have hbase_lt_k : baseRank < k := lt_of_lt_of_le hbase_lt_lo hkLo
  have hlo_le_next : b * p.G + 1 ≤ slicePopcount f 0 ((sb₀ + 1) * p.S_top) :=
    le_slicePopcount_of_selPos_lt f (by omega) hkLo_le_pop hsb0_hi
  have hsplit1 : slicePopcount f 0 ((sb₀ + 1) * p.S_top) =
      baseRank + slicePopcount f (sb₀ * p.S_top) p.S_top := by
    have : (sb₀ + 1) * p.S_top = sb₀ * p.S_top + p.S_top := by ring
    rw [this, slicePopcount_split, Nat.zero_add]
  have h1_le_S : slicePopcount f (sb₀ * p.S_top) p.S_top ≤ p.S_top :=
    (slicePopcount_le_min f _ _).trans (min_le_left _ _)
  have hk_rel_le : k_rel ≤ p.G + p.S_top := by
    have hleG : k ≤ (b + 1) * p.G := hkHi.trans (min_le_left _ _)
    rw [Nat.add_mul, Nat.one_mul] at hleG; omega
  have hsb0_le_sb : sb₀ ≤ sb :=
    Nat.div_le_div_right (selPos_mono f (by omega) hkLo hk_le_pop)
  have hsb_le_end : sb ≤ selBlockEndSb p f b :=
    Nat.div_le_div_right (selPos_mono f (by omega) hkHi (min_le_right _ _))
  have hd_lt : d < p.r ^ 3 := by
    simp only [isSparseSelBlock, decide_eq_false_iff_not, not_le] at hdense; omega
  have hi₀_lt : i₀ < p.r := by
    dsimp [i₀]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hd_lt)
  have hi₁_lt : i₁ < p.r := Nat.mod_lt _ hr_pos
  have hi₂_lt : i₂ < p.r := Nat.mod_lt _ hr_pos
  have hd_eq : d = i₀ * p.r ^ 2 + i₁ * p.r + i₂ := by
    have h1 : d = (d / p.r) * p.r + d % p.r := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod d p.r).symm
    have h2 : d / p.r = (d / p.r / p.r) * p.r + (d / p.r) % p.r := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod (d / p.r) p.r).symm
    have h3 : d / p.r / p.r = d / p.r ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
    rw [h3] at h2
    have h4 : (d / p.r) * p.r = i₀ * p.r ^ 2 + i₁ * p.r := by
      rw [h2, Nat.add_mul, Nat.mul_assoc, ← sq]
    dsimp only [i₂]; omega
  have hsb_eq : sb = sb₀ + i₀ * p.r ^ 2 + i₁ * p.r + i₂ := by omega
  have hrel_lt : ∀ t ≤ d, denseSelRelCnt p f sb₀ t < k_rel := by
    intro t ht
    have hpos_le : (sb₀ + t) * p.S_top ≤ selPos f k :=
      (Nat.mul_le_mul_right _ (by omega : sb₀ + t ≤ sb)).trans (Nat.div_mul_le_self _ _)
    have hlt := slicePopcount_lt_of_le_selPos f (by omega) hk_le_pop hpos_le
    have hsp : slicePopcount f 0 ((sb₀ + t) * p.S_top) =
        baseRank + slicePopcount f (sb₀ * p.S_top) (t * p.S_top) := by
      rw [Nat.add_mul, slicePopcount_split, Nat.zero_add]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hrel_ge : ∀ t, d < t → k_rel ≤ denseSelRelCnt p f sb₀ t := by
    intro t ht
    have hpos_gt : selPos f k < (sb₀ + t) * p.S_top := by
      have h1 : selPos f k < sb * p.S_top + p.S_top :=
        Nat.lt_div_mul_add (a := selPos f k) hS_pos
      have h2 : (sb + 1) * p.S_top ≤ (sb₀ + t) * p.S_top := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hge := le_slicePopcount_of_selPos_lt f (by omega) hk_le_pop hpos_gt
    have hsp : slicePopcount f 0 ((sb₀ + t) * p.S_top) =
        baseRank + slicePopcount f (sb₀ * p.S_top) (t * p.S_top) := by
      rw [Nat.add_mul, slicePopcount_split, Nat.zero_add]
    exact le_min hk_rel_le (by omega)
  have hrel_mono : ∀ {a b}, a ≤ b → denseSelRelCnt p f sb₀ a ≤ denseSelRelCnt p f sb₀ b := by
    intro a b hab
    refine min_le_min le_rfl ?_
    have heq : b * p.S_top = a * p.S_top + (b - a) * p.S_top := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hab]
    rw [heq, slicePopcount_split]; exact Nat.le_add_right _ _
  have hi₀_le : i₀ * p.r ^ 2 ≤ d := by omega
  have hi₀_gt : d < (i₀ + 1) * p.r ^ 2 := by
    have h1 : i₁ * p.r + i₂ < p.r ^ 2 := by
      have h2 : (i₁ + 1) * p.r ≤ p.r * p.r := Nat.mul_le_mul_right _ hi₁_lt
      rw [Nat.add_mul, Nat.one_mul, ← sq] at h2; omega
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hi₁_gt : d < i₀ * p.r ^ 2 + (i₁ + 1) * p.r := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpred0 : predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ ((j + 1) * p.r ^ 2))) k_rel = i₀ :=
    predSearch_packArray (by simp) (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv
      rcases hv with ⟨j, _, rfl⟩; exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
      (fun a b ha hb hab => by
        simp only [List.getElem_map, List.getElem_range]
        exact hrel_mono (Nat.mul_le_mul_right _ (Nat.add_le_add_right hab 1)))
      hi₀_lt
      (fun j hj => by
        simp only [List.getElem_map, List.getElem_range]
        exact hrel_lt _ ((Nat.mul_le_mul_right _ hj).trans hi₀_le))
      (by simp only [List.getElem_map, List.getElem_range]; exact hrel_ge _ hi₀_gt)
  have hpred1 : predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + (j + 1) * p.r))) k_rel = i₁ :=
    predSearch_packArray (by simp) (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv
      rcases hv with ⟨j, _, rfl⟩; exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
      (fun a b ha hb hab => by
        simp only [List.getElem_map, List.getElem_range]
        exact hrel_mono (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hab 1)) _))
      hi₁_lt
      (fun j hj => by
        simp only [List.getElem_map, List.getElem_range]
        have hmul : (j + 1) * p.r ≤ i₁ * p.r := Nat.mul_le_mul_right p.r hj
        exact hrel_lt _ (by omega))
      (by simp only [List.getElem_map, List.getElem_range]; exact hrel_ge _ hi₁_gt)
  have hpred2 : predSearch p.r p.B_cnt (packArray p.B_cnt ((List.range p.r).map fun j =>
      denseSelRelCnt p f sb₀ (i₀ * p.r ^ 2 + i₁ * p.r + (j + 1)))) k_rel = i₂ :=
    predSearch_packArray (by simp) (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv
      rcases hv with ⟨j, _, rfl⟩; exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
      (fun a b ha hb hab => by
        simp only [List.getElem_map, List.getElem_range]; exact hrel_mono (by omega))
      hi₂_lt
      (fun j hj => by simp only [List.getElem_map, List.getElem_range]; exact hrel_lt _ (by omega))
      (by simp only [List.getElem_map, List.getElem_range]; exact hrel_ge _ (by omega))
  exact ⟨hbase_lt_k, hk_rel_le, hsb0_le_sb, hd_lt, hi₀_lt, hi₁_lt, hi₂_lt, hsb_eq,
    hpred0, hpred1, hpred2⟩

/-! ## Large-branch encoder (`encodeDenseLarge`) and unified encoder (`encodeDense`) -/

/-- Large-scale Regime-1 encoder at scale `L = Nat.log 2 M_ref ≥ 2^26` (`header[0] = 0`). -/
noncomputable def encodeDenseLarge {n : ℕ} (L : ℕ) (f : Fin n → Bool) : List Bool :=
  let p := mkDenseParams L
  let hb := denseHb n
  let Q := denseNumQ p n
  let numSB := denseNumSelBlocks p f
  let sPred := tablePred p
  let sRank := tableRank p
  let sSel := tableSel p
  let sTopRank := encodeArray p.B_ptr ((List.range Q).map fun sb =>
    slicePopcount f 0 (sb * p.S_top))
  let sTopCnt := encodeArray p.B_ptr ((List.range Q).map fun sb =>
    slicePopcount f (sb * p.S_top) p.S_top)
  let sbTrees := (List.range Q).map fun sb => encodeSubtree p f denseDepth (sb * p.S_top)
  let sTopOff := encodeArray p.B_ptr ((List.range (Q + 1)).map fun sb =>
    ((sbTrees.take sb).map List.length).sum)
  let sBlocks := sbTrees.flatten
  let sSelIsSparse := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    if isSparseSelBlock p f b then 1 else 0)
  let sSelStartSb := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    selBlockStartSb p f b)
  let sSelDataIdx := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    selBlockDataIdx p f b)
  let sSparseArr := ((sparseSelBlocks p f).map fun b =>
    encodeArray p.B_ptr ((List.range p.G).map fun j => selPos f (b * p.G + j + 1))).flatten
  let sDenseTrees := ((denseSelBlocks p f).map fun b =>
    encodeDenseSelTree p f (selBlockStartSb p f b)).flatten
  let offPred := hb + denseHeaderLen * p.B_ptr
  let offRank := offPred + sPred.length
  let offSel := offRank + sRank.length
  let offTopRank := offSel + sSel.length
  let offTopCnt := offTopRank + sTopRank.length
  let offTopOff := offTopCnt + sTopCnt.length
  let offBlocks := offTopOff + sTopOff.length
  let offSelIsSparse := offBlocks + sBlocks.length
  let offSelStartSb := offSelIsSparse + sSelIsSparse.length
  let offSelDataIdx := offSelStartSb + sSelStartSb.length
  let offSparseArr := offSelDataIdx + sSelDataIdx.length
  let offDenseTrees := offSparseArr + sSparseArr.length
  let hdr := [0, n, p.r, p.B_cnt, p.B_off, p.b_max, p.c_max, p.S_top, 2 ^ (L / 5),
    offPred, offRank, offSel, offTopRank, offTopCnt, offTopOff, offBlocks,
    p.G, offSelIsSparse, offSelStartSb, offSelDataIdx, offSparseArr, offDenseTrees, 0, 0]
  encodeNat hb p.B_ptr ++ encodeArray p.B_ptr hdr ++
    sPred ++ sRank ++ sSel ++ sTopRank ++ sTopCnt ++ sTopOff ++ sBlocks ++
    sSelIsSparse ++ sSelStartSb ++ sSelDataIdx ++ sSparseArr ++ sDenseTrees

/-- Unified Regime-1 succinct bitvector encoder. -/
noncomputable def encodeDense {n : ℕ} (M_ref : ℕ) (f : Fin n → Bool) : List Bool :=
  if denseIsSmall n M_ref then encodeDenseSmall f
  else encodeDenseLarge (Nat.log 2 M_ref) f

theorem B_ptr_le_two_L {L : ℕ} (hL : denseThresholdL ≤ L) :
    (mkDenseParams L).B_ptr ≤ 2 * L := by
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have h1000 := linear1000_log_le_div20 hLge
  rw [mkDenseParams_B_ptr]; omega

theorem largeBptr_lt_two_pow_denseHb {n M_ref : ℕ}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref) (hMn : M_ref ≤ n) :
    (mkDenseParams (Nat.log 2 M_ref)).B_ptr < 2 ^ denseHb n := by
  set L := Nat.log 2 M_ref
  have hML : 2 ^ L ≤ M_ref := two_pow_log_le hMpos
  have hL_logn : L ≤ Nat.log 2 (n + 16) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hB : (mkDenseParams L).B_ptr ≤ 2 * L := B_ptr_le_two_L hL
  rw [denseHb_eq]
  have hlt := lt_two_pow_log_succ (4 * Nat.log 2 (n + 16) + 64)
  have hpow : 2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 1) ≤
      2 ^ (Nat.log 2 (4 * Nat.log 2 (n + 16) + 64) + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Exact section-sum decomposition of `(encodeDenseLarge L f).length`. -/
theorem length_encodeDenseLarge_eq {n : ℕ} (L : ℕ) (f : Fin n → Bool) :
    let p := mkDenseParams L
    let Q := denseNumQ p n
    let numSB := denseNumSelBlocks p f
    let sbTrees := (List.range Q).map fun sb => encodeSubtree p f denseDepth (sb * p.S_top)
    (encodeDenseLarge L f).length =
      (denseHb n + denseHeaderLen * p.B_ptr) +
      ((tablePred p).length + (tableRank p).length + (tableSel p).length) +
      (Q + Q + (Q + 1) + numSB + numSB + numSB) * p.B_ptr +
      sbTrees.flatten.length +
      (sparseSelBlocks p f).length * (p.G * p.B_ptr) +
      (denseSelBlocks p f).length * denseSelTreeBits p := by
  dsimp only [encodeDenseLarge]
  set p := mkDenseParams L
  set Q := denseNumQ p n
  set numSB := denseNumSelBlocks p f
  have hsp : (((sparseSelBlocks p f).map fun b =>
      encodeArray p.B_ptr ((List.range p.G).map fun j =>
        selPos f (b * p.G + j + 1))).flatten).length =
      (sparseSelBlocks p f).length * (p.G * p.B_ptr) :=
    length_flatten_map_const _ _ (p.G * p.B_ptr) (fun _ _ => by simp [length_encodeArray])
  have hdn : (((denseSelBlocks p f).map fun b =>
      encodeDenseSelTree p f (selBlockStartSb p f b)).flatten).length =
      (denseSelBlocks p f).length * denseSelTreeBits p :=
    length_flatten_map_const _ _ (denseSelTreeBits p) (fun _ _ => length_encodeDenseSelTree p f _)
  simp only [List.length_append, length_encodeNat, length_encodeArray, List.length_cons,
    List.length_nil, List.length_map, List.length_range, hsp, hdn, denseHeaderLen]
  ring

/-! ## Compositional `HasSlice` layout for `encodeDenseLarge` -/

/-- Exact section offsets and `HasSlice` witnesses for `encodeDenseLarge L f` inside `enc`. -/
structure DenseLargeLayout {n : ℕ} (enc : List Bool) (base L : ℕ) (f : Fin n → Bool) where
  /-- Relative offset of `tablePred`. -/
  offPred : ℕ
  /-- Relative offset of `tableRank`. -/
  offRank : ℕ
  /-- Relative offset of `tableSel`. -/
  offSel : ℕ
  /-- Relative offset of `topRank`. -/
  offTopRank : ℕ
  /-- Relative offset of `topCnt`. -/
  offTopCnt : ℕ
  /-- Relative offset of `topOff`. -/
  offTopOff : ℕ
  /-- Relative offset of `sbTrees.flatten`. -/
  offBlocks : ℕ
  /-- Relative offset of `selIsSparse`. -/
  offSelIsSparse : ℕ
  /-- Relative offset of `selStartSb`. -/
  offSelStartSb : ℕ
  /-- Relative offset of `selDataIdx`. -/
  offSelDataIdx : ℕ
  /-- Relative offset of `sparseArr`. -/
  offSparseArr : ℕ
  /-- Relative offset of `denseTrees`. -/
  offDenseTrees : ℕ
  /-- Header `B_ptr` field. -/
  hbptr : readBits enc base (denseHb n) = (mkDenseParams L).B_ptr
  /-- Header array (`24` words of width `B_ptr`). -/
  hhdr : HasSlice enc (base + denseHb n) (encodeArray (mkDenseParams L).B_ptr
    [0, n, (mkDenseParams L).r, (mkDenseParams L).B_cnt, (mkDenseParams L).B_off,
     (mkDenseParams L).b_max, (mkDenseParams L).c_max, (mkDenseParams L).S_top, 2 ^ (L / 5),
     offPred, offRank, offSel, offTopRank, offTopCnt, offTopOff, offBlocks,
     (mkDenseParams L).G, offSelIsSparse, offSelStartSb, offSelDataIdx,
     offSparseArr, offDenseTrees, 0, 0])
  /-- Slice for `tablePred`. -/
  hpred : HasSlice enc (base + offPred) (tablePred (mkDenseParams L))
  /-- Slice for `tableRank`. -/
  hrank : HasSlice enc (base + offRank) (tableRank (mkDenseParams L))
  /-- Slice for `tableSel`. -/
  hsel : HasSlice enc (base + offSel) (tableSel (mkDenseParams L))
  /-- Slice for `topRank`. -/
  htopRank : HasSlice enc (base + offTopRank) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumQ (mkDenseParams L) n)).map fun sb =>
      slicePopcount f 0 (sb * (mkDenseParams L).S_top)))
  /-- Slice for `topCnt`. -/
  htopCnt : HasSlice enc (base + offTopCnt) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumQ (mkDenseParams L) n)).map fun sb =>
      slicePopcount f (sb * (mkDenseParams L).S_top) (mkDenseParams L).S_top))
  /-- Slice for `topOff`. -/
  htopOff : HasSlice enc (base + offTopOff) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumQ (mkDenseParams L) n + 1)).map fun sb =>
      ((((List.range (denseNumQ (mkDenseParams L) n)).map fun j =>
        encodeSubtree (mkDenseParams L) f denseDepth (j * (mkDenseParams L).S_top)).take sb).map
          List.length).sum))
  /-- Slice for `sbTrees.flatten`. -/
  hblocks : HasSlice enc (base + offBlocks)
    (((List.range (denseNumQ (mkDenseParams L) n)).map fun sb =>
      encodeSubtree (mkDenseParams L) f denseDepth (sb * (mkDenseParams L).S_top)).flatten)
  /-- Slice for `selIsSparse`. -/
  hselIsSparse : HasSlice enc (base + offSelIsSparse) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumSelBlocks (mkDenseParams L) f)).map fun b =>
      if isSparseSelBlock (mkDenseParams L) f b then 1 else 0))
  /-- Slice for `selStartSb`. -/
  hselStartSb : HasSlice enc (base + offSelStartSb) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumSelBlocks (mkDenseParams L) f)).map fun b =>
      selBlockStartSb (mkDenseParams L) f b))
  /-- Slice for `selDataIdx`. -/
  hselDataIdx : HasSlice enc (base + offSelDataIdx) (encodeArray (mkDenseParams L).B_ptr
    ((List.range (denseNumSelBlocks (mkDenseParams L) f)).map fun b =>
      selBlockDataIdx (mkDenseParams L) f b))
  /-- Slice for `sparseArr`. -/
  hsparseArr : HasSlice enc (base + offSparseArr)
    (((sparseSelBlocks (mkDenseParams L) f).map fun b =>
      encodeArray (mkDenseParams L).B_ptr ((List.range (mkDenseParams L).G).map fun j =>
        selPos f (b * (mkDenseParams L).G + j + 1))).flatten)
  /-- Slice for `denseTrees`. -/
  hdenseTrees : HasSlice enc (base + offDenseTrees)
    (((denseSelBlocks (mkDenseParams L) f).map fun b =>
      encodeDenseSelTree (mkDenseParams L) f (selBlockStartSb (mkDenseParams L) f b)).flatten)
  /-- Every relative section offset is at most `(encodeDenseLarge L f).length`. -/
  hoff_le : offPred ≤ (encodeDenseLarge L f).length ∧
    offRank ≤ (encodeDenseLarge L f).length ∧
    offSel ≤ (encodeDenseLarge L f).length ∧
    offTopRank ≤ (encodeDenseLarge L f).length ∧
    offTopCnt ≤ (encodeDenseLarge L f).length ∧
    offTopOff ≤ (encodeDenseLarge L f).length ∧
    offBlocks ≤ (encodeDenseLarge L f).length ∧
    offSelIsSparse ≤ (encodeDenseLarge L f).length ∧
    offSelStartSb ≤ (encodeDenseLarge L f).length ∧
    offSelDataIdx ≤ (encodeDenseLarge L f).length ∧
    offSparseArr ≤ (encodeDenseLarge L f).length ∧
    offDenseTrees ≤ (encodeDenseLarge L f).length

private theorem hasSlice_right_eq {enc a b : List Bool} {base n : ℕ}
    (hs : HasSlice enc base (a ++ b)) (ha : a.length = n) :
    HasSlice enc (base + n) b :=
  ha ▸ hasSlice_right hs

private theorem length_append_step {a b : List Bool} {n : ℕ} (ha : a.length = n) :
    (a ++ b).length = n + b.length := by
  rw [List.length_append, ha]

/-- Extract `DenseLargeLayout` from any `HasSlice enc base (encodeDenseLarge L f)`. -/
noncomputable def denseLargeLayout_of_hasSlice {n M_ref : ℕ} {enc : List Bool} {base : ℕ}
    {f : Fin n → Bool}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref) (hMn : M_ref ≤ n)
    (hs : HasSlice enc base (encodeDenseLarge (Nat.log 2 M_ref) f)) :
    DenseLargeLayout enc base (Nat.log 2 M_ref) f := by
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  set hb := denseHb n
  set Q := denseNumQ p n
  set numSB := denseNumSelBlocks p f
  set sPred := tablePred p
  set sRank := tableRank p
  set sSel := tableSel p
  set sTopRank := encodeArray p.B_ptr ((List.range Q).map fun sb =>
    slicePopcount f 0 (sb * p.S_top))
  set sTopCnt := encodeArray p.B_ptr ((List.range Q).map fun sb =>
    slicePopcount f (sb * p.S_top) p.S_top)
  set sbTrees := (List.range Q).map fun sb => encodeSubtree p f denseDepth (sb * p.S_top)
  set sTopOff := encodeArray p.B_ptr ((List.range (Q + 1)).map fun sb =>
    ((sbTrees.take sb).map List.length).sum)
  set sBlocks := sbTrees.flatten
  set sSelIsSparse := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    if isSparseSelBlock p f b then 1 else 0)
  set sSelStartSb := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    selBlockStartSb p f b)
  set sSelDataIdx := encodeArray p.B_ptr ((List.range numSB).map fun b =>
    selBlockDataIdx p f b)
  set sSparseArr := ((sparseSelBlocks p f).map fun b =>
    encodeArray p.B_ptr ((List.range p.G).map fun j => selPos f (b * p.G + j + 1))).flatten
  set sDenseTrees := ((denseSelBlocks p f).map fun b =>
    encodeDenseSelTree p f (selBlockStartSb p f b)).flatten
  set offPred := hb + denseHeaderLen * p.B_ptr
  set offRank := offPred + sPred.length
  set offSel := offRank + sRank.length
  set offTopRank := offSel + sSel.length
  set offTopCnt := offTopRank + sTopRank.length
  set offTopOff := offTopCnt + sTopCnt.length
  set offBlocks := offTopOff + sTopOff.length
  set offSelIsSparse := offBlocks + sBlocks.length
  set offSelStartSb := offSelIsSparse + sSelIsSparse.length
  set offSelDataIdx := offSelStartSb + sSelStartSb.length
  set offSparseArr := offSelDataIdx + sSelDataIdx.length
  set offDenseTrees := offSparseArr + sSparseArr.length
  set hdr := [0, n, p.r, p.B_cnt, p.B_off, p.b_max, p.c_max, p.S_top, 2 ^ (L / 5),
    offPred, offRank, offSel, offTopRank, offTopCnt, offTopOff, offBlocks,
    p.G, offSelIsSparse, offSelStartSb, offSelDataIdx, offSparseArr, offDenseTrees, 0, 0]
  set p0 := encodeNat hb p.B_ptr
  set p1 := p0 ++ encodeArray p.B_ptr hdr
  set p2 := p1 ++ sPred
  set p3 := p2 ++ sRank
  set p4 := p3 ++ sSel
  set p5 := p4 ++ sTopRank
  set p6 := p5 ++ sTopCnt
  set p7 := p6 ++ sTopOff
  set p8 := p7 ++ sBlocks
  set p9 := p8 ++ sSelIsSparse
  set p10 := p9 ++ sSelStartSb
  set p11 := p10 ++ sSelDataIdx
  set p12 := p11 ++ sSparseArr
  set p13 := p12 ++ sDenseTrees
  have hs13 : HasSlice enc base p13 := hs
  have hs12 := hasSlice_left hs13
  have hs11 := hasSlice_left hs12
  have hs10 := hasSlice_left hs11
  have hs9 := hasSlice_left hs10
  have hs8 := hasSlice_left hs9
  have hs7 := hasSlice_left hs8
  have hs6 := hasSlice_left hs7
  have hs5 := hasSlice_left hs6
  have hs4 := hasSlice_left hs5
  have hs3 := hasSlice_left hs4
  have hs2 := hasSlice_left hs3
  have hs1 := hasSlice_left hs2
  have hs0 := hasSlice_left hs1
  have hL0 : p0.length = hb := length_encodeNat hb p.B_ptr
  have hL1 : p1.length = offPred := by
    rw [List.length_append, hL0, length_encodeArray]
    have : hdr.length = denseHeaderLen := by dsimp [hdr, denseHeaderLen]
    rw [this]
  have hL2 : p2.length = offRank := length_append_step hL1
  have hL3 : p3.length = offSel := length_append_step hL2
  have hL4 : p4.length = offTopRank := length_append_step hL3
  have hL5 : p5.length = offTopCnt := length_append_step hL4
  have hL6 : p6.length = offTopOff := length_append_step hL5
  have hL7 : p7.length = offBlocks := length_append_step hL6
  have hL8 : p8.length = offSelIsSparse := length_append_step hL7
  have hL9 : p9.length = offSelStartSb := length_append_step hL8
  have hL10 : p10.length = offSelDataIdx := length_append_step hL9
  have hL11 : p11.length = offSparseArr := length_append_step hL10
  have hL12 : p12.length = offDenseTrees := length_append_step hL11
  have hL13 : (encodeDenseLarge L f).length = offDenseTrees + sDenseTrees.length :=
    length_append_step hL12
  refine
    { offPred := offPred
      offRank := offRank
      offSel := offSel
      offTopRank := offTopRank
      offTopCnt := offTopCnt
      offTopOff := offTopOff
      offBlocks := offBlocks
      offSelIsSparse := offSelIsSparse
      offSelStartSb := offSelStartSb
      offSelDataIdx := offSelDataIdx
      offSparseArr := offSparseArr
      offDenseTrees := offDenseTrees
      hbptr := hasSlice_readBits_encodeNat hs0 (largeBptr_lt_two_pow_denseHb hL hMpos hMn)
      hhdr := hasSlice_right_eq hs1 hL0
      hpred := hasSlice_right_eq hs2 hL1
      hrank := hasSlice_right_eq hs3 hL2
      hsel := hasSlice_right_eq hs4 hL3
      htopRank := hasSlice_right_eq hs5 hL4
      htopCnt := hasSlice_right_eq hs6 hL5
      htopOff := hasSlice_right_eq hs7 hL6
      hblocks := hasSlice_right_eq hs8 hL7
      hselIsSparse := hasSlice_right_eq hs9 hL8
      hselStartSb := hasSlice_right_eq hs10 hL9
      hselDataIdx := hasSlice_right_eq hs11 hL10
      hsparseArr := hasSlice_right_eq hs12 hL11
      hdenseTrees := hasSlice_right_eq hs13 hL12
      hoff_le := by rw [hL13]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega }

/-! ## Semantic API lemmas for cross-module consumers -/

theorem denseHeaderLen_eq : denseHeaderLen = 24 := by rfl
theorem denseNumQ_eq (p : DenseParams) (n : ℕ) : denseNumQ p n = n / p.S_top + 1 := by rfl
theorem denseNumSelBlocks_eq {n : ℕ} (p : DenseParams) (f : Fin n → Bool) :
    denseNumSelBlocks p f = (popcount f + p.G - 1) / p.G := by rfl
theorem length_denseSelBlocks_le {n : ℕ} (p : DenseParams) (f : Fin n → Bool) :
    (denseSelBlocks p f).length ≤ denseNumSelBlocks p f :=
  (List.length_filter_le _ _).trans (by simp)
theorem denseSelTreeBits_eq (p : DenseParams) :
    denseSelTreeBits p = (1 + p.r + p.r ^ 2) * (p.r * p.B_cnt) := by rfl

theorem denseIsSmall_eq_true_iff (n M_ref : ℕ) :
    denseIsSmall n M_ref = true ↔ n = 0 ∨ M_ref = 0 ∨ Nat.log 2 M_ref < denseThresholdL := by
  simp [denseIsSmall]

theorem encodeDense_of_small {n M_ref : ℕ} (f : Fin n → Bool) (h : denseIsSmall n M_ref = true) :
    encodeDense M_ref f = encodeDenseSmall f := by
  simp [encodeDense, h]

theorem encodeDense_of_large {n M_ref : ℕ} (f : Fin n → Bool) (h : denseIsSmall n M_ref = false) :
    encodeDense M_ref f = encodeDenseLarge (Nat.log 2 M_ref) f := by
  simp [encodeDense, h]

theorem hasSlice_sparseSelBlock_entry {n : ℕ} {enc : List Bool} {off : ℕ}
    (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b < denseNumSelBlocks p f) (hsp : isSparseSelBlock p f b = true)
    (hs : HasSlice enc off (((sparseSelBlocks p f).map fun b' =>
      encodeArray p.B_ptr ((List.range p.G).map fun j =>
        selPos f (b' * p.G + j + 1))).flatten)) :
    HasSlice enc (off + selBlockDataIdx p f b * (p.G * p.B_ptr))
      (encodeArray p.B_ptr ((List.range p.G).map fun j => selPos f (b * p.G + j + 1))) := by
  obtain ⟨hlt, hget_b⟩ := sparseSelBlocks_getElem_dataIdx p f hb hsp
  have hget := hasSlice_flatten_get hs (i := selBlockDataIdx p f b) (by simp [hlt])
  have hsum : ((((sparseSelBlocks p f).map fun b' =>
      encodeArray p.B_ptr ((List.range p.G).map fun j =>
        selPos f (b' * p.G + j + 1))).take (selBlockDataIdx p f b)).map List.length).sum =
      selBlockDataIdx p f b * (p.G * p.B_ptr) := by
    rw [List.map_take, List.map_map]
    have hcongr : (sparseSelBlocks p f).map (List.length ∘ fun b' =>
        encodeArray p.B_ptr ((List.range p.G).map fun j =>
          selPos f (b' * p.G + j + 1))) =
        List.replicate (sparseSelBlocks p f).length (p.G * p.B_ptr) := by
      apply List.ext_getElem <;> simp [length_encodeArray]
    rw [hcongr, List.take_replicate, min_eq_left hlt.le, List.sum_replicate, smul_eq_mul]
  simpa only [hsum, List.getElem_map, hget_b] using hget

theorem hasSlice_denseSelBlock_tree {n : ℕ} {enc : List Bool} {off : ℕ}
    (p : DenseParams) (f : Fin n → Bool) {b : ℕ}
    (hb : b < denseNumSelBlocks p f) (hd : isSparseSelBlock p f b = false)
    (hs : HasSlice enc off (((denseSelBlocks p f).map fun b' =>
      encodeDenseSelTree p f (selBlockStartSb p f b')).flatten)) :
    HasSlice enc (off + selBlockDataIdx p f b * denseSelTreeBits p)
      (encodeDenseSelTree p f (selBlockStartSb p f b)) := by
  obtain ⟨hlt, hget_b⟩ := denseSelBlocks_getElem_dataIdx p f hb hd
  have hget := hasSlice_flatten_get hs (i := selBlockDataIdx p f b) (by simp [hlt])
  have hsum : ((((denseSelBlocks p f).map fun b' =>
      encodeDenseSelTree p f (selBlockStartSb p f b')).take (selBlockDataIdx p f b)).map
        List.length).sum = selBlockDataIdx p f b * denseSelTreeBits p := by
    rw [List.map_take, List.map_map]
    have hcongr : (denseSelBlocks p f).map (List.length ∘ fun b' =>
        encodeDenseSelTree p f (selBlockStartSb p f b')) =
        List.replicate (denseSelBlocks p f).length (denseSelTreeBits p) := by
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
        exact length_encodeDenseSelTree p f _
    rw [hcongr, List.take_replicate, min_eq_left hlt.le, List.sum_replicate, smul_eq_mul]
  simpa only [hsum, List.getElem_map, hget_b] using hget

end Papers.arxiv_1811_01248
