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

public import Papers.arxiv_1811_01248.SuccinctTreeBP
public import Papers.arxiv_1811_01248.SuccinctBitVectorDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height-1 Four-Russians Tables and Parameters for Succinct Trees (Lemma 3)

This module defines the parameter schedule and five height-1 Four-Russians lookup tables
(`popPrefixTbl`, `selChildTbl`, `selLeafTbl`, `lastLtTbl`, `bwdLeafTbl`) used by our `2m + o(m)`
bits, `O(1)` Word-RAM `parent` structure for Lemma 3 (`lemma:succinct_tree`, `main.tex:180-183`)
of Kosolobov and Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.treeSmallConst`: constant space cap for small trees
  (`Nat.log 2 (m + 1) < denseThresholdL`).
* `Papers.arxiv_1811_01248.treeB2`, `treeR`, `treeB1`: microblock size `L / 8`, branching factor
  `√L`, and macro-chunk size `B₂ * r` (`r` microblocks per macro-chunk).
* `Papers.arxiv_1811_01248.popPrefixTbl`, `selChildTbl`, `selLeafTbl`, `lastLtTbl`,
  `bwdLeafTbl`: the five `≤ 2 ^ (L / 4)`-bit Four-Russians lookup tables.

## Main results

* `Papers.arxiv_1811_01248.div_mod_readBits_encodeArray`: extracting slot `c` from a packed
  multi-field word `readBits (encodeArray W xs) 0 (r * W)`.
* `Papers.arxiv_1811_01248.popPrefixVal_readBits_eq`, `selChildVal_spec`, `selLeafVal_spec`,
  `lastLtVal_spec`, `bwdLeafVal_spec`: exact semantic specifications for all five tables.
* `Papers.arxiv_1811_01248.length_popPrefixTbl_le`, `length_selChildTbl_le`,
  `length_selLeafTbl_le`, `length_lastLtTbl_le`, `length_bwdLeafTbl_le`: each table occupies
  at most `2 ^ (L / 4)` bits.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Parameter schedule for large trees (`L = Nat.log 2 (m + 1) ≥ 2 ^ 26`) -/

/-- Constant bit-length cap for the small-tree regime (`Nat.log 2 (m + 1) < denseThresholdL`). -/
def treeSmallConst : ℕ := 28 + 2 ^ denseThresholdL * denseThresholdL

/-- Explicit formula for `treeSmallConst` in terms of `denseThresholdL`. -/
theorem treeSmallConst_eq : treeSmallConst = 28 + 2 ^ denseThresholdL * denseThresholdL := by
  unfold treeSmallConst; rfl

/-- Microblock size `B₂ = L / 8`. -/
@[expose] def treeB2 (L : ℕ) : ℕ := L / 8

/-- Number of microblocks per macro-chunk `r = ⌊√L⌋`. -/
@[expose] def treeR (L : ℕ) : ℕ := Nat.sqrt L

/-- Macro-chunk size `B₁ = B₂ * r`. -/
@[expose] def treeB1 (L : ℕ) : ℕ := treeB2 L * treeR L

/-- Level-1 select sampling period `G₁ = L ^ 3`. -/
@[expose] def treeG1 (L : ℕ) : ℕ := L ^ 3

/-- Level-2 select sampling period `G₂ = L`. -/
@[expose] def treeG2 (L : ℕ) : ℕ := L

/-- Bit-width of absolute BP positions (`< 2 ^ (L + 3)`). -/
@[expose] def treeWpos (L : ℕ) : ℕ := L + 3

/-- Bit-width of arena pointers (`< 2 ^ (L + 6)`). -/
@[expose] def treeWptr (L : ℕ) : ℕ := L + 6

/-- Bit-width of within-macro-chunk relative rank (`< B₁ < 2 ^ (2 * log₂ L + 4)`). -/
@[expose] def treeWrm (L : ℕ) : ℕ := 2 * Nat.log 2 L + 4

/-- Bit-width of L2-dense cumulative popcount entries (`≤ G₂ = L < 2 ^ (log₂ L + 2)`). -/
@[expose] def treeWcum (L : ℕ) : ℕ := Nat.log 2 L + 2

/-- Packed bit-width of one L2-dense cumulative-popcount word (`r * W_cum ≤ B₂`). -/
@[expose] def treeWselWord (L : ℕ) : ℕ := treeR L * treeWcum L

/-- Bit-width of within-macro-chunk shifted min-excess (`≤ 2 * B₁ + 1 < 2 ^ (2 * log₂ L + 4)`). -/
@[expose] def treeWexc (L : ℕ) : ℕ := 2 * Nat.log 2 L + 4

/-- Packed bit-width of one macro-chunk min-excess word (`r * W_exc ≤ B₂`). -/
@[expose] def treeWminWord (L : ℕ) : ℕ := treeR L * treeWexc L

/-- Bit-width of L1-dense relative BP offsets (`< L ^ 5 < 2 ^ (5 * log₂ L + 6)`). -/
@[expose] def treeWrel1 (L : ℕ) : ℕ := 5 * Nat.log 2 L + 6

/-- Bit-width of local offsets inside an L1-dense arena (`< 2 ^ (6 * log₂ L + 10)`). -/
@[expose] def treeWoff2 (L : ℕ) : ℕ := 6 * Nat.log 2 L + 10

/-- Bit-width of one L2 directory record `(s2Rel, s2IsSparse, s2Off)`. -/
@[expose] def treeWl2Rec (L : ℕ) : ℕ := treeWrel1 L + 1 + treeWoff2 L

/-- Bit-width of `popPrefixTbl` entries (`≤ B₂ < 2 ^ (log₂ L + 1)`). -/
@[expose] def treeWpop (L : ℕ) : ℕ := Nat.log 2 L + 1

/-- Bit-width of `selChildTbl` / `selLeafTbl` / `lastLtTbl` / `bwdLeafTbl` entries. -/
@[expose] def treeWleaf (L : ℕ) : ℕ := Nat.log 2 L + 2

theorem treeR_ge {L : ℕ} (hL : 2 ^ 26 ≤ L) : 2 ^ 13 ≤ treeR L := by
  dsimp only [treeR]
  rw [Nat.le_sqrt]
  have : 2 ^ 13 * 2 ^ 13 = 2 ^ 26 := by norm_num
  omega

theorem treeR_sq_le (L : ℕ) : treeR L * treeR L ≤ L := Nat.sqrt_le L

theorem treeB2_ge {L : ℕ} (hL : 2 ^ 26 ≤ L) : 2 ^ 23 ≤ treeB2 L := by
  dsimp only [treeB2]; omega

theorem treeB1_pos {L : ℕ} (hL : 2 ^ 26 ≤ L) : 2 ^ 36 ≤ treeB1 L := by
  dsimp only [treeB1]
  have h1 := treeB2_ge hL
  have h2 := treeR_ge hL
  calc 2 ^ 36 = 2 ^ 23 * 2 ^ 13 := by norm_num
    _ ≤ treeB2 L * treeR L := Nat.mul_le_mul h1 h2

theorem treeB1_le_sq {L : ℕ} (_hL : 2 ^ 26 ≤ L) : 8 * treeB1 L ≤ L * treeR L := by
  dsimp only [treeB1, treeB2]
  have h1 : 8 * (L / 8) ≤ L := by omega
  calc 8 * (L / 8 * treeR L) = 8 * (L / 8) * treeR L := by ring
    _ ≤ L * treeR L := Nat.mul_le_mul_right _ h1

theorem treeLog_le_sqrt_div {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    32 * (Nat.log 2 L + 4) ≤ treeR L := by
  have hlg : 26 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hL
  have hpow : 2 ^ Nat.log 2 L ≤ L := two_pow_log_le (by omega)
  have hhalf : 2 ^ (Nat.log 2 L / 2) ≤ treeR L := by
    dsimp only [treeR]; rw [Nat.le_sqrt, ← Nat.pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega :
      Nat.log 2 L / 2 + Nat.log 2 L / 2 ≤ Nat.log 2 L)).trans hpow
  set k := Nat.log 2 L / 2
  have hk : 13 ≤ k := by omega
  have hlt : 32 * (2 * k + 5) ≤ 2 ^ k := by
    have h1 : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
      rw [← Nat.pow_add, show 8 + (k - 8) = k by omega]
    have h2 : k - 8 < 2 ^ (k - 8) := Nat.lt_two_pow_self
    have h3 : 2 ^ 5 ≤ 2 ^ (k - 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 8 = 256 := by norm_num
    have : 2 ^ 5 = 32 := by norm_num
    omega
  omega

theorem treeWminWord_le_B2 {L : ℕ} (hL : 2 ^ 26 ≤ L) : treeWminWord L ≤ treeB2 L := by
  dsimp only [treeWminWord, treeWexc, treeB2]
  have h1 := treeLog_le_sqrt_div hL
  have h2 : treeR L * (2 * Nat.log 2 L + 4) * 8 ≤ treeR L * treeR L := by
    have ha : (2 * Nat.log 2 L + 4) * 8 ≤ treeR L := by omega
    calc treeR L * (2 * Nat.log 2 L + 4) * 8
        = treeR L * ((2 * Nat.log 2 L + 4) * 8) := by ring
      _ ≤ treeR L * treeR L := Nat.mul_le_mul_left _ ha
  have h3 := treeR_sq_le L
  omega

theorem treeWselWord_le_B2 {L : ℕ} (hL : 2 ^ 26 ≤ L) : treeWselWord L ≤ treeB2 L := by
  have h1 : treeWselWord L ≤ treeWminWord L := by
    dsimp only [treeWselWord, treeWminWord, treeWcum, treeWexc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact h1.trans (treeWminWord_le_B2 hL)

theorem treeB1_lt_two_pow_Wexc {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    2 * treeB1 L + 2 ≤ 2 ^ treeWexc L := by
  dsimp only [treeWexc]
  have hB1 : treeB1 L ≤ L ^ 2 := by
    have h1 := treeB1_le_sq hL
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 : L * treeR L ≤ L ^ 2 := by nlinarith only [h2]
    omega
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have hL2 : L ^ 2 < 2 ^ (2 * Nat.log 2 L + 2) := by
    have := Nat.pow_lt_pow_left hL_lt (by norm_num : 2 ≠ 0)
    rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 2 = 2 * Nat.log 2 L + 2 by ring] at this
  have h4 : 2 ^ (2 * Nat.log 2 L + 4) = 4 * 2 ^ (2 * Nat.log 2 L + 2) := by
    rw [show 2 * Nat.log 2 L + 4 = 2 + (2 * Nat.log 2 L + 2) by omega, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (2 * Nat.log 2 L + 2) := Nat.one_le_two_pow
  omega

theorem two_pow_B2_mul_L4_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) ≤ 2 ^ (L / 4) := by
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have hL4 : L ^ 4 < 2 ^ (4 * Nat.log 2 L + 4) := by
    have := Nat.pow_lt_pow_left hL_lt (by norm_num : 4 ≠ 0)
    rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 4 = 4 * Nat.log 2 L + 4 by ring] at this
  have hlg_lt : Nat.log 2 L + 4 < 2 ^ (Nat.log 2 L + 1) := by
    have := lt_two_pow_log_succ L; have := treeLog_le_sqrt_div hL; have := treeR_sq_le L
    have : Nat.log 2 L + 4 ≤ L := by nlinarith only [‹32 * (Nat.log 2 L + 4) ≤ treeR L›,
      ‹treeR L * treeR L ≤ L›, treeR_ge hL]
    omega
  have hprod : L ^ 4 * (Nat.log 2 L + 4) < 2 ^ (5 * Nat.log 2 L + 5) := by
    have := Nat.mul_lt_mul'' hL4 hlg_lt
    rwa [← Nat.pow_add, show 4 * Nat.log 2 L + 4 + (Nat.log 2 L + 1) =
      5 * Nat.log 2 L + 5 by ring] at this
  have hexp : treeB2 L + (5 * Nat.log 2 L + 5) ≤ L / 4 := by
    dsimp only [treeB2]
    have h1 := treeLog_le_sqrt_div hL
    have h2 := treeR_sq_le L
    have h3 := treeR_ge hL
    have h4 : 8 * (5 * Nat.log 2 L + 5) + 8 ≤ L := by nlinarith only [h1, h2, h3]
    omega
  calc 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4))
      ≤ 2 ^ treeB2 L * 2 ^ (5 * Nat.log 2 L + 5) := Nat.mul_le_mul_left _ hprod.le
    _ = 2 ^ (treeB2 L + (5 * Nat.log 2 L + 5)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (L / 4) := Nat.pow_le_pow_right (by norm_num) hexp

/-! ## Bit extraction and packed-word helpers -/

/-- Extracting bit `j < len` from `readBits l off len`. -/
theorem readBits_bit_eq (l : List Bool) {off len j : ℕ} (hle : off + len ≤ l.length)
    (hj : j < len) :
    (readBits l off len / 2 ^ j) % 2 = if l[off + j]'(by omega) then 1 else 0 := by
  induction len generalizing off j with
  | zero => omega
  | succ len ih =>
    rw [readBits_succ]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_zero]
      have hget : l[off]?.getD false = l[off]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]; cases l[off]'(by omega) <;> simp
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
      have hdiv2 : ((if l[off]?.getD false then 1 else 0) +
          2 * readBits l (off + 1) len) / 2 = readBits l (off + 1) len := by
        cases l[off]?.getD false
        · simp
        · simp only [↓reduceIte]; omega
      rw [hdiv2, ih (off := off + 1) (by omega) (by omega)]
      have hidx : off + 1 + j = off + (j + 1) := by omega
      simp only [hidx]

/-- Splitting `readBits` across a sum of bit-lengths `a + b`. -/
theorem readBits_add (l : List Bool) (off a b : ℕ) :
    readBits l off (a + b) = readBits l off a + 2 ^ a * readBits l (off + a) b := by
  induction a generalizing off with
  | zero => rw [readBits_zero]; simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, readBits_succ, readBits_succ, ih (off + 1),
      show off + 1 + a = off + (a + 1) by omega, Nat.pow_succ]
    ring

/-- Extracting the `c`-th `W`-bit field from a packed word `readBits (encodeArray W xs) 0 (r * W)`.
-/
theorem div_mod_readBits_encodeArray {W : ℕ} (xs : List ℕ) {c : ℕ} (hc : c < xs.length)
    (hvals : ∀ i (hi : i < xs.length), xs[i]'hi < 2 ^ W) :
    (readBits (encodeArray W xs) 0 (xs.length * W) / 2 ^ (c * W)) % 2 ^ W = xs[c]'hc := by
  have hlen : (encodeArray W xs).length = xs.length * W := length_encodeArray W xs
  have hsplit1 : readBits (encodeArray W xs) 0 (xs.length * W) =
      readBits (encodeArray W xs) 0 (c * W) +
        2 ^ (c * W) * readBits (encodeArray W xs) (c * W) ((xs.length - c) * W) := by
    have h := readBits_add (encodeArray W xs) 0 (c * W) ((xs.length - c) * W)
    have hmul : c * W + (xs.length - c) * W = xs.length * W := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hc.le]
    simpa only [Nat.zero_add, hmul] using h
  have hlt1 : readBits (encodeArray W xs) 0 (c * W) < 2 ^ (c * W) :=
    readBits_lt_two_pow _ _ _
  have hdiv : readBits (encodeArray W xs) 0 (xs.length * W) / 2 ^ (c * W) =
      readBits (encodeArray W xs) (c * W) ((xs.length - c) * W) := by
    rw [hsplit1, Nat.add_mul_div_left _ _ Nat.one_le_two_pow, Nat.div_eq_of_lt hlt1, Nat.zero_add]
  have hsplit2 : readBits (encodeArray W xs) (c * W) ((xs.length - c) * W) =
      readBits (encodeArray W xs) (c * W) W +
        2 ^ W * readBits (encodeArray W xs) (c * W + W) ((xs.length - c - 1) * W) := by
    have h := readBits_add (encodeArray W xs) (c * W) W ((xs.length - c - 1) * W)
    have hmul : W + (xs.length - c - 1) * W = (xs.length - c) * W := by
      have : 1 + (xs.length - c - 1) = xs.length - c := by omega
      calc W + (xs.length - c - 1) * W = (1 + (xs.length - c - 1)) * W := by ring
        _ = (xs.length - c) * W := by rw [this]
    rwa [hmul] at h
  have hmod : readBits (encodeArray W xs) (c * W) ((xs.length - c) * W) % 2 ^ W =
      readBits (encodeArray W xs) (c * W) W := by
    rw [hsplit2, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (readBits_lt_two_pow _ _ _)]
  rw [hdiv, hmod]
  have hs := hasSlice_readBits_encodeArray (hasSlice_refl (encodeArray W xs)) hc (hvals c hc)
  simpa only [Nat.zero_add] using hs

/-! ## Table 1: `popPrefixTbl` (within-microblock inclusive popcount) -/

/-- Inclusive popcount of bits `0 .. off` in bit-pattern `pat`. -/
def popPrefixVal (pat off : ℕ) : ℕ :=
  ((List.range (off + 1)).filter fun t => decide ((pat / 2 ^ t) % 2 = 1)).length

theorem popPrefixVal_le (pat off : ℕ) : popPrefixVal pat off ≤ off + 1 := by
  dsimp only [popPrefixVal]
  exact (List.length_filter_le _ _).trans (by simp)

theorem popPrefixVal_mono (pat : ℕ) {a b : ℕ} (hab : a ≤ b) :
    popPrefixVal pat a ≤ popPrefixVal pat b := by
  dsimp only [popPrefixVal]
  have hr : List.range (b + 1) = List.range (a + 1) ++ (List.range (b + 1)).drop (a + 1) := by
    have := (List.take_append_drop (a + 1) (List.range (b + 1))).symm
    have htk : (List.range (b + 1)).take (a + 1) = List.range (a + 1) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; simp
    rwa [htk] at this
  rw [hr, List.filter_append, List.length_append]; omega

/-- `popPrefixVal` on `readBits l base B₂` equals the count of `true` in `l[base .. base + off]`.
-/
theorem popPrefixVal_readBits_eq (l : List Bool) {base B₂ off : ℕ} (hle : base + B₂ ≤ l.length)
    (hoff : off < B₂) :
    popPrefixVal (readBits l base B₂) off = ((l.drop base).take (off + 1)).count true := by
  have hgen : ∀ k ≤ B₂,
      ((List.range k).filter fun t => decide ((readBits l base B₂ / 2 ^ t) % 2 = 1)).length =
        ((l.drop base).take k).count true := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
      have hkt : k < (l.drop base).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hkt, List.count_append, List.count_singleton]
      have hbit := readBits_bit_eq l hle (j := k) (by omega)
      simp only [List.filter_cons, List.filter_nil, List.getElem_drop]
      rw [hbit]
      cases l[base + k]'(by omega) <;> simp
  exact hgen (off + 1) (by omega)

/-- Flat `popPrefixTbl` table of `2 ^ B₂ * B₂` entries of width `treeWpop L`. -/
def popPrefixTbl (L : ℕ) : List Bool :=
  encodeArray (treeWpop L) ((List.range (2 ^ treeB2 L * treeB2 L)).map fun idx =>
    popPrefixVal (idx / treeB2 L) (idx % treeB2 L))

theorem length_popPrefixTbl_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    (popPrefixTbl L).length ≤ 2 ^ (L / 4) := by
  dsimp only [popPrefixTbl]
  rw [length_encodeArray, List.length_map, List.length_range]
  have h1 : treeB2 L * treeWpop L ≤ L ^ 4 * (Nat.log 2 L + 4) := by
    have hB : treeB2 L ≤ L := Nat.div_le_self L 8
    have hL1 : 1 ≤ L := by omega
    have hL4 : L ≤ L ^ 4 := by
      calc L = L * 1 := (Nat.mul_one L).symm
        _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L (Nat.one_le_pow 3 L hL1)
        _ = L ^ 4 := by ring
    dsimp only [treeWpop]
    exact Nat.mul_le_mul (hB.trans hL4) (by omega)
  calc 2 ^ treeB2 L * treeB2 L * treeWpop L
      = 2 ^ treeB2 L * (treeB2 L * treeWpop L) := by ring
    _ ≤ 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (L / 4) := two_pow_B2_mul_L4_le hL

theorem popPrefixTbl_get {enc : List Bool} {base L pat off : ℕ} (hL : 2 ^ 26 ≤ L)
    (hs : HasSlice enc base (popPrefixTbl L))
    (hpat : pat < 2 ^ treeB2 L) (hoff : off < treeB2 L) :
    readBits enc (base + (pat * treeB2 L + off) * treeWpop L) (treeWpop L) =
      popPrefixVal pat off := by
  have hB2_pos : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hidx : pat * treeB2 L + off < 2 ^ treeB2 L * treeB2 L := by
    have h1 : (pat + 1) * treeB2 L ≤ 2 ^ treeB2 L * treeB2 L := Nat.mul_le_mul_right _ hpat
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (pat * treeB2 L + off) / treeB2 L = pat := by
    rw [Nat.mul_comm, Nat.mul_add_div hB2_pos, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have hmod : (pat * treeB2 L + off) % treeB2 L = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have hval_lt : popPrefixVal pat off < 2 ^ treeWpop L := by
    have h1 := popPrefixVal_le pat off
    have h2 : treeB2 L ≤ L := Nat.div_le_self L 8
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    dsimp only [treeWpop]; omega
  have hr := hasSlice_readBits_encodeArray hs (i := pat * treeB2 L + off) (by simp [hidx])
    (by simp only [List.getElem_map, List.getElem_range, hdiv, hmod]; exact hval_lt)
  simpa only [List.getElem_map, List.getElem_range, hdiv, hmod] using hr

/-! ## Table 2: `selChildTbl` (first microblock slot `c < r` with `rem < cum[c]`) -/

/-- Smallest `c < r` whose `W_cum`-bit slot in `word` strictly exceeds `rem` (default `0`). -/
def selChildVal (r W_cum word rem : ℕ) : ℕ :=
  ((List.range r).find? fun c => decide (rem < (word / 2 ^ (c * W_cum)) % 2 ^ W_cum)).getD 0

theorem selChildVal_lt {r W_cum word rem : ℕ} (hr : 0 < r) :
    selChildVal r W_cum word rem < r := by
  dsimp only [selChildVal]
  cases h : (List.range r).find? (fun c => decide (rem < (word / 2 ^ (c * W_cum)) % 2 ^ W_cum)) with
  | none => simpa using hr
  | some c => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

/-- Exact specification of `selChildVal` when `c*` is the smallest slot with `rem < slot[c*]`. -/
theorem selChildVal_spec {r W_cum word rem cStar : ℕ} (hcStar : cStar < r)
    (hgt : rem < (word / 2 ^ (cStar * W_cum)) % 2 ^ W_cum)
    (hbefore : ∀ c < cStar, (word / 2 ^ (c * W_cum)) % 2 ^ W_cum ≤ rem) :
    selChildVal r W_cum word rem = cStar := by
  dsimp only [selChildVal]
  let p : ℕ → Bool := fun c => decide (rem < (word / 2 ^ (c * W_cum)) % 2 ^ W_cum)
  have hr : List.range r = List.range cStar ++ cStar :: (List.range r).drop (cStar + 1) := by
    have h1 := List.take_append_getElem (by simp [hcStar] : cStar < (List.range r).length)
    have h2 := List.take_append_drop (cStar + 1) (List.range r)
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    have htk : (List.range r).take cStar = List.range cStar := by
      apply List.ext_getElem (by simp; omega); intro i _ _; simp
    rw [htk, List.getElem_range] at h2; exact h2.symm
  have hnone : (List.range cStar).find? p = none := by
    rw [List.find?_eq_none]
    intro c hc; simp only [p, decide_eq_true_eq]
    have := hbefore c (List.mem_range.mp hc); omega
  have hfind : (List.range r).find? p = some cStar := by
    rw [hr, List.find?_append, hnone]; simp [p, hgt]
  rw [hfind]; rfl

/-- Flat `selChildTbl` table of `2 ^ treeWselWord L * treeG2 L` entries of width `treeWleaf L`. -/
def selChildTbl (L : ℕ) : List Bool :=
  encodeArray (treeWleaf L) ((List.range (2 ^ treeWselWord L * treeG2 L)).map fun idx =>
    selChildVal (treeR L) (treeWcum L) (idx / treeG2 L) (idx % treeG2 L))

theorem length_selChildTbl_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    (selChildTbl L).length ≤ 2 ^ (L / 4) := by
  dsimp only [selChildTbl]
  rw [length_encodeArray, List.length_map, List.length_range]
  have hw : 2 ^ treeWselWord L ≤ 2 ^ treeB2 L :=
    Nat.pow_le_pow_right (by norm_num) (treeWselWord_le_B2 hL)
  have h1 : treeG2 L * treeWleaf L ≤ L ^ 4 * (Nat.log 2 L + 4) := by
    dsimp only [treeG2, treeWleaf]
    have hL4 : L ≤ L ^ 4 := by
      calc L = L * 1 := (Nat.mul_one L).symm
        _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L (Nat.one_le_pow 3 L (by omega))
        _ = L ^ 4 := by ring
    exact Nat.mul_le_mul hL4 (by omega)
  calc 2 ^ treeWselWord L * treeG2 L * treeWleaf L
      = 2 ^ treeWselWord L * (treeG2 L * treeWleaf L) := by ring
    _ ≤ 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) := Nat.mul_le_mul hw h1
    _ ≤ 2 ^ (L / 4) := two_pow_B2_mul_L4_le hL

theorem selChildTbl_get {enc : List Bool} {base L word rem : ℕ} (hL : 2 ^ 26 ≤ L)
    (hs : HasSlice enc base (selChildTbl L))
    (hword : word < 2 ^ treeWselWord L) (hrem : rem < treeG2 L) :
    readBits enc (base + (word * treeG2 L + rem) * treeWleaf L) (treeWleaf L) =
      selChildVal (treeR L) (treeWcum L) word rem := by
  have hG2_pos : 0 < treeG2 L := by dsimp only [treeG2]; omega
  have hidx : word * treeG2 L + rem < 2 ^ treeWselWord L * treeG2 L := by
    have h1 : (word + 1) * treeG2 L ≤ 2 ^ treeWselWord L * treeG2 L :=
      Nat.mul_le_mul_right _ hword
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (word * treeG2 L + rem) / treeG2 L = word := by
    rw [Nat.mul_comm, Nat.mul_add_div hG2_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hmod : (word * treeG2 L + rem) % treeG2 L = rem := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hval_lt : selChildVal (treeR L) (treeWcum L) word rem < 2 ^ treeWleaf L := by
    have h1 := selChildVal_lt (r := treeR L) (W_cum := treeWcum L) (word := word) (rem := rem)
      (by have := treeR_ge hL; omega)
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h4 : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ treeWleaf L :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [treeWleaf]; omega)
    have h1' : selChildVal (treeR L) (treeWcum L) word rem < L := lt_of_lt_of_le h1 h2
    exact lt_of_lt_of_le (h1'.trans h3) h4
  have hr := hasSlice_readBits_encodeArray hs (i := word * treeG2 L + rem) (by simp [hidx])
    (by simp only [List.getElem_map, List.getElem_range, hdiv, hmod]; exact hval_lt)
  simpa only [List.getElem_map, List.getElem_range, hdiv, hmod] using hr

/-! ## Table 3: `selLeafTbl` (0-based `rem`-th `1`-bit inside a `B₂`-bit microblock) -/

/-- Position `t < B₂` of the `(rem + 1)`-st `1`-bit in bit-pattern `pat` (default `0`). -/
def selLeafVal (B₂ pat rem : ℕ) : ℕ :=
  ((List.range B₂).find? fun t =>
    decide ((pat / 2 ^ t) % 2 = 1 ∧ popPrefixVal pat t = rem + 1)).getD 0

theorem selLeafVal_lt {B₂ pat rem : ℕ} (hB₂ : 0 < B₂) : selLeafVal B₂ pat rem < B₂ := by
  dsimp only [selLeafVal]
  cases h : (List.range B₂).find? (fun t =>
      decide ((pat / 2 ^ t) % 2 = 1 ∧ popPrefixVal pat t = rem + 1)) with
  | none => simpa using hB₂
  | some t => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

/-- Exact specification of `selLeafVal`: finds the unique `off < B₂` with bit `1` and inclusive
popcount `rem + 1`. -/
theorem selLeafVal_spec {B₂ pat rem off : ℕ} (hoff : off < B₂)
    (hbit : (pat / 2 ^ off) % 2 = 1) (hpop : popPrefixVal pat off = rem + 1) :
    selLeafVal B₂ pat rem = off := by
  dsimp only [selLeafVal]
  let p : ℕ → Bool := fun t => decide ((pat / 2 ^ t) % 2 = 1 ∧ popPrefixVal pat t = rem + 1)
  have hr : List.range B₂ = List.range off ++ off :: (List.range B₂).drop (off + 1) := by
    have h1 := List.take_append_getElem (by simp [hoff] : off < (List.range B₂).length)
    have h2 := List.take_append_drop (off + 1) (List.range B₂)
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    have htk : (List.range B₂).take off = List.range off := by
      apply List.ext_getElem (by simp; omega); intro i _ _; simp
    rw [htk, List.getElem_range] at h2; exact h2.symm
  have hpop_step : ∀ t, popPrefixVal pat (t + 1) =
      popPrefixVal pat t + if (pat / 2 ^ (t + 1)) % 2 = 1 then 1 else 0 := fun t => by
    dsimp only [popPrefixVal]
    rw [List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h : (pat / 2 ^ (t + 1)) % 2 = 1 <;> simp [h]
  have hnone : (List.range off).find? p = none := by
    rw [List.find?_eq_none]
    intro t ht; simp only [p, decide_eq_true_eq, not_and]
    intro _ heq
    have ht_lt : t < off := List.mem_range.mp ht
    have hle1 : popPrefixVal pat t ≤ popPrefixVal pat (off - 1) :=
      popPrefixVal_mono pat (by omega)
    have hst := hpop_step (off - 1)
    rw [show off - 1 + 1 = off by omega, hbit, hpop] at hst
    simp only [↓reduceIte] at hst; omega
  have hfind : (List.range B₂).find? p = some off := by
    rw [hr, List.find?_append, hnone]; simp [p, hbit, hpop]
  rw [hfind]; rfl

/-- Flat `selLeafTbl` table of `2 ^ B₂ * B₂` entries of width `treeWleaf L`. -/
def selLeafTbl (L : ℕ) : List Bool :=
  encodeArray (treeWleaf L) ((List.range (2 ^ treeB2 L * treeB2 L)).map fun idx =>
    selLeafVal (treeB2 L) (idx / treeB2 L) (idx % treeB2 L))

theorem length_selLeafTbl_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    (selLeafTbl L).length ≤ 2 ^ (L / 4) := by
  dsimp only [selLeafTbl]
  rw [length_encodeArray, List.length_map, List.length_range]
  have h1 : treeB2 L * treeWleaf L ≤ L ^ 4 * (Nat.log 2 L + 4) := by
    have hB : treeB2 L ≤ L := Nat.div_le_self L 8
    have hL4 : L ≤ L ^ 4 := by
      calc L = L * 1 := (Nat.mul_one L).symm
        _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L (Nat.one_le_pow 3 L (by omega))
        _ = L ^ 4 := by ring
    dsimp only [treeWleaf]; exact Nat.mul_le_mul (hB.trans hL4) (by omega)
  calc 2 ^ treeB2 L * treeB2 L * treeWleaf L
      = 2 ^ treeB2 L * (treeB2 L * treeWleaf L) := by ring
    _ ≤ 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (L / 4) := two_pow_B2_mul_L4_le hL

theorem selLeafTbl_get {enc : List Bool} {base L pat rem : ℕ} (hL : 2 ^ 26 ≤ L)
    (hs : HasSlice enc base (selLeafTbl L))
    (hpat : pat < 2 ^ treeB2 L) (hrem : rem < treeB2 L) :
    readBits enc (base + (pat * treeB2 L + rem) * treeWleaf L) (treeWleaf L) =
      selLeafVal (treeB2 L) pat rem := by
  have hB2_pos : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hidx : pat * treeB2 L + rem < 2 ^ treeB2 L * treeB2 L := by
    have h1 : (pat + 1) * treeB2 L ≤ 2 ^ treeB2 L * treeB2 L := Nat.mul_le_mul_right _ hpat
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (pat * treeB2 L + rem) / treeB2 L = pat := by
    rw [Nat.mul_comm, Nat.mul_add_div hB2_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hmod : (pat * treeB2 L + rem) % treeB2 L = rem := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hval_lt : selLeafVal (treeB2 L) pat rem < 2 ^ treeWleaf L := by
    have h1 := selLeafVal_lt (pat := pat) (rem := rem) hB2_pos
    have h2 : treeB2 L ≤ L := Nat.div_le_self L 8
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h4 : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ treeWleaf L :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [treeWleaf]; omega)
    have h1' : selLeafVal (treeB2 L) pat rem < L := lt_of_lt_of_le h1 h2
    exact lt_of_lt_of_le (h1'.trans h3) h4
  have hr := hasSlice_readBits_encodeArray hs (i := pat * treeB2 L + rem) (by simp [hidx])
    (by simp only [List.getElem_map, List.getElem_range, hdiv, hmod]; exact hval_lt)
  simpa only [List.getElem_map, List.getElem_range, hdiv, hmod] using hr

/-! ## Table 4: `lastLtTbl` (largest slot `c < lim` in `word` strictly below `target`) -/

/-- `1 + c*` for the largest `c* < lim` whose `W_exc`-bit slot in `word` is `< target`, else `0`. -/
def lastLtVal (W_exc word target lim : ℕ) : ℕ :=
  (((List.range lim).reverse.find? fun c =>
    decide ((word / 2 ^ (c * W_exc)) % 2 ^ W_exc < target)).map (· + 1)).getD 0

theorem lastLtVal_le (W_exc word target lim : ℕ) : lastLtVal W_exc word target lim ≤ lim := by
  dsimp only [lastLtVal]
  cases h : (List.range lim).reverse.find?
      (fun c => decide ((word / 2 ^ (c * W_exc)) % 2 ^ W_exc < target)) with
  | none => simp
  | some c =>
    have hc := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
    simp; omega

/-- `lastLtVal = 0` iff no slot `c < lim` has value strictly below `target`. -/
theorem lastLtVal_eq_zero_iff (W_exc word target lim : ℕ) :
    lastLtVal W_exc word target lim = 0 ↔
      ∀ c < lim, target ≤ (word / 2 ^ (c * W_exc)) % 2 ^ W_exc := by
  dsimp only [lastLtVal]
  cases h : (List.range lim).reverse.find?
      (fun c => decide ((word / 2 ^ (c * W_exc)) % 2 ^ W_exc < target)) with
  | none =>
    simp only [Option.map_none, Option.getD_none, true_iff]
    rw [List.find?_eq_none] at h
    intro c hc
    have h1 := h c (List.mem_reverse.mpr (List.mem_range.mpr hc))
    simp only [decide_eq_true_eq] at h1; omega
  | some c =>
    simp only [Option.map_some, Option.getD_some, Nat.succ_ne_zero, false_iff, not_forall]
    have hmem := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
    have hsat := of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1
    exact ⟨c, hmem, by omega⟩

/-- Exact characterization when `c* < lim` is the largest slot with value `< target`. -/
theorem lastLtVal_eq_succ_of_max {W_exc word target lim cStar : ℕ} (hcStar : cStar < lim)
    (hlt : (word / 2 ^ (cStar * W_exc)) % 2 ^ W_exc < target)
    (hafter : ∀ c, cStar < c → c < lim → target ≤ (word / 2 ^ (c * W_exc)) % 2 ^ W_exc) :
    lastLtVal W_exc word target lim = cStar + 1 := by
  dsimp only [lastLtVal]
  let p : ℕ → Bool := fun c => decide ((word / 2 ^ (c * W_exc)) % 2 ^ W_exc < target)
  have hr : (List.range lim).reverse =
      ((List.range lim).drop (cStar + 1)).reverse ++ cStar :: (List.range cStar).reverse := by
    have h1 := List.take_append_getElem (by simp [hcStar] : cStar < (List.range lim).length)
    have h2 := List.take_append_drop (cStar + 1) (List.range lim)
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    have htk : (List.range lim).take cStar = List.range cStar := by
      apply List.ext_getElem (by simp; omega); intro i _ _; simp
    rw [htk, List.getElem_range] at h2
    have hrev := congrArg List.reverse h2.symm
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hrev
  have hnone : ((List.range lim).drop (cStar + 1)).reverse.find? p = none := by
    rw [List.find?_eq_none]
    intro c hc
    have hmem := List.mem_reverse.mp hc
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    simp only [List.length_drop, List.length_range] at hidx
    simp only [List.getElem_drop, List.getElem_range]
    simp only [p, decide_eq_true_eq]
    have := hafter (cStar + 1 + idx) (by omega) (by omega); omega
  have hfind : (List.range lim).reverse.find? p = some cStar := by
    rw [hr, List.find?_append, hnone]; simp [p, hlt]
  rw [hfind]; rfl

/-- Stride `2 * B₁ + 2` for `target` in `lastLtTbl`. -/
@[expose] def treeTgtSpan (L : ℕ) : ℕ := 2 * treeB1 L + 2

/-- Stride `r + 1` for `lim` in `lastLtTbl`. -/
@[expose] def treeLimSpan (L : ℕ) : ℕ := treeR L + 1

/-- Flat `lastLtTbl` table indexed by `((word * treeTgtSpan L + target) * treeLimSpan L + lim)`. -/
def lastLtTbl (L : ℕ) : List Bool :=
  let S_t := treeTgtSpan L
  let S_l := treeLimSpan L
  encodeArray (treeWleaf L) ((List.range (2 ^ treeWminWord L * (S_t * S_l))).map fun idx =>
    let word := idx / (S_t * S_l)
    let rem := idx % (S_t * S_l)
    lastLtVal (treeWexc L) word (rem / S_l) (rem % S_l))

theorem length_lastLtTbl_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    (lastLtTbl L).length ≤ 2 ^ (L / 4) := by
  dsimp only [lastLtTbl, treeTgtSpan, treeLimSpan]
  rw [length_encodeArray, List.length_map, List.length_range]
  have hw : 2 ^ treeWminWord L ≤ 2 ^ treeB2 L :=
    Nat.pow_le_pow_right (by norm_num) (treeWminWord_le_B2 hL)
  have hB1 : 2 * treeB1 L + 2 ≤ L ^ 2 := by
    have h1 := treeB1_le_sq hL
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 : L * treeR L ≤ L ^ 2 := by nlinarith only [h2]
    have h4 : 16 ≤ L ^ 2 := by nlinarith only [hL]
    omega
  have hr : treeR L + 1 ≤ L := by
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 := treeR_sq_le L; have h4 := treeR_ge hL
    nlinarith only [h2, h3, h4]
  have hprod : (2 * treeB1 L + 2) * (treeR L + 1) * treeWleaf L ≤ L ^ 4 * (Nat.log 2 L + 4) := by
    have h1 : (2 * treeB1 L + 2) * (treeR L + 1) ≤ L ^ 3 := by
      calc (2 * treeB1 L + 2) * (treeR L + 1) ≤ L ^ 2 * L := Nat.mul_le_mul hB1 hr
        _ = L ^ 3 := by ring
    have h2 : L ^ 3 ≤ L ^ 4 := by
      calc L ^ 3 = L ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ L ^ 3 * L := Nat.mul_le_mul_left _ (by omega)
        _ = L ^ 4 := by ring
    dsimp only [treeWleaf]; exact Nat.mul_le_mul (h1.trans h2) (by omega)
  calc 2 ^ treeWminWord L * ((2 * treeB1 L + 2) * (treeR L + 1)) * treeWleaf L
      = 2 ^ treeWminWord L * ((2 * treeB1 L + 2) * (treeR L + 1) * treeWleaf L) := by ring
    _ ≤ 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) := Nat.mul_le_mul hw hprod
    _ ≤ 2 ^ (L / 4) := two_pow_B2_mul_L4_le hL

theorem lastLtTbl_get {enc : List Bool} {base L word target lim : ℕ} (hL : 2 ^ 26 ≤ L)
    (hs : HasSlice enc base (lastLtTbl L))
    (hword : word < 2 ^ treeWminWord L) (htgt : target < treeTgtSpan L)
    (hlim : lim < treeLimSpan L) :
    readBits enc (base +
      ((word * treeTgtSpan L + target) * treeLimSpan L + lim) * treeWleaf L) (treeWleaf L) =
      lastLtVal (treeWexc L) word target lim := by
  set S_t := treeTgtSpan L
  set S_l := treeLimSpan L
  have hSt_pos : 0 < S_t := by dsimp [S_t, treeTgtSpan]; omega
  have hSl_pos : 0 < S_l := by dsimp [S_l, treeLimSpan]; omega
  have hrem_lt : target * S_l + lim < S_t * S_l := by
    have h1 : (target + 1) * S_l ≤ S_t * S_l := Nat.mul_le_mul_right _ htgt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hidx_eq : (word * S_t + target) * S_l + lim = word * (S_t * S_l) + (target * S_l + lim) := by
    ring
  have hidx_lt : (word * S_t + target) * S_l + lim < 2 ^ treeWminWord L * (S_t * S_l) := by
    rw [hidx_eq]
    have h1 : (word + 1) * (S_t * S_l) ≤ 2 ^ treeWminWord L * (S_t * S_l) :=
      Nat.mul_le_mul_right _ hword
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv1 : ((word * S_t + target) * S_l + lim) / (S_t * S_l) = word := by
    rw [hidx_eq, Nat.mul_comm word, Nat.mul_add_div (Nat.mul_pos hSt_pos hSl_pos),
      Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod1 : ((word * S_t + target) * S_l + lim) % (S_t * S_l) = target * S_l + lim := by
    rw [hidx_eq, Nat.mul_comm word, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (target * S_l + lim) / S_l = target := by
    rw [Nat.mul_comm, Nat.mul_add_div hSl_pos, Nat.div_eq_of_lt hlim, Nat.add_zero]
  have hmod2 : (target * S_l + lim) % S_l = lim := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlim]
  have hval_lt : lastLtVal (treeWexc L) word target lim < 2 ^ treeWleaf L := by
    have h1 := lastLtVal_le (treeWexc L) word target lim
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h4 : 2 ^ treeWleaf L = 2 * 2 ^ (Nat.log 2 L + 1) := by
      dsimp only [treeWleaf]; rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [S_l, treeLimSpan] at hlim; omega
  dsimp only [lastLtTbl] at hs
  have hr := hasSlice_readBits_encodeArray hs (i := (word * S_t + target) * S_l + lim)
    (by simp only [List.length_map, List.length_range]; exact hidx_lt)
    (by
      simp only [List.getElem_map, List.getElem_range]
      change lastLtVal (treeWexc L) (((word * S_t + target) * S_l + lim) / (S_t * S_l))
        ((((word * S_t + target) * S_l + lim) % (S_t * S_l)) / S_l)
        ((((word * S_t + target) * S_l + lim) % (S_t * S_l)) % S_l) < 2 ^ treeWleaf L
      rw [hdiv1, hmod1, hdiv2, hmod2]; exact hval_lt)
  simp only [List.getElem_map, List.getElem_range] at hr
  change readBits enc (base + ((word * S_t + target) * S_l + lim) * treeWleaf L) (treeWleaf L) =
    lastLtVal (treeWexc L) (((word * S_t + target) * S_l + lim) / (S_t * S_l))
      ((((word * S_t + target) * S_l + lim) % (S_t * S_l)) / S_l)
      ((((word * S_t + target) * S_l + lim) % (S_t * S_l)) % S_l) at hr
  rwa [hdiv1, hmod1, hdiv2, hmod2] at hr

/-! ## Table 5: `bwdLeafTbl` (largest `t < off` in a `B₂`-bit microblock with excess `< relT`) -/

/-- `1 + t*` for the largest `t* < off` with `2 * popPrefixVal pat t* + B₂ - (t* + 1) < relT`,
else `0`. -/
def bwdLeafVal (B₂ pat off relT : ℕ) : ℕ :=
  (((List.range off).reverse.find? fun t =>
    decide (2 * popPrefixVal pat t + B₂ - (t + 1) < relT)).map (· + 1)).getD 0

theorem bwdLeafVal_le (B₂ pat off relT : ℕ) : bwdLeafVal B₂ pat off relT ≤ off := by
  dsimp only [bwdLeafVal]
  cases h : (List.range off).reverse.find?
      (fun t => decide (2 * popPrefixVal pat t + B₂ - (t + 1) < relT)) with
  | none => simp
  | some t =>
    have ht := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
    simp; omega

/-- `bwdLeafVal = 0` iff no `t < off` has shifted local excess strictly below `relT`. -/
theorem bwdLeafVal_eq_zero_iff (B₂ pat off relT : ℕ) :
    bwdLeafVal B₂ pat off relT = 0 ↔
      ∀ t < off, relT ≤ 2 * popPrefixVal pat t + B₂ - (t + 1) := by
  dsimp only [bwdLeafVal]
  cases h : (List.range off).reverse.find?
      (fun t => decide (2 * popPrefixVal pat t + B₂ - (t + 1) < relT)) with
  | none =>
    simp only [Option.map_none, Option.getD_none, true_iff]
    rw [List.find?_eq_none] at h
    intro t ht
    have h1 := h t (List.mem_reverse.mpr (List.mem_range.mpr ht))
    simp only [decide_eq_true_eq] at h1; omega
  | some t =>
    simp only [Option.map_some, Option.getD_some, Nat.succ_ne_zero, false_iff, not_forall]
    have hmem := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
    have hsat := of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1
    exact ⟨t, hmem, by omega⟩

/-- Exact characterization when `t* < off` is the largest local offset with shifted excess `< relT`.
-/
theorem bwdLeafVal_eq_succ_of_max {B₂ pat off relT tStar : ℕ} (htStar : tStar < off)
    (hlt : 2 * popPrefixVal pat tStar + B₂ - (tStar + 1) < relT)
    (hafter : ∀ t, tStar < t → t < off → relT ≤ 2 * popPrefixVal pat t + B₂ - (t + 1)) :
    bwdLeafVal B₂ pat off relT = tStar + 1 := by
  dsimp only [bwdLeafVal]
  let p : ℕ → Bool := fun t => decide (2 * popPrefixVal pat t + B₂ - (t + 1) < relT)
  have hr : (List.range off).reverse =
      ((List.range off).drop (tStar + 1)).reverse ++ tStar :: (List.range tStar).reverse := by
    have h1 := List.take_append_getElem (by simp [htStar] : tStar < (List.range off).length)
    have h2 := List.take_append_drop (tStar + 1) (List.range off)
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    have htk : (List.range off).take tStar = List.range tStar := by
      apply List.ext_getElem (by simp; omega); intro i _ _; simp
    rw [htk, List.getElem_range] at h2
    have hrev := congrArg List.reverse h2.symm
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hrev
  have hnone : ((List.range off).drop (tStar + 1)).reverse.find? p = none := by
    rw [List.find?_eq_none]
    intro t ht
    have hmem := List.mem_reverse.mp ht
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    simp only [List.length_drop, List.length_range] at hidx
    simp only [List.getElem_drop, List.getElem_range]
    simp only [p, decide_eq_true_eq]
    have := hafter (tStar + 1 + idx) (by omega) (by omega); omega
  have hfind : (List.range off).reverse.find? p = some tStar := by
    rw [hr, List.find?_append, hnone]; simp [p, hlt]
  rw [hfind]; rfl

/-- Stride `B₂ + 1` for `off` in `bwdLeafTbl`. -/
@[expose] def treeOffSpan (L : ℕ) : ℕ := treeB2 L + 1

/-- Stride `2 * B₂ + 2` for `relT` in `bwdLeafTbl`. -/
@[expose] def treeRelTSpan (L : ℕ) : ℕ := 2 * treeB2 L + 2

/-- Flat `bwdLeafTbl` table indexed by `((pat * treeOffSpan L + off) * treeRelTSpan L + relT)`. -/
def bwdLeafTbl (L : ℕ) : List Bool :=
  let S_o := treeOffSpan L
  let S_r := treeRelTSpan L
  encodeArray (treeWleaf L) ((List.range (2 ^ treeB2 L * (S_o * S_r))).map fun idx =>
    let pat := idx / (S_o * S_r)
    let rem := idx % (S_o * S_r)
    bwdLeafVal (treeB2 L) pat (rem / S_r) (rem % S_r))

theorem length_bwdLeafTbl_le {L : ℕ} (hL : 2 ^ 26 ≤ L) :
    (bwdLeafTbl L).length ≤ 2 ^ (L / 4) := by
  dsimp only [bwdLeafTbl, treeOffSpan, treeRelTSpan]
  rw [length_encodeArray, List.length_map, List.length_range]
  have h1 : (treeB2 L + 1) * (2 * treeB2 L + 2) * treeWleaf L ≤ L ^ 4 * (Nat.log 2 L + 4) := by
    have hB : treeB2 L + 1 ≤ L := by dsimp [treeB2]; omega
    have h2B : 2 * treeB2 L + 2 ≤ L := by dsimp [treeB2]; omega
    have hsq : (treeB2 L + 1) * (2 * treeB2 L + 2) ≤ L ^ 2 := by
      calc (treeB2 L + 1) * (2 * treeB2 L + 2) ≤ L * L := Nat.mul_le_mul hB h2B
        _ = L ^ 2 := by ring
    have hL4 : L ^ 2 ≤ L ^ 4 := by
      calc L ^ 2 = L ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 L (by omega))
        _ = L ^ 4 := by ring
    dsimp only [treeWleaf]; exact Nat.mul_le_mul (hsq.trans hL4) (by omega)
  calc 2 ^ treeB2 L * ((treeB2 L + 1) * (2 * treeB2 L + 2)) * treeWleaf L
      = 2 ^ treeB2 L * ((treeB2 L + 1) * (2 * treeB2 L + 2) * treeWleaf L) := by ring
    _ ≤ 2 ^ treeB2 L * (L ^ 4 * (Nat.log 2 L + 4)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (L / 4) := two_pow_B2_mul_L4_le hL

theorem bwdLeafTbl_get {enc : List Bool} {base L pat off relT : ℕ} (hL : 2 ^ 26 ≤ L)
    (hs : HasSlice enc base (bwdLeafTbl L))
    (hpat : pat < 2 ^ treeB2 L) (hoff : off < treeOffSpan L) (hrel : relT < treeRelTSpan L) :
    readBits enc (base +
      ((pat * treeOffSpan L + off) * treeRelTSpan L + relT) * treeWleaf L) (treeWleaf L) =
      bwdLeafVal (treeB2 L) pat off relT := by
  set S_o := treeOffSpan L
  set S_r := treeRelTSpan L
  have hSo_pos : 0 < S_o := by dsimp [S_o, treeOffSpan]; omega
  have hSr_pos : 0 < S_r := by dsimp [S_r, treeRelTSpan]; omega
  have hrem_lt : off * S_r + relT < S_o * S_r := by
    have h1 : (off + 1) * S_r ≤ S_o * S_r := Nat.mul_le_mul_right _ hoff
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hidx_eq : (pat * S_o + off) * S_r + relT = pat * (S_o * S_r) + (off * S_r + relT) := by
    ring
  have hidx_lt : (pat * S_o + off) * S_r + relT < 2 ^ treeB2 L * (S_o * S_r) := by
    rw [hidx_eq]
    have h1 : (pat + 1) * (S_o * S_r) ≤ 2 ^ treeB2 L * (S_o * S_r) := Nat.mul_le_mul_right _ hpat
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv1 : ((pat * S_o + off) * S_r + relT) / (S_o * S_r) = pat := by
    rw [hidx_eq, Nat.mul_comm pat, Nat.mul_add_div (Nat.mul_pos hSo_pos hSr_pos),
      Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod1 : ((pat * S_o + off) * S_r + relT) % (S_o * S_r) = off * S_r + relT := by
    rw [hidx_eq, Nat.mul_comm pat, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (off * S_r + relT) / S_r = off := by
    rw [Nat.mul_comm, Nat.mul_add_div hSr_pos, Nat.div_eq_of_lt hrel, Nat.add_zero]
  have hmod2 : (off * S_r + relT) % S_r = relT := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrel]
  have hval_lt : bwdLeafVal (treeB2 L) pat off relT < 2 ^ treeWleaf L := by
    have h1 := bwdLeafVal_le (treeB2 L) pat off relT
    have h2 : treeB2 L ≤ L := Nat.div_le_self L 8
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h4 : 2 ^ treeWleaf L = 2 * 2 ^ (Nat.log 2 L + 1) := by
      dsimp only [treeWleaf]; rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [S_o, treeOffSpan] at hoff; omega
  dsimp only [bwdLeafTbl] at hs
  have hr := hasSlice_readBits_encodeArray hs (i := (pat * S_o + off) * S_r + relT)
    (by simp only [List.length_map, List.length_range]; exact hidx_lt)
    (by
      simp only [List.getElem_map, List.getElem_range]
      change bwdLeafVal (treeB2 L) (((pat * S_o + off) * S_r + relT) / (S_o * S_r))
        ((((pat * S_o + off) * S_r + relT) % (S_o * S_r)) / S_r)
        ((((pat * S_o + off) * S_r + relT) % (S_o * S_r)) % S_r) < 2 ^ treeWleaf L
      rw [hdiv1, hmod1, hdiv2, hmod2]; exact hval_lt)
  simp only [List.getElem_map, List.getElem_range] at hr
  change readBits enc (base + ((pat * S_o + off) * S_r + relT) * treeWleaf L) (treeWleaf L) =
    bwdLeafVal (treeB2 L) (((pat * S_o + off) * S_r + relT) / (S_o * S_r))
      ((((pat * S_o + off) * S_r + relT) % (S_o * S_r)) / S_r)
      ((((pat * S_o + off) * S_r + relT) % (S_o * S_r)) % S_r) at hr
  rwa [hdiv1, hmod1, hdiv2, hmod2] at hr

theorem length_popPrefixTbl (L : ℕ) :
    (popPrefixTbl L).length = 2 ^ treeB2 L * treeB2 L * treeWpop L := by
  simp [popPrefixTbl, length_encodeArray]

theorem length_selChildTbl (L : ℕ) :
    (selChildTbl L).length = 2 ^ treeWselWord L * treeG2 L * treeWleaf L := by
  simp [selChildTbl, length_encodeArray]

theorem length_selLeafTbl (L : ℕ) :
    (selLeafTbl L).length = 2 ^ treeB2 L * treeB2 L * treeWleaf L := by
  simp [selLeafTbl, length_encodeArray]

theorem length_lastLtTbl (L : ℕ) :
    (lastLtTbl L).length = 2 ^ treeWminWord L * (treeTgtSpan L * treeLimSpan L) * treeWleaf L := by
  simp [lastLtTbl, length_encodeArray]

theorem length_bwdLeafTbl (L : ℕ) :
    (bwdLeafTbl L).length = 2 ^ treeB2 L * (treeOffSpan L * treeRelTSpan L) * treeWleaf L := by
  simp [bwdLeafTbl, length_encodeArray]

theorem treeB2_eq (L : ℕ) : treeB2 L = L / 8 := rfl
theorem treeB1_eq (L : ℕ) : treeB1 L = treeB2 L * treeR L := rfl
theorem treeG1_eq (L : ℕ) : treeG1 L = L ^ 3 := rfl
theorem treeG2_eq (L : ℕ) : treeG2 L = L := rfl
theorem treeWpos_eq (L : ℕ) : treeWpos L = L + 3 := rfl
theorem treeWptr_eq (L : ℕ) : treeWptr L = L + 6 := rfl
theorem treeWrm_eq (L : ℕ) : treeWrm L = 2 * Nat.log 2 L + 4 := rfl
theorem treeWcum_eq (L : ℕ) : treeWcum L = Nat.log 2 L + 2 := rfl
theorem treeWselWord_eq (L : ℕ) : treeWselWord L = treeR L * treeWcum L := rfl
theorem treeWexc_eq (L : ℕ) : treeWexc L = 2 * Nat.log 2 L + 4 := rfl
theorem treeWminWord_eq (L : ℕ) : treeWminWord L = treeR L * treeWexc L := rfl
theorem treeWrel1_eq (L : ℕ) : treeWrel1 L = 5 * Nat.log 2 L + 6 := rfl
theorem treeWoff2_eq (L : ℕ) : treeWoff2 L = 6 * Nat.log 2 L + 10 := rfl
theorem treeWl2Rec_eq (L : ℕ) : treeWl2Rec L = treeWrel1 L + 1 + treeWoff2 L := rfl
theorem treeWpop_eq (L : ℕ) : treeWpop L = Nat.log 2 L + 1 := rfl
theorem treeWleaf_eq (L : ℕ) : treeWleaf L = Nat.log 2 L + 2 := rfl
theorem treeTgtSpan_eq (L : ℕ) : treeTgtSpan L = 2 * treeB1 L + 2 := rfl
theorem treeLimSpan_eq (L : ℕ) : treeLimSpan L = treeR L + 1 := rfl
theorem treeOffSpan_eq (L : ℕ) : treeOffSpan L = treeB2 L + 1 := rfl
theorem treeRelTSpan_eq (L : ℕ) : treeRelTSpan L = 2 * treeB2 L + 2 := rfl

end Papers.arxiv_1811_01248
