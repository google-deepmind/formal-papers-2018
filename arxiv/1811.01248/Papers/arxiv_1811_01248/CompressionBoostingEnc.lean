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

public import Papers.arxiv_1811_01248.CompressionBoostingMath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression-Boosted Bit-Arena Encoding and Space Bounds (Lemma 6)

This module constructs the bit-arena serialization `encodeCB` of the block-boosted transition bit
array `bitArrayB D` (`B`), proves its non-asymptotic space bound simultaneously for every
`0 ≤ k ≤ max 0 (α · log_σ m - 2)` (`length_encodeCB_le`), proves the payload-size and header-width
bounds (`cbLarge_payload_bounds`), and proves the asymptotic `o(m)` decay `cbOverhead_sublinear`
for Lemma 6 (`lemma:compression_boosting`, `main.tex:219-241`) of Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.cbLargeL`: threshold separating direct and block-boosted regimes.
* `Papers.arxiv_1811_01248.encodeCB`: bit-arena serialization of the compression-boosted
  encoding of `bitArrayB D`.
* `Papers.arxiv_1811_01248.cbOverhead`: explicit `o(m)` space overhead function for Lemma 6.

## Main results

* `Papers.arxiv_1811_01248.cbLarge_payload_bounds`: payload bit-length and header-width bounds
  in the large regime.
* `Papers.arxiv_1811_01248.length_encodeCB_le`: non-asymptotic simultaneous space bound
  `m · H_k(T(D)) + 1.443 · m + cbOverhead α σ m`.
* `Papers.arxiv_1811_01248.cbOverhead_sublinear`: `cbOverhead α σ m = o(m)` whenever
  `2 ≤ σ ≤ m ^ δ` (`δ < 1`, `α < 1`).
-/

public section

namespace Papers.arxiv_1811_01248

open Finset Cslib.WordRAM

/-! ## Elementary base-2 logarithm helper and threshold parameters -/

/-- Helper: `x < 2 ^ (k + 1)` implies `Nat.log 2 x ≤ k`. -/
theorem nat_log2_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ (k + 1)) : Nat.log 2 x ≤ k := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hx).mpr h)

/-- Threshold `L₀ = max (4 · denseThresholdL) (⌊log₂(rrrConst + 1)⌋ + 100)` separating the
direct small-trie regime (`tag = 0`) from the block-boosted large regime (`tag = 1`). -/
def cbLargeL : ℕ :=
  max (4 * denseThresholdL) (Nat.log 2 (rrrConst + 1) + 100)

theorem cbLargeL_ge_four_thresh : 4 * denseThresholdL ≤ cbLargeL :=
  le_max_left _ _

theorem rrrConst_lt_two_pow_of_cbLargeL {L : ℕ} (hL : cbLargeL ≤ L) :
    rrrConst < 2 ^ L := by
  have h1 : rrrConst + 1 < 2 ^ (Nat.log 2 (rrrConst + 1) + 1) := lt_two_pow_log_succ _
  have h2 : Nat.log 2 (rrrConst + 1) + 1 ≤ L := by
    have := le_max_right (4 * denseThresholdL) (Nat.log 2 (rrrConst + 1) + 100)
    change Nat.log 2 (rrrConst + 1) + 100 ≤ cbLargeL at this; omega
  exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) h2)

/-! ## Component encoders and bit-arena layout for `encodeCB` -/

/-- Per-block Lemma 2 payload for linear block `blk < cbTotalBlocks (trieEdgeCount D) σ`. -/
noncomputable def cbPayBlk {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) (blk : ℕ) :
    List Bool :=
  let m := trieEdgeCount D
  let t := cbNumBlocksPerChar m σ
  if h : blk < cbTotalBlocks m σ then
    have ht : 0 < t := cbNumBlocksPerChar_pos hσ
    have hc : blk / t < σ :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
    Classical.choose
      (lemma_rrr_explicit (cbBlockFn D hσ ⟨blk / t, hc⟩ ⟨blk % t, Nat.mod_lt blk ht⟩))
  else []

/-- Lemma 2 payload for the unary selector array `cbUnaryS D hσ`. -/
noncomputable def cbPayS {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List Bool :=
  Classical.choose (lemma_rrr_explicit (cbUnaryS D hσ))

/-- Direct Lemma 2 payload for `bitArrayB D` (used in the small regime `tag = 0`). -/
noncomputable def cbPayDirect {σ : ℕ} (D : List (List (Fin σ))) : List Bool :=
  Classical.choose (lemma_rrr_explicit (bitArrayB D))

/-- Concatenated per-block payloads `allPay`. -/
noncomputable def cbAllPay {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List Bool :=
  ((List.range (cbTotalBlocks (trieEdgeCount D) σ)).map (cbPayBlk D hσ)).flatten

/-- Block pointer array `ptrs` giving bit offsets into `cbAllPay`. -/
noncomputable def cbPtrs {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List ℕ :=
  let chunks := (List.range (cbTotalBlocks (trieEdgeCount D) σ)).map (cbPayBlk D hσ)
  (List.range (cbTotalBlocks (trieEdgeCount D) σ)).map fun blk =>
    ((chunks.take blk).map List.length).sum

/-- Block prefix-sum array `prefs` storing `cbPref D hσ blk` for `blk < N_blk`. -/
def cbPrefs {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List ℕ :=
  (List.range (cbTotalBlocks (trieEdgeCount D) σ)).map (cbPref D hσ)

/-- Fixed 12-entry header for the large-regime block-boosted encoding. -/
noncomputable def cbLargeHeader {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List ℕ :=
  let m := trieEdgeCount D
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ
  let allPay := cbAllPay D hσ
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  [m + 1, b, t, denseHb (m + N), denseHb b, denseHb (cbBlkLen m σ (t - 1)), wPtr, wPos,
    0, payS.length, payS.length + N * wPtr, payS.length + N * wPtr + N * wPos]

/-- Header bit-width for the large-regime encoding. -/
noncomputable def cbLargeWhdr {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : ℕ :=
  let m := trieEdgeCount D
  let b := cbBlockSize m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ
  let allPay := cbAllPay D hσ
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let payLen := payS.length + N * wPtr + N * wPos + allPay.length
  Nat.log 2 (max (m + 1) (max b (max (denseHb (m + N)) (max (denseHb b) payLen))) + 1) + 1

/-- Bit-arena serialization of the compression-boosted encoding of `bitArrayB D`
(`main.tex:226, 240`). -/
noncomputable def encodeCB {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) : List Bool :=
  let m := trieEdgeCount D
  if Nat.log 2 (m + 1) < cbLargeL ∨ m + 1 < σ then
    encodeNat 1 0 ++ cbPayDirect D
  else
    let payS := cbPayS D hσ
    let allPay := cbAllPay D hσ
    let wPtr := Nat.log 2 (allPay.length + 1) + 1
    let wPos := Nat.log 2 (m + 1) + 1
    let wHdr := cbLargeWhdr D hσ
    encodeNat 1 1 ++
      encodeNat (denseHb (σ * (m + 1))) wHdr ++
      encodeArray wHdr (cbLargeHeader D hσ) ++
      payS ++
      encodeArray wPtr (cbPtrs D hσ) ++
      encodeArray wPos (cbPrefs D hσ) ++
      allPay

/-! ## Semantic API lemmas for component encoders -/

theorem cbPayDirect_spec {σ : ℕ} (D : List (List (Fin σ))) :
    ((cbPayDirect D).length : ℝ) ≤
      Real.logb 2 (Nat.choose (σ * (trieEdgeCount D + 1)) (popcount (bitArrayB D)) : ℝ) +
        rrrOverhead (σ * (trieEdgeCount D + 1)) (popcount (bitArrayB D)) ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 44 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (cbPayDirect D) →
      ∀ env : ℕ → ℕ,
        env regDenseBase = base →
        env regDenseHb = denseHb (σ * (trieEdgeCount D + 1)) →
        (∀ k, 1 ≤ k → k ≤ popcount (bitArrayB D) → env regDenseArg = k →
          ∃ t ≤ rrrSelectExpr.stepBound,
            evalExpr w enc S_work scratch text env rrrSelectExpr =
              some (selPos (bitArrayB D) k, t)) ∧
        (∀ pos (hpos : pos < σ * (trieEdgeCount D + 1)), env regDenseArg = pos →
          ∃ t ≤ rrrPartialRankExpr.stepBound,
            evalExpr w enc S_work scratch text env rrrPartialRankExpr =
              some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t))) := by
  have h := Classical.choose_spec (lemma_rrr_explicit (bitArrayB D))
  exact ⟨h.1, fun hw he hs env eB eH =>
    ⟨(h.2 hw he hs env eB eH).1, (h.2 hw he hs env eB eH).2.1⟩⟩

theorem cbPayS_spec {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    let m := trieEdgeCount D
    let N := cbTotalBlocks m σ
    ((cbPayS D hσ).length : ℝ) ≤
      Real.logb 2 (Nat.choose (m + N) (popcount (cbUnaryS D hσ)) : ℝ) +
        rrrOverhead (m + N) (popcount (cbUnaryS D hσ)) ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 44 * (m + N + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (cbPayS D hσ) →
      ∀ env : ℕ → ℕ,
        env regDenseBase = base →
        env regDenseHb = denseHb (m + N) →
        (∀ k, 1 ≤ k → k ≤ popcount (cbUnaryS D hσ) → env regDenseArg = k →
          ∃ t ≤ rrrSelectExpr.stepBound,
            evalExpr w enc S_work scratch text env rrrSelectExpr =
              some (selPos (cbUnaryS D hσ) k, t)) ∧
        (∀ pos (hpos : pos < m + N), env regDenseArg = pos →
          ∃ t ≤ rrrPartialRankExpr.stepBound,
            evalExpr w enc S_work scratch text env rrrPartialRankExpr =
              some (partialRankVal (cbUnaryS D hσ) ⟨pos, hpos⟩, t))) := by
  have h := Classical.choose_spec (lemma_rrr_explicit (cbUnaryS D hσ))
  exact ⟨h.1, fun hw he hs env eB eH =>
    ⟨(h.2 hw he hs env eB eH).1, (h.2 hw he hs env eB eH).2.1⟩⟩

theorem cbPayBlk_eq {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) {blk : ℕ}
    (hblk : blk < cbTotalBlocks (trieEdgeCount D) σ) :
    let m := trieEdgeCount D
    let t := cbNumBlocksPerChar m σ
    have ht : 0 < t := cbNumBlocksPerChar_pos hσ
    have hc : blk / t < σ :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hblk ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
    cbPayBlk D hσ blk =
      Classical.choose
        (lemma_rrr_explicit (cbBlockFn D hσ ⟨blk / t, hc⟩ ⟨blk % t, Nat.mod_lt blk ht⟩)) := by
  intro m t ht hc
  unfold cbPayBlk; dsimp only
  split_ifs
  rfl

theorem length_cbLargeHeader {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    (cbLargeHeader D hσ).length = 12 := by rfl

theorem cbLargeHeader_eq {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    let m := trieEdgeCount D
    let b := cbBlockSize m σ
    let t := cbNumBlocksPerChar m σ
    let N := cbTotalBlocks m σ
    let payS := cbPayS D hσ
    let allPay := cbAllPay D hσ
    let wPtr := Nat.log 2 (allPay.length + 1) + 1
    let wPos := Nat.log 2 (m + 1) + 1
    cbLargeHeader D hσ =
      [m + 1, b, t, denseHb (m + N), denseHb b, denseHb (cbBlkLen m σ (t - 1)), wPtr, wPos,
        0, payS.length, payS.length + N * wPtr, payS.length + N * wPtr + N * wPos] := by rfl

theorem length_cbPtrs {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    (cbPtrs D hσ).length = cbTotalBlocks (trieEdgeCount D) σ := by
  simp [cbPtrs]

theorem length_cbPrefs {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    (cbPrefs D hσ).length = cbTotalBlocks (trieEdgeCount D) σ := by
  simp [cbPrefs]

theorem cbPrefs_getElem {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) {blk : ℕ}
    (hblk : blk < cbTotalBlocks (trieEdgeCount D) σ) :
    (cbPrefs D hσ)[blk]'(by rw [length_cbPrefs]; exact hblk) = cbPref D hσ blk := by
  simp [cbPrefs]

theorem encodeCB_of_small {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    (h : Nat.log 2 (trieEdgeCount D + 1) < cbLargeL ∨ trieEdgeCount D + 1 < σ) :
    encodeCB D hσ = encodeNat 1 0 ++ cbPayDirect D := by
  unfold encodeCB; simp only [h, ↓reduceIte]

theorem encodeCB_of_large {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    (hL : cbLargeL ≤ Nat.log 2 (trieEdgeCount D + 1)) (hσm : σ ≤ trieEdgeCount D + 1) :
    let m := trieEdgeCount D
    let payS := cbPayS D hσ
    let allPay := cbAllPay D hσ
    let wPtr := Nat.log 2 (allPay.length + 1) + 1
    let wPos := Nat.log 2 (m + 1) + 1
    let wHdr := cbLargeWhdr D hσ
    encodeCB D hσ =
      encodeNat 1 1 ++
        encodeNat (denseHb (σ * (m + 1))) wHdr ++
        encodeArray wHdr (cbLargeHeader D hσ) ++
        payS ++
        encodeArray wPtr (cbPtrs D hσ) ++
        encodeArray wPos (cbPrefs D hσ) ++
        allPay := by
  have hnot : ¬ (Nat.log 2 (trieEdgeCount D + 1) < cbLargeL ∨ trieEdgeCount D + 1 < σ) := by omega
  unfold encodeCB; simp only [hnot, ↓reduceIte]

theorem hasSlice_cbAllPay_blk {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    {enc : List Bool} {allBase blk : ℕ}
    (hsAll : HasSlice enc allBase (cbAllPay D hσ))
    (hblk : blk < cbTotalBlocks (trieEdgeCount D) σ) :
    let m := trieEdgeCount D
    let t := cbNumBlocksPerChar m σ
    have ht : 0 < t := cbNumBlocksPerChar_pos hσ
    have hc : blk / t < σ :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hblk ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
    let ptr := (cbPtrs D hσ)[blk]'(by rw [length_cbPtrs]; exact hblk)
    ptr ≤ (cbAllPay D hσ).length ∧
    HasSlice enc (allBase + ptr)
      (Classical.choose
        (lemma_rrr_explicit (cbBlockFn D hσ ⟨blk / t, hc⟩ ⟨blk % t, Nat.mod_lt blk ht⟩))) := by
  intro m t ht hc ptr
  let chunks := (List.range (cbTotalBlocks (trieEdgeCount D) σ)).map (cbPayBlk D hσ)
  have hptr_eq : ptr = ((chunks.take blk).map List.length).sum := by
    change (cbPtrs D hσ)[blk]'(by rw [length_cbPtrs]; exact hblk) = _
    simp only [cbPtrs, chunks, List.getElem_map, List.getElem_range]
  have hptr_le : ptr ≤ (cbAllPay D hσ).length := by
    rw [hptr_eq]
    have hsp := List.take_append_drop blk chunks
    have hlen : (cbAllPay D hσ).length = (chunks.map List.length).sum := by
      unfold cbAllPay; exact List.length_flatten
    conv_rhs => rw [hlen, ← hsp, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hsl : HasSlice enc (allBase + ptr) (cbPayBlk D hσ blk) := by
    rw [hptr_eq]
    have h1 := hasSlice_flatten_get (chunks := chunks) hsAll (i := blk)
      (by simp only [chunks, List.length_map, List.length_range]; exact hblk)
    simpa only [chunks, List.getElem_map, List.getElem_range] using h1
  rw [cbPayBlk_eq D hσ hblk] at hsl
  exact ⟨hptr_le, hsl⟩

/-! ## Explicit `o(m)` space overhead and analytic bounds -/

/-- Constant bit-length cap for the finite small-trie regime (`Nat.log 2 (m + 1) < cbLargeL`
and `σ ≤ m + 1`). -/
noncomputable def cbSmallConst : ℝ :=
  1 + (2 : ℝ) ^ cbLargeL * (cbLargeL : ℝ) + 3 * (2 : ℝ) ^ cbLargeL +
    700000000 * 64 * (2 : ℝ) ^ cbLargeL + 60 * (2 * (cbLargeL : ℝ) + 20) + (rrrConst : ℝ)

/-- Explicit `o(m)` overhead function for Lemma 6 parameterized by `α ∈ (0, 1)`. -/
noncomputable def cbOverhead (α : ℝ) (σ m : ℕ) : ℝ :=
  let L : ℝ := (Nat.log 2 (m + 1) : ℝ)
  let N : ℝ := (cbTotalBlocks m σ : ℝ)
  let T : ℕ := Nat.log 2 (m + 1) + 1
  cbSmallConst +
    2 * (m : ℝ) ^ α * (L + 1) ^ 2 +
    N * (70 * L + 1300 + (rrrConst : ℝ) + 44800000000 * (L + 1)) +
    44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 T : ℝ) + 4)) +
    700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
    200 * L + 2000 + (rrrConst : ℝ)

private theorem rrrOverhead_bound_basic (n k : ℕ) :
    rrrOverhead n k ≤
      44800000000 * (k : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 k : ℝ) + 4)) +
        60 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) + (rrrConst : ℝ) := by
  rw [rrrOverhead_eq]
  have h1 := logb_sq_div_sqrt_le_div_fourth_root (x := (Nat.log 2 k : ℝ) + 4)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 k)])
  have hmul : 700000000 * (k : ℝ) * (Real.logb 2 ((Nat.log 2 k : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 k : ℝ) + 4) ≤
      44800000000 * (k : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 k : ℝ) + 4)) := by
    have heq1 : 700000000 * (k : ℝ) * (Real.logb 2 ((Nat.log 2 k : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 k : ℝ) + 4) =
        700000000 * (k : ℝ) *
          ((Real.logb 2 ((Nat.log 2 k : ℝ) + 4)) ^ 2 / Real.sqrt ((Nat.log 2 k : ℝ) + 4)) := by
      ring
    have heq2 : 44800000000 * (k : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 k : ℝ) + 4)) =
        700000000 * (k : ℝ) * (64 / Real.sqrt (Real.sqrt ((Nat.log 2 k : ℝ) + 4))) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

private theorem logb_logb_le_linear (n : ℕ) :
    Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) ≤ (Nat.log 2 (n + 16) : ℝ) + 10 := by
  have hlt : (n : ℝ) + 16 < (2 : ℝ) ^ (Nat.log 2 (n + 16) + 1) := by
    exact_mod_cast lt_two_pow_log_succ (n + 16)
  have hlb1 : Real.logb 2 ((n : ℝ) + 16) ≤ (Nat.log 2 (n + 16) : ℝ) + 1 := by
    calc Real.logb 2 ((n : ℝ) + 16)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 (n + 16) + 1)) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt.le
      _ = (Nat.log 2 (n + 16) : ℝ) + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; push_cast; ring
  have hx_pos : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 16) + 4 := by
    have : (0 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 16) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog_le : Real.logb 2 (Real.logb 2 ((n : ℝ) + 16) + 4) ≤
      Real.logb 2 ((n : ℝ) + 16) + 4 := by
    rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    have h2 : Real.log (Real.logb 2 ((n : ℝ) + 16) + 4) ≤
        (1 / 2) * (Real.logb 2 ((n : ℝ) + 16) + 4) := by
      have hsq : Real.log (Real.logb 2 ((n : ℝ) + 16) + 4) =
          2 * Real.log (Real.sqrt (Real.logb 2 ((n : ℝ) + 16) + 4)) := by
        conv_lhs => rw [← Real.sq_sqrt hx_pos.le]
        rw [Real.log_pow]; norm_num
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      have hsr : Real.sqrt (Real.logb 2 ((n : ℝ) + 16) + 4) ≤
          (Real.logb 2 ((n : ℝ) + 16) + 4) / 4 + 1 := by
        have hsq2 : (Real.logb 2 ((n : ℝ) + 16) + 4) ≤
            ((Real.logb 2 ((n : ℝ) + 16) + 4) / 4 + 1) ^ 2 := by
          nlinarith [sq_nonneg ((Real.logb 2 ((n : ℝ) + 16) + 4) / 4 - 1)]
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq2⟩
      linarith
    nlinarith
  linarith

private theorem length_cbAllPay_eq_sum {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ) :
    (cbAllPay D hσ).length =
      ∑ c : Fin σ, ∑ i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ),
        (cbPayBlk D hσ (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val)).length := by
  let m := trieEdgeCount D
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  have ht : 0 < t := cbNumBlocksPerChar_pos hσ
  unfold cbAllPay
  rw [List.length_flatten, List.map_map]
  have h1 : ((List.range N).map (List.length ∘ cbPayBlk D hσ)).sum =
      ∑ blk ∈ Finset.range N, (cbPayBlk D hσ blk).length := by
    rw [← List.sum_toFinset _ List.nodup_range]; simp [List.toFinset_range]
  rw [h1, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_product']
  refine (Finset.sum_bij
    (fun (p : Fin σ × Fin t) _ =>
      (⟨p.1.val * t + p.2.val, by
        rw [show N = σ * t from cbTotalBlocks_eq m σ]
        have hmul := Nat.mul_le_mul_right t p.1.isLt
        rw [Nat.succ_mul] at hmul; have := p.2.isLt; omega⟩ : Fin N))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)).symm
  · intro ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ heq
    have hval : c₁.val * t + i₁.val = c₂.val * t + i₂.val := congrArg Fin.val heq
    have hc : c₁.val = c₂.val := by
      have ha : (c₁.val * t + i₁.val) / t = c₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i₁.isLt, Nat.add_zero]
      have hb : (c₂.val * t + i₂.val) / t = c₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero]
      rw [← ha, ← hb, hval]
    rw [hc] at hval
    exact Prod.ext (Fin.ext hc) (Fin.ext (Nat.add_left_cancel hval))
  · intro blk _
    have hc : blk.val / t < σ :=
      Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq blk.isLt ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
    refine ⟨(⟨blk.val / t, hc⟩, ⟨blk.val % t, Nat.mod_lt blk.val ht⟩), Finset.mem_univ _,
      Fin.ext ?_⟩
    change (blk.val / t) * t + blk.val % t = blk.val
    rw [Nat.mul_comm]; exact Nat.div_add_mod blk.val t

private theorem cbPayBlk_length_le {σ : ℕ} (D : List (List (Fin σ))) (hσ : 0 < σ)
    (c : Fin σ) (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) :
    ((cbPayBlk D hσ (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val)).length : ℝ) ≤
      Real.logb 2 (Nat.choose (cbBlkLen (trieEdgeCount D) σ i.val) (cbCount D hσ c i) : ℝ) +
        rrrOverhead (cbBlkLen (trieEdgeCount D) σ i.val) (cbCount D hσ c i) := by
  have ht : 0 < cbNumBlocksPerChar (trieEdgeCount D) σ := cbNumBlocksPerChar_pos hσ
  have hlt : c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val <
      cbTotalBlocks (trieEdgeCount D) σ := by
    rw [cbTotalBlocks_eq]
    have hmul := Nat.mul_le_mul_right (cbNumBlocksPerChar (trieEdgeCount D) σ) c.isLt
    rw [Nat.succ_mul] at hmul; have hi := i.isLt; omega
  have hdiv : (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) /
      cbNumBlocksPerChar (trieEdgeCount D) σ = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod : (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) %
      cbNumBlocksPerChar (trieEdgeCount D) σ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [cbPayBlk_eq D hσ hlt, cbCount_eq]
  have hc_lt : (c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) /
      cbNumBlocksPerChar (trieEdgeCount D) σ < σ :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt ((cbTotalBlocks_eq _ _).trans (Nat.mul_comm _ _)))
  have hc_eq : (⟨(c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) /
      cbNumBlocksPerChar (trieEdgeCount D) σ, hc_lt⟩ : Fin σ) = c := Fin.ext hdiv
  have hi_eq : (⟨(c.val * cbNumBlocksPerChar (trieEdgeCount D) σ + i.val) %
      cbNumBlocksPerChar (trieEdgeCount D) σ, Nat.mod_lt _ ht⟩ :
      Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)) = i := Fin.ext hmod
  have hgen : ∀ (c' : Fin σ) (i' : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ)),
      c' = c → i' = i →
      ((Classical.choose (lemma_rrr_explicit (cbBlockFn D hσ c' i'))).length : ℝ) ≤
        Real.logb 2 (Nat.choose (cbBlkLen (trieEdgeCount D) σ i.val)
          (popcount (cbBlockFn D hσ c i)) : ℝ) +
          rrrOverhead (cbBlkLen (trieEdgeCount D) σ i.val) (popcount (cbBlockFn D hσ c i)) := by
    intro c' i' hce hie
    subst hce; subst hie
    exact (Classical.choose_spec (lemma_rrr_explicit (cbBlockFn D hσ c' i'))).1
  exact hgen _ _ hc_eq hi_eq

/-- Length and `wHdr` bounds in the large regime (`cbLargeL ≤ L` and `σ ≤ m + 1`). -/
theorem cbLarge_payload_bounds {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (hL : cbLargeL ≤ Nat.log 2 (trieEdgeCount D + 1)) (hσm : σ ≤ trieEdgeCount D + 1) :
    let m := trieEdgeCount D
    let L := Nat.log 2 (m + 1)
    let N := cbTotalBlocks m σ
    let payS := cbPayS D (by omega)
    let allPay := cbAllPay D (by omega)
    let wPtr := Nat.log 2 (allPay.length + 1) + 1
    let wPos := Nat.log 2 (m + 1) + 1
    let payLen := payS.length + N * wPtr + N * wPos + allPay.length
    allPay.length ≤ 2 ^ (3 * L) ∧
    payS.length ≤ 2 ^ (3 * L) ∧
    payLen < 2 ^ (4 * L) ∧
    cbLargeWhdr D (by omega) ≤ 4 * L + 1 ∧
    cbLargeWhdr D (by omega) < 2 ^ denseHb (σ * (m + 1)) := by
  have hσ_pos : 0 < σ := by omega
  set m := trieEdgeCount D
  set L := Nat.log 2 (m + 1)
  set b := cbBlockSize m σ
  set t := cbNumBlocksPerChar m σ
  set N := cbTotalBlocks m σ
  set payS := cbPayS D hσ_pos
  set allPay := cbAllPay D hσ_pos
  have hL_ge : 2 ^ 28 ≤ L := by
    have h1 := cbLargeL_ge_four_thresh
    rw [denseThresholdL_eq] at h1; omega
  have h2L_le : 2 ^ L ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
  have hm_lt : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
  have hrrr_lt : rrrConst < m + 1 := lt_of_lt_of_le (rrrConst_lt_two_pow_of_cbLargeL hL) h2L_le
  have hN_le : N ≤ 2 * (m + 1) := by
    have h1 : N ≤ (m + 1) / (L + 1) ^ 2 + σ := cbTotalBlocks_le (m := m) hσ_pos
    have h2 : (m + 1) / (L + 1) ^ 2 ≤ m + 1 := Nat.div_le_self _ _
    omega
  have hb_le : b ≤ (m + 1) * (L + 1) ^ 2 := by
    rw [show b = σ * (L + 1) ^ 2 from cbBlockSize_eq m σ]
    exact Nat.mul_le_mul_right _ hσm
  have hLsq_lt : (L + 1) ^ 2 < 2 ^ L := by
    have h1 : L + 1 < 2 ^ (L / 2) := by
      have h2 := Nat.lt_two_pow_self (n := L / 2 - 4)
      have hp : 2 ^ (L / 2) = 16 * 2 ^ (L / 2 - 4) := by
        calc 2 ^ (L / 2) = 2 ^ (4 + (L / 2 - 4)) := congrArg (2 ^ ·) (by omega)
          _ = 16 * 2 ^ (L / 2 - 4) := by rw [Nat.pow_add]
      omega
    have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    rw [← Nat.pow_mul] at hsq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_right (by decide) (by omega))
  -- Step A: `allPay.length ≤ 2 ^ (3 * L)`
  have hall_le : allPay.length ≤ 2 ^ (3 * L) := by
    have hsum_R : (allPay.length : ℝ) ≤
        ∑ c : Fin σ, ∑ i : Fin t,
          (Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) +
            rrrOverhead (cbBlkLen m σ i.val) (cbCount D hσ_pos c i)) := by
      rw [length_cbAllPay_eq_sum D hσ_pos]; push_cast
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ =>
        cbPayBlk_length_le D hσ_pos c i
    have hper : ∀ c : Fin σ, ∀ i : Fin t,
        Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) +
          rrrOverhead (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
        (cbBlkLen m σ i.val : ℝ) + 44800000000 * (cbCount D hσ_pos c i : ℝ) +
          60 * ((L : ℝ) + 20) + ((m : ℝ) + 1) := fun c i => by
      have hch : Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) ≤
          (cbBlkLen m σ i.val : ℝ) := by
        have hpos : (0 : ℝ) < (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (cbCount_le_blkLen D hσ_pos c i))
        have hle2 : Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) ≤
            2 ^ cbBlkLen m σ i.val := Nat.choose_le_two_pow _ _
        calc Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ cbBlkLen m σ i.val) :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos (by exact_mod_cast hle2)
          _ = (cbBlkLen m σ i.val : ℝ) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      have hro := rrrOverhead_bound_basic (cbBlkLen m σ i.val) (cbCount D hσ_pos c i)
      have hsr : (1 : ℝ) ≤
          Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (cbCount D hσ_pos c i))]
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hdiv_le : 44800000000 * (cbCount D hσ_pos c i : ℝ) /
          Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) ≤
          44800000000 * (cbCount D hσ_pos c i : ℝ) :=
        div_le_self (by positivity) hsr
      have hll : Real.logb 2 (Real.logb 2 ((cbBlkLen m σ i.val : ℝ) + 16) + 4) ≤
          (L : ℝ) + 20 := by
        have h1 := logb_logb_le_linear (cbBlkLen m σ i.val)
        have hbl : cbBlkLen m σ i.val ≤ m + 1 := by
          rw [cbBlkLen_eq]; exact (min_le_right _ _).trans (Nat.sub_le _ _)
        have hlog_le : Nat.log 2 (cbBlkLen m σ i.val + 16) ≤ L + 2 := by
          apply nat_log2_le_of_lt_pow
          have h16 : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hp3 : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hp2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hlog_R : (Nat.log 2 (cbBlkLen m σ i.val + 16) : ℝ) ≤ (L : ℝ) + 2 := by
          exact_mod_cast hlog_le
        linarith
      have hrrr_R : (rrrConst : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hrrr_lt.le
      linarith
    have hsum2 : (allPay.length : ℝ) ≤
        ((σ : ℝ) * ((m : ℝ) + 1)) + 44800000000 * (m : ℝ) +
          (N : ℝ) * (60 * ((L : ℝ) + 20) + ((m : ℝ) + 1)) := by
      have h1 : (allPay.length : ℝ) ≤
          ∑ c : Fin σ, ∑ i : Fin t,
            (((cbBlkLen m σ i.val : ℝ) + 44800000000 * (cbCount D hσ_pos c i : ℝ)) +
              (60 * ((L : ℝ) + 20) + ((m : ℝ) + 1))) :=
        hsum_R.trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => by
          linarith [hper c i])
      simp_rw [Finset.sum_add_distrib] at h1
      have hsb : ∑ _c : Fin σ, ∑ i : Fin t, (cbBlkLen m σ i.val : ℝ) =
          (σ : ℝ) * ((m : ℝ) + 1) := by
        have hinner : ∑ i : Fin t, (cbBlkLen m σ i.val : ℝ) = (m : ℝ) + 1 := by
          exact_mod_cast sum_cbBlkLen (m := m) hσ_pos
        simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsc : ∑ c : Fin σ, ∑ i : Fin t, 44800000000 * (cbCount D hσ_pos c i : ℝ) =
          44800000000 * (m : ℝ) := by
        simp_rw [← Finset.mul_sum]
        have : ∑ c : Fin σ, ∑ i : Fin t, (cbCount D hσ_pos c i : ℝ) = (m : ℝ) := by
          exact_mod_cast sum_cbCount_all D hσ_pos
        rw [this]
      have hconst1 : ∑ _c : Fin σ, ∑ _i : Fin t, (60 * ((L : ℝ) + 20)) =
          (N : ℝ) * (60 * ((L : ℝ) + 20)) := by
        rw [show N = σ * t from cbTotalBlocks_eq m σ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hconst2 : ∑ _c : Fin σ, ∑ _i : Fin t, (m : ℝ) + ∑ _c : Fin σ, ∑ _i : Fin t, (1 : ℝ) =
          (N : ℝ) * ((m : ℝ) + 1) := by
        rw [show N = σ * t from cbTotalBlocks_eq m σ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      linarith
    have hm1_R : (m : ℝ) + 1 < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hm_lt
    have hN_R : (N : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hN_le
    have hσ_R : (σ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hσm
    have hL_R : (L : ℝ) ≤ (m : ℝ) + 1 := by
      have : L ≤ m + 1 := (Nat.lt_two_pow_self (n := L)).le.trans h2L_le
      exact_mod_cast this
    have hpoly : (allPay.length : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
      have hcoeff : (allPay.length : ℝ) ≤ 100000000000 * ((m : ℝ) + 1) ^ 2 := by
        have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : (σ : ℝ) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
        have h2 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
        have h3 : (N : ℝ) * (60 * ((L : ℝ) + 20) + ((m : ℝ) + 1)) ≤
            3000 * ((m : ℝ) + 1) ^ 2 := by
          have : 60 * ((L : ℝ) + 20) + ((m : ℝ) + 1) ≤ 1500 * ((m : ℝ) + 1) := by nlinarith
          nlinarith
        linarith
      have hpow_c : (100000000000 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * L + 2) := by
        calc ((m : ℝ) + 1) ^ 2
            ≤ ((2 : ℝ) ^ (L + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          _ = (2 : ℝ) ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; ring
      have htot : (2 : ℝ) ^ (37 : ℕ) * (2 : ℝ) ^ (2 * L + 2) ≤ (2 : ℝ) ^ (3 * L) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    exact_mod_cast hpoly
  -- Step B: `payS.length ≤ 2 ^ (3 * L)`
  have hpayS_le : payS.length ≤ 2 ^ (3 * L) := by
    have hsp := (cbPayS_spec D hσ_pos).1
    rw [popcount_cbUnaryS] at hsp
    have hch : Real.logb 2 (Nat.choose (m + N) m : ℝ) ≤ (m : ℝ) + (N : ℝ) := by
      have hpos : (0 : ℝ) < (Nat.choose (m + N) m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m N))
      have hle2 : Nat.choose (m + N) m ≤ 2 ^ (m + N) := Nat.choose_le_two_pow _ _
      calc Real.logb 2 (Nat.choose (m + N) m : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (m + N)) :=
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos (by exact_mod_cast hle2)
        _ = (m : ℝ) + (N : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; push_cast; ring
    have hro := rrrOverhead_bound_basic (m + N) m
    have hsr : (1 : ℝ) ≤ Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) := by
      have : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)]
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hdiv_le : 44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) ≤
        44800000000 * (m : ℝ) := div_le_self (by positivity) hsr
    have hll : Real.logb 2 (Real.logb 2 (((m + N : ℕ) : ℝ) + 16) + 4) ≤ (L : ℝ) + 20 := by
      have h1 := logb_logb_le_linear (m + N)
      have hlog_le : Nat.log 2 (m + N + 16) ≤ L + 4 := by
        apply nat_log2_le_of_lt_pow
        have h16 : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (by omega))
        have hp5 : 2 ^ (L + 4 + 1) = 32 * 2 ^ L := by
          calc 2 ^ (L + 4 + 1) = 2 ^ (5 + L) := congrArg (2 ^ ·) (by omega)
            _ = 32 * 2 ^ L := by rw [Nat.pow_add]
        have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hlog_R : (Nat.log 2 (m + N + 16) : ℝ) ≤ (L : ℝ) + 4 := by exact_mod_cast hlog_le
      push_cast at h1 ⊢; linarith
    have hrrr_R : (rrrConst : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hrrr_lt.le
    have hN_R : (N : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast hN_le
    have hL_R : (L : ℝ) ≤ (m : ℝ) + 1 := by
      have : L ≤ m + 1 := (Nat.lt_two_pow_self (n := L)).le.trans h2L_le
      exact_mod_cast this
    have h1 : (payS.length : ℝ) ≤ 100000000000 * ((m : ℝ) + 1) := by
      have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hm1_R : (m : ℝ) + 1 < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hm_lt
    have hpow_c : (100000000000 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
    have htot : (2 : ℝ) ^ (37 : ℕ) * (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (3 * L) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpoly : (payS.length : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by nlinarith
    exact_mod_cast hpoly
  -- Step C: `payLen < 2 ^ (4 * L)` and `cbLargeWhdr` bounds
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let payLen := payS.length + N * wPtr + N * wPos + allPay.length
  have hwPtr_le : wPtr ≤ 3 * L + 2 := by
    have h1 : Nat.log 2 (allPay.length + 1) ≤ 3 * L := by
      apply nat_log2_le_of_lt_pow
      have hp : 2 ^ (3 * L + 1) = 2 * 2 ^ (3 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hge2 : 2 ≤ 2 ^ (3 * L) := le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    dsimp [wPtr]; omega
  have haux_le : N * wPtr + N * wPos ≤ 2 ^ (3 * L) := by
    have h1 : N * wPtr + N * wPos ≤ 2 * (m + 1) * (4 * L + 3) := by
      have ha : N * wPtr ≤ 2 * (m + 1) * (3 * L + 2) := Nat.mul_le_mul hN_le hwPtr_le
      have hb' : N * wPos ≤ 2 * (m + 1) * (L + 1) := Nat.mul_le_mul hN_le le_rfl
      nlinarith only [ha, hb']
    have h2 : 2 * (m + 1) * (4 * L + 3) ≤ 2 ^ (3 * L) := by
      have ha : 2 * (m + 1) < 2 ^ (L + 2) := by
        have hp : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hb' : 4 * L + 3 < 2 ^ L := by
        have hlt := Nat.lt_two_pow_self (n := L - 4)
        have hp : 2 ^ L = 16 * 2 ^ (L - 4) := by
          calc 2 ^ L = 2 ^ (4 + (L - 4)) := congrArg (2 ^ ·) (by omega)
            _ = 16 * 2 ^ (L - 4) := by rw [Nat.pow_add]
        omega
      have hmul := Nat.mul_le_mul ha.le hb'.le
      rw [← Nat.pow_add] at hmul
      exact hmul.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h1.trans h2
  have hpay_lt : payLen < 2 ^ (4 * L) := by
    have h1 : payLen ≤ 3 * 2 ^ (3 * L) := by dsimp [payLen]; omega
    have h2 : 3 * 2 ^ (3 * L) < 4 * 2 ^ (3 * L) := by
      have : 0 < 2 ^ (3 * L) := Nat.two_pow_pos _; omega
    have h3 : 4 * 2 ^ (3 * L) = 2 ^ (3 * L + 2) := by
      calc 4 * 2 ^ (3 * L) = 2 ^ 2 * 2 ^ (3 * L) := rfl
        _ = 2 ^ (2 + 3 * L) := (Nat.pow_add 2 2 (3 * L)).symm
        _ = 2 ^ (3 * L + 2) := congrArg (2 ^ ·) (by omega)
    have h4 : 2 ^ (3 * L + 2) ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb_lt4 : b < 2 ^ (4 * L) := by
    have h1 := Nat.mul_le_mul hm_lt.le hLsq_lt.le
    rw [← Nat.pow_add] at h1
    exact lt_of_le_of_lt (hb_le.trans h1) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hhb_lt4 : ∀ x, x < 2 ^ (4 * L) → denseHb x < 2 ^ (4 * L) := fun x hx => by
    rw [denseHb_eq]
    have h1 : Nat.log 2 (x + 16) ≤ 4 * L := by
      apply nat_log2_le_of_lt_pow
      have hp : 2 ^ (4 * L + 1) = 2 * 2 ^ (4 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h16 : 16 ≤ 2 ^ (4 * L) := le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h2 : Nat.log 2 (4 * Nat.log 2 (x + 16) + 64) ≤ 4 * Nat.log 2 (x + 16) + 64 :=
      Nat.log_le_self 2 _
    have h3 : 4 * (4 * L) + 64 + 2 < 2 ^ (4 * L) := by
      have hlt := Nat.lt_two_pow_self (n := 4 * L - 6)
      have hp : 2 ^ (4 * L) = 64 * 2 ^ (4 * L - 6) := by
        calc 2 ^ (4 * L) = 2 ^ (6 + (4 * L - 6)) := congrArg (2 ^ ·) (by omega)
          _ = 64 * 2 ^ (4 * L - 6) := by rw [Nat.pow_add]
      omega
    omega
  have hmN_lt4 : m + N < 2 ^ (4 * L) := by
    have h1 : m + N ≤ 3 * (m + 1) := by omega
    have h2 : 4 * 2 ^ (L + 1) = 2 ^ (L + 3) := by
      calc 4 * 2 ^ (L + 1) = 2 ^ 2 * 2 ^ (L + 1) := rfl
        _ = 2 ^ (2 + (L + 1)) := (Nat.pow_add 2 2 (L + 1)).symm
        _ = 2 ^ (L + 3) := congrArg (2 ^ ·) (by omega)
    have h3 : 2 ^ (L + 3) ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hwhdr_le : cbLargeWhdr D hσ_pos ≤ 4 * L + 1 := by
    have hdef : cbLargeWhdr D hσ_pos =
        Nat.log 2 (max (m + 1) (max b (max (denseHb (m + N)) (max (denseHb b) payLen))) + 1) + 1 :=
      rfl
    have hmax_lt : max (m + 1) (max b (max (denseHb (m + N)) (max (denseHb b) payLen))) + 1 <
        2 ^ (4 * L + 1) := by
      have h1 : m + 1 < 2 ^ (4 * L) :=
        lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 := hhb_lt4 (m + N) hmN_lt4
      have h3 := hhb_lt4 b hb_lt4
      have hp : 2 ^ (4 * L + 1) = 2 * 2 ^ (4 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hge2 : 2 ≤ 2 ^ (4 * L) := le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hlog := nat_log2_le_of_lt_pow hmax_lt
    rw [hdef]; omega
  have hwhdr_lt_hb : cbLargeWhdr D hσ_pos < 2 ^ denseHb (σ * (m + 1)) := by
    rw [denseHb_eq]
    have h1 : 4 * Nat.log 2 (σ * (m + 1) + 16) + 64 <
        2 ^ (Nat.log 2 (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) + 1) := lt_two_pow_log_succ _
    have h2 : 2 ^ (Nat.log 2 (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) + 2) =
        2 * 2 ^ (Nat.log 2 (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : L ≤ Nat.log 2 (σ * (m + 1) + 16) := Nat.log_mono_right (by nlinarith)
    omega
  exact ⟨hall_le, hpayS_le, hpay_lt, hwhdr_le, hwhdr_lt_hb⟩

/-- Every entry of `cbLargeHeader D hσ` fits in `cbLargeWhdr D hσ` bits. -/
theorem cbLargeHeader_lt_two_pow_wHdr {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (hL : cbLargeL ≤ Nat.log 2 (trieEdgeCount D + 1)) :
    ∀ idx (hidx : idx < 12),
      (cbLargeHeader D (by omega))[idx]'(by rw [length_cbLargeHeader]; exact hidx) <
        2 ^ cbLargeWhdr D (by omega) := by
  have hσ_pos : 0 < σ := Nat.lt_of_lt_of_le (by decide) hσ
  let m := trieEdgeCount D
  let L := Nat.log 2 (m + 1)
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ_pos
  let allPay := cbAllPay D hσ_pos
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let wHdr := cbLargeWhdr D hσ_pos
  have h2L_le : 2 ^ L ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
  have hb_pos : 0 < b := cbBlockSize_pos hσ_pos
  have hN_pos : 0 < N := cbTotalBlocks_pos hσ_pos
  intro idx hidx
  have hpow_gt : max (m + 1) (max b (max (denseHb (m + N))
      (max (denseHb b) (payS.length + N * wPtr + N * wPos + allPay.length)))) < 2 ^ wHdr := by
    have := lt_two_pow_log_succ
      (max (m + 1) (max b (max (denseHb (m + N))
        (max (denseHb b) (payS.length + N * wPtr + N * wPos + allPay.length)))) + 1)
    change _ < 2 ^ wHdr at this; omega
  have ht_le : t ≤ m + 1 := by
    have ht1 : t ≤ (m + 1) / b + 1 := cbNumBlocksPerChar_le (m := m) hσ_pos
    have hb2 : 2 ≤ b := cbBlockSize_ge hσ
    have hd : (m + 1) / b ≤ m := by
      have : (m + 1) / b < m + 1 := by rw [Nat.div_lt_iff_lt_mul hb_pos]; nlinarith
      omega
    omega
  have hhbL_le : denseHb (cbBlkLen m σ (t - 1)) ≤ denseHb b := denseHb_mono cbBlkLen_le
  have hwP_le : wPtr ≤ payS.length + N * wPtr + N * wPos + allPay.length := by
    have : wPtr ≤ N * wPtr := Nat.le_mul_of_pos_left wPtr hN_pos
    omega
  have hwPs_le : wPos ≤ m + 1 := by
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := L)).trans_le h2L_le)
  have hL_ge : 2 ^ 28 ≤ L := by
    have h1 := cbLargeL_ge_four_thresh; rw [denseThresholdL_eq] at h1
    change cbLargeL ≤ L at hL; omega
  have hidx_cases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 := by omega
  change ([m + 1, b, t, denseHb (m + N), denseHb b, denseHb (cbBlkLen m σ (t - 1)), wPtr, wPos,
    0, payS.length, payS.length + N * wPtr, payS.length + N * wPtr + N * wPos])[idx]'(by
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]; exact hidx) < 2 ^ wHdr
  rcases hidx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> omega

/-! ## Non-asymptotic simultaneous space bound `length_encodeCB_le` -/

/-- Non-asymptotic simultaneous space bound for `encodeCB D`: holds simultaneously for every
`k : ℕ` with `k ≤ max 0 (α · log_σ m - 2)`. -/
theorem length_encodeCB_le {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (hσm : σ ≤ trieEdgeCount D + 1) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) (k : ℕ)
    (hk : (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (trieEdgeCount D : ℝ) - 2)) :
    ((encodeCB D (by omega)).length : ℝ) ≤
      (trieEdgeCount D : ℝ) * trieEntropy D k + 1.443 * (trieEdgeCount D : ℝ) +
        cbOverhead α σ (trieEdgeCount D) := by
  have hσ_pos : 0 < σ := by omega
  set m := trieEdgeCount D
  set L := Nat.log 2 (m + 1)
  set b := cbBlockSize m σ
  set t := cbNumBlocksPerChar m σ
  set N := cbTotalBlocks m σ
  have ht_pos : 0 < t := cbNumBlocksPerChar_pos hσ_pos
  have hN_pos : 0 < N := cbTotalBlocks_pos hσ_pos
  by_cases hsm : L < cbLargeL
  · -- Small-trie regime (`tag = 0`)
    rw [encodeCB_of_small D hσ_pos (Or.inl hsm), List.length_append, length_encodeNat,
      Nat.cast_add, Nat.cast_one]
    have hsp := (cbPayDirect_spec D).1
    rw [popcount_bitArrayB] at hsp
    have hm_le : m + 1 ≤ 2 ^ cbLargeL :=
      (lt_two_pow_log_succ (m + 1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hm_R : (m : ℝ) ≤ (2 : ℝ) ^ cbLargeL := by
      have : m ≤ 2 ^ cbLargeL := by omega
      exact_mod_cast this
    have hσ_R : (σ : ℝ) ≤ (2 : ℝ) ^ cbLargeL := by exact_mod_cast hσm.trans hm_le
    have hch : Real.logb 2 (Nat.choose (σ * (m + 1)) m : ℝ) ≤
        (2 : ℝ) ^ cbLargeL * (cbLargeL : ℝ) + 3 * (2 : ℝ) ^ cbLargeL := by
      by_cases hm0 : m = 0
      · simp only [hm0, Nat.choose_zero_right, Nat.cast_one, Real.logb_one]; positivity
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hle_m : m ≤ σ * (m + 1) := by nlinarith
        have h1 := logb_two_choose_le hm_pos hle_m
        have hdiv_le : ((σ * (m + 1) : ℕ) : ℝ) / (m : ℝ) ≤ 2 * (2 : ℝ) ^ cbLargeL := by
          have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          rw [div_le_iff₀ hm_posR]
          have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
            have : m + 1 ≤ 2 * m := by omega
            exact_mod_cast this
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) σ]
        have hlb_le : Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) / (m : ℝ)) ≤ (cbLargeL : ℝ) + 1 := by
          have hpos_div : (0 : ℝ) < ((σ * (m + 1) : ℕ) : ℝ) / (m : ℝ) := by positivity
          calc Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) / (m : ℝ))
              ≤ Real.logb 2 (2 * (2 : ℝ) ^ cbLargeL) :=
                Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_div hdiv_le
            _ = Real.logb 2 ((2 : ℝ) ^ (cbLargeL + 1)) := by rw [pow_succ, mul_comm]
            _ = (cbLargeL : ℝ) + 1 := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
                push_cast; ring
        have he2 : Real.logb 2 (Real.exp 1) ≤ 2 := by linarith [logb_two_exp_one_lt]
        have hcl_nn : (0 : ℝ) ≤ (cbLargeL : ℝ) := Nat.cast_nonneg _
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hro := rrrOverhead_bound_basic (σ * (m + 1)) m
    have hsr : (1 : ℝ) ≤ Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) := by
      have : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)]
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hdiv_le : 44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 4)) ≤
        700000000 * 64 * (2 : ℝ) ^ cbLargeL := by
      have h1 := div_le_self (by positivity : (0 : ℝ) ≤ 44800000000 * (m : ℝ)) hsr
      linarith
    have hll : Real.logb 2 (Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 4) ≤
        2 * (cbLargeL : ℝ) + 20 := by
      have h1 := logb_logb_le_linear (σ * (m + 1))
      have hlog_le : Nat.log 2 (σ * (m + 1) + 16) ≤ 2 * cbLargeL := by
        apply nat_log2_le_of_lt_pow
        have hmul : σ * (m + 1) ≤ 2 ^ (2 * cbLargeL) := by
          have := Nat.mul_le_mul (hσm.trans hm_le) hm_le
          rwa [← Nat.pow_add, ← Nat.two_mul] at this
        have hp : 2 ^ (2 * cbLargeL + 1) = 2 * 2 ^ (2 * cbLargeL) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have h16 : 16 < 2 ^ (2 * cbLargeL) := by
          have hc : 5 ≤ 2 * cbLargeL := by
            have := cbLargeL_ge_four_thresh; rw [denseThresholdL_eq] at this; omega
          exact lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) hc)
        omega
      have hlog_R : (Nat.log 2 (σ * (m + 1) + 16) : ℝ) ≤ 2 * (cbLargeL : ℝ) := by
        exact_mod_cast hlog_le
      push_cast at h1 ⊢; linarith
    have hent_nn : (0 : ℝ) ≤ (m : ℝ) * trieEntropy D k := by
      rw [trieEdgeCount_mul_trieEntropy, trieEntropyCost_eq]
      exact Finset.sum_nonneg fun _ _ => zeroOrderEntropyCost_nonneg _
    have hsmall_le : (1 : ℝ) + (cbPayDirect D).length ≤ cbSmallConst := by
      unfold cbSmallConst; linarith
    have hcb_ge : cbSmallConst ≤ cbOverhead α σ m := by
      unfold cbOverhead
      have h1 : (0 : ℝ) ≤ 2 * (m : ℝ) ^ α * ((Nat.log 2 (m + 1) : ℝ) + 1) ^ 2 := by positivity
      have h2 : (0 : ℝ) ≤ (cbTotalBlocks m σ : ℝ) *
          (70 * (Nat.log 2 (m + 1) : ℝ) + 1300 + (rrrConst : ℝ) +
            44800000000 * ((Nat.log 2 (m + 1) : ℝ) + 1)) := by positivity
      have h3 : (0 : ℝ) ≤ 44800000000 * (m : ℝ) /
          Real.sqrt (Real.sqrt ((Nat.log 2 (Nat.log 2 (m + 1) + 1) : ℝ) + 4)) := by positivity
      have h4 : (0 : ℝ) ≤ 700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m : ℝ) + 4) := by positivity
      have h5 : (0 : ℝ) ≤ 200 * (Nat.log 2 (m + 1) : ℝ) + 2000 + (rrrConst : ℝ) := by positivity
      linarith
    linarith [show (0 : ℝ) ≤ 1.443 * (m : ℝ) by positivity]
  · -- Large-trie regime (`tag = 1`)
    have hL : cbLargeL ≤ L := Nat.le_of_not_lt hsm
    set payS := cbPayS D hσ_pos
    set allPay := cbAllPay D hσ_pos
    set wPtr := Nat.log 2 (allPay.length + 1) + 1
    set wPos := Nat.log 2 (m + 1) + 1
    set wHdr := cbLargeWhdr D hσ_pos
    obtain ⟨hall_le, _, _, hwHdr_le, _⟩ := cbLarge_payload_bounds hσ D hL hσm
    have hL_ge : 2 ^ 28 ≤ L := by
      have h1 := cbLargeL_ge_four_thresh; rw [denseThresholdL_eq] at h1; omega
    have hN_le : N ≤ 2 * (m + 1) := by
      have h1 : N ≤ (m + 1) / (L + 1) ^ 2 + σ := cbTotalBlocks_le (m := m) hσ_pos
      have h2 : (m + 1) / (L + 1) ^ 2 ≤ m + 1 := Nat.div_le_self _ _
      omega
    have h2L_le : 2 ^ L ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
    have hm_lt : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
    rw [encodeCB_of_large D hσ_pos hL hσm]
    simp only [List.length_append, length_encodeNat, length_encodeArray, length_cbLargeHeader,
      length_cbPtrs, length_cbPrefs]
    -- Step 1: `payS.length`
    have hpayS_sp : (payS.length : ℝ) ≤
        (N : ℝ) * ((L : ℝ) + 6) +
          700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
          60 * ((L : ℝ) + 20) + (rrrConst : ℝ) := by
      have hsp := (cbPayS_spec D hσ_pos).1
      rw [popcount_cbUnaryS] at hsp
      have hsym : Nat.choose (m + N) m = Nat.choose (m + N) N := Nat.choose_symm_add
      rw [hsym] at hsp
      have hch := logb_two_choose_le hN_pos (Nat.le_add_left N m)
      have hdiv_le : ((m + N : ℕ) : ℝ) / (N : ℝ) ≤ (2 : ℝ) ^ (L + 3) := by
        have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        have hmN_le : ((m + N : ℕ) : ℝ) ≤ 3 * ((m : ℝ) + 1) := by
          have : m + N ≤ 3 * (m + 1) := by omega
          exact_mod_cast this
        have hm1_R : (m : ℝ) + 1 < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hm_lt
        have hpow : (2 : ℝ) ^ (L + 3) = 4 * (2 : ℝ) ^ (L + 1) := by
          rw [show L + 3 = 2 + (L + 1) by omega, pow_add]; norm_num
        rw [div_le_iff₀ hN_posR]; nlinarith
      have hlb_le : Real.logb 2 (((m + N : ℕ) : ℝ) / (N : ℝ)) ≤ (L : ℝ) + 3 := by
        calc Real.logb 2 (((m + N : ℕ) : ℝ) / (N : ℝ))
            ≤ Real.logb 2 ((2 : ℝ) ^ (L + 3)) :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv_le
          _ = (L : ℝ) + 3 := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
              push_cast; ring
      have hch2 : Real.logb 2 (Nat.choose (m + N) N : ℝ) ≤ (N : ℝ) * ((L : ℝ) + 6) := by
        have he2 : Real.logb 2 (Real.exp 1) ≤ 3 := by linarith [logb_two_exp_one_lt]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hll : Real.logb 2 (Real.logb 2 (((m + N : ℕ) : ℝ) + 16) + 4) ≤ (L : ℝ) + 20 := by
        have h1 := logb_logb_le_linear (m + N)
        have hlog_le : Nat.log 2 (m + N + 16) ≤ L + 4 := by
          apply nat_log2_le_of_lt_pow
          have h16 : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4)
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hp5 : 2 ^ (L + 4 + 1) = 32 * 2 ^ L := by
            calc 2 ^ (L + 4 + 1) = 2 ^ (5 + L) := congrArg (2 ^ ·) (by omega)
              _ = 32 * 2 ^ L := by rw [Nat.pow_add]
          have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hlog_R : (Nat.log 2 (m + N + 16) : ℝ) ≤ (L : ℝ) + 4 := by exact_mod_cast hlog_le
        push_cast at h1 ⊢; linarith
      rw [rrrOverhead_eq] at hsp; linarith
    -- Step 2: `allPay.length`
    let T_m := L + 1
    have hall_sp : (allPay.length : ℝ) ≤
        (∑ c : Fin σ, ∑ i : Fin t,
          Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ)) +
        (N : ℝ) * (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) +
        44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) := by
      rw [length_cbAllPay_eq_sum D hσ_pos]; push_cast
      have hper : ∀ c : Fin σ, ∀ i : Fin t,
          ((cbPayBlk D hσ_pos (c.val * t + i.val)).length : ℝ) ≤
            Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) +
            (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) +
            44800000000 * (cbCount D hσ_pos c i : ℝ) /
              Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) := fun c i => by
        have hsp' : ((cbPayBlk D hσ_pos (c.val * t + i.val)).length : ℝ) ≤
            Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) +
              rrrOverhead (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) :=
          cbPayBlk_length_le D hσ_pos c i
        have hro := rrrOverhead_bound_basic (cbBlkLen m σ i.val) (cbCount D hσ_pos c i)
        have hll : Real.logb 2 (Real.logb 2 ((cbBlkLen m σ i.val : ℝ) + 16) + 4) ≤
            (L : ℝ) + 20 := by
          have h1 := logb_logb_le_linear (cbBlkLen m σ i.val)
          have hbl : cbBlkLen m σ i.val ≤ m + 1 := by
            rw [cbBlkLen_eq]; exact (min_le_right _ _).trans (Nat.sub_le _ _)
          have hlog_le : Nat.log 2 (cbBlkLen m σ i.val + 16) ≤ L + 2 := by
            apply nat_log2_le_of_lt_pow
            have h16 : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4)
              (Nat.pow_le_pow_right (by decide) (by omega))
            have hp3 : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hp2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hp1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          have hlog_R : (Nat.log 2 (cbBlkLen m σ i.val + 16) : ℝ) ≤ (L : ℝ) + 2 := by
            exact_mod_cast hlog_le
          linarith
        have hsplit_term :
            44800000000 * (cbCount D hσ_pos c i : ℝ) /
              Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) ≤
            44800000000 * ((L : ℝ) + 1) +
              44800000000 * (cbCount D hσ_pos c i : ℝ) /
                Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) := by
          by_cases hlt_T : cbCount D hσ_pos c i < T_m
          · have hsr : (1 : ℝ) ≤
                Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) := by
              have : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4) := by
                rw [Real.le_sqrt (by norm_num) (by positivity)]
                linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (cbCount D hσ_pos c i))]
              rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
            have h1 := div_le_self (by positivity :
              (0 : ℝ) ≤ 44800000000 * (cbCount D hσ_pos c i : ℝ)) hsr
            have h2 : (cbCount D hσ_pos c i : ℝ) ≤ (L : ℝ) + 1 := by
              have : cbCount D hσ_pos c i ≤ L + 1 := by dsimp [T_m] at hlt_T; omega
              exact_mod_cast this
            have hnn : (0 : ℝ) ≤ 44800000000 * (cbCount D hσ_pos c i : ℝ) /
                Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) := by positivity
            nlinarith
          · have hlog_mono : Nat.log 2 T_m ≤ Nat.log 2 (cbCount D hσ_pos c i) :=
              Nat.log_mono_right (by omega)
            have hden : Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) ≤
                Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
                have : (Nat.log 2 T_m : ℝ) ≤ (Nat.log 2 (cbCount D hσ_pos c i) : ℝ) := by
                  exact_mod_cast hlog_mono
                linarith))
            have h1 : 44800000000 * (cbCount D hσ_pos c i : ℝ) /
                Real.sqrt (Real.sqrt ((Nat.log 2 (cbCount D hσ_pos c i) : ℝ) + 4)) ≤
                44800000000 * (cbCount D hσ_pos c i : ℝ) /
                  Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            have hnn : (0 : ℝ) ≤ 44800000000 * ((L : ℝ) + 1) := by positivity
            linarith
        linarith
      have hsum : ∑ c : Fin σ, ∑ i : Fin t, ((cbPayBlk D hσ_pos (c.val * t + i.val)).length : ℝ) ≤
          ∑ c : Fin σ, ∑ i : Fin t,
            (Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) +
              (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) +
              44800000000 * (cbCount D hσ_pos c i : ℝ) /
                Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4))) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hper c i
      simp_rw [Finset.sum_add_distrib] at hsum
      have hconst : ∑ _c : Fin σ, ∑ _i : Fin t, (60 * ((L : ℝ) + 20)) +
            ∑ _c : Fin σ, ∑ _i : Fin t, (rrrConst : ℝ) +
            ∑ _c : Fin σ, ∑ _i : Fin t, (44800000000 * ((L : ℝ) + 1)) =
          (N : ℝ) * (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) := by
        rw [show N = σ * t from cbTotalBlocks_eq m σ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hcnt : ∑ c : Fin σ, ∑ i : Fin t,
          44800000000 * (cbCount D hσ_pos c i : ℝ) /
            Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) =
          44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) := by
        have hrewrite : ∀ c : Fin σ, ∀ i : Fin t,
            44800000000 * (cbCount D hσ_pos c i : ℝ) /
              Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) =
            (44800000000 / Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4))) *
              (cbCount D hσ_pos c i : ℝ) := fun c i => by ring
        simp_rw [hrewrite, ← Finset.mul_sum]
        have : ∑ c : Fin σ, ∑ i : Fin t, (cbCount D hσ_pos c i : ℝ) = (m : ℝ) := by
          exact_mod_cast sum_cbCount_all D hσ_pos
        rw [this]; ring
      linarith
    -- Step 3: main binomial sum for `k = 0` and `1 ≤ k ≤ α log_σ m - 2`
    have hbinom : ∑ c : Fin σ, ∑ i : Fin t,
          Real.logb 2 (Nat.choose (cbBlkLen m σ i.val) (cbCount D hσ_pos c i) : ℝ) ≤
        (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) + 2 +
          2 * (m : ℝ) ^ α * ((L : ℝ) + 1) ^ 2 := by
      rw [trieEdgeCount_mul_trieEntropy]
      have he_lt : Real.logb 2 (Real.exp 1) < 1.443 := logb_two_exp_one_lt
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := cb_sum_logb_choose_zero D hσ_pos
        have hnn : (0 : ℝ) ≤ 2 * (m : ℝ) ^ α * ((L : ℝ) + 1) ^ 2 := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      · have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_ub : (k : ℝ) ≤ α * Real.logb (σ : ℝ) (m : ℝ) - 2 := by
          by_cases hneg : α * Real.logb (σ : ℝ) (m : ℝ) - 2 ≤ 0
          · rw [max_eq_left hneg] at hk; linarith
          · rw [max_eq_right (le_of_not_ge hneg)] at hk; exact hk
        have hpos := cb_sum_logb_choose_pos D hσ k
        have hσ1 : (1 : ℝ) < (σ : ℝ) := by exact_mod_cast (by omega : 1 < σ)
        have hm_posR : (0 : ℝ) < (m : ℝ) := by
          have : 1 ≤ m := by
            have h2 : 2 ^ 28 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
            have : 2 ≤ 2 ^ 28 := by decide
            omega
          exact_mod_cast this
        have hpow_le : ((σ : ℝ) ^ (k + 1)) * (b : ℝ) ≤ (m : ℝ) ^ α * ((L : ℝ) + 1) ^ 2 := by
          have hb_eq : (b : ℝ) = (σ : ℝ) * ((L : ℝ) + 1) ^ 2 := by
            rw [show b = σ * (L + 1) ^ 2 from cbBlockSize_eq m σ]; push_cast; rfl
          rw [hb_eq]
          have hsig_k2 : (σ : ℝ) ^ (k + 2) ≤ (m : ℝ) ^ α := by
            rw [← Real.rpow_natCast (σ : ℝ) (k + 2)]
            have hexp : ((k + 2 : ℕ) : ℝ) ≤ α * Real.logb (σ : ℝ) (m : ℝ) := by
              push_cast; linarith
            calc (σ : ℝ) ^ ((k + 2 : ℕ) : ℝ)
                ≤ (σ : ℝ) ^ (α * Real.logb (σ : ℝ) (m : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hσ1.le hexp
              _ = ((σ : ℝ) ^ (Real.logb (σ : ℝ) (m : ℝ))) ^ α := by
                  rw [mul_comm, Real.rpow_mul (by positivity)]
              _ = (m : ℝ) ^ α := by rw [Real.rpow_logb (by positivity) hσ1.ne' hm_posR]
          have hmul : (σ : ℝ) ^ (k + 1) * ((σ : ℝ) * ((L : ℝ) + 1) ^ 2) =
              (σ : ℝ) ^ (k + 2) * ((L : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hsig_k2 (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    -- Step 4: header, `wPtr`, `wPos`
    have hhb_le : denseHb (σ * (m + 1)) ≤ 8 * L + 82 := by
      rw [denseHb_eq]
      have hlog1 : Nat.log 2 (σ * (m + 1) + 16) ≤ 2 * L + 2 := by
        apply nat_log2_le_of_lt_pow
        have hmul : σ * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hσm
        have hsq : (m + 1) * (m + 1) < 2 ^ (2 * L + 2) := by
          have := Nat.mul_lt_mul_of_lt_of_lt hm_lt hm_lt
          rwa [← Nat.pow_add, show L + 1 + (L + 1) = 2 * L + 2 by omega] at this
        have hp : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h16 : 16 ≤ 2 ^ (2 * L + 2) := le_trans (by decide : 16 ≤ 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hlog2 : Nat.log 2 (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) ≤
          4 * Nat.log 2 (σ * (m + 1) + 16) + 64 := Nat.log_le_self 2 _
      omega
    have hwPtr_le : wPtr ≤ 3 * L + 1 := by
      have hall_le' : allPay.length ≤ 2 ^ (3 * L) := hall_le
      have : Nat.log 2 (allPay.length + 1) ≤ 3 * L := by
        apply nat_log2_le_of_lt_pow
        have hp : 2 ^ (3 * L + 1) = 2 * 2 ^ (3 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hge2 : 2 ≤ 2 ^ (3 * L) := le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      omega
    have hhb_R : (denseHb (σ * (m + 1)) : ℝ) ≤ 8 * (L : ℝ) + 82 := by exact_mod_cast hhb_le
    have hwHdr_R : (wHdr : ℝ) ≤ 4 * (L : ℝ) + 1 := by exact_mod_cast hwHdr_le
    have hwPtr_R : (wPtr : ℝ) ≤ 3 * (L : ℝ) + 1 := by exact_mod_cast hwPtr_le
    have hwPos_R : (wPos : ℝ) ≤ (L : ℝ) + 1 := by dsimp [wPos]; push_cast; linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hsc_nn : (0 : ℝ) ≤ cbSmallConst := by unfold cbSmallConst; positivity
    unfold cbOverhead
    change ((1 + denseHb (σ * (m + 1)) + 12 * wHdr + payS.length +
        N * wPtr + N * wPos + allPay.length : ℕ) : ℝ) ≤
      (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) +
        (cbSmallConst +
          2 * (m : ℝ) ^ α * ((L : ℝ) + 1) ^ 2 +
          (N : ℝ) * (70 * (L : ℝ) + 1300 + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) +
          44800000000 * (m : ℝ) / Real.sqrt (Real.sqrt ((Nat.log 2 T_m : ℝ) + 4)) +
          700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
          200 * (L : ℝ) + 2000 + (rrrConst : ℝ))
    have hN_ptr : (N : ℝ) * (wPtr : ℝ) ≤ (N : ℝ) * (3 * (L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hwPtr_R hN_nn
    have hN_pos : (N : ℝ) * (wPos : ℝ) ≤ (N : ℝ) * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hwPos_R hN_nn
    have hN_sum :
        (N : ℝ) * ((L : ℝ) + 6) + (N : ℝ) * (3 * (L : ℝ) + 1) + (N : ℝ) * ((L : ℝ) + 1) +
          (N : ℝ) * (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) ≤
        (N : ℝ) * (70 * (L : ℝ) + 1300 + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hfactor :
          ((L : ℝ) + 6) + (3 * (L : ℝ) + 1) + ((L : ℝ) + 1) +
            (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) ≤
          70 * (L : ℝ) + 1300 + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1) := by linarith
      calc _ = (N : ℝ) * (((L : ℝ) + 6) + (3 * (L : ℝ) + 1) + ((L : ℝ) + 1) +
              (60 * ((L : ℝ) + 20) + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hN_nn
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hhb_R, hwHdr_R, hpayS_sp, hall_sp, hbinom, hN_ptr, hN_pos, hN_sum, hsc_nn]

/-! ## Asymptotic `o(m)` decay of `cbOverhead` -/

/-- Asymptotic `o(m)` decay of `cbOverhead α σ m` whenever `2 ≤ σ ≤ m ^ δ` (`δ < 1`, `α < 1`). -/
theorem cbOverhead_sublinear {δ α : ℝ} (hδ1 : δ < 1) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ σ m : ℕ, 2 ≤ σ → M₀ ≤ m → (σ : ℝ) ≤ (m : ℝ) ^ δ →
      cbOverhead α σ m ≤ ε * (m : ℝ) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((cbSmallConst + 2000 + (rrrConst : ℝ)) / (ε / 6))
  obtain ⟨M₂, hM₂⟩ := rpow_mul_log_sq_le_eps hα1 (by linarith : 0 < ε / 12)
  set C_N : ℝ := 44800001370 + (rrrConst : ℝ)
  have hCN_pos : 0 < C_N := by dsimp [C_N]; positivity
  obtain ⟨M₃a, hM₃a⟩ := rpow_mul_log_sq_le_eps hδ1 (by positivity : 0 < ε / (12 * C_N))
  obtain ⟨K_L, hKL⟩ := exists_nat_gt (24 * C_N / ε)
  set M₃b := 2 ^ (K_L + 1)
  obtain ⟨K_T, hKT⟩ := exists_nat_gt ((268800000000 / ε) ^ 4)
  set M₄ := 2 ^ (2 ^ (K_T + 1))
  obtain ⟨M₅, hM₅⟩ := rrrOverhead_sublinear (ε / 6) (by linarith)
  obtain ⟨M₆, hM₆⟩ := rpow_mul_log_sq_le_eps (γ := 0) (by norm_num) (by linarith : 0 < ε / 1200)
  refine ⟨max (max (max M₁ M₂) (max M₃a M₃b)) (max (max M₄ M₅) (max M₆ 4)),
    fun σ m hσ hm hσm => ?_⟩
  have hm4 : 4 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set L := Nat.log 2 (m + 1)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  -- Term 1
  have ht1 : cbSmallConst + 2000 + (rrrConst : ℝ) ≤ (ε / 6) * (m : ℝ) := by
    have h1 : (cbSmallConst + 2000 + (rrrConst : ℝ)) / (ε / 6) ≤ (m : ℝ) :=
      hM₁.le.trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) hm))))
    have h2 := (div_le_iff₀ (by linarith : (0 : ℝ) < ε / 6)).mp h1
    linarith
  -- Term 2
  have ht2 : 2 * (m : ℝ) ^ α * ((L : ℝ) + 1) ^ 2 ≤ (ε / 6) * (m : ℝ) := by
    have h1 := hM₂ m (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) hm)))
    linarith
  -- Term 3
  have ht3 : (cbTotalBlocks m σ : ℝ) *
      (70 * (L : ℝ) + 1300 + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1)) ≤
      (ε / 6) * (m : ℝ) := by
    have hcoeff : 70 * (L : ℝ) + 1300 + (rrrConst : ℝ) + 44800000000 * ((L : ℝ) + 1) ≤
        C_N * ((L : ℝ) + 1) := by dsimp [C_N]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hN_le_R : (cbTotalBlocks m σ : ℝ) ≤
        ((m : ℝ) + 1) / ((L : ℝ) + 1) ^ 2 + (σ : ℝ) := by
      have h1 : cbTotalBlocks m σ ≤ (m + 1) / (L + 1) ^ 2 + σ := cbTotalBlocks_le (by omega)
      have h2 : (((m + 1) / (L + 1) ^ 2 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / ((L : ℝ) + 1) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hdm := Nat.div_mul_le_self (m + 1) ((L + 1) ^ 2)
        exact_mod_cast hdm
      have h3 : (cbTotalBlocks m σ : ℝ) ≤ (((m + 1) / (L + 1) ^ 2 : ℕ) : ℝ) + (σ : ℝ) := by
        exact_mod_cast h1
      linarith
    have hpartA : ((m : ℝ) + 1) / ((L : ℝ) + 1) ^ 2 * (C_N * ((L : ℝ) + 1)) ≤
        (ε / 12) * (m : ℝ) := by
      have hL_big : K_L + 1 ≤ L := by
        have hm3b : 2 ^ (K_L + 1) ≤ m := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have hKL_le : 24 * C_N / ε ≤ (L : ℝ) + 1 := by
        have : (K_L : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : K_L ≤ L + 1)
        linarith
      have hL_ne : (L : ℝ) + 1 ≠ 0 := by linarith
      have hsimp : ((m : ℝ) + 1) / ((L : ℝ) + 1) ^ 2 * (C_N * ((L : ℝ) + 1)) =
          ((m : ℝ) + 1) * C_N / ((L : ℝ) + 1) := by field_simp [hL_ne]
      rw [hsimp, div_le_iff₀ (by positivity)]
      have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
      have h24 : 24 * C_N ≤ ε * ((L : ℝ) + 1) := by
        have := (div_le_iff₀ hε).mp hKL_le; linarith
      nlinarith
    have hpartB : (σ : ℝ) * (C_N * ((L : ℝ) + 1)) ≤ (ε / 12) * (m : ℝ) := by
      have h1 := hM₃a m (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) hm)))
      have hL_le_sq : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : (σ : ℝ) * ((L : ℝ) + 1) ≤ (m : ℝ) ^ δ * ((L : ℝ) + 1) ^ 2 :=
        mul_le_mul hσm hL_le_sq (by positivity) (by positivity)
      have h3 : C_N * ((ε / (12 * C_N)) * (m : ℝ)) = (ε / 12) * (m : ℝ) := by
        field_simp [hCN_pos.ne']
      nlinarith
    have hmul := mul_le_mul hN_le_R hcoeff (by positivity) (by positivity)
    linarith
  -- Term 4
  have ht4 : 44800000000 * (m : ℝ) /
      Real.sqrt (Real.sqrt ((Nat.log 2 (L + 1) : ℝ) + 4)) ≤ (ε / 6) * (m : ℝ) := by
    have hm4_ge : 2 ^ (2 ^ (K_T + 1)) ≤ m := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
    have hL_ge_KT : 2 ^ (K_T + 1) ≤ L + 1 := by
      have h1 : 2 ^ (K_T + 1) ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      omega
    have hlog_KT : K_T + 1 ≤ Nat.log 2 (L + 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hL_ge_KT
    have hden_ge : (268800000000 / ε) ^ 4 ≤ (Nat.log 2 (L + 1) : ℝ) + 4 := by
      have : (K_T : ℝ) ≤ (Nat.log 2 (L + 1) : ℝ) + 4 := by
        exact_mod_cast (by omega : K_T ≤ Nat.log 2 (L + 1) + 4)
      linarith
    have hsr4 : 268800000000 / ε ≤ Real.sqrt (Real.sqrt ((Nat.log 2 (L + 1) : ℝ) + 4)) := by
      have hsq1 : (268800000000 / ε) ^ 2 ≤ Real.sqrt ((Nat.log 2 (L + 1) : ℝ) + 4) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        calc ((268800000000 / ε) ^ 2) ^ 2 = (268800000000 / ε) ^ 4 := by ring
          _ ≤ (Nat.log 2 (L + 1) : ℝ) + 4 := hden_ge
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hsq1
    rw [div_le_iff₀ (by positivity)]
    have h268 : (268800000000 : ℝ) ≤
        ε * Real.sqrt (Real.sqrt ((Nat.log 2 (L + 1) : ℝ) + 4)) := by
      have := (div_le_iff₀ hε).mp hsr4; linarith
    nlinarith
  -- Term 5
  have ht5 : 700000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 m : ℝ) + 4) ≤ (ε / 6) * (m : ℝ) := by
    have h1 := hM₅ m (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) hm)))
    linarith [Nat.cast_nonneg (α := ℝ) rrrConst]
  -- Term 6
  have ht6 : 200 * (L : ℝ) ≤ (ε / 6) * (m : ℝ) := by
    have h1 := hM₆ m (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hm)))
    rw [Real.rpow_zero, one_mul] at h1
    have hL_le : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    linarith
  unfold cbOverhead
  linarith

end Papers.arxiv_1811_01248
