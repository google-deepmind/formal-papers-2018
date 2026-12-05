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

public import Papers.arxiv_1811_01248.CompressionBoostingEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression Boosting for Trie Transition Bit Arrays: Word-RAM Queries and Lemma 6

This module defines the closed `O(1)` Word-RAM query expressions `cbSelectExpr` and
`cbPartialRankExpr` for the compression-boosted bit-arena encoding `encodeCB` of `bitArrayB D`,
proves exact `O(1)` Word-RAM evaluation correctness (`lemma_compression_boosting_explicit`), and
proves Lemma 6 (`lemma:compression_boosting`, `main.tex:219-241`) of Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.cbSelectExpr`: fixed `O(1)` Word-RAM expression computing
  `selPos (bitArrayB D) k` (`1 ≤ k ≤ m`).
* `Papers.arxiv_1811_01248.cbPartialRankExpr`: fixed `O(1)` Word-RAM expression computing
  `partialRankVal (bitArrayB D) pos` (`pos < σ * (m + 1)`).

## Main results

* `Papers.arxiv_1811_01248.lemma_compression_boosting_explicit`: non-asymptotic space and
  `O(1)` Word-RAM query theorem for `encodeCB`.
* `Papers.arxiv_1811_01248.lemma_compression_boosting`: Lemma 6
  (`lemma:compression_boosting`, `main.tex:219-241`) in asymptotic form, achieving
  `m · H_k(T(D)) + 1.443 · m + o(m)` bits simultaneously for all
  `0 ≤ k ≤ max 0 (α · log_σ m - 2)`.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset Cslib.WordRAM

/-! ## Word-RAM registers (`210..225`) and closed `O(1)` query expressions -/

private def regCBTag : ℕ := 210
private def regCBBase : ℕ := 211
private def regCBW : ℕ := 212
private def regCBHdr : ℕ := 213
private def regCBBody : ℕ := 214
private def regCBK : ℕ := 215
private def regCBP : ℕ := 216
private def regCBBlk : ℕ := 217
private def regCBC : ℕ := 218
private def regCBI : ℕ := 219
private def regCBPtr : ℕ := 220
private def regCBPref : ℕ := 221
private def regCBHbBlk : ℕ := 222
private def regCBOff : ℕ := 223
private def regCBX : ℕ := 224
private def regCBR : ℕ := 225

private def eCBHdr (idx : ℕ) : RamExpr :=
  eReadArr (.var regCBHdr) (.const idx) (.var regCBW)

private def cbSelectLargeTail : RamExpr :=
  RamExpr.letIn regCBPtr
    (eReadArr (eAdd (.var regCBBody) (eCBHdr 9)) (.var regCBBlk) (eCBHdr 6))
  (RamExpr.letIn regCBPref
    (eReadArr (eAdd (.var regCBBody) (eCBHdr 10)) (.var regCBBlk) (eCBHdr 7))
  (RamExpr.letIn regCBHbBlk
    (.ite (.lt (eAdd (.var regCBI) (.const 1)) (eCBHdr 2)) (eCBHdr 4) (eCBHdr 5))
  (RamExpr.letIn regCBOff
    (callDense rrrSelectExpr
      (eAdd (eAdd (.var regCBBody) (eCBHdr 11)) (.var regCBPtr))
      (.var regCBHbBlk)
      (eSub (.var regCBK) (.var regCBPref)))
    (eAdd (eMul (.var regCBC) (eCBHdr 0))
      (eAdd (eMul (.var regCBI) (eCBHdr 1)) (.var regCBOff))))))

private def cbSelectLargeBody : RamExpr :=
  RamExpr.letIn regCBK (.var regDenseArg)
  (RamExpr.letIn regCBP
    (callDense rrrSelectExpr (eAdd (.var regCBBody) (eCBHdr 8)) (eCBHdr 3) (.var regCBK))
  (RamExpr.letIn regCBBlk (eSub (eAdd (.var regCBP) (.const 1)) (.var regCBK))
  (RamExpr.letIn regCBC (eDiv (.var regCBBlk) (eCBHdr 2))
  (RamExpr.letIn regCBI (eMod (.var regCBBlk) (eCBHdr 2))
    cbSelectLargeTail))))

private def cbPartialRankLargeBody : RamExpr :=
  RamExpr.letIn regCBC (eDiv (.var regDenseArg) (eCBHdr 0))
  (RamExpr.letIn regCBX (eMod (.var regDenseArg) (eCBHdr 0))
  (RamExpr.letIn regCBI (eDiv (.var regCBX) (eCBHdr 1))
  (RamExpr.letIn regCBOff (eMod (.var regCBX) (eCBHdr 1))
  (RamExpr.letIn regCBBlk (eAdd (eMul (.var regCBC) (eCBHdr 2)) (.var regCBI))
  (RamExpr.letIn regCBPtr
    (eReadArr (eAdd (.var regCBBody) (eCBHdr 9)) (.var regCBBlk) (eCBHdr 6))
  (RamExpr.letIn regCBHbBlk
    (.ite (.lt (eAdd (.var regCBI) (.const 1)) (eCBHdr 2)) (eCBHdr 4) (eCBHdr 5))
  (RamExpr.letIn regCBR
    (callDense rrrPartialRankExpr
      (eAdd (eAdd (.var regCBBody) (eCBHdr 11)) (.var regCBPtr))
      (.var regCBHbBlk) (.var regCBOff))
    (.ite (.eq (.var regCBR) (.const 0)) (.const 0)
      (eAdd (eReadArr (eAdd (.var regCBBody) (eCBHdr 10)) (.var regCBBlk) (eCBHdr 7))
        (.var regCBR))))))))))

/-- Fixed `O(1)` Word-RAM expression computing `selPos (bitArrayB D) k` (`1 ≤ k ≤ m`)
from the compression-boosted encoding (`regDenseBase = base`,
`regDenseHb = denseHb (σ * (m + 1))`, `regDenseArg = k`). -/
def cbSelectExpr : RamExpr :=
  RamExpr.letIn regCBTag (.readBits (.var regDenseBase) (.const 1))
  (RamExpr.letIn regCBBase (eAdd (.var regDenseBase) (.const 1))
    (.ite (.eq (.var regCBTag) (.const 0))
      (callDense rrrSelectExpr (.var regCBBase) (.var regDenseHb) (.var regDenseArg))
      (RamExpr.letIn regCBW (.readBits (.var regCBBase) (.var regDenseHb))
      (RamExpr.letIn regCBHdr (eAdd (.var regCBBase) (.var regDenseHb))
      (RamExpr.letIn regCBBody (eAdd (.var regCBHdr) (eMul (.const 12) (.var regCBW)))
        cbSelectLargeBody)))))

/-- Fixed `O(1)` Word-RAM expression computing `partialRankVal (bitArrayB D) pos`
(`pos < σ * (m + 1)`) from the compression-boosted encoding (`regDenseBase = base`,
`regDenseHb = denseHb (σ * (m + 1))`, `regDenseArg = pos`). -/
def cbPartialRankExpr : RamExpr :=
  RamExpr.letIn regCBTag (.readBits (.var regDenseBase) (.const 1))
  (RamExpr.letIn regCBBase (eAdd (.var regDenseBase) (.const 1))
    (.ite (.eq (.var regCBTag) (.const 0))
      (callDense rrrPartialRankExpr (.var regCBBase) (.var regDenseHb) (.var regDenseArg))
      (RamExpr.letIn regCBW (.readBits (.var regCBBase) (.var regDenseHb))
      (RamExpr.letIn regCBHdr (eAdd (.var regCBBase) (.var regDenseHb))
      (RamExpr.letIn regCBBody (eAdd (.var regCBHdr) (eMul (.const 12) (.var regCBW)))
        cbPartialRankLargeBody)))))

/-! ## Large-regime framing and factored Word-RAM evaluation helpers -/

private structure CBLargeCtx {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (w S_work hdrB bodyB : ℕ) (enc : List Bool) (scratch : ℕ → ℕ) (text : List ℕ) : Prop where
  hL : cbLargeL ≤ Nat.log 2 (trieEdgeCount D + 1)
  hσm : σ ≤ trieEdgeCount D + 1
  hw : 2 ^ 50 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w
  hw50 : 50 ≤ w
  hhb_w : denseHb (σ * (trieEdgeCount D + 1)) ≤ w
  hσm_w : σ * (trieEdgeCount D + 1) + 16 < 2 ^ w
  h44 : 2 ^ 44 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w
  henc : enc.length + 16 < 2 ^ w
  hwHdr_w : cbLargeWhdr D (by omega) ≤ w
  hwPtr_w : Nat.log 2 ((cbAllPay D (by omega)).length + 1) + 1 ≤ w
  hwPos_w : Nat.log 2 (trieEdgeCount D + 1) + 1 ≤ w
  hsHdr : HasSlice enc hdrB (encodeArray (cbLargeWhdr D (by omega)) (cbLargeHeader D (by omega)))
  hsPayS : HasSlice enc bodyB (cbPayS D (by omega))
  hsPtrs : HasSlice enc (bodyB + (cbPayS D (by omega)).length)
    (encodeArray (Nat.log 2 ((cbAllPay D (by omega)).length + 1) + 1) (cbPtrs D (by omega)))
  hsPrefs : HasSlice enc
    (bodyB + ((cbPayS D (by omega)).length +
      cbTotalBlocks (trieEdgeCount D) σ *
        (Nat.log 2 ((cbAllPay D (by omega)).length + 1) + 1)))
    (encodeArray (Nat.log 2 (trieEdgeCount D + 1) + 1) (cbPrefs D (by omega)))
  hsAllPay : HasSlice enc
    (bodyB + ((cbPayS D (by omega)).length +
      cbTotalBlocks (trieEdgeCount D) σ *
        (Nat.log 2 ((cbAllPay D (by omega)).length + 1) + 1) +
      cbTotalBlocks (trieEdgeCount D) σ * (Nat.log 2 (trieEdgeCount D + 1) + 1)))
    (cbAllPay D (by omega))

private theorem encodeArray_slot_fit {W b : ℕ} {xs : List ℕ} (hb : b < xs.length) :
    b * W + W ≤ (encodeArray W xs).length := by
  rw [length_encodeArray]
  have h1 : (b + 1) * W ≤ xs.length * W := Nat.mul_le_mul_right W hb
  rw [Nat.add_mul, Nat.one_mul] at h1; exact h1

private theorem hasSlice_slot_le {enc payload : List Bool} {base off len : ℕ}
    (hs : HasSlice enc base payload) (hfit : off + len ≤ payload.length) :
    base + off + len ≤ enc.length := by
  have := hs.le_length; omega

private theorem evCBHdrAt {σ : ℕ} {hσ : 2 ≤ σ} {D : List (List (Fin σ))}
    {w S_work hdrB bodyB : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text)
    {env : ℕ → ℕ} (eW : env regCBW = cbLargeWhdr D (by omega)) (eH : env regCBHdr = hdrB)
    (idx : ℕ) (hidx : idx < 12) (v : ℕ)
    (hv : (cbLargeHeader D (by omega))[idx]'(by rw [length_cbLargeHeader]; exact hidx) = v) :
    ∃ t', evalExpr w enc S_work scratch text env (eCBHdr idx) = some (v, t') := by
  have hσ_pos : 0 < σ := by omega
  have hidx_w : idx < 2 ^ w :=
    lt_trans hidx (lt_of_lt_of_le (by decide : 12 < 2 ^ 50)
      (Nat.pow_le_pow_right (by decide) ctx.hw50))
  have hfit := encodeArray_slot_fit (W := cbLargeWhdr D hσ_pos) (b := idx)
    (xs := cbLargeHeader D hσ_pos) (by rw [length_cbLargeHeader]; exact hidx)
  have hhdr_w : hdrB + idx * cbLargeWhdr D hσ_pos < 2 ^ w := by
    have := ctx.hsHdr.le_length; have := ctx.henc; omega
  obtain ⟨t', ht'⟩ := evalExpr_eReadArr (evalDenseVar eH (by omega))
    (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
      env idx hidx_w)
    (evalDenseVar eW (lt_of_le_of_lt ctx.hwHdr_w Nat.lt_two_pow_self))
    ctx.hwHdr_w (hasSlice_slot_le ctx.hsHdr hfit) hhdr_w
  rw [hasSlice_readBits_encodeArray ctx.hsHdr (by rw [length_cbLargeHeader]; exact hidx)
    (cbLargeHeader_lt_two_pow_wHdr hσ D ctx.hL idx hidx), hv] at ht'
  exact ⟨t', ht'⟩

private theorem evCBHbBlk {σ : ℕ} {hσ : 2 ≤ σ} {D : List (List (Fin σ))}
    {w S_work hdrB bodyB : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text)
    {env : ℕ → ℕ} (i : Fin (cbNumBlocksPerChar (trieEdgeCount D) σ))
    (eW : env regCBW = cbLargeWhdr D (by omega)) (eH : env regCBHdr = hdrB)
    (eI : env regCBI = i.val) :
    ∃ t', evalExpr w enc S_work scratch text env
      (.ite (.lt (eAdd (.var regCBI) (.const 1)) (eCBHdr 2)) (eCBHdr 4) (eCBHdr 5)) =
      some (denseHb (cbBlkLen (trieEdgeCount D) σ i.val), t') := by
  have hσ_pos : 0 < σ := by omega
  let m := trieEdgeCount D
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  have hw1 : 1 ≤ w := by have := ctx.hw50; omega
  have hb_pos : 0 < b := cbBlockSize_pos hσ_pos
  have hi_w : i.val + 1 < 2 ^ w := by
    have ht_le : t ≤ m + 1 := by
      have := cbNumBlocksPerChar_le (m := m) hσ_pos
      have hb2 : 2 ≤ cbBlockSize m σ := cbBlockSize_ge hσ
      have hd : (m + 1) / cbBlockSize m σ < m + 1 := by
        rw [Nat.div_lt_iff_lt_mul hb_pos]; nlinarith
      omega
    have := i.isLt; have := ctx.hσm_w; nlinarith
  obtain ⟨_, evT⟩ := evCBHdrAt ctx eW eH 2 (by decide) t (by simp only [cbLargeHeader_eq]; rfl)
  have evCmp := evalExpr_lt hw1
    (evalExpr_eAdd (evalDenseVar eI (by omega))
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hi_w)
    evT
  by_cases hilt : i.val + 1 < t
  · simp only [hilt, ↓reduceIte] at evCmp
    obtain ⟨_, evH4⟩ :=
      evCBHdrAt ctx eW eH 4 (by decide) (denseHb b) (by simp only [cbLargeHeader_eq]; rfl)
    rw [cbBlkLen_eq_blockSize hσ_pos hilt]
    exact ⟨_, evalExpr_ite_true evCmp (by decide) evH4⟩
  · simp only [hilt, ↓reduceIte] at evCmp
    have hi_lt : i.val < t := i.isLt
    have hi_eq : i.val = t - 1 := by omega
    obtain ⟨_, evH5⟩ := evCBHdrAt ctx eW eH 5 (by decide) (denseHb (cbBlkLen m σ (t - 1)))
      (by simp only [cbLargeHeader_eq]; rfl)
    rw [hi_eq]
    exact ⟨_, evalExpr_ite_false evCmp evH5⟩

private theorem evalCBSelectLargeTail {σ : ℕ} {hσ : 2 ≤ σ} {D : List (List (Fin σ))}
    {w S_work hdrB bodyB : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ trieEdgeCount D)
    {e10 : ℕ → ℕ}
    (heW10 : e10 regCBW = cbLargeWhdr D (by omega)) (heH10 : e10 regCBHdr = hdrB)
    (heB10 : e10 regCBBody = bodyB) (heK10 : e10 regCBK = k)
    (heBlk10 : e10 regCBBlk = selPos (cbUnaryS D (by omega)) k + 1 - k)
    (heC10 : e10 regCBC =
      (selPos (cbUnaryS D (by omega)) k + 1 - k) / cbNumBlocksPerChar (trieEdgeCount D) σ)
    (heI10 : e10 regCBI =
      (selPos (cbUnaryS D (by omega)) k + 1 - k) % cbNumBlocksPerChar (trieEdgeCount D) σ) :
    ∃ t', evalExpr w enc S_work scratch text e10 cbSelectLargeTail =
      some (selPos (bitArrayB D) k, t') := by
  have hσ_pos : 0 < σ := by omega
  let m := trieEdgeCount D
  let L := Nat.log 2 (m + 1)
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ_pos
  let allPay := cbAllPay D hσ_pos
  let ptrs := cbPtrs D hσ_pos
  let prefs := cbPrefs D hσ_pos
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let wHdr := cbLargeWhdr D hσ_pos
  have ht_pos : 0 < t := cbNumBlocksPerChar_pos hσ_pos
  have hb_pos : 0 < b := cbBlockSize_pos hσ_pos
  have hm_lt : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
  have hN_le : N ≤ 2 * (m + 1) := by
    have h1 := cbTotalBlocks_le (m := m) hσ_pos
    have h2 : (m + 1) / (Nat.log 2 (m + 1) + 1) ^ 2 ≤ m + 1 := Nat.div_le_self _ _
    have := ctx.hσm; omega
  have hbodyB_w : bodyB + payS.length + N * wPtr + N * wPos + allPay.length < 2 ^ w := by
    have h1 := ctx.hsAllPay.le_length
    have h2 := ctx.henc
    change bodyB + (payS.length + N * wPtr + N * wPos) + allPay.length ≤ enc.length at h1
    omega
  obtain ⟨hblk_lt, hpref_lt, hle_cnt, hsel_eq⟩ := cb_selPos_bitArrayB_eq D hσ_pos hk1 hkm
  set p := selPos (cbUnaryS D hσ_pos) k
  set blk := p + 1 - k
  have hhc : blk / t < σ :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hblk_lt ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
  set c : Fin σ := ⟨blk / t, hhc⟩
  set i : Fin t := ⟨blk % t, Nat.mod_lt blk ht_pos⟩
  set ptr := ptrs[blk]'(by rw [length_cbPtrs]; exact hblk_lt)
  set pref := cbPref D hσ_pos blk
  set off := selPos (cbBlockFn D hσ_pos c i) (k - pref)
  obtain ⟨hptr_le, hsBlk⟩ := hasSlice_cbAllPay_blk D hσ_pos ctx.hsAllPay hblk_lt
  have h44_blk : 2 ^ 44 * (cbBlkLen m σ i.val + 16) ^ 6 ≤ 2 ^ w := by
    have hbl : cbBlkLen m σ i.val ≤ σ * (m + 1) := by
      rw [cbBlkLen_eq]
      exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hσ_pos)
    have hbl' : cbBlkLen m σ i.val + 16 ≤ σ * (trieEdgeCount D + 1) + 16 :=
      Nat.add_le_add_right hbl 16
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbl' 6)).trans ctx.h44
  have hspecBlk := (Classical.choose_spec (lemma_rrr_explicit (cbBlockFn D hσ_pos c i))).2
    (S_work := S_work) (scratch := scratch) (text := text) h44_blk ctx.henc hsBlk
  have hk_w : k < 2 ^ w := by
    have h1 : k ≤ σ * (m + 1) :=
      hkm.trans ((Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hσ_pos))
    have h2 : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
    omega
  have hblk_w : blk < 2 ^ w := by
    have hσm_w : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
    have h2 : 2 * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ hσ
    change blk < N at hblk_lt; omega
  obtain ⟨_, evOffPtr⟩ := evCBHdrAt ctx heW10 heH10 9 (by decide) payS.length
    (by simp only [cbLargeHeader_eq]; rfl)
  obtain ⟨_, evWptr10⟩ := evCBHdrAt ctx heW10 heH10 6 (by decide) wPtr
    (by simp only [cbLargeHeader_eq]; rfl)
  have hfitPtr := encodeArray_slot_fit (W := wPtr) (b := blk) (xs := ptrs)
    (by rw [length_cbPtrs]; exact hblk_lt)
  have hfitPtr_le : bodyB + payS.length + blk * wPtr + wPtr ≤ enc.length :=
    hasSlice_slot_le ctx.hsPtrs hfitPtr
  obtain ⟨_, evPtr⟩ := evalExpr_eReadArr
    (evalExpr_eAdd (evalDenseVar heB10 (by omega)) evOffPtr (by omega))
    (evalDenseVar heBlk10 hblk_w) evWptr10 ctx.hwPtr_w
    hfitPtr_le (by have := ctx.henc; omega)
  have hptr_lt_w : ptr < 2 ^ wPtr :=
    lt_of_le_of_lt hptr_le (lt_of_lt_of_le (Nat.lt_succ_self _) (lt_two_pow_log_succ _).le)
  rw [hasSlice_readBits_encodeArray ctx.hsPtrs (by rw [length_cbPtrs]; exact hblk_lt) hptr_lt_w]
    at evPtr
  set e11 := Function.update e10 regCBPtr ptr
  have heW11 : e11 regCBW = wHdr := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heW10
  have heH11 : e11 regCBHdr = hdrB := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heH10
  have heB11 : e11 regCBBody = bodyB := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heB10
  have heK11 : e11 regCBK = k := by dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heK10
  have heBlk11 : e11 regCBBlk = blk := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heBlk10
  have heC11 : e11 regCBC = c.val := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heC10
  have heI11 : e11 regCBI = i.val := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heI10
  obtain ⟨_, evOffPref⟩ := evCBHdrAt ctx heW11 heH11 10 (by decide) (payS.length + N * wPtr)
    (by simp only [cbLargeHeader_eq]; rfl)
  obtain ⟨_, evWpos11⟩ := evCBHdrAt ctx heW11 heH11 7 (by decide) wPos
    (by simp only [cbLargeHeader_eq]; rfl)
  have hfitPref := encodeArray_slot_fit (W := wPos) (b := blk) (xs := prefs)
    (by rw [length_cbPrefs]; exact hblk_lt)
  have hfitPref_le : bodyB + (payS.length + N * wPtr) + blk * wPos + wPos ≤ enc.length :=
    hasSlice_slot_le ctx.hsPrefs hfitPref
  obtain ⟨_, evPref⟩ := evalExpr_eReadArr
    (evalExpr_eAdd (evalDenseVar heB11 (by omega)) evOffPref (by omega))
    (evalDenseVar heBlk11 hblk_w) evWpos11 ctx.hwPos_w
    hfitPref_le (by have := ctx.henc; omega)
  have hpref_eq : prefs[blk]'(by rw [length_cbPrefs]; exact hblk_lt) = pref :=
    cbPrefs_getElem D hσ_pos hblk_lt
  have hpref_lt : prefs[blk]'(by rw [length_cbPrefs]; exact hblk_lt) < 2 ^ wPos := by
    rw [hpref_eq]
    exact lt_of_le_of_lt (cbPref_le_m D hσ_pos hblk_lt.le)
      (lt_of_lt_of_le (Nat.lt_succ_self _) hm_lt.le)
  rw [hasSlice_readBits_encodeArray ctx.hsPrefs (by rw [length_cbPrefs]; exact hblk_lt) hpref_lt,
    hpref_eq] at evPref
  set e12 := Function.update e11 regCBPref pref
  have heW12 : e12 regCBW = wHdr := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heW11
  have heH12 : e12 regCBHdr = hdrB := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heH11
  have heB12 : e12 regCBBody = bodyB := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heB11
  have heK12 : e12 regCBK = k := by dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heK11
  have heC12 : e12 regCBC = c.val := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heC11
  have heI12 : e12 regCBI = i.val := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heI11
  have hePtr12 : e12 regCBPtr = ptr := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; simp [e11]
  obtain ⟨_, evHbB⟩ := evCBHbBlk ctx i heW12 heH12 heI12
  set e13 := Function.update e12 regCBHbBlk (denseHb (cbBlkLen m σ i.val))
  have heW13 : e13 regCBW = wHdr := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heW12
  have heH13 : e13 regCBHdr = hdrB := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heH12
  have heB13 : e13 regCBBody = bodyB := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heB12
  have heK13 : e13 regCBK = k := by dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heK12
  have heC13 : e13 regCBC = c.val := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heC12
  have heI13 : e13 regCBI = i.val := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heI12
  have hePtr13 : e13 regCBPtr = ptr := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact hePtr12
  have hePref13 : e13 regCBPref = pref := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; simp [e12]
  obtain ⟨_, evOffAll⟩ := evCBHdrAt ctx heW13 heH13 11 (by decide)
    (payS.length + N * wPtr + N * wPos) (by simp only [cbLargeHeader_eq]; rfl)
  have hptr_le' : ptr ≤ allPay.length := hptr_le
  have evBaseBlk := evalExpr_eAdd
    (evalExpr_eAdd (evalDenseVar heB13 (by omega)) evOffAll (by omega))
    (evalDenseVar hePtr13 (by omega)) (by omega)
  have hhbB_w : denseHb (cbBlkLen m σ i.val) < 2 ^ w := by
    have hle : denseHb (cbBlkLen m σ i.val) ≤ denseHb (σ * (m + 1)) := by
      apply denseHb_mono
      rw [cbBlkLen_eq]
      exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hσ_pos)
    exact lt_of_le_of_lt (hle.trans ctx.hhb_w) Nat.lt_two_pow_self
  have evHb13a : evalExpr w enc S_work scratch text
      (Function.update e13 regDenseBase (bodyB + (payS.length + N * wPtr + N * wPos) + ptr))
      (.var regCBHbBlk) = some (denseHb (cbBlkLen m σ i.val), 1) :=
    evalDenseVar (by rw [Function.update_of_ne (by decide)]; simp [e13]) hhbB_w
  set e13b := Function.update (Function.update e13 regDenseBase
    (bodyB + (payS.length + N * wPtr + N * wPos) + ptr))
    regDenseHb (denseHb (cbBlkLen m σ i.val))
  have heK13b : e13b regCBK = k := by
    dsimp [e13b]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact heK13
  have hePref13b : e13b regCBPref = pref := by
    dsimp [e13b]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hePref13
  have evKsub : evalExpr w enc S_work scratch text e13b
      (eSub (.var regCBK) (.var regCBPref)) = some (k - pref, 1 + 1 + 1) :=
    evalExpr_eSub (evalDenseVar heK13b hk_w) (evalDenseVar hePref13b (by omega))
  have hcb_cnt : popcount (cbBlockFn D hσ_pos c i) = cbBlockCount D hσ_pos blk := by
    rw [← cbCount_eq]
    have h1 := cbBlockCount_mul_add D hσ_pos c i
    have hdm : c.val * t + i.val = blk := by
      dsimp [c, i]; rw [Nat.mul_comm]; exact Nat.div_add_mod blk t
    rw [hdm] at h1; exact h1.symm
  obtain ⟨_, evOff⟩ := evalDenseCallGen (fn := rrrSelectExpr) (res := off) (S_work := S_work)
    (scratch := scratch) (text := text) (N := cbBlkLen m σ i.val) (env := e13)
    ⟨_, evBaseBlk⟩ ⟨_, evHb13a⟩ ⟨_, evKsub⟩ fun env' eB' eH' eA' =>
      (hspecBlk env' eB' eH').1 (k - pref) (by omega) (by rw [hcb_cnt]; omega) eA'
  set e14 := Function.update e13 regCBOff off
  have heW14 : e14 regCBW = wHdr := by
    dsimp [e14]; rw [Function.update_of_ne (by decide)]; exact heW13
  have heH14 : e14 regCBHdr = hdrB := by
    dsimp [e14]; rw [Function.update_of_ne (by decide)]; exact heH13
  have heC14 : e14 regCBC = c.val := by
    dsimp [e14]; rw [Function.update_of_ne (by decide)]; exact heC13
  have heI14 : e14 regCBI = i.val := by
    dsimp [e14]; rw [Function.update_of_ne (by decide)]; exact heI13
  obtain ⟨_, evM1⟩ :=
    evCBHdrAt ctx heW14 heH14 0 (by decide) (m + 1) (by simp only [cbLargeHeader_eq]; rfl)
  obtain ⟨_, evB14⟩ :=
    evCBHdrAt ctx heW14 heH14 1 (by decide) b (by simp only [cbLargeHeader_eq]; rfl)
  have hoff_lt : off < cbBlkLen m σ i.val :=
    selPos_lt (cbBlockFn D hσ_pos c i) (by omega) (by rw [hcb_cnt]; omega)
  have hx_lt : i.val * b + off < m + 1 :=
    lt_of_lt_of_le (Nat.add_lt_add_left hoff_lt _) (cbBlkLen_add_mul_le hσ_pos i.isLt)
  have hcm1_lt : c.val * (m + 1) + (i.val * b + off) < σ * (m + 1) := by
    have h1 : (c.val + 1) * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ c.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hσm_w : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
  have hc14_w : c.val < 2 ^ w :=
    lt_of_lt_of_le (lt_of_lt_of_le c.isLt (Nat.le_mul_of_pos_right _ (by omega : 0 < m + 1)))
      (by omega)
  have hi14_w : i.val < 2 ^ w := by
    have h1 : i.val * b < m + 1 := mul_cbBlockSize_lt_of_lt_numBlocks hσ_pos i.isLt
    have h2 : i.val ≤ i.val * b := Nat.le_mul_of_pos_right _ hb_pos
    have h3 : m + 1 ≤ σ * (m + 1) := Nat.le_mul_of_pos_left _ hσ_pos
    omega
  have evRes := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar heC14 hc14_w) evM1 (by omega))
    (evalExpr_eAdd (evalExpr_eMul (evalDenseVar heI14 hi14_w) evB14 (by omega))
      (evalDenseVar (env := e14) (v := regCBOff) (val := off) (by simp [e14]) (by omega))
      (by omega))
    (by omega)
  rw [show c.val * (m + 1) + (i.val * b + off) = selPos (bitArrayB D) k by
    rw [hsel_eq]; dsimp only [c, i, off, pref, blk, p, t, b, m]; omega] at evRes
  exact ⟨_, evalExpr_letIn evPtr (evalExpr_letIn evPref
    (evalExpr_letIn evHbB (evalExpr_letIn evOff evRes)))⟩

private theorem evalCBSelectLarge {σ : ℕ} {hσ : 2 ≤ σ} {D : List (List (Fin σ))}
    {w S_work hdrB bodyB : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text)
    {e5 : ℕ → ℕ} (eW5 : e5 regCBW = cbLargeWhdr D (by omega)) (eH5 : e5 regCBHdr = hdrB)
    (eB5 : e5 regCBBody = bodyB) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ trieEdgeCount D)
    (eA5 : e5 regDenseArg = k) :
    ∃ t', evalExpr w enc S_work scratch text e5 cbSelectLargeBody =
      some (selPos (bitArrayB D) k, t') := by
  have hσ_pos : 0 < σ := by omega
  let m := trieEdgeCount D
  let L := Nat.log 2 (m + 1)
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ_pos
  let allPay := cbAllPay D hσ_pos
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let wHdr := cbLargeWhdr D hσ_pos
  have ht_pos : 0 < t := cbNumBlocksPerChar_pos hσ_pos
  have hw1 : 1 ≤ w := by have := ctx.hw50; omega
  have hN_le : N ≤ 2 * (m + 1) := by
    have h1 := cbTotalBlocks_le (m := m) hσ_pos
    have h2 : (m + 1) / (Nat.log 2 (m + 1) + 1) ^ 2 ≤ m + 1 := Nat.div_le_self _ _
    have := ctx.hσm; omega
  have h44_S : 2 ^ 44 * (m + N + 16) ^ 6 ≤ 2 ^ w := by
    have hle : m + N + 16 ≤ 2 * (σ * (m + 1) + 16) := by nlinarith
    have hpow := Nat.pow_le_pow_left hle 6
    have heq : (2 * (σ * (m + 1) + 16)) ^ 6 = 64 * (σ * (m + 1) + 16) ^ 6 := by ring
    have h2 : 2 ^ 44 * 64 = 2 ^ 50 := by decide
    calc 2 ^ 44 * (m + N + 16) ^ 6
        ≤ 2 ^ 44 * (64 * (σ * (m + 1) + 16) ^ 6) := by
          rw [← heq]; exact Nat.mul_le_mul_left _ hpow
      _ = 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 := by rw [← Nat.mul_assoc, h2]
      _ ≤ 2 ^ w := ctx.hw
  have hspecS := (cbPayS_spec D hσ_pos).2 (S_work := S_work) (scratch := scratch) (text := text)
    h44_S ctx.henc ctx.hsPayS
  have hbodyB_w : bodyB + payS.length + N * wPtr + N * wPos + allPay.length < 2 ^ w := by
    have h1 := ctx.hsAllPay.le_length
    have h2 := ctx.henc
    change bodyB + (payS.length + N * wPtr + N * wPos) + allPay.length ≤ enc.length at h1
    omega
  obtain ⟨hblk_lt, _, _, _⟩ := cb_selPos_bitArrayB_eq D hσ_pos hk1 hkm
  set p := selPos (cbUnaryS D hσ_pos) k
  set blk := p + 1 - k
  have hk_w : k < 2 ^ w := by
    have h1 : k ≤ σ * (m + 1) :=
      hkm.trans ((Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hσ_pos))
    have h2 : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
    omega
  have evK := evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
    (text := text) eA5 hk_w
  set e6 := Function.update e5 regCBK k
  have heW6 : e6 regCBW = wHdr := by dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eW5
  have heH6 : e6 regCBHdr = hdrB := by dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eH5
  have heB6 : e6 regCBBody = bodyB := by
    dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eB5
  obtain ⟨_, evOffS⟩ := evCBHdrAt ctx heW6 heH6 8 (by decide) 0
    (by simp only [cbLargeHeader_eq]; rfl)
  have evBaseS := evalExpr_eAdd (evalDenseVar heB6 (by omega)) evOffS (by omega)
  rw [Nat.add_zero] at evBaseS
  set e6a := Function.update e6 regDenseBase bodyB
  have heW6a : e6a regCBW = wHdr := by
    dsimp [e6a]; rw [Function.update_of_ne (by decide)]; exact heW6
  have heH6a : e6a regCBHdr = hdrB := by
    dsimp [e6a]; rw [Function.update_of_ne (by decide)]; exact heH6
  obtain ⟨_, evHbS⟩ := evCBHdrAt ctx heW6a heH6a 3 (by decide) (denseHb (m + N))
    (by simp only [cbLargeHeader_eq]; rfl)
  set e6b := Function.update e6a regDenseHb (denseHb (m + N))
  have heK6b : e6b regCBK = k := by
    dsimp [e6b, e6a]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e6]
  obtain ⟨_, evP⟩ := evalDenseCallGen (fn := rrrSelectExpr) (res := p) (S_work := S_work)
    (scratch := scratch) (text := text) (N := m + N) (env := e6)
    ⟨_, evBaseS⟩ ⟨_, evHbS⟩ ⟨_, evalDenseVar heK6b hk_w⟩ fun env' eB' eH' eA' => by
      exact (hspecS env' eB' eH').1 k hk1 (by rw [popcount_cbUnaryS]; exact hkm) eA'
  have hp_w : p + 1 < 2 ^ w := by
    have hp_lt : p < m + N := selPos_lt (cbUnaryS D hσ_pos) hk1
      (by rw [popcount_cbUnaryS]; exact hkm)
    have hσm_w : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
    have h1 : m + N ≤ 3 * (m + 1) := by omega
    have h2 : 2 * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ hσ
    have h4 : 2 * (σ * (m + 1) + 16) ≤ 2 ^ w := by
      have h5 : 2 ^ 44 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w := ctx.h44
      have h6 : 2 ≤ 2 ^ 44 := by decide
      have h7 : σ * (m + 1) + 16 ≤ (σ * (m + 1) + 16) ^ 6 :=
        Nat.le_self_pow (by decide : 6 ≠ 0) _
      exact (Nat.mul_le_mul h6 h7).trans h5
    omega
  set e7 := Function.update e6 regCBP p
  have heW7 : e7 regCBW = wHdr := by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heW6
  have heH7 : e7 regCBHdr = hdrB := by
    dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heH6
  have heB7 : e7 regCBBody = bodyB := by
    dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heB6
  have heK7 : e7 regCBK = k := by dsimp [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
  have evBlk := evalExpr_eSub
    (evalExpr_eAdd (evalDenseVar (env := e7) (v := regCBP) (val := p) (by simp [e7]) (by omega))
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        e7 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hp_w)
    (evalDenseVar heK7 hk_w)
  set e8 := Function.update e7 regCBBlk blk
  have heW8 : e8 regCBW = wHdr := by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heW7
  have heH8 : e8 regCBHdr = hdrB := by
    dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heH7
  have heB8 : e8 regCBBody = bodyB := by
    dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heB7
  have heK8 : e8 regCBK = k := by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heK7
  have hblk_w : blk < 2 ^ w := by
    have hσm_w : σ * (m + 1) + 16 < 2 ^ w := ctx.hσm_w
    have h2 : 2 * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ hσ
    change blk < N at hblk_lt; omega
  obtain ⟨_, evT8⟩ := evCBHdrAt ctx heW8 heH8 2 (by decide) t (by simp only [cbLargeHeader_eq]; rfl)
  have evC := evalExpr_eDiv (evalDenseVar (env := e8) (v := regCBBlk) (val := blk)
    (by simp [e8]) hblk_w) evT8
  set e9 := Function.update e8 regCBC (blk / t)
  have heW9 : e9 regCBW = wHdr := by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heW8
  have heH9 : e9 regCBHdr = hdrB := by
    dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heH8
  have heB9 : e9 regCBBody = bodyB := by
    dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heB8
  have heK9 : e9 regCBK = k := by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heK8
  have heBlk9 : e9 regCBBlk = blk := by
    dsimp [e9]; rw [Function.update_of_ne (by decide)]; simp [e8]
  obtain ⟨_, evT9⟩ := evCBHdrAt ctx heW9 heH9 2 (by decide) t (by simp only [cbLargeHeader_eq]; rfl)
  have evI := evalExpr_eMod (evalDenseVar heBlk9 hblk_w) evT9
  set e10 := Function.update e9 regCBI (blk % t)
  have heW10 : e10 regCBW = wHdr := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heW9
  have heH10 : e10 regCBHdr = hdrB := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heH9
  have heB10 : e10 regCBBody = bodyB := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heB9
  have heK10 : e10 regCBK = k := by dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heK9
  have heBlk10 : e10 regCBBlk = blk := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heBlk9
  have heC10 : e10 regCBC = blk / t := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; simp [e9]
  obtain ⟨_, evTail⟩ := evalCBSelectLargeTail ctx hk1 hkm heW10 heH10 heB10 heK10 heBlk10 heC10
    (by simp only [e10, Function.update_self]; rfl)
  exact ⟨_, evalExpr_letIn evK (evalExpr_letIn evP (evalExpr_letIn evBlk
    (evalExpr_letIn evC (evalExpr_letIn evI evTail))))⟩

private theorem evalCBPartialRankLarge {σ : ℕ} {hσ : 2 ≤ σ} {D : List (List (Fin σ))}
    {w S_work hdrB bodyB : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text)
    {e5 : ℕ → ℕ} (eW5 : e5 regCBW = cbLargeWhdr D (by omega)) (eH5 : e5 regCBHdr = hdrB)
    (eB5 : e5 regCBBody = bodyB) {pos : ℕ} (hpos : pos < σ * (trieEdgeCount D + 1))
    (eA5 : e5 regDenseArg = pos) :
    ∃ t', evalExpr w enc S_work scratch text e5 cbPartialRankLargeBody =
      some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t') := by
  have hσ_pos : 0 < σ := by omega
  let m := trieEdgeCount D
  let L := Nat.log 2 (m + 1)
  let b := cbBlockSize m σ
  let t := cbNumBlocksPerChar m σ
  let N := cbTotalBlocks m σ
  let payS := cbPayS D hσ_pos
  let allPay := cbAllPay D hσ_pos
  let ptrs := cbPtrs D hσ_pos
  let prefs := cbPrefs D hσ_pos
  let wPtr := Nat.log 2 (allPay.length + 1) + 1
  let wPos := Nat.log 2 (m + 1) + 1
  let wHdr := cbLargeWhdr D hσ_pos
  have ht_pos : 0 < t := cbNumBlocksPerChar_pos hσ_pos
  have hb_pos : 0 < b := cbBlockSize_pos hσ_pos
  have hw1 : 1 ≤ w := by have := ctx.hw50; omega
  have hm_lt : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
  have hN_le : N ≤ 2 * (m + 1) := by
    have h1 := cbTotalBlocks_le (m := m) hσ_pos
    have h2 : (m + 1) / (Nat.log 2 (m + 1) + 1) ^ 2 ≤ m + 1 := Nat.div_le_self _ _
    have := ctx.hσm; omega
  have hbodyB_w : bodyB + payS.length + N * wPtr + N * wPos + allPay.length < 2 ^ w := by
    have h1 := ctx.hsAllPay.le_length
    have h2 := ctx.henc
    change bodyB + (payS.length + N * wPtr + N * wPos) + allPay.length ≤ enc.length at h1
    omega
  have hσm_w := ctx.hσm_w
  set c : Fin σ := ⟨pos / (m + 1),
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hpos (Nat.mul_comm _ _))⟩
  set x := pos % (m + 1)
  have hx_lt : x < m + 1 := Nat.mod_lt pos (Nat.succ_pos m)
  set i : Fin t := ⟨x / b, by
    rw [Nat.div_lt_iff_lt_mul hb_pos]
    exact lt_of_lt_of_le hx_lt (le_numBlocks_mul_cbBlockSize hσ_pos)⟩
  set off : Fin (cbBlkLen m σ i.val) := ⟨x % b, by
    rw [cbBlkLen_eq]
    have hdm : x / b * cbBlockSize m σ + x % b = x := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod x b
    exact lt_min (Nat.mod_lt x hb_pos) (by dsimp [i]; omega)⟩
  set blk := c.val * t + i.val
  have hblk_lt : blk < N := by
    rw [show N = σ * t from cbTotalBlocks_eq m σ]
    have h1 := Nat.mul_le_mul_right t c.isLt
    rw [Nat.succ_mul] at h1; have := i.isLt; omega
  set ptr := ptrs[blk]'(by rw [length_cbPtrs]; exact hblk_lt)
  set pref := cbPref D hσ_pos blk
  set r := partialRankVal (cbBlockFn D hσ_pos c i) off
  have hpr_eq : partialRankVal (bitArrayB D) ⟨pos, hpos⟩ = if r = 0 then 0 else pref + r :=
    cb_partialRankVal_bitArrayB_eq D hσ_pos ⟨pos, hpos⟩
  obtain ⟨hptr_le, hsBlk⟩ := hasSlice_cbAllPay_blk D hσ_pos ctx.hsAllPay hblk_lt
  have hc_div : blk / t = c.val := by
    dsimp [blk]; rw [Nat.mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hi_mod : blk % t = i.val := by
    dsimp [blk]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hsBlk' : HasSlice enc (bodyB + (payS.length + N * wPtr + N * wPos) + ptr)
      (Classical.choose (lemma_rrr_explicit (cbBlockFn D hσ_pos c i))) := by
    have hc_lt_blk : blk / t < σ :=
      Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq hblk_lt ((cbTotalBlocks_eq m σ).trans (Nat.mul_comm _ _)))
    have hc' : (⟨blk / t, hc_lt_blk⟩ : Fin σ) = c := Fin.ext hc_div
    have hi' : (⟨blk % t, Nat.mod_lt blk ht_pos⟩ : Fin t) = i := Fin.ext hi_mod
    have hgen : ∀ (c' : Fin σ) (i' : Fin t), c' = c → i' = i →
        HasSlice enc (bodyB + (payS.length + N * wPtr + N * wPos) + ptr)
          (Classical.choose (lemma_rrr_explicit (cbBlockFn D hσ_pos c' i'))) →
        HasSlice enc (bodyB + (payS.length + N * wPtr + N * wPos) + ptr)
          (Classical.choose (lemma_rrr_explicit (cbBlockFn D hσ_pos c i))) := by
      intro c' i' hce hie h; subst hce; subst hie; exact h
    exact hgen _ _ hc' hi' hsBlk
  have h44_blk : 2 ^ 44 * (cbBlkLen m σ i.val + 16) ^ 6 ≤ 2 ^ w := by
    have hbl : cbBlkLen m σ i.val ≤ σ * (m + 1) := by
      rw [cbBlkLen_eq]
      exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hσ_pos)
    have hbl' : cbBlkLen m σ i.val + 16 ≤ σ * (trieEdgeCount D + 1) + 16 :=
      Nat.add_le_add_right hbl 16
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbl' 6)).trans ctx.h44
  have hspecBlk := (Classical.choose_spec (lemma_rrr_explicit (cbBlockFn D hσ_pos c i))).2
    (S_work := S_work) (scratch := scratch) (text := text) h44_blk ctx.henc hsBlk'
  have hpos_w : pos < 2 ^ w := by omega
  obtain ⟨_, evM5⟩ :=
    evCBHdrAt ctx eW5 eH5 0 (by decide) (m + 1) (by simp only [cbLargeHeader_eq]; rfl)
  have evC := evalExpr_eDiv (evalDenseVar eA5 hpos_w) evM5
  set e6 := Function.update e5 regCBC c.val
  have heW6 : e6 regCBW = wHdr := by dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eW5
  have heH6 : e6 regCBHdr = hdrB := by dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eH5
  have heB6 : e6 regCBBody = bodyB := by
    dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eB5
  have heA6 : e6 regDenseArg = pos := by
    dsimp [e6]; rw [Function.update_of_ne (by decide)]; exact eA5
  obtain ⟨_, evM6⟩ :=
    evCBHdrAt ctx heW6 heH6 0 (by decide) (m + 1) (by simp only [cbLargeHeader_eq]; rfl)
  have evX := evalExpr_eMod (evalDenseVar heA6 hpos_w) evM6
  set e7 := Function.update e6 regCBX x
  have heW7 : e7 regCBW = wHdr := by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heW6
  have heH7 : e7 regCBHdr = hdrB := by
    dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heH6
  have heB7 : e7 regCBBody = bodyB := by
    dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact heB6
  have heC7 : e7 regCBC = c.val := by dsimp [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
  have hx_w : x < 2 ^ w := by
    have h1 : x < σ * (m + 1) := lt_of_lt_of_le hx_lt (Nat.le_mul_of_pos_left _ hσ_pos)
    have h2 : σ * (m + 1) + 16 < 2 ^ w := hσm_w
    omega
  obtain ⟨_, evB7⟩ :=
    evCBHdrAt ctx heW7 heH7 1 (by decide) b (by simp only [cbLargeHeader_eq]; rfl)
  have evI := evalExpr_eDiv
    (evalDenseVar (env := e7) (v := regCBX) (val := x) (by simp [e7]) hx_w) evB7
  set e8 := Function.update e7 regCBI i.val
  have heW8 : e8 regCBW = wHdr := by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heW7
  have heH8 : e8 regCBHdr = hdrB := by
    dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heH7
  have heB8 : e8 regCBBody = bodyB := by
    dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heB7
  have heC8 : e8 regCBC = c.val := by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact heC7
  have heX8 : e8 regCBX = x := by dsimp [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
  obtain ⟨_, evB8⟩ :=
    evCBHdrAt ctx heW8 heH8 1 (by decide) b (by simp only [cbLargeHeader_eq]; rfl)
  have evOff := evalExpr_eMod (evalDenseVar heX8 hx_w) evB8
  set e9 := Function.update e8 regCBOff off.val
  have heW9 : e9 regCBW = wHdr := by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heW8
  have heH9 : e9 regCBHdr = hdrB := by
    dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heH8
  have heB9 : e9 regCBBody = bodyB := by
    dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heB8
  have heC9 : e9 regCBC = c.val := by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact heC8
  have heI9 : e9 regCBI = i.val := by dsimp [e9]; rw [Function.update_of_ne (by decide)]; simp [e8]
  obtain ⟨_, evT9⟩ :=
    evCBHdrAt ctx heW9 heH9 2 (by decide) t (by simp only [cbLargeHeader_eq]; rfl)
  have hblk_w : blk < 2 ^ w := by
    have h2 : 2 * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ hσ
    have h3 : σ * (m + 1) + 16 < 2 ^ w := hσm_w
    omega
  have hc_w : c.val < 2 ^ w := by
    have h1 : c.val < σ * (m + 1) :=
      lt_of_lt_of_le c.isLt (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
    have h2 : σ * (m + 1) + 16 < 2 ^ w := hσm_w
    omega
  have evBlk := evalExpr_eAdd
    (evalExpr_eMul (evalDenseVar heC9 hc_w) evT9 (by omega))
    (evalDenseVar heI9 (by omega)) hblk_w
  set e10 := Function.update e9 regCBBlk blk
  have heW10 : e10 regCBW = wHdr := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heW9
  have heH10 : e10 regCBHdr = hdrB := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heH9
  have heB10 : e10 regCBBody = bodyB := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heB9
  have heI10 : e10 regCBI = i.val := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact heI9
  have heOff10 : e10 regCBOff = off.val := by
    dsimp [e10]; rw [Function.update_of_ne (by decide)]; simp [e9]
  obtain ⟨_, evOffPtr⟩ := evCBHdrAt ctx heW10 heH10 9 (by decide) payS.length
    (by simp only [cbLargeHeader_eq]; rfl)
  obtain ⟨_, evWptr10⟩ := evCBHdrAt ctx heW10 heH10 6 (by decide) wPtr
    (by simp only [cbLargeHeader_eq]; rfl)
  have hfitPtr := encodeArray_slot_fit (W := wPtr) (b := blk) (xs := ptrs)
    (by rw [length_cbPtrs]; exact hblk_lt)
  have hfitPtr_le : bodyB + payS.length + blk * wPtr + wPtr ≤ enc.length :=
    hasSlice_slot_le ctx.hsPtrs hfitPtr
  obtain ⟨_, evPtr⟩ := evalExpr_eReadArr
    (evalExpr_eAdd (evalDenseVar heB10 (by omega)) evOffPtr (by omega))
    (evalDenseVar (env := e10) (v := regCBBlk) (val := blk) (by simp [e10]) hblk_w)
    evWptr10 ctx.hwPtr_w hfitPtr_le (by have := ctx.henc; omega)
  have hptr_lt_w : ptr < 2 ^ wPtr :=
    lt_of_le_of_lt hptr_le (lt_of_lt_of_le (Nat.lt_succ_self _) (lt_two_pow_log_succ _).le)
  rw [hasSlice_readBits_encodeArray ctx.hsPtrs (by rw [length_cbPtrs]; exact hblk_lt) hptr_lt_w]
    at evPtr
  set e11 := Function.update e10 regCBPtr ptr
  have heW11 : e11 regCBW = wHdr := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heW10
  have heH11 : e11 regCBHdr = hdrB := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heH10
  have heB11 : e11 regCBBody = bodyB := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heB10
  have heI11 : e11 regCBI = i.val := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heI10
  have heOff11 : e11 regCBOff = off.val := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; exact heOff10
  have heBlk11 : e11 regCBBlk = blk := by
    dsimp [e11]; rw [Function.update_of_ne (by decide)]; simp [e10]
  obtain ⟨_, evHbB⟩ := evCBHbBlk ctx i heW11 heH11 heI11
  set e12 := Function.update e11 regCBHbBlk (denseHb (cbBlkLen m σ i.val))
  have heW12 : e12 regCBW = wHdr := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heW11
  have heH12 : e12 regCBHdr = hdrB := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heH11
  have heB12 : e12 regCBBody = bodyB := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heB11
  have heOff12 : e12 regCBOff = off.val := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heOff11
  have heBlk12 : e12 regCBBlk = blk := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; exact heBlk11
  have hePtr12 : e12 regCBPtr = ptr := by
    dsimp [e12]; rw [Function.update_of_ne (by decide)]; simp [e11]
  obtain ⟨_, evOffAll⟩ := evCBHdrAt ctx heW12 heH12 11 (by decide)
    (payS.length + N * wPtr + N * wPos) (by simp only [cbLargeHeader_eq]; rfl)
  have hptr_le' : ptr ≤ allPay.length := hptr_le
  have evBaseBlk := evalExpr_eAdd
    (evalExpr_eAdd (evalDenseVar heB12 (by omega)) evOffAll (by omega))
    (evalDenseVar hePtr12 (by omega)) (by omega)
  have hhbB_w : denseHb (cbBlkLen m σ i.val) < 2 ^ w := by
    have hle : denseHb (cbBlkLen m σ i.val) ≤ denseHb (σ * (m + 1)) := by
      apply denseHb_mono
      rw [cbBlkLen_eq]
      exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hσ_pos)
    exact lt_of_le_of_lt (hle.trans ctx.hhb_w) Nat.lt_two_pow_self
  have evHb12a : evalExpr w enc S_work scratch text
      (Function.update e12 regDenseBase (bodyB + (payS.length + N * wPtr + N * wPos) + ptr))
      (.var regCBHbBlk) = some (denseHb (cbBlkLen m σ i.val), 1) :=
    evalDenseVar (by rw [Function.update_of_ne (by decide)]; simp [e12]) hhbB_w
  set e12b := Function.update (Function.update e12 regDenseBase
    (bodyB + (payS.length + N * wPtr + N * wPos) + ptr))
    regDenseHb (denseHb (cbBlkLen m σ i.val))
  have heOff12b : e12b regCBOff = off.val := by
    dsimp [e12b]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact heOff12
  have hoff_w : off.val < 2 ^ w := lt_of_le_of_lt (Nat.mod_le x b) hx_w
  obtain ⟨_, evR⟩ := evalDenseCallGen (fn := rrrPartialRankExpr) (res := r) (S_work := S_work)
    (scratch := scratch) (text := text) (N := cbBlkLen m σ i.val) (env := e12)
    ⟨_, evBaseBlk⟩ ⟨_, evHb12a⟩ ⟨_, evalDenseVar heOff12b hoff_w⟩ fun env' eB' eH' eA' =>
      (hspecBlk env' eB' eH').2.1 off.val off.isLt eA'
  have hr_w : r < 2 ^ w := evalExpr_val_lt evR
  set e13 := Function.update e12 regCBR r
  have heW13 : e13 regCBW = wHdr := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heW12
  have heH13 : e13 regCBHdr = hdrB := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heH12
  have heB13 : e13 regCBBody = bodyB := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heB12
  have heBlk13 : e13 regCBBlk = blk := by
    dsimp [e13]; rw [Function.update_of_ne (by decide)]; exact heBlk12
  have evR0 := evalExpr_eq hw1 (evalDenseVar (env := e13) (v := regCBR) (val := r)
    (by simp [e13]) hr_w)
    (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
      e13 0 (Nat.two_pow_pos _))
  have hbody13 : ∃ t', evalExpr w enc S_work scratch text e13
      (.ite (.eq (.var regCBR) (.const 0)) (.const 0)
        (eAdd (eReadArr (eAdd (.var regCBBody) (eCBHdr 10)) (.var regCBBlk) (eCBHdr 7))
          (.var regCBR))) = some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t') := by
    rw [hpr_eq]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at evR0 ⊢
      exact ⟨_, evalExpr_ite_true evR0 (by decide)
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e13 0 (Nat.two_pow_pos _))⟩
    · simp only [hr0, ↓reduceIte] at evR0 ⊢
      obtain ⟨_, evOffPref⟩ := evCBHdrAt ctx heW13 heH13 10 (by decide) (payS.length + N * wPtr)
        (by simp only [cbLargeHeader_eq]; rfl)
      obtain ⟨_, evWpos13⟩ := evCBHdrAt ctx heW13 heH13 7 (by decide) wPos
        (by simp only [cbLargeHeader_eq]; rfl)
      have hfitPref := encodeArray_slot_fit (W := wPos) (b := blk) (xs := prefs)
        (by rw [length_cbPrefs]; exact hblk_lt)
      have hfitPref_le : bodyB + (payS.length + N * wPtr) + blk * wPos + wPos ≤ enc.length :=
        hasSlice_slot_le ctx.hsPrefs hfitPref
      obtain ⟨_, evPref⟩ := evalExpr_eReadArr
        (evalExpr_eAdd (evalDenseVar heB13 (by omega)) evOffPref (by omega))
        (evalDenseVar heBlk13 hblk_w) evWpos13 ctx.hwPos_w hfitPref_le
        (by have := ctx.henc; omega)
      have hpref_eq : prefs[blk]'(by rw [length_cbPrefs]; exact hblk_lt) = pref :=
        cbPrefs_getElem D hσ_pos hblk_lt
      have hpref_lt : prefs[blk]'(by rw [length_cbPrefs]; exact hblk_lt) < 2 ^ wPos := by
        rw [hpref_eq]
        exact lt_of_le_of_lt (cbPref_le_m D hσ_pos hblk_lt.le)
          (lt_of_lt_of_le (Nat.lt_succ_self _) hm_lt.le)
      rw [hasSlice_readBits_encodeArray ctx.hsPrefs (by rw [length_cbPrefs]; exact hblk_lt)
        hpref_lt, hpref_eq] at evPref
      have hsum_w : pref + r < 2 ^ w := by
        have hpr_le : pref + r ≤ m := by
          have h1 : partialRankVal (bitArrayB D) ⟨pos, hpos⟩ ≤ m := by
            cases hb : bitArrayB D ⟨pos, hpos⟩
            · have h0 := (partialRankVal_eq_iff (bitArrayB D) ⟨pos, hpos⟩ 0).2.mp
                (by rw [partialRank1_apply]; simp [hb])
              omega
            · have hsp := (partialRankVal_eq_iff (bitArrayB D) ⟨pos, hpos⟩
                (rank1 (bitArrayB D) pos)).1.mp (by rw [partialRank1_apply]; simp [hb])
              rw [hsp.2]
              exact (rank1_le_popcount (bitArrayB D) pos).trans_eq (popcount_bitArrayB D)
          rw [hpr_eq] at h1; simp only [hr0, ↓reduceIte] at h1; exact h1
        have h1 : m ≤ σ * (m + 1) := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hσ_pos)
        have h2 : σ * (m + 1) + 16 < 2 ^ w := hσm_w
        omega
      have evSum := evalExpr_eAdd evPref
        (evalDenseVar (env := e13) (v := regCBR) (val := r) (by simp [e13]) hr_w) hsum_w
      exact ⟨_, evalExpr_ite_false evR0 evSum⟩
  obtain ⟨_, evB13⟩ := hbody13
  exact ⟨_, evalExpr_letIn evC (evalExpr_letIn evX (evalExpr_letIn evI (evalExpr_letIn evOff
    (evalExpr_letIn evBlk (evalExpr_letIn evPtr (evalExpr_letIn evHbB
      (evalExpr_letIn evR evB13)))))))⟩

/-! ## Non-asymptotic theorem and Lemma 6 (`main.tex:219-241`) -/

/-- Non-asymptotic compression-boosting theorem: for every `σ ≥ 2`, dictionary `D`, and
parameter `α ∈ (0, 1)` with `σ ≤ m + 1`, `encodeCB D` occupies at most
`m · H_k(T(D)) + 1.443 · m + cbOverhead α σ m` bits simultaneously for every `k : ℕ` with
`k ≤ max 0 (α · log_σ m - 2)`, and supports exact `O(1)` Word-RAM `select` and `partialRank`
on `bitArrayB D`. -/
theorem lemma_compression_boosting_explicit {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (hσm : σ ≤ trieEdgeCount D + 1) :
    let m := trieEdgeCount D
    (∀ {α : ℝ}, 0 < α → α < 1 → ∀ k : ℕ,
      (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (m : ℝ) - 2) →
      ((encodeCB D (by omega)).length : ℝ) ≤
        (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) + cbOverhead α σ m) ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 50 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (encodeCB D (by omega)) →
      ∀ env : ℕ → ℕ,
        env regDenseBase = base →
        env regDenseHb = denseHb (σ * (m + 1)) →
        (∀ k, 1 ≤ k → k ≤ m → env regDenseArg = k →
          ∃ t ≤ cbSelectExpr.stepBound,
            evalExpr w enc S_work scratch text env cbSelectExpr =
              some (selPos (bitArrayB D) k, t)) ∧
        (∀ pos (hpos : pos < σ * (m + 1)), env regDenseArg = pos →
          ∃ t ≤ cbPartialRankExpr.stepBound,
            evalExpr w enc S_work scratch text env cbPartialRankExpr =
              some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t))) := by
  have hσ_pos : 0 < σ := by omega
  let m := trieEdgeCount D
  let L := Nat.log 2 (m + 1)
  refine ⟨fun hα0 hα1 k hk => length_encodeCB_le hσ D hσm hα0 hα1 k hk, ?_⟩
  intro w S_work base enc scratch text hw henc hs env eBase eHb
  have hw50 : 50 ≤ w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hw)
  have hN64 : 64 * (σ * (m + 1) + 16) ^ 4 ≤ 2 ^ w := by
    have h1 : (σ * (m + 1) + 16) ^ 4 ≤ (σ * (m + 1) + 16) ^ 6 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.mul_le_mul (by decide : 64 ≤ 2 ^ 50) h1).trans hw
  have hhb_w : denseHb (σ * (m + 1)) ≤ w := denseHb_le_w hN64
  have hσm_w : σ * (m + 1) + 16 < 2 ^ w := by
    have h1 : σ * (m + 1) + 16 ≤ (σ * (m + 1) + 16) ^ 6 := le_self_pow₀ (by omega) (by decide)
    have h2 : 1 < 2 ^ 50 := by decide
    nlinarith only [hw, h1, h2]
  have h44 : 2 ^ 44 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide : 44 ≤ 50))).trans hw
  have hw1 : 1 ≤ w := by omega
  by_cases hsm : L < cbLargeL
  · -- Small-trie regime (`tag = 0`)
    rw [encodeCB_of_small D hσ_pos (Or.inl hsm)] at hs
    have hsTag : HasSlice enc base (encodeNat 1 0) := hasSlice_left hs
    have hsPay : HasSlice enc (base + 1) (cbPayDirect D) := by
      have h1 := hasSlice_right hs; rwa [length_encodeNat] at h1
    have hbase_w : base + 1 < 2 ^ w := by
      have := hsTag.le_length; rw [length_encodeNat] at this; omega
    have hspec := (cbPayDirect_spec D).2 (S_work := S_work) (scratch := scratch) (text := text)
      h44 henc hsPay
    have evDispatch : ∀ (fn other : RamExpr) (arg res : ℕ), env regDenseArg = arg → arg < 2 ^ w →
        (∀ env' : ℕ → ℕ, env' regDenseBase = base + 1 →
          env' regDenseHb = denseHb (σ * (m + 1)) → env' regDenseArg = arg →
          ∃ t, evalExpr w enc S_work scratch text env' fn = some (res, t)) →
        ∃ t, evalExpr w enc S_work scratch text env
          (RamExpr.letIn regCBTag (.readBits (.var regDenseBase) (.const 1))
          (RamExpr.letIn regCBBase (eAdd (.var regDenseBase) (.const 1))
            (.ite (.eq (.var regCBTag) (.const 0))
              (callDense fn (.var regCBBase) (.var regDenseHb) (.var regDenseArg)) other))) =
          some (res, t) := by
      intro fn other arg res eArg harg_w hfn
      have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
        (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
      rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
      set e1 := Function.update env regCBTag 0
      have heB1 : e1 regDenseBase = base := by
        dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
      have evB1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
      set e2 := Function.update e1 regCBBase (base + 1)
      have heTag2 : e2 regCBTag = 0 := by
        dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
      have heHb2 : e2 regDenseHb = denseHb (σ * (m + 1)) := by
        dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact eHb
      have heArg2 : e2 regDenseArg = arg := by
        dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact eArg
      have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.two_pow_pos _))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e2 0 (Nat.two_pow_pos _))
      simp only [↓reduceIte] at evTag0
      have hhb_lt : denseHb (σ * (m + 1)) < 2 ^ w := lt_of_le_of_lt hhb_w Nat.lt_two_pow_self
      obtain ⟨_, evCall⟩ := evalDenseCallGen (fn := fn) (res := res) (S_work := S_work)
        (scratch := scratch) (text := text) (N := σ * (m + 1)) (env := e2)
        ⟨_, evalDenseVar (env := e2) (v := regCBBase) (val := base + 1) (by simp [e2]) hbase_w⟩
        ⟨_, evalDenseVar (env := Function.update e2 regDenseBase (base + 1)) (v := regDenseHb)
          (val := denseHb (σ * (m + 1))) (by rw [Function.update_of_ne (by decide)]; exact heHb2)
          hhb_lt⟩
        ⟨_, evalDenseVar (env := Function.update (Function.update e2 regDenseBase (base + 1))
            regDenseHb (denseHb (σ * (m + 1)))) (v := regDenseArg) (val := arg)
          (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
              exact heArg2)
          harg_w⟩
        (fun env' eB' eH' eA' =>
          let ⟨t', ht'⟩ := hfn env' eB' eH' eA'
          ⟨t', evalExpr_steps_le ht', ht'⟩)
      exact ⟨_, evalExpr_letIn evTag
        (evalExpr_letIn evB1 (evalExpr_ite_true evTag0 (by decide) evCall))⟩
    refine ⟨fun k hk1 hkm eArg => ?_, fun pos hpos eArg => ?_⟩
    · obtain ⟨t_q, ht_q⟩ := evDispatch rrrSelectExpr _ k (selPos (bitArrayB D) k) eArg (by
        have h1 : k ≤ σ * (m + 1) :=
          hkm.trans ((Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hσ_pos))
        omega)
        (fun env' eB' eH' eA' => by
          obtain ⟨t', _, ht'⟩ := (hspec env' eB' eH').1 k hk1
            (by rw [popcount_bitArrayB]; exact hkm) eA'
          exact ⟨t', ht'⟩)
      exact ⟨t_q, evalExpr_steps_le ht_q, ht_q⟩
    · obtain ⟨t_q, ht_q⟩ := evDispatch rrrPartialRankExpr _ pos
        (partialRankVal (bitArrayB D) ⟨pos, hpos⟩) eArg (by
          change pos < σ * (m + 1) at hpos; omega)
        (fun env' eB' eH' eA' => by
          obtain ⟨t', _, ht'⟩ := (hspec env' eB' eH').2 pos hpos eA'
          exact ⟨t', ht'⟩)
      exact ⟨t_q, evalExpr_steps_le ht_q, ht_q⟩
  · -- Large-trie regime (`tag = 1`)
    have hL : cbLargeL ≤ L := Nat.le_of_not_lt hsm
    let N := cbTotalBlocks m σ
    let payS := cbPayS D hσ_pos
    let allPay := cbAllPay D hσ_pos
    let wPtr := Nat.log 2 (allPay.length + 1) + 1
    let wPos := Nat.log 2 (m + 1) + 1
    let wHdr := cbLargeWhdr D hσ_pos
    obtain ⟨hall_le, _, _, hwHdr_le, hwHdr_lt_hb⟩ := cbLarge_payload_bounds hσ D hL hσm
    rw [encodeCB_of_large D hσ_pos hL hσm] at hs
    set hdrB := base + 1 + denseHb (σ * (m + 1))
    set bodyB := hdrB + 12 * wHdr
    have hsAllPay : HasSlice enc (bodyB + (payS.length + N * wPtr + N * wPos)) allPay := by
      have h := hasSlice_right hs
      simp only [List.length_append, length_encodeNat, length_encodeArray, length_cbLargeHeader,
        length_cbPtrs, length_cbPrefs] at h
      convert h using 1; dsimp only [bodyB, hdrB, payS, allPay, N, wPtr, wPos, wHdr, m]; omega
    have hs5 := hasSlice_left hs
    have hsPrefs : HasSlice enc (bodyB + (payS.length + N * wPtr))
        (encodeArray wPos (cbPrefs D hσ_pos)) := by
      have h := hasSlice_right hs5
      simp only [List.length_append, length_encodeNat, length_encodeArray, length_cbLargeHeader,
        length_cbPtrs] at h
      convert h using 1; dsimp only [bodyB, hdrB, payS, allPay, N, wPtr, wHdr, m]; omega
    have hs4 := hasSlice_left hs5
    have hsPtrs : HasSlice enc (bodyB + payS.length) (encodeArray wPtr (cbPtrs D hσ_pos)) := by
      have h := hasSlice_right hs4
      simp only [List.length_append, length_encodeNat, length_encodeArray,
        length_cbLargeHeader] at h
      convert h using 1; dsimp only [bodyB, hdrB, payS, wHdr, m]; omega
    have hs3 := hasSlice_left hs4
    have hsPayS : HasSlice enc bodyB payS := by
      have h := hasSlice_right hs3
      simp only [List.length_append, length_encodeNat, length_encodeArray,
        length_cbLargeHeader] at h
      convert h using 1; dsimp only [bodyB, hdrB, wHdr, m]; omega
    have hs2 := hasSlice_left hs3
    have hsHdr : HasSlice enc hdrB (encodeArray wHdr (cbLargeHeader D hσ_pos)) := by
      have h := hasSlice_right hs2
      simp only [List.length_append, length_encodeNat] at h
      convert h using 1; dsimp only [hdrB, m]; omega
    have hs1 := hasSlice_left hs2
    have hsWhdr : HasSlice enc (base + 1) (encodeNat (denseHb (σ * (m + 1))) wHdr) := by
      have h := hasSlice_right hs1; rwa [length_encodeNat] at h
    have hsTag : HasSlice enc base (encodeNat 1 1) := hasSlice_left hs1
    have h2L_le : 2 ^ L ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
    have h4L_w : 4 * L + 1 ≤ w := by
      have h1 : 2 ^ (4 * L + 1) ≤ 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 := by
        have h2L4 : 2 ^ (4 * L) ≤ (m + 1) ^ 4 := by
          have := Nat.pow_le_pow_left h2L_le 4
          rwa [← Nat.pow_mul, Nat.mul_comm L 4] at this
        have hm4 : (m + 1) ^ 4 ≤ (σ * (m + 1) + 16) ^ 6 :=
          (Nat.pow_le_pow_left (by nlinarith) 4).trans (Nat.pow_le_pow_right (by omega) (by decide))
        have h2 : 2 ≤ 2 ^ 50 := by decide
        calc 2 ^ (4 * L + 1) = 2 * 2 ^ (4 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 := Nat.mul_le_mul h2 (h2L4.trans hm4)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans hw)
    have hwHdr_w : wHdr ≤ w := hwHdr_le.trans h4L_w
    have hwPtr_w : wPtr ≤ w := by
      have hL_ge : 2 ^ 28 ≤ L := by
        have h1 := cbLargeL_ge_four_thresh; rw [denseThresholdL_eq] at h1; omega
      have h1 : Nat.log 2 (allPay.length + 1) ≤ 3 * L := by
        apply nat_log2_le_of_lt_pow
        have hp : 2 ^ (3 * L + 1) = 2 * 2 ^ (3 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hge2 : 2 ≤ 2 ^ (3 * L) := le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        have hall_le' : allPay.length ≤ 2 ^ (3 * L) := hall_le
        omega
      dsimp [wPtr]; omega
    have hwPos_w : wPos ≤ w := by dsimp [wPos]; omega
    have ctx : CBLargeCtx hσ D w S_work hdrB bodyB enc scratch text :=
      { hL := hL, hσm := hσm, hw := hw, hw50 := hw50, hhb_w := hhb_w, hσm_w := hσm_w,
        h44 := h44, henc := henc, hwHdr_w := hwHdr_w, hwPtr_w := hwPtr_w, hwPos_w := hwPos_w,
        hsHdr := hsHdr, hsPayS := hsPayS, hsPtrs := hsPtrs, hsPrefs := hsPrefs,
        hsAllPay := hsAllPay }
    have hbodyB_w : bodyB < 2 ^ w := by
      have := hsPayS.le_length; omega
    have evPrelude : ∀ (smallBr body : RamExpr) (res : ℕ),
        (∀ e5 : ℕ → ℕ, e5 regCBW = wHdr → e5 regCBHdr = hdrB → e5 regCBBody = bodyB →
          e5 regDenseArg = env regDenseArg →
          ∃ t', evalExpr w enc S_work scratch text e5 body = some (res, t')) →
        ∃ t', evalExpr w enc S_work scratch text env
          (RamExpr.letIn regCBTag (.readBits (.var regDenseBase) (.const 1))
          (RamExpr.letIn regCBBase (eAdd (.var regDenseBase) (.const 1))
            (.ite (.eq (.var regCBTag) (.const 0)) smallBr
              (RamExpr.letIn regCBW (.readBits (.var regCBBase) (.var regDenseHb))
              (RamExpr.letIn regCBHdr (eAdd (.var regCBBase) (.var regDenseHb))
              (RamExpr.letIn regCBBody (eAdd (.var regCBHdr) (eMul (.const 12) (.var regCBW)))
                body)))))) = some (res, t') := by
      intro smallBr body res hbody
      have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
        (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
      rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
      set e1 := Function.update env regCBTag 1
      have heB1 : e1 regDenseBase = base := by
        dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
      have evB1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
      set e2 := Function.update e1 regCBBase (base + 1)
      have heTag2 : e2 regCBTag = 1 := by
        dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
      have heHb2 : e2 regDenseHb = denseHb (σ * (m + 1)) := by
        dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact eHb
      have heArg2 : e2 regDenseArg = env regDenseArg := by
        dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
      have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e2 0 (Nat.two_pow_pos _))
      simp only [Nat.one_ne_zero, ↓reduceIte] at evTag0
      have evW := evalExpr_readBits (S_work := S_work) (scratch := scratch) (text := text)
        (evalDenseVar (env := e2) (v := regCBBase) (val := base + 1) (by simp [e2]) (by omega))
        (evalDenseVar heHb2 (lt_of_le_of_lt hhb_w Nat.lt_two_pow_self)) hhb_w
        (by have := hsWhdr.le_length; rw [length_encodeNat] at this; exact this)
      rw [hasSlice_readBits_encodeNat hsWhdr hwHdr_lt_hb] at evW
      set e3 := Function.update e2 regCBW wHdr
      have heB3 : e3 regCBBase = base + 1 := by
        dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
      have heHb3 : e3 regDenseHb = denseHb (σ * (m + 1)) := by
        dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heHb2
      have heArg3 : e3 regDenseArg = env regDenseArg := by
        dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
      have evH := evalExpr_eAdd (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
        (evalDenseVar heB3 (by omega))
        (evalDenseVar heHb3 (lt_of_le_of_lt hhb_w Nat.lt_two_pow_self)) (by omega)
      set e4 := Function.update e3 regCBHdr hdrB
      have heW4 : e4 regCBW = wHdr := by
        dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
      have heArg4 : e4 regDenseArg = env regDenseArg := by
        dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heArg3
      have evBodyB := evalExpr_eAdd
        (evalDenseVar (env := e4) (v := regCBHdr) (val := hdrB) (by simp [e4]) (by omega))
        (evalExpr_eMul (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch)
            (text := text) e4 12 (lt_of_lt_of_le (by decide : 12 < 2 ^ 50)
              (Nat.pow_le_pow_right (by decide) hw50)))
          (evalDenseVar heW4 (lt_of_le_of_lt hwHdr_w Nat.lt_two_pow_self)) (by omega))
        (by omega)
      set e5 := Function.update e4 regCBBody bodyB
      have heW5 : e5 regCBW = wHdr := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heW4
      have heH5 : e5 regCBHdr = hdrB := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4]
      have heArg5 : e5 regDenseArg = env regDenseArg := by
        dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heArg4
      obtain ⟨_, evB⟩ := hbody e5 heW5 heH5 (by simp [e5]) heArg5
      exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evB1 (evalExpr_ite_false evTag0
        (evalExpr_letIn evW (evalExpr_letIn evH (evalExpr_letIn evBodyB evB)))))⟩
    refine ⟨fun k hk1 hkm eArg => ?_, fun pos hpos eArg => ?_⟩
    · obtain ⟨t_q, ht_q⟩ := evPrelude _ cbSelectLargeBody (selPos (bitArrayB D) k)
        (fun e5 eW5 eH5 eB5 eA5 => evalCBSelectLarge ctx eW5 eH5 eB5 hk1 hkm (eA5.trans eArg))
      exact ⟨t_q, evalExpr_steps_le ht_q, ht_q⟩
    · obtain ⟨t_q, ht_q⟩ := evPrelude _ cbPartialRankLargeBody
        (partialRankVal (bitArrayB D) ⟨pos, hpos⟩)
        (fun e5 eW5 eH5 eB5 eA5 => evalCBPartialRankLarge ctx eW5 eH5 eB5 hpos (eA5.trans eArg))
      exact ⟨t_q, evalExpr_steps_le ht_q, ht_q⟩

/-- **Lemma 6 (`lemma:compression_boosting`, `main.tex:219-241`)**:
Provided `2 ≤ σ ≤ m ^ δ` for a fixed constant `δ < 1`, the transition bit array
`bitArrayB D` (`B`) admits a single fixed encoding occupying
`m · H_k(T(D)) + 1.443 · m + o(m)` bits simultaneously for all
`k ∈ [0 .. max 0 (α · log_σ m - 2)]` (for any fixed `α ∈ (0, 1)`) and supporting exact
`select` and `partialRank` queries in universal constant Word-RAM time `C_q`. -/
theorem lemma_compression_boosting (δ α : ℝ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (C_q : ℕ) (err : ℕ → ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ σ m : ℕ, 2 ≤ σ → M₀ ≤ m → (σ : ℝ) ≤ (m : ℝ) ^ δ →
        err σ m ≤ ε * (m : ℝ)) ∧
      (∀ {σ : ℕ}, 2 ≤ σ → ∀ (D : List (List (Fin σ))),
        (σ : ℝ) ≤ (trieEdgeCount D : ℝ) ^ δ →
        ∃ payload : List Bool,
          (∀ k : ℕ,
            (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (trieEdgeCount D : ℝ) - 2) →
            (payload.length : ℝ) ≤
              (trieEdgeCount D : ℝ) * trieEntropy D k +
                1.443 * (trieEdgeCount D : ℝ) + err σ (trieEdgeCount D)) ∧
          (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
            2 ^ 50 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w →
            enc.length + 16 < 2 ^ w →
            HasSlice enc base payload →
            ∀ env : ℕ → ℕ,
              env regDenseBase = base →
              env regDenseHb = denseHb (σ * (trieEdgeCount D + 1)) →
              (∀ k, 1 ≤ k → k ≤ trieEdgeCount D → env regDenseArg = k →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env cbSelectExpr =
                    some (selPos (bitArrayB D) k, t)) ∧
              (∀ pos (hpos : pos < σ * (trieEdgeCount D + 1)), env regDenseArg = pos →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env cbPartialRankExpr =
                    some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t)))) := by
  refine ⟨max cbSelectExpr.stepBound cbPartialRankExpr.stepBound, cbOverhead α,
    cbOverhead_sublinear hδ1 hα1, ?_⟩
  intro σ hσ D hσm
  have hσ_le : σ ≤ trieEdgeCount D + 1 :=
    (cb_two_le_m_and_sigma_le_m hσ hδ1 hσm).2.trans (Nat.le_succ _)
  obtain ⟨hspace, hq⟩ := lemma_compression_boosting_explicit hσ D hσ_le
  refine ⟨encodeCB D (by omega), fun k hk => hspace hα0 hα1 k hk,
    fun hw henc hs env eBase eHb => ?_⟩
  obtain ⟨hsel, hpr⟩ := hq hw henc hs env eBase eHb
  refine ⟨fun k hk1 hkm eArg => ?_, fun pos hpos eArg => ?_⟩
  · obtain ⟨t_q, ht1, ht2⟩ := hsel k hk1 hkm eArg
    exact ⟨t_q, ht1.trans (le_max_left _ _), ht2⟩
  · obtain ⟨t_q, ht1, ht2⟩ := hpr pos hpos eArg
    exact ⟨t_q, ht1.trans (le_max_right _ _), ht2⟩

end Papers.arxiv_1811_01248
