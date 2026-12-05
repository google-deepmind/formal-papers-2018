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

public import Papers.arxiv_1811_01248.KDenseAho
public import Papers.arxiv_1811_01248.CompressionBoosting
public import Papers.arxiv_1811_01248.TreeCompression
public import Papers.arxiv_1811_01248.SuccinctTreeUltra
public import Papers.arxiv_1811_01248.SuccinctBitVector
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Bit-Arena Encoding and Closed Word-RAM Automaton for Theorems 1 and 2

This module combines all four succinct data-structure components of Dmitry Kosolobov and Nikita
Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`) into a single self-delimiting
bitstring `encodeAhoCore useCB D hσ t ht` and a single closed Word-RAM statement
`ahoCoreStmt useCB`:

1. Transitions `trans` and `parent_edge` on `bitArrayB D`:
   * `useCB = true` (Theorem 1): compression-boosted `encodeCB` (Lemma 6,
     `cbPartialRankExpr`/`cbSelectExpr`).
   * `useCB = false` (Theorem 2): RRR bitvector `lemma_rrr_explicit (bitArrayB D)` (Lemma 2,
     `rrrPartialRankExpr`/`rrrSelectExpr`).
2. Pattern flags `flagBit D`: RRR bitvector `lemma_rrr_explicit (flagBit D)` (`rrrAccessExpr`).
3. Report-link tree `reportTree D`: repaired Lemma 4 `encodeUltraTree` (`ultraTreeParentExpr`).
4. Sparsified failure-link tree `failureTree D` on a `t`-dense subset `W`: Lemma 8
   `encodeTreeComp` (`treeCompMemExpr`/`treeCompParentExpr`).

## Main definitions

* `Papers.arxiv_1811_01248.regTopHb`: input register `260` holding `denseHb (σ * (m + 1))`.
* `Papers.arxiv_1811_01248.ahoCoreOracle`: the 6 closed `RamExpr` oracles wired to the top-level
  unpacked registers (`261..271`).
* `Papers.arxiv_1811_01248.ahoCoreStmt`: closed Word-RAM program unpacking the top-level header
  and executing `kdenseAhoStmt (ahoCoreOracle useCB)`.
* `Papers.arxiv_1811_01248.ahoCompactStmt` / `Papers.arxiv_1811_01248.ahoOptimalStmt`:
  fixed Word-RAM programs for Theorems 1 and 2.
* `Papers.arxiv_1811_01248.encodeAhoCore`: unified self-delimiting bit-arena encoding.

## Main results

* `Papers.arxiv_1811_01248.exec_ahoCoreStmt`: exact end-to-end Word-RAM execution theorem
  emitting `Cslib.Algorithms.Lean.AhoCorasick.occurrences D T` in
  `O(t * |T| + occ + 1)` Word-RAM steps using `3 * max 1 (Nat.sqrt m) + 5` scratch words.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM Cslib.Algorithms.Lean.AhoCorasick

/-! ## Top-level registers (`260..272`), completely disjoint from `0..225` and `230..259` -/

/-- Input register `260`: caller passes `denseHb (σ * (m + 1))`. -/
@[expose] def regTopHb : ℕ := 260
private def regTopW : ℕ := 261
private def regTopBody : ℕ := 262
private def regTopM1 : ℕ := 263
private def regTopHbTrans : ℕ := 264
private def regTopHbFlag : ℕ := 265
private def regTopHbTree : ℕ := 266
private def regTopBaseTrans : ℕ := 267
private def regTopBaseFlag : ℕ := 268
private def regTopBaseRep : ℕ := 269
private def regTopBaseFail : ℕ := 270

/-! ## Canonical component payloads and unified encoding -/

/-- Canonical `t`-dense subset `W` of `T(D)` (`0 ∈ W`, `|W| ≤ (m + t) / t`). -/
noncomputable def ahoTDenseSet {σ : ℕ} (D : List (List (Fin σ))) {t : ℕ} (ht : 1 ≤ t) :
    Finset (Fin (trieEdgeCount D + 1)) :=
  Classical.choose (exists_tDense_subset D ht)

theorem ahoTDenseSet_spec {σ : ℕ} (D : List (List (Fin σ))) {t : ℕ} (ht : 1 ≤ t) :
    IsTDense D t (ahoTDenseSet D ht) ∧
    (0 : Fin (trieEdgeCount D + 1)) ∈ ahoTDenseSet D ht ∧
    (ahoTDenseSet D ht).card ≤ (trieEdgeCount D + t) / t :=
  Classical.choose_spec (exists_tDense_subset D ht)

/-- Transition bit-array payload: `encodeCB` when `useCB = true`, RRR otherwise. -/
noncomputable def ahoTransPayload (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) : List Bool :=
  if useCB then encodeCB D hσ else Classical.choose (lemma_rrr_explicit (bitArrayB D))

/-- Pattern-flag bit-array payload (`flagBit D` via Lemma 2). -/
noncomputable def ahoFlagPayload {σ : ℕ} (D : List (List (Fin σ))) : List Bool :=
  Classical.choose (lemma_rrr_explicit (flagBit D))

/-- Report-link tree payload (`reportTree D` via repaired Lemma 4). -/
noncomputable def ahoRepPayload {σ : ℕ} (D : List (List (Fin σ))) : List Bool :=
  encodeUltraTree (reportTree D)

/-- Sparsified failure-link tree payload (`failureTree D` on `ahoTDenseSet D ht` via Lemma 8). -/
noncomputable def ahoFailPayload {σ : ℕ} (D : List (List (Fin σ))) {t : ℕ} (ht : 1 ≤ t) :
    List Bool :=
  encodeTreeComp (failureTree D) (ahoTDenseSet D ht)

/-- Total payload bit length before the top-level header. -/
noncomputable def ahoCorePayLen (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) : ℕ :=
  (ahoTransPayload useCB D hσ).length + (ahoFlagPayload D).length +
    (ahoRepPayload D).length + (ahoFailPayload D ht).length

/-- Header word bit-width `wTop` for the 11-entry top-level directory array. -/
noncomputable def ahoCoreWTop (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) : ℕ :=
  Nat.log 2 (ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) +
    denseHb (σ * (trieEdgeCount D + 1)) + 16) + 1

/-- 11-entry top-level directory storing dimensions, header widths, and payload offsets. -/
noncomputable def ahoCoreHeader (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) : List ℕ :=
  let m := trieEdgeCount D
  let l0 := (ahoTransPayload useCB D hσ).length
  let l1 := (ahoFlagPayload D).length
  let l2 := (ahoRepPayload D).length
  [m + 1, ahoBlockB m, ahoWinCap m, ahoCkptCap m,
   denseHb (σ * (m + 1)), denseHb (m + 1), denseHb (2 * (m + 1)),
   0, l0, l0 + l1, l0 + l1 + l2]

/-- Unified self-delimiting bit-arena encoding combining transitions, flags, report tree, and
`t`-dense failure tree (`encodeAhoCore true` for Theorem 1, `encodeAhoCore false` for Theorem 2). -/
noncomputable def encodeAhoCore (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) : List Bool :=
  let hbTop := denseHb (σ * (trieEdgeCount D + 1))
  let wTop := ahoCoreWTop useCB D hσ ht
  encodeNat hbTop wTop ++
  encodeArray wTop (ahoCoreHeader useCB D hσ) ++
  ahoTransPayload useCB D hσ ++
  ahoFlagPayload D ++
  ahoRepPayload D ++
  ahoFailPayload D ht

theorem length_encodeAhoCore (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) :
    (encodeAhoCore useCB D hσ ht).length =
      denseHb (σ * (trieEdgeCount D + 1)) + 11 * ahoCoreWTop useCB D hσ ht +
        ahoCorePayLen useCB D hσ ht := by
  unfold encodeAhoCore ahoCorePayLen
  have hlen : (ahoCoreHeader useCB D hσ).length = 11 := rfl
  simp only [List.length_append, length_encodeNat, length_encodeArray, hlen]
  omega

theorem ahoCorePayLen_eq (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) :
    ahoCorePayLen useCB D hσ ht =
      (ahoTransPayload useCB D hσ).length + (ahoFlagPayload D).length +
        (ahoRepPayload D).length + (ahoFailPayload D ht).length := by rfl

theorem ahoCoreWTop_eq (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t) :
    ahoCoreWTop useCB D hσ ht =
      Nat.log 2 (ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) +
        denseHb (σ * (trieEdgeCount D + 1)) + 16) + 1 := by rfl

theorem ahoTransPayload_cb_length_le {σ : ℕ} (hσ : 2 ≤ σ) (D : List (List (Fin σ)))
    (hσ_le : σ ≤ trieEdgeCount D + 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    (hk : (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (trieEdgeCount D : ℝ) - 2)) :
    ((ahoTransPayload true D (by omega)).length : ℝ) ≤
      (trieEdgeCount D : ℝ) * trieEntropy D k + 1.443 * (trieEdgeCount D : ℝ) +
        cbOverhead α σ (trieEdgeCount D) := by
  unfold ahoTransPayload; simp only [↓reduceIte]
  exact (lemma_compression_boosting_explicit hσ D hσ_le).1 hα0 hα1 k hk

theorem ahoTransPayload_rrr_length_le {σ : ℕ} (hσ : 0 < σ) (D : List (List (Fin σ))) :
    ((ahoTransPayload false D hσ).length : ℝ) ≤
      Real.logb 2 (Nat.choose (σ * (trieEdgeCount D + 1)) (trieEdgeCount D) : ℝ) +
        rrrOverhead (σ * (trieEdgeCount D + 1)) (trieEdgeCount D) := by
  unfold ahoTransPayload; simp only [Bool.false_eq_true, ↓reduceIte]
  have h := (Classical.choose_spec (lemma_rrr_explicit (bitArrayB D))).1
  have hpop : popcount (bitArrayB D) = trieEdgeCount D := popcount_bitArrayB D
  have hlen_eq :
      Real.logb 2 (Nat.choose (σ * (trieEdgeCount D + 1)) (popcount (bitArrayB D)) : ℝ) +
        rrrOverhead (σ * (trieEdgeCount D + 1)) (popcount (bitArrayB D)) =
      Real.logb 2 (Nat.choose (σ * (trieEdgeCount D + 1)) (trieEdgeCount D) : ℝ) +
        rrrOverhead (σ * (trieEdgeCount D + 1)) (trieEdgeCount D) := by rw [hpop]
  exact h.trans_eq hlen_eq

theorem ahoFlagPayload_length_le {σ : ℕ} (D : List (List (Fin σ))) :
    ((ahoFlagPayload D).length : ℝ) ≤
      Real.logb 2 (Nat.choose (trieEdgeCount D + 1) (popcount (flagBit D)) : ℝ) +
        rrrOverhead (trieEdgeCount D + 1) (popcount (flagBit D)) :=
  (Classical.choose_spec (lemma_rrr_explicit (flagBit D))).1

theorem ahoRepPayload_length_le {σ : ℕ} (D : List (List (Fin σ))) (hm : 1 ≤ trieEdgeCount D) :
    ((ahoRepPayload D).length : ℝ) ≤
      2 * ((reportTree D).internalVertices.card : ℝ) *
        Real.logb 2 ((trieEdgeCount D : ℝ) / ((reportTree D).internalVertices.card : ℝ)) +
        800000010 * ((reportTree D).internalVertices.card : ℝ) +
        2 * ultraTreeOverhead (trieEdgeCount D) :=
  (lemma_ultra_succinct_tree_explicit (reportTree D) hm).1

theorem ahoFailPayload_length_le {σ : ℕ} (D : List (List (Fin σ))) {t : ℕ} (ht : 1 ≤ t) :
    ((ahoFailPayload D ht).length : ℝ) ≤
      2 * ((ahoTDenseSet D ht).card : ℝ) *
        Real.logb 2 (((trieEdgeCount D + 1 : ℕ) : ℝ) / ((ahoTDenseSet D ht).card : ℝ)) +
        800000010 * ((ahoTDenseSet D ht).card : ℝ) +
        2 * ultraTreeOverhead (trieEdgeCount D) :=
  (lemma_tree_compression_explicit (failureTree D) (ahoTDenseSet D ht)
    (Finset.card_pos.mpr ⟨0, (ahoTDenseSet_spec D ht).2.1⟩)).1

/-! ## Closed Word-RAM oracle wiring and top-level unpacking statement -/

/-- Closed `KDenseOracle` wired to registers `263..270` (`useCB = true` for Theorem 1,
`useCB = false` for Theorem 2). -/
def ahoCoreOracle (useCB : Bool) : KDenseOracle where
  eTrans := callDense (if useCB then cbPartialRankExpr else rrrPartialRankExpr)
    (.var regTopBaseTrans) (.var regTopHbTrans)
    (eAdd (eMul (.var regAhoArg2) (.var regTopM1)) (.var regAhoArg1))
  eParEdge := callDense (if useCB then cbSelectExpr else rrrSelectExpr)
    (.var regTopBaseTrans) (.var regTopHbTrans) (.var regAhoArg1)
  eInW := callDense treeCompMemExpr (.var regTopBaseFail) (.var regTopHbTree) (.var regAhoArg1)
  eLink := callDense treeCompParentExpr (.var regTopBaseFail) (.var regTopHbTree) (.var regAhoArg1)
  eFlag := callDense rrrAccessExpr (.var regTopBaseFlag) (.var regTopHbFlag) (.var regAhoArg1)
  eReport := callDense ultraTreeParentExpr
    (.var regTopBaseRep) (.var regTopHbTree) (.var regAhoArg1)

private def eTopHdr (idx : ℕ) : RamExpr :=
  .readBits (eAdd (.var regTopHb) (eMul (.const idx) (.var regTopW))) (.var regTopW)

/-- Closed Word-RAM unpacking prelude followed by `kdenseAhoStmt (ahoCoreOracle useCB)`.
Caller initializes only `regTopHb = denseHb (σ * (m + 1))`, `regAhoLenT = T.length`, and
empty `output = []`. -/
def ahoCoreStmt (useCB : Bool) : RamStmt :=
  .seq (.assign regTopW (.readBits (.const 0) (.var regTopHb)))
  (.seq (.assign regTopBody (eAdd (.var regTopHb) (eMul (.const 11) (.var regTopW))))
  (.seq (.assign regTopM1 (eTopHdr 0))
  (.seq (.assign regAhoM1 (.var regTopM1))
  (.seq (.assign regAhoB (eTopHdr 1))
  (.seq (.assign regAhoWinCap (eTopHdr 2))
  (.seq (.assign regAhoCkptCap (eTopHdr 3))
  (.seq (.assign regTopHbTrans (eTopHdr 4))
  (.seq (.assign regTopHbFlag (eTopHdr 5))
  (.seq (.assign regTopHbTree (eTopHdr 6))
  (.seq (.assign regTopBaseTrans (eAdd (.var regTopBody) (eTopHdr 7)))
  (.seq (.assign regTopBaseFlag (eAdd (.var regTopBody) (eTopHdr 8)))
  (.seq (.assign regTopBaseRep (eAdd (.var regTopBody) (eTopHdr 9)))
  (.seq (.assign regTopBaseFail (eAdd (.var regTopBody) (eTopHdr 10)))
    (kdenseAhoStmt (ahoCoreOracle useCB)))))))))))))))

/-- Fixed closed Word-RAM program for Theorem 1 (`theorem:compact_tree`, `main.tex:337-344`). -/
def ahoCompactStmt : RamStmt := ahoCoreStmt true

theorem ahoCompactStmt_eq : ahoCompactStmt = ahoCoreStmt true := by rfl

/-- Fixed closed Word-RAM program for Theorem 2 (`theorem:main_theorem2`, `main.tex:352-358`). -/
def ahoOptimalStmt : RamStmt := ahoCoreStmt false

theorem ahoOptimalStmt_eq : ahoOptimalStmt = ahoCoreStmt false := by rfl

/-- Constant factor in the Word-RAM step bound of `ahoCoreStmt useCB`. -/
def ahoCoreStepConst (useCB : Bool) : ℕ :=
  ahoStepConst (ahoCoreOracle useCB) + 500

/-! ## Helper lemmas for `denseHb` and `ahoCoreWTop` -/

/-- `denseHb N ≤ Nat.log 2 (N + 16) + 12` for every `N : ℕ`. -/
theorem denseHb_le_log_add (N : ℕ) : denseHb N ≤ Nat.log 2 (N + 16) + 12 := by
  have hlog_le : ∀ k : ℕ, 4 * k + 64 < 2 ^ (k + 10) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 10 = (k + 10) + 1 by omega, Nat.pow_succ]
      omega
  rw [denseHb_eq]
  have hlt := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (hlog_le (Nat.log 2 (N + 16)))
  omega

/-- Exponential lower bound on `2 ^ denseHb N`: `8 * Nat.log 2 (N + 16) + 128 ≤ 2 ^ denseHb N`. -/
theorem denseHb_two_pow_ge (N : ℕ) :
    8 * Nat.log 2 (N + 16) + 128 ≤ 2 ^ denseHb N := by
  rw [denseHb_eq]
  have hlt : 4 * Nat.log 2 (N + 16) + 64 <
      2 ^ (Nat.log 2 (4 * Nat.log 2 (N + 16) + 64) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [show Nat.log 2 (4 * Nat.log 2 (N + 16) + 64) + 2 =
    (Nat.log 2 (4 * Nat.log 2 (N + 16) + 64) + 1) + 1 by omega, Nat.pow_succ]
  omega

/-- Whenever `payLen ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4`, the directory width `ahoCoreWTop`
fits strictly inside `denseHb (σ * (m + 1))` bits. -/
theorem ahoCoreWTop_lt_two_pow_denseHb (useCB : Bool) {σ : ℕ} (D : List (List (Fin σ)))
    (hσ : 0 < σ) {t : ℕ} (ht : 1 ≤ t)
    (hpay : ahoCorePayLen useCB D hσ ht ≤ 2 ^ 60 * (σ * (trieEdgeCount D + 1) + 16) ^ 4) :
    ahoCoreWTop useCB D hσ ht < 2 ^ denseHb (σ * (trieEdgeCount D + 1)) := by
  set N := σ * (trieEdgeCount D + 1)
  set L := Nat.log 2 (N + 16)
  have hhb_le : denseHb N ≤ L + 12 := denseHb_le_log_add N
  have hm1_le : trieEdgeCount D + 1 ≤ N := Nat.le_mul_of_pos_left _ hσ
  have hL_le : L ≤ N + 16 := Nat.log_le_self 2 (N + 16)
  have hN16_lt : N + 16 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (N + 16)
  have hpow4 : (N + 16) ^ 4 < 2 ^ (4 * (L + 1)) := by
    calc (N + 16) ^ 4 < (2 ^ (L + 1)) ^ 4 := Nat.pow_lt_pow_left hN16_lt (by decide)
      _ = 2 ^ (4 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have htot_lt : ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) + denseHb N + 16 <
      2 ^ (61 + 4 * (L + 1)) := by
    have h1 : 4 * (trieEdgeCount D + 1) + denseHb N + 16 ≤ 6 * (N + 16) := by omega
    have h2 : 6 * (N + 16) ≤ 2 ^ 60 * (N + 16) ^ 4 := by
      have h6 : 6 ≤ 2 ^ 60 := by decide
      have hp : N + 16 ≤ (N + 16) ^ 4 := Nat.le_self_pow (by decide) (N + 16)
      exact Nat.mul_le_mul h6 hp
    have h3 : ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) + denseHb N + 16 ≤
        2 * (2 ^ 60 * (N + 16) ^ 4) := by omega
    calc ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) + denseHb N + 16
        ≤ 2 * (2 ^ 60 * (N + 16) ^ 4) := h3
      _ < 2 * (2 ^ 60 * 2 ^ (4 * (L + 1))) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpow4 (by positivity)) (by decide)
      _ = 2 ^ (61 + 4 * (L + 1)) := by
          rw [Nat.pow_add, show 2 ^ 61 = 2 * 2 ^ 60 by rfl, Nat.mul_assoc]
  have hlog_lt : Nat.log 2 (ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) +
      denseHb N + 16) < 61 + 4 * (L + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr htot_lt
  have hge := denseHb_two_pow_ge N
  unfold ahoCoreWTop
  change Nat.log 2 (ahoCorePayLen useCB D hσ ht + 4 * (trieEdgeCount D + 1) + denseHb N + 16) + 1 <
    2 ^ denseHb N
  omega

/-! ## Exact end-to-end Word-RAM execution of `ahoCoreStmt` -/

private theorem exec_ahoCore_oracle (useCB : Bool) {w σ t : ℕ}
    (hσ : 2 ≤ σ) (D : List (List (Fin σ))) (T : List (Fin σ))
    (hm1 : 1 ≤ trieEdgeCount D) (ht : 1 ≤ t)
    (hcb_σ : useCB = true → σ ≤ trieEdgeCount D + 1)
    {env₀ : ℕ → ℕ}
    (hw : 2 ^ 50 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w)
    (henc : (encodeAhoCore useCB D (by omega) ht).length + 16 < 2 ^ w)
    (hM1 : env₀ regTopM1 = trieEdgeCount D + 1)
    (hHbTr : env₀ regTopHbTrans = denseHb (σ * (trieEdgeCount D + 1)))
    (hHbFl : env₀ regTopHbFlag = denseHb (trieEdgeCount D + 1))
    (hHbTe : env₀ regTopHbTree = denseHb (2 * (trieEdgeCount D + 1)))
    (hBTr : env₀ regTopBaseTrans =
      denseHb (σ * (trieEdgeCount D + 1)) + 11 * ahoCoreWTop useCB D (by omega) ht)
    (hBFl : env₀ regTopBaseFlag =
      denseHb (σ * (trieEdgeCount D + 1)) + 11 * ahoCoreWTop useCB D (by omega) ht +
        (ahoTransPayload useCB D (by omega)).length)
    (hBRep : env₀ regTopBaseRep =
      denseHb (σ * (trieEdgeCount D + 1)) + 11 * ahoCoreWTop useCB D (by omega) ht +
        (ahoTransPayload useCB D (by omega)).length + (ahoFlagPayload D).length)
    (hBFail : env₀ regTopBaseFail =
      denseHb (σ * (trieEdgeCount D + 1)) + 11 * ahoCoreWTop useCB D (by omega) ht +
        (ahoTransPayload useCB D (by omega)).length + (ahoFlagPayload D).length +
        (ahoRepPayload D).length) :
    KDenseOracleSpec (ahoCoreOracle useCB) w (encodeAhoCore useCB D (by omega) ht)
      (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) env₀ D (ahoTDenseSet D ht) := by
  have hσ_pos : 0 < σ := by omega
  set m := trieEdgeCount D
  set enc := encodeAhoCore useCB D hσ_pos ht
  set hbTop := denseHb (σ * (m + 1))
  set wTop := ahoCoreWTop useCB D hσ_pos ht
  set bodyB := hbTop + 11 * wTop
  set pTrans := ahoTransPayload useCB D hσ_pos
  set pFlag := ahoFlagPayload D
  set pRep := ahoRepPayload D
  set pFail := ahoFailPayload D ht
  set W := ahoTDenseSet D ht
  set S_work := ahoScratchWords m
  set text := T.map Fin.val
  have hw_m : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w := by
    have h1 : m + 16 ≤ σ * (m + 1) + 16 := by nlinarith
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)) hw
  have hw_rrr_B : 2 ^ 44 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide : 44 ≤ 50))) hw
  have hw_rrr_F : 2 ^ 44 * (m + 1 + 16) ^ 6 ≤ 2 ^ w := by
    have h1 : m + 1 + 16 ≤ σ * (m + 1) + 16 := by nlinarith
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)) hw_rrr_B
  have hσm_w : σ * (m + 1) + 16 < 2 ^ w := by
    have h1 : σ * (m + 1) + 16 ≤ (σ * (m + 1) + 16) ^ 6 := Nat.le_self_pow (by decide) _
    have h2 : 2 * (σ * (m + 1) + 16) ≤ 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 :=
      Nat.mul_le_mul (by decide) h1
    omega
  have hhb_w : ∀ N, N ≤ σ * (m + 1) → denseHb N < 2 ^ w := fun N hN => by
    have h1 : denseHb N ≤ Nat.log 2 (N + 16) + 12 := denseHb_le_log_add N
    have h2 : Nat.log 2 (N + 16) ≤ N + 16 := Nat.log_le_self 2 _
    have h3 : N + 16 + 12 < 2 ^ w := by
      have h4 : 2 * (σ * (m + 1) + 16) ≤ 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 :=
        Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)
      omega
    omega
  have hhl : (ahoCoreHeader useCB D hσ_pos).length = 11 := rfl
  have hsAll : HasSlice enc 0 enc := hasSlice_refl enc
  have hs01234 := hasSlice_left hsAll
  have hs0123 := hasSlice_left hs01234
  have hs012 := hasSlice_left hs0123
  have hsTrans : HasSlice enc bodyB pTrans := by
    have h := hasSlice_right hs012
    simpa only [Nat.zero_add, List.length_append, length_encodeNat, length_encodeArray, hhl,
      bodyB, hbTop, wTop] using h
  have hsFlag : HasSlice enc (bodyB + pTrans.length) pFlag := by
    have h := hasSlice_right hs0123
    simpa only [Nat.zero_add, List.length_append, length_encodeNat, length_encodeArray, hhl,
      bodyB, hbTop, wTop, pTrans] using h
  have hsRep : HasSlice enc (bodyB + pTrans.length + pFlag.length) pRep := by
    have h := hasSlice_right hs01234
    simpa only [Nat.zero_add, List.length_append, length_encodeNat, length_encodeArray, hhl,
      bodyB, hbTop, wTop, pTrans, pFlag] using h
  have hsFail : HasSlice enc (bodyB + pTrans.length + pFlag.length + pRep.length) pFail := by
    have h := hasSlice_right hsAll
    simpa only [Nat.zero_add, List.length_append, length_encodeNat, length_encodeArray, hhl,
      bodyB, hbTop, wTop, pTrans, pFlag, pRep] using h
  have hBTr_w : bodyB < 2 ^ w := by have := hsTrans.le_length; omega
  have hBFl_w : bodyB + pTrans.length < 2 ^ w := by have := hsFlag.le_length; omega
  have hBRep_w : bodyB + pTrans.length + pFlag.length < 2 ^ w := by have := hsRep.le_length; omega
  have hBFail_w : bodyB + pTrans.length + pFlag.length + pRep.length < 2 ^ w := by
    have := hsFail.le_length; omega
  have hW_card : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, (ahoTDenseSet_spec D ht).2.1⟩
  have hqTrans : ∀ (scratch : ℕ → ℕ) (env' : ℕ → ℕ),
      env' regDenseBase = bodyB → env' regDenseHb = denseHb (σ * (m + 1)) →
      (∀ k, 1 ≤ k → k ≤ m → env' regDenseArg = k →
        ∃ t' ≤ (if useCB then cbSelectExpr else rrrSelectExpr).stepBound,
          evalExpr w enc S_work scratch text env'
            (if useCB then cbSelectExpr else rrrSelectExpr) = some (selPos (bitArrayB D) k, t')) ∧
      (∀ pos (hpos : pos < σ * (m + 1)), env' regDenseArg = pos →
        ∃ t' ≤ (if useCB then cbPartialRankExpr else rrrPartialRankExpr).stepBound,
          evalExpr w enc S_work scratch text env'
            (if useCB then cbPartialRankExpr else rrrPartialRankExpr) =
            some (partialRankVal (bitArrayB D) ⟨pos, hpos⟩, t')) := by
    intro scratch env' eB' eH'
    cases useCB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hspec := (Classical.choose_spec (lemma_rrr_explicit (bitArrayB D))).2
        (S_work := S_work) (scratch := scratch) (text := text) hw_rrr_B henc hsTrans env' eB' eH'
      refine ⟨fun k hk1 hkm eA' => hspec.1 k hk1 (by rw [popcount_bitArrayB]; exact hkm) eA',
        fun pos hpos eA' => hspec.2.1 pos hpos eA'⟩
    · simp only [↓reduceIte]
      have hspec := (lemma_compression_boosting_explicit hσ D (hcb_σ rfl)).2
        (S_work := S_work) (scratch := scratch) (text := text) hw henc hsTrans env' eB' eH'
      exact ⟨hspec.1, hspec.2⟩
  have hqFlag : ∀ (scratch : ℕ → ℕ) (env' : ℕ → ℕ),
      env' regDenseBase = bodyB + pTrans.length → env' regDenseHb = denseHb (m + 1) →
      ∀ (v : Fin (m + 1)), env' regDenseArg = v.val →
        ∃ t' ≤ rrrAccessExpr.stepBound, evalExpr w enc S_work scratch text env' rrrAccessExpr =
          some (if flagBit D v then 1 else 0, t') := by
    intro scratch env' eB' eH' v eA'
    have hspec := (Classical.choose_spec (lemma_rrr_explicit (flagBit D))).2
      (S_work := S_work) (scratch := scratch) (text := text) hw_rrr_F henc hsFlag env' eB' eH'
    exact hspec.2.2 v.val v.isLt eA'
  have hqRep : ∀ (scratch : ℕ → ℕ) (env' : ℕ → ℕ),
      env' regDenseBase = bodyB + pTrans.length + pFlag.length →
      env' regDenseHb = denseHb (2 * (m + 1)) →
      ∀ (v : Fin (m + 1)), env' regDenseArg = v.val →
        ∃ t' ≤ ultraTreeParentExpr.stepBound,
          evalExpr w enc S_work scratch text env' ultraTreeParentExpr =
            some (((reportTree D).parent v).val, t') := by
    intro scratch env' eB' eH' v eA'
    exact (lemma_ultra_succinct_tree_explicit (reportTree D) hm1).2
      (S_work := S_work) (scratch := scratch) (text := text) hw_m henc hsRep env' eB' eH' v eA'
  have hqFail : ∀ (scratch : ℕ → ℕ) (env' : ℕ → ℕ),
      env' regDenseBase = bodyB + pTrans.length + pFlag.length + pRep.length →
      env' regDenseHb = denseHb (2 * (m + 1)) →
      (∀ (v : Fin (m + 1)), env' regDenseArg = v.val →
        ∃ t' ≤ treeCompMemExpr.stepBound,
          evalExpr w enc S_work scratch text env' treeCompMemExpr =
            some (if v ∈ W then 1 else 0, t')) ∧
      (∀ (v : Fin (m + 1)), v ∈ W → env' regDenseArg = v.val →
        ∃ t' ≤ treeCompParentExpr.stepBound,
          evalExpr w enc S_work scratch text env' treeCompParentExpr =
            some (((failureTree D).parent v).val, t')) := by
    intro scratch env' eB' eH'
    exact (lemma_tree_compression_explicit (failureTree D) W hW_card).2
      (S_work := S_work) (scratch := scratch) (text := text) hw_m henc hsFail env' eB' eH'
  intro scratch env hagree
  have hM1_e : env regTopM1 = m + 1 := (hagree regTopM1 (by unfold regTopM1; omega)).trans hM1
  have hHbTr_e : env regTopHbTrans = denseHb (σ * (m + 1)) :=
    (hagree regTopHbTrans (by unfold regTopHbTrans; omega)).trans hHbTr
  have hHbFl_e : env regTopHbFlag = denseHb (m + 1) :=
    (hagree regTopHbFlag (by unfold regTopHbFlag; omega)).trans hHbFl
  have hHbTe_e : env regTopHbTree = denseHb (2 * (m + 1)) :=
    (hagree regTopHbTree (by unfold regTopHbTree; omega)).trans hHbTe
  have hBTr_e : env regTopBaseTrans = bodyB :=
    (hagree regTopBaseTrans (by unfold regTopBaseTrans; omega)).trans hBTr
  have hBFl_e : env regTopBaseFlag = bodyB + pTrans.length :=
    (hagree regTopBaseFlag (by unfold regTopBaseFlag; omega)).trans hBFl
  have hBRep_e : env regTopBaseRep = bodyB + pTrans.length + pFlag.length :=
    (hagree regTopBaseRep (by unfold regTopBaseRep; omega)).trans hBRep
  have hBFail_e : env regTopBaseFail = bodyB + pTrans.length + pFlag.length + pRep.length :=
    (hagree regTopBaseFail (by unfold regTopBaseFail; omega)).trans hBFail
  have hm1_w : m + 1 < 2 ^ w := by
    have : m + 1 ≤ σ * (m + 1) := Nat.le_mul_of_pos_left _ hσ_pos; omega
  have h2m1_le : 2 * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ hσ
  have hm1_le : m + 1 ≤ σ * (m + 1) := Nat.le_mul_of_pos_left _ hσ_pos
  have evalUnary : ∀ (rBase rHb : ℕ) (bVal N_hb argVal res : ℕ) (fn : RamExpr),
      260 ≤ rBase → 260 ≤ rHb →
      env rBase = bVal → bVal < 2 ^ w → env rHb = denseHb N_hb → denseHb N_hb < 2 ^ w →
      env regAhoArg1 = argVal → argVal < 2 ^ w →
      (∀ env', env' regDenseBase = bVal → env' regDenseHb = denseHb N_hb →
        env' regDenseArg = argVal →
        ∃ t' ≤ fn.stepBound, evalExpr w enc S_work scratch text env' fn = some (res, t')) →
      ∃ t', evalExpr w enc S_work scratch text env
        (callDense fn (.var rBase) (.var rHb) (.var regAhoArg1)) = some (res, t') := by
    intro rBase rHb bVal N_hb argVal res fn hrB hrH eB hbW eH hhbW eA haW hfn
    have ev1 : ∃ t, evalExpr w enc S_work scratch text env (.var rBase) = some (bVal, t) :=
      ⟨1, evalDenseVar eB hbW⟩
    have ev2 : ∃ t, evalExpr w enc S_work scratch text
        (Function.update env regDenseBase bVal) (.var rHb) = some (denseHb N_hb, t) :=
      ⟨1, evalDenseVar (by rw [Function.update_of_ne (fun h => by subst h; revert hrH; decide)]
                           exact eH) hhbW⟩
    have ev3 : ∃ t, evalExpr w enc S_work scratch text
        (Function.update (Function.update env regDenseBase bVal) regDenseHb (denseHb N_hb))
        (.var regAhoArg1) = some (argVal, t) :=
      ⟨1, evalDenseVar (by rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eA) haW⟩
    exact evalDenseCallGen (fn := fn) (res := res) (S_work := S_work) (scratch := scratch)
      (text := text) (N := N_hb) (env := env) ev1 ev2 ev3 hfn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `eTrans`
    intro v c hv hc
    have hpos_lt : c.val * (m + 1) + v.val < σ * (m + 1) := by
      have h1 : (c.val + 1) * (m + 1) ≤ σ * (m + 1) := Nat.mul_le_mul_right _ c.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; have := v.isLt; omega
    have hc_w : c.val < 2 ^ w := by
      have h1 : c.val < σ := c.isLt
      have h2 : σ ≤ σ * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have ev1 : ∃ t, evalExpr w enc S_work scratch text env (.var regTopBaseTrans) =
        some (bodyB, t) := ⟨1, evalDenseVar hBTr_e hBTr_w⟩
    have ev2 : ∃ t, evalExpr w enc S_work scratch text
        (Function.update env regDenseBase bodyB) (.var regTopHbTrans) =
        some (denseHb (σ * (m + 1)), t) :=
      ⟨1, evalDenseVar (by rw [Function.update_of_ne (by decide)]; exact hHbTr_e)
        (hhb_w _ le_rfl)⟩
    have ev3 : ∃ t, evalExpr w enc S_work scratch text
        (Function.update (Function.update env regDenseBase bodyB)
          regDenseHb (denseHb (σ * (m + 1))))
        (eAdd (eMul (.var regAhoArg2) (.var regTopM1)) (.var regAhoArg1)) =
        some (c.val * (m + 1) + v.val, t) :=
      ⟨_, evalExpr_eAdd
        (evalExpr_eMul
          (evalDenseVar (by rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hc) hc_w)
          (evalDenseVar (by rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hM1_e) hm1_w) (by omega))
        (evalDenseVar (by rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hv) (by have := v.isLt; omega))
        (by omega)⟩
    exact evalDenseCallGen (fn := if useCB then cbPartialRankExpr else rrrPartialRankExpr)
      (res := partialRankVal (bitArrayB D) ⟨c.val * (m + 1) + v.val, hpos_lt⟩)
      (S_work := S_work) (scratch := scratch) (text := text) (N := σ * (m + 1)) (env := env)
      ev1 ev2 ev3 (fun env' eB' eH' eA' =>
        (hqTrans scratch env' eB' eH').2 (c.val * (m + 1) + v.val) hpos_lt eA')
  · -- `eParEdge`
    intro v hv_pos hv
    exact evalUnary regTopBaseTrans regTopHbTrans bodyB (σ * (m + 1)) v.val
      (selPos (bitArrayB D) v.val) (if useCB then cbSelectExpr else rrrSelectExpr)
      (by decide) (by decide) hBTr_e hBTr_w hHbTr_e (hhb_w _ le_rfl) hv
      (by have := v.isLt; omega)
      (fun env' eB' eH' eA' => (hqTrans scratch env' eB' eH').1 v.val hv_pos
        (Nat.le_of_lt_succ v.isLt) eA')
  · -- `eInW`
    intro v hv
    exact evalUnary regTopBaseFail regTopHbTree
      (bodyB + pTrans.length + pFlag.length + pRep.length) (2 * (m + 1)) v.val
      (if v ∈ W then 1 else 0) treeCompMemExpr (by decide) (by decide) hBFail_e hBFail_w
      hHbTe_e (hhb_w _ h2m1_le) hv (by have := v.isLt; omega)
      (fun env' eB' eH' eA' => (hqFail scratch env' eB' eH').1 v eA')
  · -- `eLink`
    intro v hvW _ hv
    exact evalUnary regTopBaseFail regTopHbTree
      (bodyB + pTrans.length + pFlag.length + pRep.length) (2 * (m + 1)) v.val
      (((failureTree D).parent v).val) treeCompParentExpr (by decide) (by decide) hBFail_e hBFail_w
      hHbTe_e (hhb_w _ h2m1_le) hv (by have := v.isLt; omega)
      (fun env' eB' eH' eA' => (hqFail scratch env' eB' eH').2 v hvW eA')
  · -- `eFlag`
    intro v hv
    exact evalUnary regTopBaseFlag regTopHbFlag (bodyB + pTrans.length) (m + 1) v.val
      (if flagBit D v then 1 else 0) rrrAccessExpr (by decide) (by decide) hBFl_e hBFl_w
      hHbFl_e (hhb_w _ hm1_le) hv (by have := v.isLt; omega)
      (fun env' eB' eH' eA' => hqFlag scratch env' eB' eH' v eA')
  · -- `eReport`
    intro v hv
    exact evalUnary regTopBaseRep regTopHbTree (bodyB + pTrans.length + pFlag.length)
      (2 * (m + 1)) v.val (((reportTree D).parent v).val) ultraTreeParentExpr
      (by decide) (by decide) hBRep_e hBRep_w hHbTe_e (hhb_w _ h2m1_le) hv
      (by have := v.isLt; omega)
      (fun env' eB' eH' eA' => hqRep scratch env' eB' eH' v eA')

/-- End-to-end Word-RAM execution theorem for `ahoCoreStmt useCB` on `encodeAhoCore useCB`:
from a clean initial state holding only `regTopHb = denseHb (σ * (m + 1))`,
`regAhoLenT = T.length`, and empty `output = []`, `ahoCoreStmt useCB` executes in
`≤ ahoCoreStepConst useCB * (t * T.length + (occurrences D T).length + 1)` Word-RAM steps
using `ahoScratchWords (trieEdgeCount D) = 3 * max 1 (Nat.sqrt m) + 5` scratch words and emits
all pattern occurrences matching `Cslib.Algorithms.Lean.AhoCorasick.occurrences D T`. -/
theorem exec_ahoCoreStmt (useCB : Bool) {w σ t : ℕ}
    (hσ : 2 ≤ σ) (D : List (List (Fin σ))) (T : List (Fin σ))
    (hm1 : 1 ≤ trieEdgeCount D) (ht : 1 ≤ t)
    (hcb_σ : useCB = true → σ ≤ trieEdgeCount D + 1)
    (hwTop_lt : ahoCoreWTop useCB D (by omega) ht < 2 ^ denseHb (σ * (trieEdgeCount D + 1)))
    (hw : 2 ^ 50 * (σ * (trieEdgeCount D + 1) + 16) ^ 6 ≤ 2 ^ w)
    (hw_bd : T.length + (encodeAhoCore useCB D (by omega) ht).length +
      4 * (trieEdgeCount D + 1) + 16 < 2 ^ w)
    {s₀ : RamState}
    (hHb₀ : s₀.env regTopHb = denseHb (σ * (trieEdgeCount D + 1)))
    (hLen₀ : s₀.env regAhoLenT = T.length)
    (hout₀ : s₀.output = []) :
    ∃ s' steps,
      ExecStmt w (encodeAhoCore useCB D (by omega) ht) (ahoScratchWords (trieEdgeCount D))
        (T.map Fin.val) s₀ (ahoCoreStmt useCB) s' steps ∧
      s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
      s'.output.map (fun p =>
        (p.1, if h : p.2 < trieEdgeCount D + 1 then istr D ⟨p.2, h⟩ else [])) =
        occurrences D T ∧
      steps ≤ ahoCoreStepConst useCB * (t * T.length + (occurrences D T).length + 1) := by
  have hσ_pos : 0 < σ := by omega
  set m := trieEdgeCount D
  set enc := encodeAhoCore useCB D hσ_pos ht
  set hbTop := denseHb (σ * (m + 1))
  set wTop := ahoCoreWTop useCB D hσ_pos ht
  set bodyB := hbTop + 11 * wTop
  set hdr := ahoCoreHeader useCB D hσ_pos
  set S_work := ahoScratchWords m
  set text := T.map Fin.val
  have hw50 : 50 ≤ w := by
    have h1 : 2 ^ 50 ≤ 2 ^ w := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hw
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  have hσm_w : σ * (m + 1) + 16 < 2 ^ w := by
    have h1 : σ * (m + 1) + 16 ≤ (σ * (m + 1) + 16) ^ 6 := Nat.le_self_pow (by decide) _
    have h2 : 2 * (σ * (m + 1) + 16) ≤ 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 :=
      Nat.mul_le_mul (by decide) h1
    omega
  have hhb_le_w : hbTop ≤ w := by
    have h1 : 64 * (σ * (m + 1) + 16) ^ 4 ≤ 2 ^ w := by
      have h64 : 64 ≤ 2 ^ 50 := by decide
      have hp : (σ * (m + 1) + 16) ^ 4 ≤ (σ * (m + 1) + 16) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      exact (Nat.mul_le_mul h64 hp).trans hw
    exact denseHb_le_w h1
  have hhb_w : hbTop < 2 ^ w := lt_of_le_of_lt hhb_le_w Nat.lt_two_pow_self
  have hwTop_le_w : wTop ≤ w := by
    have hlen : enc.length = hbTop + 11 * wTop + ahoCorePayLen useCB D hσ_pos ht :=
      length_encodeAhoCore useCB D hσ_pos ht
    have hlt : ahoCorePayLen useCB D hσ_pos ht + 4 * (m + 1) + hbTop + 16 < 2 ^ w := by omega
    have hlog : Nat.log 2 (ahoCorePayLen useCB D hσ_pos ht + 4 * (m + 1) + hbTop + 16) < w :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    exact hlog
  have hwTop_w : wTop < 2 ^ w := lt_of_le_of_lt hwTop_le_w Nat.lt_two_pow_self
  have h11_w : 11 < 2 ^ w := lt_of_lt_of_le (by decide : 11 < 2 ^ 50)
    (Nat.pow_le_pow_right (by decide) hw50)
  have hbody_w : bodyB < 2 ^ w := by
    have hlen : enc.length = hbTop + 11 * wTop + ahoCorePayLen useCB D hσ_pos ht :=
      length_encodeAhoCore useCB D hσ_pos ht
    omega
  have hsAll : HasSlice enc 0 enc := hasSlice_refl enc
  have hsPre : HasSlice enc 0 (encodeNat hbTop wTop ++ encodeArray wTop hdr) :=
    hasSlice_left (hasSlice_left (hasSlice_left (hasSlice_left hsAll)))
  have hsW : HasSlice enc 0 (encodeNat hbTop wTop) := hasSlice_left hsPre
  have hsHdr : HasSlice enc hbTop (encodeArray wTop hdr) := by
    have h := hasSlice_right hsPre
    simpa only [Nat.zero_add, length_encodeNat] using h
  have hhdr_fit : ∀ i (hi : i < hdr.length), hdr[i]'hi < 2 ^ wTop := by
    intro i hi
    have hpow : ahoCorePayLen useCB D hσ_pos ht + 4 * (m + 1) + hbTop + 16 < 2 ^ wTop :=
      Nat.lt_pow_succ_log_self (by decide) _
    have hB_le : ahoBlockB m ≤ m + 1 := ahoBlockB_le_succ m
    have hW_le : ahoWinCap m ≤ 2 * (m + 1) + 1 := by rw [ahoWinCap_eq]; omega
    have hC_le : ahoCkptCap m ≤ m + 5 := by rw [ahoCkptCap_eq]; omega
    have hhb1 : denseHb (m + 1) ≤ hbTop := denseHb_mono (Nat.le_mul_of_pos_left _ hσ_pos)
    have hhb2 : denseHb (2 * (m + 1)) ≤ hbTop := denseHb_mono (Nat.mul_le_mul_right _ hσ)
    have hlen_pay : ahoCorePayLen useCB D hσ_pos ht =
        (ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length +
          (ahoRepPayload D).length + (ahoFailPayload D ht).length := rfl
    have hm_eq : trieEdgeCount D = m := rfl
    have hi11 : i < 11 := hi
    interval_cases i <;> simp only [hdr, ahoCoreHeader, List.getElem_cons_zero,
      List.getElem_cons_succ, hm_eq] <;> omega
  have evTopHdr : ∀ (env : ℕ → ℕ) (idx : ℕ) (hidx : idx < 11) (val : ℕ),
      hdr[idx]'(by exact hidx) = val →
      env regTopHb = hbTop → env regTopW = wTop →
      ∃ t_r, t_r ≤ 20 ∧
        evalExpr w enc S_work s₀.scratch text env (eTopHdr idx) = some (val, t_r) := by
    intro env idx hidx val hval eHb eW
    have hfit := encodeArray_slot_fit (W := wTop) (b := idx) (xs := hdr) hidx
    have hmul_w : idx * wTop < 2 ^ w := by
      have : idx * wTop ≤ 11 * wTop := Nat.mul_le_mul_right wTop (by omega)
      omega
    have hpos_w : hbTop + idx * wTop < 2 ^ w := by
      have : idx * wTop ≤ 11 * wTop := Nat.mul_le_mul_right wTop (by omega)
      omega
    have hev := evalExpr_readBits
      (evalExpr_eAdd (evalDenseVar eHb hhb_w)
        (evalExpr_eMul (evalDenseConst (enc := enc) (S_work := S_work) (scratch := s₀.scratch)
          (text := text) env idx (by omega)) (evalDenseVar eW hwTop_w) hmul_w) hpos_w)
      (evalDenseVar eW hwTop_w) hwTop_le_w (hasSlice_slot_le hsHdr hfit)
    have hread := hasSlice_readBits_encodeArray hsHdr (i := idx) hidx (hhdr_fit idx hidx)
    rw [hread, hval] at hev
    exact ⟨_, by decide, hev⟩
  -- Execute the 14 prelude assignments `s₀ → s1 → ... → s14`
  have hpre : ∃ s14 tPre,
      tPre ≤ 400 ∧
      (∀ (cont : RamStmt) (sEnd : RamState) (tEnd : ℕ),
        ExecStmt w enc S_work text s14 cont sEnd tEnd →
        ExecStmt w enc S_work text s₀
          (.seq (.assign regTopW (.readBits (.const 0) (.var regTopHb)))
          (.seq (.assign regTopBody (eAdd (.var regTopHb) (eMul (.const 11) (.var regTopW))))
          (.seq (.assign regTopM1 (eTopHdr 0))
          (.seq (.assign regAhoM1 (.var regTopM1))
          (.seq (.assign regAhoB (eTopHdr 1))
          (.seq (.assign regAhoWinCap (eTopHdr 2))
          (.seq (.assign regAhoCkptCap (eTopHdr 3))
          (.seq (.assign regTopHbTrans (eTopHdr 4))
          (.seq (.assign regTopHbFlag (eTopHdr 5))
          (.seq (.assign regTopHbTree (eTopHdr 6))
          (.seq (.assign regTopBaseTrans (eAdd (.var regTopBody) (eTopHdr 7)))
          (.seq (.assign regTopBaseFlag (eAdd (.var regTopBody) (eTopHdr 8)))
          (.seq (.assign regTopBaseRep (eAdd (.var regTopBody) (eTopHdr 9)))
          (.seq (.assign regTopBaseFail (eAdd (.var regTopBody) (eTopHdr 10))) cont))))))))))))))
          sEnd (tPre + tEnd)) ∧
      s14.output = [] ∧
      s14.env regAhoM1 = m + 1 ∧ s14.env regAhoLenT = T.length ∧
      s14.env regAhoB = ahoBlockB m ∧ s14.env regAhoWinCap = ahoWinCap m ∧
      s14.env regAhoCkptCap = ahoCkptCap m ∧
      s14.env regTopM1 = m + 1 ∧
      s14.env regTopHbTrans = denseHb (σ * (m + 1)) ∧
      s14.env regTopHbFlag = denseHb (m + 1) ∧
      s14.env regTopHbTree = denseHb (2 * (m + 1)) ∧
      s14.env regTopBaseTrans = bodyB ∧
      s14.env regTopBaseFlag = bodyB + (ahoTransPayload useCB D hσ_pos).length ∧
      s14.env regTopBaseRep =
        bodyB + (ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length ∧
      s14.env regTopBaseFail =
        bodyB + (ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length +
          (ahoRepPayload D).length := by
    have ev1 : evalExpr w enc S_work s₀.scratch text s₀.env
        (.readBits (.const 0) (.var regTopHb)) = some (wTop, 3) := by
      have h := evalExpr_readBits
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := s₀.scratch) (text := text)
          s₀.env 0 (Nat.two_pow_pos _))
        (evalDenseVar hHb₀ hhb_w) hhb_le_w
        (by have := hsW.le_length; rw [length_encodeNat] at this; omega)
      rwa [hasSlice_readBits_encodeNat hsW hwTop_lt] at h
    let s1 : RamState := { s₀ with env := Function.update s₀.env regTopW wTop }
    have hs1 : ExecStmt w enc S_work text s₀
        (.assign regTopW (.readBits (.const 0) (.var regTopHb))) s1 4 :=
      .assign s₀ regTopW _ wTop 3 ev1
    have hHb1 : s1.env regTopHb = hbTop := by
      simp only [s1, Function.update_of_ne (by decide : regTopHb ≠ regTopW)]; exact hHb₀
    have hW1 : s1.env regTopW = wTop := by simp [s1]
    have ev2 : evalExpr w enc S_work s1.scratch text s1.env
        (eAdd (.var regTopHb) (eMul (.const 11) (.var regTopW))) = some (bodyB, 5) :=
      evalExpr_eAdd (evalDenseVar hHb1 hhb_w)
        (evalExpr_eMul (evalDenseConst _ 11 h11_w) (evalDenseVar hW1 hwTop_w) (by omega)) hbody_w
    let s2 : RamState := { s1 with env := Function.update s1.env regTopBody bodyB }
    have hs2 : ExecStmt w enc S_work text s1
        (.assign regTopBody (eAdd (.var regTopHb) (eMul (.const 11) (.var regTopW)))) s2 6 :=
      .assign s1 regTopBody _ bodyB 5 ev2
    -- Helpers to advance one header read or base-offset header read assignment.
    have stepHdr : ∀ (s : RamState) (r idx val : ℕ) (hidx : idx < 11),
        s.scratch = s₀.scratch → s.env regTopHb = hbTop → s.env regTopW = wTop →
        hdr[idx]'hidx = val →
        ∃ t ≤ 21, ExecStmt w enc S_work text s (.assign r (eTopHdr idx))
          { s with env := Function.update s.env r val } t := by
      intro s r idx val hidx hscr eHb eW hv
      obtain ⟨tr, htr_le, htr⟩ := evTopHdr s.env idx hidx val hv eHb eW
      rw [← hscr] at htr
      exact ⟨tr + 1, by omega, .assign s r _ val tr htr⟩
    have stepBase : ∀ (s : RamState) (r idx val : ℕ) (hidx : idx < 11),
        s.scratch = s₀.scratch → s.env regTopHb = hbTop → s.env regTopW = wTop →
        s.env regTopBody = bodyB → hdr[idx]'hidx = val → bodyB + val < 2 ^ w →
        ∃ t ≤ 23, ExecStmt w enc S_work text s
          (.assign r (eAdd (.var regTopBody) (eTopHdr idx)))
          { s with env := Function.update s.env r (bodyB + val) } t := by
      intro s r idx val hidx hscr eHb eW eBody hv hlt
      obtain ⟨tr, htr_le, htr⟩ := evTopHdr s.env idx hidx val hv eHb eW
      rw [← hscr] at htr
      have hev := evalExpr_eAdd (evalDenseVar eBody hbody_w) htr hlt
      exact ⟨1 + tr + 1 + 1, by omega, .assign s r _ (bodyB + val) _ hev⟩
    let s3 : RamState := { s2 with env := Function.update s2.env regTopM1 (m + 1) }
    obtain ⟨t3, ht3_le, hs3⟩ := stepHdr s2 regTopM1 0 (m + 1) (by decide) rfl
      (by simp [s2, Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s2, Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s4 : RamState := { s3 with env := Function.update s3.env regAhoM1 (m + 1) }
    have hs4 : ExecStmt w enc S_work text s3 (.assign regAhoM1 (.var regTopM1)) s4 2 :=
      .assign s3 regAhoM1 _ (m + 1) 1 (evalDenseVar (by simp [s3]) (by
        have : m + 1 ≤ σ * (m + 1) := Nat.le_mul_of_pos_left _ hσ_pos; omega))
    let s5 : RamState := { s4 with env := Function.update s4.env regAhoB (ahoBlockB m) }
    obtain ⟨t5, ht5_le, hs5⟩ := stepHdr s4 regAhoB 1 (ahoBlockB m) (by decide) rfl
      (by simp [s4, s3, s2, Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s4, s3, s2, Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s6 : RamState := { s5 with env := Function.update s5.env regAhoWinCap (ahoWinCap m) }
    obtain ⟨t6, ht6_le, hs6⟩ := stepHdr s5 regAhoWinCap 2 (ahoWinCap m) (by decide) rfl
      (by simp [s5, s4, s3, s2, Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s5, s4, s3, s2, Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s7 : RamState := { s6 with env := Function.update s6.env regAhoCkptCap (ahoCkptCap m) }
    obtain ⟨t7, ht7_le, hs7⟩ := stepHdr s6 regAhoCkptCap 3 (ahoCkptCap m) (by decide) rfl
      (by simp [s6, s5, s4, s3, s2, Function.update_of_ne (by decide : regTopHb ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s6, s5, s4, s3, s2, Function.update_of_ne (by decide : regTopW ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s8 : RamState :=
      { s7 with env := Function.update s7.env regTopHbTrans (denseHb (σ * (m + 1))) }
    obtain ⟨t8, ht8_le, hs8⟩ := stepHdr s7 regTopHbTrans 4 (denseHb (σ * (m + 1))) (by decide) rfl
      (by simp [s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopHb ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s7, s6, s5, s4, s3, s2, Function.update_of_ne (by decide : regTopW ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s9 : RamState :=
      { s8 with env := Function.update s8.env regTopHbFlag (denseHb (m + 1)) }
    obtain ⟨t9, ht9_le, hs9⟩ := stepHdr s8 regTopHbFlag 5 (denseHb (m + 1)) (by decide) rfl
      (by simp [s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopW ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopW ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    let s10 : RamState :=
      { s9 with env := Function.update s9.env regTopHbTree (denseHb (2 * (m + 1))) }
    obtain ⟨t10, ht10_le, hs10⟩ := stepHdr s9 regTopHbTree 6 (denseHb (2 * (m + 1))) (by decide) rfl
      (by simp [s9, s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1])
      (by simp [s9, s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopW ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopW ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopW ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]) rfl
    have hHb10 : s10.env regTopHb = hbTop := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbTree),
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopHb ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoB),
        Function.update_of_ne (by decide : regTopHb ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopM1),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBody), hHb1]
    have hW10 : s10.env regTopW = wTop := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopW ≠ regTopHbTree),
        Function.update_of_ne (by decide : regTopW ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopW ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopW ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopW ≠ regAhoB),
        Function.update_of_ne (by decide : regTopW ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopM1),
        Function.update_of_ne (by decide : regTopW ≠ regTopBody), hW1]
    have hBody10 : s10.env regTopBody = bodyB := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2,
        Function.update_of_ne (by decide : regTopBody ≠ regTopHbTree),
        Function.update_of_ne (by decide : regTopBody ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopBody ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopBody ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopBody ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopBody ≠ regAhoB),
        Function.update_of_ne (by decide : regTopBody ≠ regAhoM1),
        Function.update_of_ne (by decide : regTopBody ≠ regTopM1)]
    have hlen_enc : enc.length = hbTop + 11 * wTop + ahoCorePayLen useCB D hσ_pos ht :=
      length_encodeAhoCore useCB D hσ_pos ht
    have hpay_def : ahoCorePayLen useCB D hσ_pos ht =
        (ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length +
          (ahoRepPayload D).length + (ahoFailPayload D ht).length := rfl
    let s11 : RamState := { s10 with env := Function.update s10.env regTopBaseTrans (bodyB + 0) }
    obtain ⟨t11, ht11_le, hs11⟩ := stepBase s10 regTopBaseTrans 7 0 (by decide) rfl
      hHb10 hW10 hBody10 rfl (by omega)
    let s12 : RamState :=
      { s11 with env := Function.update s11.env regTopBaseFlag
                    (bodyB + (ahoTransPayload useCB D hσ_pos).length) }
    obtain ⟨t12, ht12_le, hs12⟩ := stepBase s11 regTopBaseFlag 8
      (ahoTransPayload useCB D hσ_pos).length (by decide) rfl
      (by simp [s11, Function.update_of_ne (by decide : regTopHb ≠ regTopBaseTrans), hHb10])
      (by simp [s11, Function.update_of_ne (by decide : regTopW ≠ regTopBaseTrans), hW10])
      (by simp [s11, Function.update_of_ne (by decide : regTopBody ≠ regTopBaseTrans), hBody10])
      rfl (by omega)
    let s13 : RamState :=
      { s12 with env := Function.update s12.env regTopBaseRep
                    (bodyB + ((ahoTransPayload useCB D hσ_pos).length +
                      (ahoFlagPayload D).length)) }
    obtain ⟨t13, ht13_le, hs13⟩ := stepBase s12 regTopBaseRep 9
      ((ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length) (by decide) rfl
      (by simp [s12, s11, Function.update_of_ne (by decide : regTopHb ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBaseTrans), hHb10])
      (by simp [s12, s11, Function.update_of_ne (by decide : regTopW ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopW ≠ regTopBaseTrans), hW10])
      (by simp [s12, s11, Function.update_of_ne (by decide : regTopBody ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopBody ≠ regTopBaseTrans), hBody10])
      rfl (by omega)
    let s14 : RamState :=
      { s13 with env := Function.update s13.env regTopBaseFail
                    (bodyB + ((ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length +
                      (ahoRepPayload D).length)) }
    obtain ⟨t14, ht14_le, hs14⟩ := stepBase s13 regTopBaseFail 10
      ((ahoTransPayload useCB D hσ_pos).length + (ahoFlagPayload D).length +
        (ahoRepPayload D).length) (by decide) rfl
      (by simp [s13, s12, s11, Function.update_of_ne (by decide : regTopHb ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopHb ≠ regTopBaseTrans), hHb10])
      (by simp [s13, s12, s11, Function.update_of_ne (by decide : regTopW ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopW ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopW ≠ regTopBaseTrans), hW10])
      (by simp [s13, s12, s11, Function.update_of_ne (by decide : regTopBody ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopBody ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopBody ≠ regTopBaseTrans), hBody10])
      rfl (by omega)
    refine ⟨s14, 4 + (6 + (t3 + (2 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 +
        (t11 + (t12 + (t13 + t14)))))))))))), by omega,
      fun cont sEnd tEnd hcont => by
        have hseq := ExecStmt.seq hs1 (.seq hs2 (.seq hs3 (.seq hs4 (.seq hs5 (.seq hs6
          (.seq hs7 (.seq hs8 (.seq hs9 (.seq hs10 (.seq hs11 (.seq hs12
            (.seq hs13 (.seq hs14 hcont)))))))))))))
        have hsum : 4 + (6 + (t3 + (2 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 +
            (t11 + (t12 + (t13 + (t14 + tEnd))))))))))))) =
          (4 + (6 + (t3 + (2 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 +
            (t11 + (t12 + (t13 + t14))))))))))))) + tEnd := by omega
        exact hsum ▸ hseq,
      hout₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopHbTree),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regAhoM1 ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regAhoM1 ≠ regAhoB)]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopHbTree),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoB),
        Function.update_of_ne (by decide : regAhoLenT ≠ regAhoM1),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopM1),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopBody),
        Function.update_of_ne (by decide : regAhoLenT ≠ regTopW), hLen₀]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
        Function.update_of_ne (by decide : regAhoB ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regAhoB ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regAhoB ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regAhoB ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regAhoB ≠ regTopHbTree),
        Function.update_of_ne (by decide : regAhoB ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regAhoB ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regAhoB ≠ regAhoWinCap)]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6,
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopHbTree),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regAhoWinCap ≠ regAhoCkptCap)]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7,
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopHbTree),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regAhoCkptCap ≠ regTopHbTrans)]
    · simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3,
        Function.update_of_ne (by decide : regTopM1 ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopHbTree),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopHbFlag),
        Function.update_of_ne (by decide : regTopM1 ≠ regTopHbTrans),
        Function.update_of_ne (by decide : regTopM1 ≠ regAhoCkptCap),
        Function.update_of_ne (by decide : regTopM1 ≠ regAhoWinCap),
        Function.update_of_ne (by decide : regTopM1 ≠ regAhoB),
        Function.update_of_ne (by decide : regTopM1 ≠ regAhoM1)]
    · simp [s14, s13, s12, s11, s10, s9, s8,
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopHbTree),
        Function.update_of_ne (by decide : regTopHbTrans ≠ regTopHbFlag)]
    · simp [s14, s13, s12, s11, s10, s9,
        Function.update_of_ne (by decide : regTopHbFlag ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopHbFlag ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopHbFlag ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopHbFlag ≠ regTopBaseTrans),
        Function.update_of_ne (by decide : regTopHbFlag ≠ regTopHbTree)]
    · simp [s14, s13, s12, s11, s10,
        Function.update_of_ne (by decide : regTopHbTree ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopHbTree ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopHbTree ≠ regTopBaseFlag),
        Function.update_of_ne (by decide : regTopHbTree ≠ regTopBaseTrans)]
    · simp [s14, s13, s12, s11,
        Function.update_of_ne (by decide : regTopBaseTrans ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopBaseTrans ≠ regTopBaseRep),
        Function.update_of_ne (by decide : regTopBaseTrans ≠ regTopBaseFlag)]
    · simp [s14, s13, s12,
        Function.update_of_ne (by decide : regTopBaseFlag ≠ regTopBaseFail),
        Function.update_of_ne (by decide : regTopBaseFlag ≠ regTopBaseRep)]
    · simp [s14, s13, Function.update_of_ne (by decide : regTopBaseRep ≠ regTopBaseFail),
        Nat.add_assoc]
    · simp [s14, Nat.add_assoc]
  obtain ⟨s14, tPre, htPre_le, hsPre_exec, hout14, hM1_14, hLen14, hB14, hWin14, hCk14,
    hTopM1, hHbTr, hHbFl, hHbTe, hBTr, hBFl, hBRep, hBFail⟩ := hpre
  have hSpec := exec_ahoCore_oracle useCB hσ D T hm1 ht hcb_σ hw
    (show enc.length + 16 < 2 ^ w by omega)
    hTopM1 hHbTr hHbFl hHbTe hBTr hBFl hBRep hBFail
  obtain ⟨s', tRun, hsRun, hv', hout', htRun_le⟩ :=
    lemma_kdense_aho_explicit D T ht (ahoTDenseSet_spec D ht).1 hSpec
      (by omega) hσm_w (fun _ _ => rfl) hM1_14 hLen14 hB14 hWin14 hCk14 hout14
  have hsFull : ExecStmt w enc S_work text s₀ (ahoCoreStmt useCB) s' (tPre + tRun) :=
    hsPre_exec (kdenseAhoStmt (ahoCoreOracle useCB)) s' tRun hsRun
  have hsteps_le : tPre + tRun ≤
      ahoCoreStepConst useCB * (t * T.length + (occurrences D T).length + 1) := by
    unfold ahoCoreStepConst
    have h1 : 1 ≤ t * T.length + (occurrences D T).length + 1 := Nat.succ_pos _
    have h2 : 500 ≤ 500 * (t * T.length + (occurrences D T).length + 1) :=
      Nat.le_mul_of_pos_right 500 h1
    rw [Nat.add_mul]; omega
  exact ⟨s', tPre + tRun, hsFull, hv', hout' ▸ occurrencesAsNums_decode D T, hsteps_le⟩

end Papers.arxiv_1811_01248
