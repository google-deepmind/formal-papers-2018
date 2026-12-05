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

public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseLarge
public import Papers.arxiv_1811_01248.SuccinctBitVectorMphfQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Popcount Sparse Regime: Serialization and `O(1)` Word-RAM Queries (Lemma 2)

This module serializes `SparseLargeData` with a 41-word header, defines the fixed closed Word-RAM
expressions `sparseLargeSelectExpr` and `sparseLargePartialRankExpr` (using register range
`110..135`, disjoint from Dense `0..60` and MPHF `70..105`), and proves the large-popcount sparse
branch theorem `exists_sparseLarge_encoding` of Lemma 2 (`lemma:rrr`, `main.tex:171-174`).

## Main definitions

* `Papers.arxiv_1811_01248.sparseLargeSelectExpr`: fixed `RamExpr` answering `select` in
  universal constant Word-RAM steps in the large-`m` sparse regime.
* `Papers.arxiv_1811_01248.sparseLargePartialRankExpr`: fixed `RamExpr` answering `partialRank`
  in universal constant Word-RAM steps in the large-`m` sparse regime.

## Main results

* `Papers.arxiv_1811_01248.exists_sparseLarge_encoding`: existence of a serialized bitvector
  encoding occupying `log₂ C(n, m) + O(m (log₂ L)² / √L) + O(log log n) + O(1)` bits with exact
  `O(1)` Word-RAM `select` and `partialRank`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Registers (`110..135`) and fixed Word-RAM query expressions -/

/-- Outer base register (`110`). -/
@[expose] def regSLBase : ℕ := 110
/-- Outer argument register (`111`). -/
@[expose] def regSLArg : ℕ := 111
/-- Outer header width register (`112`). -/
@[expose] def regSLBhdr : ℕ := 112
/-- Outer header base register (`113`). -/
@[expose] def regSLHdr : ℕ := 113
/-- Low-bit width register (`114`). -/
@[expose] def regSLQ : ℕ := 114
/-- Big-bucket threshold register (`115`). -/
@[expose] def regSLL2 : ℕ := 115
/-- Directory width register (`116`). -/
@[expose] def regSLBdir : ℕ := 116
/-- 0-based 1-index register (`117`). -/
@[expose] def regSLI : ℕ := 117
/-- 1-based bucket rank register (`118`). -/
@[expose] def regSLR1 : ℕ := 118
/-- Bucket start register (`119`). -/
@[expose] def regSLSt : ℕ := 119
/-- Bucket end register (`120`). -/
@[expose] def regSLEn : ℕ := 120
/-- Bucket size register (`121`). -/
@[expose] def regSLCr : ℕ := 121
/-- Big-bucket rank register (`122`). -/
@[expose] def regSLRkBig : ℕ := 122
/-- Big-bucket index register (`123`). -/
@[expose] def regSLU : ℕ := 123
/-- Within-bucket offset register (`124`). -/
@[expose] def regSLDelta : ℕ := 124
/-- Big-bucket prefix count register (`125`). -/
@[expose] def regSLPref : ℕ := 125
/-- Big-bucket saved-bits register (`126`). -/
@[expose] def regSLSaved : ℕ := 126
/-- Big-bucket unary offset register (`127`). -/
@[expose] def regSLUOff : ℕ := 127
/-- Big-bucket split-width register (`128`). -/
@[expose] def regSLJu : ℕ := 128
/-- Big-bucket top-bits register (`129`). -/
@[expose] def regSLTop : ℕ := 129
/-- Big-bucket bottom-bits register (`130`). -/
@[expose] def regSLBot : ℕ := 130
/-- High bucket index register (`131`). -/
@[expose] def regSLH : ℕ := 131
/-- Low residue register (`132`). -/
@[expose] def regSLLow : ℕ := 132
/-- MPHF table index register (`133`). -/
@[expose] def regSLT : ℕ := 133
/-- MPHF key register (`134`). -/
@[expose] def regSLZ : ℕ := 134
/-- Candidate offset register (`135`). -/
@[expose] def regSLCandDelta : ℕ := 135

/-- Read header word `hdr[idx]` from the 41-word outer sparse-large header. -/
@[expose] def eSLHdr (idx : ℕ) : RamExpr :=
  eReadArr (.var regSLHdr) (.const idx) (.var regSLBhdr)

/-- Compute absolute bit offset `base + hdr[idx]` for serialized component `idx`. -/
@[expose] def eSLBase (idx : ℕ) : RamExpr :=
  eAdd (.var regSLBase) (eSLHdr idx)

/-- Sub-expression recovering the `q`-bit low part `selPos f (i + 1) % 2^q` given `regSLI = i`,
`regSLR1 = r1`, `regSLSt = st`, and `regSLCr = cr`. -/
@[expose] def sparseLargeRecoverLowExpr : RamExpr :=
  RamExpr.letIn regSLRkBig
    (callDense denseRankExpr (eSLBase 19) (eSLHdr 11) (eSub (.var regSLR1) (.const 1)))
    (.ite (.lt (.var regSLCr) (.var regSLL2))
      (RamExpr.letIn regSLPref
        (eReadArr (eSLBase 23) (.var regSLRkBig) (.var regSLBdir))
        (.readBits (eAdd (eSLBase 21) (eMul (eSub (.var regSLI) (.var regSLPref)) (.var regSLQ)))
          (.var regSLQ)))
      (RamExpr.letIn regSLU (eSub (.var regSLRkBig) (.const 1))
        (RamExpr.letIn regSLDelta (eSub (.var regSLI) (.var regSLSt))
          (RamExpr.letIn regSLPref (eReadArr (eSLBase 23) (.var regSLU) (.var regSLBdir))
            (RamExpr.letIn regSLSaved (eReadArr (eSLBase 24) (.var regSLU) (.var regSLBdir))
              (RamExpr.letIn regSLUOff (eReadArr (eSLBase 25) (.var regSLU) (.var regSLBdir))
                (RamExpr.letIn regSLJu (eReadArr (eSLBase 26) (.var regSLU) (.var regSLBdir))
                  (RamExpr.letIn regSLTop
                    (eSub
                      (callDense denseSelectExpr (eSLBase 20) (eSLHdr 12)
                        (eAdd (eAdd (.var regSLPref) (.var regSLDelta)) (.const 1)))
                      (eAdd (.var regSLUOff) (.var regSLDelta)))
                    (RamExpr.letIn regSLBot
                      (.readBits
                        (eAdd (eSLBase 22)
                          (eAdd (eSub (eMul (.var regSLPref) (.var regSLQ)) (.var regSLSaved))
                            (eMul (.var regSLDelta) (eSub (.var regSLQ) (.var regSLJu)))))
                        (eSub (.var regSLQ) (.var regSLJu)))
                      (eAdd (eShl (.var regSLTop) (eSub (.var regSLQ) (.var regSLJu)))
                        (.var regSLBot)))))))))))

/-- Sub-expression binding MPHF registers `70..93` from the sparse-large header and invoking
`mphfLookupExpr` with key `regSLZ` and table index `regSLT`. -/
@[expose] def callMphfFromSL : RamExpr :=
  RamExpr.letIn regMphfZ (.var regSLZ)
  (RamExpr.letIn regMphfT (.var regSLT)
  (RamExpr.letIn regMphfP2 (eSLHdr 5)
  (RamExpr.letIn regMphfSeedW (eSLHdr 6)
  (RamExpr.letIn regMphfBp2 (eSLHdr 7)
  (RamExpr.letIn regMphfBdir (.var regSLBdir)
  (RamExpr.letIn regMphfOffBase (eSLBase 27)
  (RamExpr.letIn regMphfOffHb (eSLHdr 13)
  (RamExpr.letIn regMphfOccBase (eSLBase 28)
  (RamExpr.letIn regMphfOccHb (eSLHdr 14)
  (RamExpr.letIn regMphfHpBase (eSLBase 29)
  (RamExpr.letIn regMphfHpHb (eSLHdr 15)
  (RamExpr.letIn regMphfIhBase (eSLBase 30)
  (RamExpr.letIn regMphfIhHb (eSLHdr 16)
  (RamExpr.letIn regMphfSsBase (eSLBase 31)
  (RamExpr.letIn regMphfHsBase (eSLBase 32)
  (RamExpr.letIn regMphfDeltaBase (eSLBase 33)
  (RamExpr.letIn regMphfDirSize (eSLBase 34)
  (RamExpr.letIn regMphfDirMult (eSLBase 35)
  (RamExpr.letIn regMphfDirOffOne (eSLBase 36)
  (RamExpr.letIn regMphfDirOccRk (eSLBase 37)
  (RamExpr.letIn regMphfDirBkt (eSLBase 38)
  (RamExpr.letIn regMphfDirDOff (eSLBase 39)
  (RamExpr.letIn regMphfDirDW (eSLBase 40)
    mphfLookupExpr)))))))))))))))))))))))

/-- Preamble binding `regSLBase`, `regSLArg`, `regSLBhdr`, `regSLHdr`, `regSLQ`, `regSLL2`, and
`regSLBdir` from the standard Dense calling convention (`regDenseBase`, `regDenseHb`,
`regDenseArg`). -/
@[expose] def withSLHeader (body : RamExpr) : RamExpr :=
  RamExpr.letIn regSLBase (.var regDenseBase)
  (RamExpr.letIn regSLArg (.var regDenseArg)
  (RamExpr.letIn regSLBhdr (.readBits (.var regDenseBase) (.var regDenseHb))
  (RamExpr.letIn regSLHdr (eAdd (.var regDenseBase) (.var regDenseHb))
  (RamExpr.letIn regSLQ (eSLHdr 0)
  (RamExpr.letIn regSLL2 (eSLHdr 1)
  (RamExpr.letIn regSLBdir (eSLHdr 8) body))))))

/-- Fixed Word-RAM expression computing `selPos f k` (`1 ≤ k ≤ popcount f`) on the large-`m`
sparse encoding (`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = k`). -/
def sparseLargeSelectExpr : RamExpr :=
  withSLHeader
    (RamExpr.letIn regSLI (eSub (.var regSLArg) (.const 1))
      (RamExpr.letIn regSLR1 (callDense denseRankExpr (eSLBase 18) (eSLHdr 10) (.var regSLI))
        (RamExpr.letIn regSLSt (callDense denseSelectExpr (eSLBase 18) (eSLHdr 10) (.var regSLR1))
          (RamExpr.letIn regSLEn
            (callDense denseSelectExpr (eSLBase 18) (eSLHdr 10) (eAdd (.var regSLR1) (.const 1)))
            (RamExpr.letIn regSLCr (eSub (.var regSLEn) (.var regSLSt))
              (eAdd
                (eShl (callDense denseSelectExpr (eSLBase 17) (eSLHdr 9) (.var regSLR1))
                  (.var regSLQ))
                sparseLargeRecoverLowExpr))))))

/-- Fixed Word-RAM expression computing `partialRankVal f ⟨pos, hpos⟩` (`pos < n`) on the
large-`m` sparse encoding (`regDenseBase = base`, `regDenseHb = denseHb n`, `regDenseArg = pos`). -/
@[expose] def sparseLargePartialRankExpr : RamExpr :=
  withSLHeader
    (RamExpr.letIn regSLH (eShr (.var regSLArg) (.var regSLQ))
      (RamExpr.letIn regSLLow (eSub (.var regSLArg) (eShl (.var regSLH) (.var regSLQ)))
        (RamExpr.letIn regSLR1
          (callDense densePartialRankExpr (eSLBase 17) (eSLHdr 9) (.var regSLH))
          (.ite (.eq (.var regSLR1) (.const 0)) (.const 0)
            (RamExpr.letIn regSLSt
              (callDense denseSelectExpr (eSLBase 18) (eSLHdr 10) (.var regSLR1))
              (RamExpr.letIn regSLEn
                (callDense denseSelectExpr (eSLBase 18) (eSLHdr 10)
                  (eAdd (.var regSLR1) (.const 1)))
                (RamExpr.letIn regSLCr (eSub (.var regSLEn) (.var regSLSt))
                  (RamExpr.letIn regSLCandDelta
                    (.ite (.eq (.var regSLCr) (.const 1)) (.const 0)
                      (RamExpr.letIn regSLZ
                        (eMod (eMod (eMul (eSLHdr 3) (eMod (.var regSLArg) (eSLHdr 2)))
                          (eSLHdr 2)) (eSLHdr 4))
                        (RamExpr.letIn regSLT
                          (.ite (.lt (.var regSLCr) (.var regSLL2)) (.const 0)
                            (callDense denseRankExpr (eSLBase 19) (eSLHdr 11)
                              (eSub (.var regSLR1) (.const 1))))
                          callMphfFromSL)))
                    (.ite (.lt (.var regSLCandDelta) (.var regSLCr))
                      (RamExpr.letIn regSLI (eAdd (.var regSLSt) (.var regSLCandDelta))
                        (.ite (.eq sparseLargeRecoverLowExpr (.var regSLLow))
                          (eAdd (.var regSLI) (.const 1)) (.const 0)))
                      (.const 0))))))))))

/-! ## Layout, environment, and helper evaluation lemmas -/

/-- Slice layout of a serialized `SparseLargeData` inside bit-arena `enc` starting at `base`. -/
structure SparseLargeLayout {n : ℕ} (enc : List Bool) (f : Fin n → Bool)
    (D : SparseLargeData n (popcount f)) (base B_hdr : ℕ) where
  /-- 41-entry fixed-width metadata header array for the large-popcount sparse structure. -/
  hdr : List ℕ
  hhdr_len : hdr.length = 41
  hBhdr_lt : B_hdr < 2 ^ denseHb n
  hBhdr_slice : HasSlice enc base (encodeNat (denseHb n) B_hdr)
  hhdr_slice : HasSlice enc (base + denseHb n) (encodeArray B_hdr hdr)
  hhdr_lt : ∀ x ∈ hdr, x < 2 ^ B_hdr
  h0 : hdr[0]'(by omega) = D.q
  h1 : hdr[1]'(by omega) = D.L ^ 2
  h2 : hdr[2]'(by omega) = D.p
  h3 : hdr[3]'(by omega) = D.a₀
  h4 : hdr[4]'(by omega) = (popcount f) ^ 2 + 1
  h5 : hdr[5]'(by omega) = D.p₂
  h6 : hdr[6]'(by omega) = mphfSeedW D.L
  h7 : hdr[7]'(by omega) = 2 * D.L + 4
  h8 : hdr[8]'(by omega) = 2 * D.L + 5
  h9 : hdr[9]'(by omega) = denseHb D.M
  h10 : hdr[10]'(by omega) = denseHb (popcount f + 1)
  h11 : hdr[11]'(by omega) = denseHb (max 1 D.isBig.length)
  h12 : hdr[12]'(by omega) = denseHb (max 1 D.uBig.length)
  h13 : hdr[13]'(by omega) = denseHb (max 1 (mkMultiMphfData D.tables).offBits.length)
  h14 : hdr[14]'(by omega) = denseHb (max 1 (mkMultiMphfData D.tables).occBits.length)
  h15 : hdr[15]'(by omega) = denseHb (max 1 (mkMultiMphfData D.tables).hasPair.length)
  h16 : hdr[16]'(by omega) = denseHb (max 1 (mkMultiMphfData D.tables).isHeavy.length)
  hH : HasSlice enc (base + hdr[17]'(by omega)) (encodeDense (popcount f) D.H)
  hcExt : HasSlice enc (base + hdr[18]'(by omega))
    (encodeDense (popcount f + 1) (listToFinBoolNE D.cExt))
  hisBig : HasSlice enc (base + hdr[19]'(by omega))
    (encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig))
  huBig : HasSlice enc (base + hdr[20]'(by omega))
    (encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig))
  hnonBigLow : HasSlice enc (base + hdr[21]'(by omega)) D.nonBigLow
  hbigLow : HasSlice enc (base + hdr[22]'(by omega)) D.bigLow
  hbigPref : HasSlice enc (base + hdr[23]'(by omega))
    (encodeArray (2 * D.L + 5) D.bigPrefCount)
  hbigSaved : HasSlice enc (base + hdr[24]'(by omega))
    (encodeArray (2 * D.L + 5) D.bigSaved)
  hbigUOff : HasSlice enc (base + hdr[25]'(by omega))
    (encodeArray (2 * D.L + 5) D.bigUOff)
  hbigJ : HasSlice enc (base + hdr[26]'(by omega))
    (encodeArray (2 * D.L + 5) D.bigJ)
  /-- Nested bit-arena layout for the concatenated multi-table MPHF directory. -/
  hmphf : MultiMphfLayout enc (mkMultiMphfData D.tables) D.L (2 * D.L + 4) (2 * D.L + 5)
  hMoff : hmphf.offOff = base + hdr[27]'(by omega)
  hMocc : hmphf.offOcc = base + hdr[28]'(by omega)
  hMhp : hmphf.offHp = base + hdr[29]'(by omega)
  hMih : hmphf.offIh = base + hdr[30]'(by omega)
  hMss : hmphf.offSs = base + hdr[31]'(by omega)
  hMhs : hmphf.offHs = base + hdr[32]'(by omega)
  hMdelta : hmphf.offDelta = base + hdr[33]'(by omega)
  hMdirSize : hmphf.offDirSize = base + hdr[34]'(by omega)
  hMdirMult : hmphf.offDirMult = base + hdr[35]'(by omega)
  hMdirOffOne : hmphf.offDirOffOne = base + hdr[36]'(by omega)
  hMdirOccRk : hmphf.offDirOccRk = base + hdr[37]'(by omega)
  hMdirBkt : hmphf.offDirBkt = base + hdr[38]'(by omega)
  hMdirDOff : hmphf.offDirDOff = base + hdr[39]'(by omega)
  hMdirDW : hmphf.offDirDW = base + hdr[40]'(by omega)
  hOffs_le : ∀ idx (hi : idx < 41), 17 ≤ idx → base + hdr[idx]'(by omega) ≤ enc.length

/-- Register invariant for the outer sparse-large header registers (`110, 112..116`). -/
structure SparseLargeEnv {n : ℕ} (enc : List Bool) (f : Fin n → Bool)
    (D : SparseLargeData n (popcount f)) (base B_hdr : ℕ)
    (lay : SparseLargeLayout enc f D base B_hdr) (env : ℕ → ℕ) : Prop where
  eBase : env regSLBase = base
  eBhdr : env regSLBhdr = B_hdr
  eHdr : env regSLHdr = base + denseHb n
  eQ : env regSLQ = D.q
  eL2 : env regSLL2 = D.L ^ 2
  eBdir : env regSLBdir = 2 * D.L + 5

/-- Updating any register outside `{110, 112..116}` preserves `SparseLargeEnv`. -/
theorem SparseLargeEnv.update_outside {n : ℕ} {enc : List Bool} {f : Fin n → Bool}
    {D : SparseLargeData n (popcount f)} {base B_hdr : ℕ}
    {lay : SparseLargeLayout enc f D base B_hdr} {env : ℕ → ℕ}
    (h : SparseLargeEnv enc f D base B_hdr lay env) (v val : ℕ)
    (hv : v < 110 ∨ v = 111 ∨ 117 ≤ v) :
    SparseLargeEnv enc f D base B_hdr lay (Function.update env v val) := by
  have hne : ∀ r, (r = 110 ∨ (112 ≤ r ∧ r ≤ 116)) → r ≠ v := fun r hr => by omega
  exact
    { eBase := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eBase
      eBhdr := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eBhdr
      eHdr := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eHdr
      eQ := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eQ
      eL2 := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eL2
      eBdir := by rw [Function.update_of_ne (hne _ (by decide))]; exact h.eBdir }

/-- Updating `regDenseBase` preserves `SparseLargeEnv` for any value `val`. -/
theorem SparseLargeEnv.update_denseBase {n : ℕ} {enc : List Bool} {f : Fin n → Bool}
    {D : SparseLargeData n (popcount f)} {base B_hdr : ℕ}
    {lay : SparseLargeLayout enc f D base B_hdr} {env : ℕ → ℕ}
    (h : SparseLargeEnv enc f D base B_hdr lay env) {val : ℕ} :
    SparseLargeEnv enc f D base B_hdr lay (Function.update env regDenseBase val) :=
  h.update_outside regDenseBase val (Or.inl (by decide))

/-- Generalized Dense sub-expression call lemma. -/
theorem evalDenseCallGen {w S_work N : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {fn eBase eHb eArg : RamExpr} {base arg res : ℕ}
    (h1 : ∃ t1, evalExpr w enc S_work scratch text env eBase = some (base, t1))
    (h2 : ∃ t2, evalExpr w enc S_work scratch text
      (Function.update env regDenseBase base) eHb = some (denseHb N, t2))
    (h3 : ∃ t3, evalExpr w enc S_work scratch text
      (Function.update (Function.update env regDenseBase base) regDenseHb (denseHb N)) eArg =
      some (arg, t3))
    (hFn : ∀ env' : ℕ → ℕ,
      env' regDenseBase = base → env' regDenseHb = denseHb N → env' regDenseArg = arg →
      ∃ t ≤ fn.stepBound, evalExpr w enc S_work scratch text env' fn = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (callDense fn eBase eHb eArg) = some (res, t) := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  obtain ⟨t3, ht3⟩ := h3
  set env3 := Function.update (Function.update (Function.update env regDenseBase base)
    regDenseHb (denseHb N)) regDenseArg arg
  obtain ⟨t4, _, ht4⟩ := hFn env3
    (by dsimp only [env3]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_self])
    (by dsimp only [env3]; rw [Function.update_of_ne (by decide), Function.update_self])
    (by dsimp only [env3]; rw [Function.update_self])
  exact evalExpr_callDense ht1 ht2 ht3 ht4

/-- Evaluation of outer sparse-large header word read `eSLHdr idx`. -/
theorem evalSLHdr {n w S_work base B_hdr : ℕ} {enc : List Bool} {f : Fin n → Bool}
    {D : SparseLargeData n (popcount f)} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {lay : SparseLargeLayout enc f D base B_hdr} (hEnv : SparseLargeEnv enc f D base B_hdr lay env)
    (idx : ℕ) (hidx : idx < 41) (hidx_w : idx < 2 ^ w) (hBhdr_w : B_hdr ≤ w)
    (henc : enc.length + 16 < 2 ^ w) :
    ∃ t, evalExpr w enc S_work scratch text env (eSLHdr idx) =
      some (lay.hdr[idx]'(by rw [lay.hhdr_len]; exact hidx), t) := by
  have hhdr_w : base + denseHb n < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hhdr_slice.le_length (by omega))
  have hBhdr_lt_w : B_hdr < 2 ^ w := lt_of_le_of_lt hBhdr_w Nat.lt_two_pow_self
  have hidx_len : idx < lay.hdr.length := by rw [lay.hhdr_len]; exact hidx
  exact evalReadArrSlice
    (evalDenseVar hEnv.eHdr hhdr_w)
    (evalDenseConst env idx hidx_w)
    (evalDenseVar hEnv.eBhdr hBhdr_lt_w)
    lay.hhdr_slice hidx_len (lay.hhdr_lt _ (List.getElem_mem hidx_len)) hBhdr_w henc

/-- Evaluation of outer sparse-large component offset `eSLBase idx`. -/
theorem evalSLBase {n w S_work base B_hdr : ℕ} {enc : List Bool} {f : Fin n → Bool}
    {D : SparseLargeData n (popcount f)} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    {lay : SparseLargeLayout enc f D base B_hdr} (hEnv : SparseLargeEnv enc f D base B_hdr lay env)
    (idx : ℕ) (hidx : idx < 41) (hidx17 : 17 ≤ idx) (hidx_w : idx < 2 ^ w) (hBhdr_w : B_hdr ≤ w)
    (henc : enc.length + 16 < 2 ^ w) :
    ∃ t, evalExpr w enc S_work scratch text env (eSLBase idx) =
      some (base + lay.hdr[idx]'(by rw [lay.hhdr_len]; exact hidx), t) := by
  have hbase_w : base < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hBhdr_slice.le_length (by omega))
  obtain ⟨_, evH⟩ := evalSLHdr hEnv idx hidx hidx_w hBhdr_w henc
  have hsum_w : base + lay.hdr[idx]'(by rw [lay.hhdr_len]; exact hidx) < 2 ^ w :=
    lt_of_le_of_lt (lay.hOffs_le idx hidx hidx17) (by omega)
  exact ⟨_, evalExpr_eAdd (evalDenseVar hEnv.eBase hbase_w) evH hsum_w⟩

/-- Position between consecutive selected ones has constant `rank1`. -/
theorem rank1_eq_of_selPos_le_lt {N : ℕ} (g : Fin N → Bool) {r1 i : ℕ}
    (hr1 : 1 ≤ r1) (hr1_lt : r1 + 1 ≤ popcount g) (hge : selPos g r1 ≤ i)
    (hlt : i < selPos g (r1 + 1)) :
    rank1 g i = r1 := by
  have hs1 := (select1_eq_some_iff g r1
    ⟨selPos g r1, selPos_lt g hr1 (by omega)⟩).mp (select1_eq_some_selPos g hr1 (by omega))
  have hlo : r1 ≤ rank1 g i := hs1.2 ▸ rank1_mono g hge
  by_contra hne
  have hge2 : r1 + 1 ≤ rank1 g i := by omega
  have hs2 := (select1_eq_some_iff g (r1 + 1)
    ⟨selPos g (r1 + 1), selPos_lt g (by omega) hr1_lt⟩).mp
    (select1_eq_some_selPos g (by omega) hr1_lt)
  have hi_lt_N : i < N := lt_trans hlt (selPos_lt g (by omega) hr1_lt)
  -- `rank1 g (selPos g (r1 + 1)) = r1 + 1` and `g (selPos g (r1 + 1)) = true`, so `rank1 g i ≤ r1`
  have hlt_rk : rank1 g i < rank1 g (selPos g (r1 + 1)) := by
    rw [rank1_eq_card_filter, rank1_eq_card_filter]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hlt.le, hx.2⟩
    · have hmem : (⟨selPos g (r1 + 1), selPos_lt g (by omega) hr1_lt⟩ : Fin N) ∈
          Finset.univ.filter (fun x : Fin N => x.1 ≤ selPos g (r1 + 1) ∧ g x = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_rfl, hs2.1⟩
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
  rw [hs2.2] at hlt_rk; omega

/-- Derive Dense word-size precondition from the global sparse-large bound. -/
theorem hw_dense_of_le {N n w : ℕ} (hN : N ≤ n) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w) :
    64 * (N + 16) ^ 4 ≤ 2 ^ w := by
  have h1 : 64 * (N + 16) ^ 4 ≤ 64 * (n + 16) ^ 4 :=
    Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 4)
  have h2 : (n + 16) ^ 4 ≤ (n + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 64 * (n + 16) ^ 4 ≤ 2 ^ 44 * (n + 16) ^ 6 :=
    Nat.mul_le_mul (by norm_num) h2
  exact (h1.trans h3).trans hw

/-- Readiness bundle for auxiliary Dense bitvectors of length `≤ n`. -/
theorem dense_small_ready {N n w : ℕ} (g : Fin N → Bool) (hN : N ≤ n)
    (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w) :
    popcount g ≤ N ∧ N ≤ N * (Nat.log 2 N + 2) ^ 18 ∧ 64 * (N + 16) ^ 4 ≤ 2 ^ w := by
  refine ⟨?_, Nat.le_mul_of_pos_right N (by positivity), hw_dense_of_le hN hw⟩
  rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-! ## Evaluation of `sparseLargeRecoverLowExpr` -/

/-- Exact `O(1)` Word-RAM evaluation of `sparseLargeRecoverLowExpr`. -/
theorem evalExpr_sparseLargeRecoverLowExpr {n w S_work base B_hdr i r1 st cr : ℕ}
    {enc : List Bool} {f : Fin n → Bool} {D : SparseLargeData n (popcount f)}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    (hV : SparseLargeValid f D) (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n)
    (hBhdr_w : B_hdr ≤ w) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : SparseLargeLayout enc f D base B_hdr)
    (hEnv : SparseLargeEnv enc f D base B_hdr lay env)
    (hi : i < popcount f)
    (hr1_eq : r1 = rank1 (listToFinBoolNE D.cExt) i)
    (hst_eq : st = selPos (listToFinBoolNE D.cExt) r1)
    (hcr_eq : cr = selPos (listToFinBoolNE D.cExt) (r1 + 1) - st)
    (eI : env regSLI = i) (eR1 : env regSLR1 = r1)
    (eSt : env regSLSt = st) (eCr : env regSLCr = cr) :
    ∃ t, evalExpr w enc S_work scratch text env sparseLargeRecoverLowExpr =
      some (selPos f (i + 1) % 2 ^ D.q, t) := by
  let m := popcount f
  have hL : 2 ^ 26 ≤ D.L := by have h := hV.hL_large; rwa [denseThresholdL_eq] at h
  have hm_lt_n : m < n := by
    have h1 : 1 ≤ (Nat.log 2 m + 2) ^ 18 := Nat.one_le_pow 18 _ (by omega)
    have h2 : m ≤ m * (Nat.log 2 m + 2) ^ 18 := Nat.le_mul_of_pos_right m h1
    exact lt_of_le_of_lt h2 hn_gt
  have h16m_lt_n : 16 * m < n := by
    have h1 : 16 ≤ (Nat.log 2 m + 2) ^ 18 := by
      have : 2 ≤ Nat.log 2 m + 2 := by omega
      exact le_trans (by norm_num : 16 ≤ 2 ^ 18) (Nat.pow_le_pow_left this 18)
    have h2 : m * 16 ≤ m * (Nat.log 2 m + 2) ^ 18 := Nat.mul_le_mul_left m h1
    have h3 : 16 * m ≤ m * (Nat.log 2 m + 2) ^ 18 := by rw [Nat.mul_comm]; exact h2
    exact lt_of_le_of_lt h3 hn_gt
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 2 ^ 44 * 16 ^ 6)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have h64_w : 64 < 2 ^ w := by
    have : 64 < 2 ^ 44 * 16 ^ 6 := by norm_num
    exact lt_of_lt_of_le this
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
  have hn_w : n + 16 < 2 ^ w := by
    have h1 : n + 16 ≤ (n + 16) ^ 6 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  have hBdir_le_w : 2 * D.L + 5 ≤ w := by
    have hm_pos : 1 ≤ m := by omega
    have h2L : 2 ^ D.L ≤ m := by rw [hV.hL_eq]; exact two_pow_log_le hm_pos
    have hpow : 2 ^ (2 * D.L + 5) ≤ 2 ^ w := by
      calc 2 ^ (2 * D.L + 5) = 32 * (2 ^ D.L) ^ 2 := by
            rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 2 D.L]; ring
        _ ≤ 32 * (n + 16) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ 2 ^ 44 * (n + 16) ^ 6 :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ 2 ^ w := hw
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hBdir_w : 2 * D.L + 5 < 2 ^ w := lt_of_le_of_lt hBdir_le_w Nat.lt_two_pow_self
  have hq_le_w : D.q ≤ w := by
    have h2q_le : 2 ^ D.q ≤ n := by
      have h1 : 1 ≤ m * (D.L + 2) ^ 17 :=
        Nat.mul_pos (by omega) (Nat.one_le_pow 17 _ (by omega))
      have h2 : 2 ^ D.q ≤ m * (D.L + 2) ^ 17 * 2 ^ D.q := Nat.le_mul_of_pos_left (2 ^ D.q) h1
      exact h2.trans hV.hmK2q_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hq_w : D.q < 2 ^ w := lt_of_le_of_lt hq_le_w Nat.lt_two_pow_self
  have hL2_w : D.L ^ 2 < 2 ^ w := by
    have h1 : D.L < n := by
      have : D.L < 2 ^ D.L := Nat.lt_two_pow_self
      have : 2 ^ D.L ≤ m := by rw [hV.hL_eq]; exact two_pow_log_le (by omega)
      omega
    have h2 : D.L ^ 2 ≤ (n + 16) ^ 6 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have h3 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  -- Extract `hV.hselect i hi`
  obtain ⟨hr1_1, hr1_le, _, hst_le_i, hi_lt_en, hen_le_m, hnonBig_spec, hbig_spec⟩ :=
    hV.hselect i hi
  rw [← hr1_eq] at hr1_1 hr1_le hst_le_i hi_lt_en hen_le_m hnonBig_spec
  rw [← hst_eq] at hst_le_i hnonBig_spec
  have hbig_spec' : D.L ^ 2 ≤ cr →
      1 ≤ rank1 (listToFinBoolNE D.isBig) (r1 - 1) ∧
      ∃ (hu : rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1 < D.isBig.count true),
        let u := rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1
        let δ := i - st
        let pref := D.bigPrefCount[u]'(by rw [hV.hbigPref_len]; omega)
        let saved := D.bigSaved[u]'(by rw [hV.hbigSaved_len]; omega)
        let uOff := D.bigUOff[u]'(by rw [hV.hbigUOff_len]; omega)
        let ju := D.bigJ[u]'(by rw [hV.hbigJ_len]; omega)
        pref + δ + 1 ≤ popcount (listToFinBoolNE D.uBig) ∧
        uOff + δ ≤ selPos (listToFinBoolNE D.uBig) (pref + δ + 1) ∧
        selPos (listToFinBoolNE D.uBig) (pref + δ + 1) - (uOff + δ) < 2 ^ ju ∧
        saved ≤ pref * D.q ∧
        (pref * D.q - saved) + δ * (D.q - ju) + (D.q - ju) ≤ D.bigLow.length ∧
        (selPos (listToFinBoolNE D.uBig) (pref + δ + 1) - (uOff + δ)) * 2 ^ (D.q - ju) +
          readBits D.bigLow ((pref * D.q - saved) + δ * (D.q - ju)) (D.q - ju) =
            selPos f (i + 1) % 2 ^ D.q := by
    subst hr1_eq; subst hst_eq; subst hcr_eq; exact hbig_spec
  clear hbig_spec
  -- Step 1: `rkBig := rank1 isBig (r1 - 1)`
  have hisBig_le_n : max 1 D.isBig.length ≤ n := by have := hV.hisBig_len; have := hV.hm'_le; omega
  obtain ⟨hpop_ib, hN_ib, hw_ib⟩ := dense_small_ready (listToFinBoolNE D.isBig) hisBig_le_n hw
  set rkBig := rank1 (listToFinBoolNE D.isBig) (r1 - 1)
  obtain ⟨_, evRkBig⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := max 1 D.isBig.length) (env := env)
    (evalSLBase hEnv 19 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv.update_denseBase 11 (by decide) (by omega) hBhdr_w henc
      rw [lay.h11] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update env regDenseBase
        (base + lay.hdr[19]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb (max 1 D.isBig.length))
      have heR1' : eTmp regSLR1 = r1 := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact eR1
      exact evalExpr_eSub (evalDenseVar heR1' (by have := hV.hm'_le; omega))
        (evalDenseConst eTmp 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (listToFinBoolNE D.isBig) hpop_ib le_rfl hN_ib).2
        hw_ib henc lay.hisBig eB eH).1 (r1 - 1) (by have := hV.hisBig_len; omega) eA)
  set e0 := Function.update env regSLRkBig rkBig
  have hEnv0 := hEnv.update_outside regSLRkBig rkBig (Or.inr (Or.inr (by decide)))
  have hcr_w : cr < 2 ^ w :=
    lt_of_le_of_lt (hcr_eq ▸ Nat.sub_le _ _)
      (lt_of_le_of_lt hen_le_m (lt_trans hm_lt_n (lt_of_le_of_lt (Nat.le_add_right n 16) hn_w)))
  have evCondBig := evalExpr_lt hw1
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      (env := e0) (v := regSLCr) (val := cr)
      (by dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eCr) hcr_w)
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      hEnv0.eL2 hL2_w)
  unfold sparseLargeRecoverLowExpr
  by_cases hlt : cr < D.L ^ 2
  · -- Non-big bucket branch
    simp only [hlt, ↓reduceIte] at evCondBig
    obtain ⟨hrk_lt, hpref_le_i, hlow_fit, hlow_eq⟩ := hnonBig_spec (by omega)
    set pref := D.bigPrefCount[rkBig]'hrk_lt
    have hrkBig_w : rkBig < 2 ^ w := by
      have := hV.hbigPref_len; have := List.count_le_length (a := true) (l := D.isBig)
      have := hV.hisBig_len; have := hV.hm'_le; omega
    have hpref_lt_dir : pref < 2 ^ (2 * D.L + 5) := by
      have hle := hV.hbigPref_le pref (List.getElem_mem hrk_lt)
      have h1 : m < 2 ^ (D.L + 1) := hV.hL_eq ▸ lt_two_pow_log_succ m
      have h2 : 2 ^ (D.L + 1) ≤ 2 ^ (2 * D.L + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨_, evPrefBase⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv0 23 (by decide) (by decide) (by omega) hBhdr_w henc
    obtain ⟨_, evPref⟩ := evalReadArrSlice (env := e0) evPrefBase
      (evalDenseVar (env := e0) (v := regSLRkBig) (val := rkBig) (by simp [e0]) hrkBig_w)
      (evalDenseVar hEnv0.eBdir hBdir_w) lay.hbigPref hrk_lt hpref_lt_dir hBdir_le_w henc
    set e1 := Function.update e0 regSLPref pref
    have hEnv1 := hEnv0.update_outside regSLPref pref (Or.inr (Or.inr (by decide)))
    obtain ⟨_, evNBBase⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv1 21 (by decide) (by decide) (by omega) hBhdr_w henc
    have heI1 : e1 regSLI = i := by
      dsimp only [e1, e0]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact eI
    have hnb_len := lay.hnonBigLow.le_length
    have hoff_w : (base + lay.hdr[21]'(by rw [lay.hhdr_len]; decide)) + (i - pref) * D.q < 2 ^ w :=
      by omega
    have hmul_w : (i - pref) * D.q < 2 ^ w := by omega
    have evIdx := evalExpr_eAdd evNBBase
      (evalExpr_eMul (evalExpr_eSub (evalDenseVar heI1 (by omega))
        (evalDenseVar (env := e1) (v := regSLPref) (val := pref) (by simp [e1]) (by omega)))
        (evalDenseVar hEnv1.eQ hq_w) hmul_w)
      hoff_w
    have evRd := evalExpr_readBits evIdx (evalDenseVar hEnv1.eQ hq_w) hq_le_w (by omega)
    rw [lay.hnonBigLow.readBits_eq hlow_fit, hlow_eq] at evRd
    exact ⟨_, evalExpr_letIn evRkBig (evalExpr_ite_true evCondBig (by norm_num)
      (evalExpr_letIn evPref evRd))⟩
  · -- Big bucket branch
    simp only [hlt, ↓reduceIte] at evCondBig
    obtain ⟨hrk1, hu_lt, hpref_sel_le, huOff_le, htop_lt, hsaved_le, hbigLow_fit, hbigLow_eq⟩ :=
      hbig_spec' (by omega)
    set u := rkBig - 1
    have hbigPref_u : u < D.bigPrefCount.length := by rw [hV.hbigPref_len]; omega
    have hbigSaved_u : u < D.bigSaved.length := by rw [hV.hbigSaved_len]; omega
    have hbigUOff_u : u < D.bigUOff.length := by rw [hV.hbigUOff_len]; omega
    have hbigJ_u : u < D.bigJ.length := by rw [hV.hbigJ_len]; omega
    set δ := i - st
    set pref := D.bigPrefCount[u]'hbigPref_u
    set saved := D.bigSaved[u]'hbigSaved_u
    set uOff := D.bigUOff[u]'hbigUOff_u
    set ju := D.bigJ[u]'hbigJ_u
    have hrkBig_w : rkBig < 2 ^ w := by
      have h1 : rkBig ≤ D.isBig.count true := by
        have := rank1_le_popcount (listToFinBoolNE D.isBig) (r1 - 1)
        rwa [popcount_listToFinBoolNE] at this
      have h2 := h1.trans (List.count_le_length.trans (hV.hisBig_len.le.trans hV.hm'_le))
      exact lt_of_le_of_lt h2 (lt_trans hm_lt_n (lt_of_le_of_lt (Nat.le_add_right n 16) hn_w))
    have evU := evalExpr_eSub
      (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
        (env := e0) (v := regSLRkBig) (val := rkBig) (by simp [e0]) hrkBig_w)
      (evalDenseConst e0 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
    set e1 := Function.update e0 regSLU u
    have hEnv1 := hEnv0.update_outside regSLU u (Or.inr (Or.inr (by decide)))
    have heI1 : e1 regSLI = i := by
      dsimp only [e1, e0]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact eI
    have heSt1 : e1 regSLSt = st := by
      dsimp only [e1, e0]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact eSt
    have evDelta := evalExpr_eSub
      (evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
        heI1 (by omega))
      (evalDenseVar heSt1 (by omega))
    set e2 := Function.update e1 regSLDelta δ
    have hEnv2 := hEnv1.update_outside regSLDelta δ (Or.inr (Or.inr (by decide)))
    have heU2 : e2 regSLU = u := by
      dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
    have h2L_pow : m * D.L < 2 ^ (2 * D.L + 5) := by
      have h1 : m < 2 ^ (D.L + 1) := hV.hL_eq ▸ lt_two_pow_log_succ m
      have h2 : D.L < 2 ^ D.L := Nat.lt_two_pow_self
      have h3 := Nat.mul_lt_mul'' h1 h2
      rw [← Nat.pow_add] at h3
      exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpref_lt : pref < 2 ^ (2 * D.L + 5) := by
      have := hV.hbigPref_le pref (List.getElem_mem hbigPref_u)
      have : m ≤ m * D.L := Nat.le_mul_of_pos_right m (by omega); omega
    have hsaved_lt : saved < 2 ^ (2 * D.L + 5) :=
      lt_of_le_of_lt (hV.hbigSaved_le saved (List.getElem_mem hbigSaved_u)) h2L_pow
    have huOff_lt : uOff < 2 ^ (2 * D.L + 5) := by
      have := hV.hbigUOff_le uOff (List.getElem_mem hbigUOff_u)
      have : 2 * m ≤ m * D.L := by
        calc 2 * m = m * 2 := by ring
          _ ≤ m * D.L := Nat.mul_le_mul_left m (by omega)
      omega
    have hju_le := hV.hbigJ_le ju (List.getElem_mem hbigJ_u)
    have hju_lt : ju < 2 ^ (2 * D.L + 5) := by
      have : D.L < 2 ^ D.L := Nat.lt_two_pow_self
      have : 2 ^ D.L ≤ 2 ^ (2 * D.L + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- Load `pref`, `saved`, `uOff`, `ju`
    obtain ⟨_, evPrefB⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv2 23 (by decide) (by decide) (by omega) hBhdr_w henc
    obtain ⟨_, evPref⟩ := evalReadArrSlice (env := e2) evPrefB
      (evalDenseVar heU2 (by omega)) (evalDenseVar hEnv2.eBdir hBdir_w)
      lay.hbigPref hbigPref_u hpref_lt hBdir_le_w henc
    set e3 := Function.update e2 regSLPref pref
    have hEnv3 := hEnv2.update_outside regSLPref pref (Or.inr (Or.inr (by decide)))
    have heU3 : e3 regSLU = u := by
      dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heU2
    obtain ⟨_, evSavedB⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv3 24 (by decide) (by decide) (by omega) hBhdr_w henc
    obtain ⟨_, evSaved⟩ := evalReadArrSlice (env := e3) evSavedB
      (evalDenseVar heU3 (by omega)) (evalDenseVar hEnv3.eBdir hBdir_w)
      lay.hbigSaved hbigSaved_u hsaved_lt hBdir_le_w henc
    set e4 := Function.update e3 regSLSaved saved
    have hEnv4 := hEnv3.update_outside regSLSaved saved (Or.inr (Or.inr (by decide)))
    have heU4 : e4 regSLU = u := by
      dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heU3
    obtain ⟨_, evUOffB⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv4 25 (by decide) (by decide) (by omega) hBhdr_w henc
    obtain ⟨_, evUOff⟩ := evalReadArrSlice (env := e4) evUOffB
      (evalDenseVar heU4 (by omega)) (evalDenseVar hEnv4.eBdir hBdir_w)
      lay.hbigUOff hbigUOff_u huOff_lt hBdir_le_w henc
    set e5 := Function.update e4 regSLUOff uOff
    have hEnv5 := hEnv4.update_outside regSLUOff uOff (Or.inr (Or.inr (by decide)))
    have heU5 : e5 regSLU = u := by
      dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heU4
    obtain ⟨_, evJuB⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv5 26 (by decide) (by decide) (by omega) hBhdr_w henc
    obtain ⟨_, evJu⟩ := evalReadArrSlice (env := e5) evJuB
      (evalDenseVar heU5 (by omega)) (evalDenseVar hEnv5.eBdir hBdir_w)
      lay.hbigJ hbigJ_u hju_lt hBdir_le_w henc
    set e6 := Function.update e5 regSLJu ju
    have hEnv6 := hEnv5.update_outside regSLJu ju (Or.inr (Or.inr (by decide)))
    have hpref_le_m : pref ≤ m := hV.hbigPref_le pref (List.getElem_mem hbigPref_u)
    have huOff_le_2m : uOff ≤ 2 * m := hV.hbigUOff_le uOff (List.getElem_mem hbigUOff_u)
    have hePref6 : e6 regSLPref = pref := by
      dsimp only [e6, e5, e4]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e3]
    have heDelta6 : e6 regSLDelta = δ := by
      dsimp only [e6, e5, e4, e3]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simp [e2]
    have heUOff6 : e6 regSLUOff = uOff := by
      dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
    -- Compute `top = selPos uBig (pref + δ + 1) - (uOff + δ)`
    have huBig_le_n : max 1 D.uBig.length ≤ n := by have := hV.huBig_len; omega
    obtain ⟨hpop_ub, hN_ub, hw_ub⟩ := dense_small_ready (listToFinBoolNE D.uBig) huBig_le_n hw
    set top := selPos (listToFinBoolNE D.uBig) (pref + δ + 1) - (uOff + δ)
    obtain ⟨_, evSelU⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
      (N := max 1 D.uBig.length) (env := e6)
      (evalSLBase hEnv6 20 (by decide) (by decide) (by omega) hBhdr_w henc)
      (by
        obtain ⟨t, ht⟩ := evalSLHdr hEnv6.update_denseBase 12 (by decide) (by omega) hBhdr_w henc
        rw [lay.h12] at ht; exact ⟨t, ht⟩)
      ⟨_, by
        set eTmp := Function.update (Function.update e6 regDenseBase
          (base + lay.hdr[20]'(by rw [lay.hhdr_len]; decide)))
          regDenseHb (denseHb (max 1 D.uBig.length))
        have hp' : eTmp regSLPref = pref := by
          dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hePref6
        have hd' : eTmp regSLDelta = δ := by
          dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact heDelta6
        exact evalExpr_eAdd (evalExpr_eAdd (evalDenseVar hp' (by omega))
          (evalDenseVar hd' (by omega)) (by omega))
          (evalDenseConst eTmp 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)⟩
      (fun env' eB eH eA =>
        ((dense_bitvector_exists (listToFinBoolNE D.uBig) hpop_ub le_rfl hN_ub).2
          hw_ub henc lay.huBig eB eH).2.2 (pref + δ + 1) (by omega) hpref_sel_le eA)
    have evTop := evalExpr_eSub evSelU
      (evalExpr_eAdd (evalDenseVar heUOff6 (by omega))
        (evalDenseVar heDelta6 (by omega)) (by omega))
    set e7 := Function.update e6 regSLTop top
    have hEnv7 := hEnv6.update_outside regSLTop top (Or.inr (Or.inr (by decide)))
    -- Compute `bot = readBits bigLow ((pref * q - saved) + δ * (q - ju)) (q - ju)`
    set bot := readBits D.bigLow ((pref * D.q - saved) + δ * (D.q - ju)) (D.q - ju)
    have hbl_len := lay.hbigLow.le_length
    have hprefQ_w : pref * D.q < 2 ^ w := by
      have h1 : pref * D.q ≤ m * D.q := Nat.mul_le_mul_right D.q hpref_le_m
      have h2 : D.q ≤ n := (Nat.lt_two_pow_self).le.trans (by
        have : 1 ≤ m * (D.L + 2) ^ 17 :=
          Nat.mul_pos (by omega) (Nat.one_le_pow 17 _ (by omega))
        have : 2 ^ D.q ≤ m * (D.L + 2) ^ 17 * 2 ^ D.q := Nat.le_mul_of_pos_left (2 ^ D.q) this
        exact this.trans hV.hmK2q_le)
      have h3 : m * D.q ≤ (n + 16) ^ 2 := by
        calc m * D.q ≤ (n + 16) * (n + 16) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + 16) ^ 2 := (sq _).symm
      have h4 : (n + 16) ^ 2 ≤ (n + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h5 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
        have : 0 < (n + 16) ^ 6 := by positivity
        omega
      omega
    have hePref7 : e7 regSLPref = pref := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact hePref6
    have heSaved7 : e7 regSLSaved = saved := by
      dsimp only [e7, e6, e5]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e4]
    have heDelta7 : e7 regSLDelta = δ := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heDelta6
    have heJu7 : e7 regSLJu = ju := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
    obtain ⟨_, evBLBase⟩ := evalSLBase (S_work := S_work) (scratch := scratch) (text := text)
      hEnv7 22 (by decide) (by decide) (by omega) hBhdr_w henc
    have evQSub := evalExpr_eSub
      (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
        hEnv7.eQ hq_w)
      (evalDenseVar heJu7 (by omega))
    have evOffBL := evalExpr_eAdd evBLBase
      (evalExpr_eAdd
        (evalExpr_eSub (evalExpr_eMul (evalDenseVar hePref7 (by omega))
          (evalDenseVar hEnv7.eQ hq_w) hprefQ_w)
          (evalDenseVar heSaved7 (by omega)))
        (evalExpr_eMul (evalDenseVar heDelta7 (by omega)) evQSub (by omega)) (by omega))
      (by omega)
    have evBot := evalExpr_readBits evOffBL evQSub (by omega) (by omega)
    rw [lay.hbigLow.readBits_eq hbigLow_fit] at evBot
    set e8 := Function.update e7 regSLBot bot
    have hEnv8 := hEnv7.update_outside regSLBot bot (Or.inr (Or.inr (by decide)))
    have heTop8 : e8 regSLTop = top := by
      dsimp only [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
    have heJu8 : e8 regSLJu = ju := by
      dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heJu7
    have h2q_lt_w : 2 ^ D.q < 2 ^ w := by
      have : 2 ^ D.q ≤ n := by
        have h1 : 1 ≤ m * (D.L + 2) ^ 17 :=
          Nat.mul_pos (by omega) (Nat.one_le_pow 17 _ (by omega))
        exact (Nat.le_mul_of_pos_left (2 ^ D.q) h1).trans hV.hmK2q_le
      omega
    have hshl_w : top * 2 ^ (D.q - ju) < 2 ^ w := by
      have h1 : top * 2 ^ (D.q - ju) + bot = selPos f (i + 1) % 2 ^ D.q := hbigLow_eq
      have h2 : selPos f (i + 1) % 2 ^ D.q < 2 ^ D.q := Nat.mod_lt _ (Nat.two_pow_pos D.q)
      omega
    have htop_w : top < 2 ^ w :=
      lt_trans (lt_of_lt_of_le htop_lt (Nat.pow_le_pow_right (by norm_num) (by omega))) h2q_lt_w
    have evFinal := evalExpr_eAdd
      (evalExpr_eShl
        (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
          heTop8 htop_w)
        (evalExpr_eSub (evalDenseVar hEnv8.eQ hq_w) (evalDenseVar heJu8 (by omega))) hshl_w)
      (evalDenseVar (env := e8) (v := regSLBot) (val := bot) (by simp [e8]) (by omega))
      (by rw [hbigLow_eq]; exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos D.q)) h2q_lt_w)
    rw [hbigLow_eq] at evFinal
    exact ⟨_, evalExpr_letIn evRkBig (evalExpr_ite_false evCondBig
      (evalExpr_letIn evU (evalExpr_letIn evDelta (evalExpr_letIn evPref
        (evalExpr_letIn evSaved (evalExpr_letIn evUOff (evalExpr_letIn evJu
          (evalExpr_letIn evTop (evalExpr_letIn evBot evFinal)))))))))⟩

/-! ## Evaluation of `withSLHeader`, `sparseLargeSelectExpr`, and `sparseLargePartialRankExpr` -/

/-- Evaluation of the sparse-large outer header preamble `withSLHeader`. -/
theorem evalWithSLHeader {n w S_work base B_hdr arg res : ℕ}
    {enc : List Bool} {f : Fin n → Bool} {D : SparseLargeData n (popcount f)}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {body : RamExpr}
    (lay : SparseLargeLayout enc f D base B_hdr)
    (hBhdr_w : B_hdr ≤ w) (hhb_w : denseHb n ≤ w) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = denseHb n)
    (eArg : env regDenseArg = arg) (harg_w : arg < 2 ^ w)
    (hBody : ∀ env' : ℕ → ℕ,
      SparseLargeEnv enc f D base B_hdr lay env' → env' regSLArg = arg →
      ∃ t, evalExpr w enc S_work scratch text env' body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (withSLHeader body) = some (res, t) := by
  have hbase_w : base < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hBhdr_slice.le_length (by omega))
  have hhb_lt_w : denseHb n < 2 ^ w := lt_of_le_of_lt hhb_w Nat.lt_two_pow_self
  have hhdr_w : base + denseHb n < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hhdr_slice.le_length (by omega))
  have hBhdr_lt_w : B_hdr < 2 ^ w := lt_of_le_of_lt hBhdr_w Nat.lt_two_pow_self
  have h64_w : 64 < 2 ^ w := by
    have : 64 < 2 ^ 44 * 16 ^ 6 := by norm_num
    exact lt_of_lt_of_le this
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
  have ev0 := evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) eBase hbase_w
  set e0 := Function.update env regSLBase base
  have ev1 := evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) (env := e0) (v := regDenseArg) (val := arg)
    (by dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eArg) harg_w
  set e1 := Function.update e0 regSLArg arg
  have heB1 : e1 regDenseBase = base := by
    dsimp only [e1, e0]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact eBase
  have heH1 : e1 regDenseHb = denseHb n := by
    dsimp only [e1, e0]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact eHb
  have ev2 := evalExpr_readBits
    (evalDenseVar (S_work := S_work) (scratch := scratch) (text := text) heB1 hbase_w)
    (evalDenseVar (S_work := S_work) (scratch := scratch) (text := text) heH1 hhb_lt_w) hhb_w
    (by have := lay.hBhdr_slice.le_length; rw [length_encodeNat] at this; exact this)
  rw [hasSlice_readBits_encodeNat lay.hBhdr_slice lay.hBhdr_lt] at ev2
  set e2 := Function.update e1 regSLBhdr B_hdr
  have heB2 : e2 regDenseBase = base := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; exact heB1
  have heH2 : e2 regDenseHb = denseHb n := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; exact heH1
  have ev3 := evalExpr_eAdd
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text) heB2 hbase_w)
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text) heH2 hhb_lt_w)
    hhdr_w
  set e3 := Function.update e2 regSLHdr (base + denseHb n)
  have hhdr_idx : ∀ (e : ℕ → ℕ), e regSLHdr = base + denseHb n → e regSLBhdr = B_hdr →
      ∀ idx (hidx : idx < 41),
        ∃ t, evalExpr w enc S_work scratch text e (eSLHdr idx) =
          some (lay.hdr[idx]'(by rw [lay.hhdr_len]; exact hidx), t) := by
    intro e hH hB idx hidx
    exact evalReadArrSlice (evalDenseVar hH hhdr_w) (evalDenseConst e idx (by omega))
      (evalDenseVar hB hBhdr_lt_w) lay.hhdr_slice (by rw [lay.hhdr_len]; exact hidx)
      (lay.hhdr_lt _ (List.getElem_mem (by rw [lay.hhdr_len]; exact hidx))) hBhdr_w henc
  have hB3 : e3 regSLBhdr = B_hdr := by
    dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
  obtain ⟨_, ev4⟩ := hhdr_idx e3 (by simp [e3]) hB3 0 (by decide)
  rw [lay.h0] at ev4
  set e4 := Function.update e3 regSLQ D.q
  have hH4 : e4 regSLHdr = base + denseHb n := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
  have hB4 : e4 regSLBhdr = B_hdr := by
    dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact hB3
  obtain ⟨_, ev5⟩ := hhdr_idx e4 hH4 hB4 1 (by decide)
  rw [lay.h1] at ev5
  set e5 := Function.update e4 regSLL2 (D.L ^ 2)
  have hH5 : e5 regSLHdr = base + denseHb n := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact hH4
  have hB5 : e5 regSLBhdr = B_hdr := by
    dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact hB4
  obtain ⟨_, ev6⟩ := hhdr_idx e5 hH5 hB5 8 (by decide)
  rw [lay.h8] at ev6
  set e6 := Function.update e5 regSLBdir (2 * D.L + 5)
  have hEnv6 : SparseLargeEnv enc f D base B_hdr lay e6 :=
    { eBase := by
        dsimp only [e6, e5, e4, e3, e2, e1]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e0]
      eBhdr := by dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact hB5
      eHdr := by dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact hH5
      eQ := by
        dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e4]
      eL2 := by dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
      eBdir := by simp [e6] }
  have heArg6 : e6 regSLArg = arg := by
    dsimp only [e6, e5, e4, e3, e2]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e1]
  obtain ⟨_, evBody⟩ := hBody e6 hEnv6 heArg6
  exact ⟨_, evalExpr_letIn ev0 (evalExpr_letIn ev1 (evalExpr_letIn ev2 (evalExpr_letIn ev3
    (evalExpr_letIn ev4 (evalExpr_letIn ev5 (evalExpr_letIn ev6 evBody))))))⟩

/-- Exact `O(1)` Word-RAM evaluation of `sparseLargeSelectExpr`. -/
theorem evalExpr_sparseLargeSelectExpr {n w S_work base B_hdr k : ℕ}
    {enc : List Bool} {f : Fin n → Bool} {D : SparseLargeData n (popcount f)}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    (hV : SparseLargeValid f D) (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n)
    (hBhdr_w : B_hdr ≤ w) (hhb_w : denseHb n ≤ w) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : SparseLargeLayout enc f D base B_hdr)
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f)
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = denseHb n)
    (eArg : env regDenseArg = k) :
    ∃ t ≤ sparseLargeSelectExpr.stepBound,
      evalExpr w enc S_work scratch text env sparseLargeSelectExpr = some (selPos f k, t) := by
  let m := popcount f
  have hm_lt_n : m < n := by
    have h1 : 1 ≤ (Nat.log 2 m + 2) ^ 18 := Nat.one_le_pow 18 _ (by omega)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right m h1) hn_gt
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 2 ^ 44 * 16 ^ 6)
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have h64_w : 64 < 2 ^ w := by
    have : 64 < 2 ^ 44 * 16 ^ 6 := by norm_num
    exact lt_of_lt_of_le this
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
  have hn_w : n + 16 < 2 ^ w := by
    have h1 : n + 16 ≤ (n + 16) ^ 6 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  have hq_w : D.q < 2 ^ w := by
    have : D.q < 2 ^ D.q := Nat.lt_two_pow_self
    have h2q : 2 ^ D.q ≤ n := by
      have h1 : 1 ≤ m * (D.L + 2) ^ 17 :=
        Nat.mul_pos (by omega) (Nat.one_le_pow 17 _ (by omega))
      exact (Nat.le_mul_of_pos_left (2 ^ D.q) h1).trans hV.hmK2q_le
    omega
  suffices h : ∃ t, evalExpr w enc S_work scratch text env sparseLargeSelectExpr =
      some (selPos f k, t) by
    obtain ⟨t, ht⟩ := h; exact ⟨t, evalExpr_steps_le ht, ht⟩
  unfold sparseLargeSelectExpr
  refine evalWithSLHeader lay hBhdr_w hhb_w hw henc eBase eHb eArg (by omega) ?_
  intro e0 hEnv0 heArg0
  set i := k - 1
  have hi : i < m := by omega
  have evI := evalExpr_eSub
    (evalDenseVar (S_work := S_work) (enc := enc) (scratch := scratch) (text := text)
      heArg0 (by omega))
    (evalDenseConst e0 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
  set e1 := Function.update e0 regSLI i
  have hEnv1 := hEnv0.update_outside regSLI i (Or.inr (Or.inr (by decide)))
  have hsel_i := hV.hselect i hi
  have hr1_1 := hsel_i.1
  have hr1_le := hsel_i.2.1
  have hselH := hsel_i.2.2.1
  have hst_le := hsel_i.2.2.2.1
  have hi_lt_en := hsel_i.2.2.2.2.1
  have hen_le := hsel_i.2.2.2.2.2.1
  clear hsel_i
  set r1 := rank1 (listToFinBoolNE D.cExt) i
  set st := selPos (listToFinBoolNE D.cExt) r1
  set en := selPos (listToFinBoolNE D.cExt) (r1 + 1)
  set cr := en - st
  -- `cExt` dense readiness
  have hcExt_max : max 1 D.cExt.length = m + 1 := by rw [hV.hcExt_len]; omega
  have hcExt_pop : popcount (listToFinBoolNE D.cExt) = D.m' + 1 := by
    rw [popcount_listToFinBoolNE, hV.hcExt_cnt]
  obtain ⟨hpop_c, hN_c, hw_c⟩ := dense_small_ready (listToFinBoolNE D.cExt) (by omega) hw
  have hpop_c' : popcount (listToFinBoolNE D.cExt) ≤ m + 1 := by omega
  have hN_c' : max 1 D.cExt.length ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 := by
    rw [hcExt_max]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hhb_c : denseHb (max 1 D.cExt.length) = denseHb (m + 1) := by rw [hcExt_max]
  -- `H` dense readiness
  have hM_le_n : D.M ≤ n := by
    have h2q : 1 ≤ 2 ^ D.q := Nat.one_le_two_pow
    have hlt := hV.hM2q_lt
    have h1 : D.M * 1 ≤ D.M * 2 ^ D.q := Nat.mul_le_mul_left D.M h2q
    have h2 : D.M ≤ (n + 2 ^ D.q - 1) / 2 ^ D.q := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have h3 : (n + 2 ^ D.q - 1) / 2 ^ D.q ≤ n := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : 1 * n ≤ 2 ^ D.q * n := Nat.mul_le_mul_right n h2q
      omega
    exact h2.trans h3
  have hw_H : 64 * (D.M + 16) ^ 4 ≤ 2 ^ w := hw_dense_of_le hM_le_n hw
  have hM_le18 : D.M ≤ m * (Nat.log 2 m + 2) ^ 18 := by rw [← hV.hL_eq]; exact hV.hM_le_18
  -- Step 1: `r1 = rank1 cExt i`
  obtain ⟨_, evR1⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := max 1 D.cExt.length) (env := e1)
    (evalSLBase hEnv1 18 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv1.update_denseBase 10 (by decide) (by omega) hBhdr_w henc
      rw [lay.h10, ← hhb_c] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update e1 regDenseBase
        (base + lay.hdr[18]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb (max 1 D.cExt.length))
      have heI' : eTmp regSLI = i := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e1]
      exact evalDenseVar heI' (by omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (M_ref := m + 1) (listToFinBoolNE D.cExt) hpop_c' (by omega) hN_c').2
        hw_c henc lay.hcExt eB eH).1 i (by omega) eA)
  set e2 := Function.update e1 regSLR1 r1
  have hEnv2 := hEnv1.update_outside regSLR1 r1 (Or.inr (Or.inr (by decide)))
  -- Step 2: `st = selPos cExt r1`
  obtain ⟨_, evSt⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := max 1 D.cExt.length) (env := e2)
    (evalSLBase hEnv2 18 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv2.update_denseBase 10 (by decide) (by omega) hBhdr_w henc
      rw [lay.h10, ← hhb_c] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update e2 regDenseBase
        (base + lay.hdr[18]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb (max 1 D.cExt.length))
      have hR1' : eTmp regSLR1 = r1 := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e2]
      exact evalDenseVar hR1' (by have := hV.hm'_le; omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (M_ref := m + 1) (listToFinBoolNE D.cExt) hpop_c' (by omega) hN_c').2
        hw_c henc lay.hcExt eB eH).2.2 r1 hr1_1 (by rw [hcExt_pop]; omega) eA)
  set e3 := Function.update e2 regSLSt st
  have hEnv3 := hEnv2.update_outside regSLSt st (Or.inr (Or.inr (by decide)))
  -- Step 3: `en = selPos cExt (r1 + 1)`
  obtain ⟨_, evEn⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := max 1 D.cExt.length) (env := e3)
    (evalSLBase hEnv3 18 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv3.update_denseBase 10 (by decide) (by omega) hBhdr_w henc
      rw [lay.h10, ← hhb_c] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update e3 regDenseBase
        (base + lay.hdr[18]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb (max 1 D.cExt.length))
      have hR1' : eTmp regSLR1 = r1 := by
        dsimp only [eTmp, e3]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e2]
      exact evalExpr_eAdd (evalDenseVar hR1' (by have := hV.hm'_le; omega))
        (evalDenseConst eTmp 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
        (by have := hV.hm'_le; omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (M_ref := m + 1) (listToFinBoolNE D.cExt) hpop_c' (by omega) hN_c').2
        hw_c henc lay.hcExt eB eH).2.2 (r1 + 1) (by omega) (by rw [hcExt_pop]; omega) eA)
  set e4 := Function.update e3 regSLEn en
  have hEnv4 := hEnv3.update_outside regSLEn en (Or.inr (Or.inr (by decide)))
  have evCr := evalExpr_eSub
    (evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
      (env := e4) (v := regSLEn) (val := en) (by simp [e4]) (by omega))
    (evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
      (env := e4) (v := regSLSt) (val := st)
      (by dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]) (by omega))
  set e5 := Function.update e4 regSLCr cr
  have hEnv5 := hEnv4.update_outside regSLCr cr (Or.inr (Or.inr (by decide)))
  have heI5 : e5 regSLI = i := by
    dsimp only [e5, e4, e3, e2]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e1]
  have heR1_5 : e5 regSLR1 = r1 := by
    dsimp only [e5, e4, e3]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; simp [e2]
  have heSt5 : e5 regSLSt = st := by
    dsimp only [e5, e4]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e3]
  -- Step 4: `h = selPos H r1` and `low = recoverLow`
  obtain ⟨_, evH⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch) (text := text)
    (N := D.M) (env := e5)
    (evalSLBase hEnv5 17 (by decide) (by decide) (by omega) hBhdr_w henc)
    (by
      obtain ⟨t, ht⟩ := evalSLHdr hEnv5.update_denseBase 9 (by decide) (by omega) hBhdr_w henc
      rw [lay.h9] at ht; exact ⟨t, ht⟩)
    ⟨_, by
      set eTmp := Function.update (Function.update e5 regDenseBase
        (base + lay.hdr[17]'(by rw [lay.hhdr_len]; decide)))
        regDenseHb (denseHb D.M)
      have hR1' : eTmp regSLR1 = r1 := by
        dsimp only [eTmp]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact heR1_5
      exact evalDenseVar hR1' (by have := hV.hm'_le; omega)⟩
    (fun env' eB eH eA =>
      ((dense_bitvector_exists (M_ref := m) D.H (by rw [hV.hpopH]; exact hV.hm'_le)
        hV.hm_le_M hM_le18).2 hw_H henc lay.hH eB eH).2.2 r1 hr1_1 (by rw [hV.hpopH]; omega) eA)
  rw [hselH] at evH
  obtain ⟨_, evLow⟩ := evalExpr_sparseLargeRecoverLowExpr
    (S_work := S_work) (scratch := scratch) (text := text) (r1 := r1) (st := st) (cr := cr)
    hV hn_gt hBhdr_w hw henc lay hEnv5
    hi rfl rfl rfl heI5 heR1_5 heSt5 (by simp)
  have hi1_eq : i + 1 = k := Nat.sub_add_cancel hk1
  have hdiv_mod : selPos f k / 2 ^ D.q * 2 ^ D.q + selPos f k % 2 ^ D.q = selPos f k := by
    have := Nat.div_add_mod (selPos f k) (2 ^ D.q); rwa [Nat.mul_comm] at this
  have hsel_lt : selPos f k < n := selPos_lt f hk1 hk2
  rw [hi1_eq] at evH evLow
  have evFinal := evalExpr_eAdd
    (evalExpr_eShl evH (evalDenseVar hEnv5.eQ hq_w) (by omega)) evLow (by omega)
  rw [hdiv_mod] at evFinal
  exact ⟨_, evalExpr_letIn evI (evalExpr_letIn evR1 (evalExpr_letIn evSt
    (evalExpr_letIn evEn (evalExpr_letIn evCr evFinal))))⟩

/-- Exact `O(1)` Word-RAM evaluation of `callMphfFromSL`. -/
theorem evalCallMphfFromSL {n w S_work base B_hdr t z : ℕ}
    {enc : List Bool} {f : Fin n → Bool} {D : SparseLargeData n (popcount f)}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ}
    (hV : SparseLargeValid f D) (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n)
    (hBhdr_w : B_hdr ≤ w) (hw : 2 ^ 44 * (n + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (lay : SparseLargeLayout enc f D base B_hdr)
    (hEnv : SparseLargeEnv enc f D base B_hdr lay env)
    (ht : t < D.tables.length) (ht_size : 1 ≤ D.tables[t].size)
    (hz : z < (popcount f) ^ 2 + 1)
    (eZ : env regSLZ = z) (eT : env regSLT = t) :
    ∃ res t_steps,
      evalExpr w enc S_work scratch text env callMphfFromSL = some (res, t_steps) ∧
      (∀ v, (z, v) ∈ (D.specs[t]'(by have := hV.htables_len; have := hV.hspecs_len; omega)).pairs →
        res = v) := by
  let m := popcount f
  set Mmphf := mkMultiMphfData D.tables
  have hL : 2 ^ 26 ≤ D.L := by have h := hV.hL_large; rwa [denseThresholdL_eq] at h
  have h16m_lt_n : 16 * m < n := by
    have h1 : 16 ≤ (Nat.log 2 m + 2) ^ 18 :=
      le_trans (by norm_num : 16 ≤ 2 ^ 18) (Nat.pow_le_pow_left (by omega) 18)
    have h2 : 16 * m ≤ m * (Nat.log 2 m + 2) ^ 18 := by
      rw [Nat.mul_comm 16 m]; exact Nat.mul_le_mul_left m h1
    exact lt_of_le_of_lt h2 hn_gt
  have h64_w : 64 < 2 ^ w := by
    have : 64 < 2 ^ 44 * 16 ^ 6 := by norm_num
    exact lt_of_lt_of_le this
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 6)) hw)
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    have hLe : D.L = Nat.log 2 0 := by simpa only [m, h0] using hV.hL_eq
    simp only [Nat.log_zero_right] at hLe; omega
  have h2L : 2 ^ D.L ≤ m := by rw [hV.hL_eq]; exact two_pow_log_le hm_pos
  have hBdir_le_w : 2 * D.L + 5 ≤ w := by
    have hpow : 2 ^ (2 * D.L + 5) ≤ 2 ^ w := by
      calc 2 ^ (2 * D.L + 5) = 32 * (2 ^ D.L) ^ 2 := by
            rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 2 D.L]; ring
        _ ≤ 32 * (n + 16) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)
        _ ≤ 2 ^ 44 * (n + 16) ^ 6 :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ 2 ^ w := hw
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hBdir_w : 2 * D.L + 5 < 2 ^ w := lt_of_le_of_lt hBdir_le_w Nat.lt_two_pow_self
  have hseedW_le : 2 * mphfSeedW D.L ≤ 2 * D.L + 4 := by
    have h1 : Nat.log 2 D.L ≤ D.L / 4 := by
      have h2 : 4 * (Nat.log 2 D.L) < D.L := by
        have hlt := Nat.lt_two_pow_self (n := Nat.log 2 D.L)
        have hle := two_pow_log_le (by omega : 0 < D.L)
        have hlog26 : 26 ≤ Nat.log 2 D.L :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hL
        have hpow4 : 4 * Nat.log 2 D.L < 2 ^ Nat.log 2 D.L := by
          have : 2 ^ Nat.log 2 D.L = 8 * 2 ^ (Nat.log 2 D.L - 3) := by
            rw [show Nat.log 2 D.L = 3 + (Nat.log 2 D.L - 3) by omega, Nat.pow_add]; norm_num
          have := Nat.lt_two_pow_self (n := Nat.log 2 D.L - 3)
          omega
        omega
      omega
    rw [mphfSeedW_eq]; omega
  have hw_p2 : D.p₂ * D.p₂ < 2 ^ w := by
    have h1 : D.p₂ ≤ 4 * (n + 16) ^ 2 := by
      have hp2 := hV.hp2_le
      have h2 : popcount f ^ 2 ≤ (n + 16) ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [m] at h16m_lt_n; omega) 2
      have h3 : 0 < (n + 16) ^ 2 := by positivity
      omega
    have h2 : D.p₂ * D.p₂ ≤ 16 * (n + 16) ^ 4 := by
      calc D.p₂ * D.p₂ ≤ (4 * (n + 16) ^ 2) * (4 * (n + 16) ^ 2) := Nat.mul_le_mul h1 h1
        _ = 16 * (n + 16) ^ 4 := by ring
    have h3 : 16 * (n + 16) ^ 4 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : (n + 16) ^ 4 ≤ (n + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 hw)
  have hz_w : z < 2 ^ w := by
    have := hV.hU_lt_p2; have : D.p₂ ≤ D.p₂ * D.p₂ := Nat.le_mul_self _; omega
  have ht_w : t < 2 ^ w := by
    have := hV.htables_len; have := List.count_le_length (a := true) (l := D.isBig)
    have := hV.hisBig_len; have := hV.hm'_le
    have : n + 16 ≤ (n + 16) ^ 6 := Nat.le_self_pow (by norm_num) _
    have : 1 * (n + 16) ^ 6 < 2 ^ 44 * (n + 16) ^ 6 := by
      have : 0 < (n + 16) ^ 6 := by positivity
      omega
    omega
  -- Helper step to bind one register `< 110` cleanly while preserving `SparseLargeEnv`
  -- Bind all 24 `regMphf*` registers `70..93` in sequence
  let slH := fun {e : ℕ → ℕ} (hE : SparseLargeEnv enc f D base B_hdr lay e) idx h1 h2 =>
    evalSLHdr (S_work := S_work) (scratch := scratch) (text := text) hE idx h1 h2 hBhdr_w henc
  let slB := fun {e : ℕ → ℕ} (hE : SparseLargeEnv enc f D base B_hdr lay e) idx h1 h2 h3 =>
    evalSLBase (S_work := S_work) (scratch := scratch) (text := text) hE idx h1 h2 h3 hBhdr_w henc
  have ev0 := evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) eZ hz_w
  set e0 := Function.update env regMphfZ z
  have hE0 := hEnv.update_outside regMphfZ z (Or.inl (by decide))
  have ev1 := evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) (env := e0) (v := regSLT) (val := t)
    (by dsimp only [e0]; rw [Function.update_of_ne (by decide)]; exact eT) ht_w
  set e1 := Function.update e0 regMphfT t
  have hE1 := hE0.update_outside regMphfT t (Or.inl (by decide))
  obtain ⟨_, ev2⟩ := slH hE1 5 (by decide) (by omega); rw [lay.h5] at ev2
  set e2 := Function.update e1 regMphfP2 D.p₂
  have hE2 := hE1.update_outside regMphfP2 D.p₂ (Or.inl (by decide))
  obtain ⟨_, ev3⟩ := slH hE2 6 (by decide) (by omega); rw [lay.h6] at ev3
  set e3 := Function.update e2 regMphfSeedW (mphfSeedW D.L)
  have hE3 := hE2.update_outside regMphfSeedW (mphfSeedW D.L) (Or.inl (by decide))
  obtain ⟨_, ev4⟩ := slH hE3 7 (by decide) (by omega); rw [lay.h7] at ev4
  set e4 := Function.update e3 regMphfBp2 (2 * D.L + 4)
  have hE4 := hE3.update_outside regMphfBp2 (2 * D.L + 4) (Or.inl (by decide))
  have ev5 := evalDenseVar (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
    (text := text) hE4.eBdir hBdir_w
  set e5 := Function.update e4 regMphfBdir (2 * D.L + 5)
  have hE5 := hE4.update_outside regMphfBdir (2 * D.L + 5) (Or.inl (by decide))
  obtain ⟨_, ev6⟩ := slB hE5 27 (by decide) (by decide) (by omega); rw [← lay.hMoff] at ev6
  set e6 := Function.update e5 regMphfOffBase lay.hmphf.offOff
  have hE6 := hE5.update_outside regMphfOffBase lay.hmphf.offOff (Or.inl (by decide))
  obtain ⟨_, ev7⟩ := slH hE6 13 (by decide) (by omega); rw [lay.h13] at ev7
  set e7 := Function.update e6 regMphfOffHb (denseHb (max 1 Mmphf.offBits.length))
  have hE7 := hE6.update_outside regMphfOffHb
    (denseHb (max 1 Mmphf.offBits.length)) (Or.inl (by decide))
  obtain ⟨_, ev8⟩ := slB hE7 28 (by decide) (by decide) (by omega); rw [← lay.hMocc] at ev8
  set e8 := Function.update e7 regMphfOccBase lay.hmphf.offOcc
  have hE8 := hE7.update_outside regMphfOccBase lay.hmphf.offOcc (Or.inl (by decide))
  obtain ⟨_, ev9⟩ := slH hE8 14 (by decide) (by omega); rw [lay.h14] at ev9
  set e9 := Function.update e8 regMphfOccHb (denseHb (max 1 Mmphf.occBits.length))
  have hE9 := hE8.update_outside regMphfOccHb
    (denseHb (max 1 Mmphf.occBits.length)) (Or.inl (by decide))
  obtain ⟨_, ev10⟩ := slB hE9 29 (by decide) (by decide) (by omega); rw [← lay.hMhp] at ev10
  set e10 := Function.update e9 regMphfHpBase lay.hmphf.offHp
  have hE10 := hE9.update_outside regMphfHpBase lay.hmphf.offHp (Or.inl (by decide))
  obtain ⟨_, ev11⟩ := slH hE10 15 (by decide) (by omega); rw [lay.h15] at ev11
  set e11 := Function.update e10 regMphfHpHb (denseHb (max 1 Mmphf.hasPair.length))
  have hE11 := hE10.update_outside regMphfHpHb
    (denseHb (max 1 Mmphf.hasPair.length)) (Or.inl (by decide))
  obtain ⟨_, ev12⟩ := slB hE11 30 (by decide) (by decide) (by omega); rw [← lay.hMih] at ev12
  set e12 := Function.update e11 regMphfIhBase lay.hmphf.offIh
  have hE12 := hE11.update_outside regMphfIhBase lay.hmphf.offIh (Or.inl (by decide))
  obtain ⟨_, ev13⟩ := slH hE12 16 (by decide) (by omega); rw [lay.h16] at ev13
  set e13 := Function.update e12 regMphfIhHb (denseHb (max 1 Mmphf.isHeavy.length))
  have hE13 := hE12.update_outside regMphfIhHb
    (denseHb (max 1 Mmphf.isHeavy.length)) (Or.inl (by decide))
  obtain ⟨_, ev14⟩ := slB hE13 31 (by decide) (by decide) (by omega); rw [← lay.hMss] at ev14
  set e14 := Function.update e13 regMphfSsBase lay.hmphf.offSs
  have hE14 := hE13.update_outside regMphfSsBase lay.hmphf.offSs (Or.inl (by decide))
  obtain ⟨_, ev15⟩ := slB hE14 32 (by decide) (by decide) (by omega); rw [← lay.hMhs] at ev15
  set e15 := Function.update e14 regMphfHsBase lay.hmphf.offHs
  have hE15 := hE14.update_outside regMphfHsBase lay.hmphf.offHs (Or.inl (by decide))
  obtain ⟨_, ev16⟩ := slB hE15 33 (by decide) (by decide) (by omega); rw [← lay.hMdelta] at ev16
  set e16 := Function.update e15 regMphfDeltaBase lay.hmphf.offDelta
  have hE16 := hE15.update_outside regMphfDeltaBase lay.hmphf.offDelta (Or.inl (by decide))
  obtain ⟨_, ev17⟩ := slB hE16 34 (by decide) (by decide) (by omega); rw [← lay.hMdirSize] at ev17
  set e17 := Function.update e16 regMphfDirSize lay.hmphf.offDirSize
  have hE17 := hE16.update_outside regMphfDirSize lay.hmphf.offDirSize (Or.inl (by decide))
  obtain ⟨_, ev18⟩ := slB hE17 35 (by decide) (by decide) (by omega); rw [← lay.hMdirMult] at ev18
  set e18 := Function.update e17 regMphfDirMult lay.hmphf.offDirMult
  have hE18 := hE17.update_outside regMphfDirMult lay.hmphf.offDirMult (Or.inl (by decide))
  obtain ⟨_, ev19⟩ := slB hE18 36 (by decide) (by decide) (by omega); rw [← lay.hMdirOffOne] at ev19
  set e19 := Function.update e18 regMphfDirOffOne lay.hmphf.offDirOffOne
  have hE19 := hE18.update_outside regMphfDirOffOne lay.hmphf.offDirOffOne (Or.inl (by decide))
  obtain ⟨_, ev20⟩ := slB hE19 37 (by decide) (by decide) (by omega); rw [← lay.hMdirOccRk] at ev20
  set e20 := Function.update e19 regMphfDirOccRk lay.hmphf.offDirOccRk
  have hE20 := hE19.update_outside regMphfDirOccRk lay.hmphf.offDirOccRk (Or.inl (by decide))
  obtain ⟨_, ev21⟩ := slB hE20 38 (by decide) (by decide) (by omega); rw [← lay.hMdirBkt] at ev21
  set e21 := Function.update e20 regMphfDirBkt lay.hmphf.offDirBkt
  have hE21 := hE20.update_outside regMphfDirBkt lay.hmphf.offDirBkt (Or.inl (by decide))
  obtain ⟨_, ev22⟩ := slB hE21 39 (by decide) (by decide) (by omega); rw [← lay.hMdirDOff] at ev22
  set e22 := Function.update e21 regMphfDirDOff lay.hmphf.offDirDOff
  have hE22 := hE21.update_outside regMphfDirDOff lay.hmphf.offDirDOff (Or.inl (by decide))
  obtain ⟨_, ev23⟩ := slB hE22 40 (by decide) (by decide) (by omega); rw [← lay.hMdirDW] at ev23
  set e23 := Function.update e22 regMphfDirDW lay.hmphf.offDirDW
  -- Fast monotone preservation across the 24 strictly increasing register ids `70..93`
  have hp : ∀ v < 82, e23 v = e11 v := fun v hv => by
    dsimp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12]
    repeat (rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)])
  have hp1 : ∀ v < 76, e11 v = e5 v := fun v hv => by
    dsimp only [e11, e10, e9, e8, e7, e6]
    repeat (rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)])
  have hMphfEnv : MphfEnv enc Mmphf D.L D.p₂ (2 * D.L + 4) (2 * D.L + 5) t z lay.hmphf e23 := by
    refine
      { eZ := by rw [hp _ (by decide), hp1 _ (by decide)]; dsimp only [e5, e4, e3, e2, e1, e0]
                 repeat (rw [Function.update_of_ne (by decide)])
                 rw [Function.update_self]
        eT := by rw [hp _ (by decide), hp1 _ (by decide)]; dsimp only [e5, e4, e3, e2, e1]
                 repeat (rw [Function.update_of_ne (by decide)])
                 rw [Function.update_self]
        eP2 := by rw [hp _ (by decide), hp1 _ (by decide)]; dsimp only [e5, e4, e3, e2]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
        eSW := by rw [hp _ (by decide), hp1 _ (by decide)]; dsimp only [e5, e4, e3]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
        eBp2 := by rw [hp _ (by decide), hp1 _ (by decide)]; dsimp only [e5, e4]
                   rw [Function.update_of_ne (by decide), Function.update_self]
        eBdir := by rw [hp _ (by decide), hp1 _ (by decide)]; simp [e5]
        eOffB := by rw [hp _ (by decide)]; dsimp only [e11, e10, e9, e8, e7, e6]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]
        eOffH := by rw [hp _ (by decide)]; dsimp only [e11, e10, e9, e8, e7]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]
        eOccB := by rw [hp _ (by decide)]; dsimp only [e11, e10, e9, e8]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]
        eOccH := by rw [hp _ (by decide)]; dsimp only [e11, e10, e9]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]
        eHpB := by rw [hp _ (by decide)]; dsimp only [e11, e10]
                   rw [Function.update_of_ne (by decide), Function.update_self]
        eHpH := by rw [hp _ (by decide)]; simp [e11]
        eIhB := by dsimp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eIhH := by dsimp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eSsB := by dsimp only [e23, e22, e21, e20, e19, e18, e17, e16, e15, e14]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eHsB := by dsimp only [e23, e22, e21, e20, e19, e18, e17, e16, e15]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eDB := by dsimp only [e23, e22, e21, e20, e19, e18, e17, e16]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
        eDSz := by dsimp only [e23, e22, e21, e20, e19, e18, e17]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eDM := by dsimp only [e23, e22, e21, e20, e19, e18]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
        eDO1 := by dsimp only [e23, e22, e21, e20, e19]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eDOR := by dsimp only [e23, e22, e21, e20]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eDBk := by dsimp only [e23, e22, e21]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
        eDDO := by dsimp only [e23, e22]
                   rw [Function.update_of_ne (by decide), Function.update_self]
        eDDW := by simp [e23] }
  -- Prove remaining arithmetic hypotheses for `evalExpr_mphfLookupExpr`
  have hlen_eq : D.tables.length = D.specs.length := by
    rw [hV.htables_len, hV.hspecs_len]
  have ht_valW : D.tables[t].valW ≤ w := by
    have hmem : D.tables[t].valW ∈ Mmphf.dirDeltaW := by
      dsimp only [Mmphf]; rw [mkMultiMphfData_dirDeltaW]
      exact List.mem_map.mpr ⟨D.tables[t], List.getElem_mem ht, rfl⟩
    have hle := hV.hdirDW_le _ hmem
    omega
  have hp2_lt_Bp2 : D.p₂ < 2 ^ (2 * D.L + 4) := by
    have hm_lt : popcount f < 2 ^ (D.L + 1) := by rw [hV.hL_eq]; exact lt_two_pow_log_succ _
    have hm2 : popcount f ^ 2 < 2 ^ (2 * D.L + 2) := by
      have := Nat.pow_lt_pow_left hm_lt (by norm_num : 2 ≠ 0)
      rwa [← Nat.pow_mul, show (D.L + 1) * 2 = 2 * D.L + 2 by ring] at this
    have h1 := hV.hp2_le
    have hpow : 2 ^ (2 * D.L + 4) = 4 * 2 ^ (2 * D.L + 2) := by rw [Nat.pow_add]; ring
    omega
  have hdirDW_lt : ∀ x ∈ Mmphf.dirDeltaW, x < 2 ^ (2 * D.L + 5) := fun x hx => by
    have hle := hV.hdirDW_le x hx
    have h1 : 2 * D.L + 2 < 2 ^ (2 * D.L + 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * D.L + 2) ≤ 2 ^ (2 * D.L + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hw_seed : 2 ^ (2 * mphfSeedW D.L) < 2 ^ w :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨res, _, evLookup, hres_spec⟩ := evalExpr_mphfLookupExpr
    (S_work := S_work) (scratch := scratch) (text := text)
    (ts := D.tables) (specs := D.specs) hlen_eq hV.htables_valid ht ht_w ht_size ht_valW
    hV.hU_lt_p2 hp2_lt_Bp2 (by omega) (by omega) hBdir_le_w
    ⟨hV.hdirSize_lt, hV.hdirMult_lt, hV.hdirOffOne_lt, hV.hdirOccRk_lt, hV.hdirBkt_lt,
      hV.hdirDOff_lt, hdirDW_lt⟩
    hz hw_p2
    (hw_dense_of_le (by have := hV.hMoff_le; omega) hw)
    (hw_dense_of_le (by have := hV.hMocc_le; omega) hw)
    (hw_dense_of_le (by have := hV.hMhp_le; omega) hw)
    (hw_dense_of_le (by have := hV.hMih_le; omega) hw)
    hw_seed henc lay.hmphf hMphfEnv
  unfold callMphfFromSL
  exact ⟨res, _, evalExpr_letIn ev0 (evalExpr_letIn ev1 (evalExpr_letIn ev2 (evalExpr_letIn ev3
    (evalExpr_letIn ev4 (evalExpr_letIn ev5 (evalExpr_letIn ev6 (evalExpr_letIn ev7
    (evalExpr_letIn ev8 (evalExpr_letIn ev9 (evalExpr_letIn ev10 (evalExpr_letIn ev11
    (evalExpr_letIn ev12 (evalExpr_letIn ev13 (evalExpr_letIn ev14 (evalExpr_letIn ev15
    (evalExpr_letIn ev16 (evalExpr_letIn ev17 (evalExpr_letIn ev18 (evalExpr_letIn ev19
    (evalExpr_letIn ev20 (evalExpr_letIn ev21 (evalExpr_letIn ev22 (evalExpr_letIn ev23
      evLookup))))))))))))))))))))))), hres_spec⟩


end Papers.arxiv_1811_01248
