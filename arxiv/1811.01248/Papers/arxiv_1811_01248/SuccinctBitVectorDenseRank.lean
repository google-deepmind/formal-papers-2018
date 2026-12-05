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

public import Papers.arxiv_1811_01248.SuccinctBitVectorTreeQuery
public import Papers.arxiv_1811_01248.SuccinctBitVectorDenseBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regime-1 Dense Succinct Bitvector: Header Loaders, `rank`, and `partialRank`

This module defines the shared Regime-1 header loaders (`denseLoadHdr`, `denseLoadLargeTreeEnv`)
and the fixed closed Word-RAM expressions `denseRankExpr` and `densePartialRankExpr`, proving
exact `O(1)` Word-RAM evaluation correctness on any outer bit-arena `enc` containing
`encodeDense M_ref f` at offset `base`.

## Main definitions

* `Papers.arxiv_1811_01248.regDenseArg`, `regDenseBase`, `regDenseHb`: calling convention
  registers (`0`, `1`, `2`) for compositional invocation from outer Word-RAM expressions.
* `Papers.arxiv_1811_01248.denseRankExpr`: fixed `RamExpr` computing `rank1 f pos`.
* `Papers.arxiv_1811_01248.densePartialRankExpr`: fixed `RamExpr` computing
  `partialRankVal f pos`.

## Main results

* `Papers.arxiv_1811_01248.evalExpr_denseRankExpr`: exact `O(1)` evaluation of `denseRankExpr`.
* `Papers.arxiv_1811_01248.evalExpr_densePartialRankExpr`: exact `O(1)` evaluation of
  `densePartialRankExpr`.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Calling convention and shared Regime-1 registers -/

/-- Input register `0`: query argument (`pos` for rank/partialRank, `k` for select). -/
@[expose] def regDenseArg : ℕ := 0
/-- Input register `1`: bit offset `base` of `encodeDense M_ref f` in `enc`. -/
@[expose] def regDenseBase : ℕ := 1
/-- Input register `2`: self-delimiting header-width budget `denseHb n`. -/
@[expose] def regDenseHb : ℕ := 2

/-- Header register `3` holding `B_ptr`. -/
@[expose] def regBptr : ℕ := 3
/-- Header register `4` holding `base + hb`. -/
@[expose] def regHdr : ℕ := 4
/-- Header register `5` holding regime tag (`1` small, `0` large). -/
@[expose] def regTag : ℕ := 5

/-- Directory register `40` holding absolute bit-offset of `topRank`. -/
@[expose] def regTopRank : ℕ := 40
/-- Directory register `41` holding absolute bit-offset of `topCnt`. -/
@[expose] def regTopCnt : ℕ := 41
/-- Directory register `42` holding absolute bit-offset of `topOff`. -/
@[expose] def regTopOff : ℕ := 42
/-- Directory register `43` holding absolute bit-offset of `sbTrees.flatten`. -/
@[expose] def regBlocks : ℕ := 43

private def regD0 : ℕ := 50
private def regD1 : ℕ := 51
private def regD2 : ℕ := 52
private def regD3 : ℕ := 53
private def regD8 : ℕ := 58
private def regD9 : ℕ := 59

/-! ## Header loaders and `denseRankExpr` / `densePartialRankExpr` -/

/-- Word-RAM wrapper loading `B_ptr`, header offset, and branch tag into registers `3..5`. -/
def denseLoadHdr (body : RamExpr) : RamExpr :=
  RamExpr.letIn regBptr (.readBits (.var regDenseBase) (.var regDenseHb))
    (RamExpr.letIn regHdr (eAdd (.var regDenseBase) (.var regDenseHb))
      (RamExpr.letIn regTag (eReadArr (.var regHdr) (.const 0) (.var regBptr)) body))

/-- Word-RAM wrapper loading Regime-1 large parameters and superblock directory offsets. -/
def denseLoadLargeTreeEnv (body : RamExpr) : RamExpr :=
  RamExpr.letIn regN (eReadArr (.var regHdr) (.const 1) (.var regBptr))
    (RamExpr.letIn regR (eReadArr (.var regHdr) (.const 2) (.var regBptr))
      (RamExpr.letIn regBcnt (eReadArr (.var regHdr) (.const 3) (.var regBptr))
        (RamExpr.letIn regBoff (eReadArr (.var regHdr) (.const 4) (.var regBptr))
          (RamExpr.letIn regBmax (eReadArr (.var regHdr) (.const 5) (.var regBptr))
            (RamExpr.letIn regCmax (eReadArr (.var regHdr) (.const 6) (.var regBptr))
              (RamExpr.letIn regStop (eReadArr (.var regHdr) (.const 7) (.var regBptr))
                (RamExpr.letIn regPow5 (eReadArr (.var regHdr) (.const 8) (.var regBptr))
                  (RamExpr.letIn regTpred
                    (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 9) (.var regBptr)))
                    (RamExpr.letIn regTrank
                      (eAdd (.var regDenseBase)
                        (eReadArr (.var regHdr) (.const 10) (.var regBptr)))
                      (RamExpr.letIn regTsel
                        (eAdd (.var regDenseBase)
                          (eReadArr (.var regHdr) (.const 11) (.var regBptr)))
                        (RamExpr.letIn regTopRank
                          (eAdd (.var regDenseBase)
                            (eReadArr (.var regHdr) (.const 12) (.var regBptr)))
                          (RamExpr.letIn regTopCnt
                            (eAdd (.var regDenseBase)
                              (eReadArr (.var regHdr) (.const 13) (.var regBptr)))
                            (RamExpr.letIn regTopOff
                              (eAdd (.var regDenseBase)
                                (eReadArr (.var regHdr) (.const 14) (.var regBptr)))
                              (RamExpr.letIn regBlocks
                                (eAdd (.var regDenseBase)
                                  (eReadArr (.var regHdr) (.const 15) (.var regBptr)))
                                body))))))))))))))

/-- Fixed Word-RAM expression computing `rank1 f pos` on `encodeDense M_ref f`. -/
def denseRankExpr : RamExpr :=
  denseLoadHdr
    (.ite (.eq (.var regTag) (.const 1))
      (RamExpr.letIn regD0
        (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 2) (.var regBptr)))
        (eReadArr (.var regD0) (.var regDenseArg) (.var regBptr)))
      (denseLoadLargeTreeEnv
        (RamExpr.letIn regD0 (eDiv (.var regDenseArg) (.var regStop))
          (RamExpr.letIn regD1 (eMod (.var regDenseArg) (.var regStop))
            (RamExpr.letIn regD2 (eReadArr (.var regTopOff) (.var regD0) (.var regBptr))
              (RamExpr.letIn regD3
                (eReadArr (.var regTopOff) (eAdd (.var regD0) (.const 1)) (.var regBptr))
                (RamExpr.letIn regStart (eMul (.var regD0) (.var regStop))
                  (RamExpr.letIn regSpan (.var regStop)
                    (RamExpr.letIn regOff (eAdd (.var regBlocks) (.var regD2))
                      (RamExpr.letIn regLen (eSub (.var regD3) (.var regD2))
                        (RamExpr.letIn regCnt
                          (eReadArr (.var regTopCnt) (.var regD0) (.var regBptr))
                          (RamExpr.letIn regArg (.var regD1)
                            (RamExpr.letIn regAcc
                              (eReadArr (.var regTopRank) (.var regD0) (.var regBptr))
                              (descendRankExpr denseDepth))))))))))))))

/-- Fixed Word-RAM expression computing `partialRankVal f pos` on `encodeDense M_ref f`. -/
def densePartialRankExpr : RamExpr :=
  RamExpr.letIn regD8 denseRankExpr
    (.ite (.eq (.var regDenseArg) (.const 0))
      (.var regD8)
      (RamExpr.letIn regD9
        (RamExpr.letIn regDenseArg (eSub (.var regDenseArg) (.const 1)) denseRankExpr)
        (.ite (.eq (.var regD8) (.var regD9)) (.const 0) (.var regD8))))

/-! ## Shared Word-RAM array-read and header-loader evaluation lemmas -/

/-- Convenience wrapper for evaluating `.var v` from an equality `env v = val`. -/
theorem evalDenseVar {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {v val : ℕ} (heq : env v = val) (hlt : val < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.var v) = some (val, 1) := by
  subst heq; exact evalExpr_var hlt

/-- Convenience wrapper for evaluating `.const c`. -/
theorem evalDenseConst {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (env : ℕ → ℕ) (c : ℕ) (hlt : c < 2 ^ w) :
    evalExpr w enc S_work scratch text env (.const c) = some (c, 1) :=
  evalExpr_const hlt

/-- Evaluation of `eReadArr` against a `HasSlice enc base (encodeArray k vals)` witness. -/
theorem evalReadArrSlice {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {eBase eIdx eK : RamExpr} {base idx k : ℕ}
    {vals : List ℕ} {t1 t2 t3 : ℕ}
    (hb : evalExpr w enc S_work scratch text env eBase = some (base, t1))
    (hi : evalExpr w enc S_work scratch text env eIdx = some (idx, t2))
    (hk : evalExpr w enc S_work scratch text env eK = some (k, t3))
    (hs : HasSlice enc base (encodeArray k vals))
    (hidx : idx < vals.length) (hv : vals[idx] < 2 ^ k)
    (hkw : k ≤ w) (henc : enc.length + 16 < 2 ^ w) :
    ∃ t, evalExpr w enc S_work scratch text env (eReadArr eBase eIdx eK) =
      some (vals[idx], t) := by
  have hle : base + vals.length * k ≤ enc.length := by
    have := hs.le_length; rwa [length_encodeArray] at this
  have hmul : (idx + 1) * k ≤ vals.length * k := Nat.mul_le_mul_right k hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hread := hasSlice_readBits_encodeArray hs hidx hv
  obtain ⟨t, ht⟩ := evalExpr_eReadArr hb hi hk hkw (by omega) (by omega)
  exact ⟨t, by rw [hread] at ht; exact ht⟩

/-- Reading header word `idx` from `(regHdr, regBptr)`. -/
theorem evalHdrWord {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    {env : ℕ → ℕ} {hdrOff B_ptr idx : ℕ} {hdr : List ℕ}
    (eHdr : env regHdr = hdrOff) (eBptr : env regBptr = B_ptr)
    (hs : HasSlice enc hdrOff (encodeArray B_ptr hdr))
    (hidx : idx < hdr.length) (hv : hdr[idx] < 2 ^ B_ptr)
    (hBw : B_ptr ≤ w) (henc : enc.length + 16 < 2 ^ w) (hidx_w : idx < 2 ^ w) :
    ∃ t, evalExpr w enc S_work scratch text env
      (eReadArr (.var regHdr) (.const idx) (.var regBptr)) = some (hdr[idx], t) := by
  have hhdr_lt : hdrOff < 2 ^ w := by have := hs.le_length; omega
  have hB_lt : B_ptr < 2 ^ w := lt_of_le_of_lt hBw Nat.lt_two_pow_self
  exact evalReadArrSlice (evalDenseVar eHdr hhdr_lt) (evalDenseConst env idx hidx_w)
    (evalDenseVar eBptr hB_lt) hs hidx hv hBw henc

/-- Exact evaluation of `denseLoadHdr`. -/
theorem evalExpr_denseLoadHdr {w S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {base hb B_ptr : ℕ} {hdr : List ℕ} {body : RamExpr} {res : ℕ}
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = hb)
    (hreadB : readBits enc base hb = B_ptr)
    (hsHdr : HasSlice enc (base + hb) (encodeArray B_ptr hdr))
    (hhdr_ne : 0 < hdr.length) (htag_lt : hdr[0] < 2 ^ B_ptr)
    (hhb_w : hb ≤ w) (hBw : B_ptr ≤ w) (henc : enc.length + 16 < 2 ^ w)
    (hbody : ∀ env',
      (∀ v ≤ 2, env' v = env v) →
      env' regBptr = B_ptr → env' regHdr = base + hb → env' regTag = hdr[0] →
      ∃ t, evalExpr w enc S_work scratch text env' body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (denseLoadHdr body) = some (res, t) := by
  have hbase_le : base + hb ≤ enc.length := by have := hsHdr.le_length; omega
  have hbase_lt : base < 2 ^ w := by omega
  have hhb_lt : hb < 2 ^ w := lt_of_le_of_lt hhb_w Nat.lt_two_pow_self
  have hhdr_lt : base + hb < 2 ^ w := by omega
  let evV := @evalDenseVar w S_work enc scratch text
  have evB : evalExpr w enc S_work scratch text env
      (.readBits (.var regDenseBase) (.var regDenseHb)) = some (B_ptr, 1 + 1 + 1) := by
    have h := evalExpr_readBits (evV eBase hbase_lt) (evV eHb hhb_lt) hhb_w hbase_le
    rwa [hreadB] at h
  set env1 := Function.update env regBptr B_ptr
  have evHdr := evalExpr_eAdd
    (evV (env := env1) (v := regDenseBase) (val := base)
      (by trans env regDenseBase
          · dsimp only [env1]; simp [regDenseBase, regBptr]
          exact eBase) hbase_lt)
    (evV (env := env1) (v := regDenseHb) (val := hb)
      (by trans env regDenseHb
          · dsimp only [env1]; simp [regDenseHb, regBptr]
          exact eHb) hhb_lt)
    hhdr_lt
  set env2 := Function.update env1 regHdr (base + hb)
  obtain ⟨_, evTag⟩ := evalHdrWord (env := env2) (hdrOff := base + hb) (B_ptr := B_ptr)
    (idx := 0) (hdr := hdr)
    (by simp [env2]) (by dsimp only [env2, env1]; simp [regBptr, regHdr])
    hsHdr hhdr_ne htag_lt hBw henc (Nat.two_pow_pos w)
  set env3 := Function.update env2 regTag hdr[0]
  obtain ⟨_, evB'⟩ := hbody env3
    (fun v hv => by
      dsimp only [env3, env2, env1]
      rw [Function.update_of_ne (fun h => by subst h; revert hv; decide),
        Function.update_of_ne (fun h => by subst h; revert hv; decide),
        Function.update_of_ne (fun h => by subst h; revert hv; decide)])
    (by dsimp only [env3, env2, env1]; simp [regBptr, regTag, regHdr])
    (by dsimp only [env3, env2]; simp [regHdr, regTag])
    (by simp [env3])
  exact ⟨_, evalExpr_letIn evB (evalExpr_letIn evHdr (evalExpr_letIn evTag evB'))⟩

/-- All large-branch header entries fit strictly in `B_ptr` bits. -/
theorem largeHdr_entries_lt {n M_ref : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    let L := Nat.log 2 M_ref
    let p := mkDenseParams L
    n < 2 ^ p.B_ptr ∧ p.r < 2 ^ p.B_ptr ∧ p.B_cnt < 2 ^ p.B_ptr ∧ p.B_off < 2 ^ p.B_ptr ∧
      p.b_max < 2 ^ p.B_ptr ∧ p.c_max < 2 ^ p.B_ptr ∧ p.S_top < 2 ^ p.B_ptr ∧
      2 ^ (L / 5) < 2 ^ p.B_ptr ∧ p.G < 2 ^ p.B_ptr ∧
      (encodeDenseLarge L f).length + 16 < 2 ^ p.B_ptr := by
  set L := Nat.log 2 M_ref
  set p := mkDenseParams L
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hlen := length_encodeDenseLarge_lt_two_pow_B_ptr f hL hMpos hm_le hMn hn_le
  have hBcnt_lt_Bptr : p.B_cnt < p.B_ptr := by
    rw [mkDenseParams_B_cnt, mkDenseParams_B_ptr]; omega
  have hBoff_lt_Bptr : p.B_off < p.B_ptr := by
    rw [mkDenseParams_B_off, mkDenseParams_B_ptr]; omega
  have hpowB : 2 ^ p.B_cnt < 2 ^ p.B_ptr := Nat.pow_lt_pow_right (by norm_num) hBcnt_lt_Bptr
  have hS_lt := denseParams_S_top_lt_two_pow_B_cnt hL
  have hG_lt : p.G < 2 ^ p.B_cnt := by
    rw [mkDenseParams_G]
    have hLlt := lt_two_pow_log_succ L
    have h3 : L ^ 3 < 2 ^ (3 * (Nat.log 2 L + 1)) := by
      calc L ^ 3 < (2 ^ (Nat.log 2 L + 1)) ^ 3 := Nat.pow_lt_pow_left hLlt (by norm_num)
        _ = 2 ^ (3 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hexp : 3 * (Nat.log 2 L + 1) ≤ p.B_cnt := by rw [mkDenseParams_B_cnt]; omega
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) hexp)
  have hn_lt : n < 2 ^ p.B_ptr := by
    have hM_lt : M_ref < 2 ^ (L + 1) := lt_two_pow_log_succ M_ref
    have h18 : (L + 2) ^ 18 ≤ 2 ^ (18 * (Nat.log 2 L + 2)) := by
      have hlt := lt_two_pow_log_succ L
      have hle : L + 2 ≤ 2 ^ (Nat.log 2 L + 2) := by rw [Nat.pow_succ]; omega
      calc (L + 2) ^ 18 ≤ (2 ^ (Nat.log 2 L + 2)) ^ 18 := Nat.pow_le_pow_left hle 18
        _ = 2 ^ (18 * (Nat.log 2 L + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h1 : n < 2 ^ (L + 1 + 18 * (Nat.log 2 L + 2)) := by
      rw [Nat.pow_add]
      exact lt_of_le_of_lt hn_le (Nat.mul_lt_mul_of_lt_of_le' hM_lt h18 (by positivity))
    have hexp : L + 1 + 18 * (Nat.log 2 L + 2) ≤ p.B_ptr := by rw [mkDenseParams_B_ptr]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hexp)
  have hr_le_S : p.r ≤ p.S_top := by
    rw [mkDenseParams_S_top, denseDepth_eq]; exact Nat.le_self_pow (by norm_num) _
  have hb_le_L : p.b_max ≤ L := by rw [mkDenseParams_b_max]; omega
  have hc_le_b : p.c_max ≤ p.b_max := denseParams_c_max_le_b_max hL
  have hL_le_S : L ≤ p.S_top := (Nat.le_self_pow (by norm_num) L).trans (denseParams_S_top_ge hL)
  have hpow5 : 2 ^ (L / 5) < 2 ^ p.B_ptr :=
    Nat.pow_lt_pow_right (by norm_num) (by rw [mkDenseParams_B_ptr]; omega)
  have hS_lt' : p.S_top < 2 ^ p.B_cnt := Nat.lt_of_succ_lt hS_lt
  exact ⟨hn_lt, lt_trans (lt_of_le_of_lt hr_le_S hS_lt') hpowB,
    lt_trans hBcnt_lt_Bptr Nat.lt_two_pow_self, lt_trans hBoff_lt_Bptr Nat.lt_two_pow_self,
    lt_trans (lt_of_le_of_lt (hb_le_L.trans hL_le_S) hS_lt') hpowB,
    lt_trans (lt_of_le_of_lt ((hc_le_b.trans hb_le_L).trans hL_le_S) hS_lt') hpowB,
    lt_trans hS_lt' hpowB, hpow5, lt_trans hG_lt hpowB, hlen⟩

/-- Exact evaluation of `denseLoadLargeTreeEnv`, constructing `DenseTreeEnv` and loading
`regTopRank..regBlocks`. -/
theorem evalExpr_denseLoadLargeTreeEnv {w n M_ref S_work : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {base : ℕ} {f : Fin n → Bool}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeDenseLarge (Nat.log 2 M_ref) f))
    (lay : DenseLargeLayout enc base (Nat.log 2 M_ref) f)
    (eBase : env regDenseBase = base)
    (eBptr : env regBptr = (mkDenseParams (Nat.log 2 M_ref)).B_ptr)
    (eHdr : env regHdr = base + denseHb n)
    {body : RamExpr} {res : ℕ}
    (hbody : ∀ env',
      DenseTreeEnv w n (Nat.log 2 M_ref) enc (base + lay.offPred) (base + lay.offRank)
        (base + lay.offSel) env' →
      (∀ v ≤ 5, env' v = env v) →
      env' regTopRank = base + lay.offTopRank →
      env' regTopCnt = base + lay.offTopCnt →
      env' regTopOff = base + lay.offTopOff →
      env' regBlocks = base + lay.offBlocks →
      ∃ t, evalExpr w enc S_work scratch text env' body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (denseLoadLargeTreeEnv body) = some (res, t) := by
  let L := Nat.log 2 M_ref
  let p := mkDenseParams L
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hBw : p.B_ptr ≤ w := largeBptr_le_w hL hMpos hMn hw
  have hLw : L ≤ w := by
    have : L ≤ p.B_ptr := by rw [mkDenseParams_B_ptr]; omega
    omega
  have h24_lt : 24 < 2 ^ w := by
    have : 2 ^ 26 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨hn_B, hr_B, hBc_B, hBo_B, hbm_B, hcm_B, hS_B, hp5_B, _, hlen_B⟩ :=
    largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
  have hbase_le_enc : base + (encodeDenseLarge L f).length ≤ enc.length := hs.le_length
  have hbase_lt : base < 2 ^ w := by omega
  have hn_lt_w : n < 2 ^ w := lt_trans hn_B (two_pow_largeBptr_lt_two_pow_w hL hMpos hMn hw)
  have hoff := lay.hoff_le
  let hdrList := [0, n, p.r, p.B_cnt, p.B_off, p.b_max, p.c_max, p.S_top, 2 ^ (L / 5),
    lay.offPred, lay.offRank, lay.offSel, lay.offTopRank, lay.offTopCnt, lay.offTopOff,
    lay.offBlocks, p.G, lay.offSelIsSparse, lay.offSelStartSb, lay.offSelDataIdx,
    lay.offSparseArr, lay.offDenseTrees, 0, 0]
  have hR : ∀ {e : ℕ → ℕ} {i : ℕ} (hi : i < hdrList.length),
      e regHdr = base + denseHb n → e regBptr = p.B_ptr → hdrList[i] < 2 ^ p.B_ptr →
      ∃ t, evalExpr w enc S_work scratch text e
        (eReadArr (.var regHdr) (.const i) (.var regBptr)) = some (hdrList[i], t) := by
    intro e i hi eH eB hv
    exact evalHdrWord eH eB lay.hhdr hi hv hBw henc
      (lt_trans (by dsimp [hdrList] at hi; omega) h24_lt)
  have hA : ∀ {e : ℕ → ℕ} {i : ℕ} (hi : i < hdrList.length),
      e regDenseBase = base → e regHdr = base + denseHb n → e regBptr = p.B_ptr →
      hdrList[i] ≤ (encodeDenseLarge L f).length →
      ∃ t, evalExpr w enc S_work scratch text e
        (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const i) (.var regBptr))) =
        some (base + hdrList[i], t) := by
    intro e i hi eBa eH eB hle
    have hltB : hdrList[i] < 2 ^ p.B_ptr :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 16)) hlen_B.le)
    obtain ⟨t, ht⟩ := hR hi eH eB hltB
    exact ⟨_, evalExpr_eAdd (evalDenseVar eBa hbase_lt) ht (by omega)⟩
  obtain ⟨_, ev1⟩ := hR (e := env) (i := 1) (by simp [hdrList]) eHdr eBptr hn_B
  set e1 := Function.update env regN n
  have he1 : ∀ v ≤ 5, e1 v = env v := fun v hv =>
    Function.update_of_ne (fun h => by subst h; revert hv; decide) _ _
  obtain ⟨_, ev2⟩ := hR (e := e1) (i := 2) (by simp [hdrList])
    (by rw [he1 regHdr (by decide)]; exact eHdr)
    (by rw [he1 regBptr (by decide)]; exact eBptr) hr_B
  set e2 := Function.update e1 regR p.r
  have he2 : ∀ v ≤ 5, e2 v = env v := fun v hv => by
    dsimp only [e2]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he1 v hv
  obtain ⟨_, ev3⟩ := hR (e := e2) (i := 3) (by simp [hdrList])
    (by rw [he2 regHdr (by decide)]; exact eHdr)
    (by rw [he2 regBptr (by decide)]; exact eBptr) hBc_B
  set e3 := Function.update e2 regBcnt p.B_cnt
  have he3 : ∀ v ≤ 5, e3 v = env v := fun v hv => by
    dsimp only [e3]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he2 v hv
  obtain ⟨_, ev4⟩ := hR (e := e3) (i := 4) (by simp [hdrList])
    (by rw [he3 regHdr (by decide)]; exact eHdr)
    (by rw [he3 regBptr (by decide)]; exact eBptr) hBo_B
  set e4 := Function.update e3 regBoff p.B_off
  have he4 : ∀ v ≤ 5, e4 v = env v := fun v hv => by
    dsimp only [e4]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he3 v hv
  obtain ⟨_, ev5⟩ := hR (e := e4) (i := 5) (by simp [hdrList])
    (by rw [he4 regHdr (by decide)]; exact eHdr)
    (by rw [he4 regBptr (by decide)]; exact eBptr) hbm_B
  set e5 := Function.update e4 regBmax p.b_max
  have he5 : ∀ v ≤ 5, e5 v = env v := fun v hv => by
    dsimp only [e5]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he4 v hv
  obtain ⟨_, ev6⟩ := hR (e := e5) (i := 6) (by simp [hdrList])
    (by rw [he5 regHdr (by decide)]; exact eHdr)
    (by rw [he5 regBptr (by decide)]; exact eBptr) hcm_B
  set e6 := Function.update e5 regCmax p.c_max
  have he6 : ∀ v ≤ 5, e6 v = env v := fun v hv => by
    dsimp only [e6]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he5 v hv
  obtain ⟨_, ev7⟩ := hR (e := e6) (i := 7) (by simp [hdrList])
    (by rw [he6 regHdr (by decide)]; exact eHdr)
    (by rw [he6 regBptr (by decide)]; exact eBptr) hS_B
  set e7 := Function.update e6 regStop p.S_top
  have he7 : ∀ v ≤ 5, e7 v = env v := fun v hv => by
    dsimp only [e7]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he6 v hv
  obtain ⟨_, ev8⟩ := hR (e := e7) (i := 8) (by simp [hdrList])
    (by rw [he7 regHdr (by decide)]; exact eHdr)
    (by rw [he7 regBptr (by decide)]; exact eBptr) hp5_B
  set e8 := Function.update e7 regPow5 (2 ^ (L / 5))
  have he8 : ∀ v ≤ 5, e8 v = env v := fun v hv => by
    dsimp only [e8]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he7 v hv
  obtain ⟨_, ev9⟩ := hA (e := e8) (i := 9) (by simp [hdrList])
    (by rw [he8 regDenseBase (by decide)]; exact eBase)
    (by rw [he8 regHdr (by decide)]; exact eHdr)
    (by rw [he8 regBptr (by decide)]; exact eBptr) hoff.1
  set e9 := Function.update e8 regTpred (base + lay.offPred)
  have he9 : ∀ v ≤ 5, e9 v = env v := fun v hv => by
    dsimp only [e9]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he8 v hv
  obtain ⟨_, ev10⟩ := hA (e := e9) (i := 10) (by simp [hdrList])
    (by rw [he9 regDenseBase (by decide)]; exact eBase)
    (by rw [he9 regHdr (by decide)]; exact eHdr)
    (by rw [he9 regBptr (by decide)]; exact eBptr) hoff.2.1
  set e10 := Function.update e9 regTrank (base + lay.offRank)
  have he10 : ∀ v ≤ 5, e10 v = env v := fun v hv => by
    dsimp only [e10]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he9 v hv
  obtain ⟨_, ev11⟩ := hA (e := e10) (i := 11) (by simp [hdrList])
    (by rw [he10 regDenseBase (by decide)]; exact eBase)
    (by rw [he10 regHdr (by decide)]; exact eHdr)
    (by rw [he10 regBptr (by decide)]; exact eBptr) hoff.2.2.1
  set e11 := Function.update e10 regTsel (base + lay.offSel)
  have he11 : ∀ v ≤ 5, e11 v = env v := fun v hv => by
    dsimp only [e11]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he10 v hv
  have hDT11 : DenseTreeEnv w n L enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) e11 :=
    { hL := hL, hLw := hLw, hn := hn_lt_w, henc := henc
      hpred := lay.hpred, hrank := lay.hrank, hsel := lay.hsel
      eN := by dsimp only [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
               repeat (rw [Function.update_of_ne (by decide)])
               rw [Function.update_self]
      eR := by dsimp only [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2]
               repeat (rw [Function.update_of_ne (by decide)])
               rw [Function.update_self]
      eBcnt := by dsimp only [e11, e10, e9, e8, e7, e6, e5, e4, e3]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      eBoff := by dsimp only [e11, e10, e9, e8, e7, e6, e5, e4]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      eBmax := by dsimp only [e11, e10, e9, e8, e7, e6, e5]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      eCmax := by dsimp only [e11, e10, e9, e8, e7, e6]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      eStop := by dsimp only [e11, e10, e9, e8, e7]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      ePow5 := by dsimp only [e11, e10, e9, e8]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
      eTpred := by dsimp only [e11, e10, e9]
                   repeat (rw [Function.update_of_ne (by decide)])
                   rw [Function.update_self]
      eTrank := by dsimp only [e11, e10]
                   rw [Function.update_of_ne (by decide), Function.update_self]
      eTsel := by simp [e11] }
  obtain ⟨_, ev12⟩ := hA (e := e11) (i := 12) (by simp [hdrList])
    (by rw [he11 regDenseBase (by decide)]; exact eBase)
    (by rw [he11 regHdr (by decide)]; exact eHdr)
    (by rw [he11 regBptr (by decide)]; exact eBptr) hoff.2.2.2.1
  set e12 := Function.update e11 regTopRank (base + lay.offTopRank)
  have he12 : ∀ v ≤ 5, e12 v = env v := fun v hv => by
    dsimp only [e12]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he11 v hv
  obtain ⟨_, ev13⟩ := hA (e := e12) (i := 13) (by simp [hdrList])
    (by rw [he12 regDenseBase (by decide)]; exact eBase)
    (by rw [he12 regHdr (by decide)]; exact eHdr)
    (by rw [he12 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.1
  set e13 := Function.update e12 regTopCnt (base + lay.offTopCnt)
  have he13 : ∀ v ≤ 5, e13 v = env v := fun v hv => by
    dsimp only [e13]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he12 v hv
  obtain ⟨_, ev14⟩ := hA (e := e13) (i := 14) (by simp [hdrList])
    (by rw [he13 regDenseBase (by decide)]; exact eBase)
    (by rw [he13 regHdr (by decide)]; exact eHdr)
    (by rw [he13 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.1
  set e14 := Function.update e13 regTopOff (base + lay.offTopOff)
  have he14 : ∀ v ≤ 5, e14 v = env v := fun v hv => by
    dsimp only [e14]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he13 v hv
  obtain ⟨_, ev15⟩ := hA (e := e14) (i := 15) (by simp [hdrList])
    (by rw [he14 regDenseBase (by decide)]; exact eBase)
    (by rw [he14 regHdr (by decide)]; exact eHdr)
    (by rw [he14 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.1
  set e15 := Function.update e14 regBlocks (base + lay.offBlocks)
  have he15 : ∀ v ≤ 5, e15 v = env v := fun v hv => by
    dsimp only [e15]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he14 v hv
  have hDT15 : DenseTreeEnv w n L enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) e15 :=
    ((((hDT11.update_ge (v := regTopRank) (val := base + lay.offTopRank)
      (by decide)).update_ge (v := regTopCnt) (val := base + lay.offTopCnt)
      (by decide)).update_ge (v := regTopOff) (val := base + lay.offTopOff)
      (by decide)).update_ge (v := regBlocks) (val := base + lay.offBlocks) (by decide))
  obtain ⟨_, evB⟩ := hbody e15 hDT15 he15
    (by dsimp only [e15, e14, e13, e12]; simp [regTopRank, regBlocks, regTopOff, regTopCnt])
    (by dsimp only [e15, e14, e13]; simp [regTopCnt, regBlocks, regTopOff])
    (by dsimp only [e15, e14]; simp [regTopOff, regBlocks])
    (by simp [e15])
  exact ⟨_, evalExpr_letIn ev1 (evalExpr_letIn ev2 (evalExpr_letIn ev3 (evalExpr_letIn ev4
    (evalExpr_letIn ev5 (evalExpr_letIn ev6 (evalExpr_letIn ev7 (evalExpr_letIn ev8
      (evalExpr_letIn ev9 (evalExpr_letIn ev10 (evalExpr_letIn ev11 (evalExpr_letIn ev12
        (evalExpr_letIn ev13 (evalExpr_letIn ev14 (evalExpr_letIn ev15 evB))))))))))))))⟩

/-! ## Exact Word-RAM evaluation of `denseRankExpr` and `densePartialRankExpr` -/

/-- Exact `O(1)` Word-RAM evaluation of `denseRankExpr`. -/
theorem evalExpr_denseRankExpr {w n M_ref S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {base pos : ℕ} (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeDense M_ref f)) (hpos : pos < n)
    (eArg : env regDenseArg = pos) (eBase : env regDenseBase = base)
    (eHb : env regDenseHb = denseHb n) :
    ∃ t, evalExpr w enc S_work scratch text env denseRankExpr = some (rank1 f pos, t) := by
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hhb_w : denseHb n ≤ w := denseHb_le_w hw
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  by_cases hsm : denseIsSmall n M_ref = true
  · rw [encodeDense_of_small f hsm] at hs
    have lay := denseSmallLayout_of_hasSlice hs
    have hBw : smallBptr n ≤ w := smallBptr_le_w hw
    have hlen_lt := length_encodeDenseSmall_lt_two_pow_smallBptr f
    have hbase_le : base + (encodeDenseSmall f).length ≤ enc.length := hs.le_length
    have hbase_lt : base < 2 ^ w := by omega
    have hB_lt : smallBptr n < 2 ^ w := lt_of_le_of_lt hBw Nat.lt_two_pow_self
    have h1_lt_B : 1 < 2 ^ smallBptr n := by omega
    have h2_lt_w : 2 < 2 ^ w := by
      have : 2 ^ 2 < 2 ^ w := lt_of_lt_of_le (by norm_num : 4 < 64 * 16 ^ 4)
        (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
      omega
    exact evalExpr_denseLoadHdr eBase eHb lay.hbptr lay.hhdr (by simp) h1_lt_B hhb_w hBw henc
      (fun env1 hpres eBptr eHdr eTag => by
        have evTag := evV eTag (lt_trans h1_lt_B (two_pow_smallBptr_lt_two_pow_w hw))
        have evEq := evalExpr_eq hw1 evTag (evC env1 1 (Nat.one_lt_two_pow (by omega)))
        simp only [List.cons_append, List.getElem_cons_zero, ↓reduceIte] at evEq
        have hoffR_lt : denseHb n + denseHeaderLen * smallBptr n < 2 ^ smallBptr n := by
          have h1 : denseHb n + denseHeaderLen * smallBptr n ≤ (encodeDenseSmall f).length := by
            rw [length_encodeDenseSmall]
            have hle := Nat.mul_le_mul_right (smallBptr n)
              (show denseHeaderLen ≤ denseHeaderLen + n + popcount f + 1 by omega)
            omega
          omega
        obtain ⟨_, evOff⟩ := evalHdrWord eHdr eBptr lay.hhdr (idx := 2) (by simp) hoffR_lt
          hBw henc h2_lt_w
        have evBase1 := evV (env := env1) (v := regDenseBase) (val := base)
          (by rw [hpres regDenseBase (by decide)]; exact eBase) hbase_lt
        have hoffR_w : base + (denseHb n + denseHeaderLen * smallBptr n) < 2 ^ w := by
          have := lay.hrank.le_length; omega
        have evOffAbs := evalExpr_eAdd evBase1 evOff hoffR_w
        set env2 := Function.update env1 regD0 (base + (denseHb n + denseHeaderLen * smallBptr n))
        have hpos_w : pos < 2 ^ w := by
          have h4 : n + 16 ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        have hrk_B : rank1 f pos < 2 ^ smallBptr n := by
          have hle : rank1 f pos ≤ n := by
            rw [rank1_eq_card_filter]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          have hBpos : 1 ≤ smallBptr n := by
            by_contra h0; have hz : smallBptr n = 0 := by omega
            rw [hz, pow_zero] at hlen_lt; omega
          have h1 : n ≤ (encodeDenseSmall f).length := by
            rw [length_encodeDenseSmall]
            have := Nat.le_mul_of_pos_right (denseHeaderLen + n + popcount f + 1) hBpos
            omega
          omega
        have hadd_assoc : base + (denseHb n + denseHeaderLen * smallBptr n) =
            base + denseHb n + denseHeaderLen * smallBptr n := by omega
        obtain ⟨_, evRes⟩ := evalReadArrSlice (env := env2)
          (evV (v := regD0) (by simp [env2, hadd_assoc]) (by omega))
          (evV (v := regDenseArg) (val := pos)
            (by trans env1 regDenseArg
                · dsimp only [env2]; simp [regDenseArg, regD0]
                rw [hpres regDenseArg (by decide)]; exact eArg) hpos_w)
          (evV (v := regBptr) (val := smallBptr n)
            (by trans env1 regBptr
                · dsimp only [env2]; simp [regBptr, regD0]
                exact eBptr) hB_lt)
          lay.hrank (by simp [hpos]) (by simp [hrk_B]) hBw henc
        simp only [List.getElem_map, List.getElem_range] at evRes
        exact ⟨_, evalExpr_ite_true evEq (by norm_num) (evalExpr_letIn evOffAbs evRes)⟩)
  · have hsmF : denseIsSmall n M_ref = false := by cases h : denseIsSmall n M_ref <;> simp_all
    rw [encodeDense_of_large f hsmF] at hs
    have hnot : ¬ (n = 0 ∨ M_ref = 0 ∨ Nat.log 2 M_ref < denseThresholdL) := fun h =>
      hsm ((denseIsSmall_eq_true_iff n M_ref).mpr h)
    push Not at hnot
    have hMpos : 0 < M_ref := Nat.pos_of_ne_zero hnot.2.1
    have hL : denseThresholdL ≤ Nat.log 2 M_ref := hnot.2.2
    let L := Nat.log 2 M_ref
    let p := mkDenseParams L
    have lay := denseLargeLayout_of_hasSlice hL hMpos hMn hs
    have hBw : p.B_ptr ≤ w := largeBptr_le_w hL hMpos hMn hw
    have hB_lt : p.B_ptr < 2 ^ w := lt_of_le_of_lt hBw Nat.lt_two_pow_self
    have h2B : 2 ^ p.B_ptr < 2 ^ w := two_pow_largeBptr_lt_two_pow_w hL hMpos hMn hw
    have hr_pos : 0 < p.r := denseParams_r_pos hL
    have hS_pos : 0 < p.S_top := by rw [mkDenseParams_S_top]; exact Nat.pow_pos hr_pos
    obtain ⟨hn_B, _, _, _, _, _, _, _, _, hlen_B⟩ :=
      largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
    exact evalExpr_denseLoadHdr eBase eHb lay.hbptr lay.hhdr (by simp) (Nat.two_pow_pos _)
      hhb_w hBw henc
      (fun env1 hpres eBptr eHdr eTag => by
        have evTag := evV eTag (Nat.two_pow_pos w)
        have evEq := evalExpr_eq hw1 evTag (evC env1 1 (Nat.one_lt_two_pow (by omega)))
        simp only [List.getElem_cons_zero, Nat.zero_ne_one, ↓reduceIte] at evEq
        obtain ⟨_, evL⟩ :=
          evalExpr_denseLoadLargeTreeEnv hL hMpos hm_le hMn hn_le hw henc hs lay
          (by rw [hpres regDenseBase (by decide)]; exact eBase) eBptr eHdr
          (res := rank1 f pos)
          (fun env2 hDT2 hpres2 eTopRank eTopCnt eTopOff eBlocks => by
            let Q := denseNumQ p n
            set sb := pos / p.S_top
            set rem := pos % p.S_top
            have hsb_lt : sb < Q := by
              dsimp only [Q]; rw [denseNumQ_eq]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right hpos.le)
            have hpos_w : pos < 2 ^ w := lt_trans hpos hDT2.hn
            have hS_lt_w : p.S_top < 2 ^ w := by
              have hS_lt := Nat.lt_of_succ_lt (denseParams_S_top_lt_two_pow_B_cnt hL)
              have hBc : p.B_cnt < p.B_ptr := by
                rw [mkDenseParams_B_cnt, mkDenseParams_B_ptr]; omega
              exact lt_trans hS_lt (lt_trans (Nat.pow_lt_pow_right (by norm_num) hBc) h2B)
            have hsb_w : sb < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hpos_w
            have hrem_w : rem < 2 ^ w := lt_trans (Nat.mod_lt _ hS_pos) hS_lt_w
            have hstart_le : sb * p.S_top ≤ pos := Nat.div_mul_le_self _ _
            have hstart_w : sb * p.S_top < 2 ^ w := lt_of_le_of_lt hstart_le hpos_w
            have htopOff_lt_w : base + lay.offTopOff < 2 ^ w := by
              have := lay.htopOff.le_length; omega
            have htopCnt_lt_w : base + lay.offTopCnt < 2 ^ w := by
              have := lay.htopCnt.le_length; omega
            have htopRank_lt_w : base + lay.offTopRank < 2 ^ w := by
              have := lay.htopRank.le_length; omega
            have hblocks_lt_w : base + lay.offBlocks < 2 ^ w := by
              have := lay.hblocks.le_length; omega
            have eArg2 : env2 regDenseArg = pos := by
              rw [hpres2 regDenseArg (by decide), hpres regDenseArg (by decide)]; exact eArg
            have eBptr2 : env2 regBptr = p.B_ptr := by
              rw [hpres2 regBptr (by decide)]; exact eBptr
            have evSb := evalExpr_eDiv (evV eArg2 hpos_w) (evV hDT2.eStop hS_lt_w)
            set eA := Function.update env2 regD0 sb
            have evRem := evalExpr_eMod
              (evV (env := eA) (v := regDenseArg) (val := pos)
                (by trans env2 regDenseArg; · dsimp only [eA]; simp [regDenseArg, regD0]
                    exact eArg2) hpos_w)
              (evV (env := eA) (v := regStop) (val := p.S_top)
                (by trans env2 regStop; · dsimp only [eA]; rw [Function.update_of_ne (by decide)]
                    exact hDT2.eStop) hS_lt_w)
            set eB := Function.update eA regD1 rem
            let sbTrees := (List.range Q).map fun j =>
              encodeSubtree p f denseDepth (j * p.S_top)
            set off0 := ((sbTrees.take sb).map List.length).sum
            set off1 := ((sbTrees.take (sb + 1)).map List.length).sum
            have hsum_le_tot : ∀ k ≤ Q,
                ((sbTrees.take k).map List.length).sum ≤ sbTrees.flatten.length := by
              intro k _
              have hlen : ((sbTrees.take k).map List.length).sum =
                  (sbTrees.take k).flatten.length := by simp [List.length_flatten]
              rw [hlen]
              have := congrArg (List.length ∘ List.flatten) (List.take_append_drop k sbTrees)
              simp only [Function.comp_apply, List.flatten_append, List.length_append] at this
              omega
            have hbl_le_B : sbTrees.flatten.length < 2 ^ p.B_ptr := by
              have h1 : sbTrees.flatten.length ≤ (encodeDenseLarge L f).length := by
                rw [length_encodeDenseLarge_eq L f]; dsimp only [sbTrees, Q, p, L]; omega
              exact lt_of_le_of_lt h1
                (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 16)) hlen_B.le)
            obtain ⟨_, evOff0⟩ := evalReadArrSlice (env := eB)
              (evV (v := regTopOff) (val := base + lay.offTopOff)
                (by trans env2 regTopOff; · dsimp only [eB, eA]; simp [regTopOff, regD1, regD0]
                    exact eTopOff) htopOff_lt_w)
              (evV (v := regD0) (val := sb)
                (by dsimp only [eB, eA]; simp [regD0, regD1]) hsb_w)
              (evV (v := regBptr) (val := p.B_ptr)
                (by trans env2 regBptr; · dsimp only [eB, eA]; simp [regBptr, regD1, regD0]
                    exact eBptr2) hB_lt)
              lay.htopOff
              (by simp only [List.length_map, List.length_range]; exact Nat.lt_succ_of_lt hsb_lt)
              (by simp only [List.getElem_map, List.getElem_range]
                  exact lt_of_le_of_lt (hsum_le_tot sb hsb_lt.le) hbl_le_B) hBw henc
            simp only [List.getElem_map, List.getElem_range] at evOff0
            set eC := Function.update eB regD2 off0
            have hsb1_w : sb + 1 < 2 ^ w := by
              have : sb < n := lt_of_le_of_lt (Nat.div_le_self _ _) hpos
              have := hDT2.hn; omega
            obtain ⟨_, evOff1⟩ := evalReadArrSlice (env := eC)
              (evV (v := regTopOff) (val := base + lay.offTopOff)
                (by trans env2 regTopOff
                    · dsimp only [eC, eB, eA]; simp [regTopOff, regD2, regD1, regD0]
                    exact eTopOff) htopOff_lt_w)
              (evalExpr_eAdd
                (evV (v := regD0) (val := sb)
                  (by dsimp only [eC, eB, eA]; simp [regD0, regD2, regD1]) hsb_w)
                (evC eC 1 (Nat.one_lt_two_pow (by omega))) hsb1_w)
              (evV (v := regBptr) (val := p.B_ptr)
                (by trans env2 regBptr
                    · dsimp only [eC, eB, eA]; simp [regBptr, regD2, regD1, regD0]
                    exact eBptr2) hB_lt)
              lay.htopOff
              (by simp only [List.length_map, List.length_range]; exact Nat.succ_lt_succ hsb_lt)
              (by simp only [List.getElem_map, List.getElem_range]
                  exact lt_of_le_of_lt (hsum_le_tot (sb + 1) hsb_lt) hbl_le_B) hBw henc
            simp only [List.getElem_map, List.getElem_range] at evOff1
            set eD := Function.update eC regD3 off1
            have hoff0_w : off0 < 2 ^ w :=
              lt_trans (lt_of_le_of_lt (hsum_le_tot sb hsb_lt.le) hbl_le_B) h2B
            have hoff1_w : off1 < 2 ^ w :=
              lt_trans (lt_of_le_of_lt (hsum_le_tot (sb + 1) hsb_lt) hbl_le_B) h2B
            have hdiff_len : off1 - off0 =
                (encodeSubtree p f denseDepth (sb * p.S_top)).length := by
              have hsb_len : sb < sbTrees.length := by
                simp only [sbTrees, List.length_map, List.length_range]; exact hsb_lt
              have htake := List.take_succ_eq_append_getElem (l := sbTrees) (i := sb) hsb_len
              have hlen1 : off1 = off0 + sbTrees[sb].length := by
                dsimp only [off1, off0]
                rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, Nat.add_zero]
              have hget : sbTrees[sb] = encodeSubtree p f denseDepth (sb * p.S_top) := by
                simp only [sbTrees, List.getElem_map, List.getElem_range]
              rw [hget] at hlen1; omega
            have hchild_sl : HasSlice enc (base + lay.offBlocks + off0)
                (encodeSubtree p f denseDepth (sb * p.S_top)) := by
              have hg := hasSlice_flatten_get lay.hblocks (i := sb)
                (by simp only [List.length_map, List.length_range]; exact hsb_lt)
              simpa only [List.getElem_map, List.getElem_range] using hg
            have evStart := evalExpr_eMul
              (evV (env := eD) (v := regD0) (val := sb)
                (by dsimp only [eD, eC, eB, eA]; simp [regD0, regD3, regD2, regD1]) hsb_w)
              (evV (env := eD) (v := regStop) (val := p.S_top)
                (by trans env2 regStop
                    · dsimp only [eD, eC, eB, eA]; repeat (rw [Function.update_of_ne (by decide)])
                    exact hDT2.eStop) hS_lt_w) hstart_w
            set eE := Function.update eD regStart (sb * p.S_top)
            have evSpan := evV (env := eE) (v := regStop) (val := p.S_top)
              (by trans env2 regStop
                  · dsimp only [eE, eD, eC, eB, eA]
                    repeat (rw [Function.update_of_ne (by decide)])
                  exact hDT2.eStop) hS_lt_w
            set eF := Function.update eE regSpan p.S_top
            have hnodeOff_w : base + lay.offBlocks + off0 < 2 ^ w := by
              have := hchild_sl.le_length; omega
            have evOff := evalExpr_eAdd
              (evV (env := eF) (v := regBlocks) (val := base + lay.offBlocks)
                (by trans env2 regBlocks
                    · dsimp only [eF, eE, eD, eC, eB, eA]
                      repeat (rw [Function.update_of_ne (by decide)])
                    exact eBlocks) hblocks_lt_w)
              (evV (env := eF) (v := regD2) (val := off0)
                (by dsimp only [eF, eE, eD, eC]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]) hoff0_w)
              hnodeOff_w
            set eG := Function.update eF regOff (base + lay.offBlocks + off0)
            have evLen := evalExpr_eSub
              (evV (env := eG) (v := regD3) (val := off1)
                (by dsimp only [eG, eF, eE, eD]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]) hoff1_w)
              (evV (env := eG) (v := regD2) (val := off0)
                (by dsimp only [eG, eF, eE, eD, eC]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]) hoff0_w)
            set eH := Function.update eG regLen (off1 - off0)
            have hcnt_B : slicePopcount f (sb * p.S_top) p.S_top < 2 ^ p.B_ptr :=
              lt_of_le_of_lt ((slicePopcount_le_min f _ _).trans
                ((min_le_right _ _).trans (Nat.sub_le _ _))) hn_B
            obtain ⟨_, evCnt⟩ := evalReadArrSlice (env := eH)
              (evV (v := regTopCnt) (val := base + lay.offTopCnt)
                (by trans env2 regTopCnt
                    · dsimp only [eH, eG, eF, eE, eD, eC, eB, eA]
                      repeat (rw [Function.update_of_ne (by decide)])
                    exact eTopCnt) htopCnt_lt_w)
              (evV (v := regD0) (val := sb)
                (by dsimp only [eH, eG, eF, eE, eD, eC, eB, eA]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]) hsb_w)
              (evV (v := regBptr) (val := p.B_ptr)
                (by trans env2 regBptr
                    · dsimp only [eH, eG, eF, eE, eD, eC, eB, eA]
                      repeat (rw [Function.update_of_ne (by decide)])
                    exact eBptr2) hB_lt)
              lay.htopCnt (by simp only [List.length_map, List.length_range]; exact hsb_lt)
              (by simp only [List.getElem_map, List.getElem_range]; exact hcnt_B) hBw henc
            simp only [List.getElem_map, List.getElem_range] at evCnt
            set eI := Function.update eH regCnt (slicePopcount f (sb * p.S_top) p.S_top)
            have evArg := evV (env := eI) (v := regD1) (val := rem)
              (by dsimp only [eI, eH, eG, eF, eE, eD, eC, eB]
                  repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]) hrem_w
            set eJ := Function.update eI regArg rem
            have hacc_B : slicePopcount f 0 (sb * p.S_top) < 2 ^ p.B_ptr :=
              lt_of_le_of_lt ((slicePopcount_le_min f _ _).trans
                ((min_le_right _ _).trans (Nat.sub_le _ _))) hn_B
            obtain ⟨_, evAcc⟩ := evalReadArrSlice (env := eJ)
              (evV (v := regTopRank) (val := base + lay.offTopRank)
                (by trans env2 regTopRank
                    · dsimp only [eJ, eI, eH, eG, eF, eE, eD, eC, eB, eA]
                      repeat (rw [Function.update_of_ne (by decide)])
                    exact eTopRank) htopRank_lt_w)
              (evV (v := regD0) (val := sb)
                (by dsimp only [eJ, eI, eH, eG, eF, eE, eD, eC, eB, eA]
                    repeat (rw [Function.update_of_ne (by decide)])
                    rw [Function.update_self]) hsb_w)
              (evV (v := regBptr) (val := p.B_ptr)
                (by trans env2 regBptr
                    · dsimp only [eJ, eI, eH, eG, eF, eE, eD, eC, eB, eA]
                      repeat (rw [Function.update_of_ne (by decide)])
                    exact eBptr2) hB_lt)
              lay.htopRank (by simp only [List.length_map, List.length_range]; exact hsb_lt)
              (by simp only [List.getElem_map, List.getElem_range]; exact hacc_B) hBw henc
            simp only [List.getElem_map, List.getElem_range] at evAcc
            set eK := Function.update eJ regAcc (slicePopcount f 0 (sb * p.S_top))
            have hDTK := (((((((((((hDT2.update_ge (v := regD0) (val := sb) (by decide)).update_ge
              (v := regD1) (val := rem) (by decide)).update_ge
              (v := regD2) (val := off0) (by decide)).update_ge
              (v := regD3) (val := off1) (by decide)).update_ge
              (v := regStart) (val := sb * p.S_top) (by decide)).update_ge
              (v := regSpan) (val := p.S_top) (by decide)).update_ge
              (v := regOff) (val := base + lay.offBlocks + off0) (by decide)).update_ge
              (v := regLen) (val := off1 - off0) (by decide)).update_ge
              (v := regCnt) (val := slicePopcount f (sb * p.S_top) p.S_top) (by decide)).update_ge
              (v := regArg) (val := rem) (by decide)).update_ge
              (v := regAcc) (val := slicePopcount f 0 (sb * p.S_top)) (by decide))
            have hpos_eq : sb * p.S_top + rem = pos := by
              dsimp only [sb, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod pos p.S_top
            have hrem_in : rem < min (p.r ^ denseDepth) (n - sb * p.S_top) := by
              rw [← mkDenseParams_S_top, lt_min_iff]
              exact ⟨Nat.mod_lt _ hS_pos, by omega⟩
            have hacc_le : slicePopcount f 0 (sb * p.S_top) +
                slicePopcount f (sb * p.S_top) (p.r ^ denseDepth) ≤ n := by
              rw [← mkDenseParams_S_top]
              have hsp := slicePopcount_split f 0 (sb * p.S_top) p.S_top
              rw [Nat.zero_add] at hsp; rw [← hsp]
              exact (slicePopcount_le_min f _ _).trans ((min_le_right _ _).trans (Nat.sub_le _ _))
            obtain ⟨_, evDesc⟩ := evalExpr_descendRankExpr f denseDepth hDTK le_rfl
              (by omega) hrem_in hacc_le hchild_sl
              (by repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self])
              (by repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]; simpa using mkDenseParams_S_top L)
              (by repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self])
              (by repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]; simpa using hdiff_len)
              (by repeat (rw [Function.update_of_ne (by decide)])
                  rw [Function.update_self]
                  simpa using congrArg (slicePopcount f (sb * p.S_top)) (mkDenseParams_S_top L))
              (by rw [Function.update_of_ne (by decide), Function.update_self])
              (by simp)
            have hrank_eq : slicePopcount f 0 (sb * p.S_top) +
                rank1 (bitSlice f (sb * p.S_top) (p.r ^ denseDepth)) rem = rank1 f pos := by
              have h1 := rank1_bitSlice f (sb * p.S_top) (p.r ^ denseDepth) rem hrem_in
              rw [hpos_eq] at h1
              exact h1.symm
            rw [hrank_eq] at evDesc
            exact ⟨_, evalExpr_letIn evSb (evalExpr_letIn evRem (evalExpr_letIn evOff0
              (evalExpr_letIn evOff1 (evalExpr_letIn evStart (evalExpr_letIn evSpan
                (evalExpr_letIn evOff (evalExpr_letIn evLen (evalExpr_letIn evCnt
                  (evalExpr_letIn evArg (evalExpr_letIn evAcc evDesc))))))))))⟩)
        exact ⟨_, evalExpr_ite_false evEq evL⟩)

/-- Exact `O(1)` Word-RAM evaluation of `densePartialRankExpr`. -/
theorem evalExpr_densePartialRankExpr {w n M_ref S_work : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {base pos : ℕ}
    (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeDense M_ref f)) (hpos : pos < n)
    (eArg : env regDenseArg = pos) (eBase : env regDenseBase = base)
    (eHb : env regDenseHb = denseHb n) :
    ∃ t, evalExpr w enc S_work scratch text env densePartialRankExpr =
      some (partialRankVal f ⟨pos, hpos⟩, t) := by
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hn_lt_w : n < 2 ^ w := by
    have h4 : (n + 16) ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨_, evCur⟩ :=
    evalExpr_denseRankExpr (S_work := S_work) (scratch := scratch) (text := text)
      f hm_le hMn hn_le hw henc hs hpos eArg eBase eHb
  have hcur_w : rank1 f pos < 2 ^ w := by
    have : rank1 f pos ≤ n := by
      rw [rank1_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  set env1 := Function.update env regD8 (rank1 f pos)
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have eArg1 : env1 regDenseArg = pos := by
    trans env regDenseArg
    · dsimp only [env1]; simp [regDenseArg, regD8]
    exact eArg
  have evEq0 := evalExpr_eq hw1 (evV eArg1 (lt_trans hpos hn_lt_w))
    (evC env1 0 (Nat.two_pow_pos w))
  unfold densePartialRankExpr
  by_cases hp0 : pos = 0
  · subst hp0
    simp only [↓reduceIte] at evEq0
    have hval : rank1 f 0 = partialRankVal f ⟨0, hpos⟩ := by
      cases hf0 : f ⟨0, hpos⟩
      · have hpv : partialRankVal f ⟨0, hpos⟩ = 0 :=
          (partialRankVal_eq_iff f ⟨0, hpos⟩ 0).2.mp (by rw [partialRank1_apply, hf0]; simp)
        rw [hpv, rank1_eq_card_filter]
        have hempty : (Finset.univ.filter fun i : Fin n => i.val ≤ 0 ∧ f i = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hle; have heq : i = ⟨0, hpos⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hf0]; decide
        rw [hempty, Finset.card_empty]
      · have hpv : partialRankVal f ⟨0, hpos⟩ = rank1 f 0 :=
          ((partialRankVal_eq_iff f ⟨0, hpos⟩ (rank1 f 0)).1.mp
            (by rw [partialRank1_apply, hf0]; simp)).2
        exact hpv.symm
    rw [← hval]
    exact ⟨_, evalExpr_letIn evCur
      (evalExpr_ite_true evEq0 (by norm_num) (evV (env := env1) (v := regD8)
        (by simp [env1]) hcur_w))⟩
  · simp only [hp0, ↓reduceIte] at evEq0
    have evSub := evalExpr_eSub (evV eArg1 (lt_trans hpos hn_lt_w))
      (evC env1 1 (Nat.one_lt_two_pow (by omega)))
    set env1' := Function.update env1 regDenseArg (pos - 1)
    obtain ⟨_, evPrev⟩ := evalExpr_denseRankExpr (S_work := S_work) (scratch := scratch)
      (text := text) (pos := pos - 1) f hm_le hMn hn_le hw henc hs
      (by omega) (env := env1') (by simp [env1'])
      (by trans env regDenseBase
          · dsimp only [env1', env1]; simp [regDenseBase, regDenseArg, regD8]
          exact eBase)
      (by trans env regDenseHb
          · dsimp only [env1', env1]; simp [regDenseHb, regDenseArg, regD8]
          exact eHb)
    have hprev_w : rank1 f (pos - 1) < 2 ^ w := by
      have : rank1 f (pos - 1) ≤ n := by
        rw [rank1_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    have evLetPrev := evalExpr_letIn evSub evPrev
    set env2 := Function.update env1 regD9 (rank1 f (pos - 1))
    have evEqR := evalExpr_eq hw1
      (evV (env := env2) (v := regD8) (val := rank1 f pos)
        (by dsimp only [env2, env1]; simp [regD8, regD9]) hcur_w)
      (evV (env := env2) (v := regD9) (val := rank1 f (pos - 1)) (by simp [env2]) hprev_w)
    have hsplit : rank1 f pos = rank1 f (pos - 1) + if f ⟨pos, hpos⟩ = true then 1 else 0 := by
      rw [rank1_eq_card_filter, rank1_eq_card_filter]
      cases hf : f ⟨pos, hpos⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hle, hi⟩
          refine ⟨?_, hi⟩
          by_contra hgt; have heq : i = ⟨pos, hpos⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hf] at hi; exact absurd hi (by decide)
        · rintro ⟨hle, hi⟩; exact ⟨by omega, hi⟩
      · simp only [↓reduceIte]
        have hins : Finset.univ.filter (fun i : Fin n => i.val ≤ pos ∧ f i = true) =
            insert ⟨pos, hpos⟩
              (Finset.univ.filter fun i : Fin n => i.val ≤ pos - 1 ∧ f i = true) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro ⟨hle, hi⟩
            by_cases he : i.val = pos
            · exact Or.inl he
            · exact Or.inr ⟨by omega, hi⟩
          · rintro (he | ⟨hle, hi⟩)
            · have : i = ⟨pos, hpos⟩ := Fin.ext he; rw [this]; exact ⟨le_rfl, hf⟩
            · exact ⟨by omega, hi⟩
        rw [hins, Finset.card_insert_of_notMem (by simp; omega)]
    cases hf : f ⟨pos, hpos⟩
    · rw [hf] at hsplit
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsplit
      simp only [hsplit, ↓reduceIte] at evEqR
      have hpv : partialRankVal f ⟨pos, hpos⟩ = 0 :=
        (partialRankVal_eq_iff f ⟨pos, hpos⟩ 0).2.mp (by rw [partialRank1_apply, hf]; simp)
      rw [hpv]
      exact ⟨_, evalExpr_letIn evCur (evalExpr_ite_false evEq0
        (evalExpr_letIn evLetPrev (evalExpr_ite_true evEqR (by norm_num)
          (evC env2 0 (Nat.two_pow_pos w)))))⟩
    · rw [hf] at hsplit
      simp only [↓reduceIte] at hsplit
      have hne_rk : rank1 f pos ≠ rank1 f (pos - 1) := by omega
      simp only [hne_rk, ↓reduceIte] at evEqR
      have hpv : partialRankVal f ⟨pos, hpos⟩ = rank1 f pos :=
        ((partialRankVal_eq_iff f ⟨pos, hpos⟩ (rank1 f pos)).1.mp
          (by rw [partialRank1_apply, hf]; simp)).2
      rw [hpv]
      exact ⟨_, evalExpr_letIn evCur (evalExpr_ite_false evEq0
        (evalExpr_letIn evLetPrev (evalExpr_ite_false evEqR
          (evV (env := env2) (v := regD8) (val := rank1 f pos)
            (by dsimp only [env2, env1]; simp [regD8, regD9]) hcur_w))))⟩

end Papers.arxiv_1811_01248
