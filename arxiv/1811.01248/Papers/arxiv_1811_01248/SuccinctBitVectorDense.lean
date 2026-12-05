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

public import Papers.arxiv_1811_01248.SuccinctBitVectorDenseRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regime-1 Dense Succinct Bitvector: Constant-Time Word-RAM `select` and Existence Theorem

This module completes the Regime-1 dense succinct bitvector by defining the fixed closed Word-RAM
expression `denseSelectExpr`, proving exact `O(1)` Word-RAM evaluation correctness for `select1`,
and packaging the full Regime-1 theorem `dense_bitvector_exists` (`rank`, `partialRank`, and
`select` in universal constant Word-RAM steps inside any outer bit-arena `enc`).

## Main definitions

* `Papers.arxiv_1811_01248.denseSelectExpr`: fixed `RamExpr` computing `selPos f k`.

## Main results

* `Papers.arxiv_1811_01248.evalExpr_denseSelectExpr`: exact `O(1)` evaluation of
  `denseSelectExpr`.
* `Papers.arxiv_1811_01248.dense_bitvector_exists`: Regime-1 succinct bitvector existence
  theorem with explicit quantitative bit-length and universal constant step bounds.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

private def regG : ℕ := 44
private def regSelIsSp : ℕ := 45
private def regSelSt : ℕ := 46
private def regSelIdx : ℕ := 47
private def regSpArr : ℕ := 48
private def regDnTr : ℕ := 49

private def regD0 : ℕ := 50
private def regD1 : ℕ := 51
private def regD2 : ℕ := 52
private def regD3 : ℕ := 53
private def regD4 : ℕ := 54
private def regD5 : ℕ := 55
private def regD6 : ℕ := 56
private def regD7 : ℕ := 57
private def regD8 : ℕ := 58

private def denseLoadSelDirs (body : RamExpr) : RamExpr :=
  RamExpr.letIn regG (eReadArr (.var regHdr) (.const 16) (.var regBptr))
    (RamExpr.letIn regSelIsSp
      (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 17) (.var regBptr)))
      (RamExpr.letIn regSelSt
        (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 18) (.var regBptr)))
        (RamExpr.letIn regSelIdx
          (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 19) (.var regBptr)))
          (RamExpr.letIn regSpArr
            (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 20) (.var regBptr)))
            (RamExpr.letIn regDnTr
              (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 21) (.var regBptr)))
              body)))))

private def denseSelectSbExpr : RamExpr :=
  RamExpr.letIn regD2
    (eReadArr (.var regTopOff) (.var regD0) (.var regBptr))
    (RamExpr.letIn regD3
      (eReadArr (.var regTopOff) (eAdd (.var regD0) (.const 1)) (.var regBptr))
      (RamExpr.letIn regStart (eMul (.var regD0) (.var regStop))
        (RamExpr.letIn regSpan (.var regStop)
          (RamExpr.letIn regOff (eAdd (.var regBlocks) (.var regD2))
            (RamExpr.letIn regLen (eSub (.var regD3) (.var regD2))
              (RamExpr.letIn regCnt (eReadArr (.var regTopCnt) (.var regD0) (.var regBptr))
                (RamExpr.letIn regArg
                  (eSub (.var regDenseArg)
                    (eReadArr (.var regTopRank) (.var regD0) (.var regBptr)))
                  (descendSelectExpr denseDepth))))))))

private def denseSelectDenseBranchExpr : RamExpr :=
  RamExpr.letIn regD2 (eReadArr (.var regSelSt) (.var regD0) (.var regBptr))
    (RamExpr.letIn regD3
      (eSub (.var regDenseArg) (eReadArr (.var regTopRank) (.var regD2) (.var regBptr)))
      (RamExpr.letIn regD4 (eMul (.var regR) (.var regBcnt))
        (RamExpr.letIn regD5
          (eAdd (.var regDnTr)
            (eMul (.var regD1)
              (eMul (eAdd (eAdd (.const 1) (.var regR)) (eMul (.var regR) (.var regR)))
                (.var regD4))))
          (RamExpr.letIn regD6
            (eReadArr (.var regTpred)
              (eAdd (eShl (.readBits (.var regD5) (.var regD4)) (.var regBcnt)) (.var regD3))
              (.var regBcnt))
            (RamExpr.letIn regD7
              (eReadArr (.var regTpred)
                (eAdd (eShl (.readBits (eAdd (.var regD5)
                  (eMul (eAdd (.const 1) (.var regD6)) (.var regD4))) (.var regD4))
                  (.var regBcnt)) (.var regD3))
                (.var regBcnt))
              (RamExpr.letIn regD8
                (eReadArr (.var regTpred)
                  (eAdd (eShl (.readBits (eAdd (.var regD5)
                    (eMul (eAdd (eAdd (eAdd (.const 1) (.var regR))
                      (eMul (.var regD6) (.var regR))) (.var regD7)) (.var regD4)))
                    (.var regD4)) (.var regBcnt)) (.var regD3))
                  (.var regBcnt))
                (RamExpr.letIn regD0
                  (eAdd (eAdd (eAdd (.var regD2)
                    (eMul (.var regD6) (eMul (.var regR) (.var regR))))
                    (eMul (.var regD7) (.var regR))) (.var regD8))
                  denseSelectSbExpr)))))))

private def denseSelectLargeBody : RamExpr :=
  RamExpr.letIn regD0 (eDiv (eSub (.var regDenseArg) (.const 1)) (.var regG))
    (RamExpr.letIn regD1 (eReadArr (.var regSelIdx) (.var regD0) (.var regBptr))
      (.ite (.eq (eReadArr (.var regSelIsSp) (.var regD0) (.var regBptr)) (.const 1))
        (RamExpr.letIn regD2 (eMod (eSub (.var regDenseArg) (.const 1)) (.var regG))
          (eReadArr (.var regSpArr) (eAdd (eMul (.var regD1) (.var regG)) (.var regD2))
            (.var regBptr)))
        denseSelectDenseBranchExpr))

/-- Fixed Word-RAM expression computing `selPos f k` on `encodeDense M_ref f`. -/
def denseSelectExpr : RamExpr :=
  denseLoadHdr
    (.ite (.eq (.var regTag) (.const 1))
      (RamExpr.letIn regD0
        (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const 3) (.var regBptr)))
        (eReadArr (.var regD0) (.var regDenseArg) (.var regBptr)))
      (denseLoadLargeTreeEnv (denseLoadSelDirs denseSelectLargeBody)))

private theorem evalExpr_denseLoadSelDirs {w n M_ref S_work : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {base : ℕ} {f : Fin n → Bool}
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeDenseLarge (Nat.log 2 M_ref) f))
    (lay : DenseLargeLayout enc base (Nat.log 2 M_ref) f)
    (hDT : DenseTreeEnv w n (Nat.log 2 M_ref) enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) env)
    (eBase : env regDenseBase = base)
    (eBptr : env regBptr = (mkDenseParams (Nat.log 2 M_ref)).B_ptr)
    (eHdr : env regHdr = base + denseHb n)
    {body : RamExpr} {res : ℕ}
    (hbody : ∀ env',
      DenseTreeEnv w n (Nat.log 2 M_ref) enc (base + lay.offPred) (base + lay.offRank)
        (base + lay.offSel) env' →
      (∀ v < 44, env' v = env v) →
      env' regG = (mkDenseParams (Nat.log 2 M_ref)).G →
      env' regSelIsSp = base + lay.offSelIsSparse →
      env' regSelSt = base + lay.offSelStartSb →
      env' regSelIdx = base + lay.offSelDataIdx →
      env' regSpArr = base + lay.offSparseArr →
      env' regDnTr = base + lay.offDenseTrees →
      ∃ t, evalExpr w enc S_work scratch text env' body = some (res, t)) :
    ∃ t, evalExpr w enc S_work scratch text env (denseLoadSelDirs body) = some (res, t) := by
  let L := Nat.log 2 M_ref
  let p := mkDenseParams L
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hBw : p.B_ptr ≤ w := largeBptr_le_w hL hMpos hMn hw
  have h24_lt : 24 < 2 ^ w := by
    have : 2 ^ 26 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := hDT.hLw; omega)
    omega
  obtain ⟨_, _, _, _, _, _, _, _, hG_B, hlen_B⟩ :=
    largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
  have hbase_le_enc : base + (encodeDenseLarge L f).length ≤ enc.length := hs.le_length
  have hbase_lt : base < 2 ^ w := by omega
  have hoff := lay.hoff_le
  let hdrList := [0, n, p.r, p.B_cnt, p.B_off, p.b_max, p.c_max, p.S_top, 2 ^ (L / 5),
    lay.offPred, lay.offRank, lay.offSel, lay.offTopRank, lay.offTopCnt, lay.offTopOff,
    lay.offBlocks, p.G, lay.offSelIsSparse, lay.offSelStartSb, lay.offSelDataIdx,
    lay.offSparseArr, lay.offDenseTrees, 0, 0]
  have hA : ∀ {e : ℕ → ℕ} {i : ℕ} (hi : i < hdrList.length),
      e regDenseBase = base → e regHdr = base + denseHb n → e regBptr = p.B_ptr →
      hdrList[i] ≤ (encodeDenseLarge L f).length →
      ∃ t, evalExpr w enc S_work scratch text e
        (eAdd (.var regDenseBase) (eReadArr (.var regHdr) (.const i) (.var regBptr))) =
        some (base + hdrList[i], t) := by
    intro e i hi eBa eH eB hle
    have hltB : hdrList[i] < 2 ^ p.B_ptr :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 16)) hlen_B.le)
    obtain ⟨t, ht⟩ := evalHdrWord eH eB lay.hhdr hi hltB hBw henc
      (lt_trans (by dsimp [hdrList] at hi; omega) h24_lt)
    exact ⟨_, evalExpr_eAdd (evalDenseVar eBa hbase_lt) ht (by omega)⟩
  obtain ⟨_, ev16⟩ := evalHdrWord (S_work := S_work) (scratch := scratch) (text := text)
    eHdr eBptr lay.hhdr (idx := 16) (by simp) hG_B hBw henc
    (lt_trans (by norm_num) h24_lt)
  set e1 := Function.update env regG p.G
  have he1 : ∀ v < 44, e1 v = env v := fun v hv =>
    Function.update_of_ne (fun h => by subst h; revert hv; decide) _ _
  obtain ⟨_, ev17⟩ := hA (e := e1) (i := 17) (by simp [hdrList])
    (by rw [he1 regDenseBase (by decide)]; exact eBase)
    (by rw [he1 regHdr (by decide)]; exact eHdr)
    (by rw [he1 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.2.1
  set e2 := Function.update e1 regSelIsSp (base + lay.offSelIsSparse)
  have he2 : ∀ v < 44, e2 v = env v := fun v hv => by
    dsimp only [e2]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he1 v hv
  obtain ⟨_, ev18⟩ := hA (e := e2) (i := 18) (by simp [hdrList])
    (by rw [he2 regDenseBase (by decide)]; exact eBase)
    (by rw [he2 regHdr (by decide)]; exact eHdr)
    (by rw [he2 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.2.2.1
  set e3 := Function.update e2 regSelSt (base + lay.offSelStartSb)
  have he3 : ∀ v < 44, e3 v = env v := fun v hv => by
    dsimp only [e3]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he2 v hv
  obtain ⟨_, ev19⟩ := hA (e := e3) (i := 19) (by simp [hdrList])
    (by rw [he3 regDenseBase (by decide)]; exact eBase)
    (by rw [he3 regHdr (by decide)]; exact eHdr)
    (by rw [he3 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.2.2.2.1
  set e4 := Function.update e3 regSelIdx (base + lay.offSelDataIdx)
  have he4 : ∀ v < 44, e4 v = env v := fun v hv => by
    dsimp only [e4]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he3 v hv
  obtain ⟨_, ev20⟩ := hA (e := e4) (i := 20) (by simp [hdrList])
    (by rw [he4 regDenseBase (by decide)]; exact eBase)
    (by rw [he4 regHdr (by decide)]; exact eHdr)
    (by rw [he4 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.2.2.2.2.1
  set e5 := Function.update e4 regSpArr (base + lay.offSparseArr)
  have he5 : ∀ v < 44, e5 v = env v := fun v hv => by
    dsimp only [e5]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he4 v hv
  obtain ⟨_, ev21⟩ := hA (e := e5) (i := 21) (by simp [hdrList])
    (by rw [he5 regDenseBase (by decide)]; exact eBase)
    (by rw [he5 regHdr (by decide)]; exact eHdr)
    (by rw [he5 regBptr (by decide)]; exact eBptr) hoff.2.2.2.2.2.2.2.2.2.2.2
  set e6 := Function.update e5 regDnTr (base + lay.offDenseTrees)
  have he6 : ∀ v < 44, e6 v = env v := fun v hv => by
    dsimp only [e6]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact he5 v hv
  have hDT6 : DenseTreeEnv w n L enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) e6 :=
    ((((((hDT.update_ge (v := regG) (val := p.G) (by decide)).update_ge
      (v := regSelIsSp) (val := base + lay.offSelIsSparse) (by decide)).update_ge
      (v := regSelSt) (val := base + lay.offSelStartSb) (by decide)).update_ge
      (v := regSelIdx) (val := base + lay.offSelDataIdx) (by decide)).update_ge
      (v := regSpArr) (val := base + lay.offSparseArr) (by decide)).update_ge
      (v := regDnTr) (val := base + lay.offDenseTrees) (by decide))
  obtain ⟨_, evB⟩ := hbody e6 hDT6 he6
    (by dsimp only [e6, e5, e4, e3, e2, e1, p, L]
        simp [regG, regDnTr, regSpArr, regSelIdx, regSelSt, regSelIsSp])
    (by dsimp only [e6, e5, e4, e3, e2]
        simp [regSelIsSp, regDnTr, regSpArr, regSelIdx, regSelSt])
    (by dsimp only [e6, e5, e4, e3]; simp [regSelSt, regDnTr, regSpArr, regSelIdx])
    (by dsimp only [e6, e5, e4]; simp [regSelIdx, regDnTr, regSpArr])
    (by dsimp only [e6, e5]; simp [regSpArr, regDnTr])
    (by simp [e6])
  exact ⟨_, evalExpr_letIn ev16 (evalExpr_letIn ev17 (evalExpr_letIn ev18
    (evalExpr_letIn ev19 (evalExpr_letIn ev20 (evalExpr_letIn ev21 evB)))))⟩

private theorem denseSel_k_rel_lt_Bcnt {L k_rel : ℕ} (hL : denseThresholdL ≤ L)
    (hk : k_rel ≤ (mkDenseParams L).G + (mkDenseParams L).S_top) :
    k_rel < 2 ^ (mkDenseParams L).B_cnt := by
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hS_le := denseParams_S_top_le L
  have hG_eq := mkDenseParams_G L
  have hG_le : L ^ 3 ≤ L ^ 22 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hLlt := lt_two_pow_log_succ L
  have h22 : L ^ 22 < 2 ^ (22 * (Nat.log 2 L + 1)) := by
    calc L ^ 22 < (2 ^ (Nat.log 2 L + 1)) ^ 22 := Nat.pow_lt_pow_left hLlt (by norm_num)
      _ = 2 ^ (22 * (Nat.log 2 L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow : 2 * 2 ^ (22 * (Nat.log 2 L + 1)) ≤ 2 ^ (mkDenseParams L).B_cnt := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [mkDenseParams_B_cnt]; omega)
  omega

private theorem evalExpr_denseSelPredStep {w L S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {e : ℕ → ℕ} {eOff : RamExpr} {off tOff k_rel offPred : ℕ} {vals : List ℕ}
    (hL : denseThresholdL ≤ L) (hBc_le_w : (mkDenseParams L).B_cnt ≤ w)
    (hrBc_le_w : (mkDenseParams L).r * (mkDenseParams L).B_cnt ≤ w)
    (henc : enc.length + 16 < 2 ^ w) (hpred : HasSlice enc offPred (tablePred (mkDenseParams L)))
    (hk_rel_lt_B : k_rel < 2 ^ (mkDenseParams L).B_cnt) (hk_rel_w : k_rel < 2 ^ w)
    (evO : evalExpr w enc S_work scratch text e eOff = some (off, tOff))
    (eD4 : e regD4 = (mkDenseParams L).r * (mkDenseParams L).B_cnt)
    (eBc : e regBcnt = (mkDenseParams L).B_cnt) (eD3 : e regD3 = k_rel)
    (eTp : e regTpred = offPred)
    (hsV : HasSlice enc off (encodeArray (mkDenseParams L).B_cnt vals))
    (hlenV : vals.length = (mkDenseParams L).r)
    (hbV : ∀ v ∈ vals, v < 2 ^ (mkDenseParams L).B_cnt) :
    ∃ t, evalExpr w enc S_work scratch text e
      (eReadArr (.var regTpred)
        (eAdd (eShl (.readBits eOff (.var regD4)) (.var regBcnt)) (.var regD3))
        (.var regBcnt)) =
      some (predSearch (mkDenseParams L).r (mkDenseParams L).B_cnt
        (packArray (mkDenseParams L).B_cnt vals) k_rel, t) := by
  let p := mkDenseParams L
  let evV := @evalDenseVar w S_work enc scratch text
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hBc_w : p.B_cnt < 2 ^ w := lt_of_le_of_lt hBc_le_w Nat.lt_two_pow_self
  have hrBc_w : p.r * p.B_cnt < 2 ^ w := lt_of_le_of_lt hrBc_le_w Nat.lt_two_pow_self
  have hTpred_w : offPred < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hpred.le_length (by omega))
  have hlenA : (encodeArray p.B_cnt vals).length = p.r * p.B_cnt := by
    rw [length_encodeArray, hlenV]
  have hoff_le : off + p.r * p.B_cnt ≤ enc.length := by
    have := hsV.le_length; rwa [hlenA] at this
  have hreadP : readBits enc off (p.r * p.B_cnt) = packArray p.B_cnt vals := by
    have h1 := hsV.readBits_eq (off := 0) (len := p.r * p.B_cnt) (by rw [Nat.zero_add, hlenA])
    simp only [Nat.add_zero] at h1
    rw [h1, ← hlenV, readBits_encodeArray_all p.B_cnt vals hbV]
  have evP : evalExpr w enc S_work scratch text e (.readBits eOff (.var regD4)) =
      some (packArray p.B_cnt vals, tOff + 1 + 1) := by
    have h := evalExpr_readBits evO (evV eD4 hrBc_w) hrBc_le_w hoff_le
    rwa [hreadP] at h
  set P := packArray p.B_cnt vals
  have hP_lt : P < 2 ^ (p.r * p.B_cnt) := by
    have := packArray_lt p.B_cnt vals hbV; rwa [hlenV] at this
  have hpow : 2 ^ ((p.r + 1) * p.B_cnt) = 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
  have hkey_lt : P * 2 ^ p.B_cnt + k_rel < 2 ^ ((p.r + 1) * p.B_cnt) := by
    rw [hpow]
    have h1 : P * 2 ^ p.B_cnt + 2 ^ p.B_cnt ≤ 2 ^ (p.r * p.B_cnt) * 2 ^ p.B_cnt := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ p.B_cnt) hP_lt
    exact lt_of_lt_of_le (Nat.add_lt_add_left hk_rel_lt_B _) h1
  have hkey_mul_le : (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt + p.B_cnt ≤ (tablePred p).length := by
    rw [length_tablePred]
    have h1 : (P * 2 ^ p.B_cnt + k_rel + 1) * p.B_cnt ≤ 2 ^ ((p.r + 1) * p.B_cnt) * p.B_cnt :=
      Nat.mul_le_mul_right _ hkey_lt
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have htp_end : offPred + (tablePred p).length ≤ enc.length := hpred.le_length
  have hBc_pos : 0 < p.B_cnt := by rw [mkDenseParams_B_cnt]; omega
  have hP_shl_w : P * 2 ^ p.B_cnt < 2 ^ w := by
    have h1 : P * 2 ^ p.B_cnt ≤ (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hBc_pos)
    omega
  have hkey_w : P * 2 ^ p.B_cnt + k_rel < 2 ^ w := by
    have h1 : P * 2 ^ p.B_cnt + k_rel ≤ (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt :=
      Nat.le_mul_of_pos_right _ hBc_pos
    omega
  have evKey := evalExpr_eAdd (evalExpr_eShl evP (evV eBc hBc_w) hP_shl_w) (evV eD3 hk_rel_w) hkey_w
  have hreadPred : readBits enc (offPred + (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt) p.B_cnt =
      predSearch p.r p.B_cnt P k_rel := by
    rw [hpred.readBits_eq hkey_mul_le, readBits_tablePred hL hP_lt hk_rel_lt_B]
  have hpos_end : offPred + (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt + p.B_cnt ≤ enc.length := by
    rw [Nat.add_assoc]; exact (Nat.add_le_add_left hkey_mul_le offPred).trans htp_end
  have haddr_w : offPred + (P * 2 ^ p.B_cnt + k_rel) * p.B_cnt < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hpos_end (by omega))
  obtain ⟨tRes, evRes⟩ := evalExpr_eReadArr (evV eTp hTpred_w) evKey
    (evV eBc hBc_w) hBc_le_w hpos_end haddr_w
  exact ⟨tRes, by rw [hreadPred] at evRes; exact evRes⟩

private theorem evalExpr_denseSelectSbExpr {w n M_ref S_work : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {base k : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (lay : DenseLargeLayout enc base (Nat.log 2 M_ref) f)
    (hDT : DenseTreeEnv w n (Nat.log 2 M_ref) enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) env)
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f)
    (eArg : env regDenseArg = k) (eBptr : env regBptr = (mkDenseParams (Nat.log 2 M_ref)).B_ptr)
    (eTopRank : env regTopRank = base + lay.offTopRank)
    (eTopCnt : env regTopCnt = base + lay.offTopCnt)
    (eTopOff : env regTopOff = base + lay.offTopOff)
    (eBlocks : env regBlocks = base + lay.offBlocks)
    (eD0 : env regD0 = selPos f k / (mkDenseParams (Nat.log 2 M_ref)).S_top) :
    ∃ t, evalExpr w enc S_work scratch text env denseSelectSbExpr = some (selPos f k, t) := by
  let L := Nat.log 2 M_ref
  let p := mkDenseParams L
  let Q := denseNumQ p n
  let sb := selPos f k / p.S_top
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hBw : p.B_ptr ≤ w := largeBptr_le_w hL hMpos hMn hw
  have hB_lt : p.B_ptr < 2 ^ w := lt_of_le_of_lt hBw Nat.lt_two_pow_self
  have h2B : 2 ^ p.B_ptr < 2 ^ w := two_pow_largeBptr_lt_two_pow_w hL hMpos hMn hw
  have hr_pos : 0 < p.r := denseParams_r_pos hL
  have hS_pos : 0 < p.S_top := by rw [mkDenseParams_S_top]; exact Nat.pow_pos hr_pos
  obtain ⟨hn_B, _, _, _, _, _, hS_B, _, _, hlen_B⟩ :=
    largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
  have hS_w : p.S_top < 2 ^ w := lt_trans hS_B h2B
  have hpop_le_n : popcount f ≤ n := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hk_w : k < 2 ^ w := lt_of_le_of_lt (hk2.trans hpop_le_n) hDT.hn
  have henc_lt_w : enc.length < 2 ^ w := by omega
  have hsb_lt_Q : sb < Q := by
    dsimp only [Q, sb]; rw [denseNumQ_eq]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (selPos_lt f hk1 hk2).le)
  have hsb_w : sb < 2 ^ w :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (selPos_lt f hk1 hk2).le) hDT.hn
  have hsb1_w : sb + 1 < 2 ^ w :=
    lt_of_le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (selPos_lt f hk1 hk2)) hDT.hn
  have htopRank_w : base + lay.offTopRank < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.htopRank.le_length henc_lt_w)
  have htopCnt_w : base + lay.offTopCnt < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.htopCnt.le_length henc_lt_w)
  have htopOff_w : base + lay.offTopOff < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.htopOff.le_length henc_lt_w)
  have hblocks_w : base + lay.offBlocks < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hblocks.le_length henc_lt_w)
  let sbTrees := (List.range Q).map fun j => encodeSubtree p f denseDepth (j * p.S_top)
  set off0 := ((sbTrees.take sb).map List.length).sum
  set off1 := ((sbTrees.take (sb + 1)).map List.length).sum
  have hsum_le_tot : ∀ t ≤ Q, ((sbTrees.take t).map List.length).sum ≤ sbTrees.flatten.length := by
    intro t _
    have hlen : ((sbTrees.take t).map List.length).sum = (sbTrees.take t).flatten.length := by
      simp [List.length_flatten]
    rw [hlen]
    have hcat := congrArg (List.length ∘ List.flatten) (List.take_append_drop t sbTrees)
    simp only [Function.comp_apply, List.flatten_append, List.length_append] at hcat
    exact hcat ▸ Nat.le_add_right _ _
  have hbl_le_B : sbTrees.flatten.length < 2 ^ p.B_ptr := by
    have h1 : sbTrees.flatten.length ≤ (encodeDenseLarge L f).length := by
      rw [length_encodeDenseLarge_eq L f]
      exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 16)) hlen_B.le)
  obtain ⟨_, evOff0⟩ := evalReadArrSlice (env := env)
    (evV eTopOff htopOff_w) (evV eD0 hsb_w) (evV eBptr hB_lt) lay.htopOff
    (by simp only [List.length_map, List.length_range]; exact Nat.lt_succ_of_lt hsb_lt_Q)
    (by simp only [List.getElem_map, List.getElem_range]
        exact lt_of_le_of_lt (hsum_le_tot sb hsb_lt_Q.le) hbl_le_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evOff0
  set eK := Function.update env regD2 off0
  obtain ⟨_, evOff1⟩ := evalReadArrSlice (env := eK)
    (evV (v := regTopOff) (val := base + lay.offTopOff)
      (by dsimp only [eK]; rw [Function.update_of_ne (by decide)]; exact eTopOff) htopOff_w)
    (evalExpr_eAdd
      (evV (v := regD0) (val := sb)
        (by dsimp only [eK]; rw [Function.update_of_ne (by decide)]; exact eD0) hsb_w)
      (evC eK 1 (Nat.one_lt_two_pow (by omega))) hsb1_w)
    (evV (v := regBptr) (val := p.B_ptr)
      (by dsimp only [eK]; rw [Function.update_of_ne (by decide)]; exact eBptr) hB_lt)
    lay.htopOff
    (by simp only [List.length_map, List.length_range]; exact Nat.succ_lt_succ hsb_lt_Q)
    (by simp only [List.getElem_map, List.getElem_range]
        exact lt_of_le_of_lt (hsum_le_tot (sb + 1) hsb_lt_Q) hbl_le_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evOff1
  set eL := Function.update eK regD3 off1
  have hoff0_w : off0 < 2 ^ w :=
    lt_trans (lt_of_le_of_lt (hsum_le_tot sb hsb_lt_Q.le) hbl_le_B) h2B
  have hoff1_w : off1 < 2 ^ w :=
    lt_trans (lt_of_le_of_lt (hsum_le_tot (sb + 1) hsb_lt_Q) hbl_le_B) h2B
  have hdiff_len : off1 - off0 = (encodeSubtree p f denseDepth (sb * p.S_top)).length := by
    have hsb_len : sb < sbTrees.length := by
      simp only [sbTrees, List.length_map, List.length_range]; exact hsb_lt_Q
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
      (by simp only [List.length_map, List.length_range]; exact hsb_lt_Q)
    simpa only [List.getElem_map, List.getElem_range] using hg
  have hstart_le : sb * p.S_top ≤ selPos f k := Nat.div_mul_le_self _ _
  have hstart_w : sb * p.S_top < 2 ^ w :=
    lt_trans (lt_of_le_of_lt hstart_le (selPos_lt f hk1 hk2)) hDT.hn
  have hpL : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eL v = env v := fun v hv => by
    dsimp only [eL, eK]
    rw [Function.update_of_ne (fun h => by subst h; revert hv; decide),
      Function.update_of_ne (fun h => by subst h; revert hv; decide)]
  have evStart := evalExpr_eMul
    (evV (env := eL) (v := regD0) (val := sb)
      (by rw [hpL regD0 (by decide)]; exact eD0) hsb_w)
    (evV (env := eL) (v := regStop) (val := p.S_top)
      (by rw [hpL regStop (by decide)]; exact hDT.eStop) hS_w) hstart_w
  set eM := Function.update eL regStart (sb * p.S_top)
  have hpM : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eM v = env v := fun v hv => by
    dsimp only [eM]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpL v hv
  have evSpan := evV (env := eM) (v := regStop) (val := p.S_top)
    (by rw [hpM regStop (by decide)]; exact hDT.eStop) hS_w
  set eN := Function.update eM regSpan p.S_top
  have hpN : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eN v = env v := fun v hv => by
    dsimp only [eN]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpM v hv
  have hnodeOff_w : base + lay.offBlocks + off0 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hchild_sl.le_length henc_lt_w)
  have evOff := evalExpr_eAdd
    (evV (env := eN) (v := regBlocks) (val := base + lay.offBlocks)
      (by rw [hpN regBlocks (by decide)]; exact eBlocks) hblocks_w)
    (evV (env := eN) (v := regD2) (val := off0)
      (by dsimp only [eN, eM, eL, eK]
          repeat (rw [Function.update_of_ne (by decide)])
          rw [Function.update_self]) hoff0_w) hnodeOff_w
  set eO := Function.update eN regOff (base + lay.offBlocks + off0)
  have hpO : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eO v = env v := fun v hv => by
    dsimp only [eO]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpN v hv
  have evLen := evalExpr_eSub
    (evV (env := eO) (v := regD3) (val := off1)
      (by dsimp only [eO, eN, eM, eL]
          repeat (rw [Function.update_of_ne (by decide)])
          rw [Function.update_self]) hoff1_w)
    (evV (env := eO) (v := regD2) (val := off0)
      (by dsimp only [eO, eN, eM, eL, eK]
          repeat (rw [Function.update_of_ne (by decide)])
          rw [Function.update_self]) hoff0_w)
  set eP := Function.update eO regLen (off1 - off0)
  have hpP : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eP v = env v := fun v hv => by
    dsimp only [eP]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpO v hv
  have hcnt_B : slicePopcount f (sb * p.S_top) p.S_top < 2 ^ p.B_ptr :=
    lt_of_le_of_lt ((slicePopcount_le_min f _ _).trans
      ((min_le_right _ _).trans (Nat.sub_le _ _))) hn_B
  obtain ⟨_, evCnt⟩ := evalReadArrSlice (env := eP)
    (evV (v := regTopCnt) (val := base + lay.offTopCnt)
      (by rw [hpP regTopCnt (by decide)]; exact eTopCnt) htopCnt_w)
    (evV (v := regD0) (val := sb)
      (by rw [hpP regD0 (by decide)]; exact eD0) hsb_w)
    (evV (v := regBptr) (val := p.B_ptr)
      (by rw [hpP regBptr (by decide)]; exact eBptr) hB_lt)
    lay.htopCnt (by simp only [List.length_map, List.length_range]; exact hsb_lt_Q)
    (by simp only [List.getElem_map, List.getElem_range]; exact hcnt_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evCnt
  set eQ := Function.update eP regCnt (slicePopcount f (sb * p.S_top) p.S_top)
  have hpQ : ∀ v, v < 20 ∨ (40 ≤ v ∧ v < 52) → eQ v = env v := fun v hv => by
    dsimp only [eQ]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpP v hv
  have hsbRank_B : slicePopcount f 0 (sb * p.S_top) < 2 ^ p.B_ptr :=
    lt_of_le_of_lt ((slicePopcount_le_min f _ _).trans
      ((min_le_right _ _).trans (Nat.sub_le _ _))) hn_B
  obtain ⟨_, evSbRk⟩ := evalReadArrSlice (env := eQ)
    (evV (v := regTopRank) (val := base + lay.offTopRank)
      (by rw [hpQ regTopRank (by decide)]; exact eTopRank) htopRank_w)
    (evV (v := regD0) (val := sb)
      (by rw [hpQ regD0 (by decide)]; exact eD0) hsb_w)
    (evV (v := regBptr) (val := p.B_ptr)
      (by rw [hpQ regBptr (by decide)]; exact eBptr) hB_lt)
    lay.htopRank (by simp only [List.length_map, List.length_range]; exact hsb_lt_Q)
    (by simp only [List.getElem_map, List.getElem_range]; exact hsbRank_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evSbRk
  have evKIn := evalExpr_eSub
    (evV (env := eQ) (v := regDenseArg) (val := k)
      (by rw [hpQ regDenseArg (by decide)]; exact eArg) hk_w)
    evSbRk
  set kIn := k - slicePopcount f 0 (sb * p.S_top)
  set eR := Function.update eQ regArg kIn
  have hDT_R := ((((((((hDT.update_ge (v := regD2) (val := off0) (by decide)).update_ge
    (v := regD3) (val := off1) (by decide)).update_ge
    (v := regStart) (val := sb * p.S_top) (by decide)).update_ge
    (v := regSpan) (val := p.S_top) (by decide)).update_ge
    (v := regOff) (val := base + lay.offBlocks + off0) (by decide)).update_ge
    (v := regLen) (val := off1 - off0) (by decide)).update_ge
    (v := regCnt) (val := slicePopcount f (sb * p.S_top) p.S_top) (by decide)).update_ge
    (v := regArg) (val := kIn) (by decide))
  have hsbRank_lt_k : slicePopcount f 0 (sb * p.S_top) < k :=
    slicePopcount_lt_of_le_selPos f hk1 hk2 hstart_le
  have hk_le_next : k ≤ slicePopcount f 0 ((sb + 1) * p.S_top) :=
    le_slicePopcount_of_selPos_lt f hk1 hk2 (by
      have h1 : selPos f k < sb * p.S_top + p.S_top := Nat.lt_div_mul_add (a := selPos f k) hS_pos
      rw [Nat.add_mul, Nat.one_mul]; exact h1)
  have hsplitSb : slicePopcount f 0 ((sb + 1) * p.S_top) =
      slicePopcount f 0 (sb * p.S_top) + slicePopcount f (sb * p.S_top) p.S_top := by
    rw [Nat.add_mul, Nat.one_mul, slicePopcount_split, Nat.zero_add]
  have hkIn_ge : 1 ≤ kIn := by omega
  have hkIn_le : kIn ≤ slicePopcount f (sb * p.S_top) (p.r ^ denseDepth) := by
    have hS : p.r ^ denseDepth = p.S_top := (mkDenseParams_S_top L).symm
    rw [hS]; omega
  obtain ⟨xSb, hxSb, _, evDesc⟩ := evalExpr_descendSelectExpr f denseDepth hDT_R
    le_rfl (by have := selPos_lt f hk1 hk2; omega) hkIn_ge hkIn_le hchild_sl
    (by repeat (rw [Function.update_of_ne (by decide)])
        rw [Function.update_self])
    (by repeat (rw [Function.update_of_ne (by decide)])
        rw [Function.update_self]; simpa using mkDenseParams_S_top L)
    (by repeat (rw [Function.update_of_ne (by decide)])
        rw [Function.update_self])
    (by repeat (rw [Function.update_of_ne (by decide)])
        rw [Function.update_self]; simpa using hdiff_len)
    (by rw [Function.update_of_ne (by decide), Function.update_self]
        simpa using congrArg (slicePopcount f (sb * p.S_top)) (mkDenseParams_S_top L))
    (by simp)
  have hpos_eq : sb * p.S_top + xSb.val = selPos f k := by
    obtain ⟨xSb', hxSb', hxFull⟩ :=
      select1_bitSlice f (sb * p.S_top) (p.r ^ denseDepth) kIn hkIn_ge hkIn_le
    have hxSame : xSb' = xSb := Option.some.inj (hxSb'.symm.trans hxSb)
    subst hxSame
    have hsum : slicePopcount f 0 (sb * p.S_top) + kIn = k := by omega
    rw [hsum] at hxFull
    have hsel := select1_eq_some_selPos f hk1 hk2
    have heq := Option.some.inj (hxFull.symm.trans hsel)
    exact congrArg Fin.val heq
  rw [hpos_eq] at evDesc
  exact ⟨_, evalExpr_letIn evOff0 (evalExpr_letIn evOff1 (evalExpr_letIn evStart
    (evalExpr_letIn evSpan (evalExpr_letIn evOff (evalExpr_letIn evLen
      (evalExpr_letIn evCnt (evalExpr_letIn evKIn evDesc)))))))⟩

private theorem evalExpr_denseSelectDenseBranchExpr {w n M_ref S_work : ℕ} {enc : List Bool}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {base k : ℕ} (f : Fin n → Bool)
    (hL : denseThresholdL ≤ Nat.log 2 M_ref) (hMpos : 0 < M_ref)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (lay : DenseLargeLayout enc base (Nat.log 2 M_ref) f)
    (hDT : DenseTreeEnv w n (Nat.log 2 M_ref) enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) env)
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f)
    (hspF : isSparseSelBlock (mkDenseParams (Nat.log 2 M_ref)) f
      ((k - 1) / (mkDenseParams (Nat.log 2 M_ref)).G) = false)
    (eArg : env regDenseArg = k) (eBptr : env regBptr = (mkDenseParams (Nat.log 2 M_ref)).B_ptr)
    (eTopRank : env regTopRank = base + lay.offTopRank)
    (eTopCnt : env regTopCnt = base + lay.offTopCnt)
    (eTopOff : env regTopOff = base + lay.offTopOff)
    (eBlocks : env regBlocks = base + lay.offBlocks)
    (eSelSt : env regSelSt = base + lay.offSelStartSb)
    (eDnTr : env regDnTr = base + lay.offDenseTrees)
    (eD0 : env regD0 = (k - 1) / (mkDenseParams (Nat.log 2 M_ref)).G)
    (eD1 : env regD1 = selBlockDataIdx (mkDenseParams (Nat.log 2 M_ref)) f
      ((k - 1) / (mkDenseParams (Nat.log 2 M_ref)).G)) :
    ∃ t, evalExpr w enc S_work scratch text env denseSelectDenseBranchExpr =
      some (selPos f k, t) := by
  let L := Nat.log 2 M_ref
  let p := mkDenseParams L
  let Q := denseNumQ p n
  let evV := @evalDenseVar w S_work enc scratch text
  let evC := @evalDenseConst w S_work enc scratch text
  have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hBw : p.B_ptr ≤ w := largeBptr_le_w hL hMpos hMn hw
  have hB_lt : p.B_ptr < 2 ^ w := lt_of_le_of_lt hBw Nat.lt_two_pow_self
  have h2B : 2 ^ p.B_ptr < 2 ^ w := two_pow_largeBptr_lt_two_pow_w hL hMpos hMn hw
  have hG_pos : 0 < p.G := by rw [mkDenseParams_G]; positivity
  obtain ⟨hn_B, hr_B, hBc_B, _, _, _, _, _, _, _⟩ :=
    largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
  have hpop_le_n : popcount f ≤ n := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hk_w : k < 2 ^ w := lt_of_le_of_lt (hk2.trans hpop_le_n) hDT.hn
  have henc_lt_w : enc.length < 2 ^ w := by omega
  set b := (k - 1) / p.G
  set dataIdx := selBlockDataIdx p f b
  have hb_lt : b < denseNumSelBlocks p f := by
    rw [denseNumSelBlocks_eq]; dsimp only [b]
    have hlt : k - 1 + p.G ≤ popcount f + p.G - 1 := by omega
    have h1 : (k - 1) / p.G + 1 = (k - 1 + p.G) / p.G := (Nat.add_div_right (k - 1) hG_pos).symm
    have h2 := Nat.div_le_div_right (c := p.G) hlt
    omega
  have hb_w : b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hdataIdx_w : dataIdx < 2 ^ w := by
    have hlt := (denseSelBlocks_getElem_dataIdx p f hb_lt hspF).1
    have hle := length_denseSelBlocks_le p f
    have hnum : denseNumSelBlocks p f ≤ n := by
      rw [denseNumSelBlocks_eq]
      have h1 : popcount f + p.G - 1 < (popcount f + 1) * p.G := by
        rw [Nat.add_mul, Nat.one_mul]
        have : popcount f ≤ popcount f * p.G := Nat.le_mul_of_pos_right _ hG_pos
        omega
      have h2 : (popcount f + p.G - 1) / p.G < popcount f + 1 :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      omega
    exact lt_trans (lt_of_lt_of_le hlt (hle.trans hnum)) hDT.hn
  have hkLo : b * p.G + 1 ≤ k := by
    have h1 := Nat.div_mul_le_self (k - 1) p.G; dsimp [b]; omega
  have hkHi : k ≤ min ((b + 1) * p.G) (popcount f) := by
    rw [le_min_iff]
    have h1 := Nat.lt_div_mul_add (a := k - 1) hG_pos
    rw [Nat.add_mul, Nat.one_mul]; exact ⟨by dsimp [b]; omega, hk2⟩
  obtain ⟨hbase_lt_k, hk_rel_le, hsb0_le_sb, hd_lt, hi₀_lt, hi₁_lt, hi₂_lt,
    hsb_eq, hpred0, hpred1, hpred2⟩ := denseSelTree_pred_digits hL f hb_lt hspF hkLo hkHi
  set sb₀ := selBlockStartSb p f b
  set baseRank := slicePopcount f 0 (sb₀ * p.S_top)
  set k_rel := k - baseRank
  set sb := selPos f k / p.S_top
  set d := sb - sb₀
  set i₀ := d / p.r ^ 2
  set i₁ := (d / p.r) % p.r
  set i₂ := d % p.r
  have hsb0_lt_Q : sb₀ < Q := by
    dsimp only [Q]; rw [denseNumQ_eq]; have := selBlock_mono_bounds p f hb_lt hG_pos; omega
  have hsb0_B : sb₀ < 2 ^ p.B_ptr :=
    lt_of_le_of_lt ((selBlock_mono_bounds p f hb_lt hG_pos).1.trans
      ((selBlock_mono_bounds p f hb_lt hG_pos).2.trans (Nat.div_le_self _ _))) hn_B
  have hsb0_w : sb₀ < 2 ^ w := lt_trans hsb0_B h2B
  have hsb_w : sb < 2 ^ w :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (selPos_lt f hk1 hk2).le) hDT.hn
  have hselSt_w : base + lay.offSelStartSb < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hselStartSb.le_length henc_lt_w)
  have hdnTr_w : base + lay.offDenseTrees < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.hdenseTrees.le_length henc_lt_w)
  have htopRank_w : base + lay.offTopRank < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt lay.htopRank.le_length henc_lt_w)
  have hBc_le_w : p.B_cnt ≤ w := by
    have : p.B_cnt ≤ p.B_ptr := by rw [mkDenseParams_B_cnt, mkDenseParams_B_ptr]; omega
    omega
  have hr_w : p.r < 2 ^ w := lt_trans hr_B h2B
  have hBc_w : p.B_cnt < 2 ^ w := lt_trans hBc_B h2B
  have hrBc_le_w : p.r * p.B_cnt ≤ w := by
    have h1 : (p.r + 1) * p.B_cnt ≤ L / 4 := denseParams_pred_bits_le hL
    have h2 : p.r * p.B_cnt ≤ (p.r + 1) * p.B_cnt := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have := hDT.hLw; omega
  have hrBc_w : p.r * p.B_cnt < 2 ^ w := lt_of_le_of_lt hrBc_le_w Nat.lt_two_pow_self
  obtain ⟨_, evSb0⟩ := evalReadArrSlice (env := env)
    (evV eSelSt hselSt_w) (evV eD0 hb_w) (evV eBptr hB_lt) lay.hselStartSb
    (by simp only [List.length_map, List.length_range]; exact hb_lt)
    (by simp only [List.getElem_map, List.getElem_range]; exact hsb0_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evSb0
  set eC := Function.update env regD2 sb₀
  have hpC : ∀ v < 52, eC v = env v := fun v hv =>
    Function.update_of_ne (fun h => by subst h; revert hv; decide) _ _
  have hbaseRank_B : baseRank < 2 ^ p.B_ptr :=
    lt_of_le_of_lt ((slicePopcount_le_min f _ _).trans
      ((min_le_right _ _).trans (Nat.sub_le _ _))) hn_B
  obtain ⟨_, evBaseRk⟩ := evalReadArrSlice (env := eC)
    (evV (v := regTopRank) (val := base + lay.offTopRank)
      (by rw [hpC regTopRank (by decide)]; exact eTopRank) htopRank_w)
    (evV (v := regD2) (by simp [eC]) hsb0_w)
    (evV (v := regBptr) (val := p.B_ptr) (by rw [hpC regBptr (by decide)]; exact eBptr) hB_lt)
    lay.htopRank (by simp only [List.length_map, List.length_range]; exact hsb0_lt_Q)
    (by simp only [List.getElem_map, List.getElem_range]; exact hbaseRank_B) hBw henc
  simp only [List.getElem_map, List.getElem_range] at evBaseRk
  have evKrel := evalExpr_eSub
    (evV (env := eC) (v := regDenseArg) (val := k)
      (by rw [hpC regDenseArg (by decide)]; exact eArg) hk_w) evBaseRk
  set eD := Function.update eC regD3 k_rel
  have hpD : ∀ v < 52, eD v = env v := fun v hv => by
    dsimp only [eD]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpC v hv
  have evRBc := evalExpr_eMul
    (evV (env := eD) (v := regR) (val := p.r) (by rw [hpD regR (by decide)]; exact hDT.eR) hr_w)
    (evV (env := eD) (v := regBcnt) (val := p.B_cnt)
      (by rw [hpD regBcnt (by decide)]; exact hDT.eBcnt) hBc_w) hrBc_w
  set eE := Function.update eD regD4 (p.r * p.B_cnt)
  have hpE : ∀ v < 52, eE v = env v := fun v hv => by
    dsimp only [eE]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpD v hv
  have htree_sl := hasSlice_denseSelBlock_tree p f hb_lt hspF lay.hdenseTrees
  have htree_end : base + lay.offDenseTrees + dataIdx * denseSelTreeBits p +
      denseSelTreeBits p ≤ enc.length := by
    have := htree_sl.le_length; rwa [length_encodeDenseSelTree] at this
  have hr2_w : p.r * p.r < 2 ^ w := by
    have h1 : p.r * p.r ≤ L := by rw [← sq]; exact denseParams_r_sq_le L
    exact lt_of_le_of_lt (h1.trans hDT.hLw) Nat.lt_two_pow_self
  have h1rr_w : 1 + p.r + p.r * p.r < 2 ^ w := by
    have h1 : 1 + p.r + p.r * p.r ≤ 3 * L := by
      have hsq : p.r ^ 2 ≤ L := denseParams_r_sq_le L
      have : p.r ≤ L := (Nat.le_self_pow (by norm_num : 2 ≠ 0) p.r).trans hsq
      rw [sq] at hsq; omega
    have h2 : 3 * L < 2 ^ L := by
      have hlin := linear200_le_two_pow_half (k := L) (by omega)
      exact lt_of_lt_of_le (show 3 * L < 2 ^ (L / 2) by omega)
        (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self L 2))
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hDT.hLw))
  have htreeBits_eq : (1 + p.r + p.r * p.r) * (p.r * p.B_cnt) = denseSelTreeBits p := by
    rw [denseSelTreeBits_eq, sq]
  have htreeBits_w : denseSelTreeBits p < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_le_of_lt htree_end henc_lt_w)
  have hmulTree_w : dataIdx * denseSelTreeBits p < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_left _ _)
      (lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt htree_end henc_lt_w))
  set treeOff := base + lay.offDenseTrees + dataIdx * denseSelTreeBits p
  have htreeOff_w : treeOff < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt htree_end henc_lt_w)
  have evTreeOff : ∃ t, evalExpr w enc S_work scratch text eE
      (eAdd (.var regDnTr)
        (eMul (.var regD1)
          (eMul (eAdd (eAdd (.const 1) (.var regR)) (eMul (.var regR) (.var regR)))
            (.var regD4)))) = some (treeOff, t) := by
    have evR_E := evV (env := eE) (v := regR) (val := p.r)
      (by rw [hpE regR (by decide)]; exact hDT.eR) hr_w
    have ev1r := evalExpr_eAdd (evC eE 1 (Nat.one_lt_two_pow (by omega))) evR_E
      (lt_of_le_of_lt (Nat.le_add_right _ _) h1rr_w)
    have evrr := evalExpr_eMul evR_E evR_E hr2_w
    have ev1rr := evalExpr_eAdd ev1r evrr h1rr_w
    have evTB := evalExpr_eMul ev1rr (evV (env := eE) (v := regD4) (by simp [eE]) hrBc_w)
      (by rw [htreeBits_eq]; exact htreeBits_w)
    rw [htreeBits_eq] at evTB
    have evMulD := evalExpr_eMul
      (evV (env := eE) (v := regD1) (val := dataIdx)
        (by rw [hpE regD1 (by decide)]; exact eD1) hdataIdx_w) evTB hmulTree_w
    exact ⟨_, evalExpr_eAdd
      (evV (env := eE) (v := regDnTr) (val := base + lay.offDenseTrees)
        (by rw [hpE regDnTr (by decide)]; exact eDnTr) hdnTr_w) evMulD htreeOff_w⟩
  obtain ⟨_, evTreeOff⟩ := evTreeOff
  set eF := Function.update eE regD5 treeOff
  have hpF : ∀ v < 52, eF v = env v := fun v hv => by
    dsimp only [eF]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpE v hv
  have hk_rel_lt_B : k_rel < 2 ^ p.B_cnt := denseSel_k_rel_lt_Bcnt hL hk_rel_le
  have hk_rel_w : k_rel < 2 ^ w :=
    lt_trans hk_rel_lt_B (lt_trans (Nat.pow_lt_pow_right (by norm_num)
      (by rw [mkDenseParams_B_cnt, mkDenseParams_B_ptr]; omega)) h2B)
  obtain ⟨_, evI0⟩ := evalExpr_denseSelPredStep hL hBc_le_w hrBc_le_w henc lay.hpred
    hk_rel_lt_B hk_rel_w (evV (env := eF) (v := regD5) (by simp [eF]) htreeOff_w)
    (by dsimp only [eF, eE, p, L]; simp [regD4, regD5])
    (by rw [hpF regBcnt (by decide)]; exact hDT.eBcnt)
    (by dsimp only [eF, eE, eD]; simp [regD3, regD5, regD4])
    (by rw [hpF regTpred (by decide)]; exact hDT.eTpred)
    (hasSlice_encodeDenseSelTree_lvl0 p f sb₀ htree_sl)
    (by simp only [List.length_map, List.length_range]; rfl)
    (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨j, _, rfl⟩
      exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
  rw [hpred0] at evI0
  set eG := Function.update eF regD6 i₀
  have hpG : ∀ v < 52, eG v = env v := fun v hv => by
    dsimp only [eG]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpF v hv
  have hi₀_w : i₀ < 2 ^ w := lt_trans hi₀_lt hr_w
  have hsl1 := hasSlice_encodeDenseSelTree_lvl1 p f sb₀ hi₀_lt htree_sl
  have h1i0_le_rr : 1 + i₀ ≤ 1 + p.r + p.r ^ 2 :=
    (Nat.add_le_add_left hi₀_lt.le 1).trans (Nat.le_add_right _ _)
  have h1i0_w : (1 + i₀) * (p.r * p.B_cnt) < 2 ^ w := by
    have h1 : (1 + i₀) * (p.r * p.B_cnt) ≤ denseSelTreeBits p := by
      rw [denseSelTreeBits_eq]; exact Nat.mul_le_mul_right _ h1i0_le_rr
    exact lt_of_le_of_lt h1 htreeBits_w
  have hoff1_tree_w : treeOff + (1 + i₀) * (p.r * p.B_cnt) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hsl1.le_length henc_lt_w)
  have h1i0_add_w : 1 + i₀ < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left hi₀_lt.le 1) (lt_of_le_of_lt (Nat.le_add_right _ _) h1rr_w)
  have evOff1Tree := evalExpr_eAdd
    (evV (env := eG) (v := regD5) (val := treeOff)
      (by dsimp only [eG, eF]; simp [regD5, regD6]) htreeOff_w)
    (evalExpr_eMul
      (evalExpr_eAdd (evC eG 1 (Nat.one_lt_two_pow (by omega)))
        (evV (env := eG) (v := regD6) (by simp [eG]) hi₀_w) h1i0_add_w)
      (evV (env := eG) (v := regD4) (val := p.r * p.B_cnt)
        (by dsimp only [eG, eF, eE]; simp [regD4, regD6, regD5]) hrBc_w) h1i0_w) hoff1_tree_w
  obtain ⟨_, evI1⟩ := evalExpr_denseSelPredStep hL hBc_le_w hrBc_le_w henc lay.hpred
    hk_rel_lt_B hk_rel_w evOff1Tree
    (by dsimp only [eG, eF, eE, p, L]; simp [regD4, regD6, regD5])
    (by rw [hpG regBcnt (by decide)]; exact hDT.eBcnt)
    (by dsimp only [eG, eF, eE, eD]; simp [regD3, regD6, regD5, regD4])
    (by rw [hpG regTpred (by decide)]; exact hDT.eTpred)
    hsl1 (by simp only [List.length_map, List.length_range]; rfl)
    (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨j, _, rfl⟩
      exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
  rw [hpred1] at evI1
  set eH := Function.update eG regD7 i₁
  have hpH : ∀ v < 52, eH v = env v := fun v hv => by
    dsimp only [eH]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpG v hv
  have hi₁_w : i₁ < 2 ^ w := lt_trans hi₁_lt hr_w
  have hsl2 := hasSlice_encodeDenseSelTree_lvl2 p f sb₀ hi₀_lt hi₁_lt htree_sl
  have hidx2_le : 1 + p.r + i₀ * p.r + i₁ < 1 + p.r + p.r * p.r := by
    have h1 : i₀ * p.r + p.r ≤ p.r * p.r := by
      have := Nat.mul_le_mul_right p.r hi₀_lt; rwa [Nat.succ_mul] at this
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi₁_lt _)
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 _)
  have h2off_w : (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt) < 2 ^ w := by
    have h1 : (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt) ≤ denseSelTreeBits p := by
      rw [denseSelTreeBits_eq, sq]; exact Nat.mul_le_mul_right _ hidx2_le.le
    exact lt_of_le_of_lt h1 htreeBits_w
  have hoff2_tree_w : treeOff + (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt hsl2.le_length henc_lt_w)
  have evOff2Tree : ∃ t, evalExpr w enc S_work scratch text eH
      (eAdd (.var regD5)
        (eMul (eAdd (eAdd (eAdd (.const 1) (.var regR))
          (eMul (.var regD6) (.var regR))) (.var regD7)) (.var regD4))) =
      some (treeOff + (1 + p.r + i₀ * p.r + i₁) * (p.r * p.B_cnt), t) := by
    have evR_H := evV (env := eH) (v := regR) (val := p.r)
      (by rw [hpH regR (by decide)]; exact hDT.eR) hr_w
    have ev1r := evalExpr_eAdd (evC eH 1 (Nat.one_lt_two_pow (by omega))) evR_H
      (lt_of_le_of_lt (Nat.le_add_right _ _) h1rr_w)
    have hi0r_le : i₀ * p.r ≤ p.r * p.r := Nat.mul_le_mul_right p.r hi₀_lt.le
    have evi0r := evalExpr_eMul
      (evV (env := eH) (v := regD6) (val := i₀)
        (by dsimp only [eH, eG]; simp [regD6, regD7]) hi₀_w) evR_H (lt_of_le_of_lt hi0r_le hr2_w)
    have evs1 := evalExpr_eAdd ev1r evi0r (lt_of_le_of_lt (Nat.add_le_add_left hi0r_le _) h1rr_w)
    have evs2 := evalExpr_eAdd evs1 (evV (env := eH) (v := regD7) (by simp [eH]) hi₁_w)
      (lt_trans hidx2_le h1rr_w)
    have evm := evalExpr_eMul evs2
      (evV (env := eH) (v := regD4) (val := p.r * p.B_cnt)
        (by dsimp only [eH, eG, eF, eE]; simp [regD4, regD7, regD6, regD5]) hrBc_w) h2off_w
    exact ⟨_, evalExpr_eAdd
      (evV (env := eH) (v := regD5) (val := treeOff)
        (by dsimp only [eH, eG, eF]; simp [regD5, regD7, regD6]) htreeOff_w) evm hoff2_tree_w⟩
  obtain ⟨_, evOff2Tree⟩ := evOff2Tree
  obtain ⟨_, evI2⟩ := evalExpr_denseSelPredStep hL hBc_le_w hrBc_le_w henc lay.hpred
    hk_rel_lt_B hk_rel_w evOff2Tree
    (by dsimp only [eH, eG, eF, eE, p, L]; simp [regD4, regD7, regD6, regD5])
    (by rw [hpH regBcnt (by decide)]; exact hDT.eBcnt)
    (by dsimp only [eH, eG, eF, eE, eD]; simp [regD3, regD7, regD6, regD5, regD4])
    (by rw [hpH regTpred (by decide)]; exact hDT.eTpred)
    hsl2 (by simp only [List.length_map, List.length_range]; rfl)
    (fun v hv => by
      simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨j, _, rfl⟩
      exact denseSelRelCnt_lt_two_pow_B_cnt hL f sb₀ _)
  rw [hpred2] at evI2
  set eI := Function.update eH regD8 i₂
  have hpI : ∀ v < 52, eI v = env v := fun v hv => by
    dsimp only [eI]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpH v hv
  have hi₂_w : i₂ < 2 ^ w := lt_trans hi₂_lt hr_w
  have evSb : ∃ t, evalExpr w enc S_work scratch text eI
      (eAdd (eAdd (eAdd (.var regD2)
        (eMul (.var regD6) (eMul (.var regR) (.var regR))))
        (eMul (.var regD7) (.var regR))) (.var regD8)) = some (sb, t) := by
    have hsb_ge2 : sb₀ + i₀ * p.r ^ 2 + i₁ * p.r ≤ sb := by rw [hsb_eq]; exact Nat.le_add_right _ _
    have hsb_ge1 : sb₀ + i₀ * p.r ^ 2 ≤ sb := (Nat.le_add_right _ _).trans hsb_ge2
    have hi0rr_w : i₀ * (p.r * p.r) < 2 ^ w := by
      rw [← sq]; exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans hsb_ge1) hsb_w
    have hs1_w : sb₀ + i₀ * (p.r * p.r) < 2 ^ w := by
      rw [← sq]; exact lt_of_le_of_lt hsb_ge1 hsb_w
    have hi1r_w : i₁ * p.r < 2 ^ w :=
      lt_of_le_of_lt ((Nat.le_add_left _ _).trans hsb_ge2) hsb_w
    have hs2_w : sb₀ + i₀ * (p.r * p.r) + i₁ * p.r < 2 ^ w := by
      rw [← sq]; exact lt_of_le_of_lt hsb_ge2 hsb_w
    have evR_I := evV (env := eI) (v := regR) (val := p.r)
      (by rw [hpI regR (by decide)]; exact hDT.eR) hr_w
    have evrr := evalExpr_eMul evR_I evR_I hr2_w
    have evi0rr := evalExpr_eMul
      (evV (env := eI) (v := regD6) (val := i₀)
        (by dsimp only [eI, eH, eG]; simp [regD6, regD8, regD7]) hi₀_w) evrr hi0rr_w
    have evs1 := evalExpr_eAdd
      (evV (env := eI) (v := regD2) (val := sb₀)
        (by dsimp only [eI, eH, eG, eF, eE, eD, eC]
            simp [regD2, regD8, regD7, regD6, regD5, regD4, regD3]) hsb0_w) evi0rr hs1_w
    have evi1r := evalExpr_eMul
      (evV (env := eI) (v := regD7) (val := i₁)
        (by dsimp only [eI, eH]; simp [regD7, regD8]) hi₁_w) evR_I hi1r_w
    have evs2 := evalExpr_eAdd evs1 evi1r hs2_w
    have evs3 := evalExpr_eAdd evs2 (evV (env := eI) (v := regD8) (by simp [eI]) hi₂_w)
      (by rw [← sq, ← hsb_eq]; exact hsb_w)
    rw [← sq, ← hsb_eq] at evs3
    exact ⟨_, evs3⟩
  obtain ⟨_, evSb⟩ := evSb
  set eJ := Function.update eI regD0 sb
  have hpJ : ∀ v < 50, eJ v = env v := fun v hv => by
    dsimp only [eJ]; rw [Function.update_of_ne (fun h => by subst h; revert hv; decide)]
    exact hpI v (by omega)
  have hDT_J : DenseTreeEnv w n L enc (base + lay.offPred) (base + lay.offRank)
      (base + lay.offSel) eJ :=
    ((((((((hDT.update_ge (v := regD2) (val := sb₀) (by decide)).update_ge
      (v := regD3) (val := k_rel) (by decide)).update_ge
      (v := regD4) (val := p.r * p.B_cnt) (by decide)).update_ge
      (v := regD5) (val := treeOff) (by decide)).update_ge
      (v := regD6) (val := i₀) (by decide)).update_ge
      (v := regD7) (val := i₁) (by decide)).update_ge
      (v := regD8) (val := i₂) (by decide)).update_ge
      (v := regD0) (val := sb) (by decide))
  obtain ⟨_, evDescSb⟩ := evalExpr_denseSelectSbExpr f hL hMpos hm_le hMn hn_le hw henc lay hDT_J
    hk1 hk2
    (by rw [hpJ regDenseArg (by decide)]; exact eArg)
    (by rw [hpJ regBptr (by decide)]; exact eBptr)
    (by rw [hpJ regTopRank (by decide)]; exact eTopRank)
    (by rw [hpJ regTopCnt (by decide)]; exact eTopCnt)
    (by rw [hpJ regTopOff (by decide)]; exact eTopOff)
    (by rw [hpJ regBlocks (by decide)]; exact eBlocks)
    (by simp [eJ, sb]; rfl)
  exact ⟨_, evalExpr_letIn evSb0 (evalExpr_letIn evKrel
    (evalExpr_letIn evRBc (evalExpr_letIn evTreeOff (evalExpr_letIn evI0
      (evalExpr_letIn evI1 (evalExpr_letIn evI2 (evalExpr_letIn evSb evDescSb)))))))⟩

/-- Exact `O(1)` Word-RAM evaluation of `denseSelectExpr`. -/
theorem evalExpr_denseSelectExpr {w n M_ref S_work : ℕ} {enc : List Bool} {scratch : ℕ → ℕ}
    {text : List ℕ} {env : ℕ → ℕ} {base k : ℕ} (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18)
    (hw : 64 * (n + 16) ^ 4 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeDense M_ref f))
    (hk1 : 1 ≤ k) (hk2 : k ≤ popcount f)
    (eArg : env regDenseArg = k) (eBase : env regDenseBase = base)
    (eHb : env regDenseHb = denseHb n) :
    ∃ t, evalExpr w enc S_work scratch text env denseSelectExpr = some (selPos f k, t) := by
  have hw1 : 1 ≤ w := by
    have : 2 ^ 1 ≤ 2 ^ w := le_trans (by norm_num : 2 ≤ 64 * 16 ^ 4)
      (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
  have hhb_w : denseHb n ≤ w := denseHb_le_w hw
  have hpop_le_n : popcount f ≤ n := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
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
    have h3_lt_w : 3 < 2 ^ w := by
      have : 2 ^ 2 < 2 ^ w := lt_of_lt_of_le (by norm_num : 4 < 64 * 16 ^ 4)
        (le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : 16 ≤ n + 16) 4)) hw)
      omega
    exact evalExpr_denseLoadHdr eBase eHb lay.hbptr lay.hhdr (by simp) h1_lt_B hhb_w hBw henc
      (fun env1 hpres eBptr eHdr eTag => by
        have evTag := evV eTag (lt_trans h1_lt_B (two_pow_smallBptr_lt_two_pow_w hw))
        have evEq := evalExpr_eq hw1 evTag (evC env1 1 (Nat.one_lt_two_pow (by omega)))
        simp only [List.cons_append, List.getElem_cons_zero, ↓reduceIte] at evEq
        have hoffS_lt : denseHb n + (denseHeaderLen + n) * smallBptr n < 2 ^ smallBptr n := by
          have h1 : denseHb n + (denseHeaderLen + n) * smallBptr n ≤
              (encodeDenseSmall f).length := by
            rw [length_encodeDenseSmall]
            have hle := Nat.mul_le_mul_right (smallBptr n)
              (show denseHeaderLen + n ≤ denseHeaderLen + n + popcount f + 1 by omega)
            omega
          omega
        obtain ⟨_, evOff⟩ := evalHdrWord eHdr eBptr lay.hhdr (idx := 3) (by simp) hoffS_lt hBw
          henc h3_lt_w
        have evBase1 := evV (env := env1) (v := regDenseBase) (val := base)
          (by rw [hpres regDenseBase (by decide)]; exact eBase) hbase_lt
        have hoffS_w : base + (denseHb n + (denseHeaderLen + n) * smallBptr n) < 2 ^ w := by
          have := lay.hsel.le_length; omega
        have evOffAbs := evalExpr_eAdd evBase1 evOff hoffS_w
        set env2 := Function.update env1 regD0
          (base + (denseHb n + (denseHeaderLen + n) * smallBptr n))
        have hk_w : k < 2 ^ w := by
          have h4 : n + 16 ≤ (n + 16) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        have hsel_B : selPos f k < 2 ^ smallBptr n := by
          have hlt := selPos_lt f hk1 hk2
          have hBpos : 1 ≤ smallBptr n := by
            by_contra h0; have hz : smallBptr n = 0 := by omega
            rw [hz, pow_zero] at hlen_lt; omega
          have h1 : n ≤ (encodeDenseSmall f).length := by
            rw [length_encodeDenseSmall]
            have := Nat.le_mul_of_pos_right (denseHeaderLen + n + popcount f + 1) hBpos
            omega
          omega
        have hadd_assoc : base + (denseHb n + (denseHeaderLen + n) * smallBptr n) =
            base + denseHb n + (denseHeaderLen + n) * smallBptr n := by omega
        obtain ⟨_, evRes⟩ := evalReadArrSlice (env := env2)
          (evV (v := regD0) (by simp [env2, hadd_assoc]) (by omega))
          (evV (v := regDenseArg) (val := k)
            (by trans env1 regDenseArg
                · dsimp only [env2]; rw [Function.update_of_ne (by decide)]
                rw [hpres regDenseArg (by decide)]; exact eArg) hk_w)
          (evV (v := regBptr) (val := smallBptr n)
            (by trans env1 regBptr
                · dsimp only [env2]; rw [Function.update_of_ne (by decide)]
                exact eBptr) hB_lt)
          lay.hsel (by simp; omega) (by simp [hsel_B]) hBw henc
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
    have hLge : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hL
    have hG_pos : 0 < p.G := by rw [mkDenseParams_G]; positivity
    obtain ⟨hn_B, hr_B, hBc_B, _, _, _, hS_B, _, hG_B, hlen_B⟩ :=
      largeHdr_entries_lt f hL hMpos hm_le hMn hn_le
    exact evalExpr_denseLoadHdr eBase eHb lay.hbptr lay.hhdr (by simp) (Nat.two_pow_pos _)
      hhb_w hBw henc
      (fun env1 hpres eBptr eHdr eTag => by
        have evTag := evV eTag (Nat.two_pow_pos w)
        have evEq := evalExpr_eq hw1 evTag (evC env1 1 (Nat.one_lt_two_pow (by omega)))
        simp only [List.getElem_cons_zero, Nat.zero_ne_one, ↓reduceIte] at evEq
        obtain ⟨_, evL⟩ :=
          evalExpr_denseLoadLargeTreeEnv (S_work := S_work) (scratch := scratch) (text := text)
          hL hMpos hm_le hMn hn_le hw henc hs lay
          (by rw [hpres regDenseBase (by decide)]; exact eBase) eBptr eHdr
          (body := denseLoadSelDirs denseSelectLargeBody) (res := selPos f k)
          (fun env2 hDT2 hpres2 eTopRank eTopCnt eTopOff eBlocks =>
            evalExpr_denseLoadSelDirs (S_work := S_work) (scratch := scratch) (text := text)
              hL hMpos hm_le hMn hn_le hw henc hs lay hDT2
              (by rw [hpres2 regDenseBase (by decide), hpres regDenseBase (by decide)]; exact eBase)
              (by rw [hpres2 regBptr (by decide)]; exact eBptr)
              (by rw [hpres2 regHdr (by decide)]; exact eHdr)
              (body := denseSelectLargeBody) (res := selPos f k)
              (fun env3 hDT3 hpres3 eG eSelIsSp eSelSt eSelIdx eSpArr eDnTr => by
                have eArg3 : env3 regDenseArg = k := by
                  rw [hpres3 regDenseArg (by decide), hpres2 regDenseArg (by decide),
                    hpres regDenseArg (by decide)]; exact eArg
                have eBptr3 : env3 regBptr = p.B_ptr := by
                  rw [hpres3 regBptr (by decide), hpres2 regBptr (by decide)]; exact eBptr
                have eTopRank3 : env3 regTopRank = base + lay.offTopRank := by
                  rw [hpres3 regTopRank (by decide)]; exact eTopRank
                have eTopCnt3 : env3 regTopCnt = base + lay.offTopCnt := by
                  rw [hpres3 regTopCnt (by decide)]; exact eTopCnt
                have eTopOff3 : env3 regTopOff = base + lay.offTopOff := by
                  rw [hpres3 regTopOff (by decide)]; exact eTopOff
                have eBlocks3 : env3 regBlocks = base + lay.offBlocks := by
                  rw [hpres3 regBlocks (by decide)]; exact eBlocks
                have hk_w : k < 2 ^ w := lt_of_le_of_lt (hk2.trans hpop_le_n) hDT3.hn
                have hG_w : p.G < 2 ^ w := lt_trans hG_B h2B
                set b := (k - 1) / p.G
                have hb_lt : b < denseNumSelBlocks p f := by
                  rw [denseNumSelBlocks_eq]; dsimp only [b]
                  have hlt : k - 1 + p.G ≤ popcount f + p.G - 1 := by omega
                  have h1 : (k - 1) / p.G + 1 = (k - 1 + p.G) / p.G :=
                    (Nat.add_div_right (k - 1) hG_pos).symm
                  have h2 := Nat.div_le_div_right (c := p.G) hlt
                  omega
                have hb_w : b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
                have evB := evalExpr_eDiv
                  (evalExpr_eSub (evV eArg3 hk_w)
                    (evC env3 1 (Nat.one_lt_two_pow (by omega))))
                  (evV eG hG_w)
                set eA := Function.update env3 regD0 b
                set dataIdx := selBlockDataIdx p f b
                have hdataIdx_lt_B : dataIdx < 2 ^ p.B_ptr := by
                  cases hsp : isSparseSelBlock p f b
                  · have hlt := (denseSelBlocks_getElem_dataIdx p f hb_lt hsp).1
                    have hle := length_denseSelBlocks_le p f
                    have hnum : denseNumSelBlocks p f ≤ n := by
                      rw [denseNumSelBlocks_eq]
                      have h1 : popcount f + p.G - 1 < (popcount f + 1) * p.G := by
                        rw [Nat.add_mul, Nat.one_mul]
                        have : popcount f ≤ popcount f * p.G := Nat.le_mul_of_pos_right _ hG_pos
                        omega
                      have h2 : (popcount f + p.G - 1) / p.G < popcount f + 1 :=
                        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                      omega
                    exact lt_trans (lt_of_lt_of_le hlt hle) (lt_of_le_of_lt hnum hn_B)
                  · have hlt := (sparseSelBlocks_getElem_dataIdx p f hb_lt hsp).1
                    have hBpos : 1 ≤ p.B_ptr := by rw [mkDenseParams_B_ptr]; omega
                    have hmul_pos : 1 ≤ p.G * p.B_ptr := Nat.mul_pos hG_pos hBpos
                    have hlen_sp :
                        (sparseSelBlocks p f).length ≤ (encodeDenseLarge L f).length := by
                      have hle := Nat.le_mul_of_pos_right (sparseSelBlocks p f).length hmul_pos
                      have hle2 : (sparseSelBlocks p f).length * (p.G * p.B_ptr) ≤
                          (encodeDenseLarge L f).length := by
                        rw [length_encodeDenseLarge_eq L f]
                        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
                      exact hle.trans hle2
                    exact lt_trans (lt_of_lt_of_le hlt hlen_sp)
                      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 16)) hlen_B.le)
                have hdataIdx_w : dataIdx < 2 ^ w := lt_trans hdataIdx_lt_B h2B
                have henc_lt_w : enc.length < 2 ^ w := by omega
                have hselIdx_w : base + lay.offSelDataIdx < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_add_right _ _)
                    (lt_of_le_of_lt lay.hselDataIdx.le_length henc_lt_w)
                have hselIsSp_w : base + lay.offSelIsSparse < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_add_right _ _)
                    (lt_of_le_of_lt lay.hselIsSparse.le_length henc_lt_w)
                have hselSt_w : base + lay.offSelStartSb < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_add_right _ _)
                    (lt_of_le_of_lt lay.hselStartSb.le_length henc_lt_w)
                have hspArr_w : base + lay.offSparseArr < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_add_right _ _)
                    (lt_of_le_of_lt lay.hsparseArr.le_length henc_lt_w)
                have hdnTr_w : base + lay.offDenseTrees < 2 ^ w :=
                  lt_of_le_of_lt (Nat.le_add_right _ _)
                    (lt_of_le_of_lt lay.hdenseTrees.le_length henc_lt_w)
                obtain ⟨_, evDataIdx⟩ := evalReadArrSlice (env := eA)
                  (evV (v := regSelIdx) (val := base + lay.offSelDataIdx)
                    (by trans env3 regSelIdx; · dsimp only [eA]; simp [regSelIdx, regD0]
                        exact eSelIdx) hselIdx_w)
                  (evV (v := regD0) (by simp [eA]) hb_w)
                  (evV (v := regBptr) (val := p.B_ptr)
                    (by trans env3 regBptr
                        · dsimp only [eA]; rw [Function.update_of_ne (by decide)]
                        exact eBptr3) hB_lt)
                  lay.hselDataIdx
                  (by simp only [List.length_map, List.length_range]; exact hb_lt)
                  (by simp only [List.getElem_map, List.getElem_range]; exact hdataIdx_lt_B)
                  hBw henc
                simp only [List.getElem_map, List.getElem_range] at evDataIdx
                set eB := Function.update eA regD1 dataIdx
                have h1_lt_B : 1 < 2 ^ p.B_ptr :=
                  Nat.one_lt_two_pow (by rw [mkDenseParams_B_ptr]; omega)
                obtain ⟨_, evIsSp⟩ := evalReadArrSlice (env := eB)
                  (evV (v := regSelIsSp) (val := base + lay.offSelIsSparse)
                    (by trans env3 regSelIsSp
                        · dsimp only [eB, eA]; simp [regSelIsSp, regD1, regD0]
                        exact eSelIsSp) hselIsSp_w)
                  (evV (v := regD0) (val := b)
                    (by dsimp only [eB, eA]; simp [regD0, regD1]) hb_w)
                  (evV (v := regBptr) (val := p.B_ptr)
                    (by trans env3 regBptr
                        · dsimp only [eB, eA]; repeat (rw [Function.update_of_ne (by decide)])
                        exact eBptr3) hB_lt)
                  lay.hselIsSparse
                  (by simp only [List.length_map, List.length_range]; exact hb_lt)
                  (by simp only [List.getElem_map, List.getElem_range]
                      split_ifs <;> [exact h1_lt_B; exact Nat.two_pow_pos _]) hBw henc
                simp only [List.getElem_map, List.getElem_range] at evIsSp
                have evCond := evalExpr_eq hw1 evIsSp
                  (evC eB 1 (Nat.one_lt_two_pow (by omega)))
                unfold denseSelectLargeBody
                by_cases hsp : isSparseSelBlock p f b = true
                · have hsp' : isSparseSelBlock (mkDenseParams (Nat.log 2 M_ref)) f b = true := hsp
                  simp only [hsp', ↓reduceIte] at evCond
                  set j := (k - 1) % p.G
                  have hj_lt : j < p.G := Nat.mod_lt _ hG_pos
                  have hj_w : j < 2 ^ w := lt_trans hj_lt hG_w
                  have hk_eq : b * p.G + j + 1 = k := by
                    have h1 := Nat.div_add_mod (k - 1) p.G
                    rw [Nat.mul_comm] at h1; dsimp [b, j]; omega
                  have evJ := evalExpr_eMod
                    (evalExpr_eSub
                      (evV (env := eB) (v := regDenseArg) (val := k)
                        (by trans env3 regDenseArg
                            · dsimp only [eB, eA]; repeat (rw [Function.update_of_ne (by decide)])
                            exact eArg3) hk_w)
                      (evC eB 1 (Nat.one_lt_two_pow (by omega))))
                    (evV (env := eB) (v := regG) (val := p.G)
                      (by trans env3 regG; · dsimp only [eB, eA]; simp [regG, regD1, regD0]
                          exact eG) hG_w)
                  set eC := Function.update eB regD2 j
                  have hsp_sl := hasSlice_sparseSelBlock_entry p f hb_lt hsp lay.hsparseArr
                  have hsp_end : base + lay.offSparseArr + dataIdx * (p.G * p.B_ptr) +
                      p.G * p.B_ptr ≤ enc.length := by
                    have := hsp_sl.le_length; rwa [length_encodeArray, List.length_map,
                      List.length_range] at this
                  have hB_pos : 0 < p.B_ptr := by rw [mkDenseParams_B_ptr]; omega
                  have hidx_mul_lt : dataIdx * p.G < 2 ^ w := by
                    have : dataIdx * p.G ≤ dataIdx * (p.G * p.B_ptr) := by
                      rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hB_pos
                    omega
                  have hidx_add_lt : dataIdx * p.G + j < 2 ^ w := by
                    have h1 : (dataIdx * p.G + j) * p.B_ptr + p.B_ptr ≤
                        dataIdx * (p.G * p.B_ptr) + p.G * p.B_ptr := by
                      have : (j + 1) * p.B_ptr ≤ p.G * p.B_ptr := Nat.mul_le_mul_right _ hj_lt
                      have : (dataIdx * p.G + j) * p.B_ptr + p.B_ptr =
                          dataIdx * (p.G * p.B_ptr) + (j + 1) * p.B_ptr := by ring
                      omega
                    have h2 : dataIdx * p.G + j ≤ (dataIdx * p.G + j) * p.B_ptr :=
                      Nat.le_mul_of_pos_right _ hB_pos
                    omega
                  have haddr_le : base + lay.offSparseArr + (dataIdx * p.G + j) * p.B_ptr +
                      p.B_ptr ≤ enc.length := by
                    have h1 : (j + 1) * p.B_ptr ≤ p.G * p.B_ptr := Nat.mul_le_mul_right _ hj_lt
                    have h2 : (dataIdx * p.G + j) * p.B_ptr + p.B_ptr =
                        dataIdx * (p.G * p.B_ptr) + (j + 1) * p.B_ptr := by ring
                    omega
                  have hread := hasSlice_readBits_encodeArray hsp_sl (i := j) (by simp [hj_lt])
                    (by simp only [List.getElem_map, List.getElem_range, hk_eq]
                        exact lt_trans (selPos_lt f hk1 hk2) hn_B)
                  simp only [List.getElem_map, List.getElem_range, hk_eq] at hread
                  have haddr_eq : base + lay.offSparseArr + (dataIdx * p.G + j) * p.B_ptr =
                      base + lay.offSparseArr + dataIdx * (p.G * p.B_ptr) + j * p.B_ptr := by ring
                  obtain ⟨_, evRead⟩ := evalExpr_eReadArr
                    (evV (env := eC) (v := regSpArr) (val := base + lay.offSparseArr)
                      (by trans env3 regSpArr
                          · dsimp only [eC, eB, eA]; simp [regSpArr, regD2, regD1, regD0]
                          exact eSpArr) hspArr_w)
                    (evalExpr_eAdd
                      (evalExpr_eMul
                        (evV (env := eC) (v := regD1) (val := dataIdx)
                          (by dsimp only [eC, eB]; simp [regD1, regD2]) hdataIdx_w)
                        (evV (env := eC) (v := regG) (val := p.G)
                          (by trans env3 regG
                              · dsimp only [eC, eB, eA]; simp [regG, regD2, regD1, regD0]
                              exact eG) hG_w) hidx_mul_lt)
                      (evV (env := eC) (v := regD2) (by simp [eC]) hj_w) hidx_add_lt)
                    (evV (env := eC) (v := regBptr) (val := p.B_ptr)
                      (by trans env3 regBptr
                          · dsimp only [eC, eB, eA]; repeat (rw [Function.update_of_ne (by decide)])
                          exact eBptr3) hB_lt)
                    hBw haddr_le (by omega)
                  rw [haddr_eq, hread] at evRead
                  exact ⟨_, evalExpr_letIn evB (evalExpr_letIn evDataIdx
                    (evalExpr_ite_true evCond (by norm_num) (evalExpr_letIn evJ evRead)))⟩
                · have hspF : isSparseSelBlock p f b = false := by
                    cases h : isSparseSelBlock p f b <;> simp_all
                  have hspF' : isSparseSelBlock (mkDenseParams (Nat.log 2 M_ref)) f b = false :=
                    hspF
                  simp only [hspF', Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one] at evCond
                  have hDT_B : DenseTreeEnv w n L enc (base + lay.offPred) (base + lay.offRank)
                      (base + lay.offSel) eB :=
                    (hDT3.update_ge (v := regD0) (val := b) (by decide)).update_ge
                      (v := regD1) (val := dataIdx) (by decide)
                  have hpB : ∀ v < 50, eB v = env3 v := fun v hv => by
                    dsimp only [eB, eA]
                    rw [Function.update_of_ne (fun h => by subst h; revert hv; decide),
                      Function.update_of_ne (fun h => by subst h; revert hv; decide)]
                  obtain ⟨_, evDense⟩ := evalExpr_denseSelectDenseBranchExpr f hL hMpos hm_le hMn
                    hn_le hw henc lay hDT_B hk1 hk2 hspF
                    (by rw [hpB regDenseArg (by decide)]; exact eArg3)
                    (by rw [hpB regBptr (by decide)]; exact eBptr3)
                    (by rw [hpB regTopRank (by decide)]; exact eTopRank3)
                    (by rw [hpB regTopCnt (by decide)]; exact eTopCnt3)
                    (by rw [hpB regTopOff (by decide)]; exact eTopOff3)
                    (by rw [hpB regBlocks (by decide)]; exact eBlocks3)
                    (by rw [hpB regSelSt (by decide)]; exact eSelSt)
                    (by rw [hpB regDnTr (by decide)]; exact eDnTr)
                    (by dsimp only [eB, eA]; simp [regD0, regD1, b]; rfl)
                    (by simp [eB, dataIdx, b]; rfl)
                  exact ⟨_, evalExpr_letIn evB (evalExpr_letIn evDataIdx
                    (evalExpr_ite_false evCond evDense))⟩))
        exact ⟨_, evalExpr_ite_false evEq evL⟩)

/-! ## Regime-1 Dense Bitvector Existence Theorem -/

/-- Regime-1 dense succinct bitvector structure: every bitvector `f : Fin n → Bool` with
`popcount f ≤ M_ref ≤ n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18` has an encoding
`encodeDense M_ref f` occupying at most `log₂ C(n, popcount f) + 10^6 · M_ref ·
(log₂ (log₂ M_ref + 4))² / √(log₂ M_ref + 4) + denseSmallConst` bits, supporting `rank1`,
`partialRankVal`, and `select1` in universal constant Word-RAM steps inside any outer
bit-arena `enc`. -/
theorem dense_bitvector_exists {n M_ref : ℕ} (f : Fin n → Bool)
    (hm_le : popcount f ≤ M_ref) (hMn : M_ref ≤ n)
    (hn_le : n ≤ M_ref * (Nat.log 2 M_ref + 2) ^ 18) :
    let payload := encodeDense M_ref f
    ((payload.length : ℝ) ≤
      Real.logb 2 (Nat.choose n (popcount f) : ℝ) +
        1000000 * (M_ref : ℝ) * (Real.logb 2 ((Nat.log 2 M_ref : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 M_ref : ℝ) + 4) +
        (denseSmallConst : ℝ)) ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
      {env : ℕ → ℕ},
      64 * (n + 16) ^ 4 ≤ 2 ^ w → enc.length + 16 < 2 ^ w →
      HasSlice enc base payload →
      env regDenseBase = base → env regDenseHb = denseHb n →
      (∀ pos < n, env regDenseArg = pos →
        ∃ t ≤ denseRankExpr.stepBound,
          evalExpr w enc S_work scratch text env denseRankExpr = some (rank1 f pos, t)) ∧
      (∀ pos (hpos : pos < n), env regDenseArg = pos →
        ∃ t ≤ densePartialRankExpr.stepBound,
          evalExpr w enc S_work scratch text env densePartialRankExpr =
            some (partialRankVal f ⟨pos, hpos⟩, t)) ∧
      (∀ k, 1 ≤ k → k ≤ popcount f → env regDenseArg = k →
        ∃ t ≤ denseSelectExpr.stepBound,
          evalExpr w enc S_work scratch text env denseSelectExpr = some (selPos f k, t))) := by
  refine ⟨length_encodeDense_le f hm_le hn_le, ?_⟩
  intro w S_work base enc scratch text env hw henc hs eBase eHb
  refine ⟨?_, ?_, ?_⟩
  · intro pos hpos eArg
    obtain ⟨t, ht⟩ := evalExpr_denseRankExpr f hm_le hMn hn_le hw henc hs hpos eArg eBase eHb
    exact ⟨t, evalExpr_steps_le ht, ht⟩
  · intro pos hpos eArg
    obtain ⟨t, ht⟩ :=
      evalExpr_densePartialRankExpr f hm_le hMn hn_le hw henc hs hpos eArg eBase eHb
    exact ⟨t, evalExpr_steps_le ht, ht⟩
  · intro k hk1 hk2 eArg
    obtain ⟨t, ht⟩ :=
      evalExpr_denseSelectExpr f hm_le hMn hn_le hw henc hs hk1 hk2 eArg eBase eHb
    exact ⟨t, evalExpr_steps_le ht, ht⟩

end Papers.arxiv_1811_01248
