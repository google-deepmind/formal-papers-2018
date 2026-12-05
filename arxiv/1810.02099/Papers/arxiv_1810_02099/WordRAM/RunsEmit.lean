module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.NSV

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Run-Emission Pass (`runsEmitPassProg`) for Bannai et al. Runs Extraction

Given precomputed forward/reverse suffix arrays, inverse suffix arrays, LCP arrays, `O(1)` RMQ
structures, and an NSV table (`nsvLt` or `nsvGt`), scans `i = 0 .. n - 1`, queries forward and
backward `O(1)` LCE for `(i, j = nsv[i])`, and appends `(i - bwd, j + fwd - 1, j - i)` whenever
`2 * (j - i) ≤ (j + fwd) - (i - bwd)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Backward LCE guard (`i = 0` returns `0`) -/

private def bwdLceProg (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog ℕ :=
  let i := d.2.1; let j := d.2.2.1; let n := d.2.2.2
  if i = 0 then pure 0
  else lceQueryProg (d.1, (n - i, n - j))

private theorem clientState_bwdLceProg (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (bwdLceProg d) = s := by
  unfold bwdLceProg; dsimp only; split_ifs
  · exact clientState_pure _ _
  · exact clientState_lceQueryProg _ _

private theorem memoryCost_bwdLceProg_le (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    memoryCost (bwdLceProg d) s ≤ 25 := by
  unfold bwdLceProg; dsimp only; split_ifs
  · rw [memoryCost_pure]; omega
  · exact memoryCost_lceQueryProg_le _ _

private theorem bwdLceProg_spec {rmq : RMQMeta} {lcpBase rankBase i j n : ℕ} {x sa : List ℕ}
    {s : Memory.State} (hxlen : x.length = n) (hsa : IsSuffixArray x.reverse sa)
    (hrmq_v : RMQValid rmq s.mem) (hrmq_arr : rmq.arrBase = lcpBase + 1)
    (hrmq_n : rmq.n + 1 = n)
    (hlcp : ∀ k (hk : k < n),
      s.mem (lcpBase + k) =
        (lcpArray x.reverse sa)[k]'(by
          rw [length_lcpArray, hsa.length_eq, List.length_reverse]; omega))
    (hrank : ∀ r (hr : r < sa.length), s.mem (rankBase + sa[r]) = r)
    (hij : i < j) (hj : j < n) :
    (Memory.spec 0).clientResult s (bwdLceProg ((rmq, lcpBase, rankBase), (i, j, n))) =
      List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j)) := by
  unfold bwdLceProg; dsimp only
  by_cases hi0 : i = 0
  · subst hi0; rw [ite_eq_left rfl, clientResult_pure]
    rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]
    simp
  · rw [ite_eq_right hi0, hxlen]
    exact lceQueryProg_spec hsa hrmq_v hrmq_arr (by simp; omega)
      (fun k hk => hlcp k (by simp at hk; omega)) hrank
      (by simp; omega) (by simp; omega) (by omega)

private theorem bwdLceProg_realizes :
    Realizes .exact bwdLceProg (WordEncoding.encode (α := (RMQMeta × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1.1; let lcpBase := d.1.2.1; let rankBase := d.1.2.2
        let i := d.2.1; let j := d.2.2.1; let n := d.2.2.2
        RMQValid rmq s.mem ∧ rmq.arrBase = lcpBase + 1 ∧ rmq.n + 1 = n ∧
        i < j ∧ j < n ∧
        (i ≠ 0 →
          s.mem (rankBase + (n - i)) ≤ rmq.n ∧ s.mem (rankBase + (n - j)) ≤ rmq.n ∧
          s.mem (rankBase + (n - i)) ≠ s.mem (rankBase + (n - j))) ∧
        Fits w (lcpBase + 1 + rmq.n) ∧ Fits w (rankBase + rmq.n + 1) ∧
        Fits w (rmq.blkSigBase + rmq.M) ∧
        Fits w (rmq.microTblBase + rmq.S * (rmq.b * rmq.b)) ∧
        Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.logBase + rmq.M + 1) ∧
        Fits w (rmq.powBase + rmq.K) ∧
        Fits w (rmq.M * rmq.b))
      (fun _ _ => 0) := by
  unfold bwdLceProg
  realize [lceQueryProg_realizes]
  all_goals
    obtain ⟨hv, harr, hn, hij, hj, hrk, hfl, hfr, hfbs, hfmt, hfst, hflog, hfpow, hfmb⟩ := h
    first
      | exact hv | exact harr | exact hfl | exact hfr | exact hfbs
      | exact hfmt | exact hfst | exact hflog | exact hfpow | exact hfmb
      | (have ⟨h1, h2, h3⟩ := hrk (by assumption); first | exact h1 | exact h2 | exact h3)
      | omega

private theorem validHistory_bwdLceProg {w : ℕ} {rmq : RMQMeta} {lcpBase rankBase i j n : ℕ}
    {s : Memory.State} (hv : RMQValid rmq s.mem) (hn : rmq.n + 1 = n)
    (hij : i < j) (hj : j < n)
    (hrk : i ≠ 0 →
      s.mem (rankBase + (n - i)) ≤ rmq.n ∧ s.mem (rankBase + (n - j)) ≤ rmq.n ∧
      s.mem (rankBase + (n - i)) ≠ s.mem (rankBase + (n - j)))
    (hlcp_fr : lcpBase + 1 + rmq.n ≤ s.frontier)
    (hrk_fr : rankBase + rmq.n + 1 ≤ s.frontier)
    (harr_fr : rmq.arrBase + rmq.n ≤ s.frontier)
    (hbs_fr : rmq.blkSigBase + rmq.M ≤ s.frontier)
    (hmt_fr : rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ s.frontier)
    (hst_fr : rmq.stBase + rmq.K * rmq.M ≤ s.frontier)
    (hlog_fr : rmq.logBase + rmq.M + 1 ≤ s.frontier)
    (hpow_fr : rmq.powBase + rmq.K ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (bwdLceProg ((rmq, lcpBase, rankBase), (i, j, n)))) := by
  unfold bwdLceProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun hi0 => ?_)
  have ⟨h1, h2, h3⟩ := hrk hi0
  exact validHistory_lceQueryProg hv (by omega) (by omega) h1 h2 h3 hlcp_fr hrk_fr harr_fr hbs_fr
    hmt_fr hst_fr hlog_fr hpow_fr

/-! ## Arguments, soundness bundle, and emission pass -/

/-- Memory layout arguments for one run-emission pass over an NSV array. -/
@[ext] structure RunsEmitArgs where
  /-- RMQ metadata for forward LCP (`lcp[1..n-1]`). -/
  rmq1 : RMQMeta
  /-- RMQ metadata for reverse LCP (`revLcp[1..n-1]`). -/
  rmq2 : RMQMeta
  /-- Base address of forward LCP array. -/
  lcpBase : ℕ
  /-- Base address of forward inverse suffix array (`ISA`). -/
  rkBase : ℕ
  /-- Base address of reverse LCP array. -/
  revLcpBase : ℕ
  /-- Base address of reverse inverse suffix array. -/
  revRkBase : ℕ
  /-- Base address of NSV table (`nsvLt` or `nsvGt`). -/
  nsvBase : ℕ
  /-- String length `n ≥ 2`. -/
  n : ℕ
  /-- Base address of output left endpoints `outL[0..2*n)`. -/
  outLBase : ℕ
  /-- Base address of output right endpoints `outR[0..2*n)`. -/
  outRBase : ℕ
  /-- Base address of output periods `outP[0..2*n)`. -/
  outPBase : ℕ

/-- Tuple encoding of `RunsEmitArgs` for `WordEncoding`. -/
@[expose] def RunsEmitArgs.equiv :
    RunsEmitArgs ≃ (RMQMeta × RMQMeta) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun e := ((e.rmq1, e.rmq2), (e.lcpBase, e.rkBase, e.revLcpBase, e.revRkBase),
    (e.nsvBase, e.n, e.outLBase, e.outRBase, e.outPBase))
  invFun := fun ((r1, r2), (l, rk, rl, rrk), (nsv, n, oL, oR, oP)) =>
    ⟨r1, r2, l, rk, rl, rrk, nsv, n, oL, oR, oP⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RunsEmitArgs := .ofEquiv RunsEmitArgs.equiv

private def runsEmitStep (p : RunsEmitArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let e := p.1; let i := p.2.1; let cnt := p.2.2
  let j ← Memory.read (e.nsvBase + i)
  if j < e.n then do
    let fwd ← lceQueryProg ((e.rmq1, e.lcpBase, e.rkBase), (i, j))
    let bwd ← bwdLceProg ((e.rmq2, e.revLcpBase, e.revRkBase), (i, j, e.n))
    let per := j - i
    let l := i - bwd
    let r1 := j + fwd
    if 2 * per ≤ r1 - l then do
      Memory.write (e.outLBase + cnt) l
      Memory.write (e.outRBase + cnt) (r1 - 1)
      Memory.write (e.outPBase + cnt) per
      pure (i + 1, cnt + 1)
    else
      pure (i + 1, cnt)
  else
    pure (i + 1, cnt)

/-- Runs one linear-time emission pass over `i = 0 .. e.n - 1` appending runs from index `d.2`. -/
def runsEmitPassProg (d : RunsEmitArgs × ℕ) : Memory.Prog ℕ := do
  let res ← iterate runsEmitStep d.1 d.1.n (0, d.2)
  pure res.2

/-- Soundness bundle for `runsEmitPassProg` over a pre-populated state `s0`. -/
structure EmitEnv (e : RunsEmitArgs) (x sa revSa : List ℕ) (nsvFn : ℕ → ℕ)
    (s0 : Memory.State) : Prop where
  n_ge2 : 2 ≤ e.n
  xlen : x.length = e.n
  hsa : IsSuffixArray x sa
  hrevSa : IsSuffixArray x.reverse revSa
  hrmq1_v : RMQValid e.rmq1 s0.mem
  hrmq1_arr : e.rmq1.arrBase = e.lcpBase + 1
  hrmq1_n : e.rmq1.n + 1 = e.n
  hrmq2_v : RMQValid e.rmq2 s0.mem
  hrmq2_arr : e.rmq2.arrBase = e.revLcpBase + 1
  hrmq2_n : e.rmq2.n + 1 = e.n
  hlcp : ∀ k (hk : k < e.n),
    s0.mem (e.lcpBase + k) =
      (lcpArray x sa)[k]'(by rw [length_lcpArray, hsa.length_eq, xlen]; exact hk)
  hrk : ∀ r (hr : r < sa.length), s0.mem (e.rkBase + sa[r]) = r
  hrevLcp : ∀ k (hk : k < e.n),
    s0.mem (e.revLcpBase + k) =
      (lcpArray x.reverse revSa)[k]'(by
        rw [length_lcpArray, hrevSa.length_eq, List.length_reverse, xlen]; exact hk)
  hrevRk : ∀ r (hr : r < revSa.length), s0.mem (e.revRkBase + revSa[r]) = r
  hnsv : ∀ i < e.n, s0.mem (e.nsvBase + i) = nsvFn i
  hnsv_gt : ∀ i < e.n, i < nsvFn i
  hnsv_le : ∀ i < e.n, nsvFn i ≤ e.n
  outL_outR : Disj e.outLBase (2 * e.n) e.outRBase (2 * e.n)
  outL_outP : Disj e.outLBase (2 * e.n) e.outPBase (2 * e.n)
  outR_outP : Disj e.outRBase (2 * e.n) e.outPBase (2 * e.n)
  out_disj_ro : ∀ addr,
    (e.outLBase ≤ addr ∧ addr < e.outLBase + 2 * e.n) ∨
    (e.outRBase ≤ addr ∧ addr < e.outRBase + 2 * e.n) ∨
    (e.outPBase ≤ addr ∧ addr < e.outPBase + 2 * e.n) →
    (addr < e.nsvBase ∨ e.nsvBase + e.n ≤ addr) ∧
    (addr < e.lcpBase ∨ e.lcpBase + e.n ≤ addr) ∧
    (addr < e.rkBase ∨ e.rkBase + e.n ≤ addr) ∧
    (addr < e.revLcpBase ∨ e.revLcpBase + e.n ≤ addr) ∧
    (addr < e.revRkBase ∨ e.revRkBase + e.n ≤ addr) ∧
    (addr < e.rmq1.blkSigBase ∨ e.rmq1.blkSigBase + 30 * e.n + 12 ≤ addr) ∧
    (addr < e.rmq2.blkSigBase ∨ e.rmq2.blkSigBase + 30 * e.n + 12 ≤ addr)
  hrmq1_bs : e.rmq1.blkSigBase + e.rmq1.M ≤ e.rmq1.blkSigBase + 30 * e.n + 12
  hrmq1_mt : e.rmq1.microTblBase + e.rmq1.S * (e.rmq1.b * e.rmq1.b) ≤
    e.rmq1.blkSigBase + 30 * e.n + 12
  hrmq1_st : e.rmq1.stBase + e.rmq1.K * e.rmq1.M ≤ e.rmq1.blkSigBase + 30 * e.n + 12
  hrmq1_log : e.rmq1.logBase + e.rmq1.M + 1 ≤ e.rmq1.blkSigBase + 30 * e.n + 12
  hrmq1_pow : e.rmq1.powBase + e.rmq1.K ≤ e.rmq1.blkSigBase + 30 * e.n + 12
  hrmq1_lo_mt : e.rmq1.blkSigBase ≤ e.rmq1.microTblBase
  hrmq1_lo_st : e.rmq1.blkSigBase ≤ e.rmq1.stBase
  hrmq1_lo_log : e.rmq1.blkSigBase ≤ e.rmq1.logBase
  hrmq1_lo_pow : e.rmq1.blkSigBase ≤ e.rmq1.powBase
  hrmq2_bs : e.rmq2.blkSigBase + e.rmq2.M ≤ e.rmq2.blkSigBase + 30 * e.n + 12
  hrmq2_mt : e.rmq2.microTblBase + e.rmq2.S * (e.rmq2.b * e.rmq2.b) ≤
    e.rmq2.blkSigBase + 30 * e.n + 12
  hrmq2_st : e.rmq2.stBase + e.rmq2.K * e.rmq2.M ≤ e.rmq2.blkSigBase + 30 * e.n + 12
  hrmq2_log : e.rmq2.logBase + e.rmq2.M + 1 ≤ e.rmq2.blkSigBase + 30 * e.n + 12
  hrmq2_pow : e.rmq2.powBase + e.rmq2.K ≤ e.rmq2.blkSigBase + 30 * e.n + 12
  hrmq2_lo_mt : e.rmq2.blkSigBase ≤ e.rmq2.microTblBase
  hrmq2_lo_st : e.rmq2.blkSigBase ≤ e.rmq2.stBase
  hrmq2_lo_log : e.rmq2.blkSigBase ≤ e.rmq2.logBase
  hrmq2_lo_pow : e.rmq2.blkSigBase ≤ e.rmq2.powBase

/-- `EmitEnv` is preserved by writes restricted to the three output arrays. -/
theorem emitEnv_pres {e : RunsEmitArgs} {x sa revSa : List ℕ} {nsvFn : ℕ → ℕ}
    {s0 t : Memory.State} (he : EmitEnv e x sa revSa nsvFn s0)
    (hpres : ∀ addr,
      (addr < e.outLBase ∨ e.outLBase + 2 * e.n ≤ addr) →
      (addr < e.outRBase ∨ e.outRBase + 2 * e.n ≤ addr) →
      (addr < e.outPBase ∨ e.outPBase + 2 * e.n ≤ addr) → t.mem addr = s0.mem addr) :
    EmitEnv e x sa revSa nsvFn t := by
  have hro : ∀ addr,
      ¬((e.outLBase ≤ addr ∧ addr < e.outLBase + 2 * e.n) ∨
        (e.outRBase ≤ addr ∧ addr < e.outRBase + 2 * e.n) ∨
        (e.outPBase ≤ addr ∧ addr < e.outPBase + 2 * e.n)) →
      t.mem addr = s0.mem addr := fun addr hnot =>
    hpres addr (by omega) (by omega) (by omega)
  have hnsv_eq : ∀ i < e.n, t.mem (e.nsvBase + i) = s0.mem (e.nsvBase + i) := fun i hi =>
    hro _ fun h => by have := (he.out_disj_ro _ h).1; omega
  have hlcp_eq : ∀ k < e.n, t.mem (e.lcpBase + k) = s0.mem (e.lcpBase + k) := fun k hk =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.1; omega
  have hrk_eq : ∀ k < e.n, t.mem (e.rkBase + k) = s0.mem (e.rkBase + k) := fun k hk =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.2.1; omega
  have hrlcp_eq : ∀ k < e.n, t.mem (e.revLcpBase + k) = s0.mem (e.revLcpBase + k) := fun k hk =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.2.2.1; omega
  have hrrk_eq : ∀ k < e.n, t.mem (e.revRkBase + k) = s0.mem (e.revRkBase + k) := fun k hk =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.2.2.2.1; omega
  have hrmq1_eq : ∀ addr, e.rmq1.blkSigBase ≤ addr → addr < e.rmq1.blkSigBase + 30 * e.n + 12 →
      t.mem addr = s0.mem addr := fun addr h1 h2 =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.2.2.2.2.1; omega
  have hrmq2_eq : ∀ addr, e.rmq2.blkSigBase ≤ addr → addr < e.rmq2.blkSigBase + 30 * e.n + 12 →
      t.mem addr = s0.mem addr := fun addr h1 h2 =>
    hro _ fun h => by have := (he.out_disj_ro _ h).2.2.2.2.2.2; omega
  have hrmq1_v : RMQValid e.rmq1 t.mem := rmqValid_of_mem_eq he.hrmq1_v
    (fun k hk => by
      rw [he.hrmq1_arr, show e.lcpBase + 1 + k = e.lcpBase + (k + 1) by omega]
      exact hlcp_eq (k + 1) (by have := he.hrmq1_n; omega))
    (fun k hk => hrmq1_eq _ (by omega) (by have := he.hrmq1_bs; omega))
    (fun k hk => hrmq1_eq _ (by have := he.hrmq1_lo_mt; omega) (by have := he.hrmq1_mt; omega))
    (fun k hk => hrmq1_eq _ (by have := he.hrmq1_lo_st; omega) (by have := he.hrmq1_st; omega))
    (fun k hk => hrmq1_eq _ (by have := he.hrmq1_lo_log; omega) (by have := he.hrmq1_log; omega))
    (fun k hk => hrmq1_eq _ (by have := he.hrmq1_lo_pow; omega) (by have := he.hrmq1_pow; omega))
  have hrmq2_v : RMQValid e.rmq2 t.mem := rmqValid_of_mem_eq he.hrmq2_v
    (fun k hk => by
      rw [he.hrmq2_arr, show e.revLcpBase + 1 + k = e.revLcpBase + (k + 1) by omega]
      exact hrlcp_eq (k + 1) (by have := he.hrmq2_n; omega))
    (fun k hk => hrmq2_eq _ (by omega) (by have := he.hrmq2_bs; omega))
    (fun k hk => hrmq2_eq _ (by have := he.hrmq2_lo_mt; omega) (by have := he.hrmq2_mt; omega))
    (fun k hk => hrmq2_eq _ (by have := he.hrmq2_lo_st; omega) (by have := he.hrmq2_st; omega))
    (fun k hk => hrmq2_eq _ (by have := he.hrmq2_lo_log; omega) (by have := he.hrmq2_log; omega))
    (fun k hk => hrmq2_eq _ (by have := he.hrmq2_lo_pow; omega) (by have := he.hrmq2_pow; omega))
  have hxlen := he.xlen
  exact ⟨he.n_ge2, hxlen, he.hsa, he.hrevSa, hrmq1_v, he.hrmq1_arr, he.hrmq1_n,
    hrmq2_v, he.hrmq2_arr, he.hrmq2_n,
    fun k hk => (hlcp_eq k hk).trans (he.hlcp k hk),
    fun r hr => (hrk_eq _ (by have := he.hsa.getElem_lt hr; omega)).trans (he.hrk r hr),
    fun k hk => (hrlcp_eq k hk).trans (he.hrevLcp k hk),
    fun r hr => (hrrk_eq _ (by
      have := he.hrevSa.getElem_lt hr; rw [List.length_reverse] at this; omega)).trans
      (he.hrevRk r hr),
    fun i hi => (hnsv_eq i hi).trans (he.hnsv i hi),
    he.hnsv_gt, he.hnsv_le, he.outL_outR, he.outL_outP, he.outR_outP, he.out_disj_ro,
    he.hrmq1_bs, he.hrmq1_mt, he.hrmq1_st, he.hrmq1_log, he.hrmq1_pow,
    he.hrmq1_lo_mt, he.hrmq1_lo_st, he.hrmq1_lo_log, he.hrmq1_lo_pow,
    he.hrmq2_bs, he.hrmq2_mt, he.hrmq2_st, he.hrmq2_log, he.hrmq2_pow,
    he.hrmq2_lo_mt, he.hrmq2_lo_st, he.hrmq2_lo_log, he.hrmq2_lo_pow⟩

/-- Full functional specification of `runsEmitPassProg`. -/
theorem runsEmitPassProg_spec {e : RunsEmitArgs} {x sa revSa : List ℕ} {nsvFn : ℕ → ℕ}
    {cnt₀ : ℕ} {s : Memory.State} (he : EmitEnv e x sa revSa nsvFn s) (hcnt₀ : cnt₀ ≤ e.n) :
    let prog := runsEmitPassProg (e, cnt₀)
    let cnt' := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    cnt₀ ≤ cnt' ∧ cnt' ≤ cnt₀ + e.n ∧
    (∀ idx < cnt₀, s'.mem (e.outLBase + idx) = s.mem (e.outLBase + idx) ∧
      s'.mem (e.outRBase + idx) = s.mem (e.outRBase + idx) ∧
      s'.mem (e.outPBase + idx) = s.mem (e.outPBase + idx)) ∧
    (∀ idx, cnt₀ ≤ idx → idx < cnt' →
      ∃ i < e.n,
        let j := nsvFn i
        let fwd := List.lcpLen (x.drop i) (x.drop j)
        let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
        j < e.n ∧ 2 * (j - i) ≤ (j + fwd - 1) - (i - bwd) + 1 ∧
        s'.mem (e.outLBase + idx) = i - bwd ∧
        s'.mem (e.outRBase + idx) = j + fwd - 1 ∧
        s'.mem (e.outPBase + idx) = j - i) ∧
    (∀ i < e.n,
      let j := nsvFn i
      let fwd := List.lcpLen (x.drop i) (x.drop j)
      let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
      j < e.n → 2 * (j - i) ≤ (j + fwd - 1) - (i - bwd) + 1 →
        ∃ idx, cnt₀ ≤ idx ∧ idx < cnt' ∧
          s'.mem (e.outLBase + idx) = i - bwd ∧
          s'.mem (e.outRBase + idx) = j + fwd - 1 ∧
          s'.mem (e.outPBase + idx) = j - i) ∧
    (∀ addr,
      (addr < e.outLBase ∨ e.outLBase + 2 * e.n ≤ addr) →
      (addr < e.outRBase ∨ e.outRBase + 2 * e.n ≤ addr) →
      (addr < e.outPBase ∨ e.outPBase + 2 * e.n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 54 * e.n := by
  have hinv := iterate_invariant_of runsEmitStep e
    (I := fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = e.n ∧ cnt₀ ≤ st.2 ∧ st.2 ≤ cnt₀ + st.1 ∧
      (∀ idx < cnt₀, t.mem (e.outLBase + idx) = s.mem (e.outLBase + idx) ∧
        t.mem (e.outRBase + idx) = s.mem (e.outRBase + idx) ∧
        t.mem (e.outPBase + idx) = s.mem (e.outPBase + idx)) ∧
      (∀ idx, cnt₀ ≤ idx → idx < st.2 →
        ∃ i < st.1,
          let j := nsvFn i
          let fwd := List.lcpLen (x.drop i) (x.drop j)
          let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
          j < e.n ∧ 2 * (j - i) ≤ (j + fwd - 1) - (i - bwd) + 1 ∧
          t.mem (e.outLBase + idx) = i - bwd ∧
          t.mem (e.outRBase + idx) = j + fwd - 1 ∧
          t.mem (e.outPBase + idx) = j - i) ∧
      (∀ i < st.1,
        let j := nsvFn i
        let fwd := List.lcpLen (x.drop i) (x.drop j)
        let bwd := List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - j))
        j < e.n → 2 * (j - i) ≤ (j + fwd - 1) - (i - bwd) + 1 →
          ∃ idx, cnt₀ ≤ idx ∧ idx < st.2 ∧
            t.mem (e.outLBase + idx) = i - bwd ∧
            t.mem (e.outRBase + idx) = j + fwd - 1 ∧
            t.mem (e.outPBase + idx) = j - i) ∧
      (∀ addr,
        (addr < e.outLBase ∨ e.outLBase + 2 * e.n ≤ addr) →
        (addr < e.outRBase ∨ e.outRBase + 2 * e.n ≤ addr) →
        (addr < e.outPBase ∨ e.outPBase + 2 * e.n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hc1, hc2, hkeep, hsound, hcomp, hpres, hfr⟩ => by
      rcases st with ⟨i, cnt⟩
      have hi : i < e.n := by omega
      have het := emitEnv_pres he hpres
      have hj_eq : t.mem (e.nsvBase + i) = nsvFn i := het.hnsv i hi
      have hij : i < nsvFn i := het.hnsv_gt i hi
      have hLR := he.outL_outR; have hLP := he.outL_outP; have hRP := he.outR_outP
      unfold runsEmitStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hj_eq]
      by_cases hjlt : nsvFn i < e.n
      · rw [ite_eq_left hjlt, clientResult_bind, clientState_bind,
          clientState_lceQueryProg, clientResult_bind, clientState_bind,
          clientState_bwdLceProg]
        have hfwd : (Memory.spec 0).clientResult t
            (lceQueryProg ((e.rmq1, e.lcpBase, e.rkBase), (i, nsvFn i))) =
            List.lcpLen (x.drop i) (x.drop (nsvFn i)) :=
          lceQueryProg_spec het.hsa het.hrmq1_v het.hrmq1_arr
            (by rw [he.xlen]; exact het.hrmq1_n)
            (fun k hk => het.hlcp k (by rw [← he.xlen]; exact hk)) het.hrk
            (by rw [he.xlen]; exact hi) (by rw [he.xlen]; exact hjlt) (by omega)
        have hbwd : (Memory.spec 0).clientResult t
            (bwdLceProg ((e.rmq2, e.revLcpBase, e.revRkBase), (i, nsvFn i, e.n))) =
            List.lcpLen (x.reverse.drop (x.length - i)) (x.reverse.drop (x.length - nsvFn i)) :=
          bwdLceProg_spec he.xlen het.hrevSa het.hrmq2_v het.hrmq2_arr het.hrmq2_n
            het.hrevLcp het.hrevRk hij hjlt
        rw [hfwd, hbwd]
        set fwd := List.lcpLen (x.drop i) (x.drop (nsvFn i))
        set bwd := List.lcpLen (x.reverse.drop (x.length - i))
          (x.reverse.drop (x.length - nsvFn i))
        have hbwd_le : bwd ≤ i := (bwd_lce_spec hij (by rw [he.xlen]; omega)).1
        have hcond_iff : (2 * (nsvFn i - i) ≤ nsvFn i + fwd - (i - bwd)) ↔
            (2 * (nsvFn i - i) ≤ (nsvFn i + fwd - 1) - (i - bwd) + 1) := by omega
        by_cases h2p : 2 * (nsvFn i - i) ≤ nsvFn i + fwd - (i - bwd)
        · rw [ite_eq_left h2p, clientResult_bind_write, clientState_bind_write,
            clientResult_bind_write, clientState_bind_write,
            clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          have hcnt_lt : cnt < 2 * e.n := by omega
          have hgetL : ∀ idx < cnt,
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outLBase + idx) = t.mem (e.outLBase + idx) := fun idx hidx => by
            rw [Function.update_of_ne (by rcases hLP with h | h <;> omega),
              Function.update_of_ne (by rcases hLR with h | h <;> omega),
              Function.update_of_ne (by omega)]
          have hgetR : ∀ idx < cnt,
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outRBase + idx) = t.mem (e.outRBase + idx) := fun idx hidx => by
            rw [Function.update_of_ne (by rcases hRP with h | h <;> omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hLR with h | h <;> omega)]
          have hgetP : ∀ idx < cnt,
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outPBase + idx) = t.mem (e.outPBase + idx) := fun idx hidx => by
            rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hRP with h | h <;> omega),
              Function.update_of_ne (by rcases hLP with h | h <;> omega)]
          have hnewL :
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outLBase + cnt) = i - bwd := by
            rw [Function.update_of_ne (by rcases hLP with h | h <;> omega),
              Function.update_of_ne (by rcases hLR with h | h <;> omega), Function.update_self]
          have hnewR :
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outRBase + cnt) = nsvFn i + fwd - 1 := by
            rw [Function.update_of_ne (by rcases hRP with h | h <;> omega), Function.update_self]
          have hnewP :
              (Function.update (Function.update (Function.update t.mem (e.outLBase + cnt) (i - bwd))
                (e.outRBase + cnt) (nsvFn i + fwd - 1)) (e.outPBase + cnt) (nsvFn i - i))
                (e.outPBase + cnt) = nsvFn i - i := by
            rw [Function.update_self]
          refine ⟨by omega, by omega, by omega,
            fun idx hidx => by
              dsimp only; rw [hgetL idx (by omega), hgetR idx (by omega), hgetP idx (by omega)]
              exact hkeep idx hidx,
            fun idx h1 h2 => ?_, fun i' hi' hj' h2p' => ?_,
            fun addr h1 h2 h3 => by
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
              exact hpres addr h1 h2 h3, hfr⟩
          · by_cases hidx_eq : idx = cnt
            · subst hidx_eq
              exact ⟨i, by omega, hjlt, hcond_iff.mp h2p, hnewL, hnewR, hnewP⟩
            · obtain ⟨i', hi', h1', h2', h3', h4', h5'⟩ := hsound idx h1 (by omega)
              exact ⟨i', by omega, h1', h2', (hgetL idx (by omega)).trans h3',
                (hgetR idx (by omega)).trans h4', (hgetP idx (by omega)).trans h5'⟩
          · by_cases hi'_eq : i' = i
            · subst hi'_eq
              exact ⟨cnt, by omega, by omega, hnewL, hnewR, hnewP⟩
            · obtain ⟨idx, h1', h2', h3', h4', h5'⟩ := hcomp i' (by omega) hj' h2p'
              exact ⟨idx, h1', by omega, (hgetL idx h2').trans h3',
                (hgetR idx h2').trans h4', (hgetP idx h2').trans h5'⟩
        · rw [ite_eq_right h2p, clientResult_pure, clientState_pure]
          refine ⟨by omega, hc1, by omega, hkeep,
            fun idx h1 h2 => by
              obtain ⟨i', hi', rest⟩ := hsound idx h1 h2; exact ⟨i', by omega, rest⟩,
            fun i' hi' hj' h2p' => by
              by_cases hi'_eq : i' = i
              · subst hi'_eq; exfalso; exact h2p (hcond_iff.mpr h2p')
              · exact hcomp i' (by omega) hj' h2p',
            hpres, hfr⟩
      · rw [ite_eq_right hjlt, clientResult_pure, clientState_pure]
        refine ⟨by omega, hc1, by omega, hkeep,
          fun idx h1 h2 => by
            obtain ⟨i', hi', rest⟩ := hsound idx h1 h2; exact ⟨i', by omega, rest⟩,
          fun i' hi' hj' h2p' => by
            by_cases hi'_eq : i' = i
            · subst hi'_eq; exact absurd hj' hjlt
            · exact hcomp i' (by omega) hj' h2p',
          hpres, hfr⟩)
    (n := e.n) (a := (0, cnt₀)) (s := s)
    ⟨Nat.zero_add _, le_rfl, by omega, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ h1 h2 => by omega, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of runsEmitStep 54 e
    (fun st t => by
      unfold runsEmitStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      split_ifs with hj
      · rw [memoryCost_bind', clientState_lceQueryProg, memoryCost_bind', clientState_bwdLceProg]
        have hc1 := memoryCost_lceQueryProg_le
          ((e.rmq1, e.lcpBase, e.rkBase), (st.1, t.mem (e.nsvBase + st.1))) t
        have hc2 := memoryCost_bwdLceProg_le
          ((e.rmq2, e.revLcpBase, e.revRkBase), (st.1, t.mem (e.nsvBase + st.1), e.n)) t
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
            memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
            memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega) e.n (0, cnt₀) s
  dsimp only
  unfold runsEmitPassProg; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_pure]
  have hi_eq : ((Memory.spec 0).clientResult s (iterate runsEmitStep e e.n (0, cnt₀))).1 = e.n := by
    have := hinv.1; omega
  refine ⟨hinv.2.1, by have := hinv.2.2.1; omega, hinv.2.2.2.1,
    fun idx h1 h2 => by
      obtain ⟨i, hi, rest⟩ := hinv.2.2.2.2.1 idx h1 h2; exact ⟨i, by omega, rest⟩,
    fun i hi => hinv.2.2.2.2.2.1 i (by omega),
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2, by omega⟩

private theorem runsEmitStep_realizes :
    Realizes .exact runsEmitStep (WordEncoding.encode (α := RunsEmitArgs × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s =>
        let e := p.1; let i := p.2.1; let cnt := p.2.2
        ∃ x sa revSa nsvFn, EmitEnv e x sa revSa nsvFn s ∧
          i < e.n ∧ cnt < 2 * e.n ∧
          Fits w (e.nsvBase + e.n) ∧
          Fits w (e.lcpBase + e.n) ∧ Fits w (e.rkBase + e.n) ∧
          Fits w (e.revLcpBase + e.n) ∧ Fits w (e.revRkBase + e.n) ∧
          Fits w (e.outLBase + 2 * e.n) ∧ Fits w (e.outRBase + 2 * e.n) ∧
          Fits w (e.outPBase + 2 * e.n) ∧
          Fits w (e.rmq1.blkSigBase + 30 * e.n + 12) ∧
          Fits w (e.rmq2.blkSigBase + 30 * e.n + 12) ∧
          Fits w (2 * e.n + 2))
      (fun _ _ => 0) := by
  unfold runsEmitStep
  realize [lceQueryProg_realizes, bwdLceProg_realizes]
  all_goals
    obtain ⟨x, sa, revSa, nsvFn, he, hi, hcnt, hfnsv, hfl1, hfr1, hfl2, hfr2,
      hfoL, hfoR, hfoP, hfrmq1, hfrmq2, hf2n⟩ := h
    have hj_eq : s.mem (d.1.nsvBase + d.2.1) = nsvFn d.2.1 := he.hnsv d.2.1 hi
    have hij : d.2.1 < nsvFn d.2.1 := he.hnsv_gt d.2.1 hi
    have hrmq1_mb : d.1.rmq1.M * d.1.rmq1.b ≤ 2 * d.1.rmq1.n :=
      he.hrmq1_v.b_eq ▸ he.hrmq1_v.M_eq ▸ (rmqNumBlocks_bounds he.hrmq1_v.n_pos).2.2.2.2
    have hrmq2_mb : d.1.rmq2.M * d.1.rmq2.b ≤ 2 * d.1.rmq2.n :=
      he.hrmq2_v.b_eq ▸ he.hrmq2_v.M_eq ▸ (rmqNumBlocks_bounds he.hrmq2_v.n_pos).2.2.2.2
    try rw [clientState_lceQueryProg]
    try first
      | exact he.hrmq1_v
      | exact he.hrmq1_arr
      | exact he.hrmq2_v
      | exact he.hrmq2_arr
      | exact he.hrmq2_n
      | exact hfnsv.of_le (by omega)
      | exact hfl1.of_le (by have := he.hrmq1_n; omega)
      | exact hfr1.of_le (by have := he.hrmq1_n; omega)
      | exact hfl2.of_le (by have := he.hrmq2_n; omega)
      | exact hfr2.of_le (by have := he.hrmq2_n; omega)
      | exact hfoL.of_le (by omega)
      | exact hfoR.of_le (by omega)
      | exact hfoP.of_le (by omega)
      | exact hfrmq1.of_le (by have := he.hrmq1_bs; omega)
      | exact hfrmq1.of_le (by have := he.hrmq1_mt; omega)
      | exact hfrmq1.of_le (by have := he.hrmq1_st; omega)
      | exact hfrmq1.of_le (by have := he.hrmq1_log; omega)
      | exact hfrmq1.of_le (by have := he.hrmq1_pow; omega)
      | exact hfrmq2.of_le (by have := he.hrmq2_bs; omega)
      | exact hfrmq2.of_le (by have := he.hrmq2_mt; omega)
      | exact hfrmq2.of_le (by have := he.hrmq2_st; omega)
      | exact hfrmq2.of_le (by have := he.hrmq2_log; omega)
      | exact hfrmq2.of_le (by have := he.hrmq2_pow; omega)
      | exact hf2n.of_le (by have := he.hrmq1_n; omega)
      | exact hf2n.of_le (by have := he.hrmq2_n; omega)
      | omega
  all_goals
    have hjlt : nsvFn d.2.1 < d.1.n := by rwa [← hj_eq]
    have hsal : sa.length = d.1.n := by rw [he.hsa.length_eq, he.xlen]
    have hrevSal : revSa.length = d.1.n := by
      rw [he.hrevSa.length_eq, List.length_reverse, he.xlen]
    obtain ⟨ri, hri, hsi⟩ := he.hsa.exists_getElem_eq (by rw [he.xlen]; exact hi)
    obtain ⟨rj, hrj, hsj⟩ := he.hsa.exists_getElem_eq (by rw [he.xlen]; exact hjlt)
    have hri_m : s.mem (d.1.rkBase + d.2.1) = ri := by simpa [hsi] using he.hrk ri hri
    have hrj_m : s.mem (d.1.rkBase + nsvFn d.2.1) = rj := by simpa [hsj] using he.hrk rj hrj
    have hrk_ne : s.mem (d.1.rkBase + d.2.1) ≠ s.mem (d.1.rkBase + nsvFn d.2.1) := by
      rw [hri_m, hrj_m]; intro heq; subst heq; omega
    have hfwd : (Memory.spec 0).clientResult s
        (lceQueryProg ((d.1.rmq1, d.1.lcpBase, d.1.rkBase), (d.2.1, nsvFn d.2.1))) =
        List.lcpLen (x.drop d.2.1) (x.drop (nsvFn d.2.1)) :=
      lceQueryProg_spec he.hsa he.hrmq1_v he.hrmq1_arr (by rw [he.xlen]; exact he.hrmq1_n)
        (fun k hk => he.hlcp k (by rw [← he.xlen]; exact hk)) he.hrk
        (by rw [he.xlen]; exact hi) (by rw [he.xlen]; exact hjlt) (by omega)
    have hbwd : (Memory.spec 0).clientResult s
        (bwdLceProg ((d.1.rmq2, d.1.revLcpBase, d.1.revRkBase), (d.2.1, nsvFn d.2.1, d.1.n))) =
        List.lcpLen (x.reverse.drop (x.length - d.2.1))
          (x.reverse.drop (x.length - nsvFn d.2.1)) :=
      bwdLceProg_spec he.xlen he.hrevSa he.hrmq2_v he.hrmq2_arr he.hrmq2_n
        he.hrevLcp he.hrevRk hij hjlt
    have hfwd_le := (fwd_lce_spec hij (by rw [he.xlen]; exact hjlt)).1
    have hbwd_le := (bwd_lce_spec hij (by rw [he.xlen]; omega)).1
    have hrev_spec : d.2.1 ≠ 0 →
        s.mem (d.1.revRkBase + (d.1.n - d.2.1)) ≤ d.1.rmq2.n ∧
        s.mem (d.1.revRkBase + (d.1.n - nsvFn d.2.1)) ≤ d.1.rmq2.n ∧
        s.mem (d.1.revRkBase + (d.1.n - d.2.1)) ≠
          s.mem (d.1.revRkBase + (d.1.n - nsvFn d.2.1)) := by
      intro hi0
      obtain ⟨ri2, hri2, hsi2⟩ := he.hrevSa.exists_getElem_eq (i := d.1.n - d.2.1)
        (by rw [List.length_reverse, he.xlen]; omega)
      obtain ⟨rj2, hrj2, hsj2⟩ := he.hrevSa.exists_getElem_eq (i := d.1.n - nsvFn d.2.1)
        (by rw [List.length_reverse, he.xlen]; omega)
      have hri2_m : s.mem (d.1.revRkBase + (d.1.n - d.2.1)) = ri2 := by
        simpa [hsi2] using he.hrevRk ri2 hri2
      have hrj2_m : s.mem (d.1.revRkBase + (d.1.n - nsvFn d.2.1)) = rj2 := by
        simpa [hsj2] using he.hrevRk rj2 hrj2
      rw [hri2_m, hrj2_m]
      refine ⟨by have := he.hrmq2_n; omega, by have := he.hrmq2_n; omega, fun heq => ?_⟩
      subst heq; omega
    try rw [hj_eq]
    try rw [hfwd]
    try rw [hbwd]
    first
      | exact hrk_ne
      | (rw [hri_m]; have := he.hrmq1_n; omega)
      | (rw [hrj_m]; have := he.hrmq1_n; omega)
      | exact hrev_spec
      | exact hf2n.of_le (by rw [he.xlen] at hfwd_le; omega)
      | (rw [he.xlen] at hfwd_le; have := he.hrmq1_n; omega)

/-- Exact Word-RAM realization of `runsEmitPassProg` with zero local work. -/
theorem runsEmitPassProg_realizes :
    Realizes .exact runsEmitPassProg (WordEncoding.encode (α := RunsEmitArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let e := d.1; let cnt₀ := d.2
        ∃ x sa revSa nsvFn, EmitEnv e x sa revSa nsvFn s ∧
          cnt₀ ≤ e.n ∧
          Fits w (e.nsvBase + e.n) ∧
          Fits w (e.lcpBase + e.n) ∧ Fits w (e.rkBase + e.n) ∧
          Fits w (e.revLcpBase + e.n) ∧ Fits w (e.revRkBase + e.n) ∧
          Fits w (e.outLBase + 2 * e.n) ∧ Fits w (e.outRBase + 2 * e.n) ∧
          Fits w (e.outPBase + 2 * e.n) ∧
          Fits w (e.rmq1.blkSigBase + 30 * e.n + 12) ∧
          Fits w (e.rmq2.blkSigBase + 30 * e.n + 12) ∧
          Fits w (2 * e.n + 2))
      (fun _ _ => 0) := by
  unfold runsEmitPassProg
  realize [runsEmitStep_realizes]
  obtain ⟨x, sa, revSa, nsvFn, he, hcnt₀, hfnsv, hfl1, hfr1, hfl2, hfr2,
    hfoL, hfoR, hfoP, hfrmq1, hfrmq2, hf2n⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) t => st.1 + rem = d.1.n ∧ st.2 ≤ d.2 + st.1 ∧
      (∀ addr,
        (addr < d.1.outLBase ∨ d.1.outLBase + 2 * d.1.n ≤ addr) →
        (addr < d.1.outRBase ∨ d.1.outRBase + 2 * d.1.n ≤ addr) →
        (addr < d.1.outPBase ∨ d.1.outPBase + 2 * d.1.n ≤ addr) → t.mem addr = s.mem addr))
    (fun rem st t ⟨hsum, hcle, hpres⟩ => by
      have het := emitEnv_pres he hpres
      dsimp only
      refine ⟨⟨x, sa, revSa, nsvFn, het, by omega, by omega, hfnsv, hfl1, hfr1, hfl2, hfr2,
        hfoL, hfoR, hfoP, hfrmq1, hfrmq2, hf2n⟩, ?_⟩
      unfold runsEmitStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      split_ifs with hj
      · rw [clientResult_bind, clientState_bind, clientState_lceQueryProg,
          clientResult_bind, clientState_bind, clientState_bwdLceProg]
        split_ifs
        · rw [clientResult_bind_write, clientState_bind_write,
            clientResult_bind_write, clientState_bind_write,
            clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          refine ⟨by omega, by omega, fun addr h1 h2 h3 => by
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hpres addr h1 h2 h3⟩
        · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, by omega, hpres⟩
      · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, by omega, hpres⟩)
    ⟨Nat.zero_add _, by omega, fun _ _ _ _ => rfl⟩

/-- Admissibility of `runsEmitPassProg`. -/
theorem validHistory_runsEmitPassProg {w : ℕ} {e : RunsEmitArgs} {x sa revSa : List ℕ}
    {nsvFn : ℕ → ℕ} {cnt₀ : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (he : EmitEnv e x sa revSa nsvFn s) (hcnt₀ : cnt₀ ≤ e.n)
    (hnsv_fr : e.nsvBase + e.n ≤ s.frontier)
    (hlcp_fr : e.lcpBase + e.n ≤ s.frontier) (hrk_fr : e.rkBase + e.n ≤ s.frontier)
    (hrlcp_fr : e.revLcpBase + e.n ≤ s.frontier) (hrrk_fr : e.revRkBase + e.n ≤ s.frontier)
    (hoL_fr : e.outLBase + 2 * e.n ≤ s.frontier)
    (hoR_fr : e.outRBase + 2 * e.n ≤ s.frontier)
    (hoP_fr : e.outPBase + 2 * e.n ≤ s.frontier)
    (hrmq1_fr : e.rmq1.blkSigBase + 30 * e.n + 12 ≤ s.frontier)
    (hrmq2_fr : e.rmq2.blkSigBase + 30 * e.n + 12 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (runsEmitPassProg (e, cnt₀))) := by
  have haux : ∀ rem (st : ℕ × ℕ) t, st.1 + rem = e.n → st.2 ≤ cnt₀ + st.1 →
      Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr,
        (addr < e.outLBase ∨ e.outLBase + 2 * e.n ≤ addr) →
        (addr < e.outRBase ∨ e.outRBase + 2 * e.n ≤ addr) →
        (addr < e.outPBase ∨ e.outPBase + 2 * e.n ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate runsEmitStep e rem st)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st t hsum hcle hwft hfrt hpres
      rcases st with ⟨i, cnt⟩
      have hi : i < e.n := by omega
      have het := emitEnv_pres he hpres
      have hj_eq : t.mem (e.nsvBase + i) = nsvFn i := het.hnsv i hi
      have hij : i < nsvFn i := het.hnsv_gt i hi
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (runsEmitStep (e, (i, cnt)))) := by
        unfold runsEmitStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hj_eq]
        refine validHistory_ite (fun hjlt => ?_) (fun _ => validHistory_pure _ _ _)
        have hsal : sa.length = e.n := by rw [he.hsa.length_eq, he.xlen]
        have hrevSal : revSa.length = e.n := by
          rw [he.hrevSa.length_eq, List.length_reverse, he.xlen]
        obtain ⟨ri, hri, hsi⟩ := he.hsa.exists_getElem_eq (i := i) (by rw [he.xlen]; exact hi)
        obtain ⟨rj, hrj, hsj⟩ := he.hsa.exists_getElem_eq (i := nsvFn i)
          (by rw [he.xlen]; exact hjlt)
        have hri_m : t.mem (e.rkBase + i) = ri := by simpa [hsi] using het.hrk ri hri
        have hrj_m : t.mem (e.rkBase + nsvFn i) = rj := by simpa [hsj] using het.hrk rj hrj
        have hv1 := validHistory_lceQueryProg (w := w) (rmq := e.rmq1) (lcpBase := e.lcpBase)
          (rankBase := e.rkBase) (i := i) (j := nsvFn i) het.hrmq1_v
          (by have := he.hrmq1_n; omega) (by have := he.hrmq1_n; omega)
          (by rw [hri_m]; have := he.hrmq1_n; omega) (by rw [hrj_m]; have := he.hrmq1_n; omega)
          (by rw [hri_m, hrj_m]; intro heq; subst heq; omega)
          (by rw [hfrt]; have := he.hrmq1_n; omega)
          (by rw [hfrt]; have := he.hrmq1_n; omega)
          (by rw [hfrt, he.hrmq1_arr]; have := he.hrmq1_n; omega)
          (by rw [hfrt]; have := he.hrmq1_bs; omega)
          (by rw [hfrt]; have := he.hrmq1_mt; omega)
          (by rw [hfrt]; have := he.hrmq1_st; omega)
          (by rw [hfrt]; have := he.hrmq1_log; omega)
          (by rw [hfrt]; have := he.hrmq1_pow; omega)
        refine validHistory_bind_step hv1 ?_
        rw [clientState_lceQueryProg]
        have hv2 := validHistory_bwdLceProg (w := w) (rmq := e.rmq2) (lcpBase := e.revLcpBase)
          (rankBase := e.revRkBase) (i := i) (j := nsvFn i) (n := e.n) het.hrmq2_v he.hrmq2_n
          hij hjlt
          (fun hi0 => by
            obtain ⟨ri2, hri2, hsi2⟩ := he.hrevSa.exists_getElem_eq (i := e.n - i)
              (by rw [List.length_reverse, he.xlen]; omega)
            obtain ⟨rj2, hrj2, hsj2⟩ := he.hrevSa.exists_getElem_eq (i := e.n - nsvFn i)
              (by rw [List.length_reverse, he.xlen]; omega)
            have hri2_m : t.mem (e.revRkBase + (e.n - i)) = ri2 := by
              simpa [hsi2] using het.hrevRk ri2 hri2
            have hrj2_m : t.mem (e.revRkBase + (e.n - nsvFn i)) = rj2 := by
              simpa [hsj2] using het.hrevRk rj2 hrj2
            rw [hri2_m, hrj2_m]
            exact ⟨by have := he.hrmq2_n; omega, by have := he.hrmq2_n; omega,
              fun heq => by subst heq; omega⟩)
          (by rw [hfrt]; have := he.hrmq2_n; omega)
          (by rw [hfrt]; have := he.hrmq2_n; omega)
          (by rw [hfrt, he.hrmq2_arr]; have := he.hrmq2_n; omega)
          (by rw [hfrt]; have := he.hrmq2_bs; omega)
          (by rw [hfrt]; have := he.hrmq2_mt; omega)
          (by rw [hfrt]; have := he.hrmq2_st; omega)
          (by rw [hfrt]; have := he.hrmq2_log; omega)
          (by rw [hfrt]; have := he.hrmq2_pow; omega)
        refine validHistory_bind_step hv2 ?_
        rw [clientState_bwdLceProg]
        have hfwd_eq : (Memory.spec 0).clientResult t
            (lceQueryProg ((e.rmq1, e.lcpBase, e.rkBase), (i, nsvFn i))) =
            List.lcpLen (x.drop i) (x.drop (nsvFn i)) :=
          lceQueryProg_spec het.hsa het.hrmq1_v het.hrmq1_arr
            (by rw [he.xlen]; exact het.hrmq1_n)
            (fun k hk => het.hlcp k (by rw [← he.xlen]; exact hk)) het.hrk
            (by rw [he.xlen]; exact hi) (by rw [he.xlen]; exact hjlt) (by omega)
        have hfwd_le := (fwd_lce_spec hij (by rw [he.xlen]; exact hjlt)).1
        refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
        exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega)
            (hwft.frontier_fits.of_le (by rw [hfwd_eq]; rw [he.xlen] at hfwd_le; omega))
            (validHistory_write_bind (by dsimp only; omega)
              (hwft.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _)))
      refine validHistory_bind_step hv ?_
      have hwft' := wellFormed_clientState hwft hv
      have hstep_info :
          let res := (Memory.spec 0).clientResult t (runsEmitStep (e, (i, cnt)))
          let t' := (Memory.spec 0).clientState t (runsEmitStep (e, (i, cnt)))
          res.1 + rem = e.n ∧ res.2 ≤ cnt₀ + res.1 ∧ t'.frontier = s.frontier ∧
          (∀ addr,
            (addr < e.outLBase ∨ e.outLBase + 2 * e.n ≤ addr) →
            (addr < e.outRBase ∨ e.outRBase + 2 * e.n ≤ addr) →
            (addr < e.outPBase ∨ e.outPBase + 2 * e.n ≤ addr) → t'.mem addr = s.mem addr) := by
        unfold runsEmitStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientResult_bind, clientState_bind, clientState_lceQueryProg,
            clientResult_bind, clientState_bind, clientState_bwdLceProg]
          split_ifs
          · rw [clientResult_bind_write, clientState_bind_write,
              clientResult_bind_write, clientState_bind_write,
              clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
            refine ⟨by omega, by omega, hfrt, fun addr h1 h2 h3 => by
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
              exact hpres addr h1 h2 h3⟩
          · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, by omega, hfrt, hpres⟩
        · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, by omega, hfrt, hpres⟩
      exact ih _ _ hstep_info.1 hstep_info.2.1 hwft' hstep_info.2.2.1 hstep_info.2.2.2
  unfold runsEmitPassProg; dsimp only
  exact validHistory_bind_step (haux e.n (0, cnt₀) s (Nat.zero_add _) (by omega) hwf rfl
    (fun _ _ _ _ => rfl)) (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
