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

public import Papers.arxiv_1810_02099.WordRAM.RunsEmit
public import Papers.arxiv_1810_02099.WordRAM.DC3
public import Papers.arxiv_1810_02099.WordRAM.StringProgs

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Runs Extraction (`runsProg`, Bannai et al. 2017)

Implements the Bannai et al. linear-time runs extraction algorithm on the Word RAM (`Memory.Prog`):

1. Builds `x.reverse` (`buildRevProg`) and `dualList K x` (`buildDualProg`).
2. Computes `SA`, `ISA`, and `LCP` for `x`, `x.reverse`, and `dualList K x` via `dc3Prog` and
   `kasaiProg`.
3. Computes `nsvLt x` and `nsvGt x` via `nsvProg` on `ISA(x)` and `ISA(dualList K x)`.
4. Preprocesses Fischer–Heun `O(1)` RMQ structures on `LCP(x)[1..n-1]` and `LCP(x.reverse)[1..n-1]`
   via `rmqBuildProg`.
5. Executes two `runsEmitPassProg` scans (for `nsvLt` and `nsvGt`) emitting `count ≤ 2 * n` runs
   with zero false positives and 100% coverage of `IsRun x`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Workspace size, arguments, and validity -/

/-- Scratch workspace size required by `runsProg` for length `n` over `{1, …, K - 1}`. -/
abbrev runsWsSize (n K : ℕ) : ℕ :=
  87 * n + K + 28

/-- Memory layout arguments for `runsProg`. -/
@[ext] structure RunsArgs where
  /-- Base address of input string `x[0..n)`. -/
  txtBase : ℕ
  /-- Length of input string `x`. -/
  n : ℕ
  /-- Strict upper bound `K ≥ 2` on input symbols (`1 ≤ x[i] < K`). -/
  K : ℕ
  /-- Base address of output left endpoints `outL[0..2*n)`. -/
  outLBase : ℕ
  /-- Base address of output right endpoints `outR[0..2*n)`. -/
  outRBase : ℕ
  /-- Base address of output minimal periods `outP[0..2*n)`. -/
  outPBase : ℕ
  /-- Base address of scratch workspace (`runsWsSize n K` words). -/
  wsBase : ℕ

/-- Tuple encoding of `RunsArgs` for `WordEncoding`. -/
@[expose] def RunsArgs.equiv : RunsArgs ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) where
  toFun a := ((a.txtBase, a.n, a.K), (a.outLBase, a.outRBase, a.outPBase, a.wsBase))
  invFun := fun ((t, n, K), (l, r, p, w)) => ⟨t, n, K, l, r, p, w⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RunsArgs := .ofEquiv RunsArgs.equiv

/-- Precondition for `runsProg`: alphabet bounds and pairwise disjoint memory regions. -/
structure RunsValid (a : RunsArgs) (mem : ℕ → ℕ) : Prop where
  K_ge2 : 2 ≤ a.K
  chars_pos : ∀ i < a.n, 1 ≤ mem (a.txtBase + i)
  chars_lt : ∀ i < a.n, mem (a.txtBase + i) < a.K
  txt_outL : Disj a.txtBase a.n a.outLBase (2 * a.n)
  txt_outR : Disj a.txtBase a.n a.outRBase (2 * a.n)
  txt_outP : Disj a.txtBase a.n a.outPBase (2 * a.n)
  txt_ws : Disj a.txtBase a.n a.wsBase (runsWsSize a.n a.K)
  outL_outR : Disj a.outLBase (2 * a.n) a.outRBase (2 * a.n)
  outL_outP : Disj a.outLBase (2 * a.n) a.outPBase (2 * a.n)
  outL_ws : Disj a.outLBase (2 * a.n) a.wsBase (runsWsSize a.n a.K)
  outR_outP : Disj a.outRBase (2 * a.n) a.outPBase (2 * a.n)
  outR_ws : Disj a.outRBase (2 * a.n) a.wsBase (runsWsSize a.n a.K)
  outP_ws : Disj a.outPBase (2 * a.n) a.wsBase (runsWsSize a.n a.K)

/-! ## Table-building pipeline (`runsBuildTables`) and top-level `runsProg` -/

private def runsBuildTables (a : RunsArgs) : Memory.Prog (RMQMeta × RMQMeta) := do
  let n := a.n; let K := a.K; let ws := a.wsBase
  let revBase := ws
  let dualBase := ws + n
  let saBase := ws + 2 * n
  let rkBase := ws + 3 * n
  let lcpBase := ws + 4 * n
  let revSaBase := ws + 5 * n
  let revRkBase := ws + 6 * n
  let revLcpBase := ws + 7 * n
  let nsv1Base := ws + 8 * n
  let nsv2Base := ws + 9 * n
  let dualSaBase := ws + 10 * n
  let dualRkBase := ws + 11 * n
  let rmq1Base := ws + 12 * n
  let rmq2Base := ws + 42 * n + 12
  let subWs := ws + 72 * n + 24
  buildRevProg (a.txtBase, revBase, n)
  buildDualProg ((a.txtBase, dualBase), (K, n))
  dc3Prog ⟨a.txtBase, n, K, saBase, subWs⟩
  kasaiProg ⟨n, a.txtBase, saBase, rkBase, lcpBase⟩
  dc3Prog ⟨revBase, n, K, revSaBase, subWs⟩
  kasaiProg ⟨n, revBase, revSaBase, revRkBase, revLcpBase⟩
  dc3Prog ⟨dualBase, n, K, dualSaBase, subWs⟩
  kasaiProg ⟨n, dualBase, dualSaBase, dualRkBase, subWs⟩
  nsvProg ((rkBase, n), (nsv1Base, subWs))
  nsvProg ((dualRkBase, n), (nsv2Base, subWs))
  let rmq1 ← rmqBuildProg (lcpBase + 1, n - 1, rmq1Base)
  let rmq2 ← rmqBuildProg (revLcpBase + 1, n - 1, rmq2Base)
  pure (rmq1, rmq2)

/-- Linear-time Word-RAM runs extractor (`Bannai et al. 2017`). Writes `count ≤ 2 * a.n` genuine
runs covering 100% of `IsRun x` into `(outLBase, outRBase, outPBase)` and returns `count`. -/
def runsProg (a : RunsArgs) : Memory.Prog ℕ := do
  if a.n < 2 then
    pure 0
  else do
    let n := a.n; let ws := a.wsBase
    let (rmq1, rmq2) ← runsBuildTables a
    let e1 : RunsEmitArgs :=
      ⟨rmq1, rmq2, ws + 4 * n, ws + 3 * n, ws + 7 * n, ws + 6 * n, ws + 8 * n, n,
        a.outLBase, a.outRBase, a.outPBase⟩
    let cnt1 ← runsEmitPassProg (e1, 0)
    let e2 : RunsEmitArgs :=
      ⟨rmq1, rmq2, ws + 4 * n, ws + 3 * n, ws + 7 * n, ws + 6 * n, ws + 9 * n, n,
        a.outLBase, a.outRBase, a.outPBase⟩
    runsEmitPassProg (e2, cnt1)

/-! ## Shared 12-stage pipeline states (`def`, opaque to `omega`) and specification -/

private noncomputable def rnS1 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (buildRevProg (a.txtBase, a.wsBase, a.n))

private noncomputable def rnS2 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS1 a s)
    (buildDualProg ((a.txtBase, a.wsBase + a.n), (a.K, a.n)))

private noncomputable def rnS3 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS2 a s)
    (dc3Prog ⟨a.txtBase, a.n, a.K, a.wsBase + 2 * a.n, a.wsBase + 72 * a.n + 24⟩)

private noncomputable def rnS4 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS3 a s)
    (kasaiProg ⟨a.n, a.txtBase, a.wsBase + 2 * a.n, a.wsBase + 3 * a.n, a.wsBase + 4 * a.n⟩)

private noncomputable def rnS5 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS4 a s)
    (dc3Prog ⟨a.wsBase, a.n, a.K, a.wsBase + 5 * a.n, a.wsBase + 72 * a.n + 24⟩)

private noncomputable def rnS6 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS5 a s)
    (kasaiProg ⟨a.n, a.wsBase, a.wsBase + 5 * a.n, a.wsBase + 6 * a.n, a.wsBase + 7 * a.n⟩)

private noncomputable def rnS7 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS6 a s)
    (dc3Prog ⟨a.wsBase + a.n, a.n, a.K, a.wsBase + 10 * a.n, a.wsBase + 72 * a.n + 24⟩)

private noncomputable def rnS8 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS7 a s)
    (kasaiProg ⟨a.n, a.wsBase + a.n, a.wsBase + 10 * a.n, a.wsBase + 11 * a.n,
      a.wsBase + 72 * a.n + 24⟩)

private noncomputable def rnS9 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS8 a s)
    (nsvProg ((a.wsBase + 3 * a.n, a.n), (a.wsBase + 8 * a.n, a.wsBase + 72 * a.n + 24)))

private noncomputable def rnS10 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS9 a s)
    (nsvProg ((a.wsBase + 11 * a.n, a.n), (a.wsBase + 9 * a.n, a.wsBase + 72 * a.n + 24)))

private noncomputable def rnRmq1 (a : RunsArgs) (s : Memory.State) : RMQMeta :=
  (Memory.spec 0).clientResult (rnS10 a s)
    (rmqBuildProg (a.wsBase + 4 * a.n + 1, a.n - 1, a.wsBase + 12 * a.n))

private noncomputable def rnS11 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS10 a s)
    (rmqBuildProg (a.wsBase + 4 * a.n + 1, a.n - 1, a.wsBase + 12 * a.n))

private noncomputable def rnRmq2 (a : RunsArgs) (s : Memory.State) : RMQMeta :=
  (Memory.spec 0).clientResult (rnS11 a s)
    (rmqBuildProg (a.wsBase + 7 * a.n + 1, a.n - 1, a.wsBase + 42 * a.n + 12))

private noncomputable def rnS12 (a : RunsArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (rnS11 a s)
    (rmqBuildProg (a.wsBase + 7 * a.n + 1, a.n - 1, a.wsBase + 42 * a.n + 12))

private noncomputable def rnX (a : RunsArgs) (s : Memory.State) : List ℕ :=
  memList s.mem a.txtBase a.n

private noncomputable def rnSA (a : RunsArgs) (s : Memory.State) : List ℕ :=
  memList (rnS3 a s).mem (a.wsBase + 2 * a.n) a.n

private noncomputable def rnRevSA (a : RunsArgs) (s : Memory.State) : List ℕ :=
  memList (rnS5 a s).mem (a.wsBase + 5 * a.n) a.n

private noncomputable def rnDualSA (a : RunsArgs) (s : Memory.State) : List ℕ :=
  memList (rnS7 a s).mem (a.wsBase + 10 * a.n) a.n

private theorem runsBuildTables_res_state (a : RunsArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (runsBuildTables a) = (rnRmq1 a s, rnRmq2 a s) ∧
    (Memory.spec 0).clientState s (runsBuildTables a) = rnS12 a s := by
  unfold runsBuildTables; dsimp only
  constructor
  · rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_pure]; rfl
  · rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure]; rfl

private structure RunsStagesSpec (a : RunsArgs) (s : Memory.State) : Prop where
  hfr1 : (rnS1 a s).frontier = s.frontier
  hfr2 : (rnS2 a s).frontier = s.frontier
  hfr3 : (rnS3 a s).frontier = s.frontier
  hfr4 : (rnS4 a s).frontier = s.frontier
  hfr5 : (rnS5 a s).frontier = s.frontier
  hfr6 : (rnS6 a s).frontier = s.frontier
  hfr7 : (rnS7 a s).frontier = s.frontier
  hfr8 : (rnS8 a s).frontier = s.frontier
  hfr9 : (rnS9 a s).frontier = s.frontier
  hfr10 : (rnS10 a s).frontier = s.frontier
  hfr11 : (rnS11 a s).frontier = s.frontier
  hfr12 : (rnS12 a s).frontier = s.frontier
  hdual_bd : ∀ k < a.n, (rnS1 a s).mem (a.txtBase + k) ≤ a.K
  hdc3_1 : DC3Valid ⟨a.txtBase, a.n, a.K, a.wsBase + 2 * a.n, a.wsBase + 72 * a.n + 24⟩
    (rnS2 a s).mem
  hkas_1 : KasaiDisj ⟨a.n, a.txtBase, a.wsBase + 2 * a.n, a.wsBase + 3 * a.n, a.wsBase + 4 * a.n⟩
  hsa_1 : IsSuffixArray (rnX a s) (rnSA a s)
  hs3_T : ∀ k (hk : k < a.n), (rnS3 a s).mem (a.txtBase + k) =
    (rnX a s)[k]'(by rw [rnX, memList_length]; exact hk)
  hs3_sa : ∀ r (hr : r < a.n), (rnS3 a s).mem (a.wsBase + 2 * a.n + r) =
    (rnSA a s)[r]'(by rw [rnSA, memList_length]; exact hr)
  hdc3_2 : DC3Valid ⟨a.wsBase, a.n, a.K, a.wsBase + 5 * a.n, a.wsBase + 72 * a.n + 24⟩
    (rnS4 a s).mem
  hkas_2 : KasaiDisj ⟨a.n, a.wsBase, a.wsBase + 5 * a.n, a.wsBase + 6 * a.n, a.wsBase + 7 * a.n⟩
  hsa_2 : IsSuffixArray (rnX a s).reverse (rnRevSA a s)
  hs5_T : ∀ k (hk : k < a.n), (rnS5 a s).mem (a.wsBase + k) =
    (rnX a s).reverse[k]'(by rw [List.length_reverse, rnX, memList_length]; exact hk)
  hs5_sa : ∀ r (hr : r < a.n), (rnS5 a s).mem (a.wsBase + 5 * a.n + r) =
    (rnRevSA a s)[r]'(by rw [rnRevSA, memList_length]; exact hr)
  hdc3_3 : DC3Valid ⟨a.wsBase + a.n, a.n, a.K, a.wsBase + 10 * a.n, a.wsBase + 72 * a.n + 24⟩
    (rnS6 a s).mem
  hkas_3 : KasaiDisj ⟨a.n, a.wsBase + a.n, a.wsBase + 10 * a.n, a.wsBase + 11 * a.n,
    a.wsBase + 72 * a.n + 24⟩
  hsa_3 : IsSuffixArray (dualList a.K (rnX a s)) (rnDualSA a s)
  hs7_T : ∀ k (hk : k < a.n), (rnS7 a s).mem (a.wsBase + a.n + k) =
    (dualList a.K (rnX a s))[k]'(by
      simp only [dualList, List.length_map, rnX, memList_length]; exact hk)
  hs7_sa : ∀ r (hr : r < a.n), (rnS7 a s).mem (a.wsBase + 10 * a.n + r) =
    (rnDualSA a s)[r]'(by rw [rnDualSA, memList_length]; exact hr)
  hnsv_1 : NsvDisj (a.wsBase + 3 * a.n) a.n (a.wsBase + 8 * a.n) (a.wsBase + 72 * a.n + 24)
  hnsv_2 : NsvDisj (a.wsBase + 11 * a.n) a.n (a.wsBase + 9 * a.n) (a.wsBase + 72 * a.n + 24)
  he1 : EmitEnv ⟨rnRmq1 a s, rnRmq2 a s, a.wsBase + 4 * a.n, a.wsBase + 3 * a.n,
    a.wsBase + 7 * a.n, a.wsBase + 6 * a.n, a.wsBase + 8 * a.n, a.n,
    a.outLBase, a.outRBase, a.outPBase⟩ (rnX a s) (rnSA a s) (rnRevSA a s)
    (nsvLt (rnX a s)) (rnS12 a s)
  he2 : EmitEnv ⟨rnRmq1 a s, rnRmq2 a s, a.wsBase + 4 * a.n, a.wsBase + 3 * a.n,
    a.wsBase + 7 * a.n, a.wsBase + 6 * a.n, a.wsBase + 9 * a.n, a.n,
    a.outLBase, a.outRBase, a.outPBase⟩ (rnX a s) (rnSA a s) (rnRevSA a s)
    (nsvGt (rnX a s)) (rnS12 a s)
  hrmq1_bs_eq : (rnRmq1 a s).blkSigBase = a.wsBase + 12 * a.n
  hrmq2_bs_eq : (rnRmq2 a s).blkSigBase = a.wsBase + 42 * a.n + 12
  hpres12 : ∀ addr, (addr < a.wsBase ∨ a.wsBase + runsWsSize a.n a.K ≤ addr) →
    (rnS12 a s).mem addr = s.mem addr
  hcost : memoryCost (runsBuildTables a) s ≤ 1550 * a.n + 40 * a.K + 300

private theorem buildRunsStages {a : RunsArgs} {s : Memory.State}
    (hv : RunsValid a s.mem) (hn2 : 2 ≤ a.n) :
    RunsStagesSpec a s := by
  let n := a.n; let K := a.K; let ws := a.wsBase
  have hK2 : 2 ≤ K := hv.K_ge2
  have htxt_ws := hv.txt_ws; have hoL_ws := hv.outL_ws; have hoR_ws := hv.outR_ws
  have hoP_ws := hv.outP_ws
  dsimp only [runsWsSize] at htxt_ws hoL_ws hoR_ws hoP_ws
  have hx_mem : ∀ a' ∈ rnX a s, 1 ≤ a' ∧ a' < K := fun a' ha' => by
    rw [rnX, List.mem_iff_getElem] at ha'
    obtain ⟨i, hi, rfl⟩ := ha'
    rw [memList_length] at hi
    rw [memList_getElem]
    exact ⟨hv.chars_pos i hi, hv.chars_lt i hi⟩
  -- Stage 1: buildRevProg
  have h1 := buildRevProg_spec (srcBase := a.txtBase) (dstBase := ws) (n := n) (s := s)
    (by rcases htxt_ws with h | h <;> omega)
  dsimp only at h1
  have hs1_eq : (Memory.spec 0).clientState s (buildRevProg (a.txtBase, ws, n)) = rnS1 a s := rfl
  rw [hs1_eq] at h1
  have hs1_txt : ∀ k < n, (rnS1 a s).mem (a.txtBase + k) = s.mem (a.txtBase + k) := fun k hk =>
    h1.2.1 _ (by rcases htxt_ws with h | h <;> omega)
  -- Stage 2: buildDualProg
  have h2 := buildDualProg_spec (srcBase := a.txtBase) (dstBase := ws + n) (K := K) (n := n)
    (s := rnS1 a s) (by rcases htxt_ws with h | h <;> omega)
  dsimp only at h2
  have hs2_eq : (Memory.spec 0).clientState (rnS1 a s)
      (buildDualProg ((a.txtBase, ws + n), (K, n))) = rnS2 a s := rfl
  rw [hs2_eq] at h2
  have hs2_txt : ∀ k < n, (rnS2 a s).mem (a.txtBase + k) = s.mem (a.txtBase + k) := fun k hk =>
    (h2.2.1 _ (by rcases htxt_ws with h | h <;> omega)).trans (hs1_txt k hk)
  have hs2_rev : ∀ k < n, (rnS2 a s).mem (ws + k) = s.mem (a.txtBase + (n - 1 - k)) :=
    fun k hk => (h2.2.1 _ (by omega)).trans (h1.1 k hk)
  have hs2_dual : ∀ k < n, (rnS2 a s).mem (ws + n + k) = K - s.mem (a.txtBase + k) :=
    fun k hk => (h2.1 k hk).trans (by rw [hs1_txt k hk])
  -- Stage 3: dc3Prog on x
  have hdc3_ws : dc3WsSize n K = 15 * n + K + 4 := rfl
  let d3 : DC3Args := ⟨a.txtBase, n, K, ws + 2 * n, ws + 72 * n + 24⟩
  have hd3_v : DC3Valid d3 (rnS2 a s).mem :=
    ⟨fun i hi => by dsimp [d3]; rw [hs2_txt i hi]; exact hv.chars_pos i hi,
     fun i hi => by dsimp [d3]; rw [hs2_txt i hi]; exact hv.chars_lt i hi,
     by dsimp [d3]; rcases htxt_ws with h | h <;> omega,
     by dsimp [d3]; rcases htxt_ws with h | h <;> omega,
     by dsimp [d3]; omega⟩
  have h3 := dc3Prog_spec hd3_v
  dsimp only [d3] at h3
  have hs3_eq : (Memory.spec 0).clientState (rnS2 a s) (dc3Prog d3) = rnS3 a s := rfl
  rw [hs3_eq] at h3
  have hs3_pres_lo : ∀ addr, (addr < ws + 2 * n ∨ ws + 3 * n ≤ addr) →
      (addr < ws + 72 * n + 24 ∨ ws + 72 * n + 24 + dc3WsSize n K ≤ addr) →
      (rnS3 a s).mem addr = (rnS2 a s).mem addr := fun addr h1' h2' =>
    h3.2.1 addr (by omega) h2'
  have hs3_T : ∀ k (hk : k < n), (rnS3 a s).mem (a.txtBase + k) =
      (rnX a s)[k]'(by rw [rnX, memList_length]; exact hk) := fun k hk => by
    rw [hs3_pres_lo _ (by rcases htxt_ws with h | h <;> omega)
      (by rcases htxt_ws with h | h <;> omega), hs2_txt k hk]
    simp only [rnX, memList_getElem]
  have hsa1 : IsSuffixArray (rnX a s) (rnSA a s) := by
    have hT : memList (rnS2 a s).mem a.txtBase n = rnX a s :=
      List.ext_getElem (by simp [n, rnX, memList_length]) fun i hi _ => by
        rw [memList_length] at hi; simp only [rnX, memList_getElem, hs2_txt i hi]
    simpa only [hT, rnSA] using h3.1
  -- Stage 4: kasaiProg on x
  let k4 : KasaiArgs := ⟨n, a.txtBase, ws + 2 * n, ws + 3 * n, ws + 4 * n⟩
  have hk4_d : KasaiDisj k4 :=
    ⟨by dsimp [k4]; rcases htxt_ws with h | h <;> omega,
     by dsimp [k4]; rcases htxt_ws with h | h <;> omega,
     by dsimp [k4]; omega, by dsimp [k4]; omega, by dsimp [k4]; omega⟩
  have h4 := kasaiProg_spec hk4_d (T := rnX a s) (sa := rnSA a s)
    (by rw [rnX, memList_length]) hsa1 hs3_T
    (fun r hr => by dsimp only [k4, ws, n]; simp only [rnSA, memList_getElem])
  have hs4_eq : (Memory.spec 0).clientState (rnS3 a s) (kasaiProg k4) = rnS4 a s := rfl
  rw [hs4_eq] at h4
  have hs4_rev : ∀ k < n, (rnS4 a s).mem (ws + k) = s.mem (a.txtBase + (n - 1 - k)) :=
    fun k hk =>
      (h4.2.2.1 _ (by dsimp [k4]; omega) (by dsimp [k4]; omega)).trans
        ((hs3_pres_lo _ (by omega) (by omega)).trans (hs2_rev k hk))
  have hs4_dual : ∀ k < n, (rnS4 a s).mem (ws + n + k) = K - s.mem (a.txtBase + k) :=
    fun k hk =>
      (h4.2.2.1 _ (by dsimp [k4]; omega) (by dsimp [k4]; omega)).trans
        ((hs3_pres_lo _ (by omega) (by omega)).trans (hs2_dual k hk))
  -- Stage 5: dc3Prog on x.reverse
  let d5 : DC3Args := ⟨ws, n, K, ws + 5 * n, ws + 72 * n + 24⟩
  have hd5_v : DC3Valid d5 (rnS4 a s).mem :=
    ⟨fun i hi => by dsimp [d5]; rw [hs4_rev i hi]; exact hv.chars_pos _ (by omega),
     fun i hi => by dsimp [d5]; rw [hs4_rev i hi]; exact hv.chars_lt _ (by omega),
     by dsimp [d5]; omega, by dsimp [d5]; omega,
     by dsimp [d5]; omega⟩
  have h5 := dc3Prog_spec hd5_v
  dsimp only [d5] at h5
  have hs5_eq : (Memory.spec 0).clientState (rnS4 a s) (dc3Prog d5) = rnS5 a s := rfl
  rw [hs5_eq] at h5
  have hrev_memList : memList (rnS4 a s).mem ws n = (rnX a s).reverse :=
    List.ext_getElem (by simp [n, rnX, memList_length]) fun i hi _ => by
      rw [memList_length] at hi
      rw [memList_getElem, hs4_rev i hi, List.getElem_reverse]
      simp only [n, rnX, memList_getElem, memList_length]
  have hsa2 : IsSuffixArray (rnX a s).reverse (rnRevSA a s) := by
    simpa only [hrev_memList, rnRevSA] using h5.1
  have hs5_T : ∀ k (hk : k < n), (rnS5 a s).mem (ws + k) =
      (rnX a s).reverse[k]'(by rw [List.length_reverse, rnX, memList_length]; exact hk) :=
    fun k hk => by
      rw [h5.2.1 _ (by omega) (by omega),
        ← memList_getElem (rnS4 a s).mem ws n (by rw [memList_length]; exact hk)]
      have h := congrArg (·[k]?) hrev_memList
      rw [List.getElem?_eq_getElem (by rw [memList_length]; exact hk),
        List.getElem?_eq_getElem (by rw [List.length_reverse, rnX, memList_length]; exact hk)] at h
      exact Option.some.inj h
  -- Stage 6: kasaiProg on x.reverse
  let k6 : KasaiArgs := ⟨n, ws, ws + 5 * n, ws + 6 * n, ws + 7 * n⟩
  have hk6_d : KasaiDisj k6 :=
    ⟨by dsimp [k6]; omega, by dsimp [k6]; omega, by dsimp [k6]; omega,
     by dsimp [k6]; omega, by dsimp [k6]; omega⟩
  have h6 := kasaiProg_spec hk6_d (T := (rnX a s).reverse) (sa := rnRevSA a s)
    (by simp [k6, n, rnX, memList_length]) hsa2 hs5_T
    (fun r hr => by dsimp only [k6, ws, n]; simp only [rnRevSA, memList_getElem])
  have hs6_eq : (Memory.spec 0).clientState (rnS5 a s) (kasaiProg k6) = rnS6 a s := rfl
  rw [hs6_eq] at h6
  have hs6_dual : ∀ k < n, (rnS6 a s).mem (ws + n + k) = K - s.mem (a.txtBase + k) :=
    fun k hk =>
      (h6.2.2.1 _ (by dsimp [k6]; omega) (by dsimp [k6]; omega)).trans
        ((h5.2.1 _ (by omega) (by omega)).trans
          (hs4_dual k hk))
  -- Stage 7: dc3Prog on dualList K x
  let d7 : DC3Args := ⟨ws + n, n, K, ws + 10 * n, ws + 72 * n + 24⟩
  have hd7_v : DC3Valid d7 (rnS6 a s).mem :=
    ⟨fun i hi => by dsimp [d7]; rw [hs6_dual i hi]; have := hv.chars_lt i hi; omega,
     fun i hi => by dsimp [d7]; rw [hs6_dual i hi]; have := hv.chars_pos i hi; omega,
     by dsimp [d7]; omega, by dsimp [d7]; omega,
     by dsimp [d7]; omega⟩
  have h7 := dc3Prog_spec hd7_v
  dsimp only [d7] at h7
  have hs7_eq : (Memory.spec 0).clientState (rnS6 a s) (dc3Prog d7) = rnS7 a s := rfl
  rw [hs7_eq] at h7
  have hdual_memList : memList (rnS6 a s).mem (ws + n) n = dualList K (rnX a s) :=
    List.ext_getElem (by rw [memList_length, length_dualList, rnX, memList_length]) fun i hi _ => by
      rw [memList_length] at hi
      rw [memList_getElem, hs6_dual i hi, getElem_dualList]; simp only [rnX, memList_getElem]
  have hsa3 : IsSuffixArray (dualList K (rnX a s)) (rnDualSA a s) := by
    simpa only [hdual_memList, rnDualSA] using h7.1
  have hs7_T : ∀ k (hk : k < n), (rnS7 a s).mem (ws + n + k) =
      (dualList K (rnX a s))[k]'(by
        rw [length_dualList, rnX, memList_length]; exact hk) :=
    fun k hk => by
      rw [h7.2.1 _ (by omega) (by omega),
        ← memList_getElem (rnS6 a s).mem (ws + n) n (by rw [memList_length]; exact hk)]
      have h := congrArg (·[k]?) hdual_memList
      rw [List.getElem?_eq_getElem (by rw [memList_length]; exact hk),
        List.getElem?_eq_getElem
          (by rw [length_dualList, rnX, memList_length]; exact hk)] at h
      exact Option.some.inj h
  -- Stage 8: kasaiProg on dualList K x
  let k8 : KasaiArgs := ⟨n, ws + n, ws + 10 * n, ws + 11 * n, ws + 72 * n + 24⟩
  have hk8_d : KasaiDisj k8 :=
    ⟨by dsimp [k8]; omega, by dsimp [k8]; omega, by dsimp [k8]; omega,
     by dsimp [k8]; omega, by dsimp [k8]; omega⟩
  have h8 := kasaiProg_spec hk8_d (T := dualList K (rnX a s)) (sa := rnDualSA a s)
    (by dsimp only [k8]; rw [length_dualList, rnX, memList_length]) hsa3 hs7_T
    (fun r hr => by dsimp only [k8, ws, n]; simp only [rnDualSA, memList_getElem])
  have hs8_eq : (Memory.spec 0).clientState (rnS7 a s) (kasaiProg k8) = rnS8 a s := rfl
  rw [hs8_eq] at h8
  have hs8_rk1 : ∀ r (hr : r < (rnSA a s).length),
      (rnS8 a s).mem (ws + 3 * n + (rnSA a s)[r]) = r := by
    intro r hr
    have hrn : r < n := by rw [rnSA, memList_length] at hr; exact hr
    have hlt : (rnSA a s)[r] < n := by
      have := hsa1.getElem_lt hr; rw [rnX, memList_length] at this; exact this
    exact (h8.2.2.1 _ (by dsimp [k8]; omega) (by dsimp [k8]; omega)).trans
      ((h7.2.1 _ (by omega) (by omega)).trans
        ((h6.2.2.1 _ (by dsimp [k6]; omega) (by dsimp [k6]; omega)).trans
          ((h5.2.1 _ (by omega) (by omega)).trans
            (h4.1 r hrn))))
  -- Stage 9: nsvProg on rkBase
  have hnsv1_d : NsvDisj (ws + 3 * n) n (ws + 8 * n) (ws + 72 * n + 24) :=
    ⟨by omega, by omega, by omega⟩
  have h9 := nsvProg_spec (s := rnS8 a s) hnsv1_d
  dsimp only at h9
  have hs9_eq : (Memory.spec 0).clientState (rnS8 a s)
      (nsvProg ((ws + 3 * n, n), (ws + 8 * n, ws + 72 * n + 24))) = rnS9 a s := rfl
  rw [hs9_eq] at h9
  have hs9_nsv1 : ∀ i < n, (rnS9 a s).mem (ws + 8 * n + i) = nsvLt (rnX a s) i := fun i hi => by
    have ⟨hgt, hle, hr, hm⟩ := h9.1 i hi
    exact nsv_eq_nsvLt_of_rank (rank := fun p => (rnS8 a s).mem (ws + 3 * n + p)) hsa1 hs8_rk1
      (by rw [rnX, memList_length]; exact hi) hgt (by rw [rnX, memList_length]; exact hle)
      (by simpa [rnX, memList_length] using hr) hm
  -- Stage 10: nsvProg on dualRkBase
  have hnsv2_d : NsvDisj (ws + 11 * n) n (ws + 9 * n) (ws + 72 * n + 24) :=
    ⟨by omega, by omega, by omega⟩
  have h10 := nsvProg_spec (s := rnS9 a s) hnsv2_d
  dsimp only at h10
  have hs10_eq : (Memory.spec 0).clientState (rnS9 a s)
      (nsvProg ((ws + 11 * n, n), (ws + 9 * n, ws + 72 * n + 24))) = rnS10 a s := rfl
  rw [hs10_eq] at h10
  have hs9_rk3 : ∀ r (hr : r < (rnDualSA a s).length),
      (rnS9 a s).mem (ws + 11 * n + (rnDualSA a s)[r]) = r := fun r hr => by
    have hrn : r < n := by rw [rnDualSA, memList_length] at hr; exact hr
    have hlt : (rnDualSA a s)[r] < n := by
      have := hsa3.getElem_lt hr
      rw [length_dualList, rnX, memList_length] at this; exact this
    exact (h9.2.1 _ (by omega) (by omega)).trans (h8.1 r hrn)
  have hs10_nsv2 : ∀ i < n, (rnS10 a s).mem (ws + 9 * n + i) = nsvGt (rnX a s) i := fun i hi => by
    have ⟨hgt, hle, hr, hm⟩ := h10.1 i hi
    have heq_dual : (rnS10 a s).mem (ws + 9 * n + i) = nsvLt (dualList K (rnX a s)) i :=
      nsv_eq_nsvLt_of_rank (rank := fun p => (rnS9 a s).mem (ws + 11 * n + p)) hsa3 hs9_rk3
        (by rw [length_dualList, rnX, memList_length]; exact hi) hgt
        (by rw [length_dualList, rnX, memList_length]; exact hle)
        (by rw [length_dualList, rnX, memList_length]; exact hr) hm
    exact heq_dual.trans (nsvLt_dualList_eq_nsvGt hx_mem i)
  -- Stage 11: rmqBuildProg on lcpBase + 1
  have h11 := rmqBuildProg_spec (arrBase := ws + 4 * n + 1) (n := n - 1) (rmqBase := ws + 12 * n)
    (s := rnS10 a s) (by omega) (by omega)
  dsimp only at h11
  have hr1_eq : (Memory.spec 0).clientResult (rnS10 a s)
      (rmqBuildProg (ws + 4 * n + 1, n - 1, ws + 12 * n)) = rnRmq1 a s := rfl
  have hs11_eq : (Memory.spec 0).clientState (rnS10 a s)
      (rmqBuildProg (ws + 4 * n + 1, n - 1, ws + 12 * n)) = rnS11 a s := rfl
  rw [hr1_eq, hs11_eq] at h11
  -- Stage 12: rmqBuildProg on revLcpBase + 1
  have h12 := rmqBuildProg_spec (arrBase := ws + 7 * n + 1) (n := n - 1)
    (rmqBase := ws + 42 * n + 12) (s := rnS11 a s) (by omega) (by omega)
  dsimp only at h12
  have hr2_eq : (Memory.spec 0).clientResult (rnS11 a s)
      (rmqBuildProg (ws + 7 * n + 1, n - 1, ws + 42 * n + 12)) = rnRmq2 a s := rfl
  have hs12_eq : (Memory.spec 0).clientState (rnS11 a s)
      (rmqBuildProg (ws + 7 * n + 1, n - 1, ws + 42 * n + 12)) = rnS12 a s := rfl
  rw [hr2_eq, hs12_eq] at h12
  -- Preservation outside `[ws, ws + runsWsSize n K)`
  have hpres_ws : ∀ addr, (addr < ws ∨ ws + runsWsSize n K ≤ addr) →
      (rnS12 a s).mem addr = s.mem addr := by
    intro addr haddr
    dsimp only [runsWsSize] at haddr
    have h_12 := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1 addr (by omega)
    have h_11 := h11.2.2.2.2.2.2.2.2.2.2.2.2.2.1 addr (by omega)
    have h_10 := h10.2.1 addr (by omega) (by omega)
    have h_9 := h9.2.1 addr (by omega) (by omega)
    have h_8 := h8.2.2.1 addr (by dsimp [k8]; omega) (by dsimp [k8]; omega)
    have h_7 := h7.2.1 addr (by omega) (by omega)
    have h_6 := h6.2.2.1 addr (by dsimp [k6]; omega) (by dsimp [k6]; omega)
    have h_5 := h5.2.1 addr (by omega) (by omega)
    have h_4 := h4.2.2.1 addr (by dsimp [k4]; omega) (by dsimp [k4]; omega)
    have h_3 := h3.2.1 addr (by omega) (by omega)
    have h_2 := h2.2.1 addr (by omega)
    have h_1 := h1.2.1 addr (by omega)
    rw [h_12, h_11, h_10, h_9, h_8, h_7, h_6, h_5, h_4, h_3, h_2, h_1]
  -- Preservation of tables in `rnS12`
  have hs12_eq_s11 : ∀ addr, addr < ws + 42 * n + 12 →
      (rnS12 a s).mem addr = (rnS11 a s).mem addr :=
    fun addr ha => h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1 addr (by omega)
  have hs11_eq_s10 : ∀ addr, addr < ws + 12 * n → (rnS11 a s).mem addr = (rnS10 a s).mem addr :=
    fun addr ha => h11.2.2.2.2.2.2.2.2.2.2.2.2.2.1 addr (by omega)
  have hs12_rk1 : ∀ r (hr : r < (rnSA a s).length),
      (rnS12 a s).mem (ws + 3 * n + (rnSA a s)[r]) = r := by
    intro r hr
    have hlt : (rnSA a s)[r] < n := by
      have := hsa1.getElem_lt hr; rw [rnX, memList_length] at this; exact this
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega),
      h10.2.1 _ (by omega) (by omega), h9.2.1 _ (by omega) (by omega)]
    exact hs8_rk1 r hr
  have hs12_lcp1 : ∀ k (hk : k < n), (rnS12 a s).mem (ws + 4 * n + k) =
      (lcpArray (rnX a s) (rnSA a s))[k]'(by
        rw [length_lcpArray, hsa1.length_eq, rnX, memList_length]; exact hk) := by
    intro k hk
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega),
      h10.2.1 _ (by omega) (by omega), h9.2.1 _ (by omega) (by omega),
      h8.2.2.1 _ (by dsimp [k8]; omega) (by dsimp [k8]; omega),
      h7.2.1 _ (by omega) (by omega),
      h6.2.2.1 _ (by dsimp [k6]; omega) (by dsimp [k6]; omega),
      h5.2.1 _ (by omega) (by omega)]
    exact h4.2.1 k hk
  have hs12_revRk : ∀ r (hr : r < (rnRevSA a s).length),
      (rnS12 a s).mem (ws + 6 * n + (rnRevSA a s)[r]) = r := by
    intro r hr
    have hrn : r < n := by rw [rnRevSA, memList_length] at hr; exact hr
    have hlt : (rnRevSA a s)[r] < n := by
      have := hsa2.getElem_lt hr
      rw [List.length_reverse, rnX, memList_length] at this; exact this
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega),
      h10.2.1 _ (by omega) (by omega), h9.2.1 _ (by omega) (by omega),
      h8.2.2.1 _ (by dsimp [k8]; omega) (by dsimp [k8]; omega),
      h7.2.1 _ (by omega) (by omega)]
    exact h6.1 r hrn
  have hs12_revLcp : ∀ k (hk : k < n), (rnS12 a s).mem (ws + 7 * n + k) =
      (lcpArray (rnX a s).reverse (rnRevSA a s))[k]'(by
        rw [length_lcpArray, hsa2.length_eq, List.length_reverse, rnX, memList_length]
        exact hk) := by
    intro k hk
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega),
      h10.2.1 _ (by omega) (by omega), h9.2.1 _ (by omega) (by omega),
      h8.2.2.1 _ (by dsimp [k8]; omega) (by dsimp [k8]; omega),
      h7.2.1 _ (by omega) (by omega)]
    exact h6.2.1 k hk
  have hs12_nsv1 : ∀ i < n, (rnS12 a s).mem (ws + 8 * n + i) = nsvLt (rnX a s) i := fun i hi => by
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega), h10.2.1 _ (by omega) (by omega)]
    exact hs9_nsv1 i hi
  have hs12_nsv2 : ∀ i < n, (rnS12 a s).mem (ws + 9 * n + i) = nsvGt (rnX a s) i := fun i hi => by
    rw [hs12_eq_s11 _ (by omega), hs11_eq_s10 _ (by omega)]
    exact hs10_nsv2 i hi
  have hrmq1_arr : (rnRmq1 a s).arrBase = ws + 4 * n + 1 := h11.1
  have hrmq1_n : (rnRmq1 a s).n = n - 1 := h11.2.1
  have hrmq1_bs_eq : (rnRmq1 a s).blkSigBase = ws + 12 * n := h11.2.2.2.2.2.2.1
  have hrmq1_lo : (rnRmq1 a s).blkSigBase ≤ (rnRmq1 a s).microTblBase ∧
      (rnRmq1 a s).blkSigBase ≤ (rnRmq1 a s).stBase ∧
      (rnRmq1 a s).blkSigBase ≤ (rnRmq1 a s).logBase ∧
      (rnRmq1 a s).blkSigBase ≤ (rnRmq1 a s).powBase := by
    simpa only [hr1_eq] using
      rmqBuildProg_lo_bases (ws + 4 * n + 1) (n - 1) (ws + 12 * n) (rnS10 a s)
  have hrmq2_lo : (rnRmq2 a s).blkSigBase ≤ (rnRmq2 a s).microTblBase ∧
      (rnRmq2 a s).blkSigBase ≤ (rnRmq2 a s).stBase ∧
      (rnRmq2 a s).blkSigBase ≤ (rnRmq2 a s).logBase ∧
      (rnRmq2 a s).blkSigBase ≤ (rnRmq2 a s).powBase := by
    simpa only [hr2_eq] using
      rmqBuildProg_lo_bases (ws + 7 * n + 1) (n - 1) (ws + 42 * n + 12) (rnS11 a s)
  have hrmq1_v12 : RMQValid (rnRmq1 a s) (rnS12 a s).mem :=
    rmqValid_of_mem_eq h11.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun k hk => hs12_eq_s11 _ (by rw [hrmq1_arr]; rw [hrmq1_n] at hk; omega))
      (fun k hk => hs12_eq_s11 _ (by have := h11.2.2.2.2.2.2.2.1; omega))
      (fun k hk => hs12_eq_s11 _ (by have := h11.2.2.2.2.2.2.2.2.1; omega))
      (fun k hk => hs12_eq_s11 _ (by have := h11.2.2.2.2.2.2.2.2.2.1; omega))
      (fun k hk => hs12_eq_s11 _ (by have := h11.2.2.2.2.2.2.2.2.2.2.1; omega))
      (fun k hk => hs12_eq_s11 _ (by have := h11.2.2.2.2.2.2.2.2.2.2.2.1; omega))
  have hrmq2_bs_eq : (rnRmq2 a s).blkSigBase = ws + 42 * n + 12 := h12.2.2.2.2.2.2.1
  have hout_disj : ∀ nsvB, nsvB = ws + 8 * n ∨ nsvB = ws + 9 * n →
      ∀ addr,
        (a.outLBase ≤ addr ∧ addr < a.outLBase + 2 * n) ∨
        (a.outRBase ≤ addr ∧ addr < a.outRBase + 2 * n) ∨
        (a.outPBase ≤ addr ∧ addr < a.outPBase + 2 * n) →
        (addr < nsvB ∨ nsvB + n ≤ addr) ∧
        (addr < ws + 4 * n ∨ ws + 4 * n + n ≤ addr) ∧
        (addr < ws + 3 * n ∨ ws + 3 * n + n ≤ addr) ∧
        (addr < ws + 7 * n ∨ ws + 7 * n + n ≤ addr) ∧
        (addr < ws + 6 * n ∨ ws + 6 * n + n ≤ addr) ∧
        (addr < (rnRmq1 a s).blkSigBase ∨ (rnRmq1 a s).blkSigBase + 30 * n + 12 ≤ addr) ∧
        (addr < (rnRmq2 a s).blkSigBase ∨ (rnRmq2 a s).blkSigBase + 30 * n + 12 ≤ addr) := by
    intro nsvB hnsvB addr haddr
    have hout_ws : addr < ws ∨ ws + (87 * n + K + 28) ≤ addr := by
      rcases haddr with h | h | h
      · rcases hoL_ws with h' | h' <;> omega
      · rcases hoR_ws with h' | h' <;> omega
      · rcases hoP_ws with h' | h' <;> omega
    rw [hrmq1_bs_eq, hrmq2_bs_eq]
    rcases hnsvB with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  have he1 : EmitEnv ⟨rnRmq1 a s, rnRmq2 a s, ws + 4 * n, ws + 3 * n, ws + 7 * n, ws + 6 * n,
      ws + 8 * n, n, a.outLBase, a.outRBase, a.outPBase⟩ (rnX a s) (rnSA a s) (rnRevSA a s)
      (nsvLt (rnX a s)) (rnS12 a s) :=
    ⟨hn2, by rw [rnX, memList_length], hsa1, hsa2, hrmq1_v12, hrmq1_arr, by dsimp only; omega,
      h12.2.2.2.2.2.2.2.2.2.2.2.2.1, h12.1, by dsimp only; have := h12.2.1; omega,
      hs12_lcp1, hs12_rk1, hs12_revLcp, hs12_revRk, hs12_nsv1,
      fun i hi => nsvLt_gt (by rw [rnX, memList_length]; exact hi),
      fun i _ => by simpa [rnX, memList_length] using nsvLt_le_length (rnX a s) i,
      hv.outL_outR, hv.outL_outP, hv.outR_outP, hout_disj _ (Or.inl rfl),
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.2.2.1; omega,
      hrmq1_lo.1, hrmq1_lo.2.1, hrmq1_lo.2.2.1, hrmq1_lo.2.2.2,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.2.2.1; omega,
      hrmq2_lo.1, hrmq2_lo.2.1, hrmq2_lo.2.2.1, hrmq2_lo.2.2.2⟩
  have he2 : EmitEnv ⟨rnRmq1 a s, rnRmq2 a s, ws + 4 * n, ws + 3 * n, ws + 7 * n, ws + 6 * n,
      ws + 9 * n, n, a.outLBase, a.outRBase, a.outPBase⟩ (rnX a s) (rnSA a s) (rnRevSA a s)
      (nsvGt (rnX a s)) (rnS12 a s) :=
    ⟨hn2, by rw [rnX, memList_length], hsa1, hsa2, hrmq1_v12, hrmq1_arr, by dsimp only; omega,
      h12.2.2.2.2.2.2.2.2.2.2.2.2.1, h12.1, by dsimp only; have := h12.2.1; omega,
      hs12_lcp1, hs12_rk1, hs12_revLcp, hs12_revRk, hs12_nsv2,
      fun i hi => by
        rw [nsvGt_eq_nsvLt_toDual]
        exact nsvLt_gt (by simp only [List.length_map, rnX, memList_length]; exact hi),
      fun i _ => by
        rw [nsvGt_eq_nsvLt_toDual]
        simpa [rnX, memList_length] using nsvLt_le_length ((rnX a s).map OrderDual.toDual) i,
      hv.outL_outR, hv.outL_outP, hv.outR_outP, hout_disj _ (Or.inr rfl),
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq1_bs_eq]; have := h11.2.2.2.2.2.2.2.2.2.2.2.1; omega,
      hrmq1_lo.1, hrmq1_lo.2.1, hrmq1_lo.2.2.1, hrmq1_lo.2.2.2,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.2.1; omega,
      by dsimp only; rw [hrmq2_bs_eq]; have := h12.2.2.2.2.2.2.2.2.2.2.2.1; omega,
      hrmq2_lo.1, hrmq2_lo.2.1, hrmq2_lo.2.2.1, hrmq2_lo.2.2.2⟩
  -- Frontiers
  have hfr1 : (rnS1 a s).frontier = s.frontier := h1.2.2.1
  have hfr2 : (rnS2 a s).frontier = s.frontier := h2.2.2.1.trans hfr1
  have hfr3 : (rnS3 a s).frontier = s.frontier := h3.2.2.1.trans hfr2
  have hfr4 : (rnS4 a s).frontier = s.frontier := h4.2.2.2.1.trans hfr3
  have hfr5 : (rnS5 a s).frontier = s.frontier := h5.2.2.1.trans hfr4
  have hfr6 : (rnS6 a s).frontier = s.frontier := h6.2.2.2.1.trans hfr5
  have hfr7 : (rnS7 a s).frontier = s.frontier := h7.2.2.1.trans hfr6
  have hfr8 : (rnS8 a s).frontier = s.frontier := h8.2.2.2.1.trans hfr7
  have hfr9 : (rnS9 a s).frontier = s.frontier := h9.2.2.1.trans hfr8
  have hfr10 : (rnS10 a s).frontier = s.frontier := h10.2.2.1.trans hfr9
  have hfr11 : (rnS11 a s).frontier = s.frontier := h11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfr10
  have hfr12 : (rnS12 a s).frontier = s.frontier := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfr11
  -- Cost bound
  have hcost : memoryCost (runsBuildTables a) s ≤ 1550 * n + 40 * K + 300 := by
    unfold runsBuildTables; dsimp only
    rw [memoryCost_bind', hs1_eq, memoryCost_bind', hs2_eq, memoryCost_bind', hs3_eq,
      memoryCost_bind', hs4_eq, memoryCost_bind', hs5_eq, memoryCost_bind', hs6_eq,
      memoryCost_bind', hs7_eq, memoryCost_bind', hs8_eq, memoryCost_bind', hs9_eq,
      memoryCost_bind', hs10_eq, memoryCost_bind', hs11_eq, memoryCost_bind', memoryCost_pure]
    have hc1 := h1.2.2.2; have hc2 := h2.2.2.2; have hc3 := h3.2.2.2
    have hc4 := h4.2.2.2.2; have hc5 := h5.2.2.2; have hc6 := h6.2.2.2.2
    have hc7 := h7.2.2.2; have hc8 := h8.2.2.2.2; have hc9 := h9.2.2.2
    have hc10 := h10.2.2.2
    have hc11 := h11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hc12 := h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [n, K, ws, d3, k4, d5, k6, d7, k8] at hc1 hc2 hc3 hc4 hc5 hc6
    dsimp only [n, K, ws, d3, k4, d5, k6, d7, k8] at hc7 hc8 hc9 hc10 hc11 hc12 ⊢
    omega
  exact ⟨hfr1, hfr2, hfr3, hfr4, hfr5, hfr6, hfr7, hfr8, hfr9, hfr10, hfr11, hfr12,
    fun k hk => by rw [hs1_txt k hk]; exact le_of_lt (hv.chars_lt k hk),
    hd3_v, hk4_d, hsa1, hs3_T, fun r hr => by simp only [rnSA, memList_getElem],
    hd5_v, hk6_d, hsa2, hs5_T, fun r hr => by simp only [rnRevSA, memList_getElem],
    hd7_v, hk8_d, hsa3, hs7_T, fun r hr => by simp only [rnDualSA, memList_getElem],
    hnsv1_d, hnsv2_d, he1, he2, hrmq1_bs_eq, hrmq2_bs_eq, hpres_ws, hcost⟩

private theorem runsBuildTables_realizes :
    Realizes .exact runsBuildTables (WordEncoding.encode (α := RunsArgs))
      (WordEncoding.encode (α := RMQMeta × RMQMeta))
      (fun w a s =>
        RunsValid a s.mem ∧ 2 ≤ a.n ∧
        Fits w (a.txtBase + a.n + 2) ∧
        Fits w (a.wsBase + runsWsSize a.n a.K) ∧
        Fits w (a.outLBase + 2 * a.n) ∧
        Fits w (a.outRBase + 2 * a.n) ∧
        Fits w (a.outPBase + 2 * a.n) ∧
        Fits w (2 * a.n + 2) ∧ Fits w a.K)
      (fun a _ => 31 * a.n) := by
  unfold runsBuildTables
  realize [buildRevProg_realizes, buildDualProg_realizes, dc3Prog_realizes, kasaiProg_realizes,
    nsvProg_realizes, rmqBuildProg_realizes]
  all_goals
    obtain ⟨hv, hn2, hft, hfws, hfoL, hfoR, hfoP, hf2n, hfK⟩ := h
    have hdc3_ws : dc3WsSize d.n d.K = 15 * d.n + d.K + 4 := rfl
    have hws_sub : ∀ k, k ≤ d.wsBase + runsWsSize d.n d.K → Fits w k := fun k hk => hfws.of_le hk
    try first
      | exact hft.of_le (by omega)
      | exact hf2n.of_le (by omega)
      | exact hfK
      | exact hws_sub _ (by dsimp [runsWsSize]; omega)
      | (have := hv.txt_ws; dsimp [runsWsSize] at this; rcases this with h | h <;>
          first | exact Or.inl (by omega) | exact Or.inr (by omega))
      | omega
  all_goals
    have st := buildRunsStages hv hn2
    first
      | exact st.hdual_bd
      | exact st.hdc3_1
      | exact st.hkas_1
      | exact ⟨rnX d s, rnSA d s, by rw [rnX, memList_length], st.hsa_1, st.hs3_T, st.hs3_sa⟩
      | exact st.hdc3_2
      | exact st.hkas_2
      | exact ⟨(rnX d s).reverse, rnRevSA d s, by simp [rnX, memList_length], st.hsa_2,
          st.hs5_T, st.hs5_sa⟩
      | exact st.hdc3_3
      | exact st.hkas_3
      | exact ⟨dualList d.K (rnX d s), rnDualSA d s,
          by rw [length_dualList, rnX, memList_length],
          st.hsa_3, st.hs7_T, st.hs7_sa⟩
      | exact st.hnsv_1
      | exact st.hnsv_2

private theorem validHistory_runsBuildTables {w : ℕ} {a : RunsArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : RunsValid a s.mem) (hn2 : 2 ≤ a.n)
    (htxt : a.txtBase + a.n ≤ s.frontier)
    (hws : a.wsBase + runsWsSize a.n a.K ≤ s.frontier) (hfK : Fits w a.K) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (runsBuildTables a)) := by
  have st := buildRunsStages hv hn2
  have hdc3_ws : dc3WsSize a.n a.K = 15 * a.n + a.K + 4 := rfl
  dsimp only [runsWsSize] at hws
  unfold runsBuildTables; dsimp only
  have hv1 := validHistory_buildRevProg (srcBase := a.txtBase) (dstBase := a.wsBase) (n := a.n)
    hwf htxt (by omega)
  refine validHistory_bind_step hv1 ?_
  have hwf1 : Memory.WellFormed w (rnS1 a s) := wellFormed_clientState hwf hv1
  have hv2 := validHistory_buildDualProg (srcBase := a.txtBase) (dstBase := a.wsBase + a.n)
    (K := a.K) (n := a.n) hwf1 (by rw [st.hfr1]; omega) (by rw [st.hfr1]; omega) hfK
  refine validHistory_bind_step hv2 ?_
  have hwf2 : Memory.WellFormed w (rnS2 a s) := wellFormed_clientState hwf1 hv2
  have hv3 := validHistory_dc3Prog hwf2 st.hdc3_1 (by dsimp only; rw [st.hfr2]; omega)
    (by dsimp only; rw [st.hfr2]; omega) (by dsimp only; rw [st.hfr2]; omega)
  refine validHistory_bind_step hv3 ?_
  have hwf3 : Memory.WellFormed w (rnS3 a s) := wellFormed_clientState hwf2 hv3
  have hv4 := validHistory_kasaiProg hwf3 st.hkas_1 (T := rnX a s) (sa := rnSA a s)
    (by rw [rnX, memList_length]) st.hsa_1 st.hs3_sa
    (by dsimp only; rw [st.hfr3]; omega) (by dsimp only; rw [st.hfr3]; omega)
    (by dsimp only; rw [st.hfr3]; omega) (by dsimp only; rw [st.hfr3]; omega)
  refine validHistory_bind_step hv4 ?_
  have hwf4 : Memory.WellFormed w (rnS4 a s) := wellFormed_clientState hwf3 hv4
  have hv5 := validHistory_dc3Prog hwf4 st.hdc3_2 (by dsimp only; rw [st.hfr4]; omega)
    (by dsimp only; rw [st.hfr4]; omega) (by dsimp only; rw [st.hfr4]; omega)
  refine validHistory_bind_step hv5 ?_
  have hwf5 : Memory.WellFormed w (rnS5 a s) := wellFormed_clientState hwf4 hv5
  have hv6 := validHistory_kasaiProg hwf5 st.hkas_2 (T := (rnX a s).reverse) (sa := rnRevSA a s)
    (by simp [rnX, memList_length]) st.hsa_2 st.hs5_sa
    (by dsimp only; rw [st.hfr5]; omega) (by dsimp only; rw [st.hfr5]; omega)
    (by dsimp only; rw [st.hfr5]; omega) (by dsimp only; rw [st.hfr5]; omega)
  refine validHistory_bind_step hv6 ?_
  have hwf6 : Memory.WellFormed w (rnS6 a s) := wellFormed_clientState hwf5 hv6
  have hv7 := validHistory_dc3Prog hwf6 st.hdc3_3 (by dsimp only; rw [st.hfr6]; omega)
    (by dsimp only; rw [st.hfr6]; omega) (by dsimp only; rw [st.hfr6]; omega)
  refine validHistory_bind_step hv7 ?_
  have hwf7 : Memory.WellFormed w (rnS7 a s) := wellFormed_clientState hwf6 hv7
  have hv8 := validHistory_kasaiProg hwf7 st.hkas_3 (T := dualList a.K (rnX a s))
    (sa := rnDualSA a s) (by rw [length_dualList, rnX, memList_length]) st.hsa_3 st.hs7_sa
    (by dsimp only; rw [st.hfr7]; omega) (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7]; omega) (by dsimp only; rw [st.hfr7]; omega)
  refine validHistory_bind_step hv8 ?_
  have hwf8 : Memory.WellFormed w (rnS8 a s) := wellFormed_clientState hwf7 hv8
  have hv9 := validHistory_nsvProg hwf8 st.hnsv_1 (by rw [st.hfr8]; omega)
    (by rw [st.hfr8]; omega) (by rw [st.hfr8]; omega)
  refine validHistory_bind_step hv9 ?_
  have hwf9 : Memory.WellFormed w (rnS9 a s) := wellFormed_clientState hwf8 hv9
  have hv10 := validHistory_nsvProg hwf9 st.hnsv_2 (by rw [st.hfr9]; omega)
    (by rw [st.hfr9]; omega) (by rw [st.hfr9]; omega)
  refine validHistory_bind_step hv10 ?_
  have hwf10 : Memory.WellFormed w (rnS10 a s) := wellFormed_clientState hwf9 hv10
  have hv11 := validHistory_rmqBuildProg (arrBase := a.wsBase + 4 * a.n + 1) (n := a.n - 1)
    (rmqBase := a.wsBase + 12 * a.n) hwf10 (by omega) (by omega)
    (by rw [st.hfr10]; omega) (by rw [st.hfr10]; omega)
  refine validHistory_bind_step hv11 ?_
  have hwf11 : Memory.WellFormed w (rnS11 a s) := wellFormed_clientState hwf10 hv11
  have hv12 := validHistory_rmqBuildProg (arrBase := a.wsBase + 7 * a.n + 1) (n := a.n - 1)
    (rmqBase := a.wsBase + 42 * a.n + 12) hwf11 (by omega) (by omega)
    (by rw [st.hfr11]; omega) (by rw [st.hfr11]; omega)
  exact validHistory_bind_step hv12 (validHistory_pure _ _ _)

/-! ## Top-level specification, realization, and admissibility of `runsProg` -/

/-- Full functional specification of `runsProg`: returns `count ≤ 2 * a.n` triples written into
`(outLBase, outRBase, outPBase)` such that every emitted triple is a genuine run of `x` (zero false
positives) and every run of `x` appears at some index `< count` (100% coverage), using at most
`1700 * a.n + 40 * a.K + 300` memory operations. -/
theorem runsProg_spec {a : RunsArgs} {s : Memory.State} (hv : RunsValid a s.mem) :
    let x := memList s.mem a.txtBase a.n
    let count := (Memory.spec 0).clientResult s (runsProg a)
    let s' := (Memory.spec 0).clientState s (runsProg a)
    count ≤ 2 * a.n ∧
    (∀ idx < count, IsRun x ⟨s'.mem (a.outLBase + idx), s'.mem (a.outRBase + idx),
      s'.mem (a.outPBase + idx)⟩) ∧
    (∀ run, IsRun x run →
      ∃ idx < count, s'.mem (a.outLBase + idx) = run.l ∧
        s'.mem (a.outRBase + idx) = run.r ∧ s'.mem (a.outPBase + idx) = run.p) ∧
    (∀ addr,
      (addr < a.outLBase ∨ a.outLBase + 2 * a.n ≤ addr) →
      (addr < a.outRBase ∨ a.outRBase + 2 * a.n ≤ addr) →
      (addr < a.outPBase ∨ a.outPBase + 2 * a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + runsWsSize a.n a.K ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (runsProg a) s ≤ 1700 * a.n + 40 * a.K + 300 := by
  dsimp only
  unfold runsProg; dsimp only
  by_cases hn2 : a.n < 2
  · rw [ite_eq_left hn2, clientResult_pure, clientState_pure, memoryCost_pure]
    refine ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun run hrun => ?_,
      fun _ _ _ _ _ => rfl, rfl, by omega⟩
    exfalso
    have hp := hrun.p_pos; have h2p := hrun.two_mul_p_le; have hr := hrun.r_lt_length
    rw [memList_length] at hr; omega
  · rw [ite_eq_right hn2]
    have st := buildRunsStages hv (by omega)
    have ⟨htbl_r, htbl_s⟩ := runsBuildTables_res_state a s
    let e1 : RunsEmitArgs :=
      ⟨rnRmq1 a s, rnRmq2 a s, a.wsBase + 4 * a.n, a.wsBase + 3 * a.n, a.wsBase + 7 * a.n,
        a.wsBase + 6 * a.n, a.wsBase + 8 * a.n, a.n, a.outLBase, a.outRBase, a.outPBase⟩
    let e2 : RunsEmitArgs :=
      ⟨rnRmq1 a s, rnRmq2 a s, a.wsBase + 4 * a.n, a.wsBase + 3 * a.n, a.wsBase + 7 * a.n,
        a.wsBase + 6 * a.n, a.wsBase + 9 * a.n, a.n, a.outLBase, a.outRBase, a.outPBase⟩
    have hp1 := runsEmitPassProg_spec (cnt₀ := 0) st.he1 (Nat.zero_le _)
    dsimp only at hp1
    set cnt1 := (Memory.spec 0).clientResult (rnS12 a s)
      (runsEmitPassProg ((⟨rnRmq1 a s, rnRmq2 a s, a.wsBase + 4 * a.n,
        a.wsBase + 3 * a.n, a.wsBase + 7 * a.n, a.wsBase + 6 * a.n,
        a.wsBase + 8 * a.n, a.n, a.outLBase, a.outRBase, a.outPBase⟩ : RunsEmitArgs), 0))
    have hcnt1_le : cnt1 ≤ a.n := by have := hp1.2.1; omega
    have he2_13 := emitEnv_pres st.he2 hp1.2.2.2.2.2.1
    have hp2 := runsEmitPassProg_spec (cnt₀ := cnt1) he2_13 hcnt1_le
    dsimp only at hp2
    dsimp only [cnt1] at hp2 hcnt1_le
    have hx_mem : ∀ a' ∈ rnX a s, 1 ≤ a' ∧ a' < a.K := fun a' ha' => by
      rw [rnX, List.mem_iff_getElem] at ha'
      obtain ⟨i, hi, rfl⟩ := ha'
      rw [memList_length] at hi; rw [memList_getElem]
      exact ⟨hv.chars_pos i hi, hv.chars_lt i hi⟩
    rw [clientResult_bind, htbl_r, htbl_s, clientResult_bind,
      clientState_bind, htbl_r, htbl_s, clientState_bind,
      memoryCost_bind', htbl_r, htbl_s, memoryCost_bind']
    dsimp only
    refine ⟨by have := hp2.2.1; omega, fun idx hidx => ?_, fun run hrun => ?_,
      fun addr h1 h2 h3 h4 => (hp2.2.2.2.2.2.1 addr h1 h2 h3).trans
        ((hp1.2.2.2.2.2.1 addr h1 h2 h3).trans (st.hpres12 addr h4)),
      hp2.2.2.2.2.2.2.1.trans (hp1.2.2.2.2.2.2.1.trans st.hfr12), by
        have := st.hcost; have := hp1.2.2.2.2.2.2.2; have := hp2.2.2.2.2.2.2.2; omega⟩
    · by_cases hlt1 : idx < cnt1
      · obtain ⟨hL, hR, hP⟩ := hp2.2.2.1 idx hlt1
        obtain ⟨i, hi, hjlt, h2p, eL, eR, eP⟩ := hp1.2.2.2.1 idx (Nat.zero_le _) hlt1
        rw [hL, hR, hP, eL, eR, eP]
        exact isRun_of_nsvLt (x := rnX a s) (by rw [rnX, memList_length]; exact hi)
          (by rw [rnX, memList_length]; exact hjlt) h2p
      · obtain ⟨i, hi, hjlt, h2p, eL, eR, eP⟩ := hp2.2.2.2.1 idx (by omega) hidx
        rw [eL, eR, eP]
        exact isRun_of_nsvGt hx_mem (by rw [rnX, memList_length]; exact hi)
          (by rw [rnX, memList_length]; exact hjlt) h2p
    · obtain ⟨i, hil, hip, hlt, hcases⟩ := exists_nsv_root_lt_length_of_isRun hrun
      have ⟨hfwd, hbwd⟩ := lce_eq_of_isRun hrun hil hip
      have hp_pos : 0 < run.p := hrun.p_pos
      have h2p : 2 * run.p ≤ run.r - run.l + 1 := hrun.two_mul_p_le
      have hi_lt : i < a.n := by rw [memList_length] at hlt; omega
      have hj_lt : i + run.p < a.n := by rw [memList_length] at hlt; exact hlt
      rcases hcases with hnsv | hnsv
      · obtain ⟨idx, _, hidx1, eL, eR, eP⟩ := hp1.2.2.2.2.1 i hi_lt
          (by rw [rnX, hnsv]; exact hj_lt)
          (by rw [rnX, hnsv, hfwd, hbwd]; omega)
        obtain ⟨hL, hR, hP⟩ := hp2.2.2.1 idx hidx1
        refine ⟨idx, by have := hp2.1; omega, ?_, ?_, ?_⟩
        · rw [hL, eL, rnX, hnsv, hbwd]; omega
        · rw [hR, eR, rnX, hnsv, hfwd]; omega
        · rw [hP, eP, rnX, hnsv]; omega
      · obtain ⟨idx, _, hidx2, eL, eR, eP⟩ := hp2.2.2.2.2.1 i hi_lt
          (by rw [rnX, hnsv]; exact hj_lt)
          (by rw [rnX, hnsv, hfwd, hbwd]; omega)
        refine ⟨idx, hidx2, ?_, ?_, ?_⟩
        · rw [eL, rnX, hnsv, hbwd]; omega
        · rw [eR, rnX, hnsv, hfwd]; omega
        · rw [eP, rnX, hnsv]; omega

/-- Exact Word-RAM realization of `runsProg` with `31 * a.n` local control work. -/
theorem runsProg_realizes :
    Realizes .exact runsProg (WordEncoding.encode (α := RunsArgs))
      (WordEncoding.encode (α := ℕ))
      (fun w a s =>
        RunsValid a s.mem ∧
        Fits w (a.txtBase + a.n + 2) ∧
        Fits w (a.wsBase + runsWsSize a.n a.K) ∧
        Fits w (a.outLBase + 2 * a.n) ∧
        Fits w (a.outRBase + 2 * a.n) ∧
        Fits w (a.outPBase + 2 * a.n) ∧
        Fits w (2 * a.n + 2) ∧ Fits w a.K)
      (fun a _ => 31 * a.n) := by
  unfold runsProg
  realize [runsBuildTables_realizes, runsEmitPassProg_realizes]
  all_goals
    obtain ⟨hv, hft, hfws, hfoL, hfoR, hfoP, hf2n, hfK⟩ := h
    try first
      | exact hv
      | exact hft
      | exact hfws
      | exact hfoL
      | exact hfoR
      | exact hfoP
      | exact hf2n
      | exact hfK
      | exact hfws.of_le (by dsimp [runsWsSize]; omega)
      | (split_ifs <;> omega)
      | omega
  all_goals
    have st := buildRunsStages hv (by omega)
    have ⟨htbl_r, htbl_s⟩ := runsBuildTables_res_state d s
    rw [htbl_r]
    rw [htbl_s]
    dsimp only
    first
      | exact ⟨rnX d s, rnSA d s, rnRevSA d s, nsvLt (rnX d s), st.he1, Nat.zero_le _,
          hfws.of_le (by dsimp [runsWsSize]; omega),
          hfws.of_le (by dsimp [runsWsSize]; omega), hfws.of_le (by dsimp [runsWsSize]; omega),
          hfws.of_le (by dsimp [runsWsSize]; omega), hfws.of_le (by dsimp [runsWsSize]; omega),
          hfoL, hfoR, hfoP,
          hfws.of_le (by rw [st.hrmq1_bs_eq]; dsimp [runsWsSize]; omega),
          hfws.of_le (by rw [st.hrmq2_bs_eq]; dsimp [runsWsSize]; omega), hf2n⟩
      | (have hp1 := runsEmitPassProg_spec (cnt₀ := 0) st.he1 (Nat.zero_le _)
         dsimp only at hp1
         exact ⟨rnX d s, rnSA d s, rnRevSA d s, nsvGt (rnX d s),
           emitEnv_pres st.he2 hp1.2.2.2.2.2.1, by have := hp1.2.1; omega,
           hfws.of_le (by dsimp [runsWsSize]; omega),
           hfws.of_le (by dsimp [runsWsSize]; omega), hfws.of_le (by dsimp [runsWsSize]; omega),
           hfws.of_le (by dsimp [runsWsSize]; omega), hfws.of_le (by dsimp [runsWsSize]; omega),
           hfoL, hfoR, hfoP,
           hfws.of_le (by rw [st.hrmq1_bs_eq]; dsimp [runsWsSize]; omega),
           hfws.of_le (by rw [st.hrmq2_bs_eq]; dsimp [runsWsSize]; omega), hf2n⟩)

/-- Admissibility of `runsProg`. -/
theorem validHistory_runsProg {w : ℕ} {a : RunsArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : RunsValid a s.mem)
    (htxt : a.txtBase + a.n ≤ s.frontier)
    (hoL : a.outLBase + 2 * a.n ≤ s.frontier)
    (hoR : a.outRBase + 2 * a.n ≤ s.frontier)
    (hoP : a.outPBase + 2 * a.n ≤ s.frontier)
    (hws : a.wsBase + runsWsSize a.n a.K ≤ s.frontier)
    (hfK : Fits w a.K) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (runsProg a)) := by
  unfold runsProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun hn2 => ?_)
  have st := buildRunsStages hv (by omega)
  have ⟨htbl_r, htbl_s⟩ := runsBuildTables_res_state a s
  have hv_tbl := validHistory_runsBuildTables hwf hv (by omega) htxt hws hfK
  refine validHistory_bind_step hv_tbl ?_
  have hwf12 := wellFormed_clientState hwf hv_tbl
  rw [htbl_s] at hwf12 ⊢
  rw [htbl_r]
  dsimp only [runsWsSize] at hws ⊢
  have hv_p1 := validHistory_runsEmitPassProg hwf12 st.he1 (Nat.zero_le _)
    (by dsimp only; rw [st.hfr12]; omega) (by dsimp only; rw [st.hfr12]; omega)
    (by dsimp only; rw [st.hfr12]; omega) (by dsimp only; rw [st.hfr12]; omega)
    (by dsimp only; rw [st.hfr12]; omega) (by dsimp only; rw [st.hfr12]; omega)
    (by dsimp only; rw [st.hfr12]; omega) (by dsimp only; rw [st.hfr12]; omega)
    (by dsimp only; rw [st.hfr12, st.hrmq1_bs_eq]; omega)
    (by dsimp only; rw [st.hfr12, st.hrmq2_bs_eq]; omega)
  refine validHistory_bind_step hv_p1 ?_
  have hwf13 := wellFormed_clientState hwf12 hv_p1
  have hp1 := runsEmitPassProg_spec (cnt₀ := 0) st.he1 (Nat.zero_le _)
  dsimp only at hp1
  have hfr13 : ((Memory.spec 0).clientState (rnS12 a s) _).frontier = s.frontier :=
    hp1.2.2.2.2.2.2.1.trans st.hfr12
  exact validHistory_runsEmitPassProg hwf13 (emitEnv_pres st.he2 hp1.2.2.2.2.2.1)
    (by dsimp only; have := hp1.2.1; omega)
    (by dsimp only; rw [hfr13]; omega) (by dsimp only; rw [hfr13]; omega)
    (by dsimp only; rw [hfr13]; omega) (by dsimp only; rw [hfr13]; omega)
    (by dsimp only; rw [hfr13]; omega) (by dsimp only; rw [hfr13]; omega)
    (by dsimp only; rw [hfr13]; omega) (by dsimp only; rw [hfr13]; omega)
    (by dsimp only; rw [hfr13, st.hrmq1_bs_eq]; omega)
    (by dsimp only; rw [hfr13, st.hrmq2_bs_eq]; omega)

end Papers.arxiv_1810_02099
