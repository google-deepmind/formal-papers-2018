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

public import Papers.arxiv_1810_02099.WordRAM.RMQTables

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Linear-Time RMQ Preprocessing (`rmqBuildProg`) on the Word RAM

Builds the Fischer–Heun (2006) RMQ data structure (`RMQValid`) for an array `arrBase[0..n)`
(`1 ≤ n`) inside the workspace `[rmqBase, rmqBase + 30 * n + 12)` in `O(n)` memory operations
with zero local work (`Realizes .exact ... (fun _ _ => 0)`):

1. `rmqPow2Prog`: computes `2 ^ k` in `k` steps (`2 ^ (2 * b) = S ≤ n + 4`).
2. `rmqFillLogProg`: fills `floorLog[i] = ⌊log₂ i⌋` for `1 ≤ i ≤ M` in `≤ 2 * M + 2` ops.
3. `rmqFillPowProg`: fills `pow2[k] = 2 ^ k` for `0 ≤ k < K` in `K` ops.
4. `rmqBlockSigProg`: computes the `2 * b`-bit monotone-stack ballot signature of block `blk`
   in `≤ 10 * b` amortized ops.
5. `rmqFillMicroProg`: lazily fills `microTbl[sig, i, j]` for an unseen signature `sig` in
   `≤ 5 * b * b + 1` ops (executed at most once per `sig < S`, total `≤ 6 * (n + 4)` ops).
6. `rmqSparseTableProg`: fills levels `1..K-1` of the block-minima sparse table in
   `≤ 5 * K * M + 2 * K` ops.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write


/-! ## Phase 4: Block loop (signatures + lazy micro-tables + sparse table row 0) -/

/-- Lazily fills the micro-table for `sig` if `seenBase[sig] = 0`. -/
private def rmqEnsureMicroProg (d : (RMQMeta × ℕ) × ℕ × ℕ) : Memory.Prog Unit := do
  let rmq := d.1.1
  let seenBase := d.1.2
  let blk := d.2.1
  let sig := d.2.2
  let seen ← Memory.read (seenBase + sig)
  if seen = 0 then do
    Memory.write (seenBase + sig) 1
    rmqFillMicroProg (rmq.arrBase, rmq.n, rmq.b, blk * rmq.b,
      rmq.microTblBase + sig * (rmq.b * rmq.b))
  else
    pure ()

private theorem rmqEnsureMicroProg_realizes :
    Realizes .exact rmqEnsureMicroProg (WordEncoding.encode (α := (RMQMeta × ℕ) × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ =>
        let rmq := d.1.1; let seenBase := d.1.2; let blk := d.2.1; let sig := d.2.2
        Fits w (seenBase + sig) ∧ Fits w (rmq.arrBase + rmq.n) ∧
        Fits w (blk * rmq.b + rmq.b) ∧
        Fits w (rmq.microTblBase + sig * (rmq.b * rmq.b) + rmq.b * rmq.b) ∧ Fits w 1)
      (fun _ _ => 0) := by
  unfold rmqEnsureMicroProg
  realize [rmqFillMicroProg_realizes]
  all_goals
    obtain ⟨hfs, hfa, hfb, hfm, hf1⟩ := h
    first
    | exact hfs.of_le (by omega)
    | exact hfa.of_le (by omega)
    | exact hfb.of_le (by omega)
    | exact hfm.of_le (by omega)
    | exact hf1

/-- One block iteration: computes `sig = blkSig[blk]`, lazily fills `microTbl[sig]` if unseen,
and writes `st[0 * M + blk] = blk * b + microTbl[sig, 0, b - 1]`. -/
private def rmqBlockLoopStep (d : (RMQMeta × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let rmq := d.1.1
  let seenBase := d.1.2.1
  let stkBase := d.1.2.2
  let blk := d.2
  let _ ← Memory.read rmq.arrBase
  let sig ← rmqBlockSigProg (rmq.arrBase, rmq.n, rmq.b, stkBase, blk)
  Memory.write (rmq.blkSigBase + blk) sig
  rmqEnsureMicroProg ((rmq, seenBase), blk, sig)
  let sigBase := rmq.microTblBase + sig * (rmq.b * rmq.b)
  let off ← Memory.read (sigBase + (rmq.b - 1))
  Memory.write (rmq.stBase + blk) (blk * rmq.b + off)
  pure (blk + 1)

/-- Contiguous layout of the RMQ regions inside `[rmq.blkSigBase, stkBase + rmq.b)` disjoint from
`[rmq.arrBase, rmq.arrBase + rmq.n)`. -/
private structure RMQLayout (rmq : RMQMeta) (seenBase stkBase : ℕ) : Prop where
  n_pos : 1 ≤ rmq.n
  b_eq : rmq.b = rmqBlockSize rmq.n
  M_eq : rmq.M = rmqNumBlocks rmq.n
  K_eq : rmq.K = rmqLevels rmq.n
  S_eq : rmq.S = rmqNumSigs rmq.n
  seen_eq : seenBase = rmq.blkSigBase + rmq.M
  mic_eq : rmq.microTblBase = seenBase + rmq.S
  st_eq : rmq.stBase = rmq.microTblBase + rmq.S * (rmq.b * rmq.b)
  log_eq : rmq.logBase = rmq.stBase + rmq.K * rmq.M
  pow_eq : rmq.powBase = rmq.logBase + (rmq.M + 1)
  stk_eq : stkBase = rmq.powBase + rmq.K
  arr_disj : rmq.arrBase + rmq.n ≤ rmq.blkSigBase ∨ stkBase + rmq.b ≤ rmq.arrBase

private theorem RMQLayout.end_le {rmq : RMQMeta} {seenBase stkBase : ℕ}
    (hL : RMQLayout rmq seenBase stkBase) :
    stkBase + rmq.b ≤ rmq.blkSigBase + 30 * rmq.n + 12 := by
  have hsp := rmqBuild_space_bound hL.n_pos
  rw [hL.stk_eq, hL.pow_eq, hL.log_eq, hL.st_eq, hL.mic_eq, hL.seen_eq,
    hL.b_eq, hL.M_eq, hL.K_eq, hL.S_eq]
  dsimp only at hsp; omega

private theorem rmqBlockLoopStep_realizes :
    Realizes .exact rmqBlockLoopStep
      (WordEncoding.encode (α := (RMQMeta × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1.1; let seenBase := d.1.2.1; let stkBase := d.1.2.2; let blk := d.2
        RMQLayout rmq seenBase stkBase ∧ blk < rmq.M ∧
        (∀ sig < rmq.S, s.mem (seenBase + sig) ≠ 0 →
          s.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1)) < rmq.b) ∧
        Fits w (rmq.arrBase + rmq.n) ∧ Fits w (rmq.blkSigBase + 30 * rmq.n + 12))
      (fun _ _ => 0) := by
  have hbasic : ∀ {w : ℕ} {rmq : RMQMeta} {seenBase stkBase blk : ℕ},
      RMQLayout rmq seenBase stkBase → blk < rmq.M →
      1 ≤ rmq.n ∧ 1 ≤ rmq.b ∧ 1 ≤ rmq.M ∧ rmq.M ≤ rmq.n ∧ rmq.M * rmq.b ≤ 2 * rmq.n ∧
      1 ≤ rmq.K ∧ rmq.M ≤ rmq.K * rmq.M ∧ rmq.S * (rmq.b * rmq.b) ≤ rmq.n + 4 ∧
      rmq.S ≤ rmq.S * (rmq.b * rmq.b) ∧ rmq.S = 2 ^ (2 * rmq.b) ∧
      stkBase + rmq.b ≤ rmq.blkSigBase + 30 * rmq.n + 12 ∧
      (rmq.arrBase + rmq.n ≤ stkBase ∨ stkBase + rmq.b ≤ rmq.arrBase) ∧
      blk * rmq.b + rmq.b ≤ rmq.M * rmq.b := by
    intro _ rmq seenBase stkBase blk hL hblk
    have hn := hL.n_pos
    have hb : 1 ≤ rmq.b := hL.b_eq ▸ rmqBlockSize_pos rmq.n
    have ⟨hM1, hMn, _, _, hMb⟩ := hL.b_eq ▸ hL.M_eq ▸ rmqNumBlocks_bounds hn
    have hK1 : 1 ≤ rmq.K := hL.K_eq ▸ rmqLevels_pos rmq.n
    have hKM : rmq.M ≤ rmq.K * rmq.M := Nat.le_mul_of_pos_left _ hK1
    have hSsq : rmq.S * (rmq.b * rmq.b) ≤ rmq.n + 4 :=
      hL.b_eq ▸ hL.S_eq ▸ rmqNumSigs_mul_sq_le hn
    have hS_le : rmq.S ≤ rmq.S * (rmq.b * rmq.b) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
    have hSeq : rmq.S = 2 ^ (2 * rmq.b) := by rw [hL.S_eq, hL.b_eq]; rfl
    have hend := hL.end_le
    have hseen_eq := hL.seen_eq; have hmic_eq := hL.mic_eq; have hst_eq := hL.st_eq
    have hlog_eq := hL.log_eq; have hpow_eq := hL.pow_eq; have hstk_eq := hL.stk_eq
    have hdisj_arr := hL.arr_disj
    have hdisj_stk : rmq.arrBase + rmq.n ≤ stkBase ∨ stkBase + rmq.b ≤ rmq.arrBase := by
      rcases hdisj_arr with h | h <;> omega
    have hbb_le : blk * rmq.b + rmq.b ≤ rmq.M * rmq.b := by
      have := Nat.mul_le_mul_right rmq.b (Nat.succ_le_of_lt hblk)
      rw [Nat.succ_mul] at this; exact this
    exact ⟨hn, hb, hM1, hMn, hMb, hK1, hKM, hSsq, hS_le, hSeq, hend, hdisj_stk, hbb_le⟩
  unfold rmqBlockLoopStep
  realize [rmqBlockSigProg_realizes, rmqEnsureMicroProg_realizes]
  all_goals
    obtain ⟨hL, hblk, hseen_bd, hfa, hfrmq⟩ := h
    obtain ⟨hn, hb, hM1, hMn, hMb, hK1, hKM, hSsq, hS_le, hSeq, hend, hdisj_stk, hbb_le⟩ :=
      hbasic (w := w) hL hblk
    have hseen_eq := hL.seen_eq; have hmic_eq := hL.mic_eq; have hst_eq := hL.st_eq
    have hlog_eq := hL.log_eq; have hpow_eq := hL.pow_eq; have hstk_eq := hL.stk_eq
    have hdisj_arr := hL.arr_disj
    try exact hfa.of_le (by omega)
    try exact hfrmq.of_le (by omega)
    try exact hdisj_stk
    try omega
  all_goals
    set sig := (Memory.spec 0).clientResult s
      (rmqBlockSigProg (d.1.1.arrBase, d.1.1.n, d.1.1.b, d.1.2.2, d.2))
    set s1 := (Memory.spec 0).clientState s
      (rmqBlockSigProg (d.1.1.arrBase, d.1.1.n, d.1.1.b, d.1.2.2, d.2))
    have hsig_spec := rmqBlockSigProg_spec (arrBase := d.1.1.arrBase) (n := d.1.1.n)
      (b := d.1.1.b) (stkBase := d.1.2.2) (blk := d.2) (s := s) hdisj_stk
    have hsig_lt : sig < d.1.1.S := by
      dsimp only [sig]
      rw [hsig_spec.1, hSeq, ← ballotBits_length
        (blockVal (fun t => s.mem (d.1.1.arrBase + t)) d.1.1.n d.1.1.b d.2) d.1.1.b]
      exact bitsToNat_lt_two_pow _
    have hsig_hi : d.1.1.microTblBase + sig * (d.1.1.b * d.1.1.b) + d.1.1.b * d.1.1.b ≤
        d.1.1.microTblBase + d.1.1.S * (d.1.1.b * d.1.1.b) := by
      have := Nat.mul_le_mul_right (d.1.1.b * d.1.1.b) (Nat.succ_le_of_lt hsig_lt)
      rw [Nat.succ_mul] at this; omega
    have hb1 : d.1.1.b - 1 < d.1.1.b * d.1.1.b := by
      have := Nat.le_mul_self d.1.1.b; omega
    try exact hfrmq.of_le (by omega)
  · set s2 : Memory.State := ⟨Function.update s1.mem (d.1.1.blkSigBase + d.2) sig, s1.frontier⟩
    have hoff_lt : ((Memory.spec 0).clientState s2
        (rmqEnsureMicroProg ((d.1.1, d.1.2.1), d.2, sig))).mem
        (d.1.1.microTblBase + sig * (d.1.1.b * d.1.1.b) + (d.1.1.b - 1)) < d.1.1.b := by
      unfold rmqEnsureMicroProg; dsimp only; rw [clientState_bind_read]
      by_cases h0 : s2.mem (d.1.2.1 + sig) = 0
      · rw [ite_eq_left h0, clientState_bind_write]
        have hfmic := rmqFillMicroProg_spec (arrBase := d.1.1.arrBase) (n := d.1.1.n)
          (b := d.1.1.b) (blk := d.2)
          (sigBase := d.1.1.microTblBase + sig * (d.1.1.b * d.1.1.b))
          (s := ⟨Function.update s2.mem (d.1.2.1 + sig) 1, s2.frontier⟩)
          (by rcases hdisj_arr with h | h <;> omega)
        have harg := hfmic.1 0 (d.1.1.b - 1) (Nat.zero_le _) (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at harg
        have := harg.2.1; omega
      · rw [ite_eq_right h0, clientState_pure]
        have hseen_s : s2.mem (d.1.2.1 + sig) = s.mem (d.1.2.1 + sig) := by
          dsimp only [s2]; rw [Function.update_of_ne (by omega)]
          exact hsig_spec.2.1 _ (by omega)
        have hmic_s : s2.mem (d.1.1.microTblBase + sig * (d.1.1.b * d.1.1.b) + (d.1.1.b - 1)) =
            s.mem (d.1.1.microTblBase + sig * (d.1.1.b * d.1.1.b) + (d.1.1.b - 1)) := by
          dsimp only [s2]; rw [Function.update_of_ne (by omega)]
          exact hsig_spec.2.1 _ (by omega)
        rw [hmic_s]; exact hseen_bd sig hsig_lt (hseen_s ▸ h0)
    exact hfrmq.of_le (by omega)

private theorem microIdx_lt' {sig S i j b : ℕ} (hsig : sig < S) (hi : i < b) (hj : j < b) :
    sig * (b * b) + i * b + j < S * (b * b) := by
  have h1 : i * b + j < b * b := by
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (b * b) (Nat.succ_le_of_lt hsig)
  rw [Nat.succ_mul] at h2; omega

/-- Block loop over `blk = 0..M-1`. -/
private def rmqBlockLoopProg (d : RMQMeta × ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate rmqBlockLoopStep d d.1.M 0
  pure ()

private theorem rmqBlockLoopStep_spec {rmq : RMQMeta} {seenBase stkBase blk : ℕ}
    {s t : Memory.State}
    (hL : RMQLayout rmq seenBase stkBase) (hblk : blk < rmq.M)
    (hseen_inv : ∀ sig < rmq.S, t.mem (seenBase + sig) = 0 ∨
      ∃ blk0 < blk,
        bitsToNat (ballotBits (blockVal (fun k => s.mem (rmq.arrBase + k)) rmq.n rmq.b blk0)
          rmq.b) = sig ∧
        ∀ i j, i ≤ j → j < rmq.b →
          IsBlockArgmin (blockVal (fun k => s.mem (rmq.arrBase + k)) rmq.n rmq.b blk0) i j
            (t.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + i * rmq.b + j)))
    (hpres : ∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
      (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → t.mem addr = s.mem addr) :
    let f := fun k => s.mem (rmq.arrBase + k)
    let sig := bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk) rmq.b)
    let t' := (Memory.spec 0).clientState t (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk))
    (Memory.spec 0).clientResult t (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk)) = blk + 1 ∧
    t'.mem (rmq.blkSigBase + blk) = sig ∧
    t'.mem (seenBase + sig) ≠ 0 ∧
    (∀ sig' < rmq.S, t.mem (seenBase + sig') ≠ 0 → t'.mem (seenBase + sig') ≠ 0) ∧
    (∀ sig' < rmq.S, t'.mem (seenBase + sig') = 0 ∨
      ∃ blk0 < blk + 1, bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk0) rmq.b) = sig' ∧
        ∀ i j, i ≤ j → j < rmq.b →
          IsBlockArgmin (blockVal f rmq.n rmq.b blk0) i j
            (t'.mem (rmq.microTblBase + sig' * (rmq.b * rmq.b) + i * rmq.b + j))) ∧
    (∀ blk' < blk, t'.mem (rmq.blkSigBase + blk') = t.mem (rmq.blkSigBase + blk') ∧
      t'.mem (rmq.stBase + blk') = t.mem (rmq.stBase + blk')) ∧
    IsLeftmostMin f (blk * rmq.b) (min ((blk + 1) * rmq.b - 1) (rmq.n - 1))
      (t'.mem (rmq.stBase + blk)) ∧
    (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
      (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → t'.mem addr = s.mem addr) ∧
    t'.frontier = t.frontier ∧
    memoryCost (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk)) t +
      (4 * (rmq.b * rmq.b) + 1) * Nat.count (fun sig' => t'.mem (seenBase + sig') = 0) rmq.S ≤
      (10 * rmq.b + 5) +
      (4 * (rmq.b * rmq.b) + 1) * Nat.count (fun sig' => t.mem (seenBase + sig') = 0) rmq.S := by
  have hn := hL.n_pos
  have hb : 1 ≤ rmq.b := hL.b_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, hMlo, hMhi, hMb⟩ := hL.b_eq ▸ hL.M_eq ▸ rmqNumBlocks_bounds hn
  have hK1 : 1 ≤ rmq.K := hL.K_eq ▸ rmqLevels_pos rmq.n
  have hKM : rmq.M ≤ rmq.K * rmq.M := Nat.le_mul_of_pos_left _ hK1
  have hSsq : rmq.S * (rmq.b * rmq.b) ≤ rmq.n + 4 := hL.b_eq ▸ hL.S_eq ▸ rmqNumSigs_mul_sq_le hn
  have hS_le : rmq.S ≤ rmq.S * (rmq.b * rmq.b) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
  have hSeq : rmq.S = 2 ^ (2 * rmq.b) := by rw [hL.S_eq, hL.b_eq]; rfl
  have hseen_eq := hL.seen_eq; have hmic_eq := hL.mic_eq; have hst_eq := hL.st_eq
  have hlog_eq := hL.log_eq; have hpow_eq := hL.pow_eq; have hstk_eq := hL.stk_eq
  have hdisj_arr := hL.arr_disj
  set f := fun k => s.mem (rmq.arrBase + k)
  have ht_arr : ∀ k < rmq.n, t.mem (rmq.arrBase + k) = f k := fun k hk =>
    hpres _ (by rcases hdisj_arr with h | h <;> omega) (by rcases hdisj_arr with h | h <;> omega)
  have hbv_t : blockVal (fun k => t.mem (rmq.arrBase + k)) rmq.n rmq.b blk =
      blockVal f rmq.n rmq.b blk :=
    blockVal_congr (fun k hk => ht_arr k hk)
  have hsig_sp := rmqBlockSigProg_spec (arrBase := rmq.arrBase) (n := rmq.n) (b := rmq.b)
    (stkBase := stkBase) (blk := blk) (s := t) (by rcases hdisj_arr with h | h <;> omega)
  rw [hbv_t] at hsig_sp
  set sig := bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk) rmq.b)
  have hsig_lt : sig < rmq.S := by
    rw [hSeq, ← ballotBits_length (blockVal f rmq.n rmq.b blk) rmq.b]
    exact bitsToNat_lt_two_pow _
  have hsig_hi : rmq.microTblBase + sig * (rmq.b * rmq.b) + rmq.b * rmq.b ≤
      rmq.microTblBase + rmq.S * (rmq.b * rmq.b) := by
    have := Nat.mul_le_mul_right (rmq.b * rmq.b) (Nat.succ_le_of_lt hsig_lt)
    rw [Nat.succ_mul] at this; omega
  set s1 := (Memory.spec 0).clientState t
    (rmqBlockSigProg (rmq.arrBase, rmq.n, rmq.b, stkBase, blk))
  set s2 : Memory.State := ⟨Function.update s1.mem (rmq.blkSigBase + blk) sig, s1.frontier⟩
  have hs2_seen : ∀ sig' < rmq.S, s2.mem (seenBase + sig') = t.mem (seenBase + sig') :=
    fun sig' h' => by
      dsimp only [s2]; rw [Function.update_of_ne (by omega)]; exact hsig_sp.2.1 _ (by omega)
  have hs2_mic : ∀ addr, rmq.microTblBase ≤ addr → addr < rmq.stBase →
      s2.mem addr = t.mem addr := fun addr h1 h2 => by
    dsimp only [s2]; rw [Function.update_of_ne (by omega)]; exact hsig_sp.2.1 _ (by omega)
  have hs2_arr : ∀ k < rmq.n, s2.mem (rmq.arrBase + k) = f k := fun k hk => by
    dsimp only [s2]; rw [Function.update_of_ne (by rcases hdisj_arr with h | h <;> omega)]
    exact (hsig_sp.2.1 _ (by rcases hdisj_arr with h | h <;> omega)).trans (ht_arr k hk)
  set s3 := (Memory.spec 0).clientState s2
    (if s2.mem (seenBase + sig) = 0 then do
      Memory.write (seenBase + sig) 1
      rmqFillMicroProg (rmq.arrBase, rmq.n, rmq.b, blk * rmq.b,
        rmq.microTblBase + sig * (rmq.b * rmq.b))
    else pure ())
  have hs3_props : s3.mem (rmq.blkSigBase + blk) = sig ∧
      s3.mem (seenBase + sig) ≠ 0 ∧
      (∀ sig' < rmq.S, t.mem (seenBase + sig') ≠ 0 → s3.mem (seenBase + sig') ≠ 0) ∧
      (∀ sig' < rmq.S, s3.mem (seenBase + sig') = 0 ∨
        ∃ blk0 < blk + 1, bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk0) rmq.b) = sig' ∧
          ∀ i j, i ≤ j → j < rmq.b →
            IsBlockArgmin (blockVal f rmq.n rmq.b blk0) i j
              (s3.mem (rmq.microTblBase + sig' * (rmq.b * rmq.b) + i * rmq.b + j))) ∧
      (∀ blk' < blk, s3.mem (rmq.blkSigBase + blk') = t.mem (rmq.blkSigBase + blk') ∧
        s3.mem (rmq.stBase + blk') = t.mem (rmq.stBase + blk')) ∧
      IsBlockArgmin (blockVal f rmq.n rmq.b blk) 0 (rmq.b - 1)
        (s3.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1))) ∧
      (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
        (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → s3.mem addr = s.mem addr) ∧
      s3.frontier = t.frontier ∧
      memoryCost (if s2.mem (seenBase + sig) = 0 then do
          Memory.write (seenBase + sig) 1
          rmqFillMicroProg (rmq.arrBase, rmq.n, rmq.b, blk * rmq.b,
            rmq.microTblBase + sig * (rmq.b * rmq.b))
        else pure ()) s2 +
        (4 * (rmq.b * rmq.b) + 1) * Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S ≤
        (4 * (rmq.b * rmq.b) + 1) * Nat.count (fun sig' => t.mem (seenBase + sig') = 0) rmq.S := by
    by_cases h0 : s2.mem (seenBase + sig) = 0
    · set s2' : Memory.State := ⟨Function.update s2.mem (seenBase + sig) 1, s2.frontier⟩
      have hfmic := rmqFillMicroProg_spec (arrBase := rmq.arrBase) (n := rmq.n) (b := rmq.b)
        (blk := blk) (sigBase := rmq.microTblBase + sig * (rmq.b * rmq.b)) (s := s2')
        (by rcases hdisj_arr with h | h <;> omega)
      have hs3_eq : s3 = (Memory.spec 0).clientState s2'
          (rmqFillMicroProg (rmq.arrBase, rmq.n, rmq.b, blk * rmq.b,
            rmq.microTblBase + sig * (rmq.b * rmq.b))) := by
        dsimp only [s3]; rw [ite_eq_left h0, clientState_bind_write]
      have hbv_s2' : blockVal (fun k => s2'.mem (rmq.arrBase + k)) rmq.n rmq.b blk =
          blockVal f rmq.n rmq.b blk := by
        have hseen_hi : seenBase + sig < rmq.microTblBase := by omega
        exact blockVal_congr (fun k hk => by
          dsimp only [s2']
          rw [Function.update_of_ne (by rcases hdisj_arr with h | h <;> omega), hs2_arr k hk])
      rw [hbv_s2'] at hfmic
      have hs3_seen_eq : ∀ sig' < rmq.S, s3.mem (seenBase + sig') =
          if sig' = sig then 1 else t.mem (seenBase + sig') := fun sig' h' => by
        rw [hs3_eq, hfmic.2.1 _ (by omega)]; dsimp only [s2']
        by_cases hss : sig' = sig
        · subst hss; simp [Function.update_self]
        · rw [Function.update_of_ne (by omega), hs2_seen sig' h']; simp [hss]
      have hcnt_dec : Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S + 1 =
          Nat.count (fun sig' => t.mem (seenBase + sig') = 0) rmq.S := by
        have ht0 : t.mem (seenBase + sig) = 0 := (hs2_seen sig hsig_lt).symm.trans h0
        have hgen : ∀ m, m ≤ rmq.S →
            Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) m + (if sig < m then 1 else 0) =
            Nat.count (fun sig' => t.mem (seenBase + sig') = 0) m := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hih := ihm (by omega)
            rw [Nat.count_succ, Nat.count_succ, hs3_seen_eq m (by omega)]
            by_cases hms : m = sig
            · subst hms; simp [ht0] at hih ⊢; omega
            · have hlt_iff : (sig < m + 1) ↔ (sig < m) := by omega
              simp [hms, hlt_iff]; omega
        simpa [hsig_lt] using hgen rmq.S le_rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs3_eq, hfmic.2.1 _ (by omega)]; dsimp only [s2', s2]
        rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [hs3_seen_eq sig hsig_lt]; simp
      · intro sig' h' hnz; rw [hs3_seen_eq sig' h']; split_ifs
        · omega
        · exact hnz
      · intro sig' h'
        by_cases hss : sig' = sig
        · subst hss; right; refine ⟨blk, Nat.lt_succ_self _, rfl, fun i j hij hjb => ?_⟩
          rw [hs3_eq]; exact hfmic.1 i j hij hjb
        · rw [hs3_seen_eq sig' h', ite_eq_right hss]
          rcases hseen_inv sig' h' with hzero | ⟨blk0, hblk0, hsig0, harg0⟩
          · exact Or.inl hzero
          · right; refine ⟨blk0, by omega, hsig0, fun i j hij hjb => ?_⟩
            have hne_blk : rmq.microTblBase + sig' * (rmq.b * rmq.b) + i * rmq.b + j <
                rmq.microTblBase + sig * (rmq.b * rmq.b) ∨
                rmq.microTblBase + sig * (rmq.b * rmq.b) + rmq.b * rmq.b ≤
                rmq.microTblBase + sig' * (rmq.b * rmq.b) + i * rmq.b + j := by
              have hij_lt : i * rmq.b + j < rmq.b * rmq.b := by
                have := Nat.mul_le_mul_right rmq.b (Nat.succ_le_of_lt (lt_of_le_of_lt hij hjb))
                rw [Nat.succ_mul] at this; omega
              rcases lt_or_gt_of_ne hss with hlt | hgt
              · left
                have := Nat.mul_le_mul_right (rmq.b * rmq.b) (Nat.succ_le_of_lt hlt)
                rw [Nat.succ_mul] at this; omega
              · right
                have := Nat.mul_le_mul_right (rmq.b * rmq.b) (Nat.succ_le_of_lt hgt)
                rw [Nat.succ_mul] at this; omega
            rw [hs3_eq, hfmic.2.1 _ hne_blk]; dsimp only [s2']
            rw [Function.update_of_ne (by omega), hs2_mic _ (by omega) (by
              have := microIdx_lt' h' (lt_of_le_of_lt hij hjb) hjb; omega)]
            exact harg0 i j hij hjb
      · intro blk' hblk'
        constructor
        · rw [hs3_eq, hfmic.2.1 _ (by omega)]; dsimp only [s2', s2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hsig_sp.2.1 _ (by omega)
        · rw [hs3_eq, hfmic.2.1 _ (by omega)]; dsimp only [s2', s2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hsig_sp.2.1 _ (by omega)
      · rw [hs3_eq]
        simpa only [Nat.zero_mul, Nat.add_zero] using
          hfmic.1 0 (rmq.b - 1) (Nat.zero_le _) (by omega)
      · intro addr h1 h2
        rw [hs3_eq, hfmic.2.1 _ (by omega)]; dsimp only [s2', s2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hsig_sp.2.1 addr h2).trans (hpres addr h1 h2)
      · rw [hs3_eq, hfmic.2.2.1]; exact hsig_sp.2.2.1
      · rw [ite_eq_left h0, memoryCost_bind', memoryCost_write, clientState_write]
        have hcmic := hfmic.2.2.2
        dsimp only [s2'] at hcmic
        have : (4 * (rmq.b * rmq.b) + 1) *
            (Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S + 1) =
            (4 * (rmq.b * rmq.b) + 1) *
              Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S +
              (4 * (rmq.b * rmq.b) + 1) := by ring
        rw [← hcnt_dec, this]; omega
    · have hs3_eq : s3 = s2 := by dsimp only [s3]; rw [ite_eq_right h0, clientState_pure]
      have ht_nz : t.mem (seenBase + sig) ≠ 0 := by rwa [← hs2_seen sig hsig_lt]
      obtain ⟨blk0, hblk0, hsig0, harg0⟩ := (hseen_inv sig hsig_lt).resolve_left ht_nz
      have hcnt_eq : Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S =
          Nat.count (fun sig' => t.mem (seenBase + sig') = 0) rmq.S := by
        rw [hs3_eq]
        have hgen : ∀ m, m ≤ rmq.S →
            Nat.count (fun sig' => s2.mem (seenBase + sig') = 0) m =
            Nat.count (fun sig' => t.mem (seenBase + sig') = 0) m := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm; rw [Nat.count_succ, Nat.count_succ, ihm (by omega), hs2_seen m (by omega)]
        exact hgen rmq.S le_rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs3_eq]; simp [s2]
      · rw [hs3_eq]; exact h0
      · intro sig' h' hnz; rw [hs3_eq, hs2_seen sig' h']; exact hnz
      · intro sig' h'
        rw [hs3_eq, hs2_seen sig' h']
        rcases hseen_inv sig' h' with hzero | ⟨b0, hb0, hs0, ha0⟩
        · exact Or.inl hzero
        · right; refine ⟨b0, by omega, hs0, fun i j hij hjb => ?_⟩
          rw [hs2_mic _ (by omega) (by
            have := microIdx_lt' h' (lt_of_le_of_lt hij hjb) hjb; omega)]
          exact ha0 i j hij hjb
      · intro blk' hblk'
        rw [hs3_eq]; dsimp only [s2]
        exact ⟨by rw [Function.update_of_ne (by omega)]; exact hsig_sp.2.1 _ (by omega),
          by rw [Function.update_of_ne (by omega)]; exact hsig_sp.2.1 _ (by omega)⟩
      · rw [hs3_eq, hs2_mic _ (by omega)
          (by have hb1 : rmq.b - 1 < rmq.b * rmq.b := by have := Nat.le_mul_self rmq.b; omega
              omega)]
        have harg_b0 := harg0 0 (rmq.b - 1) (Nat.zero_le _) (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at harg_b0
        exact isBlockArgmin_of_ballotSig_eq hsig0 (Nat.zero_le _) (by omega) harg_b0
      · intro addr h1 h2
        rw [hs3_eq]; dsimp only [s2]; rw [Function.update_of_ne (by omega)]
        exact (hsig_sp.2.1 addr h2).trans (hpres addr h1 h2)
      · rw [hs3_eq]; exact hsig_sp.2.2.1
      · rw [ite_eq_right h0, memoryCost_pure, hcnt_eq]; omega
  obtain ⟨hs3_bs, hs3_nz, hs3_mono, hs3_inv, hs3_prev, hs3_arg, hs3_pres, hs3_fr, hs3_cost⟩ :=
    hs3_props
  have hblk0_lt : blk * rmq.b + 0 < rmq.n := by
    have : blk * rmq.b ≤ (rmq.M - 1) * rmq.b := Nat.mul_le_mul_right rmq.b (by omega)
    omega
  have hst_min := (blockVal_argmin_to_isLeftmostMin hblk0_lt (Nat.zero_le _) hs3_arg).2
  have hhi_eq : blk * rmq.b + (rmq.b - 1) = (blk + 1) * rmq.b - 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  simp only [Nat.add_zero, hhi_eq] at hst_min
  have ht'_eq : (Memory.spec 0).clientState t
      (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk)) =
      ⟨Function.update s3.mem (rmq.stBase + blk)
        (blk * rmq.b + s3.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1))),
        s3.frontier⟩ := by
    unfold rmqBlockLoopStep rmqEnsureMicroProg; dsimp only
    rw [clientState_bind_read, clientState_bind, hsig_sp.1, clientState_bind_write,
      clientState_bind, clientState_bind_read, clientState_bind_read, clientState_bind_write,
      clientState_pure]
  have hres_eq : (Memory.spec 0).clientResult t
      (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk)) = blk + 1 := by
    unfold rmqBlockLoopStep rmqEnsureMicroProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind, clientResult_bind_write,
      clientResult_bind, clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  have hcnt_t' : Nat.count (fun sig' => ((Memory.spec 0).clientState t
      (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk))).mem (seenBase + sig') = 0) rmq.S =
      Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) rmq.S := by
    rw [ht'_eq]
    have hgen : ∀ m, m ≤ rmq.S →
        Nat.count (fun sig' => Function.update s3.mem (rmq.stBase + blk)
          (blk * rmq.b + s3.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1)))
          (seenBase + sig') = 0) m =
        Nat.count (fun sig' => s3.mem (seenBase + sig') = 0) m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        rw [Nat.count_succ, Nat.count_succ, ihm (by omega), Function.update_of_ne (by omega)]
    exact hgen rmq.S le_rfl
  refine ⟨hres_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht'_eq]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hs3_bs
  · rw [ht'_eq]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hs3_nz
  · intro sig' h' hnz; rw [ht'_eq]; dsimp only
    rw [Function.update_of_ne (by omega)]; exact hs3_mono sig' h' hnz
  · intro sig' h'; rw [ht'_eq]; dsimp only; rw [Function.update_of_ne (by omega)]
    rcases hs3_inv sig' h' with hzero | ⟨b0, hb0, hs0, ha0⟩
    · exact Or.inl hzero
    · right; refine ⟨b0, hb0, hs0, fun i j hij hjb => ?_⟩
      have := microIdx_lt' h' (lt_of_le_of_lt hij hjb) hjb
      rw [Function.update_of_ne (by omega)]; exact ha0 i j hij hjb
  · intro blk' hblk'; rw [ht'_eq]; dsimp only
    exact ⟨by rw [Function.update_of_ne (by omega)]; exact (hs3_prev blk' hblk').1,
      by rw [Function.update_of_ne (by omega)]; exact (hs3_prev blk' hblk').2⟩
  · rw [ht'_eq]; dsimp only; rw [Function.update_self]; exact hst_min
  · intro addr h1 h2; rw [ht'_eq]; dsimp only
    rw [Function.update_of_ne (by omega)]; exact hs3_pres addr h1 h2
  · rw [ht'_eq]; exact hs3_fr
  · rw [hcnt_t']
    unfold rmqBlockLoopStep rmqEnsureMicroProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read,
      memoryCost_bind', hsig_sp.1, memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      clientState_bind_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    have hcsig := hsig_sp.2.2.2
    dsimp only [s1, s2, s3] at hs3_cost ⊢; omega

private theorem rmqBlockLoopProg_spec {rmq : RMQMeta} {seenBase stkBase : ℕ} {s : Memory.State}
    (hL : RMQLayout rmq seenBase stkBase)
    (hseen0 : ∀ sig < rmq.S, s.mem (seenBase + sig) = 0) :
    let prog := rmqBlockLoopProg (rmq, seenBase, stkBase)
    let s' := (Memory.spec 0).clientState s prog
    let f := fun t => s.mem (rmq.arrBase + t)
    (∀ blk < rmq.M, s'.mem (rmq.blkSigBase + blk) =
      bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk) rmq.b)) ∧
    (∀ blk < rmq.M, ∀ i j, i ≤ j → j < rmq.b →
      IsBlockArgmin (blockVal f rmq.n rmq.b blk) i j
        (s'.mem (rmq.microTblBase + s'.mem (rmq.blkSigBase + blk) * (rmq.b * rmq.b) +
          i * rmq.b + j))) ∧
    (∀ blk < rmq.M, IsLeftmostMin f (blk * rmq.b)
      (min ((blk + 1) * rmq.b - 1) (rmq.n - 1)) (s'.mem (rmq.stBase + blk))) ∧
    (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
      (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 40 * rmq.n + 30 := by
  have hn := hL.n_pos
  have hb : 1 ≤ rmq.b := hL.b_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, _, _, hMb⟩ := hL.b_eq ▸ hL.M_eq ▸ rmqNumBlocks_bounds hn
  have hSsq : rmq.S * (rmq.b * rmq.b) ≤ rmq.n + 4 := hL.b_eq ▸ hL.S_eq ▸ rmqNumSigs_mul_sq_le hn
  have hSeq : rmq.S = 2 ^ (2 * rmq.b) := by rw [hL.S_eq, hL.b_eq]; rfl
  set f := fun t => s.mem (rmq.arrBase + t)
  have hinv := iterate_invariant_of rmqBlockLoopStep (rmq, seenBase, stkBase)
    (fun rem (blk : ℕ) t => blk + rem = rmq.M ∧
      (∀ sig < rmq.S, t.mem (seenBase + sig) = 0 ∨
        ∃ blk0 < blk, bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk0) rmq.b) = sig ∧
          ∀ i j, i ≤ j → j < rmq.b →
            IsBlockArgmin (blockVal f rmq.n rmq.b blk0) i j
              (t.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + i * rmq.b + j))) ∧
      (∀ blk' < blk, t.mem (rmq.blkSigBase + blk') =
          bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk') rmq.b) ∧
        t.mem (seenBase + t.mem (rmq.blkSigBase + blk')) ≠ 0 ∧
        IsLeftmostMin f (blk' * rmq.b) (min ((blk' + 1) * rmq.b - 1) (rmq.n - 1))
          (t.mem (rmq.stBase + blk'))) ∧
      (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
        (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem blk t ⟨hsum, hseen_inv, hdone, hpres, hfr⟩ => by
      have hs := rmqBlockLoopStep_spec hL (by omega) hseen_inv hpres
      rw [hs.1]
      refine ⟨by omega, hs.2.2.2.2.1, fun blk' hblk' => ?_, hs.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.1.trans hfr⟩
      rcases eq_or_ne blk' blk with rfl | hne
      · exact ⟨hs.2.1, by rw [hs.2.1]; exact hs.2.2.1, hs.2.2.2.2.2.2.1⟩
      · have hprev := hs.2.2.2.2.2.1 blk' (by omega)
        have hd := hdone blk' (by omega)
        refine ⟨hprev.1.trans hd.1, ?_, hprev.2.symm ▸ hd.2.2⟩
        rw [hprev.1, hd.1]
        have hsig_lt' : bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk') rmq.b) < rmq.S := by
          rw [hSeq, ← ballotBits_length (blockVal f rmq.n rmq.b blk') rmq.b]
          exact bitsToNat_lt_two_pow _
        exact hs.2.2.2.1 _ hsig_lt' (by rw [← hd.1]; exact hd.2.1))
    (n := rmq.M) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun sig h => Or.inl (hseen0 sig h),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, rfl⟩
  have hcost_loop : memoryCost (iterate rmqBlockLoopStep (rmq, seenBase, stkBase) rmq.M 0) s ≤
      40 * rmq.n + 30 := by
    have hpot := memoryCost_iterate_le_potential rmqBlockLoopStep (rmq, seenBase, stkBase)
      (I := fun rem (blk : ℕ) t => blk + rem = rmq.M ∧
        (∀ sig < rmq.S, t.mem (seenBase + sig) = 0 ∨
          ∃ blk0 < blk, bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk0) rmq.b) = sig ∧
            ∀ i j, i ≤ j → j < rmq.b →
              IsBlockArgmin (blockVal f rmq.n rmq.b blk0) i j
                (t.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + i * rmq.b + j))) ∧
        (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
          (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → t.mem addr = s.mem addr))
      (Φ := fun _ t => (4 * (rmq.b * rmq.b) + 1) *
        Nat.count (fun sig' => t.mem (seenBase + sig') = 0) rmq.S)
      (c := 10 * rmq.b + 5)
      (fun rem blk t ⟨hsum, hseen_inv, hpres⟩ => by
        have hs := rmqBlockLoopStep_spec hL (by omega) hseen_inv hpres
        rw [hs.1]
        exact ⟨⟨by omega, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩, hs.2.2.2.2.2.2.2.2.2⟩)
      rmq.M 0 s ⟨Nat.zero_add _, fun sig h => Or.inl (hseen0 sig h), fun _ _ _ => rfl⟩
    have hcnt_le : Nat.count (fun sig' => s.mem (seenBase + sig') = 0) rmq.S ≤ rmq.S :=
      Nat.count_le _
    have hphi_le : (4 * (rmq.b * rmq.b) + 1) *
        Nat.count (fun sig' => s.mem (seenBase + sig') = 0) rmq.S ≤
        5 * (rmq.S * (rmq.b * rmq.b)) := by
      have h1 := Nat.mul_le_mul_left (4 * (rmq.b * rmq.b) + 1) hcnt_le
      have h2 : (4 * (rmq.b * rmq.b) + 1) * rmq.S ≤ 5 * (rmq.S * (rmq.b * rmq.b)) := by
        have : 1 ≤ rmq.b * rmq.b := Nat.mul_pos hb hb; nlinarith
      exact h1.trans h2
    have hcm_le : (10 * rmq.b + 5) * rmq.M ≤ 25 * rmq.n := by nlinarith
    omega
  dsimp only; unfold rmqBlockLoopProg
  rw [clientState_bind, clientState_pure]
  have hresM : (Memory.spec 0).clientResult s
      (iterate rmqBlockLoopStep (rmq, seenBase, stkBase) rmq.M 0) = rmq.M := by
    have := hinv.1; omega
  refine ⟨fun blk hblk => (hinv.2.2.1 blk (by omega)).1, fun blk hblk i j hij hjb => ?_,
    fun blk hblk => (hinv.2.2.1 blk (by omega)).2.2, hinv.2.2.2.1, hinv.2.2.2.2, ?_⟩
  · have hd := hinv.2.2.1 blk (by omega)
    have hsig_lt : bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk) rmq.b) < rmq.S := by
      rw [hSeq, ← ballotBits_length (blockVal f rmq.n rmq.b blk) rmq.b]
      exact bitsToNat_lt_two_pow _
    have hseen_inv := hinv.2.1 _ hsig_lt
    have hnz : ((Memory.spec 0).clientState s
        (iterate rmqBlockLoopStep (rmq, seenBase, stkBase) rmq.M 0)).mem (seenBase +
        bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk) rmq.b)) ≠ 0 := by
      rw [← hd.1]; exact hd.2.1
    obtain ⟨blk0, _, hsig0, harg0⟩ := hseen_inv.resolve_left hnz
    rw [hd.1]
    exact isBlockArgmin_of_ballotSig_eq hsig0 hij hjb (harg0 i j hij hjb)
  · rw [memoryCost_bind', memoryCost_pure]; exact hcost_loop

private theorem rmqBlockLoopProg_realizes :
    Realizes .exact rmqBlockLoopProg (WordEncoding.encode (α := RMQMeta × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s =>
        let rmq := d.1; let seenBase := d.2.1; let stkBase := d.2.2
        RMQLayout rmq seenBase stkBase ∧
        (∀ sig < rmq.S, s.mem (seenBase + sig) = 0) ∧
        Fits w (rmq.arrBase + rmq.n) ∧ Fits w (rmq.blkSigBase + 30 * rmq.n + 12))
      (fun _ _ => 0) := by
  unfold rmqBlockLoopProg
  realize [rmqBlockLoopStep_realizes]
  obtain ⟨hL, hseen0, hfa, hfrmq⟩ := h
  have hb : 1 ≤ d.1.b := hL.b_eq ▸ rmqBlockSize_pos d.1.n
  set f := fun k => s.mem (d.1.arrBase + k)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (blk : ℕ) t => blk + rem = d.1.M ∧
      (∀ sig < d.1.S, t.mem (d.2.1 + sig) = 0 ∨
        ∃ blk0 < blk, bitsToNat (ballotBits (blockVal f d.1.n d.1.b blk0) d.1.b) = sig ∧
          ∀ i j, i ≤ j → j < d.1.b →
            IsBlockArgmin (blockVal f d.1.n d.1.b blk0) i j
              (t.mem (d.1.microTblBase + sig * (d.1.b * d.1.b) + i * d.1.b + j))) ∧
      (∀ addr, (addr < d.1.blkSigBase ∨ d.1.stBase + d.1.M ≤ addr) →
        (addr < d.2.2 ∨ d.2.2 + d.1.b ≤ addr) → t.mem addr = s.mem addr))
    ?_ ⟨Nat.zero_add _, fun sig h => Or.inl (hseen0 sig h), fun _ _ _ => rfl⟩
  intro rem blk t ⟨hsum, hseen_inv, hpres⟩
  have hs := rmqBlockLoopStep_spec hL (by omega) hseen_inv hpres
  dsimp only
  refine ⟨⟨hL, by omega, fun sig hsig hnz => ?_, hfa, hfrmq⟩, ?_⟩
  · obtain ⟨blk0, _, _, harg0⟩ := (hseen_inv sig hsig).resolve_left hnz
    have harg := harg0 0 (d.1.b - 1) (Nat.zero_le _) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at harg
    have := harg.2.1; omega
  · rw [hs.1]; exact ⟨by omega, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩

private theorem validHistory_rmqBlockLoopProg {w : ℕ} {rmq : RMQMeta} {seenBase stkBase : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hL : RMQLayout rmq seenBase stkBase)
    (hseen0 : ∀ sig < rmq.S, s.mem (seenBase + sig) = 0)
    (harr : rmq.arrBase + rmq.n ≤ s.frontier)
    (hrmq : rmq.blkSigBase + 30 * rmq.n + 12 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqBlockLoopProg (rmq, seenBase, stkBase))) := by
  have hn := hL.n_pos
  have hb : 1 ≤ rmq.b := hL.b_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, _, _, hMb⟩ := hL.b_eq ▸ hL.M_eq ▸ rmqNumBlocks_bounds hn
  have hK1 : 1 ≤ rmq.K := hL.K_eq ▸ rmqLevels_pos rmq.n
  have hKM : rmq.M ≤ rmq.K * rmq.M := Nat.le_mul_of_pos_left _ hK1
  have hSsq : rmq.S * (rmq.b * rmq.b) ≤ rmq.n + 4 := hL.b_eq ▸ hL.S_eq ▸ rmqNumSigs_mul_sq_le hn
  have hS_le : rmq.S ≤ rmq.S * (rmq.b * rmq.b) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
  have hSeq : rmq.S = 2 ^ (2 * rmq.b) := by rw [hL.S_eq, hL.b_eq]; rfl
  have hend := hL.end_le
  have hseen_eq := hL.seen_eq; have hmic_eq := hL.mic_eq; have hst_eq := hL.st_eq
  have hlog_eq := hL.log_eq; have hpow_eq := hL.pow_eq; have hstk_eq := hL.stk_eq
  have hdisj_arr := hL.arr_disj
  set f := fun k => s.mem (rmq.arrBase + k)
  unfold rmqBlockLoopProg; dsimp only
  have haux : ∀ m blk (t : Memory.State), blk + m = rmq.M → Memory.WellFormed w t →
      (∀ sig < rmq.S, t.mem (seenBase + sig) = 0 ∨
        ∃ blk0 < blk, bitsToNat (ballotBits (blockVal f rmq.n rmq.b blk0) rmq.b) = sig ∧
          ∀ i j, i ≤ j → j < rmq.b →
            IsBlockArgmin (blockVal f rmq.n rmq.b blk0) i j
              (t.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + i * rmq.b + j))) →
      (∀ addr, (addr < rmq.blkSigBase ∨ rmq.stBase + rmq.M ≤ addr) →
        (addr < stkBase ∨ stkBase + rmq.b ≤ addr) → t.mem addr = s.mem addr) →
      t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate rmqBlockLoopStep (rmq, seenBase, stkBase) m blk)) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro blk t hsum hwft hseen_inv hpres hfrt
      have hs := rmqBlockLoopStep_spec hL (by omega) hseen_inv hpres
      have hstep_v : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk))) := by
        unfold rmqBlockLoopStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        have hsig_sp := rmqBlockSigProg_spec (arrBase := rmq.arrBase) (n := rmq.n) (b := rmq.b)
          (stkBase := stkBase) (blk := blk) (s := t) (by rcases hdisj_arr with h | h <;> omega)
        have hsig_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (rmqBlockSigProg (rmq.arrBase, rmq.n, rmq.b, stkBase, blk))) :=
          validHistory_rmqBlockSigProg hwft hn (by omega) (by omega)
        refine validHistory_bind_step hsig_v ?_
        set sig := (Memory.spec 0).clientResult t
          (rmqBlockSigProg (rmq.arrBase, rmq.n, rmq.b, stkBase, blk))
        set s1 := (Memory.spec 0).clientState t
          (rmqBlockSigProg (rmq.arrBase, rmq.n, rmq.b, stkBase, blk))
        have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwft hsig_v
        have hsig_lt : sig < rmq.S := by
          dsimp only [sig]
          rw [hsig_sp.1, hSeq, ← ballotBits_length
            (blockVal (fun k => t.mem (rmq.arrBase + k)) rmq.n rmq.b blk) rmq.b]
          exact bitsToNat_lt_two_pow _
        have hsig_hi : rmq.microTblBase + sig * (rmq.b * rmq.b) + rmq.b * rmq.b ≤
            rmq.microTblBase + rmq.S * (rmq.b * rmq.b) := by
          have := Nat.mul_le_mul_right (rmq.b * rmq.b) (Nat.succ_le_of_lt hsig_lt)
          rw [Nat.succ_mul] at this; omega
        have hfr1 : s1.frontier = s.frontier := hsig_sp.2.2.1.trans hfrt
        have hsig_fit : Fits w sig := hwf.frontier_fits.of_le (by omega)
        refine validHistory_write_bind (by omega) hsig_fit ?_
        set s2 : Memory.State := ⟨Function.update s1.mem (rmq.blkSigBase + blk) sig, s1.frontier⟩
        have hwf2 : Memory.WellFormed w s2 :=
          ⟨hwf1.frontier_fits, fun a => by
            dsimp only [s2]
            rcases eq_or_ne a (rmq.blkSigBase + blk) with rfl | hne
            · rw [Function.update_self]; exact hsig_fit
            · rw [Function.update_of_ne hne]; exact hwf1.mem_fits a⟩
        have hbr_v : (Memory.spec w).ValidHistory s2
            ((Memory.spec w).clientHistory s2
              (rmqEnsureMicroProg ((rmq, seenBase), blk, sig))) := by
          unfold rmqEnsureMicroProg; dsimp only
          refine validHistory_read_bind (by dsimp only [s2]; omega) ?_
          refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
          have h1_fit : Fits w 1 := hwf.frontier_fits.of_le (by omega)
          refine validHistory_write_bind (by dsimp only [s2]; omega) h1_fit ?_
          have hwf2' : Memory.WellFormed w
              ⟨Function.update s2.mem (seenBase + sig) 1, s2.frontier⟩ :=
            ⟨hwf2.frontier_fits, fun a => by
              dsimp only
              rcases eq_or_ne a (seenBase + sig) with rfl | hne
              · rw [Function.update_self]; exact h1_fit
              · rw [Function.update_of_ne hne]; exact hwf2.mem_fits a⟩
          exact validHistory_rmqFillMicroProg hwf2' hn (by dsimp only [s2]; omega)
            (by dsimp only [s2]; omega)
        refine validHistory_bind_step hbr_v ?_
        set s3 := (Memory.spec 0).clientState s2 (rmqEnsureMicroProg ((rmq, seenBase), blk, sig))
        have hs3_unfold : s3 = (Memory.spec 0).clientState s2
            (if s2.mem (seenBase + sig) = 0 then do
              Memory.write (seenBase + sig) 1
              rmqFillMicroProg (rmq.arrBase, rmq.n, rmq.b, blk * rmq.b,
                rmq.microTblBase + sig * (rmq.b * rmq.b))
            else pure ()) := by
          dsimp only [s3]; unfold rmqEnsureMicroProg; rw [clientState_bind_read]
        have hfr3 : s3.frontier = s.frontier := by
          rw [hs3_unfold]
          by_cases h0 : s2.mem (seenBase + sig) = 0
          · rw [ite_eq_left h0, clientState_bind_write]
            have hfmic := rmqFillMicroProg_spec (arrBase := rmq.arrBase) (n := rmq.n) (b := rmq.b)
              (blk := blk) (sigBase := rmq.microTblBase + sig * (rmq.b * rmq.b))
              (s := ⟨Function.update s2.mem (seenBase + sig) 1, s2.frontier⟩)
              (by rcases hdisj_arr with h | h <;> omega)
            exact hfmic.2.2.1.trans hfr1
          · rw [ite_eq_right h0, clientState_pure]; exact hfr1
        have hb1 : rmq.b - 1 < rmq.b * rmq.b := by have := Nat.le_mul_self rmq.b; omega
        have hoff_lt : s3.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1)) < rmq.b := by
          rw [hs3_unfold]
          by_cases h0 : s2.mem (seenBase + sig) = 0
          · rw [ite_eq_left h0, clientState_bind_write]
            have hfmic := rmqFillMicroProg_spec (arrBase := rmq.arrBase) (n := rmq.n) (b := rmq.b)
              (blk := blk) (sigBase := rmq.microTblBase + sig * (rmq.b * rmq.b))
              (s := ⟨Function.update s2.mem (seenBase + sig) 1, s2.frontier⟩)
              (by rcases hdisj_arr with h | h <;> omega)
            have harg := hfmic.1 0 (rmq.b - 1) (Nat.zero_le _) (by omega)
            simp only [Nat.zero_mul, Nat.add_zero] at harg
            have := harg.2.1; omega
          · rw [ite_eq_right h0, clientState_pure]
            have hseen_t : s2.mem (seenBase + sig) = t.mem (seenBase + sig) := by
              dsimp only [s2]; rw [Function.update_of_ne (by omega)]
              exact hsig_sp.2.1 _ (by omega)
            obtain ⟨blk0, _, _, harg0⟩ := (hseen_inv sig hsig_lt).resolve_left (hseen_t ▸ h0)
            have harg := harg0 0 (rmq.b - 1) (Nat.zero_le _) (by omega)
            simp only [Nat.zero_mul, Nat.add_zero] at harg
            have hmic_t : s2.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1)) =
                t.mem (rmq.microTblBase + sig * (rmq.b * rmq.b) + (rmq.b - 1)) := by
              dsimp only [s2]; rw [Function.update_of_ne (by omega)]
              exact hsig_sp.2.1 _ (by omega)
            rw [hmic_t]; have := harg.2.1; omega
        refine validHistory_read_bind (by omega) ?_
        have hbb : blk * rmq.b + rmq.b ≤ rmq.M * rmq.b := by
          have := Nat.mul_le_mul_right rmq.b (Nat.succ_le_of_lt (by omega : blk < rmq.M))
          rw [Nat.succ_mul] at this; exact this
        exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_v ?_
      have hwft' : Memory.WellFormed w
          ((Memory.spec 0).clientState t (rmqBlockLoopStep ((rmq, seenBase, stkBase), blk))) :=
        wellFormed_clientState hwft hstep_v
      rw [hs.1]
      exact ih (blk + 1) _ (by omega) hwft' hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
        (hs.2.2.2.2.2.2.2.2.1.trans hfrt)
  exact validHistory_bind_step
    (haux rmq.M 0 s (Nat.zero_add _) hwf (fun sig h => Or.inl (hseen0 sig h))
      (fun _ _ _ => rfl) rfl)
    (validHistory_pure _ _ _)

/-! ## Top-level linear-time RMQ preprocessing (`rmqBuildProg`) -/

/-- Phase 2 of `rmqBuildProg`: computes region offsets and fills all RMQ tables. -/
private def rmqBuildPhase2Prog (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) : Memory.Prog RMQMeta := do
  let arrBase := d.1.1
  let n := d.1.2.1
  let rmqBase := d.1.2.2
  let b := d.2.1
  let M := d.2.2.1
  let K := d.2.2.2.1
  let S := d.2.2.2.2
  let seenBase := rmqBase + M
  let microTblBase := seenBase + S
  let stBase := microTblBase + S * (b * b)
  let logBase := stBase + K * M
  let powBase := logBase + (M + 1)
  let stkBase := powBase + K
  let rmq : RMQMeta :=
    ⟨arrBase, n, b, M, K, S, rmqBase, seenBase, microTblBase, stBase, logBase, powBase⟩
  fillRange ((seenBase, 0), S)
  rmqFillLogProg (logBase, M)
  rmqFillPowProg (powBase, K)
  rmqBlockLoopProg (rmq, seenBase, stkBase)
  rmqSparseTableProg rmq
  pure rmq

/-- Builds a Fischer–Heun (2006) `O(1)`-query RMQ structure for `arrBase[0..n)` (`1 ≤ n`) inside
workspace `[rmqBase, rmqBase + 30 * n + 12)` in `O(n)` memory operations with zero local work. -/
def rmqBuildProg (d : ℕ × ℕ × ℕ) : Memory.Prog RMQMeta := do
  let arrBase := d.1
  let n := d.2.1
  let rmqBase := d.2.2
  let lgN ← natLogProg n
  let q := lgN / 6
  let b := if q = 0 then 1 else q
  let M := (n - 1) / b + 1
  let lgM ← natLogProg M
  let K := lgM + 1
  let S ← rmqPow2Prog (arrBase, b + b)
  rmqBuildPhase2Prog ((arrBase, n, rmqBase), (b, M, K, S))

/-- Complete functional, workspace-preservation, and `O(n)`-cost specification of `rmqBuildProg`. -/
theorem rmqBuildProg_spec {arrBase n rmqBase : ℕ} {s : Memory.State}
    (hn : 1 ≤ n) (hdisj : arrBase + n ≤ rmqBase ∨ rmqBase + 30 * n + 12 ≤ arrBase) :
    let prog := rmqBuildProg (arrBase, n, rmqBase)
    let rmq := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    rmq.arrBase = arrBase ∧ rmq.n = n ∧
    rmq.b = rmqBlockSize n ∧ rmq.M = rmqNumBlocks n ∧
    rmq.K = rmqLevels n ∧ rmq.S = rmqNumSigs n ∧
    rmq.blkSigBase = rmqBase ∧
    rmq.blkSigBase + rmq.M ≤ rmqBase + 30 * n + 12 ∧
    rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ rmqBase + 30 * n + 12 ∧
    rmq.stBase + rmq.K * rmq.M ≤ rmqBase + 30 * n + 12 ∧
    rmq.logBase + rmq.M + 1 ≤ rmqBase + 30 * n + 12 ∧
    rmq.powBase + rmq.K ≤ rmqBase + 30 * n + 12 ∧
    RMQValid rmq s'.mem ∧
    (∀ addr, (addr < rmqBase ∨ rmqBase + 30 * n + 12 ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 200 * n + 60 := by
  have hb_eq : (if Nat.log 2 n / 6 = 0 then 1 else Nat.log 2 n / 6) = rmqBlockSize n :=
    rmqBlockSize_eq_ite n
  set b := rmqBlockSize n
  set M := rmqNumBlocks n
  set K := rmqLevels n
  set S := rmqNumSigs n
  have hb : 1 ≤ b := rmqBlockSize_pos n
  have hbn : b ≤ n := rmqBlockSize_le hn
  have ⟨hM1, hMn, hMlo, hMhi, hMb⟩ := rmqNumBlocks_bounds hn
  have hKM : K * M ≤ 24 * n := rmqLevels_mul_numBlocks_le hn
  have hSsq : S * (b * b) ≤ n + 4 := rmqNumSigs_mul_sq_le hn
  have hS_le : S ≤ S * (b * b) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
  have hK1 : 1 ≤ K := rmqLevels_pos n
  have hK_le : K ≤ M := rmqLevels_le_numBlocks hn
  have hsp : M + S + S * (b * b) + K * M + (M + 1) + K + b ≤ 30 * n + 12 :=
    rmqBuild_space_bound hn
  set seenBase := rmqBase + M
  set microTblBase := seenBase + S
  set stBase := microTblBase + S * (b * b)
  set logBase := stBase + K * M
  set powBase := logBase + (M + 1)
  set stkBase := powBase + K
  set rmq : RMQMeta :=
    ⟨arrBase, n, b, M, K, S, rmqBase, seenBase, microTblBase, stBase, logBase, powBase⟩
  have hL : RMQLayout rmq seenBase stkBase :=
    ⟨hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      dsimp only [rmq, stkBase, powBase, logBase, stBase, microTblBase, seenBase]
      rcases hdisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)⟩
  have hend := hL.end_le
  -- Step-by-step states
  have hlogN_res := natLogProg_spec n s
  have hlogN_st := clientState_natLogProg n s
  have hlogM_res := natLogProg_spec M s
  have hlogM_st := clientState_natLogProg M s
  have hpow2_sp := rmqPow2Prog_spec arrBase (b + b) s
  have h2b : 2 ^ (b + b) = S := two_pow_add_rmqBlockSize_eq_rmqNumSigs n
  set s1 := (Memory.spec 0).clientState s (fillRange ((seenBase, 0), S))
  have ⟨hs1_seen, hs1_pres⟩ := fillRange_spec seenBase 0 S s
  have hs1_fr := frontier_fillRange seenBase 0 S s
  set s2 := (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, M))
  have hs2 := rmqFillLogProg_spec (logBase := logBase) hM1 s1
  set s3 := (Memory.spec 0).clientState s2 (rmqFillPowProg (powBase, K))
  have hs3 := rmqFillPowProg_spec powBase K s2
  have hs3_seen : ∀ sig < S, s3.mem (seenBase + sig) = 0 := fun sig hsig => by
    rw [hs3.2.1 _ (by omega), hs2.2.1 _ (by omega), hs1_seen sig hsig]
  set s4 := (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase))
  have hs4 := rmqBlockLoopProg_spec hL hs3_seen
  dsimp only at hs4
  have hs4_def : (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase)) = s4 :=
    rfl
  rw [hs4_def] at hs4
  dsimp only [rmq] at hs4
  have hs3_arr : ∀ k < n, s3.mem (arrBase + k) = s.mem (arrBase + k) := fun k hk => by
    rw [hs3.2.1 _ (by rcases hdisj with h | h <;> omega),
      hs2.2.1 _ (by rcases hdisj with h | h <;> omega),
      hs1_pres _ (by rcases hdisj with h | h <;> omega)]
  have hs4_arr : ∀ k < n, s4.mem (arrBase + k) = s.mem (arrBase + k) := fun k hk =>
    (hs4.2.2.2.1 _ (by rcases hdisj with h | h <;> omega)
      (by rcases hdisj with h | h <;> omega)).trans (hs3_arr k hk)
  have hs4_pow : ∀ j < K, s4.mem (powBase + j) = 2 ^ j := fun j hj =>
    (hs4.2.2.2.1 _ (by omega) (by omega)).trans (hs3.1 j hj)
  have hs4_st0 : ∀ blk < M, IsLeftmostMin (fun x => s4.mem (arrBase + x)) (blk * b)
      (min ((blk + 1) * b - 1) (n - 1)) (s4.mem (stBase + blk)) := fun blk hblk => by
    have h0 := hs4.2.2.1 blk hblk
    refine ⟨h0.le_m, h0.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
    · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by omega),
        ← hs3_arr _ (by have := h0.m_le; omega), ← hs3_arr _ (by omega)]
      exact h0.min_le u hu1 hu2
    · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by have := h0.m_le; omega),
        ← hs3_arr _ (by have := h0.m_le; omega), ← hs3_arr _ (by have := h0.m_le; omega)]
      exact h0.strict_left u hu1 hu2
  set s5 := (Memory.spec 0).clientState s4 (rmqSparseTableProg rmq)
  have hs5 := rmqSparseTableProg_spec (rmq := rmq) hn rfl rfl rfl
    (by dsimp only [rmq]; rcases hdisj with h | h <;> omega) (by dsimp only [rmq]; omega)
    hs4_pow hs4_st0
  dsimp only at hs5
  have hs5_def : (Memory.spec 0).clientState s4 (rmqSparseTableProg rmq) = s5 := rfl
  rw [hs5_def] at hs5
  dsimp only [rmq] at hs5
  have hres_eq : (Memory.spec 0).clientResult s (rmqBuildProg (arrBase, n, rmqBase)) = rmq := by
    unfold rmqBuildProg rmqBuildPhase2Prog; dsimp only
    rw [clientResult_bind, hlogN_res, hlogN_st, hb_eq]
    have hM_def : (n - 1) / b + 1 = M := rfl
    rw [hM_def, clientResult_bind, hlogM_res, hlogM_st]
    have hK_def : Nat.log 2 M + 1 = K := rfl
    rw [hK_def, clientResult_bind, hpow2_sp.1, hpow2_sp.2.1, h2b,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s (rmqBuildProg (arrBase, n, rmqBase)) = s5 := by
    unfold rmqBuildProg rmqBuildPhase2Prog; dsimp only
    rw [clientState_bind, hlogN_res, hlogN_st, hb_eq]
    have hM_def : (n - 1) / b + 1 = M := rfl
    rw [hM_def, clientState_bind, hlogM_res, hlogM_st]
    have hK_def : Nat.log 2 M + 1 = K := rfl
    rw [hK_def, clientState_bind, hpow2_sp.1, hpow2_sp.2.1, h2b,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_pure]
  have hs5_pres : ∀ addr, (addr < rmqBase ∨ rmqBase + 30 * n + 12 ≤ addr) →
      s5.mem addr = s.mem addr := fun addr haddr => by
    rw [hs5.2.1 addr (by omega), hs4.2.2.2.1 addr (by omega) (by omega),
      hs3.2.1 addr (by omega), hs2.2.1 addr (by omega), hs1_pres addr (by omega)]
  have hs5_arr : ∀ k < n, s5.mem (arrBase + k) = s.mem (arrBase + k) := fun k hk =>
    hs5_pres _ (by rcases hdisj with h | h <;> omega)
  have hbv_eq : ∀ blk, blockVal (fun x => s5.mem (arrBase + x)) n b blk =
      blockVal (fun x => s3.mem (arrBase + x)) n b blk := fun blk =>
    blockVal_congr (fun k hk => by rw [hs5_arr k hk, hs3_arr k hk])
  have hvalid : RMQValid rmq s5.mem := {
    n_pos := hn
    b_eq := rfl
    M_eq := rfl
    K_eq := rfl
    S_eq := rfl
    blkSig_spec := fun blk hblk => by
      dsimp only [rmq] at hblk ⊢
      rw [hs5.2.1 _ (by omega), hs4.1 blk hblk, hbv_eq blk]
    microTbl_spec := fun blk hblk i j hij hjb => by
      dsimp only [rmq] at hblk hjb ⊢
      have hsig_eq : s5.mem (rmqBase + blk) = s4.mem (rmqBase + blk) := hs5.2.1 _ (by omega)
      have hsig_lt : s4.mem (rmqBase + blk) < S := by
        rw [hs4.1 blk hblk]
        exact bitsToNat_ballotBits_lt_rmqNumSigs
          (blockVal (fun t => s3.mem (arrBase + t)) n b blk) n
      have hmic_lt := microIdx_lt' hsig_lt (lt_of_le_of_lt hij hjb) hjb
      rw [hsig_eq, hs5.2.1 _ (by omega), hbv_eq blk]
      exact hs4.2.1 blk hblk i j hij hjb
    st_spec := fun k hk i hi => by
      dsimp only [rmq] at hk hi ⊢
      have hst := hs5.1 k hk i hi
      refine ⟨hst.le_m, hst.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
      · rw [hs5_arr _ (by have := hst.m_le; omega), hs5_arr _ (by omega),
          ← hs4_arr _ (by have := hst.m_le; omega), ← hs4_arr _ (by omega)]
        exact hst.min_le u hu1 hu2
      · rw [hs5_arr _ (by have := hst.m_le; omega), hs5_arr _ (by have := hst.m_le; omega),
          ← hs4_arr _ (by have := hst.m_le; omega), ← hs4_arr _ (by have := hst.m_le; omega)]
        exact hst.strict_left u hu1 hu2
    log_spec := fun i hi1 hiM => by
      dsimp only [rmq] at hiM ⊢
      have hM_le_KM : M ≤ K * M := Nat.le_mul_of_pos_left _ hK1
      rw [hs5.2.1 _ (by omega), hs4.2.2.2.1 _ (by omega) (by omega),
        hs3.2.1 _ (by omega), hs2.1 i hi1 hiM]
    pow_spec := fun k hk => by
      dsimp only [rmq] at hk ⊢
      have hM_le_KM : M ≤ K * M := Nat.le_mul_of_pos_left _ hK1
      rw [hs5.2.1 _ (by omega), hs4.2.2.2.1 _ (by omega) (by omega), hs3.1 k hk]
  }
  dsimp only
  rw [hres_eq, hst_eq]
  dsimp only [rmq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega,
    hvalid, hs5_pres,
    hs5.2.2.1.trans (hs4.2.2.2.2.1.trans (hs3.2.2.1.trans (hs2.2.2.1.trans hs1_fr))), ?_⟩
  have hs1_def : (Memory.spec 0).clientState s (fillRange ((seenBase, 0), S)) = s1 := rfl
  have hs2_def : (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, M)) = s2 := rfl
  have hs3_def : (Memory.spec 0).clientState s2 (rmqFillPowProg (powBase, K)) = s3 := rfl
  have hs4_def' : (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase)) = s4 :=
    rfl
  unfold rmqBuildProg rmqBuildPhase2Prog; dsimp only
  rw [memoryCost_bind', hlogN_res, hlogN_st, hb_eq]
  have hM_def : (n - 1) / b + 1 = M := rfl
  rw [hM_def, memoryCost_bind', hlogM_res, hlogM_st]
  have hK_def : Nat.log 2 M + 1 = K := rfl
  rw [hK_def, memoryCost_bind', hpow2_sp.1, hpow2_sp.2.1, h2b,
    show rmqBase + M = seenBase from rfl,
    show seenBase + S = microTblBase from rfl,
    show microTblBase + S * (b * b) = stBase from rfl,
    show stBase + K * M = logBase from rfl,
    show logBase + (M + 1) = powBase from rfl,
    show powBase + K = stkBase from rfl,
    show (⟨arrBase, n, b, M, K, S, rmqBase, seenBase, microTblBase, stBase, logBase,
      powBase⟩ : RMQMeta) = rmq from rfl,
    memoryCost_bind', hs1_def, memoryCost_bind', hs2_def, memoryCost_bind', hs3_def,
    memoryCost_bind', hs4_def', memoryCost_bind', memoryCost_pure]
  have hc_logN := memoryCost_natLogProg_le n s
  have hc_logM := memoryCost_natLogProg_le M s
  have hlgN_le : Nat.log 2 n ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_log_le_self 2 (by omega)))
  have hlgM_le : Nat.log 2 M ≤ M := Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_log_le_self 2 (by omega)))
  have hc_pow2 := hpow2_sp.2.2
  have hc_fill := memoryCost_fillRange_le seenBase 0 S s
  have hc_flog : memoryCost (rmqFillLogProg (logBase, M)) s1 ≤ 2 * M + 2 := hs2.2.2.2
  have hc_fpow : memoryCost (rmqFillPowProg (powBase, K)) s2 ≤ K := hs3.2.2.2
  have hc_blk : memoryCost (rmqBlockLoopProg (rmq, seenBase, stkBase)) s3 ≤ 40 * n + 30 :=
    hs4.2.2.2.2.2
  have hc_st : memoryCost (rmqSparseTableProg rmq) s4 ≤ 5 * (K * M) + 2 * K := hs5.2.2.2
  omega

private theorem rmqBuild_params {n : ℕ} (hn : 1 ≤ n) :
    let b := rmqBlockSize n; let M := rmqNumBlocks n
    let K := rmqLevels n; let S := rmqNumSigs n
    (if Nat.log 2 n / 6 = 0 then 1 else Nat.log 2 n / 6) = b ∧
    (n - 1) / b + 1 = M ∧ Nat.log 2 M + 1 = K ∧ 2 ^ (b + b) = S ∧
    1 ≤ b ∧ b ≤ n ∧ 1 ≤ M ∧ M ≤ n ∧ M * b ≤ 2 * n ∧
    K * M ≤ 24 * n ∧ S * (b * b) ≤ n + 4 ∧ S ≤ S * (b * b) ∧ 1 ≤ K ∧ K ≤ M ∧
    M + S + S * (b * b) + K * M + (M + 1) + K + b ≤ 30 * n + 12 := by
  dsimp only
  have hb_eq : (if Nat.log 2 n / 6 = 0 then 1 else Nat.log 2 n / 6) = rmqBlockSize n :=
    rmqBlockSize_eq_ite n
  have hb : 1 ≤ rmqBlockSize n := rmqBlockSize_pos n
  have hbn : rmqBlockSize n ≤ n := rmqBlockSize_le hn
  have ⟨hM1, hMn, _, _, hMb⟩ := rmqNumBlocks_bounds hn
  have hKM : rmqLevels n * rmqNumBlocks n ≤ 24 * n := rmqLevels_mul_numBlocks_le hn
  have hSsq : rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) ≤ n + 4 :=
    rmqNumSigs_mul_sq_le hn
  have hS_le : rmqNumSigs n ≤ rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
  have hK1 : 1 ≤ rmqLevels n := rmqLevels_pos n
  have hK_le : rmqLevels n ≤ rmqNumBlocks n := rmqLevels_le_numBlocks hn
  have h2b : 2 ^ (rmqBlockSize n + rmqBlockSize n) = rmqNumSigs n :=
    two_pow_add_rmqBlockSize_eq_rmqNumSigs n
  exact ⟨hb_eq, rfl, rfl, h2b, hb, hbn, hM1, hMn, hMb, hKM, hSsq, hS_le, hK1, hK_le,
    rmqBuild_space_bound hn⟩

private theorem rmqBuildPhase2Prog_realizes :
    Realizes .exact rmqBuildPhase2Prog
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := RMQMeta))
      (fun w d _ =>
        let arrBase := d.1.1; let n := d.1.2.1; let rmqBase := d.1.2.2
        let b := d.2.1; let M := d.2.2.1; let K := d.2.2.2.1; let S := d.2.2.2.2
        1 ≤ n ∧ b = rmqBlockSize n ∧ M = rmqNumBlocks n ∧ K = rmqLevels n ∧ S = rmqNumSigs n ∧
        (arrBase + n ≤ rmqBase ∨ rmqBase + 30 * n + 12 ≤ arrBase) ∧
        Fits w (arrBase + n) ∧ Fits w (rmqBase + 30 * n + 12))
      (fun _ _ => 0) := by
  unfold rmqBuildPhase2Prog
  realize [fillRange_realizes, rmqFillLogProg_realizes, rmqFillPowProg_realizes,
    rmqBlockLoopProg_realizes, rmqSparseTableProg_realizes]
  all_goals
    obtain ⟨hn, hb_eq, hM_eq, hK_eq, hS_eq, hdisj, hfa, hfrmq⟩ := h
    obtain ⟨_, _, _, _, hb, _, hM1, hMn, _, hKM, hSsq, hS_le, hK1, hK_le, hsp⟩ :=
      rmqBuild_params hn
    simp only [← hb_eq, ← hM_eq, ← hK_eq, ← hS_eq] at hb hM1 hMn hKM hSsq hS_le hK1 hK_le hsp
    have hbb_le : d.2.1 * d.2.1 ≤ d.2.2.2.2 * (d.2.1 * d.2.1) :=
      Nat.le_mul_of_pos_left _ (by rw [hS_eq]; exact Nat.two_pow_pos _)
    try exact hfrmq.of_le (by omega)
    try exact hfa.of_le (by omega)
    try exact hb_eq
    try exact hM_eq
    try exact hK_eq
    try (rcases hdisj with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
    try omega
  · exact hfrmq.of_le (by
      have h1 : 2 ^ (d.2.2.2.1 - 1) ≤ d.2.2.1 := by
        rw [hK_eq, hM_eq]; exact two_pow_rmqLevels_sub_one_le hn
      have h2 : 2 ^ d.2.2.2.1 = 2 * 2 ^ (d.2.2.2.1 - 1) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hK1]
      omega)
  · exact ⟨hn, hb_eq, hM_eq, hK_eq, hS_eq, rfl, rfl, rfl, rfl, rfl, rfl, by
      dsimp only; rcases hdisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)⟩
  · intro sig hsig
    set seenBase := d.1.2.2 + d.2.2.1
    set microTblBase := seenBase + d.2.2.2.2
    set stBase := microTblBase + d.2.2.2.2 * (d.2.1 * d.2.1)
    set logBase := stBase + d.2.2.2.1 * d.2.2.1
    set powBase := logBase + (d.2.2.1 + 1)
    set s1 := (Memory.spec 0).clientState s (fillRange ((seenBase, 0), d.2.2.2.2))
    have ⟨hs1_seen, _⟩ := fillRange_spec seenBase 0 d.2.2.2.2 s
    set s2 := (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, d.2.2.1))
    have hs2 := rmqFillLogProg_spec (logBase := logBase) hM1 s1
    have hs3 := rmqFillPowProg_spec powBase d.2.2.2.1 s2
    rw [hs3.2.1 _ (by omega), hs2.2.1 _ (by omega), hs1_seen sig hsig]
  · intro j hj
    set seenBase := d.1.2.2 + d.2.2.1
    set microTblBase := seenBase + d.2.2.2.2
    set stBase := microTblBase + d.2.2.2.2 * (d.2.1 * d.2.1)
    set logBase := stBase + d.2.2.2.1 * d.2.2.1
    set powBase := logBase + (d.2.2.1 + 1)
    set stkBase := powBase + d.2.2.2.1
    set rmq : RMQMeta :=
      ⟨d.1.1, d.1.2.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2,
        d.1.2.2, seenBase, microTblBase, stBase, logBase, powBase⟩
    have hL : RMQLayout rmq seenBase stkBase :=
      ⟨hn, hb_eq, hM_eq, hK_eq, hS_eq, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [rmq, stkBase, powBase, logBase, stBase, microTblBase, seenBase]
        rcases hdisj with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)⟩
    set s1 := (Memory.spec 0).clientState s (fillRange ((seenBase, 0), d.2.2.2.2))
    have ⟨hs1_seen, _⟩ := fillRange_spec seenBase 0 d.2.2.2.2 s
    set s2 := (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, d.2.2.1))
    have hs2 := rmqFillLogProg_spec (logBase := logBase) hM1 s1
    set s3 := (Memory.spec 0).clientState s2 (rmqFillPowProg (powBase, d.2.2.2.1))
    have hs3 := rmqFillPowProg_spec powBase d.2.2.2.1 s2
    have hs3_seen : ∀ sig < d.2.2.2.2, s3.mem (seenBase + sig) = 0 := fun sig hsig => by
      rw [hs3.2.1 _ (by omega), hs2.2.1 _ (by omega), hs1_seen sig hsig]
    have hs4 := rmqBlockLoopProg_spec hL hs3_seen
    dsimp only at hs4; dsimp only [rmq] at hs4
    exact (hs4.2.2.2.1 _ (by omega) (by omega)).trans (hs3.1 j hj)
  · intro blk hblk
    set seenBase := d.1.2.2 + d.2.2.1
    set microTblBase := seenBase + d.2.2.2.2
    set stBase := microTblBase + d.2.2.2.2 * (d.2.1 * d.2.1)
    set logBase := stBase + d.2.2.2.1 * d.2.2.1
    set powBase := logBase + (d.2.2.1 + 1)
    set stkBase := powBase + d.2.2.2.1
    set rmq : RMQMeta :=
      ⟨d.1.1, d.1.2.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2,
        d.1.2.2, seenBase, microTblBase, stBase, logBase, powBase⟩
    have hL : RMQLayout rmq seenBase stkBase :=
      ⟨hn, hb_eq, hM_eq, hK_eq, hS_eq, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [rmq, stkBase, powBase, logBase, stBase, microTblBase, seenBase]
        rcases hdisj with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)⟩
    set s1 := (Memory.spec 0).clientState s (fillRange ((seenBase, 0), d.2.2.2.2))
    have ⟨hs1_seen, _⟩ := fillRange_spec seenBase 0 d.2.2.2.2 s
    set s2 := (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, d.2.2.1))
    have hs2 := rmqFillLogProg_spec (logBase := logBase) hM1 s1
    set s3 := (Memory.spec 0).clientState s2 (rmqFillPowProg (powBase, d.2.2.2.1))
    have hs3 := rmqFillPowProg_spec powBase d.2.2.2.1 s2
    have hs3_seen : ∀ sig < d.2.2.2.2, s3.mem (seenBase + sig) = 0 := fun sig hsig => by
      rw [hs3.2.1 _ (by omega), hs2.2.1 _ (by omega), hs1_seen sig hsig]
    set s4 := (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase))
    have hs4 := rmqBlockLoopProg_spec hL hs3_seen
    dsimp only at hs4
    have hs4_def :
        (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase)) = s4 := rfl
    rw [hs4_def] at hs4; dsimp only [rmq] at hs4
    have hs4_arr : ∀ k < d.1.2.1, s4.mem (d.1.1 + k) = s3.mem (d.1.1 + k) := fun k hk =>
      hs4.2.2.2.1 _ (by rcases hdisj with h | h <;> omega)
        (by rcases hdisj with h | h <;> omega)
    have h0 := hs4.2.2.1 blk hblk
    refine ⟨h0.le_m, h0.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
    · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by omega)]; exact h0.min_le u hu1 hu2
    · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by have := h0.m_le; omega)]
      exact h0.strict_left u hu1 hu2

/-- Exact Word-RAM realization of `rmqBuildProg` with zero local work. -/
theorem rmqBuildProg_realizes :
    Realizes .exact rmqBuildProg (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := RMQMeta))
      (fun w d _ =>
        let arrBase := d.1; let n := d.2.1; let rmqBase := d.2.2
        1 ≤ n ∧ (arrBase + n ≤ rmqBase ∨ rmqBase + 30 * n + 12 ≤ arrBase) ∧
        Fits w (arrBase + n) ∧ Fits w (rmqBase + 30 * n + 12))
      (fun _ _ => 0) := by
  unfold rmqBuildProg
  realize [natLogProg_realizes, rmqPow2Prog_realizes, rmqBuildPhase2Prog_realizes]
  all_goals
    obtain ⟨hn, hdisj, hfa, hfrmq⟩ := h
    obtain ⟨hb_eq, hM_def, hK_def, h2b, hb, hbn, hM1, hMn, _, _, hSsq, hS_le, hK1, hK_le, _⟩ :=
      rmqBuild_params hn
    have hlogN_r := natLogProg_spec d.2.1 s
    have hlogN_s := clientState_natLogProg d.2.1 s
    have hlogM_r := natLogProg_spec (rmqNumBlocks d.2.1) s
    have hlogM_s := clientState_natLogProg (rmqNumBlocks d.2.1) s
    have hpow2_s := rmqPow2Prog_spec d.1 (rmqBlockSize d.2.1 + rmqBlockSize d.2.1) s
    have hlgN_le : Nat.log 2 d.2.1 ≤ d.2.1 := Nat.le_of_lt
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega)))
    have hdiv_le : (d.2.1 - 1) / rmqBlockSize d.2.1 ≤ d.2.1 - 1 := Nat.div_le_self _ _
    have hdiv_le2 : (d.2.1 - 1) / (Nat.log 2 d.2.1 / 6) ≤ d.2.1 - 1 := Nat.div_le_self _ _
    simp only [hlogN_r, hlogN_s] at *
    try simp only [hb_eq, hM_def, hlogM_r, hlogM_s, hK_def, hpow2_s.1, h2b]
    first
    | done
    | exact hn
    | exact hdisj
    | exact hfa
    | exact hfrmq
    | exact hfa.of_le (by omega)
    | exact hfrmq.of_le (by omega)
    | decide
    | omega

/-- Admissibility of `rmqBuildProg`. -/
theorem validHistory_rmqBuildProg {w arrBase n rmqBase : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hn : 1 ≤ n)
    (hdisj : arrBase + n ≤ rmqBase ∨ rmqBase + 30 * n + 12 ≤ arrBase)
    (harr : arrBase + n ≤ s.frontier) (hrmq : rmqBase + 30 * n + 12 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqBuildProg (arrBase, n, rmqBase))) := by
  set b := rmqBlockSize n
  set M := rmqNumBlocks n
  set K := rmqLevels n
  set S := rmqNumSigs n
  obtain ⟨hb_eq, hM_def, hK_def, h2b, hb, hbn, hM1, hMn, hMb, hKM, hSsq, hS_le, hK1, hK_le, hsp⟩ :=
    rmqBuild_params hn
  change (if Nat.log 2 n / 6 = 0 then 1 else Nat.log 2 n / 6) = b at hb_eq
  change (n - 1) / b + 1 = M at hM_def
  change Nat.log 2 M + 1 = K at hK_def
  change 2 ^ (b + b) = S at h2b
  change 1 ≤ b at hb; change b ≤ n at hbn; change 1 ≤ M at hM1; change M ≤ n at hMn
  change M * b ≤ 2 * n at hMb; change K * M ≤ 24 * n at hKM
  change S * (b * b) ≤ n + 4 at hSsq; change S ≤ S * (b * b) at hS_le
  change 1 ≤ K at hK1; change K ≤ M at hK_le
  change M + S + S * (b * b) + K * M + (M + 1) + K + b ≤ 30 * n + 12 at hsp
  set seenBase := rmqBase + M
  set microTblBase := seenBase + S
  set stBase := microTblBase + S * (b * b)
  set logBase := stBase + K * M
  set powBase := logBase + (M + 1)
  set stkBase := powBase + K
  set rmq : RMQMeta :=
    ⟨arrBase, n, b, M, K, S, rmqBase, seenBase, microTblBase, stBase, logBase, powBase⟩
  have hL : RMQLayout rmq seenBase stkBase :=
    ⟨hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      dsimp only [rmq, stkBase, powBase, logBase, stBase, microTblBase, seenBase]
      rcases hdisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)⟩
  unfold rmqBuildProg rmqBuildPhase2Prog; dsimp only
  refine validHistory_bind_step (validHistory_natLogProg (by omega)) ?_
  rw [natLogProg_spec, clientState_natLogProg, hb_eq, hM_def]
  refine validHistory_bind_step (validHistory_natLogProg (by omega)) ?_
  rw [natLogProg_spec, clientState_natLogProg, hK_def]
  have hpow2_sp := rmqPow2Prog_spec arrBase (b + b) s
  refine validHistory_bind_step (validHistory_rmqPow2Prog (by omega)) ?_
  rw [hpow2_sp.1, hpow2_sp.2.1, h2b]
  have hv1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((seenBase, 0), S))) :=
    validHistory_fillRange hwf (by omega) (fits_zero w)
  refine validHistory_bind_step hv1 ?_
  set s1 := (Memory.spec 0).clientState s (fillRange ((seenBase, 0), S))
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
  have ⟨hs1_seen, _⟩ := fillRange_spec seenBase 0 S s
  have hs1_fr := frontier_fillRange seenBase 0 S s
  have hv2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (rmqFillLogProg (logBase, M))) :=
    validHistory_rmqFillLogProg hwf1 hM1 (by rw [hs1_fr]; omega)
  refine validHistory_bind_step hv2 ?_
  set s2 := (Memory.spec 0).clientState s1 (rmqFillLogProg (logBase, M))
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv2
  have hs2 := rmqFillLogProg_spec (logBase := logBase) hM1 s1
  have hs2_fr : s2.frontier = s.frontier := hs2.2.2.1.trans hs1_fr
  have hv3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (rmqFillPowProg (powBase, K))) :=
    validHistory_rmqFillPowProg (by rw [hs2_fr]; omega)
      (hwf.frontier_fits.of_le (by
        have h1 : 2 ^ (K - 1) ≤ M := two_pow_rmqLevels_sub_one_le hn
        have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
          rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hK1]
        omega))
  refine validHistory_bind_step hv3 ?_
  set s3 := (Memory.spec 0).clientState s2 (rmqFillPowProg (powBase, K))
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 hv3
  have hs3 := rmqFillPowProg_spec powBase K s2
  have hs3_fr : s3.frontier = s.frontier := hs3.2.2.1.trans hs2_fr
  have hs3_seen : ∀ sig < S, s3.mem (seenBase + sig) = 0 := fun sig hsig => by
    rw [hs3.2.1 _ (by omega), hs2.2.1 _ (by omega), hs1_seen sig hsig]
  have hv4 : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3 (rmqBlockLoopProg (rmq, seenBase, stkBase))) :=
    validHistory_rmqBlockLoopProg hwf3 hL hs3_seen (by rw [hs3_fr]; omega) (by rw [hs3_fr]; omega)
  refine validHistory_bind_step hv4 ?_
  set s4 := (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase))
  have hwf4 : Memory.WellFormed w s4 := wellFormed_clientState hwf3 hv4
  have hs4 := rmqBlockLoopProg_spec hL hs3_seen
  dsimp only at hs4
  have hs4_def : (Memory.spec 0).clientState s3 (rmqBlockLoopProg (rmq, seenBase, stkBase)) = s4 :=
    rfl
  rw [hs4_def] at hs4
  dsimp only [rmq] at hs4
  have hs4_fr : s4.frontier = s.frontier := hs4.2.2.2.2.1.trans hs3_fr
  have hs4_arr : ∀ k < n, s4.mem (arrBase + k) = s3.mem (arrBase + k) := fun k hk =>
    hs4.2.2.2.1 _ (by rcases hdisj with h | h <;> omega) (by rcases hdisj with h | h <;> omega)
  refine validHistory_bind_step
    (validHistory_rmqSparseTableProg (rmq := rmq) hwf4
      hn rfl rfl rfl (by dsimp only [rmq]; rcases hdisj with h | h <;> omega)
      (by dsimp only [rmq]; omega)
      (fun j hj => by
        dsimp only [rmq] at hj ⊢
        exact (hs4.2.2.2.1 _ (by omega) (by omega)).trans (hs3.1 j hj))
      (fun blk hblk => by
        dsimp only [rmq] at hblk ⊢
        have h0 := hs4.2.2.1 blk hblk
        refine ⟨h0.le_m, h0.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
        · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by omega)]
          exact h0.min_le u hu1 hu2
        · rw [hs4_arr _ (by have := h0.m_le; omega), hs4_arr _ (by have := h0.m_le; omega)]
          exact h0.strict_left u hu1 hu2)
      (by dsimp only [rmq]; rw [hs4_fr]; omega)
      (by dsimp only [rmq]; rw [hs4_fr]; omega)
      (by dsimp only [rmq]; rw [hs4_fr]; omega))
    (validHistory_pure _ _ _)

/-- All sub-table base addresses returned by `rmqBuildProg` lie at or above `blkSigBase`. -/
theorem rmqBuildProg_lo_bases (arrBase n rmqBase : ℕ) (s : Memory.State) :
    let rmq := (Memory.spec 0).clientResult s (rmqBuildProg (arrBase, n, rmqBase))
    rmq.blkSigBase ≤ rmq.microTblBase ∧ rmq.blkSigBase ≤ rmq.stBase ∧
    rmq.blkSigBase ≤ rmq.logBase ∧ rmq.blkSigBase ≤ rmq.powBase := by
  dsimp only
  unfold rmqBuildProg rmqBuildPhase2Prog; dsimp only
  rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
    clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  dsimp only
  simp only [Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

end Papers.arxiv_1810_02099

