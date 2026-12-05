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

public import Papers.arxiv_1810_02099.WordRAM.DC3Up

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterative Kärkkäinen–Sanders DC3 Suffix Array Construction on the Word RAM

Assembles the full iterative DC3 suffix array algorithm `dc3Prog` in `Memory.Prog` using an
explicit frame stack inside a linear scratch workspace of `dc3WsSize n K = 15 * n + K + 4` words:

1. Downward `boundedWhile` loop reducing `S` while `curN ≥ 4` via `dc3DownStepProg`, storing
   reduced strings `R_1, …, R_d` consecutively in `strPool` (`≤ 3 * n` words) and pushing
   4-word frames onto `frameStk` (`≤ 4 * n` words).
2. Base case (`curN ≤ 3`) via `dc3BaseProg`.
3. Upward `iterate` loop popping frames and reconstructing `SA` via `dc3UpStepProg`.

Total memory cost is at most `300 * n + 12 * K + 17` operations with `9 * n` local control work.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pure DC3 recursion dimensions and pool geometry -/

/-- Total combined length of all recursive reduced strings `R_1, …, R_d` (`≤ 3 * n`). -/
@[expose] def dc3PoolSum (n : ℕ) : ℕ :=
  if 4 ≤ n then dc3M n + dc3PoolSum (dc3M n) else 0
termination_by n
decreasing_by exact (dc3M_decay (by assumption)).2

/-- Geometric bound: all recursive reduced strings fit in `3 * n` words. -/
theorem dc3PoolSum_le (n : ℕ) : dc3PoolSum n ≤ 3 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold dc3PoolSum
    split_ifs with h
    · have hdec := dc3M_decay h
      have hsub := ih (dc3M n) hdec.2
      omega
    · omega

/-- Number of DC3 reduction rounds from length `n` until length `≤ 3`. -/
@[expose] def dc3Depth (n : ℕ) : ℕ :=
  if 4 ≤ n then 1 + dc3Depth (dc3M n) else 0
termination_by n
decreasing_by exact (dc3M_decay (by assumption)).2

/-- Recursion depth is bounded by `n`. -/
theorem dc3Depth_le (n : ℕ) : dc3Depth n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold dc3Depth
    split_ifs with h
    · have hdec := dc3M_decay h
      have hsub := ih (dc3M n) hdec.2
      omega
    · omega

/-- String length at DC3 recursion depth `j` starting from `n`. -/
@[expose] def dc3Len (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => dc3M (dc3Len n j)

/-- Pool offset after `j` reduction rounds (start of `R_{j+1}` in `strPool`/`saPool`). -/
@[expose] def dc3Off (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => dc3Off n j + dc3M (dc3Len n j)

/-- Sum of lengths `∑_{i < k} dc3Len n i`. -/
@[expose] def dc3LenSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dc3LenSum n k + dc3Len n k

private theorem dc3LenSum_succ_eq (n k : ℕ) : dc3LenSum n (k + 1) = n + dc3Off n k := by
  induction k with
  | zero => simp [dc3LenSum, dc3Len, dc3Off]
  | succ k ih => simp only [dc3LenSum, dc3Off, dc3Len] at ih ⊢; omega

private theorem dc3_level_invariants (n : ℕ) :
    ∀ d ≤ dc3Depth n,
      d + dc3Depth (dc3Len n d) = dc3Depth n ∧
      dc3Off n d + dc3PoolSum (dc3Len n d) = dc3PoolSum n ∧
      (∀ j < d, 4 ≤ dc3Len n j) ∧
      dc3Len n d ≤ n := by
  intro d
  induction d with
  | zero => intro _; exact ⟨by simp [dc3Len], by simp [dc3Off, dc3Len], fun _ h => by omega, le_rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨hdep, hpool, hge, hle⟩ := ih (by omega)
    have h4 : 4 ≤ dc3Len n d := by
      by_contra hlt
      have hz : dc3Depth (dc3Len n d) = 0 := by unfold dc3Depth; rw [ite_eq_right hlt]
      omega
    have hdep_step : dc3Depth (dc3Len n d) = 1 + dc3Depth (dc3M (dc3Len n d)) := by
      conv_lhs => unfold dc3Depth
      rw [ite_eq_left h4]
    have hpool_step : dc3PoolSum (dc3Len n d) =
      dc3M (dc3Len n d) + dc3PoolSum (dc3M (dc3Len n d)) := by
      conv_lhs => unfold dc3PoolSum
      rw [ite_eq_left h4]
    have hdec := dc3M_decay h4
    refine ⟨by simp only [dc3Len]; omega, by simp only [dc3Off, dc3Len]; omega, fun j hj => ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact h4
      · exact hge j hlt
    · simp only [dc3Len]; omega

private theorem dc3Len_depth_le_three (n : ℕ) : dc3Len n (dc3Depth n) ≤ 3 := by
  have h := (dc3_level_invariants n (dc3Depth n) le_rfl).1
  by_contra hgt
  have h4 : 4 ≤ dc3Len n (dc3Depth n) := by omega
  have hpos : dc3Depth (dc3Len n (dc3Depth n)) = 1 + dc3Depth (dc3M (dc3Len n (dc3Depth n))) := by
    conv_lhs => unfold dc3Depth
    rw [ite_eq_left h4]
  omega

private theorem dc3Off_le_poolSum {n d : ℕ} (hd : d ≤ dc3Depth n) : dc3Off n d ≤ 3 * n := by
  have h := (dc3_level_invariants n d hd).2.1
  have hle := dc3PoolSum_le n
  omega

private theorem dc3LenSum_le {n d : ℕ} (hd : d ≤ dc3Depth n) : dc3LenSum n d ≤ 4 * n := by
  cases d with
  | zero => simp [dc3LenSum]
  | succ k =>
    rw [dc3LenSum_succ_eq]
    have := dc3Off_le_poolSum (n := n) (d := k) (by omega)
    omega

/-! ## Arguments, preconditions, and `dc3Prog` -/

/-- Workspace size (in words) required by `dc3Prog` for string length `n` and alphabet bound `K`. -/
abbrev dc3WsSize (n K : ℕ) : ℕ := 15 * n + K + 4

/-- Arguments for `dc3Prog`: computes `SA[0..n)` at `saBase` for `S[0..n)` at `sBase`
(`∀ i < n, 1 ≤ S[i] < K`) using scratch workspace `[wsBase, wsBase + dc3WsSize n K)`. -/
structure DC3Args where
  /-- Base address of input string `S[0..n)`. -/
  sBase : ℕ
  /-- Length `n` of `S`. -/
  n : ℕ
  /-- Strict upper bound on characters of `S` (`∀ i < n, 1 ≤ S[i] < K`). -/
  K : ℕ
  /-- Base address of output suffix array `SA[0..n)`. -/
  saBase : ℕ
  /-- Base address of scratch workspace of length `dc3WsSize n K`. -/
  wsBase : ℕ

/-- Tuple encoding of `DC3Args` for `WordEncoding`. -/
@[expose] def DC3Args.equiv : DC3Args ≃ ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.sBase, a.n, a.K, a.saBase, a.wsBase)
  invFun := fun (sBase, n, K, saBase, wsBase) => ⟨sBase, n, K, saBase, wsBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DC3Args := .ofEquiv DC3Args.equiv

/-- Preconditions for `dc3Prog`: positive alphabet `< K` and pairwise disjointness of input,
output, and workspace. -/
structure DC3Valid (a : DC3Args) (mem : ℕ → ℕ) : Prop where
  /-- Every character of `S` is positive (`≥ 1`). -/
  all_pos : ∀ i < a.n, 1 ≤ mem (a.sBase + i)
  /-- Every character of `S` is strictly below `a.K`. -/
  char_lt : ∀ i < a.n, mem (a.sBase + i) < a.K
  /-- `S` and `SA` are disjoint. -/
  s_sa : Disj a.sBase a.n a.saBase a.n
  /-- `S` and workspace are disjoint. -/
  s_ws : Disj a.sBase a.n a.wsBase (dc3WsSize a.n a.K)
  /-- `SA` and workspace are disjoint. -/
  sa_ws : Disj a.saBase a.n a.wsBase (dc3WsSize a.n a.K)

private def dc3FrameS (a : DC3Args) : ℕ → ℕ
  | 0 => a.sBase
  | j + 1 => a.wsBase + dc3Off a.n j

private def dc3FrameK (a : DC3Args) : ℕ → ℕ
  | 0 => a.K
  | j + 1 => dc3Len a.n (j + 1) + 1

private def dc3FrameSA (a : DC3Args) : ℕ → ℕ
  | 0 => a.saBase
  | j + 1 => a.wsBase + 3 * a.n + dc3Off a.n j

private def dc3DownLoopStep (d : DC3Args × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := do
  let a := d.1
  let curS := d.2.1.1
  let curN := d.2.1.2.1
  let curK := d.2.1.2.2
  let curSa := d.2.2.1
  let poolPos := d.2.2.2.1
  let depth := d.2.2.2.2
  let frameBase := a.wsBase + 6 * a.n + 4 * depth
  Memory.write frameBase curS
  Memory.write (frameBase + 1) curN
  Memory.write (frameBase + 2) curK
  Memory.write (frameBase + 3) curSa
  let rBase := a.wsBase + poolPos
  let nextSa := a.wsBase + 3 * a.n + poolPos
  let m := (curN + 2) / 3 + curN / 3
  dc3DownStepProg ⟨curS, curN, curK, rBase,
    a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩
  pure ((rBase, m, m + 1), (nextSa, poolPos + m, depth + 1))

private def dc3UpLoopStep (d : DC3Args × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := d.1
  let rem := d.2.1
  let childSa := d.2.2
  let idx := rem - 1
  let frameBase := a.wsBase + 6 * a.n + 4 * idx
  let pS ← Memory.read frameBase
  let pN ← Memory.read (frameBase + 1)
  let pK ← Memory.read (frameBase + 2)
  let pSa ← Memory.read (frameBase + 3)
  dc3UpStepProg ⟨pS, pN, pK, childSa, pSa,
    a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 12 * a.n,
    a.wsBase + 13 * a.n, a.wsBase + 14 * a.n + 3⟩
  pure (idx, pSa)

/-- Full iterative Kärkkäinen–Sanders DC3 suffix array construction in `Memory.Prog`. -/
def dc3Prog (a : DC3Args) : Memory.Prog Unit := do
  let st ← boundedWhile (fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1)
    dc3DownLoopStep a a.n ((a.sBase, a.n, a.K), (a.saBase, 0, 0))
  dc3BaseProg (st.1.1, st.1.2.1, st.2.1)
  let _ ← iterate dc3UpLoopStep a st.2.2.2 (st.2.2.2, st.2.1)
  pure ()

/-! ## Subprogram disjointness helpers and realizations -/

private theorem dc3DownArgs_valid {a : DC3Args} {mem0 mem : ℕ → ℕ} {d : ℕ}
    (hv : DC3Valid a mem0) (hd : d < dc3Depth a.n)
    (hpos : ∀ i < dc3Len a.n d, 1 ≤ mem (dc3FrameS a d + i))
    (hlt : ∀ i < dc3Len a.n d, mem (dc3FrameS a d + i) < dc3FrameK a d) :
    DC3DownValid ⟨dc3FrameS a d, dc3Len a.n d, dc3FrameK a d, a.wsBase + dc3Off a.n d,
      a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩ mem := by
  have ⟨_, _, hge, hle⟩ := dc3_level_invariants a.n (d + 1) (by omega)
  have h4 : 4 ≤ dc3Len a.n d := hge d (Nat.lt_succ_self d)
  have hlen_le : dc3Len a.n d ≤ a.n := (dc3_level_invariants a.n d (by omega)).2.2.2
  have hm_le : dc3M (dc3Len a.n d) ≤ a.n := by have := (dc3M_decay h4).2; omega
  have hoff_next : dc3Off a.n d + dc3M (dc3Len a.n d) ≤ 3 * a.n :=
    dc3Off_le_poolSum (n := a.n) (d := d + 1) (by omega)
  have hs_ws := hv.s_ws
  dsimp only [dc3WsSize] at hs_ws
  cases d with
  | zero =>
    dsimp only [dc3FrameS, dc3FrameK, dc3Len, dc3Off] at hpos hlt h4 hm_le hoff_next ⊢
    refine ⟨h4, hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only; rcases hs_ws with h | h <;> omega)
  | succ k =>
    have hprev_end : dc3Off a.n k + dc3Len a.n (k + 1) = dc3Off a.n (k + 1) := rfl
    dsimp only [dc3FrameS, dc3FrameK] at hpos hlt ⊢
    refine ⟨h4, hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; omega)

private theorem dc3UpArgs_valid {a : DC3Args} {mem0 mem : ℕ → ℕ} {d : ℕ}
    (hv : DC3Valid a mem0) (hd : d < dc3Depth a.n)
    (hpos : ∀ i < dc3Len a.n d, 1 ≤ mem (dc3FrameS a d + i))
    (hlt : ∀ i < dc3Len a.n d, mem (dc3FrameS a d + i) < dc3FrameK a d) :
    DC3UpValid ⟨dc3FrameS a d, dc3Len a.n d, dc3FrameK a d, dc3FrameSA a (d + 1), dc3FrameSA a d,
      a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 12 * a.n,
      a.wsBase + 13 * a.n, a.wsBase + 14 * a.n + 3⟩ mem := by
  have ⟨_, _, hge, _⟩ := dc3_level_invariants a.n (d + 1) (by omega)
  have h4 : 4 ≤ dc3Len a.n d := hge d (Nat.lt_succ_self d)
  have hlen_le : dc3Len a.n d ≤ a.n := (dc3_level_invariants a.n d (by omega)).2.2.2
  have hm_le : dc3M (dc3Len a.n d) ≤ a.n := by have := (dc3M_decay h4).2; omega
  have hoff_next : dc3Off a.n d + dc3M (dc3Len a.n d) ≤ 3 * a.n :=
    dc3Off_le_poolSum (n := a.n) (d := d + 1) (by omega)
  have hs_sa := hv.s_sa; have hs_ws := hv.s_ws; have hsa_ws := hv.sa_ws
  dsimp only [dc3WsSize] at hs_sa hs_ws hsa_ws
  cases d with
  | zero =>
    dsimp only [dc3FrameS, dc3FrameK, dc3FrameSA, dc3Len, dc3Off] at hpos hlt h4 hm_le hoff_next ⊢
    refine ⟨h4, hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only; rcases hs_sa with _ | _ <;> rcases hs_ws with _ | _ <;>
        rcases hsa_ws with _ | _ <;> omega)
  | succ k =>
    have hprev_end : dc3Off a.n k + dc3Len a.n (k + 1) = dc3Off a.n (k + 1) := rfl
    dsimp only [dc3FrameS, dc3FrameK, dc3FrameSA] at hpos hlt ⊢
    refine ⟨h4, hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; omega)

private theorem dc3DownLoopStep_realizes :
    Realizes .exact dc3DownLoopStep
      (WordEncoding.encode (α := DC3Args × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (fun w d s =>
        let a := d.1; let curS := d.2.1.1; let curN := d.2.1.2.1; let curK := d.2.1.2.2
        let poolPos := d.2.2.2.1; let depth := d.2.2.2.2
        4 ≤ curN ∧ curN ≤ a.n ∧ depth < a.n ∧
        poolPos + dc3M curN ≤ 3 * a.n ∧ (curK ≤ a.K ∨ curK ≤ a.n + 1) ∧
        DC3DownValid ⟨curS, curN, curK, a.wsBase + poolPos,
          a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩ s.mem ∧
        (curS + curN ≤ a.wsBase + 6 * a.n ∨ a.wsBase + 10 * a.n ≤ curS) ∧
        Fits w (curS + curN + 2) ∧ Fits w (a.wsBase + dc3WsSize a.n a.K))
      (fun _ _ => 0) := by
  unfold dc3DownLoopStep
  realize [dc3DownStepProg_realizes]
  all_goals
    obtain ⟨h4, hcn, hdep, hpool, hK, hdv, hs_frm, hfs, hws⟩ := h
    have hm_le : dc3M d.2.1.2.1 ≤ d.1.n := by have := (dc3M_decay h4).2; omega
    have hm_def : (d.2.1.2.1 + 2) / 3 + d.2.1.2.1 / 3 = dc3M d.2.1.2.1 := rfl
    dsimp only [dc3WsSize] at hws
    try first
      | decide
      | exact hfs.of_le (by omega)
      | exact hws.of_le (by rcases hK with hK | hK <;> omega)
      | omega
  -- `DC3DownValid` after the 4 frame writes (disjoint from `curS`)
  refine ⟨hdv.n_ge, fun i hi => ?_, fun i hi => ?_, hdv.s_r_disj, hdv.s_a_disj, hdv.s_b_disj,
    hdv.s_c_disj, hdv.r_a_disj, hdv.r_b_disj, hdv.r_c_disj, hdv.a_b_disj, hdv.a_c_disj,
    hdv.b_c_disj⟩
  · dsimp only at hi ⊢
    rw [Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega)]
    exact hdv.all_pos i hi
  · dsimp only at hi ⊢
    rw [Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega),
      Function.update_of_ne (by rcases hs_frm with h | h <;> omega)]
    exact hdv.char_lt i hi

private theorem dc3UpLoopStep_realizes :
    Realizes .exact dc3UpLoopStep
      (WordEncoding.encode (α := DC3Args × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        let a := d.1; let rem := d.2.1; let childSa := d.2.2
        let fb := a.wsBase + 6 * a.n + 4 * (rem - 1)
        let pS := s.mem fb; let pN := s.mem (fb + 1)
        let pK := s.mem (fb + 2); let pSa := s.mem (fb + 3)
        1 ≤ rem ∧ rem ≤ a.n ∧ pN ≤ a.n ∧ (pK ≤ a.K ∨ pK ≤ a.n + 1) ∧
        DC3UpValid ⟨pS, pN, pK, childSa, pSa,
          a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 12 * a.n,
          a.wsBase + 13 * a.n, a.wsBase + 14 * a.n + 3⟩ s.mem ∧
        (∃ R, IsDC3Reduced (memList s.mem pS pN) R ∧
          IsSuffixArray R (memList s.mem childSa (dc3M pN))) ∧
        Fits w (pS + pN) ∧ Fits w (childSa + dc3M pN) ∧
        Fits w (pSa + pN) ∧ Fits w (a.wsBase + dc3WsSize a.n a.K))
      (fun d s => 2 * s.mem (d.1.wsBase + 6 * d.1.n + 4 * (d.2.1 - 1) + 1)) := by
  unfold dc3UpLoopStep
  realize [dc3UpStepProg_realizes]
  all_goals
    obtain ⟨hrem1, hremn, hpN, hpK, huv, hR, hfps, hfcsa, hfpsa, hws⟩ := h
    dsimp only [dc3WsSize] at hws
    first
    | exact huv
    | exact hR
    | exact hfps
    | exact hfcsa
    | exact hfpsa
    | exact hws.of_le (by rcases hpK with hK | hK <;> omega)
    | omega

/-! ## Frame-stack invariant and full specification of `dc3Prog` -/

private def DC3DownInv (a : DC3Args) (s0 : Memory.State) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (u : Memory.State) : Prop :=
  let d := st.2.2.2
  d ≤ dc3Depth a.n ∧
  st.1.1 = dc3FrameS a d ∧ st.1.2.1 = dc3Len a.n d ∧ st.1.2.2 = dc3FrameK a d ∧
  st.2.1 = dc3FrameSA a d ∧ st.2.2.1 = dc3Off a.n d ∧
  (∀ j < d,
    u.mem (a.wsBase + 6 * a.n + 4 * j) = dc3FrameS a j ∧
    u.mem (a.wsBase + 6 * a.n + 4 * j + 1) = dc3Len a.n j ∧
    u.mem (a.wsBase + 6 * a.n + 4 * j + 2) = dc3FrameK a j ∧
    u.mem (a.wsBase + 6 * a.n + 4 * j + 3) = dc3FrameSA a j) ∧
  (∀ j ≤ d,
    (∀ i < dc3Len a.n j, 1 ≤ u.mem (dc3FrameS a j + i)) ∧
    (∀ i < dc3Len a.n j, u.mem (dc3FrameS a j + i) < dc3FrameK a j)) ∧
  (∀ j < d,
    IsDC3Reduced (memList u.mem (dc3FrameS a j) (dc3Len a.n j))
      (memList u.mem (dc3FrameS a (j + 1)) (dc3Len a.n (j + 1)))) ∧
  (∀ addr, (addr < a.wsBase ∨ a.wsBase + dc3WsSize a.n a.K ≤ addr) → u.mem addr = s0.mem addr) ∧
  u.frontier = s0.frontier

private theorem dc3DownLoopStep_pres {a : DC3Args} {s0 u : Memory.State}
    {st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (hv : DC3Valid a s0.mem)
    (hinv : DC3DownInv a s0 st u) (hg : 4 ≤ st.1.2.1) :
    let res := (Memory.spec 0).clientResult u (dc3DownLoopStep (a, st))
    let u' := (Memory.spec 0).clientState u (dc3DownLoopStep (a, st))
    DC3DownInv a s0 res u' ∧
    memoryCost (dc3DownLoopStep (a, st)) u ≤
      4 + 34 * dc3Len a.n st.2.2.2 + 9 * dc3FrameK a st.2.2.2 := by
  obtain ⟨hd, hS, hN, hK, hSa, hOff, hfrm, hchar, hred, hpres, hfr⟩ := hinv
  set d := st.2.2.2
  have hd_lt : d < dc3Depth a.n := by
    by_contra hge
    have hdeq : d = dc3Depth a.n := by omega
    have hle3 := dc3Len_depth_le_three a.n
    rw [hN, hdeq] at hg; omega
  have ⟨_, _, _, hlen_le⟩ := dc3_level_invariants a.n d hd
  have hdep_le := dc3Depth_le a.n
  have h4 : 4 ≤ dc3Len a.n d := by rw [← hN]; exact hg
  have hm_le : dc3M (dc3Len a.n d) ≤ a.n := by have := (dc3M_decay h4).2; omega
  have hoff_next : dc3Off a.n d + dc3M (dc3Len a.n d) ≤ 3 * a.n :=
    dc3Off_le_poolSum (n := a.n) (d := d + 1) (by omega)
  have hs_ws := hv.s_ws; dsimp only [dc3WsSize] at hs_ws
  have hframe_disj : ∀ j ≤ d, ∀ i < dc3Len a.n j, ∀ o < 4,
      dc3FrameS a j + i ≠ a.wsBase + 6 * a.n + 4 * d + o := fun j hj i hi o ho => by
    cases j with
    | zero => dsimp only [dc3FrameS, dc3Len] at hi ⊢; rcases hs_ws with h | h <;> omega
    | succ k =>
      have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
      dsimp only [dc3FrameS]; omega
  set fb := a.wsBase + 6 * a.n + 4 * d
  set u1 : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update u.mem fb st.1.1)
      (fb + 1) st.1.2.1) (fb + 2) st.1.2.2) (fb + 3) st.2.1, u.frontier⟩
  have hu1_pres : ∀ addr, (addr < fb ∨ fb + 4 ≤ addr) → u1.mem addr = u.mem addr :=
    fun addr ha => by
    dsimp only [u1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hu1_str : ∀ j ≤ d, ∀ i < dc3Len a.n j, u1.mem (dc3FrameS a j + i) =
    u.mem (dc3FrameS a j + i) :=
    fun j hj i hi => hu1_pres _ (by
      cases j with
      | zero => dsimp only [dc3FrameS, dc3Len] at hi ⊢; rcases hs_ws with h | h <;> omega
      | succ k =>
        have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
          dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
        dsimp only [dc3FrameS]; omega)
  let da : DC3DownArgs := ⟨dc3FrameS a d, dc3Len a.n d, dc3FrameK a d, a.wsBase + dc3Off a.n d,
    a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩
  have hda_v : DC3DownValid da u1.mem :=
    dc3DownArgs_valid hv hd_lt
      (fun i hi => by rw [hu1_str d le_rfl i hi]; exact (hchar d le_rfl).1 i hi)
      (fun i hi => by rw [hu1_str d le_rfl i hi]; exact (hchar d le_rfl).2 i hi)
  have hstep := dc3DownStepProg_spec (a := da) (s := u1) hda_v
  set u2 := (Memory.spec 0).clientState u1 (dc3DownStepProg da)
  have hK_le : dc3FrameK a d ≤ a.K + a.n + 1 := by
    cases hd0 : d with
    | zero => dsimp only [dc3FrameK]; omega
    | succ k => dsimp only [dc3FrameK]; rw [hd0] at hlen_le; omega
  have hu2_str : ∀ j ≤ d, ∀ i < dc3Len a.n j, u2.mem (dc3FrameS a j + i) =
      u.mem (dc3FrameS a j + i) := by
    intro j hj i hi
    have hdisj_r : dc3FrameS a j + i < a.wsBase + dc3Off a.n d ∨
        a.wsBase + dc3Off a.n d + dc3M (dc3Len a.n d) ≤ dc3FrameS a j + i := by
      cases j with
      | zero => dsimp only [dc3FrameS, dc3Len] at hi ⊢; rcases hs_ws with h | h <;> omega
      | succ k =>
        have hmono : dc3Off a.n (k + 1) ≤ dc3Off a.n d := by
          have hstep_m : ∀ t, k + 1 + t ≤ d → dc3Off a.n (k + 1) ≤ dc3Off a.n (k + 1 + t) := by
            intro t; induction t with
            | zero => intro _; exact le_rfl
            | succ t iht =>
              intro ht
              rw [show k + 1 + (t + 1) = (k + 1 + t) + 1 by omega]
              conv_rhs => unfold dc3Off
              have := iht (by omega); omega
          simpa [Nat.add_sub_of_le hj] using hstep_m (d - (k + 1)) (by omega)
        have hprev : dc3Off a.n k + dc3Len a.n (k + 1) = dc3Off a.n (k + 1) := rfl
        dsimp only [dc3FrameS]; omega
    have hdisj_ws : (dc3FrameS a j + i < a.wsBase + 10 * a.n ∨
          a.wsBase + 10 * a.n + dc3M (dc3Len a.n d) ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 11 * a.n ∨
          a.wsBase + 11 * a.n + dc3M (dc3Len a.n d) ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 14 * a.n + 3 ∨
          a.wsBase + 14 * a.n + 3 + dc3FrameK a d ≤ dc3FrameS a j + i) := by
      cases j with
      | zero =>
        dsimp only [dc3FrameS, dc3Len] at hi ⊢
        exact ⟨by rcases hs_ws with h | h <;> omega, by rcases hs_ws with h | h <;> omega,
          by rcases hs_ws with h | h <;> omega⟩
      | succ k =>
        have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
          dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
        dsimp only [dc3FrameS]; exact ⟨by omega, by omega, by omega⟩
    exact (hstep.2.2.2.1 _ hdisj_r hdisj_ws.1 hdisj_ws.2.1 hdisj_ws.2.2).trans (hu1_str j hj i hi)
  have hu2_list : ∀ j ≤ d, memList u2.mem (dc3FrameS a j) (dc3Len a.n j) =
      memList u.mem (dc3FrameS a j) (dc3Len a.n j) := fun j hj => by
    apply List.ext_getElem (by simp [memList_length])
    intro i hi _; rw [memList_getElem, memList_getElem]
    exact hu2_str j hj i (by simpa [memList_length] using hi)
  have hu1_list_d : memList u1.mem (dc3FrameS a d) (dc3Len a.n d) =
      memList u.mem (dc3FrameS a d) (dc3Len a.n d) := by
    apply List.ext_getElem (by simp [memList_length])
    intro i hi _; rw [memList_getElem, memList_getElem]
    exact hu1_str d le_rfl i (by simpa [memList_length] using hi)
  have hres_eq : (Memory.spec 0).clientResult u (dc3DownLoopStep (a, st)) =
      ((a.wsBase + dc3Off a.n d, dc3M (dc3Len a.n d), dc3M (dc3Len a.n d) + 1),
        (a.wsBase + 3 * a.n + dc3Off a.n d, dc3Off a.n d + dc3M (dc3Len a.n d), d + 1)) := by
    unfold dc3DownLoopStep; dsimp only
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind, clientResult_pure, hN, hOff]
  have hst_eq : (Memory.spec 0).clientState u (dc3DownLoopStep (a, st)) = u2 := by
    unfold dc3DownLoopStep; dsimp only
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind, clientState_pure]
    have hda_eq : DC3DownArgs.mk st.1.1 st.1.2.1 st.1.2.2 (a.wsBase + st.2.2.1)
        (a.wsBase + 10 * a.n) (a.wsBase + 11 * a.n) (a.wsBase + 14 * a.n + 3) = da := by
      simp only [da, hS, hN, hK, hOff]
    rw [hda_eq]
  rw [hres_eq, hst_eq]
  dsimp only [DC3DownInv]
  refine ⟨⟨by omega, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun addr haddr => ?_, hstep.2.2.2.2.1.trans hfr⟩, ?_⟩
  · have hpres_f : ∀ o < 4, u2.mem (a.wsBase + 6 * a.n + 4 * j + o) =
        u1.mem (a.wsBase + 6 * a.n + 4 * j + o) := fun o ho =>
      hstep.2.2.2.1 _ (by dsimp only [da]; omega) (by dsimp only [da]; omega)
        (by dsimp only [da]; omega) (by dsimp only [da]; omega)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := hpres_f 0 (by omega); simp only [Nat.add_zero] at h0
        rw [h0]; dsimp only [u1, fb]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self, hS]
      · rw [hpres_f 1 (by omega)]; dsimp only [u1, fb]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, hN]
      · rw [hpres_f 2 (by omega)]; dsimp only [u1, fb]
        rw [Function.update_of_ne (by omega), Function.update_self, hK]
      · rw [hpres_f 3 (by omega)]; dsimp only [u1, fb]; rw [Function.update_self, hSa]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := hpres_f 0 (by omega); simp only [Nat.add_zero] at h0
        rw [h0, hu1_pres _ (by omega)]; exact (hfrm j hlt).1
      · rw [hpres_f 1 (by omega), hu1_pres _ (by omega)]; exact (hfrm j hlt).2.1
      · rw [hpres_f 2 (by omega), hu1_pres _ (by omega)]; exact (hfrm j hlt).2.2.1
      · rw [hpres_f 3 (by omega), hu1_pres _ (by omega)]; exact (hfrm j hlt).2.2.2
  · rcases eq_or_lt_of_le hj with rfl | hlt
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := hstep.2.1 i (by simpa [memList_length, dc3Len, da] using hi)
        rw [memList_getElem] at h1; exact h1
      · have h2 : u2.mem (a.wsBase + dc3Off a.n d + i) ≤ dc3M (dc3Len a.n d) := by
          have := hstep.2.2.1 i (by simpa [memList_length, dc3Len, da] using hi)
          rw [memList_getElem] at this; exact this
        dsimp only [dc3FrameK, dc3FrameS, dc3Len] at h2 ⊢; omega
    · refine ⟨fun i hi => by rw [hu2_str j (by omega) i hi]; exact (hchar j (by omega)).1 i hi,
        fun i hi => by rw [hu2_str j (by omega) i hi]; exact (hchar j (by omega)).2 i hi⟩
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · rw [hu2_list d le_rfl, ← hu1_list_d]; exact hstep.1
    · rw [hu2_list j (by omega), hu2_list (j + 1) (by omega)]; exact hred j hlt
  · dsimp only [dc3WsSize] at haddr
    exact (hstep.2.2.2.1 addr (by dsimp only [da]; omega) (by dsimp only [da]; omega)
      (by dsimp only [da]; omega) (by dsimp only [da]; omega)).trans
      ((hu1_pres addr (by omega)).trans (hpres addr haddr))
  · unfold dc3DownLoopStep; dsimp only
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_pure]
    have hda_eq : DC3DownArgs.mk st.1.1 st.1.2.1 st.1.2.2 (a.wsBase + st.2.2.1)
        (a.wsBase + 10 * a.n) (a.wsBase + 11 * a.n) (a.wsBase + 14 * a.n + 3) = da := by
      simp only [da, hS, hN, hK, hOff]
    rw [hda_eq]
    have hmc_u1 : memoryCost (dc3DownStepProg da) u1 ≤ 34 * dc3Len a.n d + 9 * dc3FrameK a d :=
      hstep.2.2.2.2.2
    change 1 + (1 + (1 + (1 + (memoryCost (dc3DownStepProg da) u1 + 0)))) ≤ _
    omega

private def dc3DownGuard (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Prop := 4 ≤ st.1.2.1

private instance (a : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Decidable (dc3DownGuard a st) :=
  inferInstanceAs (Decidable (4 ≤ st.1.2.1))

private def dc3DownInit (a : DC3Args) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  ((a.sBase, a.n, a.K), (a.saBase, 0, 0))

private theorem dc3DownInv_init {a : DC3Args} {s : Memory.State} (hv : DC3Valid a s.mem) :
    DC3DownInv a s (dc3DownInit a) s :=
  ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun j hj => by
      have hj0 : j = 0 := by dsimp only [dc3DownInit] at hj; omega
      subst hj0; exact ⟨hv.all_pos, hv.char_lt⟩,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩

private theorem dc3_sa_disj {a : DC3Args} {mem : ℕ → ℕ} (hv : DC3Valid a mem) :
    (∀ r ≤ dc3Depth a.n, ∀ j ≤ r, ∀ i < dc3Len a.n j,
      dc3FrameS a j + i < dc3FrameSA a r ∨ dc3FrameSA a r + dc3Len a.n r ≤ dc3FrameS a j + i) ∧
    (∀ r ≤ dc3Depth a.n, ∀ j < dc3Depth a.n, ∀ o < 4,
      a.wsBase + 6 * a.n + 4 * j + o < dc3FrameSA a r ∨
      dc3FrameSA a r + dc3Len a.n r ≤ a.wsBase + 6 * a.n + 4 * j + o) := by
  have hs_sa := hv.s_sa; have hs_ws := hv.s_ws; have hsa_ws := hv.sa_ws
  dsimp only [dc3WsSize] at hs_sa hs_ws hsa_ws
  have hdep_le := dc3Depth_le a.n
  refine ⟨fun r hr j hj i hi => ?_, fun r hr j hj o ho => ?_⟩
  · cases r with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; dsimp only [dc3FrameS, dc3FrameSA,
        dc3Len] at hi ⊢; rcases hs_sa with h | h <;> omega
    | succ kr =>
      have hkr_off : dc3Off a.n kr + dc3Len a.n (kr + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := kr + 1) (by omega)
      cases j with
      | zero =>
        dsimp only [dc3FrameS, dc3FrameSA]; dsimp only [dc3Len] at hi
        rcases hs_ws with h | h <;> omega
      | succ kj =>
        have hkj_off : dc3Off a.n kj + dc3Len a.n (kj + 1) ≤ 3 * a.n :=
          dc3Off_le_poolSum (n := a.n) (d := kj + 1) (by omega)
        dsimp only [dc3FrameS, dc3FrameSA]; omega
  · cases r with
    | zero => dsimp only [dc3FrameSA, dc3Len]; rcases hsa_ws with h | h <;> omega
    | succ kr =>
      have hkr_off : dc3Off a.n kr + dc3Len a.n (kr + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := kr + 1) (by omega)
      dsimp only [dc3FrameSA]; omega

private theorem dc3Phase1_spec {a : DC3Args} {s : Memory.State} (hv : DC3Valid a s.mem) :
    let prog := boundedWhile (fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1)
      dc3DownLoopStep a a.n (dc3DownInit a)
    let st1 := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    DC3DownInv a s st1 s1 ∧ ¬ 4 ≤ st1.1.2.1 ∧ st1.2.2.2 = dc3Depth a.n ∧
    memoryCost prog s ≤ 188 * a.n + 9 * a.K + 4 := by
  let g := fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1
  have hinv0 := dc3DownInv_init hv
  have hinv1 : DC3DownInv a s
      ((Memory.spec 0).clientResult s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a)))
      ((Memory.spec 0).clientState s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))) :=
    boundedWhile_invariant_of (guard := g) (body := dc3DownLoopStep) (d := a)
      (I := DC3DownInv a s) (fun st u hi hg => (dc3DownLoopStep_pres hv hi hg).1)
      a.n (dc3DownInit a) s hinv0
  have hstop1 : ¬ 4 ≤ ((Memory.spec 0).clientResult s
      (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))).1.2.1 :=
    boundedWhile_stops_of_measure (guard := g) (body := dc3DownLoopStep) (d := a)
      (I := DC3DownInv a s) (rank := fun st _ => dc3Depth a.n - st.2.2.2)
      (fun st _ hi hr => by
        have hd_eq : st.2.2.2 = dc3Depth a.n := by have := hi.1; omega
        have hle3 := dc3Len_depth_le_three a.n; dsimp only [g]; rw [hi.2.2.1, hd_eq]; omega)
      (fun st u hi hg => by
        have hnext := (dc3DownLoopStep_pres hv hi hg).1
        have hlt_d : st.2.2.2 < dc3Depth a.n := by
          by_contra hge
          have hdeq : st.2.2.2 = dc3Depth a.n := by have := hi.1; omega
          have hle3 := dc3Len_depth_le_three a.n; dsimp only [g] at hg; rw [hi.2.2.1, hdeq] at hg
          omega
        have hstep_d : ((Memory.spec 0).clientResult u (dc3DownLoopStep (a, st))).2.2.2 =
            st.2.2.2 + 1 := by
          unfold dc3DownLoopStep; dsimp only
          rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind, clientResult_pure]
        exact ⟨hnext, by rw [hstep_d]; omega⟩)
      (fuel := a.n) (a := dc3DownInit a) (s := s) hinv0
      (by dsimp only [dc3DownInit]; exact dc3Depth_le a.n)
  have hdep1 : ((Memory.spec 0).clientResult s
      (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))).2.2.2 = dc3Depth a.n := by
    by_contra hne
    have hlt : ((Memory.spec 0).clientResult s
        (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))).2.2.2 < dc3Depth a.n := by
      have := hinv1.1; omega
    have h4 := (dc3_level_invariants a.n (dc3Depth a.n) le_rfl).2.2.1 _ hlt
    rw [hinv1.2.2.1] at hstop1; omega
  have hcost1 : memoryCost (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a)) s ≤
      188 * a.n + 9 * a.K + 4 := by
    let Φ : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) → Memory.State → ℕ := fun st _ =>
      let d := st.2.2.2
      47 * (dc3Len a.n d + dc3PoolSum (dc3Len a.n d)) + (if d = 0 then 9 * a.K + 4 else 0)
    have hpot := memoryCost_boundedWhile_le_potential (guard := g) (body := dc3DownLoopStep)
      (d := a) (I := DC3DownInv a s) (Φ := Φ) (fun st u hi hg => by
        obtain ⟨hnext, hmc⟩ := dc3DownLoopStep_pres hv hi hg
        have hstep_d : ((Memory.spec 0).clientResult u (dc3DownLoopStep (a, st))).2.2.2 =
            st.2.2.2 + 1 := by
          unfold dc3DownLoopStep; dsimp only
          rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind, clientResult_pure]
        have h4 : 4 ≤ dc3Len a.n st.2.2.2 := by rw [← hi.2.2.1]; exact hg
        have hpool_eq : dc3PoolSum (dc3Len a.n st.2.2.2) =
            dc3Len a.n (st.2.2.2 + 1) + dc3PoolSum (dc3Len a.n (st.2.2.2 + 1)) := by
          conv_lhs => unfold dc3PoolSum
          rw [ite_eq_left h4]; rfl
        refine ⟨hnext, ?_⟩
        dsimp only [Φ]
        rw [hstep_d, ite_eq_right (Nat.succ_ne_zero _), Nat.add_zero]
        cases hd0 : st.2.2.2 with
        | zero => simp only [hd0, dc3FrameK, ↓reduceIte] at hmc ⊢; rw [hd0] at hpool_eq; omega
        | succ k =>
          simp only [hd0, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, dc3FrameK] at hmc ⊢
          rw [hd0] at hpool_eq h4; omega) a.n (dc3DownInit a) s hinv0
    dsimp only [Φ, dc3DownInit, dc3Len] at hpot ⊢
    simp only [↓reduceIte] at hpot
    have := dc3PoolSum_le a.n; omega
  exact ⟨hinv1, hstop1, hdep1, hcost1⟩

private def DC3UpInv (a : DC3Args) (s s1 : Memory.State) (rem : ℕ) (st : ℕ × ℕ)
    (u : Memory.State) : Prop :=
  st.1 = rem ∧ rem ≤ dc3Depth a.n ∧ st.2 = dc3FrameSA a rem ∧
  IsSuffixArray (memList u.mem (dc3FrameS a rem) (dc3Len a.n rem))
    (memList u.mem (dc3FrameSA a rem) (dc3Len a.n rem)) ∧
  (∀ j ≤ rem, ∀ i < dc3Len a.n j, u.mem (dc3FrameS a j + i) = s1.mem (dc3FrameS a j + i)) ∧
  (∀ j < rem, ∀ o < 4, u.mem (a.wsBase + 6 * a.n + 4 * j + o) =
    s1.mem (a.wsBase + 6 * a.n + 4 * j + o)) ∧
  (∀ addr, (addr < a.saBase ∨ a.saBase + a.n ≤ addr) →
    (addr < a.wsBase ∨ a.wsBase + dc3WsSize a.n a.K ≤ addr) → u.mem addr = s.mem addr) ∧
  u.frontier = s.frontier

private theorem dc3UpInv_init {a : DC3Args} {s : Memory.State} (hv : DC3Valid a s.mem) :
    let prog1 := boundedWhile (fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1)
      dc3DownLoopStep a a.n (dc3DownInit a)
    let st1 := (Memory.spec 0).clientResult s prog1
    let s1 := (Memory.spec 0).clientState s prog1
    let s2 := (Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))
    DC3UpInv a s s1 (dc3Depth a.n) (st1.2.2.2, st1.2.1) s2 ∧
    memoryCost (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1)) s1 ≤ 6 := by
  obtain ⟨hinv1, hstop1, hdep1, _⟩ := dc3Phase1_spec hv
  obtain ⟨hsa_disj_str, hsa_disj_frm⟩ := dc3_sa_disj hv
  set d := dc3Depth a.n
  have hbase_disj : Disj (dc3FrameS a d) (dc3Len a.n d) (dc3FrameSA a d) (dc3Len a.n d) := by
    cases hd0 : d with
    | zero => dsimp only [dc3FrameS, dc3FrameSA, dc3Len]; exact hv.s_sa
    | succ k =>
      have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
      dsimp only [dc3FrameS, dc3FrameSA]; omega
  set st1 := (Memory.spec 0).clientResult s
    (boundedWhile (fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1)
      dc3DownLoopStep a a.n (dc3DownInit a))
  set s1 := (Memory.spec 0).clientState s
    (boundedWhile (fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1)
      dc3DownLoopStep a a.n (dc3DownInit a))
  have hbase := dc3BaseProg_spec (sBase := st1.1.1) (n := st1.1.2.1) (saBase := st1.2.1)
    (s := s1) (by omega)
    (by rw [hinv1.2.1, hinv1.2.2.1, hinv1.2.2.2.2.1, hdep1]; exact hbase_disj)
  have hs2_keep : ∀ addr, (addr < dc3FrameSA a d ∨ dc3FrameSA a d + dc3Len a.n d ≤ addr) → _ :=
    fun addr ha => hbase.2.1 addr (by rw [hinv1.2.2.2.2.1, hinv1.2.2.1, hdep1]; exact ha)
  refine ⟨⟨hdep1, le_rfl, by rw [hinv1.2.2.2.2.1, hdep1], ?_,
    fun j hj i hi => hs2_keep _ (hsa_disj_str d le_rfl j hj i hi),
    fun j hj o ho => hs2_keep _ (hsa_disj_frm d le_rfl j hj o ho), fun addr hsa hws => ?_,
    hbase.2.2.1.trans hinv1.2.2.2.2.2.2.2.2.2.2⟩, hbase.2.2.2⟩
  · have hlist_s2 :
        memList ((Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))).mem
          (dc3FrameS a d) (dc3Len a.n d) =
        memList s1.mem (dc3FrameS a d) (dc3Len a.n d) := by
      apply List.ext_getElem (by simp [memList_length])
      intro i hi _; rw [memList_getElem, memList_getElem]
      exact hs2_keep _ (hsa_disj_str d le_rfl d le_rfl i (by simpa [memList_length] using hi))
    rw [hlist_s2]
    change IsSuffixArray (memList s1.mem (dc3FrameS a d) (dc3Len a.n d))
      (memList ((Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))).mem
        (dc3FrameSA a d) (dc3Len a.n d))
    rw [← hdep1, ← hinv1.2.1, ← hinv1.2.2.1, ← hinv1.2.2.2.2.1]
    exact hbase.1
  · dsimp only [dc3WsSize] at hws
    have hout_disj : addr < dc3FrameSA a d ∨ dc3FrameSA a d + dc3Len a.n d ≤ addr := by
      cases hd0 : d with
      | zero => dsimp only [dc3FrameSA, dc3Len]; exact hsa
      | succ kr =>
        have hkr_off : dc3Off a.n kr + dc3Len a.n (kr + 1) ≤ 3 * a.n :=
          dc3Off_le_poolSum (n := a.n) (d := kr + 1) (by omega)
        dsimp only [dc3FrameSA]; omega
    exact (hs2_keep addr hout_disj).trans (hinv1.2.2.2.2.2.2.2.2.2.1 addr hws)

private theorem dc3UpLoopStep_pres {a : DC3Args} {s s1 u : Memory.State} {rem : ℕ} {st : ℕ × ℕ}
    (hv : DC3Valid a s.mem)
    (hinv1 : DC3DownInv a s ((dc3FrameS a (dc3Depth a.n), dc3Len a.n (dc3Depth a.n),
      dc3FrameK a (dc3Depth a.n)), (dc3FrameSA a (dc3Depth a.n), dc3Off a.n (dc3Depth a.n),
      dc3Depth a.n)) s1)
    (hi : DC3UpInv a s s1 (rem + 1) st u) :
    u.mem (a.wsBase + 6 * a.n + 4 * rem) = dc3FrameS a rem ∧
    u.mem (a.wsBase + 6 * a.n + 4 * rem + 1) = dc3Len a.n rem ∧
    u.mem (a.wsBase + 6 * a.n + 4 * rem + 2) = dc3FrameK a rem ∧
    u.mem (a.wsBase + 6 * a.n + 4 * rem + 3) = dc3FrameSA a rem ∧
    DC3UpValid ⟨dc3FrameS a rem, dc3Len a.n rem, dc3FrameK a rem,
      dc3FrameSA a (rem + 1), dc3FrameSA a rem,
      a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 12 * a.n,
      a.wsBase + 13 * a.n, a.wsBase + 14 * a.n + 3⟩ u.mem ∧
    IsDC3Reduced (memList u.mem (dc3FrameS a rem) (dc3Len a.n rem))
      (memList u.mem (dc3FrameS a (rem + 1)) (dc3Len a.n (rem + 1))) ∧
    DC3UpInv a s s1 rem ((Memory.spec 0).clientResult u (dc3UpLoopStep (a, st)))
      ((Memory.spec 0).clientState u (dc3UpLoopStep (a, st))) ∧
    memoryCost (dc3UpLoopStep (a, st)) u ≤ 22 * dc3Len a.n rem + 3 * dc3FrameK a rem + 7 := by
  obtain ⟨hst1, hrem_le, hst2, hsa_ch, hstr_eq, hfrm_eq, hpres, hfr⟩ := hi
  obtain ⟨hsa_disj_str, hsa_disj_frm⟩ := dc3_sa_disj hv
  have hrem_lt : rem < dc3Depth a.n := by omega
  have hfb0 : u.mem (a.wsBase + 6 * a.n + 4 * rem) = dc3FrameS a rem := by
    have := hfrm_eq rem (Nat.lt_succ_self _) 0 (by omega); simp only [Nat.add_zero] at this
    rw [this]; exact (hinv1.2.2.2.2.2.2.1 rem hrem_lt).1
  have hfb1 : u.mem (a.wsBase + 6 * a.n + 4 * rem + 1) = dc3Len a.n rem := by
    rw [hfrm_eq rem (Nat.lt_succ_self _) 1 (by omega)]
    exact (hinv1.2.2.2.2.2.2.1 rem hrem_lt).2.1
  have hfb2 : u.mem (a.wsBase + 6 * a.n + 4 * rem + 2) = dc3FrameK a rem := by
    rw [hfrm_eq rem (Nat.lt_succ_self _) 2 (by omega)]
    exact (hinv1.2.2.2.2.2.2.1 rem hrem_lt).2.2.1
  have hfb3 : u.mem (a.wsBase + 6 * a.n + 4 * rem + 3) = dc3FrameSA a rem := by
    rw [hfrm_eq rem (Nat.lt_succ_self _) 3 (by omega)]
    exact (hinv1.2.2.2.2.2.2.1 rem hrem_lt).2.2.2
  let ua : DC3UpArgs := ⟨dc3FrameS a rem, dc3Len a.n rem, dc3FrameK a rem,
    dc3FrameSA a (rem + 1), dc3FrameSA a rem,
    a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 12 * a.n,
    a.wsBase + 13 * a.n, a.wsBase + 14 * a.n + 3⟩
  have hua_v : DC3UpValid ua u.mem := dc3UpArgs_valid hv hrem_lt
    (fun i hi' => by
      rw [hstr_eq rem (by omega) i hi']
      exact (hinv1.2.2.2.2.2.2.2.1 rem (by dsimp only; omega)).1 i hi')
    (fun i hi' => by
      rw [hstr_eq rem (by omega) i hi']
      exact (hinv1.2.2.2.2.2.2.2.1 rem (by dsimp only; omega)).2 i hi')
  have hR_red : IsDC3Reduced (memList u.mem (dc3FrameS a rem) (dc3Len a.n rem))
      (memList u.mem (dc3FrameS a (rem + 1)) (dc3Len a.n (rem + 1))) := by
    have heq1 : memList u.mem (dc3FrameS a rem) (dc3Len a.n rem) =
        memList s1.mem (dc3FrameS a rem) (dc3Len a.n rem) := by
      apply List.ext_getElem (by simp [memList_length])
      intro i hi' _; rw [memList_getElem, memList_getElem]
      exact hstr_eq rem (by omega) i (by simpa [memList_length] using hi')
    have heq2 : memList u.mem (dc3FrameS a (rem + 1)) (dc3Len a.n (rem + 1)) =
        memList s1.mem (dc3FrameS a (rem + 1)) (dc3Len a.n (rem + 1)) := by
      apply List.ext_getElem (by simp [memList_length])
      intro i hi' _; rw [memList_getElem, memList_getElem]
      exact hstr_eq (rem + 1) le_rfl i (by simpa [memList_length] using hi')
    rw [heq1, heq2]; exact hinv1.2.2.2.2.2.2.2.2.1 rem hrem_lt
  have hsp := dc3UpStepProg_spec (a := ua)
    (R := memList u.mem (dc3FrameS a (rem + 1)) (dc3Len a.n (rem + 1))) hua_v hR_red hsa_ch
  have hlen_le := (dc3_level_invariants a.n rem (by omega)).2.2.2
  have hK_le : dc3FrameK a rem ≤ a.K + a.n + 1 := by
    cases rem with
    | zero => dsimp only [dc3FrameK]; omega
    | succ k => dsimp only [dc3FrameK]; omega
  have hres_eq : (Memory.spec 0).clientResult u (dc3UpLoopStep (a, st)) =
    (rem, dc3FrameSA a rem) := by
    unfold dc3UpLoopStep; dsimp only
    rw [hst1, Nat.add_sub_cancel, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure, hfb3]
  have hst_eq : (Memory.spec 0).clientState u (dc3UpLoopStep (a, st)) =
      (Memory.spec 0).clientState u (dc3UpStepProg ua) := by
    unfold dc3UpLoopStep; dsimp only
    rw [hst1, Nat.add_sub_cancel, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
      hfb0, hfb1, hfb2, hfb3, hst2]
  have hs_ws := hv.s_ws; dsimp only [dc3WsSize] at hs_ws
  have hdep_le := dc3Depth_le a.n
  have hstr_next : ∀ j ≤ rem, ∀ i < dc3Len a.n j,
      ((Memory.spec 0).clientState u (dc3UpStepProg ua)).mem (dc3FrameS a j + i) =
        s1.mem (dc3FrameS a j + i) := fun j hj i hi' => by
    have hws_disj : (dc3FrameS a j + i < a.wsBase + 10 * a.n ∨
          a.wsBase + 10 * a.n + dc3Len a.n rem ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 11 * a.n ∨
          a.wsBase + 11 * a.n + dc3Len a.n rem ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 12 * a.n ∨
          a.wsBase + 12 * a.n + dc3Len a.n rem ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 13 * a.n ∨
          a.wsBase + 13 * a.n + (dc3Len a.n rem + 3) ≤ dc3FrameS a j + i) ∧
        (dc3FrameS a j + i < a.wsBase + 14 * a.n + 3 ∨
          a.wsBase + 14 * a.n + 3 + dc3FrameK a rem ≤ dc3FrameS a j + i) := by
      cases j with
      | zero =>
        dsimp only [dc3FrameS, dc3Len] at hi' ⊢
        exact ⟨by rcases hs_ws with h | h <;> omega, by rcases hs_ws with h | h <;> omega,
          by rcases hs_ws with h | h <;> omega, by rcases hs_ws with h | h <;> omega,
          by rcases hs_ws with h | h <;> omega⟩
      | succ kj =>
        have hkj_off : dc3Off a.n kj + dc3Len a.n (kj + 1) ≤ 3 * a.n :=
          dc3Off_le_poolSum (n := a.n) (d := kj + 1) (by omega)
        dsimp only [dc3FrameS]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    exact (hsp.2.1 _ (hsa_disj_str rem (by omega) j hj i hi') hws_disj.1 hws_disj.2.1
      hws_disj.2.2.1 hws_disj.2.2.2.1 hws_disj.2.2.2.2).trans (hstr_eq j (by omega) i hi')
  refine ⟨hfb0, hfb1, hfb2, hfb3, hua_v, hR_red, ?_, ?_⟩
  · rw [hres_eq, hst_eq]
    refine ⟨rfl, by omega, rfl, ?_, hstr_next, fun j hj o ho => ?_, fun addr hsa hws => ?_,
      hsp.2.2.1.trans hfr⟩
    · have hlist_eq : memList ((Memory.spec 0).clientState u (dc3UpStepProg ua)).mem
          (dc3FrameS a rem) (dc3Len a.n rem) =
            memList u.mem (dc3FrameS a rem) (dc3Len a.n rem) := by
        apply List.ext_getElem (by simp [memList_length])
        intro i hi' _; rw [memList_getElem, memList_getElem]
        exact (hstr_next rem le_rfl i (by simpa [memList_length] using hi')).trans
          (hstr_eq rem (by omega) i (by simpa [memList_length] using hi')).symm
      rw [hlist_eq]; exact hsp.1
    · exact (hsp.2.1 _ (hsa_disj_frm rem (by omega) j (by omega) o ho)
        (by dsimp only [ua]; omega) (by dsimp only [ua]; omega) (by dsimp only [ua]; omega)
        (by dsimp only [ua]; omega) (by dsimp only [ua]; omega)).trans (hfrm_eq j (by omega) o ho)
    · dsimp only [dc3WsSize] at hws
      have hout_disj : addr < dc3FrameSA a rem ∨ dc3FrameSA a rem + dc3Len a.n rem ≤ addr := by
        cases rem with
        | zero => dsimp only [dc3FrameSA, dc3Len]; exact hsa
        | succ kr =>
          have hkr_off : dc3Off a.n kr + dc3Len a.n (kr + 1) ≤ 3 * a.n :=
            dc3Off_le_poolSum (n := a.n) (d := kr + 1) (by omega)
          dsimp only [dc3FrameSA]; omega
      exact (hsp.2.1 addr hout_disj (by dsimp only [ua]; omega) (by dsimp only [ua]; omega)
        (by dsimp only [ua]; omega) (by dsimp only [ua]; omega)
        (by dsimp only [ua]; omega)).trans (hpres addr hsa hws)
  · unfold dc3UpLoopStep; dsimp only
    rw [hst1, Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
      clientState_read, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_pure, hfb0, hfb1, hfb2, hfb3, hst2]
    have hc := hsp.2.2.2; dsimp only [ua] at hc; omega

private theorem dc3DownInv_at_depth {a : DC3Args} {s s1 : Memory.State}
    {st1 : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (hinv1 : DC3DownInv a s st1 s1)
    (hdep1 : st1.2.2.2 = dc3Depth a.n) :
    DC3DownInv a s ((dc3FrameS a (dc3Depth a.n), dc3Len a.n (dc3Depth a.n),
      dc3FrameK a (dc3Depth a.n)), (dc3FrameSA a (dc3Depth a.n), dc3Off a.n (dc3Depth a.n),
      dc3Depth a.n)) s1 := by
  have hst_eq : st1 = ((dc3FrameS a (dc3Depth a.n), dc3Len a.n (dc3Depth a.n),
      dc3FrameK a (dc3Depth a.n)), (dc3FrameSA a (dc3Depth a.n), dc3Off a.n (dc3Depth a.n),
      dc3Depth a.n)) := by
    rcases st1 with ⟨⟨sB, nB, kB⟩, ⟨saB, oB, dB⟩⟩
    dsimp only at hdep1
    have h1 := hinv1.2.1; have h2 := hinv1.2.2.1; have h3 := hinv1.2.2.2.1
    have h4 := hinv1.2.2.2.2.1; have h5 := hinv1.2.2.2.2.2.1
    dsimp only at h1 h2 h3 h4 h5
    subst hdep1; subst h1; subst h2; subst h3; subst h4; subst h5; rfl
  rwa [← hst_eq]

/-- Full functional specification of `dc3Prog`: computes `IsSuffixArray S SA` at `a.saBase[0..a.n)`,
preserving all memory outside `saBase` and `wsBase`, in at most `300 * a.n + 12 * a.K + 17` memory
operations. -/
theorem dc3Prog_spec {a : DC3Args} {s : Memory.State} (hv : DC3Valid a s.mem) :
    let prog := dc3Prog a
    let s' := (Memory.spec 0).clientState s prog
    IsSuffixArray (memList s.mem a.sBase a.n) (memList s'.mem a.saBase a.n) ∧
    (∀ addr, (addr < a.saBase ∨ a.saBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + dc3WsSize a.n a.K ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 300 * a.n + 12 * a.K + 17 := by
  let g := fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1
  obtain ⟨hinv1, hstop1, hdep1, hcost1⟩ := dc3Phase1_spec hv
  obtain ⟨hup_init, hcost2⟩ := dc3UpInv_init hv
  set st1 := (Memory.spec 0).clientResult s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))
  set s1 := (Memory.spec 0).clientState s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))
  set s2 := (Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))
  set d := dc3Depth a.n
  have hinv1_d := dc3DownInv_at_depth hinv1 hdep1
  have hinv3 := iterate_invariant_of dc3UpLoopStep a (DC3UpInv a s s1)
    (fun rem st u hi => (dc3UpLoopStep_pres hv hinv1_d hi).2.2.2.2.2.2.1)
    (n := d) (a := (st1.2.2.2, st1.2.1)) (s := s2) hup_init
  have hcost3_aux : ∀ rem (st : ℕ × ℕ) (u : Memory.State), DC3UpInv a s s1 rem st u →
      memoryCost (iterate dc3UpLoopStep a rem st) u ≤
        28 * dc3LenSum a.n rem + (if rem = 0 then 0 else 3 * a.K + 7) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate, memoryCost_pure]
    | succ rem ih =>
      intro st u hi
      have hst := dc3UpLoopStep_pres hv hinv1_d hi
      have hih := ih _ _ hst.2.2.2.2.2.2.1
      have hmc := hst.2.2.2.2.2.2.2
      have h4 : 4 ≤ dc3Len a.n rem :=
        (dc3_level_invariants a.n d le_rfl).2.2.1 rem (by have := hi.2.1; omega)
      rw [show iterate dc3UpLoopStep a (rem + 1) st =
        (dc3UpLoopStep (a, st)).bind (iterate dc3UpLoopStep a rem) from rfl, memoryCost_bind]
      cases rem with
      | zero =>
        simp only [dc3LenSum, dc3FrameK, dc3Len, Nat.zero_add, Nat.succ_ne_zero,
          ↓reduceIte] at hmc hih ⊢
        omega
      | succ k =>
        simp only [dc3LenSum, dc3FrameK, Nat.succ_ne_zero, ↓reduceIte] at hmc hih ⊢; omega
  have hcost3 : memoryCost (iterate dc3UpLoopStep a d (st1.2.2.2, st1.2.1)) s2 ≤
      112 * a.n + 3 * a.K + 7 := by
    have h1 := hcost3_aux d (st1.2.2.2, st1.2.1) s2 hup_init
    have h2 := dc3LenSum_le (n := a.n) (d := d) le_rfl
    split_ifs at h1 <;> omega
  have hs'_eq : (Memory.spec 0).clientState s (dc3Prog a) =
      (Memory.spec 0).clientState s2 (iterate dc3UpLoopStep a d (st1.2.2.2, st1.2.1)) := by
    unfold dc3Prog; dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    change (Memory.spec 0).clientState s2 (iterate dc3UpLoopStep a st1.2.2.2 (st1.2.2.2, st1.2.1)) =
      _
    rw [hdep1]
  dsimp only
  refine ⟨?_, fun addr hsa hws => ?_, ?_, ?_⟩
  · rw [hs'_eq]
    have hlist_final : memList ((Memory.spec 0).clientState s2
        (iterate dc3UpLoopStep a d (st1.2.2.2, st1.2.1))).mem a.sBase a.n =
        memList s.mem a.sBase a.n := by
      apply List.ext_getElem (by simp [memList_length])
      intro i hi _; rw [memList_getElem, memList_getElem]
      have h1 := hinv3.2.2.2.2.1 0 le_rfl i (by simpa [memList_length, dc3Len] using hi)
      have hs_ws := hv.s_ws; dsimp only [dc3WsSize] at hs_ws
      have h2 := hinv1.2.2.2.2.2.2.2.2.2.1 (a.sBase + i) (by
        have hi' : i < a.n := by simpa [memList_length] using hi
        dsimp only [dc3WsSize]
        rcases hs_ws with h | h <;> omega)
      exact h1.trans h2
    rw [← hlist_final]; exact hinv3.2.2.2.1
  · rw [hs'_eq]; exact hinv3.2.2.2.2.2.2.1 addr hsa hws
  · rw [hs'_eq]; exact hinv3.2.2.2.2.2.2.2
  · unfold dc3Prog
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change memoryCost (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a)) s +
      (memoryCost (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1)) s1 +
        (memoryCost (iterate dc3UpLoopStep a st1.2.2.2 (st1.2.2.2, st1.2.1)) s2 + 0)) ≤ _
    rw [hdep1] at hcost3 ⊢
    dsimp only [g] at *; omega

/-! ## Word-RAM realization and admissibility of `dc3Prog` -/

/-- Exact Word-RAM realization of `dc3Prog` with linear local control work (`9 * a.n`). -/
theorem dc3Prog_realizes :
    Realizes .exact dc3Prog (WordEncoding.encode (α := DC3Args))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        DC3Valid a s.mem ∧
        Fits w (a.sBase + a.n + 2) ∧ Fits w (a.saBase + a.n) ∧
        Fits w (a.wsBase + dc3WsSize a.n a.K))
      (fun a _ => 9 * a.n) := by
  unfold dc3Prog
  realize [dc3DownLoopStep_realizes, dc3BaseProg_realizes, dc3UpLoopStep_realizes]
  all_goals
    obtain ⟨hv, hfs, hfsa, hws⟩ := h
    have hws_raw := hws; dsimp only [dc3WsSize] at hws_raw
    let g := fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1
  · exact hws_raw.of_le (by omega)
  · -- `whileSafe` for down loop
    intro _
    refine whileSafe_of_measure_pure (guard := g) (body := dc3DownLoopStep) _ w d
      (I := DC3DownInv d s) (rank := fun st _ => dc3Depth d.n - st.2.2.2)
      (fun st _ hi hr => by
        have hd_eq : st.2.2.2 = dc3Depth d.n := by have := hi.1; omega
        have hle3 := dc3Len_depth_le_three d.n; dsimp only [g]; rw [hi.2.2.1, hd_eq]; omega)
      (fun st u hi hg => by
        obtain ⟨hnext, _⟩ := dc3DownLoopStep_pres hv hi hg
        have hlt_d : st.2.2.2 < dc3Depth d.n := by
          by_contra hge
          have hdeq : st.2.2.2 = dc3Depth d.n := by have := hi.1; omega
          have hle3 := dc3Len_depth_le_three d.n; dsimp only [g] at hg; rw [hi.2.2.1, hdeq] at hg
          omega
        have hstep_d : ((Memory.spec 0).clientResult u (dc3DownLoopStep (d, st))).2.2.2 =
            st.2.2.2 + 1 := by
          unfold dc3DownLoopStep; dsimp only
          rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind, clientResult_pure]
        have hlen_le := (dc3_level_invariants d.n st.2.2.2 hi.1).2.2.2
        have hdep_le := dc3Depth_le d.n
        have hoff_next : dc3Off d.n st.2.2.2 + dc3M (dc3Len d.n st.2.2.2) ≤ 3 * d.n :=
          dc3Off_le_poolSum (n := d.n) (d := st.2.2.2 + 1) (by omega)
        have hdv : DC3DownValid ⟨st.1.1, st.1.2.1, st.1.2.2, d.wsBase + st.2.2.1,
            d.wsBase + 10 * d.n, d.wsBase + 11 * d.n, d.wsBase + 14 * d.n + 3⟩ u.mem := by
          rw [hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.2.1]
          exact dc3DownArgs_valid hv hlt_d (hi.2.2.2.2.2.2.2.1 _ le_rfl).1
            (hi.2.2.2.2.2.2.2.1 _ le_rfl).2
        have hK_case : st.1.2.2 ≤ d.K ∨ st.1.2.2 ≤ d.n + 1 := by
          rw [hi.2.2.2.1]; cases hd0 : st.2.2.2 with
          | zero => left; exact le_rfl
          | succ k => right; dsimp only [dc3FrameK]; rw [hd0] at hlen_le; omega
        have hs_frm : st.1.1 + st.1.2.1 ≤ d.wsBase + 6 * d.n ∨ d.wsBase + 10 * d.n ≤ st.1.1 := by
          rw [hi.2.1, hi.2.2.1]; cases hd0 : st.2.2.2 with
          | zero =>
            have hs_ws := hv.s_ws; dsimp only [dc3WsSize] at hs_ws
            dsimp only [dc3FrameS, dc3Len]; rcases hs_ws with h | h <;> omega
          | succ k =>
            have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
              dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
            dsimp only [dc3FrameS]; omega
        have hfs_cur : Fits w (st.1.1 + st.1.2.1 + 2) := by
          rw [hi.2.1, hi.2.2.1]; cases hd0 : st.2.2.2 with
          | zero => exact hfs
          | succ k =>
            have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
              dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
            exact hws_raw.of_le (by dsimp only [dc3FrameS]; omega)
        refine ⟨⟨hg, by rw [hi.2.2.1]; exact hlen_le, by dsimp only; omega,
          by rw [hi.2.2.2.2.2.1, hi.2.2.1]; exact hoff_next, hK_case, hdv, hs_frm, hfs_cur, hws⟩,
          hnext, by rw [hstep_d]; omega⟩)
      (fuel := d.n) (a := dc3DownInit d) (dc3DownInv_init hv)
      (by dsimp only [dc3DownInit]; exact dc3Depth_le d.n)
  all_goals
    obtain ⟨hinv1, hstop1, hdep1, _⟩ := dc3Phase1_spec hv
    obtain ⟨hup_init, _⟩ := dc3UpInv_init hv
    set st1 := (Memory.spec 0).clientResult s (boundedWhile g dc3DownLoopStep d d.n (dc3DownInit d))
    set s1 := (Memory.spec 0).clientState s (boundedWhile g dc3DownLoopStep d d.n (dc3DownInit d))
    set s2 := (Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))
    set depth := dc3Depth d.n
    have hinv1_d := dc3DownInv_at_depth hinv1 hdep1
    have hfs1 : Fits w (st1.1.1 + st1.1.2.1) := by
      rw [hinv1.2.1, hinv1.2.2.1, hdep1]; cases hd0 : depth with
      | zero => exact hfs.of_le (by dsimp only [dc3FrameS, dc3Len]; omega)
      | succ k =>
        have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
          dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
        exact hws_raw.of_le (by dsimp only [dc3FrameS]; omega)
    have hfsa1 : Fits w (st1.2.1 + st1.1.2.1) := by
      rw [hinv1.2.2.2.2.1, hinv1.2.2.1, hdep1]; cases hd0 : depth with
      | zero => exact hfsa
      | succ k =>
        have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
          dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
        exact hws_raw.of_le (by dsimp only [dc3FrameSA]; omega)
    try first
      | (change st1.1.2.1 ≤ 3; omega)
      | exact hfs1 | exact hfsa1 | omega
  · -- `iterationSafe` for `iterate dc3UpLoopStep`
    change iterationSafe _ _ w _ st1.2.2.2 (st1.2.2.2, st1.2.1) s2
    rw [hdep1]
    refine iterationSafe_of_stepInv _ _ w _ (DC3UpInv d s s1) (fun rem st u hi => ?_)
      (by rwa [hdep1] at hup_init)
    obtain ⟨hfb0, hfb1, hfb2, hfb3, hua_v, hR_red, hnext, _⟩ := dc3UpLoopStep_pres hv hinv1_d hi
    have hrem_le := hi.2.1
    have hlen_le := (dc3_level_invariants d.n rem (by omega)).2.2.2
    have hdep_le := dc3Depth_le d.n
    have hoff_next : dc3Off d.n rem + dc3M (dc3Len d.n rem) ≤ 3 * d.n :=
      dc3Off_le_poolSum (n := d.n) (d := rem + 1) (by omega)
    dsimp only
    rw [hi.1, Nat.add_sub_cancel, hfb0, hfb1, hfb2, hfb3, hi.2.2.1]
    refine ⟨⟨by omega, by omega, hlen_le, ?_, hua_v, ⟨_, hR_red, hi.2.2.2.1⟩, ?_, ?_, ?_, hws⟩,
      hnext⟩
    · cases rem with
      | zero => left; exact le_rfl
      | succ k => right; dsimp only [dc3FrameK]; omega
    · cases rem with
      | zero => exact hfs.of_le (by dsimp only [dc3FrameS, dc3Len]; omega)
      | succ k =>
        have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
          dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
        exact hws_raw.of_le (by dsimp only [dc3FrameS]; omega)
    · exact hws_raw.of_le (by dsimp only [dc3FrameSA]; omega)
    · cases rem with
      | zero => exact hfsa
      | succ k =>
        have hk_off : dc3Off d.n k + dc3Len d.n (k + 1) ≤ 3 * d.n :=
          dc3Off_le_poolSum (n := d.n) (d := k + 1) (by omega)
        exact hws_raw.of_le (by dsimp only [dc3FrameSA]; omega)
  · -- Local work bound `iterationWork ≤ 9 * d.n`
    have hwork_aux : ∀ rem (st : ℕ × ℕ) (u : Memory.State), DC3UpInv d s s1 rem st u →
        iterationWork dc3UpLoopStep
          (fun p t => 2 * t.mem (d.wsBase + 6 * d.n + 4 * (p.2.1 - 1) + 1)) d rem st u =
          2 * dc3LenSum d.n rem + rem := by
      intro rem; induction rem with
      | zero => intro _ _ _; rfl
      | succ rem ih =>
        intro st u hi
        have hst := dc3UpLoopStep_pres hv hinv1_d hi
        simp only [iterationWork, hi.1, Nat.add_sub_cancel, hst.2.1,
          ih _ _ hst.2.2.2.2.2.2.1, dc3LenSum]
        omega
    have hwk := hwork_aux depth (st1.2.2.2, st1.2.1) s2 hup_init
    have hls := dc3LenSum_le (n := d.n) (d := depth) le_rfl
    have hdl := dc3Depth_le d.n
    change iterationWork dc3UpLoopStep
      (fun p t => 2 * t.mem (d.wsBase + 6 * d.n + 4 * (p.2.1 - 1) + 1))
      d st1.2.2.2 (st1.2.2.2, st1.2.1) s2 ≤ 9 * d.n
    rw [hdep1] at hwk ⊢
    omega

/-- Admissibility of `dc3Prog`. -/
theorem validHistory_dc3Prog {w : ℕ} {a : DC3Args} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : DC3Valid a s.mem)
    (hs : a.sBase + a.n ≤ s.frontier) (hsa : a.saBase + a.n ≤ s.frontier)
    (hws : a.wsBase + dc3WsSize a.n a.K ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dc3Prog a)) := by
  have hws_raw := hws; dsimp only [dc3WsSize] at hws_raw
  let g := fun (_ : DC3Args) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => 4 ≤ st.1.2.1
  unfold dc3Prog
  -- Phase 1 admissibility
  have haux_down : ∀ fuel st u, Memory.WellFormed w u → DC3DownInv a s st u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (boundedWhile g dc3DownLoopStep a fuel st)) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro st u hwf_u hi
      rw [show boundedWhile g dc3DownLoopStep a (fuel + 1) st =
        if g a st then (dc3DownLoopStep (a, st)).bind (boundedWhile g dc3DownLoopStep a fuel)
        else pure st from rfl]
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure _ _ _)
      have hd_lt : st.2.2.2 < dc3Depth a.n := by
        by_contra hge
        have hdeq : st.2.2.2 = dc3Depth a.n := by have := hi.1; omega
        have hle3 := dc3Len_depth_le_three a.n
        dsimp only [g] at hg; rw [hi.2.2.1, hdeq] at hg; omega
      have hlen_le := (dc3_level_invariants a.n st.2.2.2 hi.1).2.2.2
      have hdep_le := dc3Depth_le a.n
      have hoff_next : dc3Off a.n st.2.2.2 + dc3M (dc3Len a.n st.2.2.2) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := st.2.2.2 + 1) (by omega)
      have hf_u : u.frontier = s.frontier := hi.2.2.2.2.2.2.2.2.2.2
      have hS_fr : st.1.1 + st.1.2.1 ≤ u.frontier := by
        rw [hf_u, hi.2.1, hi.2.2.1]; cases hd0 : st.2.2.2 with
        | zero => exact hs
        | succ k =>
          have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
            dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
          dsimp only [dc3FrameS]; omega
      have hSa_fr : st.2.1 + st.1.2.1 ≤ u.frontier := by
        rw [hf_u, hi.2.2.2.2.1, hi.2.2.1]; cases hd0 : st.2.2.2 with
        | zero => exact hsa
        | succ k =>
          have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
            dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
          dsimp only [dc3FrameSA]; omega
      have hK_le : st.1.2.2 ≤ a.K + a.n + 1 := by
        rw [hi.2.2.2.1]; cases hd0 : st.2.2.2 with
        | zero => dsimp only [dc3FrameK]; omega
        | succ k => dsimp only [dc3FrameK]; rw [hd0] at hlen_le; omega
      have hstep_v : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (dc3DownLoopStep (a, st))) := by
        unfold dc3DownLoopStep; dsimp only
        set fb := a.wsBase + 6 * a.n + 4 * st.2.2.2
        have hw0 := validHistory_write (w := w) (s := u) (a := fb) (v := st.1.1)
          (by omega) (hwf.frontier_fits.of_le (by omega))
        refine validHistory_bind_step hw0 ?_
        have hwf0 := wellFormed_clientState hwf_u hw0
        rw [clientState_write] at hwf0 ⊢
        have hw1 := validHistory_write (w := w) (s := ⟨Function.update u.mem fb st.1.1, u.frontier⟩)
          (a := fb + 1) (v := st.1.2.1) (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
        refine validHistory_bind_step hw1 ?_
        have hwf1 := wellFormed_clientState hwf0 hw1
        rw [clientState_write] at hwf1 ⊢
        have hw2 := validHistory_write (w := w)
          (s := ⟨Function.update (Function.update u.mem fb st.1.1) (fb + 1) st.1.2.1, u.frontier⟩)
          (a := fb + 2) (v := st.1.2.2) (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
        refine validHistory_bind_step hw2 ?_
        have hwf2 := wellFormed_clientState hwf1 hw2
        rw [clientState_write] at hwf2 ⊢
        have hw3 := validHistory_write (w := w)
          (s := ⟨Function.update (Function.update (Function.update u.mem fb st.1.1)
            (fb + 1) st.1.2.1) (fb + 2) st.1.2.2, u.frontier⟩)
          (a := fb + 3) (v := st.2.1) (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
        refine validHistory_bind_step hw3 ?_
        have hwf3 := wellFormed_clientState hwf2 hw3
        rw [clientState_write] at hwf3 ⊢
        set u1 : Memory.State := ⟨Function.update (Function.update (Function.update
          (Function.update u.mem fb st.1.1) (fb + 1) st.1.2.1) (fb + 2) st.1.2.2)
          (fb + 3) st.2.1, u.frontier⟩
        have hs_ws := hv.s_ws; dsimp only [dc3WsSize] at hs_ws
        have hu1_str : ∀ i < st.1.2.1, u1.mem (st.1.1 + i) = u.mem (st.1.1 + i) := fun i hi' => by
          have hdisj : st.1.1 + i < fb ∨ fb + 4 ≤ st.1.1 + i := by
            rw [hi.2.1]; cases hd0 : st.2.2.2 with
            | zero =>
              rw [hi.2.2.1, hd0] at hi'; dsimp only [dc3FrameS, dc3Len] at hi' ⊢
              rcases hs_ws with h | h <;> omega
            | succ k =>
              rw [hi.2.2.1, hd0] at hi'
              have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
                dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
              dsimp only [dc3FrameS]; omega
          dsimp only [u1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hda_v : DC3DownValid ⟨st.1.1, st.1.2.1, st.1.2.2, a.wsBase + st.2.2.1,
            a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩ u1.mem := by
          have hdv0 : DC3DownValid ⟨dc3FrameS a st.2.2.2, dc3Len a.n st.2.2.2,
              dc3FrameK a st.2.2.2, a.wsBase + dc3Off a.n st.2.2.2,
              a.wsBase + 10 * a.n, a.wsBase + 11 * a.n, a.wsBase + 14 * a.n + 3⟩ u1.mem :=
            dc3DownArgs_valid hv hd_lt
              (fun i hi' => by
                have := hu1_str i (by rw [hi.2.2.1]; exact hi')
                rw [hi.2.1] at this; rw [this]; exact (hi.2.2.2.2.2.2.2.1 _ le_rfl).1 i hi')
              (fun i hi' => by
                have := hu1_str i (by rw [hi.2.2.1]; exact hi')
                rw [hi.2.1] at this; rw [this]; exact (hi.2.2.2.2.2.2.2.1 _ le_rfl).2 i hi')
          rwa [hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.2.1]
        have hm_le : dc3M st.1.2.1 ≤ a.n := by
          have := (dc3M_decay hg).2; rw [hi.2.2.1] at this ⊢; omega
        refine validHistory_bind_step
          (validHistory_dc3DownStepProg hwf3 hda_v (by dsimp only [u1]; exact hS_fr)
            (by dsimp only [u1]; rw [hi.2.2.2.2.2.1, hi.2.2.1]; omega)
            (by dsimp only [u1]; omega) (by dsimp only [u1]; omega) (by dsimp only [u1]; omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_v ?_
      exact ih _ _ (wellFormed_clientState hwf_u hstep_v) (dc3DownLoopStep_pres hv hi hg).1
  have hv_down := haux_down a.n (dc3DownInit a) s hwf (dc3DownInv_init hv)
  refine validHistory_bind_step hv_down ?_
  obtain ⟨hinv1, hstop1, hdep1, _⟩ := dc3Phase1_spec hv
  obtain ⟨hup_init, _⟩ := dc3UpInv_init hv
  set st1 := (Memory.spec 0).clientResult s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))
  set s1 := (Memory.spec 0).clientState s (boundedWhile g dc3DownLoopStep a a.n (dc3DownInit a))
  have hwf1 := wellFormed_clientState hwf hv_down
  set d := dc3Depth a.n
  have hfr1 : s1.frontier = s.frontier := hinv1.2.2.2.2.2.2.2.2.2.2
  have hbase_s_fr : st1.1.1 + st1.1.2.1 ≤ s1.frontier := by
    rw [hfr1, hinv1.2.1, hinv1.2.2.1, hdep1]; cases hd0 : d with
    | zero => exact hs
    | succ k =>
      have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
      dsimp only [dc3FrameS]; omega
  have hbase_sa_fr : st1.2.1 + st1.1.2.1 ≤ s1.frontier := by
    rw [hfr1, hinv1.2.2.2.2.1, hinv1.2.2.1, hdep1]; cases hd0 : d with
    | zero => exact hsa
    | succ k =>
      have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
      dsimp only [dc3FrameSA]; omega
  -- Phase 2 admissibility
  have hv_base := validHistory_dc3BaseProg hwf1 (by omega) hbase_s_fr hbase_sa_fr
  refine validHistory_bind_step hv_base ?_
  set s2 := (Memory.spec 0).clientState s1 (dc3BaseProg (st1.1.1, st1.1.2.1, st1.2.1))
  have hwf2 := wellFormed_clientState hwf1 hv_base
  have hinv1_d := dc3DownInv_at_depth hinv1 hdep1
  -- Phase 3 admissibility
  have haux_up : ∀ rem st u, Memory.WellFormed w u → DC3UpInv a s s1 rem st u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate dc3UpLoopStep a rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st u hwf_u hi
      obtain ⟨hfb0, hfb1, hfb2, hfb3, hua_v, hR_red, hnext, _⟩ := dc3UpLoopStep_pres hv hinv1_d hi
      have hrem_lt : rem < dc3Depth a.n := by have := hi.2.1; omega
      have hlen_le := (dc3_level_invariants a.n rem (by omega)).2.2.2
      have hdep_le := dc3Depth_le a.n
      have hoff_next : dc3Off a.n rem + dc3M (dc3Len a.n rem) ≤ 3 * a.n :=
        dc3Off_le_poolSum (n := a.n) (d := rem + 1) (by omega)
      have hfru : u.frontier = s.frontier := hi.2.2.2.2.2.2.2
      have hK_le : dc3FrameK a rem ≤ a.K + a.n + 1 := by
        cases rem with
        | zero => dsimp only [dc3FrameK]; omega
        | succ k => dsimp only [dc3FrameK]; omega
      have hpS_fr : dc3FrameS a rem + dc3Len a.n rem ≤ u.frontier := by
        rw [hfru]; cases rem with
        | zero => exact hs
        | succ k =>
          have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
            dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
          dsimp only [dc3FrameS]; omega
      have hpSa_fr : dc3FrameSA a rem + dc3Len a.n rem ≤ u.frontier := by
        rw [hfru]; cases rem with
        | zero => exact hsa
        | succ k =>
          have hk_off : dc3Off a.n k + dc3Len a.n (k + 1) ≤ 3 * a.n :=
            dc3Off_le_poolSum (n := a.n) (d := k + 1) (by omega)
          dsimp only [dc3FrameSA]; omega
      have hstep_v : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (dc3UpLoopStep (a, st))) := by
        unfold dc3UpLoopStep; dsimp only
        rw [hi.1, Nat.add_sub_cancel]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)))
        rw [hfb0, hfb1, hfb2, hfb3, hi.2.2.1]
        exact validHistory_bind_step
          (validHistory_dc3UpStepProg hwf_u hua_v hR_red hi.2.2.2.1 hpS_fr
            (by dsimp only [dc3FrameSA]; omega) hpSa_fr
            (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_v ?_
      exact ih _ _ (wellFormed_clientState hwf_u hstep_v) hnext
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  change (Memory.spec w).ValidHistory s2
    ((Memory.spec w).clientHistory s2 (iterate dc3UpLoopStep a st1.2.2.2 (st1.2.2.2, st1.2.1)))
  rw [hdep1]
  exact haux_up d (d, st1.2.1) s2 hwf2 (by rwa [hdep1] at hup_init)

end Papers.arxiv_1810_02099
