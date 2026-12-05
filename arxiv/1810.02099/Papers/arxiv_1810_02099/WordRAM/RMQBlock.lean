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

public import Papers.arxiv_1810_02099.WordRAM.RMQ

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith


/-!
# RMQ Block Ballot Signatures and Helpers

Pure helper lemmas, power-of-2 doubling (`rmqPow2Prog`), and the monotone-stack block ballot
signature program (`rmqBlockSigProg`) for the Fischer–Heun (2006) RMQ builder.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write


/-! ## Pure helper lemmas for RMQ construction -/

/-- Leftmost minimum predicate for a `WithTop ℕ`-valued block function `v` on `[i, j]`. -/
@[expose] def IsBlockArgmin (v : ℕ → WithTop ℕ) (i j m : ℕ) : Prop :=
  i ≤ m ∧ m ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v m ≤ v t) ∧ (∀ t, i ≤ t → t < m → v m < v t)

/-- Every nonempty interval `[i, j]` has a leftmost minimum of `v : ℕ → WithTop ℕ`. -/
theorem exists_isBlockArgmin (v : ℕ → WithTop ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∃ m, IsBlockArgmin v i j m := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨0, le_rfl, le_rfl,
      (fun t h1 h2 => by obtain rfl : t = 0 := (by omega); exact le_rfl),
      (fun t _ h2 => by omega)⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨j + 1, le_rfl, le_rfl,
        (fun t h1 h2 => by obtain rfl : t = j + 1 := (by omega); exact le_rfl),
        (fun t h1 h2 => by omega)⟩
    · obtain ⟨m, hm1, hm2, hmin, hstr⟩ := ih (by omega)
      by_cases hcmp : v (j + 1) < v m
      · refine ⟨j + 1, by omega, le_rfl, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
        · rcases eq_or_lt_of_le h2 with rfl | ht
          · exact le_rfl
          · exact le_trans (le_of_lt hcmp) (hmin t h1 (by omega))
        · exact lt_of_lt_of_le hcmp (hmin t h1 (by omega))
      · refine ⟨m, hm1, by omega, fun t h1 h2 => ?_, hstr⟩
        rcases eq_or_lt_of_le h2 with rfl | ht
        · exact le_of_not_gt hcmp
        · exact hmin t h1 (by omega)

/-- Transfer `IsBlockArgmin` between two blocks with equal `2 * b`-bit ballot signatures. -/
theorem isBlockArgmin_of_ballotSig_eq {v₁ v₂ : ℕ → WithTop ℕ} {b i j m : ℕ}
    (hsig : bitsToNat (ballotBits v₁ b) = bitsToNat (ballotBits v₂ b))
    (hij : i ≤ j) (hjb : j < b) (hm₁ : IsBlockArgmin v₁ i j m) :
    IsBlockArgmin v₂ i j m := by
  obtain ⟨m₂, hm₂⟩ := exists_isBlockArgmin v₂ hij
  have heq : m = m₂ := ballotSig_eq_implies_argmin_eq hsig hij hjb hm₁ hm₂
  rwa [heq]

/-- Extending `IsBlockArgmin` by one right endpoint `j + 1`. -/
theorem isBlockArgmin_extend {f : ℕ → ℕ} {n b blk i j best : ℕ}
    (hbest : IsBlockArgmin (blockVal f n b blk) i j best) :
    let v := blockVal f n b blk
    let best' := if blk * b + (j + 1) < n ∧ f (blk * b + (j + 1)) < f (blk * b + best)
      then j + 1 else best
    IsBlockArgmin v i (j + 1) best' := by
  intro v best'
  obtain ⟨h1, h2, hmin, hstr⟩ := hbest
  have hcmp_iff : (v (j + 1) < v best) ↔
      (blk * b + (j + 1) < n ∧ f (blk * b + (j + 1)) < f (blk * b + best)) := by
    dsimp only [v]
    by_cases hj : blk * b + (j + 1) < n
    · have hb_lt : blk * b + best < n := by omega
      rw [blockVal_of_lt hj, blockVal_of_lt hb_lt]
      simp only [hj, true_and]
      exact WithTop.coe_lt_coe
    · rw [blockVal_of_ge (not_lt.mp hj)]
      simp only [hj, not_lt_of_ge le_top, false_and]
  by_cases hcond : blk * b + (j + 1) < n ∧ f (blk * b + (j + 1)) < f (blk * b + best)
  · have hlt : v (j + 1) < v best := hcmp_iff.mpr hcond
    have hb'_eq : best' = j + 1 := ite_eq_left hcond
    rw [hb'_eq]
    refine ⟨by omega, le_rfl, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
    · rcases eq_or_lt_of_le ht2 with rfl | ht
      · exact le_rfl
      · exact le_trans (le_of_lt hlt) (hmin t ht1 (by omega))
    · exact lt_of_lt_of_le hlt (hmin t ht1 (by omega))
  · have hle : v best ≤ v (j + 1) := le_of_not_gt (hcmp_iff.not.mpr hcond)
    have hb'_eq : best' = best := ite_eq_right hcond
    rw [hb'_eq]
    refine ⟨h1, by omega, fun t ht1 ht2 => ?_, hstr⟩
    rcases eq_or_lt_of_le ht2 with rfl | ht
    · exact hle
    · exact hmin t ht1 (by omega)

/-- Space bound: all RMQ arrays plus stack scratch fit in `30 * n + 12` words. -/
theorem rmqBuild_space_bound {n : ℕ} (hn : 1 ≤ n) :
    let b := rmqBlockSize n
    let M := rmqNumBlocks n
    let K := rmqLevels n
    let S := rmqNumSigs n
    M + S + S * (b * b) + K * M + (M + 1) + K + b ≤ 30 * n + 12 := by
  dsimp only
  have hb := rmqBlockSize_pos n
  have hbn := rmqBlockSize_le hn
  have ⟨hM1, hMn, _, _, _⟩ := rmqNumBlocks_bounds hn
  have hKM := rmqLevels_mul_numBlocks_le hn
  have hSsq := rmqNumSigs_mul_sq_le hn
  have hS_le : rmqNumSigs n ≤ rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hb)
  have hK_le : rmqLevels n ≤ rmqNumBlocks n := rmqLevels_le_numBlocks hn
  omega

/-- Memory representation invariant of a monotone stack `stk` stored bottom-up in
`stkBase[0..sp)` (`stk[0]` is top of stack at `stkBase + (sp - 1)`). -/
private def StackMem (mem : ℕ → ℕ) (stkBase sp : ℕ) (stk : List ℕ) : Prop :=
  sp = stk.length ∧ ∀ r (hr : r < stk.length), mem (stkBase + (stk.length - 1 - r)) = stk[r]

private theorem stackMem_top {mem : ℕ → ℕ} {stkBase sp p : ℕ} {rest : List ℕ}
    (h : StackMem mem stkBase sp (p :: rest)) :
    0 < sp ∧ mem (stkBase + (sp - 1)) = p ∧ StackMem mem stkBase (sp - 1) rest := by
  obtain ⟨hsp, hmem⟩ := h
  have hsp' : sp = rest.length + 1 := by simpa using hsp
  refine ⟨by omega, ?_, by omega, fun r hr => ?_⟩
  · have h0 := hmem 0 (Nat.succ_pos _)
    simpa [hsp'] using h0
  · have hr' := hmem (r + 1) (Nat.succ_lt_succ hr)
    have hidx : (p :: rest).length - 1 - (r + 1) = rest.length - 1 - r := by
      simp only [List.length_cons]; omega
    simpa only [hidx, List.getElem_cons_succ] using hr'

private theorem stackMem_push {mem : ℕ → ℕ} {stkBase sp d : ℕ} {stk : List ℕ}
    (h : StackMem mem stkBase sp stk) :
    StackMem (Function.update mem (stkBase + sp) d) stkBase (sp + 1) (d :: stk) := by
  obtain ⟨hsp, hmem⟩ := h
  refine ⟨by simp [hsp], fun r hr => ?_⟩
  cases r with
  | zero =>
    have hidx : (d :: stk).length - 1 - 0 = sp := by simp [hsp]
    simp only [hidx, Function.update_self, List.getElem_cons_zero]
  | succ r' =>
    have hr' : r' < stk.length := Nat.lt_of_succ_lt_succ hr
    have hidx : (d :: stk).length - 1 - (r' + 1) = stk.length - 1 - r' := by
      simp only [List.length_cons]; omega
    rw [hidx, Function.update_of_ne (by omega)]
    exact hmem r' hr'

private theorem stackMem_congr {mem₁ mem₂ : ℕ → ℕ} {stkBase sp : ℕ} {stk : List ℕ}
    (h : StackMem mem₁ stkBase sp stk)
    (heq : ∀ k < sp, mem₂ (stkBase + k) = mem₁ (stkBase + k)) :
    StackMem mem₂ stkBase sp stk :=
  ⟨h.1, fun r hr => (heq _ (by have := h.1; omega)).trans (h.2 r hr)⟩

/-! ## Phase 1: Power-of-2 helper, `floorLog`, and `pow2` table builders -/

/-- One doubling step (starts with a read so `iterationWork = 0`). -/
private def rmqDoubleStep (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read d.1
  pure (d.2 + d.2)

private theorem rmqDoubleStep_realizes :
    Realizes .exact rmqDoubleStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w d.1 ∧ Fits w (2 * d.2)) (fun _ _ => 0) := by
  unfold rmqDoubleStep; realize
  exact h.2.of_le (by omega)

/-- Computes `2 ^ k` by `k` doubling iterations using read-only anchor `anchor`. -/
def rmqPow2Prog (d : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate rmqDoubleStep d.1 d.2 1

/-- Specification of `rmqPow2Prog`. -/
theorem rmqPow2Prog_spec (anchor k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rmqPow2Prog (anchor, k)) = 2 ^ k ∧
    (Memory.spec 0).clientState s (rmqPow2Prog (anchor, k)) = s ∧
    memoryCost (rmqPow2Prog (anchor, k)) s ≤ k := by
  unfold rmqPow2Prog
  have hinv := iterate_invariant_of rmqDoubleStep anchor
    (fun rem acc t => rem ≤ k ∧ acc = 2 ^ (k - rem) ∧ t = s)
    (fun rem acc t ⟨hrem, hacc, ht⟩ => by
      subst ht; unfold rmqDoubleStep
      rw [clientResult_bind_read, clientResult_pure, clientState_bind_read, clientState_pure]
      refine ⟨by omega, ?_, rfl⟩
      rw [hacc, show k - rem = k - (rem + 1) + 1 by omega, Nat.pow_succ]; omega)
    (n := k) (a := 1) (s := s) ⟨le_rfl, by simp, rfl⟩
  have hcost : memoryCost (iterate rmqDoubleStep anchor k 1) s ≤ k :=
    (memoryCost_iterate_le_of rmqDoubleStep 1 anchor (fun _ _ => by
      unfold rmqDoubleStep; exact memoryCost_read_bind_le fun _ _ => by simp) k 1 s).trans
      (by omega)
  exact ⟨by simpa using hinv.2.1, hinv.2.2, hcost⟩

/-- Exact Word-RAM realization of `rmqPow2Prog`. -/
theorem rmqPow2Prog_realizes :
    Realizes .exact rmqPow2Prog (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w d.1 ∧ Fits w (2 ^ d.2)) (fun _ _ => 0) := by
  unfold rmqPow2Prog
  realize [rmqDoubleStep_realizes]
  · exact h.2.of_le (Nat.one_le_two_pow)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem acc _ => rem ≤ d.2 ∧ acc = 2 ^ (d.2 - rem)) ?_ ?_
    · intro rem acc t ⟨hrem, hacc⟩
      have hpow_le : 2 * acc ≤ 2 ^ d.2 := by
        rw [hacc, ← Nat.mul_comm (2 ^ (d.2 - (rem + 1))), ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨⟨h.1, h.2.of_le hpow_le⟩, ⟨by omega, ?_⟩⟩
      unfold rmqDoubleStep; rw [clientResult_bind_read, clientResult_pure]
      rw [hacc, show d.2 - rem = d.2 - (rem + 1) + 1 by omega, Nat.pow_succ]; omega
    · exact ⟨le_rfl, by simp⟩

/-- Admissibility of `rmqPow2Prog`. -/
theorem validHistory_rmqPow2Prog {w anchor k : ℕ} {s : Memory.State}
    (ha : anchor < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqPow2Prog (anchor, k))) := by
  unfold rmqPow2Prog
  have haux : ∀ m acc, (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate rmqDoubleStep anchor m acc)) := by
    intro m; induction m with
    | zero => intro _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro acc
      have hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (rmqDoubleStep (anchor, acc))) :=
        validHistory_read_bind ha (validHistory_pure _ _ _)
      refine validHistory_bind_step hv ?_
      have hs : (Memory.spec 0).clientState s (rmqDoubleStep (anchor, acc)) = s := by
        unfold rmqDoubleStep; rw [clientState_bind_read, clientState_pure]
      rw [hs]; exact ih _
  exact haux k 1


/-! ## Phase 2: Monotone-stack block ballot signature (`rmqBlockSigProg`) -/

/-- One pop step in the monotone stack for block `blk`: pops while `sp > 0` and
`vd < arr[blkStart + stk[sp - 1]]`, appending a `0` bit (`sig := 2 * sig`) on each pop. -/
private def rmqPopStep (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let arrBase := d.1.1
  let stkBase := d.1.2.1
  let blkStart := d.1.2.2.1
  let vd := d.1.2.2.2
  let sp := d.2.1
  let sig := d.2.2.1
  let _ ← Memory.read arrBase
  if 0 < sp then
    let p ← Memory.read (stkBase + (sp - 1))
    let vp ← Memory.read (arrBase + (blkStart + p))
    if vd < vp then pure (sp - 1, 2 * sig, 1) else pure (sp, sig, 0)
  else
    pure (0, sig, 0)

private theorem rmqPopStep_state (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (rmqPopStep d) = s := by
  unfold rmqPopStep
  rw [clientState_bind_read]; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rfl
  · rfl

private theorem rmqPopStep_realizes :
    Realizes .exact rmqPopStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s =>
        let arrBase := d.1.1; let stkBase := d.1.2.1; let blkStart := d.1.2.2.1
        let sp := d.2.1; let sig := d.2.2.1
        Fits w arrBase ∧
        (0 < sp → Fits w (stkBase + (sp - 1)) ∧
          Fits w (arrBase + (blkStart + s.mem (stkBase + (sp - 1))))) ∧
        Fits w (2 * sig) ∧ Fits w 2)
      (fun _ _ => 0) := by
  unfold rmqPopStep; realize
  all_goals
    obtain ⟨hfa, hsp, hfs, hf2⟩ := h
    first
    | exact (hsp hc).1
    | exact (hsp hc).2
    | exact hfs
    | exact hf2
    | exact hf2.of_le (by omega)
    | omega

/-- One outer iteration of `rmqBlockSigProg` over offset `d < b` in block `blk`. -/
private def rmqSigPushStep (d : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ) := do
  let arrBase := d.1.1
  let n := d.1.2.1
  let b := d.1.2.2.1
  let stkBase := d.1.2.2.2.1
  let blk := d.1.2.2.2.2
  let j := d.2.1
  let sp := d.2.2.1
  let sig := d.2.2.2
  let _ ← Memory.read arrBase
  let blkStart := blk * b
  if blkStart + j < n then
    let vd ← Memory.read (arrBase + (blkStart + j))
    let st ← boundedWhile (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      rmqPopStep (arrBase, stkBase, blkStart, vd) (b + 1) (sp, sig, 1)
    Memory.write (stkBase + st.1) j
    pure (j + 1, st.1 + 1, 2 * st.2.1 + 1)
  else
    Memory.write (stkBase + sp) j
    pure (j + 1, sp + 1, 2 * sig + 1)

/-- Computes the `2 * b`-bit monotone-stack ballot signature of block `blk < M` using scratch
`stkBase[0..b)`. -/
def rmqBlockSigProg (d : ℕ × ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let arrBase := d.1
  let b := d.2.2.1
  let st ← iterate rmqSigPushStep d b (0, 0, 0)
  iterate rmqDoubleStep arrBase st.2.1 st.2.2

/-- Spec for the inner `boundedWhile rmqPopStep` loop matching `stackStep`. -/
private theorem rmqPop_spec {arrBase stkBase n b blk j sp : ℕ} {stk : List ℕ} {bits : List Bool}
    {s : Memory.State}
    (hj_in : blk * b + j < n) (hst_lt : ∀ p ∈ stk, p < j) (hsp_le : sp ≤ b)
    (hsm : StackMem s.mem stkBase sp stk) :
    let f := fun t => s.mem (arrBase + t)
    let v := blockVal f n b blk
    let prog := boundedWhile (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      rmqPopStep (arrBase, stkBase, blk * b, s.mem (arrBase + (blk * b + j))) (b + 1)
      (sp, bitsToNat bits, 1)
    let (stk1, bits1) := stackStep v j stk bits
    let res := (Memory.spec 0).clientResult s prog
    (Memory.spec 0).clientState s prog = s ∧
    ∃ rest bits_pre, stk1 = j :: rest ∧ bits1 = bits_pre ++ [true] ∧
      res.1 = rest.length ∧ res.2.1 = bitsToNat bits_pre ∧
      StackMem s.mem stkBase res.1 rest ∧ (∀ p ∈ rest, p < j) ∧
      memoryCost prog s ≤ 3 * (sp - rest.length + 1) := by
  intro f v prog
  have hro : (Memory.spec 0).clientState s prog = s :=
    clientState_boundedWhile_eq_of _ _ _ (fun p u _ => rmqPopStep_state _ u) _ _ s
  have hgo : ∀ (fuel : ℕ) (stk0 : List ℕ) (bits0 : List Bool),
      stk0.length ≤ fuel → (∀ p ∈ stk0, p < j) → StackMem s.mem stkBase stk0.length stk0 →
      let p_run := boundedWhile (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
        rmqPopStep (arrBase, stkBase, blk * b, s.mem (arrBase + (blk * b + j))) (fuel + 1)
        (stk0.length, bitsToNat bits0, 1)
      let (stk1, bits1) := stackStep v j stk0 bits0
      let res := (Memory.spec 0).clientResult s p_run
      ∃ rest bits_pre, stk1 = j :: rest ∧ bits1 = bits_pre ++ [true] ∧
        res.1 = rest.length ∧ res.2.1 = bitsToNat bits_pre ∧
        StackMem s.mem stkBase res.1 rest ∧ (∀ p ∈ rest, p < j) ∧
        memoryCost p_run s ≤ 3 * (stk0.length - rest.length + 1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro stk0 bits0 hlen hlt hsm0
      cases stk0 with
      | nil =>
        have hstep_nil : (Memory.spec 0).clientResult s (rmqPopStep ((arrBase, stkBase, blk * b,
            s.mem (arrBase + (blk * b + j))), (0, bitsToNat bits0, 1))) =
            (0, bitsToNat bits0, 0) := by
          unfold rmqPopStep
          rw [clientResult_bind_read, ite_eq_right (lt_irrefl 0), clientResult_pure]
        have hstep_cost0 : memoryCost (rmqPopStep ((arrBase, stkBase, blk * b,
            s.mem (arrBase + (blk * b + j))), (0, bitsToNat bits0, 1))) s ≤ 1 := by
          unfold rmqPopStep
          rw [memoryCost_bind', memoryCost_read, clientState_read,
            ite_eq_right (lt_irrefl 0), memoryCost_pure]
        refine ⟨[], bits0, rfl, rfl, ?_, ?_, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          fun _ h => by simp at h, ?_⟩
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_nil]
          rfl
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_nil]
          rfl
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, memoryCost_bind', rmqPopStep_state, hstep_nil]
          unfold boundedWhile; rw [memoryCost_pure]; omega
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro stk0 bits0 hlen hlt hsm0
      cases stk0 with
      | nil =>
        have hstep_nil : (Memory.spec 0).clientResult s (rmqPopStep ((arrBase, stkBase, blk * b,
            s.mem (arrBase + (blk * b + j))), (0, bitsToNat bits0, 1))) =
            (0, bitsToNat bits0, 0) := by
          unfold rmqPopStep
          rw [clientResult_bind_read, ite_eq_right (lt_irrefl 0), clientResult_pure]
        have hstep_cost0 : memoryCost (rmqPopStep ((arrBase, stkBase, blk * b,
            s.mem (arrBase + (blk * b + j))), (0, bitsToNat bits0, 1))) s ≤ 1 := by
          unfold rmqPopStep
          rw [memoryCost_bind', memoryCost_read, clientState_read,
            ite_eq_right (lt_irrefl 0), memoryCost_pure]
        refine ⟨[], bits0, rfl, rfl, ?_, ?_, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          fun _ h => by simp at h, ?_⟩
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_nil]
          unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), clientResult_pure]
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_nil]
          unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), clientResult_pure]
        · unfold boundedWhile; simp only [List.length_nil]
          rw [ite_eq_left one_ne_zero, memoryCost_bind', rmqPopStep_state, hstep_nil]
          unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), memoryCost_pure]; omega
      | cons p tl =>
        have ⟨hpos, htop, hsm_tl⟩ := stackMem_top hsm0
        have hp_lt : p < j := hlt p (List.mem_cons_self ..)
        have hp_in : blk * b + p < n := by omega
        have hcmp_iff : (v j < v p) ↔
            (s.mem (arrBase + (blk * b + j)) < s.mem (arrBase + (blk * b + p))) := by
          dsimp only [v, f]
          rw [blockVal_of_lt hj_in, blockVal_of_lt hp_in]
          exact WithTop.coe_lt_coe
        have hlen_cons : (p :: tl).length = tl.length + 1 := rfl
        have hstep_cost : memoryCost (rmqPopStep ((arrBase, stkBase, blk * b,
            s.mem (arrBase + (blk * b + j))), ((p :: tl).length, bitsToNat bits0, 1))) s ≤ 3 := by
          unfold rmqPopStep
          exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
            (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le (by simp) (by simp)) (by simp)
        by_cases hcmp : s.mem (arrBase + (blk * b + j)) < s.mem (arrBase + (blk * b + p))
        · have hv_lt : v j < v p := hcmp_iff.mpr hcmp
          have hstep_res : (Memory.spec 0).clientResult s (rmqPopStep ((arrBase, stkBase, blk * b,
              s.mem (arrBase + (blk * b + j))), ((p :: tl).length, bitsToNat bits0, 1))) =
              (tl.length, bitsToNat (bits0 ++ [false]), 1) := by
            unfold rmqPopStep
            rw [clientResult_bind_read, ite_eq_left hpos, clientResult_bind_read, htop,
              clientResult_bind_read, ite_eq_left hcmp, clientResult_pure,
              bitsToNat_append_singleton]
            simp [hlen_cons]
          obtain ⟨rest, bits_pre, hstk1, hbits1, hr1, hr2, hsm_r, hlt_r, hcost_r⟩ :=
            ih tl (bits0 ++ [false]) (by simp at hlen; omega)
              (fun q hq => hlt q (List.mem_cons_of_mem p hq))
              (by simpa [hlen_cons] using hsm_tl)
          have hst_eq : stackStep v j (p :: tl) bits0 = stackStep v j tl (bits0 ++ [false]) :=
            stackStep_cons_lt hv_lt
          rw [hst_eq]
          refine ⟨rest, bits_pre, hstk1, hbits1, ?_, ?_, ?_, hlt_r, ?_⟩
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            exact hr1
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            exact hr2
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            exact hsm_r
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, memoryCost_bind', rmqPopStep_state, hstep_res]
            have hrest_le : rest.length ≤ tl.length := by
              have hle := stackStep_length_le v j tl (bits0 ++ [false])
              rcases h : stackStep v j tl (bits0 ++ [false]) with ⟨a1, b1⟩
              rw [h] at hstk1 hle; dsimp only at hstk1 hle; rw [hstk1] at hle
              simp only [List.length_cons, Nat.add_le_add_iff_right] at hle; exact hle
            omega
        · have hv_ge : ¬ v j < v p := hcmp_iff.not.mpr hcmp
          have hstep_res : (Memory.spec 0).clientResult s (rmqPopStep ((arrBase, stkBase, blk * b,
              s.mem (arrBase + (blk * b + j))), ((p :: tl).length, bitsToNat bits0, 1))) =
              ((p :: tl).length, bitsToNat bits0, 0) := by
            unfold rmqPopStep
            rw [clientResult_bind_read, ite_eq_left hpos, clientResult_bind_read, htop,
              clientResult_bind_read, ite_eq_right hcmp, clientResult_pure]
          have hst_eq : stackStep v j (p :: tl) bits0 = (j :: p :: tl, bits0 ++ [true]) :=
            stackStep_cons_ge hv_ge
          rw [hst_eq]
          refine ⟨p :: tl, bits0, rfl, rfl, ?_, ?_, ?_, hlt, ?_⟩
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), clientResult_pure]
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), clientResult_pure]
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, clientResult_bind, rmqPopStep_state, hstep_res]
            unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), clientResult_pure]
            exact hsm0
          · unfold boundedWhile
            rw [ite_eq_left one_ne_zero, memoryCost_bind', rmqPopStep_state, hstep_res]
            unfold boundedWhile; rw [ite_eq_right (not_not.mpr rfl), memoryCost_pure]
            omega
  have hmain := hgo b stk bits (by rw [← hsm.1]; exact hsp_le) hst_lt (hsm.1 ▸ hsm)
  rw [← hsm.1] at hmain
  exact ⟨hro, hmain⟩

/-- Specification of `rmqBlockSigProg`. -/
theorem rmqBlockSigProg_spec {arrBase n b stkBase blk : ℕ} {s : Memory.State}
    (hdisj : arrBase + n ≤ stkBase ∨ stkBase + b ≤ arrBase) :
    let prog := rmqBlockSigProg (arrBase, n, b, stkBase, blk)
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog =
      bitsToNat (ballotBits (blockVal (fun t => s.mem (arrBase + t)) n b blk) b) ∧
    (∀ addr, (addr < stkBase ∨ stkBase + b ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 10 * b := by
  set f := fun t => s.mem (arrBase + t)
  set v := blockVal f n b blk
  have hstep_core : ∀ (rem : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State)
      (stk : List ℕ) (bits : List Bool),
      st.1 + (rem + 1) = b → st.2.1 ≤ st.1 → st.2.2 = bitsToNat bits →
      StackMem t.mem stkBase st.2.1 stk → (∀ p ∈ stk, p < st.1) →
      (∀ addr, (addr < stkBase ∨ stkBase + b ≤ addr) → t.mem addr = s.mem addr) →
      t.frontier = s.frontier →
      let (stk1, bits1) := stackStep v st.1 stk bits
      let res := (Memory.spec 0).clientResult t (rmqSigPushStep ((arrBase, n, b, stkBase, blk), st))
      let t' := (Memory.spec 0).clientState t (rmqSigPushStep ((arrBase, n, b, stkBase, blk), st))
      res = (st.1 + 1, stk1.length, bitsToNat bits1) ∧
      StackMem t'.mem stkBase stk1.length stk1 ∧ (∀ p ∈ stk1, p < st.1 + 1) ∧
      (∀ addr, (addr < stkBase ∨ stkBase + b ≤ addr) → t'.mem addr = s.mem addr) ∧
      t'.frontier = s.frontier ∧
      memoryCost (rmqSigPushStep ((arrBase, n, b, stkBase, blk), st)) t + 3 * stk1.length ≤
        9 + 3 * stk.length := by
    intro rem ⟨j, sp, sig⟩ t stk bits hsum hsp_le hsig hsm hlt hpres hfr
    dsimp only at hsum hsp_le hsig hsm hlt ⊢
    have ht_arr : ∀ k < n, t.mem (arrBase + k) = f k := fun k hk =>
      hpres _ (by rcases hdisj with h | h <;> omega)
    have hv_eq : blockVal (fun k => t.mem (arrBase + k)) n b blk = v :=
      blockVal_congr (fun k hk => ht_arr k hk)
    unfold rmqSigPushStep; dsimp only
    by_cases hin : blk * b + j < n
    · have hpop := rmqPop_spec (arrBase := arrBase) (stkBase := stkBase) (n := n) (b := b)
        (blk := blk) (j := j) (sp := sp) (stk := stk) (bits := bits) (s := t)
        hin hlt (by omega) hsm
      dsimp only at hpop
      rw [hv_eq] at hpop
      rcases hst : stackStep v j stk bits with ⟨stk1, bits1⟩
      rw [hst] at hpop; dsimp only at hpop
      obtain ⟨hro, rest, bits_pre, hstk1, hbits1, hr1, hr2, hsm_r, hlt_r, hcost_r⟩ := hpop
      have hlen1 : stk1.length = rest.length + 1 := by rw [hstk1]; rfl
      have hrest_le : rest.length ≤ sp := by
        have := stackStep_length_le v j stk bits; rw [hst, hlen1, ← hsm.1] at this; omega
      have hbits1_nat : bitsToNat bits1 = 2 * bitsToNat bits_pre + 1 := by
        rw [hbits1, bitsToNat_append_singleton]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [clientResult_bind_read, ite_eq_left hin, clientResult_bind_read, clientResult_bind,
          hsig, hro, hr1, hr2, clientResult_bind_write, clientResult_pure, hlen1, hbits1_nat]
      · rw [clientState_bind_read, ite_eq_left hin, clientState_bind_read, clientState_bind,
          hsig, hro, hr1, clientState_bind_write, clientState_pure, hstk1]
        rw [hr1] at hsm_r; exact stackMem_push hsm_r
      · intro p hp; rw [hstk1] at hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · omega
        · have := hlt_r p hmem; omega
      · intro addr haddr
        rw [clientState_bind_read, ite_eq_left hin, clientState_bind_read, clientState_bind,
          hsig, hro, hr1, clientState_bind_write, clientState_pure]
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
      · rw [clientState_bind_read, ite_eq_left hin, clientState_bind_read, clientState_bind,
          hsig, hro, hr1, clientState_bind_write, clientState_pure]; exact hfr
      · rw [memoryCost_bind', memoryCost_read, clientState_read,
          ite_eq_left hin, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', hsig, hro, memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_pure]
        dsimp only at hcost_r ⊢; rw [hsm.1] at hcost_r hrest_le ⊢; rw [hlen1]; omega
    · have hst : stackStep v j stk bits = (j :: stk, bits ++ [true]) := by
        cases stk with
        | nil => exact stackStep_nil v j bits
        | cons p tl =>
          have htop_v : v j = ⊤ := blockVal_of_ge (not_lt.mp hin)
          have hnot : ¬ v j < v p := by rw [htop_v]; exact not_lt_of_ge le_top
          exact stackStep_cons_ge hnot
      rw [hst]; dsimp only
      have hbits1_nat : bitsToNat (bits ++ [true]) = 2 * bitsToNat bits + 1 := by
        rw [bitsToNat_append_singleton]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [clientResult_bind_read, ite_eq_right hin, clientResult_bind_write, clientResult_pure,
          hsig, hsm.1, hbits1_nat]; rfl
      · rw [clientState_bind_read, ite_eq_right hin, clientState_bind_write, clientState_pure]
        have hsm' := stackMem_push (d := j) hsm
        simpa [hsm.1] using hsm'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · omega
        · have := hlt p hmem; omega
      · intro addr haddr
        rw [clientState_bind_read, ite_eq_right hin, clientState_bind_write, clientState_pure]
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
      · rw [clientState_bind_read, ite_eq_right hin, clientState_bind_write, clientState_pure]
        exact hfr
      · rw [memoryCost_bind', memoryCost_read, clientState_read,
          ite_eq_right hin, memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
        simp only [List.length_cons]; omega
  -- Prove invariant linking `iterate rmqSigPushStep` with `stackTraceGo`
  have hinv_push := iterate_invariant_of rmqSigPushStep (arrBase, n, b, stkBase, blk)
    (fun rem (st : ℕ × ℕ × ℕ) t => st.1 + rem = b ∧ st.2.1 ≤ st.1 ∧
      (∃ stk bits, st.2.2 = bitsToNat bits ∧ StackMem t.mem stkBase st.2.1 stk ∧
        (∀ p ∈ stk, p < st.1) ∧
        stackTraceGo v b rem stk bits = stackTraceGo v b b [] []) ∧
      (∀ addr, (addr < stkBase ∨ stkBase + b ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hsp_le, ⟨stk, bits, hsig, hsm, hlt, hgo⟩, hpres, hfr⟩ => by
      have hcore := hstep_core rem st t stk bits hsum hsp_le hsig hsm hlt hpres hfr
      rcases hst : stackStep v st.1 stk bits with ⟨stk1, bits1⟩
      rw [hst] at hcore; dsimp only at hcore
      have hgo' : stackTraceGo v b rem stk1 bits1 = stackTraceGo v b b [] [] := by
        rw [← hgo, stackTraceGo_succ]; dsimp only
        have hj : b - (rem + 1) = st.1 := by omega
        rw [hj, hst]
      rw [hcore.1]
      have hlen_le : stk1.length ≤ st.1 + 1 := by
        have := stackStep_length_le v st.1 stk bits
        rw [hst, ← hsm.1] at this; dsimp only at this; omega
      exact ⟨by omega, hlen_le, ⟨stk1, bits1, rfl, hcore.2.1, hcore.2.2.1, hgo'⟩,
        hcore.2.2.2.1, hcore.2.2.2.2.1⟩)
    (n := b) (a := (0, 0, 0)) (s := s)
    ⟨Nat.zero_add _, le_rfl, ⟨[], [], rfl, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun _ h => by simp at h, rfl⟩, fun _ _ => rfl, rfl⟩
  have hcost_push :
      memoryCost (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) b (0, 0, 0)) s ≤
      9 * b := by
    have hpot := memoryCost_iterate_le_potential rmqSigPushStep (arrBase, n, b, stkBase, blk)
      (I := fun rem (st : ℕ × ℕ × ℕ) t => st.1 + rem = b ∧ st.2.1 ≤ st.1 ∧
        (∃ stk bits, st.2.2 = bitsToNat bits ∧ StackMem t.mem stkBase st.2.1 stk ∧
          (∀ p ∈ stk, p < st.1)) ∧
        (∀ addr, (addr < stkBase ∨ stkBase + b ≤ addr) → t.mem addr = s.mem addr) ∧
        t.frontier = s.frontier)
      (Φ := fun st _ => 3 * st.2.1) (c := 9)
      (fun rem st t ⟨hsum, hsp_le, ⟨stk, bits, hsig, hsm, hlt⟩, hpres, hfr⟩ => by
        have hcore := hstep_core rem st t stk bits hsum hsp_le hsig hsm hlt hpres hfr
        rcases hst : stackStep v st.1 stk bits with ⟨stk1, bits1⟩
        rw [hst] at hcore; dsimp only at hcore
        have hlen_le : stk1.length ≤ st.1 + 1 := by
          have := stackStep_length_le v st.1 stk bits
          rw [hst, ← hsm.1] at this; dsimp only at this; omega
        rw [hcore.1]
        refine ⟨⟨by omega, hlen_le, ⟨stk1, bits1, rfl, hcore.2.1, hcore.2.2.1⟩,
          hcore.2.2.2.1, hcore.2.2.2.2.1⟩, ?_⟩
        dsimp only; rw [hsm.1]; exact hcore.2.2.2.2.2)
      b (0, 0, 0) s
      ⟨Nat.zero_add _, le_rfl, ⟨[], [], rfl, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun _ h => by simp at h⟩, fun _ _ => rfl, rfl⟩
    dsimp only at hpot; omega
  -- Drain loop multiplies `sig` by `2 ^ sp`
  set st1 := (Memory.spec 0).clientResult s
    (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) b (0, 0, 0))
  set s1 := (Memory.spec 0).clientState s
    (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) b (0, 0, 0))
  have hdrain : ∀ k acc (t : Memory.State),
      (Memory.spec 0).clientResult t (iterate rmqDoubleStep arrBase k acc) = acc * 2 ^ k ∧
      (Memory.spec 0).clientState t (iterate rmqDoubleStep arrBase k acc) = t ∧
      memoryCost (iterate rmqDoubleStep arrBase k acc) t ≤ k := by
    intro k acc t
    have hi := iterate_invariant_of rmqDoubleStep arrBase
      (fun rem x u => rem ≤ k ∧ x = acc * 2 ^ (k - rem) ∧ u = t)
      (fun rem x u ⟨hrem, hx, hu⟩ => by
        subst hu; unfold rmqDoubleStep
        rw [clientResult_bind_read, clientResult_pure, clientState_bind_read, clientState_pure]
        refine ⟨by omega, ?_, rfl⟩
        rw [hx, show k - rem = k - (rem + 1) + 1 by omega, Nat.pow_succ]; ring)
      (n := k) (a := acc) (s := t) ⟨le_rfl, by simp, rfl⟩
    have hc : memoryCost (iterate rmqDoubleStep arrBase k acc) t ≤ k :=
      (memoryCost_iterate_le_of rmqDoubleStep 1 arrBase (fun _ _ => by
        unfold rmqDoubleStep; exact memoryCost_read_bind_le fun _ _ => by simp) k acc t).trans
        (by omega)
    exact ⟨by simpa using hi.2.1, hi.2.2, hc⟩
  obtain ⟨hsum1, hsp1_le, ⟨stkF, bitsF, hsigF, hsmF, _, hgoF⟩, hpres1, hfr1⟩ := hinv_push
  have ⟨hdr_res, hdr_st, hdr_cost⟩ := hdrain st1.2.1 st1.2.2 s1
  have hrep0 : bitsToNat (List.replicate stkF.length false) = 0 := by
    have h0 : ∀ m, bitsToNat (List.replicate m false) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ', bitsToNat_append_singleton, ih]; simp
    exact h0 stkF.length
  have hballot_eq : ballotBits v b = bitsF ++ List.replicate stkF.length false :=
    ballotBits_eq_of_stackTraceGo_zero hgoF
  dsimp only; unfold rmqBlockSigProg; dsimp only
  rw [clientResult_bind, clientState_bind, hdr_res, hdr_st]
  refine ⟨?_, hpres1, hfr1, ?_⟩
  · rw [hballot_eq, bitsToNat_append, hrep0, Nat.add_zero, List.length_replicate, ← hsmF.1, ← hsigF]
  · rw [memoryCost_bind']; dsimp only [st1, s1] at hsum1 hsp1_le hdr_cost ⊢; omega

private theorem sig_push_lt {sig e B : ℕ} (he : e + 1 ≤ B) (h : sig * 2 ^ (e + 1) < 2 ^ B) :
    (2 * sig + 1) * 2 ^ e < 2 ^ B := by
  have hdiv : 2 ^ B = 2 ^ (B - (e + 1)) * 2 ^ (e + 1) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel he]
  rw [hdiv, Nat.pow_succ] at h ⊢
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hq : sig < 2 ^ (B - (e + 1)) := by nlinarith
  nlinarith

private theorem rmqSigPushStep_realizes :
    Realizes .exact rmqSigPushStep
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s =>
        let arrBase := d.1.1; let n := d.1.2.1; let b := d.1.2.2.1
        let stkBase := d.1.2.2.2.1; let blk := d.1.2.2.2.2
        let j := d.2.1; let sp := d.2.2.1; let sig := d.2.2.2
        j < b ∧ sp ≤ j ∧ (∀ k < sp, s.mem (stkBase + k) < j) ∧
        sig * 2 ^ (2 * (b - j) + sp) < 2 ^ (2 * b) ∧
        Fits w (arrBase + n) ∧ Fits w (stkBase + b) ∧ Fits w (blk * b + b) ∧
        Fits w (2 ^ (2 * b)))
      (fun _ _ => 0) := by
  unfold rmqSigPushStep
  realize [rmqPopStep_realizes]
  all_goals
    obtain ⟨hjb, hspj, hstk_lt, hsig_bd, hfa, hfs, hfbb, hfS⟩ := h
    have h2_le_S : 2 ≤ 2 ^ (2 * d.1.2.2.1) :=
      show 2 ^ 1 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega)
    have h2sig_lt : 2 * d.2.2.2 + 1 < 2 ^ (2 * d.1.2.2.1) := by
      have h1 := sig_push_lt (e := 2 * (d.1.2.2.1 - d.2.1) + d.2.2.1 - 1) (B := 2 * d.1.2.2.1)
        (by omega) (by
          have : 2 * (d.1.2.2.1 - d.2.1) + d.2.2.1 - 1 + 1 =
              2 * (d.1.2.2.1 - d.2.1) + d.2.2.1 := by omega
          rwa [this])
      have hpos : 1 ≤ 2 ^ (2 * (d.1.2.2.1 - d.2.1) + d.2.2.1 - 1) := Nat.two_pow_pos _
      nlinarith
    try exact hfa.of_le (by omega)
    try exact hfs.of_le (by omega)
    try exact hfbb.of_le (by omega)
    try exact hfS.of_le (by omega)
    try omega
  · intro _
    refine whileSafe_of_measure_pure
      (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      (body := rmqPopStep) _ w
      (d.1.1, d.1.2.2.2.1, d.1.2.2.2.2 * d.1.2.2.1,
        s.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + d.2.1)))
      (I := fun (p : ℕ × ℕ × ℕ) t => t = s ∧ p.1 ≤ d.2.2.1 ∧
        p.2.1 * 2 ^ (2 * (d.1.2.2.1 - d.2.1) + p.1) < 2 ^ (2 * d.1.2.2.1))
      (rank := fun (p : ℕ × ℕ × ℕ) _ => if p.2.2 = 0 then 0 else p.1 + 1)
      ?_ ?_ (fuel := d.1.2.2.1 + 1) (a := (d.2.2.1, d.2.2.2, 1))
      ⟨rfl, le_rfl, hsig_bd⟩ (by simp; omega)
    · intro p _ _ hr
      by_cases h0 : p.2.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hr
    · intro p t ⟨ht, hp1, hpsig⟩ hg
      subst ht; dsimp only
      have hpow_ge : 2 ≤ 2 ^ (2 * (d.1.2.2.1 - d.2.1) + p.1) :=
        show 2 ^ 1 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega)
      have h2p_lt : 2 * p.2.1 < 2 ^ (2 * d.1.2.2.1) := by nlinarith
      refine ⟨⟨hfbb.of_le (by omega), hfa.of_le (by omega),
        fun hp0 => ⟨hfs.of_le (by omega), ?_⟩, hfS.of_le (by omega), hfS.of_le h2_le_S⟩, ?_⟩
      · have := hstk_lt (p.1 - 1) (by omega); exact hfa.of_le (by omega)
      · rw [rmqPopStep_state]
        unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
        have h0 : ¬ (p.2.2 = 0) := hg
        by_cases hp0 : 0 < p.1
        · rw [ite_eq_left hp0, clientResult_bind_read, clientResult_bind_read]
          by_cases hcmp : t.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + d.2.1)) <
              t.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + t.mem (d.1.2.2.2.1 + (p.1 - 1))))
          · rw [ite_eq_left hcmp, clientResult_pure]
            refine ⟨⟨rfl, by omega, ?_⟩, by simp only [one_ne_zero, ↓reduceIte, h0]; omega⟩
            dsimp only
            have hexp : 2 * (d.1.2.2.1 - d.2.1) + p.1 =
                (2 * (d.1.2.2.1 - d.2.1) + (p.1 - 1)) + 1 := by omega
            rw [hexp, Nat.pow_succ] at hpsig
            linarith
          · rw [ite_eq_right hcmp, clientResult_pure]
            exact ⟨⟨rfl, hp1, hpsig⟩, by simp only [↓reduceIte, h0]; omega⟩
        · rw [ite_eq_right hp0, clientResult_pure]
          exact ⟨⟨rfl, by omega, by
            have : p.1 = 0 := by omega
            rwa [this] at hpsig⟩, by simp only [↓reduceIte, h0]; omega⟩
  · set popArg := (d.1.1, d.1.2.2.2.1, d.1.2.2.2.2 * d.1.2.2.1,
      s.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + d.2.1)))
    have hbd := boundedWhile_invariant_of
      (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
      (I := fun p _ => p.1 ≤ d.2.2.1)
      (fun p t hp _ => by
        unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs <;> simp only [clientResult_pure] <;> omega
        · simp only [clientResult_pure]; omega)
      (d.1.2.2.1 + 1) (d.2.2.1, d.2.2.2, 1) s le_rfl
    exact hfs.of_le (by omega)
  · set popArg := (d.1.1, d.1.2.2.2.1, d.1.2.2.2.2 * d.1.2.2.1,
      s.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + d.2.1)))
    have hbd := boundedWhile_invariant_of
      (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
      (I := fun p _ => p.1 ≤ d.2.2.1)
      (fun p t hp _ => by
        unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs <;> simp only [clientResult_pure] <;> omega
        · simp only [clientResult_pure]; omega)
      (d.1.2.2.1 + 1) (d.2.2.1, d.2.2.2, 1) s le_rfl
    exact hfs.of_le (by omega)
  · set popArg := (d.1.1, d.1.2.2.2.1, d.1.2.2.2.2 * d.1.2.2.1,
      s.mem (d.1.1 + (d.1.2.2.2.2 * d.1.2.2.1 + d.2.1)))
    have hbd := boundedWhile_invariant_of
      (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
      (I := fun p _ => p.1 ≤ d.2.2.1 ∧
        p.2.1 * 2 ^ (2 * (d.1.2.2.1 - d.2.1) + p.1) < 2 ^ (2 * d.1.2.2.1))
      (fun p t ⟨hp1, hp⟩ _ => by
        unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
        split_ifs with hp0
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs
          · rw [clientResult_pure]; dsimp only
            have hexp : 2 * (d.1.2.2.1 - d.2.1) + p.1 =
                (2 * (d.1.2.2.1 - d.2.1) + (p.1 - 1)) + 1 := by omega
            rw [hexp, Nat.pow_succ] at hp; exact ⟨by omega, by linarith⟩
          · rw [clientResult_pure]; exact ⟨hp1, hp⟩
        · rw [clientResult_pure]; dsimp only
          have h0 : p.1 = 0 := by omega
          exact ⟨by omega, by rwa [h0] at hp⟩)
      (d.1.2.2.1 + 1) (d.2.2.1, d.2.2.2, 1) s ⟨le_rfl, hsig_bd⟩
    set res := (Memory.spec 0).clientResult s (boundedWhile
      (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
      (d.1.2.2.1 + 1) (d.2.2.1, d.2.2.2, 1))
    have hres1 : res.1 ≤ d.2.2.1 := hbd.1
    have hres2 : res.2.1 * 2 ^ (2 * (d.1.2.2.1 - d.2.1) + res.1) < 2 ^ (2 * d.1.2.2.1) := hbd.2
    have h1 := sig_push_lt (e := 2 * (d.1.2.2.1 - d.2.1) + res.1 - 1) (B := 2 * d.1.2.2.1)
      (by omega) (by
        have heq : 2 * (d.1.2.2.1 - d.2.1) + res.1 - 1 + 1 =
            2 * (d.1.2.2.1 - d.2.1) + res.1 := by omega
        rw [heq]; exact hres2)
    have hpos : 1 ≤ 2 ^ (2 * (d.1.2.2.1 - d.2.1) + res.1 - 1) := Nat.two_pow_pos _
    exact hfS.of_le (by nlinarith)

/-- Exact Word-RAM realization of `rmqBlockSigProg`. -/
theorem rmqBlockSigProg_realizes :
    Realizes .exact rmqBlockSigProg (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let arrBase := d.1; let n := d.2.1; let b := d.2.2.1
        let stkBase := d.2.2.2.1; let blk := d.2.2.2.2
        1 ≤ n ∧ 1 ≤ b ∧
        (arrBase + n ≤ stkBase ∨ stkBase + b ≤ arrBase) ∧
        Fits w (arrBase + n) ∧ Fits w (stkBase + b) ∧ Fits w (blk * b + b) ∧
        Fits w (2 ^ (2 * b)))
      (fun _ _ => 0) := by
  unfold rmqBlockSigProg
  realize [rmqSigPushStep_realizes, rmqDoubleStep_realizes]
  · obtain ⟨hn, hb, hdisj, hfa, hfs, hfbb, hfS⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ × ℕ) t => st.1 + rem = d.2.2.1 ∧ st.2.1 ≤ st.1 ∧
        (∀ k < st.2.1, t.mem (d.2.2.2.1 + k) < st.1) ∧
        st.2.2 * 2 ^ (2 * rem + st.2.1) < 2 ^ (2 * d.2.2.1))
      (fun rem st t ⟨hsum, hspj, hstk_lt, hsig_bd⟩ => by
        dsimp only
        have hrem_eq : d.2.2.1 - st.1 = rem + 1 := by omega
        refine ⟨⟨by omega, hspj, hstk_lt, by rwa [hrem_eq], hfa, hfs, hfbb, hfS⟩, ?_⟩
        unfold rmqSigPushStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases hin : d.2.2.2.2 * d.2.2.1 + st.1 < d.2.1
        · rw [ite_eq_left hin, clientResult_bind_read, clientState_bind_read,
            clientResult_bind, clientState_bind]
          set popArg := (d.1, d.2.2.2.1, d.2.2.2.2 * d.2.2.1,
            t.mem (d.1 + (d.2.2.2.2 * d.2.2.1 + st.1)))
          have hro := clientState_boundedWhile_eq_of
            (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
            (fun _ u _ => rmqPopStep_state _ u) (d.2.2.1 + 1) (st.2.1, st.2.2, 1) t
          have hbd := boundedWhile_invariant_of
            (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
            (I := fun p _ => p.1 ≤ st.2.1 ∧
              p.2.1 * 2 ^ (2 * (rem + 1) + p.1) < 2 ^ (2 * d.2.2.1))
            (fun p u ⟨hp1, hpsig⟩ _ => by
              unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
              split_ifs with hp0
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs
                · rw [clientResult_pure]; dsimp only
                  have hexp : 2 * (rem + 1) + p.1 = (2 * (rem + 1) + (p.1 - 1)) + 1 := by omega
                  rw [hexp, Nat.pow_succ] at hpsig; exact ⟨by omega, by linarith⟩
                · rw [clientResult_pure]; exact ⟨hp1, hpsig⟩
              · rw [clientResult_pure]; dsimp only
                have h0 : p.1 = 0 := by omega
                exact ⟨by omega, by rwa [h0] at hpsig⟩)
            (d.2.2.1 + 1) (st.2.1, st.2.2, 1) t ⟨le_rfl, hsig_bd⟩
          rw [hro, clientResult_bind_write, clientResult_pure, clientState_bind_write,
            clientState_pure]
          dsimp only
          set p := (Memory.spec 0).clientResult t (boundedWhile
            (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
            (d.2.2.1 + 1) (st.2.1, st.2.2, 1))
          have hp1 : p.1 ≤ st.2.1 := hbd.1
          have hp2 : p.2.1 * 2 ^ (2 * (rem + 1) + p.1) < 2 ^ (2 * d.2.2.1) := hbd.2
          refine ⟨by omega, by omega, fun k hk => ?_, ?_⟩
          · rcases eq_or_ne k p.1 with rfl | hne
            · rw [Function.update_self]; omega
            · rw [Function.update_of_ne (by omega)]
              have := hstk_lt k (by omega); omega
          · have hexp : 2 * (rem + 1) + p.1 = (2 * rem + (p.1 + 1)) + 1 := by omega
            rw [hexp] at hp2
            exact sig_push_lt (by omega) hp2
        · rw [ite_eq_right hin, clientResult_bind_write, clientResult_pure,
            clientState_bind_write, clientState_pure]
          dsimp only
          refine ⟨by omega, by omega, fun k hk => ?_, ?_⟩
          · rcases eq_or_ne k st.2.1 with rfl | hne
            · rw [Function.update_self]; omega
            · rw [Function.update_of_ne (by omega)]; have := hstk_lt k (by omega); omega
          · have hexp : 2 * (rem + 1) + st.2.1 = (2 * rem + (st.2.1 + 1)) + 1 := by omega
            rw [hexp] at hsig_bd
            exact sig_push_lt (by omega) hsig_bd)
      ⟨Nat.zero_add _, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
  · obtain ⟨hn, hb, hdisj, hfa, hfs, hfbb, hfS⟩ := h
    have hinv := iterate_invariant_of rmqSigPushStep d
      (fun rem (st : ℕ × ℕ × ℕ) _ => st.1 + rem = d.2.2.1 ∧ st.2.1 ≤ st.1 ∧
        st.2.2 * 2 ^ (2 * rem + st.2.1) < 2 ^ (2 * d.2.2.1))
      (fun rem st t ⟨hsum, hspj, hsig_bd⟩ => by
        unfold rmqSigPushStep; dsimp only; rw [clientResult_bind_read]
        by_cases hin : d.2.2.2.2 * d.2.2.1 + st.1 < d.2.1
        · rw [ite_eq_left hin, clientResult_bind_read, clientResult_bind, clientResult_bind_write,
            clientResult_pure]
          set popArg := (d.1, d.2.2.2.1, d.2.2.2.2 * d.2.2.1,
            t.mem (d.1 + (d.2.2.2.2 * d.2.2.1 + st.1)))
          have hbd := boundedWhile_invariant_of
            (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
            (I := fun p _ => p.1 ≤ st.2.1 ∧
              p.2.1 * 2 ^ (2 * (rem + 1) + p.1) < 2 ^ (2 * d.2.2.1))
            (fun p u ⟨hp1, hpsig⟩ _ => by
              unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
              split_ifs with hp0
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs
                · rw [clientResult_pure]; dsimp only
                  have hexp : 2 * (rem + 1) + p.1 = (2 * (rem + 1) + (p.1 - 1)) + 1 := by omega
                  rw [hexp, Nat.pow_succ] at hpsig; exact ⟨by omega, by linarith⟩
                · rw [clientResult_pure]; exact ⟨hp1, hpsig⟩
              · rw [clientResult_pure]; dsimp only
                have h0 : p.1 = 0 := by omega
                exact ⟨by omega, by rwa [h0] at hpsig⟩)
            (d.2.2.1 + 1) (st.2.1, st.2.2, 1) t ⟨le_rfl, hsig_bd⟩
          dsimp only
          set p := (Memory.spec 0).clientResult t (boundedWhile
            (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep popArg
            (d.2.2.1 + 1) (st.2.1, st.2.2, 1))
          have hp1 : p.1 ≤ st.2.1 := hbd.1
          have hp2 : p.2.1 * 2 ^ (2 * (rem + 1) + p.1) < 2 ^ (2 * d.2.2.1) := hbd.2
          refine ⟨by omega, by omega, ?_⟩
          have hexp : 2 * (rem + 1) + p.1 = (2 * rem + (p.1 + 1)) + 1 := by omega
          rw [hexp] at hp2
          exact sig_push_lt (by omega) hp2
        · rw [ite_eq_right hin, clientResult_bind_write, clientResult_pure]
          dsimp only
          refine ⟨by omega, by omega, ?_⟩
          have hexp : 2 * (rem + 1) + st.2.1 = (2 * rem + (st.2.1 + 1)) + 1 := by omega
          rw [hexp] at hsig_bd
          exact sig_push_lt (by omega) hsig_bd)
      (n := d.2.2.1) (a := (0, 0, 0)) (s := s)
      ⟨Nat.zero_add _, le_rfl, by simp⟩
    have hsig_end : ((Memory.spec 0).clientResult s
        (iterate rmqSigPushStep d d.2.2.1 (0, 0, 0))).2.2 *
        2 ^ ((Memory.spec 0).clientResult s (iterate rmqSigPushStep d d.2.2.1 (0, 0, 0))).2.1 <
        2 ^ (2 * d.2.2.1) := by simpa using hinv.2.2
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem acc _ => acc * 2 ^ rem < 2 ^ (2 * d.2.2.1))
      (fun rem acc t hacc => by
        dsimp only
        rw [Nat.pow_succ] at hacc
        have hpos : 1 ≤ 2 ^ rem := Nat.two_pow_pos rem
        refine ⟨⟨hfa.of_le (by omega), hfS.of_le (by nlinarith)⟩, ?_⟩
        unfold rmqDoubleStep; rw [clientResult_bind_read, clientResult_pure]; linarith)
      hsig_end

/-- Admissibility of `rmqBlockSigProg`. -/
theorem validHistory_rmqBlockSigProg {w arrBase n b stkBase blk : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hn : 1 ≤ n)
    (harr : arrBase + n ≤ s.frontier) (hstk : stkBase + b ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqBlockSigProg (arrBase, n, b, stkBase, blk))) := by
  unfold rmqBlockSigProg; dsimp only
  have hpush : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) b (0, 0, 0))) := by
    have haux : ∀ m (st : ℕ × ℕ × ℕ) (t : Memory.State),
        st.1 + m = b → st.2.1 ≤ st.1 → (∀ k < st.2.1, t.mem (stkBase + k) < st.1) →
        t.frontier = s.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) m st)) := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro st t hsum hspj hstk_lt hfrt
        have hpop_v : blk * b + st.1 < n → ∀ fuel (p : ℕ × ℕ × ℕ), p.1 ≤ st.2.1 →
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (boundedWhile (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
                  (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1))) fuel p)) := by
          intro hin fuel; induction fuel with
          | zero => intro _ _; exact validHistory_pure _ _ _
          | succ fuel ihf =>
            intro p hp1; unfold boundedWhile
            refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
            have hsv : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (rmqPopStep ((arrBase, stkBase, blk * b,
                  t.mem (arrBase + (blk * b + st.1))), p))) := by
              unfold rmqPopStep; dsimp only
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_ite (fun hp0 => ?_) (fun _ => validHistory_pure _ _ _)
              refine validHistory_read_bind (by omega) ?_
              have := hstk_lt (p.1 - 1) (by omega)
              exact validHistory_read_bind (by omega) (validHistory_ite
                (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
            refine validHistory_bind_step hsv ?_
            rw [rmqPopStep_state]
            have hnext : ((Memory.spec 0).clientResult t (rmqPopStep ((arrBase, stkBase, blk * b,
                t.mem (arrBase + (blk * b + st.1))), p))).1 ≤ st.2.1 := by
              unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
              split_ifs
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs <;> simp only [clientResult_pure] <;> omega
              · simp only [clientResult_pure]; omega
            exact ihf _ hnext
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (rmqSigPushStep ((arrBase, n, b, stkBase, blk), st))) := by
          unfold rmqSigPushStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite (fun hin => ?_) (fun _ => ?_)
          · refine validHistory_read_bind (by omega) ?_
            refine validHistory_bind_step (hpop_v hin (b + 1) (st.2.1, st.2.2, 1) le_rfl) ?_
            have hro := clientState_boundedWhile_eq_of
              (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
              (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1)))
              (fun _ u _ => rmqPopStep_state _ u) (b + 1) (st.2.1, st.2.2, 1) t
            have hbd := boundedWhile_invariant_of
              (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
              (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1)))
              (I := fun p _ => p.1 ≤ st.2.1)
              (fun p u hp _ => by
                unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
                split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read]
                  split_ifs <;> simp only [clientResult_pure] <;> omega
                · simp only [clientResult_pure]; omega)
              (b + 1) (st.2.1, st.2.2, 1) t le_rfl
            rw [hro]
            exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
          · exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        unfold rmqSigPushStep; dsimp only
        rw [clientState_bind_read, clientResult_bind_read]
        by_cases hin : blk * b + st.1 < n
        · rw [ite_eq_left hin, clientState_bind_read, clientResult_bind_read,
            clientState_bind, clientResult_bind]
          have hro := clientState_boundedWhile_eq_of
            (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
            (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1)))
            (fun _ u _ => rmqPopStep_state _ u) (b + 1) (st.2.1, st.2.2, 1) t
          have hbd := boundedWhile_invariant_of
            (guard := fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
            (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1)))
            (I := fun p _ => p.1 ≤ st.2.1)
            (fun p u hp _ => by
              unfold rmqPopStep; rw [clientResult_bind_read]; dsimp only
              split_ifs
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs <;> simp only [clientResult_pure] <;> omega
              · simp only [clientResult_pure]; omega)
            (b + 1) (st.2.1, st.2.2, 1) t le_rfl
          rw [hro, clientState_bind_write, clientState_pure, clientResult_bind_write,
            clientResult_pure]
          refine ih _ _ (by dsimp only; omega) (by dsimp only; omega) (fun k hk => ?_) hfrt
          dsimp only at hk ⊢
          set p := (Memory.spec 0).clientResult t (boundedWhile
            (fun (_ : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0) rmqPopStep
            (arrBase, stkBase, blk * b, t.mem (arrBase + (blk * b + st.1)))
            (b + 1) (st.2.1, st.2.2, 1))
          rcases eq_or_ne k p.1 with rfl | hne
          · rw [Function.update_self]; omega
          · rw [Function.update_of_ne (by omega)]; have := hstk_lt k (by omega); omega
        · rw [ite_eq_right hin, clientState_bind_write, clientState_pure,
            clientResult_bind_write, clientResult_pure]
          refine ih _ _ (by dsimp only; omega) (by dsimp only; omega) (fun k hk => ?_) hfrt
          dsimp only at hk ⊢
          rcases eq_or_ne k st.2.1 with rfl | hne
          · rw [Function.update_self]; omega
          · rw [Function.update_of_ne (by omega)]; have := hstk_lt k (by omega); omega
    exact haux b (0, 0, 0) s (Nat.zero_add _) le_rfl (fun _ h => absurd h (Nat.not_lt_zero _)) rfl
  refine validHistory_bind_step hpush ?_
  have hfr1 : ((Memory.spec 0).clientState s
      (iterate rmqSigPushStep (arrBase, n, b, stkBase, blk) b (0, 0, 0))).frontier = s.frontier :=
    frontier_iterate_eq_of rmqSigPushStep _ (fun st t => by
      unfold rmqSigPushStep; rw [clientState_bind_read]; dsimp only
      split_ifs
      · rw [clientState_bind_read, clientState_bind]
        rw [clientState_boundedWhile_eq_of _ _ _ (fun _ u _ => rmqPopStep_state _ u)]
        rw [clientState_bind_write, clientState_pure]
      · rw [clientState_bind_write, clientState_pure]) b (0, 0, 0) s
  have hdrain_v : ∀ m acc (t : Memory.State), t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate rmqDoubleStep arrBase m acc)) := by
    intro m; induction m with
    | zero => intro _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro acc t hfrt
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (rmqDoubleStep (arrBase, acc))) :=
        validHistory_read_bind (by omega) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv ?_
      have hs : (Memory.spec 0).clientState t (rmqDoubleStep (arrBase, acc)) = t := by
        unfold rmqDoubleStep; rw [clientState_bind_read, clientState_pure]
      rw [hs]; exact ih _ t hfrt
  exact hdrain_v _ _ _ hfr1


end Papers.arxiv_1810_02099
