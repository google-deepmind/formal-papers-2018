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

public import Papers.arxiv_1810_02099.WordRAM.DSUMath

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Primitives for Micro-Macro DSU Interval Painting (`DSUOps`)

Provides `initIdRangeProg`, `buildNextBitProg`, `dsuFindProg`, and `dsuUnionNextProg` with full
functional specifications, exact Word-RAM realizations, and admissibility proofs.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Subroutine 1: `initIdProg` (`arr[i] := i`) -/

private def initIdRangeStep (p : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let base := p.1.1; let i := p.2
  Memory.write (base + i) i
  pure (i + 1)

/-- Initializes `arr[base + i] := i` for `0 ≤ i < len`. -/
def initIdRangeProg (p : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate initIdRangeStep p p.2 0
  pure ()

/-- Functional specification of `initIdRangeProg`. -/
theorem initIdRangeProg_spec (base len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (initIdRangeProg (base, len))
    (∀ i < len, s'.mem (base + i) = i) ∧
    (∀ addr, (addr < base ∨ base + len ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (initIdRangeProg (base, len)) s ≤ len := by
  have hinv := iterate_invariant_of initIdRangeStep (base, len)
    (I := fun rem i t => i + rem = len ∧ (∀ j < i, t.mem (base + j) = j) ∧
      (∀ addr, (addr < base ∨ base + len ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem i t ⟨hsum, hdone, hpres, hfr⟩ => by
      unfold initIdRangeStep; dsimp only
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun j hj => ?_, fun addr ha => ?_, hfr⟩
      · dsimp only; by_cases hji : j = i
        · subst hji; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of initIdRangeStep 1 (base, len)
    (fun _ _ => by unfold initIdRangeStep; rw [memoryCost_bind', memoryCost_write, memoryCost_pure])
    len 0 s
  dsimp only
  unfold initIdRangeProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hi : (Memory.spec 0).clientResult s (iterate initIdRangeStep (base, len) len 0) = len := by
    have := hinv.1; omega
  rw [hi] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem initIdRangeStep_realizes :
    Realizes .exact initIdRangeStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.2 < p.1.2 ∧ Fits w (p.1.1 + p.1.2)) (fun _ _ => 0) := by
  unfold initIdRangeStep; realize []
  all_goals exact h.2.of_le (by omega)

/-- Exact Word-RAM realization of `initIdRangeProg`. -/
theorem initIdRangeProg_realizes :
    Realizes .exact initIdRangeProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w p _ => Fits w (p.1 + p.2)) (fun _ _ => 0) := by
  unfold initIdRangeProg; realize [initIdRangeStep_realizes]
  exact iterationSafe_of_stepInv _ _ w _ (fun rem i _ => i + rem = d.2)
    (fun rem i _ hsum => by
      dsimp only
      refine ⟨⟨by omega, h⟩, ?_⟩
      unfold initIdRangeStep; dsimp only
      rw [clientResult_bind_write, clientResult_pure]; omega) (Nat.zero_add _)

/-- Admissibility of `initIdRangeProg`. -/
theorem validHistory_initIdRangeProg {w base len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : base + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initIdRangeProg (base, len))) := by
  have haux : ∀ rem i t, i + rem = len → Memory.WellFormed w t → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate initIdRangeStep (base, len) rem i)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro i t hsum hwft hfrt
      have hvs : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (initIdRangeStep ((base, len), i))) := by
        unfold initIdRangeStep; dsimp only
        exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hvs ?_
      have hwft' := wellFormed_clientState hwft hvs
      unfold initIdRangeStep; dsimp only
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ih (i + 1) _ (by omega) hwft' hfrt
  unfold initIdRangeProg
  exact validHistory_bind_step (haux len 0 s (Nat.zero_add _) hwf rfl) (validHistory_pure _ _ _)

/-! ### Subroutine 2: `buildNextBitProg` (`O(P * b) = O(n)`) -/

private def nextBitInnerStep (p : ((ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let powBase := p.1.1.1; let tblBase := p.1.1.2.1; let b := p.1.1.2.2
  let mask := p.1.2; let step := p.2
  let off := b - 1 - step
  let p2 ← Memory.read (powBase + off)
  let bit := (mask / p2) % 2
  if bit = 1 then do
    Memory.write (tblBase + mask * b + off) off
    pure (step + 1)
  else if step = 0 then do
    Memory.write (tblBase + mask * b + off) b
    pure (step + 1)
  else do
    let nxt ← Memory.read (tblBase + mask * b + off + 1)
    Memory.write (tblBase + mask * b + off) nxt
    pure (step + 1)

private def nextBitOuterStep (p : ((ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let powBase := p.1.1.1; let tblBase := p.1.1.2.1; let b := p.1.1.2.2
  let mask := p.2
  let _ ← iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0
  pure (mask + 1)

/-- Builds the `nextBit[mask * b + off]` table for `mask < P`, `off < b` in `≤ 3 * P * b` memory
operations. -/
def buildNextBitProg (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate nextBitOuterStep p p.2 0
  pure ()

private theorem nextBitInner_spec {powBase tblBase b mask : ℕ} {s : Memory.State}
    (hb : 1 ≤ b) (hdisj : powBase + b ≤ tblBase + mask * b ∨ tblBase + mask * b + b ≤ powBase)
    (hpow : ∀ r < b, s.mem (powBase + r) = 2 ^ r) :
    let s' := (Memory.spec 0).clientState s
      (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0)
    (∀ off < b, s'.mem (tblBase + mask * b + off) = nextBitVal b mask off) ∧
    (∀ addr, (addr < tblBase + mask * b ∨ tblBase + mask * b + b ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0) s ≤ 3 * b := by
  have hinv := iterate_invariant_of nextBitInnerStep ((powBase, tblBase, b), mask)
    (I := fun rem step t => step + rem = b ∧
      (∀ k < step, t.mem (tblBase + mask * b + (b - 1 - k)) = nextBitVal b mask (b - 1 - k)) ∧
      (∀ addr, (addr < tblBase + mask * b ∨ tblBase + mask * b + b ≤ addr) →
        t.mem addr = s.mem addr) ∧ t.frontier = s.frontier)
    (fun rem step t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hst : step < b := by omega
      set off := b - 1 - step
      have hoff : off < b := by omega
      have hp2 : t.mem (powBase + off) = 2 ^ off :=
        (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hpow off hoff)
      unfold nextBitInnerStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hp2]
      have hrec := nextBitVal_rec (b := b) (mask := mask) (off := off) hoff
      by_cases hbit : (mask / 2 ^ off) % 2 = 1
      · rw [ite_eq_left hbit, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        rw [ite_eq_left hbit] at hrec
        refine ⟨by omega, fun k hk => ?_, fun addr ha => ?_, hfr⟩
        · dsimp only; by_cases hks : k = step
          · subst hks; rw [Function.update_self]; exact hrec.symm
          · rw [Function.update_of_ne (by omega)]; exact hdone k (by omega)
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
      · rw [ite_eq_right hbit]; rw [ite_eq_right hbit] at hrec
        by_cases hs0 : step = 0
        · rw [ite_eq_left hs0, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          have ho1 : off + 1 = b := by omega
          rw [ite_eq_left ho1] at hrec
          refine ⟨by omega, fun k hk => ?_, fun addr ha => ?_, hfr⟩
          · dsimp only; have hk0 : k = 0 := by omega
            subst hk0; subst hs0; rw [Function.update_self]; exact hrec.symm
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
        · rw [ite_eq_right hs0]
          have ho1 : off + 1 ≠ b := by omega
          rw [ite_eq_right ho1] at hrec
          have hprev : t.mem (tblBase + mask * b + off + 1) = nextBitVal b mask (off + 1) := by
            have hd := hdone (step - 1) (by omega)
            have heq : b - 1 - (step - 1) = off + 1 := by omega
            rw [heq] at hd
            simpa [Nat.add_assoc] using hd
          rw [clientResult_bind_read, clientState_bind_read, hprev,
            clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          refine ⟨by omega, fun k hk => ?_, fun addr ha => ?_, hfr⟩
          · dsimp only; by_cases hks : k = step
            · subst hks; rw [Function.update_self]; exact hrec.symm
            · rw [Function.update_of_ne (by omega)]; exact hdone k (by omega)
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha)
    (n := b) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of nextBitInnerStep 3 ((powBase, tblBase, b), mask)
    (fun step t => by
      unfold nextBitInnerStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]) b 0 s
  dsimp only
  have hst : (Memory.spec 0).clientResult s
      (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0) = b := by
    have := hinv.1; omega
  rw [hst] at hinv
  refine ⟨fun off hoff => ?_, hinv.2.2.1, hinv.2.2.2, by omega⟩
  have hd := hinv.2.1 (b - 1 - off) (by omega)
  have heq : b - 1 - (b - 1 - off) = off := by omega
  rwa [heq] at hd

/-- Functional specification of `buildNextBitProg`. -/
theorem buildNextBitProg_spec {powBase tblBase b P : ℕ} {s : Memory.State}
    (hb : 1 ≤ b) (hdisj : powBase + b ≤ tblBase ∨ tblBase + P * b ≤ powBase)
    (hpow : ∀ r < b, s.mem (powBase + r) = 2 ^ r) :
    let s' := (Memory.spec 0).clientState s (buildNextBitProg ((powBase, tblBase, b), P))
    (∀ mask < P, ∀ off < b, s'.mem (tblBase + mask * b + off) = nextBitVal b mask off) ∧
    (∀ addr, (addr < tblBase ∨ tblBase + P * b ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (buildNextBitProg ((powBase, tblBase, b), P)) s ≤ 3 * (P * b) := by
  have hinv := iterate_invariant_of nextBitOuterStep ((powBase, tblBase, b), P)
    (I := fun rem mask t => mask + rem = P ∧
      (∀ m' < mask, ∀ off < b, t.mem (tblBase + m' * b + off) = nextBitVal b m' off) ∧
      (∀ addr, (addr < tblBase ∨ tblBase + P * b ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem mask t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hm_lt : mask < P := by omega
      have hmb_le : (mask + 1) * b ≤ P * b := Nat.mul_le_mul_right b (by omega)
      have hmb_eq : (mask + 1) * b = mask * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have hpow_t : ∀ r < b, t.mem (powBase + r) = 2 ^ r := fun r hr =>
        (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hpow r hr)
      have hin := nextBitInner_spec (powBase := powBase) (tblBase := tblBase) (mask := mask)
        hb (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        hpow_t
      dsimp only at hin
      unfold nextBitOuterStep; dsimp only
      rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun m' hm' off hoff => ?_, fun addr ha => ?_, hin.2.2.1.trans hfr⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm') with rfl | hlt
        · exact hin.1 off hoff
        · have hle_m' : (m' + 1) * b ≤ mask * b := Nat.mul_le_mul_right b (by omega)
          have : (m' + 1) * b = m' * b + b := by rw [Nat.add_mul, Nat.one_mul]
          rw [hin.2.1 _ (by omega)]
          exact hdone m' hlt off hoff
      · rw [hin.2.1 addr (by omega)]
        exact hpres addr ha)
    (n := P) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost : memoryCost (iterate nextBitOuterStep ((powBase, tblBase, b), P) P 0) s ≤
      3 * (P * b) := by
    have haux : ∀ rem mask t, mask + rem = P →
        (∀ r < b, t.mem (powBase + r) = 2 ^ r) →
        memoryCost (iterate nextBitOuterStep ((powBase, tblBase, b), P) rem mask) t ≤
          rem * (3 * b) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _; simp only [iterate, memoryCost_pure]; exact Nat.zero_le _
      | succ rem ih =>
        intro mask t hsum hpt
        have hm_lt : mask < P := by omega
        have hmb_le : (mask + 1) * b ≤ P * b := Nat.mul_le_mul_right b (by omega)
        have hmb_eq : (mask + 1) * b = mask * b + b := by rw [Nat.add_mul, Nat.one_mul]
        have hin := nextBitInner_spec (powBase := powBase) (tblBase := tblBase) (mask := mask)
          hb (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          hpt
        dsimp only at hin
        change memoryCost ((nextBitOuterStep (((powBase, tblBase, b), P), mask)) >>=
          iterate nextBitOuterStep ((powBase, tblBase, b), P) rem) t ≤ _
        rw [memoryCost_bind']
        have hc_step :
            memoryCost (nextBitOuterStep (((powBase, tblBase, b), P), mask)) t ≤ 3 * b := by
          unfold nextBitOuterStep; dsimp only
          rw [memoryCost_bind', memoryCost_pure]; omega
        have hres : (Memory.spec 0).clientResult t
            (nextBitOuterStep (((powBase, tblBase, b), P), mask)) = mask + 1 := by
          unfold nextBitOuterStep; dsimp only; rw [clientResult_bind, clientResult_pure]
        have hst : (Memory.spec 0).clientState t
            (nextBitOuterStep (((powBase, tblBase, b), P), mask)) =
            (Memory.spec 0).clientState t
              (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0) := by
          unfold nextBitOuterStep; dsimp only; rw [clientState_bind, clientState_pure]
        rw [hres, hst]
        have hpt' : ∀ r < b, ((Memory.spec 0).clientState t
            (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0)).mem (powBase + r) =
            2 ^ r := fun r hr =>
          (hin.2.1 _ (by rcases hdisj with h | h <;> omega)).trans (hpt r hr)
        have hih := ih (mask + 1) _ (by omega) hpt'
        have : (rem + 1) * (3 * b) = 3 * b + rem * (3 * b) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
    have h := haux P 0 s (Nat.zero_add _) hpow
    have : P * (3 * b) = 3 * (P * b) := by ring
    omega
  dsimp only
  unfold buildNextBitProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hm : (Memory.spec 0).clientResult s
      (iterate nextBitOuterStep ((powBase, tblBase, b), P) P 0) = P := by
    have := hinv.1; omega
  rw [hm] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem nextBitInnerStep_realizes :
    Realizes .exact nextBitInnerStep (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let powBase := p.1.1.1; let tblBase := p.1.1.2.1; let b := p.1.1.2.2
        let mask := p.1.2; let step := p.2
        step < b ∧ 0 < s.mem (powBase + (b - 1 - step)) ∧
        Fits w (powBase + b) ∧ Fits w (tblBase + (mask + 1) * b) ∧ Fits w 2)
      (fun _ _ => 0) := by
  unfold nextBitInnerStep
  realize []
  all_goals
    obtain ⟨hst, hpos, hfp, hft, hf2⟩ := h
    have hmul : (d.1.2 + 1) * d.1.1.2.2 = d.1.2 * d.1.1.2.2 + d.1.1.2.2 := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmask_le : d.1.2 ≤ d.1.2 * d.1.1.2.2 := Nat.le_mul_of_pos_right _ (by omega)
    first
      | exact hf2.of_le (by omega)
      | exact hfp.of_le (by omega)
      | exact hft.of_le (by omega)
      | omega

private theorem nextBitOuterStep_realizes :
    Realizes .exact nextBitOuterStep (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let powBase := p.1.1.1; let tblBase := p.1.1.2.1; let b := p.1.1.2.2
        let P := p.1.2; let mask := p.2
        1 ≤ b ∧ mask < P ∧
        (powBase + b ≤ tblBase ∨ tblBase + P * b ≤ powBase) ∧
        (∀ r < b, s.mem (powBase + r) = 2 ^ r) ∧
        Fits w (powBase + b) ∧ Fits w (tblBase + P * b) ∧ Fits w 2)
      (fun _ _ => 0) := by
  unfold nextBitOuterStep
  realize [nextBitInnerStep_realizes]
  all_goals
    obtain ⟨hb, hm, hdisj, hpow, hfp, hft, hf2⟩ := h
    have hmb_le : (d.2 + 1) * d.1.1.2.2 ≤ d.1.2 * d.1.1.2.2 := Nat.mul_le_mul_right _ (by omega)
    have hmb_eq : (d.2 + 1) * d.1.1.2.2 = d.2 * d.1.1.2.2 + d.1.1.2.2 := by
      rw [Nat.add_mul, Nat.one_mul]
    have hm1_le : d.2 + 1 ≤ (d.2 + 1) * d.1.1.2.2 := Nat.le_mul_of_pos_right _ hb
    try first
      | exact hft.of_le (by omega)
      | omega
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem step t => step + rem = d.1.1.2.2 ∧
      (∀ addr, (addr < d.1.1.2.1 + d.2 * d.1.1.2.2 ∨
        d.1.1.2.1 + d.2 * d.1.1.2.2 + d.1.1.2.2 ≤ addr) → t.mem addr = s.mem addr))
    (fun rem step t ⟨hsum, hpres⟩ => by
      have hst : step < d.1.1.2.2 := by omega
      have hp2 : t.mem (d.1.1.1 + (d.1.1.2.2 - 1 - step)) = 2 ^ (d.1.1.2.2 - 1 - step) :=
        (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hpow _ (by omega))
      refine ⟨⟨hst, by rw [hp2]; exact Nat.two_pow_pos _, hfp,
        hft.of_le (by dsimp only; omega), hf2⟩, ?_⟩
      unfold nextBitInnerStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        exact ⟨by omega, fun addr ha => by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha⟩
      · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        exact ⟨by omega, fun addr ha => by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha⟩
      · rw [clientResult_bind_read, clientState_bind_read,
          clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        exact ⟨by omega, fun addr ha => by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha⟩)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

/-- Exact Word-RAM realization of `buildNextBitProg`. -/
theorem buildNextBitProg_realizes :
    Realizes .exact buildNextBitProg (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let powBase := p.1.1; let tblBase := p.1.2.1; let b := p.1.2.2; let P := p.2
        1 ≤ b ∧ (powBase + b ≤ tblBase ∨ tblBase + P * b ≤ powBase) ∧
        (∀ r < b, s.mem (powBase + r) = 2 ^ r) ∧
        Fits w (powBase + b) ∧ Fits w (tblBase + P * b) ∧ Fits w (P + 1) ∧ Fits w 2)
      (fun p _ => p.2) := by
  unfold buildNextBitProg
  realize [nextBitOuterStep_realizes]
  · obtain ⟨hb, hdisj, hpow, hfp, hft, _, hf2⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem mask t => mask + rem = d.2 ∧
        (∀ addr, (addr < d.1.2.1 ∨ d.1.2.1 + d.2 * d.1.2.2 ≤ addr) → t.mem addr = s.mem addr))
      (fun rem mask t ⟨hsum, hpres⟩ => by
        have hm : mask < d.2 := by omega
        have hmb_le : (mask + 1) * d.1.2.2 ≤ d.2 * d.1.2.2 := Nat.mul_le_mul_right _ (by omega)
        have hmb_eq : (mask + 1) * d.1.2.2 = mask * d.1.2.2 + d.1.2.2 := by
          rw [Nat.add_mul, Nat.one_mul]
        have hpt : ∀ r < d.1.2.2, t.mem (d.1.1 + r) = 2 ^ r := fun r hr =>
          (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hpow r hr)
        refine ⟨⟨hb, hm, hdisj, hpt, hfp, hft, hf2⟩, ?_⟩
        have hin := nextBitInner_spec (powBase := d.1.1) (tblBase := d.1.2.1) (mask := mask)
          hb (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]) hpt
        dsimp only at hin
        unfold nextBitOuterStep; dsimp only
        rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        exact ⟨by omega, fun addr ha => (hin.2.1 addr (by omega)).trans (hpres addr ha)⟩)
      ⟨Nat.zero_add _, fun _ _ => rfl⟩
  · dsimp only; rw [iterationWork_zero]

/-- Admissibility of `buildNextBitProg`. -/
theorem validHistory_buildNextBitProg {w powBase tblBase b P : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hb : 1 ≤ b)
    (hdisj : powBase + b ≤ tblBase ∨ tblBase + P * b ≤ powBase)
    (hpow : ∀ r < b, s.mem (powBase + r) = 2 ^ r)
    (hp_fr : powBase + b ≤ s.frontier) (ht_fr : tblBase + P * b ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildNextBitProg ((powBase, tblBase, b), P))) := by
  have haux : ∀ rem mask t, mask + rem = P → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr, (addr < tblBase ∨ tblBase + P * b ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate nextBitOuterStep ((powBase, tblBase, b), P) rem mask)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro mask t hsum hwft hfrt hpres
      have hm : mask < P := by omega
      have hmb_le : (mask + 1) * b ≤ P * b := Nat.mul_le_mul_right _ (by omega)
      have hmb_eq : (mask + 1) * b = mask * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have hpt : ∀ r < b, t.mem (powBase + r) = 2 ^ r := fun r hr =>
        (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hpow r hr)
      have hv_in : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate nextBitInnerStep ((powBase, tblBase, b), mask) b 0)) := by
        have hin_aux : ∀ rem' step u, step + rem' = b → Memory.WellFormed w u →
            u.frontier = s.frontier →
            (∀ addr, (addr < tblBase + mask * b ∨ tblBase + mask * b + b ≤ addr) →
              u.mem addr = t.mem addr) →
            (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u
                (iterate nextBitInnerStep ((powBase, tblBase, b), mask) rem' step)) := by
          intro rem'; induction rem' with
          | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
          | succ rem' ih' =>
            intro step u hsum' hwfu hfru hpres'
            have hv_s : (Memory.spec w).ValidHistory u
                ((Memory.spec w).clientHistory u
                  (nextBitInnerStep (((powBase, tblBase, b), mask), step))) := by
              unfold nextBitInnerStep; dsimp only
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_ite
                (fun _ => validHistory_write_bind (by omega)
                  (hwfu.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _))
                (fun _ => validHistory_ite
                  (fun _ => validHistory_write_bind (by omega)
                    (hwfu.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _))
                  (fun hs0 => validHistory_read_bind (by omega)
                    (validHistory_write_bind (by omega) (hwfu.mem_fits _)
                      (validHistory_pure _ _ _))))
            refine validHistory_bind_step hv_s ?_
            have hwfu' := wellFormed_clientState hwfu hv_s
            unfold nextBitInnerStep at hwfu' ⊢; dsimp only at hwfu' ⊢
            rw [clientResult_bind_read]
            rw [clientState_bind_read] at hwfu' ⊢
            split_ifs at hwfu' ⊢
            · rw [clientResult_bind_write, clientResult_pure]
              rw [clientState_bind_write, clientState_pure] at hwfu' ⊢
              exact ih' (step + 1) _ (by omega) hwfu' hfru fun addr ha => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres' addr ha
            · rw [clientResult_bind_write, clientResult_pure]
              rw [clientState_bind_write, clientState_pure] at hwfu' ⊢
              exact ih' (step + 1) _ (by omega) hwfu' hfru fun addr ha => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres' addr ha
            · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
              rw [clientState_bind_read, clientState_bind_write, clientState_pure] at hwfu' ⊢
              exact ih' (step + 1) _ (by omega) hwfu' hfru fun addr ha => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres' addr ha
        exact hin_aux b 0 t (Nat.zero_add _) hwft hfrt (fun _ _ => rfl)
      have hv_out : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (nextBitOuterStep (((powBase, tblBase, b), P), mask))) :=
        validHistory_bind_step hv_in (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_out ?_
      have hwft' := wellFormed_clientState hwft hv_out
      have hin := nextBitInner_spec (powBase := powBase) (tblBase := tblBase) (mask := mask)
        hb (by rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]) hpt
      dsimp only at hin
      unfold nextBitOuterStep at hwft' ⊢; dsimp only at hwft' ⊢
      rw [clientResult_bind, clientResult_pure]
      rw [clientState_bind, clientState_pure] at hwft' ⊢
      exact ih (mask + 1) _ (by omega) hwft' (hin.2.2.1.trans hfrt) fun addr ha =>
        (hin.2.1 addr (by omega)).trans (hpres addr ha)
  unfold buildNextBitProg
  exact validHistory_bind_step (haux P 0 s (Nat.zero_add _) hwf rfl (fun _ _ => rfl))
    (validHistory_pure _ _ _)

/-! ### Subroutine 3: Path-Halving `dsuFindProg` and Union-by-Rank `dsuUnionProg` -/

/-- One path-halving step for `dsuFindProg`. -/
def dsuFindStep (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let parBase := p.1.1; let cur := p.2.1
  let par ← Memory.read (parBase + cur)
  if par = cur then
    pure (cur, 0)
  else do
    let gp ← Memory.read (parBase + par)
    if gp = par then
      pure (par, 0)
    else do
      Memory.write (parBase + cur) gp
      pure (gp, 1)

/-- Path-halving `find(u)` on `M + 1` nodes with fuel `K + 1`. -/
def dsuFindProg (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let K := p.1.2.2
  let res ← boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep p.1 (K + 1) (p.2, 1)
  pure res.1

/-- Functional specification and potential-bounded cost of `dsuFindProg`. -/
theorem dsuFindProg_spec {parBase M K u : ℕ} {micro rk rm : ℕ → ℕ} {s : Memory.State}
    (hinv : DSUInv M K micro (fun j => s.mem (parBase + j)) rk rm) (hu : u ≤ M) :
    let prog := dsuFindProg ((parBase, M, K), u)
    let r := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    r = dsuRoot (fun j => s.mem (parBase + j)) K u ∧
    DSUInv M K micro (fun j => s'.mem (parBase + j)) rk rm ∧
    (∀ v ≤ M, dsuRoot (fun j => s'.mem (parBase + j)) K v =
      dsuRoot (fun j => s.mem (parBase + j)) K v) ∧
    (∀ addr, (addr < parBase ∨ parBase + (M + 1) ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    dsuPot M K (fun j => s'.mem (parBase + j)) rk ≤
      dsuPot M K (fun j => s.mem (parBase + j)) rk ∧
    memoryCost prog s ≤
      3 * (dsuPot M K (fun j => s.mem (parBase + j)) rk -
           dsuPot M K (fun j => s'.mem (parBase + j)) rk) + 2 ∧
    whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
      (parBase, M, K) (K + 1) (u, 1) s ≤
      (dsuPot M K (fun j => s.mem (parBase + j)) rk -
       dsuPot M K (fun j => s'.mem (parBase + j)) rk) + 1 := by
  set par0 := fun j => s.mem (parBase + j)
  have haux : ∀ fuel cur t, cur ≤ M → K - rk cur + 1 ≤ fuel →
      DSUInv M K micro (fun j => t.mem (parBase + j)) rk rm →
      (∀ v ≤ M, dsuRoot (fun j => t.mem (parBase + j)) K v = dsuRoot par0 K v) →
      (∀ addr, (addr < parBase ∨ parBase + (M + 1) ≤ addr) → t.mem addr = s.mem addr) →
      t.frontier = s.frontier →
      let loop := boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep
        (parBase, M, K) fuel (cur, 1)
      let res := (Memory.spec 0).clientResult t loop
      let t' := (Memory.spec 0).clientState t loop
      res.1 = dsuRoot par0 K cur ∧ res.2 = 0 ∧
      DSUInv M K micro (fun j => t'.mem (parBase + j)) rk rm ∧
      (∀ v ≤ M, dsuRoot (fun j => t'.mem (parBase + j)) K v = dsuRoot par0 K v) ∧
      (∀ addr, (addr < parBase ∨ parBase + (M + 1) ≤ addr) → t'.mem addr = s.mem addr) ∧
      t'.frontier = s.frontier ∧
      dsuPot M K (fun j => t'.mem (parBase + j)) rk ≤
        dsuPot M K (fun j => t.mem (parBase + j)) rk ∧
      memoryCost loop t ≤
        3 * (dsuPot M K (fun j => t.mem (parBase + j)) rk -
             dsuPot M K (fun j => t'.mem (parBase + j)) rk) + 2 ∧
      whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
        (parBase, M, K) fuel (cur, 1) t ≤
        (dsuPot M K (fun j => t.mem (parBase + j)) rk -
         dsuPot M K (fun j => t'.mem (parBase + j)) rk) + 1 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ hle; omega
    | succ fuel ih =>
      intro cur t hcur hfuel ht hrt hpres hfr
      set parT := fun j => t.mem (parBase + j)
      have hbw : boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep
          (parBase, M, K) (fuel + 1) (cur, 1) =
          (dsuFindStep ((parBase, M, K), (cur, 1))) >>=
            (boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (parBase, M, K) fuel) := rfl
      dsimp only
      rw [hbw, clientResult_bind, clientState_bind, memoryCost_bind']
      unfold whileWork; rw [ite_eq_left (show (1 : ℕ) ≠ 0 from one_ne_zero)]
      by_cases h1 : parT cur = cur
      · have hsr : (Memory.spec 0).clientResult t (dsuFindStep ((parBase, M, K), (cur, 1))) =
            (cur, 0) := by
          unfold dsuFindStep; dsimp only
          rw [clientResult_bind_read, ite_eq_left h1, clientResult_pure]
        have hss : (Memory.spec 0).clientState t (dsuFindStep ((parBase, M, K), (cur, 1))) = t := by
          unfold dsuFindStep; dsimp only
          rw [clientState_bind_read, ite_eq_left h1, clientState_pure]
        have hmc : memoryCost (dsuFindStep ((parBase, M, K), (cur, 1))) t = 1 := by
          unfold dsuFindStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left h1, memoryCost_pure]
        rw [hsr, hss, hmc]
        have hdone_bw : boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep
            (parBase, M, K) fuel (cur, 0) = pure (cur, 0) := by cases fuel <;> simp [boundedWhile]
        have hdone_wk : whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
            (parBase, M, K) fuel (cur, 0) t = 0 := by cases fuel <;> simp [whileWork]
        rw [hdone_bw, hdone_wk, clientResult_pure, clientState_pure, memoryCost_pure]
        have hrc : dsuRoot par0 K cur = cur := by
          rw [← hrt cur hcur]; exact dsuRoot_of_fixed h1
        exact ⟨hrc.symm, rfl, ht, hrt, hpres, hfr, le_rfl, by omega, by omega⟩
      · set p := parT cur
        have hp_le : p ≤ M := ht.par_le cur hcur
        by_cases h2 : parT p = p
        · have hsr : (Memory.spec 0).clientResult t (dsuFindStep ((parBase, M, K), (cur, 1))) =
              (p, 0) := by
            unfold dsuFindStep; dsimp only
            rw [clientResult_bind_read, ite_eq_right h1, clientResult_bind_read, ite_eq_left h2,
              clientResult_pure]
          have hss :
              (Memory.spec 0).clientState t (dsuFindStep ((parBase, M, K), (cur, 1))) = t := by
            unfold dsuFindStep; dsimp only
            rw [clientState_bind_read, ite_eq_right h1, clientState_bind_read, ite_eq_left h2,
              clientState_pure]
          have hmc : memoryCost (dsuFindStep ((parBase, M, K), (cur, 1))) t = 2 := by
            unfold dsuFindStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
              ite_eq_right h1, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, ite_eq_left h2, memoryCost_pure]
          rw [hsr, hss, hmc]
          have hdone_bw : boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep
              (parBase, M, K) fuel (p, 0) = pure (p, 0) := by cases fuel <;> simp [boundedWhile]
          have hdone_wk : whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
              (parBase, M, K) fuel (p, 0) t = 0 := by cases fuel <;> simp [whileWork]
          rw [hdone_bw, hdone_wk, clientResult_pure, clientState_pure, memoryCost_pure]
          have hrc : dsuRoot par0 K cur = p := by
            rw [← hrt cur hcur, ← dsuRoot_par ht hcur]; exact dsuRoot_of_fixed h2
          exact ⟨hrc.symm, rfl, ht, hrt, hpres, hfr, le_rfl, by omega, by omega⟩
        · set gp := parT p
          have hgp_le : gp ≤ M := ht.par_le p hp_le
          have hrk1 := ht.rk_inc cur hcur h1
          have hrk2 := ht.rk_inc p hp_le h2
          have hrk_gp := ht.rk_le gp hgp_le
          dsimp only [p, gp] at hrk1 hrk2 hrk_gp
          have hsr : (Memory.spec 0).clientResult t (dsuFindStep ((parBase, M, K), (cur, 1))) =
              (gp, 1) := by
            unfold dsuFindStep; dsimp only
            rw [clientResult_bind_read, ite_eq_right h1, clientResult_bind_read, ite_eq_right h2,
              clientResult_bind_write, clientResult_pure]
          set t1 : Memory.State := ⟨Function.update t.mem (parBase + cur) gp, t.frontier⟩
          have hss :
              (Memory.spec 0).clientState t (dsuFindStep ((parBase, M, K), (cur, 1))) = t1 := by
            unfold dsuFindStep; dsimp only
            rw [clientState_bind_read, ite_eq_right h1, clientState_bind_read, ite_eq_right h2,
              clientState_bind_write, clientState_pure]
          have hmc : memoryCost (dsuFindStep ((parBase, M, K), (cur, 1))) t = 3 := by
            unfold dsuFindStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
              ite_eq_right h1, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, ite_eq_right h2, memoryCost_bind', memoryCost_write,
              memoryCost_pure]
          have hpar1_eq : (fun j => t1.mem (parBase + j)) = Function.update parT cur gp := by
            funext j; dsimp only [t1, parT]
            by_cases hj : j = cur
            · subst hj; simp [Function.update_self]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne hj]
          have ⟨ht1_inv, ht1_rt, ht1_pot⟩ := dsuInv_pathHalve ht hcur h1 h2
          rw [← hpar1_eq] at ht1_inv ht1_rt ht1_pot
          dsimp only [parT] at ht1_pot ⊢
          have hih := ih gp t1 hgp_le (by dsimp only [gp, p]; omega) ht1_inv
            (fun v hv => (ht1_rt v hv).trans (hrt v hv))
            (fun addr ha => by
              dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hpres addr ha)
            hfr
          dsimp only at hih
          rw [hsr, hss, hmc]
          have hgp_rt : dsuRoot par0 K gp = dsuRoot par0 K cur := by
            rw [← hrt gp hgp_le, ← hrt cur hcur]
            exact (dsuRoot_par ht hp_le).trans (dsuRoot_par ht hcur)
          have hpot_ih := hih.2.2.2.2.2.2.1
          have hmc_ih := hih.2.2.2.2.2.2.2.1
          have hwk_ih := hih.2.2.2.2.2.2.2.2
          refine ⟨hih.1.trans hgp_rt, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1,
            hih.2.2.2.2.2.1, le_trans hpot_ih (by omega), by omega, by omega⟩
  have h := haux (K + 1) u s hu (by omega) hinv (fun _ _ => rfl) (fun _ _ => rfl) rfl
  dsimp only at h
  dsimp only
  unfold dsuFindProg; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_pure]
  have hmc_le := h.2.2.2.2.2.2.2.1
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    by omega, h.2.2.2.2.2.2.2.2⟩

private theorem dsuFindStep_realizes :
    Realizes .exact dsuFindStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s =>
        let parBase := p.1.1; let M := p.1.2.1; let cur := p.2.1
        cur ≤ M ∧ s.mem (parBase + cur) ≤ M ∧ Fits w (parBase + M + 1))
      (fun _ _ => 0) := by
  unfold dsuFindStep; realize []
  all_goals
    obtain ⟨hcur, hp, hf⟩ := h
    exact hf.of_le (by omega)

/-- Exact Word-RAM realization of `dsuFindProg`. -/
theorem dsuFindProg_realizes :
    Realizes .exact dsuFindProg (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let parBase := p.1.1; let M := p.1.2.1; let K := p.1.2.2; let u := p.2
        u ≤ M ∧ (∃ micro rk rm, DSUInv M K micro (fun j => s.mem (parBase + j)) rk rm) ∧
        Fits w (parBase + M + 1) ∧ Fits w (K + 1))
      (fun p s => whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
        p.1 (p.1.2.2 + 1) (p.2, 1) s) := by
  unfold dsuFindProg
  realize [dsuFindStep_realizes]
  all_goals obtain ⟨hu, ⟨micro, rk, rm, hinv⟩, hfp, hfK⟩ := h
  · exact hfp.of_le (by omega)
  · intro _
    refine whileSafe_of_measure_pure
      (guard := fun _ (st : ℕ × ℕ) => st.2 ≠ 0) (body := dsuFindStep) _ w d.1
      (I := fun st t => st.1 ≤ d.1.2.1 ∧
        DSUInv d.1.2.1 d.1.2.2 micro (fun j => t.mem (d.1.1 + j)) rk rm)
      (rank := fun st _ => if st.2 = 0 then 0 else d.1.2.2 - rk st.1 + 1)
      (fun st _ _ hrank => by split_ifs at hrank; omega)
      (fun st t ⟨hcur, ht⟩ hg => by
        have hp_le : t.mem (d.1.1 + st.1) ≤ d.1.2.1 := ht.par_le st.1 hcur
        refine ⟨⟨hcur, hp_le, hfp⟩, ?_⟩
        unfold dsuFindStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases h1 : t.mem (d.1.1 + st.1) = st.1
        · rw [ite_eq_left h1, clientResult_pure, clientState_pure]
          exact ⟨⟨hcur, ht⟩, by dsimp only; split_ifs at * <;> omega⟩
        · rw [ite_eq_right h1, clientResult_bind_read, clientState_bind_read]
          by_cases h2 : t.mem (d.1.1 + t.mem (d.1.1 + st.1)) = t.mem (d.1.1 + st.1)
          · rw [ite_eq_left h2, clientResult_pure, clientState_pure]
            exact ⟨⟨hp_le, ht⟩, by dsimp only; split_ifs at * <;> omega⟩
          · rw [ite_eq_right h2, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            have hgp_le := ht.par_le _ hp_le
            have hrk1 := ht.rk_inc st.1 hcur h1
            have hrk2 := ht.rk_inc _ hp_le h2
            have hrk_gp := ht.rk_le _ hgp_le
            have ⟨ht', _, _⟩ := dsuInv_pathHalve ht hcur h1 h2
            have hpeq : (fun j => Function.update t.mem (d.1.1 + st.1)
                (t.mem (d.1.1 + t.mem (d.1.1 + st.1))) (d.1.1 + j)) =
                Function.update (fun j => t.mem (d.1.1 + j)) st.1
                  (t.mem (d.1.1 + t.mem (d.1.1 + st.1))) := by
              funext j; by_cases hj : j = st.1
              · subst hj; simp [Function.update_self]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne hj]
            rw [← hpeq] at ht'
            exact ⟨⟨hgp_le, ht'⟩, by dsimp only; split_ifs at *; omega⟩)
      (fuel := d.1.2.2 + 1) (a := (d.2, 1)) ⟨hu, hinv⟩ (by simp)

/-- Admissibility of `dsuFindProg`. -/
theorem validHistory_dsuFindProg {w parBase M K u : ℕ} {micro rk rm : ℕ → ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hinv : DSUInv M K micro (fun j => s.mem (parBase + j)) rk rm)
    (hu : u ≤ M) (hfr : parBase + M + 1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dsuFindProg ((parBase, M, K), u))) := by
  have haux : ∀ fuel st t, st.1 ≤ M → Memory.WellFormed w t → t.frontier = s.frontier →
      DSUInv M K micro (fun j => t.mem (parBase + j)) rk rm →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (parBase, M, K) fuel st)) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro st t hcur hwft hfrt ht
      rw [show boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (parBase, M, K)
        (fuel + 1) st = if st.2 ≠ 0 then
          (dsuFindStep ((parBase, M, K), st)).bind
            (boundedWhile (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (parBase, M, K) fuel)
        else pure st from rfl]
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      have hp_le := ht.par_le st.1 hcur
      have hv_s : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (dsuFindStep ((parBase, M, K), st))) := by
        unfold dsuFindStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => ?_
        refine validHistory_read_bind (by omega) ?_
        exact validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ =>
          validHistory_write_bind (by omega) (hwft.mem_fits _) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_s ?_
      have hwft' := wellFormed_clientState hwft hv_s
      unfold dsuFindStep at hwft' ⊢; dsimp only at hwft' ⊢
      rw [clientResult_bind_read]
      rw [clientState_bind_read] at hwft' ⊢
      by_cases h1 : t.mem (parBase + st.1) = st.1
      · rw [ite_eq_left h1] at hwft' ⊢
        rw [clientResult_pure]
        rw [clientState_pure] at hwft' ⊢
        exact ih _ _ hcur hwft' hfrt ht
      · rw [ite_eq_right h1] at hwft' ⊢
        rw [clientResult_bind_read]
        rw [clientState_bind_read] at hwft' ⊢
        by_cases h2 : t.mem (parBase + t.mem (parBase + st.1)) = t.mem (parBase + st.1)
        · rw [ite_eq_left h2] at hwft' ⊢
          rw [clientResult_pure]
          rw [clientState_pure] at hwft' ⊢
          exact ih _ _ hp_le hwft' hfrt ht
        · rw [ite_eq_right h2] at hwft' ⊢
          rw [clientResult_bind_write, clientResult_pure]
          rw [clientState_bind_write, clientState_pure] at hwft' ⊢
          have ⟨ht', _, _⟩ := dsuInv_pathHalve ht hcur h1 h2
          have hpeq : (fun j => Function.update t.mem (parBase + st.1)
              (t.mem (parBase + t.mem (parBase + st.1))) (parBase + j)) =
              Function.update (fun j => t.mem (parBase + j)) st.1
                (t.mem (parBase + t.mem (parBase + st.1))) := by
            funext j; by_cases hj : j = st.1
            · subst hj; simp [Function.update_self]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne hj]
          rw [← hpeq] at ht'
          exact ih _ _ (ht.par_le _ hp_le) hwft' hfrt ht'
  unfold dsuFindProg
  exact validHistory_bind_step (haux (K + 1) (u, 1) s hu hwf rfl hinv) (validHistory_pure _ _ _)

private def dsuUnionLinkProg (p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Memory.Prog Unit := do
  let parBase := p.1.1; let rkBase := p.1.2.1; let rmBase := p.1.2.2
  let r1 := p.2.1.1; let r2 := p.2.1.2
  let rk1 := p.2.2.1; let rk2 := p.2.2.2.1; let rm2 := p.2.2.2.2
  if rk1 < rk2 then do
    Memory.write (parBase + r1) r2
    Memory.write (rmBase + r2) rm2
  else if rk2 < rk1 then do
    Memory.write (parBase + r2) r1
    Memory.write (rmBase + r1) rm2
  else do
    Memory.write (parBase + r1) r2
    Memory.write (rkBase + r2) (rk2 + 1)
    Memory.write (rmBase + r2) rm2

private theorem dsuUnionLinkProg_realizes :
    Realizes .exact dsuUnionLinkProg
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w p _ =>
        let parBase := p.1.1; let rkBase := p.1.2.1; let rmBase := p.1.2.2
        let r1 := p.2.1.1; let r2 := p.2.1.2; let rk2 := p.2.2.2.1
        Fits w (parBase + r1) ∧ Fits w (parBase + r2) ∧ Fits w (rkBase + r2) ∧
        Fits w (rmBase + r1) ∧ Fits w (rmBase + r2) ∧ Fits w (rk2 + 1))
      (fun _ _ => 0) := by
  unfold dsuUnionLinkProg
  realize []
  all_goals
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

/-- Unions full block `blk` with `blk + 1` after `micro[blk]` has just been set to `0`. -/
def dsuUnionNextProg (p : DSUPaintMeta × ℕ) : Memory.Prog Unit := do
  let m := p.1; let blk := p.2
  let r1 ← dsuFindProg ((m.parBase, m.M, m.K), blk)
  let r2 ← dsuFindProg ((m.parBase, m.M, m.K), blk + 1)
  let rk1 ← Memory.read (m.rkBase + r1)
  let rk2 ← Memory.read (m.rkBase + r2)
  let rm2 ← Memory.read (m.rmBase + r2)
  dsuUnionLinkProg ((m.parBase, m.rkBase, m.rmBase), ((r1, r2), (rk1, rk2, rm2)))


private theorem dsuUnionLinkProg_spec {m : DSUPaintMeta} {blk r1 r2 : ℕ}
    {s s2 : Memory.State}
    (hdsu2 : DSUInv m.M m.K (fun j => s.mem (m.microBase + j)) (fun j => s2.mem (m.parBase + j))
      (fun j => s.mem (m.rkBase + j)) (fun j => s.mem (m.rmBase + j)))
    (hK : Nat.log 2 (m.M + 1) ≤ m.K) (hblk : blk < m.M) (hnz : s.mem (m.microBase + blk) ≠ 0)
    (hr1_eq : r1 = dsuRoot (fun j => s2.mem (m.parBase + j)) m.K blk)
    (hr2_eq : r2 = dsuRoot (fun j => s2.mem (m.parBase + j)) m.K (blk + 1))
    (hd_prk : Disj m.parBase (m.M + 1) m.rkBase (m.M + 1))
    (hd_prm : Disj m.parBase (m.M + 1) m.rmBase (m.M + 1))
    (hd_rkrm : Disj m.rkBase (m.M + 1) m.rmBase (m.M + 1))
    (hs2_rk : ∀ j ≤ m.M, s2.mem (m.rkBase + j) = s.mem (m.rkBase + j))
    (hs2_rm : ∀ j ≤ m.M, s2.mem (m.rmBase + j) = s.mem (m.rmBase + j)) :
    let prog := dsuUnionLinkProg ((m.parBase, m.rkBase, m.rmBase),
      ((r1, r2), (s.mem (m.rkBase + r1), s.mem (m.rkBase + r2), s.mem (m.rmBase + r2))))
    let s' := (Memory.spec 0).clientState s2 prog
    DSUInv m.M m.K (Function.update (fun j => s.mem (m.microBase + j)) blk 0)
      (fun j => s'.mem (m.parBase + j)) (fun j => s'.mem (m.rkBase + j))
      (fun j => s'.mem (m.rmBase + j)) ∧
    (∀ addr,
      (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
      (addr < m.rkBase ∨ m.rkBase + (m.M + 1) ≤ addr) →
      (addr < m.rmBase ∨ m.rmBase + (m.M + 1) ≤ addr) → s'.mem addr = s2.mem addr) ∧
    s'.frontier = s2.frontier ∧
    memDsuPot m s' ≤ dsuPot m.M m.K (fun j => s2.mem (m.parBase + j))
      (fun j => s.mem (m.rkBase + j)) ∧
    memoryCost prog s2 ≤ 3 := by
  have hr1_le : r1 ≤ m.M := hr1_eq ▸ dsuRoot_le hdsu2 (by omega)
  have hr2_le : r2 ≤ m.M := hr2_eq ▸ dsuRoot_le hdsu2 (by omega)
  have hun := dsuInv_clear_and_union hdsu2 hK hblk hnz
  dsimp only at hun
  rw [← hr1_eq, ← hr2_eq] at hun
  dsimp only; unfold dsuUnionLinkProg; dsimp only
  split_ifs at hun ⊢ with hcmp1 hcmp2
  · rw [clientState_bind_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_write]
    set s' : Memory.State := ⟨Function.update (Function.update s2.mem (m.parBase + r1) r2)
      (m.rmBase + r2) (s.mem (m.rmBase + r2)), s2.frontier⟩
    have hpar' : ∀ j ≤ m.M, s'.mem (m.parBase + j) =
        Function.update (fun j => s2.mem (m.parBase + j)) r1 r2 j := fun j hj => by
      dsimp only [s']; rw [Function.update_of_ne (by rcases hd_prm with h | h <;> omega)]
      by_cases hjr : j = r1
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hjr]
    have hrk' : ∀ j ≤ m.M, s'.mem (m.rkBase + j) = s.mem (m.rkBase + j) := fun j hj => by
      dsimp only [s']
      rw [Function.update_of_ne (by rcases hd_rkrm with h | h <;> omega),
        Function.update_of_ne (by rcases hd_prk with h | h <;> omega), hs2_rk j hj]
    have hrm' : ∀ j ≤ m.M, s'.mem (m.rmBase + j) =
        Function.update (fun j => s.mem (m.rmBase + j)) r2 (s.mem (m.rmBase + r2)) j := by
      intro j hj; dsimp only [s']
      by_cases hjr : j = r2
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hd_prm with h | h <;> omega),
          Function.update_of_ne hjr, hs2_rm j hj]
    refine ⟨dsuInv_congr hun.2.1 (fun _ _ => rfl) hpar' hrk' hrm',
      fun addr h1' _ h3' => by
        dsimp only [s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
      rfl, by
        rw [show memDsuPot m s' = _ from dsuPot_congr hun.2.1.par_le hpar' hrk']; exact hun.2.2,
      by omega⟩
  · rw [clientState_bind_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_write]
    set s' : Memory.State := ⟨Function.update (Function.update s2.mem (m.parBase + r2) r1)
      (m.rmBase + r1) (s.mem (m.rmBase + r2)), s2.frontier⟩
    have hpar' : ∀ j ≤ m.M, s'.mem (m.parBase + j) =
        Function.update (fun j => s2.mem (m.parBase + j)) r2 r1 j := fun j hj => by
      dsimp only [s']; rw [Function.update_of_ne (by rcases hd_prm with h | h <;> omega)]
      by_cases hjr : j = r2
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hjr]
    have hrk' : ∀ j ≤ m.M, s'.mem (m.rkBase + j) = s.mem (m.rkBase + j) := fun j hj => by
      dsimp only [s']
      rw [Function.update_of_ne (by rcases hd_rkrm with h | h <;> omega),
        Function.update_of_ne (by rcases hd_prk with h | h <;> omega), hs2_rk j hj]
    have hrm' : ∀ j ≤ m.M, s'.mem (m.rmBase + j) =
        Function.update (fun j => s.mem (m.rmBase + j)) r1 (s.mem (m.rmBase + r2)) j := by
      intro j hj; dsimp only [s']
      by_cases hjr : j = r1
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hd_prm with h | h <;> omega),
          Function.update_of_ne hjr, hs2_rm j hj]
    refine ⟨dsuInv_congr hun.2.1 (fun _ _ => rfl) hpar' hrk' hrm',
      fun addr h1' _ h3' => by
        dsimp only [s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
      rfl, by
        rw [show memDsuPot m s' = _ from dsuPot_congr hun.2.1.par_le hpar' hrk']; exact hun.2.2,
      by omega⟩
  · rw [clientState_bind_write, clientState_bind_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_write]
    set s' : Memory.State := ⟨Function.update
      (Function.update (Function.update s2.mem (m.parBase + r1) r2)
        (m.rkBase + r2) (s.mem (m.rkBase + r2) + 1))
      (m.rmBase + r2) (s.mem (m.rmBase + r2)), s2.frontier⟩
    have hpar' : ∀ j ≤ m.M, s'.mem (m.parBase + j) =
        Function.update (fun j => s2.mem (m.parBase + j)) r1 r2 j := fun j hj => by
      dsimp only [s']
      rw [Function.update_of_ne (by rcases hd_prm with h | h <;> omega),
        Function.update_of_ne (by rcases hd_prk with h | h <;> omega)]
      by_cases hjr : j = r1
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hjr]
    have hrk' : ∀ j ≤ m.M, s'.mem (m.rkBase + j) =
        Function.update (fun j => s.mem (m.rkBase + j)) r2 (s.mem (m.rkBase + r2) + 1) j := by
      intro j hj; dsimp only [s']
      rw [Function.update_of_ne (by rcases hd_rkrm with h | h <;> omega)]
      by_cases hjr : j = r2
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hd_prk with h | h <;> omega),
          Function.update_of_ne hjr, hs2_rk j hj]
    have hrm' : ∀ j ≤ m.M, s'.mem (m.rmBase + j) =
        Function.update (fun j => s.mem (m.rmBase + j)) r2 (s.mem (m.rmBase + r2)) j := by
      intro j hj; dsimp only [s']
      by_cases hjr : j = r2
      · subst hjr; simp [Function.update_self]
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hd_rkrm with h | h <;> omega),
          Function.update_of_ne (by rcases hd_prm with h | h <;> omega),
          Function.update_of_ne hjr, hs2_rm j hj]
    refine ⟨dsuInv_congr hun.2.1 (fun _ _ => rfl) hpar' hrk' hrm',
      fun addr h1' h2' h3' => by
        dsimp only [s']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)],
      rfl, by
        rw [show memDsuPot m s' = _ from dsuPot_congr hun.2.1.par_le hpar' hrk']; exact hun.2.2,
      by omega⟩

/-- Functional specification and potential-bounded cost of `dsuUnionNextProg`. -/
theorem dsuUnionNextProg_spec {m : DSUPaintMeta} {blk : ℕ} {s : Memory.State}
    (hdsu : DSUInv m.M m.K (fun j => s.mem (m.microBase + j)) (fun j => s.mem (m.parBase + j))
      (fun j => s.mem (m.rkBase + j)) (fun j => s.mem (m.rmBase + j)))
    (hK : Nat.log 2 (m.M + 1) ≤ m.K)
    (hd_mp : Disj m.microBase m.M m.parBase (m.M + 1))
    (hd_mrk : Disj m.microBase m.M m.rkBase (m.M + 1))
    (hd_mrm : Disj m.microBase m.M m.rmBase (m.M + 1))
    (hd_prk : Disj m.parBase (m.M + 1) m.rkBase (m.M + 1))
    (hd_prm : Disj m.parBase (m.M + 1) m.rmBase (m.M + 1))
    (hd_rkrm : Disj m.rkBase (m.M + 1) m.rmBase (m.M + 1))
    (hblk : blk < m.M) (hnz : s.mem (m.microBase + blk) ≠ 0) :
    let s0 : Memory.State := ⟨Function.update s.mem (m.microBase + blk) 0, s.frontier⟩
    let prog := dsuUnionNextProg (m, blk)
    let s' := (Memory.spec 0).clientState s0 prog
    DSUInv m.M m.K (fun j => s0.mem (m.microBase + j)) (fun j => s'.mem (m.parBase + j))
      (fun j => s'.mem (m.rkBase + j)) (fun j => s'.mem (m.rmBase + j)) ∧
    (∀ addr,
      (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
      (addr < m.rkBase ∨ m.rkBase + (m.M + 1) ≤ addr) →
      (addr < m.rmBase ∨ m.rmBase + (m.M + 1) ≤ addr) → s'.mem addr = s0.mem addr) ∧
    s'.frontier = s.frontier ∧
    memDsuPot m s' ≤ memDsuPot m s ∧
    memoryCost prog s0 ≤ 3 * (memDsuPot m s - memDsuPot m s') + 10 ∧
    whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
      (m.parBase, m.M, m.K) (m.K + 1) (blk, 1) s0 +
    whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
      (m.parBase, m.M, m.K) (m.K + 1) (blk + 1, 1)
      ((Memory.spec 0).clientState s0 (dsuFindProg ((m.parBase, m.M, m.K), blk))) ≤
      (memDsuPot m s - memDsuPot m s') + 2 := by
  dsimp only
  set s0 : Memory.State := ⟨Function.update s.mem (m.microBase + blk) 0, s.frontier⟩
  have hs0_par : ∀ j ≤ m.M, s0.mem (m.parBase + j) = s.mem (m.parBase + j) := fun j hj =>
    Function.update_of_ne (by rcases hd_mp with h | h <;> omega) _ _
  have hs0_rk : ∀ j ≤ m.M, s0.mem (m.rkBase + j) = s.mem (m.rkBase + j) := fun j hj =>
    Function.update_of_ne (by rcases hd_mrk with h | h <;> omega) _ _
  have hs0_rm : ∀ j ≤ m.M, s0.mem (m.rmBase + j) = s.mem (m.rmBase + j) := fun j hj =>
    Function.update_of_ne (by rcases hd_mrm with h | h <;> omega) _ _
  have hmic0_eq : ∀ j < m.M, s0.mem (m.microBase + j) =
      Function.update (fun j => s.mem (m.microBase + j)) blk 0 j := fun j hj => by
    dsimp only [s0]; by_cases hjb : j = blk
    · subst hjb; simp [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hjb]
  have hinv0 : DSUInv m.M m.K (fun j => s.mem (m.microBase + j))
      (fun j => s0.mem (m.parBase + j)) (fun j => s.mem (m.rkBase + j))
      (fun j => s.mem (m.rmBase + j)) :=
    dsuInv_congr hdsu (fun _ _ => rfl) hs0_par (fun _ _ => rfl) (fun _ _ => rfl)
  have hf1 := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := blk)
    (s := s0) hinv0 (by omega)
  dsimp only at hf1
  unfold dsuUnionNextProg; dsimp only
  rw [clientState_bind, memoryCost_bind']
  generalize hr1_def :
    (Memory.spec 0).clientResult s0 (dsuFindProg ((m.parBase, m.M, m.K), blk)) = r1
  generalize hs1_def :
    (Memory.spec 0).clientState s0 (dsuFindProg ((m.parBase, m.M, m.K), blk)) = s1
  rw [hr1_def, hs1_def] at hf1
  have hf2 := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := blk + 1)
    (s := s1) hf1.2.1 (by omega)
  dsimp only at hf2
  rw [clientState_bind, memoryCost_bind']
  generalize hr2_def : (Memory.spec 0).clientResult s1
    (dsuFindProg ((m.parBase, m.M, m.K), blk + 1)) = r2
  generalize hs2_def : (Memory.spec 0).clientState s1
    (dsuFindProg ((m.parBase, m.M, m.K), blk + 1)) = s2
  rw [hr2_def, hs2_def] at hf2
  have hs2_rk : ∀ j ≤ m.M, s2.mem (m.rkBase + j) = s.mem (m.rkBase + j) := fun j hj =>
    (hf2.2.2.2.1 _ (by rcases hd_prk with h | h <;> omega)).trans
      ((hf1.2.2.2.1 _ (by rcases hd_prk with h | h <;> omega)).trans
        (hs0_rk j hj))
  have hs2_rm : ∀ j ≤ m.M, s2.mem (m.rmBase + j) = s.mem (m.rmBase + j) := fun j hj =>
    (hf2.2.2.2.1 _ (by rcases hd_prm with h | h <;> omega)).trans
      ((hf1.2.2.2.1 _ (by rcases hd_prm with h | h <;> omega)).trans
        (hs0_rm j hj))
  have hr1_eq : r1 = dsuRoot (fun j => s2.mem (m.parBase + j)) m.K blk := by
    rw [hf2.2.2.1 blk (by omega), hf1.2.2.1 blk (by omega), hf1.1]
  have hr2_eq : r2 = dsuRoot (fun j => s2.mem (m.parBase + j)) m.K (blk + 1) := by
    rw [hf2.2.2.1 (blk + 1) (by omega), hf2.1]
  have hr1_le : r1 ≤ m.M := hr1_eq ▸ dsuRoot_le hf2.2.1 (by omega)
  have hr2_le : r2 ≤ m.M := hr2_eq ▸ dsuRoot_le hf2.2.1 (by omega)
  have hpot0 : dsuPot m.M m.K (fun j => s0.mem (m.parBase + j)) (fun j => s.mem (m.rkBase + j)) =
      memDsuPot m s :=
    dsuPot_eq_memDsuPot hdsu.par_le hs0_par (fun _ _ => rfl)
  have hlink := dsuUnionLinkProg_spec hf2.2.1 hK hblk hnz hr1_eq hr2_eq
    hd_prk hd_prm hd_rkrm hs2_rk hs2_rm
  dsimp only at hlink
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
    hs2_rk r1 hr1_le, hs2_rk r2 hr2_le, hs2_rm r2 hr2_le,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    hs2_rk r1 hr1_le, hs2_rk r2 hr2_le, hs2_rm r2 hr2_le]
  have hp0 := hf1.2.2.2.2.2.1; have hp1 := hf2.2.2.2.2.2.1; have hp2 := hlink.2.2.2.1
  have hc1 := hf1.2.2.2.2.2.2.1; have hc2 := hf2.2.2.2.2.2.2.1; have hcl := hlink.2.2.2.2
  have hw1 := hf1.2.2.2.2.2.2.2; have hw2 := hf2.2.2.2.2.2.2.2
  refine ⟨dsuInv_congr hlink.1 hmic0_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    fun addr h1' h2' h3' =>
      (hlink.2.1 addr h1' h2' h3').trans ((hf2.2.2.2.1 addr h1').trans (hf1.2.2.2.1 addr h1')),
    hlink.2.2.1.trans (hf2.2.2.2.2.1.trans hf1.2.2.2.2.1),
    by rw [← hpot0]; omega, by rw [← hpot0]; omega, by rw [← hpot0]; omega⟩

/-- Exact Word-RAM realization of `dsuUnionNextProg`. -/
theorem dsuUnionNextProg_realizes :
    Realizes .exact dsuUnionNextProg (WordEncoding.encode (α := DSUPaintMeta × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let m := p.1; let blk := p.2
        blk < m.M ∧
        (∃ micro, DSUInv m.M m.K micro (fun j => s.mem (m.parBase + j))
          (fun j => s.mem (m.rkBase + j)) (fun j => s.mem (m.rmBase + j))) ∧
        Disj m.parBase (m.M + 1) m.rkBase (m.M + 1) ∧
        Disj m.parBase (m.M + 1) m.rmBase (m.M + 1) ∧
        Fits w (m.parBase + m.M + 1) ∧ Fits w (m.rkBase + m.M + 1) ∧
        Fits w (m.rmBase + m.M + 1) ∧ Fits w (m.K + 2))
      (fun p s =>
        let m := p.1; let blk := p.2
        let s1 := (Memory.spec 0).clientState s (dsuFindProg ((m.parBase, m.M, m.K), blk))
        whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
          (m.parBase, m.M, m.K) (m.K + 1) (blk, 1) s +
        whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
          (m.parBase, m.M, m.K) (m.K + 1) (blk + 1, 1) s1) := by
  unfold dsuUnionNextProg
  realize [dsuFindProg_realizes, dsuUnionLinkProg_realizes]
  all_goals
    obtain ⟨hblk, ⟨micro, hinv⟩, hprk, hprm, hfp, hfrk, hfrm, hfK⟩ := h
    try first
      | exact hfp.of_le (by omega)
      | exact hfK.of_le (by omega)
      | exact ⟨micro, _, _, hinv⟩
      | omega
  all_goals
    have hf1 := dsuFindProg_spec (parBase := d.1.parBase) (M := d.1.M) (K := d.1.K) (u := d.2)
      (s := s) hinv (by omega)
    dsimp only at hf1
    have hr1_le : (Memory.spec 0).clientResult s
        (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)) ≤ d.1.M :=
      hf1.1 ▸ dsuRoot_le hinv (by omega)
    try first
      | exact ⟨micro, _, _, hf1.2.1⟩
      | exact hfp.of_le (by omega)
      | exact hfrk.of_le (by omega)
      | exact hfrm.of_le (by omega)
  all_goals
    have hf2 := dsuFindProg_spec (parBase := d.1.parBase) (M := d.1.M) (K := d.1.K) (u := d.2 + 1)
      (s := (Memory.spec 0).clientState s (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)))
      hf1.2.1 (by omega)
    dsimp only at hf2
    have hr2_le : (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)))
        (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2 + 1)) ≤ d.1.M :=
      hf2.1 ▸ dsuRoot_le hf1.2.1 (by omega)
    first
      | exact hfp.of_le (by omega)
      | exact hfrk.of_le (by omega)
      | exact hfrm.of_le (by omega)
      | (have hrk2_eq : ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState s (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)))
            (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2 + 1))).mem
              (d.1.rkBase + (Memory.spec 0).clientResult
                ((Memory.spec 0).clientState s (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)))
                (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2 + 1))) =
            s.mem (d.1.rkBase + (Memory.spec 0).clientResult
              ((Memory.spec 0).clientState s (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2)))
              (dsuFindProg ((d.1.parBase, d.1.M, d.1.K), d.2 + 1))) :=
          (hf2.2.2.2.1 _ (by rcases hprk with h | h <;> omega)).trans
            (hf1.2.2.2.1 _ (by rcases hprk with h | h <;> omega))
         have hrk2_le := hinv.rk_le _ hr2_le
         exact hfK.of_le (by rw [hrk2_eq]; omega))

private theorem validHistory_dsuUnionLinkProg {w parBase rkBase rmBase r1 r2 rk1 rk2 rm2 : ℕ}
    {s2 : Memory.State} (hpr1 : parBase + r1 < s2.frontier) (hpr2 : parBase + r2 < s2.frontier)
    (hrk2 : rkBase + r2 < s2.frontier) (hrm1 : rmBase + r1 < s2.frontier)
    (hrm2 : rmBase + r2 < s2.frontier) (hf1 : Fits w r1) (hf2 : Fits w r2)
    (hfrk : Fits w (rk2 + 1)) (hfrm : Fits w rm2) :
    (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2
        (dsuUnionLinkProg ((parBase, rkBase, rmBase), ((r1, r2), (rk1, rk2, rm2))))) := by
  unfold dsuUnionLinkProg; dsimp only
  refine validHistory_ite
    (fun _ => validHistory_write_bind hpr1 hf2
      (validHistory_write (by dsimp only; exact hrm2) hfrm))
    (fun _ => validHistory_ite
      (fun _ => validHistory_write_bind hpr2 hf1
        (validHistory_write (by dsimp only; exact hrm1) hfrm))
      (fun _ => validHistory_write_bind hpr1 hf2
        (validHistory_write_bind (by dsimp only; exact hrk2) hfrk
          (validHistory_write (by dsimp only; exact hrm2) hfrm))))

/-- Admissibility of `dsuUnionNextProg`. -/
theorem validHistory_dsuUnionNextProg {w : ℕ} {m : DSUPaintMeta} {blk : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hblk : blk < m.M) {micro : ℕ → ℕ}
    (hinv : DSUInv m.M m.K micro (fun j => s.mem (m.parBase + j))
      (fun j => s.mem (m.rkBase + j)) (fun j => s.mem (m.rmBase + j)))
    (hprk : Disj m.parBase (m.M + 1) m.rkBase (m.M + 1))
    (_hprm : Disj m.parBase (m.M + 1) m.rmBase (m.M + 1))
    (hp_fr : m.parBase + m.M + 1 ≤ s.frontier) (hrk_fr : m.rkBase + m.M + 1 ≤ s.frontier)
    (hrm_fr : m.rmBase + m.M + 1 ≤ s.frontier) (hfK : Fits w (m.K + 2)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dsuUnionNextProg (m, blk))) := by
  have hv1 := validHistory_dsuFindProg (u := blk) hwf hinv (by omega) hp_fr
  have hf1 := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := blk)
    (s := s) hinv (by omega)
  dsimp only at hf1
  unfold dsuUnionNextProg; dsimp only
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width, clientResult_width]
  have hwf1 : Memory.WellFormed w
      ((Memory.spec 0).clientState s (dsuFindProg ((m.parBase, m.M, m.K), blk))) := by
    have h := wellFormed_clientState hwf hv1; rwa [clientState_width] at h
  generalize hr1_def :
    (Memory.spec 0).clientResult s (dsuFindProg ((m.parBase, m.M, m.K), blk)) = r1
  generalize hs1_def :
    (Memory.spec 0).clientState s (dsuFindProg ((m.parBase, m.M, m.K), blk)) = s1
  rw [hr1_def, hs1_def] at hf1
  rw [hs1_def] at hwf1
  have hr1_le : r1 ≤ m.M := hf1.1 ▸ dsuRoot_le hinv (by omega)
  have hfr1 : s1.frontier = s.frontier := hf1.2.2.2.2.1
  have hv2 := validHistory_dsuFindProg (u := blk + 1) hwf1 hf1.2.1 (by omega)
    (by rw [hfr1]; exact hp_fr)
  have hf2 := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := blk + 1)
    (s := s1) hf1.2.1 (by omega)
  dsimp only at hf2
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width, clientResult_width]
  have hwf2 : Memory.WellFormed w
      ((Memory.spec 0).clientState s1 (dsuFindProg ((m.parBase, m.M, m.K), blk + 1))) := by
    have h := wellFormed_clientState hwf1 hv2; rwa [clientState_width] at h
  generalize hr2_def : (Memory.spec 0).clientResult s1
    (dsuFindProg ((m.parBase, m.M, m.K), blk + 1)) = r2
  generalize hs2_def : (Memory.spec 0).clientState s1
    (dsuFindProg ((m.parBase, m.M, m.K), blk + 1)) = s2
  rw [hr2_def, hs2_def] at hf2
  rw [hs2_def] at hwf2
  have hr2_le : r2 ≤ m.M := hf2.1 ▸ dsuRoot_le hf1.2.1 (by omega)
  have hfr2 : s2.frontier = s.frontier := hf2.2.2.2.2.1.trans hfr1
  have hrk2_eq : s2.mem (m.rkBase + r2) = s.mem (m.rkBase + r2) :=
    (hf2.2.2.2.1 _ (by rcases hprk with h | h <;> omega)).trans
      (hf1.2.2.2.1 _ (by rcases hprk with h | h <;> omega))
  have hrk2_le := hinv.rk_le r2 hr2_le
  refine validHistory_read_bind (by rw [hfr2]; omega) ?_
  refine validHistory_read_bind (by rw [hfr2]; omega) ?_
  refine validHistory_read_bind (by rw [hfr2]; omega) ?_
  exact validHistory_dsuUnionLinkProg (by rw [hfr2]; omega) (by rw [hfr2]; omega)
    (by rw [hfr2]; omega) (by rw [hfr2]; omega) (by rw [hfr2]; omega)
    (hwf2.frontier_fits.of_le (by rw [hfr2]; omega))
    (hwf2.frontier_fits.of_le (by rw [hfr2]; omega))
    (hfK.of_le (by rw [hrk2_eq]; omega)) (hwf2.mem_fits _)

end Papers.arxiv_1810_02099
