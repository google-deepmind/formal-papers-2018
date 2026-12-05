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

public import Papers.arxiv_1810_02099.WordRAM.Primitives

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Polynomial-Alphabet Compression on the Word RAM

Compresses an array of `n` integer alphabet symbols in `{0, …, (n + 1) ^ c - 1}` into dense
order-preserving ranks in `{1, …, n}` via `c` passes of base-`(n + 1)` LSD radix sort in
`O((c + 1) * (n + 1))` memory operations and `5 * n + 1` words of scratch space
(`compressAlphabetProg`). Used by the linear-time Word-RAM algorithms for Theorems 2 and 3
in `arXiv:1810.02099` (where $\Sigma = \{1, \dots, N^{O(1)}\}$).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-- Arguments for `compressAlphabetProg`: compress `n` words at `srcBase[0..n)` (each
`< (n + 1) ^ c`) into order-preserving ranks in `{1, …, n}` at `dstBase[0..n)` using `5 * n + 1`
words of scratch at `scratchBase`. -/
structure CompressArgs where
  /-- Polynomial alphabet exponent `c` (input words `< (n + 1) ^ c`). -/
  c : ℕ
  /-- Number of input words. -/
  n : ℕ
  /-- Base address of input array of length `n`. -/
  srcBase : ℕ
  /-- Base address of output compressed-rank array of length `n`. -/
  dstBase : ℕ
  /-- Base address of scratch workspace of length `5 * n + 1`. -/
  scratchBase : ℕ

/-- Tuple encoding of `CompressArgs` for `WordEncoding`. -/
@[expose] def CompressArgs.equiv : CompressArgs ≃ ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.c, a.n, a.srcBase, a.dstBase, a.scratchBase)
  invFun := fun (c, n, srcBase, dstBase, scratchBase) => ⟨c, n, srcBase, dstBase, scratchBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CompressArgs := .ofEquiv CompressArgs.equiv

private def initIdStep (d : ℕ × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1 + d.2) d.2
  pure (d.2 + 1)

private def radixDigitStep (d : CompressArgs × ℕ) : Memory.Prog ℕ := do
  let a := d.1
  let i := d.2
  let base := a.n + 1
  let v ← Memory.read (a.scratchBase + i)
  Memory.write (a.scratchBase + 3 * a.n + i) (v % base)
  Memory.write (a.scratchBase + i) (v / base)
  pure (i + 1)

private def radixPassStep (d : CompressArgs × ℕ) : Memory.Prog ℕ := do
  let a := d.1
  let _ ← iterate radixDigitStep a a.n 0
  let cs : CSortArgs :=
    ⟨a.n, a.n + 1, a.scratchBase + 3 * a.n, a.n, 0,
      a.scratchBase + a.n, a.scratchBase + 4 * a.n, a.scratchBase + 2 * a.n⟩
  countingSortOffsetProg cs
  copyRange ((a.scratchBase + 2 * a.n, a.scratchBase + a.n), a.n)
  pure (d.2 + 1)

private def rankScanStep (d : CompressArgs × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let a := d.1
  let t := d.2.1
  let prevVal := d.2.2.1
  let curRank := d.2.2.2
  let idx ← Memory.read (a.scratchBase + a.n + t)
  let val ← Memory.read (a.srcBase + idx)
  if val = prevVal then do
    Memory.write (a.dstBase + idx) curRank
    pure (t + 1, val, curRank)
  else do
    Memory.write (a.dstBase + idx) (curRank + 1)
    pure (t + 1, val, curRank + 1)

/-- Compress `a.n` words at `a.srcBase[0..a.n)` (each `< (a.n + 1) ^ a.c`) into dense ranks in
`{1, …, a.n}` at `a.dstBase[0..a.n)` preserving strict order and equality, in
`O((a.c + 1) * (a.n + 1))` memory operations. -/
def compressAlphabetProg (a : CompressArgs) : Memory.Prog Unit := do
  if a.n = 0 then
    pure ()
  else do
    copyRange ((a.srcBase, a.scratchBase), a.n)
    let _ ← iterate initIdStep (a.scratchBase + a.n) a.n 0
    let _ ← iterate radixPassStep a a.c 0
    let idx0 ← Memory.read (a.scratchBase + a.n)
    let val0 ← Memory.read (a.srcBase + idx0)
    Memory.write (a.dstBase + idx0) 1
    let _ ← iterate rankScanStep a (a.n - 1) (1, val0, 1)
    pure ()

private theorem initIdStep_realizes :
    Realizes .exact initIdStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold initIdStep
  realize
  · exact h.1
  · exact h.2

private theorem radixDigitStep_realizes :
    Realizes .exact radixDigitStep (WordEncoding.encode (α := CompressArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.scratchBase + 3 * d.1.n + d.2) ∧ Fits w (d.1.n + 1) ∧ Fits w (d.2 + 1) ∧
        Fits w 3)
      (fun _ _ => 0) := by
  unfold radixDigitStep
  realize
  all_goals
    first
    | exact h.1.of_le (by omega)
    | exact h.2.1.of_le (by omega)
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2
    | exact Nat.succ_ne_zero _

private theorem rankScanStep_realizes :
    Realizes .exact rankScanStep (WordEncoding.encode (α := CompressArgs × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s =>
        Fits w (d.1.scratchBase + d.1.n + d.2.1) ∧
        Fits w (d.1.srcBase + s.mem (d.1.scratchBase + d.1.n + d.2.1)) ∧
        Fits w (d.1.dstBase + s.mem (d.1.scratchBase + d.1.n + d.2.1)) ∧
        Fits w (d.2.1 + 1) ∧ Fits w (d.2.2.2 + 1)) (fun _ _ => 0) := by
  unfold rankScanStep
  realize
  all_goals
    first
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2

/-- Disjointness and magnitude preconditions for `compressAlphabetProg`. -/
structure CompressValid (a : CompressArgs) (mem : ℕ → ℕ) : Prop where
  /-- Source and destination do not overlap. -/
  src_dst_disj : a.srcBase + a.n ≤ a.dstBase ∨ a.dstBase + a.n ≤ a.srcBase
  /-- Source and scratch do not overlap. -/
  src_scr_disj : a.srcBase + a.n ≤ a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ a.srcBase
  /-- Destination and scratch do not overlap. -/
  dst_scr_disj : a.dstBase + a.n ≤ a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ a.dstBase
  /-- Every source word is strictly below `(a.n + 1) ^ a.c`. -/
  bound : ∀ i < a.n, mem (a.srcBase + i) < (a.n + 1) ^ a.c

private theorem radixDigit_spec (a : CompressArgs) (p : ℕ) (s0 s : Memory.State)
    (hcur : ∀ i < a.n, s.mem (a.scratchBase + i) = s0.mem (a.srcBase + i) / (a.n + 1) ^ p) :
    let s' := (Memory.spec 0).clientState s (iterate radixDigitStep a a.n 0)
    (∀ i < a.n, s'.mem (a.scratchBase + i) = s0.mem (a.srcBase + i) / (a.n + 1) ^ (p + 1)) ∧
    (∀ i < a.n, s'.mem (a.scratchBase + 3 * a.n + i) =
      (s0.mem (a.srcBase + i) / (a.n + 1) ^ p) % (a.n + 1)) ∧
    (∀ addr, (addr < a.scratchBase ∨ a.scratchBase + a.n ≤ addr) →
      (addr < a.scratchBase + 3 * a.n ∨ a.scratchBase + 4 * a.n ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier := by
  have hinv := iterate_invariant_of radixDigitStep a
    (fun rem (idx : ℕ) t => idx + rem = a.n ∧
      (∀ i < idx, t.mem (a.scratchBase + i) = s0.mem (a.srcBase + i) / (a.n + 1) ^ (p + 1)) ∧
      (∀ i, idx ≤ i → i < a.n → t.mem (a.scratchBase + i) =
        s0.mem (a.srcBase + i) / (a.n + 1) ^ p) ∧
      (∀ i < idx, t.mem (a.scratchBase + 3 * a.n + i) =
        (s0.mem (a.srcBase + i) / (a.n + 1) ^ p) % (a.n + 1)) ∧
      (∀ addr, (addr < a.scratchBase ∨ a.scratchBase + a.n ≤ addr) →
        (addr < a.scratchBase + 3 * a.n ∨ a.scratchBase + 4 * a.n ≤ addr) →
        t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem idx t ⟨hsum, hcur_done, hcur_rem, hdig, hpres, hfr⟩ => by
      have hv : t.mem (a.scratchBase + idx) = s0.mem (a.srcBase + idx) / (a.n + 1) ^ p :=
        hcur_rem idx le_rfl (by omega)
      unfold radixDigitStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun i hi => ?_, fun i hi1 hi2 => ?_, fun i hi => ?_,
        fun addr h1 h2 => ?_, hfr⟩
      · rcases eq_or_ne i idx with rfl | hne
        · rw [Function.update_self, hv, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hcur_done i (by omega)
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcur_rem i (by omega) hi2
      · rw [Function.update_of_ne (by omega)]
        rcases eq_or_ne i idx with rfl | hne
        · rw [Function.update_self, hv]
        · rw [Function.update_of_ne (by omega)]
          exact hdig i (by omega)
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr h1 h2)
    (n := a.n) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun i _ hi => hcur i hi,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, rfl⟩
  exact ⟨fun i hi => hinv.2.1 i (by omega), fun i hi => hinv.2.2.2.1 i (by omega),
    hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩

private theorem mod_pow_succ_eq (x B p : ℕ) :
    x % B ^ (p + 1) = ((x / B ^ p) % B) * B ^ p + x % B ^ p := by
  have h1 := Nat.div_add_mod x (B ^ p)
  have h2 := Nat.div_add_mod (x / B ^ p) B
  have hpow : B ^ (p + 1) = B ^ p * B := Nat.pow_succ B p
  have hx : x = ((x / B ^ p) / B) * B ^ (p + 1) + (((x / B ^ p) % B) * B ^ p + x % B ^ p) := by
    rw [hpow]
    calc x = B ^ p * (x / B ^ p) + x % B ^ p := h1.symm
      _ = B ^ p * (B * ((x / B ^ p) / B) + (x / B ^ p) % B) + x % B ^ p := by rw [h2]
      _ = ((x / B ^ p) / B) * (B ^ p * B) + (((x / B ^ p) % B) * B ^ p + x % B ^ p) := by ring
  by_cases hB : B = 0
  · subst hB; cases p <;> simp [Nat.mod_one]
  · have hBp : 0 < B ^ p := Nat.pow_pos (Nat.pos_of_ne_zero hB)
    have hlt : ((x / B ^ p) % B) * B ^ p + x % B ^ p < B ^ (p + 1) := by
      have hmod1 : (x / B ^ p) % B + 1 ≤ B := Nat.mod_lt _ (Nat.pos_of_ne_zero hB)
      have hmod2 : x % B ^ p < B ^ p := Nat.mod_lt _ hBp
      have hmul : ((x / B ^ p) % B + 1) * B ^ p ≤ B * B ^ p :=
        Nat.mul_le_mul_right _ hmod1
      rw [hpow, Nat.mul_comm (B ^ p) B]
      nlinarith
    conv_lhs => rw [hx]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem radixPassStep_spec (a : CompressArgs) (p : ℕ) (s0 s : Memory.State)
    (hcur : ∀ i < a.n, s.mem (a.scratchBase + i) = s0.mem (a.srcBase + i) / (a.n + 1) ^ p)
    (hidx_lt : ∀ i < a.n, s.mem (a.scratchBase + a.n + i) < a.n)
    (hidx_inj : ∀ i j, i < a.n → j < a.n →
      s.mem (a.scratchBase + a.n + i) = s.mem (a.scratchBase + a.n + j) → i = j)
    (hidx_sort : ∀ i j, i < j → j < a.n →
      s0.mem (a.srcBase + s.mem (a.scratchBase + a.n + i)) % (a.n + 1) ^ p ≤
        s0.mem (a.srcBase + s.mem (a.scratchBase + a.n + j)) % (a.n + 1) ^ p) :
    let s' := (Memory.spec 0).clientState s (radixPassStep (a, p))
    (∀ i < a.n, s'.mem (a.scratchBase + i) = s0.mem (a.srcBase + i) / (a.n + 1) ^ (p + 1)) ∧
    (∀ i < a.n, s'.mem (a.scratchBase + a.n + i) < a.n) ∧
    (∀ i j, i < a.n → j < a.n →
      s'.mem (a.scratchBase + a.n + i) = s'.mem (a.scratchBase + a.n + j) → i = j) ∧
    (∀ i j, i < j → j < a.n →
      s0.mem (a.srcBase + s'.mem (a.scratchBase + a.n + i)) % (a.n + 1) ^ (p + 1) ≤
        s0.mem (a.srcBase + s'.mem (a.scratchBase + a.n + j)) % (a.n + 1) ^ (p + 1)) ∧
    (∀ addr, (addr < a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier := by
  dsimp only
  unfold radixPassStep
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  set s1 := (Memory.spec 0).clientState s (iterate radixDigitStep a a.n 0)
  have ⟨hs1_cur, hs1_dig, hs1_pres, hs1_fr⟩ := radixDigit_spec a p s0 s hcur
  have hs1_idxA : ∀ i < a.n, s1.mem (a.scratchBase + a.n + i) = s.mem (a.scratchBase + a.n + i) :=
    fun i hi => hs1_pres _ (by omega) (by omega)
  let cs : CSortArgs :=
    ⟨a.n, a.n + 1, a.scratchBase + 3 * a.n, a.n, 0,
      a.scratchBase + a.n, a.scratchBase + 4 * a.n, a.scratchBase + 2 * a.n⟩
  have hkey_eq : ∀ i < a.n, csortKey cs s1.mem i =
      (s0.mem (a.srcBase + s.mem (a.scratchBase + a.n + i)) / (a.n + 1) ^ p) % (a.n + 1) := by
    intro i hi
    have hlt : s1.mem (cs.inBase + i) + cs.off < cs.keyLen := by
      dsimp only [cs]; rw [hs1_idxA i hi, Nat.add_zero]; exact hidx_lt i hi
    rw [csortKey_of_lt hlt]; dsimp only [cs]; rw [hs1_idxA i hi, Nat.add_zero]
    exact hs1_dig _ (hidx_lt i hi)
  have hcs_v : CSortValid cs s1.mem := by
    refine ⟨by dsimp [cs]; omega, by dsimp [cs]; omega, by dsimp [cs]; omega,
      by dsimp [cs]; omega, by dsimp [cs]; omega, fun i hi => ?_⟩
    rw [hkey_eq i hi]; exact Nat.mod_lt _ (Nat.succ_pos _)
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs)
  have ⟨hs2_out, hs2_pres, hs2_fr⟩ := countingSortOffsetProg_spec hcs_v
  have hs3 := copyRange_spec (src := a.scratchBase + 2 * a.n) (dst := a.scratchBase + a.n)
    (len := a.n) (by omega) s2
  set s3 := (Memory.spec 0).clientState s2
    (copyRange ((a.scratchBase + 2 * a.n, a.scratchBase + a.n), a.n))
  have hs3_fr : s3.frontier = s2.frontier :=
    frontier_copyRange (a.scratchBase + 2 * a.n) (a.scratchBase + a.n) a.n s2
  have hpos_bij := position_bijective (csortKey cs s1.mem) a.n
  have hs3_at_pos : ∀ i < a.n,
      s3.mem (a.scratchBase + a.n + position (csortKey cs s1.mem) a.n i) =
        s.mem (a.scratchBase + a.n + i) := by
    intro i hi
    have hplt := position_lt (csortKey cs s1.mem) hi
    rw [hs3.1 _ hplt]
    have := hs2_out i hi; dsimp only [cs] at this; rw [this, hs1_idxA i hi]
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j1 j2 hj1 hj2 heq => ?_,
    fun j1 j2 h12 hj2 => ?_, fun addr haddr => ?_, hs3_fr.trans (hs2_fr.trans hs1_fr)⟩
  · exact (hs3.2 _ (by omega)).trans ((hs2_pres _ (by dsimp [cs]; omega)
      (by dsimp [cs]; omega)).trans (hs1_cur i hi))
  · obtain ⟨i, hi⟩ := hpos_bij.surjective ⟨j, hj⟩
    have hpe : position (csortKey cs s1.mem) a.n i.1 = j := congrArg Fin.val hi
    rw [← hpe, hs3_at_pos i.1 i.2]; exact hidx_lt i.1 i.2
  · obtain ⟨i1, hi1⟩ := hpos_bij.surjective ⟨j1, hj1⟩
    obtain ⟨i2, hi2⟩ := hpos_bij.surjective ⟨j2, hj2⟩
    have hp1 : position (csortKey cs s1.mem) a.n i1.1 = j1 := congrArg Fin.val hi1
    have hp2 : position (csortKey cs s1.mem) a.n i2.1 = j2 := congrArg Fin.val hi2
    rw [← hp1, ← hp2, hs3_at_pos i1.1 i1.2, hs3_at_pos i2.1 i2.2] at heq
    have hi12 : i1.1 = i2.1 := hidx_inj i1.1 i2.1 i1.2 i2.2 heq
    rw [← hp1, ← hp2, hi12]
  · obtain ⟨i1, hi1⟩ := hpos_bij.surjective ⟨j1, by omega⟩
    obtain ⟨i2, hi2⟩ := hpos_bij.surjective ⟨j2, hj2⟩
    have hp1 : position (csortKey cs s1.mem) a.n i1.1 = j1 := congrArg Fin.val hi1
    have hp2 : position (csortKey cs s1.mem) a.n i2.1 = j2 := congrArg Fin.val hi2
    rw [← hp1, ← hp2, hs3_at_pos i1.1 i1.2, hs3_at_pos i2.1 i2.2]
    rw [mod_pow_succ_eq, mod_pow_succ_eq]
    have hpos_lt : position (csortKey cs s1.mem) a.n i1.1 <
        position (csortKey cs s1.mem) a.n i2.1 := by omega
    have hdig1 := hkey_eq i1.1 i1.2
    have hdig2 := hkey_eq i2.1 i2.2
    rcases lt_trichotomy (csortKey cs s1.mem i1.1) (csortKey cs s1.mem i2.1) with hlt | heq | hgt
    · rw [← hdig1, ← hdig2]
      have hmod1 : s0.mem (a.srcBase + s.mem (a.scratchBase + a.n + i1.1)) % (a.n + 1) ^ p <
          (a.n + 1) ^ p := Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))
      have hmul : (csortKey cs s1.mem i1.1 + 1) * (a.n + 1) ^ p ≤
          csortKey cs s1.mem i2.1 * (a.n + 1) ^ p := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact le_trans (by omega : csortKey cs s1.mem i1.1 * (a.n + 1) ^ p +
          s0.mem (a.srcBase + s.mem (a.scratchBase + a.n + i1.1)) % (a.n + 1) ^ p ≤
          csortKey cs s1.mem i2.1 * (a.n + 1) ^ p) (Nat.le_add_right _ _)
    · have hi_lt : i1.1 < i2.1 := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h | h
        · rw [h] at hpos_lt; omega
        · have := position_lt_same (csortKey cs s1.mem) a.n h heq.symm; omega
      have hlow := hidx_sort i1.1 i2.1 hi_lt i2.2
      rw [← hdig1, ← hdig2, heq]; omega
    · exfalso; have := position_lt_key (csortKey cs s1.mem) i2.2 hgt; omega
  · exact (hs3.2 addr (by omega)).trans ((hs2_pres addr (by dsimp [cs]; omega)
      (by dsimp [cs]; omega)).trans (hs1_pres addr (by omega) (by omega)))

private theorem radixPassStep_realizes :
    Realizes .exact radixPassStep (WordEncoding.encode (α := CompressArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        Fits w (d.1.scratchBase + (5 * d.1.n + 5)) ∧ Fits w (d.2 + 1) ∧
        (∀ i < d.1.n, s.mem (d.1.scratchBase + d.1.n + i) < d.1.n))
      (fun _ _ => 0) := by
  unfold radixPassStep
  realize [radixDigitStep_realizes, countingSortOffsetProg_realizes, copyRange_realizes]
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) _ => idx + rem = d.1.n ∧ Fits w (d.1.scratchBase + (5 * d.1.n + 5)))
      ?_ ⟨Nat.zero_add _, h.1⟩
    intro rem idx _ ⟨hsum, hfit⟩
    dsimp only
    unfold radixDigitStep
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
    exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega)⟩, by omega, hfit⟩
  all_goals try exact h.1.of_le (by omega)
  all_goals try exact h.2.1
  · obtain ⟨hfit, _, hidx⟩ := h
    set a := d.1
    set s1 := (Memory.spec 0).clientState s (iterate radixDigitStep a a.n 0)
    have hdig_lt : ∀ i < a.n, s1.mem (a.scratchBase + 3 * a.n + i) < a.n + 1 := by
      have hinv := iterate_invariant_of radixDigitStep a
        (fun rem (idx : ℕ) t => idx + rem = a.n ∧
          ∀ i < idx, t.mem (a.scratchBase + 3 * a.n + i) < a.n + 1)
        (fun rem idx t ⟨hsum, hlt⟩ => by
          unfold radixDigitStep
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            client_simps]
          refine ⟨by omega, fun i hi => ?_⟩
          rw [Function.update_of_ne (by omega)]
          rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]; exact Nat.mod_lt _ (Nat.succ_pos _)
          · rw [Function.update_of_ne (by omega)]; exact hlt i (by omega))
        (n := a.n) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      exact fun i hi => hinv.2 i (by omega)
    have hidx1 : ∀ i < a.n, s1.mem (a.scratchBase + a.n + i) =
        s.mem (a.scratchBase + a.n + i) := by
      intro i hi
      refine (iterate_invariant_of radixDigitStep a
        (fun rem (idx : ℕ) t => idx + rem = a.n ∧
          t.mem (a.scratchBase + a.n + i) = s.mem (a.scratchBase + a.n + i))
        (fun rem idx t ⟨hsum, hm⟩ => by
          unfold radixDigitStep
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            client_simps]
          exact ⟨by omega, by rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hm]⟩)
        (n := a.n) (a := 0) (s := s) ⟨Nat.zero_add _, rfl⟩).2
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, fun i hi => ?_⟩
    have hlt : s1.mem (d.1.scratchBase + d.1.n + i) + 0 < d.1.n := by
      rw [hidx1 i hi, Nat.add_zero]; exact hidx i hi
    rw [csortKey_of_lt (a := ⟨d.1.n, d.1.n + 1, d.1.scratchBase + 3 * d.1.n, d.1.n, 0,
      d.1.scratchBase + d.1.n, d.1.scratchBase + 4 * d.1.n, d.1.scratchBase + 2 * d.1.n⟩) hlt]
    dsimp only; rw [hidx1 i hi, Nat.add_zero]; exact hdig_lt _ (hidx i hi)
  · intro i hi
    obtain ⟨hfit, _, hidx⟩ := h
    set a := d.1
    set s1 := (Memory.spec 0).clientState s (iterate radixDigitStep a a.n 0)
    have hidx1 : s1.mem (a.scratchBase + a.n + i) = s.mem (a.scratchBase + a.n + i) :=
      (iterate_invariant_of radixDigitStep a
        (fun rem (idx : ℕ) t => idx + rem = a.n ∧
          t.mem (a.scratchBase + a.n + i) = s.mem (a.scratchBase + a.n + i))
        (fun rem idx t ⟨hsum, hm⟩ => by
          unfold radixDigitStep
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            client_simps]
          exact ⟨by omega, by rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hm]⟩)
        (n := a.n) (a := 0) (s := s) ⟨Nat.zero_add _, rfl⟩).2
    rw [hidx1]
    have hlt := hidx i hi
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Full functional specification of `compressAlphabetProg`: writes order-preserving ranks in
`{1, …, a.n}` to `a.dstBase[0..a.n)`, preserves all memory outside `dstBase` and `scratchBase`,
and leaves the allocation frontier unchanged. -/
theorem compressAlphabetProg_spec {a : CompressArgs} {s : Memory.State}
    (hv : CompressValid a s.mem) :
    let s' := (Memory.spec 0).clientState s (compressAlphabetProg a)
    (∀ i < a.n, 1 ≤ s'.mem (a.dstBase + i) ∧ s'.mem (a.dstBase + i) ≤ a.n) ∧
    (∀ i < a.n, ∀ j < a.n, s'.mem (a.dstBase + i) < s'.mem (a.dstBase + j) ↔
      s.mem (a.srcBase + i) < s.mem (a.srcBase + j)) ∧
    (∀ i < a.n, ∀ j < a.n, s'.mem (a.dstBase + i) = s'.mem (a.dstBase + j) ↔
      s.mem (a.srcBase + i) = s.mem (a.srcBase + j)) ∧
    (∀ addr, (addr < a.dstBase ∨ a.dstBase + a.n ≤ addr) →
      (addr < a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier := by
  dsimp only
  unfold compressAlphabetProg
  by_cases hn0 : a.n = 0
  · simp only [hn0, ↓reduceIte]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, rfl⟩
  · simp only [hn0, ↓reduceIte]
    have hcp := copyRange_spec (src := a.srcBase) (dst := a.scratchBase) (len := a.n)
      (by rcases hv.src_scr_disj with h | h <;> omega) s
    set s1 := (Memory.spec 0).clientState s (copyRange ((a.srcBase, a.scratchBase), a.n))
    have hs1_fr : s1.frontier = s.frontier := frontier_copyRange a.srcBase a.scratchBase a.n s
    set s2 := (Memory.spec 0).clientState s1 (iterate initIdStep (a.scratchBase + a.n) a.n 0)
    have hs2_inv := iterate_invariant_of initIdStep (a.scratchBase + a.n)
      (fun rem (idx : ℕ) t => idx + rem = a.n ∧
        (∀ i < idx, t.mem (a.scratchBase + a.n + i) = i) ∧
        (∀ addr, (addr < a.scratchBase + a.n ∨ a.scratchBase + 2 * a.n ≤ addr) →
          t.mem addr = s1.mem addr) ∧
        t.frontier = s1.frontier)
      (fun rem idx t ⟨hsum, hid, hpres, hfr⟩ => by
        unfold initIdStep
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_, hfr⟩
        · rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := a.n) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
    set s3 := (Memory.spec 0).clientState s2 (iterate radixPassStep a a.c 0)
    have hs3_inv := iterate_invariant_of radixPassStep a
      (fun rem (p : ℕ) t => p + rem = a.c ∧
        (∀ i < a.n, t.mem (a.scratchBase + i) = s.mem (a.srcBase + i) / (a.n + 1) ^ p) ∧
        (∀ i < a.n, t.mem (a.scratchBase + a.n + i) < a.n) ∧
        (∀ i j, i < a.n → j < a.n →
          t.mem (a.scratchBase + a.n + i) = t.mem (a.scratchBase + a.n + j) → i = j) ∧
        (∀ i j, i < j → j < a.n →
          s.mem (a.srcBase + t.mem (a.scratchBase + a.n + i)) % (a.n + 1) ^ p ≤
            s.mem (a.srcBase + t.mem (a.scratchBase + a.n + j)) % (a.n + 1) ^ p) ∧
        (∀ addr, (addr < a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ addr) →
          t.mem addr = s.mem addr) ∧
        t.frontier = s.frontier)
      (fun rem p t ⟨hsum, hcur, hlt, hinj, hsort, hpres, hfr⟩ => by
        have hstep := radixPassStep_spec a p s t hcur hlt hinj hsort
        have hres : (Memory.spec 0).clientResult t (radixPassStep (a, p)) = p + 1 := by
          unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
        rw [hres]
        exact ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
          fun addr haddr => (hstep.2.2.2.2.1 addr haddr).trans (hpres addr haddr),
          hstep.2.2.2.2.2.trans hfr⟩)
      (n := a.c) (a := 0) (s := s2)
      ⟨Nat.zero_add _,
        fun i hi => by
          rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2.1 _ (by omega), hcp.1 i hi],
        fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
        fun i j hi hj heq => by
          rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
        fun _ _ _ _ => by simp [Nat.mod_one],
        fun addr haddr => (hs2_inv.2.2.1 _ (by omega)).trans (hcp.2 _ (by omega)),
        hs2_inv.2.2.2.trans hs1_fr⟩
    have hs3_idx_lt : ∀ i < a.n, s3.mem (a.scratchBase + a.n + i) < a.n := hs3_inv.2.2.1
    have hs3_idx_inj : ∀ i j, i < a.n → j < a.n →
        s3.mem (a.scratchBase + a.n + i) = s3.mem (a.scratchBase + a.n + j) → i = j :=
      hs3_inv.2.2.2.1
    have hs3_sort : ∀ i j, i < j → j < a.n →
        s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + i)) ≤
          s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + j)) := by
      intro i j hij hj
      have h := hs3_inv.2.2.2.2.1 i j hij hj
      have hp_eq : ((Memory.spec 0).clientResult s2 (iterate radixPassStep a a.c 0)) = a.c := by
        have := hs3_inv.1; omega
      rw [hp_eq, Nat.mod_eq_of_lt (hv.bound _ (hs3_idx_lt i (by omega))),
        Nat.mod_eq_of_lt (hv.bound _ (hs3_idx_lt j hj))] at h
      exact h
    have hs3_pres : ∀ addr, (addr < a.scratchBase ∨ a.scratchBase + (5 * a.n + 1) ≤ addr) →
        s3.mem addr = s.mem addr := hs3_inv.2.2.2.2.2.1
    have hs3_fr : s3.frontier = s.frontier := hs3_inv.2.2.2.2.2.2
    have hidx0_lt : s3.mem (a.scratchBase + a.n) < a.n := by
      simpa using hs3_idx_lt 0 (by omega)
    have hval0_eq : s3.mem (a.srcBase + s3.mem (a.scratchBase + a.n)) =
        s.mem (a.srcBase + s3.mem (a.scratchBase + a.n)) :=
      hs3_pres _ (by rcases hv.src_scr_disj with h | h <;> omega)
    set s4 : Memory.State := ⟨Function.update s3.mem (a.dstBase + s3.mem (a.scratchBase + a.n)) 1,
      s3.frontier⟩
    have hrank_inv := iterate_invariant_of rankScanStep a
      (fun rem (st : ℕ × ℕ × ℕ) t =>
        st.1 + rem = a.n ∧ 1 ≤ st.1 ∧
        st.2.1 = s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + (st.1 - 1))) ∧
        1 ≤ st.2.2 ∧ st.2.2 ≤ st.1 ∧
        t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + (st.1 - 1))) = st.2.2 ∧
        (∀ u < st.1, 1 ≤ t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + u)) ∧
          t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + u)) ≤ st.2.2) ∧
        (∀ u v, u < v → v < st.1 →
          (t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + u)) <
              t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + v)) ↔
            s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + u)) <
              s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + v))) ∧
          (t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + u)) =
              t.mem (a.dstBase + s3.mem (a.scratchBase + a.n + v)) ↔
            s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + u)) =
              s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + v)))) ∧
        (∀ addr, (addr < a.dstBase ∨ a.dstBase + a.n ≤ addr) → t.mem addr = s3.mem addr) ∧
        t.frontier = s3.frontier)
      (fun rem st t ⟨hsum, hst1, hprev, hr1, hrle, hlast, hbounds, hord, hpres, hfr⟩ => by
        have hidx_t : t.mem (a.scratchBase + a.n + st.1) = s3.mem (a.scratchBase + a.n + st.1) :=
          hpres _ (by rcases hv.dst_scr_disj with h | h <;> omega)
        have hidx_lt' : s3.mem (a.scratchBase + a.n + st.1) < a.n := hs3_idx_lt st.1 (by omega)
        have hval_t : t.mem (a.srcBase + s3.mem (a.scratchBase + a.n + st.1)) =
            s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + st.1)) :=
          (hpres _ (by rcases hv.src_dst_disj with h | h <;> omega)).trans
            (hs3_pres _ (by rcases hv.src_scr_disj with h | h <;> omega))
        have hmono_step : s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + (st.1 - 1))) ≤
            s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + st.1)) :=
          hs3_sort (st.1 - 1) st.1 (by omega) (by omega)
        have hne_prev : ∀ u < st.1,
            s3.mem (a.scratchBase + a.n + u) ≠ s3.mem (a.scratchBase + a.n + st.1) :=
          fun u hu heq => by have := hs3_idx_inj u st.1 (by omega) (by omega) heq; omega
        unfold rankScanStep
        rw [clientResult_bind_read, clientState_bind_read, hidx_t,
          clientResult_bind_read, clientState_bind_read, hval_t]
        dsimp only
        split_ifs with heq
        · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            client_simps, Nat.add_sub_cancel]
          refine ⟨by omega, by omega, trivial, hr1, by omega, Function.update_self _ _ _,
            fun u hu => ?_, fun u v huv hv_lt => ?_, fun addr haddr => ?_, hfr⟩
          · rcases eq_or_ne u st.1 with rfl | hne
            · rw [Function.update_self]; exact ⟨hr1, le_rfl⟩
            · rw [Function.update_of_ne (by have := hne_prev u (by omega); omega)]
              exact hbounds u (by omega)
          · by_cases hv_eq : v = st.1
            · subst hv_eq
              rw [Function.update_self,
                Function.update_of_ne (by have := hne_prev u huv; omega)]
              have hu_le : u ≤ st.1 - 1 := by omega
              rcases eq_or_lt_of_le hu_le with rfl | hult
              · rw [hlast, ← hprev, heq]; simp
              · have ⟨h1, h2⟩ := hord u (st.1 - 1) hult (by omega)
                rw [hlast] at h1 h2; rw [hprev] at heq; rw [heq]; exact ⟨h1, h2⟩
            · rw [Function.update_of_ne (by have := hne_prev u (by omega); omega),
                Function.update_of_ne (by have := hne_prev v (by omega); omega)]
              exact hord u v huv (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
        · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            client_simps, Nat.add_sub_cancel]
          have hstrict : s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + (st.1 - 1))) <
              s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + st.1)) := by
            rw [hprev] at heq; omega
          refine ⟨by omega, by omega, trivial, by omega, by omega, Function.update_self _ _ _,
            fun u hu => ?_, fun u v huv hv_lt => ?_, fun addr haddr => ?_, hfr⟩
          · rcases eq_or_ne u st.1 with rfl | hne
            · rw [Function.update_self]; omega
            · rw [Function.update_of_ne (by have := hne_prev u (by omega); omega)]
              have := hbounds u (by omega); omega
          · by_cases hv_eq : v = st.1
            · subst hv_eq
              rw [Function.update_self,
                Function.update_of_ne (by have := hne_prev u huv; omega)]
              have hub := (hbounds u huv).2
              have hsu : s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + u)) ≤
                  s.mem (a.srcBase + s3.mem (a.scratchBase + a.n + (st.1 - 1))) := by
                rcases eq_or_lt_of_le (show u ≤ st.1 - 1 by omega) with rfl | hult
                · exact le_rfl
                · exact hs3_sort u (st.1 - 1) hult (by omega)
              constructor <;> constructor <;> intro _ <;> omega
            · rw [Function.update_of_ne (by have := hne_prev u (by omega); omega),
                Function.update_of_ne (by have := hne_prev v (by omega); omega)]
              exact hord u v huv (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := a.n - 1) (a := (1, s.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1)) (s := s4)
      ⟨by omega, le_rfl, by simp, le_rfl, le_rfl, by simp [s4],
        fun u hu => by obtain rfl : u = 0 := (by omega); simp [s4],
        fun u v huv hv => by omega,
        fun addr haddr => by dsimp only [s4]; exact Function.update_of_ne (by omega) _ _, rfl⟩
    have hbij : Function.Bijective (fun u : Fin a.n =>
        (⟨s3.mem (a.scratchBase + a.n + u.1), hs3_idx_lt u.1 u.2⟩ : Fin a.n)) := by
      have hinj : Function.Injective (fun u : Fin a.n =>
          (⟨s3.mem (a.scratchBase + a.n + u.1), hs3_idx_lt u.1 u.2⟩ : Fin a.n)) :=
        fun u1 u2 h => Fin.ext (hs3_idx_inj u1.1 u2.1 u1.2 u2.2 (congrArg Fin.val h))
      exact ⟨hinj, Finite.surjective_of_injective hinj⟩
    have hst1_eq : ((Memory.spec 0).clientResult s4
        (iterate rankScanStep a (a.n - 1)
          (1, s.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1))).1 = a.n := by
      have := hrank_inv.1; omega
    have hrank_le : ((Memory.spec 0).clientResult s4
        (iterate rankScanStep a (a.n - 1)
          (1, s.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1))).2.2 ≤ a.n := by
      have := hrank_inv.2.2.2.2.1; omega
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind_read,
      clientState_bind_read, clientState_bind_write, clientState_bind, clientState_pure]
    change (∀ i < a.n, 1 ≤ ((Memory.spec 0).clientState s4
        (iterate rankScanStep a (a.n - 1)
          (1, s3.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1))).mem (a.dstBase + i) ∧ _) ∧ _
    rw [hval0_eq]
    set sf := (Memory.spec 0).clientState s4
      (iterate rankScanStep a (a.n - 1)
        (1, s.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1))
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_,
      fun addr h1 h2 => ?_, hrank_inv.2.2.2.2.2.2.2.2.2.trans hs3_fr⟩
    · obtain ⟨u, hu⟩ := hbij.surjective ⟨i, hi⟩
      have hue : s3.mem (a.scratchBase + a.n + u.1) = i := congrArg Fin.val hu
      have hb := hrank_inv.2.2.2.2.2.2.1 u.1 (by omega)
      rw [hue] at hb; exact ⟨hb.1, le_trans hb.2 hrank_le⟩
    · obtain ⟨u, hu⟩ := hbij.surjective ⟨i, hi⟩
      obtain ⟨v, hv'⟩ := hbij.surjective ⟨j, hj⟩
      have hue : s3.mem (a.scratchBase + a.n + u.1) = i := congrArg Fin.val hu
      have hve : s3.mem (a.scratchBase + a.n + v.1) = j := congrArg Fin.val hv'
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · have := (hrank_inv.2.2.2.2.2.2.2.1 u.1 v.1 hlt (by omega)).1
        rwa [hue, hve] at this
      · have hij : i = j := by rw [← hue, ← hve, heq]
        subst hij; simp
      · have hle_s := hs3_sort v.1 u.1 hgt u.2
        rw [hue, hve] at hle_s
        have ⟨h1, h2⟩ := hrank_inv.2.2.2.2.2.2.2.1 v.1 u.1 hgt (by omega)
        rw [hue, hve] at h1 h2
        constructor <;> intro hlt' <;> omega
    · obtain ⟨u, hu⟩ := hbij.surjective ⟨i, hi⟩
      obtain ⟨v, hv'⟩ := hbij.surjective ⟨j, hj⟩
      have hue : s3.mem (a.scratchBase + a.n + u.1) = i := congrArg Fin.val hu
      have hve : s3.mem (a.scratchBase + a.n + v.1) = j := congrArg Fin.val hv'
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · have := (hrank_inv.2.2.2.2.2.2.2.1 u.1 v.1 hlt (by omega)).2
        rwa [hue, hve] at this
      · have hij : i = j := by rw [← hue, ← hve, heq]
        subst hij; simp
      · have := (hrank_inv.2.2.2.2.2.2.2.1 v.1 u.1 hgt (by omega)).2
        rw [hue, hve] at this
        exact eq_comm.trans (this.trans eq_comm)
    · exact (hrank_inv.2.2.2.2.2.2.2.2.1 addr h1).trans (hs3_pres addr h2)

/-- `compressAlphabetProg` costs at most `(17 * a.c + 6) * (a.n + 1)` memory operations. -/
theorem memoryCost_compressAlphabetProg_le (a : CompressArgs) (s : Memory.State) :
    memoryCost (compressAlphabetProg a) s ≤ (17 * a.c + 6) * (a.n + 1) := by
  unfold compressAlphabetProg
  refine memoryCost_ite_le (by simp) ?_
  have h1 := memoryCost_copyRange_le a.srcBase a.scratchBase a.n s
  have h2 : ∀ t, memoryCost (iterate initIdStep (a.scratchBase + a.n) a.n 0) t ≤ a.n := fun t =>
    (memoryCost_iterate_le_of initIdStep 1 _ (fun _ _ => by
      unfold initIdStep; exact memoryCost_write_bind_le fun _ _ => by simp) a.n 0 t).trans
      (by omega)
  have h3 : ∀ t, memoryCost (iterate radixPassStep a a.c 0) t ≤ (17 * a.n + 3) * a.c := fun t =>
    (memoryCost_iterate_le_of radixPassStep (17 * a.n + 3) a (fun p u => by
      unfold radixPassStep; dsimp only
      have hd : memoryCost (iterate radixDigitStep a a.n 0) u ≤ 3 * a.n :=
        memoryCost_iterate_le_of radixDigitStep 3 a (fun _ _ => by
          unfold radixDigitStep
          exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => by simp) a.n 0 u
      have htot := memoryCost_bind_le hd fun _ u1 =>
        memoryCost_bind_le (memoryCost_countingSortOffsetProg_le
          ⟨a.n, a.n + 1, a.scratchBase + 3 * a.n, a.n, 0,
            a.scratchBase + a.n, a.scratchBase + 4 * a.n, a.scratchBase + 2 * a.n⟩ u1) fun _ u2 =>
        memoryCost_bind_le (memoryCost_copyRange_le (a.scratchBase + 2 * a.n)
          (a.scratchBase + a.n) a.n u2) fun _ u3 =>
          (memoryCost_pure (p + 1) u3).le
      dsimp only at htot; omega) a.c 0 t)
  have h4 : ∀ st t, memoryCost (iterate rankScanStep a (a.n - 1) st) t ≤ 3 * (a.n - 1) :=
    fun st t =>
      memoryCost_iterate_le_of rankScanStep 3 a (fun _ _ => by
      unfold rankScanStep
      exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp)
          (memoryCost_write_bind_le fun _ _ => by simp)) (a.n - 1) st t
  refine (memoryCost_bind_le h1 fun _ t1 =>
    memoryCost_bind_le (h2 t1) fun _ t2 =>
    memoryCost_bind_le (h3 t2) fun _ t3 =>
    memoryCost_read_bind_le fun _ t4 =>
    memoryCost_read_bind_le fun _ t5 =>
    memoryCost_write_bind_le fun _ t6 =>
    memoryCost_bind_le (h4 _ t6) fun _ t7 => (memoryCost_pure () t7).le).trans (by
      have : a.n - 1 ≤ a.n := Nat.sub_le _ _; nlinarith)

private theorem iterationWork_zero_eq {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) :
    ∀ n a s, iterationWork body (fun _ _ => 0) d n a s = n
  | 0, _, _ => rfl
  | n + 1, a, s => by
    simp only [iterationWork, Nat.zero_add]
    rw [iterationWork_zero_eq body d n]

/-- Exact Word-RAM realization of `compressAlphabetProg` with `O(a.c)` local work. -/
theorem compressAlphabetProg_realizes :
    Realizes .exact compressAlphabetProg (WordEncoding.encode (α := CompressArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        CompressValid a s.mem ∧
        Fits w (a.srcBase + a.n) ∧ Fits w (a.dstBase + a.n) ∧
        Fits w (a.scratchBase + (5 * a.n + 5)) ∧ Fits w (a.c + 1))
      (fun a _ => a.c) := by
  unfold compressAlphabetProg
  realize [copyRange_realizes, initIdStep_realizes, radixPassStep_realizes, rankScanStep_realizes]
  all_goals try exact h.2.1
  all_goals try exact h.2.2.2.1.of_le (by omega)
  all_goals try omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) _ => idx + rem = d.n) ?_ (Nat.zero_add _)
    intro rem idx _ hsum
    dsimp only; unfold initIdStep
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
    exact ⟨⟨h.2.2.2.1.of_le (by omega), h.2.2.2.1.of_le (by omega),
      h.2.2.2.1.of_le (by omega)⟩, by omega⟩
  · obtain ⟨hv, _, _, hscr, hc⟩ := h
    have hcp := copyRange_spec (src := d.srcBase) (dst := d.scratchBase) (len := d.n)
      (by rcases hv.src_scr_disj with h | h <;> omega) s
    set s1 := (Memory.spec 0).clientState s (copyRange ((d.srcBase, d.scratchBase), d.n))
    have hs2_inv := iterate_invariant_of initIdStep (d.scratchBase + d.n)
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ i < idx, t.mem (d.scratchBase + d.n + i) = i) ∧
        (∀ addr, (addr < d.scratchBase + d.n ∨ d.scratchBase + 2 * d.n ≤ addr) →
          t.mem addr = s1.mem addr))
      (fun rem idx t ⟨hsum, hid, hpres⟩ => by
        unfold initIdStep
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_⟩
        · rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := d.n) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ) t => p + rem = d.c ∧
        (∀ i < d.n, t.mem (d.scratchBase + i) = s.mem (d.srcBase + i) / (d.n + 1) ^ p) ∧
        (∀ i < d.n, t.mem (d.scratchBase + d.n + i) < d.n) ∧
        (∀ i j, i < d.n → j < d.n →
          t.mem (d.scratchBase + d.n + i) = t.mem (d.scratchBase + d.n + j) → i = j) ∧
        (∀ i j, i < j → j < d.n →
          s.mem (d.srcBase + t.mem (d.scratchBase + d.n + i)) % (d.n + 1) ^ p ≤
            s.mem (d.srcBase + t.mem (d.scratchBase + d.n + j)) % (d.n + 1) ^ p))
      ?_ ⟨Nat.zero_add _,
        fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2 _ (by omega), hcp.1 i hi],
        fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
        fun i j hi hj heq => by
          rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
        fun _ _ _ _ => by simp [Nat.mod_one]⟩
    intro rem p t ⟨hsum, hcur, hlt, hinj, hsort⟩
    have hstep := radixPassStep_spec d p s t hcur hlt hinj hsort
    have hres : (Memory.spec 0).clientResult t (radixPassStep (d, p)) = p + 1 := by
      unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
    dsimp only
    rw [hres]
    exact ⟨⟨hscr, hc.of_le (by omega), hlt⟩, by omega, hstep.1, hstep.2.1, hstep.2.2.1,
      hstep.2.2.2.1⟩
  · obtain ⟨hv, hsrc, _, _, _⟩ := h
    have hcp := copyRange_spec (src := d.srcBase) (dst := d.scratchBase) (len := d.n)
      (by rcases hv.src_scr_disj with h | h <;> omega) s
    set s1 := (Memory.spec 0).clientState s (copyRange ((d.srcBase, d.scratchBase), d.n))
    have hs2_inv := iterate_invariant_of initIdStep (d.scratchBase + d.n)
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ i < idx, t.mem (d.scratchBase + d.n + i) = i) ∧
        (∀ addr, (addr < d.scratchBase + d.n ∨ d.scratchBase + 2 * d.n ≤ addr) →
          t.mem addr = s1.mem addr))
      (fun rem idx t ⟨hsum, hid, hpres⟩ => by
        unfold initIdStep
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_⟩
        · rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := d.n) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    have hs3_lt := (iterate_invariant_of radixPassStep d
      (fun rem (p : ℕ) t => p + rem = d.c ∧
        (∀ i < d.n, t.mem (d.scratchBase + i) = s.mem (d.srcBase + i) / (d.n + 1) ^ p) ∧
        (∀ i < d.n, t.mem (d.scratchBase + d.n + i) < d.n) ∧
        (∀ i j, i < d.n → j < d.n →
          t.mem (d.scratchBase + d.n + i) = t.mem (d.scratchBase + d.n + j) → i = j) ∧
        (∀ i j, i < j → j < d.n →
          s.mem (d.srcBase + t.mem (d.scratchBase + d.n + i)) % (d.n + 1) ^ p ≤
            s.mem (d.srcBase + t.mem (d.scratchBase + d.n + j)) % (d.n + 1) ^ p))
      (fun rem p t ⟨hsum, hcur, hlt, hinj, hsort⟩ => by
        have hstep := radixPassStep_spec d p s t hcur hlt hinj hsort
        have hres : (Memory.spec 0).clientResult t (radixPassStep (d, p)) = p + 1 := by
          unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
        rw [hres]
        exact ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩)
      (n := d.c) (a := 0) (s := (Memory.spec 0).clientState s1
        (iterate initIdStep (d.scratchBase + d.n) d.n 0))
      ⟨Nat.zero_add _,
        fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2 _ (by omega), hcp.1 i hi],
        fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
        fun i j hi hj heq => by
          rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
        fun _ _ _ _ => by simp [Nat.mod_one]⟩).2.2.1 0 (by omega)
    simp only [Nat.add_zero] at hs3_lt
    exact hsrc.of_le (by omega)
  · obtain ⟨hv, _, hdst, _, _⟩ := h
    have hcp := copyRange_spec (src := d.srcBase) (dst := d.scratchBase) (len := d.n)
      (by rcases hv.src_scr_disj with h | h <;> omega) s
    set s1 := (Memory.spec 0).clientState s (copyRange ((d.srcBase, d.scratchBase), d.n))
    have hs2_inv := iterate_invariant_of initIdStep (d.scratchBase + d.n)
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ i < idx, t.mem (d.scratchBase + d.n + i) = i) ∧
        (∀ addr, (addr < d.scratchBase + d.n ∨ d.scratchBase + 2 * d.n ≤ addr) →
          t.mem addr = s1.mem addr))
      (fun rem idx t ⟨hsum, hid, hpres⟩ => by
        unfold initIdStep
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_⟩
        · rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := d.n) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    have hs3_lt := (iterate_invariant_of radixPassStep d
      (fun rem (p : ℕ) t => p + rem = d.c ∧
        (∀ i < d.n, t.mem (d.scratchBase + i) = s.mem (d.srcBase + i) / (d.n + 1) ^ p) ∧
        (∀ i < d.n, t.mem (d.scratchBase + d.n + i) < d.n) ∧
        (∀ i j, i < d.n → j < d.n →
          t.mem (d.scratchBase + d.n + i) = t.mem (d.scratchBase + d.n + j) → i = j) ∧
        (∀ i j, i < j → j < d.n →
          s.mem (d.srcBase + t.mem (d.scratchBase + d.n + i)) % (d.n + 1) ^ p ≤
            s.mem (d.srcBase + t.mem (d.scratchBase + d.n + j)) % (d.n + 1) ^ p))
      (fun rem p t ⟨hsum, hcur, hlt, hinj, hsort⟩ => by
        have hstep := radixPassStep_spec d p s t hcur hlt hinj hsort
        have hres : (Memory.spec 0).clientResult t (radixPassStep (d, p)) = p + 1 := by
          unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
        rw [hres]
        exact ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩)
      (n := d.c) (a := 0) (s := (Memory.spec 0).clientState s1
        (iterate initIdStep (d.scratchBase + d.n) d.n 0))
      ⟨Nat.zero_add _,
        fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2 _ (by omega), hcp.1 i hi],
        fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
        fun i j hi hj heq => by
          rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
        fun _ _ _ _ => by simp [Nat.mod_one]⟩).2.2.1 0 (by omega)
    simp only [Nat.add_zero] at hs3_lt
    exact hdst.of_le (by omega)
  · obtain ⟨hv, hsrc, hdst, hscr, _⟩ := h
    have hcp := copyRange_spec (src := d.srcBase) (dst := d.scratchBase) (len := d.n)
      (by rcases hv.src_scr_disj with h | h <;> omega) s
    set s1 := (Memory.spec 0).clientState s (copyRange ((d.srcBase, d.scratchBase), d.n))
    have hs2_inv := iterate_invariant_of initIdStep (d.scratchBase + d.n)
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ i < idx, t.mem (d.scratchBase + d.n + i) = i) ∧
        (∀ addr, (addr < d.scratchBase + d.n ∨ d.scratchBase + 2 * d.n ≤ addr) →
          t.mem addr = s1.mem addr))
      (fun rem idx t ⟨hsum, hid, hpres⟩ => by
        unfold initIdStep
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_⟩
        · rcases eq_or_ne i idx with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
      (n := d.n) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    set s3 := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s1 (iterate initIdStep (d.scratchBase + d.n) d.n 0))
      (iterate radixPassStep d d.c 0)
    have hs3_idx_lt : ∀ i < d.n, s3.mem (d.scratchBase + d.n + i) < d.n :=
      (iterate_invariant_of radixPassStep d
        (fun rem (p : ℕ) t => p + rem = d.c ∧
          (∀ i < d.n, t.mem (d.scratchBase + i) = s.mem (d.srcBase + i) / (d.n + 1) ^ p) ∧
          (∀ i < d.n, t.mem (d.scratchBase + d.n + i) < d.n) ∧
          (∀ i j, i < d.n → j < d.n →
            t.mem (d.scratchBase + d.n + i) = t.mem (d.scratchBase + d.n + j) → i = j) ∧
          (∀ i j, i < j → j < d.n →
            s.mem (d.srcBase + t.mem (d.scratchBase + d.n + i)) % (d.n + 1) ^ p ≤
              s.mem (d.srcBase + t.mem (d.scratchBase + d.n + j)) % (d.n + 1) ^ p))
        (fun rem p t ⟨hsum, hcur, hlt, hinj, hsort⟩ => by
          have hstep := radixPassStep_spec d p s t hcur hlt hinj hsort
          have hres : (Memory.spec 0).clientResult t (radixPassStep (d, p)) = p + 1 := by
            unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
          rw [hres]
          exact ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩)
        (n := d.c) (a := 0) (s := (Memory.spec 0).clientState s1
          (iterate initIdStep (d.scratchBase + d.n) d.n 0))
        ⟨Nat.zero_add _,
          fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2 _ (by omega), hcp.1 i hi],
          fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
          fun i j hi hj heq => by
            rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
          fun _ _ _ _ => by simp [Nat.mod_one]⟩).2.2.1
    have hidx0 : s3.mem (d.scratchBase + d.n) < d.n := by simpa using hs3_idx_lt 0 (by omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ × ℕ) t => st.1 + rem = d.n ∧ st.2.2 ≤ st.1 ∧
        (∀ addr, (addr < d.dstBase ∨ d.dstBase + d.n ≤ addr) → t.mem addr = s3.mem addr))
      ?_ ⟨by omega, le_rfl, fun addr haddr => by
        dsimp only; rw [Function.update_of_ne (by omega)]⟩
    intro rem st t ⟨hsum, hrle, hpres⟩
    have hidx_t : t.mem (d.scratchBase + d.n + st.1) = s3.mem (d.scratchBase + d.n + st.1) :=
      hpres _ (by rcases hv.dst_scr_disj with h | h <;> omega)
    have hlt' : t.mem (d.scratchBase + d.n + st.1) < d.n :=
      hidx_t.symm ▸ hs3_idx_lt st.1 (by omega)
    dsimp only
    refine ⟨⟨hscr.of_le (by omega), hsrc.of_le (by omega), hdst.of_le (by omega),
      hscr.of_le (by omega), hscr.of_le (by omega)⟩, ?_⟩
    unfold rankScanStep
    rw [clientResult_bind_read, clientState_bind_read,
      clientResult_bind_read, clientState_bind_read]
    dsimp only
    split_ifs
    · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
      exact ⟨by omega, by omega, fun addr haddr => by
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩
    · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
      exact ⟨by omega, by omega, fun addr haddr => by
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩
  · split_ifs
    · exact Nat.zero_le _
    · rw [iterationWork_zero_eq]

/-- Admissibility of `compressAlphabetProg`. -/
theorem validHistory_compressAlphabetProg {w : ℕ} {a : CompressArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : CompressValid a s.mem)
    (hsrc : a.srcBase + a.n ≤ s.frontier) (hdst : a.dstBase + a.n ≤ s.frontier)
    (hscr : a.scratchBase + (5 * a.n + 1) ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (compressAlphabetProg a)) := by
  unfold compressAlphabetProg
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun hn0 => ?_
  have h1 := validHistory_copyRange (src := a.srcBase) (dst := a.scratchBase) (len := a.n)
    hwf hsrc (by omega)
  refine validHistory_bind_step h1 ?_
  set s1 := (Memory.spec 0).clientState s (copyRange ((a.srcBase, a.scratchBase), a.n))
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf h1
  have hcp := copyRange_spec (src := a.srcBase) (dst := a.scratchBase) (len := a.n)
    (by rcases hv.src_scr_disj with h | h <;> omega) s
  have hs1_fr : s1.frontier = s.frontier := frontier_copyRange a.srcBase a.scratchBase a.n s
  have h2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate initIdStep (a.scratchBase + a.n) a.n 0)) := by
    refine validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ a.scratchBase + (5 * a.n + 1) ≤ t.frontier)
      a.n 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf1, by omega⟩
    · unfold initIdStep
      exact validHistory_write_bind (by have := ht.2; omega)
        (ht.1.frontier_fits.of_le (by have := ht.2; omega)) (validHistory_pure _ _ _)
    · unfold initIdStep; simp only [client_simps]
  refine validHistory_bind_step h2 ?_
  set s2 := (Memory.spec 0).clientState s1 (iterate initIdStep (a.scratchBase + a.n) a.n 0)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2
  have hs2_inv := iterate_invariant_of initIdStep (a.scratchBase + a.n)
    (fun rem (idx : ℕ) t => idx + rem = a.n ∧
      (∀ i < idx, t.mem (a.scratchBase + a.n + i) = i) ∧
      (∀ addr, (addr < a.scratchBase + a.n ∨ a.scratchBase + 2 * a.n ≤ addr) →
        t.mem addr = s1.mem addr) ∧
      t.frontier = s1.frontier)
    (fun rem idx t ⟨hsum, hid, hpres, hfr⟩ => by
      unfold initIdStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun i hi => ?_, fun addr haddr => ?_, hfr⟩
      · rcases eq_or_ne i idx with rfl | hne
        · rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hid i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := a.n) (a := 0) (s := s1)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have h3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (iterate radixPassStep a a.c 0)) := by
    have haux : ∀ m p (t : Memory.State), Memory.WellFormed w t → t.frontier = s.frontier →
        (∀ i < a.n, t.mem (a.scratchBase + i) = s.mem (a.srcBase + i) / (a.n + 1) ^ p) →
        (∀ i < a.n, t.mem (a.scratchBase + a.n + i) < a.n) →
        (∀ i j, i < a.n → j < a.n →
          t.mem (a.scratchBase + a.n + i) = t.mem (a.scratchBase + a.n + j) → i = j) →
        (∀ i j, i < j → j < a.n →
          s.mem (a.srcBase + t.mem (a.scratchBase + a.n + i)) % (a.n + 1) ^ p ≤
            s.mem (a.srcBase + t.mem (a.scratchBase + a.n + j)) % (a.n + 1) ^ p) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate radixPassStep a m p)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro p t hwft hfrt hcur hlt hinj hsort
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (radixPassStep (a, p))) := by
          unfold radixPassStep
          have hd_v : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (iterate radixDigitStep a a.n 0)) := by
            refine validHistory_iterate_nat
              (Inv := fun u => Memory.WellFormed w u ∧ a.scratchBase + (5 * a.n + 1) ≤ u.frontier)
              a.n 0 (fun idx hidx u hu => ⟨?_, ?_⟩) ⟨hwft, by omega⟩
            · unfold radixDigitStep; dsimp only
              refine validHistory_read_bind (by have := hu.2; omega) ?_
              have hmod : u.mem (a.scratchBase + idx) % (a.n + 1) < a.n + 1 :=
                Nat.mod_lt _ (by omega)
              refine validHistory_write_bind (by have := hu.2; omega)
                (hu.1.frontier_fits.of_le (by have := hu.2; omega)) ?_
              exact validHistory_write_bind (by dsimp only; have := hu.2; omega)
                ((hu.1.mem_fits _).of_le (Nat.div_le_self _ _)) (validHistory_pure _ _ _)
            · unfold radixDigitStep; simp only [client_simps]
          refine validHistory_bind_step hd_v ?_
          set t1 := (Memory.spec 0).clientState t (iterate radixDigitStep a a.n 0)
          have hwft1 := wellFormed_clientState hwft hd_v
          have ⟨ht1_cur, ht1_dig, ht1_pres, ht1_fr⟩ := radixDigit_spec a p s t hcur
          have ht1_idxA : ∀ i < a.n, t1.mem (a.scratchBase + a.n + i) =
              t.mem (a.scratchBase + a.n + i) := fun i hi => ht1_pres _ (by omega) (by omega)
          let cs : CSortArgs :=
            ⟨a.n, a.n + 1, a.scratchBase + 3 * a.n, a.n, 0,
              a.scratchBase + a.n, a.scratchBase + 4 * a.n, a.scratchBase + 2 * a.n⟩
          have hcsv : CSortValid cs t1.mem := by
            refine ⟨by dsimp [cs]; omega, by dsimp [cs]; omega, by dsimp [cs]; omega,
              by dsimp [cs]; omega, by dsimp [cs]; omega, fun i hi => ?_⟩
            have hlt' : t1.mem (cs.inBase + i) + cs.off < cs.keyLen := by
              dsimp only [cs]; rw [ht1_idxA i hi, Nat.add_zero]; exact hlt i hi
            rw [csortKey_of_lt hlt']; dsimp only [cs]; rw [ht1_idxA i hi, Nat.add_zero]
            rw [ht1_dig _ (hlt i hi)]
            exact Nat.mod_lt _ (Nat.succ_pos _)
          have hcs_v := validHistory_countingSortOffsetProg hwft1 hcsv (by dsimp [cs]; omega)
            (by dsimp [cs]; omega) (by dsimp [cs]; omega) (by dsimp [cs]; omega)
          refine validHistory_bind_step hcs_v ?_
          set t2 := (Memory.spec 0).clientState t1 (countingSortOffsetProg cs)
          have hwft2 := wellFormed_clientState hwft1 hcs_v
          have hfr2 : t2.frontier = s.frontier :=
            (countingSortOffsetProg_spec hcsv).2.2.trans (ht1_fr.trans hfrt)
          refine validHistory_bind_step
            (validHistory_copyRange (src := a.scratchBase + 2 * a.n)
              (dst := a.scratchBase + a.n) (len := a.n) hwft2 (by omega) (by omega))
            (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hstep := radixPassStep_spec a p s t hcur hlt hinj hsort
        have hres : (Memory.spec 0).clientResult t (radixPassStep (a, p)) = p + 1 := by
          unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
        rw [hres]
        exact ih (p + 1) _ (wellFormed_clientState hwft hstep_v)
          (hstep.2.2.2.2.2.trans hfrt) hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
    exact haux a.c 0 s2 hwf2 (hs2_inv.2.2.2.trans hs1_fr)
      (fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2.1 _ (by omega), hcp.1 i hi])
      (fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi)
      (fun i j hi hj heq => by
        rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq)
      (fun _ _ _ _ => by simp [Nat.mod_one])
  refine validHistory_bind_step h3 ?_
  set s3 := (Memory.spec 0).clientState s2 (iterate radixPassStep a a.c 0)
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3
  have hs3_inv := iterate_invariant_of radixPassStep a
    (fun rem (p : ℕ) t => p + rem = a.c ∧
      (∀ i < a.n, t.mem (a.scratchBase + i) = s.mem (a.srcBase + i) / (a.n + 1) ^ p) ∧
      (∀ i < a.n, t.mem (a.scratchBase + a.n + i) < a.n) ∧
      (∀ i j, i < a.n → j < a.n →
        t.mem (a.scratchBase + a.n + i) = t.mem (a.scratchBase + a.n + j) → i = j) ∧
      (∀ i j, i < j → j < a.n →
        s.mem (a.srcBase + t.mem (a.scratchBase + a.n + i)) % (a.n + 1) ^ p ≤
          s.mem (a.srcBase + t.mem (a.scratchBase + a.n + j)) % (a.n + 1) ^ p) ∧
      t.frontier = s.frontier)
    (fun rem p t ⟨hsum, hcur, hlt, hinj, hsort, hfr⟩ => by
      have hstep := radixPassStep_spec a p s t hcur hlt hinj hsort
      have hres : (Memory.spec 0).clientResult t (radixPassStep (a, p)) = p + 1 := by
        unfold radixPassStep; simp only [clientResult_bind, clientResult_pure]
      rw [hres]
      exact ⟨by omega, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.2.trans hfr⟩)
    (n := a.c) (a := 0) (s := s2)
    ⟨Nat.zero_add _,
      fun i hi => by rw [Nat.pow_zero, Nat.div_one, hs2_inv.2.2.1 _ (by omega), hcp.1 i hi],
      fun i hi => by rw [hs2_inv.2.1 i (by omega)]; exact hi,
      fun i j hi hj heq => by
        rw [hs2_inv.2.1 i (by omega), hs2_inv.2.1 j (by omega)] at heq; exact heq,
      fun _ _ _ _ => by simp [Nat.mod_one], hs2_inv.2.2.2.trans hs1_fr⟩
  have hs3_fr : s3.frontier = s.frontier := hs3_inv.2.2.2.2.2
  have hs3_idx_lt : ∀ i < a.n, s3.mem (a.scratchBase + a.n + i) < a.n := hs3_inv.2.2.1
  have hidx0 : s3.mem (a.scratchBase + a.n) < a.n := by simpa using hs3_idx_lt 0 (by omega)
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_write_bind (by omega) (hwf3.frontier_fits.of_le (by omega)) ?_
  set s4 : Memory.State := ⟨Function.update s3.mem (a.dstBase + s3.mem (a.scratchBase + a.n)) 1,
    s3.frontier⟩
  have hwf4 : Memory.WellFormed w s4 := by
    refine ⟨hwf3.frontier_fits, fun addr => ?_⟩
    by_cases heq : addr = a.dstBase + s3.mem (a.scratchBase + a.n)
    · subst heq; simp only [s4, Function.update_self]; exact hwf3.frontier_fits.of_le (by omega)
    · simp only [s4, Function.update_of_ne heq]; exact hwf3.mem_fits addr
  have h4 : (Memory.spec w).ValidHistory s4
      ((Memory.spec w).clientHistory s4
        (iterate rankScanStep a (a.n - 1)
          (1, s3.mem (a.srcBase + s3.mem (a.scratchBase + a.n)), 1))) := by
    have haux : ∀ m (st : ℕ × ℕ × ℕ) (t : Memory.State), st.1 + m = a.n → st.2.2 ≤ st.1 →
        Memory.WellFormed w t → t.frontier = s.frontier →
        (∀ addr, (addr < a.dstBase ∨ a.dstBase + a.n ≤ addr) → t.mem addr = s3.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate rankScanStep a m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro st t hsum hrle hwft hfrt hpres
        have hidx_t : t.mem (a.scratchBase + a.n + st.1) = s3.mem (a.scratchBase + a.n + st.1) :=
          hpres _ (by rcases hv.dst_scr_disj with h | h <;> omega)
        have hlt' : t.mem (a.scratchBase + a.n + st.1) < a.n :=
          hidx_t.symm ▸ hs3_idx_lt st.1 (by omega)
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (rankScanStep (a, st))) := by
          unfold rankScanStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_read_bind (by omega) ?_
          exact validHistory_ite
            (fun _ => validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _))
            (fun _ => validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _))
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        unfold rankScanStep at hwft' ⊢
        rw [clientResult_bind_read, clientResult_bind_read]
        rw [clientState_bind_read, clientState_bind_read] at hwft' ⊢
        dsimp only at hwft' ⊢
        split_ifs at hwft' ⊢
        · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            client_simps] at hwft' ⊢
          exact ih _ _ (by dsimp only; omega) (by dsimp only; omega) hwft' hfrt fun addr haddr => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
        · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            client_simps] at hwft' ⊢
          exact ih _ _ (by dsimp only; omega) (by dsimp only; omega) hwft' hfrt fun addr haddr => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
    exact haux (a.n - 1) _ s4 (by omega) le_rfl hwf4 hs3_fr fun addr haddr => by
      dsimp only [s4]; rw [Function.update_of_ne (by omega)]
  exact validHistory_bind_step h4 (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
