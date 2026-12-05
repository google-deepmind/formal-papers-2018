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

public import Papers.arxiv_1810_02099.WordRAM.DC3Down

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DC3 Upward Reconstruction and Linear Merge Step on the Word RAM

Implements `dc3UpStepProg`, the upward phase of Kärkkäinen–Sanders DC3 suffix array construction
in `Memory.Prog` with zero local work (`Realizes .exact ... (fun _ _ => 0)`):

1. Single scan of recursive `sa12[0..dc3M n)` populating `rank12[0..n+3)`, `s0_in` (`bufA[0..n0)`),
   and `sa12_real` (`bufC[0..n12)`).
2. Single stable counting sort (`countingSortOffsetProg`) sorting `s0_in` by first character `S[i]`
   into `sa0` (`bufB[0..n0)`).
3. Exact `n`-step linear merge of `sa0` and `sa12_real` via the `O(1)` DC3 comparator
   `dc3MergeCmpProg`, writing the full suffix array `SA[0..n)` into `outSaBase[0..n)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.CountingSort Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-- Arguments for `dc3UpStepProg`: reconstructs `SA[0..n)` at `outSaBase` from `S[0..n)` at
`sBase` and the recursive suffix array `sa12[0..dc3M n)` at `sa12Base`. -/
structure DC3UpArgs where
  /-- Base address of current string `S[0..n)`. -/
  sBase : ℕ
  /-- Length `n ≥ 4` of `S`. -/
  n : ℕ
  /-- Strict upper bound on characters of `S` (`∀ i < n, 1 ≤ S[i] < curK`). -/
  curK : ℕ
  /-- Base address of recursive suffix array `sa12[0..dc3M n)`. -/
  sa12Base : ℕ
  /-- Output base address for `SA[0..n)`. -/
  outSaBase : ℕ
  /-- Scratch buffer A of length `≥ n` (holds `s0_in`). -/
  bufA : ℕ
  /-- Scratch buffer B of length `≥ n` (holds `sa0`). -/
  bufB : ℕ
  /-- Scratch buffer C of length `≥ n` (holds `sa12_real`). -/
  bufC : ℕ
  /-- Sample rank array of length `≥ n + 3`. -/
  rankBase : ℕ
  /-- Bucket array of length `≥ curK`. -/
  cntBase : ℕ

/-- Tuple encoding of `DC3UpArgs` for `WordEncoding`. -/
@[expose] def DC3UpArgs.equiv :
    DC3UpArgs ≃ (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun a := ((a.sBase, a.n, a.curK, a.sa12Base, a.outSaBase),
    (a.bufA, a.bufB, a.bufC, a.rankBase, a.cntBase))
  invFun := fun ((sBase, n, curK, sa12Base, outSaBase), (bufA, bufB, bufC, rankBase, cntBase)) =>
    ⟨sBase, n, curK, sa12Base, outSaBase, bufA, bufB, bufC, rankBase, cntBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DC3UpArgs := .ofEquiv DC3UpArgs.equiv

/-- Two half-open intervals `[b₁, b₁ + l₁)` and `[b₂, b₂ + l₂)` are disjoint. -/
abbrev Disj (b₁ l₁ b₂ l₂ : ℕ) : Prop := b₁ + l₁ ≤ b₂ ∨ b₂ + l₂ ≤ b₁

/-- Disjointness and input-range preconditions for `dc3UpStepProg`. -/
structure DC3UpValid (a : DC3UpArgs) (mem : ℕ → ℕ) : Prop where
  /-- Current string has length at least `4`. -/
  n_ge : 4 ≤ a.n
  /-- Every character of `S` is positive. -/
  all_pos : ∀ i < a.n, 1 ≤ mem (a.sBase + i)
  /-- Every character of `S` is strictly below `a.curK`. -/
  char_lt : ∀ i < a.n, mem (a.sBase + i) < a.curK
  /-- `outSa` is disjoint from `S`, `sa12`, and scratch regions. -/
  out_s : Disj a.outSaBase a.n a.sBase a.n
  out_sa12 : Disj a.outSaBase a.n a.sa12Base (dc3M a.n)
  out_a : Disj a.outSaBase a.n a.bufA a.n
  out_b : Disj a.outSaBase a.n a.bufB a.n
  out_c : Disj a.outSaBase a.n a.bufC a.n
  out_rk : Disj a.outSaBase a.n a.rankBase (a.n + 3)
  out_cnt : Disj a.outSaBase a.n a.cntBase a.curK
  /-- `bufA` is disjoint from `S`, `sa12`, `bufB`, `bufC`, `rank`, `cnt`. -/
  a_s : Disj a.bufA a.n a.sBase a.n
  a_sa12 : Disj a.bufA a.n a.sa12Base (dc3M a.n)
  a_b : Disj a.bufA a.n a.bufB a.n
  a_c : Disj a.bufA a.n a.bufC a.n
  a_rk : Disj a.bufA a.n a.rankBase (a.n + 3)
  a_cnt : Disj a.bufA a.n a.cntBase a.curK
  /-- `bufB` is disjoint from `S`, `sa12`, `bufC`, `rank`, `cnt`. -/
  b_s : Disj a.bufB a.n a.sBase a.n
  b_sa12 : Disj a.bufB a.n a.sa12Base (dc3M a.n)
  b_c : Disj a.bufB a.n a.bufC a.n
  b_rk : Disj a.bufB a.n a.rankBase (a.n + 3)
  b_cnt : Disj a.bufB a.n a.cntBase a.curK
  /-- `bufC` is disjoint from `S`, `sa12`, `rank`, `cnt`. -/
  c_s : Disj a.bufC a.n a.sBase a.n
  c_sa12 : Disj a.bufC a.n a.sa12Base (dc3M a.n)
  c_rk : Disj a.bufC a.n a.rankBase (a.n + 3)
  c_cnt : Disj a.bufC a.n a.cntBase a.curK
  /-- `rank` is disjoint from `S`, `sa12`, `cnt`. -/
  rk_s : Disj a.rankBase (a.n + 3) a.sBase a.n
  rk_sa12 : Disj a.rankBase (a.n + 3) a.sa12Base (dc3M a.n)
  rk_cnt : Disj a.rankBase (a.n + 3) a.cntBase a.curK
  /-- `cnt` is disjoint from `S`, `sa12`. -/
  cnt_s : Disj a.cntBase a.curK a.sBase a.n
  cnt_sa12 : Disj a.cntBase a.curK a.sa12Base (dc3M a.n)

private def dc3ReadCharUp (d : ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  if d.2.2 < d.2.1 then Memory.read (d.1 + d.2.2) else pure 0

private theorem dc3ReadCharUp_spec (sBase n idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dc3ReadCharUp (sBase, n, idx)) =
      dc3At (memList s.mem sBase n) idx ∧
    (Memory.spec 0).clientState s (dc3ReadCharUp (sBase, n, idx)) = s ∧
    memoryCost (dc3ReadCharUp (sBase, n, idx)) s ≤ 1 := by
  unfold dc3ReadCharUp; rw [dc3At_memList]; dsimp only
  by_cases h : idx < n
  · simp [h, StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps,
      memoryCost_read]
  · simp [h, StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps,
      memoryCost_pure]

private theorem dc3ReadCharUp_realizes :
    Realizes .exact dc3ReadCharUp (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1 + d.2.1))
      (fun _ _ => 0) := by
  unfold dc3ReadCharUp; realize
  exact h.of_le (by omega)

private theorem validHistory_dc3ReadCharUp {w sBase n idx : ℕ} {s : Memory.State}
    (hs : sBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3ReadCharUp (sBase, n, idx))) := by
  unfold dc3ReadCharUp; dsimp only
  exact validHistory_ite (fun h => validHistory_read (by omega)) (fun _ => validHistory_pure _ _ _)

private def dc3SplitStep (d : (DC3UpArgs × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let a := d.1.1
  let n0 := d.1.2
  let r := d.2.1
  let cnt0 := d.2.2.1
  let cnt12 := d.2.2.2
  let t ← Memory.read (a.sa12Base + r)
  if t < n0 then
    let p0 := 3 * t
    let p := p0 + 1
    Memory.write (a.bufA + cnt0) p0
    if p < a.n then do
      Memory.write (a.rankBase + p) (r + 1)
      Memory.write (a.bufC + cnt12) p
      pure (r + 1, cnt0 + 1, cnt12 + 1)
    else
      pure (r + 1, cnt0 + 1, cnt12)
  else
    let p := 3 * (t - n0) + 2
    Memory.write (a.rankBase + p) (r + 1)
    Memory.write (a.bufC + cnt12) p
    pure (r + 1, cnt0, cnt12 + 1)

private def dc3MergeCmpProg (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let sBase := d.1.1
  let n := d.1.2.1
  let rankBase := d.1.2.2
  let p0 := d.2.1
  let p12 := d.2.2
  let a0 ← Memory.read (sBase + p0)
  let b0 ← Memory.read (sBase + p12)
  if a0 < b0 then
    pure 1
  else if b0 < a0 then
    pure 0
  else if p12 % 3 = 1 then do
    let r0 ← Memory.read (rankBase + (p0 + 1))
    let r12 ← Memory.read (rankBase + (p12 + 1))
    if r0 < r12 then pure 1 else pure 0
  else do
    let a1 ← dc3ReadCharUp (sBase, n, p0 + 1)
    let b1 ← dc3ReadCharUp (sBase, n, p12 + 1)
    if a1 < b1 then
      pure 1
    else if b1 < a1 then
      pure 0
    else do
      let r0 ← Memory.read (rankBase + (p0 + 2))
      let r12 ← Memory.read (rankBase + (p12 + 2))
      if r0 < r12 then pure 1 else pure 0

private def dc3MergeStep (d : (DC3UpArgs × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := d.1.1
  let n0 := d.1.2.1
  let n12 := d.1.2.2
  let i0 := d.2.1
  let i12 := d.2.2
  let k := i0 + i12
  if i0 = n0 then do
    let p12 ← Memory.read (a.bufC + i12)
    Memory.write (a.outSaBase + k) p12
    pure (i0, i12 + 1)
  else if i12 = n12 then do
    let p0 ← Memory.read (a.bufB + i0)
    Memory.write (a.outSaBase + k) p0
    pure (i0 + 1, i12)
  else do
    let p0 ← Memory.read (a.bufB + i0)
    let p12 ← Memory.read (a.bufC + i12)
    let take0 ← dc3MergeCmpProg ((a.sBase, a.n, a.rankBase), (p0, p12))
    if take0 = 1 then do
      Memory.write (a.outSaBase + k) p0
      pure (i0 + 1, i12)
    else do
      Memory.write (a.outSaBase + k) p12
      pure (i0, i12 + 1)

/-- Upward DC3 step: reconstructs `SA[0..a.n)` at `a.outSaBase` from `S[0..a.n)` at `a.sBase`
and recursive `sa12[0..dc3M a.n)` at `a.sa12Base`. -/
def dc3UpStepProg (a : DC3UpArgs) : Memory.Prog Unit := do
  let n0 := (a.n + 2) / 3
  let m := n0 + a.n / 3
  let n12 := a.n - n0
  Memory.write (a.rankBase + a.n) 0
  Memory.write (a.rankBase + (a.n + 1)) 0
  Memory.write (a.rankBase + (a.n + 2)) 0
  let _ ← iterate dc3SplitStep (a, n0) m (0, 0, 0)
  countingSortOffsetProg ⟨n0, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  let _ ← iterate dc3MergeStep (a, n0, n12) a.n (0, 0)
  pure ()

/-! ## Shared helper lemmas -/

private theorem sa12_getElem_inj {R : List ℕ} {mem : ℕ → ℕ} {base m : ℕ}
    (hsa : IsSuffixArray R (memList mem base m)) {r₁ r₂ : ℕ} (h1 : r₁ < m) (h2 : r₂ < m)
    (heq : mem (base + r₁) = mem (base + r₂)) : r₁ = r₂ := by
  have hnod := hsa.perm.nodup_iff.mpr List.nodup_range
  have hfin := (List.nodup_iff_injective_getElem.mp hnod)
    (a₁ := ⟨r₁, by rw [memList_length]; exact h1⟩)
    (a₂ := ⟨r₂, by rw [memList_length]; exact h2⟩)
    (by dsimp only; rw [memList_getElem, memList_getElem]; exact heq)
  exact congrArg Fin.val hfin

private theorem dc3Split_counts {R : List ℕ} {mem : ℕ → ℕ} {base n : ℕ}
    (hn4 : 4 ≤ n) (hRlen : R.length = dc3M n)
    (hsa : IsSuffixArray R (memList mem base (dc3M n))) :
    Nat.count (fun k => mem (base + k) < dc3N0 n) (dc3M n) = dc3N0 n ∧
    Nat.count (fun k => dc3Pos n (mem (base + k)) < n) (dc3M n) = n - dc3N0 n := by
  set n0 := dc3N0 n; set m := dc3M n; set n12 := n - n0
  have ⟨hn0_pos, _, _, _, hsum_m, hn0_val⟩ := dc3M_bounds hn4
  have hcnt_filter : ∀ (P : ℕ → Prop) [DecidablePred P] (k : ℕ), k ≤ m →
      Nat.count (fun i => P (mem (base + i))) k =
        ((List.ofFn (fun i : Fin k => mem (base +
          i.1))).filter (fun t => decide (P t))).length := by
    intro P _ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.concat_eq_append, List.filter_append, List.length_append]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega), Nat.count_succ, List.filter_cons, List.filter_nil]
      by_cases hp : P (mem (base + k)) <;> simp [hp]
  constructor
  · have h1 : ((memList mem base m).filter (fun t => decide (t < n0))).length =
        ((List.range m).filter (fun t => decide (t < n0))).length := by
      have hp := hsa.perm.filter (fun t => decide (t < n0))
      rw [hRlen] at hp; exact hp.length_eq
    have h2 : ((List.range m).filter (fun t => decide (t < n0))).length = n0 := by
      have hn0_le : n0 ≤ m := by dsimp only [n0, m]; omega
      have hgen : ∀ k, k ≤ m →
          ((List.range k).filter (fun t => decide (t < n0))).length = min k n0 := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
          by_cases hk' : k < n0 <;> simp [hk'] <;> omega
      rw [hgen m le_rfl, min_eq_right hn0_le]
    rw [hcnt_filter (fun t => t < n0) m le_rfl]; exact h1.trans h2
  · have h1 : ((memList mem base m).filter (fun t => decide (dc3Pos n t < n))).length =
        ((List.range m).filter (fun t => decide (dc3Pos n t < n))).length := by
      have hp := hsa.perm.filter (fun t => decide (dc3Pos n t < n))
      rw [hRlen] at hp; exact hp.length_eq
    have h2 : ((List.range m).filter (fun t => decide (dc3Pos n t < n))).length = n12 := by
      have hgen : ∀ k, k ≤ m →
          ((List.range k).filter (fun t => decide (dc3Pos n t < n))).length =
            if n % 3 = 1 ∧ n0 ≤ k then k - 1 else k := by
        intro k; induction k with
        | zero => intro _; simp [n0]
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
          have hpos_iff : dc3Pos n k < n ↔ ¬(n % 3 = 1 ∧ k + 1 = n0) := by
            have hle := dc3Pos_le_n (n := n) (t := k) (by omega)
            rw [← dc3Pos_eq_n_iff (n := n) (t := k) (by omega)]
            dsimp only [n0] at *; omega
          by_cases hlt : dc3Pos n k < n
          · have hnot := hpos_iff.mp hlt
            simp only [List.filter_cons, List.filter_nil, hlt, decide_true, ↓reduceIte,
              List.length_singleton]
            split_ifs <;> omega
          · have hyes : n % 3 = 1 ∧ k + 1 = n0 := by by_contra h; exact hlt (hpos_iff.mpr h)
            simp only [List.filter_cons, List.filter_nil, hlt, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.length_nil]
            split_ifs <;> omega
      rw [hgen m le_rfl]
      dsimp only [n0, m, n12]
      by_cases h1 : n % 3 = 1
      · have hle : dc3N0 n ≤ dc3M n := by omega
        simp only [h1, hle, and_self, ↓reduceIte]; omega
      · simp only [h1, false_and, ↓reduceIte]; omega
    rw [hcnt_filter (fun t => dc3Pos n t < n) m le_rfl]; exact h1.trans h2

private def dc3UpS1 (a : DC3UpArgs) (s : Memory.State) : Memory.State :=
  ⟨Function.update (Function.update (Function.update s.mem (a.rankBase + a.n) 0)
    (a.rankBase + (a.n + 1)) 0) (a.rankBase + (a.n + 2)) 0, s.frontier⟩

private theorem dc3UpS1_pres (a : DC3UpArgs) (s : Memory.State) :
    (∀ addr, (addr < a.rankBase ∨ a.rankBase + (a.n + 3) ≤ addr) →
      (dc3UpS1 a s).mem addr = s.mem addr) ∧
    (dc3UpS1 a s).mem (a.rankBase + a.n) = 0 ∧
    (dc3UpS1 a s).mem (a.rankBase + (a.n + 1)) = 0 ∧
    (dc3UpS1 a s).mem (a.rankBase + (a.n + 2)) = 0 := by
  refine ⟨fun addr haddr => ?_, ?_, ?_, ?_⟩
  · dsimp only [dc3UpS1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · dsimp only [dc3UpS1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · dsimp only [dc3UpS1]
    rw [Function.update_of_ne (by omega), Function.update_self]
  · dsimp only [dc3UpS1]; rw [Function.update_self]

/-! ## Specifications and realizations of subprograms -/

private theorem memoryCost_dc3MergeCmpProg_le (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (dc3MergeCmpProg d) s ≤ 6 := by
  unfold dc3MergeCmpProg; dsimp only
  refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
    memoryCost_ite_le (k := 4) (by simp)
      (memoryCost_ite_le (k := 4) (by simp)
        (memoryCost_ite_le (k := 4)
          ((memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le (k := 0) (by simp) (by simp)).trans (by omega))
          (memoryCost_bind_le (dc3ReadCharUp_spec _ _ _ _).2.2 fun _ _ =>
            memoryCost_bind_le (dc3ReadCharUp_spec _ _ _ _).2.2 fun _ _ =>
            memoryCost_ite_le (k := 2) (by simp)
              (memoryCost_ite_le (k := 2) (by simp)
                (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                  memoryCost_ite_le (k := 0) (by simp) (by simp))))))).trans (by omega)

private theorem dc3MergeCmpProg_spec {sBase n rankBase p0 p12 : ℕ} {s : Memory.State}
    (hp0 : p0 < n) (hp12 : p12 < n) :
    let prog := dc3MergeCmpProg ((sBase, n, rankBase), (p0, p12))
    let S := memList s.mem sBase n
    let rk : ℕ → ℕ := fun p => if p < n + 3 then s.mem (rankBase + p) else 0
    ((Memory.spec 0).clientResult s prog = 1 ↔ dc3MergeLt S rk p0 p12) ∧
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 6 := by
  have ha0 : dc3At (memList s.mem sBase n) p0 = s.mem (sBase + p0) := by
    rw [dc3At_memList, ite_eq_left hp0]
  have hb0 : dc3At (memList s.mem sBase n) p12 = s.mem (sBase + p12) := by
    rw [dc3At_memList, ite_eq_left hp12]
  have hrk1 : (if p0 + 1 < n + 3 then s.mem (rankBase + (p0 + 1)) else 0) =
      s.mem (rankBase + (p0 + 1)) := ite_eq_left (by omega)
  have hrk2 : (if p12 + 1 < n + 3 then s.mem (rankBase + (p12 + 1)) else 0) =
      s.mem (rankBase + (p12 + 1)) := ite_eq_left (by omega)
  have hrk3 : (if p0 + 2 < n + 3 then s.mem (rankBase + (p0 + 2)) else 0) =
      s.mem (rankBase + (p0 + 2)) := ite_eq_left (by omega)
  have hrk4 : (if p12 + 2 < n + 3 then s.mem (rankBase + (p12 + 2)) else 0) =
      s.mem (rankBase + (p12 + 2)) := ite_eq_left (by omega)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold dc3MergeCmpProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read]
    by_cases h1 : s.mem (sBase + p0) < s.mem (sBase + p12)
    · rw [ite_eq_left h1, clientResult_pure]
      exact ⟨fun _ => dc3MergeLt_of_lt (by rw [ha0, hb0]; exact h1), fun _ => rfl⟩
    · rw [ite_eq_right h1]
      by_cases h2 : s.mem (sBase + p12) < s.mem (sBase + p0)
      · rw [ite_eq_left h2, clientResult_pure]
        have hnot := not_dc3MergeLt_of_gt (S := memList s.mem sBase n)
          (rank12 := fun p => if p < n + 3 then s.mem (rankBase + p) else 0)
          (i := p0) (j := p12) (by rw [ha0, hb0]; exact h2)
        exact ⟨by omega, fun hm => absurd hm hnot⟩
      · rw [ite_eq_right h2]
        have heq0 : s.mem (sBase + p0) = s.mem (sBase + p12) := by omega
        by_cases hm1 : p12 % 3 = 1
        · rw [ite_eq_left hm1, clientResult_bind_read, clientResult_bind_read,
            dc3MergeLt_iff_of_mod_one hm1, ha0, hb0, hrk1, hrk2]
          split_ifs with hr <;> simp [clientResult_pure, heq0, hr]
        · rw [ite_eq_right hm1, dc3MergeLt_iff_of_mod_ne_one hm1, ha0, hb0, hrk3, hrk4,
            clientResult_bind, (dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1,
            clientResult_bind, (dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1]
          by_cases h3 : dc3At (memList s.mem sBase n) (p0 + 1) <
              dc3At (memList s.mem sBase n) (p12 + 1)
          · rw [ite_eq_left h3, clientResult_pure]; simp [heq0, h3]
          · rw [ite_eq_right h3]
            by_cases h4 : dc3At (memList s.mem sBase n) (p12 + 1) <
                dc3At (memList s.mem sBase n) (p0 + 1)
            · rw [ite_eq_left h4, clientResult_pure]; simp [heq0]; omega
            · rw [ite_eq_right h4, clientResult_bind_read, clientResult_bind_read]
              have heq1 : dc3At (memList s.mem sBase n) (p0 + 1) =
                  dc3At (memList s.mem sBase n) (p12 + 1) := by omega
              split_ifs with hr <;> simp [clientResult_pure, heq0, heq1, hr]
  · unfold dc3MergeCmpProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read]
    split_ifs
    · exact clientState_pure _ _
    · exact clientState_pure _ _
    · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> exact clientState_pure _ _
    · rw [clientState_bind, (dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1,
        clientState_bind, (dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1]
      split_ifs
      · exact clientState_pure _ _
      · exact clientState_pure _ _
      · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> exact clientState_pure _ _
  · exact memoryCost_dc3MergeCmpProg_le _ _

private theorem dc3MergeCmpProg_realizes :
    Realizes .exact dc3MergeCmpProg (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let sBase := d.1.1; let n := d.1.2.1; let rankBase := d.1.2.2
        let p0 := d.2.1; let p12 := d.2.2
        4 ≤ n ∧ p0 < n ∧ p12 < n ∧ Fits w (sBase + n) ∧ Fits w (rankBase + (n + 3)))
      (fun _ _ => 0) := by
  unfold dc3MergeCmpProg
  realize [dc3ReadCharUp_realizes]
  all_goals
    obtain ⟨hn4, hp0, hp12, hfs, hfrk⟩ := h
    first
    | decide
    | exact hfs.of_le (by omega)
    | exact hfrk.of_le (by omega)

private theorem validHistory_dc3MergeCmpProg {w sBase n rankBase p0 p12 : ℕ} {s : Memory.State}
    (hp0 : p0 < n) (hp12 : p12 < n)
    (hs : sBase + n ≤ s.frontier) (hrk : rankBase + (n + 3) ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3MergeCmpProg ((sBase, n, rankBase), (p0, p12)))) := by
  unfold dc3MergeCmpProg; dsimp only
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => ?_
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => ?_
  refine validHistory_ite
    (fun _ => validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))))
    fun _ => ?_
  refine validHistory_bind_step (validHistory_dc3ReadCharUp hs) ?_
  rw [(dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1]
  refine validHistory_bind_step (validHistory_dc3ReadCharUp hs) ?_
  rw [(dc3ReadCharUp_spec _ _ _ _).1, (dc3ReadCharUp_spec _ _ _ _).2.1]
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => ?_
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => ?_
  exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
    (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)))

private theorem dc3SplitStep_realizes :
    Realizes .exact dc3SplitStep (WordEncoding.encode (α := (DC3UpArgs × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s =>
        let a := d.1.1; let n0 := d.1.2; let r := d.2.1; let cnt0 := d.2.2.1; let cnt12 := d.2.2.2
        4 ≤ a.n ∧ n0 = dc3N0 a.n ∧ r < dc3M a.n ∧ cnt0 ≤ n0 ∧ cnt12 ≤ a.n - n0 ∧
        s.mem (a.sa12Base + r) < dc3M a.n ∧
        (s.mem (a.sa12Base + r) < n0 → cnt0 < n0) ∧
        (dc3Pos a.n (s.mem (a.sa12Base + r)) < a.n → cnt12 < a.n - n0) ∧
        Fits w (a.sa12Base + dc3M a.n) ∧ Fits w (a.bufA + a.n) ∧ Fits w (a.bufC + a.n) ∧
        Fits w (a.rankBase + (a.n + 3)))
      (fun _ _ => 0) := by
  unfold dc3SplitStep; realize
  all_goals
    obtain ⟨hn4, hn0, hrm, hc0, hc12, ht_lt, hcnt0, hcnt12, hfsa12, hfa, hfc, hfrk⟩ := h
    have ⟨_, hn0_lt, _, hm_le, _, _⟩ := dc3M_bounds hn4
    have hn0_le : dc3N0 d.1.1.n ≤ d.1.1.n := le_of_lt hn0_lt
    have hpos_le : (if s.mem (d.1.1.sa12Base + d.2.1) < d.1.2 then
        3 * s.mem (d.1.1.sa12Base + d.2.1) + 1 else
        3 * (s.mem (d.1.1.sa12Base + d.2.1) - d.1.2) + 2) ≤ d.1.1.n := by
      have hp := dc3Pos_le_n ht_lt
      by_cases h1 : s.mem (d.1.1.sa12Base + d.2.1) < d.1.2
      · rw [ite_eq_left h1]; rwa [dc3Pos_of_lt (by rw [← hn0]; exact h1)] at hp
      · rw [ite_eq_right h1]; rw [dc3Pos_of_ge (by rw [← hn0]; omega)] at hp; rwa [← hn0] at hp
    have hmod2_lt : ¬ s.mem (d.1.1.sa12Base + d.2.1) < d.1.2 →
        3 * (s.mem (d.1.1.sa12Base + d.2.1) - d.1.2) + 2 < d.1.1.n := fun hge => by
      rw [hn0] at hge ⊢; exact dc3Pos_mod2_lt ht_lt (not_lt.mp hge)
    have hcnt12_1 : s.mem (d.1.1.sa12Base + d.2.1) < d.1.2 →
        3 * s.mem (d.1.1.sa12Base + d.2.1) + 1 < d.1.1.n → d.2.2.2 < d.1.1.n - d.1.2 :=
      fun h1 h2 => hcnt12 (by rw [dc3Pos_of_lt (by rw [← hn0]; exact h1)]; exact h2)
    have hcnt12_2 : ¬ s.mem (d.1.1.sa12Base + d.2.1) < d.1.2 → d.2.2.2 < d.1.1.n - d.1.2 :=
      fun h1 => hcnt12 (by
        rw [dc3Pos_of_ge (by rw [← hn0]; omega), ← hn0]; exact hmod2_lt h1)
    try simp only [hc, ↓reduceIte] at hpos_le
    try (have := hcnt0 (by assumption))
    try (have := hmod2_lt (by assumption))
    try (have := hcnt12_1 (by assumption) (by assumption))
    try (have := hcnt12_2 (by assumption))
    first
    | exact hfsa12.of_le (by omega)
    | exact hfa.of_le (by omega)
    | exact hfc.of_le (by omega)
    | exact hfrk.of_le (by omega)
    | omega

private theorem dc3MergeStep_realizes :
    Realizes .exact dc3MergeStep (WordEncoding.encode (α := (DC3UpArgs × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        let a := d.1.1; let n0 := d.1.2.1; let n12 := d.1.2.2; let i0 := d.2.1; let i12 := d.2.2
        4 ≤ a.n ∧ n0 + n12 = a.n ∧ i0 ≤ n0 ∧ i12 ≤ n12 ∧ i0 + i12 < a.n ∧
        (i0 < n0 → s.mem (a.bufB + i0) < a.n) ∧
        (i12 < n12 → s.mem (a.bufC + i12) < a.n) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (a.outSaBase + a.n) ∧
        Fits w (a.bufB + a.n) ∧ Fits w (a.bufC + a.n) ∧ Fits w (a.rankBase + (a.n + 3)))
      (fun _ _ => 0) := by
  unfold dc3MergeStep
  realize [dc3MergeCmpProg_realizes]
  all_goals
    obtain ⟨hn4, hsum, hi0, hi12, hk, hb_lt, hc_lt, hfs, hfout, hfb, hfc, hfrk⟩ := h
    first
    | exact hn4 | exact hb_lt (by omega) | exact hc_lt (by omega)
    | exact hfb.of_le (by omega) | exact hfc.of_le (by omega)
    | exact hfout.of_le (by omega) | exact hfs.of_le (by omega)
    | exact hfrk.of_le (by omega)

/-! ## Split-step specification -/

private theorem dc3Split_push_inv {R : List ℕ} {mem0 mem mem' : ℕ → ℕ} {saBase base m cur cnt : ℕ}
    {P : ℕ → Prop} {f : ℕ → ℕ}
    (hsa : IsSuffixArray R (memList mem0 saBase m)) (hcur : cur < m)
    (hfinj : ∀ r₁ < m, ∀ r₂ < m, f (mem0 (saBase + r₁)) = f (mem0 (saBase + r₂)) →
      mem0 (saBase + r₁) = mem0 (saBase + r₂))
    (hdone : ∀ i < cnt, ∃ r < cur, P r ∧ mem (base + i) = f (mem0 (saBase + r)) ∧
      ∀ j < i, ∀ r' < cur, mem (base + j) = f (mem0 (saBase + r')) → r' < r)
    (hPcur : P cur)
    (hupd : ∀ j < cnt + 1,
      mem' (base + j) = if j = cnt then f (mem0 (saBase + cur)) else mem (base + j)) :
    ∀ i < cnt + 1, ∃ r < cur + 1, P r ∧ mem' (base + i) = f (mem0 (saBase + r)) ∧
      ∀ j < i, ∀ r' < cur + 1, mem' (base + j) = f (mem0 (saBase + r')) → r' < r := by
  intro i hi
  rcases eq_or_ne i cnt with rfl | hne
  · refine ⟨cur, by omega, hPcur, by rw [hupd _ (by omega)]; simp, fun j hj r' hr' hjeq => ?_⟩
    rw [hupd j (by omega), ite_eq_right (by omega)] at hjeq
    obtain ⟨r0, hr0, _, hr0_eq, _⟩ := hdone j hj
    have := sa12_getElem_inj hsa (by omega) (by omega)
      (hfinj r0 (by omega) r' (by omega) (hr0_eq.symm.trans hjeq)); omega
  · obtain ⟨r0, hr0, hr0_P, hr0_eq, hr0_lt⟩ := hdone i (by omega)
    refine ⟨r0, by omega, hr0_P, by rw [hupd i (by omega), ite_eq_right hne]; exact hr0_eq,
      fun j hj r' hr' hjeq => ?_⟩
    rw [hupd j (by omega), ite_eq_right (by omega)] at hjeq
    obtain ⟨r1, hr1, _, hr1_eq, _⟩ := hdone j (by omega)
    have hr1_eq' := sa12_getElem_inj hsa (by omega) (by omega)
      (hfinj r1 (by omega) r' (by omega) (hr1_eq.symm.trans hjeq))
    subst hr1_eq'; exact hr0_lt j hj r1 hr1 hr1_eq

private theorem dc3Split_keep_inv {R : List ℕ} {mem0 mem mem' : ℕ → ℕ} {saBase base m cur cnt : ℕ}
    {P : ℕ → Prop} {f : ℕ → ℕ}
    (hsa : IsSuffixArray R (memList mem0 saBase m)) (hcur : cur < m)
    (hfinj : ∀ r₁ < m, ∀ r₂ < m, f (mem0 (saBase + r₁)) = f (mem0 (saBase + r₂)) →
      mem0 (saBase + r₁) = mem0 (saBase + r₂))
    (hdone : ∀ i < cnt, ∃ r < cur, P r ∧ mem (base + i) = f (mem0 (saBase + r)) ∧
      ∀ j < i, ∀ r' < cur, mem (base + j) = f (mem0 (saBase + r')) → r' < r)
    (heq : ∀ j < cnt, mem' (base + j) = mem (base + j)) :
    ∀ i < cnt, ∃ r < cur + 1, P r ∧ mem' (base + i) = f (mem0 (saBase + r)) ∧
      ∀ j < i, ∀ r' < cur + 1, mem' (base + j) = f (mem0 (saBase + r')) → r' < r := by
  intro i hi
  obtain ⟨r0, hr0, hr0_P, hr0_eq, hr0_lt⟩ := hdone i hi
  refine ⟨r0, by omega, hr0_P, (heq i hi).trans hr0_eq, fun j hj r' hr' hjeq => ?_⟩
  rw [heq j (by omega)] at hjeq
  obtain ⟨r1, hr1, _, hr1_eq, _⟩ := hdone j (by omega)
  have hr1_eq' := sa12_getElem_inj hsa (by omega) (by omega)
    (hfinj r1 (by omega) r' (by omega) (hr1_eq.symm.trans hjeq))
  subst hr1_eq'; exact hr0_lt j hj r1 hr1 hr1_eq

private theorem dc3Split_spec {a : DC3UpArgs} {R : List ℕ} {s0 s1 : Memory.State}
    (hv : DC3UpValid a s0.mem)
    (hR : IsDC3Reduced (memList s0.mem a.sBase a.n) R)
    (hsa12 : IsSuffixArray R (memList s0.mem a.sa12Base (dc3M a.n)))
    (hs1_sa12 : ∀ r < dc3M a.n, s1.mem (a.sa12Base + r) = s0.mem (a.sa12Base + r))
    (hs1_rk0 : s1.mem (a.rankBase + a.n) = 0 ∧ s1.mem (a.rankBase + (a.n + 1)) = 0 ∧
      s1.mem (a.rankBase + (a.n + 2)) = 0) :
    let n0 := dc3N0 a.n
    let m := dc3M a.n
    let n12 := a.n - n0
    let S := memList s0.mem a.sBase a.n
    let s2 := (Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
    let rk : ℕ → ℕ := fun p => if p < a.n + 3 then s2.mem (a.rankBase + p) else 0
    IsDC3Rank12 S rk ∧
    (∀ i < n0, s2.mem (a.bufA + i) < a.n ∧ s2.mem (a.bufA + i) % 3 = 0) ∧
    (∀ i j, i < j → j < n0 → S.drop (s2.mem (a.bufA + i) + 1) < S.drop (s2.mem (a.bufA + j) + 1)) ∧
    (∀ i < n12, s2.mem (a.bufC + i) < a.n ∧ s2.mem (a.bufC + i) % 3 ≠ 0) ∧
    (∀ i j, i < j → j < n12 → S.drop (s2.mem (a.bufC + i)) < S.drop (s2.mem (a.bufC + j))) ∧
    (∀ addr, (addr < a.bufA ∨ a.bufA + a.n ≤ addr) → (addr < a.bufC ∨ a.bufC + a.n ≤ addr) →
      (addr < a.rankBase ∨ a.rankBase + (a.n + 3) ≤ addr) → s2.mem addr = s1.mem addr) ∧
    s2.frontier = s1.frontier ∧
    memoryCost (iterate dc3SplitStep (a, n0) m (0, 0, 0)) s1 ≤ 4 * m := by
  have hn4 := hv.n_ge
  set n0 := dc3N0 a.n
  set m := dc3M a.n
  set n12 := a.n - n0
  set S := memList s0.mem a.sBase a.n
  set sa12 := memList s0.mem a.sa12Base m
  have hS_pos : AllPos S := fun i hi => by
    rw [memList_getElem]; exact hv.all_pos i (by simpa [S, memList_length] using hi)
  have hS_len : S.length = a.n := memList_length _ _ _
  have hR_len : R.length = m := by rw [hR.1, hS_len]
  have hsa12_lt : ∀ r < m, s0.mem (a.sa12Base + r) < m := fun r hr => by
    have h1 := hsa12.getElem_lt (by simpa [sa12, memList_length] using hr)
    rw [memList_getElem] at h1; omega
  have hord : ∀ r₁ r₂, r₁ < r₂ → r₂ < m →
      S.drop (dc3Pos a.n (s0.mem (a.sa12Base + r₁))) <
        S.drop (dc3Pos a.n (s0.mem (a.sa12Base + r₂))) := fun r₁ r₂ h12 hr₂ => by
    have h1 : r₁ < sa12.length := by rw [memList_length]; omega
    have h2 : r₂ < sa12.length := by rw [memList_length]; omega
    have hdropR := (hsa12.lt_iff_drop_lt h1 h2).mp h12
    have hlt1 := hsa12.getElem_lt h1
    have hlt2 := hsa12.getElem_lt h2
    have hiff := dc3_reduced_drop_lt_iff hS_pos (by omega) hR hlt1 hlt2
    rw [hS_len, memList_getElem, memList_getElem] at hiff
    rw [memList_getElem, memList_getElem] at hdropR
    exact hiff.mp hdropR
  let c0 : ℕ → ℕ := fun r => Nat.count (fun k => s0.mem (a.sa12Base + k) < n0) r
  let c12 : ℕ → ℕ := fun r => Nat.count (fun k => dc3Pos a.n (s0.mem (a.sa12Base + k)) < a.n) r
  obtain ⟨hc0_m, hc12_m⟩ := dc3Split_counts hn4 hR_len hsa12
  have hc0_le : ∀ r ≤ m, c0 r ≤ n0 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc0_m
  have hc12_le : ∀ r ≤ m, c12 r ≤ n12 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc12_m
  have hinv := iterate_invariant_of dc3SplitStep (a, n0)
    (fun rem (st : ℕ × ℕ × ℕ) u =>
      st.1 + rem = m ∧ st.2.1 = c0 st.1 ∧ st.2.2 = c12 st.1 ∧
      u.mem (a.rankBase + a.n) = 0 ∧ u.mem (a.rankBase + (a.n + 1)) = 0 ∧
      u.mem (a.rankBase + (a.n + 2)) = 0 ∧
      (∀ r < st.1, dc3Pos a.n (s0.mem (a.sa12Base + r)) < a.n →
        u.mem (a.rankBase + dc3Pos a.n (s0.mem (a.sa12Base + r))) = r + 1) ∧
      (∀ i < st.2.1, ∃ r < st.1, s0.mem (a.sa12Base + r) < n0 ∧
        u.mem (a.bufA + i) = 3 * s0.mem (a.sa12Base + r) ∧
        ∀ j < i, ∀ r' < st.1, u.mem (a.bufA + j) = 3 * s0.mem (a.sa12Base + r') → r' < r) ∧
      (∀ i < st.2.2, ∃ r < st.1, dc3Pos a.n (s0.mem (a.sa12Base + r)) < a.n ∧
        u.mem (a.bufC + i) = dc3Pos a.n (s0.mem (a.sa12Base + r)) ∧
        ∀ j < i, ∀ r' < st.1, u.mem (a.bufC + j) = dc3Pos a.n (s0.mem (a.sa12Base + r')) → r' < r) ∧
      (∀ addr, (addr < a.bufA ∨ a.bufA + a.n ≤ addr) → (addr < a.bufC ∨ a.bufC + a.n ≤ addr) →
        (addr < a.rankBase ∨ a.rankBase + (a.n + 3) ≤ addr) → u.mem addr = s1.mem addr) ∧
      u.frontier = s1.frontier)
    (fun rem st u ⟨hsum, h0, h12, hrk0, hrk1, hrk2, hrk_done, ha_done, hc_done, hpres, hfr⟩ => by
      have hr_lt : st.1 < m := by omega
      have ht_eq : u.mem (a.sa12Base + st.1) = s0.mem (a.sa12Base + st.1) :=
        (hpres _ (by rcases hv.a_sa12 with h | h <;> omega)
          (by rcases hv.c_sa12 with h | h <;> omega)
          (by rcases hv.rk_sa12 with h | h <;> omega)).trans (hs1_sa12 st.1 hr_lt)
      set t := s0.mem (a.sa12Base + st.1)
      have ht_lt : t < m := hsa12_lt st.1 hr_lt
      have hpos_eq : dc3Pos a.n t = if t < n0 then 3 * t + 1 else 3 * (t - n0) + 2 := rfl
      have hpos_ne_prev : ∀ r' < st.1, dc3Pos a.n (s0.mem (a.sa12Base + r')) ≠ dc3Pos a.n t := by
        intro r' hr' heq
        have ht_eq' := dc3Pos_injective (hsa12_lt r' (by omega)) ht_lt heq
        have := sa12_getElem_inj hsa12 (by omega) hr_lt ht_eq'; omega
      have hc0_succ : c0 (st.1 + 1) = c0 st.1 + if t < n0 then 1 else 0 := Nat.count_succ _ _
      have hc12_succ : c12 (st.1 + 1) = c12 st.1 + if dc3Pos a.n t < a.n then 1 else 0 :=
        Nat.count_succ _ _
      have hc0_ub : st.2.1 ≤ n0 := h0 ▸ hc0_le st.1 (by omega)
      have hc12_ub : st.2.2 ≤ n12 := h12 ▸ hc12_le st.1 (by omega)
      have hn0_le : n0 ≤ a.n := le_of_lt (dc3M_bounds hn4).2.1
      unfold dc3SplitStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, ht_eq]
      by_cases htn0 : t < n0
      · have hpos_t : dc3Pos a.n t = 3 * t + 1 := by rw [hpos_eq, ite_eq_left htn0]
        have hc0_lt : st.2.1 < n0 := by
          have := hc0_le (st.1 + 1) (by omega); rw [hc0_succ, ite_eq_left htn0] at this; omega
        rw [ite_eq_left htn0, clientResult_bind_write, clientState_bind_write]
        by_cases hpn : 3 * t + 1 < a.n
        · have hc12_lt : st.2.2 < n12 := by
            have := hc12_le (st.1 + 1) (by omega)
            rw [hc12_succ, hpos_t, ite_eq_left hpn] at this; omega
          rw [ite_eq_left hpn, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
            clientState_bind_write, clientState_bind_write, clientState_pure]
          dsimp only
          refine ⟨by omega, by rw [hc0_succ, ite_eq_left htn0]; omega,
            by rw [hc12_succ, hpos_t, ite_eq_left hpn]; omega,
            by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk0,
            by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk1,
            by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk2,
            fun r hr hpr => ?_, ?_, ?_, fun addr h1 h2 h3 => ?_, hfr⟩
          · rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega)]
            rcases eq_or_ne r st.1 with rfl | hne
            · rw [hpos_t, Function.update_self]
            · have hne_p := hpos_ne_prev r (by omega)
              rw [hpos_t] at hne_p
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]
              exact hrk_done r (by omega) hpr
          · exact dc3Split_push_inv hsa12 hr_lt (fun _ _ _ _ h => by omega) ha_done htn0
              fun j hj => by
                rw [Function.update_of_ne (by rcases hv.a_c with h | h <;> omega),
                  Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]
                rcases eq_or_ne j st.2.1 with rfl | hne
                · simp [Function.update_self, t]
                · rw [Function.update_of_ne (by omega)]; simp [hne]
          · exact dc3Split_push_inv hsa12 hr_lt
              (fun r₁ h1 r₂ h2 h => dc3Pos_injective (hsa12_lt r₁ h1) (hsa12_lt r₂ h2) h)
              hc_done (by rw [hpos_t]; exact hpn) fun j hj => by
                rcases eq_or_ne j st.2.2 with rfl | hne
                · rw [Function.update_self, hpos_t]; simp
                · rw [Function.update_of_ne (by omega),
                    Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
                    Function.update_of_ne (by rcases hv.a_c with h | h <;> omega)]; simp [hne]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hpres addr h1 h2 h3
        · rw [ite_eq_right hpn, clientResult_pure, clientState_pure]
          dsimp only
          refine ⟨by omega, by rw [hc0_succ, ite_eq_left htn0]; omega,
            by rw [hc12_succ, hpos_t, ite_eq_right hpn]; omega,
            by rw [Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk0,
            by rw [Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk1,
            by rw [Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]; exact hrk2,
            fun r hr hpr => ?_, ?_, ?_, fun addr h1 h2 h3 => ?_, hfr⟩
          · rcases eq_or_ne r st.1 with rfl | hne
            · rw [hpos_t] at hpr; exact absurd hpr hpn
            · rw [Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]
              exact hrk_done r (by omega) hpr
          · exact dc3Split_push_inv hsa12 hr_lt (fun _ _ _ _ h => by omega) ha_done htn0
              fun j hj => by
                rcases eq_or_ne j st.2.1 with rfl | hne
                · simp [Function.update_self, t]
                · rw [Function.update_of_ne (by omega)]; simp [hne]
          · exact dc3Split_keep_inv hsa12 hr_lt
              (fun r₁ h1 r₂ h2 h => dc3Pos_injective (hsa12_lt r₁ h1) (hsa12_lt r₂ h2) h)
              hc_done fun j hj => by
                rw [Function.update_of_ne (by rcases hv.a_c with h | h <;> omega)]
          · rw [Function.update_of_ne (by omega)]; exact hpres addr h1 h2 h3
      · have hpos_t : dc3Pos a.n t = 3 * (t - n0) + 2 := by rw [hpos_eq, ite_eq_right htn0]
        have hpn : 3 * (t - n0) + 2 < a.n := dc3Pos_mod2_lt ht_lt (not_lt.mp htn0)
        have hc12_lt : st.2.2 < n12 := by
          have := hc12_le (st.1 + 1) (by omega)
          rw [hc12_succ, hpos_t, ite_eq_left hpn] at this; omega
        rw [ite_eq_right htn0, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
          clientState_bind_write, clientState_bind_write, clientState_pure]
        dsimp only
        refine ⟨by omega, by rw [hc0_succ, ite_eq_right htn0]; omega,
          by rw [hc12_succ, hpos_t, ite_eq_left hpn]; omega,
          by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
            Function.update_of_ne (by omega)]; exact hrk0,
          by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
            Function.update_of_ne (by omega)]; exact hrk1,
          by rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega),
            Function.update_of_ne (by omega)]; exact hrk2,
          fun r hr hpr => ?_, ?_, ?_, fun addr h1 h2 h3 => ?_, hfr⟩
        · rw [Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega)]
          rcases eq_or_ne r st.1 with rfl | hne
          · rw [hpos_t, Function.update_self]
          · have hne_p := hpos_ne_prev r (by omega)
            rw [hpos_t] at hne_p
            rw [Function.update_of_ne (by omega)]
            exact hrk_done r (by omega) hpr
        · exact dc3Split_keep_inv hsa12 hr_lt (fun _ _ _ _ h => by omega) ha_done fun j hj => by
            rw [Function.update_of_ne (by rcases hv.a_c with h | h <;> omega),
              Function.update_of_ne (by rcases hv.a_rk with h | h <;> omega)]
        · exact dc3Split_push_inv hsa12 hr_lt
            (fun r₁ h1 r₂ h2 h => dc3Pos_injective (hsa12_lt r₁ h1) (hsa12_lt r₂ h2) h)
            hc_done (by rw [hpos_t]; exact hpn) fun j hj => by
              rcases eq_or_ne j st.2.2 with rfl | hne
              · rw [Function.update_self, hpos_t]; simp
              · rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by rcases hv.c_rk with h | h <;> omega)]; simp [hne]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpres addr h1 h2 h3)
    (n := m) (a := (0, 0, 0)) (s := s1)
    ⟨Nat.zero_add _, rfl, rfl, hs1_rk0.1, hs1_rk0.2.1, hs1_rk0.2.2,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl, rfl⟩
  set res := (Memory.spec 0).clientResult s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
  have hres1 : res.1 = m := by have := hinv.1; omega
  have hres2 : res.2.1 = n0 := by rw [hinv.2.1, hres1]; exact hc0_m
  have hres3 : res.2.2 = n12 := by rw [hinv.2.2.1, hres1]; exact hc12_m
  have hcost_sp : memoryCost (iterate dc3SplitStep (a, n0) m (0, 0, 0)) s1 ≤ 4 * m :=
    memoryCost_iterate_le_of dc3SplitStep 4 (a, n0) (fun _ _ => by
      unfold dc3SplitStep; dsimp only
      refine (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (k := 3)
        (memoryCost_write_bind_le fun _ _ => memoryCost_ite_le (k := 2)
          (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp)
          (by simp))
        (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp)).trans
        (by omega)) m (0, 0, 0) s1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2, hcost_sp⟩
  · refine isDC3Rank12_of_sa12 hS_pos (by omega) hR hsa12 _ (fun p hp => ?_) (fun r hr hpr => ?_)
    · rw [hS_len] at hp
      split_ifs with hlt
      · have hcases : p = a.n ∨ p = a.n + 1 ∨ p = a.n + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hinv.2.2.2.1
        · exact hinv.2.2.2.2.1
        · exact hinv.2.2.2.2.2.1
      · rfl
    · rw [hS_len, memList_getElem] at hpr ⊢
      rw [ite_eq_left (by omega)]
      exact hinv.2.2.2.2.2.2.1 r (by rw [memList_length] at hr; omega) hpr
  · intro i hi
    obtain ⟨r, hr, hr_n0, hbuf, _⟩ := hinv.2.2.2.2.2.2.2.1 i (by omega)
    have ⟨_, _, _, _, _, hn0_val⟩ := dc3M_bounds hn4
    rw [hbuf]; dsimp only [n0] at hr_n0; omega
  · intro i j hij hj
    obtain ⟨r₁, hr₁, hr₁_n0, hbuf₁, _⟩ := hinv.2.2.2.2.2.2.2.1 i (by omega)
    obtain ⟨r₂, hr₂, hr₂_n0, hbuf₂, hlt₂⟩ := hinv.2.2.2.2.2.2.2.1 j (by omega)
    have hr12 : r₁ < r₂ := hlt₂ i hij r₁ hr₁ hbuf₁
    have hpos1 : dc3Pos a.n (s0.mem (a.sa12Base + r₁)) = 3 * s0.mem (a.sa12Base + r₁) + 1 :=
      dc3Pos_of_lt hr₁_n0
    have hpos2 : dc3Pos a.n (s0.mem (a.sa12Base + r₂)) = 3 * s0.mem (a.sa12Base + r₂) + 1 :=
      dc3Pos_of_lt hr₂_n0
    rw [hbuf₁, hbuf₂, ← hpos1, ← hpos2]
    exact hord r₁ r₂ hr12 (by omega)
  · intro i hi
    obtain ⟨r, hr, hr_p, hbuf, _⟩ := hinv.2.2.2.2.2.2.2.2.1 i (by omega)
    rw [hbuf]; exact ⟨hr_p, dc3Pos_mod_ne_zero⟩
  · intro i j hij hj
    obtain ⟨r₁, hr₁, _, hbuf₁, _⟩ := hinv.2.2.2.2.2.2.2.2.1 i (by omega)
    obtain ⟨r₂, hr₂, _, hbuf₂, hlt₂⟩ := hinv.2.2.2.2.2.2.2.2.1 j (by omega)
    have hr12 : r₁ < r₂ := hlt₂ i hij r₁ hr₁ hbuf₁
    rw [hbuf₁, hbuf₂]; exact hord r₁ r₂ hr12 (by omega)

/-! ## Shared prefix (Steps 1–3) summary -/

private theorem dc3Up_dims {a : DC3UpArgs} {mem : ℕ → ℕ} (hv : DC3UpValid a mem) :
    4 ≤ a.n ∧ dc3N0 a.n ≤ a.n ∧ dc3M a.n ≤ a.n ∧ dc3N0 a.n + (a.n - dc3N0 a.n) = a.n := by
  have ⟨_, hn0_lt, _, hm_le, _, _⟩ := dc3M_bounds hv.n_ge
  exact ⟨hv.n_ge, le_of_lt hn0_lt, hm_le, dc3_s0_add_s12 a.n⟩

private theorem dc3UpStep_prefix {a : DC3UpArgs} {R : List ℕ} {s : Memory.State}
    (hv : DC3UpValid a s.mem)
    (hR : IsDC3Reduced (memList s.mem a.sBase a.n) R)
    (hsa12 : IsSuffixArray R (memList s.mem a.sa12Base (dc3M a.n))) :
    let n0 := dc3N0 a.n
    let m := dc3M a.n
    let n12 := a.n - n0
    let s1 := dc3UpS1 a s
    let s2 := (Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
    let cs : CSortArgs := ⟨n0, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
    let s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs)
    CSortValid cs s2.mem ∧
    (∀ i < n0, s2.mem (a.bufA + i) < a.n) ∧
    (∀ i < n0, s3.mem (a.bufB + i) < a.n) ∧
    (∀ i < n12, s3.mem (a.bufC + i) < a.n) := by
  obtain ⟨hn4, hn0_le, _, _⟩ := dc3Up_dims hv
  set n0 := dc3N0 a.n; set m := dc3M a.n; set n12 := a.n - n0
  set s1 := dc3UpS1 a s
  have ⟨hs1_pres, hs1_rk0, hs1_rk1, hs1_rk2⟩ := dc3UpS1_pres a s
  set s2 := (Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
  have hs2 := dc3Split_spec hv hR hsa12 (s1 := s1)
    (fun r hr => hs1_pres _ (by rcases hv.rk_sa12 with h | h <;> omega)) ⟨hs1_rk0, hs1_rk1, hs1_rk2⟩
  obtain ⟨_, hs2_a, _, hs2_c, _, hs2_pres, _, _⟩ := hs2
  have hs2_S : ∀ i < a.n, s2.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs2_pres _ (by rcases hv.a_s with h | h <;> omega)
      (by rcases hv.c_s with h | h <;> omega)
      (by rcases hv.rk_s with h | h <;> omega)).trans
      (hs1_pres _ (by rcases hv.rk_s with h | h <;> omega))
  let cs : CSortArgs := ⟨n0, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  have hcs_v : CSortValid cs s2.mem :=
    ⟨by dsimp only [cs]; rcases hv.cnt_s with h | h <;> omega,
      by dsimp only [cs]; rcases hv.b_s with h | h <;> omega,
      by dsimp only [cs]; rcases hv.a_cnt with h | h <;> omega,
      by dsimp only [cs]; rcases hv.a_b with h | h <;> omega,
      by dsimp only [cs]; rcases hv.b_cnt with h | h <;> omega,
      fun i hi => by
        have hlt : s2.mem (cs.inBase + i) + cs.off < cs.keyLen := by
          dsimp only [cs]; rw [Nat.add_zero]; exact (hs2_a i hi).1
        rw [csortKey_of_lt hlt]; dsimp only [cs]; rw [Nat.add_zero, hs2_S _ (hs2_a i hi).1]
        exact hv.char_lt _ (hs2_a i hi).1⟩
  set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs)
  have hs3 := countingSortOffsetProg_spec hcs_v
  have hs3_b : ∀ i < n0, s3.mem (a.bufB + i) < a.n := fun i hi => by
    obtain ⟨j, hj⟩ := (position_bijective (csortKey cs s2.mem) n0).surjective ⟨i, hi⟩
    have hpe : position (csortKey cs s2.mem) n0 j.1 = i := congrArg Fin.val hj
    rw [← hpe, hs3.1 j.1 j.2]; exact (hs2_a j.1 j.2).1
  have hs3_c : ∀ i < n12, s3.mem (a.bufC + i) < a.n := fun i hi => by
    rw [hs3.2.1 _ (by dsimp only [cs]; rcases hv.c_cnt with h | h <;> omega)
      (by dsimp only [cs]; rcases hv.b_c with h | h <;> omega)]
    exact (hs2_c i hi).1
  exact ⟨hcs_v, fun i hi => (hs2_a i hi).1, hs3_b, hs3_c⟩

/-! ## Top-level `dc3UpStepProg` specification, realization, and admissibility -/

/-- Complete specification of `dc3UpStepProg`: reconstructs `IsSuffixArray S SA` at
`a.outSaBase[0..a.n)`, preserving all memory outside `outSaBase`, `bufA`, `bufB`, `bufC`,
`rankBase`, and `cntBase`, in at most `22 * a.n + 3 * a.curK + 3` memory operations. -/
theorem dc3UpStepProg_spec {a : DC3UpArgs} {R : List ℕ} {s : Memory.State}
    (hv : DC3UpValid a s.mem)
    (hR : IsDC3Reduced (memList s.mem a.sBase a.n) R)
    (hsa12 : IsSuffixArray R (memList s.mem a.sa12Base (dc3M a.n))) :
    let prog := dc3UpStepProg a
    let s' := (Memory.spec 0).clientState s prog
    IsSuffixArray (memList s.mem a.sBase a.n) (memList s'.mem a.outSaBase a.n) ∧
    (∀ addr, (addr < a.outSaBase ∨ a.outSaBase + a.n ≤ addr) →
      (addr < a.bufA ∨ a.bufA + a.n ≤ addr) → (addr < a.bufB ∨ a.bufB + a.n ≤ addr) →
      (addr < a.bufC ∨ a.bufC + a.n ≤ addr) → (addr < a.rankBase ∨ a.rankBase + (a.n + 3) ≤ addr) →
      (addr < a.cntBase ∨ a.cntBase + a.curK ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 22 * a.n + 3 * a.curK + 3 := by
  obtain ⟨hn4, hn0_le, hm_le, hsum_n⟩ := dc3Up_dims hv
  set n0 := dc3N0 a.n; set m := dc3M a.n; set n12 := a.n - n0
  set S := memList s.mem a.sBase a.n
  have hS_pos : AllPos S := fun i hi => by
    rw [memList_getElem]; exact hv.all_pos i (by simpa [S, memList_length] using hi)
  have hS_len : S.length = a.n := memList_length _ _ _
  set s1 := dc3UpS1 a s
  have ⟨hs1_pres, hs1_rk0, hs1_rk1, hs1_rk2⟩ := dc3UpS1_pres a s
  set s2 := (Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
  have hs2 := dc3Split_spec hv hR hsa12 (s1 := s1)
    (fun r hr => hs1_pres _ (by rcases hv.rk_sa12 with h | h <;> omega)) ⟨hs1_rk0, hs1_rk1, hs1_rk2⟩
  obtain ⟨hrk2, hs2_a, hs2_a_ord, hs2_c, hs2_c_ord, hs2_pres, hs2_fr, hcost2⟩ := hs2
  have hs2_S : ∀ i < a.n, s2.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs2_pres _ (by rcases hv.a_s with h | h <;> omega)
      (by rcases hv.c_s with h | h <;> omega)
      (by rcases hv.rk_s with h | h <;> omega)).trans
      (hs1_pres _ (by rcases hv.rk_s with h | h <;> omega))
  let cs : CSortArgs := ⟨n0, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  have hcs_v : CSortValid cs s2.mem := (dc3UpStep_prefix hv hR hsa12).1
  set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs)
  have hs3 := countingSortOffsetProg_spec hcs_v
  have hcs_key_eq : ∀ i < n0, csortKey cs s2.mem i = dc3At S (s2.mem (a.bufA + i)) := fun i hi => by
    have hlt := (hs2_a i hi).1
    have hlt' : s2.mem (cs.inBase + i) + cs.off < cs.keyLen := by
      dsimp only [cs]; rw [Nat.add_zero]; exact hlt
    rw [csortKey_of_lt hlt', dc3At_memList, ite_eq_left hlt]
    dsimp only [cs]; rw [Nat.add_zero, hs2_S _ hlt]
  have hs3_sa0 : (∀ i < n0, s3.mem (a.bufB + i) < a.n ∧ s3.mem (a.bufB + i) % 3 = 0) ∧
      (∀ i j, i < j → j < n0 → S.drop (s3.mem (a.bufB + i)) < S.drop (s3.mem (a.bufB + j))) := by
    have hbij := position_bijective (csortKey cs s2.mem) n0
    let π : Fin n0 ≃ Fin n0 := Equiv.ofBijective _ hbij
    have hsort := dc3_s0_sorted_of_stable_first_char hS_pos (n0 := n0)
      (s0In := fun i => s2.mem (a.bufA + i)) (sa0 := fun i => s3.mem (a.bufB + i))
      (fun i hi => by rw [hS_len]; exact (hs2_a i hi).1) hs2_a_ord
      ⟨π, fun i => hs3.1 i.1 i.2,
        fun i j hlt => position_lt_key _ i.2 (by rwa [hcs_key_eq i.1 i.2, hcs_key_eq j.1 j.2]),
        fun i j hij heq => position_lt_same _ _ hij (by rwa [hcs_key_eq i.1 i.2,
          hcs_key_eq j.1 j.2])⟩
    refine ⟨fun i hi => ⟨by rw [← hS_len]; exact hsort.1 i hi, ?_⟩, hsort.2⟩
    have := hs3.1 (π.symm ⟨i, hi⟩).1 (π.symm ⟨i, hi⟩).2
    have hpe : position (csortKey cs s2.mem) n0 (π.symm ⟨i, hi⟩).1 = i :=
      congrArg Fin.val (π.apply_symm_apply ⟨i, hi⟩)
    rw [hpe] at this; rw [this]; exact (hs2_a _ (π.symm ⟨i, hi⟩).2).2
  have hs3_S : ∀ i < a.n, s3.mem (a.sBase + i) = s.mem (a.sBase + i) := fun i hi =>
    (hs3.2.1 _ (by dsimp only [cs]; rcases hv.cnt_s with h | h <;> omega)
      (by dsimp only [cs]; rcases hv.b_s with h | h <;> omega)).trans (hs2_S i hi)
  have hs3_c : ∀ i < n12, s3.mem (a.bufC + i) = s2.mem (a.bufC + i) := fun i hi =>
    hs3.2.1 _ (by dsimp only [cs]; rcases hv.c_cnt with h | h <;> omega)
      (by dsimp only [cs]; rcases hv.b_c with h | h <;> omega)
  have hs3_rk : ∀ p < a.n + 3, s3.mem (a.rankBase + p) = s2.mem (a.rankBase + p) := fun p hp =>
    hs3.2.1 _ (by dsimp only [cs]; rcases hv.rk_cnt with h | h <;> omega)
      (by dsimp only [cs]; rcases hv.b_rk with h | h <;> omega)
  have hinv4 := iterate_invariant_of dc3MergeStep (a, n0, n12)
    (fun rem (st : ℕ × ℕ) u =>
      st.1 + st.2 + rem = a.n ∧ st.1 ≤ n0 ∧ st.2 ≤ n12 ∧
      (∀ r < st.1 + st.2, u.mem (a.outSaBase + r) < a.n) ∧
      (∀ r₁ r₂, r₁ < r₂ → r₂ < st.1 + st.2 →
        S.drop (u.mem (a.outSaBase + r₁)) < S.drop (u.mem (a.outSaBase + r₂))) ∧
      (∀ r < st.1 + st.2, st.1 < n0 →
        S.drop (u.mem (a.outSaBase + r)) < S.drop (s3.mem (a.bufB + st.1))) ∧
      (∀ r < st.1 + st.2, st.2 < n12 →
        S.drop (u.mem (a.outSaBase + r)) < S.drop (s2.mem (a.bufC + st.2))) ∧
      (∀ addr, (addr < a.outSaBase ∨ a.outSaBase + a.n ≤ addr) → u.mem addr = s3.mem addr) ∧
      u.frontier = s3.frontier)
    (fun rem st u ⟨hsum, hi0, hi12, hlt_out, hmono_out, hlt_b, hlt_c, hpres, hfr⟩ => by
      have hk_lt : st.1 + st.2 < a.n := by omega
      have hu_b : ∀ i < n0, u.mem (a.bufB + i) = s3.mem (a.bufB + i) := fun i hi =>
        hpres _ (by rcases hv.out_b with h | h <;> omega)
      have hu_c : ∀ i < n12, u.mem (a.bufC + i) = s2.mem (a.bufC + i) := fun i hi =>
        (hpres _ (by rcases hv.out_c with h | h <;> omega)).trans (hs3_c i hi)
      have hu_S : memList u.mem a.sBase a.n = S := by
        apply List.ext_getElem (by simp [S, memList_length])
        intro i hi _; rw [memList_getElem, memList_getElem]
        exact (hpres _ (by rcases hv.out_s with h | h <;> omega)).trans
          (hs3_S i (by simpa [memList_length] using hi))
      have hu_rk : ∀ p < a.n + 3, u.mem (a.rankBase + p) = s2.mem (a.rankBase + p) := fun p hp =>
        (hpres _ (by rcases hv.out_rk with h | h <;> omega)).trans (hs3_rk p hp)
      have hpush : ∀ v i0' i12', i0' + i12' = st.1 + st.2 + 1 → i0' ≤ n0 → i12' ≤ n12 → v < a.n →
          (∀ r < st.1 + st.2, S.drop (u.mem (a.outSaBase + r)) < S.drop v) →
          (i0' < n0 → S.drop v < S.drop (s3.mem (a.bufB + i0'))) →
          (i12' < n12 → S.drop v < S.drop (s2.mem (a.bufC + i12'))) →
          let u' : Memory.State :=
            ⟨Function.update u.mem (a.outSaBase + (st.1 + st.2)) v, u.frontier⟩
          i0' + i12' + rem = a.n ∧ i0' ≤ n0 ∧ i12' ≤ n12 ∧
          (∀ r < i0' + i12', u'.mem (a.outSaBase + r) < a.n) ∧
          (∀ r₁ r₂, r₁ < r₂ → r₂ < i0' + i12' →
            S.drop (u'.mem (a.outSaBase + r₁)) < S.drop (u'.mem (a.outSaBase + r₂))) ∧
          (∀ r < i0' + i12', i0' < n0 →
            S.drop (u'.mem (a.outSaBase + r)) < S.drop (s3.mem (a.bufB + i0'))) ∧
          (∀ r < i0' + i12', i12' < n12 →
            S.drop (u'.mem (a.outSaBase + r)) < S.drop (s2.mem (a.bufC + i12'))) ∧
          (∀ addr, (addr < a.outSaBase ∨ a.outSaBase + a.n ≤ addr) → u'.mem addr = s3.mem addr) ∧
          u'.frontier = s3.frontier := fun v i0' i12' hs' h0' h12' hv' hgt hb' hc' => by
        refine ⟨by omega, h0', h12', fun r hr => ?_, fun r₁ r₂ h12 hr₂ => ?_,
          fun r hr hlt => ?_, fun r hr hlt => ?_, fun addr haddr => ?_, hfr⟩
        · dsimp only
          rcases eq_or_ne r (st.1 + st.2) with rfl | hne
          · rw [Function.update_self]; exact hv'
          · rw [Function.update_of_ne (by omega)]; exact hlt_out r (by omega)
        · dsimp only; rw [Function.update_of_ne (by omega)]
          rcases eq_or_ne r₂ (st.1 + st.2) with rfl | hne
          · rw [Function.update_self]; exact hgt r₁ (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hmono_out r₁ r₂ h12 (by omega)
        · dsimp only
          rcases eq_or_ne r (st.1 + st.2) with rfl | hne
          · rw [Function.update_self]; exact hb' hlt
          · rw [Function.update_of_ne (by omega)]; exact lt_trans (hgt r (by omega)) (hb' hlt)
        · dsimp only
          rcases eq_or_ne r (st.1 + st.2) with rfl | hne
          · rw [Function.update_self]; exact hc' hlt
          · rw [Function.update_of_ne (by omega)]; exact lt_trans (hgt r (by omega)) (hc' hlt)
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
      unfold dc3MergeStep; dsimp only
      by_cases he0 : st.1 = n0
      · have h12_lt : st.2 < n12 := by omega
        rw [ite_eq_left he0, clientResult_bind_read, clientResult_bind_write,
          clientResult_pure, clientState_bind_read, clientState_bind_write, clientState_pure,
          hu_c st.2 h12_lt]
        exact hpush _ st.1 (st.2 + 1) (by omega) (by omega) (by omega) (hs2_c st.2 h12_lt).1
          (fun r hr => hlt_c r hr h12_lt) (fun h => by omega)
          (fun h12' => hs2_c_ord st.2 (st.2 + 1) (Nat.lt_succ_self _) h12')
      · rw [ite_eq_right he0]
        have h0_lt : st.1 < n0 := by omega
        by_cases he12 : st.2 = n12
        · rw [ite_eq_left he12, clientResult_bind_read, clientResult_bind_write,
            clientResult_pure, clientState_bind_read, clientState_bind_write, clientState_pure,
            hu_b st.1 h0_lt]
          exact hpush _ (st.1 + 1) st.2 (by omega) (by omega) (by omega) (hs3_sa0.1 st.1 h0_lt).1
            (fun r hr => hlt_b r hr h0_lt)
            (fun h0' => hs3_sa0.2 st.1 (st.1 + 1) (Nat.lt_succ_self _) h0')
            (fun h => by omega)
        · rw [ite_eq_right he12]
          have h12_lt : st.2 < n12 := by omega
          set p0 := s3.mem (a.bufB + st.1)
          set p12 := s2.mem (a.bufC + st.2)
          have hp0_lt := (hs3_sa0.1 st.1 h0_lt).1
          have hp0_m := (hs3_sa0.1 st.1 h0_lt).2
          have hp12_lt := (hs2_c st.2 h12_lt).1
          have hp12_m := (hs2_c st.2 h12_lt).2
          have hcmp := dc3MergeCmpProg_spec (sBase := a.sBase) (n := a.n) (rankBase := a.rankBase)
            (s := u) hp0_lt hp12_lt
          have hrk_eq : (fun p => if p < a.n + 3 then u.mem (a.rankBase + p) else 0) =
              (fun p => if p < a.n + 3 then s2.mem (a.rankBase + p) else 0) := by
            funext p
            split_ifs with hp
            · exact hu_rk p hp
            · rfl
          have hcmp_iff : (Memory.spec 0).clientResult u
              (dc3MergeCmpProg ((a.sBase, a.n, a.rankBase), (p0, p12))) = 1 ↔
              S.drop p0 < S.drop p12 := by
            rw [hcmp.1, hu_S, hrk_eq]
            exact dc3MergeLt_iff hS_pos hrk2 (by rw [hS_len]; exact hp0_lt)
              (by rw [hS_len]; exact hp12_lt) hp0_m hp12_m
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind,
            clientState_bind_read, clientState_bind_read, clientState_bind,
            hu_b st.1 h0_lt, hu_c st.2 h12_lt, hcmp.2.1]
          by_cases ht0 : (Memory.spec 0).clientResult u
              (dc3MergeCmpProg ((a.sBase, a.n, a.rankBase), (p0, p12))) = 1
          · rw [ite_eq_left ht0, clientResult_bind_write, clientResult_pure,
              clientState_bind_write, clientState_pure]
            exact hpush _ (st.1 + 1) st.2 (by omega) (by omega) (by omega) hp0_lt
              (fun r hr => hlt_b r hr h0_lt)
              (fun h0' => hs3_sa0.2 st.1 (st.1 + 1) (Nat.lt_succ_self _) h0')
              (fun _ => hcmp_iff.mp ht0)
          · have hlt120 : S.drop p12 < S.drop p0 := by
              have hnot : ¬(S.drop p0 < S.drop p12) := fun h => ht0 (hcmp_iff.mpr h)
              have hne_drop : S.drop p0 ≠ S.drop p12 := fun heq => by
                have hlen := congrArg List.length heq
                simp only [List.length_drop, hS_len] at hlen
                have h0lt : p0 < a.n := hp0_lt
                have h12lt : p12 < a.n := hp12_lt
                have h0m : p0 % 3 = 0 := hp0_m
                have h12m : p12 % 3 ≠ 0 := hp12_m
                omega
              rcases lt_trichotomy (S.drop p0) (S.drop p12) with h | h | h
              · exact absurd h hnot
              · exact absurd h hne_drop
              · exact h
            rw [ite_eq_right ht0, clientResult_bind_write, clientResult_pure,
              clientState_bind_write, clientState_pure]
            exact hpush _ st.1 (st.2 + 1) (by omega) (by omega) (by omega) hp12_lt
              (fun r hr => hlt_c r hr h12_lt) (fun _ => hlt120)
              (fun h12' => hs2_c_ord st.2 (st.2 + 1) (Nat.lt_succ_self _) h12'))
    (n := a.n) (a := (0, 0)) (s := s3)
    ⟨by omega, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost4 : memoryCost (iterate dc3MergeStep (a, n0, n12) a.n (0, 0)) s3 ≤ 9 * a.n := by
    have := memoryCost_iterate_le_of dc3MergeStep 9 (a, n0, n12) (fun st u => by
      unfold dc3MergeStep; dsimp only
      refine memoryCost_ite_le (k := 9)
        ((memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
          (memoryCost_pure _ _).le).trans (by omega))
        (memoryCost_ite_le (k := 9)
          ((memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            (memoryCost_pure _ _).le).trans (by omega))
          ((memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_bind_le (k₁ := 6) (memoryCost_dc3MergeCmpProg_le _ _)
            fun _ _ => memoryCost_ite_le (k := 1)
              (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
              (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)).trans (by omega))))
      a.n (0, 0) s3
    omega
  have hs'_eq : (Memory.spec 0).clientState s (dc3UpStepProg a) =
      (Memory.spec 0).clientState s3 (iterate dc3MergeStep (a, n0, n12) a.n (0, 0)) := by
    unfold dc3UpStepProg; dsimp only
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    change (Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0)))
        (countingSortOffsetProg cs))
      (iterate dc3MergeStep (a, n0, n12) a.n (0, 0)) = _
    rfl
  dsimp only
  refine ⟨?_, fun addr ho ha hb hc hrk hcnt => ?_, ?_, ?_⟩
  · rw [hs'_eq]
    apply isSuffixArray_of_strictMono (by simp [S, memList_length])
    · intro r hr; rw [memList_length] at hr; rw [memList_getElem, hS_len]
      exact hinv4.2.2.2.1 r (by have := hinv4.1; omega)
    · intro r₁ r₂ h12 hr₂; rw [memList_length] at hr₂; rw [memList_getElem, memList_getElem]
      exact hinv4.2.2.2.2.1 r₁ r₂ h12 (by have := hinv4.1; omega)
  · rw [hs'_eq]
    exact (hinv4.2.2.2.2.2.2.2.1 addr ho).trans
      ((hs3.2.1 addr (by dsimp only [cs]; exact hcnt)
        (by dsimp only [cs]; rcases hb with h | h <;> omega)).trans
        ((hs2_pres addr ha hc hrk).trans (hs1_pres addr hrk)))
  · rw [hs'_eq]; exact hinv4.2.2.2.2.2.2.2.2.trans (hs3.2.2.trans hs2_fr)
  · unfold dc3UpStepProg; dsimp only
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have hc3 := memoryCost_countingSortOffsetProg_le cs s2
    have ⟨_, _, _, _, hsum_m, hn0_val⟩ := dc3M_bounds hn4
    dsimp only [n0, m, n12, cs, s1, s2, s3, dc3UpS1] at hc3 hcost2 hcost4 ⊢
    rw [show (a.n + 2) / 3 + a.n / 3 = dc3M a.n from rfl,
      show (a.n + 2) / 3 = dc3N0 a.n from rfl]
    omega

/-! ## Factored loop-step transitions for realization and admissibility -/

private theorem dc3SplitStep_step {a : DC3UpArgs} {s0 u : Memory.State} {st : ℕ × ℕ × ℕ}
    (hv : DC3UpValid a s0.mem) (hr : st.1 < dc3M a.n)
    (hc0 : st.2.1 ≤ dc3N0 a.n) (hc12 : st.2.2 ≤ a.n - dc3N0 a.n)
    (hsa : ∀ r < dc3M a.n, u.mem (a.sa12Base + r) = s0.mem (a.sa12Base + r))
    (ht_lt : s0.mem (a.sa12Base + st.1) < dc3M a.n) :
    let res := (Memory.spec 0).clientResult u (dc3SplitStep ((a, dc3N0 a.n), st))
    let u' := (Memory.spec 0).clientState u (dc3SplitStep ((a, dc3N0 a.n), st))
    res.1 = st.1 + 1 ∧
    res.2.1 = st.2.1 + (if s0.mem (a.sa12Base + st.1) < dc3N0 a.n then 1 else 0) ∧
    res.2.2 = st.2.2 + (if dc3Pos a.n (s0.mem (a.sa12Base + st.1)) < a.n then 1 else 0) ∧
    (∀ r < dc3M a.n, u'.mem (a.sa12Base + r) = s0.mem (a.sa12Base + r)) ∧
    u'.frontier = u.frontier := by
  have hn4 := hv.n_ge
  have ⟨hn0_pos, hn0_lt, _, _, _, _⟩ := dc3M_bounds hn4
  have ht_eq := hsa st.1 hr
  dsimp only; unfold dc3SplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ht_eq]
  by_cases htn0 : s0.mem (a.sa12Base + st.1) < dc3N0 a.n
  · have hpos_t : dc3Pos a.n (s0.mem (a.sa12Base + st.1)) =
        3 * s0.mem (a.sa12Base + st.1) + 1 := ite_eq_left htn0
    rw [ite_eq_left htn0, clientResult_bind_write, clientState_bind_write]
    by_cases hpn : 3 * s0.mem (a.sa12Base + st.1) + 1 < a.n
    · rw [ite_eq_left hpn, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
        clientState_bind_write, clientState_bind_write, clientState_pure]
      refine ⟨rfl, by simp [htn0], by simp [hpos_t, hpn], fun r hr' => ?_, rfl⟩
      dsimp only
      rw [Function.update_of_ne (by rcases hv.c_sa12 with h | h <;> omega),
        Function.update_of_ne (by rcases hv.rk_sa12 with h | h <;> omega),
        Function.update_of_ne (by rcases hv.a_sa12 with h | h <;> omega)]
      exact hsa r hr'
    · rw [ite_eq_right hpn, clientResult_pure, clientState_pure]
      refine ⟨rfl, by simp [htn0], by simp [hpos_t, hpn], fun r hr' => ?_, rfl⟩
      dsimp only
      rw [Function.update_of_ne (by rcases hv.a_sa12 with h | h <;> omega)]; exact hsa r hr'
  · have hpos_t : dc3Pos a.n (s0.mem (a.sa12Base + st.1)) =
        3 * (s0.mem (a.sa12Base + st.1) - dc3N0 a.n) + 2 := ite_eq_right htn0
    have hpn : 3 * (s0.mem (a.sa12Base + st.1) - dc3N0 a.n) + 2 < a.n :=
      dc3Pos_mod2_lt ht_lt (not_lt.mp htn0)
    rw [ite_eq_right htn0, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure]
    refine ⟨rfl, by simp [htn0], by simp [hpos_t, hpn], fun r hr' => ?_, rfl⟩
    dsimp only
    rw [Function.update_of_ne (by rcases hv.c_sa12 with h | h <;> omega),
      Function.update_of_ne (by rcases hv.rk_sa12 with h | h <;> omega)]
    exact hsa r hr'

private theorem dc3MergeStep_step {a : DC3UpArgs} {mem0 : ℕ → ℕ} {u : Memory.State} {st : ℕ × ℕ}
    (hv : DC3UpValid a mem0) (hi0 : st.1 ≤ dc3N0 a.n) (hi12 : st.2 ≤ a.n - dc3N0 a.n)
    (hk : st.1 + st.2 < a.n)
    (hub : ∀ i < dc3N0 a.n, u.mem (a.bufB + i) < a.n)
    (huc : ∀ i < a.n - dc3N0 a.n, u.mem (a.bufC + i) < a.n) :
    let prog := dc3MergeStep ((a, dc3N0 a.n, a.n - dc3N0 a.n), st)
    let res := (Memory.spec 0).clientResult u prog
    let u' := (Memory.spec 0).clientState u prog
    res.1 + res.2 = st.1 + st.2 + 1 ∧ res.1 ≤ dc3N0 a.n ∧ res.2 ≤ a.n - dc3N0 a.n ∧
    (∀ i < dc3N0 a.n, u'.mem (a.bufB + i) < a.n) ∧
    (∀ i < a.n - dc3N0 a.n, u'.mem (a.bufC + i) < a.n) ∧
    u'.frontier = u.frontier := by
  have hn0_le : dc3N0 a.n ≤ a.n := le_of_lt (dc3M_bounds hv.n_ge).2.1
  dsimp only; unfold dc3MergeStep; dsimp only
  by_cases he0 : st.1 = dc3N0 a.n
  · rw [ite_eq_left he0, clientResult_bind_read, clientResult_bind_write, clientResult_pure,
      clientState_bind_read, clientState_bind_write, clientState_pure]
    refine ⟨by omega, by omega, by omega, fun i hi => ?_, fun i hi => ?_, rfl⟩
    · dsimp only
      rw [Function.update_of_ne (by rcases hv.out_b with h | h <;> omega)]; exact hub i hi
    · dsimp only
      rw [Function.update_of_ne (by rcases hv.out_c with h | h <;> omega)]; exact huc i hi
  · rw [ite_eq_right he0]
    by_cases he12 : st.2 = a.n - dc3N0 a.n
    · rw [ite_eq_left he12, clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure]
      refine ⟨by omega, by omega, by omega, fun i hi => ?_, fun i hi => ?_, rfl⟩
      · dsimp only
        rw [Function.update_of_ne (by rcases hv.out_b with h | h <;> omega)]; exact hub i hi
      · dsimp only
        rw [Function.update_of_ne (by rcases hv.out_c with h | h <;> omega)]; exact huc i hi
    · rw [ite_eq_right he12, clientResult_bind_read, clientResult_bind_read, clientResult_bind,
        clientState_bind_read, clientState_bind_read, clientState_bind,
        (dc3MergeCmpProg_spec (hub st.1 (by omega)) (huc st.2 (by omega))).2.1]
      split_ifs <;> (
        rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
        refine ⟨by omega, by omega, by omega, fun i hi => ?_, fun i hi => ?_, rfl⟩
        · dsimp only; rw [Function.update_of_ne (by rcases hv.out_b with h | h <;> omega)]
          exact hub i hi
        · dsimp only; rw [Function.update_of_ne (by rcases hv.out_c with h | h <;> omega)]
          exact huc i hi)

/-- Exact Word-RAM realization of `dc3UpStepProg` with linear local control work (`2 * a.n`). -/
theorem dc3UpStepProg_realizes :
    Realizes .exact dc3UpStepProg (WordEncoding.encode (α := DC3UpArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        DC3UpValid a s.mem ∧
        (∃ R, IsDC3Reduced (memList s.mem a.sBase a.n) R ∧
          IsSuffixArray R (memList s.mem a.sa12Base (dc3M a.n))) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (a.sa12Base + dc3M a.n) ∧
        Fits w (a.outSaBase + a.n) ∧ Fits w (a.bufA + a.n) ∧
        Fits w (a.bufB + a.n) ∧ Fits w (a.bufC + a.n) ∧
        Fits w (a.rankBase + (a.n + 3)) ∧ Fits w (a.cntBase + a.curK))
      (fun a _ => 2 * a.n) := by
  unfold dc3UpStepProg
  realize [dc3SplitStep_realizes, countingSortOffsetProg_realizes, dc3MergeStep_realizes]
  all_goals
    obtain ⟨hv, ⟨R, hR, hsa12⟩, hfs, hfsa12, hfout, hfa, hfb, hfc, hfrk, hfcnt⟩ := h
    obtain ⟨hn4, hn0_le, hm_le, hsum_n⟩ := dc3Up_dims hv
    set n0 := dc3N0 d.n; set m := dc3M d.n; set n12 := d.n - n0
    try simp only [Cslib.WordRAM.Realization.iterationWork_zero]
    try first
      | decide | exact hfrk.of_le (by omega) | exact hfs.of_le (by omega)
      | exact hfa.of_le (by omega) | exact hfb.of_le (by omega)
      | exact hfcnt.of_le (by omega) | omega
  · -- `iterate dc3SplitStep`
    have ⟨hs1_pres, _, _, _⟩ := dc3UpS1_pres d s
    have hR_len : R.length = m := by rw [hR.1, memList_length]
    have hsa12_lt : ∀ r < m, s.mem (d.sa12Base + r) < m := fun r hr => by
      have h1 := hsa12.getElem_lt (by simpa [memList_length] using hr)
      rw [memList_getElem] at h1; omega
    let c0 : ℕ → ℕ := fun r => Nat.count (fun k => s.mem (d.sa12Base + k) < n0) r
    let c12 : ℕ → ℕ := fun r => Nat.count (fun k => dc3Pos d.n (s.mem (d.sa12Base + k)) < d.n) r
    obtain ⟨hc0_m, hc12_m⟩ := dc3Split_counts hn4 hR_len hsa12
    have hc0_le : ∀ r ≤ m, c0 r ≤ n0 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc0_m
    have hc12_le : ∀ r ≤ m, c12 r ≤ n12 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc12_m
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ × ℕ) u =>
        st.1 + rem = m ∧ st.2.1 = c0 st.1 ∧ st.2.2 = c12 st.1 ∧
        ∀ r < m, u.mem (d.sa12Base + r) = s.mem (d.sa12Base + r)) ?_ ?_
    · intro rem st u ⟨hsum, h0, h12, hsa⟩
      have hr_lt : st.1 < m := by omega
      have ht_eq := hsa st.1 hr_lt
      have ht_lt := hsa12_lt st.1 hr_lt
      have hc0_succ : c0 (st.1 + 1) = c0 st.1 + if s.mem (d.sa12Base + st.1) < n0 then 1 else 0 :=
        Nat.count_succ _ _
      have hc12_succ : c12 (st.1 + 1) =
          c12 st.1 + if dc3Pos d.n (s.mem (d.sa12Base + st.1)) < d.n then 1 else 0 :=
        Nat.count_succ _ _
      have hst := dc3SplitStep_step hv hr_lt (h0 ▸ hc0_le st.1 (by omega))
        (h12 ▸ hc12_le st.1 (by omega)) hsa ht_lt
      dsimp only
      refine ⟨⟨⟨by decide, hfrk.of_le (by omega), hfrk.of_le (by omega)⟩,
        hn4, hr_lt, h0 ▸ hc0_le st.1 (by omega), h12 ▸ hc12_le st.1 (by omega),
        ht_eq.symm ▸ ht_lt,
        fun hlt => by
          rw [ht_eq] at hlt; change s.mem (d.sa12Base + st.1) < n0 at hlt
          have := hc0_le (st.1 + 1) (by omega); rw [hc0_succ, ite_eq_left hlt] at this
          rw [show (d.n + 2) / 3 = n0 from rfl]; omega,
        fun hlt => by
          rw [ht_eq] at hlt; have := hc12_le (st.1 + 1) (by omega)
          rw [hc12_succ, ite_eq_left hlt] at this
          rw [show (d.n + 2) / 3 = n0 from rfl]; omega,
        hfsa12, hfa, hfc, hfrk⟩, ?_⟩
      exact ⟨by rw [hst.1]; omega, by rw [hst.2.1, hst.1, hc0_succ, h0],
        by rw [hst.2.2.1, hst.1, hc12_succ, h12], hst.2.2.2.1⟩
    · exact ⟨Nat.zero_add _, rfl, rfl, fun r hr => by
        have := hs1_pres (d.sa12Base + r) (by rcases hv.rk_sa12 with h | h <;> omega)
        simpa [dc3UpS1] using this⟩
  · exact (by simpa [dc3UpS1] using (dc3UpStep_prefix hv hR hsa12).1)
  · intro i hi
    have hlt := (dc3UpStep_prefix hv hR hsa12).2.1 i hi
    dsimp only [dc3UpS1] at hlt
    rw [show (d.n + 2) / 3 + d.n / 3 = dc3M d.n from rfl, show (d.n + 2) / 3 = dc3N0 d.n from rfl]
    exact ⟨hfs.of_le (by omega), hfs.of_le (by omega)⟩
  · -- `iterate dc3MergeStep`
    obtain ⟨_, _, hs3_b, hs3_c⟩ := dc3UpStep_prefix hv hR hsa12
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) u =>
        st.1 + st.2 + rem = d.n ∧ st.1 ≤ n0 ∧ st.2 ≤ n12 ∧
        (∀ i < n0, u.mem (d.bufB + i) < d.n) ∧ (∀ i < n12, u.mem (d.bufC + i) < d.n)) ?_ ?_
    · intro rem st u ⟨hsum, hi0, hi12, hub, huc⟩
      have hst := dc3MergeStep_step hv hi0 hi12 (by omega) hub huc
      dsimp only
      refine ⟨⟨⟨by decide, hfrk.of_le (by omega), hfrk.of_le (by omega)⟩,
        ⟨⟨by decide, by dsimp only [n0] at hn0_le; omega⟩,
          hfrk.of_le (by omega), hfrk.of_le (by omega)⟩,
        hn4, hsum_n, hi0, hi12, by omega, hub st.1, huc st.2, hfs, hfout, hfb, hfc, hfrk⟩, ?_⟩
      exact ⟨by rw [hst.1]; omega, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1⟩
    · dsimp only [dc3UpS1] at hs3_b hs3_c
      exact ⟨by omega, Nat.zero_le _, Nat.zero_le _, hs3_b, hs3_c⟩

/-- Admissibility of `dc3UpStepProg`. -/
theorem validHistory_dc3UpStepProg {w : ℕ} {a : DC3UpArgs} {R : List ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : DC3UpValid a s.mem)
    (hR : IsDC3Reduced (memList s.mem a.sBase a.n) R)
    (hsa12 : IsSuffixArray R (memList s.mem a.sa12Base (dc3M a.n)))
    (hs : a.sBase + a.n ≤ s.frontier) (hsa12_fr : a.sa12Base + dc3M a.n ≤ s.frontier)
    (hout : a.outSaBase + a.n ≤ s.frontier) (ha : a.bufA + a.n ≤ s.frontier)
    (hb : a.bufB + a.n ≤ s.frontier) (hc : a.bufC + a.n ≤ s.frontier)
    (hrk : a.rankBase + (a.n + 3) ≤ s.frontier) (hcnt : a.cntBase + a.curK ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dc3UpStepProg a)) := by
  obtain ⟨hn4, hn0_le, hm_le, hsum_n⟩ := dc3Up_dims hv
  set n0 := dc3N0 a.n; set m := dc3M a.n; set n12 := a.n - n0
  have hR_len : R.length = m := by rw [hR.1, memList_length]
  have hsa12_lt : ∀ r < m, s.mem (a.sa12Base + r) < m := fun r hr => by
    have h1 := hsa12.getElem_lt (by simpa [memList_length] using hr)
    rw [memList_getElem] at h1; omega
  unfold dc3UpStepProg; dsimp only
  have hv_w0 := validHistory_write (w := w) (s := s) (a := a.rankBase + a.n) (v := 0)
    (by omega) (fits_zero w)
  refine validHistory_bind_step hv_w0 ?_
  have hwf0 := wellFormed_clientState hwf hv_w0
  rw [clientState_write] at hwf0 ⊢
  refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
  refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
  set s1 := dc3UpS1 a s
  have hwf1 : Memory.WellFormed w s1 :=
    ⟨hwf.frontier_fits, fun addr => by
      dsimp only [s1, dc3UpS1]
      rcases eq_or_ne addr (a.rankBase + (a.n + 2)) with rfl | h2
      · rw [Function.update_self]; exact fits_zero w
      · rw [Function.update_of_ne h2]
        rcases eq_or_ne addr (a.rankBase + (a.n + 1)) with rfl | h1
        · rw [Function.update_self]; exact fits_zero w
        · rw [Function.update_of_ne h1]
          rcases eq_or_ne addr (a.rankBase + a.n) with rfl | h0
          · rw [Function.update_self]; exact fits_zero w
          · rw [Function.update_of_ne h0]; exact hwf.mem_fits addr⟩
  have ⟨hs1_pres, hs1_rk0, hs1_rk1, hs1_rk2⟩ := dc3UpS1_pres a s
  let c0 : ℕ → ℕ := fun r => Nat.count (fun k => s.mem (a.sa12Base + k) < n0) r
  let c12 : ℕ → ℕ := fun r => Nat.count (fun k => dc3Pos a.n (s.mem (a.sa12Base + k)) < a.n) r
  obtain ⟨hc0_m, hc12_m⟩ := dc3Split_counts hn4 hR_len hsa12
  have hc0_le : ∀ r ≤ m, c0 r ≤ n0 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc0_m
  have hc12_le : ∀ r ≤ m, c12 r ≤ n12 := fun r hr => (Nat.count_monotone _ hr).trans_eq hc12_m
  have hv_split : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))) := by
    have haux : ∀ rem (st : ℕ × ℕ × ℕ) (u : Memory.State),
        st.1 + rem = m → st.2.1 = c0 st.1 → st.2.2 = c12 st.1 →
        (∀ r < m, u.mem (a.sa12Base + r) = s.mem (a.sa12Base + r)) →
        u.frontier = s.frontier →
        (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (iterate dc3SplitStep (a, n0) rem st)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro st u hsum h0 h12 hsa hfru
        have hr_lt : st.1 < m := by omega
        have ht_eq := hsa st.1 hr_lt
        have ht_lt := hsa12_lt st.1 hr_lt
        have hc0_ub : st.2.1 ≤ n0 := h0 ▸ hc0_le st.1 (by omega)
        have hc12_ub : st.2.2 ≤ n12 := h12 ▸ hc12_le st.1 (by omega)
        have hc0_succ : c0 (st.1 + 1) = c0 st.1 + if s.mem (a.sa12Base + st.1) < n0 then 1 else 0 :=
          Nat.count_succ _ _
        have hc12_succ : c12 (st.1 + 1) =
            c12 st.1 + if dc3Pos a.n (s.mem (a.sa12Base + st.1)) < a.n then 1 else 0 :=
          Nat.count_succ _ _
        have hstep_v : (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (dc3SplitStep ((a, n0), st))) := by
          unfold dc3SplitStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          rw [ht_eq]
          refine validHistory_ite (fun htn0 => ?_) (fun htn0 => ?_)
          · have hc0_lt : st.2.1 < n0 := by
              have := hc0_le (st.1 + 1) (by omega); rw [hc0_succ, ite_eq_left htn0] at this; omega
            refine validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by
              have ⟨_, _, _, _, _, hn0_val⟩ := dc3M_bounds hn4
              dsimp only [n0] at htn0; omega)) ?_
            exact validHistory_ite
              (fun hpn => by
                have hc12_lt : st.2.2 < n12 := by
                  have hpos_t : dc3Pos a.n (s.mem (a.sa12Base + st.1)) =
                      3 * s.mem (a.sa12Base + st.1) + 1 := ite_eq_left htn0
                  have := hc12_le (st.1 + 1) (by omega)
                  rw [hc12_succ, hpos_t, ite_eq_left hpn] at this; omega
                exact validHistory_write_bind (by dsimp only; omega)
                  (hwf.frontier_fits.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega)
                    (hwf.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _)))
              (fun _ => validHistory_pure _ _ _)
          · have hpn : 3 * (s.mem (a.sa12Base + st.1) - n0) + 2 < a.n :=
              dc3Pos_mod2_lt ht_lt (not_lt.mp htn0)
            have hc12_lt : st.2.2 < n12 := by
              have hpos_t : dc3Pos a.n (s.mem (a.sa12Base + st.1)) =
                  3 * (s.mem (a.sa12Base + st.1) - n0) + 2 := ite_eq_right htn0
              have := hc12_le (st.1 + 1) (by omega)
              rw [hc12_succ, hpos_t, ite_eq_left hpn] at this; omega
            exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
                (validHistory_pure _ _ _))
        have hst := dc3SplitStep_step hv hr_lt hc0_ub hc12_ub hsa ht_lt
        refine validHistory_bind_step hstep_v ?_
        exact ih _ _ (by rw [hst.1]; omega) (by rw [hst.2.1, hst.1, hc0_succ, h0])
          (by rw [hst.2.2.1, hst.1, hc12_succ, h12]) hst.2.2.2.1 (hst.2.2.2.2.trans hfru)
    exact haux m (0, 0, 0) s1 (Nat.zero_add _) rfl rfl
      (fun r hr => hs1_pres _ (by rcases hv.rk_sa12 with h | h <;> omega)) rfl
  refine validHistory_bind_step hv_split ?_
  set s2 := (Memory.spec 0).clientState s1 (iterate dc3SplitStep (a, n0) m (0, 0, 0))
  have hwf2 := wellFormed_clientState hwf1 hv_split
  have hs2 := dc3Split_spec hv hR hsa12 (s1 := s1)
    (fun r hr => hs1_pres _ (by rcases hv.rk_sa12 with h | h <;> omega)) ⟨hs1_rk0, hs1_rk1, hs1_rk2⟩
  obtain ⟨hcs_v, _, hs3_b, hs3_c⟩ := dc3UpStep_prefix hv hR hsa12
  let cs : CSortArgs := ⟨n0, a.curK, a.sBase, a.n, 0, a.bufA, a.cntBase, a.bufB⟩
  have hv_cs := validHistory_countingSortOffsetProg hwf2 hcs_v
    (by dsimp only [cs]; rw [hs2.2.2.2.2.2.2.1]; dsimp only [s1, dc3UpS1]; omega)
    (by dsimp only [cs]; rw [hs2.2.2.2.2.2.2.1]; dsimp only [s1, dc3UpS1]; omega)
    (by dsimp only [cs]; rw [hs2.2.2.2.2.2.2.1]; exact hcnt)
    (by dsimp only [cs]; rw [hs2.2.2.2.2.2.2.1]; exact hs)
  refine validHistory_bind_step hv_cs ?_
  set s3 := (Memory.spec 0).clientState s2 (countingSortOffsetProg cs)
  have hfr3 : s3.frontier = s.frontier :=
    (countingSortOffsetProg_spec hcs_v).2.2.trans hs2.2.2.2.2.2.2.1
  have haux_m : ∀ rem (st : ℕ × ℕ) (u : Memory.State),
      st.1 + st.2 + rem = a.n → st.1 ≤ n0 → st.2 ≤ n12 →
      (∀ i < n0, u.mem (a.bufB + i) < a.n) → (∀ i < n12, u.mem (a.bufC + i) < a.n) →
      u.frontier = s.frontier →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate dc3MergeStep (a, n0, n12) rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st u hsum hi0 hi12 hub huc hfru
      have hstep_v : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (dc3MergeStep ((a, n0, n12), st))) := by
        unfold dc3MergeStep; dsimp only
        refine validHistory_ite (fun he0 => validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by
            have := huc st.2 (by omega); omega)) (validHistory_pure _ _ _))) fun he0 => ?_
        refine validHistory_ite (fun he12 => validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by
            have := hub st.1 (by omega); omega)) (validHistory_pure _ _ _))) fun he12 => ?_
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        refine validHistory_bind_step (validHistory_dc3MergeCmpProg (hub st.1 (by omega))
          (huc st.2 (by omega)) (by omega) (by omega)) ?_
        rw [(dc3MergeCmpProg_spec (hub st.1 (by omega)) (huc st.2 (by omega))).2.1]
        exact validHistory_ite
          (fun _ => validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by
            have := hub st.1 (by omega); omega)) (validHistory_pure _ _ _))
          (fun _ => validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by
            have := huc st.2 (by omega); omega)) (validHistory_pure _ _ _))
      have hst := dc3MergeStep_step hv hi0 hi12 (by omega) hub huc
      refine validHistory_bind_step hstep_v ?_
      exact ih _ _ (by rw [hst.1]; omega) hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1
        (hst.2.2.2.2.2.trans hfru)
  exact validHistory_bind_step (haux_m a.n (0, 0) s3 (by omega) (Nat.zero_le _) (Nat.zero_le _)
    hs3_b hs3_c hfr3) (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
