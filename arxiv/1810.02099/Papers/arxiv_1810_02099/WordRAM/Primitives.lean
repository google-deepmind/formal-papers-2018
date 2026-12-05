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

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Core Word-RAM Memory Primitives

Reusable `Memory.Prog` building blocks with `Realizes .exact`, `ValidHistory`, `memoryCost`,
`PreservesAt`, and functional specifications used across the linear-time Word-RAM formalizations
of Theorems 1, 2, and 3 in `arXiv:1810.02099`:

* Generic width-0 combinators `whileSafe_of_measure_pure`, `boundedWhile_stops_of_measure`,
  `memoryCost_boundedWhile_le_potential`, `preservesAt_boundedWhile`,
  `frontier_boundedWhile_eq_of`, and `frontier_iterate_eq_of`.
* `fillRange`: fill `[base, base + len)` with a constant word in `len` memory ops.
* `copyRange`: copy `[src, src + len)` into `[dst, dst + len)` in `2 * len` memory ops.
* `natLogProg`: compute `Nat.log 2 n` in `O(log n)` memory ops (zero local work).
* `countingSortOffsetProg`: stable counting sort of `n` indices `inBase[0..n)` by offset-indexed
  keys `if idx + off < keyLen then keyBase[idx + off] else 0` (`< K`) in `O(n + K)` memory ops.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Generic `boundedWhile` and `iterate` combinators -/

/-- Width-0 `whileSafe` from a semantic invariant and strictly decreasing rank (no `ValidHistory`
premise needed, ideal for zero-work `realize` goals). -/
theorem whileSafe_of_measure_pure {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → (δ × σ) → Memory.State → Prop) (w : ℕ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      safe w (d, a) s ∧
        I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        rank ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) < rank a s)
    {fuel : ℕ} {a : σ} {s : Memory.State} (hi : I a s) (hr : rank a s ≤ fuel) :
    whileSafe guard body safe w d fuel a s := by
  induction fuel generalizing a s with
  | zero => exact hzero a s hi (by omega)
  | succ fuel ih =>
    unfold whileSafe
    by_cases hg : guard d a
    · rw [ite_eq_left hg]
      obtain ⟨hs, hi', hr'⟩ := hstep a s hi hg
      exact ⟨hs, ih hi' (by omega)⟩
    · rw [ite_eq_right hg]
      trivial

/-- Width-0 termination of `boundedWhile`: an invariant and strictly decreasing rank bounded by
`fuel` guarantee that the guard is false on exit without requiring `ValidHistory`. -/
theorem boundedWhile_stops_of_measure {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        rank ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) < rank a s)
    {fuel : ℕ} {a : σ} {s : Memory.State} (hi : I a s) (hr : rank a s ≤ fuel) :
    ¬guard d ((Memory.spec 0).clientResult s (boundedWhile guard body d fuel a)) := by
  induction fuel generalizing a s with
  | zero =>
    rw [boundedWhile, clientResult_pure]
    exact hzero a s hi (by omega)
  | succ fuel ih =>
    unfold boundedWhile
    by_cases hg : guard d a
    · rw [ite_eq_left hg, clientResult_bind]
      obtain ⟨hi', hr'⟩ := hstep a s hi hg
      exact ih hi' (by omega)
    · rw [ite_eq_right hg, clientResult_pure]
      exact hg

/-- Potential bound on `memoryCost` of `boundedWhile` without requiring `ValidHistory`. -/
theorem memoryCost_boundedWhile_le_potential {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (Φ : σ → Memory.State → ℕ)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        memoryCost (body (d, a)) s +
          Φ ((Memory.spec 0).clientResult s (body (d, a)))
            ((Memory.spec 0).clientState s (body (d, a))) ≤ Φ a s)
    (fuel : ℕ) (a : σ) (s : Memory.State) (hi : I a s) :
    memoryCost (boundedWhile guard body d fuel a) s ≤ Φ a s := by
  induction fuel generalizing a s with
  | zero => simp [boundedWhile]
  | succ fuel ih =>
    unfold boundedWhile
    by_cases hg : guard d a
    · rw [ite_eq_left hg, memoryCost_bind']
      obtain ⟨hi', hpot⟩ := hstep a s hi hg
      have h2 := ih _ _ hi'
      omega
    · simp [hg]

/-- Frame preservation for `boundedWhile`. -/
theorem preservesAt_boundedWhile {a : ℕ} {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d st, Decidable (guard d st)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hstep : ∀ st, guard d st → PreservesAt a (body (d, st)))
    (fuel : ℕ) (st₀ : σ) :
    PreservesAt a (boundedWhile guard body d fuel st₀) := fun s =>
  boundedWhile_invariant_of guard body d (fun _ t => t.mem a = s.mem a)
    (fun st t ht hg => (hstep st hg t).trans ht) fuel st₀ s rfl

/-- Frontier preservation for `boundedWhile`. -/
theorem frontier_boundedWhile_eq_of {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d st, Decidable (guard d st)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hstep : ∀ st t, guard d st →
      ((Memory.spec 0).clientState t (body (d, st))).frontier = t.frontier)
    (fuel : ℕ) (st₀ : σ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (boundedWhile guard body d fuel st₀)).frontier = s.frontier :=
  boundedWhile_invariant_of guard body d (fun _ t => t.frontier = s.frontier)
    (fun st t ht hg => (hstep st t hg).trans ht) fuel st₀ s rfl

/-- Frontier preservation for `iterate`. -/
theorem frontier_iterate_eq_of {δ σ : Type}
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hstep : ∀ st t, ((Memory.spec 0).clientState t (body (d, st))).frontier = t.frontier)
    (n : ℕ) (st₀ : σ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (iterate body d n st₀)).frontier = s.frontier :=
  iterate_invariant_of body d (fun _ _ t => t.frontier = s.frontier)
    (fun _ st t ht => (hstep st t).trans ht) rfl

/-! ## `fillRange`: constant-fill a contiguous block -/

private def fillStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1.1 + d.2) d.1.2
  pure (d.2 + 1)

/-- Write `val` to the `len` addresses `[base, base + len)` (`d = ((base, val), len)`). -/
def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact Word-RAM realization of `fillRange` with zero local work. -/
theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1.1 + d.2)) (fun _ _ => 0) := by
  unfold fillRange
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, hfit⟩
  dsimp only [fillStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- `fillRange` preserves all memory cells outside `[base, base + len)`. -/
theorem preservesAt_fillRange {a base val len : ℕ}
    (hout : a < base ∨ base + len ≤ a) : PreservesAt a (fillRange ((base, val), len)) := fun s => by
  unfold fillRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillStep (base, val) len 0)).mem a = s.mem a
  refine (iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ => ?_) ⟨Nat.zero_add _, rfl⟩).2
  unfold fillStep
  simp only [client_simps]
  exact ⟨by omega, (Function.update_of_ne (by omega) _ t.mem).trans hmem⟩

/-- `fillRange` leaves the allocation frontier unchanged. -/
theorem frontier_fillRange (base val len : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fillRange ((base, val), len))).frontier = s.frontier := by
  unfold fillRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillStep (base, val) len 0)).frontier = s.frontier
  exact frontier_iterate_eq_of fillStep (base, val)
    (fun _ _ => by unfold fillStep; rw [clientState_bind, clientState_write, clientState_pure])
    len 0 s

/-- Functional specification of `fillRange`: writes `val` on `[base, base + len)` and preserves
all other addresses. -/
theorem fillRange_spec (base val len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    (∀ i < len, s'.mem (base + i) = val) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  refine ⟨fun i hi => ?_, fun a ha => preservesAt_fillRange ha s⟩
  unfold fillRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillStep (base, val) len 0)).mem (base + i) = val
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ ∀ j < idx, t.mem (base + j) = val)
    (fun rem idx t ⟨hsum, hprev⟩ => by
      unfold fillStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun j hj => ?_⟩
      rcases eq_or_ne j idx with rfl | hne
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact hprev j (by omega))
    (n := len) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact hinv.2 i (by omega)

/-- `fillRange` costs at most `len` memory operations. -/
theorem memoryCost_fillRange_le (base val len : ℕ) (s : Memory.State) :
    memoryCost (fillRange ((base, val), len)) s ≤ len := by
  unfold fillRange
  exact (memoryCost_bind_le (memoryCost_iterate_le_of fillStep 1 (base, val)
    (fun _ _ => le_rfl) len 0 s) fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- Admissibility of `fillRange`. -/
theorem validHistory_fillRange {w base val len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hend : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((base, val), len))) := by
  unfold fillRange
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := fun t => Memory.WellFormed w t ∧ base + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hend⟩)
    (validHistory_pure _ _ _)
  · unfold fillStep
    exact validHistory_write_bind (by have := ht.2; dsimp only; omega) hval
      (validHistory_pure _ _ _)
  · unfold fillStep; simp only [client_simps]

/-! ## `copyRange`: copy a contiguous block -/

private def copyStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (d.1.1 + d.2)
  Memory.write (d.1.2 + d.2) v
  pure (d.2 + 1)

/-- Copy `len` words from `[src, src + len)` to `[dst, dst + len)` (`d = ((src, dst), len)`). -/
def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizes :
    Realizes .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Exact Word-RAM realization of `copyRange` with zero local work. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2)) (fun _ _ => 0) := by
  unfold copyRange
  realize [copyStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, h1, h2⟩
  dsimp only [copyStep]
  simp only [client_simps]
  exact ⟨⟨h1.of_le (by omega), h2.of_le (by omega), h1.of_le (by omega)⟩, by omega, h1, h2⟩

/-- `copyRange` preserves all memory cells outside `[dst, dst + len)`. -/
theorem preservesAt_copyRange {a src dst len : ℕ}
    (hout : a < dst ∨ dst + len ≤ a) : PreservesAt a (copyRange ((src, dst), len)) := fun s => by
  unfold copyRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate copyStep (src, dst) len 0)).mem a = s.mem a
  refine (iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ => ?_) ⟨Nat.zero_add _, rfl⟩).2
  unfold copyStep
  simp only [client_simps]
  exact ⟨by omega, (Function.update_of_ne (by omega) _ t.mem).trans hmem⟩

/-- `copyRange` leaves the allocation frontier unchanged. -/
theorem frontier_copyRange (src dst len : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (copyRange ((src, dst), len))).frontier = s.frontier := by
  unfold copyRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate copyStep (src, dst) len 0)).frontier = s.frontier
  exact frontier_iterate_eq_of copyStep (src, dst)
    (fun _ _ => by
      unfold copyStep
      rw [clientState_bind_read, clientState_bind, clientState_write, clientState_pure])
    len 0 s

/-- Functional specification of `copyRange` on non-overlapping blocks (`dst + len ≤ src` or
`src + len ≤ dst`): copies `[src, src + len)` verbatim into `[dst, dst + len)`. -/
theorem copyRange_spec {src dst len : ℕ} (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (copyRange ((src, dst), len))
    (∀ i < len, s'.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, (a < dst ∨ dst + len ≤ a) → s'.mem a = s.mem a) := by
  refine ⟨fun i hi => ?_, fun a ha => preservesAt_copyRange ha s⟩
  unfold copyRange
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate copyStep (src, dst) len 0)).mem (dst + i) =
    s.mem (src + i)
  have hinv := iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t => idx + rem = len ∧
      (∀ j < len, t.mem (src + j) = s.mem (src + j)) ∧
      (∀ j < idx, t.mem (dst + j) = s.mem (src + j)))
    (fun rem idx t ⟨hsum, hsrc, hdst⟩ => by
      unfold copyStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, fun j hj => ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hsrc j hj
      · rcases eq_or_ne j idx with rfl | hne
        · rw [Function.update_self, hsrc j (by omega)]
        · rw [Function.update_of_ne (by omega)]
          exact hdst j (by omega))
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact hinv.2.2 i (by omega)

/-- `copyRange` costs at most `2 * len` memory operations. -/
theorem memoryCost_copyRange_le (src dst len : ℕ) (s : Memory.State) :
    memoryCost (copyRange ((src, dst), len)) s ≤ 2 * len := by
  unfold copyRange
  exact (memoryCost_bind_le (memoryCost_iterate_le_of copyStep 2 (src, dst)
    (fun _ _ => by
      unfold copyStep
      exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp)
    len 0 s) fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- Admissibility of `copyRange`. -/
theorem validHistory_copyRange {w src dst len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : src + len ≤ s.frontier) (hdst : dst + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRange ((src, dst), len))) := by
  unfold copyRange
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ src + len ≤ t.frontier ∧ dst + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hsrc, hdst⟩)
    (validHistory_pure _ _ _)
  · unfold copyStep
    refine validHistory_read_bind (by have := ht.2.1; dsimp only; omega) ?_
    exact validHistory_write_bind (by have := ht.2.2; dsimp only; omega)
      (ht.1.mem_fits _) (validHistory_pure _ _ _)
  · unfold copyStep; simp only [client_simps]

/-! ## `natLogProg`: compute `Nat.log 2 n` in `O(log n)` memory ops -/

private def natLogStep (d : ℕ × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let _ ← Memory.read 0
  if 2 * d.2.2.1 ≤ d.1 then pure (d.2.1 + 1, 2 * d.2.2.1, 1)
  else pure (d.2.1, d.2.2.1, 0)

/-- Compute `Nat.log 2 n` using a query-paid `boundedWhile` loop (returns `0` for `n ≤ 1`). -/
def natLogProg (n : ℕ) : Memory.Prog ℕ := do
  let r ← boundedWhile (fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0) natLogStep n (n + 1) (0, 1, 1)
  pure r.1

private theorem natLogStep_realizes :
    Realizes .exact natLogStep (WordEncoding.encode (α := ℕ × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ => Fits w (2 * d.2.2.1 + 2) ∧ Fits w (d.2.1 + 1)) (fun _ _ => 0) := by
  unfold natLogStep
  realize
  all_goals first | exact h.1.of_le (by omega) | exact h.2.of_le (by omega)

private theorem natLogStep_result (n : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (natLogStep (n, st)) =
      if 2 * st.2.1 ≤ n then (st.1 + 1, 2 * st.2.1, 1) else (st.1, st.2.1, 0) := by
  unfold natLogStep
  rw [clientResult_bind_read]
  split_ifs <;> rfl

private theorem natLogStep_state (n : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) :
    (Memory.spec 0).clientState t (natLogStep (n, st)) = t := by
  unfold natLogStep
  rw [clientState_bind_read]
  split_ifs <;> rfl

/-- Exact Word-RAM realization of `natLogProg` with zero local work. -/
theorem natLogProg_realizes :
    Realizes .exact natLogProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w n _ => Fits w (2 * n + 4)) (fun _ _ => 0) := by
  unfold natLogProg
  realize [natLogStep_realizes]
  · exact h.of_le (by omega)
  · intro _
    refine whileSafe_of_measure_pure
      (guard := fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0)
      (body := natLogStep) _ w d
      (I := fun (st : ℕ × ℕ × ℕ) _ => st.2.1 = 2 ^ st.1 ∧ (st.1 = 0 ∨ st.2.1 ≤ d))
      (rank := fun (st : ℕ × ℕ × ℕ) _ => if st.2.2 = 0 then 0 else d + 1 - st.1)
      ?_ ?_ (fuel := d + 1) (a := (0, 1, 1)) ⟨rfl, Or.inl rfl⟩ (by simp)
    · intro st _ ⟨hp, hle⟩ hrank
      have hst1 : st.1 ≤ d := by
        rcases hle with h0 | hle
        · omega
        · exact le_trans (le_of_lt (Nat.lt_two_pow_self (n := st.1))) (hp ▸ hle)
      split_ifs at hrank with h0
      · exact not_not.mpr h0
      · omega
    · intro st t ⟨hp, hle⟩ hg
      have hst1 : st.1 ≤ d := by
        rcases hle with h0 | hle
        · omega
        · exact le_trans (le_of_lt (Nat.lt_two_pow_self (n := st.1))) (hp ▸ hle)
      have hp_le : st.2.1 ≤ d + 1 := by
        rcases hle with h0 | hle
        · rw [hp, h0]; simp
        · omega
      rw [natLogStep_result]
      dsimp only
      refine ⟨⟨h.of_le (by omega), h.of_le (by omega)⟩, ?_⟩
      by_cases h2 : 2 * st.2.1 ≤ d
      · simp only [h2, ↓reduceIte, one_ne_zero, hg]
        exact ⟨⟨by rw [Nat.pow_succ, Nat.mul_comm, hp], Or.inr trivial⟩, by omega⟩
      · simp only [h2, ↓reduceIte, hg]
        exact ⟨⟨hp, hle⟩, by omega⟩

/-- `natLogProg n` is read-only and leaves memory state unchanged. -/
theorem clientState_natLogProg (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (natLogProg n) = s := by
  unfold natLogProg
  rw [clientState_bind, clientState_pure]
  exact clientState_boundedWhile_eq_of _ _ _ (fun a t _ => natLogStep_state n a t) _ _ _

/-- Functional specification of `natLogProg`: returns `Nat.log 2 n`. -/
theorem natLogProg_spec (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (natLogProg n) = Nat.log 2 n := by
  unfold natLogProg
  rw [clientResult_bind, clientResult_pure]
  set r := (Memory.spec 0).clientResult s
    (boundedWhile (fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0) natLogStep n (n + 1) (0, 1, 1))
  have hinv : r.2.1 = 2 ^ r.1 ∧ (r.1 = 0 ∨ r.2.1 ≤ n) ∧ (r.2.2 = 0 → n < 2 * r.2.1) :=
    boundedWhile_invariant_of
      (guard := fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0) (body := natLogStep) (d := n)
      (I := fun st _ =>
        st.2.1 = 2 ^ st.1 ∧ (st.1 = 0 ∨ st.2.1 ≤ n) ∧ (st.2.2 = 0 → n < 2 * st.2.1))
      (fun st t ⟨hp, hle, _⟩ _ => by
        rw [natLogStep_result]
        by_cases h2 : 2 * st.2.1 ≤ n
        · simp only [h2, ↓reduceIte]
          exact ⟨by rw [Nat.pow_succ, Nat.mul_comm, hp], Or.inr trivial, fun h => by omega⟩
        · simp only [h2, ↓reduceIte]
          exact ⟨hp, hle, fun _ => by omega⟩)
      (n + 1) (0, 1, 1) s ⟨rfl, Or.inl rfl, fun h => by dsimp only at h; omega⟩
  have hstop : ¬ (r.2.2 ≠ 0) :=
    boundedWhile_stops_of_measure
      (guard := fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0) (body := natLogStep) (d := n)
      (I := fun st _ => st.2.1 = 2 ^ st.1 ∧ (st.1 = 0 ∨ st.2.1 ≤ n))
      (rank := fun st _ => if st.2.2 = 0 then 0 else n + 1 - st.1)
      (fun st _ ⟨hp, hle⟩ hr => by
        have hst1 : st.1 ≤ n := by
          rcases hle with h0 | hle
          · omega
          · exact le_trans (le_of_lt (Nat.lt_two_pow_self (n := st.1))) (hp ▸ hle)
        split_ifs at hr with h0
        · exact not_not.mpr h0
        · omega)
      (fun st t ⟨hp, hle⟩ hg => by
        have hst1 : st.1 ≤ n := by
          rcases hle with h0 | hle
          · omega
          · exact le_trans (le_of_lt (Nat.lt_two_pow_self (n := st.1))) (hp ▸ hle)
        rw [natLogStep_result]
        by_cases h2 : 2 * st.2.1 ≤ n
        · simp only [h2, ↓reduceIte, one_ne_zero, hg]
          exact ⟨⟨by rw [Nat.pow_succ, Nat.mul_comm, hp], Or.inr trivial⟩, by omega⟩
        · simp only [h2, ↓reduceIte, hg]
          exact ⟨⟨hp, hle⟩, by omega⟩)
      (fuel := n + 1) (a := (0, 1, 1)) (s := s) ⟨rfl, Or.inl rfl⟩ (by simp)
  have hflag0 : r.2.2 = 0 := not_not.mp hstop
  have hlt : n < 2 ^ (r.1 + 1) := by
    have := hinv.2.2 hflag0
    rw [Nat.pow_succ, Nat.mul_comm, ← hinv.1]
    exact this
  rcases hinv.2.1 with h0 | hle
  · rw [h0] at hlt ⊢
    exact (Nat.log_eq_zero_iff.mpr (Or.inl (by omega))).symm
  · rw [hinv.1] at hle
    have hpos : 0 < 2 ^ r.1 := Nat.two_pow_pos r.1
    exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hle, hlt⟩).symm

/-- `natLogProg n` costs at most `Nat.log 2 n + 1` memory operations. -/
theorem memoryCost_natLogProg_le (n : ℕ) (s : Memory.State) :
    memoryCost (natLogProg n) s ≤ Nat.log 2 n + 1 := by
  unfold natLogProg
  refine (memoryCost_bind_le (k₁ := Nat.log 2 n + 1) ?_ fun _ _ => (memoryCost_pure _ _).le).trans
    (by omega)
  refine (memoryCost_boundedWhile_le_potential
    (guard := fun (_ : ℕ) (st : ℕ × ℕ × ℕ) => st.2.2 ≠ 0) (body := natLogStep) (d := n)
    (I := fun st _ => st.2.1 = 2 ^ st.1 ∧ (st.1 = 0 ∨ st.2.1 ≤ n))
    (Φ := fun st _ => if st.2.2 = 0 then 0 else Nat.log 2 n + 1 - st.1)
    (fun st t ⟨hp, hle⟩ hg => by
      have hcost : memoryCost (natLogStep (n, st)) t ≤ 1 := by
        unfold natLogStep
        exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (by simp) (by simp)
      have hst_log : st.1 ≤ Nat.log 2 n := by
        rcases hle with h0 | hle
        · omega
        · exact Nat.le_log_of_pow_le (by decide) (hp ▸ hle)
      rw [natLogStep_result]
      by_cases h2 : 2 * st.2.1 ≤ n
      · simp only [h2, ↓reduceIte, one_ne_zero, hg]
        have hlog : st.1 + 1 ≤ Nat.log 2 n := by
          apply Nat.le_log_of_pow_le (by decide)
          rw [Nat.pow_succ, Nat.mul_comm, ← hp]
          exact h2
        exact ⟨⟨by rw [Nat.pow_succ, Nat.mul_comm, hp], Or.inr trivial⟩, by omega⟩
      · simp only [h2, ↓reduceIte, hg]
        exact ⟨⟨hp, hle⟩, by omega⟩)
    (n + 1) (0, 1, 1) s ⟨rfl, Or.inl rfl⟩).trans (by simp)

/-- Admissibility of `natLogProg`. -/
theorem validHistory_natLogProg {w n : ℕ} {s : Memory.State} (hfr : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (natLogProg n)) := by
  unfold natLogProg
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  exact validHistory_boundedWhile_inv (Inv := fun t => 0 < t.frontier) _ _ _
    (fun _ _ ht _ => by
      unfold natLogStep
      exact validHistory_read_bind ht (validHistory_ite
        (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)))
    (n + 1) (0, 1, 1) hfr

/-! ## `countingSortOffsetProg`: stable counting sort by offset-indexed keys -/

/-- Arguments for `countingSortOffsetProg`: sort `n` indices at `inBase[0..n)` by
`key idx = if idx + off < keyLen then mem[keyBase + idx + off] else 0` (strictly `< K`) into
`outBase[0..n)` using bucket workspace `cntBase[0..K)`. -/
structure CSortArgs where
  /-- Number of entries to sort. -/
  n : ℕ
  /-- Exclusive upper bound on keys (`0 ≤ key < K`). -/
  K : ℕ
  /-- Base address of the key array. -/
  keyBase : ℕ
  /-- Length of the key array (indices `idx + off ≥ keyLen` map to key `0`). -/
  keyLen : ℕ
  /-- Offset added to each index before looking up in `keyBase`. -/
  off : ℕ
  /-- Base address of input index array of length `n`. -/
  inBase : ℕ
  /-- Base address of counting bucket workspace of length `K`. -/
  cntBase : ℕ
  /-- Base address of output index array of length `n`. -/
  outBase : ℕ

/-- Tuple encoding of `CSortArgs` for `WordEncoding`. -/
@[expose] def CSortArgs.equiv : CSortArgs ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.n, a.K, a.keyBase, a.keyLen, a.off, a.inBase, a.cntBase, a.outBase)
  invFun := fun (n, K, keyBase, keyLen, off, inBase, cntBase, outBase) =>
    ⟨n, K, keyBase, keyLen, off, inBase, cntBase, outBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CSortArgs := .ofEquiv CSortArgs.equiv

/-- Pure key function evaluated by `countingSortOffsetProg` on entry `i < a.n`. -/
@[expose] def csortKey (a : CSortArgs) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let idx := mem (a.inBase + i)
  if idx + a.off < a.keyLen then mem (a.keyBase + (idx + a.off)) else 0

/-- In-bounds evaluation of `csortKey`. -/
theorem csortKey_of_lt {a : CSortArgs} {mem : ℕ → ℕ} {i : ℕ}
    (h : mem (a.inBase + i) + a.off < a.keyLen) :
    csortKey a mem i = mem (a.keyBase + (mem (a.inBase + i) + a.off)) :=
  ite_eq_left h

/-- Out-of-bounds evaluation of `csortKey` yields the `0` sentinel. -/
theorem csortKey_of_ge {a : CSortArgs} {mem : ℕ → ℕ} {i : ℕ}
    (h : a.keyLen ≤ mem (a.inBase + i) + a.off) :
    csortKey a mem i = 0 :=
  ite_eq_right (not_lt.mpr h)

/-- Upper bound on `csortKey` whenever every in-bounds key entry is `< K` (with `0 < K`). -/
theorem csortKey_lt_of_bound {a : CSortArgs} {mem : ℕ → ℕ} {i K : ℕ}
    (hK : 0 < K) (hbound : ∀ p < a.keyLen, mem (a.keyBase + p) < K) :
    csortKey a mem i < K := by
  by_cases h : mem (a.inBase + i) + a.off < a.keyLen
  · rw [csortKey_of_lt h]; exact hbound _ h
  · rw [csortKey_of_ge (not_lt.mp h)]; exact hK

private def csortCountStep (d : CSortArgs × ℕ) : Memory.Prog ℕ := do
  let a := d.1
  let i := d.2
  let idx ← Memory.read (a.inBase + i)
  let pos := idx + a.off
  let k ← if pos < a.keyLen then Memory.read (a.keyBase + pos) else pure 0
  let c ← Memory.read (a.cntBase + k)
  Memory.write (a.cntBase + k) (c + 1)
  pure (i + 1)

private def csortPrefixStep (d : CSortArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := d.1
  let b := d.2.1
  let acc := d.2.2
  let c ← Memory.read (a.cntBase + b)
  Memory.write (a.cntBase + b) acc
  pure (b + 1, acc + c)

private def csortScatterStep (d : CSortArgs × ℕ) : Memory.Prog ℕ := do
  let a := d.1
  let i := d.2
  let idx ← Memory.read (a.inBase + i)
  let pos := idx + a.off
  let k ← if pos < a.keyLen then Memory.read (a.keyBase + pos) else pure 0
  let p ← Memory.read (a.cntBase + k)
  Memory.write (a.outBase + p) idx
  Memory.write (a.cntBase + k) (p + 1)
  pure (i + 1)

/-- Stable counting sort of `a.n` entries at `a.inBase[0..a.n)` by offset-indexed keys `< a.K`
into `a.outBase[0..a.n)` using bucket workspace `a.cntBase[0..a.K)`. -/
def countingSortOffsetProg (a : CSortArgs) : Memory.Prog Unit := do
  fillRange ((a.cntBase, 0), a.K)
  let _ ← iterate csortCountStep a a.n 0
  let _ ← iterate csortPrefixStep a a.K (0, 0)
  let _ ← iterate csortScatterStep a a.n 0
  pure ()

/-- Disjointness and key-range preconditions for `countingSortOffsetProg`. -/
structure CSortValid (a : CSortArgs) (mem : ℕ → ℕ) : Prop where
  /-- Key array and bucket array do not overlap. -/
  key_cnt_disj : a.keyBase + a.keyLen ≤ a.cntBase ∨ a.cntBase + a.K ≤ a.keyBase
  /-- Key array and output array do not overlap. -/
  key_out_disj : a.keyBase + a.keyLen ≤ a.outBase ∨ a.outBase + a.n ≤ a.keyBase
  /-- Input array and bucket array do not overlap. -/
  in_cnt_disj : a.inBase + a.n ≤ a.cntBase ∨ a.cntBase + a.K ≤ a.inBase
  /-- Input array and output array do not overlap. -/
  in_out_disj : a.inBase + a.n ≤ a.outBase ∨ a.outBase + a.n ≤ a.inBase
  /-- Bucket array and output array do not overlap. -/
  cnt_out_disj : a.cntBase + a.K ≤ a.outBase ∨ a.outBase + a.n ≤ a.cntBase
  /-- Every input index produces a key strictly below `a.K`. -/
  key_lt : ∀ i < a.n, csortKey a mem i < a.K

private theorem csortCountStep_realizes :
    Realizes .exact csortCountStep (WordEncoding.encode (α := CSortArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let a := d.1; let i := d.2
        Fits w (a.inBase + i) ∧ Fits w (s.mem (a.inBase + i) + a.off) ∧
        Fits w (a.keyBase + (s.mem (a.inBase + i) + a.off)) ∧
        Fits w (a.cntBase + csortKey a s.mem i) ∧
        Fits w (s.mem (a.cntBase + csortKey a s.mem i) + 1) ∧
        Fits w (i + 1)) (fun _ _ => 0) := by
  unfold csortCountStep
  realize
  all_goals
    dsimp only [csortKey] at h
    try simp only [hc, ↓reduceIte, Nat.add_zero] at h
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2

private theorem csortPrefixStep_realizes :
    Realizes .exact csortPrefixStep (WordEncoding.encode (α := CSortArgs × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        Fits w (d.1.cntBase + d.2.1) ∧ Fits w (d.2.1 + 1) ∧
        Fits w (d.2.2 + s.mem (d.1.cntBase + d.2.1))) (fun _ _ => 0) := by
  unfold csortPrefixStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem csortScatterStep_realizes :
    Realizes .exact csortScatterStep (WordEncoding.encode (α := CSortArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let a := d.1; let i := d.2
        Fits w (a.inBase + i) ∧ Fits w (s.mem (a.inBase + i) + a.off) ∧
        Fits w (a.keyBase + (s.mem (a.inBase + i) + a.off)) ∧
        Fits w (a.cntBase + csortKey a s.mem i) ∧
        Fits w (a.outBase + s.mem (a.cntBase + csortKey a s.mem i)) ∧
        Fits w (s.mem (a.cntBase + csortKey a s.mem i) + 1) ∧
        Fits w (i + 1)) (fun _ _ => 0) := by
  unfold csortScatterStep
  realize
  all_goals
    dsimp only [csortKey] at h
    try simp only [hc, ↓reduceIte, Nat.add_zero] at h
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2

private theorem csortCountStep_eq (a : CSortArgs) (idx : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (csortCountStep (a, idx)) = idx + 1 ∧
    (Memory.spec 0).clientState t (csortCountStep (a, idx)) =
      ⟨Function.update t.mem (a.cntBase + csortKey a t.mem idx)
        (t.mem (a.cntBase + csortKey a t.mem idx) + 1), t.frontier⟩ := by
  unfold csortCountStep csortKey
  constructor
  · rw [clientResult_bind_read]; dsimp only; split_ifs <;> simp [client_simps]
  · rw [clientState_bind_read]; dsimp only
    split_ifs <;>
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]

private theorem csortScatterStep_eq (a : CSortArgs) (idx : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (csortScatterStep (a, idx)) = idx + 1 ∧
    (Memory.spec 0).clientState t (csortScatterStep (a, idx)) =
      ⟨Function.update
        (Function.update t.mem (a.outBase + t.mem (a.cntBase + csortKey a t.mem idx))
          (t.mem (a.inBase + idx)))
        (a.cntBase + csortKey a t.mem idx)
        (t.mem (a.cntBase + csortKey a t.mem idx) + 1), t.frontier⟩ := by
  unfold csortScatterStep csortKey
  constructor
  · rw [clientResult_bind_read]; dsimp only; split_ifs <;> simp [client_simps]
  · rw [clientState_bind_read]; dsimp only
    split_ifs <;>
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]

private theorem csort_count_spec {a : CSortArgs} {s0 s1 : Memory.State}
    (hv : CSortValid a s0.mem)
    (hmem_in : ∀ i < a.n, s1.mem (a.inBase + i) = s0.mem (a.inBase + i))
    (hmem_key : ∀ j < a.keyLen, s1.mem (a.keyBase + j) = s0.mem (a.keyBase + j))
    (hcnt0 : ∀ b < a.K, s1.mem (a.cntBase + b) = 0) :
    let s2 := (Memory.spec 0).clientState s1 (iterate csortCountStep a a.n 0)
    (∀ b < a.K, s2.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i = b) a.n) ∧
    (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) → s2.mem addr = s1.mem addr) ∧
    s2.frontier = s1.frontier := by
  have hinv := iterate_invariant_of csortCountStep a
    (fun rem (idx : ℕ) t => idx + rem = a.n ∧
      (∀ b < a.K, t.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i = b) idx) ∧
      (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) → t.mem addr = s1.mem addr) ∧
      t.frontier = s1.frontier)
    (fun rem idx t ⟨hsum, hcnt, hpres, hfr⟩ => by
      have hin_t : t.mem (a.inBase + idx) = s0.mem (a.inBase + idx) :=
        (hpres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hmem_in idx (by omega))
      have hkey_t : ∀ j < a.keyLen, t.mem (a.keyBase + j) = s0.mem (a.keyBase + j) := fun j hj =>
        (hpres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hmem_key j hj)
      have hk_eq : csortKey a t.mem idx = csortKey a s0.mem idx := by
        unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
        · exact hkey_t _ hlt
        · rfl
      have hk_lt : csortKey a s0.mem idx < a.K := hv.key_lt idx (by omega)
      rw [(csortCountStep_eq a idx t).1, (csortCountStep_eq a idx t).2, hk_eq]
      dsimp only
      refine ⟨by omega, fun b hb => ?_, fun addr haddr => ?_, hfr⟩
      · rw [Nat.count_succ]
        by_cases hbe : csortKey a s0.mem idx = b
        · subst hbe; simp [Function.update_self, hcnt _ hb]
        · rw [Function.update_of_ne (by omega), hcnt b hb]; simp [hbe]
      · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := a.n) (a := 0) (s := s1) ⟨Nat.zero_add _, fun b hb => by simp [hcnt0 b hb],
      fun _ _ => rfl, rfl⟩
  have hres : (Memory.spec 0).clientResult s1 (iterate csortCountStep a a.n 0) = a.n := by
    have := hinv.1; omega
  rw [hres] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

private theorem csort_prefix_spec {a : CSortArgs} {s0 s2 : Memory.State}
    (hcnt2 : ∀ b < a.K, s2.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i = b) a.n) :
    let s3 := (Memory.spec 0).clientState s2 (iterate csortPrefixStep a a.K (0, 0))
    (∀ b < a.K, s3.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i < b) a.n) ∧
    (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) → s3.mem addr = s2.mem addr) ∧
    s3.frontier = s2.frontier := by
  have hinv := iterate_invariant_of csortPrefixStep a
    (fun rem (st : ℕ × ℕ) t => st.1 + rem = a.K ∧
      st.2 = Nat.count (fun i => csortKey a s0.mem i < st.1) a.n ∧
      (∀ b < st.1, t.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i < b) a.n) ∧
      (∀ b, st.1 ≤ b → b < a.K → t.mem (a.cntBase + b) = s2.mem (a.cntBase + b)) ∧
      (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) → t.mem addr = s2.mem addr) ∧
      t.frontier = s2.frontier)
    (fun rem st t ⟨hsum, hacc, hdone, hrem, hpres, hfr⟩ => by
      have hcur : t.mem (a.cntBase + st.1) = Nat.count (fun i => csortKey a s0.mem i = st.1) a.n :=
        (hrem st.1 le_rfl (by omega)).trans (hcnt2 st.1 (by omega))
      unfold csortPrefixStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, ?_, fun b hb => ?_, fun b hb1 hb2 => ?_, fun addr haddr => ?_, hfr⟩
      · rw [hacc, hcur, ← count_lt_succ]
      · rcases eq_or_ne b st.1 with rfl | hne
        · rw [Function.update_self, hacc]
        · rw [Function.update_of_ne (by omega)]; exact hdone b (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hrem b (by omega) hb2
      · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := a.K) (a := (0, 0)) (s := s2)
    ⟨Nat.zero_add _, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  exact ⟨fun b hb => hinv.2.2.1 b (by omega), hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩

private theorem csort_scatter_spec {a : CSortArgs} {s0 s3 : Memory.State}
    (hv : CSortValid a s0.mem)
    (hmem_in : ∀ i < a.n, s3.mem (a.inBase + i) = s0.mem (a.inBase + i))
    (hmem_key : ∀ j < a.keyLen, s3.mem (a.keyBase + j) = s0.mem (a.keyBase + j))
    (hcnt3 : ∀ b < a.K, s3.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s0.mem i < b) a.n) :
    let s4 := (Memory.spec 0).clientState s3 (iterate csortScatterStep a a.n 0)
    (∀ i < a.n, s4.mem (a.outBase + position (csortKey a s0.mem) a.n i) = s0.mem (a.inBase + i)) ∧
    (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) →
      (addr < a.outBase ∨ a.outBase + a.n ≤ addr) → s4.mem addr = s3.mem addr) ∧
    s4.frontier = s3.frontier := by
  have hinv := iterate_invariant_of csortScatterStep a
    (fun rem (idx : ℕ) t => idx + rem = a.n ∧
      (∀ b < a.K, t.mem (a.cntBase + b) =
        Nat.count (fun i => csortKey a s0.mem i < b) a.n +
          Nat.count (fun i => csortKey a s0.mem i = b) idx) ∧
      (∀ i < idx, t.mem (a.outBase + position (csortKey a s0.mem) a.n i) =
        s0.mem (a.inBase + i)) ∧
      (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) →
        (addr < a.outBase ∨ a.outBase + a.n ≤ addr) → t.mem addr = s3.mem addr) ∧
      t.frontier = s3.frontier)
    (fun rem idx t ⟨hsum, hcnt, hout, hpres, hfr⟩ => by
      have hin_t : t.mem (a.inBase + idx) = s0.mem (a.inBase + idx) :=
        (hpres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
          (by rcases hv.in_out_disj with h | h <;> omega)).trans (hmem_in idx (by omega))
      have hkey_t : ∀ j < a.keyLen, t.mem (a.keyBase + j) = s0.mem (a.keyBase + j) := fun j hj =>
        (hpres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
          (by rcases hv.key_out_disj with h | h <;> omega)).trans (hmem_key j hj)
      have hk_eq : csortKey a t.mem idx = csortKey a s0.mem idx := by
        unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
        · exact hkey_t _ hlt
        · rfl
      have hk_lt : csortKey a s0.mem idx < a.K := hv.key_lt idx (by omega)
      have hp_eq : t.mem (a.cntBase + csortKey a s0.mem idx) =
          position (csortKey a s0.mem) a.n idx := hcnt _ hk_lt
      have hp_lt : position (csortKey a s0.mem) a.n idx < a.n := position_lt _ (by omega)
      rw [(csortScatterStep_eq a idx t).1, (csortScatterStep_eq a idx t).2, hk_eq, hin_t, hp_eq]
      dsimp only
      refine ⟨by omega, fun b hb => ?_, fun i hi => ?_, fun addr h1 h2 => ?_, hfr⟩
      · rw [Nat.count_succ]
        by_cases hbe : csortKey a s0.mem idx = b
        · subst hbe; rw [Function.update_self]; simp only [position, ↓reduceIte]; omega
        · rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by rcases hv.cnt_out_disj with h | h <;> omega), hcnt b hb]
          simp [hbe]
      · rw [Function.update_of_ne (by
          have := position_lt (csortKey a s0.mem) (n := a.n) (i := i) (by omega)
          rcases hv.cnt_out_disj with h | h <;> omega)]
        rcases eq_or_ne i idx with rfl | hne
        · rw [Function.update_self]
        · have hpos_ne :
              position (csortKey a s0.mem) a.n i ≠ position (csortKey a s0.mem) a.n idx :=
            fun heq => hne (congrArg Fin.val
              (position_injective (csortKey a s0.mem) a.n (a₁ := ⟨i, by omega⟩)
                (a₂ := ⟨idx, by omega⟩) heq))
          rw [Function.update_of_ne (by omega)]
          exact hout i (by omega)
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr h1 h2)
    (n := a.n) (a := 0) (s := s3)
    ⟨Nat.zero_add _, fun b hb => by simp [hcnt3 b hb],
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, rfl⟩
  exact ⟨fun i hi => hinv.2.2.1 i (by omega), hinv.2.2.2.1, hinv.2.2.2.2⟩

/-- Full functional specification of `countingSortOffsetProg`: writes the stably scattered array
into `[a.outBase, a.outBase + a.n)`, preserves all memory outside `cntBase` and `outBase`, and
leaves the allocation frontier unchanged. -/
theorem countingSortOffsetProg_spec {a : CSortArgs} {s : Memory.State} (hv : CSortValid a s.mem) :
    let s' := (Memory.spec 0).clientState s (countingSortOffsetProg a)
    (∀ i < a.n, s'.mem (a.outBase + position (csortKey a s.mem) a.n i) = s.mem (a.inBase + i)) ∧
    (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) →
      (addr < a.outBase ∨ a.outBase + a.n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier := by
  dsimp only
  unfold countingSortOffsetProg
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  set s1 := (Memory.spec 0).clientState s (fillRange ((a.cntBase, 0), a.K))
  have ⟨hs1_cnt, hs1_pres⟩ := fillRange_spec a.cntBase 0 a.K s
  have hs1_fr : s1.frontier = s.frontier := frontier_fillRange a.cntBase 0 a.K s
  have hs1_in : ∀ i < a.n, s1.mem (a.inBase + i) = s.mem (a.inBase + i) := fun i hi =>
    hs1_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
  have hs1_key : ∀ j < a.keyLen, s1.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
    hs1_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
  set s2 := (Memory.spec 0).clientState s1 (iterate csortCountStep a a.n 0)
  have ⟨hs2_cnt, hs2_pres, hs2_fr⟩ := csort_count_spec hv hs1_in hs1_key hs1_cnt
  set s3 := (Memory.spec 0).clientState s2 (iterate csortPrefixStep a a.K (0, 0))
  have ⟨hs3_cnt, hs3_pres, hs3_fr⟩ := csort_prefix_spec hs2_cnt
  have hs3_in : ∀ i < a.n, s3.mem (a.inBase + i) = s.mem (a.inBase + i) := fun i hi =>
    (hs3_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans
      ((hs2_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hs1_in i hi))
  have hs3_key : ∀ j < a.keyLen, s3.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
    (hs3_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans
      ((hs2_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hs1_key j hj))
  have ⟨hs4_out, hs4_pres, hs4_fr⟩ := csort_scatter_spec hv hs3_in hs3_key hs3_cnt
  refine ⟨hs4_out, fun addr h1 h2 => ?_, hs4_fr.trans (hs3_fr.trans (hs2_fr.trans hs1_fr))⟩
  exact (hs4_pres addr h1 h2).trans ((hs3_pres addr h1).trans ((hs2_pres addr h1).trans
    (hs1_pres addr h1)))

/-- `countingSortOffsetProg` costs at most `9 * a.n + 3 * a.K` memory operations. -/
theorem memoryCost_countingSortOffsetProg_le (a : CSortArgs) (s : Memory.State) :
    memoryCost (countingSortOffsetProg a) s ≤ 9 * a.n + 3 * a.K := by
  unfold countingSortOffsetProg
  have h1 := memoryCost_fillRange_le a.cntBase 0 a.K s
  have h2 : ∀ t, memoryCost (iterate csortCountStep a a.n 0) t ≤ 4 * a.n := fun t =>
    memoryCost_iterate_le_of csortCountStep 4 a (fun idx u => by
      unfold csortCountStep; dsimp only
      refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ ?_
      · exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le
      · refine (memoryCost_bind_le (memoryCost_pure _ _).le fun _ _ =>
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            (memoryCost_pure _ _).le).trans (by omega))
      a.n 0 t
  have h3 : ∀ t, memoryCost (iterate csortPrefixStep a a.K (0, 0)) t ≤ 2 * a.K := fun t =>
    memoryCost_iterate_le_of csortPrefixStep 2 a (fun _ _ => by
      unfold csortPrefixStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        (memoryCost_pure _ _).le)
      a.K (0, 0) t
  have h4 : ∀ t, memoryCost (iterate csortScatterStep a a.n 0) t ≤ 5 * a.n := fun t =>
    memoryCost_iterate_le_of csortScatterStep 5 a (fun _ _ => by
      unfold csortScatterStep; dsimp only
      refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ ?_
      · exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            (memoryCost_pure _ _).le
      · refine (memoryCost_bind_le (memoryCost_pure _ _).le fun _ _ =>
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans (by omega))
      a.n 0 t
  have htot := memoryCost_bind_le h1 fun _ t1 =>
    memoryCost_bind_le (h2 t1) fun _ t2 =>
    memoryCost_bind_le (h3 t2) fun _ t3 =>
    memoryCost_bind_le (h4 t3) fun _ t4 => (memoryCost_pure () t4).le
  omega

/-- Exact Word-RAM realization of `countingSortOffsetProg` with zero local work. -/
theorem countingSortOffsetProg_realizes :
    Realizes .exact countingSortOffsetProg (WordEncoding.encode (α := CSortArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        CSortValid a s.mem ∧
        Fits w (a.inBase + a.n) ∧ Fits w (a.outBase + a.n) ∧ Fits w (a.cntBase + a.K) ∧
        Fits w (a.keyBase + a.keyLen) ∧
        (∀ i < a.n, Fits w (s.mem (a.inBase + i) + a.off) ∧
          Fits w (a.keyBase + (s.mem (a.inBase + i) + a.off))))
      (fun _ _ => 0) := by
  unfold countingSortOffsetProg
  realize [fillRange_realizes, csortCountStep_realizes, csortPrefixStep_realizes,
    csortScatterStep_realizes]
  · exact h.2.2.2.1
  · obtain ⟨hv, hfin, _, hfcnt, _, hidx⟩ := h
    set s1 := (Memory.spec 0).clientState s (fillRange ((d.cntBase, 0), d.K))
    have ⟨hs1_cnt, hs1_pres⟩ := fillRange_spec d.cntBase 0 d.K s
    have hs1_in : ∀ i < d.n, s1.mem (d.inBase + i) = s.mem (d.inBase + i) := fun i hi =>
      hs1_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
    have hs1_key : ∀ j < d.keyLen, s1.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      hs1_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ b < d.K, t.mem (d.cntBase + b) = Nat.count (fun i => csortKey d s.mem i = b) idx) ∧
        (∀ addr, (addr < d.cntBase ∨ d.cntBase + d.K ≤ addr) → t.mem addr = s1.mem addr))
      ?_ ⟨Nat.zero_add _, fun b hb => by rw [hs1_cnt b hb]; rfl, fun _ _ => rfl⟩
    intro rem idx t ⟨hsum, hcnt, hpres⟩
    have hin_t : t.mem (d.inBase + idx) = s.mem (d.inBase + idx) :=
      (hpres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hs1_in idx (by omega))
    have hkey_t : ∀ j < d.keyLen, t.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      (hpres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hs1_key j hj)
    have hk_eq : csortKey d t.mem idx = csortKey d s.mem idx := by
      unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
      · exact hkey_t _ hlt
      · rfl
    have hk_lt : csortKey d s.mem idx < d.K := hv.key_lt idx (by omega)
    have hcnt_le : t.mem (d.cntBase + csortKey d t.mem idx) ≤ idx := by
      rw [hk_eq, hcnt _ hk_lt]; exact Nat.count_le _
    dsimp only
    rw [(csortCountStep_eq d idx t).1, (csortCountStep_eq d idx t).2]
    dsimp only
    refine ⟨⟨hfin.of_le (by omega), hin_t.symm ▸ (hidx idx (by omega)).1,
        hin_t.symm ▸ (hidx idx (by omega)).2, hfcnt.of_le (by omega),
        hfin.of_le (by omega), hfin.of_le (by omega)⟩, by omega, fun b hb => ?_,
        fun addr haddr => ?_⟩
    · rw [hk_eq, Nat.count_succ]
      by_cases hbe : csortKey d s.mem idx = b
      · subst hbe; simp [Function.update_self, hcnt _ hb]
      · rw [Function.update_of_ne (by omega), hcnt b hb]; simp [hbe]
    · rw [hk_eq, Function.update_of_ne (by omega)]; exact hpres addr haddr
  · obtain ⟨hv, hfin, _, hfcnt, _, _⟩ := h
    set s1 := (Memory.spec 0).clientState s (fillRange ((d.cntBase, 0), d.K))
    have ⟨hs1_cnt, hs1_pres⟩ := fillRange_spec d.cntBase 0 d.K s
    have hs1_in : ∀ i < d.n, s1.mem (d.inBase + i) = s.mem (d.inBase + i) := fun i hi =>
      hs1_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
    have hs1_key : ∀ j < d.keyLen, s1.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      hs1_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
    have ⟨hs2_cnt, _, _⟩ := csort_count_spec hv hs1_in hs1_key hs1_cnt
    set s2 := (Memory.spec 0).clientState s1 (iterate csortCountStep d d.n 0)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) t => st.1 + rem = d.K ∧
        st.2 = Nat.count (fun i => csortKey d s.mem i < st.1) d.n ∧
        (∀ b, st.1 ≤ b → b < d.K → t.mem (d.cntBase + b) = s2.mem (d.cntBase + b)))
      ?_ ⟨Nat.zero_add _, by simp, fun _ _ _ => rfl⟩
    intro rem st t ⟨hsum, hacc, hrem⟩
    have hcur : t.mem (d.cntBase + st.1) = Nat.count (fun i => csortKey d s.mem i = st.1) d.n :=
      (hrem st.1 le_rfl (by omega)).trans (hs2_cnt st.1 (by omega))
    have hsum_le : st.2 + t.mem (d.cntBase + st.1) ≤ d.n := by
      rw [hacc, hcur, ← count_lt_succ]; exact Nat.count_le _
    dsimp only
    refine ⟨⟨hfcnt.of_le (by omega), hfcnt.of_le (by omega), hfin.of_le (by omega)⟩, ?_⟩
    unfold csortPrefixStep
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
    refine ⟨by omega, ?_, fun b hb1 hb2 => ?_⟩
    · rw [hacc, hcur, ← count_lt_succ]
    · rw [Function.update_of_ne (by omega)]; exact hrem b (by omega) hb2
  · obtain ⟨hv, hfin, hfout, hfcnt, _, hidx⟩ := h
    set s1 := (Memory.spec 0).clientState s (fillRange ((d.cntBase, 0), d.K))
    have ⟨hs1_cnt, hs1_pres⟩ := fillRange_spec d.cntBase 0 d.K s
    have hs1_in : ∀ i < d.n, s1.mem (d.inBase + i) = s.mem (d.inBase + i) := fun i hi =>
      hs1_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
    have hs1_key : ∀ j < d.keyLen, s1.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      hs1_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
    have ⟨hs2_cnt, hs2_pres, _⟩ := csort_count_spec hv hs1_in hs1_key hs1_cnt
    set s2 := (Memory.spec 0).clientState s1 (iterate csortCountStep d d.n 0)
    have ⟨hs3_cnt, hs3_pres, _⟩ := csort_prefix_spec hs2_cnt
    set s3 := (Memory.spec 0).clientState s2 (iterate csortPrefixStep d d.K (0, 0))
    have hs3_in : ∀ i < d.n, s3.mem (d.inBase + i) = s.mem (d.inBase + i) := fun i hi =>
      (hs3_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans
        ((hs2_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hs1_in i hi))
    have hs3_key : ∀ j < d.keyLen, s3.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      (hs3_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans
        ((hs2_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hs1_key j hj))
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ b < d.K, t.mem (d.cntBase + b) =
          Nat.count (fun i => csortKey d s.mem i < b) d.n +
            Nat.count (fun i => csortKey d s.mem i = b) idx) ∧
        (∀ addr, (addr < d.cntBase ∨ d.cntBase + d.K ≤ addr) →
          (addr < d.outBase ∨ d.outBase + d.n ≤ addr) → t.mem addr = s3.mem addr))
      ?_ ⟨Nat.zero_add _, fun b hb => by simp [hs3_cnt b hb], fun _ _ _ => rfl⟩
    intro rem idx t ⟨hsum, hcnt, hpres⟩
    have hin_t : t.mem (d.inBase + idx) = s.mem (d.inBase + idx) :=
      (hpres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
        (by rcases hv.in_out_disj with h | h <;> omega)).trans (hs3_in idx (by omega))
    have hkey_t : ∀ j < d.keyLen, t.mem (d.keyBase + j) = s.mem (d.keyBase + j) := fun j hj =>
      (hpres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
        (by rcases hv.key_out_disj with h | h <;> omega)).trans (hs3_key j hj)
    have hk_eq : csortKey d t.mem idx = csortKey d s.mem idx := by
      unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
      · exact hkey_t _ hlt
      · rfl
    have hk_lt : csortKey d s.mem idx < d.K := hv.key_lt idx (by omega)
    have hp_eq : t.mem (d.cntBase + csortKey d t.mem idx) =
        position (csortKey d s.mem) d.n idx := by rw [hk_eq]; exact hcnt _ hk_lt
    have hp_lt : position (csortKey d s.mem) d.n idx < d.n := position_lt _ (by omega)
    dsimp only
    rw [(csortScatterStep_eq d idx t).1, (csortScatterStep_eq d idx t).2]
    dsimp only
    refine ⟨⟨hfin.of_le (by omega), hin_t.symm ▸ (hidx idx (by omega)).1,
        hin_t.symm ▸ (hidx idx (by omega)).2, hfcnt.of_le (by omega),
        hfout.of_le (by omega), hfin.of_le (by omega), hfin.of_le (by omega)⟩,
        by omega, fun b hb => ?_, fun addr h1 h2 => ?_⟩
    · rw [hp_eq, hk_eq, Nat.count_succ]
      by_cases hbe : csortKey d s.mem idx = b
      · subst hbe; rw [Function.update_self]; simp only [position, ↓reduceIte]; omega
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hv.cnt_out_disj with h | h <;> omega), hcnt b hb]
        simp [hbe]
    · rw [hp_eq, hk_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hpres addr h1 h2

/-- Admissibility of `countingSortOffsetProg`. -/
theorem validHistory_countingSortOffsetProg {w : ℕ} {a : CSortArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : CSortValid a s.mem)
    (hin : a.inBase + a.n ≤ s.frontier) (hout : a.outBase + a.n ≤ s.frontier)
    (hcnt : a.cntBase + a.K ≤ s.frontier) (hkey : a.keyBase + a.keyLen ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (countingSortOffsetProg a)) := by
  unfold countingSortOffsetProg
  have h1 := validHistory_fillRange hwf hcnt (fits_zero w)
  refine validHistory_bind_step h1 ?_
  set s1 := (Memory.spec 0).clientState s (fillRange ((a.cntBase, 0), a.K))
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf h1
  have ⟨hs1_cnt, hs1_pres⟩ := fillRange_spec a.cntBase 0 a.K s
  have hs1_fr : s1.frontier = s.frontier := frontier_fillRange a.cntBase 0 a.K s
  have hs1_in : ∀ i < a.n, s1.mem (a.inBase + i) = s.mem (a.inBase + i) := fun i hi =>
    hs1_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)
  have hs1_key : ∀ j < a.keyLen, s1.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
    hs1_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)
  have h2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate csortCountStep a a.n 0)) := by
    have haux : ∀ m idx (t : Memory.State), idx + m = a.n → Memory.WellFormed w t →
        t.frontier = s.frontier →
        (∀ b < a.K, t.mem (a.cntBase + b) = Nat.count (fun i => csortKey a s.mem i = b) idx) →
        (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) → t.mem addr = s1.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate csortCountStep a m idx)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro idx t hsum hwft hfrt hcntt hprest
        have hin_t : t.mem (a.inBase + idx) = s.mem (a.inBase + idx) :=
          (hprest _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hs1_in idx (by omega))
        have hkey_t : ∀ j < a.keyLen, t.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
          (hprest _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hs1_key j hj)
        have hk_eq : csortKey a t.mem idx = csortKey a s.mem idx := by
          unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
          · exact hkey_t _ hlt
          · rfl
        have hk_lt : csortKey a s.mem idx < a.K := hv.key_lt idx (by omega)
        have hc_le : t.mem (a.cntBase + csortKey a s.mem idx) ≤ idx := by
          rw [hcntt _ hk_lt]; exact Nat.count_le _
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (csortCountStep (a, idx))) := by
          unfold csortCountStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite (fun hlt => ?_) (fun hlt => ?_)
          · refine validHistory_read_bind (by omega) ?_
            have hk_val : t.mem (a.keyBase + (t.mem (a.inBase + idx) + a.off)) =
                csortKey a s.mem idx := by
              rw [← hk_eq]; unfold csortKey; simp [hlt]
            rw [hk_val]
            refine validHistory_read_bind (by omega) ?_
            exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
          · refine validHistory_bind_step (validHistory_pure _ _ _) ?_
            simp only [clientResult_pure]
            rw [show (Memory.spec 0).clientState t (pure 0) = t from rfl]
            have hk_val : csortKey a s.mem idx = 0 := by
              rw [← hk_eq]; unfold csortKey; simp [hlt]
            have hk0 : 0 < a.K := hk_val ▸ hk_lt
            have hc0 : t.mem (a.cntBase + 0) ≤ idx := hk_val ▸ hc_le
            refine validHistory_read_bind (by omega) ?_
            exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        rw [(csortCountStep_eq a idx t).1]
        rw [(csortCountStep_eq a idx t).2, hk_eq] at hwft' ⊢
        refine ih (idx + 1) _ (by omega) hwft' hfrt (fun b hb => ?_) (fun addr haddr => ?_)
        · dsimp only; rw [Nat.count_succ]
          by_cases hbe : csortKey a s.mem idx = b
          · subst hbe; simp [Function.update_self, hcntt _ hb]
          · rw [Function.update_of_ne (by omega), hcntt b hb]; simp [hbe]
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hprest addr haddr
    exact haux a.n 0 s1 (Nat.zero_add _) hwf1 hs1_fr (fun b hb => by rw [hs1_cnt b hb]; rfl)
      (fun _ _ => rfl)
  refine validHistory_bind_step h2 ?_
  set s2 := (Memory.spec 0).clientState s1 (iterate csortCountStep a a.n 0)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2
  have ⟨hs2_cnt, hs2_pres, hs2_fr⟩ := csort_count_spec hv hs1_in hs1_key hs1_cnt
  have h3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (iterate csortPrefixStep a a.K (0, 0))) := by
    have haux : ∀ m (st : ℕ × ℕ) (t : Memory.State), st.1 + m = a.K → Memory.WellFormed w t →
        t.frontier = s.frontier →
        st.2 = Nat.count (fun i => csortKey a s.mem i < st.1) a.n →
        (∀ b, st.1 ≤ b → b < a.K → t.mem (a.cntBase + b) = s2.mem (a.cntBase + b)) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate csortPrefixStep a m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro st t hsum hwft hfrt hacc hrem
        have hcur : t.mem (a.cntBase + st.1) = Nat.count (fun i => csortKey a s.mem i = st.1) a.n :=
          (hrem st.1 le_rfl (by omega)).trans (hs2_cnt st.1 (by omega))
        have hacc_le : st.2 ≤ a.n := by rw [hacc]; exact Nat.count_le _
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (csortPrefixStep (a, st))) := by
          unfold csortPrefixStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
            (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        unfold csortPrefixStep at hwft' ⊢
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
          at hwft' ⊢
        refine ih (st.1 + 1, st.2 + t.mem (a.cntBase + st.1)) _ (by omega) hwft' hfrt ?_
          (fun b hb1 hb2 => ?_)
        · rw [hacc, hcur, ← count_lt_succ]
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hrem b (by omega) hb2
    exact haux a.K (0, 0) s2 (Nat.zero_add _) hwf2 (hs2_fr.trans hs1_fr) (by simp)
      (fun _ _ _ => rfl)
  refine validHistory_bind_step h3 ?_
  set s3 := (Memory.spec 0).clientState s2 (iterate csortPrefixStep a a.K (0, 0))
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3
  have ⟨hs3_cnt, hs3_pres, hs3_fr⟩ := csort_prefix_spec hs2_cnt
  have hs3_in : ∀ i < a.n, s3.mem (a.inBase + i) = s.mem (a.inBase + i) := fun i hi =>
    (hs3_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans
      ((hs2_pres _ (by rcases hv.in_cnt_disj with h | h <;> omega)).trans (hs1_in i hi))
  have hs3_key : ∀ j < a.keyLen, s3.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
    (hs3_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans
      ((hs2_pres _ (by rcases hv.key_cnt_disj with h | h <;> omega)).trans (hs1_key j hj))
  have h4 : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3 (iterate csortScatterStep a a.n 0)) := by
    have haux : ∀ m idx (t : Memory.State), idx + m = a.n → Memory.WellFormed w t →
        t.frontier = s.frontier →
        (∀ b < a.K, t.mem (a.cntBase + b) =
          Nat.count (fun i => csortKey a s.mem i < b) a.n +
            Nat.count (fun i => csortKey a s.mem i = b) idx) →
        (∀ addr, (addr < a.cntBase ∨ a.cntBase + a.K ≤ addr) →
          (addr < a.outBase ∨ a.outBase + a.n ≤ addr) → t.mem addr = s3.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate csortScatterStep a m idx)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro idx t hsum hwft hfrt hcntt hprest
        have hin_t : t.mem (a.inBase + idx) = s.mem (a.inBase + idx) :=
          (hprest _ (by rcases hv.in_cnt_disj with h | h <;> omega)
            (by rcases hv.in_out_disj with h | h <;> omega)).trans (hs3_in idx (by omega))
        have hkey_t : ∀ j < a.keyLen, t.mem (a.keyBase + j) = s.mem (a.keyBase + j) := fun j hj =>
          (hprest _ (by rcases hv.key_cnt_disj with h | h <;> omega)
            (by rcases hv.key_out_disj with h | h <;> omega)).trans (hs3_key j hj)
        have hk_eq : csortKey a t.mem idx = csortKey a s.mem idx := by
          unfold csortKey; dsimp only; rw [hin_t]; split_ifs with hlt
          · exact hkey_t _ hlt
          · rfl
        have hk_lt : csortKey a s.mem idx < a.K := hv.key_lt idx (by omega)
        have hp_eq : t.mem (a.cntBase + csortKey a s.mem idx) =
            position (csortKey a s.mem) a.n idx := hcntt _ hk_lt
        have hp_lt : position (csortKey a s.mem) a.n idx < a.n := position_lt _ (by omega)
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (csortScatterStep (a, idx))) := by
          unfold csortScatterStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite (fun hlt => ?_) (fun hlt => ?_)
          · refine validHistory_read_bind (by omega) ?_
            have hk_val : t.mem (a.keyBase + (t.mem (a.inBase + idx) + a.off)) =
                csortKey a s.mem idx := by
              rw [← hk_eq]; unfold csortKey; simp [hlt]
            rw [hk_val]
            refine validHistory_read_bind (by omega) ?_
            refine validHistory_write_bind (by rw [hp_eq]; omega) (hwft.mem_fits _) ?_
            exact validHistory_write_bind (by dsimp only; omega)
              (hwft.frontier_fits.of_le (by rw [hp_eq]; omega)) (validHistory_pure _ _ _)
          · refine validHistory_bind_step (validHistory_pure _ _ _) ?_
            simp only [clientResult_pure]
            rw [show (Memory.spec 0).clientState t (pure 0) = t from rfl]
            have hk_val : csortKey a s.mem idx = 0 := by
              rw [← hk_eq]; unfold csortKey; simp [hlt]
            have hk0 : 0 < a.K := hk_val ▸ hk_lt
            have hp0 : t.mem (a.cntBase + 0) = position (csortKey a s.mem) a.n idx :=
              hk_val ▸ hp_eq
            refine validHistory_read_bind (by omega) ?_
            refine validHistory_write_bind (by rw [hp0]; omega) (hwft.mem_fits _) ?_
            exact validHistory_write_bind (by dsimp only; omega)
              (hwft.frontier_fits.of_le (by rw [hp0]; omega)) (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        rw [(csortScatterStep_eq a idx t).1]
        rw [(csortScatterStep_eq a idx t).2, hk_eq, hp_eq] at hwft' ⊢
        refine ih (idx + 1) _ (by omega) hwft' hfrt (fun b hb => ?_) (fun addr h1 h2 => ?_)
        · dsimp only; rw [Nat.count_succ]
          by_cases hbe : csortKey a s.mem idx = b
          · subst hbe; rw [Function.update_self]; simp only [position, ↓reduceIte]; omega
          · rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by rcases hv.cnt_out_disj with h | h <;> omega), hcntt b hb]
            simp [hbe]
        · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hprest addr h1 h2
    exact haux a.n 0 s3 (Nat.zero_add _) hwf3 (hs3_fr.trans (hs2_fr.trans hs1_fr))
      (fun b hb => by rw [hs3_cnt b hb]; simp) (fun _ _ _ => rfl)
  exact validHistory_bind_step h4 (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
