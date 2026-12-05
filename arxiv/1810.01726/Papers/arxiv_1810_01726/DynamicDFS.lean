module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.BatchDynamicDFS
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overlapped Periodic Rebuilding and Fully Dynamic DFS

This module formalizes Lemma 6.1 of Baswana et al. (2016) and Theorem `thm:dynamic`
(`main.tex:414-423`) of `arXiv:1810.01726`:

1. **Overlapped periodic rebuilding (`main.tex:414-416`)**: concrete two-copy state machine
   (`OverlappedState`, `overlappedInit`, `overlappedStep`, `overlappedRun`) proving
   `lemma_overlapped_periodic_rebuilding`: worst-case update time `≤ 4 √(fg) + h + 2`.
2. **Disproof of uniform simplification (`main.tex:417`)**: `dynamic_substitution_counterexample`
   proves that `√(mn log₂ n) + n (log₂ n)²` is not `O(√(mn log₂ n))` uniformly over all connected
   graphs (`2 ≤ n`, `n - 1 ≤ m ≤ n(n - 1)/2`), witnessed at `m = n`, `n = 2^k`.
3. **Repaired Theorem `thm:dynamic` (`main.tex:419-423`)**:
   - `theorem_dynamic_dfs_overlapped`: pure overlapped rebuilding bound
     `O(√((M + N) N log N) + N log² N)` with `O(M + N)` space and preprocessing.
   - `theorem_dynamic_dfs_unconditional`: unconditional
     `O(min(M + N, √((M + N) N log N) + N log² N))` worst-case update time.
   - `theorem_dynamic_dfs_dense`: exact `O(√(M' N log N))` worst-case update time whenever
     `M' ≥ (N + 1) (log₂ (N + 1) + 2)³` or (`2 ≤ N` and `N - 1 ≤ M' ≤ (N + 1) (log₂ (N + 1) + 2)`).

## Main definitions

- `Papers.arxiv_1810_01726.BatchDataStructure`: abstract `(f, g, h)` batch data structure.
- `Papers.arxiv_1810_01726.OverlappedState`, `Papers.arxiv_1810_01726.overlappedStep`,
  `Papers.arxiv_1810_01726.overlappedRun`: two-copy overlapped periodic rebuilding machine.
- `Papers.arxiv_1810_01726.dynamicDFSBatchDS`, `Papers.arxiv_1810_01726.dynamicDFSRun`:
  concrete online fully dynamic DFS driver.

## Main results

- `Papers.arxiv_1810_01726.lemma_overlapped_periodic_rebuilding`: Lemma 6.1 (`main.tex:414-416`).
- `Papers.arxiv_1810_01726.dynamic_substitution_counterexample`: counterexample to the uniform
  `O(√(mn log n))` simplification at `main.tex:417`.
- `Papers.arxiv_1810_01726.theorem_dynamic_dfs_overlapped`,
  `Papers.arxiv_1810_01726.theorem_dynamic_dfs_unconditional`,
  `Papers.arxiv_1810_01726.theorem_dynamic_dfs_dense`: repaired **Theorem `thm:dynamic`**.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Overlapped Periodic Rebuilding (Lemma 6.1 in Baswana et al. 2016, `main.tex:414-416`) -/

section OverlappedRebuilding

/-- Abstract batch-update data structure interface for Lemma 6.1 (`main.tex:414-416`):
can be built on any state satisfying `Invariant` in `≤ f` steps, and reports a valid solution
after any batch `ops` of length `≤ maxBatch` in `≤ h + ops.length * g` steps. -/
structure BatchDataStructure (α Op Sol DS : Type*) where
  /-- State transition for one update. -/
  apply : α → Op → α
  /-- Solution correctness predicate. -/
  Valid : α → Sol → Prop
  /-- Structural/size invariant preserved along the dynamic sequence. -/
  Invariant : α → Prop
  /-- Preprocessing cost bound `f`. -/
  f : ℕ
  /-- Per-update batch report cost `g`. -/
  g : ℕ
  /-- Base batch report cost `h`. -/
  h : ℕ
  /-- Maximum batch size supported by `report`. -/
  maxBatch : ℕ
  /-- Build the data structure from scratch on snapshot `x`, returning `(ds, buildSteps)`. -/
  build : α → DS × ℕ
  /-- Report a solution after applying `ops` to the snapshot of `ds`, returning `(sol, steps)`. -/
  report : DS → List Op → Sol × ℕ
  /-- Build time bound `≤ f`. -/
  build_steps_le : ∀ x, Invariant x → (build x).2 ≤ f
  /-- Report correctness and `≤ h + |ops| * g` step bound for batches of size `≤ maxBatch`. -/
  report_spec : ∀ x ops, Invariant x → ops.length ≤ maxBatch →
    let ds := (build x).1
    let (sol, steps) := report ds ops
    Valid (ops.foldl apply x) sol ∧ steps ≤ h + ops.length * g

/-- Phase length `B` for overlapped periodic rebuilding: `0` when `f ≤ g` (rebuild every step),
and `Nat.sqrt (f / g) ≥ 1` when `g < f` and `g ≥ 1`. -/
@[expose] def overlappedPhaseLen (f g : ℕ) : ℕ :=
  if f ≤ g then 0 else Nat.sqrt (f / g)

/-- Background build work performed per online update. -/
@[expose] def overlappedWorkPerStep (f g : ℕ) : ℕ :=
  let B := overlappedPhaseLen f g
  if B = 0 then f else (f + B - 1) / B

/-- Two-copy state for overlapped periodic rebuilding (`main.tex:414-416`). -/
structure OverlappedState (α Op DS : Type*) where
  /-- Active snapshot graph on which `currDS` was built. -/
  currSnap : α
  /-- Currently active data structure. -/
  currDS : DS
  /-- Updates applied since `currSnap` (length `≤ 2 B`). -/
  currBuf : List Op
  /-- Snapshot graph on which the next copy is being rebuilt in the background. -/
  nextSnap : α
  /-- Updates applied since `nextSnap` (length `≤ B`). -/
  nextBuf : List Op
  /-- Cumulative background build steps paid toward `(build nextSnap).2`. -/
  workDone : ℕ
  /-- Update counter inside the current phase (`0 ≤ phasePos < B` when `B ≥ 1`). -/
  phasePos : ℕ

/-- Initialize the overlapped rebuilding state machine on initial state `x₀`. -/
@[expose] def overlappedInit {α Op Sol DS : Type*} (bds : BatchDataStructure α Op Sol DS)
    (x₀ : α) : OverlappedState α Op DS × ℕ :=
  let (ds₀, steps₀) := bds.build x₀
  ({ currSnap := x₀
     currDS := ds₀
     currBuf := []
     nextSnap := x₀
     nextBuf := []
     workDone := 0
     phasePos := 0 }, steps₀)

/-- Process one online update `op`, returning `(nextState, solution, worstCaseSteps)`.
When `B = 0` (`f ≤ g`), rebuilds from scratch on `x_{t+1}` and reports with empty buffer.
When `B ≥ 1` (`g < f`), advances the background build by `workPerStep` steps, swaps in the
completed background copy once `phasePos + 1 = B` (after paying `B * workPerStep ≥ f` steps),
and queries the active copy with buffer length `≤ 2 B`. -/
@[expose] def overlappedStep {α Op Sol DS : Type*} (bds : BatchDataStructure α Op Sol DS)
    (st : OverlappedState α Op DS) (op : Op) :
    OverlappedState α Op DS × Sol × ℕ :=
  let B := overlappedPhaseLen bds.f bds.g
  let w := overlappedWorkPerStep bds.f bds.g
  if B = 0 then
    let x' := bds.apply (st.currBuf.foldl bds.apply st.currSnap) op
    let (ds', bSteps) := bds.build x'
    let (sol, rSteps) := bds.report ds' []
    ({ currSnap := x'
       currDS := ds'
       currBuf := []
       nextSnap := x'
       nextBuf := []
       workDone := 0
       phasePos := 0 }, sol, bSteps + rSteps)
  else
    let currBuf' := st.currBuf ++ [op]
    let nextBuf' := st.nextBuf ++ [op]
    let pos' := st.phasePos + 1
    if pos' < B then
      let (sol, rSteps) := bds.report st.currDS currBuf'
      ({ st with
         currBuf := currBuf'
         nextBuf := nextBuf'
         workDone := st.workDone + w
         phasePos := pos' }, sol, w + rSteps)
    else
      let newDS := (bds.build st.nextSnap).1
      let x' := nextBuf'.foldl bds.apply st.nextSnap
      let (sol, rSteps) := bds.report newDS nextBuf'
      ({ currSnap := st.nextSnap
         currDS := newDS
         currBuf := nextBuf'
         nextSnap := x'
         nextBuf := []
         workDone := 0
         phasePos := 0 }, sol, w + rSteps)

/-- Run the overlapped rebuilding algorithm on an online sequence `ops`, recording `(sol, steps)`
after every update. -/
def overlappedRun {α Op Sol DS : Type*} (bds : BatchDataStructure α Op Sol DS)
    (st : OverlappedState α Op DS) : List Op → OverlappedState α Op DS × List (Sol × ℕ)
  | [] => (st, [])
  | op :: rest =>
      let (st1, sol, steps) := overlappedStep bds st op
      let (stF, tail) := overlappedRun bds st1 rest
      (stF, (sol, steps) :: tail)

theorem overlappedRun_length {α Op Sol DS : Type*} (bds : BatchDataStructure α Op Sol DS)
    (st : OverlappedState α Op DS) (ops : List Op) :
    (overlappedRun bds st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    dsimp only [overlappedRun]
    simp [ih]

private lemma overlapped_arith_bound {f g : ℕ} (hg : 1 ≤ g) :
    let B := overlappedPhaseLen f g
    let w := overlappedWorkPerStep f g
    (B = 0 → f ≤ Nat.sqrt (f * g)) ∧
    (0 < B → B * w ≥ f ∧ w + 2 * B * g ≤ 4 * Nat.sqrt (f * g) + 2) := by
  intro B w
  constructor
  · intro hB0
    have hfg : f ≤ g := by
      by_contra hlt
      push Not at hlt
      have hdiv : 1 ≤ f / g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
      have hsq : 1 ≤ Nat.sqrt (f / g) := Nat.le_sqrt.mpr (by omega)
      have hBeq : B = Nat.sqrt (f / g) := by simp [B, overlappedPhaseLen, not_le.mpr hlt]
      omega
    exact Nat.le_sqrt.mpr (Nat.mul_le_mul_left f hfg)
  · intro hBpos
    have hgt : ¬ f ≤ g := by
      intro hle
      have : B = 0 := by simp [B, overlappedPhaseLen, hle]
      omega
    have hBeq : B = Nat.sqrt (f / g) := by simp [B, overlappedPhaseLen, hgt]
    have hweq : w = (f + B - 1) / B := by
      dsimp only [w, overlappedWorkPerStep]
      change (if B = 0 then f else (f + B - 1) / B) = (f + B - 1) / B
      split_ifs with h0
      · omega
      · rfl
    have hBw : f ≤ B * w := by
      rw [hweq]
      have hdm := Nat.div_add_mod (f + B - 1) B
      have hmod : (f + B - 1) % B < B := Nat.mod_lt _ hBpos
      omega
    have hBsq_le : B * B ≤ f / g := by
      rw [hBeq]; exact Nat.sqrt_le (f / g)
    have hBg_le : B * g ≤ Nat.sqrt (f * g) := by
      apply Nat.le_sqrt.mpr
      have h1 : B * B * g ≤ f := le_trans (Nat.mul_le_mul_right g hBsq_le)
        (Nat.div_mul_le_self f g)
      calc (B * g) * (B * g) = (B * B * g) * g := by ring
        _ ≤ f * g := Nat.mul_le_mul_right g h1
    have hf_lt : f < (B + 1) * (B + 1) * g := by
      have h1 : f / g < (B + 1) * (B + 1) := by
        rw [hBeq]; exact Nat.lt_succ_sqrt (f / g)
      have h2 : f < (f / g + 1) * g := by
        have hdm := Nat.div_add_mod f g
        have hmod := Nat.mod_lt f hg
        have : (f / g + 1) * g = g * (f / g) + g := by ring
        omega
      calc f < (f / g + 1) * g := h2
        _ ≤ (B + 1) * (B + 1) * g := Nat.mul_le_mul_right g (by omega)
    have h4B : (B + 1) * (B + 1) ≤ 4 * (B * B) := by
      have h1 : B + 1 ≤ 2 * B := by omega
      calc (B + 1) * (B + 1) ≤ (2 * B) * (2 * B) := Nat.mul_le_mul h1 h1
        _ = 4 * (B * B) := by ring
    set S := Nat.sqrt (f * g)
    have hS : f * g < (S + 1) * (S + 1) := Nat.lt_succ_sqrt (f * g)
    have hf_lt_2BS : f < 2 * B * (S + 1) := by
      by_contra hge
      push Not at hge
      have hsq1 : (2 * B * (S + 1)) * (2 * B * (S + 1)) ≤ f * f := Nat.mul_le_mul hge hge
      have hf4 : f ≤ 4 * (B * B) * g := le_trans (Nat.le_of_lt hf_lt)
        (Nat.mul_le_mul_right g h4B)
      have hfpos : 0 < f := by omega
      have hsq2 : f * f < (2 * B * (S + 1)) * (2 * B * (S + 1)) := by
        calc f * f ≤ (4 * (B * B) * g) * f := Nat.mul_le_mul_right f hf4
          _ = 4 * (B * B) * (f * g) := by ring
          _ < 4 * (B * B) * ((S + 1) * (S + 1)) :=
              Nat.mul_lt_mul_of_pos_left hS (by positivity)
          _ = (2 * B * (S + 1)) * (2 * B * (S + 1)) := by ring
      omega
    have hw_le : w ≤ 2 * S + 2 := by
      rw [hweq]
      have hnum : f + B - 1 < B * (2 * S + 3) := by
        have : B * (2 * S + 3) = 2 * B * (S + 1) + B := by ring
        omega
      have hdiv := (Nat.div_lt_iff_lt_mul hBpos).mpr (by rw [Nat.mul_comm]; exact hnum)
      omega
    have h2Bg : 2 * B * g = 2 * (B * g) := by ring
    exact ⟨hBw, by omega⟩

private def OverlappedInv {α Op Sol DS : Type*} (bds : BatchDataStructure α Op Sol DS)
    (st : OverlappedState α Op DS) (x : α) : Prop :=
  let B := overlappedPhaseLen bds.f bds.g
  bds.Invariant st.currSnap ∧
  bds.Invariant st.nextSnap ∧
  st.currDS = (bds.build st.currSnap).1 ∧
  st.currBuf.foldl bds.apply st.currSnap = x ∧
  st.nextBuf.foldl bds.apply st.nextSnap = x ∧
  (B = 0 → st.currBuf = [] ∧ st.nextBuf = []) ∧
  (0 < B →
    st.phasePos < B ∧
    st.nextBuf.length = st.phasePos ∧
    st.currBuf.length ≤ B + st.phasePos ∧
    st.workDone = st.phasePos * overlappedWorkPerStep bds.f bds.g)

/-- **Lemma 6.1 of Baswana et al. (2016)** (`main.tex:414-416`): any batch data structure with
preprocessing time `≤ f`, batch report time `≤ h + |U| * g` (for `|U| ≤ 2 * Nat.sqrt n`), `g ≥ 1`,
and `f / g ≤ n` yields an online algorithm via overlapped periodic rebuilding (`overlappedInit`,
`overlappedStep`, `overlappedRun`) with preprocessing `≤ f`, exact solution validity after every
update, full background-build work accounting before every copy swap, and worst-case update time
`≤ 4 * Nat.sqrt (f * g) + h + 2 = O(√(fg) + h)`. -/
theorem lemma_overlapped_periodic_rebuilding {α Op Sol DS : Type*}
    (bds : BatchDataStructure α Op Sol DS) (n : ℕ)
    (hg : 1 ≤ bds.g) (hfg_n : bds.f / bds.g ≤ n) (hmax : 2 * Nat.sqrt n ≤ bds.maxBatch)
    (x₀ : α) (ops : List Op)
    (hInv : ∀ k ≤ ops.length, bds.Invariant ((ops.take k).foldl bds.apply x₀)) :
    let initRes := overlappedInit bds x₀
    let results := (overlappedRun bds initRes.1 ops).2
    initRes.2 ≤ bds.f ∧
    results.length = ops.length ∧
    ∀ i (hi : i < ops.length),
      let x_next := (ops.take (i + 1)).foldl bds.apply x₀
      let (sol, steps) := results[i]'(by rw [overlappedRun_length]; exact hi)
      bds.Valid x_next sol ∧ steps ≤ 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2 := by
  have harith := overlapped_arith_bound (f := bds.f) (g := bds.g) hg
  set B := overlappedPhaseLen bds.f bds.g
  set w := overlappedWorkPerStep bds.f bds.g
  have h2B_le : 2 * B ≤ bds.maxBatch := by
    by_cases hfg : bds.f ≤ bds.g
    · have : B = 0 := by simp [B, overlappedPhaseLen, hfg]
      omega
    · have hBeq : B = Nat.sqrt (bds.f / bds.g) := by simp [B, overlappedPhaseLen, hfg]
      have hsq : B ≤ Nat.sqrt n := hBeq ▸ Nat.sqrt_le_sqrt hfg_n
      omega
  have hstep_lemma : ∀ (st : OverlappedState α Op DS) (x : α) (op : Op),
      OverlappedInv bds st x →
      bds.Invariant (bds.apply x op) →
      let res := overlappedStep bds st op
      OverlappedInv bds res.1 (bds.apply x op) ∧
      bds.Valid (bds.apply x op) res.2.1 ∧
      res.2.2 ≤ 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2 := by
    intro st x op hI hInv_next
    obtain ⟨hIc, hIn, hds, hcx, hnx, hB0, hBpos⟩ := hI
    dsimp only [overlappedStep]
    split_ifs with hBz hlt
    · dsimp only
      have hx' : bds.apply (st.currBuf.foldl bds.apply st.currSnap) op = bds.apply x op := by
        rw [hcx]
      rw [hx']
      have hb : (bds.build (bds.apply x op)).2 ≤ bds.f :=
        bds.build_steps_le (bds.apply x op) hInv_next
      have hr := bds.report_spec (bds.apply x op) [] hInv_next (Nat.zero_le _)
      dsimp only at hr
      rw [List.length_nil, zero_mul, add_zero] at hr
      have hr2 : (bds.report (bds.build (bds.apply x op)).1 []).2 ≤ bds.h := hr.2
      have hf_le := harith.1 hBz
      refine ⟨⟨hInv_next, hInv_next, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩,
        fun hpos ↦ by omega⟩, hr.1, ?_⟩
      change (bds.build (bds.apply x op)).2 +
        (bds.report (bds.build (bds.apply x op)).1 []).2 ≤ _
      omega
    · have hBp : 0 < B := Nat.pos_of_ne_zero hBz
      obtain ⟨hpos_lt, hnb_len, hcb_len, hwd⟩ := hBpos hBp
      obtain ⟨_, hbound⟩ := harith.2 hBp
      dsimp only
      have hlen : (st.currBuf ++ [op]).length ≤ 2 * B := by
        rw [List.length_append, List.length_singleton]; omega
      have hr := bds.report_spec st.currSnap (st.currBuf ++ [op]) hIc (le_trans hlen h2B_le)
      dsimp only at hr
      rw [← hds] at hr
      have hfold_c : (st.currBuf ++ [op]).foldl bds.apply st.currSnap = bds.apply x op := by
        rw [List.foldl_append, hcx]; rfl
      have hfold_n : (st.nextBuf ++ [op]).foldl bds.apply st.nextSnap = bds.apply x op := by
        rw [List.foldl_append, hnx]; rfl
      rw [hfold_c] at hr
      have hr2 : (bds.report st.currDS (st.currBuf ++ [op])).2 ≤
          bds.h + (st.currBuf ++ [op]).length * bds.g := hr.2
      have hmul : (st.currBuf ++ [op]).length * bds.g ≤ 2 * B * bds.g :=
        Nat.mul_le_mul_right bds.g hlen
      refine ⟨⟨hIc, hIn, hds, hfold_c, hfold_n, fun h0 ↦ by omega, fun _ ↦ ?_⟩,
        hr.1, ?_⟩
      · dsimp only
        refine ⟨hlt, by rw [List.length_append, List.length_singleton]; omega,
          by rw [List.length_append, List.length_singleton]; omega, ?_⟩
        rw [hwd]; ring
      · change w + (bds.report st.currDS (st.currBuf ++ [op])).2 ≤ _
        omega
    · have hBp : 0 < B := Nat.pos_of_ne_zero hBz
      obtain ⟨hpos_lt, hnb_len, hcb_len, hwd⟩ := hBpos hBp
      obtain ⟨_, hbound⟩ := harith.2 hBp
      dsimp only
      have hlen : (st.nextBuf ++ [op]).length ≤ 2 * B := by
        rw [List.length_append, List.length_singleton]; omega
      have hr := bds.report_spec st.nextSnap (st.nextBuf ++ [op]) hIn (le_trans hlen h2B_le)
      dsimp only at hr
      have hfold_n : (st.nextBuf ++ [op]).foldl bds.apply st.nextSnap = bds.apply x op := by
        rw [List.foldl_append, hnx]; rfl
      rw [hfold_n] at hr
      have hr2 : (bds.report (bds.build st.nextSnap).1 (st.nextBuf ++ [op])).2 ≤
          bds.h + (st.nextBuf ++ [op]).length * bds.g := hr.2
      have hmul : (st.nextBuf ++ [op]).length * bds.g ≤ 2 * B * bds.g :=
        Nat.mul_le_mul_right bds.g hlen
      refine ⟨⟨hIn, hfold_n.symm ▸ hInv_next, rfl, hfold_n, hfold_n,
        fun h0 ↦ by omega, fun _ ↦ ?_⟩, hr.1, ?_⟩
      · refine ⟨hBp, rfl, by rw [List.length_append, List.length_singleton]; omega, by simp⟩
      · change w + (bds.report (bds.build st.nextSnap).1 (st.nextBuf ++ [op])).2 ≤ _
        omega
  have hrun : ∀ (l : List Op) (st : OverlappedState α Op DS) (x : α),
      OverlappedInv bds st x →
      (∀ k ≤ l.length, bds.Invariant ((l.take k).foldl bds.apply x)) →
      ∀ i (hi : i < l.length),
        let x_next := (l.take (i + 1)).foldl bds.apply x
        let (sol, steps) := (overlappedRun bds st l).2[i]'(by rw [overlappedRun_length]; exact hi)
        bds.Valid x_next sol ∧ steps ≤ 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2 := by
    intro l
    induction l with
    | nil =>
      intro st x _ _ i hi
      simp at hi
    | cons op rest ih =>
      intro st x hI hInvs i hi
      have hInv1 : bds.Invariant (bds.apply x op) := by
        simpa using hInvs 1 (by simp)
      have hs := hstep_lemma st x op hI hInv1
      dsimp only [overlappedRun]
      have hInvs_rest : ∀ k ≤ rest.length,
          bds.Invariant ((rest.take k).foldl bds.apply (bds.apply x op)) := by
        intro k hk
        simpa [List.take_succ_cons, List.foldl_cons] using hInvs (k + 1) (by simp; omega)
      cases i with
      | zero =>
        simpa [List.take_succ_cons, List.foldl_cons] using ⟨hs.2.1, hs.2.2⟩
      | succ j =>
        simpa [List.take_succ_cons, List.foldl_cons] using
          ih (overlappedStep bds st op).1 (bds.apply x op) hs.1 hInvs_rest j (by simp at hi; omega)
  have hInv0 : bds.Invariant x₀ := by simpa using hInv 0 (Nat.zero_le _)
  have hinit_inv : OverlappedInv bds (overlappedInit bds x₀).1 x₀ :=
    ⟨hInv0, hInv0, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩,
      fun hBp ↦ ⟨hBp, rfl, Nat.zero_le _, by simp [overlappedInit]⟩⟩
  have hinit_steps : (overlappedInit bds x₀).2 ≤ bds.f := bds.build_steps_le x₀ hInv0
  exact ⟨hinit_steps, overlappedRun_length bds _ ops,
    hrun ops (overlappedInit bds x₀).1 x₀ hinit_inv hInv⟩

end OverlappedRebuilding

/-! ### Fully Dynamic DFS (Theorem 3, `main.tex:417-423`) and Algebraic Substitution
Counterexample -/

section FullyDynamicDFS

/-- **Disproof of the uniform simplification at `main.tex:417`**: substituting `f = m`,
`g = n log₂ n`, `h = n (log₂ n)²` into `O(√(fg) + h)` does **not** simplify to `O(√(mn log₂ n))`
uniformly over all connected graphs (`2 ≤ n`, `n - 1 ≤ m ≤ n (n - 1) / 2`), because at `m = n`
the ratio `n (log₂ n)² / √(n² log₂ n) = (log₂ n)^{3/2}` is unbounded as `n = 2^k → ∞`. -/
theorem dynamic_substitution_counterexample :
    ¬ ∃ C : ℝ, ∀ n m : ℕ, 2 ≤ n → n - 1 ≤ m → m ≤ n * (n - 1) / 2 →
      Real.sqrt ((m : ℝ) * n * Real.logb 2 n) + (n : ℝ) * (Real.logb 2 n) ^ 2 ≤
        C * Real.sqrt ((m : ℝ) * n * Real.logb 2 n) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max C 0 ^ 2) 4)
  have hk_ge4 : 4 ≤ k := by
    have h4 : (4 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast le_of_lt h4
  have hk_C2 : max C 0 ^ 2 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  set n : ℕ := 2 ^ k
  have hn_ge : 4 ≤ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn_le_edges : n ≤ n * (n - 1) / 2 := by
    have : 2 * n ≤ n * (n - 1) := by
      calc 2 * n = n * 2 := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have hspec := hC n n (by omega) (by omega) hn_le_edges
  have hlog : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    have hcast : (n : ℝ) = (2 : ℝ) ^ k := by
      simp [n]
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog] at hspec
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_eq : Real.sqrt ((n : ℝ) * (n : ℝ) * (k : ℝ)) = (n : ℝ) * Real.sqrt (k : ℝ) := by
    rw [show (n : ℝ) * (n : ℝ) * (k : ℝ) = ((n : ℝ) ^ 2) * (k : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hn_pos)]
  rw [hsqrt_eq] at hspec
  have hC_lt_sqrt : C < Real.sqrt (k : ℝ) := by
    have h1 : max C 0 < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (le_max_right C 0)]
      exact Real.sqrt_lt_sqrt (by positivity) hk_C2
    exact lt_of_le_of_lt (le_max_left C 0) h1
  have hC_mul_le : C * ((n : ℝ) * Real.sqrt (k : ℝ)) < (n : ℝ) * (k : ℝ) ^ 2 := by
    have h1 : C * Real.sqrt (k : ℝ) < (k : ℝ) ^ 2 := by
      calc C * Real.sqrt (k : ℝ)
          < Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
            mul_lt_mul_of_pos_right hC_lt_sqrt (Real.sqrt_pos.mpr hk_pos)
        _ = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
        _ < (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsqrt_nonneg : 0 ≤ (n : ℝ) * Real.sqrt (k : ℝ) := by positivity
  linarith

/-- Type of dynamic super-root DFS outputs paired with the current graph state. -/
@[expose] def DynamicDFSSol (U : Type*) :=
  Σ G : DynGraph U, SimpleGraph (Option {v : U // v ∈ G.verts})

/-- Concrete batch data structure instantiating `BatchDataStructure` with `buildDynamicBase`
and `batchUpdateDFS` on dynamic graphs bounded by `≤ N` vertices and `≤ M` edges. -/
noncomputable def dynamicDFSBatchDS (U : Type*) [DecidableEq U] (N M : ℕ) :
    BatchDataStructure (DynGraph U) (GraphUpdate U) (DynamicDFSSol U) (DynamicBaseDS U) where
  apply := applyUpdate
  Valid G sol :=
    ∃ hEq : sol.1 = G,
      (augmentGraph G.toSimpleGraph).IsDFSTreeAt
        (hEq ▸ sol.2) none
  Invariant G := G.verts.card ≤ N ∧ G.edgeCount ≤ M
  f := 17 * min M (N * (N - 1) / 2) + 20 * N + 3
  g := 16 * (N + 1) * (Nat.log 2 (N + 1) + 2)
  h := 12 * (N + 1) * (Nat.log 2 (N + 1) + 2) ^ 2
  maxBatch := 2 * (N + 1)
  build := buildDynamicBase
  report ds ops :=
    let (Tstar, steps) := batchUpdateDFS ds ops
    (⟨applyUpdates ds.G ops, Tstar⟩, steps)
  build_steps_le G hG := by
    have h1 := buildDynamicBase_steps_le G
    have h2 : G.edgeCount ≤ min M (N * (N - 1) / 2) := by
      refine le_min hG.2 (le_trans G.edgeCount_le ?_)
      have hmul : G.verts.card * (G.verts.card - 1) ≤ N * (N - 1) :=
        Nat.mul_le_mul hG.1 (Nat.sub_le_sub_right hG.1 1)
      exact Nat.div_le_div_right hmul
    omega
  report_spec G ops hG hops := by
    have hdsG : (buildDynamicBase G).1.G = G := buildDynamicBase_G G
    have hspec := batchUpdateDFS_spec (buildDynamicBase G).1 ops
      (N := N) (by rw [hdsG]; exact hG.1) hops
    dsimp only at hspec ⊢
    have hG_eq : applyUpdates (buildDynamicBase G).1.G ops = ops.foldl applyUpdate G := by
      rw [hdsG]; rfl
    refine ⟨⟨hG_eq, ?_⟩, ?_⟩
    · have htrans : ∀ {A B : DynGraph U} (hEq : A = B)
          (T : SimpleGraph (Option {v : U // v ∈ A.verts})),
          (augmentGraph A.toSimpleGraph).IsDFSTreeAt T none →
          (augmentGraph B.toSimpleGraph).IsDFSTreeAt (hEq ▸ T) none := by
        rintro A _ rfl T h; exact h
      exact htrans hG_eq _ hspec.1
    · have hmul : ops.length * (16 * (N + 1) * (Nat.log 2 (N + 1) + 2)) =
          16 * ops.length * (N + 1) * (Nat.log 2 (N + 1) + 2) := by ring
      omega

variable {U : Type*} [DecidableEq U]

private lemma dynamicDFSBatchDS_f_div_g_le (N M : ℕ) :
    (dynamicDFSBatchDS U N M).f / (dynamicDFSBatchDS U N M).g ≤ N := by
  dsimp only [dynamicDFSBatchDS]
  set M' := min M (N * (N - 1) / 2)
  set L := Nat.log 2 (N + 1) + 2
  have hL2 : 2 ≤ L := by omega
  have hM'_le : M' ≤ N * (N - 1) / 2 := min_le_right _ _
  have hg_pos : 0 < 16 * (N + 1) * L := by positivity
  by_cases hN0 : N = 0
  · subst hN0
    have hM0 : M' = 0 := by omega
    rw [hM0]
    norm_num [L]
  · by_cases hN1 : N = 1
    · subst hN1
      have hM0 : M' = 0 := by omega
      rw [hM0]
      have hg32 : 32 ≤ 16 * (1 + 1) * L := by
        calc 32 = 16 * 2 * 1 := by norm_num
          _ ≤ 16 * 2 * L := Nat.mul_le_mul_left _ (by omega)
      have hle : 17 * 0 + 20 * 1 + 3 ≤ 16 * (1 + 1) * L * 1 := by omega
      exact Nat.div_le_of_le_mul hle
    · have hN2 : 2 ≤ N := by omega
      have h2M : 2 * M' ≤ N * N := by
        have h1 : 2 * M' ≤ N * (N - 1) := by omega
        have h2 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
        omega
      have h17M : 17 * M' ≤ 9 * (N * N) := by omega
      have hgn : 32 * (N + 1) * N ≤ 16 * (N + 1) * L * N := by
        have h1 : 32 * (N + 1) ≤ 16 * (N + 1) * L := by
          have : 32 * (N + 1) = 16 * (N + 1) * 2 := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ hL2
        exact Nat.mul_le_mul_right N h1
      have hexp : 32 * (N + 1) * N = 32 * (N * N) + 32 * N := by ring
      have hnum : 17 * M' + 20 * N + 3 ≤ 16 * (N + 1) * L * N := by
        have hNsq : 2 ≤ N * N := by nlinarith
        omega
      exact Nat.div_le_of_le_mul hnum

/-- Static-DFS online driver used as the sparse-regime fallback inside `dynamicDFSRun`. -/
noncomputable def staticDFSRun (G : DynGraph U) :
    List (GraphUpdate U) → List (DynamicDFSSol U × ℕ)
  | [] => []
  | op :: rest =>
      let G' := applyUpdate G op
      let (T, steps) := staticDFS G'
      (⟨G', T⟩, steps) :: staticDFSRun G' rest

theorem staticDFSRun_length (G : DynGraph U) (ops : List (GraphUpdate U)) :
    (staticDFSRun G ops).length = ops.length := by
  induction ops generalizing G with
  | nil => rfl
  | cons op rest ih =>
    dsimp only [staticDFSRun]
    simp [ih]

private lemma staticDFSRun_spec (N M : ℕ) (G₀ : DynGraph U) (ops : List (GraphUpdate U))
    (hInv : ∀ k ≤ ops.length,
      let Gk := applyUpdates G₀ (ops.take k)
      Gk.verts.card ≤ N ∧ Gk.edgeCount ≤ M) :
    let M' := min M (N * (N - 1) / 2)
    ∀ i (hi : i < ops.length),
      let G_next := applyUpdates G₀ (ops.take (i + 1))
      let (sol, steps) := (staticDFSRun G₀ ops)[i]'(by rw [staticDFSRun_length]; exact hi)
      (∃ hEq : sol.1 = G_next, (augmentGraph G_next.toSimpleGraph).IsDFSTreeAt (hEq ▸ sol.2) none) ∧
      steps ≤ 2 * M' + 3 * N + 1 := by
  intro M'
  induction ops generalizing G₀ with
  | nil =>
    intro i hi; simp at hi
  | cons op rest ih =>
    intro i hi
    have hInv1 := hInv 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, applyUpdates_cons, applyUpdates_nil] at hInv1
    have hrest_inv : ∀ k ≤ rest.length,
        let Gk := applyUpdates (applyUpdate G₀ op) (rest.take k)
        Gk.verts.card ≤ N ∧ Gk.edgeCount ≤ M := by
      intro k hk
      simpa [List.take_succ_cons, applyUpdates_cons] using hInv (k + 1) (by simp; omega)
    dsimp only [staticDFSRun]
    cases i with
    | zero =>
      change (∃ hEq : (applyUpdate G₀ op) = applyUpdates G₀ (List.take 1 (op :: rest)),
        (augmentGraph (applyUpdates G₀ (List.take 1 (op :: rest))).toSimpleGraph).IsDFSTreeAt
          (hEq ▸ (staticDFS (applyUpdate G₀ op)).1) none) ∧
        (staticDFS (applyUpdate G₀ op)).2 ≤ 2 * M' + 3 * N + 1
      have hs := staticDFS_spec (applyUpdate G₀ op)
      have hM' : (applyUpdate G₀ op).edgeCount ≤ min M (N * (N - 1) / 2) := by
        refine le_min hInv1.2 (le_trans (applyUpdate G₀ op).edgeCount_le ?_)
        exact Nat.div_le_div_right (Nat.mul_le_mul hInv1.1 (Nat.sub_le_sub_right hInv1.1 1))
      refine ⟨⟨rfl, hs.1⟩, ?_⟩
      dsimp only [M'] at hs ⊢
      omega
    | succ j =>
      exact ih (applyUpdate G₀ op) hrest_inv j (by simp at hi; omega)

/-- Online fully dynamic DFS driver (`thm:dynamic`, `main.tex:419-423`): uses two-copy overlapped
periodic rebuilding on `dynamicDFSBatchDS U N M`, or switches to `staticDFSRun` when the static
`O(M + N)` bound is smaller. Returns `(initSteps, perUpdateResults)`. -/
noncomputable def dynamicDFSRun (N M : ℕ) (G₀ : DynGraph U) (ops : List (GraphUpdate U)) :
    ℕ × List (DynamicDFSSol U × ℕ) :=
  let bds := dynamicDFSBatchDS U N M
  let M' := min M (N * (N - 1) / 2)
  if 2 * M' + 3 * N + 1 ≤ 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2 then
    (0, staticDFSRun G₀ ops)
  else
    let (st₀, initSteps) := overlappedInit bds G₀
    (initSteps, (overlappedRun bds st₀ ops).2)

theorem dynamicDFSRun_length (N M : ℕ) (G₀ : DynGraph U) (ops : List (GraphUpdate U)) :
    (dynamicDFSRun N M G₀ ops).2.length = ops.length := by
  unfold dynamicDFSRun
  dsimp only
  split_ifs
  · exact staticDFSRun_length G₀ ops
  · exact overlappedRun_length _ _ ops

/-- **Pure overlapped periodic rebuilding DFS theorem**: applying
`lemma_overlapped_periodic_rebuilding` directly to `dynamicDFSBatchDS U N M` gives `O(M + N)` space
and preprocessing and worst-case update time
`≤ 4 √(fg) + h + 2 = O(√((M + N) N log N) + N log² N)`. -/
theorem theorem_dynamic_dfs_overlapped (N M : ℕ) (G₀ : DynGraph U) (ops : List (GraphUpdate U))
    (hInv : ∀ k ≤ ops.length,
      let Gk := applyUpdates G₀ (ops.take k)
      Gk.verts.card ≤ N ∧ Gk.edgeCount ≤ M) :
    let bds := dynamicDFSBatchDS U N M
    let M' := min M (N * (N - 1) / 2)
    let L := Nat.log 2 (N + 1) + 2
    let initRes := overlappedInit bds G₀
    let results := (overlappedRun bds initRes.1 ops).2
    initRes.1.currDS.wordSize ≤ 7 * M' + 8 * N + 1 ∧
    initRes.2 ≤ 17 * M' + 20 * N + 3 ∧
    results.length = ops.length ∧
    ∀ i (hi : i < ops.length),
      let G_next := applyUpdates G₀ (ops.take (i + 1))
      let (sol, steps) := results[i]'(by rw [overlappedRun_length]; exact hi)
      (∃ hEq : sol.1 = G_next, (augmentGraph G_next.toSimpleGraph).IsDFSTreeAt (hEq ▸ sol.2) none) ∧
      steps ≤ 4 * Nat.sqrt ((17 * M' + 20 * N + 3) * (16 * (N + 1) * L)) +
        12 * (N + 1) * L ^ 2 + 2 := by
  intro bds M' L
  have hg : 1 ≤ bds.g := by
    dsimp only [bds, dynamicDFSBatchDS]
    have h1 : 1 ≤ N + 1 := by omega
    have h2 : 2 ≤ Nat.log 2 (N + 1) + 2 := by omega
    have hpos : 0 < 16 * (N + 1) * (Nat.log 2 (N + 1) + 2) := by positivity
    omega
  have hfg : bds.f / bds.g ≤ N := dynamicDFSBatchDS_f_div_g_le N M
  have hmax : 2 * Nat.sqrt N ≤ bds.maxBatch := by
    dsimp only [bds, dynamicDFSBatchDS]
    have hsq : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    omega
  have hlem := lemma_overlapped_periodic_rebuilding bds N hg hfg hmax G₀ ops hInv
  have hInv0 := hInv 0 (Nat.zero_le _)
  simp only [List.take_zero, applyUpdates_nil] at hInv0
  have hword : (overlappedInit bds G₀).1.currDS.wordSize ≤ 7 * M' + 8 * N + 1 := by
    have hw := (overlappedInit bds G₀).1.currDS.wordSize_le
    have hG0 : (overlappedInit bds G₀).1.currDS.G = G₀ := buildDynamicBase_G G₀
    rw [hG0] at hw
    have hM' : G₀.edgeCount ≤ M' := by
      refine le_min hInv0.2 (le_trans G₀.edgeCount_le ?_)
      exact Nat.div_le_div_right (Nat.mul_le_mul hInv0.1 (Nat.sub_le_sub_right hInv0.1 1))
    omega
  exact ⟨hword, hlem.1, hlem.2.1, hlem.2.2⟩

/-- **Repaired Theorem `thm:dynamic` (`main.tex:419-423`, unconditional)**: any dynamic undirected
graph with `≤ N` vertices and `≤ M` edges throughout an online sequence of vertex/edge insertions
and deletions can be preprocessed in `≤ 17 M' + 20 N + 3 = O(M + N)` time using `O(M + N)` words,
and maintains a valid super-root DFS tree (hence DFS forest, and DFS tree whenever connected) after
every online update in worst-case time
`≤ min (2 M' + 3 N + 1) (4 √((17 M' + 20 N + 3)(16 (N + 1) L)) + 12 (N + 1) L² + 2)`
`= O(min(M + N, √((M + N) N log N) + N log² N))`. -/
theorem theorem_dynamic_dfs_unconditional (N M : ℕ) (G₀ : DynGraph U)
    (ops : List (GraphUpdate U))
    (hInv : ∀ k ≤ ops.length,
      let Gk := applyUpdates G₀ (ops.take k)
      Gk.verts.card ≤ N ∧ Gk.edgeCount ≤ M) :
    let M' := min M (N * (N - 1) / 2)
    let L := Nat.log 2 (N + 1) + 2
    let run := dynamicDFSRun N M G₀ ops
    run.1 ≤ 17 * M' + 20 * N + 3 ∧
    run.2.length = ops.length ∧
    ∀ i (hi : i < ops.length),
      let G_next := applyUpdates G₀ (ops.take (i + 1))
      let (sol, steps) := run.2[i]'(by rw [dynamicDFSRun_length]; exact hi)
      (∃ hEq : sol.1 = G_next, (augmentGraph G_next.toSimpleGraph).IsDFSTreeAt (hEq ▸ sol.2) none) ∧
      steps ≤ min (2 * M' + 3 * N + 1)
        (4 * Nat.sqrt ((17 * M' + 20 * N + 3) * (16 * (N + 1) * L)) +
          12 * (N + 1) * L ^ 2 + 2) := by
  intro M' L
  set bds := dynamicDFSBatchDS U N M
  by_cases hsp : 2 * M' + 3 * N + 1 ≤ 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2
  · have hrun_eq : dynamicDFSRun N M G₀ ops = (0, staticDFSRun G₀ ops) := by
      unfold dynamicDFSRun; dsimp only; split_ifs; · rfl
      · contradiction
    refine ⟨by rw [hrun_eq]; exact Nat.zero_le _, dynamicDFSRun_length N M G₀ ops, fun i hi ↦ ?_⟩
    have hsi := staticDFSRun_spec N M G₀ ops hInv i hi
    have hidx : (dynamicDFSRun N M G₀ ops).2[i]'(by rw [dynamicDFSRun_length]; exact hi) =
        (staticDFSRun G₀ ops)[i]'(by rw [staticDFSRun_length]; exact hi) := by
      congr 1; exact congrArg Prod.snd hrun_eq
    rw [hidx]
    exact ⟨hsi.1, le_min hsi.2 (le_trans hsi.2 hsp)⟩
  · have hrun_eq : dynamicDFSRun N M G₀ ops =
        ((overlappedInit bds G₀).2, (overlappedRun bds (overlappedInit bds G₀).1 ops).2) := by
      unfold dynamicDFSRun; dsimp only; split_ifs; · contradiction
      · rfl
    have hov := theorem_dynamic_dfs_overlapped N M G₀ ops hInv
    refine ⟨by rw [hrun_eq]; exact hov.2.1, dynamicDFSRun_length N M G₀ ops, fun i hi ↦ ?_⟩
    have hovi := hov.2.2.2 i hi
    have hidx : (dynamicDFSRun N M G₀ ops).2[i]'(by rw [dynamicDFSRun_length]; exact hi) =
        (overlappedRun bds (overlappedInit bds G₀).1 ops).2[i]'(by
          rw [overlappedRun_length]; exact hi) := by
      congr 1; exact congrArg Prod.snd hrun_eq
    rw [hidx]
    have hlt : 4 * Nat.sqrt (bds.f * bds.g) + bds.h + 2 < 2 * M' + 3 * N + 1 := Nat.lt_of_not_ge hsp
    exact ⟨hovi.1, le_min (le_trans hovi.2 (Nat.le_of_lt hlt)) hovi.2⟩

/-- **Sharp `O(√(M N log N))` regime for Theorem `thm:dynamic`** (`main.tex:417-423`): whenever
either `M' ≥ (N + 1) (log₂ (N + 1) + 2)³` (dense/moderate regime where `n log² n ≤ √(mn log n)`)
or `2 ≤ N` and `N - 1 ≤ M' ≤ (N + 1) (log₂ (N + 1) + 2)` (sparse connected regime via static DFS),
`dynamicDFSRun` achieves the exact `O(√(M' N log N))` worst-case update bound
`≤ 84 * Nat.sqrt (M' * (N + 1) * (Nat.log 2 (N + 1) + 2)) + 74`. -/
theorem theorem_dynamic_dfs_dense (N M : ℕ) (G₀ : DynGraph U)
    (ops : List (GraphUpdate U))
    (hInv : ∀ k ≤ ops.length,
      let Gk := applyUpdates G₀ (ops.take k)
      Gk.verts.card ≤ N ∧ Gk.edgeCount ≤ M)
    (hRegime :
      let M' := min M (N * (N - 1) / 2)
      let L := Nat.log 2 (N + 1) + 2
      (N + 1) * L ^ 3 ≤ M' ∨ (2 ≤ N ∧ N - 1 ≤ M' ∧ M' ≤ (N + 1) * L)) :
    let M' := min M (N * (N - 1) / 2)
    let L := Nat.log 2 (N + 1) + 2
    let run := dynamicDFSRun N M G₀ ops
    run.1 ≤ 17 * M' + 20 * N + 3 ∧
    run.2.length = ops.length ∧
    ∀ i (hi : i < ops.length),
      let G_next := applyUpdates G₀ (ops.take (i + 1))
      let (sol, steps) := run.2[i]'(by rw [dynamicDFSRun_length]; exact hi)
      (∃ hEq : sol.1 = G_next, (augmentGraph G_next.toSimpleGraph).IsDFSTreeAt (hEq ▸ sol.2) none) ∧
      steps ≤ 84 * Nat.sqrt (M' * (N + 1) * L) + 74 := by
  intro M' L
  have hunc := theorem_dynamic_dfs_unconditional N M G₀ ops hInv
  refine ⟨hunc.1, hunc.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hval, hsteps⟩ := hunc.2.2 i hi
  refine ⟨hval, ?_⟩
  set X := M' * (N + 1) * L
  have hL2 : 2 ≤ L := by omega
  rcases hRegime with hdense | ⟨hN2, hM_lo, hM_hi⟩
  · -- Dense/moderate regime: `(N + 1) * L^3 ≤ M'`
    have hsteps_ov := le_trans hsteps (min_le_right _ _)
    have hL3 : 8 ≤ L ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
    have h8N : 8 * (N + 1) ≤ M' := by
      calc 8 * (N + 1) = (N + 1) * 8 := by ring
        _ ≤ (N + 1) * L ^ 3 := Nat.mul_le_mul_left (N + 1) hL3
        _ ≤ M' := hdense
    have hf_le : 17 * M' + 20 * N + 3 ≤ 20 * M' := by omega
    have hfg_le : (17 * M' + 20 * N + 3) * (16 * (N + 1) * L) ≤ 18 ^ 2 * X := by
      calc (17 * M' + 20 * N + 3) * (16 * (N + 1) * L)
          ≤ (20 * M') * (16 * (N + 1) * L) := Nat.mul_le_mul_right _ hf_le
        _ = 320 * X := by dsimp only [X]; ring
        _ ≤ 18 ^ 2 * X := Nat.mul_le_mul_right X (by norm_num)
    have hsqrt_le : Nat.sqrt ((17 * M' + 20 * N + 3) * (16 * (N + 1) * L)) ≤
        18 * Nat.sqrt X + 18 := by
      have h1 : Nat.sqrt ((17 * M' + 20 * N + 3) * (16 * (N + 1) * L)) ≤
          Nat.sqrt (18 ^ 2 * X) := Nat.sqrt_le_sqrt hfg_le
      have h2 : Nat.sqrt (18 ^ 2 * X) < 18 * Nat.sqrt X + 18 := by
        apply Nat.sqrt_lt'.mpr
        have hlt := Nat.lt_succ_sqrt X
        calc 18 ^ 2 * X < 18 ^ 2 * ((Nat.sqrt X + 1) * (Nat.sqrt X + 1)) :=
              Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
          _ = (18 * Nat.sqrt X + 18) ^ 2 := by ring
      omega
    have hh_le : (N + 1) * L ^ 2 ≤ Nat.sqrt X := by
      apply Nat.le_sqrt.mpr
      calc ((N + 1) * L ^ 2) * ((N + 1) * L ^ 2)
          = ((N + 1) * L ^ 3) * ((N + 1) * L) := by ring
        _ ≤ M' * ((N + 1) * L) := Nat.mul_le_mul_right _ hdense
        _ = X := by dsimp only [X]; ring
    have h12 : 12 * (N + 1) * L ^ 2 = 12 * ((N + 1) * L ^ 2) := by ring
    dsimp only [M', L, X] at hsteps_ov hsqrt_le hh_le h12 ⊢
    omega
  · -- Sparse connected regime: `2 ≤ N ∧ N - 1 ≤ M' ∧ M' ≤ (N + 1) * L`
    have hsteps_sp := le_trans hsteps (min_le_left _ _)
    have hM_le_sq : M' ≤ Nat.sqrt X := by
      apply Nat.le_sqrt.mpr
      calc M' * M' ≤ M' * ((N + 1) * L) := Nat.mul_le_mul_left M' hM_hi
        _ = X := by dsimp only [X]; ring
    have hN_le : N ≤ 2 * M' := by omega
    omega

end FullyDynamicDFS

end Papers.arxiv_1810_01726
