module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.DynamicBlockInitInc
public import Papers.arxiv_1803_09675.DynamicBlockWrite
public import Papers.arxiv_1803_09675.DynamicBlockShrink

/-!
# In-Place Dynamical Initializable Arrays (Section 5, Theorem 11)

This module assembles the complete proof of **Theorem 11** (`\label{thm:dynArr}`, `main.tex`
L1720–1725; proof L1727–1809) of Kammer and Sajenko (`arXiv:1803.09675`): an in-place
dynamical initializable array supporting arbitrary logical lengths `n < 2 ^ w` on a `w`-bit
Word RAM with:

- **Exact functional fidelity** (`theorem11_dyn_init_array_impl` : `StateTransitionImpl`) against
  adversarial uninitialized memory for `initialize`, `read`, `write`, `increase`, and `shrink`;
- **Strict `O(1)` worst-case time** (`theorem11_dyn_init_array_worst_case`) for `initialize`,
  `read`, `write`, and `increase`;
- **`O(1)` amortized time** (`theorem11_dyn_init_array_amortized` : `Cslib.DataStructure.Amortized`)
  across all five operations including `shrink`;
- **In-place space** (`theorem11_in_place_space`): every auxiliary structure (`bv01`/`bv10`,
  version dictionary `M`, subgroup store `S`, and fusion trees) fits inside the free words of
  unwritten blocks (`dynAuxWordSpace st.blocks ≤ dynFreeBlocks st.blocks * dynBlockLayout.cU`),
  using only `O(1)` extra metadata words beyond the `n`-word array.

It also records formal witnesses for two source-prose clarifications in Section 5.3
(`read_minbound_direction_note` for `main.tex` L1634–1636 and
`purify_vprime_boundary_counterexample` for `main.tex` L1680–1690) and a concrete joint
non-vacuity execution witness (`theorem11_nonvacuity_witness`).

## Main definitions

* `DynInitArrayState`, `DynInitArrayState.empty`, `dynInitArrayExecStep`, `DynInitArrayExec`,
  `DynInitArrayRep`: full arbitrary-size in-place dynamic initializable array state and execution.

## Main results

* `theorem11_dyn_init_array_impl`: `StateTransitionImpl` correctness certificate for Theorem 11.
* `theorem11_dyn_init_array_worst_case`: strict `O(1)` worst-case time for `init`, `read`, `write`,
  `increase`.
* `theorem11_dyn_init_array_amortized`: `Cslib.DataStructure.Amortized` `O(1)` bound for all 5
  operations.
* `theorem11_in_place_space`: in-place auxiliary word-space bound.
* `read_minbound_direction_note`, `purify_vprime_boundary_counterexample`,
  `theorem11_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM Cslib.DataStructure

/-! ## Section 1: Unified Block-Aligned Specification (`Cwc = 400`, `Cam = 3100`) -/

/-- Unified block-aligned correctness and `O(1)` amortized bound (`Cam = 3100`) across all five
operations of `dynBlockExecStep`. -/
theorem dynBlockExecStep_spec (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w)
    (o : DynBlockOp) (hrep : DynBlockRep w mb st) (hv : dynBlockValid w mb o) :
    let r := dynBlockExecStep w st o
    DynBlockRep w (dynBlockStep mb o).1 r.1 ∧
    r.2.1 = (dynBlockStep mb o).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 3100 + dynBlockPot w st := by
  cases o with
  | init N initv garbage =>
    obtain ⟨h1, h2, h3⟩ := dynBlockExecStep_init_spec w mb st N initv garbage hv
    exact ⟨h1, h2, by omega⟩
  | read i =>
    obtain ⟨h1, h2, h3⟩ := dynBlockExecStep_read_spec w mb st i hrep hv
    exact ⟨h1, h2, by omega⟩
  | write i x =>
    exact dynBlockExecStep_write_spec hrep hv.1 hv.2
  | increase Nnew garbage =>
    obtain ⟨h1, h2, h3⟩ := dynBlockExecStep_increase_spec w mb st Nnew garbage hrep hv
    exact ⟨h1, h2, by omega⟩
  | shrink Nnew =>
    obtain ⟨h1, h2, h3⟩ := dynBlockExecStep_shrink_spec hrep hv
    exact ⟨h1, h2, by omega⟩

/-! ## Section 2: Full Arbitrary-Size Dynamical Initializable Array (Theorem 11) -/

/-- Concrete in-place state of Theorem 11's dynamical initializable array over `w`-bit words
(block-aligned `DynBlockState w` + `< b` directly initialized tail words). -/
abbrev DynInitArrayState (w : ℕ) : Type := TailWrapped (DynBlockState w)

/-- Empty initial state (`size = 0`, potential `0`). -/
@[expose] def DynInitArrayState.empty (w : ℕ) : DynInitArrayState w :=
  { size := 0, initVal := 0, blocks := DynBlockState.empty w, tailMem := fun _ => 0 }

/-- Deterministic step function for Theorem 11's dynamical initializable array. -/
@[expose] def dynInitArrayExecStep (w : ℕ) (st : DynInitArrayState w)
    (o : DynInitArrayOp) : DynInitArrayState w × o.Result × ℕ :=
  tailWrappedStep (dynBlockExecStep w) st o

/-- Execution relation for Theorem 11's dynamical initializable array with Word-RAM step cost. -/
@[expose] def DynInitArrayExec (w : ℕ) :
    Execution (dynInitArraySpec w) (DynInitArrayState w) ℕ :=
  fun st o res st' cost => dynInitArrayExecStep w st o = (st', res, cost)

/-- Representation invariant linking `DynInitArrayModel` to `DynInitArrayState w`. -/
abbrev DynInitArrayRep (w : ℕ) : DynInitArrayModel → DynInitArrayState w → Prop :=
  TailWrappedRep w (DynBlockRep w)

/-- Combined lift bundle from `tailWrapped_lift` at `Cwc = 400`, `Cam = 3100`. -/
private theorem theorem11_lifted (w : ℕ) :
    (∀ m st (o : DynInitArrayOp), DynInitArrayRep w m st → dynInitArrayValid w m o →
      DynInitArrayRep w (dynInitArrayStep m o).1 (dynInitArrayExecStep w st o).1 ∧
      (dynInitArrayExecStep w st o).2.1 = (dynInitArrayStep m o).2) ∧
    (∀ m st (o : DynInitArrayOp), DynInitArrayRep w m st → dynInitArrayValid w m o →
      match o with
      | .shrink _ => True
      | _ => (dynInitArrayExecStep w st o).2.2 ≤
          (dynBlockLayout.b + 1) * 400 + dynBlockLayout.b + 1) ∧
    (∀ m st (o : DynInitArrayOp), DynInitArrayRep w m st → dynInitArrayValid w m o →
      (dynInitArrayExecStep w st o).2.2 +
          dynBlockPot w (dynInitArrayExecStep w st o).1.blocks ≤
        (dynBlockLayout.b + 1) * (3100 + 400) + dynBlockLayout.b + 1 +
          dynBlockPot w st.blocks) :=
  tailWrapped_lift (w := w) (Cwc := 400) (Cam := 3100)
    (dynBlockExecStep w) (DynBlockRep w) (dynBlockPot w)
    (fun mb s o hr hv =>
      let h := dynBlockExecStep_spec w mb s o hr hv
      ⟨h.1, h.2.1⟩)
    (fun _ s o _ _ => dynBlockExecStep_wc_le w s o)
    (fun mb s o hr hv => (dynBlockExecStep_spec w mb s o hr hv).2.2)

/-- **Theorem 11 (Empty State)**: `DynInitArrayState.empty w` represents the empty array with zero
potential for every word width `w : ℕ`. -/
theorem theorem11_empty_rep (w : ℕ) :
    DynInitArrayRep w ⟨0, 0, fun _ => 0⟩ (DynInitArrayState.empty w) ∧
    dynBlockPot w (DynInitArrayState.empty w).blocks = 0 := by
  have hem := dynBlockRep_empty w
  refine ⟨⟨rfl, rfl, Nat.two_pow_pos w, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ => Nat.two_pow_pos w,
      ⟨⟨0, 0, fun _ => 0⟩, by simp, rfl, fun _ h => by simp at h, hem⟩,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    dynBlockPot_of_fullInit hem rfl⟩

/-- **Theorem 11 (`StateTransitionImpl`)**: `dynInitArrayExecStep w` faithfully implements
`dynInitArraySpec w` (supporting `initialize`, `read`, `write`, `increase`, and `shrink` over
arbitrary uninitialized memory). -/
def theorem11_dyn_init_array_impl (w : ℕ) :
    StateTransitionImpl (dynInitArraySpec w) (DynInitArrayExec w) where
  rep := DynInitArrayRep w
  total o _ _ :=
    ⟨(dynInitArrayExecStep w _ o).2.1, (dynInitArrayExecStep w _ o).1,
      (dynInitArrayExecStep w _ o).2.2, rfl⟩
  correct {m st o res st' cost} hr hv he := by
    obtain ⟨hrep', hres⟩ := (theorem11_lifted w).1 m st o hr hv
    simp only [DynInitArrayExec] at he
    have h1 : st' = (dynInitArrayExecStep w st o).1 := (Prod.mk.inj he).1.symm
    have h2 : res = (dynInitArrayExecStep w st o).2.1 :=
      (Prod.mk.inj (Prod.mk.inj he).2).1.symm
    refine ⟨(dynInitArrayStep m o).1, ?_, h1 ▸ hrep'⟩
    exact Prod.ext rfl (h2.trans hres)

/-- **Theorem 11 (Strict `O(1)` Worst-Case Time)**: `initialize`, `read`, `write`, and `increase`
run in strict `O(1)` worst-case Word-RAM time (`≤ (b + 1) * 400 + b + 1 = 1642897` steps,
independent of `n` and `w`). -/
theorem theorem11_dyn_init_array_worst_case (w : ℕ) :
    ∀ {m : DynInitArrayModel} {st : DynInitArrayState w} {o : DynInitArrayOp}
      {res : o.Result} {st' : DynInitArrayState w} {cost : ℕ},
      DynInitArrayRep w m st → dynInitArrayValid w m o →
      DynInitArrayExec w st o res st' cost →
      match o with
      | .shrink _ => True
      | _ => cost ≤ (dynBlockLayout.b + 1) * 400 + dynBlockLayout.b + 1 := by
  intro m st o res st' cost hr hv he
  have hwc := (theorem11_lifted w).2.1 m st o hr hv
  simp only [DynInitArrayExec] at he
  have hc : cost = (dynInitArrayExecStep w st o).2.2 :=
    (Prod.mk.inj (Prod.mk.inj he).2).2.symm
  cases o with
  | shrink _ => trivial
  | _ => exact hc ▸ hwc

/-- **Theorem 11 (`Cslib.DataStructure.Amortized`)**: all five operations (`initialize`, `read`,
`write`, `increase`, and `shrink`) run in `O(1)` amortized Word-RAM time
(`≤ (b + 1) * 3500 + b + 1` per operation) with potential `Φ(st) = dynBlockPot w st.blocks`. -/
theorem theorem11_dyn_init_array_amortized (w : ℕ) :
    Amortized (theorem11_dyn_init_array_impl w) id
      (fun _ st => dynBlockPot w st.blocks)
      (fun _ _ => (dynBlockLayout.b + 1) * (3100 + 400) + dynBlockLayout.b + 1) := by
  refine Amortized.ofFn fun {m st o res st' cost} hr hv he => ?_
  have ham := (theorem11_lifted w).2.2 m st o hr hv
  simp only [DynInitArrayExec] at he
  have h1 : st' = (dynInitArrayExecStep w st o).1 := (Prod.mk.inj he).1.symm
  have h2 : cost = (dynInitArrayExecStep w st o).2.2 :=
    (Prod.mk.inj (Prod.mk.inj he).2).2.symm
  dsimp only [id]
  rw [h1, h2]
  exact ham

/-- **Theorem 11 (In-Place Auxiliary Space)**: at every valid represented state, the total word
footprint of all auxiliary data structures (`bv01`/`bv10`, version dictionary `M`, subgroup store
`S`, and dynamic fusion trees) fits completely inside the free words of the unwritten blocks
(`dynAuxWordSpace st.blocks ≤ dynFreeBlocks st.blocks * dynBlockLayout.cU`). -/
theorem theorem11_in_place_space (w : ℕ) {m : DynInitArrayModel} {st : DynInitArrayState w}
    (hrep : DynInitArrayRep w m st) :
    dynAuxWordSpace st.blocks ≤ dynFreeBlocks st.blocks * dynBlockLayout.cU := by
  obtain ⟨_, _, _, _, _, ⟨mb, _, _, _, hrepB⟩, _⟩ := hrep
  exact dynBlockRep_space hrepB

/-! ## Section 3: Section 5.3 Formalization-Note Witnesses -/

/-- Witness for `main.tex` L1634–1636 (`read(i)`): the prose prints "return `initv` if
`M.minbound(v)` returned a boundary that is larger than the block position `B`", inverting the
inequality used in `write(i, x)` (`main.tex` L1653: `M.minbound(v) ≥ B`) and Corollary 10
(`main.tex` L1460). On a valid chain at block `B = 10` under `minbound(v) = 100`, `10 < 100`
(`isValidChain = true`), yet the literal condition `100 > 10` would wrongly discard the entry. -/
theorem read_minbound_direction_note :
    let st0 := VerDictState.empty 3 16
    let st1 := (verDictStep 3 16 st0 (.add 100)).1
    st1.minbound 0 = 100 ∧
    (verDictStep 3 16 st1 (.isValidChain 0 10)).2.1 = true ∧
    10 < st1.minbound 0 := by
  have h0 : VerDictRep 3 16 [] (VerDictState.empty 3 16) := verDictRep_empty 3 16
  have h1 := (verDictStep_rep 3 16 (by decide) h0 (.add 100) (by simp)).1
  have hmb : (verDictStep 3 16 (VerDictState.empty 3 16) (.add 100)).1.minbound 0 = 100 :=
    verDictRep_minbound_eq (by decide) h1 (by decide)
  have hvc := (corollary10_valid_chain 3 16 (by decide) h1).2.1 0 (by decide) 10
  refine ⟨hmb, ?_, by omega⟩
  simpa using hvc.1

/-- Witness for `main.tex` L1680–1690 (`purify(n_new)`): the prose describes cleaning only
versions `v' + 1 .. v` and relinking their surviving subgroups into `v'`, omitting both (a)
cleaning invalid chains in version `v'` itself and (b) updating `M[v']` to `N_new`.
On a 2-version dictionary `bounds = [10, 50]` (`v' = 0, v = 1`, current size `N_new = 50`):
- A valid version-`1` chain at `B_u = 30 < 50` becomes **false** (`¬(30 ≤ 10)`) if relinked into
  version `0` without updating `M[0]` to `50`.
- Conversely, an already-invalid version-`0` chain at `B_u = 20 > 10` becomes **true** (`20 ≤ 50`)
  if `M[0]` is updated to `50` without first cleaning version `0`.
Our `purifyState` cleans `v'` together with `v' + 1 .. v` and refreshes `M[v'] := N_new`, avoiding
both hazards. -/
theorem purify_vprime_boundary_counterexample :
    let st0 := VerDictState.empty 3 16
    let st1 := (verDictStep 3 16 st0 (.add 10)).1
    let st2 := (verDictStep 3 16 st1 (.add 50)).1
    let stRefresh := (verDictStep 3 16 st0 (.add 50)).1
    (verDictStep 3 16 st2 (.isValidChain 1 30)).2.1 = true ∧
    (verDictStep 3 16 st2 (.isValidChain 0 30)).2.1 = false ∧
    (verDictStep 3 16 st2 (.isValidChain 0 20)).2.1 = false ∧
    (verDictStep 3 16 stRefresh (.isValidChain 0 20)).2.1 = true := by
  have h0 : VerDictRep 3 16 [] (VerDictState.empty 3 16) := verDictRep_empty 3 16
  have h1 := (verDictStep_rep 3 16 (by decide) h0 (.add 10) (by simp)).1
  have h2 := (verDictStep_rep 3 16 (by decide) h1 (.add 50) (by simp)).1
  have hR := (verDictStep_rep 3 16 (by decide) h0 (.add 50) (by simp)).1
  have hc2 := (corollary10_valid_chain 3 16 (by decide) h2).2.1
  have hcR := (corollary10_valid_chain 3 16 (by decide) hR).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (hc2 1 (by decide) 30).1
  · simpa using (hc2 0 (by decide) 30).1
  · simpa using (hc2 0 (by decide) 20).1
  · simpa using (hcR 0 (by decide) 20).1

/-! ## Section 4: Concrete Joint Non-Vacuity Witness for Theorem 11 -/

/-- Helper extracting post-representation and exact output from `theorem11_dyn_init_array_impl`. -/
private theorem execStep_rep {w : ℕ} {m : DynInitArrayModel} {st : DynInitArrayState w}
    (hr : DynInitArrayRep w m st) (o : DynInitArrayOp) (hv : dynInitArrayValid w m o) :
    DynInitArrayRep w (dynInitArrayStep m o).1 (dynInitArrayExecStep w st o).1 ∧
    (dynInitArrayExecStep w st o).2.1 = (dynInitArrayStep m o).2 :=
  (theorem11_lifted w).1 m st o hr hv

/-- Concrete joint non-vacuity witness for Theorem 11 (`w = 16`, adversarial nonzero garbage):
exercises `initialize` (multi-block + non-empty tail), `write` (block 0, unwritten block 1, and
tail), `read`, `increase` (new adversarial garbage), `shrink` (cutting across a block boundary into
the tail), and re-`increase` (verifying discarded positions return `initv = 7` rather than stale
values or garbage), together with the in-place space bound. -/
theorem theorem11_nonvacuity_witness :
    let g1 : ℕ → ℕ := fun a => (a * 37 + 99) % 2 ^ 16
    let g2 : ℕ → ℕ := fun a => (a * 53 + 17) % 2 ^ 16
    let g3 : ℕ → ℕ := fun a => (a * 71 + 203) % 2 ^ 16
    let s0 := DynInitArrayState.empty 16
    let s1 := (dynInitArrayExecStep 16 s0 (.init 8200 7 g1)).1
    let s2 := (dynInitArrayExecStep 16 s1 (.write 100 42)).1
    let s3 := (dynInitArrayExecStep 16 s2 (.write 5000 123)).1
    let s4 := (dynInitArrayExecStep 16 s3 (.write 8195 99)).1
    let s5 := (dynInitArrayExecStep 16 s4 (.increase 12300 g2)).1
    let s6 := (dynInitArrayExecStep 16 s5 (.shrink 5050)).1
    let s7 := (dynInitArrayExecStep 16 s6 (.increase 9000 g3)).1
    (dynInitArrayExecStep 16 s4 (.read 100)).2.1 = 42 ∧
    (dynInitArrayExecStep 16 s4 (.read 5000)).2.1 = 123 ∧
    (dynInitArrayExecStep 16 s4 (.read 8195)).2.1 = 99 ∧
    (dynInitArrayExecStep 16 s4 (.read 200)).2.1 = 7 ∧
    (dynInitArrayExecStep 16 s5 (.read 10000)).2.1 = 7 ∧
    (dynInitArrayExecStep 16 s6 (.read 100)).2.1 = 42 ∧
    (dynInitArrayExecStep 16 s6 (.read 5000)).2.1 = 123 ∧
    (dynInitArrayExecStep 16 s7 (.read 5000)).2.1 = 123 ∧
    (dynInitArrayExecStep 16 s7 (.read 6000)).2.1 = 7 ∧
    dynAuxWordSpace s7.blocks ≤ dynFreeBlocks s7.blocks * dynBlockLayout.cU := by
  let g1 : ℕ → ℕ := fun a => (a * 37 + 99) % 2 ^ 16
  let g2 : ℕ → ℕ := fun a => (a * 53 + 17) % 2 ^ 16
  let g3 : ℕ → ℕ := fun a => (a * 71 + 203) % 2 ^ 16
  have hg1 : ∀ a, g1 a < 2 ^ 16 := fun _ => Nat.mod_lt _ (by decide)
  have hg2 : ∀ a, g2 a < 2 ^ 16 := fun _ => Nat.mod_lt _ (by decide)
  have hg3 : ∀ a, g3 a < 2 ^ 16 := fun _ => Nat.mod_lt _ (by decide)
  have hr0 := (theorem11_empty_rep 16).1
  set m0 : DynInitArrayModel := ⟨0, 0, fun _ => 0⟩
  set s0 := DynInitArrayState.empty 16
  have h1 := execStep_rep hr0 (.init 8200 7 g1) ⟨by decide, by decide, hg1⟩
  set m1 := (dynInitArrayStep m0 (.init 8200 7 g1)).1
  set s1 := (dynInitArrayExecStep 16 s0 (.init 8200 7 g1)).1
  have h2 := execStep_rep h1.1 (.write 100 42) ⟨by decide, by decide⟩
  set m2 := (dynInitArrayStep m1 (.write 100 42)).1
  set s2 := (dynInitArrayExecStep 16 s1 (.write 100 42)).1
  have h3 := execStep_rep h2.1 (.write 5000 123) ⟨by decide, by decide⟩
  set m3 := (dynInitArrayStep m2 (.write 5000 123)).1
  set s3 := (dynInitArrayExecStep 16 s2 (.write 5000 123)).1
  have h4 := execStep_rep h3.1 (.write 8195 99) ⟨by decide, by decide⟩
  set m4 := (dynInitArrayStep m3 (.write 8195 99)).1
  set s4 := (dynInitArrayExecStep 16 s3 (.write 8195 99)).1
  have h5 := execStep_rep h4.1 (.increase 12300 g2) ⟨by decide, by decide, hg2⟩
  set m5 := (dynInitArrayStep m4 (.increase 12300 g2)).1
  set s5 := (dynInitArrayExecStep 16 s4 (.increase 12300 g2)).1
  have h6 := execStep_rep h5.1 (.shrink 5050)
    (by simp [m5, m4, m3, m2, m1])
  set m6 := (dynInitArrayStep m5 (.shrink 5050)).1
  set s6 := (dynInitArrayExecStep 16 s5 (.shrink 5050)).1
  have h7 := execStep_rep h6.1 (.increase 9000 g3) ⟨by decide, by decide, hg3⟩
  set m7 := (dynInitArrayStep m6 (.increase 9000 g3)).1
  set s7 := (dynInitArrayExecStep 16 s6 (.increase 9000 g3)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, theorem11_in_place_space 16 h7.1⟩
  · rw [(execStep_rep h4.1 (.read 100)
      (by simp [m4, m3, m2, m1])).2]
    simp [m4, m3, m2, m1]
  · rw [(execStep_rep h4.1 (.read 5000)
      (by simp [m4, m3, m2, m1])).2]
    simp [m4, m3, m2, m1]
  · rw [(execStep_rep h4.1 (.read 8195)
      (by simp [m4, m3, m2, m1])).2]
    simp [m4, m3, m2, m1]
  · rw [(execStep_rep h4.1 (.read 200)
      (by simp [m4, m3, m2, m1])).2]
    simp [m4, m3, m2, m1]
  · rw [(execStep_rep h5.1 (.read 10000)
      (by simp [m5, m4, m3, m2, m1])).2]
    simp [m5, m4, m3, m2, m1]
  · rw [(execStep_rep h6.1 (.read 100)
      (by simp [m6, m5, m4, m3, m2, m1])).2]
    simp [m6, m5, m4, m3, m2, m1]
  · rw [(execStep_rep h6.1 (.read 5000)
      (by simp [m6, m5, m4, m3, m2, m1])).2]
    simp [m6, m5, m4, m3, m2, m1]
  · rw [(execStep_rep h7.1 (.read 5000)
      (by simp [m7, m6, m5, m4, m3, m2, m1])).2]
    simp [m7, m6, m5, m4, m3, m2, m1]
  · rw [(execStep_rep h7.1 (.read 6000)
      (by simp [m7, m6, m5, m4, m3, m2, m1])).2]
    simp [m7, m6, m5, m4, m3, m2, m1]

end Papers.arxiv_1803_09675
