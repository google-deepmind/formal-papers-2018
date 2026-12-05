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

public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Papers.arxiv_1803_09675.BlockChaining

/-!
# In-Place Initializable Arrays (Definition 1)

This module formalizes Definition 1 (`\label{def:init-array}`) of Kammer and Sajenko
(`arXiv:1803.09675`, Section 2) and wraps the generalized block-chaining engine from
`BlockChaining` as `Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Bound`
certificates for both block-divisible length `N * b` and arbitrary length `n : ℕ`.

## Main definitions

* `InitArrayOp`, `initArrayStep`, `initArrayValid`, `initArraySpec`: Definition 1
  (`def:init-array`), initializable array over an arbitrary universe `Z ⊆ ℕ`.
* `BlockLayout.initArrayImpl`, `GeneralInitArrayState`, `generalInitArrayImpl`:
  `StateTransitionImpl` realizations on arbitrary uninitialized memory.

## Main results

* `BlockLayout.initArrayBound`, `katohGoto_initArrayBound`, `generalInitArrayBound`:
  `Cslib.DataStructure.Bound` worst-case constant-time (`≤ 5 * b + 6` accesses) certificates.
* `initArray_nonvacuity_witness`: concrete non-degenerate execution witness on `n = 11, b = 3`
  starting from adversarial nonzero memory.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM Cslib.DataStructure

/-! ## Section 1: Definition 1 (`def:init-array`) -/

/-- Operations of an initializable array (Definition 1, `def:init-array`). -/
inductive InitArrayOp where
  /-- Read the `i`-th element of the array. -/
  | read (i : ℕ)
  /-- Set the `i`-th element of the array to `x`. -/
  | write (i x : ℕ)
  /-- Set all elements of the array to `initv := x`. -/
  | init (x : ℕ)
  deriving DecidableEq, Repr

/-- Return type of each initializable-array operation. -/
abbrev InitArrayOp.Result : InitArrayOp → Type
  | .read _ => ℕ
  | .write _ _ => Unit
  | .init _ => Unit

/-- Abstract transition function for an `n`-element initializable array. -/
@[expose] def initArrayStep (n : ℕ) (arr : Fin n → ℕ) :
    (o : InitArrayOp) → (Fin n → ℕ) × o.Result
  | .read i => (arr, if h : i < n then arr ⟨i, h⟩ else 0)
  | .write i x => (fun j => if j.val = i then x else arr j, ())
  | .init x => (fun _ => x, ())

/-- Admissibility of initializable-array operations over universe `Z ⊆ ℕ`. -/
@[expose] def initArrayValid (n : ℕ) (Z : Set ℕ) (_arr : Fin n → ℕ) : InitArrayOp → Prop
  | .read i => i < n
  | .write i x => i < n ∧ x ∈ Z
  | .init x => x ∈ Z

/-- Abstract state-transition specification of an `n`-element initializable array over universe
`Z ⊆ ℕ` (Definition 1, `def:init-array`). -/
abbrev initArraySpec (n : ℕ) (Z : Set ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := Fin n → ℕ) (Op := InitArrayOp)
    (Result := InitArrayOp.Result) (initArrayStep n) (initArrayValid n Z)

/-- Reading a valid index returns the stored element without changing the state. -/
theorem initArrayStep_read {n i : ℕ} (arr : Fin n → ℕ) (hi : i < n) :
    initArrayStep n arr (.read i) = (arr, arr ⟨i, hi⟩) := by
  simp [initArrayStep, hi]

/-- Writing updates only the target index. -/
theorem initArrayStep_write {n i x : ℕ} (arr : Fin n → ℕ) (j : Fin n) :
    (initArrayStep n arr (.write i x)).1 j = if j.val = i then x else arr j := rfl

/-- Initializing sets every element to `x`. -/
theorem initArrayStep_init {n x : ℕ} (arr : Fin n → ℕ) (j : Fin n) :
    (initArrayStep n arr (.init x)).1 j = x := rfl

/-- Valid operations preserve membership of every array entry in the universe `Z`. -/
theorem initArrayStep_mem_universe {n : ℕ} {Z : Set ℕ} {arr : Fin n → ℕ} {o : InitArrayOp}
    (harr : ∀ j, arr j ∈ Z) (hv : initArrayValid n Z arr o) :
    ∀ j, (initArrayStep n arr o).1 j ∈ Z := by
  cases o with
  | read i => exact harr
  | write i x =>
    intro j
    dsimp [initArrayStep]
    split_ifs
    · exact hv.2
    · exact harr j
  | init x =>
    intro _
    exact hv

/-! ## Section 2: `StateTransitionImpl` and `Bound` for Block-Divisible Length `N * b` -/

namespace BlockLayout

variable (L : BlockLayout)

/-- Step function for `BlockChainedState` implementing `initArraySpec (N * L.b) Z`. -/
def execStep (N : ℕ) (s : BlockChainedState) :
    (o : InitArrayOp) → BlockChainedState × o.Result × ℕ
  | .read i =>
    let r := L.read s i
    (s, r.1, r.2)
  | .write i x =>
    let w := L.write s i x
    (w.1, (), w.2)
  | .init x =>
    let r := BlockChainedState.init N x s.mem
    (r.1, (), r.2)

/-- Execution relation for `BlockChainedState` with exact memory-access trace cost. -/
def Exec (N : ℕ) (Z : Set ℕ) : Execution (initArraySpec (N * L.b) Z) BlockChainedState ℕ :=
  fun s o res s' cost => L.execStep N s o = (s', res, cost)

/-- Representation invariant linking an abstract array `arr : Fin (N * L.b) → ℕ` to a concrete
`BlockChainedState`. -/
def Rep (N : ℕ) (arr : Fin (N * L.b) → ℕ) (s : BlockChainedState) : Prop :=
  s.numBlocks = N ∧ s.Valid ∧ ∀ i : Fin (N * L.b), L.view s i.val = arr i

/-- `StateTransitionImpl` certifying that `BlockChainedState` implements
`initArraySpec (N * L.b) Z`. -/
def initArrayImpl (N : ℕ) (Z : Set ℕ) :
    StateTransitionImpl (initArraySpec (N * L.b) Z) (L.Exec N Z) where
  rep := L.Rep N
  total o _ _ :=
    ⟨(L.execStep N _ o).2.1, (L.execStep N _ o).1, (L.execStep N _ o).2.2, rfl⟩
  correct {arr s o res s' cost} hr hv he := by
    obtain ⟨hN, hval, hview⟩ := hr
    cases o with
    | read i =>
      simp only [Exec, execStep, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hi : i < N * L.b := hv
      refine ⟨arr, ?_, hN, hval, hview⟩
      change (arr, (L.read s i).1) = initArrayStep (N * L.b) arr (.read i)
      simp [initArrayStep, hi, L.read_fst_eq_view, hview ⟨i, hi⟩]
    | write i x =>
      cases res
      simp only [Exec, execStep, Prod.mk.injEq] at he
      obtain ⟨rfl, _, rfl⟩ := he
      have hi : i < N * L.b := hv.1
      refine ⟨(initArrayStep (N * L.b) arr (.write i x)).1, rfl,
        (L.write_numBlocks s i x).trans hN, L.valid_write hval i x, fun j => ?_⟩
      rw [L.view_write hval (hN.symm ▸ hi) (hN.symm ▸ j.isLt), hview j]
      rfl
    | init x =>
      cases res
      simp only [Exec, execStep, Prod.mk.injEq] at he
      obtain ⟨rfl, _, rfl⟩ := he
      refine ⟨(initArrayStep (N * L.b) arr (.init x)).1, rfl,
        rfl, BlockChainedState.valid_init N x s.mem, fun j => L.view_init N x s.mem j.isLt⟩

/-- Worst-case constant-time bound (`≤ 5 * b + 6` accesses per operation) for `initArrayImpl`. -/
theorem initArrayBound (N : ℕ) (Z : Set ℕ) :
    Bound (L.initArrayImpl N Z) id (fun _ _ => 5 * L.b + 6) := by
  intro arr s o res s' cost _ _ he
  have hb := L.two_le_b
  cases o with
  | read i =>
    simp only [Exec, execStep, Prod.mk.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    have := L.read_cost_le s i
    dsimp only [id]; omega
  | write i x =>
    simp only [Exec, execStep, Prod.mk.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    exact L.write_cost_le s i x
  | init x =>
    simp only [Exec, execStep, Prod.mk.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    dsimp only [id]; simp only [BlockChainedState.init_cost]; omega

/-- Katoh-Goto (`b = 2`) in-place initializable array theorem: supports `read`, `write`, `init`
in worst-case `≤ 16` memory accesses using `2 * N` words plus 1 bit (`fullInit`). -/
theorem katohGoto_initArrayBound (N : ℕ) (Z : Set ℕ) :
    Bound (katohGoto.initArrayImpl N Z) id (fun _ _ => 16) :=
  katohGoto.initArrayBound N Z

end BlockLayout

/-! ## Section 3: Arbitrary Array Length `n` (Handling `n % b` Tail Words Separately) -/

/-- Wrapper handling arbitrary array length `n : ℕ` (Section 3, L553–555): the first
`(n / L.b) * L.b` words use `BlockChainedState`, and the remaining `n % L.b < L.b` tail words
live directly in `mem` at `[(n / L.b) * L.b, n)` and are eagerly initialized on `init` in
`O(b)` steps. -/
@[ext]
structure GeneralInitArrayState where
  /-- Logical length `n`. -/
  len : ℕ
  /-- Underlying block-chained array covering `[0, (n / b) * b)`. -/
  core : BlockChainedState

/-- Logical view of a general-length initializable array. -/
def generalView (L : BlockLayout) (s : GeneralInitArrayState) (i : ℕ) : ℕ :=
  if i < s.core.numBlocks * L.b then L.view s.core i else s.core.mem i

private def initTail (mem : ℕ → ℕ) (base rem x : ℕ) : ℕ → ℕ :=
  fun a => if base ≤ a ∧ a < base + rem then x else mem a

/-- Step function for `GeneralInitArrayState` over arbitrary length `n`. -/
def generalStep (L : BlockLayout) (n : ℕ) (s : GeneralInitArrayState) :
    (o : InitArrayOp) → GeneralInitArrayState × o.Result × ℕ
  | .read i =>
    if i < (n / L.b) * L.b then
      let r := L.read s.core i
      (s, r.1, r.2)
    else
      (s, s.core.mem i, 1)
  | .write i x =>
    if i < (n / L.b) * L.b then
      let w := L.write s.core i x
      ({ s with core := w.1 }, (), w.2)
    else
      ({ s with core := { s.core with mem := Function.update s.core.mem i x } }, (), 1)
  | .init x =>
    let base := (n / L.b) * L.b
    let rem := n % L.b
    let mem' := initTail s.core.mem base rem x
    let r := BlockChainedState.init (n / L.b) x mem'
    (⟨n, r.1⟩, (), 1 + rem)

/-- Execution relation for `GeneralInitArrayState`. -/
def GeneralExec (L : BlockLayout) (n : ℕ) (Z : Set ℕ) :
    Execution (initArraySpec n Z) GeneralInitArrayState ℕ :=
  fun s o res s' cost => generalStep L n s o = (s', res, cost)

/-- Representation invariant for arbitrary-length `GeneralInitArrayState`. -/
def GeneralRep (L : BlockLayout) (n : ℕ) (arr : Fin n → ℕ)
    (s : GeneralInitArrayState) : Prop :=
  s.len = n ∧ s.core.numBlocks = n / L.b ∧ s.core.Valid ∧
    ∀ i : Fin n, generalView L s i.val = arr i

/-- `StateTransitionImpl` for arbitrary length `n : ℕ` (not necessarily divisible by `b`). -/
def generalInitArrayImpl (L : BlockLayout) (n : ℕ) (Z : Set ℕ) :
    StateTransitionImpl (initArraySpec n Z) (GeneralExec L n Z) where
  rep := GeneralRep L n
  total o _ _ :=
    ⟨(generalStep L n _ o).2.1, (generalStep L n _ o).1, (generalStep L n _ o).2.2, rfl⟩
  correct {arr s o res s' cost} hr hv he := by
    obtain ⟨hlen, hN, hval, hview⟩ := hr
    cases o with
    | read i =>
      have hi : i < n := hv
      simp only [GeneralExec, generalStep] at he
      split_ifs at he with hlt
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨arr, ?_, hlen, hN, hval, hview⟩
        have hv' := hview ⟨i, hi⟩
        unfold generalView at hv'
        simp only [hN, hlt, ↓reduceIte] at hv'
        change (arr, (L.read s.core i).1) = initArrayStep n arr (.read i)
        simp [initArrayStep, hi, L.read_fst_eq_view, hv']
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨arr, ?_, hlen, hN, hval, hview⟩
        have hv' := hview ⟨i, hi⟩
        unfold generalView at hv'
        simp only [hN, hlt, ↓reduceIte] at hv'
        change (arr, s.core.mem i) = initArrayStep n arr (.read i)
        simp [initArrayStep, hi, hv']
    | write i x =>
      cases res
      have hi : i < n := hv.1
      simp only [GeneralExec, generalStep] at he
      split_ifs at he with hlt
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨(initArrayStep n arr (.write i x)).1, rfl,
          hlen, (L.write_numBlocks s.core i x).trans hN, L.valid_write hval i x, fun j => ?_⟩
        unfold generalView
        rw [L.write_numBlocks, hN]
        split_ifs with hjlt
        · rw [L.view_write hval (hN.symm ▸ hlt) (hN.symm ▸ hjlt)]
          have hvj := hview j
          unfold generalView at hvj
          simp only [hN, hjlt, ↓reduceIte] at hvj
          rw [hvj]; rfl
        · have hne : j.val ≠ i := by omega
          rw [L.write_mem_outside hval (hN.symm ▸ hlt) (by rw [hN]; omega)]
          have hvj := hview j
          unfold generalView at hvj
          simp only [hN, hjlt, ↓reduceIte] at hvj
          simp [initArrayStep, hne, hvj]
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, _, rfl⟩ := he
        refine ⟨(initArrayStep n arr (.write i x)).1, rfl, hlen, hN, hval, fun j => ?_⟩
        unfold generalView
        split_ifs with hjlt
        · have hjlt' : j.val < (n / L.b) * L.b := by rwa [← hN]
          have hne : j.val ≠ i := by omega
          have hvj := hview j
          unfold generalView at hvj
          simp only [hN, hjlt', ↓reduceIte] at hvj
          have hvc : L.view { s.core with mem := Function.update s.core.mem i x } j.val =
              L.view s.core j.val :=
            L.view_congr_below (s₁ := { s.core with mem := Function.update s.core.mem i x })
              (s₂ := s.core) rfl rfl rfl rfl
              (fun a ha => by
                have hne_a : a ≠ i := by rw [hN] at ha; omega
                exact Function.update_of_ne hne_a x s.core.mem)
              hjlt
          simp [initArrayStep, hne, hvc, hvj]
        · have hjlt' : ¬ j.val < (n / L.b) * L.b := by rwa [← hN]
          by_cases hji : j.val = i
          · simp [initArrayStep, hji]
          · have hvj := hview j
            unfold generalView at hvj
            simp only [hN, hjlt', ↓reduceIte] at hvj
            simp [initArrayStep, hji, hvj]
    | init x =>
      cases res
      simp only [GeneralExec, generalStep, Prod.mk.injEq] at he
      obtain ⟨rfl, _, rfl⟩ := he
      refine ⟨(initArrayStep n arr (.init x)).1, rfl,
        rfl, rfl, BlockChainedState.valid_init _ _ _, fun j => ?_⟩
      unfold generalView
      split_ifs with hjlt
      · exact L.view_init (n / L.b) x _ hjlt
      · unfold initTail at hjlt ⊢
        simp only [BlockChainedState.init_numBlocks, BlockChainedState.init_mem] at hjlt ⊢
        have hdiv : (n / L.b) * L.b + n % L.b = n := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod n L.b
        have hj1 : (n / L.b) * L.b ≤ j.val := by omega
        have hj2 : j.val < (n / L.b) * L.b + n % L.b := by omega
        simp [hj1, hj2, initArrayStep]

/-- Worst-case constant-time bound (`≤ 5 * b + 6` accesses per operation) for arbitrary length
`n : ℕ`. -/
theorem generalInitArrayBound (L : BlockLayout) (n : ℕ) (Z : Set ℕ) :
    Bound (generalInitArrayImpl L n Z) id (fun _ _ => 5 * L.b + 6) := by
  intro arr s o res s' cost _ _ he
  have hb := L.two_le_b
  cases o with
  | read i =>
    simp only [GeneralExec, generalStep] at he
    split_ifs at he
    · simp only [Prod.mk.injEq] at he; obtain ⟨_, _, rfl⟩ := he
      have := L.read_cost_le s.core i; dsimp only [id]; omega
    · simp only [Prod.mk.injEq] at he; obtain ⟨_, _, rfl⟩ := he
      dsimp only [id]; omega
  | write i x =>
    simp only [GeneralExec, generalStep] at he
    split_ifs at he
    · simp only [Prod.mk.injEq] at he; obtain ⟨_, _, rfl⟩ := he
      exact L.write_cost_le s.core i x
    · simp only [Prod.mk.injEq] at he; obtain ⟨_, _, rfl⟩ := he
      dsimp only [id]; omega
  | init x =>
    simp only [GeneralExec, generalStep, Prod.mk.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    have := Nat.mod_lt n L.b_pos
    dsimp only [id]; omega

/-- Non-vacuity witness on a concrete non-degenerate `n = 11`, `b = 3` (`cW = 0, cU = 1`) array
starting from adversarial nonzero garbage memory `fun a => a + 7`. -/
theorem initArray_nonvacuity_witness :
    let L := BlockLayout.extraArray 3 (by decide)
    let mem0 : ℕ → ℕ := fun a => a + 7
    let s0 : GeneralInitArrayState := ⟨11, ⟨3, false, 0, 0, mem0⟩⟩
    let s1 := (generalStep L 11 s0 (.init 42)).1
    let s2 := (generalStep L 11 s1 (.write 7 99)).1
    let s3 := (generalStep L 11 s2 (.write 10 55)).1
    (generalStep L 11 s3 (.read 7)).2.1 = 99 ∧
    (generalStep L 11 s3 (.read 10)).2.1 = 55 ∧
    (generalStep L 11 s3 (.read 0)).2.1 = 42 ∧
    (generalStep L 11 s3 (.read 4)).2.1 = 42 := by
  intro L mem0 s0 s1 s2 s3
  have hrep1 : GeneralRep L 11 (fun _ => 42) s1 := by
    refine ⟨rfl, rfl, BlockChainedState.valid_init _ _ _, fun i => ?_⟩
    unfold generalView s1 generalStep
    dsimp only
    split_ifs with hlt
    · exact L.view_init (11 / L.b) 42 _ (by simpa using hlt)
    · simp only [BlockChainedState.init_numBlocks, BlockChainedState.init_mem] at hlt ⊢
      unfold initTail
      have hdiv : (11 / L.b) * L.b + 11 % L.b = 11 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod 11 L.b
      have h1 : (11 / L.b) * L.b ≤ i.val := by omega
      have h2 : i.val < (11 / L.b) * L.b + 11 % L.b := by omega
      simp [h1, h2]
  have ⟨arr2, hstep2, hrep2⟩ :=
    (generalInitArrayImpl L 11 Set.univ).correct (o := .write 7 99) hrep1
      ⟨by decide, trivial⟩ rfl
  have ⟨arr3, hstep3, hrep3⟩ :=
    (generalInitArrayImpl L 11 Set.univ).correct (o := .write 10 55) hrep2
      ⟨by decide, trivial⟩ rfl
  have harr2 : arr2 = (initArrayStep 11 (fun _ => 42) (.write 7 99)).1 :=
    (Prod.mk.inj hstep2).1
  have harr3 : arr3 = (initArrayStep 11 arr2 (.write 10 55)).1 :=
    (Prod.mk.inj hstep3).1
  have hread : ∀ k (hk : k < 11), (generalStep L 11 s3 (.read k)).2.1 = arr3 ⟨k, hk⟩ := by
    intro k hk
    have ⟨_, hstep, _⟩ :=
      (generalInitArrayImpl L 11 Set.univ).correct (o := .read k) hrep3 hk rfl
    have hr := (Prod.mk.inj hstep).2
    change (generalStep L 11 s3 (.read k)).2.1 = (initArrayStep 11 arr3 (.read k)).2 at hr
    rw [hr, initArrayStep_read arr3 hk]
  rw [hread 7 (by decide), hread 10 (by decide), hread 0 (by decide), hread 4 (by decide),
    harr3, harr2]
  decide

end Papers.arxiv_1803_09675
