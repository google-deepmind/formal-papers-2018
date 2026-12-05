module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Kuperberg, Anirban Majumdar,
   "Computing the Width of Non-deterministic Automata", arXiv:1811.00483,
   https://arxiv.org/abs/1811.00483. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool

import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Stockmeyer–Chandra Combinatorial Game `Gc` (Section 6.1)

Formalizes the combinatorial game `Gc` on 4-CNF Boolean formulas from Section 6.1 of
Kuperberg–Majumdar (`arXiv:1811.00483`, originally Stockmeyer–Chandra 1979 `G_1`), its
strategy characterizations, its concrete binary encoding, its membership in `EXP`, and
the running example `ex:run`.

## Main definitions

* `Papers.arxiv_1811_00483.GcInstance`: an instance `(φ, X₀, X₁, α_init)` of `Gc`.
* `Papers.arxiv_1811_00483.GcPlayer1WinsFrom`, `GcPlayer0Wins`, `GcProblem`: winning
  relations and decision problem for `Gc`.
* `Papers.arxiv_1811_00483.encGcInstance`: polynomial-time binary encoding of `GcInstance`.
* `Papers.arxiv_1811_00483.exRunGc`: the running example `ex:run` from Section 6.2.1.

## Main results

* `Papers.arxiv_1811_00483.gcPlayer0WinsFrom_iff_exists_strategy`: positional safety strategy
  characterization of Player 0 winning.
* `Papers.arxiv_1811_00483.gcPlayer1WinsFrom_iff_exists_strategy`: finite-horizon winning
  strategy characterization of Player 1 winning.
* `Papers.arxiv_1811_00483.gcProblem_mem_EXP`: `GcProblem ∈ Cslib.Complexity.EXP encGcInstance`.
* `Papers.arxiv_1811_00483.exRunGc_mem_GcProblem`: Player 0 wins the running example `ex:run`.
-/

public section

namespace Papers.arxiv_1811_00483

open Turing.MultiTapeTM Cslib.Complexity

/-- A literal in a 4-CNF formula for `Gc`: `(var, sign)` represents `var` when `sign = true`
and `¬var` when `sign = false`. -/
abbrev GcLit : Type := ℕ × Bool

/-- A 4-CNF clause `(l₁ ∨ l₂ ∨ l₃ ∨ l₄)`. -/
abbrev GcClause : Type := (GcLit × GcLit) × (GcLit × GcLit)

/-- An instance `(φ, X₀, X₁, α_init)` of the Stockmeyer–Chandra combinatorial game `Gc`
(Section 6.1). Variables `0 .. numVars0 - 1` belong to `X₀` (Player 0), variables
`numVars0 .. numVars0 + numVars1 - 1` belong to `X₁` (Player 1), and variable
`numVars0 + numVars1` is the turn variable `t`. -/
@[ext]
structure GcInstance where
  /-- Number of variables controlled by Player 0 (`|X₀|`). -/
  numVars0 : ℕ
  /-- Number of variables controlled by Player 1 (`|X₁|`). -/
  numVars1 : ℕ
  /-- The 4-CNF clauses of `φ`. -/
  clauses : List GcClause
  /-- The initial valuation `α_init` on `V = X₀ ∪ X₁ ∪ {t}`. -/
  initVal : List Bool
  deriving DecidableEq

namespace GcInstance

/-- Total number of variables `|V| = |X₀| + |X₁| + 1`. -/
def numVars (I : GcInstance) : ℕ := I.numVars0 + I.numVars1 + 1

theorem numVars_eq (I : GcInstance) : I.numVars = I.numVars0 + I.numVars1 + 1 := by
  unfold numVars; rfl

/-- The index of the turn variable `t` in `Fin I.numVars`. -/
def turnVar (I : GcInstance) : Fin I.numVars :=
  ⟨I.numVars0 + I.numVars1, by simp [numVars]⟩

@[simp]
theorem turnVar_val (I : GcInstance) : I.turnVar.val = I.numVars0 + I.numVars1 := by
  unfold turnVar; rfl

/-- Well-formedness of a `Gc` instance: `initVal` has length `|V|` and every clause literal
references a variable in `0 .. |V| - 1`. -/
def WellFormed (I : GcInstance) : Prop :=
  I.initVal.length = I.numVars ∧
    ∀ c ∈ I.clauses,
      c.1.1.1 < I.numVars ∧ c.1.2.1 < I.numVars ∧
      c.2.1.1 < I.numVars ∧ c.2.2.1 < I.numVars

theorem wellFormed_iff (I : GcInstance) :
    I.WellFormed ↔ I.initVal.length = I.numVars ∧
      ∀ c ∈ I.clauses,
        c.1.1.1 < I.numVars ∧ c.1.2.1 < I.numVars ∧
        c.2.1.1 < I.numVars ∧ c.2.2.1 < I.numVars :=
  Iff.rfl

/-- Boolean decision procedure for `GcInstance.WellFormed`. -/
def wellFormedBool (I : GcInstance) : Bool :=
  decide (I.initVal.length = I.numVars0 + I.numVars1 + 1) &&
    I.clauses.all fun c =>
      decide (c.1.1.1 < I.numVars0 + I.numVars1 + 1) &&
      decide (c.1.2.1 < I.numVars0 + I.numVars1 + 1) &&
      decide (c.2.1.1 < I.numVars0 + I.numVars1 + 1) &&
      decide (c.2.2.1 < I.numVars0 + I.numVars1 + 1)

theorem wellFormedBool_eq_true_iff (I : GcInstance) :
    I.wellFormedBool = true ↔ I.WellFormed := by
  simp [wellFormedBool, WellFormed, numVars, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- Evaluate a literal under a valuation `α : Fin I.numVars → Bool`. -/
def evalLit (I : GcInstance) (α : Fin I.numVars → Bool) (l : GcLit) : Bool :=
  if h : l.1 < I.numVars then (α ⟨l.1, h⟩ == l.2) else (false == l.2)

/-- Evaluate a 4-CNF clause under `α`. -/
def evalClause (I : GcInstance) (α : Fin I.numVars → Bool) (c : GcClause) : Bool :=
  I.evalLit α c.1.1 || I.evalLit α c.1.2 || I.evalLit α c.2.1 || I.evalLit α c.2.2

/-- Evaluate the 4-CNF formula `φ` of `I` under `α`. -/
def evalFormula (I : GcInstance) (α : Fin I.numVars → Bool) : Bool :=
  I.clauses.all (I.evalClause α)

theorem evalFormula_eq_true_iff (I : GcInstance) (α : Fin I.numVars → Bool) :
    I.evalFormula α = true ↔ ∀ c ∈ I.clauses, I.evalClause α c = true := by
  simp [evalFormula]

theorem evalClause_eq_true_iff (I : GcInstance) (α : Fin I.numVars → Bool) (c : GcClause) :
    I.evalClause α c = true ↔
      I.evalLit α c.1.1 = true ∨ I.evalLit α c.1.2 = true ∨
      I.evalLit α c.2.1 = true ∨ I.evalLit α c.2.2 = true := by
  simp [evalClause, Bool.or_eq_true, or_assoc]

theorem evalLit_eq_true_of_lt {I : GcInstance} {α : Fin I.numVars → Bool} {l : GcLit}
    (hl : l.1 < I.numVars) :
    I.evalLit α l = true ↔ α ⟨l.1, hl⟩ = l.2 := by
  simp [evalLit, hl]

/-- The initial valuation `α_init : Fin I.numVars → Bool` extracted from `I.initVal`. -/
def initValuation (I : GcInstance) : Fin I.numVars → Bool :=
  fun i => I.initVal.getD i.val false

@[simp]
theorem initValuation_apply (I : GcInstance) (i : Fin I.numVars) :
    I.initValuation i = I.initVal.getD i.val false := by
  unfold initValuation; rfl

/-- A legal move by player `τ` (`false` = Player 0, `true` = Player 1) from valuation `α` to `α'`:
player `τ` may modify variables in `X_τ`, sets the turn bit `t` to `τ`, preserves the opponent's
variables `X_{1-τ}`, and satisfies `φ(α') = true`. -/
def validMove (I : GcInstance) (τ : Bool) (α α' : Fin I.numVars → Bool) : Prop :=
  α' I.turnVar = τ ∧
  (∀ i : Fin I.numVars,
    (τ = false → I.numVars0 ≤ i.val → i.val < I.numVars0 + I.numVars1 → α' i = α i) ∧
    (τ = true → i.val < I.numVars0 → α' i = α i)) ∧
  I.evalFormula α' = true

theorem validMove_false_iff {I : GcInstance} {α α' : Fin I.numVars → Bool} :
    I.validMove false α α' ↔
      α' I.turnVar = false ∧
      (∀ i : Fin I.numVars, I.numVars0 ≤ i.val → i.val < I.numVars0 + I.numVars1 → α' i = α i) ∧
      I.evalFormula α' = true := by
  simp [validMove]

theorem validMove_true_iff {I : GcInstance} {α α' : Fin I.numVars → Bool} :
    I.validMove true α α' ↔
      α' I.turnVar = true ∧
      (∀ i : Fin I.numVars, i.val < I.numVars0 → α' i = α i) ∧
      I.evalFormula α' = true := by
  simp [validMove]

end GcInstance

/-- Player 1 wins the game `Gc` from position `(τ, α)` when Player 1 can force the play into a
position `(false, α')` where Player 0 has no legal move (making `φ` false). -/
inductive GcPlayer1WinsFrom (I : GcInstance) : Bool → (Fin I.numVars → Bool) → Prop
  | turn1 {α α' : Fin I.numVars → Bool} (hmove : I.validMove true α α')
      (hwin : GcPlayer1WinsFrom I false α') : GcPlayer1WinsFrom I true α
  | turn0 {α : Fin I.numVars → Bool}
      (hwin : ∀ α', I.validMove false α α' → GcPlayer1WinsFrom I true α') :
      GcPlayer1WinsFrom I false α

/-- Step-bounded winning relation for Player 1 in `Gc`: Player 1 forces Player 0 to lose
within `m` moves. -/
def GcPlayer1WinsWithin (I : GcInstance) : ℕ → Bool → (Fin I.numVars → Bool) → Prop
  | 0, true, _ => False
  | 0, false, α => ∀ α', ¬ I.validMove false α α'
  | m + 1, true, α => ∃ α', I.validMove true α α' ∧ GcPlayer1WinsWithin I m false α'
  | m + 1, false, α => ∀ α', I.validMove false α α' → GcPlayer1WinsWithin I m true α'

/-- Player 1 wins `I` from the starting position `(1, α_init)`. -/
def GcPlayer1Wins (I : GcInstance) : Prop :=
  GcPlayer1WinsFrom I true I.initValuation

/-- Player 0 wins `I` from `(τ, α)` (safety objective: avoids losing forever). -/
def GcPlayer0WinsFrom (I : GcInstance) (τ : Bool) (α : Fin I.numVars → Bool) : Prop :=
  ¬ GcPlayer1WinsFrom I τ α

/-- Player 0 wins `I` from the starting position `(1, α_init)`. -/
def GcPlayer0Wins (I : GcInstance) : Prop :=
  GcPlayer0WinsFrom I true I.initValuation

/-- The decision problem for `Gc` (Section 6.1): well-formed instances won by Player 0. -/
def GcProblem : Set GcInstance :=
  {I | I.WellFormed ∧ GcPlayer0Wins I}

theorem mem_gcProblem_iff {I : GcInstance} :
    I ∈ GcProblem ↔ I.WellFormed ∧ GcPlayer0Wins I := by
  simp [GcProblem]

theorem gcPlayer0Wins_iff {I : GcInstance} :
    GcPlayer0Wins I ↔ ¬ GcPlayer1WinsFrom I true I.initValuation :=
  Iff.rfl

theorem gcPlayer1Wins_iff {I : GcInstance} :
    GcPlayer1Wins I ↔ GcPlayer1WinsFrom I true I.initValuation :=
  Iff.rfl

theorem gcPlayer1WinsFrom_true_iff {I : GcInstance} {α : Fin I.numVars → Bool} :
    GcPlayer1WinsFrom I true α ↔ ∃ α', I.validMove true α α' ∧ GcPlayer1WinsFrom I false α' := by
  constructor
  · intro h; cases h with | turn1 hm hw => exact ⟨_, hm, hw⟩
  · rintro ⟨α', hm, hw⟩; exact .turn1 hm hw

theorem gcPlayer1WinsFrom_false_iff {I : GcInstance} {α : Fin I.numVars → Bool} :
    GcPlayer1WinsFrom I false α ↔ ∀ α', I.validMove false α α' → GcPlayer1WinsFrom I true α' := by
  constructor
  · intro h; cases h with | turn0 hw => exact hw
  · intro hw; exact .turn0 hw

theorem gcPlayer0WinsFrom_true_iff {I : GcInstance} {α : Fin I.numVars → Bool} :
    GcPlayer0WinsFrom I true α ↔ ∀ α', I.validMove true α α' → GcPlayer0WinsFrom I false α' := by
  simp [GcPlayer0WinsFrom, gcPlayer1WinsFrom_true_iff]

theorem gcPlayer0WinsFrom_false_iff {I : GcInstance} {α : Fin I.numVars → Bool} :
    GcPlayer0WinsFrom I false α ↔ ∃ α', I.validMove false α α' ∧ GcPlayer0WinsFrom I true α' := by
  simp [GcPlayer0WinsFrom, gcPlayer1WinsFrom_false_iff]

private theorem GcPlayer1WinsWithin.succ {I : GcInstance} {k : ℕ}
    {τ : Bool} {α : Fin I.numVars → Bool} (h : GcPlayer1WinsWithin I k τ α) :
    GcPlayer1WinsWithin I (k + 1) τ α := by
  induction k generalizing τ α with
  | zero =>
    cases τ
    · intro α' hm; exact absurd hm (h α')
    · exact False.elim h
  | succ k ihk =>
    cases τ
    · intro α' hm; exact ihk (h α' hm)
    · obtain ⟨α', hm, hw⟩ := h
      exact ⟨α', hm, ihk hw⟩

theorem GcPlayer1WinsWithin.mono {I : GcInstance} {m n : ℕ} (hmn : m ≤ n)
    {τ : Bool} {α : Fin I.numVars → Bool} (h : GcPlayer1WinsWithin I m τ α) :
    GcPlayer1WinsWithin I n τ α := by
  induction hmn with
  | refl => exact h
  | @step k _ ih => exact ih.succ

theorem gcPlayer1WinsFrom_iff_exists_within {I : GcInstance} {τ : Bool}
    {α : Fin I.numVars → Bool} :
    GcPlayer1WinsFrom I τ α ↔ ∃ m, GcPlayer1WinsWithin I m τ α := by
  constructor
  · intro h
    induction h with
    | turn1 hm _ ih =>
      obtain ⟨m, hm'⟩ := ih
      exact ⟨m + 1, _, hm, hm'⟩
    | turn0 _ ih =>
      classical
      let f : (Fin I.numVars → Bool) → ℕ := fun α' =>
        if h : I.validMove false _ α' then (ih α' h).choose else 0
      let M : ℕ := Finset.univ.sup f
      refine ⟨M + 1, fun α' hm => ?_⟩
      have hspec : GcPlayer1WinsWithin I (f α') true α' := by
        simp only [f, hm, ↓reduceDIte]
        exact (ih α' hm).choose_spec
      exact hspec.mono (Finset.le_sup (Finset.mem_univ α'))
  · rintro ⟨m, hm⟩
    induction m generalizing τ α with
    | zero =>
      cases τ
      · exact .turn0 fun α' hmove => absurd hmove (hm α')
      · exact False.elim hm
    | succ m ih =>
      cases τ
      · exact .turn0 fun α' hmove => ih (hm α' hmove)
      · obtain ⟨α', hmove, hw⟩ := hm
        exact .turn1 hmove (ih hw)

/-! ### Strategy characterizations -/

/-- A positional strategy for Player 0 in `Gc`, choosing a next valuation from each valuation. -/
abbrev GcStrategy0 (I : GcInstance) : Type :=
  (Fin I.numVars → Bool) → (Fin I.numVars → Bool)

/-- A winning safety strategy for Player 0 from `(τ, α)`: a set `W` of winning positions containing
`(τ, α)` closed under Player 1's legal moves and answered by `σ₀`'s legal moves. -/
theorem gcPlayer0WinsFrom_iff_exists_strategy {I : GcInstance} {τ : Bool}
    {α : Fin I.numVars → Bool} :
    GcPlayer0WinsFrom I τ α ↔
      ∃ (σ₀ : GcStrategy0 I) (W : Bool → (Fin I.numVars → Bool) → Prop),
        W τ α ∧
        (∀ β β', W true β → I.validMove true β β' → W false β') ∧
        (∀ β, W false β → I.validMove false β (σ₀ β) ∧ W true (σ₀ β)) := by
  constructor
  · intro h0
    classical
    let σ₀ : GcStrategy0 I := fun β =>
      if h : ∃ β', I.validMove false β β' ∧ GcPlayer0WinsFrom I true β' then h.choose else β
    refine ⟨σ₀, GcPlayer0WinsFrom I, h0, ?_, ?_⟩
    · intro β β' hW hm
      exact (gcPlayer0WinsFrom_true_iff.mp hW) β' hm
    · intro β hW
      have hex : ∃ β', I.validMove false β β' ∧ GcPlayer0WinsFrom I true β' :=
        gcPlayer0WinsFrom_false_iff.mp hW
      simpa only [σ₀, hex, ↓reduceDIte] using hex.choose_spec
  · rintro ⟨σ₀, W, hW, h1, h0⟩ hwin
    induction hwin with
    | turn1 hm _ ih => exact ih (h1 _ _ hW hm)
    | turn0 _ ih =>
      obtain ⟨hm, hW'⟩ := h0 _ hW
      exact ih _ hm hW'

/-- A positional strategy for Player 1 in `Gc`. -/
abbrev GcStrategy1 (I : GcInstance) : Type :=
  (Fin I.numVars → Bool) → (Fin I.numVars → Bool)

/-- Player 1's positional strategy `σ₁` forces Player 0 to have no legal move within `n` steps
from `(τ, α)` while playing only legal moves of Player 1. -/
def GcStrategy1WinsWithin (I : GcInstance) (σ₁ : GcStrategy1 I) :
    ℕ → Bool → (Fin I.numVars → Bool) → Prop
  | 0, true, _ => False
  | 0, false, α => ∀ α', ¬ I.validMove false α α'
  | n + 1, true, α =>
      I.validMove true α (σ₁ α) ∧ GcStrategy1WinsWithin I σ₁ n false (σ₁ α)
  | n + 1, false, α =>
      ∀ α', I.validMove false α α' → GcStrategy1WinsWithin I σ₁ n true α'

/-- Finite-horizon strategy characterization of Player 1 winning (Section 6.1): Player 1 wins
from `(τ, α)` iff Player 1 has a positional strategy `σ₁` and a horizon `N` forcing every
compatible play to end with Player 0 losing within `N` steps. -/
theorem gcPlayer1WinsFrom_iff_exists_strategy {I : GcInstance} {τ : Bool}
    {α : Fin I.numVars → Bool} :
    GcPlayer1WinsFrom I τ α ↔
      ∃ (σ₁ : GcStrategy1 I) (N : ℕ), GcStrategy1WinsWithin I σ₁ N τ α := by
  constructor
  · intro hwin
    classical
    let rank : Bool → (Fin I.numVars → Bool) → ℕ := fun b β =>
      if h : GcPlayer1WinsFrom I b β then
        Nat.find (gcPlayer1WinsFrom_iff_exists_within.mp h)
      else 0
    have hrank_spec : ∀ b β (h : GcPlayer1WinsFrom I b β),
        GcPlayer1WinsWithin I (rank b β) b β := by
      intro b β h
      simp only [rank, h, ↓reduceDIte]
      exact Nat.find_spec (gcPlayer1WinsFrom_iff_exists_within.mp h)
    have hrank_le : ∀ b β m, GcPlayer1WinsWithin I m b β → rank b β ≤ m := by
      intro b β m hm
      have h : GcPlayer1WinsFrom I b β := gcPlayer1WinsFrom_iff_exists_within.mpr ⟨m, hm⟩
      simp only [rank, h, ↓reduceDIte]
      exact Nat.find_min' (gcPlayer1WinsFrom_iff_exists_within.mp h) hm
    let σ₁ : GcStrategy1 I := fun β =>
      if h : ∃ β', I.validMove true β β' ∧
          (∃ m, m < rank true β ∧ GcPlayer1WinsWithin I m false β') then
        h.choose
      else β
    have hσ₁ : ∀ β (h : GcPlayer1WinsFrom I true β),
        I.validMove true β (σ₁ β) ∧ GcPlayer1WinsFrom I false (σ₁ β) ∧
        rank false (σ₁ β) < rank true β := by
      intro β h
      have hspec := hrank_spec true β h
      cases hr : rank true β with
      | zero => rw [hr] at hspec; exact False.elim hspec
      | succ m =>
        rw [hr] at hspec
        obtain ⟨β₀, hm₀, hw₀⟩ := hspec
        have hex : ∃ β', I.validMove true β β' ∧
            (∃ m', m' < rank true β ∧ GcPlayer1WinsWithin I m' false β') :=
          ⟨β₀, hm₀, m, by omega, hw₀⟩
        have hch := hex.choose_spec
        have hσeq : σ₁ β = hex.choose := by simp only [σ₁, hex, ↓reduceDIte]
        rw [hσeq]
        obtain ⟨m', hm'lt, hw'⟩ := hch.2
        exact ⟨hch.1, gcPlayer1WinsFrom_iff_exists_within.mpr ⟨m', hw'⟩,
          lt_of_le_of_lt (hrank_le false _ m' hw') (hr ▸ hm'lt)⟩
    have key : ∀ n b β, GcPlayer1WinsFrom I b β → rank b β ≤ n →
        GcStrategy1WinsWithin I σ₁ n b β := by
      intro n
      induction n with
      | zero =>
        intro b β h hr
        have hr0 : rank b β = 0 := by omega
        have hspec := hrank_spec b β h
        rw [hr0] at hspec
        cases b
        · exact hspec
        · exact False.elim hspec
      | succ n ih =>
        intro b β h hr
        cases b
        · intro β' hm
          have hspec := hrank_spec false β h
          cases hr' : rank false β with
          | zero => rw [hr'] at hspec; exact absurd hm (hspec β')
          | succ m =>
            rw [hr'] at hspec
            have hw' := hspec β' hm
            have hwin' := gcPlayer1WinsFrom_iff_exists_within.mpr ⟨m, hw'⟩
            exact ih true β' hwin' (by have := hrank_le true β' m hw'; omega)
        · have h1 := hσ₁ β h
          exact ⟨h1.1, ih false (σ₁ β) h1.2.1 (by omega)⟩
    exact ⟨σ₁, rank τ α, key (rank τ α) τ α hwin le_rfl⟩
  · rintro ⟨σ₁, N, hstrat⟩
    induction N generalizing τ α with
    | zero =>
      cases τ
      · exact .turn0 fun α' hm => absurd hm (hstrat α')
      · exact False.elim hstrat
    | succ N ih =>
      cases τ
      · exact .turn0 fun α' hm => ih (hstrat α' hm)
      · exact .turn1 hstrat.1 (ih hstrat.2)

/-! ### Encoding and `EXP` membership -/

/-- Binary encoding of a `Gc` literal. -/
@[expose] def encGcLit : GcLit ↪ List Bool :=
  encPair encNat encBool

/-- Binary encoding of a 4-CNF clause. -/
@[expose] def encGcClause : GcClause ↪ List Bool :=
  encPair (encPair encGcLit encGcLit) (encPair encGcLit encGcLit)

/-- Tuple equivalence for `GcInstance`. -/
def gcInstanceToTuple : GcInstance ≃ ((ℕ × ℕ) × (List GcClause × List Bool)) where
  toFun I := ((I.numVars0, I.numVars1), (I.clauses, I.initVal))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv I := by cases I; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Standard binary encoding of a `Gc` instance: `(numVars0, numVars1)` in binary, clauses as a
list of 4-tuples of `(varIdx, sign)`, and `initVal` as raw bits. -/
def encGcInstance : GcInstance ↪ List Bool :=
  gcInstanceToTuple.toEmbedding.trans
    (encPair (encPair encNat encNat) (encPair (encList encGcClause) encBits))

@[fun_prop]
theorem computableInPolyTime_gcInstanceToTuple :
    ComputableInPolyTime (gcInstanceToTuple : GcInstance → (ℕ × ℕ) × (List GcClause × List Bool))
      encGcInstance (encPair (encPair encNat encNat) (encPair (encList encGcClause) encBits)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_gcNumVars0 :
    ComputableInPolyTime GcInstance.numVars0 encGcInstance encNat :=
  ((ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_gcInstanceToTuple))

@[fun_prop]
theorem computableInPolyTime_gcNumVars1 :
    ComputableInPolyTime GcInstance.numVars1 encGcInstance encNat :=
  ((ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_gcInstanceToTuple))

@[fun_prop]
theorem computableInPolyTime_gcClauses :
    ComputableInPolyTime GcInstance.clauses encGcInstance (encList encGcClause) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gcInstanceToTuple))

@[fun_prop]
theorem computableInPolyTime_gcInitVal :
    ComputableInPolyTime GcInstance.initVal encGcInstance encBits :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gcInstanceToTuple))

@[fun_prop]
theorem computableInPolyTime_gcMk {α : Type} {enc : α ↪ List Bool}
    {n0 n1 : α → ℕ} {cs : α → List GcClause} {iv : α → List Bool}
    (hn0 : ComputableInPolyTime n0 enc encNat)
    (hn1 : ComputableInPolyTime n1 enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encGcClause))
    (hiv : ComputableInPolyTime iv enc encBits) :
    ComputableInPolyTime (fun a => GcInstance.mk (n0 a) (n1 a) (cs a) (iv a))
      enc encGcInstance :=
  ((hn0.prod hn1).prod (hcs.prod hiv)).of_enc_eq fun _ => rfl

private def evalLitList (α : List Bool) (l : GcLit) : Bool :=
  ((α[min α.length l.1]?).getD false) == l.2

private def evalClauseList (α : List Bool) (c : GcClause) : Bool :=
  evalLitList α c.1.1 || evalLitList α c.1.2 || evalLitList α c.2.1 || evalLitList α c.2.2

private def evalFormulaList (I : GcInstance) (α : List Bool) : Bool :=
  I.clauses.all (evalClauseList α)

private def validMoveList (I : GcInstance) (τ : Bool) (α α' : List Bool) : Bool :=
  let n := I.initVal.length
  let n0 := min n I.numVars0
  let n1 := min n I.numVars1
  (((α'[n0 + n1]?).getD false) == τ) &&
  ((List.range n).all fun i =>
    if τ then
      decide (n0 ≤ i) || (((α'[i]?).getD false) == ((α[i]?).getD false))
    else
      decide (i < n0) || decide (n0 + n1 ≤ i) ||
        (((α'[i]?).getD false) == ((α[i]?).getD false))) &&
  evalFormulaList I α'

private def gcMarkGood (I : GcInstance) (vals : List (List Bool))
    (marked : List (Bool × List Bool)) (pos : Bool × List Bool) : Bool :=
  if pos.1 then
    vals.any fun α' => validMoveList I true pos.2 α' && decide ((false, α') ∈ marked)
  else
    vals.all fun α' => !validMoveList I false pos.2 α' || decide ((true, α') ∈ marked)

private def gcMarkStep (I : GcInstance) (vals : List (List Bool))
    (allPos marked : List (Bool × List Bool)) : List (Bool × List Bool) :=
  allPos.filter (gcMarkGood I vals marked)

private def gcCappedVars (p : GcInstance × ℕ) : ℕ :=
  if decide (2 ^ p.1.initVal.length ≤ p.2) then p.1.initVal.length else 0

private def gcDecidePadded (p : GcInstance × ℕ) : Bool :=
  if !p.1.wellFormedBool then false
  else
    let vals := Cslib.BitString.enumList (gcCappedVars p)
    let allPos : List (Bool × List Bool) :=
      vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))
    let marked := (gcMarkStep p.1 vals allPos)^[allPos.length + 1] []
    !decide ((true, p.1.initVal) ∈ marked)

private def listToVal (I : GcInstance) (w : List Bool) : Fin I.numVars → Bool :=
  fun i => w.getD i.val false

private theorem listToVal_ofFn {I : GcInstance} (α : Fin I.numVars → Bool) :
    listToVal I (List.ofFn α) = α := by
  funext i
  simp [listToVal, List.getD_eq_getElem?_getD]

private theorem ofFn_listToVal {I : GcInstance} {w : List Bool} (hw : w.length = I.numVars) :
    List.ofFn (listToVal I w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp [listToVal, List.getD_eq_getElem?_getD, h2]

private theorem mem_enumList_iff {n : ℕ} {w : List Bool} :
    w ∈ Cslib.BitString.enumList n ↔ w.length = n := by
  constructor
  · exact Cslib.BitString.length_of_mem_enumList
  · intro hw
    rw [Cslib.BitString.enumList, List.mem_map]
    refine ⟨fun i : Fin n => w[i.val]'(by omega), Cslib.BitString.mem_enum n _, ?_⟩
    apply List.ext_getElem
    · simp [hw]
    · intro i h1 h2; simp

private theorem evalLitList_eq {I : GcInstance} {w : List Bool} (hw : w.length = I.numVars)
    (l : GcLit) : evalLitList w l = I.evalLit (listToVal I w) l := by
  unfold evalLitList GcInstance.evalLit listToVal
  by_cases hl : l.1 < I.numVars
  · have hmin : min w.length l.1 = l.1 := by omega
    simp [hl, hmin, List.getD_eq_getElem?_getD]
  · have hmin : min w.length l.1 = w.length := by omega
    simp [hl, hmin]

private theorem evalFormulaList_eq {I : GcInstance} {w : List Bool} (hw : w.length = I.numVars) :
    evalFormulaList I w = I.evalFormula (listToVal I w) := by
  unfold evalFormulaList GcInstance.evalFormula
  congr 1
  funext c
  simp only [evalClauseList, GcInstance.evalClause, evalLitList_eq hw]

private theorem validMoveList_eq_true_iff {I : GcInstance} (hwf : I.WellFormed)
    {τ : Bool} {w w' : List Bool} (_hw : w.length = I.numVars) (hw' : w'.length = I.numVars) :
    validMoveList I τ w w' = true ↔ I.validMove τ (listToVal I w) (listToVal I w') := by
  have hlen : I.initVal.length = I.numVars := hwf.1
  have hn0 : min I.numVars I.numVars0 = I.numVars0 := by
    rw [GcInstance.numVars_eq]; omega
  have hn1 : min I.numVars I.numVars1 = I.numVars1 := by
    rw [GcInstance.numVars_eq]; omega
  unfold validMoveList
  simp only [hlen, hn0, hn1, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    evalFormulaList_eq hw']
  have hturn : (w'[I.numVars0 + I.numVars1]?).getD false =
      listToVal I w' I.turnVar := by
    simp [listToVal, List.getD_eq_getElem?_getD]
  rw [hturn]
  cases τ
  · rw [GcInstance.validMove_false_iff]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      and_assoc]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h i hge hlt
      have hi := h i.val i.isLt
      rcases hi with (h1 | h2) | h3
      · omega
      · omega
      · simpa [listToVal, List.getD_eq_getElem?_getD] using h3
    · intro h i hi
      by_cases h1 : i < I.numVars0
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : I.numVars0 + I.numVars1 ≤ i
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (by
            have := h ⟨i, hi⟩ (by dsimp; omega) (by dsimp; omega)
            simpa [listToVal, List.getD_eq_getElem?_getD] using this)
  · rw [GcInstance.validMove_true_iff]
    simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h i hlt
      have hi := h i.val i.isLt
      rcases hi with h1 | h2
      · omega
      · simpa [listToVal, List.getD_eq_getElem?_getD] using h2
    · intro h i hi
      by_cases h1 : I.numVars0 ≤ i
      · exact Or.inl h1
      · exact Or.inr (by
          have := h ⟨i, hi⟩ (by dsimp; omega)
          simpa [listToVal, List.getD_eq_getElem?_getD] using this)

private theorem mem_gcMarkStep_iterate_iff {I : GcInstance} (hwf : I.WellFormed) :
    let vals := Cslib.BitString.enumList I.numVars
    let allPos := vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))
    ∀ i pos, pos ∈ (gcMarkStep I vals allPos)^[i + 1] [] ↔
      pos ∈ allPos ∧ GcPlayer1WinsWithin I i pos.1 (listToVal I pos.2) := by
  intro vals allPos i
  have hall_len : ∀ pos ∈ allPos, pos.2.length = I.numVars := by
    intro pos hpos
    simp only [allPos, List.mem_append, List.mem_map] at hpos
    rcases hpos with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> exact mem_enumList_iff.mp hv
  have hmem_allPos : ∀ τ (w : List Bool), w.length = I.numVars → (τ, w) ∈ allPos := by
    intro τ w hw
    simp only [allPos, List.mem_append, List.mem_map]
    cases τ
    · exact Or.inl ⟨w, mem_enumList_iff.mpr hw, rfl⟩
    · exact Or.inr ⟨w, mem_enumList_iff.mpr hw, rfl⟩
  induction i with
  | zero =>
    intro pos
    rw [zero_add, Function.iterate_one, gcMarkStep, List.mem_filter]
    refine and_congr_right fun hpos => ?_
    have hlen := hall_len pos hpos
    cases hτ : pos.1
    · simp only [gcMarkGood, hτ, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, decide_false,
        Bool.or_false, List.all_eq_true, Bool.not_eq_true', GcPlayer1WinsWithin]
      constructor
      · intro h α' hm
        have hmem : List.ofFn α' ∈ vals := mem_enumList_iff.mpr (by simp)
        have hfalse := h (List.ofFn α') hmem
        have htrue := (validMoveList_eq_true_iff hwf hlen (w' := List.ofFn α') (by simp)).mpr
          (by simpa [listToVal_ofFn] using hm)
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      · intro h w' hw'
        have hw'len : w'.length = I.numVars := mem_enumList_iff.mp hw'
        cases hval : validMoveList I false pos.2 w'
        · rfl
        · exfalso
          exact h (listToVal I w') ((validMoveList_eq_true_iff hwf hlen hw'len).mp hval)
    · simp [gcMarkGood, hτ, GcPlayer1WinsWithin]
  | succ i ih =>
    intro pos
    rw [Function.iterate_succ_apply', gcMarkStep, List.mem_filter]
    refine and_congr_right fun hpos => ?_
    have hlen := hall_len pos hpos
    cases hτ : pos.1
    · simp only [gcMarkGood, hτ, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, GcPlayer1WinsWithin]
      constructor
      · intro h α' hm
        have hmem : List.ofFn α' ∈ vals := mem_enumList_iff.mpr (by simp)
        have htrue := (validMoveList_eq_true_iff hwf hlen (w' := List.ofFn α') (by simp)).mpr
          (by simpa [listToVal_ofFn] using hm)
        rcases h (List.ofFn α') hmem with hfalse | hmarked
        · rw [hfalse] at htrue; exact False.elim (Bool.false_ne_true htrue)
        · have hw := ((ih (true, List.ofFn α')).mp hmarked).2
          simpa [listToVal_ofFn] using hw
      · intro h w' hw'
        have hw'len : w'.length = I.numVars := mem_enumList_iff.mp hw'
        cases hval : validMoveList I false pos.2 w'
        · exact Or.inl rfl
        · refine Or.inr ((ih (true, w')).mpr ⟨hmem_allPos true w' hw'len, ?_⟩)
          exact h (listToVal I w') ((validMoveList_eq_true_iff hwf hlen hw'len).mp hval)
    · simp only [gcMarkGood, hτ, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        GcPlayer1WinsWithin]
      constructor
      · rintro ⟨w', hw', hval, hmarked⟩
        have hw'len : w'.length = I.numVars := mem_enumList_iff.mp hw'
        exact ⟨listToVal I w', (validMoveList_eq_true_iff hwf hlen hw'len).mp hval,
          ((ih (false, w')).mp hmarked).2⟩
      · rintro ⟨α', hm, hw⟩
        have hmem : List.ofFn α' ∈ vals := mem_enumList_iff.mpr (by simp)
        refine ⟨List.ofFn α', hmem, ?_, ?_⟩
        · exact (validMoveList_eq_true_iff hwf hlen (by simp)).mpr
            (by simpa [listToVal_ofFn] using hm)
        · exact (ih (false, List.ofFn α')).mpr
            ⟨hmem_allPos false (List.ofFn α') (by simp), by simpa [listToVal_ofFn] using hw⟩

private theorem gcPlayer1WinsWithin_bound {I : GcInstance} {m : ℕ} {τ : Bool}
    {α : Fin I.numVars → Bool} (h : GcPlayer1WinsWithin I m τ α) :
    GcPlayer1WinsWithin I (2 * 2 ^ I.numVars) τ α := by
  classical
  let S : ℕ → Finset (Bool × (Fin I.numVars → Bool)) := fun n =>
    Finset.univ.filter fun p => GcPlayer1WinsWithin I n p.1 p.2
  have hmono : ∀ n, S n ⊆ S (n + 1) := by
    intro n p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.mono (Nat.le_succ n)
  have hstep_eq : ∀ n, S n = S (n + 1) → ∀ r, S (n + r) = S n := by
    intro n heq r
    induction r with
    | zero => rfl
    | succ r ih =>
      ext ⟨b, β⟩
      have hsub : S (n + r) = S n := ih
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at heq hsub ⊢
      have hiff : ∀ b' β', GcPlayer1WinsWithin I (n + r) b' β' ↔
          GcPlayer1WinsWithin I n b' β' := by
        intro b' β'
        have := Finset.ext_iff.mp ih (b', β')
        simpa [S] using this
      have hiff1 : ∀ b' β', GcPlayer1WinsWithin I (n + 1) b' β' ↔
          GcPlayer1WinsWithin I n b' β' := by
        intro b' β'
        have := Finset.ext_iff.mp heq (b', β')
        simpa [S] using this.symm
      rw [← hiff1 b β]
      cases b
      · simp only [GcPlayer1WinsWithin]
        exact forall_congr' fun β' => imp_congr_right fun _ => hiff true β'
      · simp only [GcPlayer1WinsWithin]
        exact exists_congr fun β' => and_congr_right fun _ => hiff false β'
  have hex_stab : ∃ n ≤ 2 * 2 ^ I.numVars, S n = S (n + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ n ≤ 2 * 2 ^ I.numVars + 1, n ≤ (S n).card := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt : (S n).card < (S (n + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono n, hno n (by omega)⟩)
        have := ih (by omega)
        omega
    have hle_univ : (S (2 * 2 ^ I.numVars + 1)).card ≤ 2 * 2 ^ I.numVars := by
      calc (S (2 * 2 ^ I.numVars + 1)).card
          ≤ Fintype.card (Bool × (Fin I.numVars → Bool)) := Finset.card_le_univ _
        _ = 2 * 2 ^ I.numVars := by simp
    have := hcard (2 * 2 ^ I.numVars + 1) le_rfl
    omega
  obtain ⟨n₀, hn₀, hstab⟩ := hex_stab
  have hmem_m : (τ, α) ∈ S m := by simp [S, h]
  have hmem_n₀ : (τ, α) ∈ S n₀ := by
    by_cases hmn : m ≤ n₀
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.mono hmn
    · have hEq := hstep_eq n₀ hstab (m - n₀)
      rw [Nat.add_sub_cancel' (by omega)] at hEq
      rwa [← hEq]
  have hmem_fin : GcPlayer1WinsWithin I n₀ τ α := by simpa [S] using hmem_n₀
  exact hmem_fin.mono hn₀

private theorem gcDecidePadded_two_pow_iff (I : GcInstance) :
    gcDecidePadded (I, 2 ^ I.initVal.length) = true ↔ I ∈ GcProblem := by
  unfold gcDecidePadded GcProblem
  by_cases hwf : I.WellFormed
  · have hwfB : I.wellFormedBool = true := (GcInstance.wellFormedBool_eq_true_iff I).mpr hwf
    have hcap : gcCappedVars (I, 2 ^ I.initVal.length) = I.numVars := by
      simp [gcCappedVars, hwf.1]
    simp only [hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcap, Bool.not_eq_true',
      decide_eq_false_iff_not, Set.mem_ofPred_eq, hwf, true_and]
    set vals := Cslib.BitString.enumList I.numVars
    set allPos := vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))
    have hallLen : allPos.length = 2 * 2 ^ I.numVars := by
      simp [allPos, vals, two_mul]
    rw [hallLen, mem_gcMarkStep_iterate_iff hwf]
    have hmem_init : (true, I.initVal) ∈ allPos := by
      simp only [allPos, List.mem_append, List.mem_map]
      exact Or.inr ⟨I.initVal, mem_enumList_iff.mpr hwf.1, rfl⟩
    change ¬((true, I.initVal) ∈ allPos ∧
      GcPlayer1WinsWithin I (2 * 2 ^ I.numVars) true (listToVal I I.initVal)) ↔
      GcPlayer0Wins I
    simp only [hmem_init, true_and]
    have hval_init : listToVal I I.initVal = I.initValuation := rfl
    rw [hval_init]
    unfold GcPlayer0Wins GcPlayer0WinsFrom
    rw [gcPlayer1WinsFrom_iff_exists_within]
    refine not_congr ⟨fun h => ⟨2 * 2 ^ I.numVars, h⟩, fun ⟨m, hm⟩ => ?_⟩
    exact gcPlayer1WinsWithin_bound hm
  · have hwfB : I.wellFormedBool = false := by
      cases h : I.wellFormedBool
      · rfl
      · exact absurd ((GcInstance.wellFormedBool_eq_true_iff I).mp h) hwf
    simp [hwfB, hwf]

private theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime GcInstance.wellFormedBool encGcInstance encBool := by
  unfold GcInstance.wellFormedBool
  have hn0 : ComputableInPolyTime GcInstance.numVars0 encGcInstance encNat := by fun_prop
  have hn1 : ComputableInPolyTime GcInstance.numVars1 encGcInstance encNat := by fun_prop
  have hsum : ComputableInPolyTime (fun I => I.numVars0 + I.numVars1 + 1)
      encGcInstance encNat := by
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hn0 hn1) (.const 1)
  have hlen : ComputableInPolyTime (fun I => I.initVal.length) encGcInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_bits).comp computableInPolyTime_gcInitVal)
  have h1 : ComputableInPolyTime
      (fun I => decide (I.initVal.length = I.numVars0 + I.numVars1 + 1))
      encGcInstance encBool :=
    ComputableInPolyTime.decide_eq' hlen hsum
  have hcl : ComputableInPolyTime
      (fun p : GcInstance × GcClause =>
        decide (p.2.1.1.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.1.2.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.2.1.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.2.2.1 < p.1.numVars0 + p.1.numVars1 + 1))
      (encPair encGcInstance encGcClause) encBool := by
    have hS : ComputableInPolyTime (fun p : GcInstance × GcClause =>
        p.1.numVars0 + p.1.numVars1 + 1) (encPair encGcInstance encGcClause) encNat :=
      hsum.comp (.fst _ _)
    have hc : ComputableInPolyTime (Prod.snd : GcInstance × GcClause → GcClause)
        (encPair encGcInstance encGcClause) encGcClause := .snd _ _
    have hl1 : ComputableInPolyTime (fun p : GcInstance × GcClause => p.2.1.1.1)
        (encPair encGcInstance encGcClause) encNat :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp hc)))
    have hl2 : ComputableInPolyTime (fun p : GcInstance × GcClause => p.2.1.2.1)
        (encPair encGcInstance encGcClause) encNat :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp hc)))
    have hl3 : ComputableInPolyTime (fun p : GcInstance × GcClause => p.2.2.1.1)
        (encPair encGcInstance encGcClause) encNat :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hc)))
    have hl4 : ComputableInPolyTime (fun p : GcInstance × GcClause => p.2.2.2.1)
        (encPair encGcInstance encGcClause) encNat :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hc)))
    have b1 := ComputableInPolyTime.binary_lt' hl1 hS
    have b2 := ComputableInPolyTime.binary_lt' hl2 hS
    have b3 := ComputableInPolyTime.binary_lt' hl3 hS
    have b4 := ComputableInPolyTime.binary_lt' hl4 hS
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (b1.prod b2)).prod b3)).prod b4)
  exact ComputableInPolyTime.bool_and.comp
    (h1.prod (ComputableInPolyTime.allWithInput computableInPolyTime_gcClauses hcl))

private theorem computableInPolyTime_evalLitList :
    ComputableInPolyTime (fun p : List Bool × GcLit => evalLitList p.1 p.2)
      (encPair encBits encGcLit) encBool := by
  unfold evalLitList
  have hα : ComputableInPolyTime (Prod.fst : List Bool × GcLit → List Bool)
      (encPair encBits encGcLit) encBits := .fst _ _
  have hl : ComputableInPolyTime (Prod.snd : List Bool × GcLit → GcLit)
      (encPair encBits encGcLit) encGcLit := .snd _ _
  have hidx : ComputableInPolyTime (fun p : List Bool × GcLit => min p.1.length p.2.1)
      (encPair encBits encGcLit) encUnary :=
    ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.length_bits.comp hα)
      ((ComputableInPolyTime.fst _ _).comp hl)
  have hget : ComputableInPolyTime (fun p : List Bool × GcLit => p.1[min p.1.length p.2.1]?)
      (encPair encBits encGcLit) (encOption encBool) :=
    ComputableInPolyTime.bitsGetElem? hα hidx
  have hbit : ComputableInPolyTime
      (fun p : List Bool × GcLit => (p.1[min p.1.length p.2.1]?).getD false)
      (encPair encBits encGcLit) encBool :=
    (ComputableInPolyTime.of_finite fun o : Option Bool => o.getD false).comp hget
  exact hbit.beq ((ComputableInPolyTime.snd _ _).comp hl)

private theorem computableInPolyTime_evalClauseList :
    ComputableInPolyTime (fun p : List Bool × GcClause => evalClauseList p.1 p.2)
      (encPair encBits encGcClause) encBool := by
  unfold evalClauseList
  have hα : ComputableInPolyTime (Prod.fst : List Bool × GcClause → List Bool)
      (encPair encBits encGcClause) encBits := .fst _ _
  have hc : ComputableInPolyTime (Prod.snd : List Bool × GcClause → GcClause)
      (encPair encBits encGcClause) encGcClause := .snd _ _
  have e1 := computableInPolyTime_evalLitList.comp
    (hα.prod ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hc)))
  have e2 := computableInPolyTime_evalLitList.comp
    (hα.prod ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hc)))
  have e3 := computableInPolyTime_evalLitList.comp
    (hα.prod ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hc)))
  have e4 := computableInPolyTime_evalLitList.comp
    (hα.prod ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hc)))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' e1 e2) e3) e4

private theorem computableInPolyTime_evalFormulaList :
    ComputableInPolyTime (fun p : GcInstance × List Bool => evalFormulaList p.1 p.2)
      (encPair encGcInstance encBits) encBool := by
  unfold evalFormulaList
  exact ComputableInPolyTime.allWithInput
    (computableInPolyTime_gcClauses.comp (.fst _ _))
    (computableInPolyTime_evalClauseList.comp
      (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))

private theorem computableInPolyTime_validMoveList :
    ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) =>
        validMoveList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGcInstance encBool) (encPair encBits encBits)) encBool := by
  unfold validMoveList
  let encP := encPair (encPair encGcInstance encBool) (encPair encBits encBits)
  have hI : ComputableInPolyTime (fun p : (GcInstance × Bool) × (List Bool × List Bool) => p.1.1)
      encP encGcInstance := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hτ : ComputableInPolyTime (fun p : (GcInstance × Bool) × (List Bool × List Bool) => p.1.2)
      encP encBool := (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hα : ComputableInPolyTime (fun p : (GcInstance × Bool) × (List Bool × List Bool) => p.2.1)
      encP encBits := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hα' : ComputableInPolyTime (fun p : (GcInstance × Bool) × (List Bool × List Bool) => p.2.2)
      encP encBits := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hn : ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) => p.1.1.initVal.length)
      encP encUnary :=
    ComputableInPolyTime.length_bits.comp (computableInPolyTime_gcInitVal.comp hI)
  have hn0 : ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) =>
        min p.1.1.initVal.length p.1.1.numVars0)
      encP encUnary :=
    ComputableInPolyTime.binary_min_unary' hn (computableInPolyTime_gcNumVars0.comp hI)
  have hn1 : ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) =>
        min p.1.1.initVal.length p.1.1.numVars1)
      encP encUnary :=
    ComputableInPolyTime.binary_min_unary' hn (computableInPolyTime_gcNumVars1.comp hI)
  have hturn : ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) =>
        ((p.2.2[min p.1.1.initVal.length p.1.1.numVars0 +
          min p.1.1.initVal.length p.1.1.numVars1]?).getD false) == p.1.2)
      encP encBool := by
    have hbit := (ComputableInPolyTime.of_finite (encOut := encBool)
      fun o : Option Bool => o.getD false).comp
      (ComputableInPolyTime.bitsGetElem? hα' (ComputableInPolyTime.unary_add' hn0 hn1))
    exact hbit.beq hτ
  have hrange : ComputableInPolyTime
      (fun p : (GcInstance × Bool) × (List Bool × List Bool) =>
        List.range p.1.1.initVal.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  let stepFn : ((GcInstance × Bool) × (List Bool × List Bool)) → ℕ → Bool :=
    fun p i =>
      let n0 := min p.1.1.initVal.length p.1.1.numVars0
      let n1 := min p.1.1.initVal.length p.1.1.numVars1
      if p.1.2 then
        decide (n0 ≤ i) || (((p.2.2[i]?).getD false) == ((p.2.1[i]?).getD false))
      else
        decide (i < n0) || decide (n0 + n1 ≤ i) ||
          (((p.2.2[i]?).getD false) == ((p.2.1[i]?).getD false))
  have hstep : ComputableInPolyTime
      (fun q : ((GcInstance × Bool) × (List Bool × List Bool)) × ℕ => stepFn q.1 q.2)
      (encPair encP encUnary) encBool := by
    have hp : ComputableInPolyTime (Prod.fst : _ → (GcInstance × Bool) × (List Bool × List Bool))
        (encPair encP encUnary) encP := .fst _ _
    have hi : ComputableInPolyTime (Prod.snd : _ → ℕ) (encPair encP encUnary) encUnary := .snd _ _
    have hn0' := hn0.comp hp
    have hn1' := hn1.comp hp
    have hget' := (ComputableInPolyTime.of_finite (encOut := encBool)
      fun o : Option Bool => o.getD false).comp
      (ComputableInPolyTime.bitsGetElem? (hα'.comp hp) hi)
    have hget := (ComputableInPolyTime.of_finite (encOut := encBool)
      fun o : Option Bool => o.getD false).comp
      (ComputableInPolyTime.bitsGetElem? (hα.comp hp) hi)
    have heq := hget'.beq hget
    have hle1 : ComputableInPolyTime
        (fun q : ((GcInstance × Bool) × (List Bool × List Bool)) × ℕ =>
          decide (min q.1.1.1.initVal.length q.1.1.1.numVars0 ≤ q.2))
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp hn0')
        (ComputableInPolyTime.unary_to_binary.comp hi)
    have hlt1 : ComputableInPolyTime
        (fun q : ((GcInstance × Bool) × (List Bool × List Bool)) × ℕ =>
          decide (q.2 < min q.1.1.1.initVal.length q.1.1.1.numVars0))
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hi)
        (ComputableInPolyTime.unary_to_binary.comp hn0')
    have hle2 : ComputableInPolyTime
        (fun q : ((GcInstance × Bool) × (List Bool × List Bool)) × ℕ =>
          decide (min q.1.1.1.initVal.length q.1.1.1.numVars0 +
            min q.1.1.1.initVal.length q.1.1.1.numVars1 ≤ q.2))
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hn0' hn1'))
        (ComputableInPolyTime.unary_to_binary.comp hi)
    exact ComputableInPolyTime.ite' (hτ.comp hp)
      (ComputableInPolyTime.bool_or' hle1 heq)
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hlt1 hle2) heq)
  have hpres := ComputableInPolyTime.allWithInput hrange hstep
  have hform := computableInPolyTime_evalFormulaList.comp (hI.prod hα')
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hturn.prod hpres)).prod hform)

private theorem computableInPolyTime_gcDecidePadded :
    ComputableInPolyTime gcDecidePadded (encPair encGcInstance encUnary) encBool := by
  let encIn := encPair encGcInstance encUnary
  let encPos := encPair encBool encBits
  have hI : ComputableInPolyTime (Prod.fst : GcInstance × ℕ → GcInstance) encIn encGcInstance :=
    .fst _ _
  have hN : ComputableInPolyTime (Prod.snd : GcInstance × ℕ → ℕ) encIn encUnary := .snd _ _
  have hwf : ComputableInPolyTime (fun p : GcInstance × ℕ => p.1.wellFormedBool) encIn encBool :=
    computableInPolyTime_wellFormedBool.comp hI
  have hlen : ComputableInPolyTime (fun p : GcInstance × ℕ => p.1.initVal.length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp (computableInPolyTime_gcInitVal.comp hI)
  have hcap : ComputableInPolyTime gcCappedVars encIn encUnary := by
    unfold gcCappedVars
    have hpow : ComputableInPolyTime (fun p : GcInstance × ℕ => 2 ^ p.1.initVal.length)
        encIn encNat :=
      ComputableInPolyTime.binary_two_pow.comp hlen
    have hNbin : ComputableInPolyTime (fun p : GcInstance × ℕ => p.2) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp hN
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hpow hNbin) hlen (.const 0)
  have hvals : ComputableInPolyTime (fun p : GcInstance × ℕ =>
      Cslib.BitString.enumList (gcCappedVars p)) encIn (encList encBits) := by
    refine ComputableInPolyTime.bitsEnumList_of_polyBounded hcap ?_
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have hNle : p.2 ≤ (encIn p).length := by
      simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
      omega
    have h2 : 2 ^ gcCappedVars p ≤ p.2 + 1 := by
      unfold gcCappedVars
      split_ifs with h
      · exact Nat.le_succ_of_le (decide_eq_true_eq.mp h)
      · simp
    calc 2 ^ gcCappedVars p ≤ p.2 + 1 := h2
      _ ≤ 1 * ((encIn p).length + 1) ^ 1 := by simp; omega
  have hallPos : ComputableInPolyTime (fun p : GcInstance × ℕ =>
      let vals := Cslib.BitString.enumList (gcCappedVars p)
      vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v)))
      encIn (encList encPos) := by
    have h0 : ComputableInPolyTime (fun p : GcInstance × ℕ =>
        (Cslib.BitString.enumList (gcCappedVars p)).map (fun v => (false, v)))
        encIn (encList encPos) :=
      ComputableInPolyTime.mapWithInput hvals
        ((ComputableInPolyTime.const false).prod (.snd _ _))
    have h1 : ComputableInPolyTime (fun p : GcInstance × ℕ =>
        (Cslib.BitString.enumList (gcCappedVars p)).map (fun v => (true, v)))
        encIn (encList encPos) :=
      ComputableInPolyTime.mapWithInput hvals
        ((ComputableInPolyTime.const true).prod (.snd _ _))
    exact (ComputableInPolyTime.listAppend encPos).comp (h0.prod h1)
  let encParam := encPair (encPair encGcInstance (encList encBits)) (encList encPos)
  have hparam : ComputableInPolyTime (fun p : GcInstance × ℕ =>
      let vals := Cslib.BitString.enumList (gcCappedVars p)
      ((p.1, vals), vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))))
      encIn encParam :=
    (hI.prod hvals).prod hallPos
  have hcount : ComputableInPolyTime (fun p : GcInstance × ℕ =>
      (let vals := Cslib.BitString.enumList (gcCappedVars p)
       vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))).length + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.length_list encPos).comp hallPos)
      (.const 1)
  have hgood : ComputableInPolyTime
      (fun q : (((GcInstance × List (List Bool)) × List (Bool × List Bool)) ×
          List (Bool × List Bool)) × (Bool × List Bool) =>
        gcMarkGood q.1.1.1.1 q.1.1.1.2 q.1.2 q.2)
      (encPair (encPair encParam (encList encPos)) encPos) encBool := by
    unfold gcMarkGood
    let encQ := encPair (encPair encParam (encList encPos)) encPos
    have hqI : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encGcInstance :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hqVals : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hqM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encPos) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hqPos1 : ComputableInPolyTime (fun q : _ => q.2.1) encQ encBool :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqPos2 : ComputableInPolyTime (fun q : _ => q.2.2) encQ encBits :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hbrT : ComputableInPolyTime
        (fun q : _ => q.1.1.1.2.any fun α' =>
          validMoveList q.1.1.1.1 true q.2.2 α' && decide ((false, α') ∈ q.1.2))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hqVals ?_
      have hv := computableInPolyTime_validMoveList.comp
        (((hqI.comp (.fst _ _)).prod (.const true)).prod
          ((hqPos2.comp (.fst _ _)).prod (.snd _ _)))
      have hm := ComputableInPolyTime.decide_mem (hqM.comp (.fst _ _))
        ((ComputableInPolyTime.const false).prod (.snd _ _))
      exact ComputableInPolyTime.bool_and.comp (hv.prod hm)
    have hbrF : ComputableInPolyTime
        (fun q : _ => q.1.1.1.2.all fun α' =>
          !validMoveList q.1.1.1.1 false q.2.2 α' || decide ((true, α') ∈ q.1.2))
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hqVals ?_
      have hv := ComputableInPolyTime.bool_not.comp (computableInPolyTime_validMoveList.comp
        (((hqI.comp (.fst _ _)).prod (.const false)).prod
          ((hqPos2.comp (.fst _ _)).prod (.snd _ _))))
      have hm := ComputableInPolyTime.decide_mem (hqM.comp (.fst _ _))
        ((ComputableInPolyTime.const true).prod (.snd _ _))
      exact ComputableInPolyTime.bool_or' hv hm
    exact ComputableInPolyTime.ite' hqPos1 hbrT hbrF
  let iterStep : ((GcInstance × List (List Bool)) × List (Bool × List Bool)) →
      List (Bool × List Bool) → List (Bool × List Bool) :=
    fun param marked => gcMarkStep param.1.1 param.1.2 param.2 marked
  have hstep : ComputableInPolyTime
      (fun q : ((GcInstance × List (List Bool)) × List (Bool × List Bool)) ×
          List (Bool × List Bool) => iterStep q.1 q.2)
      (encPair encParam (encList encPos)) (encList encPos) := by
    dsimp only [iterStep]
    unfold gcMarkStep
    exact ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) hgood
  have hiter : ComputableInPolyTime
      (fun p : GcInstance × ℕ =>
        let vals := Cslib.BitString.enumList (gcCappedVars p)
        let allPos := vals.map (fun v => (false, v)) ++ vals.map (fun v => (true, v))
        (gcMarkStep p.1 vals allPos)^[allPos.length + 1] [])
      encIn (encList encPos) := by
    refine ComputableInPolyTime.iterateWith (step := iterStep) hparam hcount (.const []) hstep
      (hallPos.polyBounded_length.add (.const 1)) fun p i _ =>
        (length_encList_sublist encPos ?_).trans (Nat.le_succ _)
    cases i with
    | zero => exact List.nil_sublist _
    | succ _ =>
      rw [Function.iterate_succ_apply']
      exact List.filter_sublist
  have hinitPos : ComputableInPolyTime (fun p : GcInstance × ℕ => (true, p.1.initVal))
      encIn encPos :=
    (ComputableInPolyTime.const true).prod (computableInPolyTime_gcInitVal.comp hI)
  have hres := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_mem hiter hinitPos)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hwf) (.const false) hres

/-- The combinatorial game `Gc` is in `EXP` (Section 6.1). -/
theorem gcProblem_mem_EXP : GcProblem ∈ EXP encGcInstance := by
  have hL : ComputableInPolyTime (fun I : GcInstance => I.initVal.length)
      encGcInstance encUnary :=
    ComputableInPolyTime.length_bits.comp computableInPolyTime_gcInitVal
  have hset : GcProblem = {I | gcDecidePadded (I, 2 ^ I.initVal.length) = true} := by
    ext I
    exact (gcDecidePadded_two_pow_iff I).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad computableInPolyTime_gcDecidePadded hL

/-! ### Running example `ex:run` (Section 6.2.1) -/

/-- The running example `I_c = (φ, X₀, X₁, α_init)` from Example `ex:run` (Section 6.2.1):
`X₀ = {x, y}` (`0, 1`), `X₁ = {z}` (`2`), `t = 3`,
`φ = (x ∨ y ∨ z ∨ t) ∧ (¬x ∨ y ∨ ¬z ∨ ¬t)`, and `α_init` sets all variables to `true`. -/
@[expose] def exRunGc : GcInstance where
  numVars0 := 2
  numVars1 := 1
  clauses :=
    [ (((0, true), (1, true)), ((2, true), (3, true))),
      (((0, false), (1, true)), ((2, false), (3, false))) ]
  initVal := [true, true, true, true]

theorem exRunGc_numVars0 : exRunGc.numVars0 = 2 := rfl
theorem exRunGc_numVars1 : exRunGc.numVars1 = 1 := rfl
theorem exRunGc_numVars : exRunGc.numVars = 4 := by
  rw [GcInstance.numVars_eq, exRunGc_numVars0, exRunGc_numVars1]
theorem exRunGc_clauses : exRunGc.clauses =
    [ (((0, true), (1, true)), ((2, true), (3, true))),
      (((0, false), (1, true)), ((2, false), (3, false))) ] := rfl
theorem exRunGc_initVal : exRunGc.initVal = [true, true, true, true] := rfl

theorem exRunGc_wellFormed : exRunGc.WellFormed := by
  rw [← GcInstance.wellFormedBool_eq_true_iff]
  rfl

/-- Player 0 wins the running example `ex:run` by always setting `y := true` (Section 6.2.1). -/
theorem exRunGc_mem_GcProblem : exRunGc ∈ GcProblem := by
  refine ⟨exRunGc_wellFormed, ?_⟩
  rw [GcPlayer0Wins, gcPlayer0WinsFrom_iff_exists_strategy]
  refine ⟨fun β i => if i.val = 2 then β i else if i.val = 1 then true else false,
    fun _ _ => True, trivial, fun _ _ _ _ => trivial, ?_⟩
  intro β _
  refine ⟨?_, trivial⟩
  rw [GcInstance.validMove_false_iff]
  refine ⟨by simp [exRunGc], ?_, ?_⟩
  · intro i hge hlt
    have hi : i.val = 2 := by simp [exRunGc] at hge hlt; omega
    simp [hi]
  · rw [GcInstance.evalFormula_eq_true_iff]
    intro c hc
    simp only [exRunGc, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
    · rw [GcInstance.evalClause_eq_true_iff]
      right; left
      rw [GcInstance.evalLit_eq_true_of_lt (by simp [exRunGc, GcInstance.numVars_eq])]
      simp

end Papers.arxiv_1811_00483
