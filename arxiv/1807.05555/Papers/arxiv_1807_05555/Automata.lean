module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.Closure1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# Characteristic Automata, Parsing Tables (Definition 3.1), and LR(0)/LR(1)/LRm(1)

This module formalizes Section 3 (`sec:caapt`: Definition 3.1 `def:parsing_table` and Algorithm 1
`alg:generic-automaton`), Section 4 (`sec:slr`: LR(0)-automata and SLR(1) parsing tables),
Section 5 (`sec:lr`: LR(1)-automata and LR(1) parsing tables), and the first subsection of
Section 6 (`sec:lalr`: LRm(1)-automata and LALR(1) parsing tables) of Paola Quaglia,
*Briefly on Bottom-up* (`arXiv:1807.05555`).

## Main definitions

* `Papers.arxiv_1807_05555.CharacteristicAutomaton`: characteristic automaton `(𝒬, P₀, τ, prj)`.
* `Papers.arxiv_1807_05555.TableCol`, `ParseAction`, `parsingTable`, `IsConflictFree`:
  Definition 3.1 (`def:parsing_table`) and conflict-freeness (`main.tex` lines 519–599).
* `Papers.arxiv_1807_05555.buildStates`, `evalFromStep`: generic reachable-state automaton
  builder (Algorithm 1, `alg:generic-automaton`).
* `Papers.arxiv_1807_05555.lr0Automaton`, `laSLR`, `IsSLR1`: LR(0)-automaton and SLR(1) grammars.
* `Papers.arxiv_1807_05555.lr1Automaton`, `laLR`, `IsLR1`: LR(1)-automaton and LR(1) grammars.
* `Papers.arxiv_1807_05555.mergeClass`, `lrm1Automaton`, `laLRm`, `IsLALR1`: LRm(1)-automaton
  and LALR(1) grammars.

## Main results

* `Papers.arxiv_1807_05555.lr1Step_prj`, `lr1_eval_prj`: transitions of the LR(1)-automaton
  depend only on projections (`main.tex` lines 1140–1144).
* `Papers.arxiv_1807_05555.lrm1_states_card_eq_lr0`: the LRm(1)-automaton has the exact same
  number of states as the LR(0)-automaton (`main.tex` lines 1111–1112).
* `Papers.arxiv_1807_05555.isLR1_of_isLALR1`: every LALR(1) grammar is LR(1)
  (`main.tex` lines 602–604).
-/

public section

namespace Papers.arxiv_1807_05555

/-! ### Characteristic automata and Definition 3.1 (`def:parsing_table`) -/

section GenericAutomaton

variable {T N S : Type*}

/-- Partial transition function evaluation along a string of grammar symbols. -/
@[expose] def evalFromStep (step : S → Symbol T N → Option S) :
    S → List (Symbol T N) → Option S
  | P, [] => some P
  | P, Y :: γ =>
    match step P Y with
    | some Q => evalFromStep step Q γ
    | none => none

/-- Empty-string evaluation of `evalFromStep`. -/
theorem evalFromStep_nil (step : S → Symbol T N → Option S) (P : S) :
    evalFromStep step P [] = some P := rfl

/-- Single-symbol step recurrence for `evalFromStep`. -/
theorem evalFromStep_cons (step : S → Symbol T N → Option S) (P : S) (Y : Symbol T N)
    (γ : List (Symbol T N)) :
    evalFromStep step P (Y :: γ) =
      match step P Y with | some Q => evalFromStep step Q γ | none => none := rfl

theorem evalFromStep_append (step : S → Symbol T N → Option S) (P : S)
    (γ₁ γ₂ : List (Symbol T N)) :
    evalFromStep step P (γ₁ ++ γ₂) =
      (evalFromStep step P γ₁).bind fun Q ↦ evalFromStep step Q γ₂ := by
  induction γ₁ generalizing P with
  | nil => rfl
  | cons Y rest ih =>
    simp only [List.cons_append, evalFromStep]
    cases step P Y with
    | none => rfl
    | some Q => exact ih Q

theorem evalFromStep_append_singleton (step : S → Symbol T N → Option S) (P : S)
    (γ : List (Symbol T N)) (Y : Symbol T N) :
    evalFromStep step P (γ ++ [Y]) = (evalFromStep step P γ).bind fun Q ↦ step Q Y := by
  rw [evalFromStep_append]
  cases evalFromStep step P γ with
  | none => rfl
  | some Q =>
    simp only [Option.bind_some, evalFromStep]
    cases step Q Y <;> rfl

/-- A characteristic automaton (`main.tex` lines 473–487) with finite state set `states`, initial
state `initial`, partial transition function `step : S → Symbol T N → Option S`, and LR(0)-item
projection `proj : S → Finset (LR0Item T N)`. -/
@[ext]
structure CharacteristicAutomaton (T N S : Type*) where
  /-- Finite collection `𝒬` of states. -/
  states : Finset S
  /-- Initial state `P₀ ∈ 𝒬`. -/
  initial : S
  /-- Partial transition function `τ : 𝒬 × V ⇀ 𝒬`. -/
  step : S → Symbol T N → Option S
  /-- Projection of each state to its underlying set of LR(0)-items. -/
  proj : S → Finset (LR0Item T N)
  /-- The initial state belongs to `𝒬`. -/
  initial_mem : initial ∈ states
  /-- Transitions stay within `𝒬`. -/
  step_mem : ∀ P ∈ states, ∀ Y Q, step P Y = some Q → Q ∈ states

/-- Multi-step evaluation of a characteristic automaton from its initial state. -/
@[expose] def CharacteristicAutomaton.eval (A : CharacteristicAutomaton T N S)
    (γ : List (Symbol T N)) : Option S :=
  evalFromStep A.step A.initial γ

/-- Unfolding formula for `CharacteristicAutomaton.eval`. -/
theorem CharacteristicAutomaton.eval_eq (A : CharacteristicAutomaton T N S)
    (γ : List (Symbol T N)) :
    A.eval γ = evalFromStep A.step A.initial γ := rfl

/-- Evaluation on the empty string returns the initial state. -/
theorem CharacteristicAutomaton.eval_nil (A : CharacteristicAutomaton T N S) :
    A.eval [] = some A.initial := rfl

/-- Evaluation on `γ ++ [Y]` advances one step along `Y`. -/
theorem CharacteristicAutomaton.eval_append_singleton (A : CharacteristicAutomaton T N S)
    (γ : List (Symbol T N)) (Y : Symbol T N) :
    A.eval (γ ++ [Y]) = (A.eval γ).bind fun Q ↦ A.step Q Y :=
  evalFromStep_append_singleton A.step A.initial γ Y

theorem CharacteristicAutomaton.eval_mem (A : CharacteristicAutomaton T N S)
    {γ : List (Symbol T N)} {P : S} (h : A.eval γ = some P) : P ∈ A.states := by
  suffices ∀ (Q : S), Q ∈ A.states → evalFromStep A.step Q γ = some P → P ∈ A.states from
    this A.initial A.initial_mem h
  clear h
  induction γ with
  | nil =>
    intro Q hQ heq
    simp only [evalFromStep, Option.some.injEq] at heq
    rwa [← heq]
  | cons Y rest ih =>
    intro Q hQ heq
    simp only [evalFromStep] at heq
    cases hs : A.step Q Y with
    | none => simp [hs] at heq
    | some R =>
      simp only [hs] at heq
      exact ih R (A.step_mem Q hQ Y R hs) heq

/-- Final states `ℱ ⊆ 𝒬` of a characteristic automaton: states containing at least one reducing
item (`main.tex` lines 481–482). -/
@[expose] def CharacteristicAutomaton.finalStates [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S) : Finset S :=
  A.states.filter fun P ↦ decide (∃ it ∈ A.proj P, isReducing g it)

/-- Formula for `CharacteristicAutomaton.finalStates` as a filter on `A.states`. -/
theorem CharacteristicAutomaton.finalStates_eq [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S) :
    A.finalStates g = A.states.filter fun P ↦ decide (∃ it ∈ A.proj P, isReducing g it) := rfl

/-- A column of the parsing table `𝒬 × (V ∪ {$})` (Definition 3.1, `main.tex` line 527). -/
inductive TableCol (T N : Type*)
  | terminal (a : T)
  | nonterminal (A : N)
  | eof
  deriving Repr

instance instDecidableEqTableCol [DecidableEq T] [DecidableEq N] :
    DecidableEq (TableCol T N)
  | .terminal a, .terminal b =>
    match decEq a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .nonterminal a, .nonterminal b =>
    match decEq a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .eof, .eof => isTrue rfl
  | .terminal _, .nonterminal _ => isFalse (by intro h; cases h)
  | .terminal _, .eof => isFalse (by intro h; cases h)
  | .nonterminal _, .terminal _ => isFalse (by intro h; cases h)
  | .nonterminal _, .eof => isFalse (by intro h; cases h)
  | .eof, .terminal _ => isFalse (by intro h; cases h)
  | .eof, .nonterminal _ => isFalse (by intro h; cases h)

/-- A non-error directive inserted into a parsing-table entry (Definition 3.1, `main.tex`
lines 529–546). `Error` corresponds to an empty directive set on a terminal or `$` column. -/
inductive ParseAction (T N S : Type*)
  | shift (target : S)
  | reduce (rule : ContextFreeRule T N)
  | accept
  | goto (target : S)
  deriving Repr

instance instDecidableEqParseAction [DecidableEq T] [DecidableEq N] [DecidableEq S] :
    DecidableEq (ParseAction T N S)
  | .shift s₁, .shift s₂ =>
    match decEq s₁ s₂ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .reduce r₁, .reduce r₂ =>
    match decEq r₁ r₂ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .accept, .accept => isTrue rfl
  | .goto s₁, .goto s₂ =>
    match decEq s₁ s₂ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .shift _, .reduce _ => isFalse (by intro h; cases h)
  | .shift _, .accept => isFalse (by intro h; cases h)
  | .shift _, .goto _ => isFalse (by intro h; cases h)
  | .reduce _, .shift _ => isFalse (by intro h; cases h)
  | .reduce _, .accept => isFalse (by intro h; cases h)
  | .reduce _, .goto _ => isFalse (by intro h; cases h)
  | .accept, .shift _ => isFalse (by intro h; cases h)
  | .accept, .reduce _ => isFalse (by intro h; cases h)
  | .accept, .goto _ => isFalse (by intro h; cases h)
  | .goto _, .shift _ => isFalse (by intro h; cases h)
  | .goto _, .reduce _ => isFalse (by intro h; cases h)
  | .goto _, .accept => isFalse (by intro h; cases h)

/-- The lifted reducing LR(0)-item `A → β ·` in `𝒢'` corresponding to production `A → β` of `𝒢`. -/
@[expose] def reducingItemOfRule (r : ContextFreeRule T N) : LR0Item T (Option N) :=
  ⟨some r.input, r.output.map liftSymbol, []⟩

/-- Explicit constructor equality for `reducingItemOfRule`. -/
theorem reducingItemOfRule_eq (r : ContextFreeRule T N) :
    reducingItemOfRule r = ⟨some r.input, r.output.map liftSymbol, []⟩ := rfl

/-- Definition 3.1 (`def:parsing_table`, `main.tex` lines 519–547): parsing table entries for a
characteristic automaton `A` and lookahead function `LA : S → ContextFreeRule T g.NT → Finset
(Lookahead T)`. -/
@[expose] def parsingTable [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T))
    (P : S) : TableCol T g.NT → Finset (ParseAction T g.NT S)
  | .terminal a =>
    let shifts : Finset (ParseAction T g.NT S) :=
      match A.step P (Symbol.terminal a) with
      | some Q => {ParseAction.shift Q}
      | none => ∅
    let reduces : Finset (ParseAction T g.NT S) :=
      (g.rules.filter fun r ↦
        decide (reducingItemOfRule r ∈ A.proj P ∧ Lookahead.terminal a ∈ LA P r)).image
        ParseAction.reduce
    shifts ∪ reduces
  | .eof =>
    let acc : Finset (ParseAction T g.NT S) :=
      if acceptingItem0 g ∈ A.proj P then {ParseAction.accept} else ∅
    let reduces : Finset (ParseAction T g.NT S) :=
      (g.rules.filter fun r ↦
        decide (reducingItemOfRule r ∈ A.proj P ∧ Lookahead.eof ∈ LA P r)).image
        ParseAction.reduce
    acc ∪ reduces
  | .nonterminal B =>
    match A.step P (Symbol.nonterminal (some B)) with
    | some Q => {ParseAction.goto Q}
    | none => ∅

/-- Membership of a `reduce` directive on a terminal column in `parsingTable`. -/
theorem reduce_mem_parsingTable_terminal_iff [DecidableEq T] [DecidableEq S]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)}
    {P : S} {a : T} {r : ContextFreeRule T g.NT} :
    ParseAction.reduce r ∈ parsingTable g A LA P (TableCol.terminal a) ↔
      r ∈ g.rules ∧ reducingItemOfRule r ∈ A.proj P ∧ Lookahead.terminal a ∈ LA P r := by
  simp only [parsingTable, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (hsh | ⟨r', ⟨hr', hitem, hla⟩, heq⟩)
    · cases hstep : A.step P (Symbol.terminal a) <;> simp [hstep] at hsh
    · cases heq; exact ⟨hr', hitem, hla⟩
  · rintro ⟨hr, hitem, hla⟩
    exact Or.inr ⟨r, ⟨hr, hitem, hla⟩, rfl⟩

/-- An entry `(P, col)` is `Error` (Definition 3.1, line 541) when `col` is a terminal or `$` and
no shift, reduce, or accept directive applies. -/
def IsErrorEntry [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T))
    (P : S) (col : TableCol T g.NT) : Prop :=
  ((∃ a, col = TableCol.terminal a) ∨ col = TableCol.eof) ∧
    parsingTable g A LA P col = ∅

/-- A shift/reduce conflict at `(P, a)` (`main.tex` line 590). -/
def HasShiftReduceConflict [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T))
    (P : S) (a : T) : Prop :=
  ∃ Q r, ParseAction.shift Q ∈ parsingTable g A LA P (TableCol.terminal a) ∧
    ParseAction.reduce r ∈ parsingTable g A LA P (TableCol.terminal a)

/-- Unfolding characterization of `HasShiftReduceConflict`. -/
theorem hasShiftReduceConflict_iff [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)} {P : S} {a : T} :
    HasShiftReduceConflict g A LA P a ↔
      ∃ Q r, ParseAction.shift Q ∈ parsingTable g A LA P (TableCol.terminal a) ∧
        ParseAction.reduce r ∈ parsingTable g A LA P (TableCol.terminal a) := Iff.rfl

/-- A reduce/reduce conflict at `(P, col)` (`main.tex` line 591). -/
def HasReduceReduceConflict [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T))
    (P : S) (col : TableCol T g.NT) : Prop :=
  ∃ r₁ r₂, r₁ ≠ r₂ ∧
    ParseAction.reduce r₁ ∈ parsingTable g A LA P col ∧
    ParseAction.reduce r₂ ∈ parsingTable g A LA P col

/-- Unfolding characterization of `HasReduceReduceConflict`. -/
theorem hasReduceReduceConflict_iff [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)} {P : S} {col : TableCol T g.NT} :
    HasReduceReduceConflict g A LA P col ↔
      ∃ r₁ r₂, r₁ ≠ r₂ ∧
        ParseAction.reduce r₁ ∈ parsingTable g A LA P col ∧
        ParseAction.reduce r₂ ∈ parsingTable g A LA P col := Iff.rfl

/-- Conflict-freeness of a parsing table (`main.tex` lines 589–599): every entry `(P, Y)` with
`P ∈ A.states` contains at most one directive. -/
def IsConflictFree [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)) : Prop :=
  ∀ P ∈ A.states, ∀ col : TableCol T g.NT, (parsingTable g A LA P col).card ≤ 1

/-- Unfolding characterization of `IsConflictFree`. -/
theorem isConflictFree_iff [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)} :
    IsConflictFree g A LA ↔
      ∀ P ∈ A.states, ∀ col : TableCol T g.NT, (parsingTable g A LA P col).card ≤ 1 := Iff.rfl

/-- Any shift/reduce conflict refutes conflict-freeness. -/
theorem not_isConflictFree_of_shiftReduce [DecidableEq T] [DecidableEq S]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)}
    {P : S} (hP : P ∈ A.states) {a : T} (hconf : HasShiftReduceConflict g A LA P a) :
    ¬ IsConflictFree g A LA := by
  intro hcf
  rcases hconf with ⟨Q, r, hsh, hred⟩
  have hle := hcf P hP (TableCol.terminal a)
  have hpair : ({ParseAction.shift Q, ParseAction.reduce r} :
      Finset (ParseAction T g.NT S)) ⊆ parsingTable g A LA P (TableCol.terminal a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hsh
    · exact hred
  have hcard : ({ParseAction.shift Q, ParseAction.reduce r} :
      Finset (ParseAction T g.NT S)).card = 2 := by
    rw [Finset.card_pair]; intro h; cases h
  have h2 := hcard ▸ Finset.card_le_card hpair
  omega

/-- Any reduce/reduce conflict refutes conflict-freeness. -/
theorem not_isConflictFree_of_reduceReduce [DecidableEq T] [DecidableEq S]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)}
    {P : S} (hP : P ∈ A.states) {col : TableCol T g.NT}
    (hconf : HasReduceReduceConflict g A LA P col) :
    ¬ IsConflictFree g A LA := by
  intro hcf
  rcases hconf with ⟨r₁, r₂, hne, hr₁, hr₂⟩
  have hle := hcf P hP col
  have hpair : ({ParseAction.reduce r₁, ParseAction.reduce r₂} :
      Finset (ParseAction T g.NT S)) ⊆ parsingTable g A LA P col := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hr₁
    · exact hr₂
  have hcard : ({ParseAction.reduce r₁, ParseAction.reduce r₂} :
      Finset (ParseAction T g.NT S)).card = 2 := by
    rw [Finset.card_pair]; intro h; exact hne (ParseAction.reduce.inj h)
  have h2 := hcard ▸ Finset.card_le_card hpair
  omega

/-- Active symbols of the enriched grammar `𝒢'`: `S` plus all symbols occurring in rule bodies
of `𝒢` (lifted). Every transition label of any valid automaton lies in `activeSymbols g`. -/
@[expose] def activeSymbols [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (Symbol T (Option g.NT)) :=
  insert (Symbol.nonterminal (some g.initial))
    (g.rules.biUnion fun r ↦ (r.output.map liftSymbol).toFinset)

theorem mem_activeSymbols_of_item_after [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {it : LR0Item T (Option g.NT)} (hit : it ∈ allLR0Items (augment g))
    {Y : Symbol T (Option g.NT)} {β : List (Symbol T (Option g.NT))}
    (ha : it.after = Y :: β) :
    Y ∈ activeSymbols g := by
  have hr : it.toRule ∈ (augment g).rules := (mem_allLR0Items_iff (augment g)).mp hit
  have hYmem : Y ∈ it.toRule.output := by rw [LR0Item.toRule_output, ha]; simp
  rcases (mem_augment_rules_iff g).mp hr with heq | ⟨r₀, hr₀, heq⟩
  · rw [heq, startRule_output] at hYmem
    simp only [List.mem_singleton] at hYmem
    subst hYmem
    exact Finset.mem_insert_self _ _
  · rw [← heq] at hYmem
    simp only [activeSymbols, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨r₀, hr₀, hYmem⟩

/-- Active terminal/eof columns sufficient to test conflict-freeness (`activeTerms g ∪ {$}`). -/
@[expose] def activeActionCols [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (TableCol T g.NT) :=
  insert TableCol.eof ((activeTerms g).image TableCol.terminal)

/-- Computable conflict-freeness test over all states and active action columns. -/
@[expose] def checkConflictFree [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)) : Bool :=
  decide (∀ P ∈ A.states, ∀ col ∈ activeActionCols g, (parsingTable g A LA P col).card ≤ 1)

/-- Explicit formula for `checkConflictFree`. -/
theorem checkConflictFree_eq [DecidableEq T] [DecidableEq S] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (A : CharacteristicAutomaton T (Option g.NT) S)
    (LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)) :
    checkConflictFree g A LA =
      decide (∀ P ∈ A.states, ∀ col ∈ activeActionCols g,
        (parsingTable g A LA P col).card ≤ 1) := rfl

/-- `checkConflictFree` is exact whenever all transitions and lookaheads stay within active
symbols and active lookaheads. -/
theorem checkConflictFree_eq_true_iff [DecidableEq T] [DecidableEq S]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : CharacteristicAutomaton T (Option g.NT) S}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)}
    (hstep_act : ∀ P ∈ A.states, ∀ a Q, A.step P (Symbol.terminal a) = some Q → a ∈ activeTerms g)
    (hla_act : ∀ P ∈ A.states, ∀ r ∈ g.rules, LA P r ⊆ activeLookaheads g) :
    checkConflictFree g A LA = true ↔ IsConflictFree g A LA := by
  simp only [checkConflictFree, decide_eq_true_eq, IsConflictFree]
  constructor
  · intro h P hP col
    cases col with
    | nonterminal B =>
      simp only [parsingTable]
      cases A.step P (Symbol.nonterminal (some B)) <;> simp
    | eof =>
      exact h P hP TableCol.eof (Finset.mem_insert_self _ _)
    | terminal a =>
      by_cases ha : a ∈ activeTerms g
      · exact h P hP (TableCol.terminal a)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
      · have hnone : A.step P (Symbol.terminal a) = none := by
          cases hs : A.step P (Symbol.terminal a) with
          | none => rfl
          | some Q => exact absurd (hstep_act P hP a Q hs) ha
        have hred : (g.rules.filter fun r ↦
            decide (reducingItemOfRule r ∈ A.proj P ∧ Lookahead.terminal a ∈ LA P r)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hdec
          have hmem := (of_decide_eq_true hdec).2
          have hact := mem_activeLookaheads_iff.mp (hla_act P hP r hr hmem)
          rcases hact with hbot | ⟨b, hb, hba⟩
          · cases hbot
          · cases hba; exact ha hb
        simp only [parsingTable, hnone, hred]
        simp
  · intro h P hP col _
    exact h P hP col

/-! ### Algorithm 1 (`alg:generic-automaton`): reachable-state fixed point -/

/-- One step of reachable-state expansion over `syms` (`main.tex` Alg. 1, lines 561–579). -/
@[expose] def statesStep [DecidableEq S] (step : S → Symbol T N → Option S)
    (syms : Finset (Symbol T N)) (Q : Finset S) : Finset S :=
  Q.biUnion fun P ↦ syms.biUnion fun Y ↦
    match step P Y with
    | some R => {R}
    | none => ∅

/-- Generic reachable-state set computed by Algorithm 1 (`alg:generic-automaton`) using bound
`bound` (stops immediately upon convergence). -/
@[expose] def buildStates [DecidableEq S] (step : S → Symbol T N → Option S)
    (syms : Finset (Symbol T N)) (bound : ℕ) (P₀ : S) : Finset S :=
  lfpStep (statesStep step syms) bound {P₀}

/-- Early-convergence equality for `buildStates`: if `k ≤ bound` steps already yield a set closed
under `step` over `syms`, then `bound` steps produce the exact same state set. -/
theorem buildStates_eq_of_small_fuel [DecidableEq S]
    (step : S → Symbol T N → Option S) (syms : Finset (Symbol T N))
    {k bound : ℕ} (P₀ : S) (hle : k ≤ bound)
    (hclosed : let R := buildStates step syms k P₀
      ∀ P ∈ R, ∀ Y ∈ syms, (step P Y).all (fun Q ↦ decide (Q ∈ R)) = true) :
    buildStates step syms bound P₀ = buildStates step syms k P₀ := by
  have hfix : let R := buildStates step syms k P₀
      R ∪ statesStep step syms R = R := by
    ext Q
    simp only [Finset.mem_union, statesStep, Finset.mem_biUnion, or_iff_left_iff_imp]
    rintro ⟨P, hP, Y, hY, hQ⟩
    cases hs : step P Y with
    | none => simp [hs] at hQ
    | some R' =>
      simp only [hs, Finset.mem_singleton] at hQ
      subst hQ
      have h := hclosed P hP Y hY
      rw [hs] at h
      simpa using h
  have heq : bound = k + (bound - k) := (Nat.add_sub_of_le hle).symm
  rw [buildStates, heq, lfpStep_add]
  exact lfpStep_eq_of_fixed (statesStep step syms) hfix (bound - k)

theorem initial_mem_buildStates [DecidableEq S] (step : S → Symbol T N → Option S)
    (syms : Finset (Symbol T N)) (bound : ℕ) (P₀ : S) :
    P₀ ∈ buildStates step syms bound P₀ :=
  subset_lfpStep (statesStep step syms) bound {P₀} (Finset.mem_singleton_self _)

/-- Reachability characterization of `buildStates`: every element is reachable from `P₀` along
some symbol string `γ`, and conversely every reachable state belongs to `buildStates` whenever
all reachable states lie inside a finite universe `U` of cardinality `≤ bound`. -/
theorem mem_buildStates_iff [DecidableEq S] {step : S → Symbol T N → Option S}
    {syms : Finset (Symbol T N)} {bound : ℕ} {P₀ : S} {U : Finset S}
    (hP₀ : P₀ ∈ U) (hU : ∀ P ∈ U, ∀ Y Q, step P Y = some Q → Y ∈ syms ∧ Q ∈ U)
    (hcard : U.card ≤ bound) (P : S) :
    P ∈ buildStates step syms bound P₀ ↔
      ∃ γ : List (Symbol T N), evalFromStep step P₀ γ = some P := by
  have hstepU : ∀ Q ⊆ U, statesStep step syms Q ⊆ U := by
    intro Q hQ R hR
    simp only [statesStep, Finset.mem_biUnion] at hR
    rcases hR with ⟨P', hP', Y, _, hmem⟩
    cases hs : step P' Y with
    | none => simp [hs] at hmem
    | some R' =>
      simp only [hs, Finset.mem_singleton] at hmem
      subst R
      exact (hU P' (hQ hP') Y R' hs).2
  have hclosed : statesStep step syms (buildStates step syms bound P₀) ⊆
      buildStates step syms bound P₀ :=
    step_subset_lfpStep hstepU bound (Finset.singleton_subset_iff.mpr hP₀) (by omega)
  have hsubU : buildStates step syms bound P₀ ⊆ U :=
    lfpStep_subset_of_closed hstepU bound (Finset.singleton_subset_iff.mpr hP₀)
  constructor
  · intro hP
    suffices ∀ n (Q : Finset S),
        (∀ R ∈ Q, ∃ γ, evalFromStep step P₀ γ = some R) →
        ∀ R ∈ lfpStep (statesStep step syms) n Q, ∃ γ, evalFromStep step P₀ γ = some R by
      exact this bound {P₀} (fun R hR ↦ ⟨[], by simp [Finset.mem_singleton.mp hR, evalFromStep]⟩)
        P hP
    intro n
    induction n with
    | zero => intro Q hQ R hR; exact hQ R hR
    | succ m ih =>
      intro Q hQ R hR
      rw [lfpStep_succ] at hR
      split_ifs at hR
      · exact hQ R hR
      · apply ih (Q ∪ statesStep step syms Q) _ R hR
        intro X hX
        rcases Finset.mem_union.mp hX with h1 | h2
        · exact hQ X h1
        · simp only [statesStep, Finset.mem_biUnion] at h2
          rcases h2 with ⟨P', hP', Y, _, hmem⟩
          cases hs : step P' Y with
          | none => simp [hs] at hmem
          | some R' =>
            simp only [hs, Finset.mem_singleton] at hmem
            subst hmem
            rcases hQ P' hP' with ⟨γ, hγ⟩
            refine ⟨γ ++ [Y], ?_⟩
            rw [evalFromStep_append_singleton, hγ, Option.bind_some, hs]
  · rintro ⟨γ, hγ⟩
    suffices ∀ (γ : List (Symbol T N)) (R : S),
        evalFromStep step P₀ γ = some R → R ∈ buildStates step syms bound P₀ from
      this γ P hγ
    intro γ'
    induction γ' using List.reverseRecOn with
    | nil =>
      intro R hR
      simp only [evalFromStep, Option.some.injEq] at hR
      subst hR
      exact initial_mem_buildStates step syms bound P₀
    | append_singleton γ₁ Y ih =>
      intro R hR
      rw [evalFromStep_append_singleton] at hR
      cases hmid : evalFromStep step P₀ γ₁ with
      | none => simp [hmid] at hR
      | some Q =>
        simp only [hmid, Option.bind_some] at hR
        have hQ : Q ∈ buildStates step syms bound P₀ := ih Q hmid
        have hY : Y ∈ syms := (hU Q (hsubU hQ) Y R hR).1
        apply hclosed
        simp only [statesStep, Finset.mem_biUnion]
        exact ⟨Q, hQ, Y, hY, by simp [hR]⟩

end GenericAutomaton

/-! ### LR(0)-automaton and SLR(1) grammars (§4, `sec:slr`) -/

section LR0Automaton

variable {T : Type*} [DecidableEq T]

/-- Initial state `P₀ = closure₀({S' → · S})` of the LR(0)-automaton (`main.tex` line 698). -/
@[expose] def lr0Init (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (LR0Item T (Option g.NT)) :=
  closure0 (augment g) {initialItem0 g}

/-- Transition function `τ` of the LR(0)-automaton (`main.tex` lines 691–704). -/
@[expose] def lr0Step (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    Option (Finset (LR0Item T (Option g.NT))) :=
  let tmp := gotoKernel0 P Y
  if tmp.Nonempty then some (closure0 (augment g) tmp) else none

/-- Formula for `lr0Step`. -/
theorem lr0Step_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    lr0Step g P Y =
      if (gotoKernel0 P Y).Nonempty then some (closure0 (augment g) (gotoKernel0 P Y))
      else none := rfl

/-- Upper bound `2^|allLR0Items 𝒢'|` on the number of states of the LR(0)-automaton. -/
def lr0Bound (g : ContextFreeGrammar T) [DecidableEq g.NT] : ℕ :=
  2 ^ (allLR0Items (augment g)).card

/-- Explicit formula for `lr0Bound`. -/
theorem lr0Bound_eq (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    lr0Bound g = 2 ^ (allLR0Items (augment g)).card := by rfl

private theorem lr0Init_subset_all (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    lr0Init g ⊆ allLR0Items (augment g) := by
  apply closure0_subset_allLR0Items
  intro it hit
  simp only [Finset.mem_singleton] at hit
  subst hit
  rw [mem_allLR0Items_iff]
  exact (mem_augment_rules_iff g).mpr (Or.inl rfl)

private theorem lr0Step_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T (Option g.NT))} (hP : P ⊆ allLR0Items (augment g))
    {Y : Symbol T (Option g.NT)} {Q : Finset (LR0Item T (Option g.NT))}
    (hstep : lr0Step g P Y = some Q) :
    Y ∈ activeSymbols g ∧ Q ⊆ allLR0Items (augment g) := by
  simp only [lr0Step] at hstep
  split_ifs at hstep with hne
  simp only [Option.some.injEq] at hstep
  subst hstep
  rcases hne with ⟨it, hit⟩
  rcases mem_gotoKernel0_iff.mp hit with ⟨α, hmem, _⟩
  exact ⟨mem_activeSymbols_of_item_after g (hP hmem) rfl,
    closure0_subset_allLR0Items (augment g) (gotoKernel0_subset_allLR0Items (augment g) hP Y)⟩

/-- The LR(0)-automaton for `𝒢` (§4, `main.tex` lines 676–704). -/
@[expose] def lr0Automaton (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    CharacteristicAutomaton T (Option g.NT) (Finset (LR0Item T (Option g.NT))) where
  states := buildStates (lr0Step g) (activeSymbols g) (lr0Bound g) (lr0Init g)
  initial := lr0Init g
  step := lr0Step g
  proj := id
  initial_mem := initial_mem_buildStates _ _ _ _
  step_mem := by
    intro P hP Y Q hstep
    have hiff := fun R ↦ mem_buildStates_iff
      (bound := lr0Bound g)
      (U := (allLR0Items (augment g)).powerset)
      (Finset.mem_powerset.mpr (lr0Init_subset_all g))
      (fun _ hR _ _ hs ↦
        have ⟨hZ, hS⟩ := lr0Step_spec g (Finset.mem_powerset.mp hR) hs
        ⟨hZ, Finset.mem_powerset.mpr hS⟩)
      (by simp [lr0Bound]) R
    rcases (hiff P).mp hP with ⟨γ, hγ⟩
    refine (hiff Q).mpr ⟨γ ++ [Y], ?_⟩
    rw [evalFromStep_append_singleton, hγ, Option.bind_some, hstep]

/-- Initial state of `lr0Automaton g`. -/
theorem lr0Automaton_initial (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr0Automaton g).initial = lr0Init g := rfl

/-- Step function of `lr0Automaton g`. -/
theorem lr0Automaton_step (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr0Automaton g).step = lr0Step g := rfl

/-- Projection function of `lr0Automaton g`. -/
theorem lr0Automaton_proj (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr0Automaton g).proj = id := rfl

theorem mem_lr0Automaton_states_iff (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T (Option g.NT))} :
    P ∈ (lr0Automaton g).states ↔ ∃ γ, (lr0Automaton g).eval γ = some P :=
  mem_buildStates_iff
    (U := (allLR0Items (augment g)).powerset)
    (Finset.mem_powerset.mpr (lr0Init_subset_all g))
    (fun _ hR _ _ hs ↦
      have ⟨hZ, hS⟩ := lr0Step_spec g (Finset.mem_powerset.mp hR) hs
      ⟨hZ, Finset.mem_powerset.mpr hS⟩)
    (by simp [lr0Bound]) P

theorem lr0Automaton_state_subset_all (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T (Option g.NT))} (hP : P ∈ (lr0Automaton g).states) :
    P ⊆ allLR0Items (augment g) := by
  rcases (mem_lr0Automaton_states_iff g).mp hP with ⟨γ, hγ⟩
  suffices ∀ γ R, evalFromStep (lr0Step g) (lr0Init g) γ = some R →
      R ⊆ allLR0Items (augment g) from this γ P hγ
  intro γ'
  induction γ' using List.reverseRecOn with
  | nil =>
    intro R hR
    simp only [evalFromStep, Option.some.injEq] at hR
    subst hR
    exact lr0Init_subset_all g
  | append_singleton γ₁ Y ih =>
    intro R hR
    rw [evalFromStep_append_singleton] at hR
    cases hmid : evalFromStep (lr0Step g) (lr0Init g) γ₁ with
    | none => simp [hmid] at hR
    | some Q =>
      simp only [hmid, Option.bind_some] at hR
      exact (lr0Step_spec g (ih Q hmid) hR).2

/-- Every state of the LR(0)-automaton is uniquely determined by its kernel:
`P = closure₀(kernel(P))` (validating the kernel-matching test of Alg. 1 line 569). -/
theorem lr0Automaton_eq_closure0_kernel (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T (Option g.NT))} (hP : P ∈ (lr0Automaton g).states) :
    P = closure0 (augment g) (kernel0 g P) := by
  rcases (mem_lr0Automaton_states_iff g).mp hP with ⟨γ, hγ⟩
  cases γ using List.reverseRecOn with
  | nil =>
    simp only [CharacteristicAutomaton.eval, lr0Automaton, evalFromStep, Option.some.injEq] at hγ
    subst hγ
    have hker : kernel0 g (lr0Init g) = {initialItem0 g} := by
      apply kernel0_closure0_eq g
      · intro it hit
        simp only [Finset.mem_singleton] at hit; subst hit; exact Or.inl rfl
      · intro it hit
        simp only [Finset.mem_singleton] at hit; subst hit
        rw [mem_allLR0Items_iff]; exact (mem_augment_rules_iff g).mpr (Or.inl rfl)
    rw [hker]; rfl
  | append_singleton γ₁ Y =>
    simp only [CharacteristicAutomaton.eval, lr0Automaton] at hγ
    rw [evalFromStep_append_singleton] at hγ
    cases hmid : evalFromStep (lr0Step g) (lr0Init g) γ₁ with
    | none => simp [hmid] at hγ
    | some Q =>
      simp only [hmid, Option.bind_some, lr0Step] at hγ
      split_ifs at hγ with hne
      simp only [Option.some.injEq] at hγ
      subst hγ
      have hQval : Q ⊆ allLR0Items (augment g) :=
        lr0Automaton_state_subset_all g ((mem_lr0Automaton_states_iff g).mpr ⟨γ₁, hmid⟩)
      have hker : kernel0 g (closure0 (augment g) (gotoKernel0 Q Y)) = gotoKernel0 Q Y :=
        kernel0_closure0_eq g (fun it hit ↦ gotoKernel0_all_kernel g Q Y hit)
          (gotoKernel0_subset_allLR0Items (augment g) hQval Y)
      rw [hker]

/-- SLR(1) lookahead function `ℒ𝒜_SLR(P, A → β) = follow(A)` (`main.tex` line 685). -/
@[expose] def laSLR (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (_P : Finset (LR0Item T (Option g.NT))) (r : ContextFreeRule T g.NT) :
    Finset (Lookahead T) :=
  followSet g r.input

/-- Evaluation of `laSLR`. -/
theorem laSLR_apply (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T (Option g.NT))) (r : ContextFreeRule T g.NT) :
    laSLR g P r = followSet g r.input := rfl

/-- SLR(1) grammar predicate (`main.tex` lines 598–599 & §4): the SLR(1) parsing table is
conflict-free. -/
def IsSLR1 (g : ContextFreeGrammar T) [DecidableEq g.NT] : Prop :=
  IsConflictFree g (lr0Automaton g) (laSLR g)

/-- Unfolding characterization of `IsSLR1`. -/
theorem isSLR1_iff (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsSLR1 g ↔ IsConflictFree g (lr0Automaton g) (laSLR g) :=
  Iff.rfl

end LR0Automaton

/-! ### LR(1)-automaton and LR(1) grammars (§5, `sec:lr`) -/

section LR1Automaton

variable {T : Type*} [DecidableEq T]

/-- Initial state `P₀ = closure₁({[S' → · S, {$}]})` of the LR(1)-automaton (`main.tex` line
925). -/
@[expose] def lr1Init (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (LR1Item T (Option g.NT)) :=
  closure1 (augment g) Lookahead.terminal {⟨initialItem0 g, {Lookahead.eof}⟩}

/-- Formula for `lr1Init`. -/
theorem lr1Init_eq (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    lr1Init g = closure1 (augment g) Lookahead.terminal {⟨initialItem0 g, {Lookahead.eof}⟩} := rfl

/-- Transition function `τ_l` of the LR(1)-automaton (`main.tex` lines 918–931). -/
@[expose] def lr1Step (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR1Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    Option (Finset (LR1Item T (Option g.NT))) :=
  let tmp := gotoKernel P Y
  if tmp.Nonempty then some (closure1 (augment g) Lookahead.terminal tmp) else none

/-- Formula for `lr1Step`. -/
theorem lr1Step_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR1Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    lr1Step g P Y =
      if (gotoKernel P Y).Nonempty then some (closure1 (augment g) Lookahead.terminal
        (gotoKernel P Y))
      else none := rfl

/-- Upper bound `2^(|allLR0Items 𝒢'| · (|activeLookaheads 𝒢| + 1))` on the number of core-unique
LR(1)-states. -/
def lr1Bound (g : ContextFreeGrammar T) [DecidableEq g.NT] : ℕ :=
  2 ^ ((allLR0Items (augment g)).card * ((activeLookaheads g).card + 1))

/-- Explicit formula for `lr1Bound`. -/
theorem lr1Bound_eq (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    lr1Bound g = 2 ^ ((allLR0Items (augment g)).card * ((activeLookaheads g).card + 1)) := by rfl

private theorem activeTerms_augment_eq (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    activeTerms (augment g) = activeTerms g := by
  ext a
  simp only [mem_activeTerms_iff]
  constructor
  · rintro ⟨r, hr, hmem⟩
    rcases (mem_augment_rules_iff g).mp hr with rfl | ⟨r₀, hr₀, rfl⟩
    · rw [startRule_output] at hmem
      simp at hmem
    · rw [liftRule_output, List.mem_map] at hmem
      rcases hmem with ⟨Y, hY, hYeq⟩
      cases Y with
      | terminal b =>
        rw [liftSymbol_terminal] at hYeq
        cases hYeq
        exact ⟨r₀, hr₀, hY⟩
      | nonterminal _ =>
        rw [liftSymbol_nonterminal] at hYeq
        cases hYeq
  · rintro ⟨r₀, hr₀, hmem⟩
    refine ⟨liftRule r₀, (mem_augment_rules_iff g).mpr (Or.inr ⟨r₀, hr₀, rfl⟩), ?_⟩
    rw [liftRule_output, List.mem_map]
    exact ⟨Symbol.terminal a, hmem, rfl⟩

/-- Validity invariant for LR(1)-states: core-unique, cores in `allLR0Items (augment g)`, and
lookaheads in `activeLookaheads g`. -/
private def IsValidLR1State (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (L : Finset (LR1Item T (Option g.NT))) : Prop :=
  CoreUnique L ∧ prj L ⊆ allLR0Items (augment g) ∧
    ∀ it ∈ L, it.lookahead ⊆ activeLookaheads g

private theorem closure1_valid_lr1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {K : Finset (LR1Item T (Option g.NT))}
    (hKval : prj K ⊆ allLR0Items (augment g))
    (hKla : ∀ it ∈ K, it.lookahead ⊆ activeLookaheads g) :
    IsValidLR1State g (closure1 (augment g) Lookahead.terminal K) := by
  refine ⟨coreUnique_closure1 _ _ _, ?_, ?_⟩
  · rw [prj_closure1 (augment g)]
    exact closure0_subset_allLR0Items (augment g) hKval
  · intro it hit d hd
    have hmem : (it.core, d) ∈ closure1Pairs (augment g) Lookahead.terminal K := by
      rw [← mem_lookaheadOf_closure1_iff]
      exact mem_lookaheadOf_iff.mpr ⟨it, hit, rfl, hd⟩
    have hsub : closure1Pairs (augment g) Lookahead.terminal K ⊆
        allLR0Items (augment g) ×ˢ activeLookaheads g := by
      apply closure1Pairs_minimal (augment g) Lookahead.terminal
      · intro p hp
        rcases mem_itemsToPairs_iff.mp hp with ⟨k, hk, hcore, hd'⟩
        exact Finset.mem_product.mpr ⟨hcore ▸ hKval (Finset.mem_image_of_mem _ hk), hKla k hk hd'⟩
      · rintro ⟨qcore, qd⟩ hq
        rcases (mem_closure1PairStep_iff (augment g) Lookahead.terminal).mp hq with
          ⟨hbef, hr, p, hp, β, ha, hfw⟩
        rcases Finset.mem_product.mp hp with ⟨hpAll, hpLa⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [mem_allLR0Items_iff]
          rcases qcore with ⟨qlhs, qbef, qaft⟩
          simp only at hbef hr ⊢
          subst hbef
          simpa [LR0Item.toRule_mk] using hr
        · have hft : firstTerms (augment g) β ⊆ activeTerms g := by
            rw [← activeTerms_augment_eq g]
            have hrp := (mem_allLR0Items_iff (augment g)).mp hpAll
            exact firstTerms_subset_activeTerms_of_rule (augment g) hrp
              (fun X hX ↦ by rw [LR0Item.toRule_output, ha]; simp [hX])
          rcases (mem_firstWithLookahead_iff (augment g) Lookahead.terminal).mp hfw with
            ⟨a, ha', rfl⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hft ha'))
          · exact hpLa
    exact (Finset.mem_product.mp (hsub hmem)).2

private theorem lr1Init_valid (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsValidLR1State g (lr1Init g) := by
  apply closure1_valid_lr1
  · intro core hcore
    rcases mem_prj_iff.mp hcore with ⟨it, hit, rfl⟩
    simp only [Finset.mem_singleton] at hit
    subst hit
    rw [mem_allLR0Items_iff]; exact (mem_augment_rules_iff g).mpr (Or.inl rfl)
  · intro it hit
    simp only [Finset.mem_singleton] at hit; subst hit
    intro d hd
    simp only [Finset.mem_singleton] at hd; subst hd
    exact Finset.mem_insert_self _ _

private theorem lr1Step_valid (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : IsValidLR1State g L)
    {Y : Symbol T (Option g.NT)} {L' : Finset (LR1Item T (Option g.NT))}
    (hstep : lr1Step g L Y = some L') :
    Y ∈ activeSymbols g ∧ IsValidLR1State g L' := by
  simp only [lr1Step] at hstep
  split_ifs at hstep with hne
  simp only [Option.some.injEq] at hstep
  subst hstep
  rcases hne with ⟨it, hit⟩
  rcases mem_gotoKernel_iff.mp hit with ⟨α, hmem, _⟩
  have hY : Y ∈ activeSymbols g :=
    mem_activeSymbols_of_item_after g (hL.2.1 (Finset.mem_image_of_mem _ hmem)) rfl
  refine ⟨hY, closure1_valid_lr1 g ?_ ?_⟩
  · rw [prj_gotoKernel]; exact gotoKernel0_subset_allLR0Items (augment g) hL.2.1 Y
  · intro k hk
    rcases mem_gotoKernel_iff.mp hk with ⟨α', hmem', _⟩
    exact hL.2.2 ⟨⟨k.core.lhs, α', Y :: k.core.after⟩, k.lookahead⟩ hmem'

/-- Finite universe of valid core-unique LR(1)-states (used strictly in `Prop` proofs). -/
private noncomputable def lr1Universe (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (Finset (LR1Item T (Option g.NT))) := by
  classical
  let itemU : Finset (LR1Item T (Option g.NT)) :=
    (allLR0Items (augment g)).biUnion fun core ↦
      (activeLookaheads g).powerset.image fun la ↦ ⟨core, la⟩
  exact itemU.powerset.filter fun L ↦ CoreUnique L

private theorem mem_lr1Universe_of_valid (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : IsValidLR1State g L) :
    L ∈ lr1Universe g := by
  classical
  simp only [lr1Universe, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun it hit ↦ ?_, hL.1⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
  exact ⟨it.core, hL.2.1 (Finset.mem_image_of_mem _ hit), it.lookahead, hL.2.2 it hit, rfl⟩

private theorem valid_of_mem_lr1Universe (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ lr1Universe g) :
    IsValidLR1State g L := by
  classical
  simp only [lr1Universe, Finset.mem_filter, Finset.mem_powerset] at hL
  refine ⟨hL.2, ?_, ?_⟩
  · intro core hcore
    rcases Finset.mem_image.mp hcore with ⟨it, hit, rfl⟩
    have hmem := hL.1 hit
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hmem
    rcases hmem with ⟨c, hc, la, _, heq⟩
    have hc_eq : c = it.core := congrArg LookaheadItem.core heq
    rwa [← hc_eq]
  · intro it hit
    have hmem := hL.1 hit
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hmem
    rcases hmem with ⟨c, _, la, hla, heq⟩
    have hla_eq : la = it.lookahead := congrArg LookaheadItem.lookahead heq
    rwa [← hla_eq]

private theorem card_lr1Universe_le (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr1Universe g).card ≤ lr1Bound g := by
  classical
  let I := allLR0Items (augment g)
  let A := activeLookaheads g
  let target : Finset (Finset (LR0Item T (Option g.NT)) ×
      Finset (LR0Item T (Option g.NT) × Lookahead T)) :=
    I.powerset ×ˢ (I ×ˢ A).powerset
  have hinj : Set.InjOn (fun L : Finset (LR1Item T (Option g.NT)) ↦ (prj L, itemsToPairs L))
      (lr1Universe g : Set (Finset (LR1Item T (Option g.NT)))) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have hU₁ := (valid_of_mem_lr1Universe g hL₁).1
    have hU₂ := (valid_of_mem_lr1Universe g hL₂).1
    rcases Prod.mk.inj heq with ⟨hprj, hpairs⟩
    have hla : ∀ core, lookaheadOf L₁ core = lookaheadOf L₂ core := by
      intro core
      ext d
      have h1 : d ∈ lookaheadOf L₁ core ↔ (core, d) ∈ itemsToPairs L₁ := by
        rw [mem_lookaheadOf_iff, mem_itemsToPairs_iff]
      have h2 : d ∈ lookaheadOf L₂ core ↔ (core, d) ∈ itemsToPairs L₂ := by
        rw [mem_lookaheadOf_iff, mem_itemsToPairs_iff]
      rw [h1, h2, hpairs]
    ext it
    constructor
    · intro hit
      have hc : it.core ∈ prj L₂ := hprj ▸ Finset.mem_image_of_mem _ hit
      rcases Finset.mem_image.mp hc with ⟨it₂, hit₂, hc₂⟩
      have hla_eq : it.lookahead = it₂.lookahead := by
        rw [← lookaheadOf_eq_of_coreUnique hU₁ hit, hla, ← hc₂,
          lookaheadOf_eq_of_coreUnique hU₂ hit₂]
      have hEq : it = it₂ := LookaheadItem.ext hc₂.symm hla_eq
      rwa [hEq]
    · intro hit
      have hc : it.core ∈ prj L₁ := hprj.symm ▸ Finset.mem_image_of_mem _ hit
      rcases Finset.mem_image.mp hc with ⟨it₁, hit₁, hc₁⟩
      have hla_eq : it.lookahead = it₁.lookahead := by
        rw [← lookaheadOf_eq_of_coreUnique hU₂ hit, ← hla, ← hc₁,
          lookaheadOf_eq_of_coreUnique hU₁ hit₁]
      have hEq : it = it₁ := LookaheadItem.ext hc₁.symm hla_eq
      rwa [hEq]
  have hmaps : Set.MapsTo (fun L : Finset (LR1Item T (Option g.NT)) ↦ (prj L, itemsToPairs L))
      (lr1Universe g : Set (Finset (LR1Item T (Option g.NT))))
      (target : Set _) := by
    intro L hL
    have hv := valid_of_mem_lr1Universe g hL
    simp only [Finset.mem_coe, target, Finset.mem_product, Finset.mem_powerset]
    refine ⟨hv.2.1, fun p hp ↦ ?_⟩
    rcases mem_itemsToPairs_iff.mp hp with ⟨it, hit, hcore, hd⟩
    exact Finset.mem_product.mpr ⟨hcore ▸ hv.2.1 (Finset.mem_image_of_mem _ hit), hv.2.2 it hit hd⟩
  have hle : (lr1Universe g).card ≤ target.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard_t : target.card = lr1Bound g := by
    simp only [target, lr1Bound, I, A, Finset.card_product, Finset.card_powerset]
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  exact hcard_t ▸ hle

/-- The LR(1)-automaton `𝒜_l` for `𝒢` (§5, `main.tex` lines 900–931). -/
@[expose] def lr1Automaton (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    CharacteristicAutomaton T (Option g.NT) (Finset (LR1Item T (Option g.NT))) where
  states := buildStates (lr1Step g) (activeSymbols g) (lr1Bound g) (lr1Init g)
  initial := lr1Init g
  step := lr1Step g
  proj := prj
  initial_mem := initial_mem_buildStates _ _ _ _
  step_mem := by
    intro P hP Y Q hstep
    have hiff := fun R ↦ mem_buildStates_iff
      (U := lr1Universe g)
      (mem_lr1Universe_of_valid g (lr1Init_valid g))
      (fun _ hR _ _ hs ↦
        have ⟨hZ, hS⟩ := lr1Step_valid g (valid_of_mem_lr1Universe g hR) hs
        ⟨hZ, mem_lr1Universe_of_valid g hS⟩)
      (card_lr1Universe_le g) R
    rcases (hiff P).mp hP with ⟨γ, hγ⟩
    refine (hiff Q).mpr ⟨γ ++ [Y], ?_⟩
    rw [evalFromStep_append_singleton, hγ, Option.bind_some, hstep]

/-- Initial state of `lr1Automaton g`. -/
theorem lr1Automaton_initial (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr1Automaton g).initial = lr1Init g := rfl

/-- Step function of `lr1Automaton g`. -/
theorem lr1Automaton_step (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr1Automaton g).step = lr1Step g := rfl

/-- Projection function of `lr1Automaton g`. -/
theorem lr1Automaton_proj (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lr1Automaton g).proj = prj := rfl

theorem mem_lr1Automaton_states_iff (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} :
    L ∈ (lr1Automaton g).states ↔ ∃ γ, (lr1Automaton g).eval γ = some L :=
  mem_buildStates_iff
    (U := lr1Universe g)
    (mem_lr1Universe_of_valid g (lr1Init_valid g))
    (fun _ hR _ _ hs ↦
      have ⟨hZ, hS⟩ := lr1Step_valid g (valid_of_mem_lr1Universe g hR) hs
      ⟨hZ, mem_lr1Universe_of_valid g hS⟩)
    (card_lr1Universe_le g) L

theorem lr1Automaton_state_coreUnique (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ (lr1Automaton g).states) :
    CoreUnique L := by
  rcases (mem_lr1Automaton_states_iff g).mp hL with ⟨γ, hγ⟩
  suffices ∀ γ R, evalFromStep (lr1Step g) (lr1Init g) γ = some R → IsValidLR1State g R from
    (this γ L hγ).1
  intro γ'
  induction γ' using List.reverseRecOn with
  | nil =>
    intro R hR
    simp only [evalFromStep, Option.some.injEq] at hR; subst hR
    exact lr1Init_valid g
  | append_singleton γ₁ Y ih =>
    intro R hR
    rw [evalFromStep_append_singleton] at hR
    cases hmid : evalFromStep (lr1Step g) (lr1Init g) γ₁ with
    | none => simp [hmid] at hR
    | some Q =>
      simp only [hmid, Option.bind_some] at hR
      exact (lr1Step_valid g (ih Q hmid) hR).2

/-- LR(1) lookahead function `ℒ𝒜_LR(P, A → β) = Δ` (`main.tex` line 909). -/
@[expose] def laLR (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR1Item T (Option g.NT))) (r : ContextFreeRule T g.NT) :
    Finset (Lookahead T) :=
  lookaheadOf P (reducingItemOfRule r)

/-- LR(1) grammar predicate (`main.tex` lines 598–599 & §5): the LR(1) parsing table is
conflict-free. -/
def IsLR1 (g : ContextFreeGrammar T) [DecidableEq g.NT] : Prop :=
  IsConflictFree g (lr1Automaton g) (laLR g)

/-- Unfolding characterization of `IsLR1`. -/
theorem isLR1_iff (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsLR1 g ↔ IsConflictFree g (lr1Automaton g) (laLR g) :=
  Iff.rfl

end LR1Automaton

/-! ### Projection invariance, LRm(1)-automata, and `LALR(1) ⊆ LR(1)` (§6, lines 1111–1158) -/

section LRm1Automaton

variable {T : Type*} [DecidableEq T]

/-- Section 6 observation (`main.tex` lines 1140–1144): transitions of `𝒜_l` depend only on
projections, and projecting `lr1Step g L Y` equals `lr0Step g (prj L) Y`. -/
theorem lr1Step_prj (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (L : Finset (LR1Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    (lr1Step g L Y).map prj = lr0Step g (prj L) Y := by
  simp only [lr1Step, lr0Step]
  have hne : (gotoKernel L Y).Nonempty ↔ (gotoKernel0 (prj L) Y).Nonempty := by
    rw [← prj_gotoKernel]
    exact Finset.image_nonempty.symm
  by_cases h1 : (gotoKernel L Y).Nonempty
  · have h2 : (gotoKernel0 (prj L) Y).Nonempty := hne.mp h1
    simp only [h1, h2, ↓reduceIte, Option.map_some]
    congr 1
    rw [prj_closure1 (g := augment g), prj_gotoKernel]
  · have h2 : ¬ (gotoKernel0 (prj L) Y).Nonempty := mt hne.mpr h1
    simp only [h1, h2, ↓reduceIte, Option.map_none]

/-- Multi-step projection commutes with evaluation of `𝒜_l` and `𝒜_0`. -/
theorem lr1_eval_prj (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (γ : List (Symbol T (Option g.NT))) :
    ((lr1Automaton g).eval γ).map prj = (lr0Automaton g).eval γ := by
  induction γ using List.reverseRecOn with
  | nil =>
    simp only [CharacteristicAutomaton.eval, lr1Automaton, lr0Automaton, evalFromStep,
      Option.map_some, lr1Init, lr0Init]
    congr 1
    rw [prj_closure1 (g := augment g)]
    congr 1
  | append_singleton γ₁ Y ih =>
    simp only [CharacteristicAutomaton.eval, lr1Automaton, lr0Automaton] at ih ⊢
    rw [evalFromStep_append_singleton, evalFromStep_append_singleton]
    cases hmid : evalFromStep (lr1Step g) (lr1Init g) γ₁ with
    | none =>
      have hmid0 : evalFromStep (lr0Step g) (lr0Init g) γ₁ = none := by
        simpa [hmid] using ih.symm
      simp [hmid0]
    | some L =>
      have hmid0 : evalFromStep (lr0Step g) (lr0Init g) γ₁ = some (prj L) := by
        simpa [hmid] using ih.symm
      simp only [Option.bind_some, hmid0]
      exact lr1Step_prj g L Y

/-- Every LR(1)-state projects to a state of the LR(0)-automaton. -/
theorem prj_mem_lr0_of_mem_lr1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {L : Finset (LR1Item T (Option g.NT))} (hL : L ∈ (lr1Automaton g).states) :
    prj L ∈ (lr0Automaton g).states := by
  rcases (mem_lr1Automaton_states_iff g).mp hL with ⟨γ, hγ⟩
  refine (mem_lr0Automaton_states_iff g).mpr ⟨γ, ?_⟩
  simpa [hγ] using (lr1_eval_prj g γ).symm

/-- Every LR(0)-state is the projection of at least one LR(1)-state. -/
theorem exists_lr1_prj_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {R : Finset (LR0Item T (Option g.NT))} (hR : R ∈ (lr0Automaton g).states) :
    ∃ L ∈ (lr1Automaton g).states, prj L = R := by
  rcases (mem_lr0Automaton_states_iff g).mp hR with ⟨γ, hγ⟩
  have hprj := lr1_eval_prj g γ
  rw [hγ] at hprj
  cases hev : (lr1Automaton g).eval γ with
  | none => simp [hev] at hprj
  | some L =>
    simp only [hev, Option.map_some, Option.some.injEq] at hprj
    exact ⟨L, (mem_lr1Automaton_states_iff g).mpr ⟨γ, hev⟩, hprj⟩

/-- Merged LRm(1) state corresponding to LR(0)-projection `R` (`main.tex` lines 1128–1133):
the union of all LR(1)-items across all states of `𝒜_l` having projection `R`. -/
@[expose] def mergeClass (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (R : Finset (LR0Item T (Option g.NT))) : Finset (LR1Item T (Option g.NT)) :=
  ((lr1Automaton g).states.filter fun L ↦ prj L = R).biUnion id

theorem prj_mergeClass (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {R : Finset (LR0Item T (Option g.NT))} (hR : R ∈ (lr0Automaton g).states) :
    prj (mergeClass g R) = R := by
  rcases exists_lr1_prj_eq g hR with ⟨L₀, hL₀, hprj₀⟩
  ext core
  constructor
  · intro hcore
    rcases Finset.mem_image.mp hcore with ⟨it, hit, rfl⟩
    rcases Finset.mem_biUnion.mp hit with ⟨L, hL, hitL⟩
    have hL' := Finset.mem_filter.mp hL
    rw [← hL'.2]
    exact Finset.mem_image_of_mem _ hitL
  · intro hcore
    rw [← hprj₀] at hcore
    rcases Finset.mem_image.mp hcore with ⟨it, hit, rfl⟩
    refine Finset.mem_image.mpr ⟨it, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, hprj₀⟩, hit⟩

/-- Lookahead aggregation in a merged LRm(1)-state (`main.tex` line 1155):
`lookaheadOf (mergeClass g R) core = ⋃_{L ∈ 𝒜_l, prj L = R} lookaheadOf L core`. -/
theorem lookaheadOf_mergeClass (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (R : Finset (LR0Item T (Option g.NT))) (core : LR0Item T (Option g.NT)) :
    lookaheadOf (mergeClass g R) core =
      ((lr1Automaton g).states.filter fun L ↦ prj L = R).biUnion fun L ↦ lookaheadOf L core := by
  ext d
  simp only [mem_lookaheadOf_iff, mergeClass, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨it, ⟨L, ⟨hL, hprj⟩, hit⟩, rfl, hd⟩
    exact ⟨L, ⟨hL, hprj⟩, it, hit, rfl, hd⟩
  · rintro ⟨L, ⟨hL, hprj⟩, it, hit, rfl, hd⟩
    exact ⟨it, ⟨L, ⟨hL, hprj⟩, hit⟩, rfl, hd⟩

/-- Transition function `τ_m` of the LRm(1)-automaton (`main.tex` lines 1134–1144). -/
@[expose] def lrm1Step (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (M : Finset (LR1Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    Option (Finset (LR1Item T (Option g.NT))) :=
  (lr0Step g (prj M) Y).map (mergeClass g)

/-- Formula for `lrm1Step`. -/
theorem lrm1Step_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (M : Finset (LR1Item T (Option g.NT))) (Y : Symbol T (Option g.NT)) :
    lrm1Step g M Y = (lr0Step g (prj M) Y).map (mergeClass g) := rfl

/-- The LRm(1)-automaton `𝒜_m` obtained by merging LR(1)-states with equal projection (§6,
`main.tex` lines 1117–1157). -/
@[expose] def lrm1Automaton (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    CharacteristicAutomaton T (Option g.NT) (Finset (LR1Item T (Option g.NT))) where
  states := (lr0Automaton g).states.image (mergeClass g)
  initial := mergeClass g (lr0Automaton g).initial
  step := lrm1Step g
  proj := prj
  initial_mem := Finset.mem_image_of_mem _ (lr0Automaton g).initial_mem
  step_mem := by
    intro M hM Y M' hstep
    rcases Finset.mem_image.mp hM with ⟨R, hR, rfl⟩
    simp only [lrm1Step, prj_mergeClass g hR] at hstep
    cases hs : lr0Step g R Y with
    | none => simp [hs] at hstep
    | some R' =>
      simp only [hs, Option.map_some, Option.some.injEq] at hstep
      subst hstep
      exact Finset.mem_image_of_mem _ ((lr0Automaton g).step_mem R hR Y R' hs)

/-- State set of `lrm1Automaton g`. -/
theorem lrm1Automaton_states (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lrm1Automaton g).states = (lr0Automaton g).states.image (mergeClass g) := rfl

/-- Step function of `lrm1Automaton g`. -/
theorem lrm1Automaton_step (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lrm1Automaton g).step = lrm1Step g := rfl

/-- Projection function of `lrm1Automaton g`. -/
theorem lrm1Automaton_proj (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lrm1Automaton g).proj = prj := rfl

/-- Section 6 claim (`main.tex` lines 1111–1112): the LRm(1)-automaton has the exact same number
of states as the LR(0)-automaton. -/
theorem lrm1_states_card_eq_lr0 (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (lrm1Automaton g).states.card = (lr0Automaton g).states.card := by
  simp only [lrm1Automaton]
  apply Finset.card_image_of_injOn
  intro R₁ hR₁ R₂ hR₂ heq
  have h1 := prj_mergeClass g hR₁
  have h2 := prj_mergeClass g hR₂
  rw [← h1, ← h2, heq]

/-- LRm(1) lookahead function `ℒ𝒜_LRm(P, A → β) = ⋃_j Δ_j` (`main.tex` line 1155). -/
@[expose] def laLRm (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR1Item T (Option g.NT))) (r : ContextFreeRule T g.NT) :
    Finset (Lookahead T) :=
  lookaheadOf P (reducingItemOfRule r)

/-- Evaluation of `laLRm`. -/
theorem laLRm_apply (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR1Item T (Option g.NT))) (r : ContextFreeRule T g.NT) :
    laLRm g P r = lookaheadOf P (reducingItemOfRule r) := rfl

/-- LALR(1) grammar predicate (`main.tex` lines 1148–1157): the LRm(1) parsing table is
conflict-free. -/
def IsLALR1 (g : ContextFreeGrammar T) [DecidableEq g.NT] : Prop :=
  IsConflictFree g (lrm1Automaton g) (laLRm g)

/-- Unfolding characterization of `IsLALR1`. -/
theorem isLALR1_iff (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsLALR1 g ↔ IsConflictFree g (lrm1Automaton g) (laLRm g) :=
  Iff.rfl

/-- Helper transferring conflict-freeness along a projection-compatible lookahead refinement. -/
theorem isConflictFree_of_map {S : Type*} [DecidableEq S] {S' : Type*} [DecidableEq S']
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : CharacteristicAutomaton T (Option g.NT) S}
    {A' : CharacteristicAutomaton T (Option g.NT) S'}
    {LA : S → ContextFreeRule T g.NT → Finset (Lookahead T)}
    {LA' : S' → ContextFreeRule T g.NT → Finset (Lookahead T)}
    (f : S → S')
    (hf_mem : ∀ P ∈ A.states, f P ∈ A'.states)
    (hf_proj : ∀ P ∈ A.states, A'.proj (f P) = A.proj P)
    (hf_step : ∀ P ∈ A.states, ∀ Y Q, A.step P Y = some Q → A'.step (f P) Y = some (f Q))
    (hf_la : ∀ P ∈ A.states, ∀ r ∈ g.rules, LA P r ⊆ LA' (f P) r)
    (hcf' : IsConflictFree g A' LA') :
    IsConflictFree g A LA := by
  intro P hP col
  have hcard' := hcf' (f P) (hf_mem P hP) col
  -- Map `ParseAction` along `f` injectively on `parsingTable g A LA P col`!
  let mapAct : ParseAction T g.NT S → ParseAction T g.NT S'
    | .shift Q => .shift (f Q)
    | .reduce r => .reduce r
    | .accept => .accept
    | .goto Q => .goto (f Q)
  have hmaps : Set.MapsTo mapAct (parsingTable g A LA P col : Set _)
      (parsingTable g A' LA' (f P) col : Set _) := by
    intro act hact
    simp only [Finset.mem_coe] at hact ⊢
    cases col with
    | terminal a =>
      simp only [parsingTable, Finset.mem_union] at hact ⊢
      rcases hact with hsh | hred
      · cases hs : A.step P (Symbol.terminal a) with
        | none => simp [hs] at hsh
        | some Q =>
          simp only [hs, Finset.mem_singleton] at hsh; subst hsh
          left
          rw [hf_step P hP _ Q hs]
          exact Finset.mem_singleton_self _
      · right
        simp only [Finset.mem_image, Finset.mem_filter, decide_eq_true_eq] at hred ⊢
        rcases hred with ⟨r, ⟨hr, hitem, hla⟩, rfl⟩
        exact ⟨r, ⟨hr, (hf_proj P hP).symm ▸ hitem, hf_la P hP r hr hla⟩, rfl⟩
    | eof =>
      simp only [parsingTable, Finset.mem_union] at hact ⊢
      rcases hact with hacc | hred
      · left
        split_ifs at hacc with hmem
        · simp only [Finset.mem_singleton] at hacc; subst hacc
          have hmem' : acceptingItem0 g ∈ A'.proj (f P) := (hf_proj P hP).symm ▸ hmem
          simp [hmem', mapAct]
        · simp at hacc
      · right
        simp only [Finset.mem_image, Finset.mem_filter, decide_eq_true_eq] at hred ⊢
        rcases hred with ⟨r, ⟨hr, hitem, hla⟩, rfl⟩
        exact ⟨r, ⟨hr, (hf_proj P hP).symm ▸ hitem, hf_la P hP r hr hla⟩, rfl⟩
    | nonterminal B =>
      simp only [parsingTable] at hact ⊢
      cases hs : A.step P (Symbol.nonterminal (some B)) with
      | none => simp [hs] at hact
      | some Q =>
        simp only [hs, Finset.mem_singleton] at hact; subst hact
        rw [hf_step P hP _ Q hs]
        exact Finset.mem_singleton_self _
  have hinj : Set.InjOn mapAct (parsingTable g A LA P col : Set _) := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_coe] at ha₁ ha₂
    cases a₁ with
    | shift Q₁ =>
      cases a₂ with
      | shift Q₂ =>
        cases col with
        | terminal a =>
          simp only [parsingTable, Finset.mem_union] at ha₁ ha₂
          have h1 : Q₁ = Q₂ := by
            rcases ha₁ with h1 | h1
            · rcases ha₂ with h2 | h2
              · cases hs : A.step P (Symbol.terminal a) with
                | none => simp [hs] at h1
                | some Q =>
                  simp only [hs, Finset.mem_singleton, ParseAction.shift.injEq] at h1 h2
                  exact h1.trans h2.symm
              · simp at h2
            · simp at h1
          rw [h1]
        | eof => simp [parsingTable] at ha₁; split_ifs at ha₁ <;> simp at ha₁
        | nonterminal B =>
          simp only [parsingTable] at ha₁
          cases hs : A.step P (Symbol.nonterminal (some B)) <;> simp [hs] at ha₁
      | reduce _ => cases heq
      | accept => cases heq
      | goto _ => cases heq
    | reduce r₁ =>
      cases a₂ with
      | reduce r₂ => simp only [mapAct, ParseAction.reduce.injEq] at heq; rw [heq]
      | _ => cases heq
    | accept =>
      cases a₂ with
      | accept => rfl
      | _ => cases heq
    | goto Q₁ =>
      cases a₂ with
      | goto Q₂ =>
        cases col with
        | nonterminal B =>
          simp only [parsingTable] at ha₁ ha₂
          cases hs : A.step P (Symbol.nonterminal (some B)) with
          | none => simp [hs] at ha₁
          | some Q =>
            simp only [hs, Finset.mem_singleton, ParseAction.goto.injEq] at ha₁ ha₂
            rw [ha₁, ha₂]
        | terminal a =>
          simp only [parsingTable, Finset.mem_union] at ha₁
          rcases ha₁ with h1 | h1
          · cases hs : A.step P (Symbol.terminal a) <;> simp [hs] at h1
          · simp at h1
        | eof =>
          simp only [parsingTable, Finset.mem_union] at ha₁
          rcases ha₁ with h1 | h1
          · split_ifs at h1 <;> simp at h1
          · simp at h1
      | _ => cases heq
  exact (Finset.card_le_card_of_injOn mapAct hmaps hinj).trans hcard'

/-- Section 3 inclusion (`main.tex` line 604): every LALR(1) grammar is LR(1). -/
theorem isLR1_of_isLALR1 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (h : IsLALR1 g) : IsLR1 g := by
  refine isConflictFree_of_map g (fun L ↦ mergeClass g (prj L)) ?_ ?_ ?_ ?_ h
  · intro L hL
    exact Finset.mem_image_of_mem _ (prj_mem_lr0_of_mem_lr1 g hL)
  · intro L hL
    exact prj_mergeClass g (prj_mem_lr0_of_mem_lr1 g hL)
  · intro L hL Y L' hstep
    have hR := prj_mem_lr0_of_mem_lr1 g hL
    simp only [lrm1Automaton, lrm1Step, prj_mergeClass g hR]
    simp only [lr1Automaton] at hstep
    have hprj := lr1Step_prj g L Y
    rw [hstep, Option.map_some] at hprj
    rw [← hprj, Option.map_some]
  · intro L hL r _
    simp only [laLR, laLRm, lookaheadOf_mergeClass]
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, rfl⟩, hd⟩

end LRm1Automaton

end Papers.arxiv_1807_05555
