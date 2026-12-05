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

public import Papers.arxiv_1811_00483.AutomataIso
public import Papers.arxiv_1811_00483.CombinatorialGame

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Reduction from `Gc` to Universal Safety NFA Width (Sections 6.2 and 6.3)

This module formalizes the reduction automaton $\mathcal{A} = \mathcal{B} \bowtie \mathcal{C}$
of Section 6.2 and the correctness proof of Section 6.3 of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`), together with the
Remark `rem:notdup` non-duplicating pebble variant and the Formalization Note 3 witness for the
omitted $a_l$ self-loops in `main.tex:1049`.

## Main definitions

* `gcClauseHasLit`, `RedAlpha`, `RedStateBNT`, `RedStateCNT`, `RedStateA`, `redAutomaton`:
  the reduction automaton $\mathcal{A} = \mathcal{B} \bowtie \mathcal{C}$ of Section 6.2.
* `redAutomatonNoSelfLoop`: variant omitting the self-loops $q_{l'} \xrightarrow{a_l} q_{l'}$.

## Main results

* `redAutomaton_isSafety`, `redAutomaton_isUniversal`: Lemma (Section 6.2.4).
* `redAutomaton_mem_omegaLanguage_safety`: $\omega$-word universality of $\mathcal{A}$
  (Remark `rem:omega`).
* `gcPlayer0Wins_iff_redAutomaton_widthLe`: Section 6.3 correctness theorem.
* `gcPlayer0Wins_iff_redAutomaton_widthNoDupLe`: Remark `rem:notdup` correctness theorem.
* `redAutomatonNoSelfLoop_not_widthLe_exRunGc`: witness for the omitted self-loops in Section 6.2.2.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Set Cslib

/-! ### Algebraic Reduction Automaton `A = B ⋈ C` (Section 6.2) -/

/-- Whether literal `(v, b)` appears as one of the four literals of clause `c`. -/
def gcClauseHasLit (c : GcClause) (v : ℕ) (b : Bool) : Bool :=
  (c.1.1 == (v, b)) || (c.1.2 == (v, b)) || (c.2.1 == (v, b)) || (c.2.2 == (v, b))

theorem gcClauseHasLit_eq_true_iff {c : GcClause} {v : ℕ} {b : Bool} :
    gcClauseHasLit c v b = true ↔
      c.1.1 = (v, b) ∨ c.1.2 = (v, b) ∨ c.2.1 = (v, b) ∨ c.2.2 = (v, b) := by
  simp only [gcClauseHasLit, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Clause `c` is satisfied by valuation `α` iff some literal `(v, α v)` appears in `c`
(assuming all variable indices in `c` are `< I.numVars`). -/
theorem gcEvalClause_eq_true_iff_exists_hasLit {I : GcInstance} {c : GcClause}
    (hc : c.1.1.1 < I.numVars ∧ c.1.2.1 < I.numVars ∧ c.2.1.1 < I.numVars ∧ c.2.2.1 < I.numVars)
    (α : Fin I.numVars → Bool) :
    I.evalClause α c = true ↔ ∃ v : Fin I.numVars, gcClauseHasLit c v.val (α v) = true := by
  rcases hc with ⟨h1, h2, h3, h4⟩
  rw [GcInstance.evalClause_eq_true_iff]
  simp only [gcClauseHasLit_eq_true_iff]
  constructor
  · rintro (h | h | h | h)
    · rw [GcInstance.evalLit_eq_true_of_lt h1] at h
      exact ⟨⟨c.1.1.1, h1⟩, Or.inl (Prod.ext rfl h.symm)⟩
    · rw [GcInstance.evalLit_eq_true_of_lt h2] at h
      exact ⟨⟨c.1.2.1, h2⟩, Or.inr (Or.inl (Prod.ext rfl h.symm))⟩
    · rw [GcInstance.evalLit_eq_true_of_lt h3] at h
      exact ⟨⟨c.2.1.1, h3⟩, Or.inr (Or.inr (Or.inl (Prod.ext rfl h.symm)))⟩
    · rw [GcInstance.evalLit_eq_true_of_lt h4] at h
      exact ⟨⟨c.2.2.1, h4⟩, Or.inr (Or.inr (Or.inr (Prod.ext rfl h.symm)))⟩
  · rintro ⟨v, h | h | h | h⟩
    · left; rw [GcInstance.evalLit_eq_true_of_lt h1]
      have hv1 : c.1.1.1 = v.val := congrArg Prod.fst h
      have hv2 : c.1.1.2 = α v := congrArg Prod.snd h
      simpa [hv2] using congrArg α (Fin.ext hv1)
    · right; left; rw [GcInstance.evalLit_eq_true_of_lt h2]
      have hv1 : c.1.2.1 = v.val := congrArg Prod.fst h
      have hv2 : c.1.2.2 = α v := congrArg Prod.snd h
      simpa [hv2] using congrArg α (Fin.ext hv1)
    · right; right; left; rw [GcInstance.evalLit_eq_true_of_lt h3]
      have hv1 : c.2.1.1 = v.val := congrArg Prod.fst h
      have hv2 : c.2.1.2 = α v := congrArg Prod.snd h
      simpa [hv2] using congrArg α (Fin.ext hv1)
    · right; right; right; rw [GcInstance.evalLit_eq_true_of_lt h4]
      have hv1 : c.2.2.1 = v.val := congrArg Prod.fst h
      have hv2 : c.2.2.2 = α v := congrArg Prod.snd h
      simpa [hv2] using congrArg α (Fin.ext hv1)

/-- Alphabet $\Sigma = \{a, f_t\} \cup \Gamma_\Lit \cup \Gamma_1 \cup \Sigma_D \cup \Sigma_C \cup
\Sigma_V$ of the reduction automaton (`arXiv:1811.00483`, Section 6.2.2). -/
inductive RedAlpha (I : GcInstance) where
  | a
  | ft
  | aLit (v : Fin I.numVars) (b : Bool)
  | f1 (j : Fin I.numVars1) (b : Bool)
  | dLit (v : Fin I.numVars) (b : Bool)
  | cClause (i : Fin I.clauses.length)
  | eVar (v : Fin I.numVars)
  deriving DecidableEq

instance (I : GcInstance) : Nonempty (RedAlpha I) := ⟨.a⟩

/-- Non-sink states of $\mathcal{B}$: $\{q_0\} \cup Q_\Lit$ (`arXiv:1811.00483`, Section 6.2.2). -/
inductive RedStateBNT (I : GcInstance) where
  | init
  | lit (v : Fin I.numVars) (b : Bool)
  deriving DecidableEq

/-- Non-sink states of the deterministic safety controller $\mathcal{C}$
(`arXiv:1811.00483`, Section 6.2.3). -/
inductive RedStateCNT (I : GcInstance) where
  | start
  | afterInitA
  | initP1
  | p1F (step : Fin (I.numVars1 + 1))
  | p1Val (step : Fin (I.clauses.length + 1))
  | p0CheckV
  | p0CheckC
  deriving DecidableEq

/-- States of the merged product automaton $\mathcal{A} = \mathcal{B} \bowtie \mathcal{C}$:
`none` is the unique accepting sink $\top_{\mathcal{A}}$, and `some (qb, qc)` is a non-sink
product state (`arXiv:1811.00483`, Section 6.2.4). -/
abbrev RedStateA (I : GcInstance) := Option (RedStateBNT I × RedStateCNT I)

/-- Canonical `Fintype` instance for `RedStateBNT I`. -/
instance instFintypeRedStateBNT (I : GcInstance) : Fintype (RedStateBNT I) :=
  Fintype.ofEquiv (Unit ⊕ (Fin I.numVars × Bool))
    { toFun := fun
        | .inl () => .init
        | .inr (v, b) => .lit v b
      invFun := fun
        | .init => .inl ()
        | .lit v b => .inr (v, b)
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨v, b⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Canonical `Fintype` instance for `RedStateCNT I`. -/
instance instFintypeRedStateCNT (I : GcInstance) : Fintype (RedStateCNT I) :=
  Fintype.ofEquiv
    ((Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕ (Fin (I.numVars1 + 1) ⊕ Fin (I.clauses.length + 1)))
    { toFun := fun
        | .inl (.inl ()) => .start
        | .inl (.inr (.inl ())) => .afterInitA
        | .inl (.inr (.inr (.inl ()))) => .initP1
        | .inl (.inr (.inr (.inr (.inl ())))) => .p0CheckV
        | .inl (.inr (.inr (.inr (.inr ())))) => .p0CheckC
        | .inr (.inl s) => .p1F s
        | .inr (.inr s) => .p1Val s
      invFun := fun
        | .start => .inl (.inl ())
        | .afterInitA => .inl (.inr (.inl ()))
        | .initP1 => .inl (.inr (.inr (.inl ())))
        | .p0CheckV => .inl (.inr (.inr (.inr (.inl ()))))
        | .p0CheckC => .inl (.inr (.inr (.inr (.inr ()))))
        | .p1F s => .inr (.inl s)
        | .p1Val s => .inr (.inr s)
      left_inv := fun x => by rcases x with (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | (s | s) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Helper embedding of an $X_1$-index `j : Fin I.numVars1` into `Fin I.numVars`. -/
def gcVar1 (I : GcInstance) (j : Fin I.numVars1) : Fin I.numVars :=
  ⟨I.numVars0 + j.val, by rw [I.numVars_eq]; omega⟩

@[simp]
theorem gcVar1_val (I : GcInstance) (j : Fin I.numVars1) :
    (gcVar1 I j).val = I.numVars0 + j.val := by
  unfold gcVar1; rfl

/-- Transition function of $\mathcal{B}$ from non-sink states into `Option (RedStateBNT I)`
(`none` representing $q_\top$), including the deterministic self-loops
$q_{l'} \xrightarrow{a_l} q_{l'}$ for $\pi(l') \neq \pi(l)$ (`main.tex` L956, L1028–1070, L1239). -/
@[expose] def redStepB (I : GcInstance) (qb : RedStateBNT I) (x : RedAlpha I) :
    Set (Option (RedStateBNT I)) :=
  match qb, x with
  | .init, .a => {r | ∃ v b, r = some (.lit v b)}
  | .init, _ => ∅
  | .lit v b, .dLit v' b' =>
      if v = v' ∧ b = b' then {none} else {some (.lit v (I.initValuation v))}
  | .lit v b, .f1 j b' =>
      if v = gcVar1 I j then {some (.lit v b')} else {some (.lit v b)}
  | .lit v b, .ft =>
      if v = I.turnVar then {some (.lit v true)} else {some (.lit v b)}
  | .lit v b, .a =>
      if v.val < I.numVars0 then {some (.lit v false), some (.lit v true)}
      else if v.val < I.numVars0 + I.numVars1 then {some (.lit v b)}
      else {some (.lit v false)}
  | .lit v b, .aLit v' b' =>
      if v = v' then (if b = b' then {some (.lit v b)} else {none})
      else {some (.lit v b)}
  | .lit v _, .eVar v' =>
      if v = v' then {none} else ∅
  | .lit v b, .cClause i =>
      if gcClauseHasLit I.clauses[i.val] v.val b = true then {none} else ∅

/-- Transition of $\mathcal{C}$ at the start of a $\Gamma_1^{|X_1|} f_t$-round. -/
@[expose] def redStartLoopC (I : GcInstance) (x : RedAlpha I) : Option (RedStateCNT I) :=
  if h : 0 < I.numVars1 then
    match x with
    | .f1 _ _ => some (.p1F ⟨1, Nat.succ_lt_succ h⟩)
    | _ => none
  else
    match x with
    | .ft => some (.p1Val ⟨0, Nat.zero_lt_succ _⟩)
    | _ => none

/-- Deterministic transition function of $\mathcal{C}$ from non-sink states into
`Option (RedStateCNT I)` (`none` representing $\top_{\mathcal{C}}$; `main.tex` Section 6.2.3). -/
@[expose] def redStepC (I : GcInstance) (qc : RedStateCNT I) (x : RedAlpha I) :
    Option (RedStateCNT I) :=
  match qc with
  | .start =>
      match x with
      | .a => some .afterInitA
      | _ => none
  | .afterInitA =>
      match x with
      | .dLit _ _ => some .initP1
      | _ => none
  | .initP1 =>
      match x with
      | .eVar _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x
  | .p1F s =>
      if h : s.val < I.numVars1 then
        match x with
        | .f1 _ _ => some (.p1F ⟨s.val + 1, by omega⟩)
        | _ => none
      else
        match x with
        | .ft => some (.p1Val ⟨0, Nat.zero_lt_succ _⟩)
        | _ => none
  | .p1Val s =>
      if h : s.val < I.clauses.length then
        match x with
        | .aLit v b =>
            if gcClauseHasLit I.clauses[s.val] v.val b = true then
              some (.p1Val ⟨s.val + 1, by omega⟩)
            else none
        | _ => none
      else
        match x with
        | .a => some .p0CheckV
        | _ => none
  | .p0CheckV =>
      match x with
      | .eVar _ => some .p0CheckC
      | .cClause _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x
  | .p0CheckC =>
      match x with
      | .cClause _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x

/-- Transition function of the merged product automaton $\mathcal{A} = \mathcal{B} \bowtie
\mathcal{C}$ (`arXiv:1811.00483`, Section 6.2.4). -/
@[expose] def redStepA (I : GcInstance) (q : RedStateA I) (x : RedAlpha I) : Set (RedStateA I) :=
  match q with
  | none => {none}
  | some (qb, qc) =>
      match redStepC I qc x with
      | none => {none}
      | some qc' => {r | ∃ ob ∈ redStepB I qb x, r = ob.map fun qb' => (qb', qc')}

/-- The reduction automaton $\mathcal{A}$ associated to `GcInstance` `I`
(`arXiv:1811.00483`, Section 6.2.4). -/
@[expose] def redAutomaton (I : GcInstance) : FinAutomaton (RedStateA I) (RedAlpha I) where
  start := some (.init, .start)
  step := redStepA I
  accept := Set.univ

theorem redAutomaton_isSafety (I : GcInstance) : (redAutomaton I).IsSafety := by
  rw [FinAutomaton.isSafety_iff]; unfold redAutomaton; rfl

theorem redAutomaton_start (I : GcInstance) : (redAutomaton I).start = some (.init, .start) := rfl
theorem redAutomaton_step (I : GcInstance) : (redAutomaton I).step = redStepA I := rfl
theorem redAutomaton_accept (I : GcInstance) : (redAutomaton I).accept = Set.univ := rfl

theorem redStepA_none (I : GcInstance) (x : RedAlpha I) : redStepA I none x = {none} := rfl

theorem redStepA_some (I : GcInstance) (qb : RedStateBNT I) (qc : RedStateCNT I) (x : RedAlpha I) :
    redStepA I (some (qb, qc)) x =
      match redStepC I qc x with
      | none => {none}
      | some qc' => {r | ∃ ob ∈ redStepB I qb x, r = ob.map fun qb' => (qb', qc')} := rfl

theorem redStepB_init_a (I : GcInstance) :
    redStepB I .init .a = {r | ∃ v b, r = some (.lit v b)} := rfl

theorem redStepB_init_of_ne_a (I : GcInstance) {x : RedAlpha I} (hx : x ≠ .a) :
    redStepB I .init x = ∅ := by cases x <;> first | exact absurd rfl hx | rfl

theorem redStepB_lit_dLit (I : GcInstance) (v : Fin I.numVars) (b : Bool)
    (v' : Fin I.numVars) (b' : Bool) :
    redStepB I (.lit v b) (.dLit v' b') =
      if v = v' ∧ b = b' then {none} else {some (.lit v (I.initValuation v))} := rfl

theorem redStepB_lit_f1 (I : GcInstance) (v : Fin I.numVars) (b : Bool)
    (j : Fin I.numVars1) (b' : Bool) :
    redStepB I (.lit v b) (.f1 j b') =
      if v = gcVar1 I j then {some (.lit v b')} else {some (.lit v b)} := rfl

theorem redStepB_lit_ft (I : GcInstance) (v : Fin I.numVars) (b : Bool) :
    redStepB I (.lit v b) .ft =
      if v = I.turnVar then {some (.lit v true)} else {some (.lit v b)} := rfl

theorem redStepB_lit_a (I : GcInstance) (v : Fin I.numVars) (b : Bool) :
    redStepB I (.lit v b) .a =
      if v.val < I.numVars0 then {some (.lit v false), some (.lit v true)}
      else if v.val < I.numVars0 + I.numVars1 then {some (.lit v b)}
      else {some (.lit v false)} := rfl

theorem redStepB_lit_aLit (I : GcInstance) (v : Fin I.numVars) (b : Bool)
    (v' : Fin I.numVars) (b' : Bool) :
    redStepB I (.lit v b) (.aLit v' b') =
      if v = v' then (if b = b' then {some (.lit v b)} else {none})
      else {some (.lit v b)} := rfl

theorem redStepB_lit_eVar (I : GcInstance) (v : Fin I.numVars) (b : Bool) (v' : Fin I.numVars) :
    redStepB I (.lit v b) (.eVar v') = if v = v' then {none} else ∅ := rfl

theorem redStepB_lit_cClause (I : GcInstance) (v : Fin I.numVars) (b : Bool)
    (i : Fin I.clauses.length) :
    redStepB I (.lit v b) (.cClause i) =
      if gcClauseHasLit I.clauses[i.val] v.val b = true then {none} else ∅ := rfl

theorem redStartLoopC_of_pos (I : GcInstance) (h : 0 < I.numVars1) (x : RedAlpha I) :
    redStartLoopC I x = match x with
      | .f1 _ _ => some (.p1F ⟨1, Nat.succ_lt_succ h⟩)
      | _ => none := by unfold redStartLoopC; simp [h]

theorem redStartLoopC_of_zero (I : GcInstance) (h : ¬ 0 < I.numVars1) (x : RedAlpha I) :
    redStartLoopC I x = match x with
      | .ft => some (.p1Val ⟨0, Nat.zero_lt_succ _⟩)
      | _ => none := by unfold redStartLoopC; simp [h]

theorem redStepC_start (I : GcInstance) (x : RedAlpha I) :
    redStepC I .start x = match x with | .a => some .afterInitA | _ => none := rfl

theorem redStepC_afterInitA (I : GcInstance) (x : RedAlpha I) :
    redStepC I .afterInitA x = match x with | .dLit _ _ => some .initP1 | _ => none := rfl

theorem redStepC_initP1 (I : GcInstance) (x : RedAlpha I) :
    redStepC I .initP1 x = match x with
      | .eVar _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x := rfl

theorem redStepC_p1F (I : GcInstance) (s : Fin (I.numVars1 + 1)) (x : RedAlpha I) :
    redStepC I (.p1F s) x =
      if h : s.val < I.numVars1 then
        match x with | .f1 _ _ => some (.p1F ⟨s.val + 1, by omega⟩) | _ => none
      else match x with | .ft => some (.p1Val ⟨0, Nat.zero_lt_succ _⟩) | _ => none := rfl

theorem redStepC_p1Val (I : GcInstance) (s : Fin (I.clauses.length + 1)) (x : RedAlpha I) :
    redStepC I (.p1Val s) x =
      if h : s.val < I.clauses.length then
        match x with
        | .aLit v b =>
            if gcClauseHasLit I.clauses[s.val] v.val b = true then
              some (.p1Val ⟨s.val + 1, by omega⟩)
            else none
        | _ => none
      else match x with | .a => some .p0CheckV | _ => none := rfl

theorem redStepC_p0CheckV (I : GcInstance) (x : RedAlpha I) :
    redStepC I .p0CheckV x = match x with
      | .eVar _ => some .p0CheckC
      | .cClause _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x := rfl

theorem redStepC_p0CheckC (I : GcInstance) (x : RedAlpha I) :
    redStepC I .p0CheckC x = match x with
      | .cClause _ => some (.p1F ⟨0, Nat.zero_lt_succ _⟩)
      | _ => redStartLoopC I x := rfl

theorem redAutomaton_step_none (I : GcInstance) (x : RedAlpha I) :
    (redAutomaton I).step none x = {none} := by
  unfold redAutomaton redStepA; rfl

private theorem redAutomaton_evalFrom_none (I : GcInstance) (w : List (RedAlpha I)) :
    none ∈ (redAutomaton I).evalFrom {none} w := by
  induction w with
  | nil => rw [PointedNA.evalFrom_nil]; exact Set.mem_singleton _
  | cons x w ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton, redAutomaton_step_none]
    exact ih

/-- **Lemma (Section 6.2.4, `arXiv:1811.00483`)**: the reduction automaton $\mathcal{A}$ accepts
every finite word (is a universal safety automaton). -/
theorem redAutomaton_isUniversal (I : GcInstance) : (redAutomaton I).IsUniversal := by
  rw [FinAutomaton.isUniversal_iff]
  ext w
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rw [FinAutomaton.mem_language_iff]
  cases w with
  | nil =>
    exact ⟨some (.init, .start), trivial, by rw [PointedNA.evalFrom_nil]; exact Set.mem_singleton _⟩
  | cons x₁ rest =>
    cases x₁ with
    | a =>
      cases rest with
      | nil =>
        have hstep : some (.lit I.turnVar true, .afterInitA) ∈
            (redAutomaton I).step (some (.init, .start)) .a :=
          ⟨some (.lit I.turnVar true), ⟨I.turnVar, true, rfl⟩, rfl⟩
        exact ⟨_, trivial, by simpa [redAutomaton, PointedNA.evalFrom_cons] using hstep⟩
      | cons x₂ tail =>
        cases x₂ with
        | dLit v b =>
          have h1 : some (.lit v b, .afterInitA) ∈
              (redAutomaton I).step (some (.init, .start)) .a :=
            ⟨some (.lit v b), ⟨v, b, rfl⟩, rfl⟩
          have h2 : none ∈ (redAutomaton I).step (some (.lit v b, .afterInitA)) (.dLit v b) :=
            ⟨none, by simp [redStepB], rfl⟩
          refine ⟨none, trivial, ?_⟩
          rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_cons]
          refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) tail
            (redAutomaton_evalFrom_none I tail)
          exact PointedNA.mem_stepSet.2 ⟨_, by simpa [redAutomaton] using h1, h2⟩
        | _ =>
          have h1 : some (.lit I.turnVar true, .afterInitA) ∈
              (redAutomaton I).step (some (.init, .start)) .a :=
            ⟨some (.lit I.turnVar true), ⟨I.turnVar, true, rfl⟩, rfl⟩
          refine ⟨none, trivial, ?_⟩
          rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_cons]
          refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) tail
            (redAutomaton_evalFrom_none I tail)
          exact PointedNA.mem_stepSet.2 ⟨_, by simpa [redAutomaton] using h1,
            by simp [redAutomaton, redStepA, redStepC]⟩
    | _ =>
      refine ⟨none, trivial, ?_⟩
      rw [PointedNA.evalFrom_cons]
      refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) rest
        (redAutomaton_evalFrom_none I rest)
      exact PointedNA.mem_stepSet.2 ⟨_, Set.mem_singleton _,
        by simp [redAutomaton, redStepA, redStepC]⟩

/-- The reduction automaton $\mathcal{A}$ also accepts every infinite word under `safetyCond`
(Remark `rem:omega`). -/
theorem redAutomaton_mem_omegaLanguage_safety (I : GcInstance) (w : ωSequence (RedAlpha I)) :
    w ∈ (redAutomaton I).toPointedNA.omegaLanguage safetyCond := by
  rw [PointedNA.mem_omegaLanguage_iff]
  cases hx0 : w 0 with
  | a =>
    cases hx1 : w 1 with
    | dLit v b =>
      let f : ℕ → RedStateA I := fun
        | 0 => some (.init, .start)
        | 1 => some (.lit v b, .afterInitA)
        | _ + 2 => none
      refine ⟨⟨f⟩, PointedNA.isRunInf_iff.2 ⟨rfl, fun i => ?_⟩, safetyCond_iff.2 trivial⟩
      cases i with
      | zero => rw [hx0]; exact ⟨some (.lit v b), ⟨v, b, rfl⟩, rfl⟩
      | succ i =>
        cases i with
        | zero => rw [hx1]; exact ⟨none, by simp [redStepB], rfl⟩
        | succ _ => exact Set.mem_singleton _
    | _ =>
      let f : ℕ → RedStateA I := fun
        | 0 => some (.init, .start)
        | 1 => some (.lit I.turnVar true, .afterInitA)
        | _ + 2 => none
      refine ⟨⟨f⟩, PointedNA.isRunInf_iff.2 ⟨rfl, fun i => ?_⟩, safetyCond_iff.2 trivial⟩
      cases i with
      | zero => rw [hx0]; exact ⟨some (.lit I.turnVar true), ⟨I.turnVar, true, rfl⟩, rfl⟩
      | succ i =>
        cases i with
        | zero => rw [hx1]; simp [f, redAutomaton, redStepA, redStepC]
        | succ _ => exact Set.mem_singleton _
  | _ =>
    let f : ℕ → RedStateA I := fun
      | 0 => some (.init, .start)
      | _ + 1 => none
    refine ⟨⟨f⟩, PointedNA.isRunInf_iff.2 ⟨rfl, fun i => ?_⟩, safetyCond_iff.2 trivial⟩
    cases i with
    | zero => rw [hx0]; simp [f, redAutomaton, redStepA, redStepC]
    | succ _ => exact Set.mem_singleton _

/-! ### Section 6.3 — Direction 1: `GcPlayer0Wins I → WidthNoDupLe (redAutomaton I) I.numVars` -/

section Dir1

/-- Internal transducer state for Player 0's non-duplicating `I.numVars`-pebble winning strategy. -/
private inductive P0Mode (I : GcInstance) where
  | won (vWin : Fin I.numVars)
  | atInit
  | active (αPrev α : Fin I.numVars → Bool) (qc : RedStateCNT I)

/-- Pebble placement represented by a `P0Mode` state. -/
private def p0Pebbles (I : GcInstance) : P0Mode I → Fin I.numVars → Option (RedStateA I)
  | .won vWin => fun v => if v = vWin then some none else none
  | .atInit => fun _ => some (some (.init, .start))
  | .active _ α qc => fun v => some (some (.lit v (α v), qc))

/-- Update a valuation at variable `w` to `b'`. -/
private def valUpdate {k : ℕ} (α : Fin k → Bool) (w : Fin k) (b' : Bool) : Fin k → Bool :=
  fun v => if v = w then b' else α v

/-- One transducer step of Player 0's strategy given a positional `Gc` winning move function `f₀`.
-/
private noncomputable def p0Step (I : GcInstance)
    (f₀ : (Fin I.numVars → Bool) → (Fin I.numVars → Bool))
    (m : P0Mode I) (x : RedAlpha I) : P0Mode I :=
  match m with
  | .won vWin => .won vWin
  | .atInit =>
      match x with
      | .a => .active I.initValuation I.initValuation .afterInitA
      | _ => .won I.turnVar
  | .active αPrev α qc =>
      match redStepC I qc x with
      | none => .won I.turnVar
      | some qc' =>
          match qc, x with
          | .afterInitA, .dLit v' b' =>
              if α v' = b' then .won v'
              else .active I.initValuation I.initValuation .initP1
          | .initP1, .eVar v' => .won v'
          | .p0CheckV, .eVar v' => .won v'
          | .p0CheckV, .cClause i =>
              if h : ∃ v : Fin I.numVars, gcClauseHasLit I.clauses[i.val] v.val (α v) = true then
                .won h.choose
              else .won I.turnVar
          | .p0CheckC, .cClause i =>
              if h : ∃ v : Fin I.numVars, gcClauseHasLit I.clauses[i.val] v.val (α v) = true then
                .won h.choose
              else .won I.turnVar
          | .p1Val _, .aLit v' b' =>
              if α v' = b' then .active αPrev α qc' else .won v'
          | .p1Val _, .a =>
              .active (f₀ α) (f₀ α) .p0CheckV
          | _, .f1 j b' =>
              let αBase :=
                match qc with
                | .initP1 | .p0CheckV | .p0CheckC => α
                | _ => αPrev
              .active αBase (valUpdate α (gcVar1 I j) b') qc'
          | _, .ft =>
              let αBase :=
                match qc with
                | .initP1 | .p0CheckV | .p0CheckC => α
                | _ => αPrev
              .active αBase (valUpdate α I.turnVar true) qc'
          | _, _ => .won I.turnVar

/-- Invariant maintained by `p0Step` under a positional `Gc` winning invariant `Inv`. -/
private def P0Inv (I : GcInstance) (Inv : Bool → (Fin I.numVars → Bool) → Prop) :
    P0Mode I → Prop
  | .won _ => True
  | .atInit => True
  | .active αPrev α qc =>
      match qc with
      | .start => False
      | .afterInitA => True
      | .initP1 => α = I.initValuation ∧ Inv true α
      | .p1F _ =>
          Inv true αPrev ∧ ∀ v : Fin I.numVars, v.val < I.numVars0 → α v = αPrev v
      | .p1Val s =>
          Inv true αPrev ∧
            (∀ v : Fin I.numVars, v.val < I.numVars0 → α v = αPrev v) ∧
            α I.turnVar = true ∧
            ∀ i : Fin I.clauses.length, i.val < s.val → I.evalClause α I.clauses[i] = true
      | .p0CheckV | .p0CheckC => Inv true α ∧ I.evalFormula α = true

private theorem step_active_f1 (I : GcInstance) (α : Fin I.numVars → Bool)
    (qc qc' : RedStateCNT I) (j : Fin I.numVars1) (b' : Bool)
    (hstepC : redStepC I qc (.f1 j b') = some qc') (v : Fin I.numVars) :
    some (.lit v (valUpdate α (gcVar1 I j) b' v), qc') ∈
      (redAutomaton I).step (some (.lit v (α v), qc)) (.f1 j b') := by
  simp only [redAutomaton, redStepA, hstepC]
  refine ⟨some (.lit v (valUpdate α (gcVar1 I j) b' v)), ?_, rfl⟩
  by_cases hv : v = gcVar1 I j <;> simp [redStepB, valUpdate, hv]

private theorem step_active_ft (I : GcInstance) (α : Fin I.numVars → Bool)
    (qc qc' : RedStateCNT I) (hstepC : redStepC I qc .ft = some qc') (v : Fin I.numVars) :
    some (.lit v (valUpdate α I.turnVar true v), qc') ∈
      (redAutomaton I).step (some (.lit v (α v), qc)) .ft := by
  simp only [redAutomaton, redStepA, hstepC]
  refine ⟨some (.lit v (valUpdate α I.turnVar true v)), ?_, rfl⟩
  by_cases hv : v = I.turnVar <;> simp [redStepB, valUpdate, hv]

private theorem p0_startLoop_f1 (I : GcInstance) {Inv : Bool → (Fin I.numVars → Bool) → Prop}
    {α : Fin I.numVars → Bool} {qc' : RedStateCNT I} {j : Fin I.numVars1} {b' : Bool}
    (hInv : Inv true α) (hstart : redStartLoopC I (.f1 j b') = some qc') :
    P0Inv I Inv (.active α (valUpdate α (gcVar1 I j) b') qc') := by
  have hpos : 0 < I.numVars1 := by
    by_contra h0; simp [redStartLoopC, h0] at hstart
  have hqc' : qc' = .p1F ⟨1, Nat.succ_lt_succ hpos⟩ := by
    simpa [redStartLoopC, hpos] using hstart.symm
  subst hqc'
  refine ⟨hInv, fun v hv => ?_⟩
  have hne : v ≠ gcVar1 I j := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [valUpdate, hne]

private theorem p0_startLoop_ft (I : GcInstance) {Inv : Bool → (Fin I.numVars → Bool) → Prop}
    {α : Fin I.numVars → Bool} {qc' : RedStateCNT I}
    (hInv : Inv true α) (hstart : redStartLoopC I .ft = some qc') :
    P0Inv I Inv (.active α (valUpdate α I.turnVar true) qc') := by
  have h0 : ¬ 0 < I.numVars1 := by
    by_contra hpos; simp [redStartLoopC, hpos] at hstart
  have hqc' : qc' = .p1Val ⟨0, Nat.zero_lt_succ _⟩ := by
    simpa [redStartLoopC, h0] using hstart.symm
  subst hqc'
  refine ⟨hInv, fun v hv => ?_, by simp [valUpdate], fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have hne : v ≠ I.turnVar := fun h => by
    have := congrArg Fin.val h; simp [GcInstance.turnVar_val] at this; omega
  simp [valUpdate, hne]

private theorem p0Step_valid_and_inv (I : GcInstance) (hwf : I.WellFormed)
    (f₀ : (Fin I.numVars → Bool) → (Fin I.numVars → Bool))
    (Inv : Bool → (Fin I.numVars → Bool) → Prop)
    (hinit : Inv true I.initValuation)
    (hp1 : ∀ α α', Inv true α → I.validMove true α α' → Inv false α')
    (hp0 : ∀ α, Inv false α → I.validMove false α (f₀ α) ∧ Inv true (f₀ α))
    (m : P0Mode I) (hm : P0Inv I Inv m) (x : RedAlpha I) :
    P0Inv I Inv (p0Step I f₀ m x) ∧
      ∀ (v : Fin I.numVars) (q' : RedStateA I),
        p0Pebbles I (p0Step I f₀ m x) v = some q' →
        ∃ q, p0Pebbles I m v = some q ∧ q' ∈ (redAutomaton I).step q x := by
  have hcl_wf : ∀ c ∈ I.clauses,
      c.1.1.1 < I.numVars ∧ c.1.2.1 < I.numVars ∧ c.2.1.1 < I.numVars ∧ c.2.2.1 < I.numVars :=
    (I.wellFormed_iff.1 hwf).2
  cases m with
  | won vWin =>
    refine ⟨trivial, fun v q' hq' => ?_⟩
    simp only [p0Step, p0Pebbles] at hq' ⊢
    split_ifs at hq' with hv
    · cases hq'; exact ⟨none, by simp [hv], Set.mem_singleton _⟩
  | atInit =>
    cases x with
    | a =>
      refine ⟨trivial, fun v q' hq' => ?_⟩
      simp only [p0Step, p0Pebbles, Option.some.injEq] at hq' ⊢
      subst hq'
      exact ⟨some (.init, .start), rfl, ⟨some (.lit v (I.initValuation v)),
        ⟨v, I.initValuation v, rfl⟩, rfl⟩⟩
    | _ =>
      refine ⟨trivial, fun v q' hq' => ?_⟩
      simp only [p0Step, p0Pebbles] at hq' ⊢
      split_ifs at hq' with hv
      · cases hq'
        exact ⟨some (.init, .start), rfl, by simp [redAutomaton, redStepA, redStepC]⟩
  | active αPrev α qc =>
    cases hstepC : redStepC I qc x with
    | none =>
      refine ⟨by simp [p0Step, hstepC, P0Inv], fun v q' hq' => ?_⟩
      simp only [p0Step, hstepC, p0Pebbles] at hq' ⊢
      split_ifs at hq' with hv
      · cases hq'
        exact ⟨some (.lit v (α v), qc), rfl, by simp [redAutomaton, redStepA, hstepC]⟩
    | some qc' =>
      cases qc with
      | start => exact False.elim hm
      | afterInitA =>
        cases x with
        | dLit v' b' =>
          have hqc' : qc' = .initP1 := by simpa [redStepC] using hstepC.symm
          subst hqc'
          by_cases heq : α v' = b'
          · refine ⟨by simp [p0Step, hstepC, heq, P0Inv], fun v q' hq' => ?_⟩
            simp only [p0Step, hstepC, heq, ↓reduceIte, p0Pebbles] at hq' ⊢
            split_ifs at hq' with hv
            · subst hv; cases hq'
              refine ⟨some (.lit v (α v), .afterInitA), rfl, ?_⟩
              simp only [redAutomaton, redStepA, hstepC]
              exact ⟨none, by simp [redStepB, heq], rfl⟩
          · refine ⟨by simp [p0Step, hstepC, heq, P0Inv, hinit], fun v q' hq' => ?_⟩
            simp only [p0Step, hstepC, heq, ↓reduceIte, p0Pebbles, Option.some.injEq] at hq' ⊢
            subst hq'
            refine ⟨some (.lit v (α v), .afterInitA), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            have hne : ¬ (v = v' ∧ α v = b') := fun ⟨h1, h2⟩ => heq (h1 ▸ h2)
            exact ⟨some (.lit v (I.initValuation v)), by simp [redStepB, hne], rfl⟩
        | _ => simp [redStepC] at hstepC
      | initP1 =>
        obtain ⟨rfl, hInv⟩ := hm
        cases x with
        | eVar v' =>
          refine ⟨by simp [p0Step, hstepC, P0Inv], fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles] at hq' ⊢
          split_ifs at hq' with hv
          · subst hv; cases hq'
            refine ⟨some (.lit v (I.initValuation v), .initP1), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            exact ⟨none, by simp [redStepB], rfl⟩
        | f1 j b' =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_f1 I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_f1 I _ _ _ j b' hstepC v⟩
        | ft =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_ft I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_ft I _ _ _ hstepC v⟩
        | _ => simp [redStepC, redStartLoopC] at hstepC
      | p1F s =>
        obtain ⟨hInv, hpres0⟩ := hm
        by_cases hs : s.val < I.numVars1
        · cases x with
          | f1 j b' =>
            have hqc' : qc' = .p1F ⟨s.val + 1, by omega⟩ := by
              simpa [redStepC, hs] using hstepC.symm
            subst hqc'
            refine ⟨?_, fun v q' hq' => ?_⟩
            · simp only [p0Step, hstepC, P0Inv]
              refine ⟨hInv, fun v hv => ?_⟩
              have hne : v ≠ gcVar1 I j := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              simp [valUpdate, hne, hpres0 v hv]
            · simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
              subst hq'; exact ⟨_, rfl, step_active_f1 I α _ _ j b' hstepC v⟩
          | _ => simp [redStepC, hs] at hstepC
        · cases x with
          | ft =>
            have hqc' : qc' = .p1Val ⟨0, Nat.zero_lt_succ _⟩ := by
              simpa [redStepC, hs] using hstepC.symm
            subst hqc'
            refine ⟨?_, fun v q' hq' => ?_⟩
            · simp only [p0Step, hstepC, P0Inv]
              refine ⟨hInv, fun v hv => ?_, by simp [valUpdate],
                fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
              have hne : v ≠ I.turnVar := fun h => by
                have := congrArg Fin.val h; simp [GcInstance.turnVar_val] at this; omega
              simp [valUpdate, hne, hpres0 v hv]
            · simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
              subst hq'; exact ⟨_, rfl, step_active_ft I α _ _ hstepC v⟩
          | _ => simp [redStepC, hs] at hstepC
      | p1Val s =>
        obtain ⟨hInv, hpres0, hturn, hcl⟩ := hm
        by_cases hs : s.val < I.clauses.length
        · cases x with
          | aLit v' b' =>
            have hhas : gcClauseHasLit I.clauses[s.val] v'.val b' = true := by
              by_contra hno; simp [redStepC, hs, hno] at hstepC
            have hqc' : qc' = .p1Val ⟨s.val + 1, by omega⟩ := by
              simpa [redStepC, hs, hhas] using hstepC.symm
            subst hqc'
            by_cases heq : α v' = b'
            · refine ⟨?_, fun v q' hq' => ?_⟩
              · simp only [p0Step, hstepC, heq, ↓reduceIte, P0Inv]
                refine ⟨hInv, hpres0, hturn, fun i hi => ?_⟩
                by_cases hilt : i.val < s.val
                · exact hcl i hilt
                · have his : i.val = s.val := by omega
                  have hci : I.clauses[i] = I.clauses[s.val] := by simp [his]
                  rw [hci, gcEvalClause_eq_true_iff_exists_hasLit
                    (hcl_wf _ (List.getElem_mem hs))]
                  exact ⟨v', heq.symm ▸ hhas⟩
              · simp only [p0Step, hstepC, heq, ↓reduceIte, p0Pebbles, Option.some.injEq] at hq' ⊢
                subst hq'
                refine ⟨some (.lit v (α v), .p1Val s), rfl, ?_⟩
                simp only [redAutomaton, redStepA, hstepC]
                refine ⟨some (.lit v (α v)), ?_, rfl⟩
                by_cases hv : v = v'
                · subst hv; simp [redStepB, heq]
                · simp [redStepB, hv]
            · refine ⟨by simp [p0Step, hstepC, heq, P0Inv], fun v q' hq' => ?_⟩
              simp only [p0Step, hstepC, heq, ↓reduceIte, p0Pebbles] at hq' ⊢
              split_ifs at hq' with hv
              · subst hv; cases hq'
                refine ⟨some (.lit v (α v), .p1Val s), rfl, ?_⟩
                simp only [redAutomaton, redStepA, hstepC]
                exact ⟨none, by simp [redStepB, heq], rfl⟩
          | _ => simp [redStepC, hs] at hstepC
        · cases x with
          | a =>
            have hqc' : qc' = .p0CheckV := by simpa [redStepC, hs] using hstepC.symm
            subst hqc'
            have hform : I.evalFormula α = true := by
              rw [GcInstance.evalFormula_eq_true_iff]
              intro c hc
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              exact hcl ⟨i, hi⟩ (by omega)
            have hInvF : Inv false α :=
              hp1 αPrev α hInv (GcInstance.validMove_true_iff.2 ⟨hturn, hpres0, hform⟩)
            obtain ⟨hm0, hInvT⟩ := hp0 α hInvF
            have ⟨hturn0, hpres1, hform0⟩ := GcInstance.validMove_false_iff.1 hm0
            refine ⟨by simp [p0Step, hstepC, P0Inv, hInvT, hform0], fun v q' hq' => ?_⟩
            simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
            subst hq'
            refine ⟨some (.lit v (α v), .p1Val s), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            refine ⟨some (.lit v (f₀ α v)), ?_, rfl⟩
            simp only [redStepB]
            by_cases h0 : v.val < I.numVars0
            · simp only [h0, ↓reduceIte]; cases f₀ α v <;> simp
            · by_cases h1 : v.val < I.numVars0 + I.numVars1
              · simp only [h0, h1, ↓reduceIte, Set.mem_singleton_iff]
                rw [hpres1 v (by omega) h1]
              · have hvt : v = I.turnVar := Fin.ext <| by
                  have hlt : v.val < I.numVars0 + I.numVars1 + 1 := I.numVars_eq ▸ v.isLt
                  rw [GcInstance.turnVar_val]; omega
                simp only [h0, h1, ↓reduceIte, Set.mem_singleton_iff]
                rw [hvt, hturn0]
          | _ => simp [redStepC, hs] at hstepC
      | p0CheckV =>
        obtain ⟨hInv, hform⟩ := hm
        cases x with
        | eVar v' =>
          refine ⟨by simp [p0Step, hstepC, P0Inv], fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles] at hq' ⊢
          split_ifs at hq' with hv
          · subst hv; cases hq'
            refine ⟨some (.lit v (α v), .p0CheckV), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            exact ⟨none, by simp [redStepB], rfl⟩
        | cClause i =>
          have hci := (GcInstance.evalFormula_eq_true_iff I α).1 hform _ (List.getElem_mem i.isLt)
          have hex : ∃ v : Fin I.numVars, gcClauseHasLit I.clauses[i.val] v.val (α v) = true :=
            (gcEvalClause_eq_true_iff_exists_hasLit (hcl_wf _ (List.getElem_mem i.isLt)) α).1 hci
          refine ⟨by simp only [p0Step, hstepC]; split_ifs <;> trivial, fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, hex, ↓reduceDIte, p0Pebbles] at hq' ⊢
          split_ifs at hq' with hv
          · subst hv; cases hq'
            refine ⟨some (.lit hex.choose (α hex.choose), .p0CheckV), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            exact ⟨none, by simp only [redStepB, hex.choose_spec, ↓reduceIte,
              Set.mem_singleton_iff], rfl⟩
        | f1 j b' =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_f1 I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_f1 I α _ _ j b' hstepC v⟩
        | ft =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_ft I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_ft I α _ _ hstepC v⟩
        | _ => simp [redStepC, redStartLoopC] at hstepC
      | p0CheckC =>
        obtain ⟨hInv, hform⟩ := hm
        cases x with
        | cClause i =>
          have hci := (GcInstance.evalFormula_eq_true_iff I α).1 hform _ (List.getElem_mem i.isLt)
          have hex : ∃ v : Fin I.numVars, gcClauseHasLit I.clauses[i.val] v.val (α v) = true :=
            (gcEvalClause_eq_true_iff_exists_hasLit (hcl_wf _ (List.getElem_mem i.isLt)) α).1 hci
          refine ⟨by simp only [p0Step, hstepC]; split_ifs <;> trivial, fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, hex, ↓reduceDIte, p0Pebbles] at hq' ⊢
          split_ifs at hq' with hv
          · subst hv; cases hq'
            refine ⟨some (.lit hex.choose (α hex.choose), .p0CheckC), rfl, ?_⟩
            simp only [redAutomaton, redStepA, hstepC]
            exact ⟨none, by simp only [redStepB, hex.choose_spec, ↓reduceIte,
              Set.mem_singleton_iff], rfl⟩
        | f1 j b' =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_f1 I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_f1 I α _ _ j b' hstepC v⟩
        | ft =>
          refine ⟨by simpa [p0Step, hstepC] using p0_startLoop_ft I hInv hstepC,
            fun v q' hq' => ?_⟩
          simp only [p0Step, hstepC, p0Pebbles, Option.some.injEq] at hq' ⊢
          subst hq'; exact ⟨_, rfl, step_active_ft I α _ _ hstepC v⟩
        | _ => simp [redStepC, redStartLoopC] at hstepC

/-- **Section 6.3 ($\Leftarrow$) + Remark `rem:notdup`**: if Player 0 wins `I`, then
`redAutomaton I` has non-duplicating width `≤ I.numVars` (and hence width `≤ I.numVars`). -/
theorem gcPlayer0Wins_imp_redAutomaton_widthNoDupLe {I : GcInstance} (hwf : I.WellFormed)
    (hwin : GcPlayer0Wins I) :
    (redAutomaton I).WidthNoDupLe I.numVars := by
  classical
  let Inv : Bool → (Fin I.numVars → Bool) → Prop := fun b β => ¬ GcPlayer1WinsFrom I b β
  let f₀ : (Fin I.numVars → Bool) → (Fin I.numVars → Bool) := fun β =>
    if h : ∃ β', I.validMove false β β' ∧ Inv true β' then h.choose else β
  have hinit : Inv true I.initValuation := gcPlayer0Wins_iff.1 hwin
  have hp1 : ∀ α α', Inv true α → I.validMove true α α' → Inv false α' := fun α α' hA hm h1 =>
    hA (GcPlayer1WinsFrom.turn1 hm h1)
  have hp0 : ∀ α, Inv false α → I.validMove false α (f₀ α) ∧ Inv true (f₀ α) := by
    intro α hA
    have hex : ∃ β', I.validMove false α β' ∧ Inv true β' := by
      by_contra hno
      push Not at hno
      exact hA (GcPlayer1WinsFrom.turn0 fun β' hm => not_not.1 (hno β' hm))
    simpa only [f₀, hex, ↓reduceDIte] using hex.choose_spec
  let runMode (u : List (RedAlpha I)) : P0Mode I := u.foldl (p0Step I f₀) .atInit
  have hinv : ∀ u, P0Inv I Inv (runMode u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => trivial
    | append_singleton u x ih =>
      simp only [runMode, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (p0Step_valid_and_inv I hwf f₀ Inv hinit hp1 hp0 _ ih x).1
  rw [FinAutomaton.widthNoDupLe_iff]
  refine ⟨fun u => p0Pebbles I (runMode u),
    FinAutomaton.isWidthNoDupWinning_iff.2 ⟨fun _ => rfl, ?_, ?_⟩⟩
  · intro u x v q' hq'
    simp only [runMode, List.foldl_append, List.foldl_cons, List.foldl_nil] at hq'
    exact (p0Step_valid_and_inv I hwf f₀ Inv hinit hp1 hp0 _ (hinv u) x).2 v q' hq'
  · intro u _
    cases hm : runMode u with
    | won vWin => exact ⟨vWin, none, trivial, by simp [p0Pebbles]⟩
    | atInit => exact ⟨I.turnVar, some (.init, .start), trivial, rfl⟩
    | active _ α qc => exact ⟨I.turnVar, some (.lit I.turnVar (α I.turnVar), qc), trivial, rfl⟩

end Dir1

/-! ### Section 6.3 — Direction 2: `WidthLe (redAutomaton I) I.numVars → GcPlayer0Wins I` -/

section Dir2

/-- Subset of `RedStateA I` encoding valuation `α` at controller state `qc`. -/
private def valSubset (I : GcInstance) (α : Fin I.numVars → Bool) (qc : RedStateCNT I) :
    Set (RedStateA I) :=
  {r | ∃ v : Fin I.numVars, r = some (.lit v (α v), qc)}

private theorem redAutomaton_strategy_nonempty {I : GcInstance}
    {σ : List (RedAlpha I) → Finset (RedStateA I)}
    (hwin : (redAutomaton I).IsWidthWinning I.numVars σ) (u : List (RedAlpha I)) :
    (σ u).Nonempty := by
  have hu : u ∈ (redAutomaton I).language := by
    rw [FinAutomaton.isUniversal_iff.1 (redAutomaton_isUniversal I)]; trivial
  obtain ⟨q, hq, _⟩ := (FinAutomaton.isWidthWinning_iff.1 hwin).2 u hu
  exact ⟨q, hq⟩

private theorem p1_f1_phase {I : GcInstance}
    {σ : List (RedAlpha I) → Finset (RedStateA I)}
    (hσ : (redAutomaton I).toPointedNA.WidthStrategy I.numVars σ)
    (α α' : Fin I.numVars → Bool) :
    ∀ (m : ℕ) (hm : m ≤ I.numVars1) (u : List (RedAlpha I)) (qc : RedStateCNT I),
      (m = 0 ∧ (qc = .initP1 ∨ qc = .p0CheckV) ∨
        0 < m ∧ qc = .p1F ⟨m, Nat.lt_succ_of_le hm⟩) →
      (∀ r ∈ σ u, r ∈ valSubset I
        (fun v => if I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + m then α' v else α v) qc) →
      ∃ w : List (RedAlpha I),
        ∀ r ∈ σ (u ++ w), r ∈ valSubset I
          (fun v => if I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + I.numVars1 then α' v else α v)
          (if I.numVars1 = 0 then qc else .p1F ⟨I.numVars1, Nat.lt_succ_self _⟩) := by
  have hσstep := (PointedNA.widthStrategy_iff.1 hσ).2.2
  intro m hm
  obtain ⟨d, hd⟩ : ∃ d, m + d = I.numVars1 := ⟨I.numVars1 - m, by omega⟩
  induction d generalizing m with
  | zero =>
    intro u qc hqc hsub
    have hmeq : m = I.numVars1 := by omega
    subst hmeq
    refine ⟨[], ?_⟩
    simp only [List.append_nil]
    split_ifs with h0
    · exact hsub
    · rcases hqc with ⟨h1, _⟩ | ⟨_, rfl⟩
      · omega
      · exact hsub
  | succ d ih =>
    intro u qc hqc hsub
    have hmlt : m < I.numVars1 := by omega
    let j : Fin I.numVars1 := ⟨m, hmlt⟩
    let x : RedAlpha I := .f1 j (α' (gcVar1 I j))
    have hstepC : redStepC I qc x = some (.p1F ⟨m + 1, by omega⟩) := by
      rcases hqc with ⟨rfl, rfl | rfl⟩ | ⟨_, rfl⟩
      · have hpos : 0 < I.numVars1 := by omega
        simp [redStepC, redStartLoopC, hpos, x]
      · have hpos : 0 < I.numVars1 := by omega
        simp [redStepC, redStartLoopC, hpos, x]
      · simp [redStepC, hmlt, x]
    have hsub' : ∀ r ∈ σ (u ++ [x]), r ∈ valSubset I
        (fun v => if I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + (m + 1) then α' v else α v)
        (.p1F ⟨m + 1, by omega⟩) := by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hσstep u x r hr
      obtain ⟨v, rfl⟩ := hsub p hp
      simp only [redAutomaton, redStepA, hstepC] at hpr
      obtain ⟨ob, hob, rfl⟩ := hpr
      simp only [redStepB, x] at hob
      by_cases hv : v = gcVar1 I j
      · subst hv
        simp only [↓reduceIte, Set.mem_singleton_iff] at hob
        subst hob
        have hcnd : I.numVars0 ≤ (gcVar1 I j).val ∧ (gcVar1 I j).val < I.numVars0 + (m + 1) := by
          simp [j]
        refine ⟨gcVar1 I j, ?_⟩
        simp only [Option.map_some, hcnd, and_self, ↓reduceIte]
      · simp only [hv, ↓reduceIte, Set.mem_singleton_iff] at hob
        subst hob
        refine ⟨v, ?_⟩
        have hne : v.val ≠ I.numVars0 + m := fun h => hv (Fin.ext (by simp [j, h]))
        have hiff : (I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + m) ↔
            (I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + (m + 1)) := by omega
        simp [hiff]
    obtain ⟨w, hw⟩ := ih (m + 1) (by omega) (by omega) (u ++ [x])
      (.p1F ⟨m + 1, by omega⟩) (Or.inr ⟨Nat.succ_pos _, rfl⟩) hsub'
    have hne0 : I.numVars1 ≠ 0 := by omega
    refine ⟨x :: w, ?_⟩
    simpa [List.append_assoc, hne0] using hw

private theorem p1_val_phase {I : GcInstance} (hwf : I.WellFormed)
    {σ : List (RedAlpha I) → Finset (RedStateA I)}
    (hσ : (redAutomaton I).toPointedNA.WidthStrategy I.numVars σ)
    (α' : Fin I.numVars → Bool) (hform : I.evalFormula α' = true) :
    ∀ (m : ℕ) (hm : m ≤ I.clauses.length) (u : List (RedAlpha I)),
      (∀ r ∈ σ u, r ∈ valSubset I α' (.p1Val ⟨m, Nat.lt_succ_of_le hm⟩)) →
      ∃ w : List (RedAlpha I),
        ∀ r ∈ σ (u ++ w), r ∈ valSubset I α' (.p1Val ⟨I.clauses.length, Nat.lt_succ_self _⟩) := by
  have hσstep := (PointedNA.widthStrategy_iff.1 hσ).2.2
  have hcl_wf := (I.wellFormed_iff.1 hwf).2
  intro m hm
  obtain ⟨d, hd⟩ : ∃ d, m + d = I.clauses.length := ⟨I.clauses.length - m, by omega⟩
  induction d generalizing m with
  | zero =>
    intro u hsub
    have hmeq : m = I.clauses.length := by omega
    subst hmeq
    exact ⟨[], by simpa using hsub⟩
  | succ d ih =>
    intro u hsub
    have hmlt : m < I.clauses.length := by omega
    have hcl_true : I.evalClause α' I.clauses[m] = true :=
      (GcInstance.evalFormula_eq_true_iff I α').1 hform _ (List.getElem_mem hmlt)
    obtain ⟨v₀, hv₀⟩ := (gcEvalClause_eq_true_iff_exists_hasLit
      (hcl_wf _ (List.getElem_mem hmlt)) α').1 hcl_true
    let x : RedAlpha I := .aLit v₀ (α' v₀)
    have hstepC : redStepC I (.p1Val ⟨m, Nat.lt_succ_of_le hm⟩) x =
        some (.p1Val ⟨m + 1, by omega⟩) := by
      simp [redStepC, hmlt, x, hv₀]
    have hsub' : ∀ r ∈ σ (u ++ [x]), r ∈ valSubset I α' (.p1Val ⟨m + 1, by omega⟩) := by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hσstep u x r hr
      obtain ⟨v, rfl⟩ := hsub p hp
      simp only [redAutomaton, redStepA, hstepC] at hpr
      obtain ⟨ob, hob, rfl⟩ := hpr
      simp only [redStepB, x] at hob
      by_cases hv : v = v₀
      · subst hv; simp only [↓reduceIte, Set.mem_singleton_iff] at hob; subst hob; exact ⟨v, rfl⟩
      · simp only [hv, ↓reduceIte, Set.mem_singleton_iff] at hob; subst hob; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := ih (m + 1) (by omega) (by omega) (u ++ [x]) hsub'
    exact ⟨x :: w, by simpa [List.append_assoc] using hw⟩

private theorem gcPlayer1WinsFrom_not_widthWinning {I : GcInstance} (hwf : I.WellFormed)
    {σ : List (RedAlpha I) → Finset (RedStateA I)}
    (hwin : (redAutomaton I).IsWidthWinning I.numVars σ)
    {τ : Bool} {α : Fin I.numVars → Bool}
    (h1 : GcPlayer1WinsFrom I τ α) :
    match τ with
    | true =>
        ∀ u qc, (qc = .initP1 ∨ qc = .p0CheckV) → (∀ r ∈ σ u, r ∈ valSubset I α qc) → False
    | false =>
        ∀ u,
          (∀ r ∈ σ u, r ∈ valSubset I α (.p1Val ⟨I.clauses.length, Nat.lt_succ_self _⟩)) → False
    := by
  have hσ := (FinAutomaton.isWidthWinning_iff.1 hwin).1
  have ⟨_, hσcard, hσstep⟩ := PointedNA.widthStrategy_iff.1 hσ
  have hcl_wf := (I.wellFormed_iff.1 hwf).2
  induction h1 with
  | @turn1 α α' hm1 _ ih =>
    intro u qc hqc hsub
    have ⟨hturn', hpres0', hform'⟩ := GcInstance.validMove_true_iff.1 hm1
    obtain ⟨w₁, hw₁⟩ := p1_f1_phase hσ α α' 0 (Nat.zero_le _) u qc (Or.inl ⟨rfl, hqc⟩)
      (by
        intro r hr
        obtain ⟨v, rfl⟩ := hsub r hr
        exact ⟨v, by simp⟩)
    have hstepFt : redStepC I (if I.numVars1 = 0 then qc else .p1F ⟨I.numVars1, Nat.lt_succ_self _⟩)
        .ft = some (.p1Val ⟨0, Nat.zero_lt_succ _⟩) := by
      split_ifs with h0
      · rcases hqc with rfl | rfl <;> simp [redStepC, redStartLoopC, h0]
      · simp [redStepC]
    have hsubFt : ∀ r ∈ σ (u ++ w₁ ++ [.ft]),
        r ∈ valSubset I α' (.p1Val ⟨0, Nat.zero_lt_succ _⟩) := by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hσstep (u ++ w₁) .ft r hr
      obtain ⟨v, rfl⟩ := hw₁ p hp
      simp only [redAutomaton, redStepA, hstepFt] at hpr
      obtain ⟨ob, hob, rfl⟩ := hpr
      simp only [redStepB] at hob
      by_cases hvt : v = I.turnVar
      · subst hvt; simp only [↓reduceIte, Set.mem_singleton_iff] at hob; subst hob
        exact ⟨I.turnVar, by simp [hturn']⟩
      · simp only [hvt, ↓reduceIte, Set.mem_singleton_iff] at hob; subst hob
        refine ⟨v, ?_⟩
        have hlt : v.val < I.numVars0 + I.numVars1 := by
          have hvlt : v.val < I.numVars0 + I.numVars1 + 1 := I.numVars_eq ▸ v.isLt
          have hne : v.val ≠ I.numVars0 + I.numVars1 := fun h =>
            hvt (Fin.ext (by rw [GcInstance.turnVar_val, h]))
          omega
        by_cases h0 : v.val < I.numVars0
        · have hnot : ¬ (I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + I.numVars1) := by omega
          simp [hnot, hpres0' v h0]
        · have hyes : I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + I.numVars1 := by omega
          simp [hyes]
    obtain ⟨w₂, hw₂⟩ := p1_val_phase hwf hσ α' hform' 0 (Nat.zero_le _) (u ++ w₁ ++ [.ft]) hsubFt
    exact ih (u ++ w₁ ++ [.ft] ++ w₂) hw₂
  | @turn0 α _ ih =>
    intro u hsub
    have hstepA : redStepC I (.p1Val ⟨I.clauses.length, Nat.lt_succ_self _⟩) .a =
        some .p0CheckV := by
      simp [redStepC]
    have hmemA : ∀ r ∈ σ (u ++ [.a]),
        ∃ v b, r = some (.lit v b, .p0CheckV) ∧
          (I.numVars0 ≤ v.val → v.val < I.numVars0 + I.numVars1 → b = α v) ∧
          (v = I.turnVar → b = false) := by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hσstep u .a r hr
      obtain ⟨v, rfl⟩ := hsub p hp
      simp only [redAutomaton, redStepA, hstepA] at hpr
      obtain ⟨ob, hob, rfl⟩ := hpr
      simp only [redStepB] at hob
      by_cases h0 : v.val < I.numVars0
      · simp only [h0, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hob
        rcases hob with rfl | rfl
        · exact ⟨v, false, rfl, fun hge _ => by omega, fun h => by
            have := congrArg Fin.val h; simp [GcInstance.turnVar_val] at this; omega⟩
        · exact ⟨v, true, rfl, fun hge _ => by omega, fun h => by
            have := congrArg Fin.val h; simp [GcInstance.turnVar_val] at this; omega⟩
      · by_cases h1 : v.val < I.numVars0 + I.numVars1
        · simp only [h0, h1, ↓reduceIte, Set.mem_singleton_iff] at hob; subst hob
          exact ⟨v, α v, rfl, fun _ _ => rfl, fun h => by
            have := congrArg Fin.val h; simp [GcInstance.turnVar_val] at this; omega⟩
        · simp only [h0, h1, ↓reduceIte, Set.mem_singleton_iff] at hob; subst hob
          exact ⟨v, false, rfl, fun _ hlt => by omega, fun _ => rfl⟩
    by_cases hcov : ∀ v : Fin I.numVars, ∃ b : Bool, some (.lit v b, .p0CheckV) ∈ σ (u ++ [.a])
    · classical
      let α' : Fin I.numVars → Bool := fun v => (hcov v).choose
      have hα'_mem : ∀ v, some (.lit v (α' v), .p0CheckV) ∈ σ (u ++ [.a]) :=
        fun v => (hcov v).choose_spec
      let emb : Fin I.numVars ↪ RedStateA I :=
        ⟨fun v => some (.lit v (α' v), .p0CheckV), fun v₁ v₂ h =>
          (RedStateBNT.lit.inj (Prod.mk.inj (Option.some.inj h)).1).1⟩
      have hsub_fin : Finset.univ.map emb ⊆ σ (u ++ [.a]) := fun r hr => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hr; exact hα'_mem v
      have hEq : Finset.univ.map emb = σ (u ++ [.a]) :=
        Finset.eq_of_subset_of_card_le hsub_fin (by simp [hσcard])
      have hsub' : ∀ r ∈ σ (u ++ [.a]), r ∈ valSubset I α' .p0CheckV := fun r hr => by
        rw [← hEq, Finset.mem_map] at hr; obtain ⟨v, _, rfl⟩ := hr; exact ⟨v, rfl⟩
      by_cases hform' : I.evalFormula α' = true
      · have hturn' : α' I.turnVar = false := by
          obtain ⟨v, b, heq, _, ht⟩ := hmemA _ (hα'_mem I.turnVar)
          rcases RedStateBNT.lit.inj (Prod.mk.inj (Option.some.inj heq)).1 with ⟨rfl, rfl⟩
          exact ht rfl
        have hpres1' : ∀ v : Fin I.numVars,
            I.numVars0 ≤ v.val → v.val < I.numVars0 + I.numVars1 → α' v = α v := by
          intro v hge hlt
          obtain ⟨v', b, heq, hp1, _⟩ := hmemA _ (hα'_mem v)
          rcases RedStateBNT.lit.inj (Prod.mk.inj (Option.some.inj heq)).1 with ⟨rfl, rfl⟩
          exact hp1 hge hlt
        exact ih α' (GcInstance.validMove_false_iff.2 ⟨hturn', hpres1', hform'⟩)
          (u ++ [.a]) .p0CheckV (Or.inr rfl) hsub'
      · have hnot : ¬ ∀ c ∈ I.clauses, I.evalClause α' c = true := fun hall =>
          hform' ((GcInstance.evalFormula_eq_true_iff I α').2 hall)
        push Not at hnot
        obtain ⟨c, hc, hcfalse⟩ := hnot
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨r, hr⟩ := redAutomaton_strategy_nonempty hwin (u ++ [.a] ++ [.cClause ⟨i, hi⟩])
        obtain ⟨p, hp, hpr⟩ := hσstep (u ++ [.a]) (.cClause ⟨i, hi⟩) r hr
        obtain ⟨v, rfl⟩ := hsub' p hp
        have hstepCi : redStepC I .p0CheckV (.cClause ⟨i, hi⟩) =
            some (.p1F ⟨0, Nat.zero_lt_succ _⟩) := rfl
        simp only [redAutomaton, redStepA, hstepCi] at hpr
        obtain ⟨ob, hob, _⟩ := hpr
        simp only [redStepB] at hob
        split_ifs at hob with hhas
        · exact hcfalse ((gcEvalClause_eq_true_iff_exists_hasLit
            (hcl_wf _ (List.getElem_mem hi)) α').2 ⟨v, hhas⟩)
        · exact hob
    · push Not at hcov
      obtain ⟨v₀, hv₀⟩ := hcov
      obtain ⟨r, hr⟩ := redAutomaton_strategy_nonempty hwin (u ++ [.a] ++ [.eVar v₀])
      obtain ⟨p, hp, hpr⟩ := hσstep (u ++ [.a]) (.eVar v₀) r hr
      obtain ⟨v, b, rfl, _, _⟩ := hmemA p hp
      have hstepEv : redStepC I .p0CheckV (.eVar v₀) = some .p0CheckC := rfl
      simp only [redAutomaton, redStepA, hstepEv] at hpr
      obtain ⟨ob, hob, _⟩ := hpr
      simp only [redStepB] at hob
      split_ifs at hob with heq
      · subst heq; exact hv₀ b hp
      · exact hob

/-- **Section 6.3 ($\Rightarrow$)**: if `redAutomaton I` has width `≤ I.numVars`, then Player 0
wins `I`. -/
theorem redAutomaton_widthLe_imp_gcPlayer0Wins {I : GcInstance} (hwf : I.WellFormed)
    (hW : (redAutomaton I).WidthLe I.numVars) :
    GcPlayer0Wins I := by
  classical
  rw [gcPlayer0Wins_iff]
  intro h1
  obtain ⟨σ, hwin⟩ := FinAutomaton.widthLe_iff.1 hW
  have ⟨hσ0, hσcard, hσstep⟩ :=
    PointedNA.widthStrategy_iff.1 (FinAutomaton.isWidthWinning_iff.1 hwin).1
  have hmemA : ∀ r ∈ σ [.a], ∃ v b, r = some (.lit v b, .afterInitA) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep [] .a r hr
    rw [hσ0, Finset.mem_singleton] at hp; subst hp
    have hstepC : redStepC I .start .a = some .afterInitA := rfl
    simp only [redAutomaton, redStepA, hstepC] at hpr
    obtain ⟨ob, ⟨v, b, rfl⟩, rfl⟩ := hpr
    exact ⟨v, b, rfl⟩
  have hmiss : ∃ p : Fin I.numVars × Bool, some (.lit p.1 p.2, .afterInitA) ∉ σ [.a] := by
    by_contra hall
    push Not at hall
    let emb : Fin I.numVars × Bool ↪ RedStateA I :=
      ⟨fun p => some (.lit p.1 p.2, .afterInitA), fun p₁ p₂ h => by
        rcases RedStateBNT.lit.inj (Prod.mk.inj (Option.some.inj h)).1 with ⟨h1, h2⟩
        exact Prod.ext h1 h2⟩
    have hsub : Finset.univ.map emb ⊆ σ [.a] := fun r hr => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.1 hr; exact hall p
    have hle := (Finset.card_le_card hsub).trans (hσcard [.a])
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hle
    have hpos : 0 < I.numVars := by rw [I.numVars_eq]; omega
    omega
  obtain ⟨⟨v₀, b₀⟩, hmiss₀⟩ := hmiss
  have hsubD : ∀ r ∈ σ [.a, .dLit v₀ b₀], r ∈ valSubset I I.initValuation .initP1 := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep [.a] (.dLit v₀ b₀) r hr
    obtain ⟨v, b, rfl⟩ := hmemA p hp
    have hstepC : redStepC I .afterInitA (.dLit v₀ b₀) = some .initP1 := rfl
    simp only [redAutomaton, redStepA, hstepC] at hpr
    obtain ⟨ob, hob, rfl⟩ := hpr
    have hne : ¬ (v = v₀ ∧ b = b₀) := by rintro ⟨rfl, rfl⟩; exact hmiss₀ hp
    simp only [redStepB, hne, ↓reduceIte, Set.mem_singleton_iff] at hob
    subst hob
    exact ⟨v, rfl⟩
  exact gcPlayer1WinsFrom_not_widthWinning hwf hwin h1 [.a, .dLit v₀ b₀] .initP1 (Or.inl rfl) hsubD

end Dir2

/-- **Section 6.3 Correctness Theorem**: for any well-formed `Gc` instance `I`, Player 0 wins `I`
iff the reduction automaton `redAutomaton I` has width at most `I.numVars`. -/
theorem gcPlayer0Wins_iff_redAutomaton_widthLe {I : GcInstance} (hwf : I.WellFormed) :
    GcPlayer0Wins I ↔ (redAutomaton I).WidthLe I.numVars :=
  ⟨fun h => (gcPlayer0Wins_imp_redAutomaton_widthNoDupLe hwf h).widthLe
      (by rw [I.numVars_eq]; omega),
   redAutomaton_widthLe_imp_gcPlayer0Wins hwf⟩

/-- **Remark `rem:notdup` Correctness Theorem**: for any well-formed `Gc` instance `I`, Player 0
wins `I` iff `redAutomaton I` has non-duplicating width at most `I.numVars`. -/
theorem gcPlayer0Wins_iff_redAutomaton_widthNoDupLe {I : GcInstance} (hwf : I.WellFormed) :
    GcPlayer0Wins I ↔ (redAutomaton I).WidthNoDupLe I.numVars :=
  ⟨gcPlayer0Wins_imp_redAutomaton_widthNoDupLe hwf,
   fun h => redAutomaton_widthLe_imp_gcPlayer0Wins hwf
      (h.widthLe (by rw [I.numVars_eq]; omega))⟩

/-! ### Formalization Note 3 Witness: Omitted `a_l` Self-Loops in Section 6.2.2 -/

/-- Transition function of $\mathcal{B}$ following the literal table in `main.tex:1049` without
the deterministic self-loops $q_{l'} \xrightarrow{a_l} q_{l'}$ for $\pi(l') \neq \pi(l)$. -/
def redStepBNoSelfLoop (I : GcInstance) (qb : RedStateBNT I) (x : RedAlpha I) :
    Set (Option (RedStateBNT I)) :=
  match qb, x with
  | .lit v b, .aLit v' b' =>
      if v = v' then (if b = b' then {some (.lit v b)} else {none}) else ∅
  | _, _ => redStepB I qb x

/-- Variant of `redAutomaton I` using `redStepBNoSelfLoop`. -/
def redAutomatonNoSelfLoop (I : GcInstance) : FinAutomaton (RedStateA I) (RedAlpha I) where
  start := some (.init, .start)
  step q x :=
    match q with
    | none => {none}
    | some (qb, qc) =>
        match redStepC I qc x with
        | none => {none}
        | some qc' => {r | ∃ ob ∈ redStepBNoSelfLoop I qb x, r = ob.map fun qb' => (qb', qc')}
  accept := Set.univ

private theorem redAutomatonNoSelfLoop_evalFrom_none (I : GcInstance) (w : List (RedAlpha I)) :
    none ∈ (redAutomatonNoSelfLoop I).evalFrom {none} w := by
  induction w with
  | nil => rw [PointedNA.evalFrom_nil]; exact Set.mem_singleton _
  | cons x w ih =>
    rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton]
    exact ih

private theorem redAutomatonNoSelfLoop_isUniversal (I : GcInstance) :
    (redAutomatonNoSelfLoop I).IsUniversal := by
  rw [FinAutomaton.isUniversal_iff]
  ext u
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rw [FinAutomaton.mem_language_iff]
  cases u with
  | nil =>
    exact ⟨some (.init, .start), trivial, by rw [PointedNA.evalFrom_nil]; exact Set.mem_singleton _⟩
  | cons x₁ rest =>
    cases x₁ with
    | a =>
      cases rest with
      | nil =>
        refine ⟨some (.lit I.turnVar true, .afterInitA), trivial, ?_⟩
        rw [PointedNA.evalFrom_cons, PointedNA.stepSet_singleton, PointedNA.evalFrom_nil]
        exact ⟨some (.lit I.turnVar true), ⟨I.turnVar, true, rfl⟩, rfl⟩
      | cons x₂ tail =>
        cases x₂ with
        | dLit v b =>
          refine ⟨none, trivial, ?_⟩
          rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_cons]
          refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) tail
            (redAutomatonNoSelfLoop_evalFrom_none I tail)
          refine PointedNA.mem_stepSet.2 ⟨some (.lit v b, .afterInitA), ?_, ?_⟩
          · rw [PointedNA.stepSet_singleton]; exact ⟨some (.lit v b), ⟨v, b, rfl⟩, rfl⟩
          · exact ⟨none, by simp [redStepBNoSelfLoop, redStepB], rfl⟩
        | _ =>
          refine ⟨none, trivial, ?_⟩
          rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_cons]
          refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) tail
            (redAutomatonNoSelfLoop_evalFrom_none I tail)
          refine PointedNA.mem_stepSet.2 ⟨some (.lit I.turnVar true, .afterInitA), ?_, ?_⟩
          · rw [PointedNA.stepSet_singleton]
            exact ⟨some (.lit I.turnVar true), ⟨I.turnVar, true, rfl⟩, rfl⟩
          · simp [redAutomatonNoSelfLoop, redStepC]
    | _ =>
      refine ⟨none, trivial, ?_⟩
      rw [PointedNA.evalFrom_cons]
      exact PointedNA.evalFrom_mono
        (Set.singleton_subset_iff.2 (by simp [redAutomatonNoSelfLoop, redStepC]))
        rest (redAutomatonNoSelfLoop_evalFrom_none I rest)

/-- **Formalization Note 3 witness**: without the deterministic self-loops
$q_{l'} \xrightarrow{a_l} q_{l'}$ ($\pi(l') \neq \pi(l)$) omitted from the table at
`main.tex:1049`, the reduction automaton fails on Example `ex:run` (`exRunGc`), which is won by
Player 0 (`exRunGc_mem_GcProblem`), because reading two distinct literals `a_x, a_y` in $L_\val$
erases all pebbles. -/
theorem redAutomatonNoSelfLoop_not_widthLe_exRunGc :
    ¬ (redAutomatonNoSelfLoop exRunGc).WidthLe exRunGc.numVars := by
  classical
  intro hW
  obtain ⟨σ, hwin⟩ := FinAutomaton.widthLe_iff.1 hW
  have ⟨hσ, hacc⟩ := FinAutomaton.isWidthWinning_iff.1 hwin
  have ⟨hσ0, hσcard, hσstep⟩ := PointedNA.widthStrategy_iff.1 hσ
  have hne : ∀ u, (σ u).Nonempty := fun u => by
    have hu : u ∈ (redAutomatonNoSelfLoop exRunGc).language := by
      rw [FinAutomaton.isUniversal_iff.1 (redAutomatonNoSelfLoop_isUniversal exRunGc)]; trivial
    obtain ⟨q, hq, _⟩ := hacc u hu
    exact ⟨q, hq⟩
  have hmemA : ∀ r ∈ σ [.a], ∃ v b, r = some (.lit v b, .afterInitA) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep [] .a r hr
    rw [hσ0, Finset.mem_singleton] at hp; subst hp
    obtain ⟨ob, ⟨v, b, rfl⟩, rfl⟩ := hpr
    exact ⟨v, b, rfl⟩
  have hmiss : ∃ p : Fin exRunGc.numVars × Bool,
      some (.lit p.1 p.2, .afterInitA) ∉ σ [.a] := by
    by_contra hall; push Not at hall
    let emb : Fin exRunGc.numVars × Bool ↪ RedStateA exRunGc :=
      ⟨fun p => some (.lit p.1 p.2, .afterInitA), fun p₁ p₂ h => by
        rcases RedStateBNT.lit.inj (Prod.mk.inj (Option.some.inj h)).1 with ⟨h1, h2⟩
        exact Prod.ext h1 h2⟩
    have hle := (Finset.card_le_card (show Finset.univ.map emb ⊆ σ [.a] from fun r hr => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.1 hr; exact hall p)).trans (hσcard [.a])
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at hle
    have hnv : exRunGc.numVars = 4 := by rw [GcInstance.numVars_eq]; rfl
    omega
  obtain ⟨⟨v₀, b₀⟩, hmiss₀⟩ := hmiss
  let u₁ : List (RedAlpha exRunGc) := [.a, .dLit v₀ b₀]
  have h1 : ∀ r ∈ σ u₁, ∃ v : Fin exRunGc.numVars, r = some (.lit v true, .initP1) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep [.a] (.dLit v₀ b₀) r hr
    obtain ⟨v, b, rfl⟩ := hmemA p hp
    have hne' : ¬ (v = v₀ ∧ b = b₀) := by rintro ⟨rfl, rfl⟩; exact hmiss₀ hp
    obtain ⟨ob, hob, rfl⟩ := hpr
    simp only [redStepBNoSelfLoop, redStepB, hne', ↓reduceIte, Set.mem_singleton_iff] at hob
    subst hob
    have hinit : exRunGc.initValuation v = true := by
      have hv : v.val < 4 := by
        have hlt := v.isLt
        have hnv : exRunGc.numVars = 4 := by rw [GcInstance.numVars_eq]; rfl
        omega
      rw [GcInstance.initValuation_apply]
      rcases v with ⟨i, hi⟩
      dsimp only at hv ⊢
      interval_cases i <;> rfl
    exact ⟨v, by simp only [Option.map_some, hinit]⟩
  let fz : RedAlpha exRunGc := .f1 ⟨0, by rw [exRunGc_numVars1]; decide⟩ true
  have h2 : ∀ r ∈ σ (u₁ ++ [fz]),
      ∃ v : Fin exRunGc.numVars,
        r = some (.lit v true, .p1F ⟨1, by rw [exRunGc_numVars1]; decide⟩) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep u₁ fz r hr
    obtain ⟨v, rfl⟩ := h1 p hp
    obtain ⟨ob, hob, rfl⟩ := hpr
    simp only [redStepBNoSelfLoop, redStepB, fz] at hob
    split_ifs at hob <;> (simp only [Set.mem_singleton_iff] at hob; subst hob; exact ⟨v, rfl⟩)
  have h3 : ∀ r ∈ σ (u₁ ++ [fz] ++ [.ft]),
      ∃ v : Fin exRunGc.numVars,
        r = some (.lit v true, .p1Val ⟨0, by rw [exRunGc_clauses]; decide⟩) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep (u₁ ++ [fz]) .ft r hr
    obtain ⟨v, rfl⟩ := h2 p hp
    obtain ⟨ob, hob, rfl⟩ := hpr
    simp only [redStepBNoSelfLoop, redStepB] at hob
    split_ifs at hob <;> (simp only [Set.mem_singleton_iff] at hob; subst hob; exact ⟨v, rfl⟩)
  let vx : Fin exRunGc.numVars := ⟨0, by rw [exRunGc_numVars]; decide⟩
  let vy : Fin exRunGc.numVars := ⟨1, by rw [exRunGc_numVars]; decide⟩
  have hc0 : redStepC exRunGc (.p1Val ⟨0, by rw [exRunGc_clauses]; decide⟩) (.aLit vx true) =
      some (.p1Val ⟨1, by rw [exRunGc_clauses]; decide⟩) := by
    simp [redStepC, exRunGc_clauses, gcClauseHasLit, vx]
  have hc1 : redStepC exRunGc (.p1Val ⟨1, by rw [exRunGc_clauses]; decide⟩) (.aLit vy true) =
      some (.p1Val ⟨2, by rw [exRunGc_clauses]; decide⟩) := by
    simp [redStepC, exRunGc_clauses, gcClauseHasLit, vy]
  have h4 : ∀ r ∈ σ (u₁ ++ [fz] ++ [.ft] ++ [.aLit vx true]),
      r = some (.lit vx true, .p1Val ⟨1, by rw [exRunGc_clauses]; decide⟩) := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := hσstep (u₁ ++ [fz] ++ [.ft]) (.aLit vx true) r hr
    obtain ⟨v, rfl⟩ := h3 p hp
    simp only [redAutomatonNoSelfLoop, hc0] at hpr
    obtain ⟨ob, hob, rfl⟩ := hpr
    simp only [redStepBNoSelfLoop] at hob
    split_ifs at hob with hv
    · subst hv; simp only [Set.mem_singleton_iff] at hob; subst hob; rfl
    · exact False.elim hob
  obtain ⟨r, hr⟩ := hne (u₁ ++ [fz] ++ [.ft] ++ [.aLit vx true] ++ [.aLit vy true])
  obtain ⟨p, hp, hpr⟩ := hσstep (u₁ ++ [fz] ++ [.ft] ++ [.aLit vx true]) (.aLit vy true) r hr
  rw [h4 p hp] at hpr
  simp only [redAutomatonNoSelfLoop, hc1] at hpr
  obtain ⟨ob, hob, _⟩ := hpr
  have hxy : vx ≠ vy := by intro h; have := congrArg Fin.val h; simp [vx, vy] at this
  simp [redStepBNoSelfLoop, hxy] at hob

end Papers.arxiv_1811_00483
