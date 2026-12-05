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

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Common

/-!
# Core Definitions: Automata, Infinite Games, and Width

This module formalizes Section 2 (`sec:def`), Section 3.1 (`sec:width`), and Section 7.1
(width of $\omega$-automata) of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`).

## Main definitions

* `PointedNA`: nondeterministic automaton transition structure with a single initial state,
  bridged to `Mathlib.Computability.NFA` and `Cslib.Automata.NA`.
* `FinAutomaton`: finite-word nondeterministic automaton (NFA) with language, determinism,
  completeness, pruning, DBP, and GFG predicates.
* `OmegaCond`, `buchiCond`, `coBuchiCond`, `safetyCond`, `parityCond`, `rabinCond`,
  `streettCond`, `mullerCond`: $\omega$-automata acceptance conditions and $\omega$-languages.
* `FinAutomaton.WidthLe`, `FinAutomaton.width`, `PointedNA.WidthInfLe`, `PointedNA.widthInf`:
  width games and width for finite-word NFAs and $\omega$-automata.

## Main results

* `FinAutomaton.isGFG_iff_width_eq_one`: an NFA is GFG iff its width is `1` (Section 3.1 Fact).
* `PointedNA.isGFGOmega_iff_widthInf_eq_one`: an $\omega$-automaton is GFG iff its width is `1`
  (Section 7.1).
-/

public section

namespace Papers.arxiv_1811_00483

open Filter Set Cslib

universe u v

/-! ### Helper Lemmas on `ωSequence.take` -/

/-- Taking `n + 1` elements of an `ωSequence` appends the `n`-th element to `take n`. -/
theorem omegaSeq_take_succ {α : Type*} (w : ωSequence α) (n : ℕ) :
    w.take (n + 1) = w.take n ++ [w n] := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [ωSequence.take, ωSequence.head, ωSequence.tail, List.cons_append]
    congr 1
    exact ih w.tail

/-- Length of `ωSequence.take n w` is `n`. -/
theorem omegaSeq_length_take {α : Type*} (w : ωSequence α) (n : ℕ) :
    (w.take n).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [ωSequence.take, ih]

/-- Indexing into `ωSequence.take n w`. -/
theorem omegaSeq_getElem_take {α : Type*} (w : ωSequence α) (n i : ℕ)
    (hi : i < (w.take n).length) :
    (w.take n)[i] = w i := by
  induction n generalizing w i with
  | zero => simp [ωSequence.take] at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [ωSequence.take, List.getElem_cons_succ]
      exact ih w.tail i (by simpa [ωSequence.take] using hi)

/-! ### Pointed Nondeterministic Automata -/

/-- A nondeterministic automaton transition system `(Q, α, q₀, Δ)` with a single initial state
`start : Q` and transition function `step : Q → α → Set Q` (`arXiv:1811.00483`, Section 2.1). -/
@[ext]
structure PointedNA (Q : Type u) (α : Type v) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Transition function `Δ : Q × α → 2^Q`. -/
  step : Q → α → Set Q

namespace PointedNA

variable {Q : Type u} {α : Type v}

/-- The set of `a`-successors `Δ(X, a) = {q ∈ Q | ∃ p ∈ X, q ∈ Δ(p, a)}`. -/
def stepSet (A : PointedNA Q α) (X : Set Q) (a : α) : Set Q :=
  ⋃ p ∈ X, A.step p a

/-- Membership characterization for `PointedNA.stepSet`. -/
theorem mem_stepSet {A : PointedNA Q α} {X : Set Q} {a : α} {q : Q} :
    q ∈ A.stepSet X a ↔ ∃ p ∈ X, q ∈ A.step p a := by
  simp [stepSet]

/-- The set of states reachable from `X` by reading a finite word `w`. -/
def evalFrom (A : PointedNA Q α) (X : Set Q) : List α → Set Q :=
  List.foldl A.stepSet X

@[simp]
theorem evalFrom_nil (A : PointedNA Q α) (X : Set Q) : A.evalFrom X [] = X := by
  rfl

@[simp]
theorem evalFrom_cons (A : PointedNA Q α) (X : Set Q) (a : α) (w : List α) :
    A.evalFrom X (a :: w) = A.evalFrom (A.stepSet X a) w := by
  rfl

@[simp]
theorem evalFrom_append (A : PointedNA Q α) (X : Set Q) (u v : List α) :
    A.evalFrom X (u ++ v) = A.evalFrom (A.evalFrom X u) v := by
  simp only [evalFrom, List.foldl_append]

theorem evalFrom_singleton (A : PointedNA Q α) (X : Set Q) (a : α) :
    A.evalFrom X [a] = A.stepSet X a := by
  rfl

@[simp]
theorem stepSet_empty (A : PointedNA Q α) (a : α) : A.stepSet ∅ a = ∅ := by
  ext q; simp [mem_stepSet]

@[simp]
theorem evalFrom_empty (A : PointedNA Q α) (w : List α) : A.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons, stepSet_empty]
    exact ih

@[simp]
theorem stepSet_singleton (A : PointedNA Q α) (p : Q) (a : α) :
    A.stepSet {p} a = A.step p a := by
  ext q; simp [mem_stepSet]

/-- Monotonicity of `stepSet` in the state subset. -/
theorem stepSet_mono {A : PointedNA Q α} {X Y : Set Q} (h : X ⊆ Y) (a : α) :
    A.stepSet X a ⊆ A.stepSet Y a := by
  intro q hq
  rcases mem_stepSet.mp hq with ⟨p, hp, hstep⟩
  exact mem_stepSet.mpr ⟨p, h hp, hstep⟩

/-- Monotonicity of `evalFrom` in the initial state subset. -/
theorem evalFrom_mono {A : PointedNA Q α} {X Y : Set Q} (h : X ⊆ Y) (w : List α) :
    A.evalFrom X w ⊆ A.evalFrom Y w := by
  induction w generalizing X Y with
  | nil => exact h
  | cons a w ih => exact ih (stepSet_mono h a)

/-- Membership in `evalFrom X u` decomposes into membership in `evalFrom {p} u` for some `p ∈ X`.
-/
theorem mem_evalFrom_iff_exists_mem {A : PointedNA Q α} {X : Set Q} {u : List α} {q : Q} :
    q ∈ A.evalFrom X u ↔ ∃ p ∈ X, q ∈ A.evalFrom {p} u := by
  induction u generalizing X with
  | nil =>
    simp only [evalFrom_nil, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨_, hp, hEq⟩ => hEq ▸ hp⟩
  | cons a u ih =>
    rw [evalFrom_cons, ih]
    constructor
    · rintro ⟨p', hp', hqu⟩
      obtain ⟨p, hp, hpp'⟩ := mem_stepSet.mp hp'
      refine ⟨p, hp, ?_⟩
      rw [evalFrom_cons]
      exact evalFrom_mono (fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        exact mem_stepSet.mpr ⟨p, Set.mem_singleton p, hpp'⟩) u hqu
    · rintro ⟨p, hp, hqu⟩
      rw [evalFrom_cons] at hqu
      obtain ⟨p', hp', hqu'⟩ := ih.mp hqu
      exact ⟨p', stepSet_mono (Set.singleton_subset_iff.mpr hp) a hp', hqu'⟩

/-- Conversion of a `PointedNA` with accepting set `F` to Mathlib's `NFA α Q`. -/
def toMathlibNFA (A : PointedNA Q α) (F : Set Q) : _root_.NFA α Q where
  step := A.step
  start := {A.start}
  accept := F

/-- `evalFrom` agrees with Mathlib's `NFA.evalFrom`. -/
theorem toMathlibNFA_evalFrom (A : PointedNA Q α) (F : Set Q) (X : Set Q) (w : List α) :
    (A.toMathlibNFA F).evalFrom X w = A.evalFrom X w := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih =>
    change (A.toMathlibNFA F).evalFrom ((A.toMathlibNFA F).stepSet X a) w =
      A.evalFrom (A.stepSet X a) w
    have hstep : (A.toMathlibNFA F).stepSet X a = A.stepSet X a := rfl
    rw [hstep]
    exact ih _

/-- Conversion of a `PointedNA` to Cslib's `Cslib.Automata.NA Q α`. -/
def toCslibNA (A : PointedNA Q α) : Cslib.Automata.NA Q α where
  Tr p a q := q ∈ A.step p a
  start := {A.start}

/-- An automaton is (partially) deterministic when every `(p, a)` has at most one successor. -/
def IsDeterministic (A : PointedNA Q α) : Prop :=
  ∀ p a, (A.step p a).Subsingleton

/-- Characterization of `PointedNA.IsDeterministic`. -/
theorem isDeterministic_iff {A : PointedNA Q α} :
    A.IsDeterministic ↔ ∀ p a, (A.step p a).Subsingleton :=
  Iff.rfl

/-- An automaton is complete when every `(p, a)` has at least one successor. -/
def IsComplete (A : PointedNA Q α) : Prop :=
  ∀ p a, (A.step p a).Nonempty

/-- Characterization of `PointedNA.IsComplete`. -/
theorem isComplete_iff {A : PointedNA Q α} :
    A.IsComplete ↔ ∀ p a, (A.step p a).Nonempty :=
  Iff.rfl

/-- An automaton is total deterministic when every `(p, a)` has a unique successor. -/
def IsTotalDeterministic (A : PointedNA Q α) : Prop :=
  ∀ p a, ∃! q, q ∈ A.step p a

/-- Total determinism is determinism plus completeness. -/
theorem isTotalDeterministic_iff {A : PointedNA Q α} :
    A.IsTotalDeterministic ↔ A.IsDeterministic ∧ A.IsComplete := by
  constructor
  · intro h
    refine ⟨fun p a q₁ h₁ q₂ h₂ => ?_, fun p a => ?_⟩
    · obtain ⟨q, _, huniq⟩ := h p a
      exact (huniq q₁ h₁).trans (huniq q₂ h₂).symm
    · obtain ⟨q, hq, _⟩ := h p a
      exact ⟨q, hq⟩
  · rintro ⟨hdet, hcomp⟩ p a
    obtain ⟨q, hq⟩ := hcomp p a
    exact ⟨q, hq, fun q' hq' => hdet p a hq' hq⟩

/-- `D` is obtained from `A` by pruning transitions (preserving the initial state). -/
def IsPruning (D A : PointedNA Q α) : Prop :=
  D.start = A.start ∧ ∀ p a, D.step p a ⊆ A.step p a

/-- Characterization of `PointedNA.IsPruning`. -/
theorem isPruning_iff {D A : PointedNA Q α} :
    D.IsPruning A ↔ D.start = A.start ∧ ∀ p a, D.step p a ⊆ A.step p a :=
  Iff.rfl

/-- Reachable sets of a pruning `D` of `A` are contained in those of `A`. -/
theorem IsPruning.evalFrom_subset {D A : PointedNA Q α} (h : D.IsPruning A) (X : Set Q)
    (w : List α) : D.evalFrom X w ⊆ A.evalFrom X w := by
  induction w generalizing X with
  | nil => exact Subset.rfl
  | cons a w ih =>
    rw [evalFrom_cons, evalFrom_cons]
    refine (ih _).trans (evalFrom_mono ?_ w)
    intro r hr
    obtain ⟨p, hp, hpr⟩ := mem_stepSet.mp hr
    exact mem_stepSet.mpr ⟨p, hp, h.2 p a hpr⟩

/-- A finite run of `A` on word `w` starting at `q₀`: a sequence `r : Fin (w.length + 1) → Q`
with `r 0 = q₀` and `r (i + 1) ∈ Δ(r i, w[i])`. -/
def IsRunFinFrom (A : PointedNA Q α) (q₀ : Q) (w : List α)
    (r : Fin (w.length + 1) → Q) : Prop :=
  r 0 = q₀ ∧ ∀ i : Fin w.length, r i.succ ∈ A.step (r i.castSucc) w[i]

/-- Characterization of `PointedNA.IsRunFinFrom`. -/
theorem isRunFinFrom_iff {A : PointedNA Q α} {q₀ : Q} {w : List α}
    {r : Fin (w.length + 1) → Q} :
    A.IsRunFinFrom q₀ w r ↔
      r 0 = q₀ ∧ ∀ i : Fin w.length, r i.succ ∈ A.step (r i.castSucc) w[i] :=
  Iff.rfl

/-- A finite run of `A` on word `w` starting at `A.start`. -/
def IsRunFin (A : PointedNA Q α) (w : List α) (r : Fin (w.length + 1) → Q) : Prop :=
  A.IsRunFinFrom A.start w r

/-- Characterization of `PointedNA.IsRunFin`. -/
theorem isRunFin_iff {A : PointedNA Q α} {w : List α} {r : Fin (w.length + 1) → Q} :
    A.IsRunFin w r ↔ A.IsRunFinFrom A.start w r :=
  Iff.rfl

/-- Equivalence between `q ∈ evalFrom {q₀} w` and existence of a finite run from `q₀` to `q`. -/
theorem mem_evalFrom_singleton_iff_exists_runFinFrom {A : PointedNA Q α} {q₀ q : Q}
    {w : List α} :
    q ∈ A.evalFrom {q₀} w ↔
      ∃ r : Fin (w.length + 1) → Q, A.IsRunFinFrom q₀ w r ∧ r (Fin.last w.length) = q := by
  induction w generalizing q₀ with
  | nil =>
    constructor
    · intro hq
      have hEq : q = q₀ := by simpa [evalFrom_nil] using hq
      refine ⟨fun _ => q₀, ⟨rfl, fun i => Fin.elim0 i⟩, hEq.symm⟩
    · rintro ⟨r, ⟨hr0, _⟩, hlast⟩
      have h0 : Fin.last ([] : List α).length = (0 : Fin (([] : List α).length + 1)) :=
        Fin.ext rfl
      rw [h0, hr0] at hlast
      simpa [evalFrom_nil] using hlast.symm
  | cons a u ih =>
    constructor
    · intro hq
      rw [evalFrom_cons] at hq
      obtain ⟨p, hp, hpu⟩ := mem_evalFrom_iff_exists_mem.mp hq
      have hp' : p ∈ A.step q₀ a := by simpa [mem_stepSet] using hp
      obtain ⟨r, ⟨hr0, hrstep⟩, hrlast⟩ := ih.mp hpu
      refine ⟨Fin.cons q₀ r, ⟨rfl, ?_⟩, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [Fin.cons_zero, Fin.cons_succ, hr0] using hp'
        · intro j
          simpa [Fin.cons_succ] using hrstep j
      · have hlastEq : Fin.last (a :: u).length = (Fin.last u.length).succ := Fin.ext rfl
        rw [hlastEq, Fin.cons_succ]
        exact hrlast
    · rintro ⟨r, ⟨hr0, hrstep⟩, hrlast⟩
      have h1 : r 1 ∈ A.step q₀ a := by
        have := hrstep 0
        simpa [hr0] using this
      have htail : q ∈ A.evalFrom {r 1} u := by
        apply ih.mpr
        refine ⟨fun j => r j.succ, ⟨rfl, fun j => ?_⟩, ?_⟩
        · simpa using hrstep j.succ
        · dsimp only
          have hlastEq : Fin.last (a :: u).length = (Fin.last u.length).succ := Fin.ext rfl
          rw [← hlastEq]
          exact hrlast
      rw [evalFrom_cons]
      have hsub : {r 1} ⊆ A.stepSet {q₀} a := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact mem_stepSet.mpr ⟨q₀, Set.mem_singleton q₀, h1⟩
      exact evalFrom_mono hsub u htail

/-- In a finite type, finite `stepSet` lifts cleanly to `Finset`. -/
noncomputable def finStepSet [Fintype Q] (A : PointedNA Q α) (X : Finset Q) (a : α) : Finset Q :=
  by
    classical
    exact Finset.univ.filter fun q => ∃ p ∈ X, q ∈ A.step p a

/-- Membership characterization for `PointedNA.finStepSet`. -/
theorem mem_finStepSet [Fintype Q] {A : PointedNA Q α} {X : Finset Q} {a : α} {q : Q} :
    q ∈ A.finStepSet X a ↔ ∃ p ∈ X, q ∈ A.step p a := by
  classical
  simp [finStepSet]

/-- Coercion of `finStepSet` to `Set Q` equals `stepSet`. -/
theorem coe_finStepSet [Fintype Q] (A : PointedNA Q α) (X : Finset Q) (a : α) :
    (A.finStepSet X a : Set Q) = A.stepSet (X : Set Q) a := by
  ext q
  simp [mem_finStepSet, mem_stepSet]

/-- Monotonicity of `finStepSet`. -/
theorem finStepSet_mono [Fintype Q] {A : PointedNA Q α} {X Y : Finset Q} (h : X ⊆ Y) (a : α) :
    A.finStepSet X a ⊆ A.finStepSet Y a := by
  intro q hq
  rcases mem_finStepSet.mp hq with ⟨p, hp, hstep⟩
  exact mem_finStepSet.mpr ⟨p, h hp, hstep⟩

/-- A partial transition-respecting strategy `σ : α* → Option Q` for `A`. It starts at `A.start`
and every defined transition `σ (u ++ [a]) = some q'` follows `Δ(σ u, a)`. -/
def IsRunStrategy (A : PointedNA Q α) (σ : List α → Option Q) : Prop :=
  σ [] = some A.start ∧
    ∀ u a q', σ (u ++ [a]) = some q' → ∃ q, σ u = some q ∧ q' ∈ A.step q a

/-- Characterization of `PointedNA.IsRunStrategy`. -/
theorem isRunStrategy_iff {A : PointedNA Q α} {σ : List α → Option Q} :
    A.IsRunStrategy σ ↔
      σ [] = some A.start ∧
        ∀ u a q', σ (u ++ [a]) = some q' → ∃ q, σ u = some q ∧ q' ∈ A.step q a :=
  Iff.rfl

/-- Every state reached by a `RunStrategy` lies in `evalFrom {start} u`. -/
theorem IsRunStrategy.mem_evalFrom {A : PointedNA Q α} {σ : List α → Option Q}
    (hσ : A.IsRunStrategy σ) (u : List α) {q : Q} (hq : σ u = some q) :
    q ∈ A.evalFrom {A.start} u := by
  induction u using List.reverseRecOn generalizing q with
  | nil =>
    rw [hσ.1] at hq
    cases hq
    exact Set.mem_singleton A.start
  | append_singleton u a ih =>
    obtain ⟨p, hp, hstep⟩ := hσ.2 u a q hq
    rw [evalFrom_append]
    exact mem_stepSet.mpr ⟨p, ih hp, hstep⟩

/-- An infinite run of `A` on infinite word `w` starting at `q₀`. -/
def IsRunInfFrom (A : PointedNA Q α) (q₀ : Q) (w : ωSequence α) (ρ : ωSequence Q) : Prop :=
  ρ 0 = q₀ ∧ ∀ i, ρ (i + 1) ∈ A.step (ρ i) (w i)

/-- Characterization of `PointedNA.IsRunInfFrom`. -/
theorem isRunInfFrom_iff {A : PointedNA Q α} {q₀ : Q} {w : ωSequence α} {ρ : ωSequence Q} :
    A.IsRunInfFrom q₀ w ρ ↔ ρ 0 = q₀ ∧ ∀ i, ρ (i + 1) ∈ A.step (ρ i) (w i) :=
  Iff.rfl

/-- An infinite run of `A` on infinite word `w` starting at `A.start`. -/
def IsRunInf (A : PointedNA Q α) (w : ωSequence α) (ρ : ωSequence Q) : Prop :=
  A.IsRunInfFrom A.start w ρ

/-- Characterization of `PointedNA.IsRunInf`. -/
theorem isRunInf_iff {A : PointedNA Q α} {w : ωSequence α} {ρ : ωSequence Q} :
    A.IsRunInf w ρ ↔ ρ 0 = A.start ∧ ∀ i, ρ (i + 1) ∈ A.step (ρ i) (w i) :=
  Iff.rfl

/-- `IsRunInf` agrees with Cslib's `Cslib.Automata.NA.Run` on `A.toCslibNA`. -/
theorem isRunInf_iff_cslibRun {A : PointedNA Q α} {w : ωSequence α} {ρ : ωSequence Q} :
    A.IsRunInf w ρ ↔ A.toCslibNA.Run w ρ := by
  constructor
  · rintro ⟨h0, htr⟩
    exact ⟨by simpa [toCslibNA] using h0, htr⟩
  · rintro ⟨h0, htr⟩
    exact ⟨by simpa [toCslibNA] using h0, htr⟩

/-- Every prefix of an infinite run lies in `evalFrom`. -/
theorem isRunInf_mem_evalFrom {A : PointedNA Q α} {w : ωSequence α} {ρ : ωSequence Q}
    (hρ : A.IsRunInf w ρ) (n : ℕ) :
    ρ n ∈ A.evalFrom {A.start} (w.take n) := by
  induction n with
  | zero =>
    simpa [ωSequence.take, evalFrom_nil] using hρ.1
  | succ n ih =>
    rw [omegaSeq_take_succ, evalFrom_append]
    exact mem_stepSet.mpr ⟨ρ n, ih, hρ.2 n⟩

end PointedNA

/-! ### Finite-Word Nondeterministic Automata (NFAs) -/

/-- A nondeterministic finite-word automaton `(Q, α, q₀, Δ, F)` (`arXiv:1811.00483`, Section 2.1).
-/
@[ext]
structure FinAutomaton (Q : Type u) (α : Type v) extends PointedNA Q α where
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- Conversion to Mathlib's `NFA α Q`. -/
def toMathlibNFA (A : FinAutomaton Q α) : _root_.NFA α Q :=
  A.toPointedNA.toMathlibNFA A.accept

/-- Conversion to Cslib's `Cslib.Automata.NA.FinAcc Q α`. -/
def toCslibFinAcc (A : FinAutomaton Q α) : Cslib.Automata.NA.FinAcc Q α where
  toNA := A.toPointedNA.toCslibNA
  accept := A.accept

/-- Language recognized by `A` from a given starting state `q` (`L(q)` in Section 3.3). -/
def languageFrom (A : FinAutomaton Q α) (q : Q) : Language α :=
  {w | ∃ f ∈ A.accept, f ∈ A.evalFrom {q} w}

/-- Membership characterization for `FinAutomaton.languageFrom`. -/
theorem mem_languageFrom_iff {A : FinAutomaton Q α} {q : Q} {w : List α} :
    w ∈ A.languageFrom q ↔ ∃ f ∈ A.accept, f ∈ A.evalFrom {q} w :=
  Iff.rfl

/-- Language recognized by `A` (`L(A)`), matching `Mathlib.Computability.NFA.accepts`. -/
def language (A : FinAutomaton Q α) : Language α :=
  A.languageFrom A.start

/-- Membership characterization for `FinAutomaton.language`. -/
theorem mem_language_iff {A : FinAutomaton Q α} {w : List α} :
    w ∈ A.language ↔ ∃ f ∈ A.accept, f ∈ A.evalFrom {A.start} w :=
  Iff.rfl

/-- `A.languageFrom A.start = A.language`. -/
@[simp]
theorem languageFrom_start (A : FinAutomaton Q α) : A.languageFrom A.start = A.language := by
  rfl

/-- `FinAutomaton.language` equals Mathlib's `NFA.accepts`. -/
theorem language_eq_mathlibNFA (A : FinAutomaton Q α) :
    A.language = A.toMathlibNFA.accepts := by
  ext w
  simp only [language, languageFrom, _root_.NFA.mem_accepts, toMathlibNFA,
    PointedNA.toMathlibNFA_evalFrom]
  rfl

/-- `FinAutomaton.language` equals Cslib's `Acceptor.language` on `toCslibFinAcc`. -/
theorem language_eq_cslibFinAcc (A : FinAutomaton Q α) :
    A.language = Cslib.Automata.Acceptor.language A.toCslibFinAcc := by
  ext w
  have hmTr : ∀ (q₀ q : Q) (u : List α),
      q ∈ A.evalFrom {q₀} u ↔ A.toPointedNA.toCslibNA.MTr q₀ u q := by
    intro q₀ q u
    induction u generalizing q₀ with
    | nil =>
      constructor
      · intro h
        have heq : q = q₀ := by simpa [PointedNA.evalFrom_nil] using h
        rw [heq]
        exact Cslib.LTS.MTr.refl
      · intro h
        cases h
        exact Set.mem_singleton _
    | cons a u ih =>
      constructor
      · intro h
        obtain ⟨r, ⟨hr0, hrstep⟩, hrlast⟩ :=
          PointedNA.mem_evalFrom_singleton_iff_exists_runFinFrom.mp h
        have h1 : r 1 ∈ A.step q₀ a := by simpa [hr0] using hrstep 0
        have htail : q ∈ A.evalFrom {r 1} u := by
          apply PointedNA.mem_evalFrom_singleton_iff_exists_runFinFrom.mpr
          refine ⟨fun j => r j.succ, ⟨rfl, fun j => by simpa using hrstep j.succ⟩, ?_⟩
          dsimp only
          have hlastEq : Fin.last (a :: u).length = (Fin.last u.length).succ := Fin.ext rfl
          rw [← hlastEq]
          exact hrlast
        exact Cslib.LTS.MTr.stepL h1 ((ih (r 1)).mp htail)
      · intro h
        cases h with
        | stepL htr hm =>
          have htail : q ∈ A.evalFrom _ u := (ih _).mpr hm
          rw [PointedNA.evalFrom_cons]
          exact PointedNA.evalFrom_mono (fun x hx => by
            rw [Set.mem_singleton_iff.mp hx]
            exact PointedNA.mem_stepSet.mpr ⟨q₀, Set.mem_singleton q₀, htr⟩) u htail
  simp only [language, languageFrom, Cslib.Automata.Acceptor.mem_language, toCslibFinAcc]
  change (∃ f ∈ A.accept, f ∈ A.evalFrom {A.start} w) ↔
    ∃ s ∈ A.toPointedNA.toCslibNA.start, ∃ f ∈ A.accept, A.toPointedNA.toCslibNA.MTr s w f
  constructor
  · rintro ⟨f, hf, hmem⟩
    exact ⟨A.start, rfl, f, hf, (hmTr A.start f w).mp hmem⟩
  · rintro ⟨s, hs, f, hf, hm⟩
    have hsEq : s = A.start := hs
    rw [hsEq] at hm
    exact ⟨f, hf, (hmTr A.start f w).mpr hm⟩

/-- Language of an optional state: empty language for `none` (dead run) and `A.languageFrom q`
for `some q`. -/
def languageOpt (A : FinAutomaton Q α) : Option Q → Language α
  | none => (∅ : Set (List α))
  | some q => A.languageFrom q

@[simp]
theorem languageOpt_none (A : FinAutomaton Q α) : A.languageOpt none = (∅ : Set (List α)) := by
  rfl

@[simp]
theorem languageOpt_some (A : FinAutomaton Q α) (q : Q) :
    A.languageOpt (some q) = A.languageFrom q := by
  rfl

/-- Left quotient `u⁻¹ L = {v | u ++ v ∈ L}` (`arXiv:1811.00483`, Section 2). -/
def leftQuotient (u : List α) (L : Language α) : Language α :=
  {v | u ++ v ∈ L}

@[simp]
theorem mem_leftQuotient_iff {u v : List α} {L : Language α} :
    v ∈ leftQuotient u L ↔ u ++ v ∈ L :=
  Iff.rfl

/-- An NFA is universal when it accepts all finite words (`L(A) = α*`). -/
def IsUniversal (A : FinAutomaton Q α) : Prop :=
  A.language = Set.univ

/-- Characterization of `FinAutomaton.IsUniversal`. -/
theorem isUniversal_iff {A : FinAutomaton Q α} : A.IsUniversal ↔ A.language = Set.univ :=
  Iff.rfl

/-- An NFA is a safety automaton when all states are accepting (`F = Q`). -/
def IsSafety (A : FinAutomaton Q α) : Prop :=
  A.accept = Set.univ

/-- Characterization of `FinAutomaton.IsSafety`. -/
theorem isSafety_iff {A : FinAutomaton Q α} : A.IsSafety ↔ A.accept = Set.univ :=
  Iff.rfl

/-- An NFA `A` is determinisable by pruning (DBP) if removing transitions yields an equivalent
deterministic automaton (`arXiv:1811.00483`, Section 2.1). -/
def IsDBP (A : FinAutomaton Q α) : Prop :=
  ∃ D : FinAutomaton Q α,
    D.accept = A.accept ∧
    D.toPointedNA.IsPruning A.toPointedNA ∧
    D.toPointedNA.IsDeterministic ∧
    D.language = A.language

/-- Characterization of `FinAutomaton.IsDBP`. -/
theorem isDBP_iff {A : FinAutomaton Q α} :
    A.IsDBP ↔ ∃ D : FinAutomaton Q α,
      D.accept = A.accept ∧
      D.toPointedNA.IsPruning A.toPointedNA ∧
      D.toPointedNA.IsDeterministic ∧
      D.language = A.language :=
  Iff.rfl

/-- A Good-For-Games (GFG) strategy for a finite-word NFA `A` (`arXiv:1811.00483`, Section 2.1):
a run-building strategy whose reached state on every `u ∈ L(A)` is accepting. -/
def IsGFGStrategy (A : FinAutomaton Q α) (σ : List α → Option Q) : Prop :=
  A.toPointedNA.IsRunStrategy σ ∧ ∀ u ∈ A.language, ∃ q ∈ A.accept, σ u = some q

/-- Characterization of `FinAutomaton.IsGFGStrategy`. -/
theorem isGFGStrategy_iff {A : FinAutomaton Q α} {σ : List α → Option Q} :
    A.IsGFGStrategy σ ↔
      A.toPointedNA.IsRunStrategy σ ∧ ∀ u ∈ A.language, ∃ q ∈ A.accept, σ u = some q :=
  Iff.rfl

/-- An NFA `A` is Good-For-Games (GFG) if it admits a GFG strategy. -/
def IsGFG (A : FinAutomaton Q α) : Prop :=
  ∃ σ, A.IsGFGStrategy σ

/-- Characterization of `FinAutomaton.IsGFG`. -/
theorem isGFG_iff {A : FinAutomaton Q α} : A.IsGFG ↔ ∃ σ, A.IsGFGStrategy σ :=
  Iff.rfl

/-- A total GFG strategy `σ : α* → Q` (for complete NFAs). -/
def IsTotalGFGStrategy (A : FinAutomaton Q α) (σ : List α → Q) : Prop :=
  σ [] = A.start ∧
    (∀ u a, σ (u ++ [a]) ∈ A.step (σ u) a) ∧
    (∀ u ∈ A.language, σ u ∈ A.accept)

/-- Characterization of `FinAutomaton.IsTotalGFGStrategy`. -/
theorem isTotalGFGStrategy_iff {A : FinAutomaton Q α} {σ : List α → Q} :
    A.IsTotalGFGStrategy σ ↔
      σ [] = A.start ∧
        (∀ u a, σ (u ++ [a]) ∈ A.step (σ u) a) ∧
        (∀ u ∈ A.language, σ u ∈ A.accept) :=
  Iff.rfl

/-- For a complete NFA, existence of a partial GFG strategy is equivalent to existence of a total
GFG strategy `σ : α* → Q`. -/
theorem isGFG_iff_exists_totalGFGStrategy {A : FinAutomaton Q α}
    (hcomp : A.toPointedNA.IsComplete) :
    A.IsGFG ↔ ∃ σ : List α → Q, A.IsTotalGFGStrategy σ := by
  classical
  constructor
  · rintro ⟨σ, ⟨h0, hstep⟩, hacc⟩
    let stepChoice (p : Q) (a : α) : Q := (hcomp p a).choose
    have hstepChoice (p : Q) (a : α) : stepChoice p a ∈ A.step p a := (hcomp p a).choose_spec
    let foldStep (p : List α × Q) (a : α) : List α × Q :=
      let u' := p.1 ++ [a]
      (u', match σ u' with
        | some q => q
        | none => stepChoice p.2 a)
    let τPair (u : List α) : List α × Q := u.foldl foldStep ([], A.start)
    have hτPair_fst : ∀ u, (τPair u).1 = u := by
      intro u
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u a ih =>
        simp only [τPair, List.foldl_append, List.foldl_cons, List.foldl_nil, foldStep]
        exact congrArg (· ++ [a]) ih
    let τ (u : List α) : Q := (τPair u).2
    have hτ_append : ∀ u a, τ (u ++ [a]) =
        match σ (u ++ [a]) with
        | some q => q
        | none => stepChoice (τ u) a := by
      intro u a
      simp only [τ, τPair, List.foldl_append, List.foldl_cons, List.foldl_nil, foldStep]
      change (match σ ((τPair u).1 ++ [a]) with | some q => q | none => stepChoice (τ u) a) = _
      rw [hτPair_fst u]
    have hτ_some : ∀ u q, σ u = some q → τ u = q := by
      intro u q hq
      induction u using List.reverseRecOn with
      | nil =>
        rw [h0] at hq
        cases hq
        rfl
      | append_singleton u a _ =>
        rw [hτ_append u a, hq]
    refine ⟨τ, rfl, ?_, ?_⟩
    · intro u a
      rw [hτ_append u a]
      cases hq : σ (u ++ [a]) with
      | none => exact hstepChoice _ a
      | some q' =>
        obtain ⟨q, hqu, hqq'⟩ := hstep u a q' hq
        rw [hτ_some u q hqu]
        exact hqq'
    · intro u hu
      obtain ⟨q, hqF, hqu⟩ := hacc u hu
      rw [hτ_some u q hqu]
      exact hqF
  · rintro ⟨σ, h0, hstep, hacc⟩
    refine ⟨fun u => some (σ u), ⟨by simp [h0], fun u a q' hq' => ?_⟩,
      fun u hu => ⟨σ u, hacc u hu, rfl⟩⟩
    cases hq'
    exact ⟨σ u, rfl, hstep u a⟩

/-- Every DBP NFA is GFG (`arXiv:1811.00483`, Section 2.1). -/
theorem IsDBP.isGFG {A : FinAutomaton Q α} (h : A.IsDBP) : A.IsGFG := by
  classical
  obtain ⟨D, hF, ⟨hstart, hsub⟩, hdet, hlang⟩ := h
  let σ : List α → Option Q := fun u =>
    if hex : (D.evalFrom {D.start} u).Nonempty then some hex.choose else none
  have hsubsing : ∀ u, (D.evalFrom {D.start} u).Subsingleton := by
    intro u
    induction u using List.reverseRecOn with
    | nil => exact Set.subsingleton_singleton
    | append_singleton u a ih =>
      rw [PointedNA.evalFrom_append]
      intro x hx y hy
      obtain ⟨px, hpx, hxstep⟩ := PointedNA.mem_stepSet.mp hx
      obtain ⟨py, hpy, hystep⟩ := PointedNA.mem_stepSet.mp hy
      have hpeq : px = py := ih hpx hpy
      rw [hpeq] at hxstep
      exact hdet py a hxstep hystep
  have hσ_eq : ∀ u q, σ u = some q ↔ q ∈ D.evalFrom {D.start} u := by
    intro u q
    simp only [σ]
    split_ifs with hex
    · simp only [Option.some.injEq]
      exact ⟨fun hEq => hEq ▸ hex.choose_spec, fun hq => hsubsing u hex.choose_spec hq⟩
    · simp only [false_iff]
      intro hq
      exact hex ⟨q, hq⟩
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · rw [hσ_eq, PointedNA.evalFrom_nil, hstart]
    exact Set.mem_singleton _
  · intro u a q' hq'
    have hmem := (hσ_eq (u ++ [a]) q').mp hq'
    rw [PointedNA.evalFrom_append] at hmem
    obtain ⟨p, hp, hstep⟩ := PointedNA.mem_stepSet.mp hmem
    exact ⟨p, (hσ_eq u p).mpr hp, hsub p a hstep⟩
  · intro u hu
    rw [← hlang] at hu
    obtain ⟨f, hf, hmem⟩ := hu
    exact ⟨f, hF ▸ hf, (hσ_eq u f).mpr hmem⟩

end FinAutomaton

/-! ### $\omega$-Acceptance Conditions and $\omega$-Automata -/

/-- An acceptance condition on infinite state sequences (`arXiv:1811.00483`, Section 2.1). -/
abbrev OmegaCond (Q : Type u) := ωSequence Q → Prop

/-- Büchi acceptance: infinitely many states in `F`. -/
def buchiCond {Q : Type u} (F : Set Q) : OmegaCond Q :=
  fun ρ => ∃ᶠ i in atTop, ρ i ∈ F

/-- Characterization of `buchiCond`. -/
theorem buchiCond_iff {Q : Type u} {F : Set Q} {ρ : ωSequence Q} :
    buchiCond F ρ ↔ ∃ᶠ i in atTop, ρ i ∈ F :=
  Iff.rfl

/-- CoBüchi acceptance: finitely many states outside `F`, equivalently eventually in `F`. -/
def coBuchiCond {Q : Type u} (F : Set Q) : OmegaCond Q :=
  fun ρ => ∀ᶠ i in atTop, ρ i ∈ F

/-- Characterization of `coBuchiCond`. -/
theorem coBuchiCond_iff {Q : Type u} {F : Set Q} {ρ : ωSequence Q} :
    coBuchiCond F ρ ↔ ∀ᶠ i in atTop, ρ i ∈ F :=
  Iff.rfl

/-- Safety acceptance on infinite words: every infinite run is accepting (`rem:omega`). -/
def safetyCond {Q : Type u} : OmegaCond Q :=
  fun _ => True

@[simp]
theorem safetyCond_iff {Q : Type u} {ρ : ωSequence Q} : safetyCond ρ ↔ True :=
  Iff.rfl

/-- Parity acceptance: the highest rank appearing infinitely often is even. -/
def parityCond {Q : Type u} (rk : Q → ℕ) : OmegaCond Q :=
  fun ρ => ∃ r : ℕ, Even r ∧ (∃ᶠ i in atTop, rk (ρ i) = r) ∧ (∀ᶠ i in atTop, rk (ρ i) ≤ r)

/-- Characterization of `parityCond`. -/
theorem parityCond_iff {Q : Type u} {rk : Q → ℕ} {ρ : ωSequence Q} :
    parityCond rk ρ ↔
      ∃ r : ℕ, Even r ∧ (∃ᶠ i in atTop, rk (ρ i) = r) ∧ (∀ᶠ i in atTop, rk (ρ i) ≤ r) :=
  Iff.rfl

/-- Rabin acceptance for pairs `(Gᵢ, Bᵢ)`: some pair visits `Gᵢ` infinitely often and `Bᵢ`
finitely often. -/
def rabinCond {Q : Type u} (pairs : List (Set Q × Set Q)) : OmegaCond Q :=
  fun ρ => ∃ p ∈ pairs, (∃ᶠ i in atTop, ρ i ∈ p.1) ∧ (∀ᶠ i in atTop, ρ i ∉ p.2)

/-- Characterization of `rabinCond`. -/
theorem rabinCond_iff {Q : Type u} {pairs : List (Set Q × Set Q)} {ρ : ωSequence Q} :
    rabinCond pairs ρ ↔
      ∃ p ∈ pairs, (∃ᶠ i in atTop, ρ i ∈ p.1) ∧ (∀ᶠ i in atTop, ρ i ∉ p.2) :=
  Iff.rfl

/-- Streett acceptance for pairs `(Eᵢ, Fᵢ)` (dual of Rabin): for every pair, visiting `Fᵢ`
infinitely often implies visiting `Eᵢ` infinitely often. -/
def streettCond {Q : Type u} (pairs : List (Set Q × Set Q)) : OmegaCond Q :=
  fun ρ => ∀ p ∈ pairs, (∃ᶠ i in atTop, ρ i ∈ p.2) → (∃ᶠ i in atTop, ρ i ∈ p.1)

/-- Characterization of `streettCond`. -/
theorem streettCond_iff {Q : Type u} {pairs : List (Set Q × Set Q)} {ρ : ωSequence Q} :
    streettCond pairs ρ ↔
      ∀ p ∈ pairs, (∃ᶠ i in atTop, ρ i ∈ p.2) → (∃ᶠ i in atTop, ρ i ∈ p.1) :=
  Iff.rfl

/-- Muller acceptance for family `ℱ`: the set of states occurring infinitely often belongs to `ℱ`.
-/
def mullerCond {Q : Type u} (ℱ : Set (Set Q)) : OmegaCond Q :=
  fun ρ => ρ.infOcc ∈ ℱ

/-- Characterization of `mullerCond`. -/
theorem mullerCond_iff {Q : Type u} {ℱ : Set (Set Q)} {ρ : ωSequence Q} :
    mullerCond ℱ ρ ↔ ρ.infOcc ∈ ℱ :=
  Iff.rfl

/-- Streett acceptance on swapped pairs `(Bᵢ, Gᵢ)` is the exact logical negation of Rabin
acceptance on `(Gᵢ, Bᵢ)`. -/
theorem streettCond_map_swap_iff_not_rabinCond {Q : Type u} (pairs : List (Set Q × Set Q))
    (ρ : ωSequence Q) :
    streettCond (pairs.map Prod.swap) ρ ↔ ¬ rabinCond pairs ρ := by
  simp only [streettCond, rabinCond, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Prod.snd_swap, Prod.fst_swap, not_exists, not_and,
    Filter.not_eventually, not_not]

namespace PointedNA

variable {Q : Type u} {α : Type v}

/-- Conversion to Cslib's `Cslib.Automata.NA.Buchi Q α`. -/
def toCslibBuchi (A : PointedNA Q α) (F : Set Q) : Cslib.Automata.NA.Buchi Q α where
  toNA := A.toCslibNA
  accept := F

/-- Conversion to Cslib's `Cslib.Automata.NA.Muller Q α`. -/
def toCslibMuller (A : PointedNA Q α) (ℱ : Set (Set Q)) : Cslib.Automata.NA.Muller Q α where
  toNA := A.toCslibNA
  accept := ℱ

/-- The $\omega$-language recognized by `A` under acceptance condition `Acc`. -/
def omegaLanguage (A : PointedNA Q α) (Acc : OmegaCond Q) : Cslib.ωLanguage α :=
  {w | ∃ ρ, A.IsRunInf w ρ ∧ Acc ρ}

/-- Membership characterization for `PointedNA.omegaLanguage`. -/
theorem mem_omegaLanguage_iff {A : PointedNA Q α} {Acc : OmegaCond Q} {w : ωSequence α} :
    w ∈ A.omegaLanguage Acc ↔ ∃ ρ, A.IsRunInf w ρ ∧ Acc ρ :=
  Iff.rfl

/-- `omegaLanguage` with `buchiCond` matches Cslib's `ωAcceptor.language` on `toCslibBuchi`. -/
theorem omegaLanguage_buchi_eq_cslib (A : PointedNA Q α) (F : Set Q) :
    A.omegaLanguage (buchiCond F) = Cslib.Automata.ωAcceptor.language (A.toCslibBuchi F) := by
  ext w
  change (∃ ρ, A.IsRunInf w ρ ∧ buchiCond F ρ) ↔
    ∃ ρ, A.toCslibNA.Run w ρ ∧ ∃ᶠ k in atTop, ρ k ∈ F
  exact exists_congr fun ρ => and_congr_left fun _ => isRunInf_iff_cslibRun

/-- `omegaLanguage` with `mullerCond` matches Cslib's `ωAcceptor.language` on `toCslibMuller`. -/
theorem omegaLanguage_muller_eq_cslib (A : PointedNA Q α) (ℱ : Set (Set Q)) :
    A.omegaLanguage (mullerCond ℱ) = Cslib.Automata.ωAcceptor.language (A.toCslibMuller ℱ) := by
  ext w
  change (∃ ρ, A.IsRunInf w ρ ∧ mullerCond ℱ ρ) ↔
    ∃ ρ, A.toCslibNA.Run w ρ ∧ ρ.infOcc ∈ ℱ
  exact exists_congr fun ρ => and_congr_left fun _ => isRunInf_iff_cslibRun

/-- An $\omega$-automaton `(A, Acc)` is determinisable by pruning (DBP) if removing transitions
yields an equivalent deterministic $\omega$-automaton. -/
def IsDBPOmega (A : PointedNA Q α) (Acc : OmegaCond Q) : Prop :=
  ∃ D : PointedNA Q α, D.IsPruning A ∧ D.IsDeterministic ∧ D.omegaLanguage Acc = A.omegaLanguage Acc

/-- Characterization of `PointedNA.IsDBPOmega`. -/
theorem isDBPOmega_iff {A : PointedNA Q α} {Acc : OmegaCond Q} :
    A.IsDBPOmega Acc ↔
      ∃ D : PointedNA Q α, D.IsPruning A ∧ D.IsDeterministic ∧
        D.omegaLanguage Acc = A.omegaLanguage Acc :=
  Iff.rfl

/-- A GFG strategy for an $\omega$-automaton `(A, Acc)` (`arXiv:1811.00483`, Section 2.1). -/
def IsGFGOmegaStrategy (A : PointedNA Q α) (Acc : OmegaCond Q)
    (σ : List α → Option Q) : Prop :=
  A.IsRunStrategy σ ∧
    ∀ w ∈ A.omegaLanguage Acc, ∃ ρ : ωSequence Q, (∀ n, σ (w.take n) = some (ρ n)) ∧ Acc ρ

/-- Characterization of `PointedNA.IsGFGOmegaStrategy`. -/
theorem isGFGOmegaStrategy_iff {A : PointedNA Q α} {Acc : OmegaCond Q}
    {σ : List α → Option Q} :
    A.IsGFGOmegaStrategy Acc σ ↔
      A.IsRunStrategy σ ∧
        ∀ w ∈ A.omegaLanguage Acc,
          ∃ ρ : ωSequence Q, (∀ n, σ (w.take n) = some (ρ n)) ∧ Acc ρ :=
  Iff.rfl

/-- An $\omega$-automaton `(A, Acc)` is Good-For-Games (GFG) if it has a GFG strategy. -/
def IsGFGOmega (A : PointedNA Q α) (Acc : OmegaCond Q) : Prop :=
  ∃ σ, A.IsGFGOmegaStrategy Acc σ

/-- Characterization of `PointedNA.IsGFGOmega`. -/
theorem isGFGOmega_iff {A : PointedNA Q α} {Acc : OmegaCond Q} :
    A.IsGFGOmega Acc ↔ ∃ σ, A.IsGFGOmegaStrategy Acc σ :=
  Iff.rfl

/-- The run produced by a `RunStrategy` along an infinite word is a valid infinite run. -/
theorem IsRunStrategy.isRunInf_of_eq {A : PointedNA Q α} {σ : List α → Option Q}
    (hσ : A.IsRunStrategy σ) {w : ωSequence α} {ρ : ωSequence Q}
    (hρ : ∀ n, σ (w.take n) = some (ρ n)) : A.IsRunInf w ρ := by
  refine ⟨?_, ?_⟩
  · have h0 := hρ 0
    rw [ωSequence.take, hσ.1] at h0
    exact Option.some.inj h0.symm
  · intro i
    have hi1 := hρ (i + 1)
    rw [omegaSeq_take_succ] at hi1
    obtain ⟨q, hq, hstep⟩ := hσ.2 (w.take i) (w i) (ρ (i + 1)) hi1
    have hi := hρ i
    rw [hi] at hq
    cases hq
    exact hstep

/-- Every DBP $\omega$-automaton is GFG (`arXiv:1811.00483`, Section 2.1). -/
theorem IsDBPOmega.isGFGOmega {A : PointedNA Q α} {Acc : OmegaCond Q}
    (h : A.IsDBPOmega Acc) : A.IsGFGOmega Acc := by
  classical
  obtain ⟨D, ⟨hstart, hsub⟩, hdet, hlang⟩ := h
  let σ : List α → Option Q := fun u =>
    if hex : (D.evalFrom {D.start} u).Nonempty then some hex.choose else none
  have hsubsing : ∀ u, (D.evalFrom {D.start} u).Subsingleton := by
    intro u
    induction u using List.reverseRecOn with
    | nil => exact Set.subsingleton_singleton
    | append_singleton u a ih =>
      rw [evalFrom_append]
      intro x hx y hy
      obtain ⟨px, hpx, hxstep⟩ := mem_stepSet.mp hx
      obtain ⟨py, hpy, hystep⟩ := mem_stepSet.mp hy
      have hpeq : px = py := ih hpx hpy
      rw [hpeq] at hxstep
      exact hdet py a hxstep hystep
  have hσ_eq : ∀ u q, σ u = some q ↔ q ∈ D.evalFrom {D.start} u := by
    intro u q
    simp only [σ]
    split_ifs with hex
    · simp only [Option.some.injEq]
      exact ⟨fun hEq => hEq ▸ hex.choose_spec, fun hq => hsubsing u hex.choose_spec hq⟩
    · simp only [false_iff]
      intro hq
      exact hex ⟨q, hq⟩
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · rw [hσ_eq, evalFrom_nil, hstart]
    exact Set.mem_singleton _
  · intro u a q' hq'
    have hmem := (hσ_eq (u ++ [a]) q').mp hq'
    rw [evalFrom_append] at hmem
    obtain ⟨p, hp, hstep⟩ := mem_stepSet.mp hmem
    exact ⟨p, (hσ_eq u p).mpr hp, hsub p a hstep⟩
  · intro w hw
    rw [← hlang] at hw
    obtain ⟨ρ, hρ, hAcc⟩ := hw
    refine ⟨ρ, fun n => (hσ_eq (w.take n) (ρ n)).mpr (isRunInf_mem_evalFrom hρ n), hAcc⟩

end PointedNA

/-! ### Width Games and Width (Sections 3.1 and 7.1) -/

/-- A `k`-width strategy for Player 0 in $\mathcal{G}_w(\mathcal{A}, k)$: tracks a finite set
`σ u ⊆ Q` of at most `k` states starting at `{A.start}` and obeying `σ(ua) ⊆ Δ(σ(u), a)`. -/
def PointedNA.WidthStrategy {Q : Type u} {α : Type v} (A : PointedNA Q α) (k : ℕ)
    (σ : List α → Finset Q) : Prop :=
  σ [] = {A.start} ∧
    (∀ u, (σ u).card ≤ k) ∧
    (∀ u a q, q ∈ σ (u ++ [a]) → ∃ p ∈ σ u, q ∈ A.step p a)

/-- Characterization of `PointedNA.WidthStrategy`. -/
theorem PointedNA.widthStrategy_iff {Q : Type u} {α : Type v} {A : PointedNA Q α} {k : ℕ}
    {σ : List α → Finset Q} :
    A.WidthStrategy k σ ↔
      σ [] = {A.start} ∧
        (∀ u, (σ u).card ≤ k) ∧
        (∀ u a q, q ∈ σ (u ++ [a]) → ∃ p ∈ σ u, q ∈ A.step p a) :=
  Iff.rfl

/-- Every state in `σ u` for a width strategy is reachable from `A.start` on `u`. -/
theorem PointedNA.WidthStrategy.subset_evalFrom {Q : Type u} {α : Type v}
    {A : PointedNA Q α} {k : ℕ} {σ : List α → Finset Q}
    (hσ : A.WidthStrategy k σ) (u : List α) :
    (σ u : Set Q) ⊆ A.evalFrom {A.start} u := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [hσ.1]
    simp [PointedNA.evalFrom_nil]
  | append_singleton u a ih =>
    intro q hq
    obtain ⟨p, hp, hstep⟩ := hσ.2.2 u a q hq
    rw [PointedNA.evalFrom_append]
    exact PointedNA.mem_stepSet.mpr ⟨p, ih hp, hstep⟩

/-- Width strategies are monotone in `k`. -/
theorem PointedNA.WidthStrategy.mono {Q : Type u} {α : Type v}
    {A : PointedNA Q α} {k₁ k₂ : ℕ} {σ : List α → Finset Q}
    (h : A.WidthStrategy k₁ σ) (hk : k₁ ≤ k₂) : A.WidthStrategy k₂ σ :=
  ⟨h.1, fun u => (h.2.1 u).trans hk, h.2.2⟩

namespace FinAutomaton

variable {Q : Type u} {α : Type v}

/-- `σ` is a winning strategy for Player 0 in $\mathcal{G}_w(\mathcal{A}, k)$
(`arXiv:1811.00483`, Section 3.1). -/
def IsWidthWinning (A : FinAutomaton Q α) (k : ℕ) (σ : List α → Finset Q) : Prop :=
  A.toPointedNA.WidthStrategy k σ ∧ ∀ u ∈ A.language, ∃ q ∈ σ u, q ∈ A.accept

/-- Characterization of `FinAutomaton.IsWidthWinning`. -/
theorem isWidthWinning_iff {A : FinAutomaton Q α} {k : ℕ} {σ : List α → Finset Q} :
    A.IsWidthWinning k σ ↔
      A.toPointedNA.WidthStrategy k σ ∧ ∀ u ∈ A.language, ∃ q ∈ σ u, q ∈ A.accept :=
  Iff.rfl

/-- Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$, i.e., `width(A) ≤ k`. -/
def WidthLe (A : FinAutomaton Q α) (k : ℕ) : Prop :=
  ∃ σ, A.IsWidthWinning k σ

/-- Characterization of `FinAutomaton.WidthLe`. -/
theorem widthLe_iff {A : FinAutomaton Q α} {k : ℕ} :
    A.WidthLe k ↔ ∃ σ, A.IsWidthWinning k σ :=
  Iff.rfl

/-- `WidthLe` is monotone in `k`. -/
theorem WidthLe.mono {A : FinAutomaton Q α} {k₁ k₂ : ℕ}
    (h : A.WidthLe k₁) (hk : k₁ ≤ k₂) : A.WidthLe k₂ :=
  let ⟨σ, hσ, hwin⟩ := h
  ⟨σ, hσ.mono hk, hwin⟩

/-- No NFA has width `0`, because `{A.start}` has size `1`. -/
theorem not_widthLe_zero (A : FinAutomaton Q α) : ¬ A.WidthLe 0 := by
  rintro ⟨σ, ⟨h0, hcard, _⟩, _⟩
  have h1 := hcard []
  rw [h0, Finset.card_singleton] at h1
  omega

/-- For any finite NFA, Player 0 always wins with `k = |Q|` pebbles (full powerset strategy). -/
theorem widthLe_card [Fintype Q] (A : FinAutomaton Q α) : A.WidthLe (Fintype.card Q) := by
  classical
  let σ : List α → Finset Q := fun u =>
    Finset.univ.filter fun q => q ∈ A.evalFrom {A.start} u
  refine ⟨σ, ⟨?_, fun u => Finset.card_le_univ (σ u), ?_⟩, ?_⟩
  · ext q
    simp [σ, PointedNA.evalFrom_nil]
  · intro u a q hq
    simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, PointedNA.evalFrom_append] at hq
    obtain ⟨p, hp, hstep⟩ := PointedNA.mem_stepSet.mp hq
    exact ⟨p, by simp [σ, hp], hstep⟩
  · intro u hu
    obtain ⟨f, hf, hmem⟩ := hu
    exact ⟨f, by simp [σ, hmem], hf⟩

/-- The width of a finite NFA (`arXiv:1811.00483`, Section 3.1 Definition): the least `k` such
that Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$. -/
noncomputable def width [Fintype Q] (A : FinAutomaton Q α) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card Q, A.widthLe_card⟩ : ∃ k, A.WidthLe k)

/-- `width(A) ≤ k` holds iff Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$. -/
theorem width_le_iff [Fintype Q] {A : FinAutomaton Q α} {k : ℕ} :
    A.width ≤ k ↔ A.WidthLe k := by
  classical
  unfold width
  constructor
  · intro h
    exact (Nat.find_spec (⟨Fintype.card Q, A.widthLe_card⟩ : ∃ m, A.WidthLe m)).mono h
  · intro h
    exact Nat.find_min' _ h

/-- Every finite NFA has `1 ≤ width(A)`. -/
theorem one_le_width [Fintype Q] (A : FinAutomaton Q α) : 1 ≤ A.width := by
  by_contra h
  have h0 : A.width = 0 := by omega
  exact A.not_widthLe_zero (width_le_iff.mp h0.le)

/-- Every finite NFA has `width(A) ≤ |Q|`. -/
theorem width_le_card [Fintype Q] (A : FinAutomaton Q α) : A.width ≤ Fintype.card Q :=
  width_le_iff.mpr A.widthLe_card

/-- `WidthLe A 1` is equivalent to `A.IsGFG` (for arbitrary NFAs, even infinite state sets). -/
theorem isGFG_iff_widthLe_one {A : FinAutomaton Q α} :
    A.IsGFG ↔ A.WidthLe 1 := by
  classical
  constructor
  · rintro ⟨σ, ⟨h0, hstep⟩, hacc⟩
    let τ : List α → Finset Q := fun u =>
      match σ u with
      | none => ∅
      | some q => {q}
    refine ⟨τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [τ, h0]
    · intro u
      cases hq : σ u <;> simp [τ, hq]
    · intro u a q' hq'
      cases h : σ (u ++ [a]) with
      | none => simp [τ, h] at hq'
      | some r =>
        simp only [τ, h, Finset.mem_singleton] at hq'
        subst hq'
        obtain ⟨p, hp, hpr⟩ := hstep u a q' h
        exact ⟨p, by simp [τ, hp], hpr⟩
    · intro u hu
      obtain ⟨q, hqF, hqu⟩ := hacc u hu
      exact ⟨q, by simp [τ, hqu], hqF⟩
  · rintro ⟨τ, ⟨h0, hcard, hstep⟩, hwin⟩
    let σ : List α → Option Q := fun u =>
      if hne : (τ u).Nonempty then some hne.choose else none
    have hσ_mem : ∀ u q, σ u = some q ↔ q ∈ τ u := by
      intro u q
      simp only [σ]
      split_ifs with hne
      · simp only [Option.some.injEq]
        refine ⟨fun hEq => hEq ▸ hne.choose_spec, fun hq => ?_⟩
        exact Finset.card_le_one.mp (hcard u) _ hne.choose_spec _ hq
      · simp only [false_iff]
        intro hq
        exact hne ⟨q, hq⟩
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · rw [hσ_mem, h0]
      exact Finset.mem_singleton_self _
    · intro u a q' hq'
      obtain ⟨p, hp, hpr⟩ := hstep u a q' ((hσ_mem (u ++ [a]) q').mp hq')
      exact ⟨p, (hσ_mem u p).mpr hp, hpr⟩
    · intro u hu
      obtain ⟨q, hqτ, hqF⟩ := hwin u hu
      exact ⟨q, hqF, (hσ_mem u q).mpr hqτ⟩

/-- **Fact (Section 3.1, `arXiv:1811.00483`)**: An NFA `A` is GFG if and only if `width(A) = 1`.
-/
theorem isGFG_iff_width_eq_one [Fintype Q] {A : FinAutomaton Q α} :
    A.IsGFG ↔ A.width = 1 := by
  rw [isGFG_iff_widthLe_one, ← width_le_iff]
  have hpos := A.one_le_width
  omega

end FinAutomaton

/-! ### Width of $\omega$-Automata (Section 7.1) -/

namespace PointedNA

variable {Q : Type u} {α : Type v}

/-- `σ` is a winning strategy for Player 0 in the $\omega$-automaton width game
$\mathcal{G}_w(\mathcal{A}, k)$ (`arXiv:1811.00483`, Section 7.1): whenever `w ∈ L(A)`,
the sequence of tracked subsets `σ (w.take n)` contains an accepting infinite run of `A` on `w`.
-/
def IsWidthInfWinning (A : PointedNA Q α) (Acc : OmegaCond Q) (k : ℕ)
    (σ : List α → Finset Q) : Prop :=
  A.WidthStrategy k σ ∧
    ∀ w ∈ A.omegaLanguage Acc,
      ∃ ρ : ωSequence Q, A.IsRunInf w ρ ∧ (∀ n, ρ n ∈ σ (w.take n)) ∧ Acc ρ

/-- Characterization of `PointedNA.IsWidthInfWinning`. -/
theorem isWidthInfWinning_iff {A : PointedNA Q α} {Acc : OmegaCond Q} {k : ℕ}
    {σ : List α → Finset Q} :
    A.IsWidthInfWinning Acc k σ ↔
      A.WidthStrategy k σ ∧
        ∀ w ∈ A.omegaLanguage Acc,
          ∃ ρ : ωSequence Q, A.IsRunInf w ρ ∧ (∀ n, ρ n ∈ σ (w.take n)) ∧ Acc ρ :=
  Iff.rfl

/-- Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$ for $\omega$-automaton `(A, Acc)`. -/
def WidthInfLe (A : PointedNA Q α) (Acc : OmegaCond Q) (k : ℕ) : Prop :=
  ∃ σ, A.IsWidthInfWinning Acc k σ

/-- Characterization of `PointedNA.WidthInfLe`. -/
theorem widthInfLe_iff {A : PointedNA Q α} {Acc : OmegaCond Q} {k : ℕ} :
    A.WidthInfLe Acc k ↔ ∃ σ, A.IsWidthInfWinning Acc k σ :=
  Iff.rfl

/-- `WidthInfLe` is monotone in `k`. -/
theorem WidthInfLe.mono {A : PointedNA Q α} {Acc : OmegaCond Q} {k₁ k₂ : ℕ}
    (h : A.WidthInfLe Acc k₁) (hk : k₁ ≤ k₂) : A.WidthInfLe Acc k₂ :=
  let ⟨σ, hσ, hwin⟩ := h
  ⟨σ, hσ.mono hk, hwin⟩

/-- No $\omega$-automaton has width `0`. -/
theorem not_widthInfLe_zero (A : PointedNA Q α) (Acc : OmegaCond Q) : ¬ A.WidthInfLe Acc 0 := by
  rintro ⟨σ, ⟨h0, hcard, _⟩, _⟩
  have h1 := hcard []
  rw [h0, Finset.card_singleton] at h1
  omega

/-- Every finite $\omega$-automaton has width at most `|Q|`. -/
theorem widthInfLe_card [Fintype Q] (A : PointedNA Q α) (Acc : OmegaCond Q) :
    A.WidthInfLe Acc (Fintype.card Q) := by
  classical
  let σ : List α → Finset Q := fun u =>
    Finset.univ.filter fun q => q ∈ A.evalFrom {A.start} u
  refine ⟨σ, ⟨?_, fun u => Finset.card_le_univ (σ u), ?_⟩, ?_⟩
  · ext q
    simp [σ, evalFrom_nil]
  · intro u a q hq
    simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, evalFrom_append] at hq
    obtain ⟨p, hp, hstep⟩ := mem_stepSet.mp hq
    exact ⟨p, by simp [σ, hp], hstep⟩
  · intro w ⟨ρ, hρ, hAcc⟩
    exact ⟨ρ, hρ, fun n => by simp [σ, isRunInf_mem_evalFrom hρ n], hAcc⟩

/-- The width of a finite $\omega$-automaton (`arXiv:1811.00483`, Section 7.1 Definition): the
least `k` such that Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$. -/
noncomputable def widthInf [Fintype Q] (A : PointedNA Q α) (Acc : OmegaCond Q) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card Q, A.widthInfLe_card Acc⟩ : ∃ k, A.WidthInfLe Acc k)

/-- `widthInf(A) ≤ k` holds iff Player 0 wins $\mathcal{G}_w(\mathcal{A}, k)$. -/
theorem widthInf_le_iff [Fintype Q] {A : PointedNA Q α} {Acc : OmegaCond Q} {k : ℕ} :
    A.widthInf Acc ≤ k ↔ A.WidthInfLe Acc k := by
  classical
  unfold widthInf
  constructor
  · intro h
    exact (Nat.find_spec (⟨Fintype.card Q, A.widthInfLe_card Acc⟩ :
      ∃ m, A.WidthInfLe Acc m)).mono h
  · intro h
    exact Nat.find_min' _ h

/-- Every finite $\omega$-automaton has `1 ≤ widthInf(A)`. -/
theorem one_le_widthInf [Fintype Q] (A : PointedNA Q α) (Acc : OmegaCond Q) :
    1 ≤ A.widthInf Acc := by
  by_contra h
  have h0 : A.widthInf Acc = 0 := by omega
  exact A.not_widthInfLe_zero Acc (widthInf_le_iff.mp h0.le)

/-- Every finite $\omega$-automaton has `widthInf(A) ≤ |Q|`. -/
theorem widthInf_le_card [Fintype Q] (A : PointedNA Q α) (Acc : OmegaCond Q) :
    A.widthInf Acc ≤ Fintype.card Q :=
  widthInf_le_iff.mpr (A.widthInfLe_card Acc)

/-- `WidthInfLe A Acc 1` is equivalent to `A.IsGFGOmega Acc`. -/
theorem isGFGOmega_iff_widthInfLe_one {A : PointedNA Q α} {Acc : OmegaCond Q} :
    A.IsGFGOmega Acc ↔ A.WidthInfLe Acc 1 := by
  classical
  constructor
  · rintro ⟨σ, hrun, hacc⟩
    let τ : List α → Finset Q := fun u =>
      match σ u with
      | none => ∅
      | some q => {q}
    refine ⟨τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [τ, hrun.1]
    · intro u
      cases hq : σ u <;> simp [τ, hq]
    · intro u a q' hq'
      cases h : σ (u ++ [a]) with
      | none => simp [τ, h] at hq'
      | some r =>
        simp only [τ, h, Finset.mem_singleton] at hq'
        subst hq'
        obtain ⟨p, hp, hpr⟩ := hrun.2 u a q' h
        exact ⟨p, by simp [τ, hp], hpr⟩
    · intro w hw
      obtain ⟨ρ, hρeq, hAcc⟩ := hacc w hw
      refine ⟨ρ, hrun.isRunInf_of_eq hρeq, fun n => ?_, hAcc⟩
      simp [τ, hρeq n]
  · rintro ⟨τ, ⟨h0, hcard, hstep⟩, hwin⟩
    let σ : List α → Option Q := fun u =>
      if hne : (τ u).Nonempty then some hne.choose else none
    have hσ_mem : ∀ u q, σ u = some q ↔ q ∈ τ u := by
      intro u q
      simp only [σ]
      split_ifs with hne
      · simp only [Option.some.injEq]
        refine ⟨fun hEq => hEq ▸ hne.choose_spec, fun hq => ?_⟩
        exact Finset.card_le_one.mp (hcard u) _ hne.choose_spec _ hq
      · simp only [false_iff]
        intro hq
        exact hne ⟨q, hq⟩
    refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
    · rw [hσ_mem, h0]
      exact Finset.mem_singleton_self _
    · intro u a q' hq'
      obtain ⟨p, hp, hpr⟩ := hstep u a q' ((hσ_mem (u ++ [a]) q').mp hq')
      exact ⟨p, (hσ_mem u p).mpr hp, hpr⟩
    · intro w hw
      obtain ⟨ρ, _, hρmem, hAcc⟩ := hwin w hw
      exact ⟨ρ, fun n => (hσ_mem (w.take n) (ρ n)).mpr (hρmem n), hAcc⟩

/-- **Section 7.1 (`arXiv:1811.00483`)**: An $\omega$-automaton `(A, Acc)` is GFG if and only if
its width is `1`. -/
theorem isGFGOmega_iff_widthInf_eq_one [Fintype Q] {A : PointedNA Q α} {Acc : OmegaCond Q} :
    A.IsGFGOmega Acc ↔ A.widthInf Acc = 1 := by
  rw [isGFGOmega_iff_widthInfLe_one, ← widthInf_le_iff]
  have hpos := A.one_le_widthInf Acc
  omega

end PointedNA

end Papers.arxiv_1811_00483
