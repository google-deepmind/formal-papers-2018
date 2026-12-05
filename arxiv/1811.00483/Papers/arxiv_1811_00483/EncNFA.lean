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

public import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Papers.arxiv_1811_00483.AutomataIso
public import Papers.arxiv_1811_00483.MultipebbleSim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Encoded Automata and Width / Simulation Decision Problems

This module defines concrete polynomial-time encodings for non-deterministic finite automata
(`EncNFA`) and parity automata (`EncParity`), together with all Section 6 decision problems from
Denis Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic Automata*
(`arXiv:1811.00483`).

State counts `numStates` and alphabet sizes `numAlpha` are encoded in unary (`encUnary`), matching
standard explicit automaton representations where an automaton of `n` states and `m` letters has
input size `Ω(n + m)`.

## Main definitions

* `EncNFA`, `encNFA`, `EncNFA.WellFormed`, `EncNFA.toFinAutomaton`, `EncNFA.toFinAutomatonAt`:
  encoded finite automata and their faithful conversion to `FinAutomaton`.
* `EncNFA.triv`: the 1-state trivial universal automaton encoded as an `EncNFA`.
* `EncParity`, `encParity`, `EncParity.WellFormed`, `EncParity.toParityCond`: encoded parity
  automata for Remark `rem:omega`.
* `WidthProblem`, `UnivSafetyWidthProblem`, `MultipebbleSimProblem`, `TrivUnivSafetySimProblem`,
  `WidthNoDupProblem`, `KSimNoDupProblem`, `SafetyOmegaWidthProblem`, `BuchiWidthProblem`,
  `CoBuchiWidthProblem`, `ParityWidthProblem`: formal complexity-theoretic decision problems.
* `bitsToFinset`, `finsetToBits`, `singletonBits`: bitvector representations of subsets of `Fin n`.

## Main results

* `computableInPolyTime_encNFA*`: polynomial-time accessors and constructors for `EncNFA` and
  `EncParity`.
* `EncNFA.wellFormedBool_eq_true_iff`, `computableInPolyTime_encNFAWellFormedBool`.
* `EncNFA.isSafetyBool_eq_true_iff`, `computableInPolyTime_encNFAIsSafetyBool`.
* `EncNFA.triv_det_and_universal`: `(EncNFA.triv m).toFinAutomaton` is deterministic and universal.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Encoded NFA Carrier -/

/-- A concrete finite automaton description with `numStates` states `0, ..., numStates - 1`,
`numAlpha` letters `0, ..., numAlpha - 1`, initial state `start`, transition triples `(p, a, q)`
in `trans`, and accepting state list `accept`. -/
@[ext]
structure EncNFA where
  /-- Number of states (encoded in unary). -/
  numStates : ℕ
  /-- Size of the input alphabet (encoded in unary). -/
  numAlpha : ℕ
  /-- Initial state index. -/
  start : ℕ
  /-- Transition triples `(source, letter, target)`. -/
  trans : List (ℕ × ℕ × ℕ)
  /-- List of accepting (or coBüchi-accepting / Büchi-accepting) state indices. -/
  accept : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Raw tuple type underlying `encNFA`. -/
abbrev EncNFATuple : Type :=
  (ℕ × ℕ) × (ℕ × (List (ℕ × ℕ × ℕ) × List ℕ))

/-- Encoding of `EncNFATuple` with `numStates` and `numAlpha` in unary. -/
@[expose] def encNFATuple : EncNFATuple ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair encNat (encPair (encList (encPair encNat (encPair encNat encNat))) (encList encNat)))

/-- Tuple equivalence for `EncNFA`. -/
@[expose] def encNFAToTuple : EncNFA ≃ EncNFATuple where
  toFun A := ((A.numStates, A.numAlpha), (A.start, (A.trans, A.accept)))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv A := by cases A; rfl
  right_inv t := by rcases t with ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩; rfl

/-- Canonical bitstring encoding of `EncNFA`, with `numStates` and `numAlpha` in unary. -/
@[expose] def encNFA : EncNFA ↪ List Bool :=
  encNFAToTuple.toEmbedding.trans encNFATuple

theorem encNFA_apply (A : EncNFA) : encNFA A = encNFATuple (encNFAToTuple A) := rfl

theorem computableInPolyTime_encNFAToTuple :
    ComputableInPolyTime (encNFAToTuple : EncNFA → EncNFATuple) encNFA encNFATuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_encNFANumStates :
    ComputableInPolyTime (fun A : EncNFA => A.numStates) encNFA encUnary :=
  ((ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst _ _)).comp computableInPolyTime_encNFAToTuple

theorem computableInPolyTime_encNFANumAlpha :
    ComputableInPolyTime (fun A : EncNFA => A.numAlpha) encNFA encUnary :=
  ((ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst _ _)).comp computableInPolyTime_encNFAToTuple

theorem computableInPolyTime_encNFAStart :
    ComputableInPolyTime (fun A : EncNFA => A.start) encNFA encNat :=
  ((ComputableInPolyTime.fst encNat _).comp
    (ComputableInPolyTime.snd _ _)).comp computableInPolyTime_encNFAToTuple

theorem computableInPolyTime_encNFATrans :
    ComputableInPolyTime (fun A : EncNFA => A.trans) encNFA
      (encList (encPair encNat (encPair encNat encNat))) :=
  ((ComputableInPolyTime.fst _ (encList encNat)).comp
    ((ComputableInPolyTime.snd encNat _).comp
      (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_encNFAToTuple

theorem computableInPolyTime_encNFAAccept :
    ComputableInPolyTime (fun A : EncNFA => A.accept) encNFA (encList encNat) :=
  ((ComputableInPolyTime.snd _ (encList encNat)).comp
    ((ComputableInPolyTime.snd encNat _).comp
      (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_encNFAToTuple

theorem computableInPolyTime_encNFAMk {α : Type} {encIn : α ↪ List Bool}
    {ns na s : α → ℕ} {tr : α → List (ℕ × ℕ × ℕ)} {acc : α → List ℕ}
    (hns : ComputableInPolyTime ns encIn encUnary)
    (hna : ComputableInPolyTime na encIn encUnary)
    (hs : ComputableInPolyTime s encIn encNat)
    (htr : ComputableInPolyTime tr encIn (encList (encPair encNat (encPair encNat encNat))))
    (hacc : ComputableInPolyTime acc encIn (encList encNat)) :
    ComputableInPolyTime (fun x => EncNFA.mk (ns x) (na x) (s x) (tr x) (acc x))
      encIn encNFA :=
  ((hns.prod hna).prod (hs.prod (htr.prod hacc))).of_enc_eq fun _ => rfl

/-! ### Well-Formedness, Safety, and Conversion to `FinAutomaton` -/

/-- Well-formedness of an encoded automaton `A`: nonempty state set and alphabet, valid start state,
and all transition/accepting indices in bounds. -/
structure EncNFA.WellFormed (A : EncNFA) : Prop where
  numStates_pos : 0 < A.numStates
  numAlpha_pos : 0 < A.numAlpha
  start_lt : A.start < A.numStates
  trans_lt : ∀ t ∈ A.trans, t.1 < A.numStates ∧ t.2.1 < A.numAlpha ∧ t.2.2 < A.numStates
  accept_lt : ∀ q ∈ A.accept, q < A.numStates

/-- Executable Boolean check for `EncNFA.WellFormed`. -/
def EncNFA.wellFormedBool (A : EncNFA) : Bool :=
  decide (0 < A.numStates) &&
    decide (0 < A.numAlpha) &&
    decide (A.start < A.numStates) &&
    A.trans.all (fun t => decide (t.1 < A.numStates) &&
      decide (t.2.1 < A.numAlpha) && decide (t.2.2 < A.numStates)) &&
    A.accept.all (fun q => decide (q < A.numStates))

theorem EncNFA.wellFormedBool_eq_true_iff (A : EncNFA) :
    A.wellFormedBool = true ↔ A.WellFormed := by
  simp only [EncNFA.wellFormedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, fun t ht => by
      have := h4 t ht
      exact ⟨this.1.1, this.1.2, this.2⟩, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun t ht => ⟨⟨(h4 t ht).1, (h4 t ht).2.1⟩, (h4 t ht).2.2⟩⟩, h5⟩

theorem computableInPolyTime_encNFAWellFormedBool :
    ComputableInPolyTime EncNFA.wellFormedBool encNFA encBool := by
  unfold EncNFA.wellFormedBool
  have hnsBin : ComputableInPolyTime (fun A : EncNFA => A.numStates) encNFA encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_encNFANumStates
  have hnaBin : ComputableInPolyTime (fun A : EncNFA => A.numAlpha) encNFA encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_encNFANumAlpha
  have h1 : ComputableInPolyTime (fun A : EncNFA => decide (0 < A.numStates)) encNFA encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) hnsBin
  have h2 : ComputableInPolyTime (fun A : EncNFA => decide (0 < A.numAlpha)) encNFA encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) hnaBin
  have h3 : ComputableInPolyTime (fun A : EncNFA => decide (A.start < A.numStates))
      encNFA encBool :=
    ComputableInPolyTime.binary_lt' computableInPolyTime_encNFAStart hnsBin
  have h4 : ComputableInPolyTime
      (fun A : EncNFA => A.trans.all fun t =>
        decide (t.1 < A.numStates) && decide (t.2.1 < A.numAlpha) && decide (t.2.2 < A.numStates))
      encNFA encBool := by
    refine ComputableInPolyTime.allWithInput computableInPolyTime_encNFATrans ?_
    let encT := encPair encNat (encPair encNat encNat)
    have hA : ComputableInPolyTime (Prod.fst : EncNFA × (ℕ × ℕ × ℕ) → EncNFA)
        (encPair encNFA encT) encNFA := .fst _ _
    have ht : ComputableInPolyTime (Prod.snd : EncNFA × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ)
        (encPair encNFA encT) encT := .snd _ _
    have ht1 : ComputableInPolyTime (fun p : EncNFA × (ℕ × ℕ × ℕ) => p.2.1)
        (encPair encNFA encT) encNat := (ComputableInPolyTime.fst _ _).comp ht
    have ht21 : ComputableInPolyTime (fun p : EncNFA × (ℕ × ℕ × ℕ) => p.2.2.1)
        (encPair encNFA encT) encNat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp ht)
    have ht22 : ComputableInPolyTime (fun p : EncNFA × (ℕ × ℕ × ℕ) => p.2.2.2)
        (encPair encNFA encT) encNat :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp ht)
    have c1 := ComputableInPolyTime.binary_lt' ht1 (hnsBin.comp hA)
    have c2 := ComputableInPolyTime.binary_lt' ht21 (hnaBin.comp hA)
    have c3 := ComputableInPolyTime.binary_lt' ht22 (hnsBin.comp hA)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (c1.prod c2)).prod c3)
  have h5 : ComputableInPolyTime
      (fun A : EncNFA => A.accept.all fun q => decide (q < A.numStates)) encNFA encBool := by
    refine ComputableInPolyTime.allWithInput computableInPolyTime_encNFAAccept ?_
    exact ComputableInPolyTime.binary_lt' (.snd _ _) (hnsBin.comp (.fst _ _))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)).prod h5)

/-- Convert a well-formed `EncNFA` to a `FinAutomaton` over `Fin A.numStates` and
`Fin A.numAlpha`. -/
def EncNFA.toFinAutomaton (A : EncNFA) (h : A.WellFormed) :
    FinAutomaton (Fin A.numStates) (Fin A.numAlpha) where
  start := ⟨A.start, h.start_lt⟩
  step p a := {q | (p.val, a.val, q.val) ∈ A.trans}
  accept := {q | q.val ∈ A.accept}

/-- Convert a well-formed `EncNFA` to a `FinAutomaton` over an alphabet `Fin m` equal to
`Fin A.numAlpha`. -/
def EncNFA.toFinAutomatonAt (A : EncNFA) (h : A.WellFormed) {m : ℕ} (_hm : A.numAlpha = m) :
    FinAutomaton (Fin A.numStates) (Fin m) where
  start := ⟨A.start, h.start_lt⟩
  step p a := {q | (p.val, a.val, q.val) ∈ A.trans}
  accept := {q | q.val ∈ A.accept}

theorem EncNFA.toFinAutomaton_start (A : EncNFA) (h : A.WellFormed) :
    (A.toFinAutomaton h).start = ⟨A.start, h.start_lt⟩ := by
  unfold EncNFA.toFinAutomaton; rfl

theorem EncNFA.mem_toFinAutomaton_step (A : EncNFA) (h : A.WellFormed)
    (p q : Fin A.numStates) (a : Fin A.numAlpha) :
    q ∈ (A.toFinAutomaton h).step p a ↔ (p.val, a.val, q.val) ∈ A.trans := by
  unfold EncNFA.toFinAutomaton; rfl

theorem EncNFA.mem_toFinAutomaton_accept (A : EncNFA) (h : A.WellFormed) (q : Fin A.numStates) :
    q ∈ (A.toFinAutomaton h).accept ↔ q.val ∈ A.accept := by
  unfold EncNFA.toFinAutomaton; rfl

theorem EncNFA.toFinAutomatonAt_start (A : EncNFA) (h : A.WellFormed) {m : ℕ}
    (hm : A.numAlpha = m) :
    (A.toFinAutomatonAt h hm).start = ⟨A.start, h.start_lt⟩ := by
  unfold EncNFA.toFinAutomatonAt; rfl

theorem EncNFA.mem_toFinAutomatonAt_step (A : EncNFA) (h : A.WellFormed) {m : ℕ}
    (hm : A.numAlpha = m) (p q : Fin A.numStates) (a : Fin m) :
    q ∈ (A.toFinAutomatonAt h hm).step p a ↔ (p.val, a.val, q.val) ∈ A.trans := by
  unfold EncNFA.toFinAutomatonAt; rfl

theorem EncNFA.mem_toFinAutomatonAt_accept (A : EncNFA) (h : A.WellFormed) {m : ℕ}
    (hm : A.numAlpha = m) (q : Fin A.numStates) :
    q ∈ (A.toFinAutomatonAt h hm).accept ↔ q.val ∈ A.accept := by
  unfold EncNFA.toFinAutomatonAt; rfl

/-- Canonical isomorphism between `A.toFinAutomaton h` and `A.toFinAutomatonAt h hm`. -/
def EncNFA.toFinAutomatonAtIso (A : EncNFA) (h : A.WellFormed) {m : ℕ} (hm : A.numAlpha = m) :
    FinAutomaton.Iso (A.toFinAutomaton h) (A.toFinAutomatonAt h hm) where
  stateEquiv := Equiv.refl _
  alphaEquiv := finCongr hm
  map_start := rfl
  map_step _ _ _ := Iff.rfl
  map_accept _ := Iff.rfl

/-- Executable check that every state `0, ..., A.numStates - 1` is accepting (`IsSafety`). -/
def EncNFA.isSafetyBool (A : EncNFA) : Bool :=
  (List.range A.numStates).all (fun q => decide (q ∈ A.accept))

theorem EncNFA.isSafetyBool_eq_true_iff (A : EncNFA) (h : A.WellFormed) :
    A.isSafetyBool = true ↔ (A.toFinAutomaton h).IsSafety := by
  simp only [EncNFA.isSafetyBool, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    FinAutomaton.isSafety_iff, Set.eq_univ_iff_forall, EncNFA.mem_toFinAutomaton_accept]
  exact ⟨fun hall q => hall q.val q.isLt, fun hall q hq => hall ⟨q, hq⟩⟩

theorem computableInPolyTime_encNFAIsSafetyBool :
    ComputableInPolyTime EncNFA.isSafetyBool encNFA encBool := by
  unfold EncNFA.isSafetyBool
  have hr : ComputableInPolyTime (fun A : EncNFA => List.range A.numStates)
      encNFA (encList encUnary) :=
    ComputableInPolyTime.range.comp computableInPolyTime_encNFANumStates
  refine ComputableInPolyTime.allWithInput hr ?_
  exact ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFAAccept.comp (.fst _ _))
    (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))

/-! ### Trivial One-State Universal Encoded NFA -/

/-- The 1-state trivial universal automaton over alphabet `Fin m` encoded as an `EncNFA`. -/
def EncNFA.triv (m : ℕ) : EncNFA where
  numStates := 1
  numAlpha := m
  start := 0
  trans := (List.range m).map (fun a => (0, a, 0))
  accept := [0]

theorem EncNFA.triv_numAlpha (m : ℕ) : (EncNFA.triv m).numAlpha = m := by
  unfold EncNFA.triv; rfl

theorem EncNFA.triv_wellFormed {m : ℕ} (hm : 0 < m) : (EncNFA.triv m).WellFormed where
  numStates_pos := Nat.zero_lt_one
  numAlpha_pos := hm
  start_lt := Nat.zero_lt_one
  trans_lt t ht := by
    simp only [EncNFA.triv, List.mem_map, List.mem_range] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    exact ⟨Nat.zero_lt_one, ha, Nat.zero_lt_one⟩
  accept_lt q hq := by
    simp only [EncNFA.triv, List.mem_singleton] at hq
    subst hq
    exact Nat.zero_lt_one

/-- `(EncNFA.triv m).toFinAutomaton` is deterministic and universal. -/
theorem EncNFA.triv_det_and_universal {m : ℕ} (hm : 0 < m) :
    ((EncNFA.triv m).toFinAutomaton (EncNFA.triv_wellFormed hm)).toPointedNA.IsDeterministic ∧
      ((EncNFA.triv m).toFinAutomaton (EncNFA.triv_wellFormed hm)).IsUniversal := by
  set T := (EncNFA.triv m).toFinAutomaton (EncNFA.triv_wellFormed hm)
  have hdet : T.toPointedNA.IsDeterministic := by
    rw [PointedNA.isDeterministic_iff]
    intro p a q₁ _ q₂ _
    exact Fin.ext (by
      have h1 := q₁.isLt; have h2 := q₂.isLt; dsimp [T, EncNFA.triv] at h1 h2; omega)
  have h0_mem : ∀ a : Fin (EncNFA.triv m).numAlpha, T.start ∈ T.step T.start a := by
    intro a
    change (0, a.val, 0) ∈ (List.range m).map (fun x => (0, x, 0))
    exact List.mem_map.2 ⟨a.val, List.mem_range.2 a.isLt, rfl⟩
  have hreach : ∀ w : List (Fin (EncNFA.triv m).numAlpha),
      T.start ∈ T.evalFrom {T.start} w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [PointedNA.evalFrom_nil]
    | append_singleton w a ih =>
      rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
      exact PointedNA.mem_stepSet.2 ⟨T.start, ih, h0_mem a⟩
  have huniv : T.IsUniversal := by
    rw [FinAutomaton.isUniversal_iff]
    ext w
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [FinAutomaton.mem_language_iff]
    exact ⟨T.start, List.mem_singleton_self 0, hreach w⟩
  exact ⟨hdet, huniv⟩

theorem computableInPolyTime_encNFATriv :
    ComputableInPolyTime EncNFA.triv encUnary encNFA := by
  unfold EncNFA.triv
  have htr : ComputableInPolyTime (fun m : ℕ => (List.range m).map (fun a => (0, a, 0)))
      encUnary (encList (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.range ?_
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
    exact (ComputableInPolyTime.const 0).prod (ha.prod (.const 0))
  exact computableInPolyTime_encNFAMk (.const 1) (.id') (.const 0) htr (.const [0])

/-! ### Encoded Parity Automaton Carrier (Remark `rem:omega`) -/

/-- A concrete parity automaton encoded as an underlying `EncNFA` plus a state-priority table
`priority` (where `priority[q]` is the natural-number priority of state `q`). -/
@[ext]
structure EncParity where
  /-- Underlying transition structure (ignoring `accept`). -/
  nfa : EncNFA
  /-- Priority list of length `nfa.numStates`. -/
  priority : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple equivalence for `EncParity`. -/
@[expose] def encParityToTuple : EncParity ≃ (EncNFA × List ℕ) where
  toFun P := (P.nfa, P.priority)
  invFun p := ⟨p.1, p.2⟩
  left_inv P := by cases P; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Canonical bitstring encoding of `EncParity`. -/
@[expose] def encParity : EncParity ↪ List Bool :=
  encParityToTuple.toEmbedding.trans (encPair encNFA (encList encNat))

theorem computableInPolyTime_encParityMk {α : Type} {encIn : α ↪ List Bool}
    {f : α → EncNFA} {p : α → List ℕ}
    (hf : ComputableInPolyTime f encIn encNFA)
    (hp : ComputableInPolyTime p encIn (encList encNat)) :
    ComputableInPolyTime (fun x => EncParity.mk (f x) (p x)) encIn encParity :=
  (hf.prod hp).of_enc_eq fun _ => rfl

/-- Well-formedness of an encoded parity automaton. -/
structure EncParity.WellFormed (P : EncParity) : Prop where
  nfa_wf : P.nfa.WellFormed
  priority_length : P.priority.length = P.nfa.numStates

/-- Parity acceptance condition of a well-formed `EncParity`. -/
def EncParity.toParityCond (P : EncParity) : OmegaCond (Fin P.nfa.numStates) :=
  parityCond (fun q => P.priority.getD q.val 0)

theorem EncParity.toParityCond_eq (P : EncParity) :
    P.toParityCond = parityCond (fun q => P.priority.getD q.val 0) := by
  unfold EncParity.toParityCond; rfl

/-! ### Bitvector Representation of Subsets of `Fin n` -/

/-- Decode a bitstring `bs` as a `Finset (Fin n)` by selecting indices `i` with
`bs[i]? = some true`. -/
def bitsToFinset (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => bs.getD i.val false = true)

/-- Encode a `Finset (Fin n)` as a bitstring of length `n`. -/
def finsetToBits {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map (fun i => decide (i ∈ S))

theorem mem_bitsToFinset_iff {n : ℕ} {bs : List Bool} {i : Fin n} :
    i ∈ bitsToFinset n bs ↔ bs.getD i.val false = true := by
  simp [bitsToFinset]

theorem length_finsetToBits {n : ℕ} (S : Finset (Fin n)) :
    (finsetToBits S).length = n := by
  simp [finsetToBits]

theorem getD_finsetToBits {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (finsetToBits S).getD i.val false = decide (i ∈ S) := by
  simp [finsetToBits, List.getD_eq_getElem?_getD, i.isLt]

theorem bitsToFinset_finsetToBits {n : ℕ} (S : Finset (Fin n)) :
    bitsToFinset n (finsetToBits S) = S := by
  ext i
  rw [mem_bitsToFinset_iff, getD_finsetToBits, decide_eq_true_eq]

theorem finsetToBits_bitsToFinset {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    finsetToBits (bitsToFinset n bs) = bs := by
  apply List.ext_getElem
  · rw [length_finsetToBits, hlen]
  · intro i hi1 hi2
    have hi : i < n := hlen ▸ hi2
    have h1 := getD_finsetToBits (bitsToFinset n bs) ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hi1] at h1
    rw [h1]
    simp [mem_bitsToFinset_iff, List.getD_eq_getElem?_getD, hi2]

theorem count_true_eq_card_bitsToFinset {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    bs.count true = (bitsToFinset n bs).card := by
  have h1 : (finsetToBits (bitsToFinset n bs)).count true = (bitsToFinset n bs).card := by
    rw [finsetToBits, List.count_eq_length_filter]
    have hmap : ((List.finRange n).map (fun i : Fin n => decide (i ∈ bitsToFinset n bs))).filter
        (· == true) =
        ((List.finRange n).filter (fun i : Fin n => decide (i ∈ bitsToFinset n bs))).map
          (fun i : Fin n => decide (i ∈ bitsToFinset n bs)) := by
      rw [List.filter_map]
      congr 1
    rw [hmap, List.length_map]
    have hcard : (bitsToFinset n bs).card =
        ((List.finRange n).filter (fun i : Fin n => decide (i ∈ bitsToFinset n bs))).length := by
      have hsub : (bitsToFinset n bs).val =
          ((List.finRange n).filter
            (fun i : Fin n => decide (i ∈ bitsToFinset n bs)) : Multiset _) := by
        change (Finset.univ.filter _).val = _
        have huniv : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) :=
          rfl
        rw [Finset.filter_val, huniv, Multiset.filter_coe]
        congr 1
        ext i
        simp [bitsToFinset]
      simpa using congrArg Multiset.card hsub
    exact hcard.symm
  rwa [finsetToBits_bitsToFinset hlen] at h1

theorem mem_enumList_iff_length {n : ℕ} {bs : List Bool} :
    bs ∈ Cslib.BitString.enumList n ↔ bs.length = n := by
  constructor
  · exact Cslib.BitString.length_of_mem_enumList
  · intro hw
    rw [Cslib.BitString.enumList, List.mem_map]
    refine ⟨fun i : Fin n => bs[i.val]'(by omega), Cslib.BitString.mem_enum n _, ?_⟩
    apply List.ext_getElem
    · simp [hw]
    · intro i _ _; simp

/-- Construct a bitstring of length `n` with a single `true` at position `s` (when `s < n`),
and all `false` otherwise. -/
def singletonBits (n s : ℕ) : List Bool :=
  if decide (s < n) then
    List.replicate (min n s) false ++ (true :: List.replicate (n - min n s - 1) false)
  else
    List.replicate n false

theorem length_singletonBits (n s : ℕ) : (singletonBits n s).length = n := by
  unfold singletonBits
  split_ifs with h
  · have hlt : s < n := decide_eq_true_eq.mp h
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  · simp

theorem bitsToFinset_singletonBits {n s : ℕ} (hs : s < n) :
    bitsToFinset n (singletonBits n s) = {⟨s, hs⟩} := by
  ext i
  rw [mem_bitsToFinset_iff, Finset.mem_singleton]
  have hmin : min n s = s := Nat.min_eq_right hs.le
  have hsb : singletonBits n s =
      List.replicate s false ++ (true :: List.replicate (n - s - 1) false) := by
    simp [singletonBits, hs, hmin]
  rw [hsb, List.getD_eq_getElem?_getD]
  by_cases hi : i.val < s
  · rw [List.getElem?_append_left (by simp [hi])]
    simp [hi, Fin.ext_iff, Nat.ne_of_lt hi]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases heq : i.val = s
    · simp [heq, Fin.ext_iff]
    · have hgt : 0 < i.val - s := by omega
      obtain ⟨k, hk⟩ : ∃ k, i.val - s = k + 1 := ⟨i.val - s - 1, by omega⟩
      rw [hk, List.getElem?_cons_succ]
      have hklt : k < n - s - 1 := by omega
      simp [hklt, Fin.ext_iff, heq]

theorem computableInPolyTime_singletonBits {α : Type} {encIn : α ↪ List Bool}
    {n s : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => singletonBits (n x) (s x)) encIn encBits := by
  unfold singletonBits
  have hnBin : ComputableInPolyTime n encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hcond : ComputableInPolyTime (fun x => decide (s x < n x)) encIn encBool :=
    ComputableInPolyTime.binary_lt' hs hnBin
  have hmin : ComputableInPolyTime (fun x => min (n x) (s x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hs
  have hpref : ComputableInPolyTime (fun x => List.replicate (min (n x) (s x)) false)
      encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hmin
  have hrem : ComputableInPolyTime (fun x => n x - min (n x) (s x) - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn hmin) (.const 1)
  have hsuff : ComputableInPolyTime
      (fun x => [true] ++ List.replicate (n x - min (n x) (s x) - 1) false)
      encIn encBits :=
    ComputableInPolyTime.bitsAppend (.const [true])
      ((ComputableInPolyTime.bitsReplicate false).comp hrem)
  have hthen : ComputableInPolyTime
      (fun x => List.replicate (min (n x) (s x)) false ++
        (true :: List.replicate (n x - min (n x) (s x) - 1) false))
      encIn encBits :=
    ComputableInPolyTime.bitsAppend hpref hsuff
  have helse : ComputableInPolyTime (fun x => List.replicate (n x) false) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hn
  exact ComputableInPolyTime.ite' hcond hthen helse

/-! ### Section 6 Decision Problems -/

/-- **NFA Width Problem** (`arXiv:1811.00483`, Theorem `thm:EXPc`): given an NFA `A` and `k : ℕ`
(with `k` in binary), decide whether `A.WidthLe k`. -/
def WidthProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).WidthLe p.2}

theorem mem_widthProblem_iff {p : EncNFA × ℕ} :
    p ∈ WidthProblem ↔ ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).WidthLe p.2 := by
  unfold WidthProblem; rfl

/-- **Universal Safety NFA Width Problem** (`arXiv:1811.00483`, Section 6.3, Theorem):
given an NFA `A` and `k : ℕ`, decide whether `A` is a universal safety NFA with `A.WidthLe k`. -/
def UnivSafetyWidthProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).IsSafety ∧
    (p.1.toFinAutomaton hwf).IsUniversal ∧ (p.1.toFinAutomaton hwf).WidthLe p.2}

theorem mem_univSafetyWidthProblem_iff {p : EncNFA × ℕ} :
    p ∈ UnivSafetyWidthProblem ↔
      ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).IsSafety ∧
        (p.1.toFinAutomaton hwf).IsUniversal ∧ (p.1.toFinAutomaton hwf).WidthLe p.2 := by
  unfold UnivSafetyWidthProblem; rfl

/-- **Multipebble Simulation Problem** (`arXiv:1811.00483`, Section 6.3, Corollary):
given NFAs `A, B` over the same alphabet and `k : ℕ`, decide whether `KSim A B k`. -/
def MultipebbleSimProblem : Set ((EncNFA × EncNFA) × ℕ) :=
  {p | ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
    KSim (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2}

theorem mem_multipebbleSimProblem_iff {p : (EncNFA × EncNFA) × ℕ} :
    p ∈ MultipebbleSimProblem ↔
      ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
        KSim (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2 := by
  unfold MultipebbleSimProblem; rfl

/-- **Trivial-to-Universal-Safety Multipebble Simulation Problem** (`arXiv:1811.00483`, Section 6.3,
Corollary): restriction of `MultipebbleSimProblem` where `A = EncNFA.triv B.numAlpha` and `B` is a
universal safety NFA. -/
def TrivUnivSafetySimProblem : Set ((EncNFA × EncNFA) × ℕ) :=
  {p | p.1.1 = EncNFA.triv p.1.2.numAlpha ∧
    ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
      (p.1.2.toFinAutomaton hwfB).IsSafety ∧ (p.1.2.toFinAutomaton hwfB).IsUniversal ∧
      KSim (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2}

theorem mem_trivUnivSafetySimProblem_iff {p : (EncNFA × EncNFA) × ℕ} :
    p ∈ TrivUnivSafetySimProblem ↔
      p.1.1 = EncNFA.triv p.1.2.numAlpha ∧
      ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
        (p.1.2.toFinAutomaton hwfB).IsSafety ∧ (p.1.2.toFinAutomaton hwfB).IsUniversal ∧
        KSim (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2 := by
  unfold TrivUnivSafetySimProblem; rfl

/-- **Non-Duplicating Pebble Width Problem** (`arXiv:1811.00483`, Remark `rem:notdup`):
given an NFA `A` and `k : ℕ` (encoded in unary), decide whether `A.WidthNoDupLe k`. -/
def WidthNoDupProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).WidthNoDupLe p.2}

theorem mem_widthNoDupProblem_iff {p : EncNFA × ℕ} :
    p ∈ WidthNoDupProblem ↔ ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).WidthNoDupLe p.2 := by
  unfold WidthNoDupProblem; rfl

/-- **Non-Duplicating Multipebble Simulation Problem** (`arXiv:1811.00483`, Remark `rem:notdup`):
given NFAs `A, B` and `k : ℕ` (encoded in unary), decide whether `KSimNoDup A B k`. -/
def KSimNoDupProblem : Set ((EncNFA × EncNFA) × ℕ) :=
  {p | ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
    KSimNoDup (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2}

theorem mem_kSimNoDupProblem_iff {p : (EncNFA × EncNFA) × ℕ} :
    p ∈ KSimNoDupProblem ↔
      ∃ (hwfA : p.1.1.WellFormed) (hwfB : p.1.2.WellFormed) (hα : p.1.1.numAlpha = p.1.2.numAlpha),
        KSimNoDup (p.1.1.toFinAutomatonAt hwfA hα) (p.1.2.toFinAutomaton hwfB) p.2 := by
  unfold KSimNoDupProblem; rfl

/-- **Safety $\omega$-Automaton Width Problem** (`arXiv:1811.00483`, Remark `rem:omega`). -/
def SafetyOmegaWidthProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe safetyCond p.2}

theorem mem_safetyOmegaWidthProblem_iff {p : EncNFA × ℕ} :
    p ∈ SafetyOmegaWidthProblem ↔
      ∃ hwf : p.1.WellFormed, (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe safetyCond p.2 := by
  unfold SafetyOmegaWidthProblem; rfl

/-- **Büchi $\omega$-Automaton Width Problem** (`arXiv:1811.00483`, Remark `rem:omega`). -/
def BuchiWidthProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed,
    (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe (buchiCond (p.1.toFinAutomaton hwf).accept) p.2}

theorem mem_buchiWidthProblem_iff {p : EncNFA × ℕ} :
    p ∈ BuchiWidthProblem ↔
      ∃ hwf : p.1.WellFormed,
        (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe
          (buchiCond (p.1.toFinAutomaton hwf).accept) p.2 := by
  unfold BuchiWidthProblem; rfl

/-- **CoBüchi $\omega$-Automaton Width Problem** (`arXiv:1811.00483`, Section 7.4 & Remark
`rem:omega`). -/
def CoBuchiWidthProblem : Set (EncNFA × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed,
    (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe
      (coBuchiCond (p.1.toFinAutomaton hwf).accept) p.2}

theorem mem_coBuchiWidthProblem_iff {p : EncNFA × ℕ} :
    p ∈ CoBuchiWidthProblem ↔
      ∃ hwf : p.1.WellFormed,
        (p.1.toFinAutomaton hwf).toPointedNA.WidthInfLe
          (coBuchiCond (p.1.toFinAutomaton hwf).accept) p.2 := by
  unfold CoBuchiWidthProblem; rfl

/-- **Parity $\omega$-Automaton Width Problem** (`arXiv:1811.00483`, Remark `rem:omega`). -/
def ParityWidthProblem : Set (EncParity × ℕ) :=
  {p | ∃ hwf : p.1.WellFormed,
    (p.1.nfa.toFinAutomaton hwf.nfa_wf).toPointedNA.WidthInfLe p.1.toParityCond p.2}

theorem mem_parityWidthProblem_iff {p : EncParity × ℕ} :
    p ∈ ParityWidthProblem ↔
      ∃ hwf : p.1.WellFormed,
        (p.1.nfa.toFinAutomaton hwf.nfa_wf).toPointedNA.WidthInfLe p.1.toParityCond p.2 := by
  unfold ParityWidthProblem; rfl

/-! ### Reusable Monotone Filter Fixed-Point Combinator -/

/-- Iterate `fun M => allPos.filter (good param M)` for `allPos.length + 1` steps starting from
`init`. -/
def filterFixpoint {π α : Type} (good : π → List α → α → Bool)
    (param : π) (allPos init : List α) : List α :=
  (fun M => allPos.filter (good param M))^[allPos.length + 1] init

/-- Polynomial-time certificate for `filterFixpoint` when `init` is a sublist of `allPos`
(e.g., `init = []` for least fixed points or `init = allPos` for greatest fixed points). -/
theorem computableInPolyTime_filterFixpoint {γ π α : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {good : π → List α → α → Bool}
    {param : γ → π} {allPos init : γ → List α}
    (hparam : ComputableInPolyTime param encIn encP)
    (hall : ComputableInPolyTime allPos encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn (encList encA))
    (hsub : ∀ x, List.Sublist (init x) (allPos x))
    (hgood : ComputableInPolyTime (fun q : (π × List α) × α => good q.1.1 q.1.2 q.2)
      (encPair (encPair encP (encList encA)) encA) encBool) :
    ComputableInPolyTime (fun x => filterFixpoint good (param x) (allPos x) (init x))
      encIn (encList encA) := by
  unfold filterFixpoint
  let encParam := encPair encP (encList encA)
  let step : (π × List α) → List α → List α := fun p M => p.2.filter (good p.1 M)
  have hstep : ComputableInPolyTime (fun q : (π × List α) × List α => step q.1 q.2)
      (encPair encParam (encList encA)) (encList encA) := by
    refine ComputableInPolyTime.filterWithInput
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) ?_
    have hq1 : ComputableInPolyTime (fun r : ((π × List α) × List α) × α => r.1.1.1)
        (encPair (encPair encParam (encList encA)) encA) encP :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hqM : ComputableInPolyTime (fun r : ((π × List α) × List α) × α => r.1.2)
        (encPair (encPair encParam (encList encA)) encA) (encList encA) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    exact hgood.comp ((hq1.prod hqM).prod (ComputableInPolyTime.snd _ _))
  have hcount : ComputableInPolyTime (fun x => (allPos x).length + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encA).comp hall) (.const 1)
  refine ComputableInPolyTime.iterateWith (step := step) (hparam.prod hall) hcount hinit hstep
    (hall.polyBounded_length.add (.const 1)) fun x i _ =>
      (length_encList_sublist encA ?_).trans (Nat.le_succ _)
  cases i with
  | zero => exact hsub x
  | succ _ =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

/-- Least fixed-point stabilization: if `good` is monotone in `M`, then `filterFixpoint good p U []`
is a fixed point of `fun M => U.filter (good p M)`. -/
theorem filterFixpoint_lfp_mem_iff {π α : Type}
    {good : π → List α → α → Bool} {p : π} {U : List α}
    (hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) → good p M₁ x = true → good p M₂ x = true) :
    ∀ x, x ∈ filterFixpoint good p U [] ↔
      x ∈ U ∧ good p (filterFixpoint good p U []) x = true := by
  classical
  let step (M : List α) : List α := U.filter (good p M)
  let I (n : ℕ) : List α := step^[n] []
  have hsubU : ∀ n x, x ∈ I n → x ∈ U := by
    intro n x hx
    cases n with
    | zero => simp [I] at hx
    | succ n =>
      rw [show I (n + 1) = step (I n) from Function.iterate_succ_apply' step n []] at hx
      exact (List.mem_filter.mp hx).1
  have hincr : ∀ n x, x ∈ I n → x ∈ I (n + 1) := by
    intro n
    induction n with
    | zero => intro x hx; simp [I] at hx
    | succ n ih =>
      intro x hx
      rw [show I (n + 1) = step (I n) from Function.iterate_succ_apply' step n []] at hx
      rw [show I (n + 2) = step (I (n + 1)) from Function.iterate_succ_apply' step (n + 1) []]
      obtain ⟨hxU, hgx⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hxU, hmono (I n) (I (n + 1)) x ih hgx⟩
  have hmem_ext : ∀ M₁ M₂, (∀ y, y ∈ M₁ ↔ y ∈ M₂) → step M₁ = step M₂ := by
    intro M₁ M₂ hiff
    simp only [step]
    congr 1; funext x
    cases h1 : good p M₁ x <;> cases h2 : good p M₂ x
    · rfl
    · exact absurd (hmono M₂ M₁ x (fun y hy => (hiff y).2 hy) h2) (by simp [h1])
    · exact absurd (hmono M₁ M₂ x (fun y hy => (hiff y).1 hy) h1) (by simp [h2])
    · rfl
  have hex_stab : ∃ n₀ ≤ U.length, ∀ x, x ∈ I n₀ ↔ x ∈ I (n₀ + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ n ≤ U.length + 1, n ≤ (I n).toFinset.card := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hsub : (I n).toFinset ⊆ (I (n + 1)).toFinset := fun x hx =>
          List.mem_toFinset.2 (hincr n x (List.mem_toFinset.1 hx))
        have hne : (I n).toFinset ≠ (I (n + 1)).toFinset := by
          intro heq
          obtain ⟨x, hx⟩ := hno n (by omega)
          have hiff := Finset.ext_iff.1 heq x
          simp only [List.mem_toFinset] at hiff
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hiff.1 h1)
          · exact h1 (hiff.2 h2)
        have hlt : (I n).toFinset.card < (I (n + 1)).toFinset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        have := ih (by omega)
        omega
    have hbound : (I (U.length + 1)).toFinset.card ≤ U.length := by
      calc (I (U.length + 1)).toFinset.card
          ≤ U.toFinset.card := Finset.card_le_card fun x hx =>
            List.mem_toFinset.2 (hsubU _ x (List.mem_toFinset.1 hx))
        _ ≤ U.length := List.toFinset_card_le U
    have := hcard (U.length + 1) le_rfl
    omega
  obtain ⟨n₀, hn₀, hstab⟩ := hex_stab
  have hconst : ∀ r, I (n₀ + r + 1) = I (n₀ + 1) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      calc I (n₀ + (r + 1) + 1)
          = step (I (n₀ + r + 1)) := by
            rw [show n₀ + (r + 1) + 1 = (n₀ + r + 1) + 1 by omega]
            exact Function.iterate_succ_apply' step _ _
        _ = step (I (n₀ + 1)) := by rw [ih]
        _ = step (I n₀) := hmem_ext _ _ (fun y => (hstab y).symm)
        _ = I (n₀ + 1) := (Function.iterate_succ_apply' step _ _).symm
  have hfp_eq : step (I (U.length + 1)) = I (U.length + 1) := by
    have h1 : I (U.length + 1) = I (n₀ + 1) := by
      have hEq := hconst (U.length - n₀)
      rwa [Nat.add_sub_cancel' hn₀] at hEq
    have h2 : I (U.length + 2) = I (n₀ + 1) := by
      have hEq := hconst (U.length - n₀ + 1)
      have hidx : n₀ + (U.length - n₀ + 1) + 1 = U.length + 2 := by omega
      rwa [hidx] at hEq
    calc step (I (U.length + 1)) = I (U.length + 2) := (Function.iterate_succ_apply' step _ []).symm
      _ = I (n₀ + 1) := h2
      _ = I (U.length + 1) := h1.symm
  intro x
  change x ∈ I (U.length + 1) ↔ x ∈ U ∧ good p (I (U.length + 1)) x = true
  conv_lhs => rw [← hfp_eq]
  exact List.mem_filter

/-- Induction principle for the least fixed point `filterFixpoint good p U []`. -/
theorem filterFixpoint_lfp_le {π α : Type}
    {good : π → List α → α → Bool} {p : π} {U : List α} {P : α → Prop}
    (hclosed : ∀ M x, (∀ y ∈ M, P y) → x ∈ U → good p M x = true → P x) :
    ∀ x ∈ filterFixpoint good p U [], P x := by
  have hiter : ∀ n x, x ∈ (fun M => U.filter (good p M))^[n] [] → P x := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      obtain ⟨hxU, hgx⟩ := List.mem_filter.mp hx
      exact hclosed _ x ih hxU hgx
  exact hiter (U.length + 1)

/-- Greatest fixed-point stabilization: if `good` is monotone in `M`, then
`filterFixpoint good p U U` is a fixed point of `fun M => U.filter (good p M)`. -/
theorem filterFixpoint_gfp_mem_iff {π α : Type}
    {good : π → List α → α → Bool} {p : π} {U : List α}
    (hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) → good p M₁ x = true → good p M₂ x = true) :
    ∀ x, x ∈ filterFixpoint good p U U ↔
      x ∈ U ∧ good p (filterFixpoint good p U U) x = true := by
  classical
  let step (M : List α) : List α := U.filter (good p M)
  let I (n : ℕ) : List α := step^[n] U
  have hdecr : ∀ n x, x ∈ I (n + 1) → x ∈ I n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact (List.mem_filter.mp hx).1
    | succ n ih =>
      intro x hx
      rw [show I (n + 2) = step (I (n + 1)) from Function.iterate_succ_apply' step (n + 1) U] at hx
      rw [show I (n + 1) = step (I n) from Function.iterate_succ_apply' step n U]
      obtain ⟨hxU, hgx⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hxU, hmono (I (n + 1)) (I n) x ih hgx⟩
  have hmem_ext : ∀ M₁ M₂, (∀ y, y ∈ M₁ ↔ y ∈ M₂) → step M₁ = step M₂ := by
    intro M₁ M₂ hiff
    simp only [step]
    congr 1; funext x
    cases h1 : good p M₁ x <;> cases h2 : good p M₂ x
    · rfl
    · exact absurd (hmono M₂ M₁ x (fun y hy => (hiff y).2 hy) h2) (by simp [h1])
    · exact absurd (hmono M₁ M₂ x (fun y hy => (hiff y).1 hy) h1) (by simp [h2])
    · rfl
  have hex_stab : ∃ n₀ ≤ U.length, ∀ x, x ∈ I n₀ ↔ x ∈ I (n₀ + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ n ≤ U.length + 1, (I n).toFinset.card + n ≤ U.toFinset.card := by
      intro n hn
      induction n with
      | zero => simp [I]
      | succ n ih =>
        have hsub : (I (n + 1)).toFinset ⊆ (I n).toFinset := fun x hx =>
          List.mem_toFinset.2 (hdecr n x (List.mem_toFinset.1 hx))
        have hne : (I (n + 1)).toFinset ≠ (I n).toFinset := by
          intro heq
          obtain ⟨x, hx⟩ := hno n (by omega)
          have hiff := Finset.ext_iff.1 heq x
          simp only [List.mem_toFinset] at hiff
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hiff.2 h1)
          · exact h1 (hiff.1 h2)
        have hlt : (I (n + 1)).toFinset.card < (I n).toFinset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
        have := ih (by omega)
        omega
    have hle := hcard (U.length + 1) le_rfl
    have hU := List.toFinset_card_le U
    omega
  obtain ⟨n₀, hn₀, hstab⟩ := hex_stab
  have hconst : ∀ r, I (n₀ + r + 1) = I (n₀ + 1) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      calc I (n₀ + (r + 1) + 1)
          = step (I (n₀ + r + 1)) := by
            rw [show n₀ + (r + 1) + 1 = (n₀ + r + 1) + 1 by omega]
            exact Function.iterate_succ_apply' step _ _
        _ = step (I (n₀ + 1)) := by rw [ih]
        _ = step (I n₀) := hmem_ext _ _ (fun y => (hstab y).symm)
        _ = I (n₀ + 1) := (Function.iterate_succ_apply' step _ _).symm
  have hfp_eq : step (I (U.length + 1)) = I (U.length + 1) := by
    have h1 : I (U.length + 1) = I (n₀ + 1) := by
      have hEq := hconst (U.length - n₀)
      rwa [Nat.add_sub_cancel' hn₀] at hEq
    have h2 : I (U.length + 2) = I (n₀ + 1) := by
      have hEq := hconst (U.length - n₀ + 1)
      have hidx : n₀ + (U.length - n₀ + 1) + 1 = U.length + 2 := by omega
      rwa [hidx] at hEq
    calc step (I (U.length + 1)) = I (U.length + 2) := (Function.iterate_succ_apply' step _ _).symm
      _ = I (n₀ + 1) := h2
      _ = I (U.length + 1) := h1.symm
  intro x
  change x ∈ I (U.length + 1) ↔ x ∈ U ∧ good p (I (U.length + 1)) x = true
  conv_lhs => rw [← hfp_eq]
  exact List.mem_filter

/-- Coinduction principle for the greatest fixed point `filterFixpoint good p U U`. -/
theorem filterFixpoint_gfp_ge {π α : Type}
    {good : π → List α → α → Bool} {p : π} {U : List α} {P : α → Prop}
    (hsub : ∀ x, P x → x ∈ U)
    (hpost : ∀ M x, (∀ y, P y → y ∈ M) → P x → good p M x = true) :
    ∀ x, P x → x ∈ filterFixpoint good p U U := by
  have hiter : ∀ n x, P x → x ∈ (fun M => U.filter (good p M))^[n] U := by
    intro n
    induction n with
    | zero => exact hsub
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact List.mem_filter.2 ⟨hsub x hx, hpost _ x ih hx⟩
  exact hiter (U.length + 1)


end Papers.arxiv_1811_00483
