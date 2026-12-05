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

public import Papers.arxiv_1811_00483.WidthExpTimeReduction
public import Papers.arxiv_1811_00483.WidthExpTimeUpper

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Encoding and Isomorphism of the Section 6.2 Reduction Automaton

This module provides the concrete `EncNFA` realization `gcToEncNFA I` of the algebraic reduction
automaton `redAutomaton I` (`WidthExpTimeReduction`), proves `FinAutomaton.Iso` between them for
every well-formed `GcInstance`, and defines the 4-state universal safety fallback automaton
`badUnivSafetyNFA` of width `2` used on ill-formed inputs.

## Main definitions

* `badUnivSafetyNFA`: a 4-state universal safety NFA of width `2`.
* `gcToEncNFA`, `gcToWidthInstance`: concrete `EncNFA` encoding of `redAutomaton I`.

## Main results

* `badUnivSafetyNFA_wellFormed`, `badUnivSafetyNFA_isSafety`, `badUnivSafetyNFA_isUniversal`,
  `badUnivSafetyNFA_not_widthLe_one`.
* `gcToEncNFA_wellFormed`, `gcToEncNFA_iso`: exact automaton isomorphism
  `redAutomaton I ≃ (gcToEncNFA I).toFinAutomaton`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Fallback 4-State Universal Safety NFA of Width `2` -/

/-- A 4-state universal safety NFA over `{0, 1}` of width `2`:
`0 --0--> {1, 2}`, `0 --1--> {3}`, `1 --0--> {3}`, `2 --1--> {3}`, `3 --0,1--> {3}`,
with all states accepting. Used as a canonical negative `(A, 1)` instance for ill-formed `Gc`
inputs. -/
def badUnivSafetyNFA : EncNFA where
  numStates := 4
  numAlpha := 2
  start := 0
  trans := [(0, 0, 1), (0, 0, 2), (0, 1, 3), (1, 0, 3), (2, 1, 3), (3, 0, 3), (3, 1, 3)]
  accept := [0, 1, 2, 3]

theorem badUnivSafetyNFA_wellFormed : badUnivSafetyNFA.WellFormed where
  numStates_pos := by decide
  numAlpha_pos := by decide
  start_lt := by decide
  trans_lt t ht := by
    simp only [badUnivSafetyNFA, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  accept_lt q hq := by
    simp only [badUnivSafetyNFA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide

theorem badUnivSafetyNFA_isSafety :
    (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).IsSafety := by
  rw [FinAutomaton.isSafety_iff]; ext ⟨qv, hqv⟩
  simp only [EncNFA.mem_toFinAutomaton_accept, Set.mem_univ, iff_true]
  change qv < 4 at hqv; interval_cases qv <;> simp [badUnivSafetyNFA]

private theorem badUnivSafetyNFA_evalFrom_3 (w : List (Fin badUnivSafetyNFA.numAlpha)) :
    (⟨3, by decide⟩ : Fin badUnivSafetyNFA.numStates) ∈
      (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).evalFrom
        {⟨3, by decide⟩} w := by
  induction w using List.reverseRecOn with
  | nil => simp [PointedNA.evalFrom_nil]
  | append_singleton u a ih =>
    rw [PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
    refine PointedNA.mem_stepSet.2 ⟨⟨3, by decide⟩, ih, ?_⟩
    rw [EncNFA.mem_toFinAutomaton_step]; rcases a with ⟨av, hav⟩
    change av < 2 at hav; interval_cases av <;> simp [badUnivSafetyNFA]

theorem badUnivSafetyNFA_isUniversal :
    (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).IsUniversal := by
  rw [FinAutomaton.isUniversal_iff]
  ext w
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rw [FinAutomaton.mem_language_iff]
  cases w with
  | nil =>
    refine ⟨⟨0, by decide⟩, by rw [EncNFA.mem_toFinAutomaton_accept]; simp [badUnivSafetyNFA], ?_⟩
    rw [PointedNA.evalFrom_nil, EncNFA.toFinAutomaton_start]; rfl
  | cons a rest =>
    rcases a with ⟨av, hav⟩
    change av < 2 at hav
    interval_cases av
    · cases rest with
      | nil =>
        refine ⟨⟨1, by decide⟩,
          by rw [EncNFA.mem_toFinAutomaton_accept]; simp [badUnivSafetyNFA], ?_⟩
        rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_nil]
        exact PointedNA.mem_stepSet.2 ⟨_, Set.mem_singleton _,
          by rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start];
             simp [badUnivSafetyNFA]⟩
      | cons b tail =>
        rcases b with ⟨bv, hbv⟩
        change bv < 2 at hbv
        refine ⟨⟨3, by decide⟩,
          by rw [EncNFA.mem_toFinAutomaton_accept]; simp [badUnivSafetyNFA], ?_⟩
        rw [PointedNA.evalFrom_cons, PointedNA.evalFrom_cons]
        refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) tail
          (badUnivSafetyNFA_evalFrom_3 tail)
        interval_cases bv
        · refine PointedNA.mem_stepSet.2 ⟨⟨1, by decide⟩, PointedNA.mem_stepSet.2
            ⟨_, Set.mem_singleton _,
              by rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start];
                 simp [badUnivSafetyNFA]⟩,
            by rw [EncNFA.mem_toFinAutomaton_step]; simp [badUnivSafetyNFA]⟩
        · refine PointedNA.mem_stepSet.2 ⟨⟨2, by decide⟩, PointedNA.mem_stepSet.2
            ⟨_, Set.mem_singleton _,
              by rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start];
                 simp [badUnivSafetyNFA]⟩,
            by rw [EncNFA.mem_toFinAutomaton_step]; simp [badUnivSafetyNFA]⟩
    · refine ⟨⟨3, by decide⟩,
        by rw [EncNFA.mem_toFinAutomaton_accept]; simp [badUnivSafetyNFA], ?_⟩
      rw [PointedNA.evalFrom_cons]
      refine PointedNA.evalFrom_mono (Set.singleton_subset_iff.2 ?_) rest
        (badUnivSafetyNFA_evalFrom_3 rest)
      exact PointedNA.mem_stepSet.2 ⟨_, Set.mem_singleton _,
        by rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start];
           simp [badUnivSafetyNFA]⟩

theorem badUnivSafetyNFA_not_widthLe_one :
    ¬ (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).WidthLe 1 := by
  intro hW
  obtain ⟨σ, hwin⟩ := FinAutomaton.widthLe_iff.1 hW
  have ⟨hσ, hacc⟩ := FinAutomaton.isWidthWinning_iff.1 hwin
  have ⟨hσ0, hσcard, hσstep⟩ := PointedNA.widthStrategy_iff.1 hσ
  let a0 : Fin badUnivSafetyNFA.numAlpha := ⟨0, by decide⟩
  let a1 : Fin badUnivSafetyNFA.numAlpha := ⟨1, by decide⟩
  let q1 : Fin badUnivSafetyNFA.numStates := ⟨1, by decide⟩
  let q2 : Fin badUnivSafetyNFA.numStates := ⟨2, by decide⟩
  have h1 : q1 ∈ σ [a0] := by
    have hL : [a0, a0] ∈
        (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).language := by
      rw [FinAutomaton.isUniversal_iff.1 badUnivSafetyNFA_isUniversal]; trivial
    obtain ⟨q, hq, _⟩ := hacc [a0, a0] hL
    obtain ⟨p, hp, hstep⟩ := hσstep [a0] a0 q hq
    obtain ⟨s, hs, hstep0⟩ := hσstep [] a0 p hp
    rw [hσ0, Finset.mem_singleton] at hs; subst hs
    rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start] at hstep0
    rw [EncNFA.mem_toFinAutomaton_step] at hstep
    rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
    change pv < 4 at hpv; change qv < 4 at hqv
    interval_cases pv
    · simp [badUnivSafetyNFA] at hstep0
    · exact hp
    · interval_cases qv <;> simp [badUnivSafetyNFA] at hstep
    · simp [badUnivSafetyNFA] at hstep0
  have h2 : q2 ∈ σ [a0] := by
    have hL : [a0, a1] ∈
        (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).language := by
      rw [FinAutomaton.isUniversal_iff.1 badUnivSafetyNFA_isUniversal]; trivial
    obtain ⟨q, hq, _⟩ := hacc [a0, a1] hL
    obtain ⟨p, hp, hstep⟩ := hσstep [a0] a1 q hq
    obtain ⟨s, hs, hstep0⟩ := hσstep [] a0 p hp
    rw [hσ0, Finset.mem_singleton] at hs; subst hs
    rw [EncNFA.mem_toFinAutomaton_step, EncNFA.toFinAutomaton_start] at hstep0
    rw [EncNFA.mem_toFinAutomaton_step] at hstep
    rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
    change pv < 4 at hpv; change qv < 4 at hqv
    interval_cases pv
    · simp [badUnivSafetyNFA] at hstep0
    · interval_cases qv <;> simp [badUnivSafetyNFA] at hstep
    · exact hp
    · simp [badUnivSafetyNFA] at hstep0
  have hne : q1 ≠ q2 := by decide
  have hpair : ({q1, q2} : Finset _).card ≤ (σ [a0]).card :=
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  rw [Finset.card_pair hne] at hpair
  have := hσcard [a0]
  omega

theorem badUnivSafetyNFA_not_widthNoDupLe_one :
    ¬ (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).WidthNoDupLe 1 := by
  intro h
  exact badUnivSafetyNFA_not_widthLe_one (h.widthLe (by decide))

theorem badUnivSafetyNFA_mem_omegaLanguage_safety
    (w : ωSequence (Fin badUnivSafetyNFA.numAlpha)) :
    w ∈ (badUnivSafetyNFA.toFinAutomaton badUnivSafetyNFA_wellFormed).omegaLanguage safetyCond := by
  let q0 : Fin badUnivSafetyNFA.numStates := ⟨0, by decide⟩
  let q1 : Fin badUnivSafetyNFA.numStates := ⟨1, by decide⟩
  let q2 : Fin badUnivSafetyNFA.numStates := ⟨2, by decide⟩
  let q3 : Fin badUnivSafetyNFA.numStates := ⟨3, by decide⟩
  let f : ℕ → Fin badUnivSafetyNFA.numStates := fun
    | 0 => q0
    | 1 => if (w 0).val = 0 then (if (w 1).val = 0 then q1 else q2) else q3
    | _ + 2 => q3
  rw [PointedNA.mem_omegaLanguage_iff]
  refine ⟨⟨f⟩, PointedNA.isRunInf_iff.2 ⟨Fin.ext ?_, fun i => ?_⟩, safetyCond_iff.2 trivial⟩
  · change (f 0).val = _
    rw [EncNFA.toFinAutomaton_start]
    rfl
  · rw [EncNFA.mem_toFinAutomaton_step]
    cases i with
    | zero =>
      have ha0 : (w 0).val < 2 := (w 0).isLt
      have ha1 : (w 1).val < 2 := (w 1).isLt
      change ((f 0).val, (w 0).val, (f 1).val) ∈ badUnivSafetyNFA.trans
      simp only [f, q0, q1, q2, q3]
      interval_cases h0 : (w 0).val
      · interval_cases h1 : (w 1).val <;> simp [badUnivSafetyNFA]
      · simp [badUnivSafetyNFA]
    | succ j =>
      cases j with
      | zero =>
        have ha0 : (w 0).val < 2 := (w 0).isLt
        have ha1 : (w 1).val < 2 := (w 1).isLt
        change ((f 1).val, (w 1).val, (f 2).val) ∈ badUnivSafetyNFA.trans
        simp only [f, q1, q2, q3]
        interval_cases h0 : (w 0).val <;> interval_cases h1 : (w 1).val <;>
          simp [badUnivSafetyNFA]
      | succ k =>
        have hak : (w (k + 2)).val < 2 := (w (k + 2)).isLt
        change ((f (k + 2)).val, (w (k + 2)).val, (f (k + 3)).val) ∈ badUnivSafetyNFA.trans
        simp only [f, q3]
        interval_cases hk : (w (k + 2)).val <;> simp [badUnivSafetyNFA]

/-! ### Polynomial-Time Concrete Encoding of `redAutomaton I` -/

/-- Total variable count `|V|` read from `I.initVal.length`. -/
@[expose] def gcNv (I : GcInstance) : ℕ := I.initVal.length
/-- Clamped Player-0 variable count `min |V| |X₀|`. -/
@[expose] def gcN0 (I : GcInstance) : ℕ := min I.initVal.length I.numVars0
/-- Clamped Player-1 variable count `min |V| |X₁|`. -/
@[expose] def gcN1 (I : GcInstance) : ℕ := min I.initVal.length I.numVars1
/-- Number of clauses `m` in `I`. -/
@[expose] def gcM (I : GcInstance) : ℕ := I.clauses.length
/-- Number of non-sink states in component `B`. -/
@[expose] def gcRedNumB (I : GcInstance) : ℕ := 1 + 2 * gcNv I
/-- Number of non-sink states in component `C`. -/
@[expose] def gcRedNumC (I : GcInstance) : ℕ := gcN1 I + gcM I + 7
/-- Total state count `1 + |B| · |C|` of the encoded reduction automaton. -/
@[expose] def gcRedNumStates (I : GcInstance) : ℕ := 1 + gcRedNumB I * gcRedNumC I
/-- Alphabet size `5|V| + 2|X₁| + m + 2` of the encoded reduction automaton. -/
@[expose] def gcRedNumAlpha (I : GcInstance) : ℕ := 5 * gcNv I + 2 * gcN1 I + gcM I + 2

theorem gcDims_eq_of_wf {I : GcInstance} (hwf : I.WellFormed) :
    gcNv I = I.numVars ∧ gcN0 I = I.numVars0 ∧ gcN1 I = I.numVars1 ∧ gcM I = I.clauses.length := by
  have hlen : I.initVal.length = I.numVars := ((GcInstance.wellFormed_iff I).1 hwf).1
  have hnv : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
  refine ⟨hlen, ?_, ?_, rfl⟩
  · unfold gcN0; rw [hlen]; exact Nat.min_eq_right (by omega)
  · unfold gcN1; rw [hlen]; exact Nat.min_eq_right (by omega)

/-- Executable copy of `gcClauseHasLit` for polynomial-time certificates. -/
@[expose] def clauseHasLitExec (c : GcClause) (v : ℕ) (b : Bool) : Bool :=
  (c.1.1 == (v, b)) || (c.1.2 == (v, b)) || (c.2.1 == (v, b)) || (c.2.2 == (v, b))

theorem clauseHasLitExec_eq (c : GcClause) (v : ℕ) (b : Bool) :
    clauseHasLitExec c v b = gcClauseHasLit c v b := by
  apply Bool.eq_iff_iff.2
  rw [gcClauseHasLit_eq_true_iff]
  simp only [clauseHasLitExec, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Executable transition of `C` returning `qc' < gcRedNumC I`, or `gcRedNumC I` for the sink. -/
@[expose] def redStartLoopCNat (I : GcInstance) (a : ℕ) : ℕ :=
  let nv := gcNv I; let n1 := gcN1 I; let nC := gcRedNumC I
  if decide (0 < n1) then
    if decide (2 + 2 * nv ≤ a) && decide (a < 2 + 2 * nv + 2 * n1) then 6 else nC
  else if decide (a = 1) then 6 + n1 else nC

/-- Executable full transition function of component `C` on natural-number indices. -/
@[expose] def redStepCNat (I : GcInstance) (qc a : ℕ) : ℕ :=
  let nv := gcNv I; let n1 := gcN1 I; let m := gcM I; let nC := gcRedNumC I
  if decide (qc = 0) then
    if decide (a = 0) then 1 else nC
  else if decide (qc = 1) then
    if decide (2 + 2 * nv + 2 * n1 ≤ a) && decide (a < 2 + 4 * nv + 2 * n1) then 2 else nC
  else if decide (qc = 2) then
    if decide (2 + 4 * nv + 2 * n1 + m ≤ a) && decide (a < 2 + 5 * nv + 2 * n1 + m) then 5
    else redStartLoopCNat I a
  else if decide (qc = 3) then
    if decide (2 + 4 * nv + 2 * n1 + m ≤ a) && decide (a < 2 + 5 * nv + 2 * n1 + m) then 4
    else if decide (2 + 4 * nv + 2 * n1 ≤ a) && decide (a < 2 + 4 * nv + 2 * n1 + m) then 5
    else redStartLoopCNat I a
  else if decide (qc = 4) then
    if decide (2 + 4 * nv + 2 * n1 ≤ a) && decide (a < 2 + 4 * nv + 2 * n1 + m) then 5
    else redStartLoopCNat I a
  else if decide (qc < 5 + n1) then
    if decide (2 + 2 * nv ≤ a) && decide (a < 2 + 2 * nv + 2 * n1) then qc + 1 else nC
  else if decide (qc = 5 + n1) then
    if decide (a = 1) then 6 + n1 else nC
  else if decide (qc < 6 + n1 + m) then
    let c := I.clauses.getD (qc - (6 + n1)) default
    if (List.range nv).any fun v =>
        (decide (a = 2 + 2 * v) && clauseHasLitExec c v false) ||
        (decide (a = 2 + 2 * v + 1) && clauseHasLitExec c v true) then
      qc + 1
    else nC
  else if decide (qc = 6 + n1 + m) then
    if decide (a = 0) then 3 else nC
  else nC

/-- Whether `none ∈ redStepB I (.lit v b) a` (on indexed `v`, `b`, `a`). -/
@[expose] def redStepBToSinkLit (I : GcInstance) (v : ℕ) (b : Bool) (a : ℕ) : Bool :=
  let nv := gcNv I
  let n1 := gcN1 I
  let m := gcM I
  decide (a = 2 + 2 * nv + 2 * n1 + 2 * v + b.toNat) ||
  decide (a = 2 + 2 * v + (!b).toNat) ||
  decide (a = 2 + 4 * nv + 2 * n1 + m + v) ||
  (List.range m).any fun i =>
    decide (a = 2 + 4 * nv + 2 * n1 + i) &&
      clauseHasLitExec (I.clauses.getD i default) v b

/-- Whether `none ∈ redStepB I qb a` (on indexed `qb`, `a`). -/
@[expose] def redStepBToSink (I : GcInstance) (qb a : ℕ) : Bool :=
  (List.range (gcNv I)).any fun v =>
    (decide (qb = 1 + 2 * v) && redStepBToSinkLit I v false a) ||
    (decide (qb = 1 + 2 * v + 1) && redStepBToSinkLit I v true a)

/-- Whether `some qb' ∈ redStepB I (.lit v b) a` (on indexed `v`, `b`, `a`, `qb'`). -/
@[expose] def redStepBToNonSinkLit (I : GcInstance) (v : ℕ) (b : Bool) (a qb' : ℕ) : Bool :=
  let nv := gcNv I
  let n0 := gcN0 I
  let n1 := gcN1 I
  let qb := 1 + 2 * v + b.toNat
  if decide (2 + 2 * nv + 2 * n1 ≤ a) && decide (a < 2 + 4 * nv + 2 * n1) then
    !decide (a = 2 + 2 * nv + 2 * n1 + 2 * v + b.toNat) &&
      decide (qb' = 1 + 2 * v + (bitAt I.initVal v).toNat)
  else if decide (2 + 2 * nv ≤ a) && decide (a < 2 + 2 * nv + 2 * n1) then
    if decide (n0 ≤ v) && decide (v < n0 + n1) && decide (a = 2 + 2 * nv + 2 * (v - n0)) then
      decide (qb' = 1 + 2 * v)
    else if decide (n0 ≤ v) && decide (v < n0 + n1) &&
        decide (a = 2 + 2 * nv + 2 * (v - n0) + 1) then
      decide (qb' = 1 + 2 * v + 1)
    else
      decide (qb' = qb)
  else if decide (a = 1) then
    if decide (v = n0 + n1) then decide (qb' = 1 + 2 * v + 1) else decide (qb' = qb)
  else if decide (a = 0) then
    if decide (v < n0) then decide (qb' = 1 + 2 * v) || decide (qb' = 1 + 2 * v + 1)
    else if decide (v < n0 + n1) then decide (qb' = qb)
    else decide (qb' = 1 + 2 * v)
  else if decide (2 ≤ a) && decide (a < 2 + 2 * nv) then
    !decide (a = 2 + 2 * v + (!b).toNat) && decide (qb' = qb)
  else false

/-- Whether `some qb' ∈ redStepB I qb a` (on indexed `qb`, `a`, `qb'`). -/
@[expose] def redStepBToNonSink (I : GcInstance) (qb a qb' : ℕ) : Bool :=
  if decide (qb = 0) then
    decide (a = 0) && decide (1 ≤ qb') && decide (qb' < 1 + 2 * gcNv I)
  else
    (List.range (gcNv I)).any fun v =>
      (decide (qb = 1 + 2 * v) && redStepBToNonSinkLit I v false a qb') ||
      (decide (qb = 1 + 2 * v + 1) && redStepBToNonSinkLit I v true a qb')

/-- Concrete transition list of `redAutomaton I`. -/
@[expose] def gcRedTrans (I : GcInstance) : List (ℕ × ℕ × ℕ) :=
  let nB := gcRedNumB I
  let nC := gcRedNumC I
  let nAlpha := gcRedNumAlpha I
  (List.range nAlpha).map (fun a => (0, a, 0)) ++
    (List.range nB).flatMap fun qb =>
      (List.range nC).flatMap fun qc =>
        (List.range nAlpha).flatMap fun a =>
          let p := 1 + qb * nC + qc
          let qc' := redStepCNat I qc a
          if decide (qc' < nC) then
            (if redStepBToSink I qb a then [(p, a, 0)] else []) ++
              ((List.range nB).filter fun qb' => redStepBToNonSink I qb a qb').map
                fun qb' => (p, a, 1 + qb' * nC + qc')
          else
            [(p, a, 0)]

/-- Concrete `EncNFA` encoding of the reduction automaton `redAutomaton I` (`arXiv:1811.00483`,
Section 6.2). -/
@[expose] def gcToEncNFA (I : GcInstance) : EncNFA where
  numStates := gcRedNumStates I
  numAlpha := gcRedNumAlpha I
  start := 1
  trans := gcRedTrans I
  accept := List.range (gcRedNumStates I)

/-- Polynomial-time reduction from `GcProblem` to `WidthProblem` / `UnivSafetyWidthProblem`
(`arXiv:1811.00483`, Section 6.2–6.3). -/
@[expose] def gcToWidthInstance (I : GcInstance) : EncNFA × ℕ :=
  if I.wellFormedBool then (gcToEncNFA I, I.initVal.length) else (badUnivSafetyNFA, 1)

theorem gcToWidthInstance_of_wellFormed {I : GcInstance} (hwf : I.WellFormed) :
    gcToWidthInstance I = (gcToEncNFA I, I.numVars) := by
  have hwfB : I.wellFormedBool = true := (GcInstance.wellFormedBool_eq_true_iff I).2 hwf
  simp [gcToWidthInstance, hwfB, ((GcInstance.wellFormed_iff I).1 hwf).1]

theorem gcToWidthInstance_of_not_wellFormed {I : GcInstance} (hwf : ¬ I.WellFormed) :
    gcToWidthInstance I = (badUnivSafetyNFA, 1) := by
  have hwfB : I.wellFormedBool = false := by
    cases h : I.wellFormedBool
    · rfl
    · exact absurd ((GcInstance.wellFormedBool_eq_true_iff I).1 h) hwf
  simp [gcToWidthInstance, hwfB]

/-! ### Isomorphism `redAutomaton I ≃ (gcToEncNFA I).toFinAutomaton` -/

private def redStateBIdx {I : GcInstance} : RedStateBNT I → ℕ
  | .init => 0
  | .lit v b => 1 + 2 * v.val + b.toNat

private def redStateCIdx {I : GcInstance} : RedStateCNT I → ℕ
  | .start => 0
  | .afterInitA => 1
  | .initP1 => 2
  | .p0CheckV => 3
  | .p0CheckC => 4
  | .p1F s => 5 + s.val
  | .p1Val s => 6 + I.numVars1 + s.val

private def redStateAIdx {I : GcInstance} : RedStateA I → ℕ
  | none => 0
  | some (qb, qc) => 1 + redStateBIdx qb * (I.numVars1 + I.clauses.length + 7) + redStateCIdx qc

private def redAlphaIdx {I : GcInstance} : RedAlpha I → ℕ
  | .a => 0
  | .ft => 1
  | .aLit v b => 2 + 2 * v.val + b.toNat
  | .f1 j b => 2 + 2 * I.numVars + 2 * j.val + b.toNat
  | .dLit v b => 2 + 2 * I.numVars + 2 * I.numVars1 + 2 * v.val + b.toNat
  | .cClause i => 2 + 4 * I.numVars + 2 * I.numVars1 + i.val
  | .eVar v => 2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length + v.val

private theorem redStateBIdx_lt {I : GcInstance} (hwf : I.WellFormed) (qb : RedStateBNT I) :
    redStateBIdx qb < gcRedNumB I := by
  have ⟨hnv, _, _, _⟩ := gcDims_eq_of_wf hwf
  cases qb with
  | init => simp [redStateBIdx, gcRedNumB]
  | lit v b =>
    have hv := v.isLt
    cases b <;>
      simp only [redStateBIdx, gcRedNumB, hnv, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem redStateCIdx_lt {I : GcInstance} (hwf : I.WellFormed) (qc : RedStateCNT I) :
    redStateCIdx qc < gcRedNumC I := by
  have ⟨_, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  cases qc with
  | start | afterInitA | initP1 | p0CheckV | p0CheckC =>
    simp only [redStateCIdx, gcRedNumC, hn1, hm]; omega
  | p1F s | p1Val s =>
    have hs := s.isLt; simp only [redStateCIdx, gcRedNumC, hn1, hm]; omega

private theorem redStateAIdx_lt {I : GcInstance} (hwf : I.WellFormed) (q : RedStateA I) :
    redStateAIdx q < gcRedNumStates I := by
  have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  cases q with
  | none => simp [redStateAIdx, gcRedNumStates]
  | some p =>
    rcases p with ⟨qb, qc⟩
    have hb := redStateBIdx_lt hwf qb
    have hc := redStateCIdx_lt hwf qc
    have hCeq : gcRedNumC I = I.numVars1 + I.clauses.length + 7 := by
      simp [gcRedNumC, hn1, hm]
    simp only [redStateAIdx, gcRedNumStates, ← hCeq]
    nlinarith

private theorem redAlphaIdx_lt {I : GcInstance} (hwf : I.WellFormed) (x : RedAlpha I) :
    redAlphaIdx x < gcRedNumAlpha I := by
  have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  cases x with
  | a | ft => simp only [redAlphaIdx, gcRedNumAlpha, hnv, hn1, hm]; omega
  | aLit v b | dLit v b =>
    have hv := v.isLt; have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [redAlphaIdx, gcRedNumAlpha, hnv, hn1, hm]; omega
  | f1 j b =>
    have hj := j.isLt; have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [redAlphaIdx, gcRedNumAlpha, hnv, hn1, hm]; omega
  | cClause i =>
    have hi := i.isLt; simp only [redAlphaIdx, gcRedNumAlpha, hnv, hn1, hm]; omega
  | eVar v =>
    have hv := v.isLt; simp only [redAlphaIdx, gcRedNumAlpha, hnv, hn1, hm]; omega

private theorem redStateBIdx_inj {I : GcInstance} : Function.Injective (@redStateBIdx I) := by
  intro q1 q2 h
  cases q1 with
  | init =>
    cases q2 with
    | init => rfl
    | lit v b => simp [redStateBIdx] at h; omega
  | lit v1 b1 =>
    cases q2 with
    | init => simp [redStateBIdx] at h
    | lit v2 b2 =>
      simp only [redStateBIdx] at h
      cases b1 <;> cases b2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
      · exact congrArg (fun v => RedStateBNT.lit v false) (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg (fun v => RedStateBNT.lit v true) (Fin.ext (by omega))

private theorem redStateCIdx_inj {I : GcInstance} : Function.Injective (@redStateCIdx I) := by
  intro q1 q2 h
  cases q1 with
  | start | afterInitA | initP1 | p0CheckV | p0CheckC =>
    cases q2 <;> simp only [redStateCIdx] at h <;> first | rfl | omega
  | p1F s1 =>
    have hs1 := s1.isLt
    cases q2 with
    | start | afterInitA | initP1 | p0CheckV | p0CheckC => simp only [redStateCIdx] at h; omega
    | p1F s2 => simp only [redStateCIdx] at h; exact congrArg RedStateCNT.p1F (Fin.ext (by omega))
    | p1Val s2 => simp only [redStateCIdx] at h; omega
  | p1Val s1 =>
    cases q2 with
    | start | afterInitA | initP1 | p0CheckV | p0CheckC => simp only [redStateCIdx] at h; omega
    | p1F s2 => have hs2 := s2.isLt; simp only [redStateCIdx] at h; omega
    | p1Val s2 =>
      simp only [redStateCIdx] at h; exact congrArg RedStateCNT.p1Val (Fin.ext (by omega))

private theorem redStateAIdx_inj {I : GcInstance} (hwf : I.WellFormed) :
    Function.Injective (@redStateAIdx I) := by
  have ⟨_, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  have hCeq : gcRedNumC I = I.numVars1 + I.clauses.length + 7 := by simp [gcRedNumC, hn1, hm]
  intro q1 q2 h
  cases q1 with
  | none =>
    cases q2 with
    | none => rfl
    | some p2 => simp [redStateAIdx] at h; omega
  | some p1 =>
    cases q2 with
    | none => simp [redStateAIdx] at h
    | some p2 =>
      rcases p1 with ⟨qb1, qc1⟩; rcases p2 with ⟨qb2, qc2⟩
      simp only [redStateAIdx] at h
      have hc1 := hCeq ▸ redStateCIdx_lt hwf qc1
      have hc2 := hCeq ▸ redStateCIdx_lt hwf qc2
      have hb : redStateBIdx qb1 = redStateBIdx qb2 := by nlinarith
      have hc : redStateCIdx qc1 = redStateCIdx qc2 := by nlinarith
      rw [redStateBIdx_inj hb, redStateCIdx_inj hc]

private theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private theorem redAlphaIdx_mem_aLit_iff {I : GcInstance} (x : RedAlpha I) :
    (2 ≤ redAlphaIdx x ∧ redAlphaIdx x < 2 + 2 * I.numVars) ↔ ∃ v b, x = .aLit v b := by
  cases x with
  | aLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun _ => ⟨v, b, rfl⟩, fun _ => by simp only [redAlphaIdx]; omega⟩
  | a | ft | f1 _ _ | dLit _ _ | cClause _ | eVar _ =>
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩

private theorem redAlphaIdx_mem_f1_iff {I : GcInstance} (x : RedAlpha I) :
    (2 + 2 * I.numVars ≤ redAlphaIdx x ∧ redAlphaIdx x < 2 + 2 * I.numVars + 2 * I.numVars1) ↔
      ∃ j b, x = .f1 j b := by
  cases x with
  | f1 j b =>
    have hj := j.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun _ => ⟨j, b, rfl⟩, fun _ => by simp only [redAlphaIdx]; omega⟩
  | aLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩
  | a | ft | dLit _ _ | cClause _ | eVar _ =>
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩

private theorem redAlphaIdx_mem_dLit_iff {I : GcInstance} (x : RedAlpha I) :
    (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx x ∧
      redAlphaIdx x < 2 + 4 * I.numVars + 2 * I.numVars1) ↔ ∃ v b, x = .dLit v b := by
  cases x with
  | dLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun _ => ⟨v, b, rfl⟩, fun _ => by simp only [redAlphaIdx]; omega⟩
  | aLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩
  | f1 j b =>
    have hj := j.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩
  | a | ft | cClause _ | eVar _ =>
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, _, h⟩ => by cases h⟩

private theorem redAlphaIdx_mem_cClause_iff {I : GcInstance} (x : RedAlpha I) :
    (2 + 4 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx x ∧
      redAlphaIdx x < 2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length) ↔
      ∃ i, x = .cClause i := by
  cases x with
  | cClause i =>
    have hi := i.isLt
    exact ⟨fun _ => ⟨i, rfl⟩, fun _ => by simp only [redAlphaIdx]; omega⟩
  | aLit v b | dLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩
  | f1 j b =>
    have hj := j.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩
  | a | ft | eVar _ =>
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩

private theorem redAlphaIdx_mem_eVar_iff {I : GcInstance} (x : RedAlpha I) :
    (2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length ≤ redAlphaIdx x ∧
      redAlphaIdx x < 2 + 5 * I.numVars + 2 * I.numVars1 + I.clauses.length) ↔
      ∃ v, x = .eVar v := by
  cases x with
  | eVar v =>
    have hv := v.isLt
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => by simp only [redAlphaIdx]; omega⟩
  | aLit v b | dLit v b =>
    have hv := v.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩
  | f1 j b =>
    have hj := j.isLt; have hb := bool_toNat_le_one b
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩
  | cClause i =>
    have hi := i.isLt
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩
  | a | ft =>
    exact ⟨fun h => by simp only [redAlphaIdx] at h; omega, fun ⟨_, h⟩ => by cases h⟩

private theorem redAlphaIdx_eq_zero_iff {I : GcInstance} (x : RedAlpha I) :
    redAlphaIdx x = 0 ↔ x = .a := by
  cases x <;> simp [redAlphaIdx]

private theorem redAlphaIdx_eq_one_iff {I : GcInstance} (x : RedAlpha I) :
    redAlphaIdx x = 1 ↔ x = .ft := by
  cases x <;> simp [redAlphaIdx] <;> omega

private theorem redAlphaIdx_inj {I : GcInstance} : Function.Injective (@redAlphaIdx I) := by
  intro x1 x2 h
  cases x1 with
  | a => exact ((redAlphaIdx_eq_zero_iff x2).1 h.symm).symm
  | ft => exact ((redAlphaIdx_eq_one_iff x2).1 h.symm).symm
  | aLit v1 b1 =>
    have hmem : 2 ≤ redAlphaIdx x2 ∧ redAlphaIdx x2 < 2 + 2 * I.numVars := by
      rw [← h]; exact (redAlphaIdx_mem_aLit_iff (.aLit v1 b1)).2 ⟨v1, b1, rfl⟩
    obtain ⟨v2, b2, rfl⟩ := (redAlphaIdx_mem_aLit_iff x2).1 hmem
    simp only [redAlphaIdx] at h
    cases b1 <;> cases b2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
    · exact congrArg (fun v => RedAlpha.aLit v false) (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg (fun v => RedAlpha.aLit v true) (Fin.ext (by omega))
  | f1 j1 b1 =>
    have hmem : 2 + 2 * I.numVars ≤ redAlphaIdx x2 ∧
        redAlphaIdx x2 < 2 + 2 * I.numVars + 2 * I.numVars1 := by
      rw [← h]; exact (redAlphaIdx_mem_f1_iff (.f1 j1 b1)).2 ⟨j1, b1, rfl⟩
    obtain ⟨j2, b2, rfl⟩ := (redAlphaIdx_mem_f1_iff x2).1 hmem
    simp only [redAlphaIdx] at h
    cases b1 <;> cases b2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
    · exact congrArg (fun j => RedAlpha.f1 j false) (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg (fun j => RedAlpha.f1 j true) (Fin.ext (by omega))
  | dLit v1 b1 =>
    have hmem : 2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx x2 ∧
        redAlphaIdx x2 < 2 + 4 * I.numVars + 2 * I.numVars1 := by
      rw [← h]; exact (redAlphaIdx_mem_dLit_iff (.dLit v1 b1)).2 ⟨v1, b1, rfl⟩
    obtain ⟨v2, b2, rfl⟩ := (redAlphaIdx_mem_dLit_iff x2).1 hmem
    simp only [redAlphaIdx] at h
    cases b1 <;> cases b2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
    · exact congrArg (fun v => RedAlpha.dLit v false) (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg (fun v => RedAlpha.dLit v true) (Fin.ext (by omega))
  | cClause i1 =>
    have hmem : 2 + 4 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx x2 ∧
        redAlphaIdx x2 < 2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length := by
      rw [← h]; exact (redAlphaIdx_mem_cClause_iff (.cClause i1)).2 ⟨i1, rfl⟩
    obtain ⟨i2, rfl⟩ := (redAlphaIdx_mem_cClause_iff x2).1 hmem
    simp only [redAlphaIdx] at h
    exact congrArg RedAlpha.cClause (Fin.ext (by omega))
  | eVar v1 =>
    have hmem : 2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length ≤ redAlphaIdx x2 ∧
        redAlphaIdx x2 < 2 + 5 * I.numVars + 2 * I.numVars1 + I.clauses.length := by
      rw [← h]; exact (redAlphaIdx_mem_eVar_iff (.eVar v1)).2 ⟨v1, rfl⟩
    obtain ⟨v2, rfl⟩ := (redAlphaIdx_mem_eVar_iff x2).1 hmem
    simp only [redAlphaIdx] at h
    exact congrArg RedAlpha.eVar (Fin.ext (by omega))

private theorem redStateA_card {I : GcInstance} (hwf : I.WellFormed) :
    Fintype.card (RedStateA I) = gcRedNumStates I := by
  have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  have hB : Fintype.card (RedStateBNT I) = gcRedNumB I := by
    rw [show Fintype.card (RedStateBNT I) = Fintype.card (Unit ⊕ (Fin I.numVars × Bool)) from
      Fintype.card_congr
        { toFun := fun | .init => .inl () | .lit v b => .inr (v, b)
          invFun := fun | .inl () => .init | .inr (v, b) => .lit v b
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun x => by rcases x with ⟨⟩ | ⟨v, b⟩ <;> rfl }]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, gcRedNumB, hnv]
    omega
  have hC : Fintype.card (RedStateCNT I) = gcRedNumC I := by
    rw [show Fintype.card (RedStateCNT I) =
        Fintype.card (Fin 5 ⊕ (Fin (I.numVars1 + 1) ⊕ Fin (I.clauses.length + 1))) from
      Fintype.card_congr
        { toFun := fun
            | .start => .inl 0 | .afterInitA => .inl 1 | .initP1 => .inl 2
            | .p0CheckV => .inl 3 | .p0CheckC => .inl 4
            | .p1F s => .inr (.inl s) | .p1Val s => .inr (.inr s)
          invFun := fun
            | .inl 0 => .start | .inl 1 => .afterInitA | .inl 2 => .initP1
            | .inl 3 => .p0CheckV | .inl 4 => .p0CheckC
            | .inr (.inl s) => .p1F s | .inr (.inr s) => .p1Val s
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun x => by
            rcases x with i | (s | s)
            · fin_cases i <;> rfl
            · rfl
            · rfl }]
    simp only [Fintype.card_sum, Fintype.card_fin, gcRedNumC, hn1, hm]
    omega
  change Fintype.card (Option (RedStateBNT I × RedStateCNT I)) = gcRedNumStates I
  simp only [Fintype.card_option, Fintype.card_prod, hB, hC, gcRedNumStates]
  omega

private theorem redStepCNat_eq {I : GcInstance} (hwf : I.WellFormed)
    (qc : RedStateCNT I) (x : RedAlpha I) :
    redStepCNat I (redStateCIdx qc) (redAlphaIdx x) =
      match redStepC I qc x with
      | none => gcRedNumC I
      | some qc' => redStateCIdx qc' := by
  have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  have hf1 : ∀ y : RedAlpha I,
      (decide (2 + 2 * I.numVars ≤ redAlphaIdx y) &&
        decide (redAlphaIdx y < 2 + 2 * I.numVars + 2 * I.numVars1)) = true ↔
      ∃ j b, y = .f1 j b := fun y => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_f1_iff]
  have hdLit : ∀ y : RedAlpha I,
      (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx y) &&
        decide (redAlphaIdx y < 2 + 4 * I.numVars + 2 * I.numVars1)) = true ↔
      ∃ v b, y = .dLit v b := fun y => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_dLit_iff]
  have hcCl : ∀ y : RedAlpha I,
      (decide (2 + 4 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx y) &&
        decide (redAlphaIdx y < 2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length)) = true ↔
      ∃ i, y = .cClause i := fun y => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_cClause_iff]
  have heVar : ∀ y : RedAlpha I,
      (decide (2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length ≤ redAlphaIdx y) &&
        decide (redAlphaIdx y <
          2 + 5 * I.numVars + 2 * I.numVars1 + I.clauses.length)) = true ↔
      ∃ v, y = .eVar v := fun y => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_eVar_iff]
  have hloop : ∀ y : RedAlpha I, redStartLoopCNat I (redAlphaIdx y) =
      match redStartLoopC I y with
      | none => gcRedNumC I
      | some qc' => redStateCIdx qc' := by
    intro y
    unfold redStartLoopCNat
    simp only [hnv, hn1]
    by_cases h0 : 0 < I.numVars1
    · rw [redStartLoopC_of_pos I h0]
      simp only [h0, decide_true, ↓reduceIte]
      split_ifs with h
      · obtain ⟨j, b, rfl⟩ := (hf1 y).1 h; simp [redStateCIdx]
      · cases y with
        | f1 j b => exact absurd ((hf1 _).2 ⟨j, b, rfl⟩) h
        | a | ft | aLit _ _ | dLit _ _ | cClause _ | eVar _ => rfl
    · rw [redStartLoopC_of_zero I h0]
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · obtain rfl := (redAlphaIdx_eq_one_iff y).1 (of_decide_eq_true h)
        simp [redStateCIdx]
      · cases y with
        | ft => exact absurd (decide_eq_true ((redAlphaIdx_eq_one_iff .ft).2 rfl)) h
        | a | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ | eVar _ => rfl
  cases qc with
  | start =>
    rw [redStepC_start]; unfold redStepCNat
    simp only [redStateCIdx, decide_true, ↓reduceIte]
    split_ifs with h
    · obtain rfl := (redAlphaIdx_eq_zero_iff x).1 (of_decide_eq_true h); rfl
    · cases x with
      | a => exact absurd (decide_eq_true ((redAlphaIdx_eq_zero_iff .a).2 rfl)) h
      | ft | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ | eVar _ => rfl
  | afterInitA =>
    rw [redStepC_afterInitA]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1, show (1 : ℕ) ≠ 0 by decide, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · obtain ⟨v, b, rfl⟩ := (hdLit x).1 h; rfl
    · cases x with
      | dLit v b => exact absurd ((hdLit _).2 ⟨v, b, rfl⟩) h
      | a | ft | aLit _ _ | f1 _ _ | cClause _ | eVar _ => rfl
  | initP1 =>
    rw [redStepC_initP1]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1, hm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · obtain ⟨v, rfl⟩ := (heVar x).1 h; simp
    · cases x with
      | eVar v => exact absurd ((heVar _).2 ⟨v, rfl⟩) h
      | a | ft | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ => exact hloop _
  | p0CheckV =>
    rw [redStepC_p0CheckV]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1, hm, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · obtain ⟨v, rfl⟩ := (heVar x).1 h1; rfl
    · obtain ⟨i, rfl⟩ := (hcCl x).1 h2; simp
    · cases x with
      | eVar v => exact absurd ((heVar _).2 ⟨v, rfl⟩) h1
      | cClause i => exact absurd ((hcCl _).2 ⟨i, rfl⟩) h2
      | a | ft | aLit _ _ | f1 _ _ | dLit _ _ => exact hloop _
  | p0CheckC =>
    rw [redStepC_p0CheckC]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1, hm, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · obtain ⟨i, rfl⟩ := (hcCl x).1 h; simp
    · cases x with
      | cClause i => exact absurd ((hcCl _).2 ⟨i, rfl⟩) h
      | a | ft | aLit _ _ | f1 _ _ | dLit _ _ | eVar _ => exact hloop _
  | p1F s =>
    rw [redStepC_p1F]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1]
    have hs := s.isLt
    by_cases hlt : s.val < I.numVars1
    · have h1 : 5 + s.val ≠ 0 ∧ 5 + s.val ≠ 1 ∧ 5 + s.val ≠ 2 ∧ 5 + s.val ≠ 3 ∧
          5 + s.val ≠ 4 ∧ 5 + s.val < 5 + I.numVars1 := by omega
      simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, hlt,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      split_ifs with h
      · obtain ⟨j, b, rfl⟩ := (hf1 x).1 h; simp; omega
      · cases x with
        | f1 j b => exact absurd ((hf1 _).2 ⟨j, b, rfl⟩) h
        | a | ft | aLit _ _ | dLit _ _ | cClause _ | eVar _ => rfl
    · have h1 : 5 + s.val ≠ 0 ∧ 5 + s.val ≠ 1 ∧ 5 + s.val ≠ 2 ∧ 5 + s.val ≠ 3 ∧
          5 + s.val ≠ 4 ∧ ¬(5 + s.val < 5 + I.numVars1) ∧ 5 + s.val = 5 + I.numVars1 := by omega
      simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, hlt,
        decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      simp only [h1.2.2.2.2.2.2, decide_true, ↓reduceIte]
      split_ifs with h
      · obtain rfl := (redAlphaIdx_eq_one_iff x).1 (of_decide_eq_true h); simp
      · cases x with
        | ft => exact absurd (decide_eq_true ((redAlphaIdx_eq_one_iff .ft).2 rfl)) h
        | a | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ | eVar _ => rfl
  | p1Val s =>
    rw [redStepC_p1Val]; unfold redStepCNat
    simp only [redStateCIdx, hnv, hn1, hm]
    have hs := s.isLt
    by_cases hlt : s.val < I.clauses.length
    · have h1 : 6 + I.numVars1 + s.val ≠ 0 ∧ 6 + I.numVars1 + s.val ≠ 1 ∧
          6 + I.numVars1 + s.val ≠ 2 ∧ 6 + I.numVars1 + s.val ≠ 3 ∧
          6 + I.numVars1 + s.val ≠ 4 ∧ ¬(6 + I.numVars1 + s.val < 5 + I.numVars1) ∧
          6 + I.numVars1 + s.val ≠ 5 + I.numVars1 ∧
          6 + I.numVars1 + s.val < 6 + I.numVars1 + I.clauses.length := by omega
      simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, hlt, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      have hsub : 6 + I.numVars1 + s.val - (6 + I.numVars1) = s.val := by omega
      have hget : I.clauses.getD (6 + I.numVars1 + s.val - (6 + I.numVars1)) default =
          I.clauses[s.val] := by rw [hsub, List.getD_eq_getElem _ _ hlt]
      rw [hget]
      have hany_iff : ((List.range I.numVars).any fun v' =>
          (decide (redAlphaIdx x = 2 + 2 * v') &&
            clauseHasLitExec I.clauses[s.val] v' false) ||
          (decide (redAlphaIdx x = 2 + 2 * v' + 1) &&
            clauseHasLitExec I.clauses[s.val] v' true)) = true ↔
          ∃ v b, x = .aLit v b ∧ gcClauseHasLit I.clauses[s.val] v.val b = true := by
        simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, clauseHasLitExec_eq]
        constructor
        · rintro ⟨v', hv', ⟨heq, hcl⟩ | ⟨heq, hcl⟩⟩
          · have hmem : 2 ≤ redAlphaIdx x ∧ redAlphaIdx x < 2 + 2 * I.numVars := by omega
            obtain ⟨v, b, rfl⟩ := (redAlphaIdx_mem_aLit_iff x).1 hmem
            simp only [redAlphaIdx] at heq
            cases b
            · simp only [Bool.toNat_false] at heq
              have hvEq : v' = v.val := by omega
              exact ⟨v, false, rfl, hvEq ▸ hcl⟩
            · simp only [Bool.toNat_true] at heq; omega
          · have hmem : 2 ≤ redAlphaIdx x ∧ redAlphaIdx x < 2 + 2 * I.numVars := by omega
            obtain ⟨v, b, rfl⟩ := (redAlphaIdx_mem_aLit_iff x).1 hmem
            simp only [redAlphaIdx] at heq
            cases b
            · simp only [Bool.toNat_false] at heq; omega
            · simp only [Bool.toNat_true] at heq
              have hvEq : v' = v.val := by omega
              exact ⟨v, true, rfl, hvEq ▸ hcl⟩
        · rintro ⟨v, b, rfl, hcl⟩
          refine ⟨v.val, v.isLt, ?_⟩
          cases b
          · exact Or.inl ⟨by simp [redAlphaIdx], hcl⟩
          · exact Or.inr ⟨by simp [redAlphaIdx], hcl⟩
      split_ifs with h
      · obtain ⟨v, b, rfl, hcl⟩ := hany_iff.1 h
        simp [hcl, Nat.add_assoc]
      · cases x with
        | aLit v b =>
          have hcl : gcClauseHasLit I.clauses[s.val] v.val b = false := by
            rw [Bool.eq_false_iff]; intro ht
            exact h (hany_iff.2 ⟨v, b, rfl, ht⟩)
          simp [hcl]
        | a | ft | f1 _ _ | dLit _ _ | cClause _ | eVar _ => rfl
    · have h1 : 6 + I.numVars1 + s.val ≠ 0 ∧ 6 + I.numVars1 + s.val ≠ 1 ∧
          6 + I.numVars1 + s.val ≠ 2 ∧ 6 + I.numVars1 + s.val ≠ 3 ∧
          6 + I.numVars1 + s.val ≠ 4 ∧ ¬(6 + I.numVars1 + s.val < 5 + I.numVars1) ∧
          6 + I.numVars1 + s.val ≠ 5 + I.numVars1 ∧
          ¬(6 + I.numVars1 + s.val < 6 + I.numVars1 + I.clauses.length) ∧
          6 + I.numVars1 + s.val = 6 + I.numVars1 + I.clauses.length := by omega
      simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, hlt, decide_false, Bool.false_eq_true,
        ↓reduceIte, ↓reduceDIte]
      simp only [h1.2.2.2.2.2.2.2.2, decide_true, ↓reduceIte]
      split_ifs with h
      · obtain rfl := (redAlphaIdx_eq_zero_iff x).1 (of_decide_eq_true h); rfl
      · cases x with
        | a => exact absurd (decide_eq_true ((redAlphaIdx_eq_zero_iff .a).2 rfl)) h
        | ft | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ | eVar _ => rfl

private theorem redStepBToSink_iff {I : GcInstance} (hwf : I.WellFormed)
    (qb : RedStateBNT I) (x : RedAlpha I) :
    redStepBToSink I (redStateBIdx qb) (redAlphaIdx x) = true ↔ none ∈ redStepB I qb x := by
  have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
  unfold redStepBToSink
  simp only [hnv, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  cases qb with
  | init =>
    simp only [redStateBIdx]
    constructor
    · rintro ⟨v, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
    · intro h
      cases x with
      | a => rw [redStepB_init_a] at h; rcases h with ⟨_, _, h'⟩; cases h'
      | _ => rw [redStepB_init_of_ne_a I (by simp)] at h; exact h.elim
  | lit v b =>
    simp only [redStateBIdx]
    have hsimp : (∃ v' < I.numVars,
        (1 + 2 * v.val + b.toNat = 1 + 2 * v' ∧
          redStepBToSinkLit I v' false (redAlphaIdx x) = true) ∨
        (1 + 2 * v.val + b.toNat = 1 + 2 * v' + 1 ∧
          redStepBToSinkLit I v' true (redAlphaIdx x) = true)) ↔
        redStepBToSinkLit I v.val b (redAlphaIdx x) = true := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      · constructor
        · rintro ⟨v', _, ⟨heq, hr⟩ | ⟨heq, _⟩⟩
          · have : v' = v.val := by omega
            rwa [← this]
          · omega
        · intro hr; exact ⟨v.val, v.isLt, Or.inl ⟨rfl, hr⟩⟩
      · constructor
        · rintro ⟨v', _, ⟨heq, _⟩ | ⟨heq, hr⟩⟩
          · omega
          · have : v' = v.val := by omega
            rwa [← this]
        · intro hr; exact ⟨v.val, v.isLt, Or.inr ⟨rfl, hr⟩⟩
    rw [hsimp]
    unfold redStepBToSinkLit
    simp only [hnv, hn1, hm, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, clauseHasLitExec_eq]
    have hb_le := bool_toNat_le_one b
    have hnb_le := bool_toNat_le_one (!b)
    cases x with
    | a =>
      simp only [redStepB_lit_a, redAlphaIdx]
      split_ifs <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false] <;>
        push Not <;>
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
    | ft =>
      simp only [redStepB_lit_ft, redAlphaIdx]
      split_ifs <;>
        simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false] <;>
        push Not <;>
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
    | f1 j b' =>
      have hj := j.isLt; have hv := v.isLt; have hb' := bool_toNat_le_one b'
      simp only [redStepB_lit_f1, redAlphaIdx]
      split_ifs <;>
        simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false] <;>
        push Not <;>
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
    | dLit v' b' =>
      have hv := v.isLt; have hv' := v'.isLt; have hb' := bool_toNat_le_one b'
      simp only [redStepB_lit_dLit, redAlphaIdx]
      by_cases heq : v = v' ∧ b = b'
      · rcases heq with ⟨rfl, rfl⟩; simp
      · simp only [heq, ↓reduceIte, Set.mem_singleton_iff, reduceCtorEq, iff_false]
        push Not
        refine ⟨⟨⟨fun h => ?_, by omega⟩, by omega⟩, fun i _ => by omega⟩
        cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
        · exact heq ⟨Fin.ext (by omega), rfl⟩
        · omega
        · omega
        · exact heq ⟨Fin.ext (by omega), rfl⟩
    | aLit v' b' =>
      have hv := v.isLt; have hv' := v'.isLt; have hb' := bool_toNat_le_one b'
      simp only [redStepB_lit_aLit, redAlphaIdx]
      by_cases hvEq : v = v'
      · subst hvEq
        by_cases hbEq : b = b'
        · subst hbEq
          simp only [↓reduceIte, Set.mem_singleton_iff, reduceCtorEq, iff_false]
          push Not
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false,
            Bool.not_true] <;>
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
        · simp only [hbEq, ↓reduceIte, Set.mem_singleton_iff, iff_true]
          left; left; right
          cases b <;> cases b' <;> simp_all
      · simp only [hvEq, ↓reduceIte, Set.mem_singleton_iff, reduceCtorEq, iff_false]
        push Not
        have hval : v.val ≠ v'.val := fun h => hvEq (Fin.ext h)
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
    | eVar v' =>
      have hv := v.isLt; have hv' := v'.isLt
      simp only [redStepB_lit_eVar, redAlphaIdx]
      by_cases hvEq : v = v'
      · subst hvEq; simp
      · simp only [hvEq, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
        push Not
        have hval : v.val ≠ v'.val := fun h => hvEq (Fin.ext h)
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun i _ => by omega⟩
    | cClause i =>
      have hv := v.isLt; have hi := i.isLt
      simp only [redStepB_lit_cClause, redAlphaIdx]
      have hdisj :
          2 + 4 * I.numVars + 2 * I.numVars1 + i.val ≠
            2 + 2 * I.numVars + 2 * I.numVars1 + 2 * v.val + b.toNat ∧
          2 + 4 * I.numVars + 2 * I.numVars1 + i.val ≠ 2 + 2 * v.val + (!b).toNat ∧
          2 + 4 * I.numVars + 2 * I.numVars1 + i.val ≠
            2 + 4 * I.numVars + 2 * I.numVars1 + I.clauses.length + v.val := by omega
      simp only [hdisj.1, hdisj.2.1, hdisj.2.2, or_self, false_or]
      constructor
      · rintro ⟨j, hj, heq, hcl⟩
        have hjEq : j = i.val := by omega
        subst hjEq
        rw [List.getD_eq_getElem _ _ hi] at hcl
        simp [hcl]
      · intro h
        split_ifs at h with hcl
        · refine ⟨i.val, hi, rfl, ?_⟩
          rwa [List.getD_eq_getElem _ _ hi]
        · exact False.elim h

private theorem redStepBToNonSink_iff {I : GcInstance} (hwf : I.WellFormed)
    (qb qb' : RedStateBNT I) (x : RedAlpha I) :
    redStepBToNonSink I (redStateBIdx qb) (redAlphaIdx x) (redStateBIdx qb') = true ↔
      some qb' ∈ redStepB I qb x := by
  have ⟨hnv, hn0, hn1, _⟩ := gcDims_eq_of_wf hwf
  unfold redStepBToNonSink
  simp only [hnv]
  cases qb with
  | init =>
    simp only [redStateBIdx, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    cases x with
    | a =>
      simp only [redAlphaIdx, redStepB_init_a, true_and, Set.mem_ofPred_eq]
      cases qb' with
      | init => simp
      | lit v' b' =>
        have hv' := v'.isLt; have hb' := bool_toNat_le_one b'
        constructor
        · intro _; exact ⟨v', b', rfl⟩
        · intro _; exact ⟨decide_eq_true (by dsimp only; omega),
          decide_eq_true (by dsimp only; omega)⟩
    | ft | aLit _ _ | f1 _ _ | dLit _ _ | cClause _ | eVar _ =>
      rw [redStepB_init_of_ne_a I (by simp)]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, _⟩, _⟩
      simp [redAlphaIdx] at h0
  | lit v b =>
    have hne0 : decide (redStateBIdx (.lit v b) = 0) = false := by simp [redStateBIdx]
    rw [hne0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    have hlit : redStateBIdx (.lit v b) = 1 + 2 * v.val + b.toNat := rfl
    rw [hlit]
    have hsimp : (∃ w < I.numVars,
        (1 + 2 * v.val + b.toNat = 1 + 2 * w ∧
          redStepBToNonSinkLit I w false (redAlphaIdx x) (redStateBIdx qb') = true) ∨
        (1 + 2 * v.val + b.toNat = 1 + 2 * w + 1 ∧
          redStepBToNonSinkLit I w true (redAlphaIdx x) (redStateBIdx qb') = true)) ↔
        redStepBToNonSinkLit I v.val b (redAlphaIdx x) (redStateBIdx qb') = true := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      · constructor
        · rintro ⟨w, _, ⟨heq, hr⟩ | ⟨heq, _⟩⟩
          · have : w = v.val := by omega
            rwa [← this]
          · omega
        · intro hr; exact ⟨v.val, v.isLt, Or.inl ⟨rfl, hr⟩⟩
      · constructor
        · rintro ⟨w, _, ⟨heq, _⟩ | ⟨heq, hr⟩⟩
          · omega
          · have : w = v.val := by omega
            rwa [← this]
        · intro hr; exact ⟨v.val, v.isLt, Or.inr ⟨rfl, hr⟩⟩
    rw [hsimp]
    unfold redStepBToNonSinkLit
    simp only [hnv, hn0, hn1]
    have hinit : bitAt I.initVal v.val = I.initValuation v := by
      rw [bitAt_eq_getD, GcInstance.initValuation_apply]
    have hvlt := v.isLt
    have hnv_eq := I.numVars_eq
    have hbe : ∀ b'' : Bool, redStateBIdx qb' = 1 + 2 * v.val + b''.toNat ↔ qb' = .lit v b'' :=
      fun b'' => ⟨fun h => redStateBIdx_inj h, fun h => by rw [h]; rfl⟩
    have hD_iff : ∀ y : RedAlpha I,
        (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx y) &&
          decide (redAlphaIdx y < 2 + 4 * I.numVars + 2 * I.numVars1)) = true ↔
        ∃ v' b', y = .dLit v' b' := fun y => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_dLit_iff]
    have hF_iff : ∀ y : RedAlpha I,
        (decide (2 + 2 * I.numVars ≤ redAlphaIdx y) &&
          decide (redAlphaIdx y < 2 + 2 * I.numVars + 2 * I.numVars1)) = true ↔
        ∃ j b', y = .f1 j b' := fun y => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_f1_iff]
    have hA_iff : ∀ y : RedAlpha I,
        (decide (2 ≤ redAlphaIdx y) && decide (redAlphaIdx y < 2 + 2 * I.numVars)) = true ↔
        ∃ v' b', y = .aLit v' b' := fun y => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, redAlphaIdx_mem_aLit_iff]
    have hother (y : RedAlpha I)
        (hd : ∀ w c, y ≠ .dLit w c) (hf : ∀ j c, y ≠ .f1 j c)
        (hft : y ≠ .ft) (ha : y ≠ .a) (hal : ∀ w c, y ≠ .aLit w c) :
        (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx y) &&
          decide (redAlphaIdx y < 2 + 4 * I.numVars + 2 * I.numVars1)) = false ∧
        (decide (2 + 2 * I.numVars ≤ redAlphaIdx y) &&
          decide (redAlphaIdx y < 2 + 2 * I.numVars + 2 * I.numVars1)) = false ∧
        redAlphaIdx y ≠ 1 ∧ redAlphaIdx y ≠ 0 ∧
        (decide (2 ≤ redAlphaIdx y) && decide (redAlphaIdx y < 2 + 2 * I.numVars)) = false :=
      ⟨Bool.eq_false_iff.2 fun h => by obtain ⟨w, c, rfl⟩ := (hD_iff _).1 h; exact hd w c rfl,
       Bool.eq_false_iff.2 fun h => by obtain ⟨j, c, rfl⟩ := (hF_iff _).1 h; exact hf j c rfl,
       fun h => hft ((redAlphaIdx_eq_one_iff _).1 h),
       fun h => ha ((redAlphaIdx_eq_zero_iff _).1 h),
       Bool.eq_false_iff.2 fun h => by obtain ⟨w, c, rfl⟩ := (hA_iff _).1 h; exact hal w c rfl⟩
    cases x with
    | dLit v' b' =>
      have hcond : (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx (.dLit v' b')) &&
          decide (redAlphaIdx (.dLit v' b') < 2 + 4 * I.numVars + 2 * I.numVars1)) = true :=
        (hD_iff _).2 ⟨v', b', rfl⟩
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, hinit, hbe, redStepB_lit_dLit]
      have hneq_iff : ¬(redAlphaIdx (.dLit v' b') =
          2 + 2 * I.numVars + 2 * I.numVars1 + 2 * v.val + b.toNat) ↔ ¬(v = v' ∧ b = b') := by
        cases b <;> cases b' <;>
          simp only [redAlphaIdx, Bool.toNat_false, Bool.toNat_true, Fin.ext_iff, reduceCtorEq,
            and_false, and_true, not_false_eq_true]
        · exact ⟨fun h hv => h (by omega), fun h heq => h (by omega)⟩
        · exact ⟨fun _ => trivial, fun _ => by omega⟩
        · exact ⟨fun _ => trivial, fun _ => by omega⟩
        · exact ⟨fun h hv => h (by omega), fun h heq => h (by omega)⟩
      rw [hneq_iff]
      split_ifs with h <;> simp [h]
    | f1 j b' =>
      have hj := j.isLt
      have hc1 : (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx (.f1 j b')) &&
          decide (redAlphaIdx (.f1 j b') < 2 + 4 * I.numVars + 2 * I.numVars1)) = false := by
        rw [Bool.eq_false_iff]; intro h; obtain ⟨_, _, hc⟩ := (hD_iff _).1 h; cases hc
      have hc2 : (decide (2 + 2 * I.numVars ≤ redAlphaIdx (.f1 j b')) &&
          decide (redAlphaIdx (.f1 j b') < 2 + 2 * I.numVars + 2 * I.numVars1)) = true :=
        (hF_iff _).2 ⟨j, b', rfl⟩
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, redStepB_lit_f1]
      by_cases hvg : v = gcVar1 I j
      · subst hvg
        have hmem1 : I.numVars0 ≤ (gcVar1 I j).val ∧
            (gcVar1 I j).val < I.numVars0 + I.numVars1 := by simp [hj]
        have hsub : (gcVar1 I j).val - I.numVars0 = j.val := by simp
        cases b'
        · have heq : redAlphaIdx (.f1 j false) = 2 + 2 * I.numVars + 2 * j.val := by
            simp [redAlphaIdx]
          simp only [hmem1.1, hmem1.2, hsub, heq, decide_true, Bool.and_self, ↓reduceIte,
            decide_eq_true_eq, Set.mem_singleton_iff, Option.some.injEq]
          exact hbe false
        · have heq : redAlphaIdx (.f1 j true) = 2 + 2 * I.numVars + 2 * j.val + 1 := by
            simp [redAlphaIdx]
          have h1 := hbe true; simp only [Bool.toNat_true, gcVar1_val] at h1
          simp [hj, heq, h1]
      · simp only [hvg, ↓reduceIte, Set.mem_singleton_iff, Option.some.injEq]
        have hne1 : ¬(I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + I.numVars1 ∧
            redAlphaIdx (.f1 j b') = 2 + 2 * I.numVars + 2 * (v.val - I.numVars0)) := by
          rintro ⟨h1, h2, h3⟩
          cases b' <;> simp only [redAlphaIdx, Bool.toNat_false, Bool.toNat_true] at h3
          · exact hvg (Fin.ext (by simp; omega))
          · omega
        have hne2 : ¬(I.numVars0 ≤ v.val ∧ v.val < I.numVars0 + I.numVars1 ∧
            redAlphaIdx (.f1 j b') = 2 + 2 * I.numVars + 2 * (v.val - I.numVars0) + 1) := by
          rintro ⟨h1, h2, h3⟩
          cases b' <;> simp only [redAlphaIdx, Bool.toNat_false, Bool.toNat_true] at h3
          · omega
          · exact hvg (Fin.ext (by simp; omega))
        have hb1 : (decide (I.numVars0 ≤ v.val) && decide (v.val < I.numVars0 + I.numVars1) &&
            decide (redAlphaIdx (.f1 j b') = 2 + 2 * I.numVars + 2 * (v.val - I.numVars0))) =
            false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        have hb2 : (decide (I.numVars0 ≤ v.val) && decide (v.val < I.numVars0 + I.numVars1) &&
            decide (redAlphaIdx (.f1 j b') = 2 + 2 * I.numVars + 2 * (v.val - I.numVars0) + 1)) =
            false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hb1, hb2, hbe b]
    | ft =>
      simp only [redAlphaIdx, redStepB_lit_ft]
      have h1 : ¬(2 + 2 * I.numVars + 2 * I.numVars1 ≤ 1) := by omega
      have h2 : ¬(2 + 2 * I.numVars ≤ 1) := by omega
      simp only [h1, h2, decide_false, Bool.false_and, Bool.false_eq_true, decide_true, ↓reduceIte]
      have hturn : v = I.turnVar ↔ v.val = I.numVars0 + I.numVars1 := by
        simp [Fin.ext_iff, GcInstance.turnVar_val]
      by_cases ht : v.val = I.numVars0 + I.numVars1
      · have hvt : v = I.turnVar := hturn.2 ht
        subst hvt
        have hbt := hbe true; simp only [Bool.toNat_true, GcInstance.turnVar_val] at hbt
        simp [hbt]
      · have hvt : v ≠ I.turnVar := fun h => ht (hturn.1 h)
        simp [ht, hvt, hbe b]
    | a =>
      simp only [redAlphaIdx, redStepB_lit_a]
      have h1 : ¬(2 + 2 * I.numVars + 2 * I.numVars1 ≤ 0) := by omega
      have h2 : ¬(2 + 2 * I.numVars ≤ 0) := by omega
      simp only [h1, h2, show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.false_and,
        Bool.false_eq_true, decide_true, ↓reduceIte]
      by_cases h0 : v.val < I.numVars0
      · simp only [h0, decide_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq]
        have hf := hbe false; have ht := hbe true
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hf ht
        rw [hf, ht]
      · by_cases h1' : v.val < I.numVars0 + I.numVars1
        · simp [h0, h1', hbe b]
        · have hf := hbe false
          simp only [Bool.toNat_false, Nat.add_zero] at hf
          simp [h0, h1', hf]
    | aLit v' b' =>
      have hc1 : (decide (2 + 2 * I.numVars + 2 * I.numVars1 ≤ redAlphaIdx (.aLit v' b')) &&
          decide (redAlphaIdx (.aLit v' b') < 2 + 4 * I.numVars + 2 * I.numVars1)) = false := by
        rw [Bool.eq_false_iff]; intro h; obtain ⟨_, _, hc⟩ := (hD_iff _).1 h; cases hc
      have hc2 : (decide (2 + 2 * I.numVars ≤ redAlphaIdx (.aLit v' b')) &&
          decide (redAlphaIdx (.aLit v' b') < 2 + 2 * I.numVars + 2 * I.numVars1)) = false := by
        rw [Bool.eq_false_iff]; intro h; obtain ⟨_, _, hc⟩ := (hF_iff _).1 h; cases hc
      have hc3 : redAlphaIdx (.aLit v' b') ≠ 1 ∧ redAlphaIdx (.aLit v' b') ≠ 0 :=
        ⟨(fun h => by cases (redAlphaIdx_eq_one_iff _).1 h),
         (fun h => by cases (redAlphaIdx_eq_zero_iff _).1 h)⟩
      have hc4 : (decide (2 ≤ redAlphaIdx (.aLit v' b')) &&
          decide (redAlphaIdx (.aLit v' b') < 2 + 2 * I.numVars)) = true :=
        (hA_iff _).2 ⟨v', b', rfl⟩
      simp only [hc1, hc2, hc3.1, hc3.2, hc4, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        hbe b, redStepB_lit_aLit]
      have hne_iff : ¬(redAlphaIdx (.aLit v' b') = 2 + 2 * v.val + (!b).toNat) ↔
          ¬(v = v' ∧ b ≠ b') := by
        cases b <;> cases b' <;>
          simp only [redAlphaIdx, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
            Fin.ext_iff, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, and_false,
            and_true]
        · exact ⟨fun _ => trivial, fun _ => by omega⟩
        · exact ⟨fun h hv => h (by omega), fun h heq => h (by omega)⟩
        · exact ⟨fun h hv => h (by omega), fun h heq => h (by omega)⟩
        · exact ⟨fun _ => trivial, fun _ => by omega⟩
      rw [hne_iff]
      by_cases hvEq : v = v'
      · subst hvEq
        by_cases hbEq : b = b'
        · subst hbEq; simp
        · simp [hbEq]
      · simp [hvEq]
    | cClause i =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hother (.cClause i)
        (fun _ _ => nofun) (fun _ _ => nofun) nofun nofun (fun _ _ => nofun)
      simp only [h1, h2, h3, h4, h5, decide_false, Bool.false_eq_true, ↓reduceIte,
        redStepB_lit_cClause]; split_ifs <;> simp
    | eVar v' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hother (.eVar v')
        (fun _ _ => nofun) (fun _ _ => nofun) nofun nofun (fun _ _ => nofun)
      simp only [h1, h2, h3, h4, h5, decide_false, Bool.false_eq_true, ↓reduceIte,
        redStepB_lit_eVar]; split_ifs <;> simp

/-- `gcToEncNFA I` is always well-formed (even without assuming `I.WellFormed`). -/
theorem gcToEncNFA_wellFormed (I : GcInstance) : (gcToEncNFA I).WellFormed where
  numStates_pos := by simp [gcToEncNFA, gcRedNumStates]
  numAlpha_pos := by simp [gcToEncNFA, gcRedNumAlpha]
  start_lt := by
    simp only [gcToEncNFA, gcRedNumStates, gcRedNumB, gcRedNumC]
    nlinarith
  trans_lt t ht := by
    simp only [gcToEncNFA, gcRedTrans, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at ht
    rcases ht with ⟨a, ha, rfl⟩ | ⟨qb, hqb, qc, hqc, a, ha, hmem⟩
    · exact ⟨by simp [gcToEncNFA, gcRedNumStates], ha, by simp [gcToEncNFA, gcRedNumStates]⟩
    · have hp : 1 + qb * gcRedNumC I + qc < gcRedNumStates I := by
        simp only [gcRedNumStates]; nlinarith
      by_cases hqc' : decide (redStepCNat I qc a < gcRedNumC I) = true
      · simp only [hqc', ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_range] at hmem
        rcases hmem with hs | ⟨qb', ⟨hqb', _⟩, rfl⟩
        · by_cases hsk : redStepBToSink I qb a = true
          · simp only [hsk, ↓reduceIte, List.mem_singleton] at hs; subst hs
            exact ⟨hp, ha, by simp [gcToEncNFA, gcRedNumStates]⟩
          · simp [hsk] at hs
        · have hq : 1 + qb' * gcRedNumC I + redStepCNat I qc a < gcRedNumStates I := by
            have hlt : redStepCNat I qc a < gcRedNumC I := of_decide_eq_true hqc'
            simp only [gcRedNumStates]; nlinarith
          exact ⟨hp, ha, hq⟩
      · simp only [hqc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem; subst hmem
        exact ⟨hp, ha, by simp [gcToEncNFA, gcRedNumStates]⟩
  accept_lt q hq := by
    simpa [gcToEncNFA] using hq

/-- Explicit bijection between `RedAlpha I` and `Fin (gcRedNumAlpha I)`. -/
private noncomputable def redAlphaEquiv {I : GcInstance} (hwf : I.WellFormed) :
    RedAlpha I ≃ Fin (gcRedNumAlpha I) := by
  let e0 :
      (Bool ⊕ ((Fin I.numVars × Bool) ⊕ ((Fin I.numVars1 × Bool) ⊕
        ((Fin I.numVars × Bool) ⊕ (Fin I.clauses.length ⊕ Fin I.numVars))))) ≃ RedAlpha I :=
    { toFun := fun
        | .inl false => .a | .inl true => .ft
        | .inr (.inl (v, b)) => .aLit v b
        | .inr (.inr (.inl (j, b))) => .f1 j b
        | .inr (.inr (.inr (.inl (v, b)))) => .dLit v b
        | .inr (.inr (.inr (.inr (.inl i)))) => .cClause i
        | .inr (.inr (.inr (.inr (.inr v)))) => .eVar v
      invFun := fun
        | .a => .inl false | .ft => .inl true
        | .aLit v b => .inr (.inl (v, b))
        | .f1 j b => .inr (.inr (.inl (j, b)))
        | .dLit v b => .inr (.inr (.inr (.inl (v, b))))
        | .cClause i => .inr (.inr (.inr (.inr (.inl i))))
        | .eVar v => .inr (.inr (.inr (.inr (.inr v))))
      left_inv := fun x => by
        rcases x with b | (⟨v, b⟩ | (⟨j, b⟩ | (⟨v, b⟩ | (i | v))))
        · cases b <;> rfl
        all_goals rfl
      right_inv := fun x => by cases x <;> rfl }
  let : Fintype (RedAlpha I) := Fintype.ofEquiv _ e0
  have hcard : Fintype.card (RedAlpha I) = Fintype.card (Fin (gcRedNumAlpha I)) := by
    have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
    rw [Fintype.card_congr e0.symm]
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      gcRedNumAlpha, hnv, hn1, hm]
    omega
  exact Equiv.ofBijective (fun x => ⟨redAlphaIdx x, redAlphaIdx_lt hwf x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => redAlphaIdx_inj (congrArg Fin.val h), hcard⟩)

/-- Exact automaton isomorphism between `redAutomaton I` and
`(gcToEncNFA I).toFinAutomaton (gcToEncNFA_wellFormed I)` for any well-formed `GcInstance` `I`. -/
noncomputable def gcToEncNFA_iso {I : GcInstance} (hwf : I.WellFormed) :
    FinAutomaton.Iso (redAutomaton I)
      ((gcToEncNFA I).toFinAutomaton (gcToEncNFA_wellFormed I)) where
  stateEquiv := Equiv.ofBijective (fun q => ⟨redStateAIdx q, redStateAIdx_lt hwf q⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => redStateAIdx_inj hwf (congrArg Fin.val h),
        by rw [Fintype.card_fin]; exact redStateA_card hwf⟩)
  alphaEquiv := redAlphaEquiv hwf
  map_start := Fin.ext (by
    change redStateAIdx (redAutomaton I).start = _
    rw [EncNFA.toFinAutomaton_start, redAutomaton_start]
    simp [redStateAIdx, redStateBIdx, redStateCIdx, gcToEncNFA])
  map_step q x r := by
    have ⟨hnv, _, hn1, hm⟩ := gcDims_eq_of_wf hwf
    have hCeq : gcRedNumC I = I.numVars1 + I.clauses.length + 7 := by
      simp [gcRedNumC, hn1, hm]
    rw [EncNFA.mem_toFinAutomaton_step, redAutomaton_step]
    change r ∈ redStepA I q x ↔ (redStateAIdx q, redAlphaIdx x, redStateAIdx r) ∈ gcRedTrans I
    have ha_lt := redAlphaIdx_lt hwf x
    cases q with
    | none =>
      rw [redStepA_none]
      simp only [redStateAIdx, Set.mem_singleton_iff, gcRedTrans, List.mem_append,
        List.mem_map, List.mem_range, List.mem_flatMap]
      constructor
      · rintro rfl; exact Or.inl ⟨redAlphaIdx x, ha_lt, rfl⟩
      · rintro (⟨a, _, h⟩ | ⟨qb, _, qc, _, a, _, hmem⟩)
        · have hr0 : redStateAIdx r = 0 := (Prod.mk.inj (Prod.mk.inj h).2).2.symm
          exact redStateAIdx_inj hwf hr0
        · by_cases hqc' : decide (redStepCNat I qc a < gcRedNumC I) = true
          · simp only [hqc', ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter] at hmem
            rcases hmem with hs | ⟨_, _, h⟩
            · by_cases hsk : redStepBToSink I qb a = true
              · simp [hsk] at hs; omega
              · simp [hsk] at hs
            · simp at h
          · simp [hqc'] at hmem; omega
    | some pq =>
      rcases pq with ⟨qb, qc⟩
      have hqb_lt := redStateBIdx_lt hwf qb
      have hqc_lt := redStateCIdx_lt hwf qc
      have hne0 : 1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc ≠ 0 := by omega
      have hstepC := redStepCNat_eq hwf qc x
      have hmem_iff :
          (1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc, redAlphaIdx x, redStateAIdx r) ∈
            gcRedTrans I ↔
          (if decide (redStepCNat I (redStateCIdx qc) (redAlphaIdx x) < gcRedNumC I) then
            (redStepBToSink I (redStateBIdx qb) (redAlphaIdx x) = true ∧ redStateAIdx r = 0) ∨
            ∃ qb' < gcRedNumB I, redStepBToNonSink I (redStateBIdx qb) (redAlphaIdx x) qb' = true ∧
              redStateAIdx r = 1 + qb' * gcRedNumC I +
                redStepCNat I (redStateCIdx qc) (redAlphaIdx x)
          else redStateAIdx r = 0) := by
        simp only [gcRedTrans, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨qb₁, hqb₁, qc₁, hqc₁, a₁, _, hmem⟩)
          · exact absurd (Prod.mk.inj h).1.symm hne0
          · have hpeq : ∀ p' a' q', (p', a', q') =
                (1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc, redAlphaIdx x,
                  redStateAIdx r) →
                p' = 1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc ∧
                  a' = redAlphaIdx x ∧ q' = redStateAIdx r := fun _ _ _ h => by
              rcases Prod.mk.inj h with ⟨h1, h2⟩
              rcases Prod.mk.inj h2 with ⟨h2, h3⟩
              exact ⟨h1, h2, h3⟩
            have hqbqc : 1 + qb₁ * gcRedNumC I + qc₁ =
                1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc →
                qb₁ = redStateBIdx qb ∧ qc₁ = redStateCIdx qc := fun hp => by
              have hqbEq : qb₁ = redStateBIdx qb := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
              exact ⟨hqbEq, by subst hqbEq; omega⟩
            by_cases hc : decide (redStepCNat I qc₁ a₁ < gcRedNumC I) = true
            · simp only [hc, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter,
                List.mem_range] at hmem
              rcases hmem with hs | ⟨qb', ⟨hqb', hns⟩, h⟩
              · by_cases hsk : redStepBToSink I qb₁ a₁ = true
                · simp only [hsk, ↓reduceIte, List.mem_singleton] at hs
                  obtain ⟨hp, ha1, hr0⟩ := hpeq _ _ _ hs.symm
                  obtain ⟨rfl, rfl⟩ := hqbqc hp; subst ha1
                  simp [hc, hsk, hr0.symm]
                · simp [hsk] at hs
              · obtain ⟨hp, ha1, hrq⟩ := hpeq _ _ _ h
                obtain ⟨rfl, rfl⟩ := hqbqc hp; subst ha1
                simp only [hc, ↓reduceIte]
                exact Or.inr ⟨qb', hqb', hns, hrq.symm⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
              obtain ⟨hp, ha1, hr0⟩ := hpeq _ _ _ hmem.symm
              obtain ⟨rfl, rfl⟩ := hqbqc hp; subst ha1
              simp [hc, hr0.symm]
        · intro hr
          right
          refine ⟨redStateBIdx qb, hqb_lt, redStateCIdx qc, hqc_lt, redAlphaIdx x, ha_lt, ?_⟩
          by_cases hc : decide (redStepCNat I (redStateCIdx qc) (redAlphaIdx x) < gcRedNumC I) =
            true
          · simp only [hc, ↓reduceIte] at hr ⊢
            simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
            rcases hr with ⟨hsk, hr0⟩ | ⟨qb', hqb', hns, hrq⟩
            · left; simp [hsk, hr0]
            · right; exact ⟨qb', ⟨hqb', hns⟩, by simp [hrq]⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            simp [hr]
      have hqidx : redStateAIdx (some (qb, qc)) =
          1 + redStateBIdx qb * gcRedNumC I + redStateCIdx qc := by
        simp [redStateAIdx, ← hCeq]
      rw [hqidx, hmem_iff, hstepC, redStepA_some]
      cases hC : redStepC I qc x with
      | none =>
        simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          Set.mem_singleton_iff]
        exact ⟨fun h => by rw [h]; rfl, fun h => redStateAIdx_inj hwf h⟩
      | some qc' =>
        have hqc'_lt := redStateCIdx_lt hwf qc'
        simp only [hqc'_lt, decide_true, ↓reduceIte, Set.mem_ofPred_eq]
        cases r with
        | none =>
          simp only [redStateAIdx, redStepBToSink_iff hwf]
          constructor
          · rintro ⟨ob, hob, hmap⟩
            cases ob with
            | none => exact Or.inl ⟨hob, trivial⟩
            | some _ => simp at hmap
          · rintro (⟨hsk, _⟩ | ⟨qb', _, _, h0⟩)
            · exact ⟨none, hsk, rfl⟩
            · omega
        | some rpq =>
          rcases rpq with ⟨qb', qc''⟩
          have hqb'_lt := redStateBIdx_lt hwf qb'
          have hqc''_lt := redStateCIdx_lt hwf qc''
          simp only [redStateAIdx, ← hCeq]
          constructor
          · rintro ⟨ob, hob, hmap⟩
            cases ob with
            | none => simp at hmap
            | some qb1 =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
              rcases hmap with ⟨rfl, rfl⟩
              exact Or.inr ⟨redStateBIdx qb', hqb'_lt,
                (redStepBToNonSink_iff hwf qb qb' x).2 hob, rfl⟩
          · rintro (⟨_, h0⟩ | ⟨qb1, hqb1, hns, heq⟩)
            · omega
            · have hqb1_eq : qb1 = redStateBIdx qb' := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
              have hqc''_eq : redStateCIdx qc'' = redStateCIdx qc' := by subst hqb1_eq; omega
              subst hqb1_eq
              have hqc_eq : qc'' = qc' := redStateCIdx_inj hqc''_eq
              subst hqc_eq
              exact ⟨some qb', (redStepBToNonSink_iff hwf qb qb' x).1 hns, rfl⟩
  map_accept q := by
    rw [EncNFA.mem_toFinAutomaton_accept, redAutomaton_accept]
    simp [gcToEncNFA]

end Papers.arxiv_1811_00483
