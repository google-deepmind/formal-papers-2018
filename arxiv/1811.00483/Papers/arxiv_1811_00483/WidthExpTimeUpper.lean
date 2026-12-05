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

public import Papers.arxiv_1811_00483.EncNFA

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
# EXPTIME Upper Bounds for NFA Width and Multipebble Simulation

This module proves unconditional `EXP` membership for all six finite-word width and multipebble
simulation decision problems from Section 6 and Remark `rem:notdup` of Denis Kuperberg and
Anirban Majumdar, *Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`).

We also provide reusable monotone fixed-point combinators (`filterFixpoint`, least and greatest
fixed-point characterizations, and their polynomial-time certificates) reused for the parity-game
EXPTIME upper bound on coBüchi width in `CoBuchiBreakpoint.lean`.

## Main definitions

* `filterFixpoint`: iterates a list-filter monotone operator to stabilization on a finite universe.
* `bitAt`, `hasAcceptBit`, `stepBits`, `isValidDuplMove`: executable bitvector game primitives.

## Main results

* `computableInPolyTime_filterFixpoint`, `filterFixpoint_lfp_mem_iff`, `filterFixpoint_lfp_le`,
  `filterFixpoint_gfp_mem_iff`, `filterFixpoint_gfp_ge`.
* `widthProblem_mem_EXP`: `WidthProblem ∈ EXP (encPair encNFA encNat)`.
* `univSafetyWidthProblem_mem_EXP`: `UnivSafetyWidthProblem ∈ EXP (encPair encNFA encNat)`.
* `multipebbleSim_mem_EXP`: `MultipebbleSimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat)`.
* `trivUnivSafetySim_mem_EXP`:
  `TrivUnivSafetySimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat)`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Bitvector Automaton Primitives and Polynomial-Time Certificates -/

/-- Read bit `i` of bitstring `bs`, defaulting to `false` if out of bounds. -/
def bitAt (bs : List Bool) (i : ℕ) : Bool :=
  (bs[i]?).getD false

theorem bitAt_eq_getD (bs : List Bool) (i : ℕ) : bitAt bs i = bs.getD i false := by
  simp [bitAt, List.getD_eq_getElem?_getD]

theorem computableInPolyTime_bitAt {α : Type} {encIn : α ↪ List Bool}
    {bs : α → List Bool} {idx : α → ℕ}
    (hbs : ComputableInPolyTime bs encIn encBits)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => bitAt (bs x) (idx x)) encIn encBool :=
  (ComputableInPolyTime.of_finite (encOut := encBool) fun o : Option Bool => o.getD false).comp
    (ComputableInPolyTime.bitsGetElem? hbs hidx)

/-- Whether bitvector `R` contains any accepting state of `A`. -/
def hasAcceptBit (A : EncNFA) (R : List Bool) : Bool :=
  (List.range A.numStates).any fun q => bitAt R q && decide (q ∈ A.accept)

theorem hasAcceptBit_eq_true_iff {A : EncNFA} (h : A.WellFormed) {R : List Bool} :
    hasAcceptBit A R = true ↔
      ∃ q ∈ bitsToFinset A.numStates R, q ∈ (A.toFinAutomaton h).accept := by
  simp only [hasAcceptBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    mem_bitsToFinset_iff, EncNFA.mem_toFinAutomaton_accept, ← bitAt_eq_getD]
  exact ⟨fun ⟨q, hq, h1, h2⟩ => ⟨⟨q, hq⟩, h1, h2⟩, fun ⟨q, h1, h2⟩ => ⟨q.val, q.isLt, h1, h2⟩⟩

theorem computableInPolyTime_hasAcceptBit :
    ComputableInPolyTime (fun p : EncNFA × List Bool => hasAcceptBit p.1 p.2)
      (encPair encNFA encBits) encBool := by
  unfold hasAcceptBit
  let encP := encPair encNFA encBits
  have hr : ComputableInPolyTime (fun p : EncNFA × List Bool => List.range p.1.numStates)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_encNFANumStates.comp (ComputableInPolyTime.fst encNFA encBits))
  refine ComputableInPolyTime.anyWithInput hr ?_
  have hb := computableInPolyTime_bitAt
    ((ComputableInPolyTime.snd encNFA encBits).comp (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary)
  have ha := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFAAccept.comp
      ((ComputableInPolyTime.fst encNFA encBits).comp (ComputableInPolyTime.fst encP encUnary)))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
  exact ComputableInPolyTime.bool_and.comp (hb.prod ha)

/-- One deterministic powerset step on bitvector `R` under letter `a` in `A`. -/
def stepBits (A : EncNFA) (R : List Bool) (a : ℕ) : List Bool :=
  (List.range A.numStates).map fun q' =>
    (List.range A.numStates).any fun q => bitAt R q && decide ((q, a, q') ∈ A.trans)

theorem length_stepBits (A : EncNFA) (R : List Bool) (a : ℕ) :
    (stepBits A R a).length = A.numStates := by
  simp [stepBits]

theorem coe_bitsToFinset_stepBits {A : EncNFA} (h : A.WellFormed) (R : List Bool)
    (a : Fin A.numAlpha) :
    (↑(bitsToFinset A.numStates (stepBits A R a.val)) : Set (Fin A.numStates)) =
      (A.toFinAutomaton h).stepSet (↑(bitsToFinset A.numStates R)) a := by
  ext q'
  simp only [Finset.mem_coe, mem_bitsToFinset_iff, PointedNA.mem_stepSet,
    EncNFA.mem_toFinAutomaton_step, ← bitAt_eq_getD]
  simp only [bitAt, stepBits, List.getElem?_map, List.getElem?_range q'.isLt, Option.map_some,
    Option.getD_some, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨q, hq, h1, h2⟩ => ⟨⟨q, hq⟩, h1, h2⟩, fun ⟨q, h1, h2⟩ => ⟨q.val, q.isLt, h1, h2⟩⟩

theorem computableInPolyTime_stepBits :
    ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => stepBits p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA encBits) encUnary) encBits := by
  unfold stepBits
  let encP := encPair (encPair encNFA encBits) encUnary
  have hA : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hR : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.1.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have ha : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.2) encP encUnary :=
    .snd _ _
  have hr : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => List.range p.1.1.numStates)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hA)
  refine ComputableInPolyTime.mapToBitsWithInput hr ?_
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  have hr2 : ComputableInPolyTime
      (fun r : ((EncNFA × List Bool) × ℕ) × ℕ => List.range r.1.1.1.numStates)
      encP1 (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_encNFANumStates.comp (hA.comp (ComputableInPolyTime.fst encP encUnary)))
  refine ComputableInPolyTime.anyWithInput hr2 ?_
  have hb := computableInPolyTime_bitAt
    ((hR.comp (ComputableInPolyTime.fst encP encUnary)).comp
      (ComputableInPolyTime.fst encP1 encUnary))
    (ComputableInPolyTime.snd encP1 encUnary)
  have htr : ComputableInPolyTime
      (fun z : (((EncNFA × List Bool) × ℕ) × ℕ) × ℕ => (z.2, z.1.1.2, z.1.2))
      encP2 (encPair encNat (encPair encNat encNat)) :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP1 encUnary)).prod
      ((ComputableInPolyTime.unary_to_binary.comp
        ((ha.comp (ComputableInPolyTime.fst encP encUnary)).comp
          (ComputableInPolyTime.fst encP1 encUnary))).prod
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encP encUnary).comp
            (ComputableInPolyTime.fst encP1 encUnary))))
  have hm := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFATrans.comp
      ((hA.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary))) htr
  exact ComputableInPolyTime.bool_and.comp (hb.prod hm)

/-- Whether `X'` is a valid duplicating `a`-move from `X` in `B`. -/
def isValidDuplMove (B : EncNFA) (a : ℕ) (X X' : List Bool) : Bool :=
  (List.range B.numStates).all fun q' =>
    !bitAt X' q' ||
      (List.range B.numStates).any fun q => bitAt X q && decide ((q, a, q') ∈ B.trans)

theorem isValidDuplMove_eq_true_iff {B : EncNFA} (h : B.WellFormed) (a : Fin B.numAlpha)
    (X X' : List Bool) :
    isValidDuplMove B a.val X X' = true ↔
      ∀ q' ∈ bitsToFinset B.numStates X',
        ∃ q ∈ bitsToFinset B.numStates X, q' ∈ (B.toFinAutomaton h).step q a := by
  simp only [isValidDuplMove, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_bitsToFinset_iff,
    EncNFA.mem_toFinAutomaton_step, ← bitAt_eq_getD]
  constructor
  · intro hall q' hq'
    rcases hall q'.val q'.isLt with hfalse | ⟨q, hq, h1, h2⟩
    · simp [hq'] at hfalse
    · exact ⟨⟨q, hq⟩, h1, h2⟩
  · intro hall q' hq'
    cases hb : bitAt X' q'
    · exact Or.inl rfl
    · obtain ⟨q, h1, h2⟩ := hall ⟨q', hq'⟩ hb
      exact Or.inr ⟨q.val, q.isLt, h1, h2⟩

theorem computableInPolyTime_isValidDuplMove :
    ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × (List Bool × List Bool) => isValidDuplMove p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNFA encUnary) (encPair encBits encBits)) encBool := by
  unfold isValidDuplMove
  let encP := encPair (encPair encNFA encUnary) (encPair encBits encBits)
  let encP1 := encPair encP encUnary
  have hB : ComputableInPolyTime (fun p : (EncNFA × ℕ) × (List Bool × List Bool) => p.1.1)
      encP encNFA := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have ha : ComputableInPolyTime (fun p : (EncNFA × ℕ) × (List Bool × List Bool) => p.1.2)
      encP encUnary := (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hX : ComputableInPolyTime (fun p : (EncNFA × ℕ) × (List Bool × List Bool) => p.2.1)
      encP encBits := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hX' : ComputableInPolyTime (fun p : (EncNFA × ℕ) × (List Bool × List Bool) => p.2.2)
      encP encBits := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hr : ComputableInPolyTime (fun p : _ => List.range p.1.1.numStates)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hB)
  refine ComputableInPolyTime.allWithInput hr ?_
  have hnot := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_bitAt
      (hX'.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary))
  have hr2 : ComputableInPolyTime (fun r : _ => List.range r.1.1.1.numStates)
      encP1 (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_encNFANumStates.comp (hB.comp (ComputableInPolyTime.fst encP encUnary)))
  have hany : ComputableInPolyTime
      (fun r : ((EncNFA × ℕ) × (List Bool × List Bool)) × ℕ =>
        (List.range r.1.1.1.numStates).any fun q =>
          bitAt r.1.2.1 q && decide ((q, r.1.1.2, r.2) ∈ r.1.1.1.trans))
      encP1 encBool := by
    refine ComputableInPolyTime.anyWithInput hr2 ?_
    have hb := computableInPolyTime_bitAt
      ((hX.comp (ComputableInPolyTime.fst encP encUnary)).comp
        (ComputableInPolyTime.fst encP1 encUnary))
      (ComputableInPolyTime.snd encP1 encUnary)
    have htr :=
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP1 encUnary)).prod
        ((ComputableInPolyTime.unary_to_binary.comp
          ((ha.comp (ComputableInPolyTime.fst encP encUnary)).comp
            (ComputableInPolyTime.fst encP1 encUnary))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encP encUnary).comp
              (ComputableInPolyTime.fst encP1 encUnary))))
    have hm := ComputableInPolyTime.decide_mem
      (computableInPolyTime_encNFATrans.comp
        ((hB.comp (ComputableInPolyTime.fst encP encUnary)).comp
          (ComputableInPolyTime.fst encP1 encUnary))) htr
    exact ComputableInPolyTime.bool_and.comp (hb.prod hm)
  exact ComputableInPolyTime.bool_or' hnot hany

/-! ### Helper: Capped `BitString.enumList` under Padding `N` -/

/-- Cap `m` to `0` if `2 ^ m > N`, ensuring `2 ^ cappedEnum m N ≤ N + 1`. -/
def cappedEnum (m N : ℕ) : ℕ :=
  if decide (2 ^ m ≤ N) then m else 0

theorem cappedEnum_eq_of_le {m N : ℕ} (h : 2 ^ m ≤ N) : cappedEnum m N = m := by
  simp [cappedEnum, h]

theorem computableInPolyTime_cappedEnumList {α : Type} {encIn : α ↪ List Bool}
    {m N : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hNle : ∀ x, N x ≤ (encIn x).length) :
    ComputableInPolyTime (fun x => Cslib.BitString.enumList (cappedEnum (m x) (N x)))
      encIn (encList encBits) := by
  have hcap : ComputableInPolyTime (fun x => cappedEnum (m x) (N x)) encIn encUnary := by
    unfold cappedEnum
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.binary_two_pow.comp hm)
        (ComputableInPolyTime.unary_to_binary.comp hN))
      hm (.const 0)
  refine ComputableInPolyTime.bitsEnumList_of_polyBounded hcap ?_
  refine PolyBounded.of_forall_le 1 1 fun x => ?_
  have h2 : 2 ^ cappedEnum (m x) (N x) ≤ N x + 1 := by
    unfold cappedEnum
    split_ifs with h
    · exact Nat.le_succ_of_le (decide_eq_true_eq.mp h)
    · simp
  calc 2 ^ cappedEnum (m x) (N x) ≤ N x + 1 := h2
    _ ≤ 1 * ((encIn x).length + 1) ^ 1 := by have := hNle x; simp; omega

/-! ### Universality Check for Safety NFAs (`EXP` under `2 ^ A.numStates` Padding) -/

private def univSafeGood (A : EncNFA) (M : List (List Bool)) (R : List Bool) : Bool :=
  !(List.range A.numStates).any (fun q => bitAt R q) ||
    (List.range A.numAlpha).any (fun a => decide (stepBits A R a ∈ M))

private def univSafeDecidePadded (p : EncNFA × ℕ) : Bool :=
  let allR := Cslib.BitString.enumList (cappedEnum p.1.numStates p.2)
  let bad := filterFixpoint univSafeGood p.1 allR []
  !decide (singletonBits p.1.numStates p.1.start ∈ bad)

private theorem univSafeDecidePadded_two_pow_iff {A : EncNFA} (hwf : A.WellFormed)
    (hsafe : (A.toFinAutomaton hwf).IsSafety) :
    univSafeDecidePadded (A, 2 ^ A.numStates) = true ↔ (A.toFinAutomaton hwf).IsUniversal := by
  unfold univSafeDecidePadded
  rw [cappedEnum_eq_of_le le_rfl]
  set allR := Cslib.BitString.enumList A.numStates
  set bad := filterFixpoint univSafeGood A allR []
  have hmono : ∀ M₁ M₂ R, (∀ y ∈ M₁, y ∈ M₂) →
      univSafeGood A M₁ R = true → univSafeGood A M₂ R = true := by
    intro M₁ M₂ R hsub hg
    simp only [univSafeGood, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hg ⊢
    rcases hg with h1 | ⟨a, ha, hmem⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, ha, hsub _ hmem⟩
  have hfp := filterFixpoint_lfp_mem_iff (U := allR) hmono
  have hreach_bits : ∀ u : List (Fin A.numAlpha),
      ∃ R ∈ allR, (↑(bitsToFinset A.numStates R) : Set (Fin A.numStates)) =
        (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨singletonBits A.numStates A.start,
        mem_enumList_iff_length.2 (length_singletonBits _ _), ?_⟩
      rw [bitsToFinset_singletonBits hwf.start_lt, PointedNA.evalFrom_nil,
        EncNFA.toFinAutomaton_start]
      simp
    | append_singleton u a ih =>
      obtain ⟨R, _, hR⟩ := ih
      refine ⟨stepBits A R a.val, mem_enumList_iff_length.2 (length_stepBits _ _ _), ?_⟩
      rw [coe_bitsToFinset_stepBits hwf, hR, PointedNA.evalFrom_append,
        PointedNA.evalFrom_singleton]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hnot
    have hnot_u : ∀ u : List (Fin A.numAlpha), ∀ R ∈ allR,
        (↑(bitsToFinset A.numStates R) : Set (Fin A.numStates)) =
          (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u → R ∉ bad := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro R hR hEq
        have hlenR : R.length = A.numStates := mem_enumList_iff_length.1 hR
        have hfs : bitsToFinset A.numStates R = {⟨A.start, hwf.start_lt⟩} := by
          apply Finset.coe_injective
          rw [hEq, PointedNA.evalFrom_nil, EncNFA.toFinAutomaton_start]; simp
        have hReq : R = singletonBits A.numStates A.start := by
          rw [← finsetToBits_bitsToFinset hlenR, hfs,
            ← bitsToFinset_singletonBits hwf.start_lt,
            finsetToBits_bitsToFinset (length_singletonBits _ _)]
        rwa [hReq]
      | append_singleton u a ih =>
        intro R' hR' hEq' hmem'
        obtain ⟨R, hR, hEq⟩ := hreach_bits u
        have hR'eq : R' = stepBits A R a.val := by
          have hlenR' : R'.length = A.numStates := mem_enumList_iff_length.1 hR'
          rw [← finsetToBits_bitsToFinset hlenR',
            ← finsetToBits_bitsToFinset (length_stepBits A R a.val)]
          congr 1
          apply Finset.coe_injective
          rw [hEq', coe_bitsToFinset_stepBits hwf, hEq, PointedNA.evalFrom_append,
            PointedNA.evalFrom_singleton]
        have hRmem : R ∈ bad := (hfp R).2 ⟨hR, by
          simp only [univSafeGood, Bool.or_eq_true, List.any_eq_true, List.mem_range,
            decide_eq_true_eq]
          exact Or.inr ⟨a.val, a.isLt, hR'eq ▸ hmem'⟩⟩
        exact ih R hR hEq hRmem
    rw [FinAutomaton.isUniversal_iff]
    ext u
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨R, hR, hEq⟩ := hreach_bits u
    have hRnot := hnot_u u R hR hEq
    have hnonempty : (List.range A.numStates).any (fun q => bitAt R q) = true := by
      by_contra hf
      have hf' : (List.range A.numStates).any (fun q => bitAt R q) = false := by
        cases h : (List.range A.numStates).any (fun q => bitAt R q) <;> simp_all
      exact hRnot ((hfp R).2 ⟨hR, by simp [univSafeGood, hf']⟩)
    obtain ⟨q, hq, hbit⟩ := List.any_eq_true.1 hnonempty
    have hqlt : q < A.numStates := List.mem_range.1 hq
    have hqmem : (⟨q, hqlt⟩ : Fin A.numStates) ∈
        (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u := by
      rw [← hEq, Finset.mem_coe, mem_bitsToFinset_iff, ← bitAt_eq_getD]
      exact hbit
    rw [FinAutomaton.mem_language_iff]
    refine ⟨⟨q, hqlt⟩, ?_, hqmem⟩
    rw [FinAutomaton.isSafety_iff.1 hsafe]; trivial
  · intro huniv hmem
    let P (R : List Bool) : Prop :=
      ∃ w : List (Fin A.numAlpha),
        (A.toFinAutomaton hwf).evalFrom (↑(bitsToFinset A.numStates R)) w = ∅
    have hP : ∀ R ∈ bad, P R := by
      refine filterFixpoint_lfp_le fun M R hM _ hgood => ?_
      simp only [univSafeGood, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, decide_eq_true_eq] at hgood
      rcases hgood with hempty | ⟨a, ha, hstepM⟩
      · refine ⟨[], ?_⟩
        rw [PointedNA.evalFrom_nil]
        ext q
        simp only [Finset.mem_coe, mem_bitsToFinset_iff, ← bitAt_eq_getD, Set.mem_empty_iff_false,
          iff_false]
        intro hb
        have : (List.range A.numStates).any (fun q => bitAt R q) = true :=
          List.any_eq_true.2 ⟨q.val, List.mem_range.2 q.isLt, hb⟩
        simp [this] at hempty
      · obtain ⟨w, hw⟩ := hM _ hstepM
        refine ⟨⟨a, ha⟩ :: w, ?_⟩
        rw [PointedNA.evalFrom_cons]
        rwa [coe_bitsToFinset_stepBits hwf R ⟨a, ha⟩] at hw
    obtain ⟨w, hw⟩ := hP _ hmem
    have hmemL : w ∈ (A.toFinAutomaton hwf).language := by
      rw [FinAutomaton.isUniversal_iff.1 huniv]; trivial
    obtain ⟨q, _, hq⟩ := FinAutomaton.mem_language_iff.1 hmemL
    rw [bitsToFinset_singletonBits hwf.start_lt, Finset.coe_singleton,
      ← EncNFA.toFinAutomaton_start A hwf] at hw
    rw [hw] at hq
    exact hq

private theorem computableInPolyTime_univSafeDecidePadded :
    ComputableInPolyTime univSafeDecidePadded (encPair encNFA encUnary) encBool := by
  unfold univSafeDecidePadded
  let encIn := encPair encNFA encUnary
  have hA : ComputableInPolyTime (Prod.fst : EncNFA × ℕ → EncNFA) encIn encNFA := .fst _ _
  have hN : ComputableInPolyTime (Prod.snd : EncNFA × ℕ → ℕ) encIn encUnary := .snd _ _
  have hallR : ComputableInPolyTime
      (fun p : EncNFA × ℕ => Cslib.BitString.enumList (cappedEnum p.1.numStates p.2))
      encIn (encList encBits) :=
    computableInPolyTime_cappedEnumList
      (computableInPolyTime_encNFANumStates.comp hA) hN fun p => by
        simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
        omega
  have hgood : ComputableInPolyTime
      (fun q : (EncNFA × List (List Bool)) × List Bool => univSafeGood q.1.1 q.1.2 q.2)
      (encPair (encPair encNFA (encList encBits)) encBits) encBool := by
    unfold univSafeGood
    let encQ := encPair (encPair encNFA (encList encBits)) encBits
    have hqA : ComputableInPolyTime (fun q : _ => q.1.1) encQ encNFA :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hqM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hqR : ComputableInPolyTime (fun q : _ => q.2) encQ encBits := .snd _ _
    have h1 : ComputableInPolyTime
        (fun q : _ => !(List.range q.1.1.numStates).any (fun i => bitAt q.2 i)) encQ encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput
          (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hqA))
          (computableInPolyTime_bitAt
            (hqR.comp (ComputableInPolyTime.fst encQ encUnary))
            (ComputableInPolyTime.snd encQ encUnary)))
    have h2 : ComputableInPolyTime
        (fun q : _ =>
          (List.range q.1.1.numAlpha).any (fun a => decide (stepBits q.1.1 q.2 a ∈ q.1.2)))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hqA)) ?_
      exact ComputableInPolyTime.decide_mem (hqM.comp (ComputableInPolyTime.fst encQ encUnary))
        (computableInPolyTime_stepBits.comp
          (((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).prod
            (hqR.comp (ComputableInPolyTime.fst encQ encUnary))).prod
            (ComputableInPolyTime.snd encQ encUnary)))
    exact ComputableInPolyTime.bool_or' h1 h2
  have hbad := computableInPolyTime_filterFixpoint hA hallR (.const [])
    (fun _ => List.nil_sublist _) hgood
  have hinit := computableInPolyTime_singletonBits
    (computableInPolyTime_encNFANumStates.comp hA)
    (computableInPolyTime_encNFAStart.comp hA)
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hbad hinit)

/-! ### `WidthProblem` and `UnivSafetyWidthProblem` in `EXP` -/

private def widthGood (param : EncNFA × List (List Bool))
    (M : List (List Bool × List Bool)) (pos : List Bool × List Bool) : Bool :=
  (hasAcceptBit param.1 pos.1 && !hasAcceptBit param.1 pos.2) ||
    (List.range param.1.numAlpha).any fun a =>
      let R' := stepBits param.1 pos.1 a
      param.2.all fun X' => !isValidDuplMove param.1 a pos.2 X' || decide ((R', X') ∈ M)

private def widthDecidePadded (p : (EncNFA × ℕ) × ℕ) : Bool :=
  if !p.1.1.wellFormedBool || !decide (1 ≤ p.1.2) then false
  else
    let allR := Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)
    let allX := allR.filter fun X => decide (X.count true ≤ p.1.2)
    let allPos := allR.flatMap fun R => allX.map fun X => (R, X)
    let bad := filterFixpoint widthGood (p.1.1, allX) allPos []
    let s := singletonBits p.1.1.numStates p.1.1.start
    !decide ((s, s) ∈ bad)

private theorem widthDecidePadded_two_pow_iff (A : EncNFA) (k : ℕ) :
    widthDecidePadded ((A, k), 2 ^ A.numStates) = true ↔ (A, k) ∈ WidthProblem := by
  rw [mem_widthProblem_iff]
  unfold widthDecidePadded
  by_cases hwf : A.WellFormed
  · have hwfB : A.wellFormedBool = true := (A.wellFormedBool_eq_true_iff).2 hwf
    by_cases hk : 1 ≤ k
    · simp only [hwfB, hk, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        cappedEnum_eq_of_le le_rfl, Bool.not_eq_true', decide_eq_false_iff_not]
      set allR := Cslib.BitString.enumList A.numStates
      set allX := allR.filter fun X => decide (X.count true ≤ k)
      set allPos := allR.flatMap fun R => allX.map fun X => (R, X)
      set bad := filterFixpoint widthGood (A, allX) allPos []
      set s := singletonBits A.numStates A.start
      have hmono : ∀ M₁ M₂ pos, (∀ y ∈ M₁, y ∈ M₂) →
          widthGood (A, allX) M₁ pos = true → widthGood (A, allX) M₂ pos = true := by
        intro M₁ M₂ pos hsub hg
        simp only [widthGood, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hg ⊢
        rcases hg with h1 | ⟨a, ha, hall⟩
        · exact Or.inl h1
        · refine Or.inr ⟨a, ha, fun X' hX' => ?_⟩
          rcases hall X' hX' with hv | hm
          · exact Or.inl hv
          · exact Or.inr (hsub _ hm)
      have hfp := filterFixpoint_lfp_mem_iff (U := allPos) hmono
      have hmem_allX : ∀ X, X ∈ allX ↔
          X.length = A.numStates ∧ (bitsToFinset A.numStates X).card ≤ k := by
        intro X
        simp only [allX, allR, List.mem_filter, mem_enumList_iff_length, decide_eq_true_eq]
        exact ⟨fun ⟨hl, hc⟩ => ⟨hl, by rwa [← count_true_eq_card_bitsToFinset hl]⟩,
          fun ⟨hl, hc⟩ => ⟨hl, by rwa [count_true_eq_card_bitsToFinset hl]⟩⟩
      have hmem_allPos : ∀ R X, (R, X) ∈ allPos ↔
          R.length = A.numStates ∧ X.length = A.numStates ∧
            (bitsToFinset A.numStates X).card ≤ k := by
        intro R X
        simp only [allPos, allR, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
          exists_eq_right_right, mem_enumList_iff_length, hmem_allX]
      have hstep_eval : ∀ (R : List Bool) (a : Fin A.numAlpha),
          (↑(bitsToFinset A.numStates (stepBits A R a.val)) : Set (Fin A.numStates)) =
            (A.toFinAutomaton hwf).stepSet (↑(bitsToFinset A.numStates R)) a :=
        coe_bitsToFinset_stepBits hwf
      constructor
      · intro hnot
        refine ⟨hwf, ?_⟩
        -- Build a winning `k`-pebble strategy by recursion on word length from the complement of
        -- `bad`.
        have hstep_good : ∀ R X, (R, X) ∈ allPos → (R, X) ∉ bad → ∀ a : Fin A.numAlpha,
            ∃ X', (stepBits A R a.val, X') ∈ allPos ∧ (stepBits A R a.val, X') ∉ bad ∧
              isValidDuplMove A a.val X X' = true := by
          intro R X hRX hRXnot a
          by_contra hno
          push Not at hno
          refine hRXnot ((hfp (R, X)).2 ⟨hRX, ?_⟩)
          simp only [widthGood, Bool.or_eq_true, List.any_eq_true, List.mem_range,
            List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          refine Or.inr ⟨a.val, a.isLt, fun X' hX' => ?_⟩
          cases hv : isValidDuplMove A a.val X X'
          · exact Or.inl rfl
          · right
            have hmem' : (stepBits A R a.val, X') ∈ allPos := by
              rw [hmem_allPos]
              obtain ⟨hXl, hXc⟩ := (hmem_allX X').1 hX'
              exact ⟨length_stepBits _ _ _, hXl, hXc⟩
            by_contra hnb
            exact hno X' hmem' hnb hv
        let chooseNext (p : List Bool × List Bool) (a : Fin A.numAlpha) : List Bool × List Bool :=
          if h : p ∈ allPos ∧ p ∉ bad then
            (stepBits A p.1 a.val, (hstep_good p.1 p.2 h.1 h.2 a).choose)
          else p
        let run (u : List (Fin A.numAlpha)) : List Bool × List Bool :=
          u.foldl chooseNext (s, s)
        have hrun : ∀ u, run u ∈ allPos ∧ run u ∉ bad ∧
            (↑(bitsToFinset A.numStates (run u).1) : Set (Fin A.numStates)) =
              (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u := by
          intro u
          induction u using List.reverseRecOn with
          | nil =>
            refine ⟨(hmem_allPos s s).2 ⟨length_singletonBits _ _, length_singletonBits _ _, ?_⟩,
              hnot, ?_⟩
            · rw [bitsToFinset_singletonBits hwf.start_lt, Finset.card_singleton]; exact hk
            · dsimp only [run, List.foldl_nil, s]
              rw [bitsToFinset_singletonBits hwf.start_lt, PointedNA.evalFrom_nil,
                EncNFA.toFinAutomaton_start]; simp
          | append_singleton u a ih =>
            obtain ⟨hmem, hnb, hR⟩ := ih
            have hstep : run (u ++ [a]) = chooseNext (run u) a := by simp [run]
            have hch : chooseNext (run u) a =
                (stepBits A (run u).1 a.val,
                  (hstep_good (run u).1 (run u).2 hmem hnb a).choose) := by
              dsimp only [chooseNext]; split_ifs with h
              · rfl
              · exact absurd ⟨hmem, hnb⟩ h
            rw [hstep, hch]
            have hspec := (hstep_good (run u).1 (run u).2 hmem hnb a).choose_spec
            refine ⟨hspec.1, hspec.2.1, ?_⟩
            dsimp only
            rw [hstep_eval, hR, PointedNA.evalFrom_append, PointedNA.evalFrom_singleton]
        refine FinAutomaton.widthLe_iff.2 ⟨fun u => bitsToFinset A.numStates (run u).2,
          FinAutomaton.isWidthWinning_iff.2 ⟨PointedNA.widthStrategy_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩⟩
        · simp only [run, List.foldl_nil, s, bitsToFinset_singletonBits hwf.start_lt,
            EncNFA.toFinAutomaton_start]
        · intro u
          exact ((hmem_allPos _ _).1 (hrun u).1).2.2
        · intro u a q' hq'
          obtain ⟨hmem, hnb, _⟩ := hrun u
          have hstep : run (u ++ [a]) = chooseNext (run u) a := by simp [run]
          have hch : chooseNext (run u) a =
              (stepBits A (run u).1 a.val, (hstep_good (run u).1 (run u).2 hmem hnb a).choose) := by
            dsimp only [chooseNext]; split_ifs with h
            · rfl
            · exact absurd ⟨hmem, hnb⟩ h
          rw [hstep, hch] at hq'
          have hv := (hstep_good (run u).1 (run u).2 hmem hnb a).choose_spec.2.2
          exact (isValidDuplMove_eq_true_iff hwf a _ _).1 hv q' hq'
        · intro u hu
          obtain ⟨hmem, hnb, hR⟩ := hrun u
          obtain ⟨q, hqF, hqReach⟩ := FinAutomaton.mem_language_iff.1 hu
          have hAccR : hasAcceptBit A (run u).1 = true :=
            (hasAcceptBit_eq_true_iff hwf).2 ⟨q, by rwa [← Finset.mem_coe, hR], hqF⟩
          have hAccX : hasAcceptBit A (run u).2 = true := by
            by_contra hf
            have hf' : hasAcceptBit A (run u).2 = false := by
              cases h : hasAcceptBit A (run u).2 <;> simp_all
            exact hnb ((hfp (run u)).2 ⟨hmem, by simp [widthGood, hAccR, hf']⟩)
          exact (hasAcceptBit_eq_true_iff hwf).1 hAccX
      · rintro ⟨_, hW⟩ hmem
        obtain ⟨σ, hwin⟩ := FinAutomaton.widthLe_iff.1 hW
        have ⟨hσ, hacc⟩ := FinAutomaton.isWidthWinning_iff.1 hwin
        have ⟨hσ0, hσcard, hσstep⟩ := PointedNA.widthStrategy_iff.1 hσ
        let P (pos : List Bool × List Bool) : Prop :=
          ¬∃ u : List (Fin A.numAlpha),
            (↑(bitsToFinset A.numStates pos.1) : Set (Fin A.numStates)) =
              (A.toFinAutomaton hwf).evalFrom {(A.toFinAutomaton hwf).start} u ∧
            bitsToFinset A.numStates pos.2 = σ u
        have hP : ∀ pos ∈ bad, P pos := by
          refine filterFixpoint_lfp_le fun M pos hM _ hgood ⟨u, hR, hX⟩ => ?_
          simp only [widthGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hgood
          rcases hgood with ⟨hAccR, hNoAccX⟩ | ⟨a, ha, hall⟩
          · obtain ⟨q, hqR, hqF⟩ := (hasAcceptBit_eq_true_iff hwf).1 hAccR
            have huL : u ∈ (A.toFinAutomaton hwf).language :=
              FinAutomaton.mem_language_iff.2 ⟨q, hqF, hR ▸ Finset.mem_coe.2 hqR⟩
            obtain ⟨q', hq'σ, hq'F⟩ := hacc u huL
            have : hasAcceptBit A pos.2 = true :=
              (hasAcceptBit_eq_true_iff hwf).2 ⟨q', hX.symm ▸ hq'σ, hq'F⟩
            simp [this] at hNoAccX
          · let a' : Fin A.numAlpha := ⟨a, ha⟩
            let X' := finsetToBits (σ (u ++ [a']))
            have hX'mem : X' ∈ allX := (hmem_allX X').2
              ⟨length_finsetToBits _, by rw [bitsToFinset_finsetToBits]; exact hσcard _⟩
            rcases hall X' hX'mem with hv | hstepM
            · have hvalid : isValidDuplMove A a pos.2 X' = true :=
                (isValidDuplMove_eq_true_iff hwf a' pos.2 X').2 fun q' hq' => by
                  rw [bitsToFinset_finsetToBits] at hq'
                  obtain ⟨q, hq, hqq'⟩ := hσstep u a' q' hq'
                  exact ⟨q, hX.symm ▸ hq, hqq'⟩
              simp [hvalid] at hv
            · exact hM _ hstepM ⟨u ++ [a'], by
                rw [hstep_eval pos.1 a', hR, PointedNA.evalFrom_append,
                  PointedNA.evalFrom_singleton],
                bitsToFinset_finsetToBits _⟩
        exact hP _ hmem ⟨[], by
          rw [bitsToFinset_singletonBits hwf.start_lt, PointedNA.evalFrom_nil,
            EncNFA.toFinAutomaton_start]; simp,
          by rw [bitsToFinset_singletonBits hwf.start_lt, hσ0, EncNFA.toFinAutomaton_start]⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [hwfB, Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_or, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
      intro _ hW
      obtain ⟨σ, hwin⟩ := FinAutomaton.widthLe_iff.1 hW
      have ⟨hσ0, hσcard, _⟩ :=
        PointedNA.widthStrategy_iff.1 (FinAutomaton.isWidthWinning_iff.1 hwin).1
      have := hσcard []
      rw [hσ0, Finset.card_singleton] at this
      omega
  · have hwfF : A.wellFormedBool = false := by
      cases h : A.wellFormedBool
      · rfl
      · exact absurd (A.wellFormedBool_eq_true_iff.1 h) hwf
    simp [hwfF, hwf]

private theorem computableInPolyTime_widthDecidePadded :
    ComputableInPolyTime widthDecidePadded (encPair (encPair encNFA encNat) encUnary) encBool := by
  unfold widthDecidePadded
  let encIn := encPair (encPair encNFA encNat) encUnary
  have hA : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.1) encIn encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hk : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hN : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.2) encIn encUnary := .snd _ _
  have hwf := computableInPolyTime_encNFAWellFormedBool.comp hA
  have hk1 := ComputableInPolyTime.binary_le' (.const 1) hk
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp hwf) (ComputableInPolyTime.bool_not.comp hk1)
  have hallR : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ => Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2))
      encIn (encList encBits) :=
    computableInPolyTime_cappedEnumList
      (computableInPolyTime_encNFANumStates.comp hA) hN fun p => by
        simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
        omega
  have hallX : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ =>
        (Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).filter fun X =>
          decide (X.count true ≤ p.1.2))
      encIn (encList encBits) := by
    refine ComputableInPolyTime.filterWithInput hallR ?_
    have hcnt := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.bitsCountWithInput (ComputableInPolyTime.snd encIn encBits)
        (.const true))
    exact ComputableInPolyTime.binary_le' hcnt (hk.comp (ComputableInPolyTime.fst encIn encBits))
  have hallPos : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ =>
        (Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).flatMap fun R =>
          ((Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).filter fun X =>
            decide (X.count true ≤ p.1.2)).map fun X => (R, X))
      encIn (encList (encPair encBits encBits)) := by
    refine ComputableInPolyTime.flatMapWithInput hallR ?_
    refine ComputableInPolyTime.mapWithInput
      (hallX.comp (ComputableInPolyTime.fst encIn encBits)) ?_
    exact ((ComputableInPolyTime.snd encIn encBits).comp
      (ComputableInPolyTime.fst (encPair encIn encBits) encBits)).prod
      (ComputableInPolyTime.snd (encPair encIn encBits) encBits)
  have hgood : ComputableInPolyTime
      (fun q : ((EncNFA × List (List Bool)) × List (List Bool × List Bool)) ×
          (List Bool × List Bool) => widthGood q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encNFA (encList encBits)) (encList (encPair encBits encBits)))
        (encPair encBits encBits)) encBool := by
    unfold widthGood
    let encQ := encPair
      (encPair (encPair encNFA (encList encBits)) (encList (encPair encBits encBits)))
      (encPair encBits encBits)
    let encQ1 := encPair encQ encUnary
    have hqA : ComputableInPolyTime (fun q : _ => q.1.1.1) encQ encNFA :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hqAllX : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hqM : ComputableInPolyTime (fun q : _ => q.1.2)
        encQ (encList (encPair encBits encBits)) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hqR : ComputableInPolyTime (fun q : _ => q.2.1) encQ encBits :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqX : ComputableInPolyTime (fun q : _ => q.2.2) encQ encBits :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have h1 := ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_hasAcceptBit.comp (hqA.prod hqR)).prod
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_hasAcceptBit.comp (hqA.prod hqX))))
    have h2 : ComputableInPolyTime
        (fun q : _ => (List.range q.1.1.1.numAlpha).any fun a =>
          q.1.1.2.all fun X' =>
            !isValidDuplMove q.1.1.1 a q.2.2 X' ||
              decide ((stepBits q.1.1.1 q.2.1 a, X') ∈ q.1.2))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hqA)) ?_
      refine ComputableInPolyTime.allWithInput
        (hqAllX.comp (ComputableInPolyTime.fst encQ encUnary)) ?_
      have hv := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_isValidDuplMove.comp
          ((((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encBits)).prod
            ((ComputableInPolyTime.snd encQ encUnary).comp
              (ComputableInPolyTime.fst encQ1 encBits))).prod
            (((hqX.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encBits)).prod
              (ComputableInPolyTime.snd encQ1 encBits))))
      have hR' := computableInPolyTime_stepBits.comp
        ((((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
          (ComputableInPolyTime.fst encQ1 encBits)).prod
          ((hqR.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encBits))).prod
          ((ComputableInPolyTime.snd encQ encUnary).comp
            (ComputableInPolyTime.fst encQ1 encBits)))
      have hm := ComputableInPolyTime.decide_mem
        ((hqM.comp (ComputableInPolyTime.fst encQ encUnary)).comp
          (ComputableInPolyTime.fst encQ1 encBits))
        (hR'.prod (ComputableInPolyTime.snd encQ1 encBits))
      exact ComputableInPolyTime.bool_or' hv hm
    exact ComputableInPolyTime.bool_or' h1 h2
  have hbad := computableInPolyTime_filterFixpoint (hA.prod hallX) hallPos (.const [])
    (fun _ => List.nil_sublist _) hgood
  have hs := computableInPolyTime_singletonBits
    (computableInPolyTime_encNFANumStates.comp hA)
    (computableInPolyTime_encNFAStart.comp hA)
  have hres := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_mem hbad (hs.prod hs))
  exact ComputableInPolyTime.ite' hcond (.const false) hres

/-- **EXPTIME upper bound for NFA Width (`arXiv:1811.00483`, Theorem `thm:EXPc`)**:
`WidthProblem ∈ EXP (encPair encNFA encNat)`. -/
theorem widthProblem_mem_EXP : WidthProblem ∈ EXP (encPair encNFA encNat) := by
  have hL : ComputableInPolyTime (fun p : EncNFA × ℕ => p.1.numStates)
      (encPair encNFA encNat) encUnary :=
    computableInPolyTime_encNFANumStates.comp (.fst _ _)
  have hset : WidthProblem = {p | widthDecidePadded (p, 2 ^ p.1.numStates) = true} := by
    ext ⟨A, k⟩
    exact (widthDecidePadded_two_pow_iff A k).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad computableInPolyTime_widthDecidePadded hL

/-- **EXPTIME upper bound for Universal Safety NFA Width (`arXiv:1811.00483`, Section 6.3)**:
`UnivSafetyWidthProblem ∈ EXP (encPair encNFA encNat)`. -/
theorem univSafetyWidthProblem_mem_EXP :
    UnivSafetyWidthProblem ∈ EXP (encPair encNFA encNat) := by
  let Ψ : (EncNFA × ℕ) × ℕ → Bool := fun p =>
    widthDecidePadded p && p.1.1.isSafetyBool && univSafeDecidePadded (p.1.1, p.2)
  have hΨ : ComputableInPolyTime Ψ (encPair (encPair encNFA encNat) encUnary) encBool := by
    have hA : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.1)
        (encPair (encPair encNFA encNat) encUnary) encNFA :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hN : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.2)
        (encPair (encPair encNFA encNat) encUnary) encUnary := .snd _ _
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        (computableInPolyTime_widthDecidePadded.prod
          (computableInPolyTime_encNFAIsSafetyBool.comp hA))).prod
        (computableInPolyTime_univSafeDecidePadded.comp (hA.prod hN)))
  have hL : ComputableInPolyTime (fun p : EncNFA × ℕ => p.1.numStates)
      (encPair encNFA encNat) encUnary :=
    computableInPolyTime_encNFANumStates.comp (.fst _ _)
  have hset : UnivSafetyWidthProblem = {p | Ψ (p, 2 ^ p.1.numStates) = true} := by
    ext ⟨A, k⟩
    simp only [Ψ, Set.mem_ofPred_eq, Bool.and_eq_true, widthDecidePadded_two_pow_iff,
      mem_widthProblem_iff, mem_univSafetyWidthProblem_iff]
    constructor
    · rintro ⟨hwf, hsafe, huniv, hW⟩
      exact ⟨⟨⟨hwf, hW⟩, (A.isSafetyBool_eq_true_iff hwf).2 hsafe⟩,
        (univSafeDecidePadded_two_pow_iff hwf hsafe).2 huniv⟩
    · rintro ⟨⟨⟨hwf, hW⟩, hsafeB⟩, hunivB⟩
      have hsafe := (A.isSafetyBool_eq_true_iff hwf).1 hsafeB
      exact ⟨hwf, hsafe, (univSafeDecidePadded_two_pow_iff hwf hsafe).1 hunivB, hW⟩
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL

/-! ### `MultipebbleSimProblem` and `TrivUnivSafetySimProblem` in `EXP` -/

private def ksimGood (param : (EncNFA × EncNFA) × List (List Bool))
    (M : List (ℕ × List Bool)) (pos : ℕ × List Bool) : Bool :=
  (decide (pos.1 ∈ param.1.1.accept) && !hasAcceptBit param.1.2 pos.2) ||
    (List.range param.1.1.numAlpha).any fun a =>
      (List.range param.1.1.numStates).any fun p' =>
        decide ((pos.1, a, p') ∈ param.1.1.trans) &&
          param.2.all fun X' => !isValidDuplMove param.1.2 a pos.2 X' || decide ((p', X') ∈ M)

private def ksimDecidePadded (p : ((EncNFA × EncNFA) × ℕ) × ℕ) : Bool :=
  let A := p.1.1.1
  let B := p.1.1.2
  let k := p.1.2
  if !A.wellFormedBool || !B.wellFormedBool || !decide (A.numAlpha = B.numAlpha) ||
      !decide (1 ≤ k) then false
  else
    let allX := (Cslib.BitString.enumList (cappedEnum B.numStates p.2)).filter fun X =>
      decide (X.count true ≤ k)
    let allPos := (List.range A.numStates).flatMap fun q => allX.map fun X => (q, X)
    let bad := filterFixpoint ksimGood ((A, B), allX) allPos []
    !decide ((A.start, singletonBits B.numStates B.start) ∈ bad)

private theorem ksimDecidePadded_two_pow_iff (A B : EncNFA) (k : ℕ) :
    ksimDecidePadded (((A, B), k), 2 ^ B.numStates) = true ↔
      ((A, B), k) ∈ MultipebbleSimProblem := by
  rw [mem_multipebbleSimProblem_iff]
  unfold ksimDecidePadded
  by_cases hwfA : A.WellFormed
  · by_cases hwfB : B.WellFormed
    · by_cases hα : A.numAlpha = B.numAlpha
      · by_cases hk : 1 ≤ k
        · have hA_b := A.wellFormedBool_eq_true_iff.2 hwfA
          have hB_b := B.wellFormedBool_eq_true_iff.2 hwfB
          have hα_b : decide (A.numAlpha = B.numAlpha) = true := decide_eq_true hα
          have hk_b : decide (1 ≤ k) = true := decide_eq_true hk
          simp only [hA_b, hB_b, hα_b, hk_b, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, cappedEnum_eq_of_le le_rfl,
            Bool.not_eq_true', decide_eq_false_iff_not]
          set allX := (Cslib.BitString.enumList B.numStates).filter fun X =>
            decide (X.count true ≤ k)
          set allPos := (List.range A.numStates).flatMap fun q => allX.map fun X => (q, X)
          set bad := filterFixpoint ksimGood ((A, B), allX) allPos []
          have hmono : ∀ M₁ M₂ pos, (∀ y ∈ M₁, y ∈ M₂) →
              ksimGood ((A, B), allX) M₁ pos = true → ksimGood ((A, B), allX) M₂ pos = true := by
            intro M₁ M₂ pos hsub hg
            simp only [ksimGood, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
              List.all_eq_true, decide_eq_true_eq] at hg ⊢
            rcases hg with h1 | ⟨a, ha, p', hp', htr, hall⟩
            · exact Or.inl h1
            · refine Or.inr ⟨a, ha, p', hp', htr, fun X' hX' => ?_⟩
              rcases hall X' hX' with hv | hm
              · exact Or.inl hv
              · exact Or.inr (hsub _ hm)
          have hfp := filterFixpoint_lfp_mem_iff (U := allPos) hmono
          have hmem_allX : ∀ X, X ∈ allX ↔
              X.length = B.numStates ∧ (bitsToFinset B.numStates X).card ≤ k := by
            intro X
            simp only [allX, List.mem_filter, mem_enumList_iff_length, decide_eq_true_eq]
            exact ⟨fun ⟨hl, hc⟩ => ⟨hl, by rwa [← count_true_eq_card_bitsToFinset hl]⟩,
              fun ⟨hl, hc⟩ => ⟨hl, by rwa [count_true_eq_card_bitsToFinset hl]⟩⟩
          have hmem_allPos : ∀ p X, (p, X) ∈ allPos ↔
              p < A.numStates ∧ X.length = B.numStates ∧ (bitsToFinset B.numStates X).card ≤ k := by
            intro p X
            simp only [allPos, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
              exists_eq_right_right, hmem_allX]
          constructor
          · intro hnot
            refine ⟨hwfA, hwfB, hα, ?_⟩
            have hstep_good : ∀ p X, (p, X) ∈ allPos → (p, X) ∉ bad →
                ∀ (a : Fin B.numAlpha) (p' : Fin A.numStates),
                (p, a.val, p'.val) ∈ A.trans →
                ∃ X', (p'.val, X') ∈ allPos ∧ (p'.val, X') ∉ bad ∧
                  isValidDuplMove B a.val X X' = true := by
              intro p X hpX hnb a p' htr
              by_contra hno
              push Not at hno
              refine hnb ((hfp (p, X)).2 ⟨hpX, ?_⟩)
              simp only [ksimGood, Bool.or_eq_true, List.any_eq_true, List.mem_range,
                Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              refine Or.inr ⟨a.val, by rw [hα]; exact a.isLt, p'.val, p'.isLt, htr,
                fun X' hX' => ?_⟩
              cases hv : isValidDuplMove B a.val X X'
              · exact Or.inl rfl
              · right
                have hmem' : (p'.val, X') ∈ allPos := by
                  rw [hmem_allPos]
                  obtain ⟨hXl, hXc⟩ := (hmem_allX X').1 hX'
                  exact ⟨p'.isLt, hXl, hXc⟩
                by_contra hnb'
                exact hno X' hmem' hnb' hv
            let chooseNext (pos : ℕ × List Bool) (step : Fin B.numAlpha × Fin A.numStates) :
                ℕ × List Bool :=
              if h : pos ∈ allPos ∧ pos ∉ bad ∧ (pos.1, step.1.val, step.2.val) ∈ A.trans then
                (step.2.val, (hstep_good pos.1 pos.2 h.1 h.2.1 step.1 step.2 h.2.2).choose)
              else pos
            let run (tr : List (Fin B.numAlpha × Fin A.numStates)) : ℕ × List Bool :=
              tr.foldl chooseNext (A.start, singletonBits B.numStates B.start)
            have hrun : ∀ tr, (A.toFinAutomatonAt hwfA hα).IsTrace tr →
                run tr ∈ allPos ∧ run tr ∉ bad ∧
                (run tr).1 = ((A.toFinAutomatonAt hwfA hα).lastState tr).val := by
              intro tr htr
              induction htr with
              | nil =>
                refine ⟨(hmem_allPos _ _).2 ⟨hwfA.start_lt, length_singletonBits _ _, ?_⟩,
                  hnot, ?_⟩
                · rw [bitsToFinset_singletonBits hwfB.start_lt, Finset.card_singleton]; exact hk
                · simp [run, FinAutomaton.lastState_nil, EncNFA.toFinAutomatonAt_start]
              | @snoc tr a p' htr hstep ih =>
                obtain ⟨hmem, hnb, hlast⟩ := ih
                have htr' : ((run tr).1, a.val, p'.val) ∈ A.trans := by
                  rw [hlast]; exact (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).1 hstep
                have hfold : run (tr ++ [(a, p')]) = chooseNext (run tr) (a, p') := by simp [run]
                have hch : chooseNext (run tr) (a, p') =
                    (p'.val, (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose) := by
                  dsimp only [chooseNext]; split_ifs with h
                  · rfl
                  · exact absurd ⟨hmem, hnb, htr'⟩ h
                rw [hfold, hch]
                have hspec := (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose_spec
                exact ⟨hspec.1, hspec.2.1, by simp [FinAutomaton.lastState_append_singleton]⟩
            refine kSim_iff.2 ⟨fun tr => bitsToFinset B.numStates (run tr).2,
              kSimStrategy_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
            · simp only [run, List.foldl_nil, bitsToFinset_singletonBits hwfB.start_lt,
                EncNFA.toFinAutomaton_start]
            · intro tr
              have hall_tr : ∀ l, run l ∈ allPos := by
                intro l
                induction l using List.reverseRecOn with
                | nil =>
                  exact (hmem_allPos _ _).2 ⟨hwfA.start_lt, length_singletonBits _ _, by
                    rw [bitsToFinset_singletonBits hwfB.start_lt, Finset.card_singleton]; exact hk⟩
                | append_singleton l st ihl =>
                  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  dsimp only [chooseNext]
                  split_ifs with h
                  · exact (hstep_good _ _ h.1 h.2.1 st.1 st.2 h.2.2).choose_spec.1
                  · exact ihl
              exact ((hmem_allPos _ _).1 (hall_tr tr)).2.2
            · intro tr a p' htr hstep q' hq'
              obtain ⟨hmem, hnb, hlast⟩ := hrun tr htr
              have htr' : ((run tr).1, a.val, p'.val) ∈ A.trans := by
                rw [hlast]; exact (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).1 hstep
              have hfold : run (tr ++ [(a, p')]) = chooseNext (run tr) (a, p') := by simp [run]
              have hch : chooseNext (run tr) (a, p') =
                  (p'.val, (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose) := by
                dsimp only [chooseNext]; split_ifs with h
                · rfl
                · exact absurd ⟨hmem, hnb, htr'⟩ h
              rw [hfold, hch] at hq'
              have hv := (hstep_good (run tr).1 (run tr).2 hmem hnb a p' htr').choose_spec.2.2
              exact (isValidDuplMove_eq_true_iff hwfB a _ _).1 hv q' hq'
            · intro tr htr haccA
              obtain ⟨hmem, hnb, hlast⟩ := hrun tr htr
              have hacc1 : (run tr).1 ∈ A.accept := by
                rw [hlast]; exact (A.mem_toFinAutomatonAt_accept hwfA hα _).1 haccA
              have haccB : hasAcceptBit B (run tr).2 = true := by
                by_contra hf
                have hf' : hasAcceptBit B (run tr).2 = false := by
                  cases h : hasAcceptBit B (run tr).2 <;> simp_all
                exact hnb ((hfp (run tr)).2 ⟨hmem, by simp [ksimGood, hacc1, hf']⟩)
              exact (hasAcceptBit_eq_true_iff hwfB).1 haccB
          · rintro ⟨_, _, _, hks⟩ hmem
            obtain ⟨σ, hσ⟩ := kSim_iff.1 hks
            obtain ⟨hσ0, hσcard, hσstep, hσacc⟩ := kSimStrategy_iff.1 hσ
            let P (pos : ℕ × List Bool) : Prop :=
              ¬∃ tr : List (Fin B.numAlpha × Fin A.numStates),
                (A.toFinAutomatonAt hwfA hα).IsTrace tr ∧
                ((A.toFinAutomatonAt hwfA hα).lastState tr).val = pos.1 ∧
                bitsToFinset B.numStates pos.2 = σ tr
            have hP : ∀ pos ∈ bad, P pos := by
              refine filterFixpoint_lfp_le fun M pos hM _ hgood ⟨tr, htr, hlast, hX⟩ => ?_
              simp only [ksimGood, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hgood
              rcases hgood with ⟨hacc1, hnoB⟩ | ⟨a, ha, p', hp', htrA, hall⟩
              · have haccA : (A.toFinAutomatonAt hwfA hα).lastState tr ∈
                    (A.toFinAutomatonAt hwfA hα).accept :=
                  (A.mem_toFinAutomatonAt_accept hwfA hα _).2 (hlast.symm ▸ hacc1)
                obtain ⟨q, hqσ, hqB⟩ := hσacc tr htr haccA
                have : hasAcceptBit B pos.2 = true :=
                  (hasAcceptBit_eq_true_iff hwfB).2 ⟨q, hX.symm ▸ hqσ, hqB⟩
                simp [this] at hnoB
              · let a' : Fin B.numAlpha := ⟨a, hα ▸ ha⟩
                let p'' : Fin A.numStates := ⟨p', hp'⟩
                have hstepA : p'' ∈ (A.toFinAutomatonAt hwfA hα).step
                    ((A.toFinAutomatonAt hwfA hα).lastState tr) a' :=
                  (A.mem_toFinAutomatonAt_step hwfA hα _ _ _).2 (by simpa [hlast, a',
                    p''] using htrA)
                let X' := finsetToBits (σ (tr ++ [(a', p'')]))
                have hX'mem : X' ∈ allX := (hmem_allX X').2
                  ⟨length_finsetToBits _, by rw [bitsToFinset_finsetToBits]; exact hσcard _⟩
                rcases hall X' hX'mem with hv | hstepM
                · have hvalid : isValidDuplMove B a pos.2 X' = true :=
                    (isValidDuplMove_eq_true_iff hwfB a' pos.2 X').2 fun q' hq' => by
                      rw [bitsToFinset_finsetToBits] at hq'
                      obtain ⟨q, hq, hqq'⟩ := hσstep tr a' p'' htr hstepA q' hq'
                      exact ⟨q, hX.symm ▸ hq, hqq'⟩
                  simp [hvalid] at hv
                · exact hM _ hstepM ⟨tr ++ [(a', p'')], .snoc htr hstepA,
                    by simp [FinAutomaton.lastState_append_singleton, p''],
                    bitsToFinset_finsetToBits _⟩
            exact hP _ hmem ⟨[], .nil,
              by simp [FinAutomaton.lastState_nil, EncNFA.toFinAutomatonAt_start],
              by rw [bitsToFinset_singletonBits hwfB.start_lt, hσ0, EncNFA.toFinAutomaton_start]⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          have hα_b : decide (A.numAlpha = B.numAlpha) = true := decide_eq_true hα
          simp only [A.wellFormedBool_eq_true_iff.2 hwfA, B.wellFormedBool_eq_true_iff.2 hwfB, hα_b,
            Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.not_true, Bool.not_false,
            Bool.false_or, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, hks⟩
          obtain ⟨σ, hσ⟩ := kSim_iff.1 hks
          obtain ⟨hσ0, hσcard, _, _⟩ := kSimStrategy_iff.1 hσ
          have := hσcard []
          rw [hσ0, Finset.card_singleton] at this
          omega
      · have hα_b : decide (A.numAlpha = B.numAlpha) = false := decide_eq_false hα
        simp only [A.wellFormedBool_eq_true_iff.2 hwfA, B.wellFormedBool_eq_true_iff.2 hwfB, hα_b,
          Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ↓reduceIte,
          Bool.false_eq_true, false_iff]
        rintro ⟨_, _, hα', _⟩; exact hα hα'
    · have hBF : B.wellFormedBool = false := by
        cases h : B.wellFormedBool <;> [rfl; exact absurd (B.wellFormedBool_eq_true_iff.1 h) hwfB]
      simp [hBF, hwfB]
  · have hAF : A.wellFormedBool = false := by
      cases h : A.wellFormedBool <;> [rfl; exact absurd (A.wellFormedBool_eq_true_iff.1 h) hwfA]
    simp [hAF, hwfA]

private theorem computableInPolyTime_ksimDecidePadded :
    ComputableInPolyTime ksimDecidePadded
      (encPair (encPair (encPair encNFA encNFA) encNat) encUnary) encBool := by
  unfold ksimDecidePadded
  let encIn := encPair (encPair (encPair encNFA encNFA) encNat) encUnary
  have hA : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.1) encIn encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hB : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.2) encIn encNFA :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hk : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hN : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.2) encIn encUnary :=
    .snd _ _
  have hcond : ComputableInPolyTime
      (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
        !p.1.1.1.wellFormedBool || !p.1.1.2.wellFormedBool ||
        !decide (p.1.1.1.numAlpha = p.1.1.2.numAlpha) || !decide (1 ≤ p.1.2))
      encIn encBool := by
    have c1 := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_encNFAWellFormedBool.comp hA)
    have c2 := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_encNFAWellFormedBool.comp hB)
    have c3 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq'
      (computableInPolyTime_encNFANumAlpha.comp hA) (computableInPolyTime_encNFANumAlpha.comp hB))
    have c4 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_le' (.const 1) hk)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' c1 c2) c3) c4
  have hallR : ComputableInPolyTime
      (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
        Cslib.BitString.enumList (cappedEnum p.1.1.2.numStates p.2))
      encIn (encList encBits) :=
    computableInPolyTime_cappedEnumList
      (computableInPolyTime_encNFANumStates.comp hB) hN fun p => by
        simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
        omega
  have hallX : ComputableInPolyTime
      (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
        (Cslib.BitString.enumList (cappedEnum p.1.1.2.numStates p.2)).filter fun X =>
          decide (X.count true ≤ p.1.2))
      encIn (encList encBits) := by
    refine ComputableInPolyTime.filterWithInput hallR ?_
    have hcnt := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.bitsCountWithInput (ComputableInPolyTime.snd encIn encBits)
        (.const true))
    exact ComputableInPolyTime.binary_le' hcnt (hk.comp (ComputableInPolyTime.fst encIn encBits))
  have hallPos : ComputableInPolyTime
      (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ =>
        (List.range p.1.1.1.numStates).flatMap fun q =>
          ((Cslib.BitString.enumList (cappedEnum p.1.1.2.numStates p.2)).filter fun X =>
            decide (X.count true ≤ p.1.2)).map fun X => (q, X))
      encIn (encList (encPair encNat encBits)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hA)) ?_
    refine ComputableInPolyTime.mapWithInput
      (hallX.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encBits))).prod
      (ComputableInPolyTime.snd (encPair encIn encUnary) encBits)
  have hgood : ComputableInPolyTime
      (fun q : (((EncNFA × EncNFA) × List (List Bool)) × List (ℕ × List Bool)) ×
          (ℕ × List Bool) => ksimGood q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encNFA encNFA) (encList encBits))
        (encList (encPair encNat encBits))) (encPair encNat encBits)) encBool := by
    unfold ksimGood
    let encQ := encPair (encPair (encPair (encPair encNFA encNFA) (encList encBits))
      (encList (encPair encNat encBits))) (encPair encNat encBits)
    let encQ1 := encPair encQ encUnary
    let encQ2 := encPair encQ1 encUnary
    have hqA : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encNFA :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hqB : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encNFA :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hqAllX : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ (encList encBits) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hqM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList (encPair encNat encBits)) :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hqp : ComputableInPolyTime (fun q : _ => q.2.1) encQ encNat :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqX : ComputableInPolyTime (fun q : _ => q.2.2) encQ encBits :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have h1 := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_mem (computableInPolyTime_encNFAAccept.comp hqA) hqp).prod
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_hasAcceptBit.comp (hqB.prod hqX))))
    have h2 : ComputableInPolyTime
        (fun q : _ => (List.range q.1.1.1.1.numAlpha).any fun a =>
          (List.range q.1.1.1.1.numStates).any fun p' =>
            decide ((q.2.1, a, p') ∈ q.1.1.1.1.trans) &&
              q.1.1.2.all fun X' =>
                !isValidDuplMove q.1.1.1.2 a q.2.2 X' || decide ((p', X') ∈ q.1.2))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hqA)) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp
          (computableInPolyTime_encNFANumStates.comp
            (hqA.comp (ComputableInPolyTime.fst encQ encUnary)))) ?_
      have htr := ComputableInPolyTime.decide_mem
        (computableInPolyTime_encNFATrans.comp
          ((hqA.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encUnary)))
        (((hqp.comp (ComputableInPolyTime.fst encQ encUnary)).comp
          (ComputableInPolyTime.fst encQ1 encUnary)).prod
          ((ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encQ encUnary).comp
              (ComputableInPolyTime.fst encQ1 encUnary))).prod
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.snd encQ1 encUnary))))
      have hall : ComputableInPolyTime
          (fun z : (((((EncNFA × EncNFA) × List (List Bool)) × List (ℕ × List Bool)) ×
              (ℕ × List Bool)) × ℕ) × ℕ =>
            z.1.1.1.1.2.all fun X' =>
              !isValidDuplMove z.1.1.1.1.1.2 z.1.2 z.1.1.2.2 X' ||
                decide ((z.2, X') ∈ z.1.1.1.2))
          encQ2 encBool := by
        refine ComputableInPolyTime.allWithInput
          ((hqAllX.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encUnary)) ?_
        have hv := ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_isValidDuplMove.comp
            (((((hqB.comp (ComputableInPolyTime.fst encQ encUnary)).comp
              (ComputableInPolyTime.fst encQ1 encUnary)).comp
                (ComputableInPolyTime.fst encQ2 encBits)).prod
              (((ComputableInPolyTime.snd encQ encUnary).comp
                (ComputableInPolyTime.fst encQ1 encUnary)).comp
                  (ComputableInPolyTime.fst encQ2 encBits))).prod
              ((((hqX.comp (ComputableInPolyTime.fst encQ encUnary)).comp
                (ComputableInPolyTime.fst encQ1 encUnary)).comp
                  (ComputableInPolyTime.fst encQ2 encBits)).prod
                (ComputableInPolyTime.snd encQ2 encBits))))
        have hm := ComputableInPolyTime.decide_mem
          (((hqM.comp (ComputableInPolyTime.fst encQ encUnary)).comp
            (ComputableInPolyTime.fst encQ1 encUnary)).comp
              (ComputableInPolyTime.fst encQ2 encBits))
          ((ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encQ1 encUnary).comp
              (ComputableInPolyTime.fst encQ2 encBits))).prod
            (ComputableInPolyTime.snd encQ2 encBits))
        exact ComputableInPolyTime.bool_or' hv hm
      exact ComputableInPolyTime.bool_and.comp (htr.prod hall)
    exact ComputableInPolyTime.bool_or' h1 h2
  have hbad := computableInPolyTime_filterFixpoint ((hA.prod hB).prod hallX) hallPos (.const [])
    (fun _ => List.nil_sublist _) hgood
  have hinit := (computableInPolyTime_encNFAStart.comp hA).prod
    (computableInPolyTime_singletonBits
      (computableInPolyTime_encNFANumStates.comp hB)
      (computableInPolyTime_encNFAStart.comp hB))
  have hres := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hbad hinit)
  exact ComputableInPolyTime.ite' hcond (.const false) hres

/-- **EXPTIME upper bound for Multipebble Simulation (`arXiv:1811.00483`, Section 6.3, Corollary)**:
`MultipebbleSimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat)`. -/
theorem multipebbleSim_mem_EXP :
    MultipebbleSimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat) := by
  have hL : ComputableInPolyTime (fun p : (EncNFA × EncNFA) × ℕ => p.1.2.numStates)
      (encPair (encPair encNFA encNFA) encNat) encUnary :=
    computableInPolyTime_encNFANumStates.comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hset : MultipebbleSimProblem = {p | ksimDecidePadded (p, 2 ^ p.1.2.numStates) = true} := by
    ext ⟨⟨A, B⟩, k⟩
    exact (ksimDecidePadded_two_pow_iff A B k).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad computableInPolyTime_ksimDecidePadded hL

/-- **EXPTIME upper bound for Trivial-to-Universal-Safety Multipebble Simulation**:
`TrivUnivSafetySimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat)`. -/
theorem trivUnivSafetySim_mem_EXP :
    TrivUnivSafetySimProblem ∈ EXP (encPair (encPair encNFA encNFA) encNat) := by
  let Ψ : ((EncNFA × EncNFA) × ℕ) × ℕ → Bool := fun p =>
    decide (p.1.1.1 = EncNFA.triv p.1.1.2.numAlpha) &&
    p.1.1.2.isSafetyBool &&
    univSafeDecidePadded (p.1.1.2, p.2) &&
    ksimDecidePadded p
  have hΨ : ComputableInPolyTime Ψ
      (encPair (encPair (encPair encNFA encNFA) encNat) encUnary) encBool := by
    let encIn := encPair (encPair (encPair encNFA encNFA) encNat) encUnary
    have hA : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.1) encIn encNFA :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hB : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.1.1.2) encIn encNFA :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hN : ComputableInPolyTime (fun p : ((EncNFA × EncNFA) × ℕ) × ℕ => p.2) encIn encUnary :=
      .snd _ _
    have h1 := ComputableInPolyTime.decide_eq' hA
      (computableInPolyTime_encNFATriv.comp (computableInPolyTime_encNFANumAlpha.comp hB))
    have h2 := computableInPolyTime_encNFAIsSafetyBool.comp hB
    have h3 := computableInPolyTime_univSafeDecidePadded.comp (hB.prod hN)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod
        computableInPolyTime_ksimDecidePadded)
  have hL : ComputableInPolyTime (fun p : (EncNFA × EncNFA) × ℕ => p.1.2.numStates)
      (encPair (encPair encNFA encNFA) encNat) encUnary :=
    computableInPolyTime_encNFANumStates.comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hset : TrivUnivSafetySimProblem = {p | Ψ (p, 2 ^ p.1.2.numStates) = true} := by
    ext ⟨⟨A, B⟩, k⟩
    simp only [Ψ, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
      ksimDecidePadded_two_pow_iff, mem_multipebbleSimProblem_iff, mem_trivUnivSafetySimProblem_iff]
    constructor
    · rintro ⟨htr, hwfA, hwfB, hα, hsafe, huniv, hks⟩
      exact ⟨⟨⟨htr, (B.isSafetyBool_eq_true_iff hwfB).2 hsafe⟩,
        (univSafeDecidePadded_two_pow_iff hwfB hsafe).2 huniv⟩, ⟨hwfA, hwfB, hα, hks⟩⟩
    · rintro ⟨⟨⟨htr, hsafeB⟩, hunivB⟩, ⟨hwfA, hwfB, hα, hks⟩⟩
      have hsafe := (B.isSafetyBool_eq_true_iff hwfB).1 hsafeB
      exact ⟨htr, hwfA, hwfB, hα, hsafe,
        (univSafeDecidePadded_two_pow_iff hwfB hsafe).1 hunivB, hks⟩
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL

end Papers.arxiv_1811_00483
