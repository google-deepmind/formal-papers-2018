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
import Mathlib.Order.FixedPoints
import Papers.arxiv_1811_00483.CoBuchiBreakpoint
import Papers.arxiv_1811_00483.WidthExpTime
import Papers.arxiv_1811_00483.WidthExpTimeUpper

/-!
# EXPTIME-Completeness of the CoBüchi Width Problem (Section 7.4)

This module proves the EXPTIME upper bound (`coBuchiWidthProblem_mem_EXP`) and EXPTIME-completeness
(`coBuchiWidthProblem_expComplete`) of the coBüchi width problem (**Section 7.4 Corollary**,
`main.tex:1545`) from Denis Kuperberg and Anirban Majumdar, *Computing the Width of
Non-deterministic Automata* (`arXiv:1811.00483`).

The upper bound executes the three-priority `{0, 1, 2}`-parity fixed point `ν X. μ Y. ν Z`
(`CoBuchiBreakpoint.p2Win`) on the explicit product `fullBreakpoint A × partialBreakpoint A hk`
using three nested calls to `EncNFA.filterFixpoint` under `2 ^ A.numStates` padding.

## Main results

* `coBuchiWidthProblem_mem_EXP`: `CoBuchiWidthProblem ∈ EXP (encPair encNFA encNat)`.
* `coBuchiWidthProblem_expComplete`: **Section 7.4 Corollary** (`main.tex:1545`):
  `PolyTimeComplete @EXP (encPair encNFA encNat) CoBuchiWidthProblem`.
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Bitvector Breakpoint Primitives -/

private abbrev BkPair := List Bool × List Bool
private abbrev BkPos := BkPair × BkPair
private abbrev BkParam := ((EncNFA × List BkPair) × List BkPos) × ℕ

private abbrev encBk : BkPair ↪ List Bool := encPair encBits encBits
private abbrev encPos : BkPos ↪ List Bool := encPair encBk encBk
private abbrev encBkParam : BkParam ↪ List Bool :=
  encPair (encPair (encPair encNFA (encList encBk)) (encList encPos)) encNat

private def isSubsetBits (n : ℕ) (Y X : List Bool) : Bool :=
  (List.range n).all fun q => !bitAt Y q || bitAt X q

private theorem isSubsetBits_eq_true_iff (n : ℕ) (Y X : List Bool) :
    isSubsetBits n Y X = true ↔ bitsToFinset n Y ⊆ bitsToFinset n X := by
  simp only [isSubsetBits, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Finset.subset_iff, mem_bitsToFinset_iff, ← bitAt_eq_getD]
  constructor
  · intro h q hq
    rcases h q.val q.isLt with hf | ht
    · simp [hq] at hf
    · exact ht
  · intro h q hq
    cases hb : bitAt Y q
    · exact Or.inl rfl
    · exact Or.inr (h (x := ⟨q, hq⟩) hb)

private theorem computableInPolyTime_isSubsetBits :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => isSubsetBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
  unfold isSubsetBits
  let encP := encPair (encPair encUnary encBits) encBits
  have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => List.range p.1.1)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  refine ComputableInPolyTime.allWithInput hr ?_
  have hY : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × ℕ => z.1.1.2)
      (encPair encP encUnary) encBits :=
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)).comp (.fst _ _)
  have hX : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × ℕ => z.1.2)
      (encPair encP encUnary) encBits :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hq : ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × ℕ => z.2)
      (encPair encP encUnary) encUnary := .snd _ _
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitAt hY hq))
    (computableInPolyTime_bitAt hX hq)

private def isNonemptyBits (n : ℕ) (Y : List Bool) : Bool :=
  (List.range n).any fun q => bitAt Y q

private theorem isNonemptyBits_eq_true_iff (n : ℕ) (Y : List Bool) :
    isNonemptyBits n Y = true ↔ (bitsToFinset n Y).Nonempty := by
  simp only [isNonemptyBits, List.any_eq_true, List.mem_range, Finset.Nonempty,
    mem_bitsToFinset_iff, ← bitAt_eq_getD]
  exact ⟨fun ⟨q, hq, hb⟩ => ⟨⟨q, hq⟩, hb⟩, fun ⟨q, hb⟩ => ⟨q.val, q.isLt, hb⟩⟩

private theorem computableInPolyTime_isNonemptyBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => isNonemptyBits p.1 p.2)
      (encPair encUnary encBits) encBool := by
  unfold isNonemptyBits
  let encP := encPair encUnary encBits
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encBits)) ?_
  exact computableInPolyTime_bitAt
    ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary)

private def stepAcceptBits (A : EncNFA) (Y : List Bool) (a : ℕ) : List Bool :=
  (List.range A.numStates).map fun q' =>
    decide (q' ∈ A.accept) &&
      (List.range A.numStates).any fun q => bitAt Y q && decide ((q, a, q') ∈ A.trans)

private theorem length_stepAcceptBits (A : EncNFA) (Y : List Bool) (a : ℕ) :
    (stepAcceptBits A Y a).length = A.numStates := by
  simp [stepAcceptBits]

private theorem mem_bitsToFinset_stepAcceptBits {A : EncNFA} (hwf : A.WellFormed)
    (Y : List Bool) (a : Fin A.numAlpha) (q' : Fin A.numStates) :
    q' ∈ bitsToFinset A.numStates (stepAcceptBits A Y a.val) ↔
      q' ∈ stepFinset (A.toFinAutomaton hwf).toPointedNA (bitsToFinset A.numStates Y) a ∧
        q' ∈ (A.toFinAutomaton hwf).accept := by
  rw [mem_bitsToFinset_iff, List.getD_eq_getElem?_getD]
  simp only [stepAcceptBits, List.getElem?_map, List.getElem?_range q'.isLt, Option.map_some,
    Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    mem_stepFinset_iff, EncNFA.mem_toFinAutomaton_step, EncNFA.mem_toFinAutomaton_accept,
    bitAt_eq_getD]
  constructor
  · rintro ⟨hacc, q, hq, hb, htr⟩
    exact ⟨⟨⟨q, hq⟩, mem_bitsToFinset_iff.2 hb, htr⟩, hacc⟩
  · rintro ⟨⟨q, hb, htr⟩, hacc⟩
    exact ⟨hacc, q.val, q.isLt, mem_bitsToFinset_iff.1 hb, htr⟩

private theorem computableInPolyTime_stepAcceptBits :
    ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => stepAcceptBits p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA encBits) encUnary) encBits := by
  unfold stepAcceptBits
  let encP := encPair (encPair encNFA encBits) encUnary
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  have hA : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hY : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.1.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have ha : ComputableInPolyTime (fun p : (EncNFA × List Bool) × ℕ => p.2) encP encUnary :=
    .snd _ _
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hA)) ?_
  have hacc := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFAAccept.comp (hA.comp (ComputableInPolyTime.fst encP encUnary)))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
  have hany : ComputableInPolyTime
      (fun r : ((EncNFA × List Bool) × ℕ) × ℕ =>
        (List.range r.1.1.1.numStates).any fun q =>
          bitAt r.1.1.2 q && decide ((q, r.1.2, r.2) ∈ r.1.1.1.trans))
      encP1 encBool := by
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_encNFANumStates.comp
          (hA.comp (ComputableInPolyTime.fst encP encUnary)))) ?_
    have hb := computableInPolyTime_bitAt
      ((hY.comp (ComputableInPolyTime.fst encP encUnary)).comp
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
  exact ComputableInPolyTime.bool_and.comp (hacc.prod hany)

private def fullBkStepBits (A : EncNFA) (s : BkPair) (a : ℕ) : BkPair :=
  let X' := stepBits A s.1 a
  if isNonemptyBits A.numStates s.2 then (X', stepAcceptBits A s.2 a) else (X', X')

private theorem length_fullBkStepBits (A : EncNFA) (s : BkPair) (a : ℕ) :
    (fullBkStepBits A s a).1.length = A.numStates ∧
      (fullBkStepBits A s a).2.length = A.numStates := by
  unfold fullBkStepBits
  split_ifs <;> exact ⟨length_stepBits _ _ _, by simp [length_stepBits, length_stepAcceptBits]⟩

private theorem computableInPolyTime_fullBkStepBits :
    ComputableInPolyTime (fun p : (EncNFA × BkPair) × ℕ => fullBkStepBits p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA encBk) encUnary) encBk := by
  unfold fullBkStepBits
  let encP := encPair (encPair encNFA encBk) encUnary
  have hA : ComputableInPolyTime (fun p : (EncNFA × BkPair) × ℕ => p.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hX : ComputableInPolyTime (fun p : (EncNFA × BkPair) × ℕ => p.1.2.1) encP encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hY : ComputableInPolyTime (fun p : (EncNFA × BkPair) × ℕ => p.1.2.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have ha : ComputableInPolyTime (fun p : (EncNFA × BkPair) × ℕ => p.2) encP encUnary := .snd _ _
  have hX' := computableInPolyTime_stepBits.comp ((hA.prod hX).prod ha)
  have hY' := computableInPolyTime_stepAcceptBits.comp ((hA.prod hY).prod ha)
  have hne := computableInPolyTime_isNonemptyBits.comp
    ((computableInPolyTime_encNFANumStates.comp hA).prod hY)
  exact ComputableInPolyTime.ite' hne (hX'.prod hY') (hX'.prod hX')

private def isValidPartialBkStep (A : EncNFA) (k a : ℕ) (s t : BkPair) : Bool :=
  let X' := stepBits A s.1 a
  let hReach :=
    if decide (X'.count true ≤ k) then
      isSubsetBits A.numStates t.1 X' && isSubsetBits A.numStates X' t.1
    else
      isSubsetBits A.numStates t.1 X' && decide (t.1.count true = k)
  let hGood :=
    if isNonemptyBits A.numStates s.2 then
      let Y' := stepAcceptBits A s.2 a
      (List.range A.numStates).all fun q =>
        decide (bitAt t.2 q = (bitAt t.1 q && bitAt Y' q))
    else
      (List.range A.numStates).all fun q =>
        decide (bitAt t.2 q = bitAt t.1 q)
  hReach && hGood

private theorem computableInPolyTime_isValidPartialBkStep :
    ComputableInPolyTime
      (fun p : ((EncNFA × ℕ) × ℕ) × (BkPair × BkPair) =>
        isValidPartialBkStep p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNFA encNat) encUnary) (encPair encBk encBk)) encBool := by
  unfold isValidPartialBkStep
  let encP := encPair (encPair (encPair encNFA encNat) encUnary) (encPair encBk encBk)
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hk : ComputableInPolyTime (fun p : _ => p.1.1.2) encP encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have ha : ComputableInPolyTime (fun p : _ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hsX : ComputableInPolyTime (fun p : _ => p.2.1.1) encP encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hsY : ComputableInPolyTime (fun p : _ => p.2.1.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have htX : ComputableInPolyTime (fun p : _ => p.2.2.1) encP encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have htY : ComputableInPolyTime (fun p : _ => p.2.2.2) encP encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hn := computableInPolyTime_encNFANumStates.comp hA
  have hX' := computableInPolyTime_stepBits.comp ((hA.prod hsX).prod ha)
  have hY' := computableInPolyTime_stepAcceptBits.comp ((hA.prod hsY).prod ha)
  have hcntX' := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.bitsCountWithInput hX' (.const true))
  have hcnttX := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.bitsCountWithInput htX (.const true))
  have hsub1 := computableInPolyTime_isSubsetBits.comp ((hn.prod htX).prod hX')
  have hsub2 := computableInPolyTime_isSubsetBits.comp ((hn.prod hX').prod htX)
  have hReach := ComputableInPolyTime.ite'
    (ComputableInPolyTime.binary_le' hcntX' hk)
    (ComputableInPolyTime.bool_and.comp (hsub1.prod hsub2))
    (ComputableInPolyTime.bool_and.comp (hsub1.prod (ComputableInPolyTime.decide_eq' hcnttX hk)))
  have hne := computableInPolyTime_isNonemptyBits.comp (hn.prod hsY)
  have hGood1 : ComputableInPolyTime
      (fun p : ((EncNFA × ℕ) × ℕ) × (BkPair × BkPair) =>
        (List.range p.1.1.1.numStates).all fun q =>
          decide (bitAt p.2.2.2 q =
            (bitAt p.2.2.1 q && bitAt (stepAcceptBits p.1.1.1 p.2.1.2 p.1.2) q)))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.fst encP encUnary
    have hq := ComputableInPolyTime.snd encP encUnary
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_bitAt (htY.comp hp) hq)
      (ComputableInPolyTime.bool_and.comp
        ((computableInPolyTime_bitAt (htX.comp hp) hq).prod
          (computableInPolyTime_bitAt (hY'.comp hp) hq)))
  have hGood2 : ComputableInPolyTime
      (fun p : ((EncNFA × ℕ) × ℕ) × (BkPair × BkPair) =>
        (List.range p.1.1.1.numStates).all fun q =>
          decide (bitAt p.2.2.2 q = bitAt p.2.2.1 q))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.fst encP encUnary
    have hq := ComputableInPolyTime.snd encP encUnary
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_bitAt (htY.comp hp) hq)
      (computableInPolyTime_bitAt (htX.comp hp) hq)
  exact ComputableInPolyTime.bool_and.comp
    (hReach.prod (ComputableInPolyTime.ite' hne hGood1 hGood2))

/-! ### Three-Priority `{0, 1, 2}`-Parity Bitvector Fixed Point -/

private def p2CPreBits (A : EncNFA) (k : ℕ) (allB : List BkPair)
    (S : List BkPos) (v : BkPos) : Bool :=
  (List.range A.numAlpha).all fun a =>
    let d' := fullBkStepBits A v.1 a
    allB.any fun b' => isValidPartialBkStep A k a v.2 b' && decide ((d', b') ∈ S)

private theorem computableInPolyTime_p2CPreBits :
    ComputableInPolyTime
      (fun p : (((EncNFA × ℕ) × List BkPair) × List BkPos) × BkPos =>
        p2CPreBits p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNFA encNat) (encList encBk)) (encList encPos)) encPos)
      encBool := by
  unfold p2CPreBits
  let encP := encPair (encPair (encPair (encPair encNFA encNat) (encList encBk))
    (encList encPos)) encPos
  let encP1 := encPair encP encUnary
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hk : ComputableInPolyTime (fun p : _ => p.1.1.1.2) encP encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hallB : ComputableInPolyTime (fun p : _ => p.1.1.2) encP (encList encBk) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hS : ComputableInPolyTime (fun p : _ => p.1.2) encP (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv1 : ComputableInPolyTime (fun p : _ => p.2.1) encP encBk :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hv2 : ComputableInPolyTime (fun p : _ => p.2.2) encP encBk :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hA)) ?_
  have hp1 := ComputableInPolyTime.fst encP encUnary
  have ha1 := ComputableInPolyTime.snd encP encUnary
  have hd' := computableInPolyTime_fullBkStepBits.comp
    (((hA.comp hp1).prod (hv1.comp hp1)).prod ha1)
  refine ComputableInPolyTime.anyWithInput (hallB.comp hp1) ?_
  have hz := ComputableInPolyTime.fst encP1 encBk
  have hb' := ComputableInPolyTime.snd encP1 encBk
  have hval := computableInPolyTime_isValidPartialBkStep.comp
    (((((hA.comp hp1).comp hz).prod ((hk.comp hp1).comp hz)).prod (ha1.comp hz)).prod
      (((hv2.comp hp1).comp hz).prod hb'))
  have hmem := ComputableInPolyTime.decide_mem ((hS.comp hp1).comp hz) ((hd'.comp hz).prod hb')
  exact ComputableInPolyTime.bool_and.comp (hval.prod hmem)

private def p2OpBits (p : (BkParam × List BkPos) × List BkPos)
    (Z : List BkPos) (v : BkPos) : Bool :=
  let A := p.1.1.1.1.1
  let allB := p.1.1.1.1.2
  let k := p.1.1.2
  let X := p.1.2
  let Y := p.2
  if !isNonemptyBits A.numStates v.1.2 then
    p2CPreBits A k allB X v
  else if !isNonemptyBits A.numStates v.2.2 then
    p2CPreBits A k allB Y v
  else
    p2CPreBits A k allB Z v

private theorem computableInPolyTime_p2OpBits :
    ComputableInPolyTime
      (fun q : (((BkParam × List BkPos) × List BkPos) × List BkPos) × BkPos =>
        p2OpBits q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encBkParam (encList encPos)) (encList encPos))
        (encList encPos)) encPos) encBool := by
  unfold p2OpBits
  let encQ := encPair (encPair (encPair (encPair encBkParam (encList encPos)) (encList encPos))
    (encList encPos)) encPos
  have hPar : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encBkParam :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hA : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.1) encQ encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hPar))
  have hallB : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.2) encQ (encList encBk) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hPar))
  have hk : ComputableInPolyTime (fun q : _ => q.1.1.1.1.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp hPar
  have hX : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hY : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hZ : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encPos := .snd _ _
  have hn := computableInPolyTime_encNFANumStates.comp hA
  have hf1 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_isNonemptyBits.comp
      (hn.prod ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hv))))
  have hf2 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_isNonemptyBits.comp
      (hn.prod ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hv))))
  have hbase := (hA.prod hk).prod hallB
  have hpreX := computableInPolyTime_p2CPreBits.comp ((hbase.prod hX).prod hv)
  have hpreY := computableInPolyTime_p2CPreBits.comp ((hbase.prod hY).prod hv)
  have hpreZ := computableInPolyTime_p2CPreBits.comp ((hbase.prod hZ).prod hv)
  exact ComputableInPolyTime.ite' hf1 hpreX (ComputableInPolyTime.ite' hf2 hpreY hpreZ)

private def p2InnerBits (param : BkParam) (X Y : List BkPos) : List BkPos :=
  filterFixpoint p2OpBits ((param, X), Y) param.1.2 param.1.2

private theorem computableInPolyTime_p2InnerBits :
    ComputableInPolyTime
      (fun p : (BkParam × List BkPos) × List BkPos => p2InnerBits p.1.1 p.1.2 p.2)
      (encPair (encPair encBkParam (encList encPos)) (encList encPos)) (encList encPos) := by
  unfold p2InnerBits
  let encP := encPair (encPair encBkParam (encList encPos)) (encList encPos)
  have hU : ComputableInPolyTime (fun p : (BkParam × List BkPos) × List BkPos => p.1.1.1.2)
      encP (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  exact computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU hU
    (fun _ => List.Sublist.refl _) computableInPolyTime_p2OpBits

private def p2MidGood (p : BkParam × List BkPos) (Y : List BkPos) (v : BkPos) : Bool :=
  decide (v ∈ p2InnerBits p.1 p.2 Y)

private theorem computableInPolyTime_p2MidGood :
    ComputableInPolyTime
      (fun q : ((BkParam × List BkPos) × List BkPos) × BkPos => p2MidGood q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encBkParam (encList encPos))
        (encList encPos)) encPos) encBool := by
  unfold p2MidGood
  exact ComputableInPolyTime.decide_mem
    (computableInPolyTime_p2InnerBits.comp (.fst _ _)) (.snd _ _)

private def p2MidBits (param : BkParam) (X : List BkPos) : List BkPos :=
  filterFixpoint p2MidGood (param, X) param.1.2 []

private theorem computableInPolyTime_p2MidBits :
    ComputableInPolyTime (fun p : BkParam × List BkPos => p2MidBits p.1 p.2)
      (encPair encBkParam (encList encPos)) (encList encPos) := by
  unfold p2MidBits
  let encP := encPair encBkParam (encList encPos)
  have hU : ComputableInPolyTime (fun p : BkParam × List BkPos => p.1.1.2) encP (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  exact computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU (.const [])
    (fun _ => List.nil_sublist _) computableInPolyTime_p2MidGood

private def p2WinGood (param : BkParam) (X : List BkPos) (v : BkPos) : Bool :=
  decide (v ∈ p2MidBits param X)

private theorem computableInPolyTime_p2WinGood :
    ComputableInPolyTime
      (fun q : (BkParam × List BkPos) × BkPos => p2WinGood q.1.1 q.1.2 q.2)
      (encPair (encPair encBkParam (encList encPos)) encPos) encBool := by
  unfold p2WinGood
  exact ComputableInPolyTime.decide_mem
    (computableInPolyTime_p2MidBits.comp (.fst _ _)) (.snd _ _)

private def p2WinBits (param : BkParam) : List BkPos :=
  filterFixpoint p2WinGood param param.1.2 param.1.2

private theorem computableInPolyTime_p2WinBits :
    ComputableInPolyTime p2WinBits encBkParam (encList encPos) := by
  unfold p2WinBits
  have hU : ComputableInPolyTime (fun p : BkParam => p.1.2) encBkParam (encList encPos) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  exact computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU hU
    (fun _ => List.Sublist.refl _) computableInPolyTime_p2WinGood

/-! ### Padded EXPTIME Decider for `CoBuchiWidthProblem` -/

private def coBuchiWidthDecidePadded (p : (EncNFA × ℕ) × ℕ) : Bool :=
  let A := p.1.1
  let k := p.1.2
  if !A.wellFormedBool || !decide (1 ≤ k) then false
  else if decide (A.numStates ≤ k) then true
  else
    let allR := Cslib.BitString.enumList (cappedEnum A.numStates p.2)
    let allD : List BkPair := allR.flatMap fun X =>
      (allR.filter fun Y => isSubsetBits A.numStates Y X).map fun Y => (X, Y)
    let allB : List BkPair := (allR.filter fun X => decide (X.count true ≤ k)).flatMap fun X =>
      (allR.filter fun Y => isSubsetBits A.numStates Y X).map fun Y => (X, Y)
    let allPos : List BkPos := allD.flatMap fun d => allB.map fun b => (d, b)
    let W := p2WinBits (((A, allB), allPos), k)
    let s0 := singletonBits A.numStates A.start
    decide (((s0, s0), (s0, s0)) ∈ W)

private theorem computableInPolyTime_coBuchiWidthDecidePadded :
    ComputableInPolyTime coBuchiWidthDecidePadded
      (encPair (encPair encNFA encNat) encUnary) encBool := by
  unfold coBuchiWidthDecidePadded
  let encIn := encPair (encPair encNFA encNat) encUnary
  have hA : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.1) encIn encNFA :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hk : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hN : ComputableInPolyTime (fun p : (EncNFA × ℕ) × ℕ => p.2) encIn encUnary := .snd _ _
  have hn := computableInPolyTime_encNFANumStates.comp hA
  have hcond1 := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_encNFAWellFormedBool.comp hA))
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_le' (.const 1) hk))
  have hcond2 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hn) hk
  have hallR : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ => Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2))
      encIn (encList encBits) :=
    computableInPolyTime_cappedEnumList hn hN fun p => by
      simp only [encIn, encPair_apply, encUnary_apply, List.length_append, List.length_replicate]
      omega
  have hallD : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ =>
        (Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).flatMap fun X =>
          ((Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).filter fun Y =>
            isSubsetBits p.1.1.numStates Y X).map fun Y => (X, Y))
      encIn (encList encBk) := by
    refine ComputableInPolyTime.flatMapWithInput hallR ?_
    have hp := ComputableInPolyTime.fst encIn encBits
    have hX := ComputableInPolyTime.snd encIn encBits
    have hfilt : ComputableInPolyTime
        (fun z : ((EncNFA × ℕ) × ℕ) × List Bool =>
          (Cslib.BitString.enumList (cappedEnum z.1.1.1.numStates z.1.2)).filter fun Y =>
            isSubsetBits z.1.1.1.numStates Y z.2)
        (encPair encIn encBits) (encList encBits) := by
      refine ComputableInPolyTime.filterWithInput (hallR.comp hp) ?_
      exact computableInPolyTime_isSubsetBits.comp
        ((((hn.comp hp).comp (.fst _ _)).prod (.snd _ _)).prod (hX.comp (.fst _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (hX.comp (.fst _ _)).prod (.snd _ _)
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
  have hallB : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ =>
        ((Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).filter fun X =>
          decide (X.count true ≤ p.1.2)).flatMap fun X =>
          ((Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)).filter fun Y =>
            isSubsetBits p.1.1.numStates Y X).map fun Y => (X, Y))
      encIn (encList encBk) := by
    refine ComputableInPolyTime.flatMapWithInput hallX ?_
    have hp := ComputableInPolyTime.fst encIn encBits
    have hX := ComputableInPolyTime.snd encIn encBits
    have hfilt : ComputableInPolyTime
        (fun z : ((EncNFA × ℕ) × ℕ) × List Bool =>
          (Cslib.BitString.enumList (cappedEnum z.1.1.1.numStates z.1.2)).filter fun Y =>
            isSubsetBits z.1.1.1.numStates Y z.2)
        (encPair encIn encBits) (encList encBits) := by
      refine ComputableInPolyTime.filterWithInput (hallR.comp hp) ?_
      exact computableInPolyTime_isSubsetBits.comp
        ((((hn.comp hp).comp (.fst _ _)).prod (.snd _ _)).prod (hX.comp (.fst _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (hX.comp (.fst _ _)).prod (.snd _ _)
  have hallPos : ComputableInPolyTime
      (fun p : (EncNFA × ℕ) × ℕ =>
        let allR := Cslib.BitString.enumList (cappedEnum p.1.1.numStates p.2)
        let allD := allR.flatMap fun X =>
          (allR.filter fun Y => isSubsetBits p.1.1.numStates Y X).map fun Y => (X, Y)
        let allB := (allR.filter fun X => decide (X.count true ≤ p.1.2)).flatMap fun X =>
          (allR.filter fun Y => isSubsetBits p.1.1.numStates Y X).map fun Y => (X, Y)
        allD.flatMap fun d => allB.map fun b => (d, b))
      encIn (encList encPos) := by
    refine ComputableInPolyTime.flatMapWithInput hallD ?_
    refine ComputableInPolyTime.mapWithInput (hallB.comp (ComputableInPolyTime.fst encIn encBk)) ?_
    exact ((ComputableInPolyTime.snd encIn encBk).comp (.fst _ _)).prod (.snd _ _)
  have hW := computableInPolyTime_p2WinBits.comp (((hA.prod hallB).prod hallPos).prod hk)
  have hs0 := computableInPolyTime_singletonBits hn (computableInPolyTime_encNFAStart.comp hA)
  have hres := ComputableInPolyTime.decide_mem hW ((hs0.prod hs0).prod (hs0.prod hs0))
  exact ComputableInPolyTime.ite' hcond1 (.const false)
    (ComputableInPolyTime.ite' hcond2 (.const true) hres)

/-! ### Correctness of `coBuchiWidthDecidePadded` against `p2Win` -/

private def bkPairOfState {n : ℕ} (s : BreakpointState (Fin n)) : BkPair :=
  (finsetToBits s.reach, finsetToBits s.good)

private def bkPairOfBounded {n k : ℕ} (s : BoundedBreakpointState (Fin n) k) : BkPair :=
  (finsetToBits s.reach, finsetToBits s.good)

private def bkPosOfPair {n k : ℕ}
    (v : BreakpointState (Fin n) × BoundedBreakpointState (Fin n) k) : BkPos :=
  (bkPairOfState v.1, bkPairOfBounded v.2)

private theorem bkPairOfState_inj {n : ℕ} {s₁ s₂ : BreakpointState (Fin n)}
    (h : bkPairOfState s₁ = bkPairOfState s₂) : s₁ = s₂ := by
  have h1 := congrArg (bitsToFinset n ∘ Prod.fst) h
  have h2 := congrArg (bitsToFinset n ∘ Prod.snd) h
  simp only [bkPairOfState, Function.comp_apply, bitsToFinset_finsetToBits] at h1 h2
  exact BreakpointState.ext h1 h2

private theorem bkPairOfBounded_inj {n k : ℕ} {s₁ s₂ : BoundedBreakpointState (Fin n) k}
    (h : bkPairOfBounded s₁ = bkPairOfBounded s₂) : s₁ = s₂ := by
  have h1 := congrArg (bitsToFinset n ∘ Prod.fst) h
  have h2 := congrArg (bitsToFinset n ∘ Prod.snd) h
  simp only [bkPairOfBounded, Function.comp_apply, bitsToFinset_finsetToBits] at h1 h2
  exact BoundedBreakpointState.ext h1 h2

private theorem bkPosOfPair_inj {n k : ℕ}
    {v₁ v₂ : BreakpointState (Fin n) × BoundedBreakpointState (Fin n) k}
    (h : bkPosOfPair v₁ = bkPosOfPair v₂) : v₁ = v₂ :=
  Prod.ext (bkPairOfState_inj (congrArg Prod.fst h)) (bkPairOfBounded_inj (congrArg Prod.snd h))

private theorem coBuchiWidthDecidePadded_two_pow_iff (A : EncNFA) (k : ℕ) :
    coBuchiWidthDecidePadded ((A, k), 2 ^ A.numStates) = true ↔ (A, k) ∈ CoBuchiWidthProblem := by
  rw [mem_coBuchiWidthProblem_iff]
  unfold coBuchiWidthDecidePadded
  by_cases hwf : A.WellFormed
  · have hwfB : A.wellFormedBool = true := A.wellFormedBool_eq_true_iff.2 hwf
    by_cases hk1 : 1 ≤ k
    · have hk1B : decide (1 ≤ k) = true := decide_eq_true hk1
      by_cases hkn : A.numStates ≤ k
      · have hknB : decide (A.numStates ≤ k) = true := decide_eq_true hkn
        simp only [hwfB, hk1B, hknB, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          true_iff]
        refine ⟨hwf, ((A.toFinAutomaton hwf).toPointedNA.widthInfLe_card _).mono ?_⟩
        simpa using hkn
      · have hknB : decide (A.numStates ≤ k) = false := decide_eq_false hkn
        simp only [hwfB, hk1B, hknB, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          cappedEnum_eq_of_le le_rfl, decide_eq_true_eq]
        let A' := A.toFinAutomaton hwf
        let D := fullBreakpoint A'
        let B := partialBreakpoint A' hk1
        set allR := Cslib.BitString.enumList A.numStates
        set allD : List BkPair := allR.flatMap fun X =>
          (allR.filter fun Y => isSubsetBits A.numStates Y X).map fun Y => (X, Y)
        set allB : List BkPair := (allR.filter fun X => decide (X.count true ≤ k)).flatMap fun X =>
          (allR.filter fun Y => isSubsetBits A.numStates Y X).map fun Y => (X, Y)
        set allPos : List BkPos := allD.flatMap fun d => allB.map fun b => (d, b)
        set param : BkParam := (((A, allB), allPos), k)
        have hmem_allD : ∀ d : BkPair, d ∈ allD ↔ ∃ s : BreakpointState (Fin A.numStates),
            d = bkPairOfState s := by
          intro ⟨X, Y⟩
          simp only [allD, allR, List.mem_flatMap, List.mem_map, List.mem_filter,
            mem_enumList_iff_length, Prod.mk.injEq, isSubsetBits_eq_true_iff]
          constructor
          · rintro ⟨X', hX', Y', ⟨hY', hsub⟩, rfl, rfl⟩
            refine ⟨⟨bitsToFinset A.numStates X', bitsToFinset A.numStates Y', hsub⟩, ?_⟩
            simp [bkPairOfState, finsetToBits_bitsToFinset hX', finsetToBits_bitsToFinset hY']
          · rintro ⟨s, h⟩
            cases h
            refine ⟨finsetToBits s.reach, length_finsetToBits _,
              finsetToBits s.good, ⟨length_finsetToBits _, ?_⟩, rfl, rfl⟩
            simpa [bitsToFinset_finsetToBits] using s.good_subset
        have hmem_allB : ∀ b : BkPair, b ∈ allB ↔
            ∃ s : BoundedBreakpointState (Fin A.numStates) k, b = bkPairOfBounded s := by
          intro ⟨X, Y⟩
          simp only [allB, allR, List.mem_flatMap, List.mem_map, List.mem_filter,
            mem_enumList_iff_length, Prod.mk.injEq, isSubsetBits_eq_true_iff, decide_eq_true_eq]
          constructor
          · rintro ⟨X', ⟨hX', hcnt⟩, Y', ⟨hY', hsub⟩, rfl, rfl⟩
            have hcard : (bitsToFinset A.numStates X').card ≤ k := by
              rwa [← count_true_eq_card_bitsToFinset hX']
            refine ⟨⟨bitsToFinset A.numStates X', bitsToFinset A.numStates Y', hcard, hsub⟩, ?_⟩
            simp [bkPairOfBounded, finsetToBits_bitsToFinset hX', finsetToBits_bitsToFinset hY']
          · rintro ⟨s, h⟩
            cases h
            refine ⟨finsetToBits s.reach, ⟨length_finsetToBits _, ?_⟩,
              finsetToBits s.good, ⟨length_finsetToBits _, ?_⟩, rfl, rfl⟩
            · rw [count_true_eq_card_bitsToFinset (length_finsetToBits _),
                bitsToFinset_finsetToBits]
              exact s.card_le
            · simpa [bitsToFinset_finsetToBits] using s.good_subset
        have hmem_allPos : ∀ p : BkPos, p ∈ allPos ↔
            ∃ v : BreakpointState (Fin A.numStates) × BoundedBreakpointState (Fin A.numStates) k,
              p = bkPosOfPair v := by
          intro ⟨d, b⟩
          simp only [allPos, List.mem_flatMap, List.mem_map, Prod.mk.injEq, hmem_allD, hmem_allB]
          constructor
          · rintro ⟨_, ⟨sD, rfl⟩, _, ⟨sB, rfl⟩, rfl, rfl⟩
            exact ⟨(sD, sB), rfl⟩
          · rintro ⟨⟨sD, sB⟩, h⟩
            cases h
            exact ⟨bkPairOfState sD, ⟨sD, rfl⟩, bkPairOfBounded sB, ⟨sB, rfl⟩, rfl, rfl⟩
        have hfullStep : ∀ (s : BreakpointState (Fin A.numStates)) (a : Fin A.numAlpha),
            fullBkStepBits A (bkPairOfState s) a.val =
              bkPairOfState (fullBreakpointStep A' s a) := by
          intro s a
          have hlen := length_fullBkStepBits A (bkPairOfState s) a.val
          apply Prod.ext
          · rw [← finsetToBits_bitsToFinset hlen.1]
            congr 1
            have hX : bitsToFinset A.numStates (fullBkStepBits A (bkPairOfState s) a.val).1 =
                stepFinset A'.toPointedNA s.reach a := by
              have h1 : (fullBkStepBits A (bkPairOfState s) a.val).1 =
                  stepBits A (finsetToBits s.reach) a.val := by
                unfold fullBkStepBits; split_ifs <;> rfl
              rw [h1]
              ext q
              have hcoe := coe_bitsToFinset_stepBits hwf (finsetToBits s.reach) a
              rw [← Finset.mem_coe, hcoe, PointedNA.mem_stepSet, mem_stepFinset_iff]
              simp [A', bitsToFinset_finsetToBits]
            rw [hX, fullBreakpointStep_reach]
          · rw [← finsetToBits_bitsToFinset hlen.2]
            congr 1
            ext q
            rw [mem_fullBreakpointStep_good_iff]
            unfold fullBkStepBits
            by_cases hne : s.good.Nonempty
            · have hneB : isNonemptyBits A.numStates (bkPairOfState s).2 = true := by
                rw [isNonemptyBits_eq_true_iff]
                simpa [bkPairOfState, bitsToFinset_finsetToBits] using hne
              simp only [hneB, ↓reduceIte, hne, hne.ne_empty, false_and, false_or, true_and]
              simpa [bkPairOfState, A', bitsToFinset_finsetToBits] using
                mem_bitsToFinset_stepAcceptBits hwf (finsetToBits s.good) a q
            · have he : s.good = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
              have hneB : isNonemptyBits A.numStates (bkPairOfState s).2 = false := by
                cases hb : isNonemptyBits A.numStates (bkPairOfState s).2 with
                | false => rfl
                | true =>
                  rw [isNonemptyBits_eq_true_iff] at hb
                  exact absurd (by simpa [bkPairOfState, bitsToFinset_finsetToBits] using hb) hne
              simp only [hneB, Bool.false_eq_true, ↓reduceIte, he, true_and,
                Finset.not_nonempty_empty, false_and, or_false]
              dsimp only [bkPairOfState]
              have hcoe := coe_bitsToFinset_stepBits hwf (finsetToBits s.reach) a
              rw [← Finset.mem_coe, hcoe, PointedNA.mem_stepSet, mem_stepFinset_iff]
              simp [A', bitsToFinset_finsetToBits]
        have hpartStep : ∀ (s t : BoundedBreakpointState (Fin A.numStates) k) (a : Fin A.numAlpha),
            isValidPartialBkStep A k a.val (bkPairOfBounded s) (bkPairOfBounded t) = true ↔
              t ∈ B.step s a := by
          intro s t a
          rw [partialBreakpoint_mem_step_iff]
          unfold isValidPartialBkStep
          set X' := stepBits A (bkPairOfBounded s).1 a.val
          have hX'len : X'.length = A.numStates := length_stepBits _ _ _
          have hX'set : bitsToFinset A.numStates X' = stepFinset A'.toPointedNA s.reach a := by
            ext q
            dsimp only [X', bkPairOfBounded]
            have hcoe := coe_bitsToFinset_stepBits hwf (finsetToBits s.reach) a
            rw [← Finset.mem_coe, hcoe, PointedNA.mem_stepSet, mem_stepFinset_iff]
            simp [A', bitsToFinset_finsetToBits]
          have hX'cnt : X'.count true = (stepFinset A'.toPointedNA s.reach a).card := by
            rw [count_true_eq_card_bitsToFinset hX'len, hX'set]
          have htcnt : (bkPairOfBounded t).1.count true = t.reach.card := by
            dsimp only [bkPairOfBounded]
            rw [count_true_eq_card_bitsToFinset (length_finsetToBits _),
              bitsToFinset_finsetToBits]
          simp only [Bool.and_eq_true]
          apply and_congr
          · rw [hX'cnt]
            by_cases hle : (stepFinset A'.toPointedNA s.reach a).card ≤ k
            · simp only [hle, decide_true, ↓reduceIte, Bool.and_eq_true, isSubsetBits_eq_true_iff,
                bkPairOfBounded, bitsToFinset_finsetToBits, hX'set]
              exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2,
                fun h => ⟨h.subset, h.symm.subset⟩⟩
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                isSubsetBits_eq_true_iff, decide_eq_true_eq, htcnt]
              simp only [bkPairOfBounded, bitsToFinset_finsetToBits, hX'set]
          · by_cases hne : s.good.Nonempty
            · have hneB : isNonemptyBits A.numStates (bkPairOfBounded s).2 = true := by
                rw [isNonemptyBits_eq_true_iff]
                simpa [bkPairOfBounded, bitsToFinset_finsetToBits] using hne
              simp only [hneB, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq,
                hne, hne.ne_empty, false_and, false_or, true_and]
              constructor
              · intro hall q
                have hq := hall q.val q.isLt
                have ht2 : bitAt (bkPairOfBounded t).2 q.val = true ↔ q ∈ t.good := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff, bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have ht1 : bitAt (bkPairOfBounded t).1 q.val = true ↔ q ∈ t.reach := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff, bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have hY' : bitAt (stepAcceptBits A (bkPairOfBounded s).2 a.val) q.val = true ↔
                    (∃ r ∈ s.good, q ∈ A'.step r a) ∧ q ∈ A'.accept := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff, mem_bitsToFinset_stepAcceptBits hwf,
                    mem_stepFinset_iff]
                  simp [bkPairOfBounded, bitsToFinset_finsetToBits, A']
                rw [← ht2, hq, Bool.and_eq_true, ht1, hY']
              · intro hall q hq
                have hiff := hall ⟨q, hq⟩
                have ht2 : bitAt (bkPairOfBounded t).2 q = true ↔ ⟨q, hq⟩ ∈ t.good := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨q, hq⟩), bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have ht1 : bitAt (bkPairOfBounded t).1 q = true ↔ ⟨q, hq⟩ ∈ t.reach := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨q, hq⟩), bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have hY' : bitAt (stepAcceptBits A (bkPairOfBounded s).2 a.val) q = true ↔
                    (∃ r ∈ s.good, (⟨q, hq⟩ : Fin A.numStates) ∈ A'.step r a) ∧
                      (⟨q, hq⟩ : Fin A.numStates) ∈ A'.accept := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨q, hq⟩),
                    mem_bitsToFinset_stepAcceptBits hwf, mem_stepFinset_iff]
                  simp [bkPairOfBounded, bitsToFinset_finsetToBits, A']
                exact Bool.eq_iff_iff.2 (by rw [ht2, Bool.and_eq_true, ht1, hY']; exact hiff)
            · have he : s.good = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
              have hneB : isNonemptyBits A.numStates (bkPairOfBounded s).2 = false := by
                cases hb : isNonemptyBits A.numStates (bkPairOfBounded s).2 with
                | false => rfl
                | true =>
                  rw [isNonemptyBits_eq_true_iff] at hb
                  exact absurd (by simpa [bkPairOfBounded, bitsToFinset_finsetToBits] using hb) hne
              simp only [hneB, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
                decide_eq_true_eq, he, true_and, Finset.not_nonempty_empty, false_and, or_false]
              constructor
              · intro hall q
                have hq := hall q.val q.isLt
                have ht2 : bitAt (bkPairOfBounded t).2 q.val = true ↔ q ∈ t.good := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff, bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have ht1 : bitAt (bkPairOfBounded t).1 q.val = true ↔ q ∈ t.reach := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff, bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                rw [← ht2, hq, ht1]
              · intro hall q hq
                have hiff := hall ⟨q, hq⟩
                have ht2 : bitAt (bkPairOfBounded t).2 q = true ↔ ⟨q, hq⟩ ∈ t.good := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨q, hq⟩), bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                have ht1 : bitAt (bkPairOfBounded t).1 q = true ↔ ⟨q, hq⟩ ∈ t.reach := by
                  rw [bitAt_eq_getD, ← mem_bitsToFinset_iff (i := ⟨q, hq⟩), bkPairOfBounded,
                    bitsToFinset_finsetToBits]
                exact Bool.eq_iff_iff.2 (by rw [ht2, ht1]; exact hiff)
        -- Lift a list `L : List BkPos` to `Set (BreakpointState × BoundedBreakpointState)`.
        let toSet (L : List BkPos) :
            Set (BreakpointState (Fin A.numStates) × BoundedBreakpointState (Fin A.numStates) k) :=
          {v | bkPosOfPair v ∈ L}
        have hcpre : ∀ (S : List BkPos)
            (v : BreakpointState (Fin A.numStates) × BoundedBreakpointState (Fin A.numStates) k),
            p2CPreBits A k allB S (bkPosOfPair v) = true ↔
              v ∈ p2CPre (fullBreakpointStep A') B.step (toSet S) := by
          intro S v
          rw [mem_p2CPre_iff]
          simp only [p2CPreBits, List.all_eq_true, List.mem_range, List.any_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, toSet]
          constructor
          · intro hall a
            obtain ⟨b', hb'B, hval, hmem⟩ := hall a.val a.isLt
            obtain ⟨sB', rfl⟩ := (hmem_allB b').1 hb'B
            refine ⟨sB', (hpartStep v.2 sB' a).1 hval, ?_⟩
            simpa [bkPosOfPair, hfullStep v.1 a] using hmem
          · intro hall a ha
            obtain ⟨sB', hstep, hmem⟩ := hall ⟨a, ha⟩
            refine ⟨bkPairOfBounded sB', (hmem_allB _).2 ⟨sB', rfl⟩,
              (hpartStep v.2 sB' ⟨a, ha⟩).2 hstep, ?_⟩
            simpa [bkPosOfPair, hfullStep v.1 ⟨a, ha⟩] using hmem
        have hop : ∀ (X Y Z : List BkPos)
            (v : BreakpointState (Fin A.numStates) × BoundedBreakpointState (Fin A.numStates) k),
            p2OpBits ((param, X), Y) Z (bkPosOfPair v) = true ↔
              v ∈ p2Op (fullBreakpointStep A') B.step D.accept B.accept
                (toSet X) (toSet Y) (toSet Z) := by
          intro X Y Z v
          rw [mem_p2Op_iff]
          unfold p2OpBits
          dsimp only [param]
          have h1 : isNonemptyBits A.numStates (bkPosOfPair v).1.2 = true ↔ v.1 ∈ D.accept := by
            rw [isNonemptyBits_eq_true_iff, mem_fullBreakpoint_accept_iff]
            simp [bkPosOfPair, bkPairOfState, bitsToFinset_finsetToBits]
          have h2 : isNonemptyBits A.numStates (bkPosOfPair v).2.2 = true ↔ v.2 ∈ B.accept := by
            rw [isNonemptyBits_eq_true_iff, mem_partialBreakpoint_accept_iff]
            simp [bkPosOfPair, bkPairOfBounded, bitsToFinset_finsetToBits]
          by_cases hv1 : v.1 ∈ D.accept
          · have hb1 : isNonemptyBits A.numStates (bkPosOfPair v).1.2 = true := h1.2 hv1
            by_cases hv2 : v.2 ∈ B.accept
            · have hb2 : isNonemptyBits A.numStates (bkPosOfPair v).2.2 = true := h2.2 hv2
              simp [hb1, hb2, hv1, hv2, hcpre]
            · have hb2 : isNonemptyBits A.numStates (bkPosOfPair v).2.2 = false := by
                cases h : isNonemptyBits A.numStates (bkPosOfPair v).2.2 <;> simp_all
              simp [hb1, hb2, hv1, hv2, hcpre]
          · have hb1 : isNonemptyBits A.numStates (bkPosOfPair v).1.2 = false := by
              cases h : isNonemptyBits A.numStates (bkPosOfPair v).1.2 <;> simp_all
            simp [hb1, hv1, hcpre]
        have hop_mono : ∀ (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : List BkPos),
            (∀ y ∈ X₁, y ∈ X₂) → (∀ y ∈ Y₁, y ∈ Y₂) → (∀ y ∈ Z₁, y ∈ Z₂) →
            ∀ p, p2OpBits ((param, X₁), Y₁) Z₁ p = true →
              p2OpBits ((param, X₂), Y₂) Z₂ p = true := by
          intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX hY hZ p hp
          have hcpre_mono : ∀ (S₁ S₂ : List BkPos), (∀ y ∈ S₁, y ∈ S₂) →
              p2CPreBits A k allB S₁ p = true → p2CPreBits A k allB S₂ p = true := by
            intro S₁ S₂ hS h
            simp only [p2CPreBits, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at h ⊢
            intro a ha
            obtain ⟨b', hb', hval, hmem⟩ := h a ha
            exact ⟨b', hb', hval, hS _ hmem⟩
          unfold p2OpBits at hp ⊢
          dsimp only at hp ⊢
          split_ifs at hp ⊢
          · exact hcpre_mono _ _ hX hp
          · exact hcpre_mono _ _ hY hp
          · exact hcpre_mono _ _ hZ hp
        have hinner : ∀ (X Y : List BkPos),
            toSet (p2InnerBits param X Y) =
              p2Inner (fullBreakpointStep A') B.step D.accept B.accept (toSet X) (toSet Y) := by
          intro X Y
          apply Set.Subset.antisymm
          · refine le_p2Inner ?_
            intro v hv
            have hfp := (filterFixpoint_gfp_mem_iff (U := allPos)
              (fun M₁ M₂ p hM => hop_mono X X Y Y M₁ M₂ (fun _ h => h) (fun _ h => h) hM p)
              (bkPosOfPair v)).1 hv
            exact (hop X Y (p2InnerBits param X Y) v).1 hfp.2
          · intro v hv
            let P (p : BkPos) : Prop :=
              ∃ w, p = bkPosOfPair w ∧
                w ∈ p2Inner (fullBreakpointStep A') B.step D.accept B.accept (toSet X) (toSet Y)
            exact filterFixpoint_gfp_ge (good := p2OpBits) (p := ((param, X), Y))
              (U := allPos) (P := P)
              (fun p ⟨w, hp, _⟩ => (hmem_allPos p).2 ⟨w, hp⟩)
              (fun M p hPM ⟨w, hp, hw⟩ => by
                subst hp
                have hfix := (p2Inner_eq_p2Op (fullBreakpointStep A') B.step D.accept B.accept
                  (toSet X) (toSet Y)).subset hw
                have hsub : p2Inner (fullBreakpointStep A') B.step D.accept B.accept
                    (toSet X) (toSet Y) ⊆ toSet M := fun u hu => hPM _ ⟨u, rfl, hu⟩
                exact (hop X Y M w).2 (p2Op_mono _ _ _ _ subset_rfl subset_rfl hsub hfix))
              (bkPosOfPair v) ⟨v, rfl, hv⟩
        have hmid_mono_p : ∀ (X₁ X₂ Y₁ Y₂ : List BkPos),
            (∀ y ∈ X₁, y ∈ X₂) → (∀ y ∈ Y₁, y ∈ Y₂) →
            ∀ p, p2MidGood (param, X₁) Y₁ p = true → p2MidGood (param, X₂) Y₂ p = true := by
          intro X₁ X₂ Y₁ Y₂ hX hY p hp
          simp only [p2MidGood, decide_eq_true_eq] at hp ⊢
          have hfp := (filterFixpoint_gfp_mem_iff (U := allPos)
            (fun M₁ M₂ q hM => hop_mono X₁ X₁ Y₁ Y₁ M₁ M₂ (fun _ h => h) (fun _ h => h) hM q)
            p).1 hp
          obtain ⟨v, rfl⟩ := (hmem_allPos p).1 hfp.1
          have hv : v ∈ toSet (p2InnerBits param X₁ Y₁) := hp
          rw [hinner] at hv
          have hv2 := p2Inner_mono (fullBreakpointStep A') B.step D.accept B.accept
            (show toSet X₁ ⊆ toSet X₂ from fun u hu => hX _ hu)
            (show toSet Y₁ ⊆ toSet Y₂ from fun u hu => hY _ hu) hv
          rwa [← hinner] at hv2
        have hmid : ∀ (X : List BkPos),
            toSet (p2MidBits param X) =
              p2Mid (fullBreakpointStep A') B.step D.accept B.accept (toSet X) := by
          intro X
          apply Set.Subset.antisymm
          · intro v hv
            let P (p : BkPos) : Prop :=
              ∀ w, p = bkPosOfPair w →
                w ∈ p2Mid (fullBreakpointStep A') B.step D.accept B.accept (toSet X)
            have hle := filterFixpoint_lfp_le (good := p2MidGood) (p := (param, X)) (U := allPos)
              (P := P)
              (fun M p hM _ hgood w hw => by
                subst hw
                simp only [p2MidGood, decide_eq_true_eq] at hgood
                have hv' : w ∈ toSet (p2InnerBits param X M) := hgood
                rw [hinner] at hv'
                have hsub : toSet M ⊆
                    p2Mid (fullBreakpointStep A') B.step D.accept B.accept (toSet X) :=
                  fun u hu => hM _ hu u rfl
                have hstep := p2Inner_mono (fullBreakpointStep A') B.step D.accept B.accept
                  subset_rfl hsub hv'
                exact (p2Mid_eq_p2Inner (fullBreakpointStep A') B.step D.accept B.accept
                  (toSet X)).subset hstep)
              (bkPosOfPair v) hv
            exact hle v rfl
          · refine p2Mid_le ?_
            intro v hv
            rw [← hinner] at hv
            exact (filterFixpoint_lfp_mem_iff (U := allPos)
              (fun M₁ M₂ p hM => hmid_mono_p X X M₁ M₂ (fun _ h => h) hM p)
              (bkPosOfPair v)).2 ⟨(hmem_allPos _).2 ⟨v, rfl⟩,
                by simp only [p2MidGood, decide_eq_true_eq]; exact hv⟩
        have hwin_mono : ∀ (X₁ X₂ : List BkPos) (p : BkPos), (∀ y ∈ X₁, y ∈ X₂) →
            p2WinGood param X₁ p = true → p2WinGood param X₂ p = true := by
          intro X₁ X₂ p hX hp
          simp only [p2WinGood, decide_eq_true_eq] at hp ⊢
          have hfp := (filterFixpoint_lfp_mem_iff (U := allPos)
            (fun M₁ M₂ q hM => hmid_mono_p X₁ X₁ M₁ M₂ (fun _ h => h) hM q) p).1 hp
          obtain ⟨v, rfl⟩ := (hmem_allPos p).1 hfp.1
          have hv : v ∈ toSet (p2MidBits param X₁) := hp
          rw [hmid] at hv
          have hv2 := p2Mid_mono (fullBreakpointStep A') B.step D.accept B.accept
            (show toSet X₁ ⊆ toSet X₂ from fun u hu => hX _ hu) hv
          rwa [← hmid] at hv2
        have hwin : toSet (p2WinBits param) =
            p2Win (fullBreakpointStep A') B.step D.accept B.accept := by
          apply Set.Subset.antisymm
          · refine le_p2Win ?_
            intro v hv
            have hfp := (filterFixpoint_gfp_mem_iff (U := allPos) hwin_mono (bkPosOfPair v)).1 hv
            simp only [p2WinGood, decide_eq_true_eq] at hfp
            have hv' : v ∈ toSet (p2MidBits param (p2WinBits param)) := hfp.2
            rwa [hmid] at hv'
          · intro v hv
            let P (p : BkPos) : Prop :=
              ∃ w, p = bkPosOfPair w ∧
                w ∈ p2Win (fullBreakpointStep A') B.step D.accept B.accept
            exact filterFixpoint_gfp_ge (good := p2WinGood) (p := param) (U := allPos) (P := P)
              (fun p ⟨w, hp, _⟩ => (hmem_allPos p).2 ⟨w, hp⟩)
              (fun M p hPM ⟨w, hp, hw⟩ => by
                subst hp
                have hfix := (p2Win_eq_p2Mid (fullBreakpointStep A') B.step D.accept
                  B.accept).subset hw
                have hsub : p2Win (fullBreakpointStep A') B.step D.accept B.accept ⊆ toSet M :=
                  fun u hu => hPM _ ⟨u, rfl, hu⟩
                have hm := p2Mid_mono (fullBreakpointStep A') B.step D.accept B.accept hsub hfix
                rw [← hmid] at hm
                simp only [p2WinGood, decide_eq_true_eq]
                exact hm)
              (bkPosOfPair v) ⟨v, rfl, hv⟩
        have hs0_eq : ((singletonBits A.numStates A.start, singletonBits A.numStates A.start),
            (singletonBits A.numStates A.start, singletonBits A.numStates A.start)) =
            bkPosOfPair (D.start, B.start) := by
          have hfin : singletonBits A.numStates A.start = finsetToBits {A'.start} := by
            rw [← finsetToBits_bitsToFinset (length_singletonBits _ _),
              bitsToFinset_singletonBits hwf.start_lt, EncNFA.toFinAutomaton_start]
          simp [bkPosOfPair, bkPairOfState, bkPairOfBounded, D, B, fullBreakpoint_start_reach,
            fullBreakpoint_start_good, partialBreakpoint_start_reach,
            partialBreakpoint_start_good, hfin]
        have hlang : ∀ w : ωSequence (Fin A.numAlpha),
            coBuchiCond D.accept ⟨Nat.rec D.start fun i q => fullBreakpointStep A' q (w i)⟩ ↔
              w ∈ B.toPointedNA.omegaLanguage (coBuchiCond B.accept) := by
          intro w
          rw [omegaLanguage_partialBreakpoint A' hk1, ← omegaLanguage_fullBreakpoint A',
            PointedNA.mem_omegaLanguage_iff]
          constructor
          · intro hAcc
            refine ⟨fullBreakpointRun A' w, (fullBreakpoint_isRunInf_iff A' w _).2 rfl, ?_⟩
            rwa [fullBreakpointRun_eq]
          · rintro ⟨ρ, hρ, hAcc⟩
            rw [fullBreakpoint_isRunInf_iff, fullBreakpointRun_eq] at hρ
            rwa [← hρ]
        rw [hs0_eq]
        change (D.start, B.start) ∈ toSet (p2WinBits param) ↔ _
        rw [hwin, p2Win_iff_isGFGOmega D.start (fullBreakpointStep A') D.accept B
          (partialBreakpoint_complete A' hk1) hlang,
          ← widthInfLe_coBuchi_iff_partialBreakpoint_isGFG A' hk1]
        exact ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩
    · have hk1B : decide (1 ≤ k) = false := decide_eq_false hk1
      have hk0 : k = 0 := by omega
      simp only [hwfB, hk1B, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true,
        false_iff, not_exists]
      intro hwf' hW
      rw [hk0] at hW
      exact PointedNA.not_widthInfLe_zero _ _ hW
  · have hwfB : A.wellFormedBool = false := by
      cases h : A.wellFormedBool with
      | false => rfl
      | true => exact absurd (A.wellFormedBool_eq_true_iff.1 h) hwf
    simp only [hwfB, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff,
      not_exists]
    intro h; exact absurd h hwf

/-! ### Main Results: EXPTIME Membership and Completeness (Section 7.4) -/

/-- **EXPTIME upper bound for CoBüchi Width (`arXiv:1811.00483`, Section 7.4, `main.tex:1545`)**:
`CoBuchiWidthProblem ∈ EXP (encPair encNFA encNat)`. -/
theorem coBuchiWidthProblem_mem_EXP :
    CoBuchiWidthProblem ∈ EXP (encPair encNFA encNat) := by
  have hL : ComputableInPolyTime (fun p : EncNFA × ℕ => p.1.numStates)
      (encPair encNFA encNat) encUnary :=
    computableInPolyTime_encNFANumStates.comp (.fst _ _)
  have hset : CoBuchiWidthProblem = {p | coBuchiWidthDecidePadded (p, 2 ^ p.1.numStates) =
    true} := by
    ext ⟨A, k⟩
    exact (coBuchiWidthDecidePadded_two_pow_iff A k).symm
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad computableInPolyTime_coBuchiWidthDecidePadded hL

/-- **Section 7.4 Corollary (`arXiv:1811.00483`, `main.tex:1545`)**:
deciding whether a coBüchi automaton has width at most `k` is EXPTIME-complete. -/
theorem coBuchiWidthProblem_expComplete :
    PolyTimeComplete @EXP (encPair encNFA encNat) CoBuchiWidthProblem :=
  ⟨coBuchiWidthProblem_mem_EXP, coBuchiWidth_expHard⟩

end Papers.arxiv_1811_00483
