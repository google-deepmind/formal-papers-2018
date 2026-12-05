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

public import Papers.arxiv_1811_00483.OmegaDBPGraph

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of DBP for Rabin and Streett Automata (Section 8.3)

This module proves the Rabin and Streett parts of **Theorem (`arXiv:1811.00483`, Section 8.3,
`main.tex:1936`)**: checking whether a nondeterministic Rabin automaton or a nondeterministic
Streett automaton is determinisable by pruning (DBP) is `NP`-complete.

Membership in `NP` guesses a deterministic transition subset `D ⊆ A.trans` and verifies
`L(A) ⊆ L(D)` in deterministic polynomial time via the Emerson–Lei greatest-fixed-point emptiness
checker `emersonLeiNonEmpty` from `OmegaDBPGraph.lean`. `NP`-hardness reduces from coBüchi DBP
(`ncaDBP_npHard`) via a 1-pair encoding of coBüchi acceptance into Rabin and Streett acceptance.

## Main definitions

* `EncRabin`, `encRabin`, `EncRabin.WellFormed`, `EncRabin.toRabinPairs`, `RabinDBPProblem`:
  encoded nondeterministic Rabin automata and their DBP decision problem.
* `EncStreett`, `encStreett`, `EncStreett.WellFormed`, `EncStreett.toStreettPairs`,
  `StreettDBPProblem`: encoded nondeterministic Streett automata and their DBP decision problem.

## Main results

* `rabinDBP_mem_NP`, `rabinDBP_npHard`, `rabinDBP_npComplete`:
  `RabinDBPProblem` is `NP`-complete (`main.tex:1936`).
* `streettDBP_mem_NP`, `streettDBP_npHard`, `streettDBP_npComplete`:
  `StreettDBPProblem` is `NP`-complete (`main.tex:1936`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Shared Deterministic-Pruning Helpers -/

/-- Sink state `A.numStates` is absorbing in `dTotStep A D` whenever `A.WellFormed` and
`D ⊆ A.trans`. -/
private theorem dTotStep_sink {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hsub : ∀ t ∈ D, t ∈ A.trans) (a : ℕ) :
    dTotStep A D A.numStates a = A.numStates :=
  dTotStep_eq_sink_of_forall_not_mem fun _ _ hmem =>
    Nat.lt_irrefl _ (hwf.trans_lt _ (hsub _ hmem)).1

/-- Once the totalized `D`-run hits the sink `A.numStates`, it stays at `A.numStates` forever. -/
private theorem rD_eq_sink_of_ge {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hsub : ∀ t ∈ D, t ∈ A.trans) (w : ωSequence (Fin A.numAlpha))
    {i₀ : ℕ} (h0 : (Nat.rec A.start (fun i q => dTotStep A D q (w i).val) i₀ : ℕ) = A.numStates) :
    ∀ i ≥ i₀, (Nat.rec A.start (fun j q => dTotStep A D q (w j).val) i : ℕ) = A.numStates := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    change dTotStep A D (Nat.rec A.start (fun j q => dTotStep A D q (w j).val) (i₀ + k))
      (w (i₀ + k)).val = A.numStates
    rw [ih (by omega), dTotStep_sink hwf hsub]

/-- Every genuine `D'`-run agrees pointwise with the totalized `dTotStep` trajectory. -/
private theorem val_eq_rD_of_isRunInf {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hdet : isDetTrans D = true) {w : ωSequence (Fin A.numAlpha)}
    {ρD : ωSequence (Fin A.numStates)}
    (hρD : (PointedNA.mk (A.toFinAutomaton hwf).start fun p a =>
      {q | (p.val, a.val, q.val) ∈ D}).IsRunInf w ρD) :
    ∀ i, (ρD i).val = Nat.rec A.start (fun j q => dTotStep A D q (w j).val) i := by
  rw [PointedNA.isRunInf_iff] at hρD
  intro i
  induction i with
  | zero =>
    exact (congrArg Fin.val hρD.1).trans (congrArg Fin.val (EncNFA.toFinAutomaton_start A hwf))
  | succ i ih =>
    have hst : ((ρD i).val, (w i).val, (ρD (i + 1)).val) ∈ D := hρD.2 i
    rw [ih] at hst
    exact (dTotStep_eq_of_mem hdet (ρD (i + 1)).isLt hst).symm

/-- If the totalized `dTotStep` trajectory never hits `A.numStates`, it defines a valid `D'`-run. -/
private theorem exists_isRunInf_of_rD_lt {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hdet : isDetTrans D = true) (w : ωSequence (Fin A.numAlpha))
    (hlt : ∀ i, (Nat.rec A.start (fun j q => dTotStep A D q (w j).val) i : ℕ) < A.numStates) :
    ∃ ρD : ωSequence (Fin A.numStates),
      (PointedNA.mk (A.toFinAutomaton hwf).start fun p a =>
        {q | (p.val, a.val, q.val) ∈ D}).IsRunInf w ρD ∧
      ∀ i, (ρD i).val = Nat.rec A.start (fun j q => dTotStep A D q (w j).val) i := by
  let rD : ℕ → ℕ := Nat.rec A.start fun j q => dTotStep A D q (w j).val
  let ρD : ωSequence (Fin A.numStates) := ⟨fun i => ⟨rD i, hlt i⟩⟩
  refine ⟨ρD, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩, fun _ => rfl⟩
  · apply Fin.ext
    exact (congrArg Fin.val (EncNFA.toFinAutomaton_start A hwf)).symm
  · change (rD i, (w i).val, rD (i + 1)) ∈ D
    obtain ⟨r, hr, hmem⟩ := (dTotStep_lt_iff (A := A) (q := rD i) (a := (w i).val) hdet).1
      (hlt (i + 1))
    have heq : rD (i + 1) = r := dTotStep_eq_of_mem hdet hr hmem
    rwa [heq]

/-- Every `IsDBPOmega` witness for `A.toFinAutomaton hwf` corresponds to a finite subset
`S ⊆ A.trans` inducing a deterministic pruning with the same $\omega$-language. -/
private theorem isDBPOmega_iff_exists_finset_subset {A : EncNFA} (hwf : A.WellFormed)
    (Acc : OmegaCond (Fin A.numStates)) :
    (A.toFinAutomaton hwf).toPointedNA.IsDBPOmega Acc ↔
      ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.trans) ∧
        let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
          PointedNA.mk (A.toFinAutomaton hwf).start fun p a => {q | (p.val, a.val, q.val) ∈ S}
        D'.IsDeterministic ∧
          D'.omegaLanguage Acc = (A.toFinAutomaton hwf).toPointedNA.omegaLanguage Acc := by
  constructor
  · intro hDBP
    obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
    have hpr' := PointedNA.isPruning_iff.1 hpr
    classical
    let S : Finset (ℕ × ℕ × ℕ) :=
      A.trans.toFinset.filter fun t =>
        ∃ (hp : t.1 < A.numStates) (ha : t.2.1 < A.numAlpha) (hq : t.2.2 < A.numStates),
          (⟨t.2.2, hq⟩ : Fin A.numStates) ∈ D.step ⟨t.1, hp⟩ ⟨t.2.1, ha⟩
    refine ⟨S, fun t ht => List.mem_toFinset.1 (Finset.mem_filter.1 ht).1, ?_⟩
    have hDeq : PointedNA.mk (A.toFinAutomaton hwf).start
        (fun p a => {q | (p.val, a.val, q.val) ∈ S}) = D := by
      cases D with | mk st step =>
      have hst : (A.toFinAutomaton hwf).start = st := hpr'.1.symm
      subst hst
      congr 1; funext p a; ext q
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨_, _, _, _, hq⟩; exact hq
      · intro hq
        exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hpr'.2 p a hq),
          p.isLt, a.isLt, q.isLt, hq⟩
    rw [hDeq]
    exact ⟨hdet, hlang⟩
  · rintro ⟨S, hS, hdet, hlang⟩
    let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
      PointedNA.mk (A.toFinAutomaton hwf).start fun p a => {q | (p.val, a.val, q.val) ∈ S}
    exact PointedNA.isDBPOmega_iff.2 ⟨D',
      PointedNA.isPruning_iff.2 ⟨rfl, fun p a q hq =>
        (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hS _ hq)⟩, hdet, hlang⟩

/-! ### Part 1: Encoded Rabin Automata and NP-Completeness of Rabin DBP -/

/-- A concrete nondeterministic Rabin automaton encoded by an underlying `EncNFA` transition system
together with a list of Rabin pairs `(Gᵢ, Bᵢ)` of state-index lists. -/
@[ext]
structure EncRabin where
  /-- Underlying transition structure (`accept` is unused by Rabin acceptance). -/
  base : EncNFA
  /-- Rabin acceptance pairs `(Gᵢ, Bᵢ)`. -/
  pairs : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple equivalence for `EncRabin`. -/
@[expose] def encRabinToTuple : EncRabin ≃ (EncNFA × List (List ℕ × List ℕ)) where
  toFun A := (A.base, A.pairs)
  invFun p := ⟨p.1, p.2⟩
  left_inv A := by cases A; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Canonical bitstring encoding of `EncRabin`. -/
@[expose] def encRabin : EncRabin ↪ List Bool :=
  encRabinToTuple.toEmbedding.trans
    (encPair encNFA (encList (encPair (encList encNat) (encList encNat))))

private theorem computableInPolyTime_encRabinToTuple :
    ComputableInPolyTime (encRabinToTuple : EncRabin → EncNFA × List (List ℕ × List ℕ))
      encRabin (encPair encNFA (encList (encPair (encList encNat) (encList encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encRabinBase :
    ComputableInPolyTime (fun A : EncRabin => A.base) encRabin encNFA :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_encRabinToTuple

private theorem computableInPolyTime_encRabinPairs :
    ComputableInPolyTime (fun A : EncRabin => A.pairs) encRabin
      (encList (encPair (encList encNat) (encList encNat))) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_encRabinToTuple

private theorem computableInPolyTime_encRabinMk {α : Type} {encIn : α ↪ List Bool}
    {f : α → EncNFA} {p : α → List (List ℕ × List ℕ)}
    (hf : ComputableInPolyTime f encIn encNFA)
    (hp : ComputableInPolyTime p encIn (encList (encPair (encList encNat) (encList encNat)))) :
    ComputableInPolyTime (fun x => EncRabin.mk (f x) (p x)) encIn encRabin :=
  (hf.prod hp).of_enc_eq fun _ => rfl

/-- Well-formedness of an encoded Rabin automaton. -/
structure EncRabin.WellFormed (A : EncRabin) : Prop where
  base_wf : A.base.WellFormed
  pairs_lt : ∀ p ∈ A.pairs, (∀ q ∈ p.1, q < A.base.numStates) ∧ (∀ q ∈ p.2, q < A.base.numStates)

/-- Executable well-formedness check for `EncRabin`. -/
def EncRabin.wellFormedBool (A : EncRabin) : Bool :=
  A.base.wellFormedBool &&
    A.pairs.all fun p =>
      (p.1.all fun q => decide (q < A.base.numStates)) &&
        (p.2.all fun q => decide (q < A.base.numStates))

theorem EncRabin.wellFormedBool_eq_true_iff (A : EncRabin) :
    A.wellFormedBool = true ↔ A.WellFormed := by
  simp only [EncRabin.wellFormedBool, Bool.and_eq_true, A.base.wellFormedBool_eq_true_iff,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

private theorem computableInPolyTime_encRabinWellFormedBool :
    ComputableInPolyTime EncRabin.wellFormedBool encRabin encBool := by
  unfold EncRabin.wellFormedBool
  let encPairL := encPair (encList encNat) (encList encNat)
  have h1 := computableInPolyTime_encNFAWellFormedBool.comp computableInPolyTime_encRabinBase
  have hns : ComputableInPolyTime (fun A : EncRabin => A.base.numStates) encRabin encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_encNFANumStates.comp computableInPolyTime_encRabinBase)
  have h2 : ComputableInPolyTime
      (fun A : EncRabin => A.pairs.all fun p =>
        (p.1.all fun q => decide (q < A.base.numStates)) &&
          (p.2.all fun q => decide (q < A.base.numStates)))
      encRabin encBool := by
    refine ComputableInPolyTime.allWithInput computableInPolyTime_encRabinPairs ?_
    let encAP := encPair encRabin encPairL
    have hA : ComputableInPolyTime (fun z : EncRabin × (List ℕ × List ℕ) => z.1)
        encAP encRabin := .fst _ _
    have hp1 : ComputableInPolyTime (fun z : EncRabin × (List ℕ × List ℕ) => z.2.1)
        encAP (encList encNat) := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hp2 : ComputableInPolyTime (fun z : EncRabin × (List ℕ × List ℕ) => z.2.2)
        encAP (encList encNat) := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have c1 : ComputableInPolyTime
        (fun z : EncRabin × (List ℕ × List ℕ) => z.2.1.all fun q => decide (q < z.1.base.numStates))
        encAP encBool :=
      ComputableInPolyTime.allWithInput hp1
        (ComputableInPolyTime.binary_lt' (.snd _ _) (hns.comp (hA.comp (.fst _ _))))
    have c2 : ComputableInPolyTime
        (fun z : EncRabin × (List ℕ × List ℕ) => z.2.2.all fun q => decide (q < z.1.base.numStates))
        encAP encBool :=
      ComputableInPolyTime.allWithInput hp2
        (ComputableInPolyTime.binary_lt' (.snd _ _) (hns.comp (hA.comp (.fst _ _))))
    exact ComputableInPolyTime.bool_and.comp (c1.prod c2)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-- Rabin acceptance pairs on `Fin A.base.numStates`. -/
def EncRabin.toRabinPairs (A : EncRabin) :
    List (Set (Fin A.base.numStates) × Set (Fin A.base.numStates)) :=
  A.pairs.map fun p => ({q | q.val ∈ p.1}, {q | q.val ∈ p.2})

/-- Decision problem: given an encoded nondeterministic Rabin automaton `A`, is `A`
determinisable by pruning (`arXiv:1811.00483`, Section 8.3, `main.tex:1936`)? -/
def RabinDBPProblem : Set EncRabin :=
  {A | ∃ hwf : A.WellFormed,
    (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega (rabinCond A.toRabinPairs)}

theorem mem_rabinDBPProblem_iff {A : EncRabin} :
    A ∈ RabinDBPProblem ↔
      ∃ hwf : A.WellFormed,
        (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega (rabinCond A.toRabinPairs) :=
  Iff.rfl

/-- Polynomial-time verifier for Rabin DBP: checks well-formedness, determinism of `D`, and
emptiness of `A × D̄` across every Rabin pair of `A` using `emersonLeiNonEmpty`. -/
private def rabinDBPCheck (p : EncRabin × List (ℕ × ℕ × ℕ)) : Bool :=
  let A := p.1
  let D := p.2
  let U := allProdV A.base.numStates
  let n := A.base.numStates
  let stDbar := A.pairs.map fun pair =>
    (U.filter fun v => decide (v.2 = n) || decide (v.2 ∈ pair.2),
     U.filter fun v => decide (v.2 < n) && decide (v.2 ∈ pair.1))
  A.wellFormedBool && isDetTrans D &&
    !(A.pairs.any fun pair =>
      emersonLeiNonEmpty A.base D
        (U.filter fun v => decide (v.1 ∈ pair.1))
        (U.filter fun v => decide (v.1 ∈ pair.2))
        stDbar)

private theorem computableInPolyTime_rabinDBPCheck :
    ComputableInPolyTime rabinDBPCheck
      (encWithEntries encRabin (encPair encNat (encPair encNat encNat))) encBool := by
  unfold rabinDBPCheck
  let encTr := encPair encNat (encPair encNat encNat)
  let encPairL := encPair (encList encNat) (encList encNat)
  let encL := encList encProdV
  let encSt := encList (encPair encL encL)
  let encIn := encWithEntries encRabin encTr
  have hA : ComputableInPolyTime (fun p : _ => p.1) encIn encRabin := .fst _ _
  have hD : ComputableInPolyTime (fun p : _ => p.2) encIn (encList encTr) := .snd _ _
  have hBase : ComputableInPolyTime (fun p : _ => p.1.base) encIn encNFA :=
    computableInPolyTime_encRabinBase.comp hA
  have hPairs : ComputableInPolyTime (fun p : _ => p.1.pairs) encIn (encList encPairL) :=
    computableInPolyTime_encRabinPairs.comp hA
  have hn : ComputableInPolyTime (fun p : _ => p.1.base.numStates) encIn encUnary :=
    computableInPolyTime_encNFANumStates.comp hBase
  have hU : ComputableInPolyTime (fun p : _ => allProdV p.1.base.numStates) encIn encL :=
    computableInPolyTime_allProdV.comp hn
  have hwf := computableInPolyTime_encRabinWellFormedBool.comp hA
  have hdet := computableInPolyTime_isDetTrans.comp hD
  have hStDbar : ComputableInPolyTime
      (fun p : EncRabin × List (ℕ × ℕ × ℕ) =>
        p.1.pairs.map fun pair =>
          ((allProdV p.1.base.numStates).filter fun v =>
              decide (v.2 = p.1.base.numStates) || decide (v.2 ∈ pair.2),
           (allProdV p.1.base.numStates).filter fun v =>
              decide (v.2 < p.1.base.numStates) && decide (v.2 ∈ pair.1)))
      encIn encSt := by
    refine ComputableInPolyTime.mapWithInput hPairs ?_
    let encQ := encPair encIn encPairL
    have hq1 : ComputableInPolyTime (fun q : _ => q.1) encQ encIn := .fst _ _
    have hqU : ComputableInPolyTime (fun q : _ => allProdV q.1.1.base.numStates) encQ encL :=
      hU.comp hq1
    have hqn : ComputableInPolyTime (fun q : _ => q.1.1.base.numStates) encQ encUnary :=
      hn.comp hq1
    have hqp1 : ComputableInPolyTime (fun q : _ => q.2.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqp2 : ComputableInPolyTime (fun q : _ => q.2.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hf1 : ComputableInPolyTime
        (fun q : (EncRabin × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v =>
            decide (v.2 = q.1.1.base.numStates) || decide (v.2 ∈ q.2.2))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have heq := ComputableInPolyTime.decide_eq' hv2 (hqn.comp (.fst _ _))
      have hmem := ComputableInPolyTime.decide_mem (hqp2.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv2)
      exact ComputableInPolyTime.bool_or' heq hmem
    have hf2 : ComputableInPolyTime
        (fun q : (EncRabin × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v =>
            decide (v.2 < q.1.1.base.numStates) && decide (v.2 ∈ q.2.1))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have hv2b := ComputableInPolyTime.unary_to_binary.comp hv2
      have hlt := ComputableInPolyTime.binary_lt' hv2b
        (ComputableInPolyTime.unary_to_binary.comp (hqn.comp (.fst _ _)))
      have hmem := ComputableInPolyTime.decide_mem (hqp1.comp (.fst _ _)) hv2b
      exact ComputableInPolyTime.bool_and.comp (hlt.prod hmem)
    exact hf1.prod hf2
  have hany : ComputableInPolyTime
      (fun p : EncRabin × List (ℕ × ℕ × ℕ) =>
        p.1.pairs.any fun pair =>
          emersonLeiNonEmpty p.1.base p.2
            ((allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair.1))
            ((allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair.2))
            (p.1.pairs.map fun pair' =>
              ((allProdV p.1.base.numStates).filter fun v =>
                  decide (v.2 = p.1.base.numStates) || decide (v.2 ∈ pair'.2),
               (allProdV p.1.base.numStates).filter fun v =>
                  decide (v.2 < p.1.base.numStates) && decide (v.2 ∈ pair'.1))))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hPairs ?_
    let encQ := encPair encIn encPairL
    have hq1 : ComputableInPolyTime (fun q : _ => q.1) encQ encIn := .fst _ _
    have hqU := hU.comp hq1
    have hqp1 : ComputableInPolyTime (fun q : _ => q.2.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqp2 : ComputableInPolyTime (fun q : _ => q.2.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hG : ComputableInPolyTime
        (fun q : (EncRabin × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v => decide (v.1 ∈ q.2.1))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv1 : ComputableInPolyTime (fun z : _ => z.2.1) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      exact ComputableInPolyTime.decide_mem (hqp1.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv1)
    have hB : ComputableInPolyTime
        (fun q : (EncRabin × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v => decide (v.1 ∈ q.2.2))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv1 : ComputableInPolyTime (fun z : _ => z.2.1) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      exact ComputableInPolyTime.decide_mem (hqp2.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv1)
    exact computableInPolyTime_emersonLeiNonEmpty.comp
      ((((((hBase.comp hq1).prod (hD.comp hq1)).prod hG).prod hB).prod (hStDbar.comp hq1)))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hwf.prod hdet)).prod
      (ComputableInPolyTime.bool_not.comp hany))

private theorem rabinDBPCheck_eq_true_iff (A : EncRabin) (D : List (ℕ × ℕ × ℕ))
    (hsub : ∀ t ∈ D, t ∈ A.base.trans) :
    rabinDBPCheck (A, D) = true ↔
      ∃ hwf : A.WellFormed,
        let A' := A.base.toFinAutomaton hwf.base_wf
        let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
          PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
        D'.IsDeterministic ∧
          D'.omegaLanguage (rabinCond A.toRabinPairs) =
            A'.toPointedNA.omegaLanguage (rabinCond A.toRabinPairs) := by
  unfold rabinDBPCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', A.wellFormedBool_eq_true_iff, List.any_eq_false]
  constructor
  · rintro ⟨⟨hwf, hdet⟩, hno⟩
    refine ⟨hwf, ?_, ?_⟩
    · refine PointedNA.isDeterministic_iff.2 fun p a q₁ h1 q₂ h2 => Fin.ext ?_
      exact (isDetTrans_eq_true_iff D).1 hdet p.val a.val q₁.val q₂.val h1 h2
    · let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
      ext w
      change w ∈ D'.omegaLanguage (rabinCond A.toRabinPairs) ↔
        w ∈ A'.toPointedNA.omegaLanguage (rabinCond A.toRabinPairs)
      constructor
      · intro hw
        obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [PointedNA.isRunInf_iff] at hρ
        exact PointedNA.mem_omegaLanguage_iff.2 ⟨ρ, PointedNA.isRunInf_iff.2
          ⟨hρ.1, fun i => (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hsub _ (hρ.2 i))⟩, hAcc⟩
      · intro hw
        by_contra hnotD
        obtain ⟨ρA, hρA, hAccA⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [rabinCond_iff] at hAccA
        obtain ⟨p, hpMap, hG, hB⟩ := hAccA
        simp only [EncRabin.toRabinPairs, List.mem_map] at hpMap
        obtain ⟨pair, hpair, rfl⟩ := hpMap
        let rD : ℕ → ℕ := Nat.rec A.base.start fun i q => dTotStep A.base D q (w i).val
        have hrD_le : ∀ i, rD i ≤ A.base.numStates := fun i => by
          cases i with
          | zero => exact hwf.base_wf.start_lt.le
          | succ i => exact dTotStep_le A.base D _ _
        have hall : ∀ i, ((ρA i).val, rD i) ∈ allProdV A.base.numStates := fun i =>
          mem_allProdV_iff.2 ⟨(ρA i).isLt, Nat.lt_succ_of_le (hrD_le i)⟩
        have hEL : emersonLeiNonEmpty A.base D
            ((allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.1))
            ((allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.2))
            (A.pairs.map fun pair' =>
              ((allProdV A.base.numStates).filter fun v =>
                  decide (v.2 = A.base.numStates) || decide (v.2 ∈ pair'.2),
               (allProdV A.base.numStates).filter fun v =>
                  decide (v.2 < A.base.numStates) && decide (v.2 ∈ pair'.1))) = true := by
          rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub]
          refine ⟨w, ρA, hρA, ?_, ?_, ?_⟩
          · exact hG.mono fun i hi => List.mem_filter.2 ⟨hall i, decide_eq_true hi⟩
          · exact hB.mono fun i hi hmem => hi (of_decide_eq_true (List.mem_filter.1 hmem).2)
          · intro stPair hst hfreqF
            simp only [List.mem_map] at hst
            obtain ⟨pair', hpair', rfl⟩ := hst
            rcases Classical.em (∃ i₀, rD i₀ = A.base.numStates) with hsink | hsink
            · obtain ⟨i₀, hi₀⟩ := hsink
              have hstay := rD_eq_sink_of_ge hwf.base_wf hsub w hi₀
              obtain ⟨i, hi_ge, hiF⟩ := Filter.frequently_atTop.1 hfreqF i₀
              have hlt := (List.mem_filter.1 hiF).2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
              exact absurd (hstay i hi_ge ▸ hlt.1) (lt_irrefl _)
            · push Not at hsink
              have hlt : ∀ i, rD i < A.base.numStates := fun i =>
                lt_of_le_of_ne (hrD_le i) (hsink i)
              obtain ⟨ρD, hρD, hρDval⟩ := exists_isRunInf_of_rD_lt hwf.base_wf hdet w hlt
              have hnotAccD : ¬ rabinCond A.toRabinPairs ρD := fun hAccD =>
                hnotD (PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, hρD, hAccD⟩)
              rw [rabinCond_iff] at hnotAccD
              push Not at hnotAccD
              have hfreqG' : ∃ᶠ i in atTop, ρD i ∈ ({q : Fin A.base.numStates | q.val ∈ pair'.1}) :=
                hfreqF.mono fun i hi => by
                  have h1 := (Bool.and_eq_true _ _).mp (List.mem_filter.1 hi).2
                  change (ρD i).val ∈ pair'.1
                  rw [hρDval i]; exact of_decide_eq_true h1.2
              have hmemP' : ({q : Fin A.base.numStates | q.val ∈ pair'.1},
                  {q : Fin A.base.numStates | q.val ∈ pair'.2}) ∈ A.toRabinPairs :=
                List.mem_map.2 ⟨pair', hpair', rfl⟩
              have hnotEvB' := hnotAccD _ hmemP' hfreqG'
              exact hnotEvB'.mono fun i hi => List.mem_filter.2 ⟨hall i, by
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                exact Or.inr (by rw [← hρDval i]; exact hi)⟩
        exact absurd hEL (by simp [hno pair hpair])
  · rintro ⟨hwf, hdet', hlang⟩
    have hdet : isDetTrans D = true := by
      rw [isDetTrans_eq_true_iff]
      intro p a q₁ q₂ h1 h2
      have hp : p < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h1)).1
      have ha : a < A.base.numAlpha := (hwf.base_wf.trans_lt _ (hsub _ h1)).2.1
      have hq₁ : q₁ < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h1)).2.2
      have hq₂ : q₂ < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h2)).2.2
      have hEq := (PointedNA.isDeterministic_iff.1 hdet') ⟨p, hp⟩ ⟨a, ha⟩
        (show (⟨q₁, hq₁⟩ : Fin A.base.numStates) ∈ _ from h1)
        (show (⟨q₂, hq₂⟩ : Fin A.base.numStates) ∈ _ from h2)
      exact congrArg Fin.val hEq
    refine ⟨⟨hwf, hdet⟩, fun pair hpair => ?_⟩
    by_contra htrue
    have hEL : emersonLeiNonEmpty A.base D
        ((allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.1))
        ((allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.2))
        (A.pairs.map fun pair' =>
          ((allProdV A.base.numStates).filter fun v =>
              decide (v.2 = A.base.numStates) || decide (v.2 ∈ pair'.2),
           (allProdV A.base.numStates).filter fun v =>
              decide (v.2 < A.base.numStates) && decide (v.2 ∈ pair'.1))) = true := by
      cases h : emersonLeiNonEmpty _ _ _ _ _ <;> simp_all
    rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub] at hEL
    obtain ⟨w, ρA, hρA, hG, hB, hSt⟩ := hEL
    have hwA : w ∈ (A.base.toFinAutomaton hwf.base_wf).toPointedNA.omegaLanguage
        (rabinCond A.toRabinPairs) := by
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, hρA, rabinCond_iff.2 ?_⟩
      refine ⟨({q | q.val ∈ pair.1}, {q | q.val ∈ pair.2}),
        List.mem_map.2 ⟨pair, hpair, rfl⟩,
        hG.mono fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2,
        hB.mono fun i hi hmem => hi (List.mem_filter.2 ⟨mem_allProdV_iff.2 ⟨(ρA i).isLt,
          Nat.lt_succ_of_le (by
            cases i with
            | zero => exact hwf.base_wf.start_lt.le
            | succ i => exact dTotStep_le A.base D _ _)⟩, decide_eq_true hmem⟩)⟩
    rw [← hlang] at hwA
    obtain ⟨ρD, hρD, hAccD⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
    have hval := val_eq_rD_of_isRunInf hwf.base_wf hdet hρD
    rw [rabinCond_iff] at hAccD
    obtain ⟨p', hp'Map, hG', hB'⟩ := hAccD
    simp only [EncRabin.toRabinPairs, List.mem_map] at hp'Map
    obtain ⟨pair', hpair', rfl⟩ := hp'Map
    have hfreqF : ∃ᶠ i in atTop,
        ((ρA i).val, Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i) ∈
          (allProdV A.base.numStates).filter fun v =>
            decide (v.2 < A.base.numStates) && decide (v.2 ∈ pair'.1) :=
      hG'.mono fun i hi => List.mem_filter.2
        ⟨mem_allProdV_iff.2 ⟨(ρA i).isLt, by rw [← hval i]; exact Nat.lt_succ_of_lt (ρD i).isLt⟩,
         by simp only [Bool.and_eq_true, decide_eq_true_eq, ← hval i]; exact ⟨(ρD i).isLt, hi⟩⟩
    have hfreqE := hSt _ (List.mem_map.2 ⟨pair', hpair', rfl⟩) hfreqF
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hB'
    obtain ⟨i, hiN, hiE⟩ := Filter.frequently_atTop.1 hfreqE N
    have h1 := (List.mem_filter.1 hiE).2
    simp only [Bool.or_eq_true, decide_eq_true_eq, ← hval i] at h1
    rcases h1 with hsink | hmem
    · exact Nat.ne_of_lt (ρD i).isLt hsink
    · exact hN i hiN hmem

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Rabin, upper bound)**:
checking whether a nondeterministic Rabin automaton is DBP is in `NP`. -/
theorem rabinDBP_mem_NP : RabinDBPProblem ∈ NP encRabin := by
  let encTr := encPair encNat (encPair encNat encNat)
  let P : EncRabin → Finset (ℕ × ℕ × ℕ) → Prop := fun A S =>
    ∃ hwf : A.WellFormed,
      let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      D'.IsDeterministic ∧
        D'.omegaLanguage (rabinCond A.toRabinPairs) =
          A'.toPointedNA.omegaLanguage (rabinCond A.toRabinPairs)
  have hset : RabinDBPProblem =
      {A | ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.base.trans) ∧ P A S} := by
    ext A
    simp only [mem_rabinDBPProblem_iff, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨hwf, hDBP⟩
      obtain ⟨S, hS, hdet, hlang⟩ := (isDBPOmega_iff_exists_finset_subset hwf.base_wf _).1 hDBP
      exact ⟨S, hS, hwf, hdet, hlang⟩
    · rintro ⟨S, hS, hwf, hdet, hlang⟩
      exact ⟨hwf, (isDBPOmega_iff_exists_finset_subset hwf.base_wf _).2 ⟨S, hS, hdet, hlang⟩⟩
  rw [hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (encγ := encTr)
    (computableInPolyTime_encNFATrans.comp computableInPolyTime_encRabinBase)
    computableInPolyTime_rabinDBPCheck fun A l _ hsub => ?_
  rw [rabinDBPCheck_eq_true_iff A l hsub]
  simp [P]

/-- Polynomial-time embedding of an NCA `A` into a 1-pair Rabin automaton recognizing the exact
same coBüchi acceptance condition: pair `(Q, Q \ F)`. -/
def encRabinOfNCA (A : EncNFA) : EncRabin where
  base := A
  pairs := [(List.range A.numStates,
    (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))]

private theorem computableInPolyTime_encRabinOfNCA :
    ComputableInPolyTime encRabinOfNCA encNFA encRabin := by
  unfold encRabinOfNCA
  have hG : ComputableInPolyTime (fun A : EncNFA => List.range A.numStates)
      encNFA (encList encNat) := by
    have heq : (fun A : EncNFA => List.range A.numStates) =
        (fun A : EncNFA => (List.range A.numStates).map fun x => x) := by funext _; simp
    rw [heq]
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_encNFANumStates)
      (ComputableInPolyTime.unary_to_binary.comp (.snd encNFA encUnary))
  have hB : ComputableInPolyTime
      (fun A : EncNFA => (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))
      encNFA (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hG ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_mem
        (computableInPolyTime_encNFAAccept.comp (.fst _ _)) (.snd _ _))
  have hPairs : ComputableInPolyTime
      (fun A : EncNFA =>
        [(List.range A.numStates,
          (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))])
      encNFA (encList (encPair (encList encNat) (encList encNat))) := by
    have heq : (fun A : EncNFA =>
        [(List.range A.numStates,
          (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))]) =
        (fun A : EncNFA => ([0]).map fun _ =>
          (List.range A.numStates,
           (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))) := by
      funext A; rfl
    rw [heq]
    exact ComputableInPolyTime.mapConst [0] fun _ _ => hG.prod hB
  exact computableInPolyTime_encRabinMk ComputableInPolyTime.id' hPairs

private theorem rabinCond_encRabinOfNCA_eq (A : EncNFA) (hwf : A.WellFormed) :
    rabinCond (encRabinOfNCA A).toRabinPairs = coBuchiCond (A.toFinAutomaton hwf).accept := by
  unfold encRabinOfNCA EncRabin.toRabinPairs
  funext ρ
  apply propext
  rw [rabinCond_iff, coBuchiCond_iff]
  simp only [List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left,
    Set.mem_ofPred_eq, List.mem_range, Fin.is_lt, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, true_and, not_not, EncNFA.mem_toFinAutomaton_accept]
  exact ⟨fun h => h.2, fun h => ⟨Filter.Frequently.of_forall fun _ => trivial, h⟩⟩

/-- Semantic preservation of the NCA-to-Rabin embedding `encRabinOfNCA`. -/
theorem encRabinOfNCA_mem_rabinDBPProblem_iff (A : EncNFA) :
    encRabinOfNCA A ∈ RabinDBPProblem ↔ A ∈ NCADBPProblem := by
  simp only [mem_ncaDBPProblem_iff, mem_rabinDBPProblem_iff]
  constructor
  · rintro ⟨hwfR, hDBP⟩
    refine ⟨hwfR.base_wf, ?_⟩
    rw [rabinCond_encRabinOfNCA_eq A hwfR.base_wf] at hDBP
    exact hDBP
  · rintro ⟨hwf, hDBP⟩
    have hwfR : (encRabinOfNCA A).WellFormed :=
      ⟨hwf, fun p hp => by
        simp only [encRabinOfNCA, List.mem_singleton] at hp
        subst hp
        exact ⟨fun q hq => List.mem_range.1 hq,
          fun q hq => List.mem_range.1 (List.mem_filter.1 hq).1⟩⟩
    refine ⟨hwfR, ?_⟩
    rw [rabinCond_encRabinOfNCA_eq A hwf]
    exact hDBP

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Rabin, hardness)**:
checking whether a nondeterministic Rabin automaton is DBP is `NP`-hard. -/
theorem rabinDBP_npHard : NPHard encRabin RabinDBPProblem :=
  ncaDBP_npHard.trans ⟨encRabinOfNCA, computableInPolyTime_encRabinOfNCA,
    fun A => (encRabinOfNCA_mem_rabinDBPProblem_iff A).symm⟩

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Rabin)**:
checking whether a nondeterministic Rabin automaton is DBP is `NP`-complete. -/
theorem rabinDBP_npComplete : NPComplete encRabin RabinDBPProblem :=
  ⟨rabinDBP_mem_NP, rabinDBP_npHard⟩

/-! ### Part 2: Encoded Streett Automata and NP-Completeness of Streett DBP -/

/-- A concrete nondeterministic Streett automaton encoded by an underlying `EncNFA` transition
system together with a list of Streett pairs `(Eᵢ, Fᵢ)` of state-index lists. -/
@[ext]
structure EncStreett where
  /-- Underlying transition structure (`accept` is unused by Streett acceptance). -/
  base : EncNFA
  /-- Streett acceptance pairs `(Eᵢ, Fᵢ)`: visiting `Fᵢ` i.o. implies visiting `Eᵢ` i.o. -/
  pairs : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple equivalence for `EncStreett`. -/
@[expose] def encStreettToTuple : EncStreett ≃ (EncNFA × List (List ℕ × List ℕ)) where
  toFun A := (A.base, A.pairs)
  invFun p := ⟨p.1, p.2⟩
  left_inv A := by cases A; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Canonical bitstring encoding of `EncStreett`. -/
@[expose] def encStreett : EncStreett ↪ List Bool :=
  encStreettToTuple.toEmbedding.trans
    (encPair encNFA (encList (encPair (encList encNat) (encList encNat))))

private theorem computableInPolyTime_encStreettToTuple :
    ComputableInPolyTime (encStreettToTuple : EncStreett → EncNFA × List (List ℕ × List ℕ))
      encStreett (encPair encNFA (encList (encPair (encList encNat) (encList encNat)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encStreettBase :
    ComputableInPolyTime (fun A : EncStreett => A.base) encStreett encNFA :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_encStreettToTuple

private theorem computableInPolyTime_encStreettPairs :
    ComputableInPolyTime (fun A : EncStreett => A.pairs) encStreett
      (encList (encPair (encList encNat) (encList encNat))) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_encStreettToTuple

private theorem computableInPolyTime_encStreettMk {α : Type} {encIn : α ↪ List Bool}
    {f : α → EncNFA} {p : α → List (List ℕ × List ℕ)}
    (hf : ComputableInPolyTime f encIn encNFA)
    (hp : ComputableInPolyTime p encIn (encList (encPair (encList encNat) (encList encNat)))) :
    ComputableInPolyTime (fun x => EncStreett.mk (f x) (p x)) encIn encStreett :=
  (hf.prod hp).of_enc_eq fun _ => rfl

/-- Well-formedness of an encoded Streett automaton. -/
structure EncStreett.WellFormed (A : EncStreett) : Prop where
  base_wf : A.base.WellFormed
  pairs_lt : ∀ p ∈ A.pairs, (∀ q ∈ p.1, q < A.base.numStates) ∧ (∀ q ∈ p.2, q < A.base.numStates)

/-- Executable well-formedness check for `EncStreett`. -/
def EncStreett.wellFormedBool (A : EncStreett) : Bool :=
  A.base.wellFormedBool &&
    A.pairs.all fun p =>
      (p.1.all fun q => decide (q < A.base.numStates)) &&
        (p.2.all fun q => decide (q < A.base.numStates))

theorem EncStreett.wellFormedBool_eq_true_iff (A : EncStreett) :
    A.wellFormedBool = true ↔ A.WellFormed := by
  simp only [EncStreett.wellFormedBool, Bool.and_eq_true, A.base.wellFormedBool_eq_true_iff,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

private theorem computableInPolyTime_encStreettWellFormedBool :
    ComputableInPolyTime EncStreett.wellFormedBool encStreett encBool := by
  unfold EncStreett.wellFormedBool
  let encPairL := encPair (encList encNat) (encList encNat)
  have h1 := computableInPolyTime_encNFAWellFormedBool.comp computableInPolyTime_encStreettBase
  have hns : ComputableInPolyTime (fun A : EncStreett => A.base.numStates) encStreett encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_encNFANumStates.comp computableInPolyTime_encStreettBase)
  have h2 : ComputableInPolyTime
      (fun A : EncStreett => A.pairs.all fun p =>
        (p.1.all fun q => decide (q < A.base.numStates)) &&
          (p.2.all fun q => decide (q < A.base.numStates)))
      encStreett encBool := by
    refine ComputableInPolyTime.allWithInput computableInPolyTime_encStreettPairs ?_
    let encAP := encPair encStreett encPairL
    have hA : ComputableInPolyTime (fun z : EncStreett × (List ℕ × List ℕ) => z.1)
        encAP encStreett := .fst _ _
    have hp1 : ComputableInPolyTime (fun z : EncStreett × (List ℕ × List ℕ) => z.2.1)
        encAP (encList encNat) := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hp2 : ComputableInPolyTime (fun z : EncStreett × (List ℕ × List ℕ) => z.2.2)
        encAP (encList encNat) := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have c1 : ComputableInPolyTime
        (fun z : EncStreett × (List ℕ × List ℕ) =>
          z.2.1.all fun q => decide (q < z.1.base.numStates))
        encAP encBool :=
      ComputableInPolyTime.allWithInput hp1
        (ComputableInPolyTime.binary_lt' (.snd _ _) (hns.comp (hA.comp (.fst _ _))))
    have c2 : ComputableInPolyTime
        (fun z : EncStreett × (List ℕ × List ℕ) =>
          z.2.2.all fun q => decide (q < z.1.base.numStates))
        encAP encBool :=
      ComputableInPolyTime.allWithInput hp2
        (ComputableInPolyTime.binary_lt' (.snd _ _) (hns.comp (hA.comp (.fst _ _))))
    exact ComputableInPolyTime.bool_and.comp (c1.prod c2)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-- Streett acceptance pairs on `Fin A.base.numStates`. -/
def EncStreett.toStreettPairs (A : EncStreett) :
    List (Set (Fin A.base.numStates) × Set (Fin A.base.numStates)) :=
  A.pairs.map fun p => ({q | q.val ∈ p.1}, {q | q.val ∈ p.2})

/-- Decision problem: given an encoded nondeterministic Streett automaton `A`, is `A`
determinisable by pruning (`arXiv:1811.00483`, Section 8.3, `main.tex:1936`)? -/
def StreettDBPProblem : Set EncStreett :=
  {A | ∃ hwf : A.WellFormed,
    (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega (streettCond A.toStreettPairs)}

theorem mem_streettDBPProblem_iff {A : EncStreett} :
    A ∈ StreettDBPProblem ↔
      ∃ hwf : A.WellFormed,
        (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega
          (streettCond A.toStreettPairs) :=
  Iff.rfl

/-- Polynomial-time verifier for Streett DBP: checks well-formedness, determinism of `D`, and
emptiness of `A × D̄` (checking both sink-reaching runs and Rabin-violating runs of `D` against the
Streett condition of `A`). -/
private def streettDBPCheck (p : EncStreett × List (ℕ × ℕ × ℕ)) : Bool :=
  let A := p.1
  let D := p.2
  let U := allProdV A.base.numStates
  let n := A.base.numStates
  let stA := A.pairs.map fun pair =>
    (U.filter fun v => decide (v.1 ∈ pair.1),
     U.filter fun v => decide (v.1 ∈ pair.2))
  A.wellFormedBool && isDetTrans D &&
    !(emersonLeiNonEmpty A.base D (U.filter fun v => decide (v.2 = n)) [] stA) &&
    !(A.pairs.any fun pair =>
      emersonLeiNonEmpty A.base D
        (U.filter fun v => decide (v.2 < n) && decide (v.2 ∈ pair.2))
        (U.filter fun v => decide (v.2 = n) || decide (v.2 ∈ pair.1))
        stA)

private theorem computableInPolyTime_streettDBPCheck :
    ComputableInPolyTime streettDBPCheck
      (encWithEntries encStreett (encPair encNat (encPair encNat encNat))) encBool := by
  unfold streettDBPCheck
  let encTr := encPair encNat (encPair encNat encNat)
  let encPairL := encPair (encList encNat) (encList encNat)
  let encL := encList encProdV
  let encSt := encList (encPair encL encL)
  let encIn := encWithEntries encStreett encTr
  have hA : ComputableInPolyTime (fun p : _ => p.1) encIn encStreett := .fst _ _
  have hD : ComputableInPolyTime (fun p : _ => p.2) encIn (encList encTr) := .snd _ _
  have hBase : ComputableInPolyTime (fun p : _ => p.1.base) encIn encNFA :=
    computableInPolyTime_encStreettBase.comp hA
  have hPairs : ComputableInPolyTime (fun p : _ => p.1.pairs) encIn (encList encPairL) :=
    computableInPolyTime_encStreettPairs.comp hA
  have hn : ComputableInPolyTime (fun p : _ => p.1.base.numStates) encIn encUnary :=
    computableInPolyTime_encNFANumStates.comp hBase
  have hU : ComputableInPolyTime (fun p : _ => allProdV p.1.base.numStates) encIn encL :=
    computableInPolyTime_allProdV.comp hn
  have hwf := computableInPolyTime_encStreettWellFormedBool.comp hA
  have hdet := computableInPolyTime_isDetTrans.comp hD
  have hStA : ComputableInPolyTime
      (fun p : EncStreett × List (ℕ × ℕ × ℕ) =>
        p.1.pairs.map fun pair =>
          ((allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair.1),
           (allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair.2)))
      encIn encSt := by
    refine ComputableInPolyTime.mapWithInput hPairs ?_
    let encQ := encPair encIn encPairL
    have hq1 : ComputableInPolyTime (fun q : _ => q.1) encQ encIn := .fst _ _
    have hqU := hU.comp hq1
    have hqp1 : ComputableInPolyTime (fun q : _ => q.2.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqp2 : ComputableInPolyTime (fun q : _ => q.2.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hf1 : ComputableInPolyTime
        (fun q : (EncStreett × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v => decide (v.1 ∈ q.2.1))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv1 : ComputableInPolyTime (fun z : _ => z.2.1) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      exact ComputableInPolyTime.decide_mem (hqp1.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv1)
    have hf2 : ComputableInPolyTime
        (fun q : (EncStreett × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v => decide (v.1 ∈ q.2.2))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv1 : ComputableInPolyTime (fun z : _ => z.2.1) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      exact ComputableInPolyTime.decide_mem (hqp2.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv1)
    exact hf1.prod hf2
  have hSinkG : ComputableInPolyTime
      (fun p : EncStreett × List (ℕ × ℕ × ℕ) =>
        (allProdV p.1.base.numStates).filter fun v => decide (v.2 = p.1.base.numStates))
      encIn encL := by
    refine ComputableInPolyTime.filterWithInput hU ?_
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _)) (hn.comp (.fst _ _))
  have hSink := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_emersonLeiNonEmpty.comp
      (((((hBase.prod hD).prod hSinkG).prod (.const [])).prod hStA)))
  have hany : ComputableInPolyTime
      (fun p : EncStreett × List (ℕ × ℕ × ℕ) =>
        p.1.pairs.any fun pair =>
          emersonLeiNonEmpty p.1.base p.2
            ((allProdV p.1.base.numStates).filter fun v =>
              decide (v.2 < p.1.base.numStates) && decide (v.2 ∈ pair.2))
            ((allProdV p.1.base.numStates).filter fun v =>
              decide (v.2 = p.1.base.numStates) || decide (v.2 ∈ pair.1))
            (p.1.pairs.map fun pair' =>
              ((allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair'.1),
               (allProdV p.1.base.numStates).filter fun v => decide (v.1 ∈ pair'.2))))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hPairs ?_
    let encQ := encPair encIn encPairL
    have hq1 : ComputableInPolyTime (fun q : _ => q.1) encQ encIn := .fst _ _
    have hqU := hU.comp hq1
    have hqn := hn.comp hq1
    have hqp1 : ComputableInPolyTime (fun q : _ => q.2.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hqp2 : ComputableInPolyTime (fun q : _ => q.2.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hG : ComputableInPolyTime
        (fun q : (EncStreett × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v =>
            decide (v.2 < q.1.1.base.numStates) && decide (v.2 ∈ q.2.2))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have hv2b := ComputableInPolyTime.unary_to_binary.comp hv2
      have hlt := ComputableInPolyTime.binary_lt' hv2b
        (ComputableInPolyTime.unary_to_binary.comp (hqn.comp (.fst _ _)))
      have hmem := ComputableInPolyTime.decide_mem (hqp2.comp (.fst _ _)) hv2b
      exact ComputableInPolyTime.bool_and.comp (hlt.prod hmem)
    have hB : ComputableInPolyTime
        (fun q : (EncStreett × List (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ) =>
          (allProdV q.1.1.base.numStates).filter fun v =>
            decide (v.2 = q.1.1.base.numStates) || decide (v.2 ∈ q.2.1))
        encQ encL := by
      refine ComputableInPolyTime.filterWithInput hqU ?_
      have hv2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encQ encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have heq := ComputableInPolyTime.decide_eq' hv2 (hqn.comp (.fst _ _))
      have hmem := ComputableInPolyTime.decide_mem (hqp1.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hv2)
      exact ComputableInPolyTime.bool_or' heq hmem
    exact computableInPolyTime_emersonLeiNonEmpty.comp
      ((((((hBase.comp hq1).prod (hD.comp hq1)).prod hG).prod hB).prod (hStA.comp hq1)))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hwf.prod hdet)).prod hSink)).prod
      (ComputableInPolyTime.bool_not.comp hany))

private theorem streettDBPCheck_eq_true_iff (A : EncStreett) (D : List (ℕ × ℕ × ℕ))
    (hsub : ∀ t ∈ D, t ∈ A.base.trans) :
    streettDBPCheck (A, D) = true ↔
      ∃ hwf : A.WellFormed,
        let A' := A.base.toFinAutomaton hwf.base_wf
        let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
          PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
        D'.IsDeterministic ∧
          D'.omegaLanguage (streettCond A.toStreettPairs) =
            A'.toPointedNA.omegaLanguage (streettCond A.toStreettPairs) := by
  unfold streettDBPCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', A.wellFormedBool_eq_true_iff, List.any_eq_false]
  let stA := A.pairs.map fun pair =>
    ((allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.1),
     (allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.2))
  constructor
  · rintro ⟨⟨⟨hwf, hdet⟩, hnoSink⟩, hnoPair⟩
    refine ⟨hwf, ?_, ?_⟩
    · refine PointedNA.isDeterministic_iff.2 fun p a q₁ h1 q₂ h2 => Fin.ext ?_
      exact (isDetTrans_eq_true_iff D).1 hdet p.val a.val q₁.val q₂.val h1 h2
    · let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
      ext w
      change w ∈ D'.omegaLanguage (streettCond A.toStreettPairs) ↔
        w ∈ A'.toPointedNA.omegaLanguage (streettCond A.toStreettPairs)
      constructor
      · intro hw
        obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [PointedNA.isRunInf_iff] at hρ
        exact PointedNA.mem_omegaLanguage_iff.2 ⟨ρ, PointedNA.isRunInf_iff.2
          ⟨hρ.1, fun i => (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hsub _ (hρ.2 i))⟩, hAcc⟩
      · intro hw
        by_contra hnotD
        obtain ⟨ρA, hρA, hAccA⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        let rD : ℕ → ℕ := Nat.rec A.base.start fun i q => dTotStep A.base D q (w i).val
        have hrD_le : ∀ i, rD i ≤ A.base.numStates := fun i => by
          cases i with
          | zero => exact hwf.base_wf.start_lt.le
          | succ i => exact dTotStep_le A.base D _ _
        have hall : ∀ i, ((ρA i).val, rD i) ∈ allProdV A.base.numStates := fun i =>
          mem_allProdV_iff.2 ⟨(ρA i).isLt, Nat.lt_succ_of_le (hrD_le i)⟩
        have hStA_ok : ∀ pair ∈ stA,
            (∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ pair.2) →
            (∃ᶠ i in atTop, ((ρA i).val, rD i) ∈ pair.1) := by
          intro sp hsp hfreqF
          simp only [stA, List.mem_map] at hsp
          obtain ⟨pair, hpair, rfl⟩ := hsp
          have hF : ∃ᶠ i in atTop, ρA i ∈ ({q : Fin A.base.numStates | q.val ∈ pair.2}) :=
            hfreqF.mono fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2
          have hE := (streettCond_iff.1 hAccA) _ (List.mem_map.2 ⟨pair, hpair, rfl⟩) hF
          exact hE.mono fun i hi => List.mem_filter.2 ⟨hall i, decide_eq_true hi⟩
        rcases Classical.em (∃ i₀, rD i₀ = A.base.numStates) with hsink | hsink
        · obtain ⟨i₀, hi₀⟩ := hsink
          have hstay := rD_eq_sink_of_ge hwf.base_wf hsub w hi₀
          have hEL : emersonLeiNonEmpty A.base D
              ((allProdV A.base.numStates).filter fun v => decide (v.2 = A.base.numStates))
              [] stA = true := by
            rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub]
            refine ⟨w, ρA, hρA, ?_, (Filter.Eventually.of_forall fun _ h => by cases h), hStA_ok⟩
            exact Filter.frequently_atTop.2 fun a =>
              ⟨max a i₀, le_max_left _ _, List.mem_filter.2
                ⟨hall _, decide_eq_true (hstay _ (le_max_right _ _))⟩⟩
          exact absurd hEL (by simp [stA, hnoSink])
        · push Not at hsink
          have hlt : ∀ i, rD i < A.base.numStates := fun i =>
            lt_of_le_of_ne (hrD_le i) (hsink i)
          obtain ⟨ρD, hρD, hρDval⟩ := exists_isRunInf_of_rD_lt hwf.base_wf hdet w hlt
          have hnotAccD : ¬ streettCond A.toStreettPairs ρD := fun hAccD =>
            hnotD (PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, hρD, hAccD⟩)
          rw [streettCond_iff] at hnotAccD
          push Not at hnotAccD
          obtain ⟨p, hpMap, hF', hnotE'⟩ := hnotAccD
          simp only [EncStreett.toStreettPairs, List.mem_map] at hpMap
          obtain ⟨pair, hpair, rfl⟩ := hpMap
          have hEL : emersonLeiNonEmpty A.base D
              ((allProdV A.base.numStates).filter fun v =>
                decide (v.2 < A.base.numStates) && decide (v.2 ∈ pair.2))
              ((allProdV A.base.numStates).filter fun v =>
                decide (v.2 = A.base.numStates) || decide (v.2 ∈ pair.1))
              stA = true := by
            rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub]
            refine ⟨w, ρA, hρA, ?_, ?_, hStA_ok⟩
            · exact hF'.mono fun i hi => List.mem_filter.2 ⟨hall i, by
                simp only [Bool.and_eq_true, decide_eq_true_eq, ← hρDval i]
                exact ⟨(ρD i).isLt, hi⟩⟩
            · exact hnotE'.mono fun i hi hmem => by
                have h1 := (List.mem_filter.1 hmem).2
                simp only [Bool.or_eq_true, decide_eq_true_eq, ← hρDval i] at h1
                rcases h1 with hs | hm
                · exact Nat.ne_of_lt (ρD i).isLt hs
                · exact hi hm
          exact absurd hEL (by simp [stA, hnoPair pair hpair])
  · rintro ⟨hwf, hdet', hlang⟩
    have hdet : isDetTrans D = true := by
      rw [isDetTrans_eq_true_iff]
      intro p a q₁ q₂ h1 h2
      have hp : p < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h1)).1
      have ha : a < A.base.numAlpha := (hwf.base_wf.trans_lt _ (hsub _ h1)).2.1
      have hq₁ : q₁ < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h1)).2.2
      have hq₂ : q₂ < A.base.numStates := (hwf.base_wf.trans_lt _ (hsub _ h2)).2.2
      have hEq := (PointedNA.isDeterministic_iff.1 hdet') ⟨p, hp⟩ ⟨a, ha⟩
        (show (⟨q₁, hq₁⟩ : Fin A.base.numStates) ∈ _ from h1)
        (show (⟨q₂, hq₂⟩ : Fin A.base.numStates) ∈ _ from h2)
      exact congrArg Fin.val hEq
    have hAccA_of_stA : ∀ (w : ωSequence (Fin A.base.numAlpha))
        (ρA : ωSequence (Fin A.base.numStates)),
        (∀ pair ∈ stA,
          (∃ᶠ i in atTop,
            ((ρA i).val, Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i) ∈
              pair.2) →
          (∃ᶠ i in atTop,
            ((ρA i).val, Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i) ∈
              pair.1)) →
        streettCond A.toStreettPairs ρA := by
      intro w ρA hSt
      rw [streettCond_iff]
      intro p hp hF
      simp only [EncStreett.toStreettPairs, List.mem_map] at hp
      obtain ⟨pair, hpair, rfl⟩ := hp
      have hF' : ∃ᶠ i in atTop,
          ((ρA i).val, Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i) ∈
            (allProdV A.base.numStates).filter fun v => decide (v.1 ∈ pair.2) :=
        hF.mono fun i hi => List.mem_filter.2 ⟨mem_allProdV_iff.2 ⟨(ρA i).isLt,
          Nat.lt_succ_of_le (by
            cases i with
            | zero => exact hwf.base_wf.start_lt.le
            | succ i => exact dTotStep_le A.base D _ _)⟩, decide_eq_true hi⟩
      exact (hSt _ (List.mem_map.2 ⟨pair, hpair, rfl⟩) hF').mono fun i hi =>
        of_decide_eq_true (List.mem_filter.1 hi).2
    refine ⟨⟨⟨hwf, hdet⟩, ?_⟩, fun pair hpair => ?_⟩
    · by_contra htrue
      have hEL : emersonLeiNonEmpty A.base D
          ((allProdV A.base.numStates).filter fun v => decide (v.2 = A.base.numStates))
          [] stA = true := by
        cases h : emersonLeiNonEmpty _ _ _ _ _ <;> simp_all [stA]
      rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub] at hEL
      obtain ⟨w, ρA, hρA, hG, _, hSt⟩ := hEL
      have hwA : w ∈ (A.base.toFinAutomaton hwf.base_wf).toPointedNA.omegaLanguage
          (streettCond A.toStreettPairs) :=
        PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, hρA, hAccA_of_stA w ρA hSt⟩
      rw [← hlang] at hwA
      obtain ⟨ρD, hρD, _⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
      have hval := val_eq_rD_of_isRunInf hwf.base_wf hdet hρD
      obtain ⟨i, _, hiG⟩ := Filter.frequently_atTop.1 hG 0
      have hs : (ρD i).val = A.base.numStates := by
        rw [hval i]; exact of_decide_eq_true (List.mem_filter.1 hiG).2
      exact Nat.ne_of_lt (ρD i).isLt hs
    · by_contra htrue
      have hEL : emersonLeiNonEmpty A.base D
          ((allProdV A.base.numStates).filter fun v =>
            decide (v.2 < A.base.numStates) && decide (v.2 ∈ pair.2))
          ((allProdV A.base.numStates).filter fun v =>
            decide (v.2 = A.base.numStates) || decide (v.2 ∈ pair.1))
          stA = true := by
        cases h : emersonLeiNonEmpty _ _ _ _ _ <;> simp_all [stA]
      rw [emersonLeiNonEmpty_eq_true_iff hwf.base_wf hdet hsub] at hEL
      obtain ⟨w, ρA, hρA, hG, hB, hSt⟩ := hEL
      have hwA : w ∈ (A.base.toFinAutomaton hwf.base_wf).toPointedNA.omegaLanguage
          (streettCond A.toStreettPairs) :=
        PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, hρA, hAccA_of_stA w ρA hSt⟩
      rw [← hlang] at hwA
      obtain ⟨ρD, hρD, hAccD⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
      have hval := val_eq_rD_of_isRunInf hwf.base_wf hdet hρD
      have hfreqF : ∃ᶠ i in atTop, ρD i ∈ ({q : Fin A.base.numStates | q.val ∈ pair.2}) :=
        hG.mono fun i hi => by
          have h1 := (Bool.and_eq_true _ _).mp (List.mem_filter.1 hi).2
          change (ρD i).val ∈ pair.2
          rw [hval i]; exact of_decide_eq_true h1.2
      have hfreqE := (streettCond_iff.1 hAccD) _ (List.mem_map.2 ⟨pair, hpair, rfl⟩) hfreqF
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hB
      obtain ⟨i, hiN, hiE⟩ := Filter.frequently_atTop.1 hfreqE N
      exact hN i hiN (List.mem_filter.2
        ⟨mem_allProdV_iff.2 ⟨(ρA i).isLt, by
            dsimp only; rw [← hval i]; exact Nat.lt_succ_of_lt (ρD i).isLt⟩,
         by simp only [Bool.or_eq_true, decide_eq_true_eq, ← hval i]; exact Or.inr hiE⟩)

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Streett, upper bound)**:
checking whether a nondeterministic Streett automaton is DBP is in `NP`. -/
theorem streettDBP_mem_NP : StreettDBPProblem ∈ NP encStreett := by
  let encTr := encPair encNat (encPair encNat encNat)
  let P : EncStreett → Finset (ℕ × ℕ × ℕ) → Prop := fun A S =>
    ∃ hwf : A.WellFormed,
      let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      D'.IsDeterministic ∧
        D'.omegaLanguage (streettCond A.toStreettPairs) =
          A'.toPointedNA.omegaLanguage (streettCond A.toStreettPairs)
  have hset : StreettDBPProblem =
      {A | ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.base.trans) ∧ P A S} := by
    ext A
    simp only [mem_streettDBPProblem_iff, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨hwf, hDBP⟩
      obtain ⟨S, hS, hdet, hlang⟩ := (isDBPOmega_iff_exists_finset_subset hwf.base_wf _).1 hDBP
      exact ⟨S, hS, hwf, hdet, hlang⟩
    · rintro ⟨S, hS, hwf, hdet, hlang⟩
      exact ⟨hwf, (isDBPOmega_iff_exists_finset_subset hwf.base_wf _).2 ⟨S, hS, hdet, hlang⟩⟩
  rw [hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (encγ := encTr)
    (computableInPolyTime_encNFATrans.comp computableInPolyTime_encStreettBase)
    computableInPolyTime_streettDBPCheck fun A l _ hsub => ?_
  rw [streettDBPCheck_eq_true_iff A l hsub]
  simp [P]

/-- Polynomial-time embedding of an NCA `A` into a 1-pair Streett automaton recognizing the exact
same coBüchi acceptance condition: pair `(∅, Q \ F)`. -/
def encStreettOfNCA (A : EncNFA) : EncStreett where
  base := A
  pairs := [([], (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))]

private theorem computableInPolyTime_encStreettOfNCA :
    ComputableInPolyTime encStreettOfNCA encNFA encStreett := by
  unfold encStreettOfNCA
  have hG : ComputableInPolyTime (fun A : EncNFA => List.range A.numStates)
      encNFA (encList encNat) := by
    have heq : (fun A : EncNFA => List.range A.numStates) =
        (fun A : EncNFA => (List.range A.numStates).map fun x => x) := by funext _; simp
    rw [heq]
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_encNFANumStates)
      (ComputableInPolyTime.unary_to_binary.comp (.snd encNFA encUnary))
  have hF : ComputableInPolyTime
      (fun A : EncNFA => (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))
      encNFA (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hG ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_mem
        (computableInPolyTime_encNFAAccept.comp (.fst _ _)) (.snd _ _))
  have hPairs : ComputableInPolyTime
      (fun A : EncNFA =>
        [([], (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))])
      encNFA (encList (encPair (encList encNat) (encList encNat))) := by
    have heq : (fun A : EncNFA =>
        [(([] : List ℕ), (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))]) =
        (fun A : EncNFA => ([0]).map fun _ =>
          (([] : List ℕ), (List.range A.numStates).filter fun q => !decide (q ∈ A.accept))) := by
      funext A; rfl
    rw [heq]
    exact ComputableInPolyTime.mapConst [0] fun _ _ => (ComputableInPolyTime.const []).prod hF
  exact computableInPolyTime_encStreettMk ComputableInPolyTime.id' hPairs

private theorem streettCond_encStreettOfNCA_eq (A : EncNFA) (hwf : A.WellFormed) :
    streettCond (encStreettOfNCA A).toStreettPairs = coBuchiCond (A.toFinAutomaton hwf).accept := by
  unfold encStreettOfNCA EncStreett.toStreettPairs
  funext ρ
  apply propext
  rw [streettCond_iff, coBuchiCond_iff]
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq, Set.mem_ofPred_eq,
    List.not_mem_nil, Filter.frequently_false, imp_false, Filter.not_frequently, List.mem_filter,
    List.mem_range, Fin.is_lt, true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
    EncNFA.mem_toFinAutomaton_accept]

/-- Semantic preservation of the NCA-to-Streett embedding `encStreettOfNCA`. -/
theorem encStreettOfNCA_mem_streettDBPProblem_iff (A : EncNFA) :
    encStreettOfNCA A ∈ StreettDBPProblem ↔ A ∈ NCADBPProblem := by
  simp only [mem_ncaDBPProblem_iff, mem_streettDBPProblem_iff]
  constructor
  · rintro ⟨hwfS, hDBP⟩
    refine ⟨hwfS.base_wf, ?_⟩
    rw [streettCond_encStreettOfNCA_eq A hwfS.base_wf] at hDBP
    exact hDBP
  · rintro ⟨hwf, hDBP⟩
    have hwfS : (encStreettOfNCA A).WellFormed :=
      ⟨hwf, fun p hp => by
        simp only [encStreettOfNCA, List.mem_singleton] at hp
        subst hp
        exact ⟨(fun _ h => by cases h),
          fun q hq => List.mem_range.1 (List.mem_filter.1 hq).1⟩⟩
    refine ⟨hwfS, ?_⟩
    rw [streettCond_encStreettOfNCA_eq A hwf]
    exact hDBP

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Streett, hardness)**:
checking whether a nondeterministic Streett automaton is DBP is `NP`-hard. -/
theorem streettDBP_npHard : NPHard encStreett StreettDBPProblem :=
  ncaDBP_npHard.trans ⟨encStreettOfNCA, computableInPolyTime_encStreettOfNCA,
    fun A => (encStreettOfNCA_mem_streettDBPProblem_iff A).symm⟩

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Streett)**:
checking whether a nondeterministic Streett automaton is DBP is `NP`-complete. -/
theorem streettDBP_npComplete : NPComplete encStreett StreettDBPProblem :=
  ⟨streettDBP_mem_NP, streettDBP_npHard⟩

end Papers.arxiv_1811_00483
