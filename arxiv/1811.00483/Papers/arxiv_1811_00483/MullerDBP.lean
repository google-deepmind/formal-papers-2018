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
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of DBP for Muller Automata (Section 8.3)

This module proves the Muller part of **Theorem (`arXiv:1811.00483`, Section 8.3,
`main.tex:1936`)**: checking whether a nondeterministic Muller automaton is determinisable by
pruning (DBP) is `NP`-complete.

Membership in `NP` guesses a deterministic transition subset `D ⊆ A.trans` and decides
`L(A) ⊆ L(D)` in deterministic polynomial time by testing reachability and strongly connected
components of `A × D_tot` restricted to `S × W` for each accepting set `S ∈ ℱ` and each
candidate second-projection restriction `W ∈ {[n], {0, …, n - 1}} ∪ {T \ {q₀} | T ∈ ℱ, q₀ ∈ T}`.
`NP`-hardness reduces directly from `Cslib.Complexity.DirHamCycle` using the cloud automaton
`cloudNCA G` from `CoBuchiDBPHard.lean`, equipped with the polynomial-size Muller family
`{[3*i, 3*i + 1] | i < n}` which agrees identically with coBüchi acceptance on every run of
`cloudNCA G`.

## Main definitions

* `EncMuller`, `encMuller`, `EncMuller.WellFormed`, `EncMuller.toMullerFamily`,
  `MullerDBPProblem`: encoded nondeterministic Muller automata and their DBP decision problem.
* `encMullerOfGraph`: polynomial-time reduction from `DirHamCycle` to `MullerDBPProblem`.

## Main results

* `mullerDBP_mem_NP`, `mullerDBP_npHard`, `mullerDBP_npComplete`:
  `MullerDBPProblem` is `NP`-complete (`main.tex:1936`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Filter Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Encoded Muller Automata Carrier -/

/-- A concrete nondeterministic Muller automaton encoded by an underlying `EncNFA` transition
system together with an explicit list `family` of accepting state subsets. -/
@[ext]
structure EncMuller where
  /-- Underlying transition structure (`accept` is unused by Muller acceptance). -/
  base : EncNFA
  /-- Explicit family `ℱ` of accepting subsets of states. -/
  family : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple equivalence for `EncMuller`. -/
@[expose] def encMullerToTuple : EncMuller ≃ (EncNFA × List (List ℕ)) where
  toFun A := (A.base, A.family)
  invFun p := ⟨p.1, p.2⟩
  left_inv A := by cases A; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Canonical bitstring encoding of `EncMuller`. -/
@[expose] def encMuller : EncMuller ↪ List Bool :=
  encMullerToTuple.toEmbedding.trans (encPair encNFA (encList (encList encNat)))

private theorem computableInPolyTime_encMullerToTuple :
    ComputableInPolyTime (encMullerToTuple : EncMuller → EncNFA × List (List ℕ))
      encMuller (encPair encNFA (encList (encList encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encMullerBase :
    ComputableInPolyTime (fun A : EncMuller => A.base) encMuller encNFA :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_encMullerToTuple

private theorem computableInPolyTime_encMullerFamily :
    ComputableInPolyTime (fun A : EncMuller => A.family) encMuller (encList (encList encNat)) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_encMullerToTuple

private theorem computableInPolyTime_encMullerMk {α : Type} {encIn : α ↪ List Bool}
    {f : α → EncNFA} {p : α → List (List ℕ)}
    (hf : ComputableInPolyTime f encIn encNFA)
    (hp : ComputableInPolyTime p encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => EncMuller.mk (f x) (p x)) encIn encMuller :=
  (hf.prod hp).of_enc_eq fun _ => rfl

/-- Well-formedness of an encoded Muller automaton. -/
structure EncMuller.WellFormed (A : EncMuller) : Prop where
  base_wf : A.base.WellFormed
  family_lt : ∀ S ∈ A.family, ∀ q ∈ S, q < A.base.numStates

/-- Executable well-formedness check for `EncMuller`. -/
def EncMuller.wellFormedBool (A : EncMuller) : Bool :=
  A.base.wellFormedBool &&
    A.family.all fun S => S.all fun q => decide (q < A.base.numStates)

theorem EncMuller.wellFormedBool_eq_true_iff (A : EncMuller) :
    A.wellFormedBool = true ↔ A.WellFormed := by
  simp only [EncMuller.wellFormedBool, Bool.and_eq_true, A.base.wellFormedBool_eq_true_iff,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

private theorem computableInPolyTime_encMullerWellFormedBool :
    ComputableInPolyTime EncMuller.wellFormedBool encMuller encBool := by
  unfold EncMuller.wellFormedBool
  have h1 := computableInPolyTime_encNFAWellFormedBool.comp computableInPolyTime_encMullerBase
  have hns : ComputableInPolyTime (fun A : EncMuller => A.base.numStates) encMuller encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_encNFANumStates.comp computableInPolyTime_encMullerBase)
  have h2 : ComputableInPolyTime
      (fun A : EncMuller => A.family.all fun S => S.all fun q => decide (q < A.base.numStates))
      encMuller encBool := by
    refine ComputableInPolyTime.allWithInput computableInPolyTime_encMullerFamily ?_
    refine ComputableInPolyTime.allWithInput (.snd _ _) ?_
    exact ComputableInPolyTime.binary_lt' (.snd _ _)
      (hns.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-- Muller acceptance family on `Fin A.base.numStates`. -/
def EncMuller.toMullerFamily (A : EncMuller) : Set (Set (Fin A.base.numStates)) :=
  {X | ∃ S ∈ A.family, X = {q | q.val ∈ S}}

/-- Decision problem: given an encoded nondeterministic Muller automaton `A`, is `A`
determinisable by pruning (`arXiv:1811.00483`, Section 8.3, `main.tex:1936`)? -/
def MullerDBPProblem : Set EncMuller :=
  {A | ∃ hwf : A.WellFormed,
    (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega (mullerCond A.toMullerFamily)}

theorem mem_mullerDBPProblem_iff {A : EncMuller} :
    A ∈ MullerDBPProblem ↔
      ∃ hwf : A.WellFormed,
        (A.base.toFinAutomaton hwf.base_wf).toPointedNA.IsDBPOmega
          (mullerCond A.toMullerFamily) :=
  Iff.rfl

/-! ### Part 1: Deterministic Polynomial-Time Muller Emptiness Checker & `NP` Membership -/

/-- Sink state `A.numStates` is absorbing in `dTotStep A D` whenever `A.WellFormed` and
`D ⊆ A.trans`. -/
private theorem muller_dTotStep_sink {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
    (hsub : ∀ t ∈ D, t ∈ A.trans) (a : ℕ) :
    dTotStep A D A.numStates a = A.numStates :=
  dTotStep_eq_sink_of_forall_not_mem fun _ _ hmem =>
    Nat.lt_irrefl _ (hwf.trans_lt _ (hsub _ hmem)).1

/-- Once `rD` hits `A.numStates`, it stays at `A.numStates` forever. -/
private theorem muller_rD_eq_sink_of_ge {A : EncNFA} (hwf : A.WellFormed) {D : List (ℕ × ℕ × ℕ)}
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
    rw [ih (by omega), muller_dTotStep_sink hwf hsub]

/-- Every $\omega$-sequence over a finite type eventually stays inside its `infOcc` set. -/
private theorem eventually_mem_infOcc {Q : Type*} [Finite Q] (ρ : ωSequence Q) :
    ∀ᶠ i in atTop, ρ i ∈ ρ.infOcc := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ i in atTop, ρ i ∈ (ρ.infOcc)ᶜ := hnot
  obtain ⟨q, hq_not, hq_freq⟩ := ωSequence.frequently_in_finite_type.1 hfreq
  exact hq_not hq_freq

/-- Check whether the reachable subgraph `R` restricted to `S × W` contains a nontrivial SCC `K`
whose first projection covers all of `S` and whose second projection either hits sink `n` or does
not equal any `T ∈ A.family`. -/
private def mullerBadForSW (A : EncMuller) (D : List (ℕ × ℕ × ℕ)) (R : List ProdV)
    (S W : List ℕ) : Bool :=
  let V := R.filter fun v => decide (v.1 ∈ S) && decide (v.2 ∈ W)
  V.any fun v =>
    decide (v ∈ reachIn A.base D V v) &&
      (let K := V.filter fun u => inSameSCC A.base D V v u
       (S.all fun q => K.any fun u => decide (u.1 = q)) &&
       (decide (v.2 = A.base.numStates) ||
         !(A.family.any fun T =>
           (T.all fun q => K.any fun u => decide (u.2 = q)) &&
           (K.all fun u => decide (u.2 ∈ T)))))

private theorem computableInPolyTime_mullerBadForSW :
    ComputableInPolyTime
      (fun p : ((((EncMuller × List (ℕ × ℕ × ℕ)) × List ProdV) × List ℕ) × List ℕ) =>
        mullerBadForSW p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encMuller
        (encList (encPair encNat (encPair encNat encNat)))) (encList encProdV))
        (encList encNat)) (encList encNat))
      encBool := by
  unfold mullerBadForSW
  let encTr := encPair encNat (encPair encNat encNat)
  let encL := encList encProdV
  let encN := encList encNat
  let encIn := encPair (encPair (encPair (encPair encMuller (encList encTr)) encL) encN) encN
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1.1) encIn encMuller :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hD : ComputableInPolyTime (fun p : _ => p.1.1.1.2) encIn (encList encTr) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hR : ComputableInPolyTime (fun p : _ => p.1.1.2) encIn encL :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hS : ComputableInPolyTime (fun p : _ => p.1.2) encIn encN :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hW : ComputableInPolyTime (fun p : _ => p.2) encIn encN := .snd _ _
  have hBase := computableInPolyTime_encMullerBase.comp hA
  have hFam := computableInPolyTime_encMullerFamily.comp hA
  have hn := computableInPolyTime_encNFANumStates.comp hBase
  have hV : ComputableInPolyTime
      (fun p : (((EncMuller × List (ℕ × ℕ × ℕ)) × List ProdV) × List ℕ) × List ℕ =>
        p.1.1.2.filter fun v => decide (v.1 ∈ p.1.2) && decide (v.2 ∈ p.2))
      encIn encL := by
    refine ComputableInPolyTime.filterWithInput hR ?_
    have hv1 : ComputableInPolyTime (fun z : _ => z.2.1) (encPair encIn encProdV) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hv2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encIn encProdV) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have c1 := ComputableInPolyTime.decide_mem (hS.comp (.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp hv1)
    have c2 := ComputableInPolyTime.decide_mem (hW.comp (.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp hv2)
    exact ComputableInPolyTime.bool_and.comp (c1.prod c2)
  refine ComputableInPolyTime.anyWithInput hV ?_
  let encQ := encPair encIn encProdV
  have hq : ComputableInPolyTime (fun q : _ => q.1) encQ encIn := .fst _ _
  have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encProdV := .snd _ _
  have hqV := hV.comp hq
  have hqAD := (hBase.comp hq).prod (hD.comp hq)
  have hcyc := ComputableInPolyTime.decide_mem
    (computableInPolyTime_reachIn.comp ((hqAD.prod hqV).prod hv)) hv
  have hK : ComputableInPolyTime
      (fun q : ((((EncMuller × List (ℕ × ℕ × ℕ)) × List ProdV) × List ℕ) × List ℕ) × ProdV =>
        let V := q.1.1.1.2.filter fun v => decide (v.1 ∈ q.1.1.2) && decide (v.2 ∈ q.1.2)
        V.filter fun u => inSameSCC q.1.1.1.1.1.base q.1.1.1.1.2 V q.2 u)
      encQ encL := by
    refine ComputableInPolyTime.filterWithInput hqV ?_
    exact computableInPolyTime_inSameSCC.comp
      ((((hqAD.comp (.fst _ _)).prod (hqV.comp (.fst _ _))).prod
        (hv.comp (.fst _ _))).prod (.snd _ _))
  have hCovS : ComputableInPolyTime
      (fun q : ((((EncMuller × List (ℕ × ℕ × ℕ)) × List ProdV) × List ℕ) × List ℕ) × ProdV =>
        let V := q.1.1.1.2.filter fun v => decide (v.1 ∈ q.1.1.2) && decide (v.2 ∈ q.1.2)
        let K := V.filter fun u => inSameSCC q.1.1.1.1.1.base q.1.1.1.1.2 V q.2 u
        q.1.1.2.all fun x => K.any fun u => decide (u.1 = x))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput (hS.comp hq) ?_
    refine ComputableInPolyTime.anyWithInput (hK.comp (.fst _ _)) ?_
    have hu1 : ComputableInPolyTime (fun z : _ => z.2.1)
        (encPair (encPair encQ encNat) encProdV) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hu1b := ComputableInPolyTime.unary_to_binary.comp hu1
    have hx := (ComputableInPolyTime.snd encQ encNat).comp
      (ComputableInPolyTime.fst (encPair encQ encNat) encProdV)
    exact ComputableInPolyTime.decide_eq' hu1b hx
  have hSink := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.snd _ _).comp hv) (hn.comp hq)
  have hMatchT : ComputableInPolyTime
      (fun q : ((((EncMuller × List (ℕ × ℕ × ℕ)) × List ProdV) × List ℕ) × List ℕ) × ProdV =>
        let V := q.1.1.1.2.filter fun v => decide (v.1 ∈ q.1.1.2) && decide (v.2 ∈ q.1.2)
        let K := V.filter fun u => inSameSCC q.1.1.1.1.1.base q.1.1.1.1.2 V q.2 u
        q.1.1.1.1.1.family.any fun T =>
          (T.all fun x => K.any fun u => decide (u.2 = x)) &&
            (K.all fun u => decide (u.2 ∈ T)))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (hFam.comp hq) ?_
    let encQT := encPair encQ encN
    have hqt1 : ComputableInPolyTime (fun z : _ => z.1) encQT encQ := .fst _ _
    have hT : ComputableInPolyTime (fun z : _ => z.2) encQT encN := .snd _ _
    have hKz := hK.comp hqt1
    have hc1 : ComputableInPolyTime
        (fun z : _ => z.2.all fun x =>
          (let V := z.1.1.1.1.2.filter fun v => decide (v.1 ∈ z.1.1.1.2) && decide (v.2 ∈ z.1.1.2)
           V.filter fun u => inSameSCC z.1.1.1.1.1.1.base z.1.1.1.1.1.2 V z.1.2 u).any fun u =>
            decide (u.2 = x))
        encQT encBool := by
      refine ComputableInPolyTime.allWithInput hT ?_
      refine ComputableInPolyTime.anyWithInput (hKz.comp (.fst _ _)) ?_
      have hu2 : ComputableInPolyTime (fun z : _ => z.2.2)
          (encPair (encPair encQT encNat) encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      have hu2b := ComputableInPolyTime.unary_to_binary.comp hu2
      have hx := (ComputableInPolyTime.snd encQT encNat).comp
        (ComputableInPolyTime.fst (encPair encQT encNat) encProdV)
      exact ComputableInPolyTime.decide_eq' hu2b hx
    have hc2 : ComputableInPolyTime
        (fun z : _ =>
          (let V := z.1.1.1.1.2.filter fun v => decide (v.1 ∈ z.1.1.1.2) && decide (v.2 ∈ z.1.1.2)
           V.filter fun u => inSameSCC z.1.1.1.1.1.1.base z.1.1.1.1.1.2 V z.1.2 u).all fun u =>
            decide (u.2 ∈ z.2))
        encQT encBool := by
      refine ComputableInPolyTime.allWithInput hKz ?_
      have hu2 : ComputableInPolyTime (fun z : _ => z.2.2) (encPair encQT encProdV) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.snd _ _)
      exact ComputableInPolyTime.decide_mem (hT.comp (.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp hu2)
    exact ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
  exact ComputableInPolyTime.bool_and.comp
    (hcyc.prod (ComputableInPolyTime.bool_and.comp
      (hCovS.prod (ComputableInPolyTime.bool_or' hSink
        (ComputableInPolyTime.bool_not.comp hMatchT)))))

/-- Deterministic polynomial-time verifier for Muller DBP: checks well-formedness, determinism of
`D`, and absence of any counterexample SCC in `A × D_tot` over the polynomial candidate family of
restrictions `(S, W)`. -/
private def mullerDBPCheck (p : EncMuller × List (ℕ × ℕ × ℕ)) : Bool :=
  let A := p.1
  let D := p.2
  let R := prodReachable A.base D
  let n := A.base.numStates
  A.wellFormedBool && isDetTrans D &&
    !(A.family.any fun S =>
      mullerBadForSW A D R S [n] ||
      mullerBadForSW A D R S (List.range n) ||
      A.family.any fun T =>
        T.any fun q₀ =>
          mullerBadForSW A D R S (T.filter fun q => decide (q ≠ q₀)))

private theorem computableInPolyTime_mullerDBPCheck :
    ComputableInPolyTime mullerDBPCheck
      (encWithEntries encMuller (encPair encNat (encPair encNat encNat))) encBool := by
  unfold mullerDBPCheck
  let encTr := encPair encNat (encPair encNat encNat)
  let encL := encList encProdV
  let encN := encList encNat
  let encIn := encWithEntries encMuller encTr
  have hA : ComputableInPolyTime (fun p : _ => p.1) encIn encMuller := .fst _ _
  have hD : ComputableInPolyTime (fun p : _ => p.2) encIn (encList encTr) := .snd _ _
  have hBase := computableInPolyTime_encMullerBase.comp hA
  have hFam := computableInPolyTime_encMullerFamily.comp hA
  have hn := computableInPolyTime_encNFANumStates.comp hBase
  have hR : ComputableInPolyTime (fun p : _ => prodReachable p.1.base p.2) encIn encL :=
    computableInPolyTime_prodReachable.comp (hBase.prod hD)
  have hwf := computableInPolyTime_encMullerWellFormedBool.comp hA
  have hdet := computableInPolyTime_isDetTrans.comp hD
  have hSingN : ComputableInPolyTime (fun p : EncMuller × List (ℕ × ℕ × ℕ) => [p.1.base.numStates])
      encIn encN := by
    have heq : (fun p : EncMuller × List (ℕ × ℕ × ℕ) => [p.1.base.numStates]) =
        (fun p => ([0]).map fun _ => p.1.base.numStates) := by funext _; rfl
    rw [heq]
    exact ComputableInPolyTime.mapConst [0] fun _ _ => ComputableInPolyTime.unary_to_binary.comp hn
  have hRangeN : ComputableInPolyTime
      (fun p : EncMuller × List (ℕ × ℕ × ℕ) => List.range p.1.base.numStates) encIn encN := by
    have heq : (fun p : EncMuller × List (ℕ × ℕ × ℕ) => List.range p.1.base.numStates) =
        (fun p => (List.range p.1.base.numStates).map fun x => x) := by funext _; simp
    rw [heq]
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.unary_to_binary.comp (.snd encIn encUnary))
  have hany : ComputableInPolyTime
      (fun p : EncMuller × List (ℕ × ℕ × ℕ) =>
        p.1.family.any fun S =>
          mullerBadForSW p.1 p.2 (prodReachable p.1.base p.2) S [p.1.base.numStates] ||
          mullerBadForSW p.1 p.2 (prodReachable p.1.base p.2) S (List.range p.1.base.numStates) ||
          p.1.family.any fun T =>
            T.any fun q₀ =>
              mullerBadForSW p.1 p.2 (prodReachable p.1.base p.2) S
                (T.filter fun q => decide (q ≠ q₀)))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hFam ?_
    let encIS := encPair encIn encN
    have hp : ComputableInPolyTime (fun z : _ => z.1) encIS encIn := .fst _ _
    have hS : ComputableInPolyTime (fun z : _ => z.2) encIS encN := .snd _ _
    have hBaseZ := ((hA.comp hp).prod (hD.comp hp)).prod (hR.comp hp)
    have hb1 := computableInPolyTime_mullerBadForSW.comp ((hBaseZ.prod hS).prod (hSingN.comp hp))
    have hb2 := computableInPolyTime_mullerBadForSW.comp ((hBaseZ.prod hS).prod (hRangeN.comp hp))
    have hb3 : ComputableInPolyTime
        (fun z : (EncMuller × List (ℕ × ℕ × ℕ)) × List ℕ =>
          z.1.1.family.any fun T =>
            T.any fun q₀ =>
              mullerBadForSW z.1.1 z.1.2 (prodReachable z.1.1.base z.1.2) z.2
                (T.filter fun q => decide (q ≠ q₀)))
        encIS encBool := by
      refine ComputableInPolyTime.anyWithInput (hFam.comp hp) ?_
      let encIST := encPair encIS encN
      have hz : ComputableInPolyTime (fun y : _ => y.1) encIST encIS := .fst _ _
      have hT : ComputableInPolyTime (fun y : _ => y.2) encIST encN := .snd _ _
      refine ComputableInPolyTime.anyWithInput hT ?_
      let encISTQ := encPair encIST encNat
      have hy : ComputableInPolyTime (fun x : _ => x.1) encISTQ encIST := .fst _ _
      have hq0 : ComputableInPolyTime (fun x : _ => x.2) encISTQ encNat := .snd _ _
      have hW' : ComputableInPolyTime
          (fun x : (((EncMuller × List (ℕ × ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ =>
            x.1.2.filter fun q => decide (q ≠ x.2))
          encISTQ encN := by
        refine ComputableInPolyTime.filterWithInput (hT.comp hy) ?_
        exact ComputableInPolyTime.decide_ne (.snd _ _) (hq0.comp (.fst _ _))
      exact computableInPolyTime_mullerBadForSW.comp
        (((hBaseZ.comp (hz.comp hy)).prod (hS.comp (hz.comp hy))).prod hW')
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hb1 hb2) hb3
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hwf.prod hdet)).prod
      (ComputableInPolyTime.bool_not.comp hany))

/-- Soundness of `mullerBadForSW`: if `mullerBadForSW A D (prodReachable A.base D) S W = true` for
some `S ∈ A.family`, then `L(A) \ L(D') ≠ ∅`. -/
private theorem mullerBadForSW_sound {A : EncMuller} (hwf : A.WellFormed)
    {D : List (ℕ × ℕ × ℕ)} (hdet : isDetTrans D = true)
    {S W : List ℕ} (hS : S ∈ A.family)
    (hbad : mullerBadForSW A D (prodReachable A.base D) S W = true) :
    let A' := A.base.toFinAutomaton hwf.base_wf
    let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
      PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
    ∃ w, w ∈ A'.toPointedNA.omegaLanguage (mullerCond A.toMullerFamily) ∧
      w ∉ D'.omegaLanguage (mullerCond A.toMullerFamily) := by
  dsimp only
  unfold mullerBadForSW at hbad
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false] at hbad
  set V := (prodReachable A.base D).filter fun v => decide (v.1 ∈ S) && decide (v.2 ∈ W)
  obtain ⟨v₀, hv₀V, hv₀cyc, hcovS, hbad2⟩ := hbad
  set K := V.filter fun u => inSameSCC A.base D V v₀ u
  have hv₀R : v₀ ∈ prodReachable A.base D := (List.mem_filter.1 hv₀V).1
  obtain ⟨w, ρA, hρA, hevK, hfreqK, htrackD⟩ :=
    exists_lasso_of_scc hwf.base_wf hdet hv₀R hv₀cyc
  have hK_S : ∀ u ∈ K, u.1 ∈ S := fun u hu => by
    have huV : u ∈ V := (List.mem_filter.1 hu).1
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.1 huV).2).1
  have hinfA : ρA.infOcc = {q : Fin A.base.numStates | q.val ∈ S} := by
    ext q
    change (∃ᶠ i in atTop, ρA i = q) ↔ q.val ∈ S
    constructor
    · intro hq
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevK
      obtain ⟨i, hiN, hiq⟩ := Filter.frequently_atTop.1 hq N
      have h1 := hK_S _ (hN i hiN)
      simpa [hiq] using h1
    · intro hqS
      obtain ⟨u, huK, hu1⟩ := hcovS q.val hqS
      exact ((hfreqK u).2 huK).mono fun i hi => Fin.ext (by
        have := congrArg Prod.fst hi
        dsimp only at this
        omega)
  refine ⟨w, PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, hρA, mullerCond_iff.2 ⟨S, hS, hinfA⟩⟩, ?_⟩
  intro hwD
  obtain ⟨ρD, hρD, hAccD⟩ := PointedNA.mem_omegaLanguage_iff.1 hwD
  have hval : ∀ i, (ρD i).val =
      Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i := htrackD ρD hρD
  rcases hbad2 with hsink | hnoT
  · have hv₀K : v₀ ∈ K := List.mem_filter.2 ⟨hv₀V, inSameSCC_eq_true_iff.2 ⟨hv₀cyc, hv₀cyc⟩⟩
    obtain ⟨i, _, hi⟩ := Filter.frequently_atTop.1 ((hfreqK v₀).2 hv₀K) 0
    have h2 := congrArg Prod.snd hi
    dsimp only at h2
    rw [← hval i, hsink] at h2
    exact Nat.ne_of_lt (ρD i).isLt h2
  · obtain ⟨T, hT, hinfD⟩ := mullerCond_iff.1 hAccD
    have hT_sub : ∀ q ∈ T, ∃ u ∈ K, u.2 = q := by
      intro q hqT
      have hqlt : q < A.base.numStates := hwf.family_lt T hT q hqT
      have hfreq : ∃ᶠ i in atTop, ρD i = ⟨q, hqlt⟩ := by
        have : (⟨q, hqlt⟩ : Fin A.base.numStates) ∈ ρD.infOcc := by rw [hinfD]; exact hqT
        exact this
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevK
      obtain ⟨i, hiN, hiq⟩ := Filter.frequently_atTop.1 hfreq N
      refine ⟨((ρA i).val, _), hN i hiN, ?_⟩
      dsimp only
      rw [← hval i, hiq]
    have hK_sub : ∀ u ∈ K, u.2 ∈ T := by
      intro u huK
      have hfreq := (hfreqK u).2 huK
      obtain ⟨i₀, _, hi₀⟩ := Filter.frequently_atTop.1 hfreq 0
      have hu2lt : u.2 < A.base.numStates := by
        have h2 := congrArg Prod.snd hi₀
        dsimp only at h2
        rw [← hval i₀] at h2
        rw [← h2]; exact (ρD i₀).isLt
      have hmem : (⟨u.2, hu2lt⟩ : Fin A.base.numStates) ∈ ρD.infOcc :=
        hfreq.mono fun i hi => Fin.ext (by
          have h2 := congrArg Prod.snd hi
          dsimp only at h2
          rw [← hval i] at h2; exact h2)
      rw [hinfD] at hmem
      exact hmem
    exact hnoT T hT ⟨hT_sub, hK_sub⟩

private theorem mullerDBPCheck_eq_true_iff (A : EncMuller) (D : List (ℕ × ℕ × ℕ))
    (hsub : ∀ t ∈ D, t ∈ A.base.trans) :
    mullerDBPCheck (A, D) = true ↔
      ∃ hwf : A.WellFormed,
        let A' := A.base.toFinAutomaton hwf.base_wf
        let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
          PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
        D'.IsDeterministic ∧
          D'.omegaLanguage (mullerCond A.toMullerFamily) =
            A'.toPointedNA.omegaLanguage (mullerCond A.toMullerFamily) := by
  classical
  unfold mullerDBPCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', A.wellFormedBool_eq_true_iff, List.any_eq_false,
    Bool.or_eq_true, not_or]
  constructor
  · rintro ⟨⟨hwf, hdet⟩, hno⟩
    refine ⟨hwf, ?_, ?_⟩
    · refine PointedNA.isDeterministic_iff.2 fun p a q₁ h1 q₂ h2 => Fin.ext ?_
      exact (isDetTrans_eq_true_iff D).1 hdet p.val a.val q₁.val q₂.val h1 h2
    · let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ D}
      ext w
      change w ∈ D'.omegaLanguage (mullerCond A.toMullerFamily) ↔
        w ∈ A'.toPointedNA.omegaLanguage (mullerCond A.toMullerFamily)
      constructor
      · intro hw
        obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [PointedNA.isRunInf_iff] at hρ
        exact PointedNA.mem_omegaLanguage_iff.2 ⟨ρ, PointedNA.isRunInf_iff.2
          ⟨hρ.1, fun i => (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hsub _ (hρ.2 i))⟩, hAcc⟩
      · intro hw
        by_contra hnotD
        obtain ⟨ρA, hρA, hAccA⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        obtain ⟨S, hS, hinfA⟩ := mullerCond_iff.1 hAccA
        obtain ⟨K, ⟨v₀, hv₀K⟩, hK_all, hK_reach, hK_ev, hK_iff, hK_scc, hK_runD⟩ :=
          exists_infOcc_scc_of_run hwf.base_wf hdet hsub w ρA hρA
        let rD : ℕ → ℕ := Nat.rec A.base.start fun i q => dTotStep A.base D q (w i).val
        have hK_fst_mem : ∀ u ∈ K, u.1 ∈ S := fun u hu => by
          have hfreq := (hK_iff u).1 hu
          have hult : u.1 < A.base.numStates := (mem_allProdV_iff.1 (hK_all u hu)).1
          have hmem : (⟨u.1, hult⟩ : Fin A.base.numStates) ∈ ρA.infOcc :=
            hfreq.mono fun i hi => Fin.ext (congrArg Prod.fst hi)
          rw [hinfA] at hmem; exact hmem
        have hS_cov : ∀ q ∈ S, ∃ u ∈ K, u.1 = q := fun q hqS => by
          have hqlt : q < A.base.numStates := hwf.family_lt S hS q hqS
          have hfreq : ∃ᶠ i in atTop, ρA i = ⟨q, hqlt⟩ := by
            have : (⟨q, hqlt⟩ : Fin A.base.numStates) ∈ ρA.infOcc := by rw [hinfA]; exact hqS
            exact this
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK_ev
          obtain ⟨i, hiN, hiq⟩ := Filter.frequently_atTop.1 hfreq N
          exact ⟨_, hN i hiN, congrArg Fin.val hiq⟩
        -- Helper: whenever `W` contains `π₂(K)` and `v₀ ∈ K` certifies badness for `C ⊇ K`,
        -- `mullerBadForSW A D R S W = true`.
        have hbad_of_W : ∀ (W : List ℕ), (∀ u ∈ K, u.2 ∈ W) →
            (v₀.2 = A.base.numStates ∨
              ∀ T ∈ A.family,
                let V := (prodReachable A.base D).filter fun v =>
                  decide (v.1 ∈ S) && decide (v.2 ∈ W)
                let C := V.filter fun u => inSameSCC A.base D V v₀ u
                ¬ ((∀ q ∈ T, ∃ u ∈ C, u.2 = q) ∧ (∀ u ∈ C, u.2 ∈ T))) →
            mullerBadForSW A D (prodReachable A.base D) S W = true := by
          intro W hKW hbadC
          let V := (prodReachable A.base D).filter fun v => decide (v.1 ∈ S) && decide (v.2 ∈ W)
          have hKV : ∀ u ∈ K, u ∈ V := fun u hu =>
            List.mem_filter.2 ⟨hK_reach u hu, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hK_fst_mem u hu, hKW u hu⟩⟩
          have hv₀V : v₀ ∈ V := hKV v₀ hv₀K
          have hv₀cyc : v₀ ∈ reachIn A.base D V v₀ := hK_scc v₀ hv₀K v₀ hv₀K V hKV
          let C := V.filter fun u => inSameSCC A.base D V v₀ u
          have hKC : ∀ u ∈ K, u ∈ C := fun u hu =>
            List.mem_filter.2 ⟨hKV u hu,
              inSameSCC_eq_true_iff.2 ⟨hK_scc u hu v₀ hv₀K V hKV, hK_scc v₀ hv₀K u hu V hKV⟩⟩
          unfold mullerBadForSW
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false]
          refine ⟨v₀, hv₀V, hv₀cyc,
            fun q hqS => let ⟨u, huK, hu1⟩ := hS_cov q hqS; ⟨u, hKC u huK, hu1⟩, ?_⟩
          rcases hbadC with hsink | hnoT
          · exact Or.inl hsink
          · exact Or.inr hnoT
        obtain ⟨⟨hno1, hno2⟩, hno3⟩ := hno S hS
        by_cases hsink : ∃ u ∈ K, u.2 = A.base.numStates
        · obtain ⟨u, huK, hu2⟩ := hsink
          obtain ⟨i₀, _, hi₀⟩ := Filter.frequently_atTop.1 ((hK_iff u).1 huK) 0
          have hrD0 : (Nat.rec A.base.start (fun j q => dTotStep A.base D q (w j).val) i₀ : ℕ) =
              A.base.numStates := by
            have := congrArg Prod.snd hi₀; dsimp only at this; rw [this, hu2]
          have hstay := muller_rD_eq_sink_of_ge hwf.base_wf hsub w hrD0
          have hall_sink : ∀ x ∈ K, x.2 = A.base.numStates := fun x hx => by
            obtain ⟨i, hi_ge, hi⟩ := Filter.frequently_atTop.1 ((hK_iff x).1 hx) i₀
            have := congrArg Prod.snd hi; dsimp only at this
            rw [← this]; exact hstay i hi_ge
          have htrue := hbad_of_W [A.base.numStates]
            (fun x hx => List.mem_singleton.2 (hall_sink x hx))
            (Or.inl (hall_sink v₀ hv₀K))
          exact hno1 htrue
        · push Not at hsink
          have hK_lt : ∀ u ∈ K, u.2 < A.base.numStates := fun u hu => by
            have hlt1 := (mem_allProdV_iff.1 (hK_all u hu)).2
            have hne := hsink u hu
            omega
          obtain ⟨ρD, hρD, hρDval⟩ := hK_runD hK_lt
          have hnotAccD : ¬ mullerCond A.toMullerFamily ρD := fun hAccD =>
            hnotD (PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, hρD, hAccD⟩)
          -- `π₂(K) ≠ T.toFinset` for every `T ∈ A.family`!
          classical
          let pi2K : Finset ℕ := K.image Prod.snd
          have hpi2K_ne : ∀ T ∈ A.family, pi2K ≠ T.toFinset := by
            intro T hT hEq
            apply hnotAccD
            refine mullerCond_iff.2 ⟨T, hT, ?_⟩
            ext q
            change (∃ᶠ i in atTop, ρD i = q) ↔ q.val ∈ T
            have hq_iff : (∃ᶠ i in atTop, ρD i = q) ↔ q.val ∈ pi2K := by
              constructor
              · intro hfreq
                obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hK_ev
                obtain ⟨i, hiN, hiq⟩ := Filter.frequently_atTop.1 hfreq N
                exact Finset.mem_image.2 ⟨_, hN i hiN, by rw [← hρDval i, hiq]⟩
              · intro hmem
                obtain ⟨u, huK, huq⟩ := Finset.mem_image.1 hmem
                exact ((hK_iff u).1 huK).mono fun i hi => Fin.ext (by
                  have := congrArg Prod.snd hi; dsimp only at this
                  rw [hρDval i, ← huq]; exact this)
            rw [hq_iff, hEq, List.mem_toFinset]
          let supers : Finset (List ℕ) :=
            A.family.toFinset.filter fun T => pi2K ⊆ T.toFinset
          by_cases hsup : supers.Nonempty
          · obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ :=
              Finset.exists_min_image supers (fun T => T.toFinset.card) hsup
            have hTstar_fam : Tstar ∈ A.family :=
              List.mem_toFinset.1 (Finset.mem_filter.1 hTstar_mem).1
            have hpi2_sub : pi2K ⊆ Tstar.toFinset := (Finset.mem_filter.1 hTstar_mem).2
            have hssub : pi2K ⊂ Tstar.toFinset :=
              Finset.ssubset_iff_subset_ne.2 ⟨hpi2_sub, hpi2K_ne Tstar hTstar_fam⟩
            obtain ⟨q₀, hq₀T_fin, hq₀_not⟩ := Finset.exists_of_ssubset hssub
            have hq₀T : q₀ ∈ Tstar := List.mem_toFinset.1 hq₀T_fin
            let W := Tstar.filter fun q => decide (q ≠ q₀)
            have hKW : ∀ u ∈ K, u.2 ∈ W := fun u hu =>
              List.mem_filter.2 ⟨List.mem_toFinset.1 (hpi2_sub (Finset.mem_image_of_mem _ hu)),
                decide_eq_true fun hEq => hq₀_not (hEq ▸ Finset.mem_image_of_mem _ hu)⟩
            have htrue := hbad_of_W W hKW (Or.inr fun T' hT' ⟨hT'cov, hCsub⟩ => by
              let V := (prodReachable A.base D).filter fun v =>
                decide (v.1 ∈ S) && decide (v.2 ∈ W)
              let C := V.filter fun u => inSameSCC A.base D V v₀ u
              have hKV : ∀ u ∈ K, u ∈ V := fun u hu =>
                List.mem_filter.2 ⟨hK_reach u hu, by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hK_fst_mem u hu, hKW u hu⟩⟩
              have hKC : ∀ u ∈ K, u ∈ C := fun u hu =>
                List.mem_filter.2 ⟨hKV u hu,
                  inSameSCC_eq_true_iff.2 ⟨hK_scc u hu v₀ hv₀K V hKV, hK_scc v₀ hv₀K u hu V hKV⟩⟩
              have hpi2_T' : pi2K ⊆ T'.toFinset := fun x hx => by
                obtain ⟨u, huK, rfl⟩ := Finset.mem_image.1 hx
                exact List.mem_toFinset.2 (hCsub u (hKC u huK))
              have hT'_sup : T' ∈ supers :=
                Finset.mem_filter.2 ⟨List.mem_toFinset.2 hT', hpi2_T'⟩
              have hT'_sub_W : T'.toFinset ⊆ Tstar.toFinset.erase q₀ := fun x hx => by
                obtain ⟨u, huC, rfl⟩ := hT'cov x (List.mem_toFinset.1 hx)
                have huV : u ∈ V := (List.mem_filter.1 huC).1
                have huW : u.2 ∈ W :=
                  of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.1 huV).2).2
                obtain ⟨huT, hune⟩ := List.mem_filter.1 huW
                exact Finset.mem_erase.2 ⟨of_decide_eq_true hune, List.mem_toFinset.2 huT⟩
              have hcard_lt : T'.toFinset.card < Tstar.toFinset.card :=
                lt_of_le_of_lt (Finset.card_le_card hT'_sub_W)
                  (Finset.card_erase_lt_of_mem hq₀T_fin)
              have hcard_ge := hTstar_min T' hT'_sup
              omega)
            exact hno3 (List.any_eq_true.2
              ⟨Tstar, hTstar_fam, List.any_eq_true.2 ⟨q₀, hq₀T, htrue⟩⟩)
          · have hno_sup : ∀ T ∈ A.family, ¬ (pi2K ⊆ T.toFinset) := fun T hT hsubT =>
              hsup ⟨T, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hT, hsubT⟩⟩
            have htrue := hbad_of_W (List.range A.base.numStates)
              (fun u hu => List.mem_range.2 (hK_lt u hu))
              (Or.inr fun T' hT' ⟨_, hCsub⟩ => by
                let V := (prodReachable A.base D).filter fun v =>
                  decide (v.1 ∈ S) && decide (v.2 ∈ List.range A.base.numStates)
                let C := V.filter fun u => inSameSCC A.base D V v₀ u
                have hKV : ∀ u ∈ K, u ∈ V := fun u hu =>
                  List.mem_filter.2 ⟨hK_reach u hu, by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
                    exact ⟨hK_fst_mem u hu, hK_lt u hu⟩⟩
                have hKC : ∀ u ∈ K, u ∈ C := fun u hu =>
                  List.mem_filter.2 ⟨hKV u hu,
                    inSameSCC_eq_true_iff.2 ⟨hK_scc u hu v₀ hv₀K V hKV, hK_scc v₀ hv₀K u hu V hKV⟩⟩
                refine hno_sup T' hT' fun x hx => ?_
                obtain ⟨u, huK, rfl⟩ := Finset.mem_image.1 hx
                exact List.mem_toFinset.2 (hCsub u (hKC u huK)))
            exact hno2 htrue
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
    have hno_W : ∀ S ∈ A.family, ∀ W : List ℕ,
        mullerBadForSW A D (prodReachable A.base D) S W ≠ true := by
      intro S hS W h
      obtain ⟨w, hwA, hwNotD⟩ := mullerBadForSW_sound hwf hdet hS h
      rw [← hlang] at hwA
      exact absurd hwA hwNotD
    refine ⟨⟨hwf, hdet⟩, fun S hS =>
      ⟨⟨hno_W S hS _, hno_W S hS _⟩, ?_⟩⟩
    simp only [List.any_eq_true, not_exists, not_and]
    exact fun T _ q₀ _ h => hno_W S hS _ h

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Muller, upper bound)**:
checking whether a nondeterministic Muller automaton is DBP is in `NP`. -/
theorem mullerDBP_mem_NP : MullerDBPProblem ∈ NP encMuller := by
  let encTr := encPair encNat (encPair encNat encNat)
  let P : EncMuller → Finset (ℕ × ℕ × ℕ) → Prop := fun A S =>
    ∃ hwf : A.WellFormed,
      let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      D'.IsDeterministic ∧
        D'.omegaLanguage (mullerCond A.toMullerFamily) =
          A'.toPointedNA.omegaLanguage (mullerCond A.toMullerFamily)
  have hset : MullerDBPProblem =
      {A | ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.base.trans) ∧ P A S} := by
    ext A
    simp only [mem_mullerDBPProblem_iff, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨hwf, hDBP⟩
      obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
      have hpr' := PointedNA.isPruning_iff.1 hpr
      classical
      let S : Finset (ℕ × ℕ × ℕ) :=
        A.base.trans.toFinset.filter fun t =>
          ∃ (hp : t.1 < A.base.numStates) (ha : t.2.1 < A.base.numAlpha)
            (hq : t.2.2 < A.base.numStates),
            (⟨t.2.2, hq⟩ : Fin A.base.numStates) ∈ D.step ⟨t.1, hp⟩ ⟨t.2.1, ha⟩
      refine ⟨S, fun t ht => List.mem_toFinset.1 (Finset.mem_filter.1 ht).1, hwf, ?_⟩
      have hDeq : PointedNA.mk (A.base.toFinAutomaton hwf.base_wf).start
          (fun p a => {q | (p.val, a.val, q.val) ∈ S}) = D := by
        cases D with | mk st step =>
        have hst : (A.base.toFinAutomaton hwf.base_wf).start = st := hpr'.1.symm
        subst hst
        congr 1; funext p a; ext q
        simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨_, _, _, _, hq⟩; exact hq
        · intro hq
          exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hpr'.2 p a hq),
            p.isLt, a.isLt, q.isLt, hq⟩
      rw [hDeq]; exact ⟨hdet, hlang⟩
    · rintro ⟨S, hS, hwf, hdet, hlang⟩
      let A' := A.base.toFinAutomaton hwf.base_wf
      let D' : PointedNA (Fin A.base.numStates) (Fin A.base.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      exact ⟨hwf, PointedNA.isDBPOmega_iff.2 ⟨D',
        PointedNA.isPruning_iff.2 ⟨rfl, fun p a q hq =>
          (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hS _ hq)⟩, hdet, hlang⟩⟩
  rw [hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (encγ := encTr)
    (computableInPolyTime_encNFATrans.comp computableInPolyTime_encMullerBase)
    computableInPolyTime_mullerDBPCheck fun A l _ hsub => ?_
  rw [mullerDBPCheck_eq_true_iff A l hsub]
  simp [P]

/-! ### Part 2: NP-Hardness of Muller DBP from `DirHamCycle` via `cloudNCA` -/

/-- If two $\omega$-acceptance conditions agree on every infinite run of `A`, then `A` is DBP
under the first condition iff it is DBP under the second. -/
private theorem isDBPOmega_iff_of_run_iff {Q α : Type*} {A : PointedNA Q α}
    {Acc₁ Acc₂ : OmegaCond Q}
    (hiff : ∀ w ρ, A.IsRunInf w ρ → (Acc₁ ρ ↔ Acc₂ ρ)) :
    A.IsDBPOmega Acc₁ ↔ A.IsDBPOmega Acc₂ := by
  have hlang : ∀ D : PointedNA Q α, D.IsPruning A →
    D.omegaLanguage Acc₁ = D.omegaLanguage Acc₂ := by
    intro D hpr
    have hpr' := PointedNA.isPruning_iff.1 hpr
    ext w
    change w ∈ D.omegaLanguage Acc₁ ↔ w ∈ D.omegaLanguage Acc₂
    rw [PointedNA.mem_omegaLanguage_iff, PointedNA.mem_omegaLanguage_iff]
    refine exists_congr fun ρ => and_congr_right fun hρ => ?_
    rw [PointedNA.isRunInf_iff] at hρ
    exact hiff w ρ (PointedNA.isRunInf_iff.2 ⟨hρ.1.trans hpr'.1, fun i => hpr'.2 _ _ (hρ.2 i)⟩)
  have hprA : A.IsPruning A := PointedNA.isPruning_iff.2 ⟨rfl, fun _ _ _ h => h⟩
  rw [PointedNA.isDBPOmega_iff, PointedNA.isDBPOmega_iff]
  constructor <;> rintro ⟨D, hpr, hdet, hEq⟩ <;> refine ⟨D, hpr, hdet, ?_⟩
  · rw [← hlang D hpr, ← hlang A hprA, hEq]
  · rw [hlang D hpr, hlang A hprA, hEq]

/-- Canonical 1-state deterministic (hence DBP) Muller automaton. -/
private def trivDBPMuller : EncMuller where
  base := { numStates := 1, numAlpha := 2, start := 0, accept := [0], trans := [] }
  family := []

private theorem trivDBPMuller_mem_mullerDBPProblem : trivDBPMuller ∈ MullerDBPProblem := by
  have hwfB : trivDBPMuller.base.WellFormed :=
    ⟨by decide, by decide, by decide, (fun _ h => by cases h),
      fun q hq => by simp only [trivDBPMuller, List.mem_singleton] at hq; subst hq; decide⟩
  have hwf : trivDBPMuller.WellFormed := ⟨hwfB, fun _ h => by cases h⟩
  refine ⟨hwf, PointedNA.IsDeterministic.isDBPOmega ?_ _⟩
  rw [PointedNA.isDeterministic_iff]
  intro p a q₁ h1
  rw [EncNFA.mem_toFinAutomaton_step] at h1
  cases h1

/-- Canonical 2-state non-DBP Muller automaton recognizing `(0 + 1)^* 1^ω`. -/
private def nonDBPMuller : EncMuller where
  base :=
    { numStates := 2
      numAlpha := 2
      start := 0
      accept := [1]
      trans := [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)] }
  family := [[1]]

private theorem nonDBPMuller_not_mem_mullerDBPProblem : nonDBPMuller ∉ MullerDBPProblem := by
  rintro ⟨hwf, hDBP⟩
  obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
  have hpr' := PointedNA.isPruning_iff.1 hpr
  have hdet' := PointedNA.isDeterministic_iff.1 hdet
  let s0 : Fin nonDBPMuller.base.numStates := ⟨0, by decide⟩
  let s1 : Fin nonDBPMuller.base.numStates := ⟨1, by decide⟩
  let a0 : Fin nonDBPMuller.base.numAlpha := ⟨0, by decide⟩
  let a1 : Fin nonDBPMuller.base.numAlpha := ⟨1, by decide⟩
  have hstart : D.start = s0 :=
    hpr'.1.trans (EncNFA.toFinAutomaton_start nonDBPMuller.base hwf.base_wf)
  have hstep_A : ∀ p a q, q ∈ (nonDBPMuller.base.toFinAutomaton hwf.base_wf).step p a ↔
      (p.val, a.val, q.val) ∈ [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)] := fun p a q =>
    EncNFA.mem_toFinAutomaton_step _ _ p q a
  by_cases h01 : s1 ∈ D.step s0 a1
  · -- `D` must step `0 --1--> 1`, so on `1 0 1^ω` it gets stuck at `(1, 0)`!
    let w : ωSequence (Fin nonDBPMuller.base.numAlpha) :=
      ⟨fun i => if i = 1 then a0 else a1⟩
    let ρA : ωSequence (Fin nonDBPMuller.base.numStates) :=
      ⟨fun i => if i ≤ 2 then s0 else s1⟩
    have hwA : w ∈ (nonDBPMuller.base.toFinAutomaton hwf.base_wf).toPointedNA.omegaLanguage
        (mullerCond nonDBPMuller.toMullerFamily) := by
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩,
        mullerCond_iff.2 ⟨[1], List.mem_singleton_self _, ?_⟩⟩
      · exact (EncNFA.toFinAutomaton_start nonDBPMuller.base hwf.base_wf).symm
      · rw [hstep_A]
        rcases i with _ | _ | _ | i <;> simp [ρA, w, s0, s1, a0, a1]
      · ext q
        change (∃ᶠ i in atTop, ρA i = q) ↔ q.val ∈ ([1] : List ℕ)
        simp only [List.mem_singleton]
        constructor
        · intro hf
          obtain ⟨i, hi3, hiq⟩ := Filter.frequently_atTop.1 hf 3
          have h1 : ρA i = s1 := by simp [ρA, show ¬(i ≤ 2) by omega]
          rw [h1] at hiq; exact (congrArg Fin.val hiq).symm
        · intro hq1
          exact Filter.frequently_atTop.2 fun a =>
            ⟨max a 3, le_max_left _ _, Fin.ext (by
              have : ¬(max a 3 ≤ 2) := by omega
              simp [ρA, this, s1, hq1])⟩
    rw [← hlang] at hwA
    obtain ⟨ρD, hρD, _⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
    rw [PointedNA.isRunInf_iff] at hρD
    have h0 : ρD 0 = s0 := hρD.1.trans hstart
    have h1 : ρD 1 = s1 := by
      have hs : ρD 1 ∈ D.step s0 a1 := by simpa [h0, w] using hρD.2 0
      exact hdet' s0 a1 hs h01
    have h2 : ρD 2 ∈ (nonDBPMuller.base.toFinAutomaton hwf.base_wf).step s1 a0 := by
      have hs : ρD 2 ∈ D.step s1 a0 := by simpa [h1, w] using hρD.2 1
      exact hpr'.2 s1 a0 hs
    rw [hstep_A] at h2
    simp [s1, a0] at h2
  · -- `D` cannot leave `s0` on `a1`, so on `1^ω` every `D`-run stays at `s0` forever!
    let w : ωSequence (Fin nonDBPMuller.base.numAlpha) := ⟨fun _ => a1⟩
    let ρA : ωSequence (Fin nonDBPMuller.base.numStates) := ⟨fun i => if i = 0 then s0 else s1⟩
    have hwA : w ∈ (nonDBPMuller.base.toFinAutomaton hwf.base_wf).toPointedNA.omegaLanguage
        (mullerCond nonDBPMuller.toMullerFamily) := by
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩,
        mullerCond_iff.2 ⟨[1], List.mem_singleton_self _, ?_⟩⟩
      · exact (EncNFA.toFinAutomaton_start nonDBPMuller.base hwf.base_wf).symm
      · rw [hstep_A]
        cases i <;> simp [ρA, w, s0, s1, a1]
      · ext q
        change (∃ᶠ i in atTop, ρA i = q) ↔ q.val ∈ ([1] : List ℕ)
        simp only [List.mem_singleton]
        constructor
        · intro hf
          obtain ⟨i, hi1, hiq⟩ := Filter.frequently_atTop.1 hf 1
          have h1 : ρA i = s1 := by simp [ρA, show i ≠ 0 by omega]
          rw [h1] at hiq; exact (congrArg Fin.val hiq).symm
        · intro hq1
          exact Filter.frequently_atTop.2 fun a =>
            ⟨max a 1, le_max_left _ _, Fin.ext (by
              have : max a 1 ≠ 0 := by omega
              simp [ρA, this, s1, hq1])⟩
    rw [← hlang] at hwA
    obtain ⟨ρD, hρD, hAccD⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
    rw [PointedNA.isRunInf_iff] at hρD
    have hall0 : ∀ i, ρD i = s0 := by
      intro i
      induction i with
      | zero => exact hρD.1.trans hstart
      | succ i ih =>
        have hstD : ρD (i + 1) ∈ D.step s0 a1 := by simpa [ih, w] using hρD.2 i
        have hstA := (hstep_A s0 a1 (ρD (i + 1))).1 (hpr'.2 s0 a1 hstD)
        simp only [s0, a1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hstA
        rcases hstA with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h0, _, _⟩
        · simp at h1
        · exact Fin.ext h2
        · have hEq : ρD (i + 1) = s1 := Fin.ext h2
          exact absurd (hEq ▸ hstD) h01
        · simp at h0
    obtain ⟨S, hS, hinf⟩ := mullerCond_iff.1 hAccD
    simp only [nonDBPMuller, List.mem_singleton] at hS
    subst hS
    have hs1 : s1 ∈ ρD.infOcc := by rw [hinf]; exact List.mem_singleton_self 1
    obtain ⟨i, _, hi⟩ := Filter.frequently_atTop.1 hs1 0
    rw [hall0 i] at hi
    exact absurd (congrArg Fin.val hi) (by decide)

/-- Polynomial-time reduction from `DirHamCycle` to `MullerDBPProblem`: equips `cloudNCA G` with a
polynomial-size Muller family agreeing with coBüchi acceptance on every run of `cloudNCA G`. -/
def encMullerOfGraph (G : Graph) : EncMuller :=
  let vs := G.distinctVertices
  let n := vs.length
  if decide (n = 0) then nonDBPMuller
  else if decide (n = 1) then
    if decide ((vs.getD 0 0, vs.getD 0 0) ∈ G.edges) then trivDBPMuller else nonDBPMuller
  else if !isGraphStronglyConnected G then nonDBPMuller
  else ⟨cloudNCA G, (List.range n).map fun i => [3 * i, 3 * i + 1]⟩

private theorem computableInPolyTime_encMullerOfGraph :
    ComputableInPolyTime encMullerOfGraph encGraph encMuller := by
  unfold encMullerOfGraph
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have h0 := ComputableInPolyTime.decide_eq' hn (.const 0)
  have h1 := ComputableInPolyTime.decide_eq' hn (.const 1)
  have hv0 := ComputableInPolyTime.listGetDWithInput hvs (.const 0) 0
  have hloop := ComputableInPolyTime.decide_mem
    (encGraph_edges_polyTime ComputableInPolyTime.id') (hv0.prod hv0)
  have hsc := ComputableInPolyTime.bool_not.comp computableInPolyTime_isGraphStronglyConnected
  have hmainFam : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).map fun i => [3 * i, 3 * i + 1])
      encGraph (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hi : ComputableInPolyTime (fun z : Graph × ℕ => z.2)
        (encPair encGraph encUnary) encUnary := .snd _ _
    have h3 : ComputableInPolyTime (fun _ : Graph × ℕ => 3)
        (encPair encGraph encUnary) encUnary := .const 3
    have h3iu := ComputableInPolyTime.unary_mul.comp (h3.prod hi)
    have h3i := ComputableInPolyTime.unary_to_binary.comp h3iu
    have h3i1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (h3iu.prod (.const 1)))
    exact computableInPolyTime_listPair h3i h3i1
  have hmain := computableInPolyTime_encMullerMk computableInPolyTime_cloudNCA hmainFam
  exact ComputableInPolyTime.ite' h0 (.const nonDBPMuller)
    (ComputableInPolyTime.ite' h1
      (ComputableInPolyTime.ite' hloop (.const trivDBPMuller) (.const nonDBPMuller))
      (ComputableInPolyTime.ite' hsc (.const nonDBPMuller) hmain))

theorem encMullerOfGraph_mem_mullerDBPProblem_iff (G : Graph) :
    encMullerOfGraph G ∈ MullerDBPProblem ↔ G ∈ DirHamCycle := by
  rw [← cloudNCA_mem_ncaDBPProblem_iff G]
  set vs := G.distinctVertices
  set n := vs.length
  by_cases hn0 : n = 0
  · have hM : encMullerOfGraph G = nonDBPMuller := by simp [encMullerOfGraph, n, vs, hn0]
    rw [hM, cloudNCA_eq_nonDBPNCA_of_zero hn0]
    exact iff_of_false nonDBPMuller_not_mem_mullerDBPProblem nonDBPNCA_not_mem_ncaDBPProblem
  · by_cases hn1 : n = 1
    · by_cases hloop : (vs.getD 0 0, vs.getD 0 0) ∈ G.edges
      · have hloop' : (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∈ G.edges := hloop
        have hC : cloudNCA G = trivDBPNCA := by
          rw [cloudNCA_eq_of_one hn1, ite_eq_left_iff.2 (fun h => absurd hloop' h)]
        have hM : encMullerOfGraph G = trivDBPMuller := by
          unfold encMullerOfGraph
          simp only [show G.distinctVertices.length = 1 from hn1, Nat.one_ne_zero, decide_false,
            Bool.false_eq_true, ↓reduceIte, decide_true, hloop']
        rw [hM, hC]
        exact iff_of_true trivDBPMuller_mem_mullerDBPProblem trivDBPNCA_mem_ncaDBPProblem
      · have hloop' : (G.distinctVertices.getD 0 0, G.distinctVertices.getD 0 0) ∉ G.edges := hloop
        have hC : cloudNCA G = nonDBPNCA := by
          rw [cloudNCA_eq_of_one hn1, ite_eq_right_iff.2 (fun h => absurd h hloop')]
        have hM : encMullerOfGraph G = nonDBPMuller := by
          unfold encMullerOfGraph
          simp only [show G.distinctVertices.length = 1 from hn1, Nat.one_ne_zero, decide_false,
            Bool.false_eq_true, ↓reduceIte, decide_true, hloop']
        rw [hM, hC]
        exact iff_of_false nonDBPMuller_not_mem_mullerDBPProblem nonDBPNCA_not_mem_ncaDBPProblem
    · by_cases hsc : isGraphStronglyConnected G = true
      · let M : EncMuller := ⟨cloudNCA G, (List.range n).map fun i => [3 * i, 3 * i + 1]⟩
        have hM : encMullerOfGraph G = M := by simp [encMullerOfGraph, M, n, vs, hn0, hn1, hsc]
        rw [hM, mem_mullerDBPProblem_iff, mem_ncaDBPProblem_iff]
        have hwf_base : (cloudNCA G).WellFormed := cloudNCA_wellFormed G
        obtain ⟨hnumS, hacc_iff, hstep_mod⟩ := cloudNCA_accept_step_of_sc hn0 hn1 hsc
        have hwfM : M.WellFormed := by
          refine ⟨hwf_base, fun S hS q hq => ?_⟩
          simp only [M, List.mem_map, List.mem_range] at hS
          obtain ⟨i, hi, rfl⟩ := hS
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          change q < (cloudNCA G).numStates
          rw [hnumS]
          have hi' : i < G.distinctVertices.length := hi
          rcases hq with rfl | rfl <;> omega
        have hcond_iff : ∀ w ρ, (cloudNCA G).toFinAutomaton hwf_base |>.toPointedNA.IsRunInf w ρ →
            (mullerCond M.toMullerFamily ρ ↔
              coBuchiCond ((cloudNCA G).toFinAutomaton hwf_base).accept ρ) := by
          intro w ρ hρ
          rw [PointedNA.isRunInf_iff] at hρ
          simp only [mullerCond_iff, EncMuller.toMullerFamily, M, List.mem_map, List.mem_range,
            coBuchiCond_iff, EncNFA.mem_toFinAutomaton_accept, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, hinf⟩
            have hi' : i < G.distinctVertices.length := hi
            exact (eventually_mem_infOcc ρ).mono fun t ht => by
              rw [hinf] at ht
              simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
              rw [hacc_iff]
              rcases ht with h1 | h2 <;> exact ⟨by omega, by omega⟩
          · intro hev
            obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
            have hN_acc : ∀ t ≥ N, (ρ t).val < 3 * n ∧ (ρ t).val % 3 ≠ 2 := fun t ht =>
              (hacc_iff _).1 (hN t ht)
            set c := (ρ N).val / 3
            have hc_lt : c < n := by have := (hN_acc N le_rfl).1; omega
            have halt : ∀ k, (ρ (N + k)).val / 3 = c ∧
                ((ρ (N + k)).val = 3 * c ∨ (ρ (N + k)).val = 3 * c + 1) ∧
                (ρ (N + k + 1)).val ≠ (ρ (N + k)).val := by
              intro k
              induction k with
              | zero =>
                simp only [Nat.add_zero]
                have h0 := hN_acc N le_rfl
                have h1 := hN_acc (N + 1) (by omega)
                have htr := (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρ.2 N)
                have hst := hstep_mod _ _ _ htr
                refine ⟨rfl, by omega, ?_⟩
                by_cases hm : (ρ N).val % 3 = 0
                · rcases hst.1 hm with hEq1 | hEq2
                  · omega
                  · exfalso; exact h1.2 (by omega)
                · have hm1 : (ρ N).val % 3 = 1 := by omega
                  have hEq1 := hst.2 hm1
                  omega
              | succ k ih =>
                obtain ⟨_, hval, _⟩ := ih
                have heqN : N + (k + 1) = N + k + 1 := by omega
                rw [heqN]
                have h1 := hN_acc (N + k + 1) (by omega)
                have h2 := hN_acc (N + k + 1 + 1) (by omega)
                have htr0 := (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρ.2 (N + k))
                have hst0 := hstep_mod _ _ _ htr0
                have hval' : (ρ (N + k + 1)).val = 3 * c ∨ (ρ (N + k + 1)).val = 3 * c + 1 := by
                  rcases hval with h0 | h1'
                  · rcases hst0.1 (by omega) with ha | hb
                    · exact Or.inr (by omega)
                    · exfalso; exact h1.2 (by omega)
                  · exact Or.inl (by have := hst0.2 (by omega); omega)
                have htr1 := (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρ.2 (N + k + 1))
                have hst1 := hstep_mod _ _ _ htr1
                refine ⟨by rcases hval' with h0 | h1' <;> omega, hval', ?_⟩
                rcases hval' with h0 | h1'
                · rcases hst1.1 (by omega) with ha | hb
                  · omega
                  · exfalso; exact h2.2 (by omega)
                · have := hst1.2 (by omega); omega
            refine ⟨[3 * c, 3 * c + 1], ⟨c, hc_lt, rfl⟩, ?_⟩
            ext q
            change (∃ᶠ t in atTop, ρ t = q) ↔ q.val ∈ [3 * c, 3 * c + 1]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro hfreq
              obtain ⟨t, htN, htq⟩ := Filter.frequently_atTop.1 hfreq N
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htN
              rw [← htq]; exact (halt k).2.1
            · intro hq
              rw [Filter.frequently_atTop]
              intro a
              set k := max a N - N
              have hk : N + k ≥ a := by omega
              obtain ⟨_, hk_val, hk_ne⟩ := halt k
              obtain ⟨_, hk1_val, _⟩ := halt (k + 1)
              by_cases hmatch : (ρ (N + k)).val = q.val
              · exact ⟨N + k, hk, Fin.ext hmatch⟩
              · refine ⟨N + k + 1, by omega, Fin.ext ?_⟩
                have hval1 : (ρ (N + k + 1)).val = 3 * c ∨ (ρ (N + k + 1)).val = 3 * c + 1 :=
                  hk1_val
                omega
        exact ⟨fun ⟨_, hDBP⟩ => ⟨hwf_base, (isDBPOmega_iff_of_run_iff hcond_iff).1 hDBP⟩,
          fun ⟨_, hDBP⟩ => ⟨hwfM, (isDBPOmega_iff_of_run_iff hcond_iff).2 hDBP⟩⟩
      · have hscF : isGraphStronglyConnected G = false := by
          cases h : isGraphStronglyConnected G with | false => rfl | true => exact absurd h hsc
        have hM : encMullerOfGraph G = nonDBPMuller := by
          simp [encMullerOfGraph, n, vs, hn0, hn1, hscF]
        rw [hM, cloudNCA_eq_nonDBPNCA_of_not_sc hn0 hn1 hscF]
        exact iff_of_false nonDBPMuller_not_mem_mullerDBPProblem nonDBPNCA_not_mem_ncaDBPProblem

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Muller, hardness)**:
checking whether a nondeterministic Muller automaton is DBP is `NP`-hard. -/
theorem mullerDBP_npHard : NPHard encMuller MullerDBPProblem :=
  Cslib.Complexity.DirHamCycle_npHard.trans
    ⟨encMullerOfGraph, computableInPolyTime_encMullerOfGraph,
      fun G => (encMullerOfGraph_mem_mullerDBPProblem_iff G).symm⟩

/-- **Theorem (`arXiv:1811.00483`, Section 8.3, `main.tex:1936` — Muller)**:
checking whether a nondeterministic Muller automaton is DBP is `NP`-complete. -/
theorem mullerDBP_npComplete : NPComplete encMuller MullerDBPProblem :=
  ⟨mullerDBP_mem_NP, mullerDBP_npHard⟩

end Papers.arxiv_1811_00483
