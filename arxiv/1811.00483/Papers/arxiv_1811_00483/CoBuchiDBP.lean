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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_1811_00483.EncNFA

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of CoBüchi Determinisability by Pruning (Section 7.5)

This module formalizes Section 7.5 of Denis Kuperberg and Anirban Majumdar, *Computing the Width
of Non-deterministic Automata* (`arXiv:1811.00483`, `main.tex:1549–1718`):

* **Lemma `lem:NPmem`** (`ncaDBP_mem_NP`): checking whether an NCA is determinisable by pruning
  (DBP) is in `NP`, via guessing a deterministic pruning `D ⊆ A` and checking emptiness of
  `L(A) ∩ L(D)ᶜ` in polynomial time via reachability of an accepting lasso in `A × D_tot`.
* **Lemma `lem:NPh`** (`ncaDBP_npHard`, `ncaDBPBinary_npHard`): checking whether an NCA is DBP is
  `NP`-hard, via a polynomial-time reduction from `Cslib.Complexity.DirHamCycle` using the cloud
  NCA construction (`main.tex:1573–1583`), and remains `NP`-hard over a two-letter alphabet
  (`main.tex:1688`).
* **Theorem `thm:npc`** (`ncaDBP_npComplete`, `ncaDBPBinary_npComplete`): checking whether an NCA
  is DBP is `NP`-complete (even over a binary alphabet).
* **Unary alphabet PTIME** (`ncaDBPUnary_mem_P`, `main.tex:1688`): over a one-letter alphabet,
  every finite NCA is DBP, so the problem lies in `P`.

## Main definitions

* `NCADBPProblem`, `NCADBPBinaryProblem`, `NCADBPUnaryProblem`: DBP decision problems for NCAs.
* `trivDBPNCA`, `nonDBPNCA`: canonical 2-letter DBP and non-DBP NCA witnesses.
* `cloudNCA`, `cloudNCABinary`: cloud NCA reductions from directed Hamiltonian cycle.
* `isDetTrans`, `dTotStep`: deterministic transition subset checker and totalized step function.

## Main results

* `unary_finAutomaton_isDBPOmega_coBuchi`, `ncaDBPUnary_mem_P`: unary NCA DBP is in `P`.
* `ncaDBP_mem_NP`, `ncaDBPBinary_mem_NP`: **Lemma `lem:NPmem`** (`main.tex:1693`).
* `ncaDBP_npHard`, `ncaDBPBinary_npHard`: **Lemma `lem:NPh`** (`main.tex:1562`, `1688`).
* `ncaDBP_npComplete`, `ncaDBPBinary_npComplete`: **Theorem `thm:npc`** (`main.tex:1558`).
-/

public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Decision Problems and Canonical Witnesses -/

/-- **NCA DBP Problem** (`arXiv:1811.00483`, Theorem `thm:npc`, `main.tex:1558`): given an encoded
NCA `A`, decide whether `A` is well-formed and determinisable by pruning under coBüchi acceptance.
-/
def NCADBPProblem : Set EncNFA :=
  {A | ∃ hwf : A.WellFormed,
    (A.toFinAutomaton hwf).toPointedNA.IsDBPOmega (coBuchiCond (A.toFinAutomaton hwf).accept)}

theorem mem_ncaDBPProblem_iff {A : EncNFA} :
    A ∈ NCADBPProblem ↔ ∃ hwf : A.WellFormed,
      (A.toFinAutomaton hwf).toPointedNA.IsDBPOmega (coBuchiCond (A.toFinAutomaton hwf).accept) :=
  Iff.rfl

/-- **Binary-Alphabet NCA DBP Problem** (`arXiv:1811.00483`, `main.tex:1688`): restriction of
`NCADBPProblem` to two-letter alphabets (`numAlpha = 2`). -/
def NCADBPBinaryProblem : Set EncNFA :=
  {A | A.numAlpha = 2 ∧ A ∈ NCADBPProblem}

theorem mem_ncaDBPBinaryProblem_iff {A : EncNFA} :
    A ∈ NCADBPBinaryProblem ↔ A.numAlpha = 2 ∧ A ∈ NCADBPProblem :=
  Iff.rfl

/-- **Unary-Alphabet NCA DBP Problem** (`arXiv:1811.00483`, `main.tex:1688`): restriction of
`NCADBPProblem` to one-letter alphabets (`numAlpha = 1`). -/
def NCADBPUnaryProblem : Set EncNFA :=
  {A | A.numAlpha = 1 ∧ A ∈ NCADBPProblem}

theorem mem_ncaDBPUnaryProblem_iff {A : EncNFA} :
    A ∈ NCADBPUnaryProblem ↔ A.numAlpha = 1 ∧ A ∈ NCADBPProblem :=
  Iff.rfl

/-- Every deterministic $\omega$-automaton is trivially DBP (via the identity pruning). -/
theorem PointedNA.IsDeterministic.isDBPOmega {Q α : Type*} {A : PointedNA Q α}
    (hdet : A.IsDeterministic) (Acc : OmegaCond Q) : A.IsDBPOmega Acc :=
  PointedNA.isDBPOmega_iff.2 ⟨A, PointedNA.isPruning_iff.2 ⟨rfl, fun _ _ _ h => h⟩, hdet, rfl⟩

/-- Canonical 1-state, 2-letter deterministic (hence DBP) automaton with empty transition relation.
-/
def trivDBPNCA : EncNFA where
  numStates := 1
  numAlpha := 2
  start := 0
  accept := [0]
  trans := []

theorem trivDBPNCA_wellFormed : trivDBPNCA.WellFormed :=
  ⟨by decide, by decide, by decide, fun _ h => by simp [trivDBPNCA] at h,
    fun q hq => by
      simp only [trivDBPNCA, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; decide⟩

theorem trivDBPNCA_numAlpha : trivDBPNCA.numAlpha = 2 := by rfl

theorem trivDBPNCA_isDeterministic :
    (trivDBPNCA.toFinAutomaton trivDBPNCA_wellFormed).toPointedNA.IsDeterministic := by
  rw [PointedNA.isDeterministic_iff]
  intro p a q₁ hq₁
  rw [EncNFA.mem_toFinAutomaton_step] at hq₁
  simp [trivDBPNCA] at hq₁

theorem trivDBPNCA_mem_ncaDBPProblem : trivDBPNCA ∈ NCADBPProblem :=
  ⟨trivDBPNCA_wellFormed, trivDBPNCA_isDeterministic.isDBPOmega _⟩

/-- Canonical 2-state, 2-letter non-DBP NCA recognizing `(0 + 1)^* 1^ω` (finitely many `0`s). -/
def nonDBPNCA : EncNFA where
  numStates := 2
  numAlpha := 2
  start := 0
  accept := [1]
  trans := [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)]

theorem nonDBPNCA_wellFormed : nonDBPNCA.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, fun q hq => by
    simp only [nonDBPNCA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]; decide⟩
  intro t ht
  simp only [nonDBPNCA, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

theorem nonDBPNCA_numAlpha : nonDBPNCA.numAlpha = 2 := by rfl

theorem nonDBPNCA_not_isDBPOmega_coBuchi :
    ¬ (nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed).toPointedNA.IsDBPOmega
      (coBuchiCond (nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed).accept) := by
  let A := nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed
  intro hDBP
  obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
  have hpr' := PointedNA.isPruning_iff.1 hpr
  have hdet' := PointedNA.isDeterministic_iff.1 hdet
  let s0 : Fin nonDBPNCA.numStates := ⟨0, by decide⟩
  let s1 : Fin nonDBPNCA.numStates := ⟨1, by decide⟩
  let a0 : Fin nonDBPNCA.numAlpha := ⟨0, by decide⟩
  let a1 : Fin nonDBPNCA.numAlpha := ⟨1, by decide⟩
  have hAstart : A.start = s0 := Fin.ext (by rw [EncNFA.toFinAutomaton_start]; rfl)
  have h00 : s0 ∈ A.step s0 a0 := by
    rw [EncNFA.mem_toFinAutomaton_step]; simp [nonDBPNCA, s0, a0]
  have h010 : s0 ∈ A.step s0 a1 := by
    rw [EncNFA.mem_toFinAutomaton_step]; simp [nonDBPNCA, s0, a1]
  have h011 : s1 ∈ A.step s0 a1 := by
    rw [EncNFA.mem_toFinAutomaton_step]; simp [nonDBPNCA, s0, s1, a1]
  have h111 : s1 ∈ A.step s1 a1 := by
    rw [EncNFA.mem_toFinAutomaton_step]; simp [nonDBPNCA, s1, a1]
  have hacc1 : s1 ∈ A.accept := by
    rw [EncNFA.mem_toFinAutomaton_accept]; simp [nonDBPNCA, s1]
  have hacc0 : s0 ∉ A.accept := by
    rw [EncNFA.mem_toFinAutomaton_accept]; simp [nonDBPNCA, s0]
  -- `1^ω ∈ L(A) = L(D)` forces `(0, 1, 1)` to stay in `D`.
  let w1 : ωSequence (Fin nonDBPNCA.numAlpha) := ⟨fun _ => a1⟩
  have hw1A : w1 ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
    refine PointedNA.mem_omegaLanguage_iff.2 ⟨⟨fun i => if i = 0 then s0 else s1⟩,
      PointedNA.isRunInf_iff.2 ⟨hAstart.symm, fun i => ?_⟩,
      coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨1, fun i hi => by
        change (if i = 0 then s0 else s1) ∈ A.accept
        simp [show i ≠ 0 by omega, hacc1]⟩)⟩
    cases i with
    | zero => simpa [w1] using h011
    | succ i => simpa [w1] using h111
  rw [← hlang] at hw1A
  obtain ⟨ρ1, hρ1, hAcc1⟩ := PointedNA.mem_omegaLanguage_iff.1 hw1A
  rw [PointedNA.isRunInf_iff] at hρ1
  rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc1
  obtain ⟨N, hN⟩ := hAcc1
  have hDstart : D.start = s0 := hpr'.1.trans hAstart
  have h011D : s1 ∈ D.step s0 a1 := by
    by_contra hnot
    have hall0 : ∀ i, ρ1 i = s0 := by
      intro i
      induction i with
      | zero => exact hρ1.1.trans hDstart
      | succ i ih =>
        have hstD : ρ1 (i + 1) ∈ D.step s0 a1 := by simpa [ih, w1] using hρ1.2 i
        have hstA : ρ1 (i + 1) ∈ A.step s0 a1 := hpr'.2 s0 a1 hstD
        rw [EncNFA.mem_toFinAutomaton_step] at hstA
        simp only [nonDBPNCA, s0, a1, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hstA
        rcases hstA with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
        · simp at h
        · exact Fin.ext h
        · exact absurd ((Fin.ext h : ρ1 (i + 1) = s1) ▸ hstD) hnot
        · simp at h
    exact hacc0 (hall0 N ▸ hN N le_rfl)
  -- `1 0 1^ω ∈ L(A) = L(D)` forces `(0, 1, 0)` to stay in `D`, contradicting determinism!
  let w2 : ωSequence (Fin nonDBPNCA.numAlpha) := ⟨fun i => if i = 1 then a0 else a1⟩
  have hw2A : w2 ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept) := by
    refine PointedNA.mem_omegaLanguage_iff.2 ⟨⟨fun i => if i ≤ 2 then s0 else s1⟩,
      PointedNA.isRunInf_iff.2 ⟨hAstart.symm, fun i => ?_⟩,
      coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨3, fun i hi => by
        change (if i ≤ 2 then s0 else s1) ∈ A.accept
        simp [show ¬(i ≤ 2) by omega, hacc1]⟩)⟩
    match i with
    | 0 => simpa [w2] using h010
    | 1 => simpa [w2] using h00
    | 2 => simpa [w2] using h011
    | i + 3 => simpa [w2] using h111
  rw [← hlang] at hw2A
  obtain ⟨ρ2, hρ2, _⟩ := PointedNA.mem_omegaLanguage_iff.1 hw2A
  rw [PointedNA.isRunInf_iff] at hρ2
  have hρ20 : ρ2 0 = s0 := hρ2.1.trans hDstart
  have hρ21D : ρ2 1 ∈ D.step s0 a1 := by simpa [hρ20, w2] using hρ2.2 0
  have hρ21 : ρ2 1 = s1 := hdet' s0 a1 hρ21D h011D
  have hρ22A : ρ2 2 ∈ A.step s1 a0 := hpr'.2 s1 a0 (by simpa [hρ21, w2] using hρ2.2 1)
  rw [EncNFA.mem_toFinAutomaton_step] at hρ22A
  simp [nonDBPNCA, s1, a0] at hρ22A

theorem nonDBPNCA_not_mem_ncaDBPProblem : nonDBPNCA ∉ NCADBPProblem := by
  rintro ⟨hwf, h⟩
  exact nonDBPNCA_not_isDBPOmega_coBuchi h

/-! ### Part 1: Unary-Alphabet NCA DBP Is in `P` (`main.tex:1688`) -/

/-- **Section 7.5 (`main.tex:1688`)**: every finite NCA over a one-letter alphabet is DBP under
coBüchi acceptance, since there is a unique infinite word and any accepting run yields a
simple lasso pruning. -/
theorem unary_finAutomaton_isDBPOmega_coBuchi {Q : Type*} [Finite Q]
    (A : FinAutomaton Q (Fin 1)) :
    A.toPointedNA.IsDBPOmega (coBuchiCond A.accept) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let w0 : ωSequence (Fin 1) := ⟨fun _ => 0⟩
  have hw_eq : ∀ w : ωSequence (Fin 1), w = w0 := fun w =>
    ωSequence.ext fun _ => Subsingleton.elim _ _
  by_cases hmem : w0 ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
  · obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hmem
    rw [PointedNA.isRunInf_iff] at hρ
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hAcc
    obtain ⟨N, hN⟩ := hAcc
    -- Step 1: find a simple cycle inside `A.accept` from the tail of `ρ`.
    have hex_cyc : ∃ L : ℕ, 1 ≤ L ∧ ∃ a ≥ N, ρ (a + L) = ρ a := by
      have hnotinj : ¬ Function.Injective fun i : Fin (Fintype.card Q + 1) => ρ (N + i.val) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hEq, hne⟩ := hnotinj
      by_cases hij : i.val < j.val
      · refine ⟨j.val - i.val, by omega, N + i.val, by omega, ?_⟩
        rw [show N + i.val + (j.val - i.val) = N + j.val by omega]
        exact hEq.symm
      · have hji : j.val < i.val := by omega
        refine ⟨i.val - j.val, by omega, N + j.val, by omega, ?_⟩
        rw [show N + j.val + (i.val - j.val) = N + i.val by omega]
        exact hEq
    let L := Nat.find hex_cyc
    have hLspec := Nat.find_spec hex_cyc
    have hLpos : 1 ≤ L := hLspec.1
    obtain ⟨a₀, ha₀N, hcyc_eq⟩ := hLspec.2
    let cyc (r : ℕ) : Q := ρ (a₀ + r % L)
    have hcyc_inj : ∀ r₁ r₂, r₁ < L → r₂ < L → cyc r₁ = cyc r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hEq
      by_contra hne
      wlog hlt : r₁ < r₂ generalizing r₁ r₂
      · exact this r₂ r₁ hr₂ hr₁ hEq.symm (Ne.symm hne) (by omega)
      have hsmall : r₂ - r₁ < L := by omega
      apply Nat.find_min hex_cyc hsmall
      refine ⟨by omega, a₀ + r₁, by omega, ?_⟩
      have h1 : a₀ + r₁ + (r₂ - r₁) = a₀ + r₂ := by omega
      rw [h1]
      simpa [cyc, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using hEq.symm
    have hcyc_step : ∀ r, cyc (r + 1) ∈ A.step (cyc r) 0 := by
      intro r
      have hrm : r % L < L := Nat.mod_lt r (by omega)
      by_cases hlast : r % L + 1 = L
      · have hmod : (r + 1) % L = 0 := by
          rw [Nat.add_mod, show 1 % L = 1 % L from rfl]
          have : (r % L + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          rwa [Nat.add_mod_mod]
        have hst : ρ (a₀ + r % L + 1) ∈ A.step (ρ (a₀ + r % L)) 0 := by
          simpa [w0] using hρ.2 (a₀ + r % L)
        have hidx : a₀ + r % L + 1 = a₀ + L := by omega
        rw [hidx, hcyc_eq] at hst
        simpa [cyc, hmod] using hst
      · have hrmod : r % L < L := Nat.mod_lt r hLpos
        have hmod : (r + 1) % L = r % L + 1 := by
          have hL1 : 1 < L := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt hL1, Nat.mod_eq_of_lt (by omega)]
        have hst : ρ (a₀ + r % L + 1) ∈ A.step (ρ (a₀ + r % L)) 0 := by
          simpa [w0] using hρ.2 (a₀ + r % L)
        simpa [cyc, hmod, Nat.add_assoc] using hst
    have hcyc_acc : ∀ r, cyc r ∈ A.accept := fun r => hN _ (by omega)
    -- Step 2: take a shortest finite path from `A.start` to the cycle `cyc`.
    have hex_pref : ∃ k : ℕ, ∃ (p : Fin (k + 1) → Q) (r₀ : ℕ),
        p 0 = A.start ∧ (∀ j : Fin k, p j.succ ∈ A.step (p j.castSucc) 0) ∧
        r₀ < L ∧ p (Fin.last k) = cyc r₀ :=
      ⟨a₀, fun j => ρ j.val, 0, hρ.1, fun j => by simpa [w0] using hρ.2 j.val,
        by omega, by simp [cyc]⟩
    let k := Nat.find hex_pref
    obtain ⟨p, r₀, hp0, hpstep, hr₀L, hplast⟩ := Nat.find_spec hex_pref
    have hp_disj_cyc : ∀ (j : Fin k) (r : ℕ), r < L → p j.castSucc ≠ cyc r := by
      intro j r hr hEq
      apply Nat.find_min hex_pref j.isLt
      refine ⟨fun i => p ⟨i.val, by omega⟩, r, hp0, fun i => ?_, hr, ?_⟩
      · have h := hpstep ⟨i.val, by omega⟩; simpa using h
      · exact hEq
    have hp_inj : ∀ j₁ j₂ : Fin k, p j₁.castSucc = p j₂.castSucc → j₁ = j₂ := by
      intro j₁ j₂ hEq
      by_contra hne
      wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
      · exact this j₂ j₁ hEq.symm (Ne.symm hne) (by omega)
      have hsmall : k - (j₂.val - j₁.val) < k := by omega
      apply Nat.find_min hex_pref hsmall
      let m := k - (j₂.val - j₁.val)
      let q : Fin (m + 1) → Q := fun i =>
        if hi : i.val ≤ j₁.val then p ⟨i.val, by omega⟩
        else p ⟨i.val + (j₂.val - j₁.val), by omega⟩
      refine ⟨q, r₀, by simp [q, hp0], fun i => ?_, hr₀L, ?_⟩
      · dsimp only [q]
        by_cases h1 : i.val + 1 ≤ j₁.val
        · have h0 : i.val ≤ j₁.val := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
          have h := hpstep ⟨i.val, by omega⟩; simpa using h
        · by_cases h0 : i.val ≤ j₁.val
          · have hiEq : i.val = j₁.val := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
            have hst := hpstep j₂
            have hEq' : p ⟨i.val, by omega⟩ = p j₂.castSucc := by
              have : (⟨i.val, by omega⟩ : Fin (k + 1)) = j₁.castSucc := Fin.ext hiEq
              rw [this, hEq]
            have hEq2 : p ⟨i.val + 1 + (j₂.val - j₁.val), by omega⟩ = p j₂.succ :=
              congrArg p (Fin.ext (by simp; omega))
            rw [hEq', hEq2]
            exact hst
          · simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
            have h := hpstep ⟨i.val + (j₂.val - j₁.val), by omega⟩
            have hidx : i.val + 1 + (j₂.val - j₁.val) = i.val + (j₂.val - j₁.val) + 1 := by omega
            simpa [hidx] using h
      · dsimp only [q]
        have hnot : ¬ ((Fin.last m).val ≤ j₁.val) := by simp [m]; omega
        rw [dite_eq_right fun h => absurd h hnot]
        have hidx : (⟨(Fin.last m).val + (j₂.val - j₁.val), by omega⟩ : Fin (k + 1)) =
            Fin.last k := Fin.ext (by simp [m]; omega)
        rw [hidx]
        exact hplast
    -- Step 3: build deterministic pruning `D` keeping only the prefix `p` and cycle `cyc`.
    let D : PointedNA Q (Fin 1) :=
      { start := A.start
        step := fun q _ =>
          {q' | (∃ j : Fin k, q = p j.castSucc ∧ q' = p j.succ) ∨
                (∃ r : ℕ, r < L ∧ q = cyc r ∧ q' = cyc (r + 1))} }
    refine PointedNA.isDBPOmega_iff.2 ⟨D, PointedNA.isPruning_iff.2 ⟨rfl, fun q a q' hq' => ?_⟩,
      PointedNA.isDeterministic_iff.2 fun q a q₁ hq₁ q₂ hq₂ => ?_, ?_⟩
    · rw [Subsingleton.elim a 0]
      rcases hq' with ⟨j, rfl, rfl⟩ | ⟨r, _, rfl, rfl⟩
      · exact hpstep j
      · exact hcyc_step r
    · rcases hq₁ with ⟨j₁, hq1, rfl⟩ | ⟨r₁, hr₁, hq1, rfl⟩ <;>
        rcases hq₂ with ⟨j₂, hq2, rfl⟩ | ⟨r₂, hr₂, hq2, rfl⟩
      · have hj := hp_inj j₁ j₂ (hq1.symm.trans hq2); subst hj; rfl
      · exact absurd (hq1.symm.trans hq2) (hp_disj_cyc j₁ r₂ hr₂)
      · exact absurd (hq2.symm.trans hq1) (hp_disj_cyc j₂ r₁ hr₁)
      · have hr := hcyc_inj r₁ r₂ hr₁ hr₂ (hq1.symm.trans hq2); subst hr; rfl
    · ext w
      change w ∈ D.omegaLanguage (coBuchiCond A.accept) ↔
        w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
      rw [hw_eq w]
      refine ⟨fun _ => hmem, fun _ => ?_⟩
      let ρDfn : ℕ → Q := fun n =>
        if h : n < k then p ⟨n, by omega⟩ else cyc (r₀ + (n - k))
      let ρD : ωSequence Q := ⟨ρDfn⟩
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, PointedNA.isRunInf_iff.2 ⟨?_, fun n => ?_⟩,
        coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩)⟩
      · change ρDfn 0 = A.start
        dsimp only [ρDfn]
        by_cases hk : 0 < k
        · simpa [hk] using hp0
        · have hk0 : k = 0 := by omega
          have h0 : p 0 = p (Fin.last k) := congrArg p (Fin.ext (by simp [hk0]))
          simp only [hk, ↓reduceDIte, Nat.zero_sub, Nat.add_zero]
          rw [← hplast, ← h0, hp0]
      · change ρDfn (n + 1) ∈ D.step (ρDfn n) (w0 n)
        dsimp only [ρDfn, D]
        by_cases hn1 : n + 1 < k
        · have hn : n < k := by omega
          simp only [hn1, hn, ↓reduceDIte]
          exact Or.inl ⟨⟨n, hn⟩, rfl, rfl⟩
        · by_cases hn : n < k
          · have hneq : n + 1 = k := by omega
            simp only [hn1, hn, ↓reduceDIte]
            refine Or.inl ⟨⟨n, hn⟩, rfl, ?_⟩
            have hsub : n + 1 - k = 0 := by omega
            have hlast : (⟨n, hn⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp [hneq])
            rw [hlast, hplast, hsub, Nat.add_zero]
          · simp only [hn1, hn, ↓reduceDIte]
            refine Or.inr ⟨(r₀ + (n - k)) % L, Nat.mod_lt _ (by omega), by simp [cyc], ?_⟩
            have hadd : r₀ + (n + 1 - k) = r₀ + (n - k) + 1 := by omega
            rw [hadd]
            simp only [cyc, Nat.mod_add_mod]
      · change ρDfn n ∈ A.accept
        have hnot : ¬ (n < k) := by omega
        dsimp only [ρDfn]
        simp only [hnot, ↓reduceDIte]
        exact hcyc_acc _
  · let D : PointedNA Q (Fin 1) := { start := A.start, step := fun _ _ => ∅ }
    refine PointedNA.isDBPOmega_iff.2 ⟨D, PointedNA.isPruning_iff.2 ⟨rfl, fun _ _ _ h => h.elim⟩,
      PointedNA.isDeterministic_iff.2 fun _ _ _ h => h.elim, ?_⟩
    ext w
    change w ∈ D.omegaLanguage (coBuchiCond A.accept) ↔
      w ∈ A.toPointedNA.omegaLanguage (coBuchiCond A.accept)
    rw [hw_eq w]
    refine ⟨fun hw => ?_, fun hw => absurd hw hmem⟩
    obtain ⟨ρ, hρ, _⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
    exact ((PointedNA.isRunInf_iff.1 hρ).2 0).elim

/-- **Section 7.5 (`main.tex:1688`)**: deciding whether a unary-alphabet NCA is DBP is in `P`. -/
theorem ncaDBPUnary_mem_P : NCADBPUnaryProblem ∈ P encNFA := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun A => decide (A.numAlpha = 1) && A.wellFormedBool, ?_, fun A => ?_⟩
  · exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq' computableInPolyTime_encNFANumAlpha (.const 1)).prod
        computableInPolyTime_encNFAWellFormedBool)
  · simp only [mem_ncaDBPUnaryProblem_iff, mem_ncaDBPProblem_iff, Bool.and_eq_true,
      decide_eq_true_eq, A.wellFormedBool_eq_true_iff]
    constructor
    · rintro ⟨h1, hwf, _⟩; exact ⟨h1, hwf⟩
    · rintro ⟨h1, hwf⟩
      refine ⟨h1, hwf, ?_⟩
      let A1 : FinAutomaton (Fin A.numStates) (Fin 1) :=
        { start := (A.toFinAutomaton hwf).start
          step := fun q _ => (A.toFinAutomaton hwf).step q ⟨0, by omega⟩
          accept := (A.toFinAutomaton hwf).accept }
      obtain ⟨D1, hpr1, hdet1, hlang1⟩ :=
        PointedNA.isDBPOmega_iff.1 (unary_finAutomaton_isDBPOmega_coBuchi A1)
      let D : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        { start := D1.start, step := fun q _ => D1.step q 0 }
      have hpr1' := PointedNA.isPruning_iff.1 hpr1
      have hdet1' := PointedNA.isDeterministic_iff.1 hdet1
      refine PointedNA.isDBPOmega_iff.2 ⟨D, PointedNA.isPruning_iff.2 ⟨hpr1'.1, fun q a r hr => ?_⟩,
        PointedNA.isDeterministic_iff.2 fun q a r₁ hr₁ r₂ hr₂ => hdet1' q 0 hr₁ hr₂, ?_⟩
      · have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [ha]; exact hpr1'.2 q 0 hr
      · ext w
        change w ∈ D.omegaLanguage (coBuchiCond (A.toFinAutomaton hwf).accept) ↔
          w ∈ (A.toFinAutomaton hwf).toPointedNA.omegaLanguage
            (coBuchiCond (A.toFinAutomaton hwf).accept)
        let w1 : ωSequence (Fin 1) := ⟨fun _ => 0⟩
        have hw_eq : ∀ i, w i = ⟨0, by omega⟩ := fun i => Fin.ext (by omega)
        have hL : w1 ∈ D1.omegaLanguage (coBuchiCond A1.accept) ↔
            w1 ∈ A1.toPointedNA.omegaLanguage (coBuchiCond A1.accept) :=
          Iff.of_eq (congrArg (fun L => w1 ∈ L) hlang1)
        simp only [PointedNA.mem_omegaLanguage_iff, PointedNA.isRunInf_iff] at hL ⊢
        refine Iff.trans ?_ (hL.trans ?_)
        · constructor <;> rintro ⟨ρ, ⟨h0, hst⟩, hacc⟩ <;> exact ⟨ρ, ⟨h0, fun i => hst i⟩, hacc⟩
        · constructor <;> rintro ⟨ρ, ⟨h0, hst⟩, hacc⟩ <;>
            exact ⟨ρ, ⟨h0, fun i => by simpa [A1, hw_eq] using hst i⟩, hacc⟩

/-! ### Part 2: Lemma `lem:NPmem` (`NCADBPProblem ∈ NP`) -/

/-- Executable check that a transition list `D` is deterministic: no state and letter has two
distinct successor states. -/
def isDetTrans (D : List (ℕ × ℕ × ℕ)) : Bool :=
  D.all fun t₁ => D.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) || decide (t₁.2.2 = t₂.2.2)

theorem isDetTrans_eq_true_iff (D : List (ℕ × ℕ × ℕ)) :
    isDetTrans D = true ↔
      ∀ q a r₁ r₂, (q, a, r₁) ∈ D → (q, a, r₂) ∈ D → r₁ = r₂ := by
  simp only [isDetTrans, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h q a r₁ r₂ h1 h2
    rcases h (q, a, r₁) h1 (q, a, r₂) h2 with (hneq | hneq) | heq
    · exact absurd rfl hneq
    · exact absurd rfl hneq
    · exact heq
  · intro h ⟨q₁, a₁, r₁⟩ h1 ⟨q₂, a₂, r₂⟩ h2
    by_cases hq : q₁ = q₂
    · by_cases ha : a₁ = a₂
      · subst hq; subst ha; exact Or.inr (h q₁ a₁ r₁ r₂ h1 h2)
      · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hq)

theorem computableInPolyTime_isDetTrans :
    ComputableInPolyTime isDetTrans
      (encList (encPair encNat (encPair encNat encNat))) encBool := by
  unfold isDetTrans
  let encTr := encPair encNat (encPair encNat encNat)
  let encL := encList encTr
  refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst encL encTr) ?_
  have ht1 : ComputableInPolyTime (fun z : (List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => z.1.2)
      (encPair (encPair encL encTr) encTr) encTr :=
    (ComputableInPolyTime.snd encL encTr).comp (.fst _ _)
  have ht2 : ComputableInPolyTime (fun z : (List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => z.2)
      (encPair (encPair encL encTr) encTr) encTr := .snd _ _
  have h1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.fst _ _).comp ht1) ((ComputableInPolyTime.fst _ _).comp ht2)
  have h2 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp ht1))
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp ht2))
  have h3 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp ht1))
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp ht2))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (h1.prod h2))) h3

/-- Totalized deterministic step function for a pruned transition list `D` on
`Fin (A.numStates + 1)`: returns the unique target `< A.numStates` if one exists in `D`, and the
rejecting sink `A.numStates` otherwise. -/
def dTotStep (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (q a : ℕ) : ℕ :=
  ((List.range A.numStates).filter fun r => decide ((q, a, r) ∈ D)).headD A.numStates

theorem dTotStep_le (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (q a : ℕ) :
    dTotStep A D q a ≤ A.numStates := by
  unfold dTotStep
  cases h : (List.range A.numStates).filter (fun r => decide ((q, a, r) ∈ D)) with
  | nil => simp
  | cons r rs =>
    have hr : r ∈ (List.range A.numStates).filter (fun r => decide ((q, a, r) ∈ D)) := by
      rw [h]; exact List.mem_cons_self
    have hlt := List.mem_range.1 (List.mem_filter.1 hr).1
    simp; omega

theorem dTotStep_eq_of_mem {A : EncNFA} {D : List (ℕ × ℕ × ℕ)} (hdet : isDetTrans D = true)
    {q a r : ℕ} (hr : r < A.numStates) (hmem : (q, a, r) ∈ D) :
    dTotStep A D q a = r := by
  unfold dTotStep
  cases h : (List.range A.numStates).filter (fun r' => decide ((q, a, r') ∈ D)) with
  | nil =>
    have h1 : r ∈ (List.range A.numStates).filter (fun r' => decide ((q, a, r') ∈ D)) :=
      List.mem_filter.2 ⟨List.mem_range.2 hr, decide_eq_true hmem⟩
    rw [h] at h1; simp at h1
  | cons r' rs =>
    have hr' : r' ∈ (List.range A.numStates).filter (fun r'' => decide ((q, a, r'') ∈ D)) := by
      rw [h]; exact List.mem_cons_self
    have hmem' : (q, a, r') ∈ D := of_decide_eq_true (List.mem_filter.1 hr').2
    simpa using (isDetTrans_eq_true_iff D).1 hdet q a r' r hmem' hmem

theorem dTotStep_eq_sink_of_forall_not_mem {A : EncNFA} {D : List (ℕ × ℕ × ℕ)} {q a : ℕ}
    (hno : ∀ r < A.numStates, (q, a, r) ∉ D) :
    dTotStep A D q a = A.numStates := by
  unfold dTotStep
  have he : (List.range A.numStates).filter (fun r => decide ((q, a, r) ∈ D)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [hno r (List.mem_range.1 hr)]
  simp [he]

theorem dTotStep_lt_iff {A : EncNFA} {D : List (ℕ × ℕ × ℕ)} (hdet : isDetTrans D = true)
    {q a : ℕ} :
    dTotStep A D q a < A.numStates ↔ ∃ r < A.numStates, (q, a, r) ∈ D := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    rw [dTotStep_eq_sink_of_forall_not_mem hno] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨r, hr, hmem⟩
    rwa [dTotStep_eq_of_mem hdet hr hmem]

theorem computableInPolyTime_dTotStep :
    ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ => dTotStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        encUnary) encUnary) encUnary := by
  unfold dTotStep
  let encTr := encPair encNat (encPair encNat encNat)
  let encP := encPair (encPair (encPair encNFA (encList encTr)) encUnary) encUnary
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hD : ComputableInPolyTime (fun p : _ => p.1.1.2) encP (encList encTr) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hq : ComputableInPolyTime (fun p : _ => p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have ha : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := .snd _ _
  have hn := computableInPolyTime_encNFANumStates.comp hA
  have hfilt : ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ =>
        (List.range p.1.1.1.numStates).filter fun r => decide ((p.1.2, p.2, r) ∈ p.1.1.2))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.fst encP encUnary
    have hr := ComputableInPolyTime.snd encP encUnary
    have htr := (ComputableInPolyTime.unary_to_binary.comp (hq.comp hp)).prod
      ((ComputableInPolyTime.unary_to_binary.comp (ha.comp hp)).prod
        (ComputableInPolyTime.unary_to_binary.comp hr))
    exact ComputableInPolyTime.decide_mem (hD.comp hp) htr
  exact ComputableInPolyTime.listHeadDWithInput hfilt hn

/-! #### Product-Graph Lasso Checker for `L(A) ∩ L(D)ᶜ` -/

/-- Vertex `(qA, qD)` of the product graph `A × D_tot` (`qA < n`, `qD ≤ n`). -/
abbrev ProdV := ℕ × ℕ

/-- Bitstring encoding of a product-graph vertex `ProdV` in unary coordinates. -/
abbrev encProdV : ProdV ↪ List Bool := encPair encUnary encUnary

/-- Exhaustive list of all vertices `(p, q)` with `p < n` and `q ≤ n` in the product graph. -/
def allProdV (n : ℕ) : List ProdV :=
  (List.range n).flatMap fun p => (List.range (n + 1)).map fun q => (p, q)

theorem mem_allProdV_iff {n : ℕ} {v : ProdV} :
    v ∈ allProdV n ↔ v.1 < n ∧ v.2 < n + 1 := by
  rcases v with ⟨p, q⟩
  simp [allProdV]

theorem computableInPolyTime_allProdV :
    ComputableInPolyTime allProdV encUnary (encList encProdV) := by
  unfold allProdV
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
  have hn1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.fst _ _).prod (.const 1))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1) ?_
  exact ((ComputableInPolyTime.snd encUnary encUnary).comp (.fst _ _)).prod (.snd _ _)

/-- Boolean edge predicate for the synchronized product graph `A × D_tot`. -/
def hasProdEdge (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (u v : ProdV) : Bool :=
  (List.range A.numAlpha).any fun a =>
    decide ((u.1, a, v.1) ∈ A.trans) && decide (dTotStep A D u.2 a = v.2)

theorem computableInPolyTime_hasProdEdge :
    ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × ProdV) × ProdV =>
        hasProdEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        encProdV) encProdV) encBool := by
  unfold hasProdEdge
  let encTr := encPair encNat (encPair encNat encNat)
  let encP := encPair (encPair (encPair encNFA (encList encTr)) encProdV) encProdV
  have hAD : ComputableInPolyTime (fun p : _ => p.1.1) encP (encPair encNFA (encList encTr)) :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp hAD
  have hu1 : ComputableInPolyTime (fun p : _ => p.1.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hu2 : ComputableInPolyTime (fun p : _ => p.1.2.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hv1 : ComputableInPolyTime (fun p : _ => p.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hv2 : ComputableInPolyTime (fun p : _ => p.2.2) encP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumAlpha.comp hA)) ?_
  have hp := ComputableInPolyTime.fst encP encUnary
  have ha := ComputableInPolyTime.snd encP encUnary
  have htr := (ComputableInPolyTime.unary_to_binary.comp (hu1.comp hp)).prod
    ((ComputableInPolyTime.unary_to_binary.comp ha).prod
      (ComputableInPolyTime.unary_to_binary.comp (hv1.comp hp)))
  have hm := ComputableInPolyTime.decide_mem
    (computableInPolyTime_encNFATrans.comp (hA.comp hp)) htr
  have hdt := computableInPolyTime_dTotStep.comp (((hAD.comp hp).prod (hu2.comp hp)).prod ha)
  have heq := ComputableInPolyTime.decide_eq' hdt (hv2.comp hp)
  exact ComputableInPolyTime.bool_and.comp (hm.prod heq)

private def hasGoodProdEdge (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (u v : ProdV) : Bool :=
  decide (u.1 ∈ A.accept) && decide (v.1 ∈ A.accept) && hasProdEdge A D u v

private theorem computableInPolyTime_hasGoodProdEdge :
    ComputableInPolyTime
      (fun p : ((EncNFA × List (ℕ × ℕ × ℕ)) × ProdV) × ProdV =>
        hasGoodProdEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat))))
        encProdV) encProdV) encBool := by
  unfold hasGoodProdEdge
  let encTr := encPair encNat (encPair encNat encNat)
  let encP := encPair (encPair (encPair encNFA (encList encTr)) encProdV) encProdV
  have hA : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encNFA :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hacc := computableInPolyTime_encNFAAccept.comp hA
  have hu1u : ComputableInPolyTime (fun p : _ => p.1.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hv1u : ComputableInPolyTime (fun p : _ => p.2.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hu1 := ComputableInPolyTime.unary_to_binary.comp hu1u
  have hv1 := ComputableInPolyTime.unary_to_binary.comp hv1u
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_mem hacc hu1).prod
        (ComputableInPolyTime.decide_mem hacc hv1))).prod computableInPolyTime_hasProdEdge)

private def prodReachStep (p : EncNFA × List (ℕ × ℕ × ℕ)) (M : List ProdV) (v : ProdV) : Bool :=
  (decide (v.1 = p.1.start) && decide (v.2 = p.1.start)) ||
    M.any fun u => hasProdEdge p.1 p.2 u v

/-- List of vertices reachable from `(A.start, A.start)` in the product graph `A × D_tot`. -/
def prodReachable (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) : List ProdV :=
  filterFixpoint prodReachStep (A, D) (allProdV A.numStates) []

theorem computableInPolyTime_prodReachable :
    ComputableInPolyTime (fun p : EncNFA × List (ℕ × ℕ × ℕ) => prodReachable p.1 p.2)
      (encPair encNFA (encList (encPair encNat (encPair encNat encNat)))) (encList encProdV) := by
  unfold prodReachable
  let encTr := encPair encNat (encPair encNat encNat)
  let encAD := encPair encNFA (encList encTr)
  have hU : ComputableInPolyTime (fun p : EncNFA × List (ℕ × ℕ × ℕ) => allProdV p.1.numStates)
      encAD (encList encProdV) :=
    computableInPolyTime_allProdV.comp
      (computableInPolyTime_encNFANumStates.comp (ComputableInPolyTime.fst _ _))
  refine computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU (.const [])
    (fun _ => List.nil_sublist _) ?_
  unfold prodReachStep
  let encQ := encPair (encPair encAD (encList encProdV)) encProdV
  have hAD : ComputableInPolyTime (fun q : _ => q.1.1) encQ encAD :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hA : ComputableInPolyTime (fun q : _ => q.1.1.1) encQ encNFA :=
    (ComputableInPolyTime.fst _ _).comp hAD
  have hM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encProdV) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encProdV := .snd _ _
  have hst := computableInPolyTime_encNFAStart.comp hA
  have h1 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.fst _ _).comp hv)) hst).prod
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.snd _ _).comp hv)) hst))
  have h2 : ComputableInPolyTime
      (fun q : ((EncNFA × List (ℕ × ℕ × ℕ)) × List ProdV) × ProdV =>
        q.1.2.any fun u => hasProdEdge q.1.1.1 q.1.1.2 u q.2) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hM ?_
    exact computableInPolyTime_hasProdEdge.comp
      (((hAD.comp (.fst _ _)).prod (.snd _ _)).prod (hv.comp (.fst _ _)))
  exact ComputableInPolyTime.bool_or' h1 h2

private def goodPlusStep (p : (EncNFA × List (ℕ × ℕ × ℕ)) × ProdV)
    (M : List ProdV) (v : ProdV) : Bool :=
  hasGoodProdEdge p.1.1 p.1.2 p.2 v || M.any fun u => hasGoodProdEdge p.1.1 p.1.2 u v

private def goodPlusReach (A : EncNFA) (D : List (ℕ × ℕ × ℕ)) (s : ProdV) : List ProdV :=
  filterFixpoint goodPlusStep ((A, D), s) (allProdV A.numStates) []

private theorem computableInPolyTime_goodPlusReach :
    ComputableInPolyTime
      (fun p : (EncNFA × List (ℕ × ℕ × ℕ)) × ProdV => goodPlusReach p.1.1 p.1.2 p.2)
      (encPair (encPair encNFA (encList (encPair encNat (encPair encNat encNat)))) encProdV)
      (encList encProdV) := by
  unfold goodPlusReach
  let encTr := encPair encNat (encPair encNat encNat)
  let encAD := encPair encNFA (encList encTr)
  let encP := encPair encAD encProdV
  have hU : ComputableInPolyTime
      (fun p : (EncNFA × List (ℕ × ℕ × ℕ)) × ProdV => allProdV p.1.1.numStates)
      encP (encList encProdV) :=
    computableInPolyTime_allProdV.comp
      (computableInPolyTime_encNFANumStates.comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  refine computableInPolyTime_filterFixpoint ComputableInPolyTime.id' hU (.const [])
    (fun _ => List.nil_sublist _) ?_
  unfold goodPlusStep
  let encQ := encPair (encPair encP (encList encProdV)) encProdV
  have hP : ComputableInPolyTime (fun q : _ => q.1.1) encQ encP :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hAD : ComputableInPolyTime (fun q : _ => q.1.1.1) encQ encAD :=
    (ComputableInPolyTime.fst _ _).comp hP
  have hM : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encProdV) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hv : ComputableInPolyTime (fun q : _ => q.2) encQ encProdV := .snd _ _
  have h1 := computableInPolyTime_hasGoodProdEdge.comp (hP.prod hv)
  have h2 : ComputableInPolyTime
      (fun q : (((EncNFA × List (ℕ × ℕ × ℕ)) × ProdV) × List ProdV) × ProdV =>
        q.1.2.any fun u => hasGoodProdEdge q.1.1.1.1 q.1.1.1.2 u q.2) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hM ?_
    exact computableInPolyTime_hasGoodProdEdge.comp
      (((hAD.comp (.fst _ _)).prod (.snd _ _)).prod (hv.comp (.fst _ _)))
  exact ComputableInPolyTime.bool_or' h1 h2

private def ncaDBPCheck (p : EncNFA × List (ℕ × ℕ × ℕ)) : Bool :=
  let A := p.1
  let D := p.2
  A.wellFormedBool && isDetTrans D &&
    !((prodReachable A D).any fun v =>
      decide (v.1 ∈ A.accept) &&
        !(decide (v.2 < A.numStates) && decide (v.2 ∈ A.accept)) &&
        decide (v ∈ goodPlusReach A D v))

private theorem computableInPolyTime_ncaDBPCheck :
    ComputableInPolyTime ncaDBPCheck
      (encWithEntries encNFA (encPair encNat (encPair encNat encNat))) encBool := by
  unfold ncaDBPCheck
  let encTr := encPair encNat (encPair encNat encNat)
  let encAD := encPair encNFA (encList encTr)
  have hA : ComputableInPolyTime (fun p : EncNFA × List (ℕ × ℕ × ℕ) => p.1) encAD encNFA :=
    .fst _ _
  have hD : ComputableInPolyTime (fun p : EncNFA × List (ℕ × ℕ × ℕ) => p.2) encAD (encList encTr) :=
    .snd _ _
  have h1 := computableInPolyTime_encNFAWellFormedBool.comp hA
  have h2 := computableInPolyTime_isDetTrans.comp hD
  have h3 : ComputableInPolyTime
      (fun p : EncNFA × List (ℕ × ℕ × ℕ) =>
        (prodReachable p.1 p.2).any fun v =>
          decide (v.1 ∈ p.1.accept) &&
            !(decide (v.2 < p.1.numStates) && decide (v.2 ∈ p.1.accept)) &&
            decide (v ∈ goodPlusReach p.1 p.2 v)) encAD encBool := by
    refine ComputableInPolyTime.anyWithInput computableInPolyTime_prodReachable ?_
    have hp : ComputableInPolyTime (fun z : (EncNFA × List (ℕ × ℕ × ℕ)) × ProdV => z.1)
        (encPair encAD encProdV) encAD := .fst _ _
    have hA' := hA.comp hp
    have hv : ComputableInPolyTime (fun z : (EncNFA × List (ℕ × ℕ × ℕ)) × ProdV => z.2)
        (encPair encAD encProdV) encProdV := .snd _ _
    have hv1 := ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.fst _ _).comp hv)
    have hv2u := (ComputableInPolyTime.snd _ _).comp hv
    have hv2 := ComputableInPolyTime.unary_to_binary.comp hv2u
    have hacc := computableInPolyTime_encNFAAccept.comp hA'
    have hacc1 := ComputableInPolyTime.decide_mem hacc hv1
    have hlt2 := ComputableInPolyTime.unary_lt' hv2u (computableInPolyTime_encNFANumStates.comp hA')
    have hacc2 := ComputableInPolyTime.decide_mem hacc hv2
    have hbad2 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and.comp (hlt2.prod hacc2))
    have hcyc := ComputableInPolyTime.decide_mem computableInPolyTime_goodPlusReach hv
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hacc1.prod hbad2)).prod hcyc)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod (ComputableInPolyTime.bool_not.comp h3))

/-- Helper: characterizing `prodReachable` via finite paths in `A × D_tot`. -/
theorem mem_prodReachable_iff {A : EncNFA} (hwf : A.WellFormed)
    {D : List (ℕ × ℕ × ℕ)} (v : ProdV) :
    v ∈ prodReachable A D ↔
      ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        r 0 = (A.start, A.start) ∧ r u.length = v ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val) := by
  have hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) →
      prodReachStep (A, D) M₁ x = true → prodReachStep (A, D) M₂ x = true := by
    intro M₁ M₂ x hM h
    simp only [prodReachStep, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h1 | ⟨y, hy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hM y hy, he⟩
  have hfp := filterFixpoint_lfp_mem_iff (p := (A, D)) (U := allProdV A.numStates) hmono
  constructor
  · intro hv
    refine filterFixpoint_lfp_le (good := prodReachStep) (p := (A, D)) (U := allProdV A.numStates)
      (P := fun x => ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        r 0 = (A.start, A.start) ∧ r u.length = x ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val))
      (fun M x hM _ hgood => ?_) v hv
    simp only [prodReachStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, hasProdEdge, List.mem_range] at hgood
    rcases hgood with ⟨h1, h2⟩ | ⟨u, huM, a, ha, htr, hdt⟩
    · exact ⟨[], fun _ => (A.start, A.start), rfl, Prod.ext h1.symm h2.symm,
      fun _ h => by simp at h⟩
    · obtain ⟨w, r, hr0, hrlen, hrstep⟩ := hM u huM
      refine ⟨w ++ [⟨a, ha⟩], fun i => if i ≤ w.length then r i else x,
        by simp [hr0], by simp, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < w.length
      · have hi1 : i + 1 ≤ w.length := by omega
        have hi0 : i ≤ w.length := by omega
        simp only [hi0, hi1, ↓reduceIte, List.getElem_append_left hil]
        exact hrstep i hil
      · have hieq : i = w.length := by omega
        subst hieq
        simp only [le_refl, ↓reduceIte, show ¬(w.length + 1 ≤ w.length) by omega,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hrlen]
        exact ⟨htr, hdt.symm⟩
  · rintro ⟨u, r, hr0, hrlen, hrstep⟩
    have hrec : ∀ k ≤ u.length, r k ∈ prodReachable A D := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hr0]
        exact (hfp _).2 ⟨mem_allProdV_iff.2 ⟨hwf.start_lt, by have := hwf.start_lt; omega⟩,
          by simp [prodReachStep]⟩
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        obtain ⟨htr, hdt⟩ := hrstep k (by omega)
        have hlt1 : (r (k + 1)).1 < A.numStates := (hwf.trans_lt _ htr).2.2
        have hlt2 : (r (k + 1)).2 < A.numStates + 1 := by
          rw [hdt]; exact Nat.lt_succ_of_le (dTotStep_le A D _ _)
        refine (hfp _).2 ⟨mem_allProdV_iff.2 ⟨hlt1, hlt2⟩, ?_⟩
        simp only [prodReachStep, Bool.or_eq_true, List.any_eq_true, hasProdEdge, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨r k, hprev, (u[k]'(by omega)).val, (u[k]'(by omega)).isLt, htr, hdt.symm⟩
    rw [← hrlen]
    exact hrec u.length le_rfl

/-- Helper: characterizing `goodPlusReach` via nonempty accepting-first-component paths. -/
private theorem mem_goodPlusReach_iff {A : EncNFA} (hwf : A.WellFormed)
    {D : List (ℕ × ℕ × ℕ)} (s v : ProdV) :
    v ∈ goodPlusReach A D s ↔
      ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < u.length ∧ r 0 = s ∧ r u.length = v ∧
        (∀ i ≤ u.length, (r i).1 ∈ A.accept) ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val) := by
  have hmono : ∀ M₁ M₂ x, (∀ y ∈ M₁, y ∈ M₂) →
      goodPlusStep ((A, D), s) M₁ x = true → goodPlusStep ((A, D), s) M₂ x = true := by
    intro M₁ M₂ x hM h
    simp only [goodPlusStep, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h1 | ⟨y, hy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hM y hy, he⟩
  have hfp := filterFixpoint_lfp_mem_iff (p := ((A, D), s)) (U := allProdV A.numStates) hmono
  constructor
  · intro hv
    refine filterFixpoint_lfp_le (good := goodPlusStep) (p := ((A, D), s))
      (U := allProdV A.numStates)
      (P := fun x => ∃ (u : List (Fin A.numAlpha)) (r : ℕ → ProdV),
        0 < u.length ∧ r 0 = s ∧ r u.length = x ∧
        (∀ i ≤ u.length, (r i).1 ∈ A.accept) ∧
        (∀ i (hi : i < u.length),
          ((r i).1, (u[i]'hi).val, (r (i + 1)).1) ∈ A.trans ∧
          (r (i + 1)).2 = dTotStep A D (r i).2 (u[i]'hi).val))
      (fun M x hM _ hgood => ?_) v hv
    simp only [goodPlusStep, Bool.or_eq_true, hasGoodProdEdge, hasProdEdge, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_range] at hgood
    rcases hgood with ⟨⟨hsacc, hxacc⟩, a, ha, htr, hdt⟩ | ⟨u, huM, ⟨huacc, hxacc⟩, a, ha, htr, hdt⟩
    · refine ⟨[⟨a, ha⟩], fun i => if i = 0 then s else x, by simp, rfl, rfl, fun i hi => ?_,
        fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hsacc
        | succ i => simpa using hxacc
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using ⟨htr, hdt.symm⟩
    · obtain ⟨w, r, hpos, hr0, hrlen, hracc, hrstep⟩ := hM u huM
      refine ⟨w ++ [⟨a, ha⟩], fun i => if i ≤ w.length then r i else x, by simp,
        by simp [hr0], by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hil : i ≤ w.length
        · simpa [hil] using hracc i hil
        · simpa [hil] using hxacc
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < w.length
        · have hi1 : i + 1 ≤ w.length := by omega
          have hi0 : i ≤ w.length := by omega
          simp only [hi0, hi1, ↓reduceIte, List.getElem_append_left hil]
          exact hrstep i hil
        · have hieq : i = w.length := by omega
          subst hieq
          simp only [le_refl, ↓reduceIte, show ¬(w.length + 1 ≤ w.length) by omega,
            List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hrlen]
          exact ⟨htr, hdt.symm⟩
  · rintro ⟨u, r, hpos, hr0, hrlen, hracc, hrstep⟩
    have hrec : ∀ k, 1 ≤ k → k ≤ u.length → r k ∈ goodPlusReach A D s := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        obtain ⟨htr, hdt⟩ := hrstep k (by omega)
        have hlt1 : (r (k + 1)).1 < A.numStates := (hwf.trans_lt _ htr).2.2
        have hlt2 : (r (k + 1)).2 < A.numStates + 1 := by
          rw [hdt]; exact Nat.lt_succ_of_le (dTotStep_le A D _ _)
        refine (hfp _).2 ⟨mem_allProdV_iff.2 ⟨hlt1, hlt2⟩, ?_⟩
        simp only [goodPlusStep, Bool.or_eq_true, hasGoodProdEdge, hasProdEdge, Bool.and_eq_true,
          decide_eq_true_eq, List.any_eq_true, List.mem_range]
        by_cases hk0 : k = 0
        · subst hk0
          rw [← hr0]
          exact Or.inl ⟨⟨hracc 0 (by omega), hracc 1 (by omega)⟩,
            (u[0]'(by omega)).val, (u[0]'(by omega)).isLt, htr, hdt.symm⟩
        · exact Or.inr ⟨r k, ih (by omega) (by omega),
            ⟨hracc k (by omega), hracc (k + 1) (by omega)⟩,
            (u[k]'(by omega)).val, (u[k]'(by omega)).isLt, htr, hdt.symm⟩
    rw [← hrlen]
    exact hrec u.length hpos le_rfl

/-- Exact soundness and completeness of `ncaDBPCheck` on transition subsets `D ⊆ A.trans`. -/
private theorem ncaDBPCheck_eq_true_iff (A : EncNFA) (D : List (ℕ × ℕ × ℕ))
    (hsub : ∀ t ∈ D, t ∈ A.trans) :
    ncaDBPCheck (A, D) = true ↔
      ∃ hwf : A.WellFormed,
        let A' := A.toFinAutomaton hwf
        let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
          { start := A'.start
            step := fun p a => {q | (p.val, a.val, q.val) ∈ D} }
        D'.IsDeterministic ∧
          D'.omegaLanguage (coBuchiCond A'.accept) =
            A'.toPointedNA.omegaLanguage (coBuchiCond A'.accept) := by
  unfold ncaDBPCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', A.wellFormedBool_eq_true_iff,
    List.any_eq_false, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hwf, hdet⟩, hno⟩
    refine ⟨hwf, ?_, ?_⟩
    · refine PointedNA.isDeterministic_iff.2 fun p a q₁ h1 q₂ h2 => Fin.ext ?_
      exact (isDetTrans_eq_true_iff D).1 hdet p.val a.val q₁.val q₂.val h1 h2
    · let A' := A.toFinAutomaton hwf
      let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        { start := A'.start, step := fun p a => {q | (p.val, a.val, q.val) ∈ D} }
      ext w
      change w ∈ D'.omegaLanguage (coBuchiCond A'.accept) ↔
        w ∈ A'.toPointedNA.omegaLanguage (coBuchiCond A'.accept)
      constructor
      · intro hw
        obtain ⟨ρ, hρ, hAcc⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [PointedNA.isRunInf_iff] at hρ
        exact PointedNA.mem_omegaLanguage_iff.2 ⟨ρ, PointedNA.isRunInf_iff.2
          ⟨hρ.1, fun i => (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hsub _ (hρ.2 i))⟩, hAcc⟩
      · intro hw
        obtain ⟨ρA, hρA, hAccA⟩ := PointedNA.mem_omegaLanguage_iff.1 hw
        rw [PointedNA.isRunInf_iff] at hρA
        rw [coBuchiCond_iff, Filter.eventually_atTop] at hAccA
        obtain ⟨N, hN⟩ := hAccA
        let rD : ℕ → ℕ := Nat.rec A.start fun i q => dTotStep A D q (w i).val
        have hrD_le : ∀ i, rD i ≤ A.numStates := fun i => by
          cases i with
          | zero => exact hwf.start_lt.le
          | succ i => exact dTotStep_le A D _ _
        -- `rD` must eventually stay in `< A.numStates` and in `A.accept`, else we get a lasso!
        have hev : ∃ M, ∀ i ≥ M, rD i < A.numStates ∧ rD i ∈ A.accept := by
          by_contra hall
          push Not at hall
          have hinf : ∀ m, ∃ i ≥ max N m, ¬ (rD i < A.numStates ∧ rD i ∈ A.accept) := fun m => by
            obtain ⟨i, hi, hbad⟩ := hall (max N m)
            exact ⟨i, hi, fun ⟨h1, h2⟩ => hbad h1 h2⟩
          -- Build a strictly increasing sequence of bad indices `≥ N`.
          let badIdx : ℕ → ℕ :=
            Nat.rec (hinf 0).choose fun _ prev => (hinf (prev + 1)).choose
          have hbad_ge : ∀ k, N ≤ badIdx k := fun k => by
            cases k with
            | zero => exact le_trans (le_max_left _ _) (hinf 0).choose_spec.1
            | succ k => exact le_trans (le_max_left _ _) (hinf (badIdx k + 1)).choose_spec.1
          have hbad_strict : ∀ k, badIdx k < badIdx (k + 1) := fun k => by
            change badIdx k < (hinf (badIdx k + 1)).choose
            have h := (hinf (badIdx k + 1)).choose_spec.1
            have := le_max_right N (badIdx k + 1)
            omega
          have hbad_mono : ∀ a b, a < b → badIdx a < badIdx b := by
            intro a b hab
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
            induction d with
            | zero => exact hbad_strict a
            | succ d ih => exact lt_trans (ih (by omega)) (hbad_strict (a + 1 + d))
          have hbad_prop : ∀ k, ¬ (rD (badIdx k) < A.numStates ∧ rD (badIdx k) ∈ A.accept) :=
            fun k => by
              cases k with
              | zero => exact (hinf 0).choose_spec.2
              | succ k => exact (hinf (badIdx k + 1)).choose_spec.2
          -- Pigeonhole on `Fin A.numStates × Fin (A.numStates + 1)`.
          let pairAt (k : ℕ) : Fin A.numStates × Fin (A.numStates + 1) :=
            (ρA (badIdx k), ⟨rD (badIdx k), Nat.lt_succ_of_le (hrD_le _)⟩)
          have hnotinj : ¬ Function.Injective
              (fun k : Fin (Fintype.card (Fin A.numStates × Fin (A.numStates + 1)) + 1) =>
                pairAt k.val) := by
            intro hinj
            have := Fintype.card_le_of_injective _ hinj
            simp at this
          rw [Function.Injective] at hnotinj
          push Not at hnotinj
          obtain ⟨k₁, k₂, hEq, hne⟩ := hnotinj
          have hpair : ∃ i j, N ≤ i ∧ i < j ∧ ρA i = ρA j ∧ rD i = rD j ∧
              ¬ (rD i < A.numStates ∧ rD i ∈ A.accept) := by
            by_cases hlt : k₁.val < k₂.val
            · exact ⟨badIdx k₁.val, badIdx k₂.val, hbad_ge _, hbad_mono _ _ hlt,
                congrArg Prod.fst hEq, congrArg (fun x => x.2.val) hEq, hbad_prop _⟩
            · exact ⟨badIdx k₂.val, badIdx k₁.val, hbad_ge _, hbad_mono _ _ (by omega),
                (congrArg Prod.fst hEq).symm, (congrArg (fun x => x.2.val) hEq).symm, hbad_prop _⟩
          obtain ⟨i, j, hiN, hij, hρeq, hrDeq, hbad⟩ := hpair
          let v : ProdV := ((ρA i).val, rD i)
          have hreach : v ∈ prodReachable A D := by
            rw [mem_prodReachable_iff hwf]
            refine ⟨w.take i, fun t => ((ρA t).val, rD t),
              Prod.ext (congrArg Fin.val (hρA.1.trans (EncNFA.toFinAutomaton_start A hwf))) rfl,
              by simp [v], fun t ht => ?_⟩
            have hti : t < i := by simpa using ht
            have hget : (w.take i)[t]'ht = w t := by simp
            rw [hget]
            exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρA.2 t), rfl⟩
          have hcyc : v ∈ goodPlusReach A D v := by
            rw [mem_goodPlusReach_iff hwf]
            refine ⟨List.ofFn (fun t : Fin (j - i) => w (i + t.val)),
              fun t => ((ρA (i + t)).val, rD (i + t)),
              by simp; omega, by simp [v], by
                simp only [List.length_ofFn, show i + (j - i) = j by omega, hρeq, hrDeq, v],
              fun t _ => (EncNFA.mem_toFinAutomaton_accept _ _ _).1 (hN (i + t) (by omega)),
              fun t ht => ?_⟩
            simp only [List.length_ofFn] at ht
            rw [List.getElem_ofFn]
            exact ⟨(EncNFA.mem_toFinAutomaton_step _ _ _ _ _).1 (hρA.2 (i + t)), rfl⟩
          have hv1acc : v.1 ∈ A.accept :=
            (EncNFA.mem_toFinAutomaton_accept _ _ _).1 (hN i hiN)
          have hv_bad : ¬ v.2 < A.numStates ∨ v.2 ∉ A.accept := by
            rcases lt_or_ge v.2 A.numStates with hlt | hge
            · exact Or.inr fun ha => hbad ⟨hlt, ha⟩
            · exact Or.inl (not_lt.2 hge)
          exact hno v hreach ⟨⟨hv1acc, hv_bad⟩, hcyc⟩
        obtain ⟨M, hM⟩ := hev
        -- Since sink `A.numStates` is absorbing, `rD M < A.numStates` implies `∀ i, rD i <
        -- A.numStates`.
        have hlt_all : ∀ i, rD i < A.numStates := by
          intro i
          rcases lt_or_ge (rD i) A.numStates with hlt | hge
          · exact hlt
          · exfalso
            have heq_sink : ∀ d, rD (i + d) = A.numStates := by
              intro d
              induction d with
              | zero => simp only [Nat.add_zero]; have := hrD_le i; omega
              | succ d ih =>
                change dTotStep A D (rD (i + d)) (w (i + d)).val = A.numStates
                rw [ih]
                refine dTotStep_eq_sink_of_forall_not_mem fun r _ hmem => ?_
                have := (hwf.trans_lt _ (hsub _ hmem)).1
                omega
            by_cases him : i ≤ M
            · have h1 := heq_sink (M - i)
              rw [Nat.add_sub_cancel' him] at h1
              have := (hM M le_rfl).1; omega
            · have h1 := heq_sink 0
              have := (hM i (by omega)).1; omega
        let ρD : ωSequence (Fin A.numStates) := ⟨fun i => ⟨rD i, hlt_all i⟩⟩
        refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρD, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩,
          coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨M, fun i hi =>
            (EncNFA.mem_toFinAutomaton_accept _ _ _).2 (hM i hi).2⟩)⟩
        · exact (EncNFA.toFinAutomaton_start A hwf).symm
        · change (rD i, (w i).val, rD (i + 1)) ∈ D
          have hlt := hlt_all (i + 1)
          change dTotStep A D (rD i) (w i).val < A.numStates at hlt
          obtain ⟨r, hrlt, hrmem⟩ := (dTotStep_lt_iff hdet).1 hlt
          have heq : rD (i + 1) = r := dTotStep_eq_of_mem hdet hrlt hrmem
          rwa [heq]
  · rintro ⟨hwf, hdet', hlang⟩
    have hdet : isDetTrans D = true := by
      rw [isDetTrans_eq_true_iff]
      intro q a r₁ r₂ h1 h2
      have hv1 := hwf.trans_lt _ (hsub _ h1)
      have hv2 := hwf.trans_lt _ (hsub _ h2)
      have hEq : (⟨r₁, hv1.2.2⟩ : Fin A.numStates) = ⟨r₂, hv2.2.2⟩ :=
        PointedNA.isDeterministic_iff.1 hdet' ⟨q, hv1.1⟩ ⟨a, hv1.2.1⟩ h1 h2
      exact congrArg Fin.val hEq
    refine ⟨⟨hwf, hdet⟩, fun v hv => ?_⟩
    rintro ⟨⟨hv1acc, hbad2⟩, hcyc⟩
    obtain ⟨u, r₁, hr₁0, hr₁len, hr₁step⟩ := (mem_prodReachable_iff hwf v).1 hv
    obtain ⟨c, r₂, hcpos, hr₂0, hr₂len, hr₂acc, hr₂step⟩ := (mem_goodPlusReach_iff hwf v v).1 hcyc
    -- Build infinite word `w = u c^ω`.
    let wfn : ℕ → Fin A.numAlpha := fun i =>
      if h : i < u.length then u[i]'h else c[(i - u.length) % c.length]'(Nat.mod_lt _ hcpos)
    let w : ωSequence (Fin A.numAlpha) := ⟨wfn⟩
    have hr1_lt : ∀ i ≤ u.length, (r₁ i).1 < A.numStates := by
      intro i hi
      cases i with
      | zero => rw [hr₁0]; exact hwf.start_lt
      | succ i => exact (hwf.trans_lt _ (hr₁step i (by omega)).1).2.2
    have hr2_lt : ∀ i ≤ c.length, (r₂ i).1 < A.numStates := by
      intro i hi
      cases i with
      | zero => rw [hr₂0, ← hr₁len]; exact hr1_lt u.length le_rfl
      | succ i => exact (hwf.trans_lt _ (hr₂step i (by omega)).1).2.2
    -- `w ∈ L(A)` via the lasso `r₁` followed by `r₂` repeated.
    let ρAfn : ℕ → Fin A.numStates := fun i =>
      if h : i < u.length then ⟨(r₁ i).1, hr1_lt i h.le⟩
      else ⟨(r₂ ((i - u.length) % c.length)).1, hr2_lt _ (Nat.mod_lt _ hcpos).le⟩
    let ρA : ωSequence (Fin A.numStates) := ⟨ρAfn⟩
    have hwA : w ∈ (A.toFinAutomaton hwf).toPointedNA.omegaLanguage
        (coBuchiCond (A.toFinAutomaton hwf).accept) := by
      refine PointedNA.mem_omegaLanguage_iff.2 ⟨ρA, PointedNA.isRunInf_iff.2 ⟨?_, fun i => ?_⟩,
        coBuchiCond_iff.2 (Filter.eventually_atTop.2 ⟨u.length, fun i hi => ?_⟩)⟩
      · change ρAfn 0 = (A.toFinAutomaton hwf).start
        dsimp only [ρAfn]
        by_cases hu : 0 < u.length
        · simp only [hu, ↓reduceDIte]
          exact Fin.ext (by
            have h0 : (r₁ 0).1 = A.start := congrArg Prod.fst hr₁0
            dsimp only
            rw [h0, EncNFA.toFinAutomaton_start])
        · have hu0 : u.length = 0 := by omega
          simp only [hu, ↓reduceDIte, Nat.zero_sub, Nat.zero_mod]
          exact Fin.ext (by
            have h0 : (r₂ 0).1 = A.start := by rw [hr₂0, ← hr₁len, hu0, hr₁0]
            dsimp only
            rw [h0, EncNFA.toFinAutomaton_start])
      · rw [EncNFA.mem_toFinAutomaton_step]
        change ((ρAfn i).val, (wfn i).val, (ρAfn (i + 1)).val) ∈ A.trans
        dsimp only [ρAfn, wfn]
        by_cases hi1 : i + 1 < u.length
        · have hi0 : i < u.length := by omega
          simp only [hi1, hi0, ↓reduceDIte]
          exact (hr₁step i hi0).1
        · by_cases hi0 : i < u.length
          · have heq : i + 1 = u.length := by omega
            simp only [hi1, hi0, ↓reduceDIte, show i + 1 - u.length = 0 by omega, Nat.zero_mod]
            have h1 : (r₂ 0).1 = (r₁ (i + 1)).1 := by rw [hr₂0, ← hr₁len, ← heq]
            rw [h1]
            exact (hr₁step i hi0).1
          · simp only [hi1, hi0, ↓reduceDIte]
            have hrem := Nat.mod_lt (i - u.length) hcpos
            have hst := (hr₂step ((i - u.length) % c.length) hrem).1
            by_cases hlast : (i - u.length) % c.length + 1 = c.length
            · have hmod : (i + 1 - u.length) % c.length = 0 := by
                rw [show i + 1 - u.length = i - u.length + 1 by omega, Nat.add_mod]
                have : ((i - u.length) % c.length + 1) % c.length = 0 := by
                  rw [hlast, Nat.mod_self]
                simpa [Nat.add_mod_mod] using this
              have h1 : (r₂ ((i + 1 - u.length) % c.length)).1 =
                  (r₂ ((i - u.length) % c.length + 1)).1 := by
                rw [hmod, hr₂0, ← hr₂len, hlast]
              rw [h1]
              exact hst
            · have hmod : (i + 1 - u.length) % c.length = (i - u.length) % c.length + 1 := by
                rw [show i + 1 - u.length = i - u.length + 1 by omega]
                have hc1 : 1 < c.length := by omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega)]
              have h1 : (r₂ ((i + 1 - u.length) % c.length)).1 =
                  (r₂ ((i - u.length) % c.length + 1)).1 := by rw [hmod]
              rw [h1]; exact hst
      · rw [EncNFA.mem_toFinAutomaton_accept]
        change (ρAfn i).val ∈ A.accept
        have hnot : ¬ (i < u.length) := by omega
        dsimp only [ρAfn]
        simp only [hnot, ↓reduceDIte]
        exact hr₂acc _ (Nat.mod_lt _ hcpos).le
    -- Therefore `w ∈ L(D')`, giving an accepting run `ρD` of `D'` on `w`.
    rw [← hlang] at hwA
    obtain ⟨ρD, hρD, hAccD⟩ := PointedNA.mem_omegaLanguage_iff.1 hwA
    rw [PointedNA.isRunInf_iff] at hρD
    rw [coBuchiCond_iff, Filter.eventually_atTop] at hAccD
    obtain ⟨M, hM⟩ := hAccD
    -- By determinism, `(ρD i).val` tracks `r₁` then `r₂` cyclically!
    have htrack1 : ∀ i ≤ u.length, (ρD i).val = (r₁ i).2 := by
      intro i
      induction i with
      | zero => intro _; rw [hr₁0, hρD.1, EncNFA.toFinAutomaton_start]
      | succ i ih =>
        intro hi
        have hstepD : ((ρD i).val, (w i).val, (ρD (i + 1)).val) ∈ D := hρD.2 i
        have hwi : w i = u[i]'(by omega) := by
          change wfn i = _; simp [wfn, show i < u.length by omega]
        rw [hwi, ih (by omega)] at hstepD
        rw [(hr₁step i (by omega)).2, dTotStep_eq_of_mem hdet (ρD (i + 1)).isLt hstepD]
    have htrack2 : ∀ m, (ρD (u.length + m)).val = (r₂ (m % c.length)).2 := by
      intro m
      induction m with
      | zero => simp [htrack1 u.length le_rfl, hr₁len, hr₂0]
      | succ m ih =>
        have hstepD : ((ρD (u.length + m)).val, (w (u.length + m)).val,
            (ρD (u.length + m + 1)).val) ∈ D := hρD.2 (u.length + m)
        have hwm : w (u.length + m) = c[m % c.length]'(Nat.mod_lt _ hcpos) := by
          change wfn (u.length + m) = _; simp [wfn]
        rw [hwm, ih] at hstepD
        have hrem := Nat.mod_lt m hcpos
        have hdt := (hr₂step (m % c.length) hrem).2
        have hEq : (ρD (u.length + (m + 1))).val = (r₂ (m % c.length + 1)).2 := by
          rw [show u.length + (m + 1) = u.length + m + 1 by omega, hdt,
            dTotStep_eq_of_mem hdet (ρD _).isLt hstepD]
        rw [hEq]
        by_cases hlast : m % c.length + 1 = c.length
        · have hmod : (m + 1) % c.length = 0 := by
            rw [Nat.add_mod]
            have : (m % c.length + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
            simpa [Nat.add_mod_mod] using this
          rw [hmod, hr₂0, ← hr₂len, hlast]
        · have hmod : (m + 1) % c.length = m % c.length + 1 := by
            have hc1 : 1 < c.length := by omega
            rw [Nat.add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
    have hMval := htrack2 (M * c.length)
    rw [Nat.mul_mod_left, hr₂0] at hMval
    have hMacc : (ρD (u.length + M * c.length)).val ∈ A.accept :=
      (EncNFA.mem_toFinAutomaton_accept _ _ _).1
        (hM (u.length + M * c.length) (by nlinarith))
    have hMlt : (ρD (u.length + M * c.length)).val < A.numStates := (ρD _).isLt
    rw [hMval] at hMacc hMlt
    rcases hbad2 with h1 | h2
    · exact h1 hMlt
    · exact h2 hMacc

/-- **Lemma `lem:NPmem` (`arXiv:1811.00483`, Section 7.5, `main.tex:1693–1718`)**:
checking whether an NCA is determinisable by pruning is in `NP`. -/
theorem ncaDBP_mem_NP : NCADBPProblem ∈ NP encNFA := by
  let encTr := encPair encNat (encPair encNat encNat)
  let P : EncNFA → Finset (ℕ × ℕ × ℕ) → Prop := fun A S =>
    ∃ hwf : A.WellFormed,
      let A' := A.toFinAutomaton hwf
      let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      D'.IsDeterministic ∧
        D'.omegaLanguage (coBuchiCond A'.accept) =
          A'.toPointedNA.omegaLanguage (coBuchiCond A'.accept)
  have hset : NCADBPProblem =
      {A | ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.trans) ∧ P A S} := by
    ext A
    simp only [mem_ncaDBPProblem_iff, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨hwf, hDBP⟩
      obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
      have hpr' := PointedNA.isPruning_iff.1 hpr
      classical
      let S : Finset (ℕ × ℕ × ℕ) :=
        A.trans.toFinset.filter fun t =>
          ∃ (hp : t.1 < A.numStates) (ha : t.2.1 < A.numAlpha) (hq : t.2.2 < A.numStates),
            (⟨t.2.2, hq⟩ : Fin A.numStates) ∈ D.step ⟨t.1, hp⟩ ⟨t.2.1, ha⟩
      refine ⟨S, fun t ht => List.mem_toFinset.1 (Finset.mem_filter.1 ht).1, hwf, ?_⟩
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
    · rintro ⟨S, hS, hwf, hdet, hlang⟩
      let A' := A.toFinAutomaton hwf
      let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      exact ⟨hwf, PointedNA.isDBPOmega_iff.2 ⟨D',
        PointedNA.isPruning_iff.2 ⟨rfl, fun p a q hq =>
          (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hS _ hq)⟩, hdet, hlang⟩⟩
  rw [hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (encγ := encTr)
    computableInPolyTime_encNFATrans computableInPolyTime_ncaDBPCheck fun A l _ hsub => ?_
  rw [ncaDBPCheck_eq_true_iff A l hsub]
  simp [P]

/-- Binary-alphabet NCA DBP is in `NP`. -/
theorem ncaDBPBinary_mem_NP : NCADBPBinaryProblem ∈ NP encNFA := by
  let encTr := encPair encNat (encPair encNat encNat)
  let check2 : EncNFA × List (ℕ × ℕ × ℕ) → Bool := fun p =>
    decide (p.1.numAlpha = 2) && ncaDBPCheck p
  have hcheck2 : ComputableInPolyTime check2 (encWithEntries encNFA encTr) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq'
        (computableInPolyTime_encNFANumAlpha.comp (.fst _ _)) (.const 2)).prod
        computableInPolyTime_ncaDBPCheck)
  let P2 : EncNFA → Finset (ℕ × ℕ × ℕ) → Prop := fun A S =>
    A.numAlpha = 2 ∧
    ∃ hwf : A.WellFormed,
      let A' := A.toFinAutomaton hwf
      let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      D'.IsDeterministic ∧
        D'.omegaLanguage (coBuchiCond A'.accept) =
          A'.toPointedNA.omegaLanguage (coBuchiCond A'.accept)
  have hset : NCADBPBinaryProblem =
      {A | ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, t ∈ A.trans) ∧ P2 A S} := by
    ext A
    simp only [mem_ncaDBPBinaryProblem_iff, mem_ncaDBPProblem_iff, Set.mem_ofPred_eq, P2]
    constructor
    · rintro ⟨hα, hwf, hDBP⟩
      obtain ⟨D, hpr, hdet, hlang⟩ := PointedNA.isDBPOmega_iff.1 hDBP
      have hpr' := PointedNA.isPruning_iff.1 hpr
      classical
      let S : Finset (ℕ × ℕ × ℕ) :=
        A.trans.toFinset.filter fun t =>
          ∃ (hp : t.1 < A.numStates) (ha : t.2.1 < A.numAlpha) (hq : t.2.2 < A.numStates),
            (⟨t.2.2, hq⟩ : Fin A.numStates) ∈ D.step ⟨t.1, hp⟩ ⟨t.2.1, ha⟩
      refine ⟨S, fun t ht => List.mem_toFinset.1 (Finset.mem_filter.1 ht).1, hα, hwf, ?_⟩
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
      rw [hDeq]; exact ⟨hdet, hlang⟩
    · rintro ⟨S, hS, hα, hwf, hdet, hlang⟩
      let A' := A.toFinAutomaton hwf
      let D' : PointedNA (Fin A.numStates) (Fin A.numAlpha) :=
        PointedNA.mk A'.start fun p a => {q | (p.val, a.val, q.val) ∈ S}
      exact ⟨hα, hwf, PointedNA.isDBPOmega_iff.2 ⟨D',
        PointedNA.isPruning_iff.2 ⟨rfl, fun p a q hq =>
          (EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 (hS _ hq)⟩, hdet, hlang⟩⟩
  rw [hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (encγ := encTr)
    computableInPolyTime_encNFATrans hcheck2 fun A l _ hsub => ?_
  simp only [check2, Bool.and_eq_true, decide_eq_true_eq, ncaDBPCheck_eq_true_iff A l hsub, P2]
  simp


end Papers.arxiv_1811_00483
