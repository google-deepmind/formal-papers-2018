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

public import Papers.arxiv_1811_00483.Ambiguity
public import Papers.arxiv_1811_00483.BuchiPartialSafra
public import Papers.arxiv_1811_00483.CoBuchiDBPBinary
public import Papers.arxiv_1811_00483.CoBuchiWidthExp
public import Papers.arxiv_1811_00483.Examples
public import Papers.arxiv_1811_00483.MullerDBP
public import Papers.arxiv_1811_00483.RabinStreettDBP
public import Papers.arxiv_1811_00483.WidthExpTime

import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Cycle

/-!
# Concrete Non-Degenerate Witnesses Across All Sections

This module provides unconditional, non-degenerate joint-hypothesis witnesses (both positive and
negative) for every major automaton construction, width/simulation relation, and decision problem
formalized from Denis Kuperberg and Anirban Majumdar, *Computing the Width of Non-deterministic
Automata* (`arXiv:1811.00483`), verifying non-vacuity across Sections 3–8.

## Main results

* `witness_sec3_partialPowerset_and_det`: concrete width-2 NFA (`exWidth2NFA 2`) illustrating
  partial powerset GFG/DBP equivalence and incremental determinisation.
* `witness_sec4_width_ambiguity_trichotomy`: concrete witnesses for all three Section 4 regimes
  (width 1 / exp. ambiguous, unambiguous / high width, high width / exp. ambiguous).
* `witness_sec5_multipebble_sim`: concrete 2-pebble simulation witness via `width_le_iff_det_kSim`.
* `witness_sec6_gc_and_width_problems`: positive (`exRunGc`) and negative (`badUnivSafetyNFA`)
  witnesses inhabiting `GcProblem`, `WidthProblem`, `UnivSafetyWidthProblem`, and
  `WidthNoDupProblem`.
* `witness_sec7_coBuchi_breakpoint_and_dbp`: concrete coBüchi breakpoint and DBP yes/no witnesses.
* `witness_sec8_safra_and_omega_dbp`: concrete Safra DRA, $k$-Safra NRA, and Rabin/Streett/Muller
  DBP yes/no witnesses.
-/

public section

namespace Papers.arxiv_1811_00483

open Cslib Cslib.Complexity

/-- Section 3 witness: the concrete NFA `exWidth2NFA 2` (`ex:width2`) is not GFG, has exact
width 2, has a GFG and DBP 2-partial powerset recognizing the same language, and is determinised by
`incrementalDeterminise`. -/
theorem witness_sec3_partialPowerset_and_det :
    let A := exWidth2NFA 2 (by decide)
    A.width = 2 ∧
    ¬ A.IsGFG ∧
    (A.partialPowerset 2 (by decide)).IsGFG ∧
    (A.partialPowerset 2 (by decide)).IsDBP ∧
    (A.partialPowerset 2 (by decide)).language = A.language ∧
    A.incrementalDeterminiseWidth = 2 := by
  dsimp only
  let A := exWidth2NFA 2 (by decide)
  have hw : A.width = 2 := exWidth2NFA_width_eq_two (by decide)
  have hnotgfg : ¬ A.IsGFG := by
    intro hg
    have h1 := A.isGFG_iff_width_eq_one.1 hg
    omega
  have hgfg2 : (A.partialPowerset 2 (by decide)).IsGFG :=
    (A.width_le_iff_partialPowerset_isGFG (by decide)).1 hw.le
  have hdbp2 : (A.partialPowerset 2 (by decide)).IsDBP :=
    (FinAutomaton.isGFG_iff_isDBP _).1 hgfg2
  exact ⟨hw, hnotgfg, hgfg2, hdbp2, A.language_partialPowerset (by decide),
    (A.incrementalDeterminiseWidth_eq_width).trans hw⟩

/-- Section 4 witness: concrete automata witnessing all three regimes of the width vs. ambiguity
trade-off (`sec:ambig`). -/
theorem witness_sec4_width_ambiguity_trichotomy :
    (sec41NFA Bool).width = 1 ∧
    ¬ (sec41NFA Bool).IsPolynomiallyAmbiguous ∧
    (sec42NFA 3 (by decide)).IsUnambiguous ∧
    (sec42NFA 3 (by decide)).width = 4 ∧
    (sec43NFA 3 (by decide)).width = 3 ∧
    ¬ (sec43NFA 3 (by decide)).IsPolynomiallyAmbiguous :=
  ⟨sec41NFA_width_eq_one Bool,
   (sec41NFA_exp_not_poly Bool).2,
   sec42NFA_isUnambiguous (by decide),
   sec42NFA_width_eq_succ (by decide),
   sec43NFA_width_eq (by decide),
   (sec43NFA_exp_not_poly (by decide)).2⟩

/-- Section 5 witness: the deterministic incremental determinisation of `exWidth2NFA 2` is
2-simulated by `exWidth2NFA 2` (`lem:iNCAidth`), while 1-simulation fails. -/
theorem witness_sec5_multipebble_sim :
    let A := exWidth2NFA 2 (by decide)
    let D := A.incrementalDeterminise
    D.toPointedNA.IsDeterministic ∧
    D.language = A.language ∧
    KSim D A 2 ∧
    ¬ KSim D A 1 := by
  dsimp only
  let A := exWidth2NFA 2 (by decide)
  obtain ⟨_, hdet, hlang⟩ := A.incrementalDeterminise_spec
  have hw : A.width = 2 := exWidth2NFA_width_eq_two (by decide)
  have h2 : KSim A.incrementalDeterminise A 2 :=
    (width_le_iff_det_kSim A A.incrementalDeterminise hdet hlang 2).1 hw.le
  have hnot1 : ¬ KSim A.incrementalDeterminise A 1 := by
    intro h1
    have hle1 := (width_le_iff_det_kSim A A.incrementalDeterminise hdet hlang 1).2 h1
    omega
  exact ⟨hdet, hlang, h2, hnot1⟩

/-- Section 6 witness: the running-example combinatorial game `exRunGc` (`ex:run`) is a genuine
positive witness for `GcProblem`, `WidthProblem`, `UnivSafetyWidthProblem`, and
`WidthNoDupProblem`, while `(badUnivSafetyNFA, 1)` is a genuine negative witness. -/
theorem witness_sec6_gc_and_width_problems :
    exRunGc ∈ GcProblem ∧
    (gcToEncNFA exRunGc, exRunGc.numVars) ∈ WidthProblem ∧
    (gcToEncNFA exRunGc, exRunGc.numVars) ∈ UnivSafetyWidthProblem ∧
    (gcToEncNFA exRunGc, exRunGc.numVars) ∈ WidthNoDupProblem ∧
    (badUnivSafetyNFA, 1) ∉ WidthProblem ∧
    (badUnivSafetyNFA, 1) ∉ UnivSafetyWidthProblem := by
  have hex : exRunGc ∈ GcProblem := exRunGc_mem_GcProblem
  have hwf : exRunGc.WellFormed := exRunGc_wellFormed
  have hwin : GcPlayer0Wins exRunGc := (mem_gcProblem_iff.1 hex).2
  have hredW : (redAutomaton exRunGc).WidthLe exRunGc.numVars :=
    (gcPlayer0Wins_iff_redAutomaton_widthLe hwf).1 hwin
  have hredND : (redAutomaton exRunGc).WidthNoDupLe exRunGc.numVars :=
    (gcPlayer0Wins_iff_redAutomaton_widthNoDupLe hwf).1 hwin
  have hiso := gcToEncNFA_iso hwf
  have hwfE : (gcToEncNFA exRunGc).WellFormed := gcToEncNFA_wellFormed exRunGc
  have hsafe : ((gcToEncNFA exRunGc).toFinAutomaton hwfE).IsSafety :=
    hiso.isSafety_iff.1 (redAutomaton_isSafety exRunGc)
  have huniv : ((gcToEncNFA exRunGc).toFinAutomaton hwfE).IsUniversal :=
    hiso.isUniversal_iff.1 (redAutomaton_isUniversal exRunGc)
  have hW : ((gcToEncNFA exRunGc).toFinAutomaton hwfE).WidthLe exRunGc.numVars :=
    (hiso.widthLe_iff exRunGc.numVars).1 hredW
  have hND : ((gcToEncNFA exRunGc).toFinAutomaton hwfE).WidthNoDupLe exRunGc.numVars :=
    (hiso.widthNoDupLe_iff exRunGc.numVars).1 hredND
  have hmemW : (gcToEncNFA exRunGc, exRunGc.numVars) ∈ WidthProblem := by
    rw [mem_widthProblem_iff]
    exact ⟨hwfE, hW⟩
  have hmemU : (gcToEncNFA exRunGc, exRunGc.numVars) ∈ UnivSafetyWidthProblem := by
    rw [mem_univSafetyWidthProblem_iff]
    exact ⟨hwfE, hsafe, huniv, hW⟩
  have hmemND : (gcToEncNFA exRunGc, exRunGc.numVars) ∈ WidthNoDupProblem := by
    rw [mem_widthNoDupProblem_iff]
    exact ⟨hwfE, hND⟩
  have hbadW : (badUnivSafetyNFA, 1) ∉ WidthProblem := by
    rw [mem_widthProblem_iff]
    rintro ⟨_, hle⟩
    exact badUnivSafetyNFA_not_widthLe_one hle
  have hbadU : (badUnivSafetyNFA, 1) ∉ UnivSafetyWidthProblem := by
    rw [mem_univSafetyWidthProblem_iff]
    rintro ⟨_, _, _, hle⟩
    exact badUnivSafetyNFA_not_widthLe_one hle
  exact ⟨hex, hmemW, hmemU, hmemND, hbadW, hbadU⟩

/-- Section 7 witness: `nonDBPNCA` has at least 2 states, has a GFG partial breakpoint automaton
(`lem:breakpoint_k`) yet is not DBP (`nonDBPNCA ∉ NCADBPProblem`), whereas `trivDBPNCA` is in
`NCADBPProblem` and `NCADBPBinaryProblem`, and `EncNFA.triv 1` is in `NCADBPUnaryProblem`. -/
theorem witness_sec7_coBuchi_breakpoint_and_dbp :
    let A := nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed
    let k := Fintype.card (Fin nonDBPNCA.numStates)
    have hk : 1 ≤ k := by simp only [k, Fintype.card_fin]; exact nonDBPNCA_wellFormed.numStates_pos
    2 ≤ k ∧
    (partialBreakpoint A hk).toPointedNA.omegaLanguage
        (coBuchiCond (partialBreakpoint A hk).accept) =
      A.toPointedNA.omegaLanguage (coBuchiCond A.accept) ∧
    (partialBreakpoint A hk).toPointedNA.IsGFGOmega
        (coBuchiCond (partialBreakpoint A hk).accept) ∧
    trivDBPNCA ∈ NCADBPProblem ∧
    trivDBPNCA ∈ NCADBPBinaryProblem ∧
    nonDBPNCA ∉ NCADBPProblem ∧
    EncNFA.triv 1 ∈ NCADBPUnaryProblem := by
  dsimp only
  let A := nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed
  let k := Fintype.card (Fin nonDBPNCA.numStates)
  have hk : 1 ≤ k := by simp only [k, Fintype.card_fin]; exact nonDBPNCA_wellFormed.numStates_pos
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hle1 : nonDBPNCA.numStates ≤ 1 := by
      have : k ≤ 1 := by omega
      simpa only [k, Fintype.card_fin] using this
    have hdet : A.toPointedNA.IsDeterministic :=
      PointedNA.isDeterministic_iff.2 fun _ _ q₁ _ q₂ _ => Fin.ext (by omega)
    exact nonDBPNCA_not_isDBPOmega_coBuchi (hdet.isDBPOmega _)
  have hle : A.toPointedNA.WidthInfLe (coBuchiCond A.accept) k :=
    PointedNA.widthInfLe_card A.toPointedNA (coBuchiCond A.accept)
  have hgfg := (widthInfLe_coBuchi_iff_partialBreakpoint_isGFG A hk).1 hle
  have hunary : EncNFA.triv 1 ∈ NCADBPUnaryProblem := by
    rw [mem_ncaDBPUnaryProblem_iff, mem_ncaDBPProblem_iff]
    exact ⟨EncNFA.triv_numAlpha 1, EncNFA.triv_wellFormed Nat.zero_lt_one,
      (EncNFA.triv_det_and_universal Nat.zero_lt_one).1.isDBPOmega _⟩
  exact ⟨hk2, omegaLanguage_partialBreakpoint A hk, hgfg,
    trivDBPNCA_mem_ncaDBPProblem,
    mem_ncaDBPBinaryProblem_iff.2 ⟨trivDBPNCA_numAlpha, trivDBPNCA_mem_ncaDBPProblem⟩,
    nonDBPNCA_not_mem_ncaDBPProblem, hunary⟩

/-- Section 8 witness: Safra determinisation (`thm:Safra`) and $k$-Safra partial construction
(`main.tex:1911`) on the multi-state Büchi automaton `nonDBPNCA`, plus concrete positive and
negative witnesses for `RabinDBPProblem`, `StreettDBPProblem`, and `MullerDBPProblem`
(`main.tex:1936`). -/
theorem witness_sec8_safra_and_omega_dbp :
    let A := nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed
    let k := Fintype.card (Fin nonDBPNCA.numStates)
    have hk : 1 ≤ k := by simp only [k, Fintype.card_fin]; exact nonDBPNCA_wellFormed.numStates_pos
    (safraDRA A).IsTotalDeterministic ∧
    (safraDRA A).omegaLanguage (safraRabinCond (Fin nonDBPNCA.numStates) k) =
      A.toPointedNA.omegaLanguage (buchiCond A.accept) ∧
    (partialSafra A hk).omegaLanguage
        (partialSafraRabinCond (Fin nonDBPNCA.numStates) k k) =
      A.toPointedNA.omegaLanguage (buchiCond A.accept) ∧
    (partialSafra A hk).IsGFGOmega
        (partialSafraRabinCond (Fin nonDBPNCA.numStates) k k) ∧
    encRabinOfNCA trivDBPNCA ∈ RabinDBPProblem ∧
    encRabinOfNCA nonDBPNCA ∉ RabinDBPProblem ∧
    encStreettOfNCA trivDBPNCA ∈ StreettDBPProblem ∧
    encStreettOfNCA nonDBPNCA ∉ StreettDBPProblem ∧
    encMullerOfGraph { vertices := [0, 1], edges := [(0, 1), (1, 0)] } ∈ MullerDBPProblem ∧
    encMullerOfGraph { vertices := [0, 1], edges := [(0, 1)] } ∉ MullerDBPProblem := by
  dsimp only
  let A := nonDBPNCA.toFinAutomaton nonDBPNCA_wellFormed
  let k := Fintype.card (Fin nonDBPNCA.numStates)
  have hk : 1 ≤ k := by simp only [k, Fintype.card_fin]; exact nonDBPNCA_wellFormed.numStates_pos
  have hle : A.toPointedNA.WidthInfLe (buchiCond A.accept) k :=
    PointedNA.widthInfLe_card A.toPointedNA (buchiCond A.accept)
  have hgfg := (widthInfLe_buchi_iff_partialSafra_isGFG A hk).1 hle
  have hRpos : encRabinOfNCA trivDBPNCA ∈ RabinDBPProblem :=
    (encRabinOfNCA_mem_rabinDBPProblem_iff trivDBPNCA).2 trivDBPNCA_mem_ncaDBPProblem
  have hRneg : encRabinOfNCA nonDBPNCA ∉ RabinDBPProblem := fun h =>
    nonDBPNCA_not_mem_ncaDBPProblem ((encRabinOfNCA_mem_rabinDBPProblem_iff nonDBPNCA).1 h)
  have hSpos : encStreettOfNCA trivDBPNCA ∈ StreettDBPProblem :=
    (encStreettOfNCA_mem_streettDBPProblem_iff trivDBPNCA).2 trivDBPNCA_mem_ncaDBPProblem
  have hSneg : encStreettOfNCA nonDBPNCA ∉ StreettDBPProblem := fun h =>
    nonDBPNCA_not_mem_ncaDBPProblem ((encStreettOfNCA_mem_streettDBPProblem_iff nonDBPNCA).1 h)
  have hMpos : encMullerOfGraph { vertices := [0, 1], edges := [(0, 1), (1, 0)] } ∈
      MullerDBPProblem := by
    rw [encMullerOfGraph_mem_mullerDBPProblem_iff]
    refine ⟨[0, 1], by decide, fun v => by simp, by decide, ?_⟩
    rw [Cycle.chain_coe_iff_isChain_append_take_one]
    decide
  have hMneg : encMullerOfGraph { vertices := [0, 1], edges := [(0, 1)] } ∉ MullerDBPProblem := by
    rw [encMullerOfGraph_mem_mullerDBPProblem_iff]
    rintro ⟨p, hnd, hmem, _, hch⟩
    rw [Cycle.chain_coe_iff_isChain_append_take_one] at hch
    have h0 : 0 ∈ p := (hmem 0).2 (by simp)
    have h1 : 1 ∈ p := (hmem 1).2 (by simp)
    have hsub : ∀ x ∈ p, x = 0 ∨ x = 1 := fun x hx => by
      have := (hmem x).1 hx; simpa using this
    have hlen : p.length = 2 := by
      have hfin : p.toFinset = {0, 1} := by
        ext x; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hsub x, fun hx => hx.elim (fun h => h ▸ h0) (fun h => h ▸ h1)⟩
      rw [← List.toFinset_card_of_nodup hnd, hfin]; decide
    rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    rcases hsub a List.mem_cons_self with rfl | rfl <;>
    rcases hsub b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
    · simp at hnd
    · simp at hch
    · simp at hch
    · simp at hnd
  exact ⟨safraDRA_isTotalDeterministic A, omegaLanguage_safraDRA A,
    omegaLanguage_partialSafra A hk, hgfg,
    hRpos, hRneg, hSpos, hSneg, hMpos, hMneg⟩

end Papers.arxiv_1811_00483
