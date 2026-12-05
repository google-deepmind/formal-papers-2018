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

public import Papers.arxiv_1811_00483.CombinatorialGame
public import CslibFrontier.Computability.Complexity.Reduction

import Papers.arxiv_1811_00483.CombinatorialGameSim
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Complexity.Classes.Alternation.SpaceGame
import CslibFrontier.Computability.Complexity.CookLevin.Clauses
import CslibFrontier.Computability.Complexity.CookLevin.Encoding
import CslibFrontier.Computability.Complexity.CookLevin.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Window
import CslibFrontier.Computability.Machines.Turing.MultiTape.Feature
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EXPTIME-Completeness of the Combinatorial Game `Gc` (Section 6.1)

Proves unconditionally under standard Lean axioms that the Stockmeyer–Chandra combinatorial
game `Gc` (Section 6.1 of Kuperberg–Majumdar, `arXiv:1811.00483`, originally Stockmeyer–Chandra
1979) is `EXP`-complete (`PolyTimeComplete @EXP encGcInstance GcProblem`).

## Main results

* `Papers.arxiv_1811_00483.gcProblem_expHard`: `PolyTimeHard @EXP encGcInstance GcProblem`.
* `Papers.arxiv_1811_00483.gcProblem_expComplete`:
  `PolyTimeComplete @EXP encGcInstance GcProblem`.
-/

public section

namespace Papers.arxiv_1811_00483

open Turing Turing.MultiTapeTM Turing.MultiTapeATM Cslib.Complexity Cslib.Complexity.CookLevin
open Cslib.Logic.PL GcSim

section Correctness

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

private theorem agreesSlot_iff_sim (atm : MultiTapeATM k Bool State) (slot : Bool)
    (u : List Bool) (S : ℕ) {α : Fin (atmToGc atm u S).numVars → Bool}
    {c : Cfg k Bool State u} (hA : AgreesSlot atm slot u S α c) :
    ∀ φ, (φ ∈ Feature.basic u.length S ∨ (∃ i s, φ = .read i s) ∨
      (∃ s, φ = .inRead s) ∨ (∃ y, φ = .sit y)) →
      (gcToSimAssign atm u S α (.inl (slot, φ)) = true ↔ φ.Holds c) := by
  intro φ hφ
  let I := atmToGc atm u S
  have hltF : featureIndex φ < featureBound k State u.length S := by
    rcases hφ with h | ⟨i, s, rfl⟩ | ⟨s, rfl⟩ | ⟨y, rfl⟩
    · exact featureIndex_lt_bound_basic h
    · exact featureIndex_lt_bound_read i s
    · exact featureIndex_lt_bound_inRead s
    · exact featureIndex_lt_bound_sit y
  have hF0 : featureBound k State u.length S < I.numVars0 := by
    rw [atmToGc_numVars0]; omega
  have hF1 : featureBound k State u.length S < I.numVars1 := by
    rw [atmToGc_numVars1]; omega
  have hnv : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
  have hlt : (if slot then I.numVars0 else 0) + featureIndex φ < I.numVars := by
    cases slot <;> simp <;> omega
  have heq : gcToSimAssign atm u S α (.inl (slot, φ)) =
      α ⟨(if slot then I.numVars0 else 0) + featureIndex φ, hlt⟩ := by
    cases slot with
    | false =>
      have h' : featureIndex φ < I.numVars := by simpa using hlt
      simp only [gcToSimAssign, I, h', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, zero_add]
    | true =>
      have h' : I.numVars0 + featureIndex φ < I.numVars := by simpa using hlt
      simp only [gcToSimAssign, I, h', ↓reduceDIte, ↓reduceIte]
  rw [heq]
  rcases hφ with h | ⟨i, s, rfl⟩ | ⟨s, rfl⟩ | ⟨y, rfl⟩
  · exact hA.1 φ h hlt
  · exact hA.2.1 i s hlt
  · exact hA.2.2.1 s hlt
  · exact hA.2.2.2 y hlt

private theorem exists_validMove_true (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ)
    {α : Fin (atmToGc atm u S).numVars → Bool} {c c' : Cfg k Bool State u} (b₁ : Bool)
    (hA0 : AgreesSlot atm false u S α c)
    (hb : ∀ i, |c.workTapePos i| ≤ S)
    (hb' : ∀ i, |c'.workTapePos i| ≤ S)
    (hnot_acc : ¬ (c.state = none ∧ c.output = [true]))
    (htrans :
      (c.state = none → c' = c) ∧
      (∀ q, c.state = some q → atm.universal q = false → c' = c) ∧
      (∀ q, c.state = some q → atm.universal q = true → c' = atm.next b₁ c)) :
    ∃ α', (atmToGc atm u S).validMove true α α' ∧ AgreesSlot atm true u S α' c' := by
  classical
  let I := atmToGc atm u S
  let F := featureBound k State u.length S
  let W := clauseWidthBound k State u.length S
  let p1 := phi1 atm u S
  have hF_lt_n0 : F < I.numVars0 := by rw [atmToGc_numVars0]; omega
  have hF_lt_n1 : F < I.numVars1 := by rw [atmToGc_numVars1]; omega
  let σ : SimVar k State → Bool := fun v =>
    match v with
    | .inl (false, φ) => gcToSimAssign atm u S α (.inl (false, φ))
    | .inr false => gcToSimAssign atm u S α (.inr false)
    | .inl (true, φ) => decide (φ.Holds c')
    | .inr true => b₁
  have hσ_c0 : ∀ φ, (φ ∈ Feature.basic u.length S ∨ (∃ i s, φ = .read i s) ∨
      (∃ s, φ = .inRead s) ∨ (∃ y, φ = .sit y)) →
      (σ (.inl (false, φ)) = true ↔ φ.Holds c) :=
    agreesSlot_iff_sim atm false u S hA0
  have hσ_c1 : ∀ φ, σ (.inl (true, φ)) = true ↔ φ.Holds c' := by intro φ; simp [σ]
  have hphi1 : p1.eval σ = true := by
    have ⟨hwf1, hwf2, hwf3, hwf4⟩ := eval_wf_of_holds true u S hb' hσ_c1
    simp only [p1, phi1, CNF.eval_append, Bool.and_eq_true, hwf1, hwf2, hwf3, hwf4, true_and]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true']
      by_cases hs : c.state = none
      · right
        have hout : c.output ≠ [true] := fun ho => hnot_acc ⟨hs, ho⟩
        have hno : ¬ (Feature.out (.one true) : Feature k State).Holds c := by
          simp only [Feature.Holds]; intro h; exact hout (OutView.ofList_eq_one_iff.1 h)
        exact Bool.eq_false_iff.2 ((hσ_c0 _ (Or.inl (Feature.out_mem_basic _))).not.2 hno)
      · left
        exact Bool.eq_false_iff.2 ((hσ_c0 _ (Or.inl (Feature.state_mem_basic _))).not.2 hs)
    · simp only [copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true']
      intro φ hφ
      by_cases hs : σ (.inl (false, .state none)) = true
      · have hcn : c.state = none := (hσ_c0 _ (Or.inl (Feature.state_mem_basic _))).1 hs
        by_cases hφ0 : σ (.inl (false, φ)) = true
        · right; right; rw [hσ_c1, htrans.1 hcn]; exact (hσ_c0 φ (Or.inl hφ)).1 hφ0
        · right; left; exact Bool.eq_false_iff.2 hφ0
      · left; exact Bool.eq_false_iff.2 hs
    · simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, copySim,
        CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true']
      intro q hq φ hφ
      by_cases hs : σ (.inl (false, .state (some q))) = true
      · have hcq : c.state = some q := (hσ_c0 _ (Or.inl (Feature.state_mem_basic _))).1 hs
        by_cases hφ0 : σ (.inl (false, φ)) = true
        · right; right; rw [hσ_c1, htrans.2.1 q hcq hq]; exact (hσ_c0 φ (Or.inl hφ)).1 hφ0
        · right; left; exact Bool.eq_false_iff.2 hφ0
      · left; exact Bool.eq_false_iff.2 hs
    · simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, beq_iff_eq, CNF.eval_append,
        Bool.and_eq_true]
      intro q hq
      have hstep_ok : ∀ (coin : Bool),
          (stepSim false true (atm.toPTM.withCoin coin).toTM q coin u.length S).eval σ = true := by
        intro coin
        simp only [stepSim, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
          Clause.eval_cons, Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true',
          Clause.eval_impLits, List.forall_mem_map]
        intro φ hφ t ht
        by_cases hs : σ (.inl (false, .state (some q))) = true
        · have hcq : c.state = some q := (hσ_c0 _ (Or.inl (Feature.state_mem_basic _))).1 hs
          by_cases hcoin : b₁ = coin
          · right; right
            intro hterm
            rw [hσ_c1, htrans.2.2 q hcq hq, hcoin]
            change φ.Holds ((atm.toPTM.withCoin coin).toTM.step c)
            exact (Feature.holds_step_iff_exists_stepTerms _ rfl hb hφ).2 ⟨t, ht, fun l hl => by
              have hlt := hterm l hl
              rcases Feature.mem_basic_of_mem_stepTerms _ hφ ht hl with hlb | ⟨y, hy⟩
              · rw [← hσ_c0 l.1 (Or.inl hlb), hlt]
              · rw [hy] at hlt ⊢
                simpa [hlt] using (hσ_c0 (.sit y) (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))).1 hlt⟩
          · right; left
            cases b₁ <;> cases coin <;> simp_all [σ]
        · left; exact Bool.eq_false_iff.2 hs
      exact ⟨hstep_ok false, hstep_ok true⟩
  let τ := p1.to3CNFAssignment σ
  have hτ : p1.to3CNF.eval τ = true := CNF.eval_to3CNF_to3CNFAssignment hphi1
  let α' : Fin I.numVars → Bool := fun idx =>
    if idx.val < I.numVars0 then α idx
    else if idx.val < I.numVars0 + F then
      if h : ∃ φ : Feature k State, featureIndex φ = idx.val - I.numVars0 then
        decide (h.choose.Holds c')
      else false
    else if idx.val = I.numVars0 + F then b₁
    else if idx.val < I.numVars0 + I.numVars1 then
      let off := idx.val - (I.numVars0 + F + 1)
      τ (.inr (off / W, off % W))
    else true
  have hnum1 : I.numVars1 = F + 1 + p1.length * W := atmToGc_numVars1 atm u S
  have hα'_turn : α' I.turnVar = true := by
    have h1 : ¬ I.turnVar.val < I.numVars0 := by rw [GcInstance.turnVar_val]; omega
    have h2 : ¬ I.turnVar.val < I.numVars0 + F := by rw [GcInstance.turnVar_val]; omega
    have h3 : I.turnVar.val ≠ I.numVars0 + F := by rw [GcInstance.turnVar_val]; omega
    have h4 : ¬ I.turnVar.val < I.numVars0 + I.numVars1 := by rw [GcInstance.turnVar_val]; omega
    simp only [α', h1, h2, h3, h4, ↓reduceIte]
  have hα'_x0 : ∀ i : Fin I.numVars, i.val < I.numVars0 → α' i = α i := by
    intro i hi; simp [α', hi]
  have hα'_feat1 : ∀ φ, featureIndex φ < F →
      ∀ h : I.numVars0 + featureIndex φ < I.numVars,
      α' ⟨I.numVars0 + featureIndex φ, h⟩ = decide (φ.Holds c') := by
    intro φ hφ h
    have h1 : ¬ I.numVars0 + featureIndex φ < I.numVars0 := by omega
    have h2 : I.numVars0 + featureIndex φ < I.numVars0 + F := by omega
    have hex : ∃ ψ : Feature k State, featureIndex ψ = (I.numVars0 + featureIndex φ) - I.numVars0 :=
      ⟨φ, by omega⟩
    simp only [α', h1, ↓reduceIte, h2, hex, ↓reduceDIte]
    have heq : hex.choose = φ := featureIndex_injective (by rw [hex.choose_spec]; omega)
    rw [heq]
  have hα'_map1 : ∀ (v : SimVar k State ⊕ (ℕ × ℕ)),
      (match v with
        | .inl x => SimVarInWindow u.length S x
        | .inr (i, j) => i < p1.length ∧ j < W) →
      ∀ h : simVarToGcNat F I.numVars0 W (I.numVars0 + F + 1) v < I.numVars,
      α' ⟨simVarToGcNat F I.numVars0 W (I.numVars0 + F + 1) v, h⟩ = τ v := by
    intro v hv h
    cases v with
    | inl x =>
      rcases x with ⟨(_ | _), φ⟩ | (_ | _)
      · have hlt : featureIndex φ < I.numVars0 := lt_trans hv hF_lt_n0
        dsimp only [simVarToGcNat] at h ⊢
        simp only [τ, CNF.to3CNFAssignment_inl, σ, gcToSimAssign]
        rw [hα'_x0 ⟨featureIndex φ, h⟩ hlt, dite_eq_left_of_eq_true (eq_true h)]
      · simp only [simVarToGcNat, τ, CNF.to3CNFAssignment_inl, σ]
        exact hα'_feat1 φ hv h
      · dsimp only [simVarToGcNat] at h ⊢
        simp only [τ, CNF.to3CNFAssignment_inl, σ, gcToSimAssign]
        rw [hα'_x0 ⟨F, h⟩ hF_lt_n0, dite_eq_left_of_eq_true (eq_true h)]
      · simp only [simVarToGcNat, τ, CNF.to3CNFAssignment_inl, σ]
        have h1 : ¬ I.numVars0 + F < I.numVars0 := by omega
        have h2 : ¬ I.numVars0 + F < I.numVars0 + F := by omega
        simp only [α', h1, h2, ↓reduceIte]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      have hi : i + 1 ≤ p1.length := hv.1
      have hj : j < W := hv.2
      have hmul : i * W + j < p1.length * W :=
        calc i * W + j < i * W + W := Nat.add_lt_add_left hj _
        _ = (i + 1) * W := by rw [Nat.succ_mul]
        _ ≤ p1.length * W := Nat.mul_le_mul_right W hi
      have hWpos : 0 < W := by simp [W, clauseWidthBound_eq]
      have h1 : ¬ I.numVars0 + F + 1 + i * W + j < I.numVars0 := by omega
      have h2 : ¬ I.numVars0 + F + 1 + i * W + j < I.numVars0 + F := by omega
      have h3 : I.numVars0 + F + 1 + i * W + j ≠ I.numVars0 + F := by omega
      have h4 : I.numVars0 + F + 1 + i * W + j < I.numVars0 + I.numVars1 := by omega
      have hoff : I.numVars0 + F + 1 + i * W + j - (I.numVars0 + F + 1) = j + W * i := by
        rw [Nat.mul_comm]; omega
      have hdiv : (j + W * i) / W = i := by
        rw [Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (j + W * i) % W = j := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      simp only [simVarToGcNat, α', h1, h2, h3, h4, ↓reduceIte, hoff, hdiv, hmod]
  refine ⟨α', ?_, ?_⟩
  · rw [GcInstance.validMove_true_iff]
    refine ⟨hα'_turn, hα'_x0, ?_⟩
    rw [GcInstance.evalFormula_eq_true_iff]
    intro cl hcl
    rw [atmToGc_clauses] at hcl
    simp only [List.mem_append, List.mem_map] at hcl
    rcases hcl with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      rw [evalClause_padTo4
        (by rw [Clause.length_relabel]; exact CNF.length_le_three_of_mem_to3CNF hd')]
      left
      exact (evalLit_turnVar_eq I α' true).2 hα'_turn
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      rw [evalClause_padTo4
        (by rw [Clause.length_relabel]; exact CNF.length_le_three_of_mem_to3CNF hd')]
      right
      have hd't := (CNF.eval_eq_true_iff ..).1 hτ d' hd'
      rw [Clause.eval_eq_true_iff] at hd't
      obtain ⟨l', hl', hlev⟩ := hd't
      refine ⟨(simVarToGcNat F I.numVars0 W (I.numVars0 + F + 1) l'.1, l'.2),
        List.mem_map_of_mem hl', ?_⟩
      have hvb := var_mem_to3CNF_bound (clauses_bound_phi atm u S).2 hd' hl'
      have hlt : simVarToGcNat F I.numVars0 W (I.numVars0 + F + 1) l'.1 < I.numVars := by
        have hnv : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
        rw [hnv]
        cases hlv : l'.1 with
        | inl v =>
          rw [hlv] at hvb
          rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
            simp only [simVarToGcNat, SimVarInWindow] at hvb ⊢ <;> omega
        | inr ij =>
          rcases ij with ⟨i, j⟩
          rw [hlv] at hvb
          have hi : i + 1 ≤ p1.length := hvb.1
          have hj : j < W := hvb.2
          have : i * W + j < p1.length * W :=
            calc i * W + j < i * W + W := Nat.add_lt_add_left hj _
            _ = (i + 1) * W := by rw [Nat.succ_mul]
            _ ≤ p1.length * W := Nat.mul_le_mul_right W hi
          simp only [simVarToGcNat]
          omega
      rw [GcInstance.evalLit_eq_true_of_lt (I := I) hlt, hα'_map1 l'.1 hvb hlt]
      simpa [Literal.eval] using hlev
  · refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
    · change α' ⟨I.numVars0 + featureIndex φ, _⟩ = true ↔ _
      rw [hα'_feat1 φ (featureIndex_lt_bound_basic hφ)]; exact decide_eq_true_iff
    · change α' ⟨I.numVars0 + featureIndex (.read i s), _⟩ = true ↔ _
      rw [hα'_feat1 _ (featureIndex_lt_bound_read i s)]; exact decide_eq_true_iff
    · change α' ⟨I.numVars0 + featureIndex (.inRead s), _⟩ = true ↔ _
      rw [hα'_feat1 _ (featureIndex_lt_bound_inRead s)]; exact decide_eq_true_iff
    · change α' ⟨I.numVars0 + featureIndex (.sit y), _⟩ = true ↔ _
      rw [hα'_feat1 _ (featureIndex_lt_bound_sit y)]; exact decide_eq_true_iff

private theorem exists_validMove_false (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ)
    {α : Fin (atmToGc atm u S).numVars → Bool} {c c' : Cfg k Bool State u} (b₀ : Bool)
    (hA1 : AgreesSlot atm true u S α c)
    (hb : ∀ i, |c.workTapePos i| ≤ S)
    (hb' : ∀ i, |c'.workTapePos i| ≤ S)
    (hnot_rej : ¬ (c.state = none ∧ c.output ≠ [true]))
    (htrans :
      (c.state = none → c' = c) ∧
      (∀ q, c.state = some q → atm.universal q = true → c' = c) ∧
      (∀ q, c.state = some q → atm.universal q = false → c' = atm.next b₀ c)) :
    ∃ α', (atmToGc atm u S).validMove false α α' ∧ AgreesSlot atm false u S α' c' := by
  classical
  let I := atmToGc atm u S
  let F := featureBound k State u.length S
  let W := clauseWidthBound k State u.length S
  let p0 := phi0 atm u S
  have hF_lt_n0 : F < I.numVars0 := by rw [atmToGc_numVars0]; omega
  have hF_lt_n1 : F < I.numVars1 := by rw [atmToGc_numVars1]; omega
  let σ : SimVar k State → Bool := fun v =>
    match v with
    | .inl (true, φ) => gcToSimAssign atm u S α (.inl (true, φ))
    | .inr true => gcToSimAssign atm u S α (.inr true)
    | .inl (false, φ) => decide (φ.Holds c')
    | .inr false => b₀
  have hσ_c1 : ∀ φ, (φ ∈ Feature.basic u.length S ∨ (∃ i s, φ = .read i s) ∨
      (∃ s, φ = .inRead s) ∨ (∃ y, φ = .sit y)) →
      (σ (.inl (true, φ)) = true ↔ φ.Holds c) :=
    agreesSlot_iff_sim atm true u S hA1
  have hσ_c0 : ∀ φ, σ (.inl (false, φ)) = true ↔ φ.Holds c' := by intro φ; simp [σ]
  have hphi0 : p0.eval σ = true := by
    have ⟨hwf1, hwf2, hwf3, hwf4⟩ := eval_wf_of_holds false u S hb' hσ_c0
    simp only [p0, phi0, CNF.eval_append, Bool.and_eq_true, hwf1, hwf2, hwf3, hwf4, true_and]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true']
      by_cases hs : c.state = none
      · right
        have hout : c.output = [true] := by_contra fun hne => hnot_rej ⟨hs, hne⟩
        exact (hσ_c1 _ (Or.inl (Feature.out_mem_basic _))).2
          (by simp [Feature.Holds, hout, OutView.ofList])
      · left
        exact Bool.eq_false_iff.2 ((hσ_c1 _ (Or.inl (Feature.state_mem_basic _))).not.2 hs)
    · simp only [copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil,
        Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true']
      intro φ hφ
      by_cases hs : σ (.inl (true, .state none)) = true
      · have hcn : c.state = none := (hσ_c1 _ (Or.inl (Feature.state_mem_basic _))).1 hs
        by_cases hφ1 : σ (.inl (true, φ)) = true
        · right; right; rw [hσ_c0, htrans.1 hcn]; exact (hσ_c1 φ (Or.inl hφ)).1 hφ1
        · right; left; exact Bool.eq_false_iff.2 hφ1
      · left; exact Bool.eq_false_iff.2 hs
    · simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, copySim,
        CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true']
      intro q hq φ hφ
      by_cases hs : σ (.inl (true, .state (some q))) = true
      · have hcq : c.state = some q := (hσ_c1 _ (Or.inl (Feature.state_mem_basic _))).1 hs
        by_cases hφ1 : σ (.inl (true, φ)) = true
        · right; right; rw [hσ_c0, htrans.2.1 q hcq hq]; exact (hσ_c1 φ (Or.inl hφ)).1 hφ1
        · right; left; exact Bool.eq_false_iff.2 hφ1
      · left; exact Bool.eq_false_iff.2 hs
    · simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, beq_iff_eq, CNF.eval_append,
        Bool.and_eq_true]
      intro q hq
      have hstep_ok : ∀ (coin : Bool),
          (stepSim true false (atm.toPTM.withCoin coin).toTM q coin u.length S).eval σ = true := by
        intro coin
        simp only [stepSim, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
          Clause.eval_cons, Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true',
          Clause.eval_impLits, List.forall_mem_map]
        intro φ hφ t ht
        by_cases hs : σ (.inl (true, .state (some q))) = true
        · have hcq : c.state = some q := (hσ_c1 _ (Or.inl (Feature.state_mem_basic _))).1 hs
          by_cases hcoin : b₀ = coin
          · right; right
            intro hterm
            rw [hσ_c0, htrans.2.2 q hcq hq, hcoin]
            change φ.Holds ((atm.toPTM.withCoin coin).toTM.step c)
            exact (Feature.holds_step_iff_exists_stepTerms _ rfl hb hφ).2 ⟨t, ht, fun l hl => by
              have hlt := hterm l hl
              rcases Feature.mem_basic_of_mem_stepTerms _ hφ ht hl with hlb | ⟨y, hy⟩
              · rw [← hσ_c1 l.1 (Or.inl hlb), hlt]
              · rw [hy] at hlt ⊢
                simpa [hlt] using (hσ_c1 (.sit y) (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))).1 hlt⟩
          · right; left
            cases b₀ <;> cases coin <;> simp_all [σ]
        · left; exact Bool.eq_false_iff.2 hs
      exact ⟨hstep_ok false, hstep_ok true⟩
  let τ := p0.to3CNFAssignment σ
  have hτ : p0.to3CNF.eval τ = true := CNF.eval_to3CNF_to3CNFAssignment hphi0
  let α' : Fin I.numVars → Bool := fun idx =>
    if idx.val < F then
      if h : ∃ φ : Feature k State, featureIndex φ = idx.val then
        decide (h.choose.Holds c')
      else false
    else if idx.val = F then b₀
    else if idx.val < I.numVars0 then
      let off := idx.val - (F + 1)
      τ (.inr (off / W, off % W))
    else if idx.val < I.numVars0 + I.numVars1 then α idx
    else false
  have hnum0 : I.numVars0 = F + 1 + p0.length * W := atmToGc_numVars0 atm u S
  have hα'_turn : α' I.turnVar = false := by
    have h1 : ¬ I.turnVar.val < F := by rw [GcInstance.turnVar_val]; omega
    have h2 : I.turnVar.val ≠ F := by rw [GcInstance.turnVar_val]; omega
    have h3 : ¬ I.turnVar.val < I.numVars0 := by rw [GcInstance.turnVar_val]; omega
    have h4 : ¬ I.turnVar.val < I.numVars0 + I.numVars1 := by rw [GcInstance.turnVar_val]; omega
    simp only [α', h1, h2, h3, h4, ↓reduceIte]
  have hα'_x1 : ∀ i : Fin I.numVars, I.numVars0 ≤ i.val →
      i.val < I.numVars0 + I.numVars1 → α' i = α i := by
    intro i hge hlt
    have h1 : ¬ i.val < F := by omega
    have h2 : i.val ≠ F := by omega
    have h3 : ¬ i.val < I.numVars0 := by omega
    simp [α', h1, h2, h3, hlt]
  have hα'_feat0 : ∀ φ, featureIndex φ < F →
      ∀ h : featureIndex φ < I.numVars,
      α' ⟨featureIndex φ, h⟩ = decide (φ.Holds c') := by
    intro φ hφ h
    have hex : ∃ ψ : Feature k State, featureIndex ψ = featureIndex φ := ⟨φ, rfl⟩
    simp only [α', hφ, ↓reduceIte, hex, ↓reduceDIte]
    have heq : hex.choose = φ := featureIndex_injective hex.choose_spec
    rw [heq]
  have hα'_map0 : ∀ (v : SimVar k State ⊕ (ℕ × ℕ)),
      (match v with
        | .inl x => SimVarInWindow u.length S x
        | .inr (i, j) => i < p0.length ∧ j < W) →
      ∀ h : simVarToGcNat F I.numVars0 W (F + 1) v < I.numVars,
      α' ⟨simVarToGcNat F I.numVars0 W (F + 1) v, h⟩ = τ v := by
    intro v hv h
    cases v with
    | inl x =>
      rcases x with ⟨(_ | _), φ⟩ | (_ | _)
      · simp only [simVarToGcNat, τ, CNF.to3CNFAssignment_inl, σ]
        exact hα'_feat0 φ hv h
      · have hge : I.numVars0 ≤ I.numVars0 + featureIndex φ := by omega
        have hlt : I.numVars0 + featureIndex φ < I.numVars0 + I.numVars1 := by
          have : featureIndex φ < F := hv; omega
        dsimp only [simVarToGcNat] at h ⊢
        simp only [τ, CNF.to3CNFAssignment_inl, σ, gcToSimAssign]
        rw [hα'_x1 ⟨I.numVars0 + featureIndex φ, h⟩ hge hlt, dite_eq_left_of_eq_true (eq_true h)]
      · simp only [simVarToGcNat, τ, CNF.to3CNFAssignment_inl, σ]
        have h1 : ¬ F < F := by omega
        simp only [α', h1, ↓reduceIte]
      · have hge : I.numVars0 ≤ I.numVars0 + F := by omega
        have hlt : I.numVars0 + F < I.numVars0 + I.numVars1 := by omega
        dsimp only [simVarToGcNat] at h ⊢
        simp only [τ, CNF.to3CNFAssignment_inl, σ, gcToSimAssign]
        rw [hα'_x1 ⟨I.numVars0 + F, h⟩ hge hlt, dite_eq_left_of_eq_true (eq_true h)]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      have hi : i + 1 ≤ p0.length := hv.1
      have hj : j < W := hv.2
      have hmul : i * W + j < p0.length * W :=
        calc i * W + j < i * W + W := Nat.add_lt_add_left hj _
        _ = (i + 1) * W := by rw [Nat.succ_mul]
        _ ≤ p0.length * W := Nat.mul_le_mul_right W hi
      have hWpos : 0 < W := by simp [W, clauseWidthBound_eq]
      have h1 : ¬ F + 1 + i * W + j < F := by omega
      have h2 : F + 1 + i * W + j ≠ F := by omega
      have h3 : F + 1 + i * W + j < I.numVars0 := by omega
      have hoff : F + 1 + i * W + j - (F + 1) = j + W * i := by rw [Nat.mul_comm]; omega
      have hdiv : (j + W * i) / W = i := by
        rw [Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (j + W * i) % W = j := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      simp only [simVarToGcNat, α', h1, h2, h3, ↓reduceIte, hoff, hdiv, hmod]
  refine ⟨α', ?_, ?_⟩
  · rw [GcInstance.validMove_false_iff]
    refine ⟨hα'_turn, hα'_x1, ?_⟩
    rw [GcInstance.evalFormula_eq_true_iff]
    intro cl hcl
    rw [atmToGc_clauses] at hcl
    simp only [List.mem_append, List.mem_map] at hcl
    rcases hcl with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      rw [evalClause_padTo4
        (by rw [Clause.length_relabel]; exact CNF.length_le_three_of_mem_to3CNF hd')]
      right
      have hd't := (CNF.eval_eq_true_iff ..).1 hτ d' hd'
      rw [Clause.eval_eq_true_iff] at hd't
      obtain ⟨l', hl', hlev⟩ := hd't
      refine ⟨(simVarToGcNat F I.numVars0 W (F + 1) l'.1, l'.2),
        List.mem_map_of_mem hl', ?_⟩
      have hvb := var_mem_to3CNF_bound (clauses_bound_phi atm u S).1 hd' hl'
      have hlt : simVarToGcNat F I.numVars0 W (F + 1) l'.1 < I.numVars := by
        have hnv : I.numVars = I.numVars0 + I.numVars1 + 1 := I.numVars_eq
        rw [hnv]
        cases hlv : l'.1 with
        | inl v =>
          rw [hlv] at hvb
          rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;>
            simp only [simVarToGcNat, SimVarInWindow] at hvb ⊢ <;> omega
        | inr ij =>
          rcases ij with ⟨i, j⟩
          rw [hlv] at hvb
          have hi : i + 1 ≤ p0.length := hvb.1
          have hj : j < W := hvb.2
          have : i * W + j < p0.length * W :=
            calc i * W + j < i * W + W := Nat.add_lt_add_left hj _
            _ = (i + 1) * W := by rw [Nat.succ_mul]
            _ ≤ p0.length * W := Nat.mul_le_mul_right W hi
          simp only [simVarToGcNat]
          omega
      rw [GcInstance.evalLit_eq_true_of_lt (I := I) hlt, hα'_map0 l'.1 hvb hlt]
      simpa [Literal.eval] using hlev
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      rw [evalClause_padTo4
        (by rw [Clause.length_relabel]; exact CNF.length_le_three_of_mem_to3CNF hd')]
      left
      exact (evalLit_turnVar_eq I α' false).2 hα'_turn
  · refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        hα'_feat0 φ (featureIndex_lt_bound_basic hφ) (by simpa using h), decide_eq_true_eq]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        hα'_feat0 _ (featureIndex_lt_bound_read i s) (by simpa using h), decide_eq_true_eq]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        hα'_feat0 _ (featureIndex_lt_bound_inRead s) (by simpa using h), decide_eq_true_eq]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        hα'_feat0 _ (featureIndex_lt_bound_sit y) (by simpa using h), decide_eq_true_eq]

private theorem validMove_true_spec (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ)
    {α α' : Fin (atmToGc atm u S).numVars → Bool} {c : Cfg k Bool State u}
    (hA0 : AgreesSlot atm false u S α c)
    (hb : ∀ i, |c.workTapePos i| ≤ S)
    (hb_next : ∀ b, ∀ i, |(atm.next b c).workTapePos i| ≤ S)
    (hm : (atmToGc atm u S).validMove true α α') :
    ¬ (c.state = none ∧ c.output = [true]) ∧
    (c.state = none → AgreesSlot atm true u S α' c) ∧
    (∀ q, c.state = some q → atm.universal q = false → AgreesSlot atm true u S α' c) ∧
    (∀ q, c.state = some q → atm.universal q = true →
      AgreesSlot atm true u S α' (atm.next (gcToSimAssign atm u S α' (.inr true)) c)) := by
  have ⟨hturn, hx0, hform⟩ := GcInstance.validMove_true_iff.1 hm
  have hA0' : AgreesSlot atm false u S α' c := by
    have hF0 : featureBound k State u.length S < (atmToGc atm u S).numVars0 := by
      rw [atmToGc_numVars0]; omega
    refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
    · rw [hx0 _ (by simpa using lt_trans (featureIndex_lt_bound_basic hφ) hF0)]; exact hA0.1 φ hφ h
    · rw [hx0 _ (by simpa using lt_trans (featureIndex_lt_bound_read i s) hF0)]; exact hA0.2.1 i s h
    · rw [hx0 _ (by simpa using lt_trans (featureIndex_lt_bound_inRead s) hF0)]; exact hA0.2.2.1 s h
    · rw [hx0 _ (by simpa using lt_trans (featureIndex_lt_bound_sit y) hF0)]; exact hA0.2.2.2 y h
  have hphi := evalFormula_turn_true_imp_phi1 atm u S α' hturn hform
  let σ := gcToSimAssign atm u S α'
  have hσ0 := agreesSlot_iff_sim atm false u S hA0'
  simp only [phi1, CNF.eval_append, Bool.and_eq_true] at hphi
  obtain ⟨⟨⟨⟨⟨⟨⟨hone, hread⟩, hsit⟩, huniq⟩, hforbid⟩, hcopyH⟩, hcopyE⟩, hstepU⟩ := hphi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hsn, hout⟩
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true'] at hforbid
    have h1 := (hσ0 _ (Or.inl (Feature.state_mem_basic none))).2 hsn
    have h2 := (hσ0 _ (Or.inl (Feature.out_mem_basic (.one true)))).2
      (by simp [Feature.Holds, hout, OutView.ofList])
    rcases hforbid with h | h <;> simp_all
  · intro hsn
    refine agreesSlot_of_basic_and_wf atm true u S α' hb hone hread hsit huniq fun φ hφ hholds => ?_
    simp only [copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true'] at hcopyH
    have h1 := (hσ0 _ (Or.inl (Feature.state_mem_basic none))).2 hsn
    have h2 := (hσ0 φ (Or.inl hφ)).2 hholds
    rcases hcopyH φ hφ with h | h | h <;> simp_all
  · intro q hsq hq
    refine agreesSlot_of_basic_and_wf atm true u S α' hb hone hread hsit huniq fun φ hφ hholds => ?_
    simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true,
      Bool.not_eq_true'] at hcopyE
    have h1 := (hσ0 _ (Or.inl (Feature.state_mem_basic (some q)))).2 hsq
    have h2 := (hσ0 φ (Or.inl hφ)).2 hholds
    rcases hcopyE q hq φ hφ with h | h | h <;> simp_all
  · intro q hsq hq
    set b₁ := σ (.inr true)
    refine agreesSlot_of_basic_and_wf atm true u S α' (hb_next b₁) hone hread hsit huniq
      fun φ hφ hholds => ?_
    simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, beq_iff_eq, CNF.eval_append, Bool.and_eq_true] at hstepU
    have hbranch :
        (stepSim false true (atm.toPTM.withCoin b₁).toTM q b₁ u.length S).eval σ = true := by
      cases hb₁ : b₁
      · exact (hstepU q hq).1
      · exact (hstepU q hq).2
    simp only [stepSim, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true', Clause.eval_impLits,
      List.forall_mem_map] at hbranch
    obtain ⟨t, ht, htholds⟩ := (Feature.holds_step_iff_exists_stepTerms _ rfl hb hφ).1 hholds
    have hcl := hbranch φ hφ t ht
    have h1 := (hσ0 _ (Or.inl (Feature.state_mem_basic (some q)))).2 hsq
    have h2 : (σ (.inr true) == !b₁) = false := by cases hb₁ : b₁ <;> simp [b₁, hb₁]
    rcases hcl with h | h | h
    · change gcToSimAssign atm u S α' _ = false at h; rw [h1] at h; exact absurd h (by decide)
    · rw [h2] at h; exact absurd h (by decide)
    · apply h
      intro l hl
      rcases Feature.mem_basic_of_mem_stepTerms _ hφ ht hl with hlb | ⟨y, hy⟩
      · exact Bool.eq_iff_iff.2 ((hσ0 l.1 (Or.inl hlb)).trans (htholds l hl))
      · rw [hy]
        exact (hσ0 (.sit y) (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))).2 ((htholds _ (hy ▸ hl)).2 rfl)

private theorem validMove_false_spec (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ)
    {α α' : Fin (atmToGc atm u S).numVars → Bool} {c : Cfg k Bool State u}
    (hA1 : AgreesSlot atm true u S α c)
    (hb : ∀ i, |c.workTapePos i| ≤ S)
    (hb_next : ∀ b, ∀ i, |(atm.next b c).workTapePos i| ≤ S)
    (hm : (atmToGc atm u S).validMove false α α') :
    ¬ (c.state = none ∧ c.output ≠ [true]) ∧
    (c.state = none → AgreesSlot atm false u S α' c) ∧
    (∀ q, c.state = some q → atm.universal q = true → AgreesSlot atm false u S α' c) ∧
    (∀ q, c.state = some q → atm.universal q = false →
      AgreesSlot atm false u S α' (atm.next (gcToSimAssign atm u S α' (.inr false)) c)) := by
  have ⟨hturn, hx1, hform⟩ := GcInstance.validMove_false_iff.1 hm
  have hA1' : AgreesSlot atm true u S α' c := by
    have hF1 : featureBound k State u.length S < (atmToGc atm u S).numVars1 := by
      rw [atmToGc_numVars1]; omega
    refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
    · rw [hx1 _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (lt_trans (featureIndex_lt_bound_basic hφ) hF1) _)]
      exact hA1.1 φ hφ h
    · rw [hx1 _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (lt_trans (featureIndex_lt_bound_read i s) hF1) _)]
      exact hA1.2.1 i s h
    · rw [hx1 _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (lt_trans (featureIndex_lt_bound_inRead s) hF1) _)]
      exact hA1.2.2.1 s h
    · rw [hx1 _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (lt_trans (featureIndex_lt_bound_sit y) hF1) _)]
      exact hA1.2.2.2 y h
  have hphi := evalFormula_turn_false_imp_phi0 atm u S α' hturn hform
  let σ := gcToSimAssign atm u S α'
  have hσ1 := agreesSlot_iff_sim atm true u S hA1'
  simp only [phi0, CNF.eval_append, Bool.and_eq_true] at hphi
  obtain ⟨⟨⟨⟨⟨⟨⟨hone, hread⟩, hsit⟩, huniq⟩, hforbid⟩, hcopyH⟩, hcopyU⟩, hstepE⟩ := hphi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hsn, hout⟩
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true,
      Bool.not_eq_true'] at hforbid
    have h1 := (hσ1 _ (Or.inl (Feature.state_mem_basic none))).2 hsn
    have h2 : ¬ (Feature.out (.one true) : Feature k State).Holds c := by
      simp only [Feature.Holds]; intro h; exact hout (OutView.ofList_eq_one_iff.1 h)
    have h2' := (hσ1 _ (Or.inl (Feature.out_mem_basic (.one true)))).not.2 h2
    rcases hforbid with h | h <;> simp_all
  · intro hsn
    refine agreesSlot_of_basic_and_wf atm false u S α' hb hone hread hsit huniq
      fun φ hφ hholds => ?_
    simp only [copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Bool.or_eq_true, Literal.eval, beq_false, beq_true, Bool.not_eq_true'] at hcopyH
    have h1 := (hσ1 _ (Or.inl (Feature.state_mem_basic none))).2 hsn
    have h2 := (hσ1 φ (Or.inl hφ)).2 hholds
    rcases hcopyH φ hφ with h | h | h <;> simp_all
  · intro q hsq hq
    refine agreesSlot_of_basic_and_wf atm false u S α' hb hone hread hsit huniq
      fun φ hφ hholds => ?_
    simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, copySim, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Literal.eval, beq_false, beq_true,
      Bool.not_eq_true'] at hcopyU
    have h1 := (hσ1 _ (Or.inl (Feature.state_mem_basic (some q)))).2 hsq
    have h2 := (hσ1 φ (Or.inl hφ)).2 hholds
    rcases hcopyU q hq φ hφ with h | h | h <;> simp_all
  · intro q hsq hq
    set b₀ := σ (.inr false)
    refine agreesSlot_of_basic_and_wf atm false u S α' (hb_next b₀) hone hread hsit huniq
      fun φ hφ hholds => ?_
    simp only [CNF.eval_flatMap_eq_true_iff, statesOfPolarity, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, beq_iff_eq, CNF.eval_append, Bool.and_eq_true] at hstepE
    have hbranch :
        (stepSim true false (atm.toPTM.withCoin b₀).toTM q b₀ u.length S).eval σ = true := by
      cases hb₀ : b₀
      · exact (hstepE q hq).1
      · exact (hstepE q hq).2
    simp only [stepSim, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Bool.or_eq_true, Literal.eval, beq_false, Bool.not_eq_true', Clause.eval_impLits,
      List.forall_mem_map] at hbranch
    obtain ⟨t, ht, htholds⟩ := (Feature.holds_step_iff_exists_stepTerms _ rfl hb hφ).1 hholds
    have hcl := hbranch φ hφ t ht
    have h1 := (hσ1 _ (Or.inl (Feature.state_mem_basic (some q)))).2 hsq
    have h2 : (σ (.inr false) == !b₀) = false := by cases hb₀ : b₀ <;> simp [b₀, hb₀]
    rcases hcl with h | h | h
    · change gcToSimAssign atm u S α' _ = false at h; rw [h1] at h; exact absurd h (by decide)
    · rw [h2] at h; exact absurd h (by decide)
    · apply h
      intro l hl
      rcases Feature.mem_basic_of_mem_stepTerms _ hφ ht hl with hlb | ⟨y, hy⟩
      · exact Bool.eq_iff_iff.2 ((hσ1 l.1 (Or.inl hlb)).trans (htholds l hl))
      · rw [hy]
        exact (hσ1 (.sit y) (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))).2 ((htholds _ (hy ▸ hl)).2 rfl)

omit [Fintype State] [DecidableEq State] in
private theorem workTapePos_bound_of_stepCoins (atm : MultiTapeATM k Bool State) (u : List Bool)
    {S : ℕ} (hsp : atm.toPTM.toNTM.RunsInSpace u S) (coins : List Bool) (i : Fin k) :
    |(atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg u)).workTapePos i| ≤ S := by
  obtain ⟨p, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg u)
      (c' := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg u))
      (n := coins.length)).2 ⟨coins, rfl, rfl⟩
  let cp : atm.toPTM.toNTM.ComputationPath u := ⟨p, hhead⟩
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := p) (s := S)
    (fun j => by rw [hhead]; rfl) (hsp cp)
  rw [← hlast]
  exact mem_window_iff_abs_le.1 (hwin _ (RelSeries.last_mem _) i)

private theorem gcPlayer1WinsFrom_iff_not_acceptsWithin (atm : MultiTapeATM k Bool State)
    (u : List Bool) {S : ℕ} (hsp : atm.toPTM.toNTM.RunsInSpace u S) :
    ∀ m (coins : List Bool),
      let c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg u)
      (∀ ds : List Bool, ds.length = m → (atm.toPTM.stepCoins ds c).state = none) →
      (∀ α, AgreesSlot atm false u S α c →
        (GcPlayer1WinsFrom (atmToGc atm u S) true α ↔ ¬ atm.AcceptsWithin m c)) ∧
      (∀ α, AgreesSlot atm true u S α c →
        (GcPlayer1WinsFrom (atmToGc atm u S) false α ↔ ¬ atm.AcceptsWithin m c)) := by
  intro m
  have hhalted : ∀ (m : ℕ) (coins : List Bool),
      let c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg u)
      c.state = none →
      (∀ α, AgreesSlot atm false u S α c →
        (GcPlayer1WinsFrom (atmToGc atm u S) true α ↔ ¬ atm.AcceptsWithin m c)) ∧
      (∀ α, AgreesSlot atm true u S α c →
        (GcPlayer1WinsFrom (atmToGc atm u S) false α ↔ ¬ atm.AcceptsWithin m c)) := by
    intro m coins c hsn
    have hb : ∀ i, |c.workTapePos i| ≤ S := workTapePos_bound_of_stepCoins atm u hsp coins
    have hbn : ∀ b i, |(atm.next b c).workTapePos i| ≤ S := by
      intro b i; rw [atm.next_of_halted hsn]; exact hb i
    rw [atm.acceptsWithin_of_halted hsn]
    have hpart2 : ∀ α, AgreesSlot atm true u S α c →
        (GcPlayer1WinsFrom (atmToGc atm u S) false α ↔ c.output ≠ [true]) := by
      intro α hA1
      rw [gcPlayer1WinsFrom_false_iff]
      constructor
      · intro hwin hout
        obtain ⟨α', hm, hA0'⟩ := exists_validMove_false atm u S false hA1 hb hb
          (fun h => h.2 hout) ⟨fun _ => rfl, fun _ h => by simp [hsn] at h,
            fun _ h => by simp [hsn] at h⟩
        have h1 := gcPlayer1WinsFrom_true_iff.1 (hwin α' hm)
        obtain ⟨α'', hm'', -⟩ := h1
        exact (validMove_true_spec atm u S hA0' hb hbn hm'').1 ⟨hsn, hout⟩
      · intro hne α' hm
        exact absurd ⟨hsn, hne⟩ (validMove_false_spec atm u S hA1 hb hbn hm).1
    refine ⟨fun α hA0 => ?_, hpart2⟩
    rw [gcPlayer1WinsFrom_true_iff]
    constructor
    · rintro ⟨α', hm, _⟩ hout
      exact (validMove_true_spec atm u S hA0 hb hbn hm).1 ⟨hsn, hout⟩
    · intro hne
      obtain ⟨α', hm, hA1'⟩ := exists_validMove_true atm u S false hA0 hb hb
        (fun h => hne h.2) ⟨fun _ => rfl, fun _ h => by simp [hsn] at h,
          fun _ h => by simp [hsn] at h⟩
      exact ⟨α', hm, (hpart2 α' hA1').2 hne⟩
  induction m with
  | zero =>
    intro coins c hhalt
    exact hhalted 0 coins (hhalt [] rfl)
  | succ m ih =>
    intro coins c hhalt
    have hb : ∀ i, |c.workTapePos i| ≤ S := workTapePos_bound_of_stepCoins atm u hsp coins
    have hbn : ∀ b i, |(atm.next b c).workTapePos i| ≤ S := by
      intro b i
      have heq : atm.next b c = atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg u) := by
        simp [c, MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons,
          MultiTapePTM.stepCoins_nil, MultiTapeATM.next]
      rw [heq]
      exact workTapePos_bound_of_stepCoins atm u hsp (coins ++ [b]) i
    have hih_next : ∀ b,
        (∀ α, AgreesSlot atm false u S α (atm.next b c) →
          (GcPlayer1WinsFrom (atmToGc atm u S) true α ↔ ¬ atm.AcceptsWithin m (atm.next b c))) ∧
        (∀ α, AgreesSlot atm true u S α (atm.next b c) →
          (GcPlayer1WinsFrom (atmToGc atm u S) false α ↔
            ¬ atm.AcceptsWithin m (atm.next b c))) := by
      intro b
      have heq : atm.next b c = atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg u) := by
        simp [c, MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons,
          MultiTapePTM.stepCoins_nil, MultiTapeATM.next]
      rw [heq]
      refine ih (coins ++ [b]) fun ds hds => ?_
      rw [← heq]
      have h1 := hhalt (b :: ds) (by simp [hds])
      simpa [MultiTapeATM.stepCoins_cons] using h1
    rcases hst : c.state with _ | q
    · exact hhalted (m + 1) coins hst
    · cases hq : atm.universal q with
      | true =>
        rw [atm.acceptsWithin_succ_of_universal hst hq]
        have hpart1 : ∀ α, AgreesSlot atm false u S α c →
            (GcPlayer1WinsFrom (atmToGc atm u S) true α ↔
              ¬ ∀ b, atm.AcceptsWithin m (atm.next b c)) := by
          intro α hA0
          rw [gcPlayer1WinsFrom_true_iff]
          constructor
          · rintro ⟨α', hm, hw⟩ hall
            have hA1' := (validMove_true_spec atm u S hA0 hb hbn hm).2.2.2 q hst hq
            exact ((hih_next _).2 α' hA1').1 hw (hall _)
          · intro hnot
            push Not at hnot
            obtain ⟨b₁, hb₁⟩ := hnot
            obtain ⟨α', hm, hA1'⟩ := exists_validMove_true atm u S b₁ hA0 hb (hbn b₁)
              (by simp [hst]) ⟨by simp [hst], fun _ h1 h2 => by
                have := Option.some.inj (hst.symm.trans h1); subst this; simp [hq] at h2,
                fun _ _ _ => rfl⟩
            exact ⟨α', hm, ((hih_next b₁).2 α' hA1').2 hb₁⟩
        refine ⟨hpart1, fun α hA1 => ?_⟩
        rw [gcPlayer1WinsFrom_false_iff]
        constructor
        · intro hall
          obtain ⟨α', hm, hA0'⟩ := exists_validMove_false atm u S false hA1 hb hb (by simp [hst])
            ⟨by simp [hst], fun _ _ _ => rfl, fun _ h1 h2 => by
              have := Option.some.inj (hst.symm.trans h1); subst this; simp [hq] at h2⟩
          exact (hpart1 α' hA0').1 (hall α' hm)
        · intro hnot α' hm
          have hA0' := (validMove_false_spec atm u S hA1 hb hbn hm).2.2.1 q hst hq
          exact (hpart1 α' hA0').2 hnot
      | false =>
        rw [atm.acceptsWithin_succ_of_existential hst hq]
        have hpart2 : ∀ α, AgreesSlot atm true u S α c →
            (GcPlayer1WinsFrom (atmToGc atm u S) false α ↔
              ¬ ∃ b, atm.AcceptsWithin m (atm.next b c)) := by
          intro α hA1
          rw [gcPlayer1WinsFrom_false_iff]
          constructor
          · intro hall ⟨b₀, hb₀⟩
            obtain ⟨α', hm, hA0'⟩ := exists_validMove_false atm u S b₀ hA1 hb (hbn b₀)
              (by simp [hst]) ⟨by simp [hst], fun _ h1 h2 => by
                have := Option.some.inj (hst.symm.trans h1); subst this; simp [hq] at h2,
                fun _ _ _ => rfl⟩
            exact ((hih_next b₀).1 α' hA0').1 (hall α' hm) hb₀
          · intro hnot α' hm
            have hA0' := (validMove_false_spec atm u S hA1 hb hbn hm).2.2.2 q hst hq
            exact ((hih_next _).1 α' hA0').2 fun h => hnot ⟨_, h⟩
        refine ⟨fun α hA0 => ?_, hpart2⟩
        rw [gcPlayer1WinsFrom_true_iff]
        constructor
        · rintro ⟨α', hm, hw⟩
          have hA1' := (validMove_true_spec atm u S hA0 hb hbn hm).2.2.1 q hst hq
          exact (hpart2 α' hA1').1 hw
        · intro hnot
          obtain ⟨α', hm, hA1'⟩ := exists_validMove_true atm u S false hA0 hb hb (by simp [hst])
            ⟨by simp [hst], fun _ _ _ => rfl, fun _ h1 h2 => by
              have := Option.some.inj (hst.symm.trans h1); subst this; simp [hq] at h2⟩
          exact ⟨α', hm, (hpart2 α' hA1').2 hnot⟩

private theorem agreesSlot_initValuation (atm : MultiTapeATM k Bool State) (u : List Bool) (S : ℕ) :
    AgreesSlot atm false u S (atmToGc atm u S).initValuation (atm.toPTM.toNTM.initCfg u) := by
  let I := atmToGc atm u S
  let F := featureBound k State u.length S
  have hval : ∀ φ, featureIndex φ < F →
      ∀ h : featureIndex φ < I.numVars,
      I.initValuation ⟨featureIndex φ, h⟩ = true ↔ φ ∈ initFeatures atm u S := by
    intro φ hφ h
    rw [GcInstance.initValuation_apply, atmToGc_initVal, List.getD_eq_getElem?_getD]
    have hlt : featureIndex φ < ((List.range F).map fun x =>
        decide (x ∈ (initFeatures atm u S).map featureIndex)).length := by simp [F, hφ]
    rw [List.getElem?_append_left hlt, List.getElem?_map, List.getElem?_range hφ]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, List.mem_map]
    exact ⟨fun ⟨ψ, hψ, hEq⟩ => (featureIndex_injective hEq) ▸ hψ, fun hmem => ⟨φ, hmem, rfl⟩⟩
  have hinit_eq : atm.toPTM.toNTM.initCfg u =
      wordsCfg u (some atm.toPTM.initial) (fun _ => []) [] := by
    change ((atm.toPTM.withCoin false).toTM).initCfg u = _
    exact MultiTapeTM.initCfg_eq_wordsCfg u
  have hmem_iff : ∀ φ,
      (φ ∈ Feature.basic u.length S ∨ (∃ i s, φ = .read i s) ∨
        (∃ s, φ = .inRead s) ∨ (∃ y, φ = .sit y)) →
      (φ ∈ initFeatures atm u S ↔ φ.Holds (atm.toPTM.toNTM.initCfg u)) := by
    intro φ hφ
    rw [hinit_eq]
    simp only [initFeatures, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_windowList]
    rcases hφ with h | ⟨i, s, rfl⟩ | ⟨s, rfl⟩ | ⟨y, rfl⟩
    · rcases Feature.mem_basic.1 h with
        ⟨q, rfl⟩ | ⟨j, _, rfl⟩ | ⟨i, z, _, rfl⟩ | ⟨i, z, s, hz, rfl⟩ | ⟨o, rfl⟩
      · simp [Feature.Holds, wordsCfg, eq_comm]
      · simp [Feature.Holds, wordsCfg, eq_comm]
      · simp [Feature.Holds, wordsCfg, eq_comm]
      · simp [Feature.Holds, wordsCfg, tapeOfList_nil, hz, eq_comm]
      · simp [Feature.Holds, wordsCfg, OutView.ofList, eq_comm]
    · simp [Feature.Holds, wordsCfg, Cfg.workTapeSymbols, tapeOfList_nil, eq_comm]
    · simp [Feature.Holds, wordsCfg, Cfg.inputSymbol_eq_inputAt, eq_comm]
    · rw [Feature.holds_sit_iff]
      have hmod : 1 % (u.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Feature.Holds, wordsCfg, Cfg.inputSymbol_eq_inputAt, Cfg.workTapeSymbols,
        tapeOfList_nil, Option.some.injEq, reduceCtorEq, false_or, and_false, exists_false,
        or_false, Fin.val_one', hmod]
      constructor
      · intro h; cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rintro ⟨h1, h2, h3⟩
        rcases y with ⟨q, ir, wr⟩
        simp only at h1 h2 h3
        subst h1; subst h2
        exact congrArg Feature.sit (Prod.ext rfl (Prod.ext rfl (funext fun i => (h3 i).symm)))
  refine ⟨fun φ hφ h => ?_, fun i s h => ?_, fun s h => ?_, fun y h => ?_⟩
  · simpa [zero_add] using (hval φ (featureIndex_lt_bound_basic hφ) (by simpa using h)).trans
      (hmem_iff φ (Or.inl hφ))
  · simpa [zero_add] using (hval _ (featureIndex_lt_bound_read i s) (by simpa using h)).trans
      (hmem_iff _ (Or.inr (Or.inl ⟨i, s, rfl⟩)))
  · simpa [zero_add] using (hval _ (featureIndex_lt_bound_inRead s) (by simpa using h)).trans
      (hmem_iff _ (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))))
  · simpa [zero_add] using (hval _ (featureIndex_lt_bound_sit y) (by simpa using h)).trans
      (hmem_iff _ (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩))))

private theorem atmToGc_mem_GcProblem_iff (atm : MultiTapeATM k Bool State) (u : List Bool)
    {S t : ℕ} (hsp : atm.toPTM.toNTM.RunsInSpace u S)
    (ht : atm.toPTM.toNTM.RunsInTime u t) :
    atmToGc atm u S ∈ GcProblem ↔ atm.Accepts u := by
  rw [mem_gcProblem_iff, gcPlayer0Wins_iff]
  refine ⟨fun h => ?_, fun h => ⟨atmToGc_wellFormed atm u S, ?_⟩⟩
  · have hiff := (gcPlayer1WinsFrom_iff_not_acceptsWithin atm u hsp t []
      (fun ds hds => atm.state_stepCoins_eq_none ht hds)).1
      (atmToGc atm u S).initValuation (agreesSlot_initValuation atm u S)
    rw [atm.accepts_iff_acceptsWithin ht]
    exact not_not.1 (fun hn => h.2 (hiff.2 hn))
  · have hiff := (gcPlayer1WinsFrom_iff_not_acceptsWithin atm u hsp t []
      (fun ds hds => atm.state_stepCoins_eq_none ht hds)).1
      (atmToGc atm u S).initValuation (agreesSlot_initValuation atm u S)
    rw [atm.accepts_iff_acceptsWithin ht] at h
    exact fun h1 => hiff.1 h1 h

end Correctness

/-! ### Polynomial-time computability of `atmToGc` and `EXP`-completeness -/

section PolyTime

open ComputableInPolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

@[local fun_prop]
private theorem mapConst_local {ι : Type*} {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} (l : List ι) {f : α → ι → β}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encB) :
    ComputableInPolyTime (fun x => l.map (f x)) encIn (encList encB) := by
  induction l with
  | nil => exact const []
  | cons a l ih =>
    exact (hf a (List.mem_cons_self ..)).cons'
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

@[local fun_prop]
private theorem flatMapConst_local {ι : Type*} {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} (l : List ι) {f : α → ι → List β}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn (encList encB)) :
    ComputableInPolyTime (fun x => l.flatMap (f x)) encIn (encList encB) := by
  induction l with
  | nil => exact const []
  | cons a l ih =>
    exact (hf a (List.mem_cons_self ..)).listAppend'
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

@[local fun_prop]
private theorem mapFilterConst_local {ι : Type*} {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} (list : List ι) {test : α → ι → Bool} {f : α → ι → β}
    (htest : ∀ i ∈ list, ComputableInPolyTime (fun x => test x i) encIn encBool)
    (hf : ∀ i ∈ list, ComputableInPolyTime (fun x => f x i) encIn encB) :
    ComputableInPolyTime (fun x => (list.filter (test x)).map (f x)) encIn (encList encB) := by
  induction list with
  | nil => exact const []
  | cons a list ih =>
    have htail := ih (fun i hi => htest i (List.mem_cons_of_mem _ hi))
      (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    have h := (htest a (List.mem_cons_self ..)).ite'
      ((hf a (List.mem_cons_self ..)).cons' htail) htail
    refine h.of_enc_eq fun x => ?_
    cases hta : test x a <;> simp [hta]

private theorem computableInPolyTime_oneHotSim (slot : Bool) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => oneHotSim (k := k) (State := State) slot p.1.length p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold oneHotSim
  have hgrp : ComputableInPolyTime
      (fun p : List Bool × ℕ => Feature.groups (k := k) (State := State) p.1.length p.2)
      (encPair encBits encUnary) (encList (encList encFeature)) :=
    computableInPolyTime_groups.comp
      ((length_bits.comp (.fst _ _)).prod (.snd _ _))
  refine flatMapWithInput hgrp ?_
  have hmap : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List (Feature k State) =>
        q.2.map fun φ => (Sum.inl (slot, φ) : SimVar k State))
      (encPair (encPair encBits encUnary) (encList encFeature)) (encList encSimVar) :=
    mapWithInput (.snd _ _)
      ((sumInl (encPair encBool encFeature) encBool).comp
        ((const slot).prod (.snd _ _)))
  exact (CNF.computableInPolyTime_exactlyOne encSimVar).comp hmap

private theorem computableInPolyTime_inputAt :
    ComputableInPolyTime (fun p : List Bool × ℕ => inputAt p.1 p.2)
      (encPair encBits encUnary) (encOption encBool) := by
  have hEq : (fun p : List Bool × ℕ => inputAt p.1 p.2) =
      fun p => if decide (p.2 = 0) then none else p.1[p.2 - 1]? := by
    funext p; unfold inputAt; simp
  rw [hEq]
  exact ite' (unary_beq (.snd _ _) (.const 0)) (.const none)
    (bitsGetElem? (.fst _ _) (unary_sub' (.snd _ _) (.const 1)))

omit [DecidableEq State] in
private theorem computableInPolyTime_readSim (slot : Bool) :
    ComputableInPolyTime (fun p : List Bool × ℕ => readSim (k := k) (State := State) slot p.1 p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold readSim
  let encIn := encPair encBits encUnary
  refine listAppend' ?_ ?_
  · refine flatMapConst_local (List.finRange k) fun i _ => ?_
    refine flatMapWithInput (computableInPolyTime_windowList.comp (.snd _ _)) ?_
    refine mapConst_local Feature.symbols fun s _ => ?_
    have h1 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℤ =>
          (Sum.inl (slot, Feature.head (State := State) i q.2) : SimVar k State))
        (encPair encIn encIntUnary) encSimVar :=
      (sumInl (encPair encBool encFeature) encBool).comp
        ((const slot).prod ((computableInPolyTime_head i).comp (.snd _ _)))
    have h2 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℤ =>
          (Sum.inl (slot, Feature.cell (State := State) i q.2 s) : SimVar k State))
        (encPair encIn encIntUnary) encSimVar :=
      (sumInl (encPair encBool encFeature) encBool).comp
        ((const slot).prod ((computableInPolyTime_cell i s).comp (.snd _ _)))
    have h3 : ComputableInPolyTime
        (fun _ : (List Bool × ℕ) × ℤ =>
          (Sum.inl (slot, Feature.read (State := State) i s) : SimVar k State))
        (encPair encIn encIntUnary) encSimVar := const _
    exact (Clause.computableInPolyTime_imp encSimVar).comp
      ((h1.cons' (h2.cons' (const []))).prod h3)
  · have hrg : ComputableInPolyTime (fun p : List Bool × ℕ => List.range (p.1.length + 2))
        encIn (encList encUnary) :=
      range.comp (unary_add' (length_bits.comp (.fst _ _)) (.const 2))
    refine mapWithInput hrg ?_
    have h1 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          (Sum.inl (slot, Feature.inPos (k := k) (State := State) q.2) : SimVar k State))
        (encPair encIn encUnary) encSimVar :=
      (sumInl (encPair encBool encFeature) encBool).comp
        ((const slot).prod (computableInPolyTime_inPos.comp (.snd _ _)))
    have h2 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          (Sum.inl (slot, Feature.inRead (k := k) (State := State) (inputAt q.1.1 q.2)) :
            SimVar k State))
        (encPair encIn encUnary) encSimVar :=
      (sumInl (encPair encBool encFeature) encBool).comp
        ((const slot).prod (computableInPolyTime_inRead.comp
          (computableInPolyTime_inputAt.comp
            (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))))
    exact (Clause.computableInPolyTime_imp encSimVar).comp ((h1.cons' (const [])).prod h2)

omit [DecidableEq State] in
private theorem computableInPolyTime_copySim (src dst : Bool) (q : Option State) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => copySim (k := k) (State := State) src dst q p.1.length p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold copySim Feature.basic
  have hbas : ComputableInPolyTime
      (fun p : List Bool × ℕ => (Feature.groups (k := k) (State := State) p.1.length p.2).flatten)
      (encPair encBits encUnary) (encList encFeature) :=
    (flatten encFeature).comp
      (computableInPolyTime_groups.comp ((length_bits.comp (.fst _ _)).prod (.snd _ _)))
  refine mapWithInput hbas ?_
  have h0 : ComputableInPolyTime
      (fun _ : (List Bool × ℕ) × Feature k State =>
        ((Sum.inl (src, Feature.state (k := k) q) : SimVar k State), false))
      (encPair (encPair encBits encUnary) encFeature) (encPair encSimVar encBool) := const _
  have h1 : ComputableInPolyTime
      (fun r : (List Bool × ℕ) × Feature k State =>
        ((Sum.inl (src, r.2) : SimVar k State), false))
      (encPair (encPair encBits encUnary) encFeature) (encPair encSimVar encBool) :=
    ((sumInl (encPair encBool encFeature) encBool).comp
      ((const src).prod (.snd _ _))).prod (.const false)
  have h2 : ComputableInPolyTime
      (fun r : (List Bool × ℕ) × Feature k State =>
        ((Sum.inl (dst, r.2) : SimVar k State), true))
      (encPair (encPair encBits encUnary) encFeature) (encPair encSimVar encBool) :=
    ((sumInl (encPair encBool encFeature) encBool).comp
      ((const dst).prod (.snd _ _))).prod (.const true)
  exact h0.cons' (h1.cons' (h2.cons' (const [])))

omit [DecidableEq State] in
private theorem stepSimImpClauses (src dst : Bool) (q : State) (coin : Bool)
    {α : Type} {enc : α ↪ List Bool}
    {feature : α → Feature k State} {terms : α → List (Feature.Term k State)}
    (hfeature : ComputableInPolyTime feature enc encFeature)
    (hterms : ComputableInPolyTime terms enc (encList (encList (encPair encFeature encBool)))) :
    ComputableInPolyTime
      (fun a => (terms a).map fun c =>
        (.inl (src, .state (some q)), false) :: (.inr dst, !coin) ::
          Clause.impLits (c.map fun l => (.inl (src, l.1), l.2)) (.inl (dst, feature a)))
      enc (encCNFOver encSimVar) := by
  refine mapWithInput hterms ?_
  have hlit : ComputableInPolyTime
      (fun p : α × List (Std.Sat.Literal (Feature k State)) =>
        p.2.map fun l => ((Sum.inl (src, l.1) : SimVar k State), l.2))
      (encPair enc (encList (encPair encFeature encBool))) (encList (encPair encSimVar encBool)) :=
    mapWithInput (.snd _ _)
      (((sumInl (encPair encBool encFeature) encBool).comp
        ((const src).prod ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))).prod
          ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  have hdst : ComputableInPolyTime
      (fun p : α × List (Std.Sat.Literal (Feature k State)) =>
        (Sum.inl (dst, feature p.1) : SimVar k State))
      (encPair enc (encList (encPair encFeature encBool))) encSimVar :=
    (sumInl (encPair encBool encFeature) encBool).comp ((const dst).prod (hfeature.comp (.fst _ _)))
  have himp := (Clause.computableInPolyTime_impLits encSimVar).comp (hlit.prod hdst)
  exact (const _).cons' ((const _).cons' himp)

private theorem computableInPolyTime_stepSim (src dst : Bool) (tm : MultiTapeTM k Bool State)
    (q : State) (coin : Bool) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => stepSim src dst tm q coin p.1.length p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold stepSim
  simp only [Feature.basic, Feature.groups, List.flatten_eq_flatMap, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.flatMap_map, List.flatMap_append,
    SProd.sprod, List.product, List.append_nil, List.append_assoc, id_eq]
  let encIn := encPair encBits encUnary
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encUnary :=
    length_bits.comp (.fst _ _)
  have hS : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encUnary := .snd _ _
  refine listAppend' ?_ (listAppend' ?_ (listAppend' ?_ (listAppend' ?_ ?_)))
  · refine flatMapConst_local Feature.states fun q' _ =>
      stepSimImpClauses src dst q coin (const _) (const _)
  · refine flatMapWithInput (range.comp (unary_add' hn (.const 2))) ?_
    have hterms : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × ℕ => Feature.stepTerms tm r.1.1.length r.1.2 (.inPos r.2))
        (encPair encIn encUnary) (encList (encList (encPair encFeature encBool))) := by
      unfold Feature.stepTerms
      refine cons' (by fun_prop) ?_
      simp only [SProd.sprod, List.product, List.filter_flatMap, List.filter_map,
        List.map_flatMap, List.map_map, Function.comp_def]
      refine flatMapConst_local Feature.situations fun _ _ =>
        mapWithInput (encA := encUnary) (by fun_prop) (by fun_prop)
    exact stepSimImpClauses src dst q coin (computableInPolyTime_inPos.comp (.snd _ _)) hterms
  · refine flatMapConst_local (List.finRange k) fun i _ => ?_
    refine flatMapWithInput (computableInPolyTime_windowList.comp hS) ?_
    have hterms : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × ℤ => Feature.stepTerms tm r.1.1.length r.1.2 (.head i r.2))
        (encPair encIn encIntUnary) (encList (encList (encPair encFeature encBool))) := by
      unfold Feature.stepTerms
      exact cons' (by fun_prop)
        (mapFilterConst_local _ (fun _ _ => by fun_prop) (fun _ _ => by fun_prop))
    exact stepSimImpClauses src dst q coin ((computableInPolyTime_head i).comp (.snd _ _)) hterms
  · refine flatMapConst_local (List.finRange k) fun i _ => ?_
    refine flatMapWithInput (computableInPolyTime_windowList.comp hS) ?_
    refine flatMapConst_local Feature.symbols fun s _ => ?_
    have hterms : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × ℤ => Feature.stepTerms tm r.1.1.length r.1.2 (.cell i r.2 s))
        (encPair encIn encIntUnary) (encList (encList (encPair encFeature encBool))) := by
      unfold Feature.stepTerms; fun_prop
    exact stepSimImpClauses src dst q coin ((computableInPolyTime_cell i s).comp (.snd _ _)) hterms
  · refine flatMapConst_local OutView.all fun o _ =>
      stepSimImpClauses src dst q coin (const _) (const _)

private theorem computableInPolyTime_phi1 (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => phi1 atm p.1 p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold phi1
  refine listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
    (listAppend' (listAppend' (computableInPolyTime_oneHotSim true)
      (computableInPolyTime_readSim true)) (const _)) (const _)) (const _))
      (computableInPolyTime_copySim false true none)) ?_) ?_
  · exact flatMapConst_local _ fun q _ => computableInPolyTime_copySim false true (some q)
  · exact flatMapConst_local _ fun q _ =>
      listAppend' (computableInPolyTime_stepSim false true _ q false)
        (computableInPolyTime_stepSim false true _ q true)

private theorem computableInPolyTime_phi0 (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => phi0 atm p.1 p.2)
      (encPair encBits encUnary) (encCNFOver encSimVar) := by
  unfold phi0
  refine listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
    (listAppend' (listAppend' (computableInPolyTime_oneHotSim false)
      (computableInPolyTime_readSim false)) (const _)) (const _)) (const _))
      (computableInPolyTime_copySim true false none)) ?_) ?_
  · exact flatMapConst_local _ fun q _ => computableInPolyTime_copySim true false (some q)
  · exact flatMapConst_local _ fun q _ =>
      listAppend' (computableInPolyTime_stepSim true false _ q false)
        (computableInPolyTime_stepSim true false _ q true)

omit [DecidableEq State] in
private theorem computableInPolyTime_initFeatures (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => initFeatures atm p.1 p.2)
      (encPair encBits encUnary) (encList encFeature) := by
  unfold initFeatures
  let encIn := encPair encBits encUnary
  have hin1 : ComputableInPolyTime (fun p : List Bool × ℕ => inputAt p.1 1)
      encIn (encOption encBool) :=
    computableInPolyTime_inputAt.comp ((ComputableInPolyTime.fst _ _).prod (.const 1))
  have hhd : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        [Feature.state (k := k) (some atm.toPTM.initial), Feature.inPos 1, Feature.out .empty,
          Feature.inRead (inputAt p.1 1),
          Feature.sit (atm.toPTM.initial, inputAt p.1 1, fun _ => none)])
      encIn (encList encFeature) := by
    have h4 := (computableInPolyTime_inRead (k := k) (State := State)).comp hin1
    have h5 := (of_finite (encOut := encFeature (k := k) (State := State))
      fun s : Option Bool => Feature.sit (k := k) (atm.toPTM.initial, s, fun _ => none)).comp hin1
    exact (const _).cons' ((const _).cons' ((const _).cons' (h4.cons' (h5.cons' (const [])))))
  refine listAppend' hhd (flatMapConst_local (List.finRange k) fun i _ => ?_)
  refine (const _).cons' ((const _).cons' ?_)
  exact mapWithInput (computableInPolyTime_windowList.comp (.snd _ _))
    ((computableInPolyTime_cell i none).comp (.snd _ _))

omit [DecidableEq State] in
private theorem computableInPolyTime_featureBound :
    ComputableInPolyTime (fun p : List Bool × ℕ => featureBound k State p.1.length p.2)
      (encPair encBits encUnary) encUnary := by
  let encIn := encPair encBits encUnary
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encUnary :=
    length_bits.comp (.fst _ _)
  have hS : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encUnary := .snd _ _
  have h2S : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * p.2) encIn encUnary :=
    unary_mul' (.const 2) hS
  have hM : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        Fintype.card State + Fintype.card (Situation k State) + p.1.length + k + 2 * p.2 + 10)
      encIn encUnary :=
    unary_add' (unary_add' (unary_add' (unary_add' (const _) hn) (const k)) h2S) (const 10)
  have hB : ComputableInPolyTime
      (fun p : List Bool × ℕ => (k + (2 * p.2 + 10) ^ 2 + 1) ^ 2) encIn encUnary :=
    (unary_pow 2).comp (unary_add'
      (unary_add' (const k) ((unary_pow 2).comp (unary_add' h2S (const 10)))) (const 1))
  exact ((unary_pow 2).comp (unary_add' (unary_add' (const 8) hB) hM)).of_enc_eq fun p =>
    congrArg encUnary (featureBound_eq (k := k) (State := State) p.1.length p.2).symm

omit [DecidableEq State] in
private theorem computableInPolyTime_clauseWidthBound :
    ComputableInPolyTime (fun p : List Bool × ℕ => clauseWidthBound k State p.1.length p.2)
      (encPair encBits encUnary) encUnary := by
  let encIn := encPair encBits encUnary
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encUnary :=
    length_bits.comp (.fst _ _)
  have hS : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encUnary := .snd _ _
  exact (unary_add' (unary_add' (unary_add' (unary_add' (const _) hn)
    (unary_mul' (const 2) hS)) (const k)) (const 15)).of_enc_eq fun p =>
    congrArg encUnary (clauseWidthBound_eq (k := k) (State := State) p.1.length p.2).symm

private theorem computableInPolyTime_atmToGcNumVars0 (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => (atmToGc atm p.1 p.2).numVars0)
      (encPair encBits encUnary) encUnary := by
  let encIn := encPair encBits encUnary
  have hF := computableInPolyTime_featureBound (k := k) (State := State)
  have hW := computableInPolyTime_clauseWidthBound (k := k) (State := State)
  have hp0Len : ComputableInPolyTime (fun p : List Bool × ℕ => (phi0 atm p.1 p.2).length)
      encIn encUnary := (length_list _).comp (computableInPolyTime_phi0 atm)
  exact (unary_add' (unary_add' hF (.const 1)) (unary_mul' hp0Len hW)).of_enc_eq fun p =>
    congrArg encUnary (atmToGc_numVars0 atm p.1 p.2)

private theorem computableInPolyTime_atmToGcNumVars1 (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => (atmToGc atm p.1 p.2).numVars1)
      (encPair encBits encUnary) encUnary := by
  let encIn := encPair encBits encUnary
  have hF := computableInPolyTime_featureBound (k := k) (State := State)
  have hW := computableInPolyTime_clauseWidthBound (k := k) (State := State)
  have hp1Len : ComputableInPolyTime (fun p : List Bool × ℕ => (phi1 atm p.1 p.2).length)
      encIn encUnary := (length_list _).comp (computableInPolyTime_phi1 atm)
  exact (unary_add' (unary_add' hF (.const 1)) (unary_mul' hp1Len hW)).of_enc_eq fun p =>
    congrArg encUnary (atmToGc_numVars1 atm p.1 p.2)

private theorem computableInPolyTime_atmToGcMapNat (atm : MultiTapeATM k Bool State)
    {auxBase : List Bool × ℕ → ℕ}
    (haux : ComputableInPolyTime auxBase (encPair encBits encUnary) encUnary) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × (SimVar k State ⊕ (ℕ × ℕ)) =>
        simVarToGcNat (k := k) (State := State)
          (featureBound k State q.1.1.length q.1.2)
          (atmToGc atm q.1.1 q.1.2).numVars0
          (clauseWidthBound k State q.1.1.length q.1.2) (auxBase q.1) q.2)
      (encPair (encPair encBits encUnary)
        (encSum (encSimVar (k := k) (State := State)) (encPair encUnary encUnary)))
      encNat := by
  let encIn := encPair encBits encUnary
  have hF := computableInPolyTime_featureBound (k := k) (State := State)
  have hW := computableInPolyTime_clauseWidthBound (k := k) (State := State)
  have hn0 := computableInPolyTime_atmToGcNumVars0 atm
  have hleft : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × SimVar k State =>
        simVarToGcNat (k := k) (State := State)
          (featureBound k State q.1.1.length q.1.2) (atmToGc atm q.1.1 q.1.2).numVars0
          (clauseWidthBound k State q.1.1.length q.1.2) (auxBase q.1) (.inl q.2))
      (encPair encIn encSimVar) encUnary := by
    have h1 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × (Bool × Feature k State) =>
          if q.2.1 then (atmToGc atm q.1.1 q.1.2).numVars0 + featureIndex q.2.2
          else featureIndex q.2.2)
        (encPair encIn (encPair encBool encFeature)) encUnary :=
      ite' ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
        (unary_add' (hn0.comp (.fst _ _))
          (computableInPolyTime_featureIndex.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))
        (computableInPolyTime_featureIndex.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
    have h2 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × Bool =>
          if q.2 then
            (atmToGc atm q.1.1 q.1.2).numVars0 + featureBound k State q.1.1.length q.1.2
          else featureBound k State q.1.1.length q.1.2)
        (encPair encIn encBool) encUnary :=
      ite' (.snd _ _) (unary_add' (hn0.comp (.fst _ _)) (hF.comp (.fst _ _))) (hF.comp (.fst _ _))
    exact (sumElimSnd
      (left := fun (p : List Bool × ℕ) (x : Bool × Feature k State) =>
        if x.1 then (atmToGc atm p.1 p.2).numVars0 + featureIndex x.2 else featureIndex x.2)
      (right := fun (p : List Bool × ℕ) (b : Bool) =>
        if b then (atmToGc atm p.1 p.2).numVars0 + featureBound k State p.1.length p.2
        else featureBound k State p.1.length p.2)
      h1 h2).of_enc_eq fun ⟨p, v⟩ => congrArg encUnary <| by
        rcases v with ⟨(_ | _), φ⟩ | (_ | _) <;> rfl
  have hright : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × (ℕ × ℕ) =>
        auxBase q.1 + q.2.1 * clauseWidthBound k State q.1.1.length q.1.2 + q.2.2)
      (encPair encIn (encPair encUnary encUnary)) encUnary :=
    unary_add' (unary_add' (haux.comp (.fst _ _))
      (unary_mul' ((ComputableInPolyTime.fst _ _).comp (.snd _ _)) (hW.comp (.fst _ _))))
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  exact (unary_to_binary.comp (sumElimSnd
    (left := fun (p : List Bool × ℕ) (x : SimVar k State) =>
      simVarToGcNat (k := k) (State := State)
        (featureBound k State p.1.length p.2) (atmToGc atm p.1 p.2).numVars0
        (clauseWidthBound k State p.1.length p.2) (auxBase p) (.inl x))
    (right := fun (p : List Bool × ℕ) (ij : ℕ × ℕ) =>
      auxBase p + ij.1 * clauseWidthBound k State p.1.length p.2 + ij.2)
    hleft hright)).of_enc_eq fun ⟨p, v⟩ =>
    congrArg encNat <| by cases v <;> rfl

private theorem computableInPolyTime_atmToGcBuildCs (atm : MultiTapeATM k Bool State)
    {phi : List Bool × ℕ → CNF (SimVar k State)} {auxBase : List Bool × ℕ → ℕ} (padSign : Bool)
    (hphi : ComputableInPolyTime phi (encPair encBits encUnary) (encCNFOver encSimVar))
    (haux : ComputableInPolyTime auxBase (encPair encBits encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        ((phi p).to3CNF.relabel
          (simVarToGcNat (k := k) (State := State)
            (featureBound k State p.1.length p.2) (atmToGc atm p.1 p.2).numVars0
            (clauseWidthBound k State p.1.length p.2) (auxBase p))).map
          (padTo4Clause
            ((atmToGc atm p.1 p.2).numVars0 + (atmToGc atm p.1 p.2).numVars1, padSign)))
      (encPair encBits encUnary) (encList encGcClause) := by
  let encIn := encPair encBits encUnary
  have hturn : ComputableInPolyTime
      (fun p : List Bool × ℕ => (atmToGc atm p.1 p.2).numVars0 + (atmToGc atm p.1 p.2).numVars1)
      encIn encUnary :=
    unary_add' (computableInPolyTime_atmToGcNumVars0 atm) (computableInPolyTime_atmToGcNumVars1 atm)
  have h3 := (CNF.isPolyTime_to3CNF (encSimVar (k := k) (State := State))).comp hphi
  have hrelabel : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (phi p).to3CNF.relabel
          (simVarToGcNat (k := k) (State := State)
            (featureBound k State p.1.length p.2) (atmToGc atm p.1 p.2).numVars0
            (clauseWidthBound k State p.1.length p.2) (auxBase p)))
      encIn (encList (encList encGcLit)) := by
    refine mapWithInput h3 ?_
    refine mapWithInput (.snd _ _) ?_
    exact (((computableInPolyTime_atmToGcMapNat atm haux).comp
      (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))).prod
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))).of_enc_eq fun _ => rfl
  refine mapWithInput hrelabel ?_
  have hpadLit : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List GcLit =>
        ((atmToGc atm q.1.1 q.1.2).numVars0 + (atmToGc atm q.1.1 q.1.2).numVars1, padSign))
      (encPair encIn (encList encGcLit)) encGcLit :=
    ((unary_to_binary.comp (hturn.comp (.fst _ _))).prod (.const padSign)).of_enc_eq fun _ => rfl
  have h0 := listHeadDWithInput (.snd encIn (encList encGcLit)) hpadLit
  have htail1 := (listTail encGcLit).comp (.snd encIn (encList encGcLit))
  have h1 := listHeadDWithInput htail1 hpadLit
  have htail2 := (listTail encGcLit).comp htail1
  have h2 := listHeadDWithInput htail2 hpadLit
  exact ((h0.prod h1).prod (h2.prod hpadLit)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_atmToGc (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : List Bool × ℕ => atmToGc atm p.1 p.2)
      (encPair encBits encUnary) encGcInstance := by
  let encIn := encPair encBits encUnary
  have hF := computableInPolyTime_featureBound (k := k) (State := State)
  have hn0 := computableInPolyTime_atmToGcNumVars0 atm
  have hn1 := computableInPolyTime_atmToGcNumVars1 atm
  have hturn := unary_add' hn0 hn1
  have hcs0 := computableInPolyTime_atmToGcBuildCs atm true
    (computableInPolyTime_phi0 atm) (unary_add' hF (.const 1))
  have hcs1 := computableInPolyTime_atmToGcBuildCs atm false
    (computableInPolyTime_phi1 atm) (unary_add' (unary_add' hn0 hF) (.const 1))
  have hcs : ComputableInPolyTime (fun p : List Bool × ℕ => (atmToGc atm p.1 p.2).clauses)
      encIn (encList encGcClause) :=
    ((listAppend encGcClause).comp (hcs0.prod hcs1)).of_enc_eq fun p =>
      congrArg (encList encGcClause) (atmToGc_clauses atm p.1 p.2)
  have hidxs : ComputableInPolyTime
      (fun p : List Bool × ℕ => (initFeatures atm p.1 p.2).map featureIndex)
      encIn (encList encUnary) :=
    mapWithInput (computableInPolyTime_initFeatures atm)
      (computableInPolyTime_featureIndex.comp (.snd _ _))
  have hpart1 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (List.range (featureBound k State p.1.length p.2)).map
          (fun x => decide (x ∈ (initFeatures atm p.1 p.2).map featureIndex)))
      encIn encBits :=
    listToBits.comp (mapWithInput (range.comp hF)
      (decide_mem (hidxs.comp (.fst _ _)) (.snd _ _)))
  have hpart2 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        List.replicate
          ((atmToGc atm p.1 p.2).numVars0 + (atmToGc atm p.1 p.2).numVars1 + 1 -
            featureBound k State p.1.length p.2) false)
      encIn encBits :=
    (bitsReplicate false).comp (unary_sub' (unary_add' hturn (.const 1)) hF)
  have hinitBits : ComputableInPolyTime (fun p : List Bool × ℕ => (atmToGc atm p.1 p.2).initVal)
      encIn encBits :=
    (bitsAppend hpart1 hpart2).of_enc_eq fun p =>
      congrArg encBits (atmToGc_initVal atm p.1 p.2)
  exact (computableInPolyTime_gcMk (unary_to_binary.comp hn0) (unary_to_binary.comp hn1)
    hcs hinitBits).of_enc_eq fun p => congrArg encGcInstance (atmToGc_eq_mk atm p.1 p.2)

end PolyTime

/-- **EXPTIME-hardness of `Gc`** (Stockmeyer–Chandra 1979; Kuperberg–Majumdar Section 6.1):
every problem in `EXP` polynomial-time many-one reduces to `GcProblem`. -/
theorem gcProblem_expHard : PolyTimeHard @EXP encGcInstance GcProblem := by
  intro α enc A hA
  rw [← APSPACE_eq_EXP] at hA
  obtain ⟨k, State, hfin, atm, s, hs, hdec⟩ := hA
  have : Fintype State := Fintype.ofFinite State
  classical
  obtain ⟨c, d, hcd⟩ := hs.exists_le
  let S : α → ℕ := fun a => c * ((enc a).length + 1) ^ d
  have hS_poly : ComputableInPolyTime S enc encUnary := by
    simp only [S]
    exact ComputableInPolyTime.unary_mul' (.const c)
      (ComputableInPolyTime.unary_pow d |>.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq fun _ => rfl))
          (.const 1)))
  refine ⟨fun a => atmToGc atm (enc a) (S a), ?_, fun a => ?_⟩
  · exact (computableInPolyTime_atmToGc atm).comp
      ((ComputableInPolyTime.of_eq (encIn := enc) (encOut := encBits) fun _ => rfl).prod hS_poly)
  · obtain ⟨t, ht⟩ := hdec.2 a
    have hsp : atm.toPTM.toNTM.RunsInSpace (enc a) (S a) := (hdec.1 a).1.mono (hcd a)
    exact (hdec.1 a).2.trans (atmToGc_mem_GcProblem_iff atm (enc a) hsp ht).symm

/-- **EXPTIME-completeness of `Gc`** (Stockmeyer–Chandra 1979; Kuperberg–Majumdar Section 6.1). -/
theorem gcProblem_expComplete : PolyTimeComplete @EXP encGcInstance GcProblem :=
  ⟨gcProblem_mem_EXP, gcProblem_expHard⟩

end Papers.arxiv_1811_00483
