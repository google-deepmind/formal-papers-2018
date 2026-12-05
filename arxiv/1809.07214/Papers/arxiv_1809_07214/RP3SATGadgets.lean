module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.RP3SAT

import CslibFrontier.Logics.Propositional.CNF.Planar.Crossover
import Mathlib.Tactic.Ring

/-!
# Rectilinear Planar 3SAT Gadgets and Macro-Step Compiler

Implements the 4-variable `ForceFalse` gadget, the 49-variable zero-crossing rectilinear planar
embedding of Lichtenstein's crossover (`Cslib.Logic.PL.CNF.Crossover.formula`), the 60-variable
`EvalBox` 3-clause evaluator, and the constant-stride macro-step compiler `compileOps` together
with its planarity certificate `compileOps_valid`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 4. Primitive Rectilinear Planar 3SAT Gadgets (`ForceFalse`, `Crossover`, `EvalBox`) -/

/-- Four-variable, four-clause `ForceFalse` gadget on `[u, u+3]` with heights `1, 2`.
Satisfiable iff `σ u = false`. -/
@[expose] def forceFalseClauses (u : ℕ) : List RP3SATClause :=
  [ ⟨u, u + 1, u + 2, false, true, true, true, 1⟩,
    ⟨u, u + 1, u + 2, false, false, true, false, 1⟩,
    ⟨u, u + 2, u + 3, false, false, true, true, 2⟩,
    ⟨u, u + 2, u + 3, false, false, false, false, 2⟩ ]

lemma forceFalseClauses_eq (u : ℕ) :
    forceFalseClauses u =
      [ ⟨u, u + 1, u + 2, false, true, true, true, 1⟩,
        ⟨u, u + 1, u + 2, false, false, true, false, 1⟩,
        ⟨u, u + 2, u + 3, false, false, true, true, 2⟩,
        ⟨u, u + 2, u + 3, false, false, false, false, 2⟩ ] :=
  rfl

lemma eval_forceFalse_sound {σ : ℕ → Bool} {u : ℕ}
    (h : ∀ c ∈ forceFalseClauses u, c.eval σ = true) : σ u = false := by
  have h1 : (⟨u, u + 1, u + 2, false, true, true, true, 1⟩ : RP3SATClause).eval σ = true :=
    h _ (by simp [forceFalseClauses])
  have h2 : (⟨u, u + 1, u + 2, false, false, true, false, 1⟩ : RP3SATClause).eval σ = true :=
    h _ (by simp [forceFalseClauses])
  have h3 : (⟨u, u + 2, u + 3, false, false, true, true, 2⟩ : RP3SATClause).eval σ = true :=
    h _ (by simp [forceFalseClauses])
  have h4 : (⟨u, u + 2, u + 3, false, false, false, false, 2⟩ : RP3SATClause).eval σ = true :=
    h _ (by simp [forceFalseClauses])
  simp only [RP3SATClause.eval_eq] at h1 h2 h3 h4
  cases hu : σ u <;> cases h1' : σ (u + 1) <;> cases h2' : σ (u + 2) <;>
    cases h3' : σ (u + 3) <;> simp_all

lemma eval_forceFalse_of_false {σ : ℕ → Bool} {u : ℕ} (hu : σ u = false) :
    ∀ c ∈ forceFalseClauses u, c.eval σ = true := by
  intro c hc
  simp only [forceFalseClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [RP3SATClause.eval_eq, hu]

/-- Local offsets of the 10 ForceFalse auxiliary gadgets inside a 49-variable crossover block. -/
@[expose] def crossoverFFOffsets : List ℕ :=
  [1, 6, 11, 16, 21, 26, 30, 35, 40, 44]

/-- The 18 core clauses of the 49-variable rectilinear planar crossover gadget at base `0`. -/
@[expose] def crossoverCoreSpec : List RP3SATClause :=
  [ ⟨0, 5, 10, true, false, false, false, 4⟩,
    ⟨10, 15, 48, false, false, false, false, 8⟩,
    ⟨5, 6, 10, true, true, true, true, 3⟩,
    ⟨5, 10, 15, true, false, true, true, 9⟩,
    ⟨10, 11, 15, true, true, true, true, 4⟩,
    ⟨0, 1, 5, false, true, true, true, 5⟩,
    ⟨5, 15, 20, false, false, false, true, 11⟩,
    ⟨15, 44, 48, true, true, true, false, 7⟩,
    ⟨5, 21, 25, true, true, true, true, 12⟩,
    ⟨15, 16, 39, true, true, true, false, 6⟩,
    ⟨0, 5, 25, false, false, true, true, 13⟩,
    ⟨20, 25, 39, true, false, false, false, 5⟩,
    ⟨39, 40, 48, true, true, true, true, 6⟩,
    ⟨25, 26, 34, true, true, false, true, 7⟩,
    ⟨25, 30, 39, true, true, true, false, 3⟩,
    ⟨34, 35, 39, false, true, true, true, 8⟩,
    ⟨0, 25, 34, true, false, true, true, 14⟩,
    ⟨34, 39, 48, true, false, false, true, 10⟩ ]

/-- Shift all three variable indices of an `RP3SATClause` upward by `base`. -/
@[expose] def shiftClause (base : ℕ) (c : RP3SATClause) : RP3SATClause :=
  ⟨base + c.v1, base + c.v2, base + c.v3, c.p1, c.p2, c.p3, c.side, c.height⟩

lemma shiftClause_eq (base : ℕ) (c : RP3SATClause) :
    shiftClause base c =
      ⟨base + c.v1, base + c.v2, base + c.v3, c.p1, c.p2, c.p3, c.side, c.height⟩ :=
  rfl

/-- 49-variable, 58-clause, max-height-14 zero-crossing rectilinear planar crossover gadget
embedding `Cslib.Logic.PL.CNF.Crossover.formula` on `[base, base + 48]`:
* Bottom inputs: `base + 10` (`aL`) and `base + 48` (`bB`)
* Top outputs: `base + 0` (`bT`) and `base + 34` (`aR`). -/
@[expose] def crossoverClauses (base : ℕ) : List RP3SATClause :=
  (crossoverFFOffsets.flatMap fun off => forceFalseClauses (base + off)) ++
  crossoverCoreSpec.map (shiftClause base)

/-- 60-variable, 69-clause, max-height-15 zero-crossing 3-clause evaluator on `[base, base + 59]`:
* Bottom inputs: `base + 0` (`a`), `base + 54` (`b`), `base + 59` (`c`)
* Top outputs: `base + 0` (`a`), `base + 6` (`b_out = b`), `base + 59` (`c`). -/
@[expose] def evalBoxClauses (base : ℕ) (pa pb pc : Bool) : List RP3SATClause :=
  forceFalseClauses (base + 2) ++
  crossoverClauses (base + 6) ++
  forceFalseClauses (base + 55) ++
  [ ⟨base + 0, base + 1, base + 6, pa, false, pb, true, 3⟩,
    ⟨base + 1, base + 2, base + 16, true, true, false, false, 15⟩,
    ⟨base + 40, base + 55, base + 59, true, true, pc, true, 15⟩ ]

lemma evalBoxClauses_eq (base : ℕ) (pa pb pc : Bool) :
    evalBoxClauses base pa pb pc =
      forceFalseClauses (base + 2) ++
      crossoverClauses (base + 6) ++
      forceFalseClauses (base + 55) ++
      [ ⟨base + 0, base + 1, base + 6, pa, false, pb, true, 3⟩,
        ⟨base + 1, base + 2, base + 16, true, true, false, false, 15⟩,
        ⟨base + 40, base + 55, base + 59, true, true, pc, true, 15⟩ ] :=
  rfl

/-- Unshifted crossover clause list template at base `0`. -/
@[expose] def crossoverTemplate : List RP3SATClause := crossoverClauses 0

/-- Unshifted 3-clause evaluation-box clause list template at base `0`. -/
@[expose] def evalBoxTemplate (pa pb pc : Bool) : List RP3SATClause := evalBoxClauses 0 pa pb pc

lemma crossoverClauses_eq_map (base : ℕ) :
    crossoverClauses base = crossoverTemplate.map (shiftClause base) := by
  rfl

lemma evalBoxClauses_eq_map (base : ℕ) (pa pb pc : Bool) :
    evalBoxClauses base pa pb pc = (evalBoxTemplate pa pb pc).map (shiftClause base) := by
  rfl

private lemma shiftClause_nonCrossing {base : ℕ} {c1 c2 : RP3SATClause}
    (h : ClausesNonCrossing c1 c2) :
    ClausesNonCrossing (shiftClause base c1) (shiftClause base c2) := by
  rw [clausesNonCrossing_iff] at h ⊢
  dsimp only [shiftClause]
  rcases h with hs | hd1 | hd2 | h12 | h21
  · exact Or.inl hs
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h12.1, by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h21.1, by omega, by omega, by omega⟩)))

private lemma shiftClause_injective (base : ℕ) : Function.Injective (shiftClause base) := by
  intro a b h
  cases a; cases b
  simp only [shiftClause, RP3SATClause.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, rfl, rfl, rfl, rfl, rfl⟩
  congr <;> omega

/-- Local decidability instance for `ClauseValid`. -/
local instance instDecidableClauseValid (n : ℕ) (c : RP3SATClause) :
    Decidable (ClauseValid n c) := by
  unfold ClauseValid; infer_instance

/-- Local decidability instance for `ClausesNonCrossing`. -/
local instance instDecidableClausesNonCrossing (c1 c2 : RP3SATClause) :
    Decidable (ClausesNonCrossing c1 c2) := by
  unfold ClausesNonCrossing; infer_instance

private lemma nodup_of_pairwise_nonCrossing {n : ℕ} {l : List RP3SATClause}
    (hcv : ∀ c ∈ l, ClauseValid n c) (hpw : l.Pairwise ClausesNonCrossing) : l.Nodup :=
  hpw.imp_of_mem fun {c1 c2} h1 _ hnc heq => by
    subst heq
    rcases hcv c1 h1 with ⟨_, _, _, _⟩
    rcases hnc with hs | hd1 | hd2 | h12 | h21
    · exact hs rfl
    · omega
    · omega
    · omega
    · omega

private lemma crossoverTemplate_spec :
    crossoverTemplate.Nodup ∧
    (∀ c ∈ crossoverTemplate, ClauseValid 49 c ∧ c.height ≤ 14) ∧
    crossoverTemplate.Pairwise ClausesNonCrossing ∧
    (∀ c ∈ crossoverTemplate, c.side = true →
      ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 34 ∧ 34 < c.v3)) ∧
    (∀ c ∈ crossoverTemplate, c.side = false →
      ¬(c.v1 < 10 ∧ 10 < c.v3) ∧ ¬(c.v1 < 48 ∧ 48 < c.v3)) := by
  have h : (∀ c ∈ crossoverTemplate, ClauseValid 49 c ∧ c.height ≤ 14) ∧
      crossoverTemplate.Pairwise ClausesNonCrossing ∧
      (∀ c ∈ crossoverTemplate, c.side = true →
        ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 34 ∧ 34 < c.v3)) ∧
      (∀ c ∈ crossoverTemplate, c.side = false →
        ¬(c.v1 < 10 ∧ 10 < c.v3) ∧ ¬(c.v1 < 48 ∧ 48 < c.v3)) := by
    decide +kernel
  exact ⟨nodup_of_pairwise_nonCrossing (fun c hc => (h.1 c hc).1) h.2.1, h⟩

private lemma evalBoxTemplate_spec (pa pb pc : Bool) :
    (evalBoxTemplate pa pb pc).Nodup ∧
    (∀ c ∈ evalBoxTemplate pa pb pc, ClauseValid 60 c ∧ c.height ≤ 15) ∧
    (evalBoxTemplate pa pb pc).Pairwise ClausesNonCrossing ∧
    (∀ c ∈ evalBoxTemplate pa pb pc, c.side = true →
      ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 6 ∧ 6 < c.v3) ∧ ¬(c.v1 < 59 ∧ 59 < c.v3)) ∧
    (∀ c ∈ evalBoxTemplate pa pb pc, c.side = false →
      ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 54 ∧ 54 < c.v3) ∧ ¬(c.v1 < 59 ∧ 59 < c.v3)) := by
  have h : (∀ c ∈ evalBoxTemplate pa pb pc, ClauseValid 60 c ∧ c.height ≤ 15) ∧
      (evalBoxTemplate pa pb pc).Pairwise ClausesNonCrossing ∧
      (∀ c ∈ evalBoxTemplate pa pb pc, c.side = true →
        ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 6 ∧ 6 < c.v3) ∧ ¬(c.v1 < 59 ∧ 59 < c.v3)) ∧
      (∀ c ∈ evalBoxTemplate pa pb pc, c.side = false →
        ¬(c.v1 < 0 ∧ 0 < c.v3) ∧ ¬(c.v1 < 54 ∧ 54 < c.v3) ∧ ¬(c.v1 < 59 ∧ 59 < c.v3)) := by
    cases pa <;> cases pb <;> cases pc <;> decide +kernel
  exact ⟨nodup_of_pairwise_nonCrossing (fun c hc => (h.1 c hc).1) h.2.1, h⟩

private def crossoverVarMap (bT uL aL lL ct uR aR lR bB : Bool) :
    CNF.Crossover.Variable → Bool
  | .aLeft | .aInnerLeft => aL
  | .upperLeft => uL
  | .lowerLeft => lL
  | .bTop | .bInnerTop => bT
  | .center => ct
  | .bInnerBottom | .bBottom => bB
  | .upperRight => uR
  | .lowerRight => lR
  | .aInnerRight | .aRight => aR

private def crossoverLocalAssign (bT uL aL lL ct uR aR lR bB : Bool) : ℕ → Bool
  | 0 => bT | 5 => uL | 10 => aL | 15 => lL | 20 => ct
  | 25 => uR | 34 => aR | 39 => lR | 48 => bB | _ => false

private lemma crossoverCore_implies_formula :
    ∀ bT uL aL lL ct uR aR lR bB : Bool,
      (crossoverCoreSpec.all fun c =>
        c.eval (crossoverLocalAssign bT uL aL lL ct uR aR lR bB)) = true →
      CNF.Crossover.formula.eval (crossoverVarMap bT uL aL lL ct uR aR lR bB) = true := by
  decide +kernel

/-- Semantics of the 49-variable crossover gadget via `Cslib.Logic.PL.CNF.Crossover`. -/
lemma crossoverClauses_sound {base : ℕ} {σ : ℕ → Bool}
    (h : ∀ c ∈ crossoverClauses base, c.eval σ = true) :
    σ (base + 10) = σ (base + 34) ∧ σ (base + 0) = σ (base + 48) := by
  have hff : ∀ off ∈ crossoverFFOffsets, σ (base + off) = false := by
    intro off hoff
    apply eval_forceFalse_sound
    intro c hc
    apply h c
    unfold crossoverClauses
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨off, hoff, hc⟩)
  have hcore : ∀ c ∈ crossoverCoreSpec, (shiftClause base c).eval σ = true := fun c hc =>
    h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  let loc := crossoverLocalAssign (σ (base + 0)) (σ (base + 5)) (σ (base + 10))
    (σ (base + 15)) (σ (base + 20)) (σ (base + 25)) (σ (base + 34)) (σ (base + 39)) (σ (base + 48))
  have hloc : ∀ off ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48],
      σ (base + off) = loc off := by
    intro off hoff
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [loc, crossoverLocalAssign] <;> first | rfl | exact hff _ (by decide)
  have hall : (crossoverCoreSpec.all fun c => c.eval loc) = true := by
    rw [List.all_eq_true]
    intro c hc
    have hmem : c.v1 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] ∧
        c.v2 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] ∧
        c.v3 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] := by
      have hall_v : ∀ c' ∈ crossoverCoreSpec,
          c'.v1 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] ∧
          c'.v2 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] ∧
          c'.v3 ∈ [0, 1, 5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 34, 35, 39, 40, 44, 48] := by
        decide
      exact hall_v c hc
    have hev := hcore c hc
    simp only [shiftClause, RP3SATClause.eval_eq] at hev ⊢
    rw [← hloc c.v1 hmem.1, ← hloc c.v2 hmem.2.1, ← hloc c.v3 hmem.2.2]
    exact hev
  exact CNF.Crossover.boundary_eq_of_holds (crossoverCore_implies_formula _ _ _ _ _ _ _ _ _ hall)

/-- Explicit witnessing local assignment for the 49-variable crossover gadget. -/
@[expose] def crossoverWitness (a b : Bool) (off : ℕ) : Bool :=
  match off with
  | 0 => b
  | 5 => match a, b with
    | false, false => true | false, true => true | true, false => false | true, true => true
  | 10 => a
  | 15 => match a, b with
    | false, false => true | false, true => true | true, false => true | true, true => false
  | 20 => match a, b with
    | false, false => false | false, true => false | true, false => true | true, true => true
  | 25 => match a, b with
    | false, false => false | false, true => true | true, false => true | true, true => true
  | 34 => a
  | 39 => match a, b with
    | false, false => true | false, true => false | true, false => true | true, true => true
  | 48 => b
  | _ => false

@[simp] lemma crossoverWitness_zero (a b : Bool) : crossoverWitness a b 0 = b := rfl
@[simp] lemma crossoverWitness_10 (a b : Bool) : crossoverWitness a b 10 = a := rfl
@[simp] lemma crossoverWitness_34 (a b : Bool) : crossoverWitness a b 34 = a := rfl
@[simp] lemma crossoverWitness_48 (a b : Bool) : crossoverWitness a b 48 = b := rfl

private lemma crossoverWitness_eval (a b : Bool) :
    ∀ c ∈ crossoverTemplate, c.eval (crossoverWitness a b) = true := by
  cases a <;> cases b <;> decide +kernel

lemma crossoverClauses_complete {base : ℕ} {σ : ℕ → Bool} {a b : Bool}
    (h : ∀ off < 49, σ (base + off) = crossoverWitness a b off) :
    ∀ c ∈ crossoverClauses base, c.eval σ = true := by
  intro c hc
  rw [crossoverClauses_eq_map, List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  rcases (crossoverTemplate_spec.2.1 c0 hc0).1 with ⟨_, _, _, _⟩
  have hev := crossoverWitness_eval a b c0 hc0
  simp only [shiftClause, RP3SATClause.eval_eq, h c0.v1 (by omega), h c0.v2 (by omega),
    h c0.v3 (by omega)]
  exact hev

/-- Soundness of the 60-variable `evalBoxClauses` gadget. -/
lemma evalBoxClauses_sound {base : ℕ} {pa pb pc : Bool} {σ : ℕ → Bool}
    (h : ∀ c ∈ evalBoxClauses base pa pb pc, c.eval σ = true) :
    σ (base + 6) = σ (base + 54) ∧
    ((σ (base + 0) == pa) || (σ (base + 54) == pb) || (σ (base + 59) == pc)) = true := by
  have hf2 : σ (base + 2) = false := eval_forceFalse_sound fun c hc => h c (by
    unfold evalBoxClauses; simp [hc])
  have hf55 : σ (base + 55) = false := eval_forceFalse_sound fun c hc => h c (by
    unfold evalBoxClauses; simp [hc])
  have hcross : σ (base + 6 + 10) = σ (base + 6 + 34) ∧ σ (base + 6 + 0) = σ (base + 6 + 48) :=
    crossoverClauses_sound fun c hc => h c (by unfold evalBoxClauses; simp [hc])
  have hc1 : (⟨base + 0, base + 1, base + 6, pa, false, pb, true, 3⟩ : RP3SATClause).eval σ =
      true := h _ (by unfold evalBoxClauses; simp)
  have hc2 : (⟨base + 1, base + 2, base + 16, true, true, false, false, 15⟩ : RP3SATClause).eval σ =
      true := h _ (by unfold evalBoxClauses; simp)
  have hc3 : (⟨base + 40, base + 55, base + 59, true, true, pc, true, 15⟩ : RP3SATClause).eval σ =
      true := h _ (by unfold evalBoxClauses; simp)
  have h16 : σ (base + 16) = σ (base + 40) := by simpa [Nat.add_assoc] using hcross.1
  have h6 : σ (base + 6) = σ (base + 54) := by simpa [Nat.add_assoc] using hcross.2
  refine ⟨h6, ?_⟩
  simp only [RP3SATClause.eval_eq, hf2, hf55, h6, h16] at hc1 hc2 hc3 ⊢
  cases h0 : σ (base + 0) <;> cases h1 : σ (base + 1) <;> cases h40 : σ (base + 40) <;>
    cases h54 : σ (base + 54) <;> cases h59 : σ (base + 59) <;>
    cases pa <;> cases pb <;> cases pc <;> simp_all

/-- Explicit local witness assignment for the 60-variable `evalBoxClauses` gadget. -/
@[expose] def evalBoxWitness (pa pb : Bool) (a b c : Bool) (off : ℕ) : Bool :=
  let u := (a == pa) || (b == pb)
  if off = 0 then a
  else if off = 1 then u
  else if off < 6 then false
  else if off < 55 then crossoverWitness u b (off - 6)
  else if off < 59 then false
  else c

@[simp] lemma evalBoxWitness_zero (pa pb a b c : Bool) : evalBoxWitness pa pb a b c 0 = a := rfl
@[simp] lemma evalBoxWitness_6 (pa pb a b c : Bool) : evalBoxWitness pa pb a b c 6 = b := rfl
@[simp] lemma evalBoxWitness_54 (pa pb a b c : Bool) : evalBoxWitness pa pb a b c 54 = b := rfl
@[simp] lemma evalBoxWitness_59 (pa pb a b c : Bool) : evalBoxWitness pa pb a b c 59 = c := rfl

lemma evalBoxClauses_complete {base : ℕ} {pa pb pc : Bool} {a b c : Bool}
    (hsat : ((a == pa) || (b == pb) || (c == pc)) = true)
    {σ : ℕ → Bool} (h : ∀ off < 60, σ (base + off) = evalBoxWitness pa pb a b c off) :
    ∀ cl ∈ evalBoxClauses base pa pb pc, cl.eval σ = true := by
  intro cl hcl
  simp only [evalBoxClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with ((hff1 | hcr) | hff2) | (rfl | rfl | rfl)
  · exact eval_forceFalse_of_false (by rw [h 2 (by omega)]; rfl) cl hff1
  · apply crossoverClauses_complete (a := (a == pa) || (b == pb)) (b := b) _ cl hcr
    intro off hoff
    rw [Nat.add_assoc, h (6 + off) (by omega)]
    unfold evalBoxWitness
    have h2 : ¬(6 + off = 1) := by omega
    have h3 : ¬(6 + off < 6) := by omega
    have h4 : 6 + off < 55 := by omega
    simp [h2, h3, h4]
  · exact eval_forceFalse_of_false (by rw [h 55 (by omega)]; rfl) cl hff2
  · simp only [RP3SATClause.eval_eq, h 0 (by omega), h 1 (by omega), h 6 (by omega), evalBoxWitness]
    cases a <;> cases b <;> cases c <;> cases pa <;> cases pb <;> decide
  · simp only [RP3SATClause.eval_eq, h 1 (by omega), h 2 (by omega), h 16 (by omega),
      evalBoxWitness, crossoverWitness]
    cases a <;> cases b <;> cases c <;> cases pa <;> cases pb <;> decide
  · simp only [RP3SATClause.eval_eq, h 40 (by omega), h 55 (by omega), h 59 (by omega),
      evalBoxWitness, crossoverWitness]
    cases a <;> cases b <;> cases c <;> cases pa <;> cases pb <;> cases pc <;> simp_all

/-! ### 5. Constant-Stride Macro-Step Compiler (`ThreeSAT → RP3SAT`) -/

/-- One 2-block macro-step on `n ≥ 3` parallel wires: either swap adjacent wires `(k, k + 1)` via
`crossoverClauses`, or evaluate a 3-clause `(pa, pb, pc)` on slots `(0, 1, 2)` via `evalBoxClauses`.
Encoded concretely as `(isEval, k, pa, pb, pc)` for direct poly-time proofs. -/
abbrev RP3Op := Bool × (ℕ × (Bool × (Bool × Bool)))

/-- Whether an `RP3Op` evaluates a 3-clause (`true`) or swaps adjacent wires (`false`). -/
@[expose] def opIsEval (op : RP3Op) : Bool := op.1
/-- Left wire index `k` of a swap macro-step `(k, k + 1)`. -/
@[expose] def opSwapIdx (op : RP3Op) : ℕ := op.2.1
/-- First literal polarity of a clause-evaluation macro-step. -/
@[expose] def opPa (op : RP3Op) : Bool := op.2.2.1
/-- Second literal polarity of a clause-evaluation macro-step. -/
@[expose] def opPb (op : RP3Op) : Bool := op.2.2.2.1
/-- Third literal polarity of a clause-evaluation macro-step. -/
@[expose] def opPc (op : RP3Op) : Bool := op.2.2.2.2

/-- Construct a swap macro-step exchanging wires `k` and `k + 1`. -/
@[expose] def mkSwapOp (k : ℕ) : RP3Op := (false, (k, (false, (false, false))))
/-- Construct a clause-evaluation macro-step on slots `(0, 1, 2)` with polarities `(pa, pb, pc)`. -/
@[expose] def mkEvalOp (pa pb pc : Bool) : RP3Op := (true, (0, (pa, (pb, pc))))

@[simp] lemma opIsEval_mkSwapOp (k : ℕ) : opIsEval (mkSwapOp k) = false := rfl
@[simp] lemma opSwapIdx_mkSwapOp (k : ℕ) : opSwapIdx (mkSwapOp k) = k := rfl
@[simp] lemma opIsEval_mkEvalOp (pa pb pc : Bool) : opIsEval (mkEvalOp pa pb pc) = true := rfl
@[simp] lemma opPa_mkEvalOp (pa pb pc : Bool) : opPa (mkEvalOp pa pb pc) = pa := rfl
@[simp] lemma opPb_mkEvalOp (pa pb pc : Bool) : opPb (mkEvalOp pa pb pc) = pb := rfl
@[simp] lemma opPc_mkEvalOp (pa pb pc : Bool) : opPc (mkEvalOp pa pb pc) = pc := rfl

/-- Polynomial-time binary encoding of `RP3Op`. -/
@[expose] def encRP3Op : RP3Op ↪ List Bool :=
  encPair encBool (encPair encUnary (encPair encBool (encPair encBool encBool)))

/-- Constant variable stride per macro-step: `60 + n` for the even block plus `9 * n` for the
plain odd block (`4` ForceFalse + `1` wire + `4` ForceFalse per wire). -/
@[expose] def stepStride (n : ℕ) : ℕ := 60 + 10 * n

lemma stepStride_eq (n : ℕ) : stepStride n = 60 + 10 * n := rfl

/-- Starting variable index `s * stepStride n` of macro-step `s`. -/
@[expose] def stepBase (n s : ℕ) : ℕ := s * stepStride n

lemma stepBase_eq (n s : ℕ) : stepBase n s = s * stepStride n := rfl

/-- Bottom input variable of slot `j < n` in even block `s`. -/
@[expose] def evenBotVar (n s : ℕ) (op : RP3Op) (j : ℕ) : ℕ :=
  let b := stepBase n s
  if opIsEval op then
    if j = 0 then b + 0
    else if j = 1 then b + 54
    else if j = 2 then b + 59
    else b + 60 + (j - 3)
  else
    let k := opSwapIdx op
    if j < k then b + j
    else if j = k then b + k + 10
    else if j = k + 1 then b + k + 48
    else b + 47 + j

lemma evenBotVar_eq (n s : ℕ) (op : RP3Op) (j : ℕ) :
    evenBotVar n s op j =
      let b := stepBase n s
      if opIsEval op then
        if j = 0 then b + 0
        else if j = 1 then b + 54
        else if j = 2 then b + 59
        else b + 60 + (j - 3)
      else
        let k := opSwapIdx op
        if j < k then b + j
        else if j = k then b + k + 10
        else if j = k + 1 then b + k + 48
        else b + 47 + j :=
  rfl

/-- Top output variable of slot `j < n` in even block `s`. -/
@[expose] def evenTopVar (n s : ℕ) (op : RP3Op) (j : ℕ) : ℕ :=
  let b := stepBase n s
  if opIsEval op then
    if j = 0 then b + 0
    else if j = 1 then b + 6
    else if j = 2 then b + 59
    else b + 60 + (j - 3)
  else
    let k := opSwapIdx op
    if j < k then b + j
    else if j = k then b + k + 0
    else if j = k + 1 then b + k + 34
    else b + 47 + j

lemma evenTopVar_eq (n s : ℕ) (op : RP3Op) (j : ℕ) :
    evenTopVar n s op j =
      let b := stepBase n s
      if opIsEval op then
        if j = 0 then b + 0
        else if j = 1 then b + 6
        else if j = 2 then b + 59
        else b + 60 + (j - 3)
      else
        let k := opSwapIdx op
        if j < k then b + j
        else if j = k then b + k + 0
        else if j = k + 1 then b + k + 34
        else b + 47 + j :=
  rfl

/-- Top-side ForceFalse anchor index for wire `j` in the plain odd block of macro-step `s`. -/
@[expose] def oddFTVar (n s j : ℕ) : ℕ := stepBase n s + 60 + n + 9 * j
/-- Wire variable index for slot `j` in the plain odd block of macro-step `s`. -/
@[expose] def oddWireVar (n s j : ℕ) : ℕ := stepBase n s + 60 + n + 9 * j + 4
/-- Bottom-side ForceFalse anchor index for wire `j` in the plain odd block of macro-step `s`. -/
@[expose] def oddFBVar (n s j : ℕ) : ℕ := stepBase n s + 60 + n + 9 * j + 5

lemma oddFTVar_eq (n s j : ℕ) : oddFTVar n s j = stepBase n s + 60 + n + 9 * j := rfl
lemma oddWireVar_eq (n s j : ℕ) : oddWireVar n s j = stepBase n s + 60 + n + 9 * j + 4 := rfl
lemma oddFBVar_eq (n s j : ℕ) : oddFBVar n s j = stepBase n s + 60 + n + 9 * j + 5 := rfl

/-- Well-formedness predicate for a macro-step on `n` wires. -/
@[expose] def opValid (n : ℕ) (op : RP3Op) : Prop :=
  opIsEval op = true ∨ opSwapIdx op + 1 < n

lemma evenBotVar_lt (n s : ℕ) (op : RP3Op) (hn : 3 ≤ n) (hop : opValid n op)
    {j : ℕ} (hj : j < n) :
    stepBase n s ≤ evenBotVar n s op j ∧ evenBotVar n s op j < stepBase n s + 60 + n := by
  unfold evenBotVar
  rcases hop with he | hs
  · simp only [he, ↓reduceIte]; split_ifs <;> omega
  · cases opIsEval op <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      split_ifs <;> omega

lemma evenTopVar_lt (n s : ℕ) (op : RP3Op) (hn : 3 ≤ n) (hop : opValid n op)
    {j : ℕ} (hj : j < n) :
    stepBase n s ≤ evenTopVar n s op j ∧ evenTopVar n s op j < stepBase n s + 60 + n := by
  unfold evenTopVar
  rcases hop with he | hs
  · simp only [he, ↓reduceIte]; split_ifs <;> omega
  · cases opIsEval op <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      split_ifs <;> omega

private lemma evenBotVar_strictMono (n s : ℕ) (op : RP3Op) {j1 j2 : ℕ} (hlt : j1 < j2) :
    evenBotVar n s op j1 < evenBotVar n s op j2 := by
  unfold evenBotVar
  cases opIsEval op <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega

private lemma evenTopVar_strictMono (n s : ℕ) (op : RP3Op) {j1 j2 : ℕ} (hlt : j1 < j2) :
    evenTopVar n s op j1 < evenTopVar n s op j2 := by
  unfold evenTopVar
  cases opIsEval op <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega

/-- Internal clauses of macro-step `s`: the even-block gadget (`evalBoxClauses` or
`crossoverClauses`) plus the `2n` `ForceFalse` pads of the plain odd block. -/
@[expose] def stepInternalClauses (n s : ℕ) (op : RP3Op) : List RP3SATClause :=
  let b := stepBase n s
  (if opIsEval op then evalBoxClauses b (opPa op) (opPb op) (opPc op)
   else crossoverClauses (b + opSwapIdx op)) ++
  (List.range n).flatMap fun j =>
    forceFalseClauses (oddFTVar n s j) ++ forceFalseClauses (oddFBVar n s j)

lemma stepInternalClauses_eq (n s : ℕ) (op : RP3Op) :
    stepInternalClauses n s op =
      (if opIsEval op then evalBoxClauses (stepBase n s) (opPa op) (opPb op) (opPc op)
       else crossoverClauses (stepBase n s + opSwapIdx op)) ++
      (List.range n).flatMap fun j =>
        forceFalseClauses (oddFTVar n s j) ++ forceFalseClauses (oddFBVar n s j) :=
  rfl

/-- TOP rainbow clauses of macro-step `s`: `evenTopVar n s op (n - 1 - k) → oddWireVar n s k`
at height `20 + k` for `k ∈ 0..n-1`. -/
@[expose] def stepTopRainbow (n s : ℕ) (op : RP3Op) : List RP3SATClause :=
  (List.range n).map fun k =>
    ⟨evenTopVar n s op (n - 1 - k), oddFTVar n s k, oddWireVar n s k,
      false, true, true, true, 20 + k⟩

/-- Inner BOTTOM rainbow clauses from odd block `s` to even block `s + 1`:
`oddWireVar n s (n - 1 - k) → evenBotVar n (s + 1) opNext k` at height `20 + k`. -/
@[expose] def stepBotRainbow (n s : ℕ) (opNext : RP3Op) : List RP3SATClause :=
  (List.range n).map fun k =>
    ⟨oddWireVar n s (n - 1 - k), oddFBVar n s (n - 1 - k), evenBotVar n (s + 1) opNext k,
      false, true, true, false, 20 + k⟩

/-- Outer closing BOTTOM rainbow clauses from last odd block `S - 1` back to even block `0`:
`oddWireVar n (S - 1) k → evenBotVar n 0 op0 (n - 1 - k)` at height `20 + n + k`. -/
@[expose] def closingBotRainbow (n S : ℕ) (op0 : RP3Op) : List RP3SATClause :=
  (List.range n).map fun k =>
    ⟨evenBotVar n 0 op0 (n - 1 - k), oddFTVar n (S - 1) k, oddWireVar n (S - 1) k,
      true, true, false, false, 20 + n + k⟩

lemma closingBotRainbow_eq (n S : ℕ) (op0 : RP3Op) :
    closingBotRainbow n S op0 =
      (List.range n).map fun k =>
        ⟨evenBotVar n 0 op0 (n - 1 - k), oddFTVar n (S - 1) k, oddWireVar n (S - 1) k,
          true, true, false, false, 20 + n + k⟩ :=
  rfl

/-- Full compiled `RP3SATInstance` for `n ≥ 3` wires and a nonempty list `ops` of macro-steps. -/
@[expose] def compileOps (n : ℕ) (ops : List RP3Op) : RP3SATInstance :=
  let S := ops.length
  let op0 := ops.headD (mkEvalOp false false false)
  let internal := ops.zipIdx.flatMap fun p => stepInternalClauses n p.2 p.1
  let topR := ops.zipIdx.flatMap fun p => stepTopRainbow n p.2 p.1
  let botR := (ops.drop 1).zipIdx.flatMap fun p => stepBotRainbow n p.2 p.1
  let closeR := closingBotRainbow n S op0
  ⟨S * stepStride n, internal ++ topR ++ botR ++ closeR⟩

lemma compileOps_clauses_eq (n : ℕ) (ops : List RP3Op) :
    (compileOps n ops).clauses =
      (ops.zipIdx.flatMap fun p => stepInternalClauses n p.2 p.1) ++
      (ops.zipIdx.flatMap fun p => stepTopRainbow n p.2 p.1) ++
      ((ops.drop 1).zipIdx.flatMap fun p => stepBotRainbow n p.2 p.1) ++
      closingBotRainbow n ops.length (ops.headD (mkEvalOp false false false)) :=
  rfl

/-! ### 6. Planarity Verification of `compileOps` -/

private lemma stepInternalClauses_spec {n s : ℕ} {op : RP3Op} (hn : 3 ≤ n) (hop : opValid n op) :
    (stepInternalClauses n s op).Nodup ∧
    (∀ c ∈ stepInternalClauses n s op,
      ClauseValid ((s + 1) * stepStride n) c ∧
      stepBase n s ≤ c.v1 ∧ c.v3 < stepBase n (s + 1) ∧ c.height ≤ 15) ∧
    (stepInternalClauses n s op).Pairwise ClausesNonCrossing ∧
    (∀ c ∈ stepInternalClauses n s op, c.side = true →
      (∀ j < n, ¬(c.v1 < evenTopVar n s op j ∧ evenTopVar n s op j < c.v3)) ∧
      (∀ j < n, ¬(c.v1 < oddFTVar n s j ∧ oddFTVar n s j < c.v3)) ∧
      (∀ j < n, ¬(c.v1 < oddWireVar n s j ∧ oddWireVar n s j < c.v3))) ∧
    (∀ c ∈ stepInternalClauses n s op, c.side = false →
      (∀ j < n, ¬(c.v1 < evenBotVar n s op j ∧ evenBotVar n s op j < c.v3)) ∧
      (∀ j < n, ¬(c.v1 < oddFTVar n s j ∧ oddFTVar n s j < c.v3)) ∧
      (∀ j < n, ¬(c.v1 < oddWireVar n s j ∧ oddWireVar n s j < c.v3)) ∧
      (∀ j < n, ¬(c.v1 < oddFBVar n s j ∧ oddFBVar n s j < c.v3))) := by
  let b := stepBase n s
  have hb_next : stepBase n (s + 1) = b + 60 + 10 * n := by
    simp only [b, stepBase, stepStride]; ring
  -- Part A: even-block clauses
  let evCls := if opIsEval op then evalBoxClauses b (opPa op) (opPb op) (opPc op)
    else crossoverClauses (b + opSwapIdx op)
  have hev : evCls.Nodup ∧
      (∀ c ∈ evCls, ClauseValid (b + 60 + n) c ∧ b ≤ c.v1 ∧ c.v3 < b + 60 + n ∧ c.height ≤ 15) ∧
      evCls.Pairwise ClausesNonCrossing ∧
      (∀ c ∈ evCls, c.side = true → ∀ j < n, ¬(c.v1 < evenTopVar n s op j ∧
        evenTopVar n s op j < c.v3)) ∧
      (∀ c ∈ evCls, c.side = false → ∀ j < n, ¬(c.v1 < evenBotVar n s op j ∧
        evenBotVar n s op j < c.v3)) := by
    dsimp only [evCls]
    cases he : opIsEval op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk : opSwapIdx op + 1 < n := hop.resolve_left (by simp [he])
      have hspec := crossoverTemplate_spec
      rw [crossoverClauses_eq_map]
      refine ⟨hspec.1.map (shiftClause_injective _), ?_,
        hspec.2.2.1.map _ (fun _ _ h => shiftClause_nonCrossing h), ?_, ?_⟩
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, h4⟩, hh0⟩ := hspec.2.1 c0 hc0
        exact ⟨⟨by dsimp [shiftClause]; omega, by dsimp [shiftClause]; omega,
            by dsimp [shiftClause]; omega, h4⟩,
          by dsimp [shiftClause]; omega, by dsimp [shiftClause]; omega,
          by dsimp [shiftClause]; omega⟩
      · intro c hc hside j hj
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, _⟩, _⟩ := hspec.2.1 c0 hc0
        have hvis := hspec.2.2.2.1 c0 hc0 hside
        dsimp only [shiftClause, evenTopVar]
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · intro c hc hside j hj
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, _⟩, _⟩ := hspec.2.1 c0 hc0
        have hvis := hspec.2.2.2.2 c0 hc0 hside
        dsimp only [shiftClause, evenBotVar]
        simp only [he, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
    · simp only [↓reduceIte]
      have hspec := evalBoxTemplate_spec (opPa op) (opPb op) (opPc op)
      rw [evalBoxClauses_eq_map]
      refine ⟨hspec.1.map (shiftClause_injective _), ?_,
        hspec.2.2.1.map _ (fun _ _ h => shiftClause_nonCrossing h), ?_, ?_⟩
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, h4⟩, hh0⟩ := hspec.2.1 c0 hc0
        exact ⟨⟨by dsimp [shiftClause]; omega, by dsimp [shiftClause]; omega,
            by dsimp [shiftClause]; omega, h4⟩,
          by dsimp [shiftClause]; omega, by dsimp [shiftClause]; omega, hh0⟩
      · intro c hc hside j hj
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, _⟩, _⟩ := hspec.2.1 c0 hc0
        have hvis := hspec.2.2.2.1 c0 hc0 hside
        dsimp only [shiftClause, evenTopVar]
        simp only [he, ↓reduceIte]
        split_ifs <;> omega
      · intro c hc hside j hj
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        obtain ⟨⟨_, _, _, _⟩, _⟩ := hspec.2.1 c0 hc0
        have hvis := hspec.2.2.2.2 c0 hc0 hside
        dsimp only [shiftClause, evenBotVar]
        simp only [he, ↓reduceIte]
        split_ifs <;> omega
  -- Part B: forceFalse clauses on odd block
  have hff_spec : ∀ u : ℕ,
      (forceFalseClauses u).Nodup ∧
      (∀ c ∈ forceFalseClauses u, u ≤ c.v1 ∧ c.v1 < c.v2 ∧ c.v2 < c.v3 ∧ c.v3 ≤ u + 3 ∧
        1 ≤ c.height ∧ c.height ≤ 2) ∧
      (forceFalseClauses u).Pairwise ClausesNonCrossing := by
    intro u
    have h0pw : (forceFalseClauses 0).Pairwise ClausesNonCrossing := by decide
    have h0cv : ∀ c ∈ forceFalseClauses 0, ClauseValid 4 c := by decide
    have h0nd : (forceFalseClauses 0).Nodup := nodup_of_pairwise_nonCrossing h0cv h0pw
    have hmap : forceFalseClauses u = (forceFalseClauses 0).map (shiftClause u) := by
      simp [forceFalseClauses, shiftClause]
    refine ⟨hmap ▸ h0nd.map (shiftClause_injective u), ?_,
      hmap ▸ h0pw.map _ (fun _ _ h => shiftClause_nonCrossing h)⟩
    intro c hc
    simp only [forceFalseClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> dsimp only <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let oddCls := (List.range n).flatMap fun j =>
    forceFalseClauses (oddFTVar n s j) ++ forceFalseClauses (oddFBVar n s j)
  have hodd_range : ∀ c ∈ oddCls, ∃ j < n,
      (oddFTVar n s j ≤ c.v1 ∧ c.v1 < c.v2 ∧ c.v2 < c.v3 ∧ c.v3 ≤ oddFTVar n s j + 3 ∧
        1 ≤ c.height ∧ c.height ≤ 2) ∨
      (oddFBVar n s j ≤ c.v1 ∧ c.v1 < c.v2 ∧ c.v2 < c.v3 ∧ c.v3 ≤ oddFBVar n s j + 3 ∧
        1 ≤ c.height ∧ c.height ≤ 2) := by
    intro c hc
    obtain ⟨j, hj, hc'⟩ := List.mem_flatMap.mp hc
    refine ⟨j, List.mem_range.mp hj, ?_⟩
    rcases List.mem_append.mp hc' with h1 | h2
    · exact Or.inl ((hff_spec _).2.1 c h1)
    · exact Or.inr ((hff_spec _).2.1 c h2)
  have hodd_nd : oddCls.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hff_spec _).1, (hff_spec _).1, fun c1 h1 c2 h2 heq => ?_⟩
      subst heq
      have a := (hff_spec _).2.1 c1 h1
      have b' := (hff_spec _).2.1 c1 h2
      dsimp only [oddFTVar, oddFBVar] at a b'
      omega
    · exact (List.nodup_range (n := n)).imp_of_mem fun {j1 j2} hj1 hj2 hne => by
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro c hc1 hc2
        have hb1 : oddFTVar n s j1 ≤ c.v1 ∧ c.v1 < c.v3 ∧ c.v3 ≤ oddFBVar n s j1 + 3 := by
          rcases List.mem_append.mp hc1 with h | h <;>
            have := (hff_spec _).2.1 c h <;> dsimp only [oddFTVar, oddFBVar] at * <;> omega
        have hb2 : oddFTVar n s j2 ≤ c.v1 ∧ c.v1 < c.v3 ∧ c.v3 ≤ oddFBVar n s j2 + 3 := by
          rcases List.mem_append.mp hc2 with h | h <;>
            have := (hff_spec _).2.1 c h <;> dsimp only [oddFTVar, oddFBVar] at * <;> omega
        dsimp only [oddFTVar, oddFBVar] at hb1 hb2
        omega
  have hodd_pw : oddCls.Pairwise ClausesNonCrossing := by
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨(hff_spec _).2.2, (hff_spec _).2.2, fun c1 h1 c2 h2 => ?_⟩
      have a := (hff_spec _).2.1 c1 h1
      have b' := (hff_spec _).2.1 c2 h2
      dsimp only [oddFTVar, oddFBVar] at a b'
      exact Or.inr (Or.inl (by omega))
    · exact (List.pairwise_lt_range (n := n)).imp fun {j1 j2} hlt c1 hc1 c2 hc2 => by
        have hb1 : c1.v3 ≤ oddFBVar n s j1 + 3 := by
          rcases List.mem_append.mp hc1 with h | h <;>
            have := (hff_spec _).2.1 c1 h <;> dsimp only [oddFTVar, oddFBVar] at * <;> omega
        have hb2 : oddFTVar n s j2 ≤ c2.v1 := by
          rcases List.mem_append.mp hc2 with h | h <;>
            have := (hff_spec _).2.1 c2 h <;> dsimp only [oddFTVar, oddFBVar] at * <;> omega
        dsimp only [oddFTVar, oddFBVar] at hb1 hb2
        exact Or.inr (Or.inl (by omega))
  -- Combine evCls and oddCls (evCls < b + 60 + n ≤ oddCls!)
  change (evCls ++ oddCls).Nodup ∧ _ ∧ (evCls ++ oddCls).Pairwise ClausesNonCrossing ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hev.1, hodd_nd, fun c1 h1 c2 h2 heq => ?_⟩
    subst heq
    have a := hev.2.1 c1 h1
    obtain ⟨j, hj, hb⟩ := hodd_range c1 h2
    rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb <;> omega
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨hv, hlo, hhi, hh⟩ := hev.2.1 c h1
      exact ⟨⟨hv.1, hv.2.1, by rw [← stepBase, hb_next]; omega, hv.2.2.2⟩,
        hlo, by rw [hb_next]; omega, hh⟩
    · obtain ⟨j, hj, hb⟩ := hodd_range c h2
      rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb <;>
        exact ⟨⟨hb.2.1, hb.2.2.1, by rw [← stepBase, hb_next]; omega, hb.2.2.2.2.1⟩,
          by omega, by rw [hb_next]; omega, by omega⟩
  · rw [List.pairwise_append]
    refine ⟨hev.2.2.1, hodd_pw, fun c1 h1 c2 h2 => ?_⟩
    have a := hev.2.1 c1 h1
    obtain ⟨j, hj, hb⟩ := hodd_range c2 h2
    rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb <;>
      exact Or.inr (Or.inl (by omega))
  · intro c hc hside
    rcases List.mem_append.mp hc with h1 | h2
    · have a := hev.2.1 c h1
      refine ⟨hev.2.2.2.1 c h1 hside, fun j _ => ?_, fun j _ => ?_⟩ <;>
        dsimp only [oddFTVar, oddWireVar] <;> omega
    · obtain ⟨k, hk, hb⟩ := hodd_range c h2
      refine ⟨fun j hj => ?_, fun j _ => ?_, fun j _ => ?_⟩
      · have htop := evenTopVar_lt n s op hn hop hj
        rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb <;> omega
      · rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb ⊢ <;> omega
      · rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar, oddWireVar] at hb ⊢ <;> omega
  · intro c hc hside
    rcases List.mem_append.mp hc with h1 | h2
    · have a := hev.2.1 c h1
      refine ⟨hev.2.2.2.2 c h1 hside, fun j _ => ?_, fun j _ => ?_, fun j _ => ?_⟩ <;>
        dsimp only [oddFTVar, oddWireVar, oddFBVar] <;> omega
    · obtain ⟨k, hk, hb⟩ := hodd_range c h2
      refine ⟨fun j hj => ?_, fun j _ => ?_, fun j _ => ?_, fun j _ => ?_⟩
      · have hbot := evenBotVar_lt n s op hn hop hj
        rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb <;> omega
      · rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb ⊢ <;> omega
      · rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar, oddWireVar] at hb ⊢ <;> omega
      · rcases hb with hb | hb <;> dsimp only [oddFTVar, oddFBVar] at hb ⊢ <;> omega

lemma compileOps_valid {n : ℕ} {ops : List RP3Op} (hn : 3 ≤ n) (hne : ops ≠ [])
    (hops : ∀ op ∈ ops, opValid n op) :
    IsValidRP3SAT (compileOps n ops) := by
  let S := ops.length
  have hS : 1 ≤ S := List.length_pos_of_ne_nil hne
  let op0 := ops.headD (mkEvalOp false false false)
  have hop0 : opValid n op0 := by
    cases ops with
    | nil => exact (hne rfl).elim
    | cons a _ => exact hops a List.mem_cons_self
  have hop_get : ∀ s (hs : s < S), opValid n (ops[s]'hs) := fun s hs => hops _ (List.getElem_mem hs)
  have hmem_zipIdx : ∀ {l : List RP3Op} {p : RP3Op × ℕ},
      p ∈ l.zipIdx → ∃ (h : p.2 < l.length), l[p.2]'h = p.1 := by
    intro l p hp
    have h2 := List.mem_zipIdx hp
    simp only [Nat.zero_le, tsub_zero, Nat.zero_add, true_and] at h2
    exact ⟨h2.1, h2.2.symm⟩
  let internal := ops.zipIdx.flatMap fun p => stepInternalClauses n p.2 p.1
  let topR := ops.zipIdx.flatMap fun p => stepTopRainbow n p.2 p.1
  let botR := (ops.drop 1).zipIdx.flatMap fun p => stepBotRainbow n p.2 p.1
  let closeR := closingBotRainbow n S op0
  have hzip_pw : ∀ (l : List RP3Op),
      l.zipIdx.Pairwise (fun p1 p2 => p1.2 < p2.2) := by
    intro l
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_zipIdx]
    omega
  -- Helper: bounds for each of the 4 clause groups
  have hint_mem : ∀ c ∈ internal, ∃ (s : ℕ) (hs : s < S),
      c ∈ stepInternalClauses n s (ops[s]'hs) := by
    intro c hc
    obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨hs, hpeq⟩ := hmem_zipIdx hp
    exact ⟨p.2, hs, hpeq.symm ▸ hc'⟩
  have htop_mem : ∀ c ∈ topR, ∃ (s : ℕ) (hs : s < S) (k : ℕ) (hk : k < n),
      c = ⟨evenTopVar n s (ops[s]'hs) (n - 1 - k), oddFTVar n s k, oddWireVar n s k,
        false, true, true, true, 20 + k⟩ := by
    intro c hc
    obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨hs, hpeq⟩ := hmem_zipIdx hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
    exact ⟨p.2, hs, k, List.mem_range.mp hk, by simp [hpeq]⟩
  have hbot_mem : ∀ c ∈ botR, ∃ (s : ℕ) (hs : s + 1 < S) (k : ℕ) (hk : k < n),
      c = ⟨oddWireVar n s (n - 1 - k), oddFBVar n s (n - 1 - k),
        evenBotVar n (s + 1) (ops[s + 1]'hs) k, false, true, true, false, 20 + k⟩ := by
    intro c hc
    obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨hs', hpeq⟩ := hmem_zipIdx hp
    have hs : p.2 + 1 < S := by rw [List.length_drop] at hs'; omega
    have hop_eq : ops[p.2 + 1]'hs = p.1 := by
      rw [← hpeq, List.getElem_drop]; congr 1; omega
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
    exact ⟨p.2, hs, k, List.mem_range.mp hk, by simp [hop_eq]⟩
  have hclose_mem : ∀ c ∈ closeR, ∃ (k : ℕ) (hk : k < n),
      c = ⟨evenBotVar n 0 op0 (n - 1 - k), oddFTVar n (S - 1) k, oddWireVar n (S - 1) k,
        true, true, false, false, 20 + n + k⟩ := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  have hstep_le : ∀ a b, a ≤ b → stepBase n a ≤ stepBase n b := fun a b hab =>
    Nat.mul_le_mul_right _ hab
  have hstep_lt : ∀ a b, a < b → stepBase n a + stepStride n ≤ stepBase n b := by
    intro a b hab
    have h1 : (a + 1) * stepStride n ≤ b * stepStride n := Nat.mul_le_mul_right _ hab
    simp only [stepBase] at *; nlinarith
  -- 1. ClauseValid for all 4 groups
  have hcv : ∀ c ∈ internal ++ topR ++ botR ++ closeR, ClauseValid (S * stepStride n) c := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((h | h) | h) | h
    · obtain ⟨s, hs, hcs⟩ := hint_mem c h
      have hsp := (stepInternalClauses_spec hn (hop_get s hs)).2.1 c hcs
      have hle : (s + 1) * stepStride n ≤ S * stepStride n := Nat.mul_le_mul_right _ hs
      exact ⟨hsp.1.1, hsp.1.2.1, lt_of_lt_of_le hsp.1.2.2.1 hle, hsp.1.2.2.2⟩
    · obtain ⟨s, hs, k, hk, rfl⟩ := htop_mem c h
      have ht := evenTopVar_lt n s (ops[s]'hs) hn (hop_get s hs) (j := n - 1 - k) (by omega)
      have hle : stepBase n (s + 1) ≤ S * stepStride n := Nat.mul_le_mul_right _ hs
      have hnext : stepBase n (s + 1) = stepBase n s + 60 + 10 * n := by
        simp [stepBase, stepStride]; ring
      rw [clauseValid_iff]; dsimp only [oddFTVar, oddWireVar]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · obtain ⟨s, hs, k, hk, rfl⟩ := hbot_mem c h
      have hb := evenBotVar_lt n (s + 1) (ops[s + 1]'hs) hn (hop_get (s + 1) hs) hk
      have hle : stepBase n (s + 1) + 60 + n ≤ S * stepStride n := by
        have h1 : (s + 2) * stepStride n ≤ S * stepStride n := Nat.mul_le_mul_right _ hs
        simp only [stepBase, stepStride] at *; nlinarith
      have hnext : stepBase n (s + 1) = stepBase n s + 60 + 10 * n := by
        simp [stepBase, stepStride]; ring
      rw [clauseValid_iff]; dsimp only [oddWireVar, oddFBVar]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := hclose_mem c h
      have hb0 := evenBotVar_lt n 0 op0 hn hop0 (j := n - 1 - k) (by omega)
      have hS1 : stepBase n (S - 1) + 60 + 10 * n = S * stepStride n := by
        have : S - 1 + 1 = S := by omega
        calc stepBase n (S - 1) + 60 + 10 * n = (S - 1 + 1) * stepStride n := by
              simp [stepBase, stepStride]; ring
          _ = S * stepStride n := by rw [this]
      have hle0 : stepBase n 0 ≤ stepBase n (S - 1) := by simp [stepBase]
      rw [clauseValid_iff]; dsimp only [oddFTVar, oddWireVar]
      exact ⟨by omega, by omega, by omega, by omega⟩
  -- 2. Pairwise ClausesNonCrossing + Nodup (note: distinct heights or disjoint spans imply ≠!)
  have hnc_ne : ∀ c1 c2, ClausesNonCrossing c1 c2 →
      ClauseValid (S * stepStride n) c1 → ClauseValid (S * stepStride n) c2 → c1 ≠ c2 := by
    intro c1 c2 hnc hv1 hv2 heq
    subst heq
    rcases hv1 with ⟨_, _, _, _⟩
    rcases hnc with hs | hd1 | hd2 | h12 | h21
    · exact hs rfl
    · omega
    · omega
    · omega
    · omega
  have hpw_int : internal.Pairwise ClausesNonCrossing := by
    rw [List.pairwise_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hs, hpeq⟩ := hmem_zipIdx hp
      exact (stepInternalClauses_spec hn (hpeq ▸ hop_get p.2 hs)).2.2.1
    · exact (hzip_pw ops).imp_of_mem fun {p1 p2} hp1 hp2 hlt c1 hc1 c2 hc2 => by
        obtain ⟨hs1, heq1⟩ := hmem_zipIdx hp1
        obtain ⟨hs2, heq2⟩ := hmem_zipIdx hp2
        have h1 := (stepInternalClauses_spec hn (heq1 ▸ hop_get p1.2 hs1)).2.1 c1 hc1
        have h2 := (stepInternalClauses_spec hn (heq2 ▸ hop_get p2.2 hs2)).2.1 c2 hc2
        have hle := hstep_le (p1.2 + 1) p2.2 hlt
        exact Or.inr (Or.inl (by omega))
  have hpw_top : topR.Pairwise ClausesNonCrossing := by
    rw [List.pairwise_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨hs, hpeq⟩ := hmem_zipIdx hp
      rw [stepTopRainbow, List.pairwise_map]
      exact (List.pairwise_lt_range (n := n)).imp_of_mem fun {k1 k2} hk1 hk2 hlt => by
        rw [List.mem_range] at hk1 hk2
        have hmono := evenTopVar_strictMono n p.2 p.1 (j1 := n - 1 - k2) (j2 := n - 1 - k1)
          (by omega)
        rw [clausesNonCrossing_iff]; dsimp only [oddFTVar, oddWireVar]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
    · exact (hzip_pw ops).imp_of_mem fun {p1 p2} hp1 hp2 hlt c1 hc1 c2 hc2 => by
        obtain ⟨hs1, heq1⟩ := hmem_zipIdx hp1
        obtain ⟨hs2, heq2⟩ := hmem_zipIdx hp2
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hc1
        obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hc2
        rw [List.mem_range] at hk1 hk2
        have ht2 := evenTopVar_lt n p2.2 p2.1 hn (heq2 ▸ hop_get p2.2 hs2)
          (j := n - 1 - k2) (by omega)
        have hgap := hstep_lt p1.2 p2.2 hlt
        rw [clausesNonCrossing_iff]; dsimp only [oddWireVar, stepStride] at hgap ⊢
        exact Or.inr (Or.inl (by omega))
  have hpw_bot : botR.Pairwise ClausesNonCrossing := by
    rw [List.pairwise_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [stepBotRainbow, List.pairwise_map]
      exact (List.pairwise_lt_range (n := n)).imp_of_mem fun {k1 k2} hk1 hk2 hlt => by
        rw [List.mem_range] at hk1 hk2
        have hmono := evenBotVar_strictMono n (p.2 + 1) p.1 hlt
        rw [clausesNonCrossing_iff]; dsimp only [oddWireVar, oddFBVar]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
    · exact (hzip_pw (ops.drop 1)).imp_of_mem fun {p1 p2} hp1 hp2 hlt c1 hc1 c2 hc2 => by
        obtain ⟨hs1', heq1⟩ := hmem_zipIdx hp1
        have hs1 : p1.2 + 1 < S := by rw [List.length_drop] at hs1'; omega
        have hop1 : opValid n p1.1 := by
          have := hop_get (p1.2 + 1) hs1
          rw [← heq1, List.getElem_drop]; simpa [Nat.add_comm] using this
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hc1
        obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hc2
        rw [List.mem_range] at hk1 hk2
        have hb1 := evenBotVar_lt n (p1.2 + 1) p1.1 hn hop1 hk1
        have hle := hstep_le (p1.2 + 1) p2.2 hlt
        rw [clausesNonCrossing_iff]; dsimp only [oddWireVar]
        exact Or.inr (Or.inl (by omega))
  have hpw_close : closeR.Pairwise ClausesNonCrossing := by
    dsimp only [closeR]
    rw [closingBotRainbow, List.pairwise_map]
    exact (List.pairwise_lt_range (n := n)).imp_of_mem fun {k1 k2} hk1 hk2 hlt => by
      rw [List.mem_range] at hk1 hk2
      have hmono := evenBotVar_strictMono n 0 op0 (j1 := n - 1 - k2) (j2 := n - 1 - k1) (by omega)
      rw [clausesNonCrossing_iff]; dsimp only [oddFTVar, oddWireVar]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  -- Cross-group non-crossing proofs
  have h_int_top : ∀ c1 ∈ internal, ∀ c2 ∈ topR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨s1, hs1, h1⟩ := hint_mem c1 hc1
    obtain ⟨s2, hs2, k, hk, rfl⟩ := htop_mem c2 hc2
    rw [clausesNonCrossing_iff]; dsimp only
    have hsp1 := stepInternalClauses_spec (s := s1) hn (hop_get s1 hs1)
    have hb1 := hsp1.2.1 c1 h1
    have ht2 := evenTopVar_lt n s2 (ops[s2]'hs2) hn (hop_get s2 hs2) (j := n - 1 - k) (by omega)
    by_cases hside : c1.side = true
    · rcases lt_trichotomy s1 s2 with hlt | rfl | hgt
      · have hle := hstep_le (s1 + 1) s2 hlt
        exact Or.inr (Or.inl (by omega))
      · have hvis := hsp1.2.2.2.1 c1 h1 hside
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
          hvis.1 (n - 1 - k) (by omega), hvis.2.1 k hk, hvis.2.2 k hk⟩)))
      · have hgap := hstep_lt s2 s1 hgt
        dsimp only [oddWireVar, stepStride] at hgap ⊢
        exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inl (by simp [hside])
  have h_int_bot : ∀ c1 ∈ internal, ∀ c2 ∈ botR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨s1, hs1, h1⟩ := hint_mem c1 hc1
    obtain ⟨s2, hs2, k, hk, rfl⟩ := hbot_mem c2 hc2
    rw [clausesNonCrossing_iff]; dsimp only
    have hsp1 := stepInternalClauses_spec (s := s1) hn (hop_get s1 hs1)
    have hb1 := hsp1.2.1 c1 h1
    by_cases hside : c1.side = false
    · by_cases hlt : s1 < s2
      · have hle := hstep_le (s1 + 1) s2 hlt
        dsimp only [oddWireVar]
        exact Or.inr (Or.inl (by omega))
      · by_cases heq1 : s1 = s2
        · subst heq1
          have hvis := hsp1.2.2.2.2 c1 h1 hside
          have hb2 := evenBotVar_lt n (s1 + 1) (ops[s1 + 1]'hs2) hn (hop_get (s1 + 1) hs2) hk
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
            hvis.2.2.1 (n - 1 - k) (by omega), hvis.2.2.2 (n - 1 - k) (by omega), by omega⟩)))
        · by_cases heq2 : s1 = s2 + 1
          · subst heq2
            have hvis := hsp1.2.2.2.2 c1 h1 hside
            have hgap := hstep_lt s2 (s2 + 1) (Nat.lt_succ_self s2)
            dsimp only [oddWireVar, oddFBVar, stepStride] at hgap ⊢
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hvis.1 k hk⟩)))
          · have hgt : s2 + 1 < s1 := by omega
            have hb2 := evenBotVar_lt n (s2 + 1) (ops[s2 + 1]'hs2) hn (hop_get (s2 + 1) hs2) hk
            have hgap := hstep_lt (s2 + 1) s1 hgt
            dsimp only [stepStride] at hgap
            exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inl (by cases h : c1.side <;> simp_all)
  have h_int_close : ∀ c1 ∈ internal, ∀ c2 ∈ closeR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨s1, hs1, h1⟩ := hint_mem c1 hc1
    obtain ⟨k, hk, rfl⟩ := hclose_mem c2 hc2
    rw [clausesNonCrossing_iff]; dsimp only
    have hsp1 := stepInternalClauses_spec (s := s1) hn (hop_get s1 hs1)
    have hb1 := hsp1.2.1 c1 h1
    by_cases hside : c1.side = false
    · have hvis := hsp1.2.2.2.2 c1 h1 hside
      have h0 : ¬(c1.v1 < evenBotVar n 0 op0 (n - 1 - k) ∧
          evenBotVar n 0 op0 (n - 1 - k) < c1.v3) := by
        by_cases hs0 : s1 = 0
        · subst hs0
          have hop_eq : ops[0]'hs1 = op0 := by
            cases ops with
            | nil => exact (hne rfl).elim
            | cons a _ => rfl
          rw [← hop_eq]; exact hvis.1 (n - 1 - k) (by omega)
        · have hb0 := evenBotVar_lt n 0 op0 hn hop0 (j := n - 1 - k) (by omega)
          have hgap := hstep_lt 0 s1 (by omega)
          dsimp only [stepStride] at hgap; omega
      have hft : ¬(c1.v1 < oddFTVar n (S - 1) k ∧ oddFTVar n (S - 1) k < c1.v3) := by
        by_cases hlast : s1 = S - 1
        · subst hlast; exact hvis.2.1 k hk
        · have hle := hstep_le (s1 + 1) (S - 1) (by omega)
          dsimp only [oddFTVar]; omega
      have hwr : ¬(c1.v1 < oddWireVar n (S - 1) k ∧ oddWireVar n (S - 1) k < c1.v3) := by
        by_cases hlast : s1 = S - 1
        · subst hlast; exact hvis.2.2.1 k hk
        · have hle := hstep_le (s1 + 1) (S - 1) (by omega)
          dsimp only [oddWireVar]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h0, hft, hwr⟩)))
    · exact Or.inl (by cases h : c1.side <;> simp_all)
  have h_top_bot : ∀ c1 ∈ topR, ∀ c2 ∈ botR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨_, _, _, _, rfl⟩ := htop_mem c1 hc1
    obtain ⟨_, _, _, _, rfl⟩ := hbot_mem c2 hc2
    exact Or.inl (by simp)
  have h_top_close : ∀ c1 ∈ topR, ∀ c2 ∈ closeR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨_, _, _, _, rfl⟩ := htop_mem c1 hc1
    obtain ⟨_, _, rfl⟩ := hclose_mem c2 hc2
    exact Or.inl (by simp)
  have h_bot_close : ∀ c1 ∈ botR, ∀ c2 ∈ closeR, ClausesNonCrossing c1 c2 := by
    intro c1 hc1 c2 hc2
    obtain ⟨s, hs, k1, hk1, rfl⟩ := hbot_mem c1 hc1
    obtain ⟨k2, hk2, rfl⟩ := hclose_mem c2 hc2
    have hb0 := evenBotVar_lt n 0 op0 hn hop0 (j := n - 1 - k2) (by omega)
    have hgap0 := hstep_le 0 s (Nat.zero_le s)
    have hbs1 := evenBotVar_lt n (s + 1) (ops[s + 1]'hs) hn (hop_get (s + 1) hs) hk1
    have hle_last := hstep_le (s + 1) (S - 1) (by omega)
    rw [clausesNonCrossing_iff]; dsimp only [oddWireVar, oddFBVar, oddFTVar]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  have hpw_all : (internal ++ topR ++ botR ++ closeR).Pairwise ClausesNonCrossing := by
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨⟨hpw_int, hpw_top, h_int_top⟩, hpw_bot, fun c1 h1 c2 h2 => ?_⟩, hpw_close,
      fun c1 h1 c2 h2 => ?_⟩
    · rcases List.mem_append.mp h1 with h | h
      · exact h_int_bot c1 h c2 h2
      · exact h_top_bot c1 h c2 h2
    · rcases List.mem_append.mp h1 with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact h_int_close c1 h' c2 h2
        · exact h_top_close c1 h' c2 h2
      · exact h_bot_close c1 h c2 h2
  have hnd_all : (internal ++ topR ++ botR ++ closeR).Nodup :=
    hpw_all.imp_of_mem fun {c1 c2} h1 h2 hnc => hnc_ne c1 c2 hnc (hcv c1 h1) (hcv c2 h2)
  have hcl_pos : 1 ≤ (internal ++ topR ++ botR ++ closeR).length := by
    have hlen : closeR.length = n := by simp [closeR, closingBotRainbow]
    simp only [List.length_append, hlen]; omega
  refine ⟨?_, hcl_pos, hnd_all, hcv, hpw_all⟩
  dsimp only [compileOps, stepStride]
  nlinarith

end Papers.arxiv_1809_07214
