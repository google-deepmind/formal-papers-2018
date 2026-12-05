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

public import Papers.arxiv_1811_00483.WidthExpTimeEnc
public import Papers.arxiv_1811_00483.WidthExpTimeUpper
public import Papers.arxiv_1811_00483.WidthNoDupUpper
public import CslibFrontier.Computability.Complexity.Reduction

import Papers.arxiv_1811_00483.CombinatorialGameHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# EXPTIME-Completeness of NFA Width, Multipebble Simulation, and $\omega$-Automaton Width

This module completes Section 6 of Denis Kuperberg and Anirban Majumdar,
*Computing the Width of Non-deterministic Automata* (`arXiv:1811.00483`), proving polynomial-time
computability of the concrete reduction `gcToWidthInstance` and deriving all EXPTIME-completeness
and EXPTIME-hardness results of Section 6:

* Theorem `thm:EXPc` (`main.tex:755, 1289`): `WidthProblem` is EXPTIME-complete.
* Theorem (`main.tex:1295`): `UnivSafetyWidthProblem` is EXPTIME-complete.
* Corollary (`main.tex:1302`): `MultipebbleSimProblem` and `TrivUnivSafetySimProblem` are
  EXPTIME-complete.
* Remark `rem:notdup` (`main.tex:1308`): `WidthNoDupProblem` and `KSimNoDupProblem` are
  EXPTIME-complete.
* Remark `rem:omega` (`main.tex:1312`): `SafetyOmegaWidthProblem`, `BuchiWidthProblem`,
  `CoBuchiWidthProblem`, and `ParityWidthProblem` are EXPTIME-hard.

## Main results

* `widthProblem_expComplete`, `univSafetyWidthProblem_expComplete`
* `multipebbleSim_expComplete`, `trivUnivSafetySim_expComplete`
* `widthNoDup_expComplete`, `ksimNoDup_expComplete`
* `safetyOmegaWidth_expHard`, `buchiWidth_expHard`, `coBuchiWidth_expHard`, `parityWidth_expHard`
-/

public section

namespace Papers.arxiv_1811_00483

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Local Polynomial-Time Combinator Shorthands -/

private theorem pAnd {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem pOr {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  ComputableInPolyTime.bool_or' hf hg

private theorem pNot {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

private theorem pUAdd {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x + g x) encIn encUnary :=
  ComputableInPolyTime.unary_add' hf hg

private theorem pUSub {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x - g x) encIn encUnary :=
  ComputableInPolyTime.unary_sub' hf hg

private theorem pUMul {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x * g x) encIn encUnary :=
  ComputableInPolyTime.unary_mul' hf hg

private theorem pUEq {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private theorem pULt {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private theorem pULe {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
  ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private theorem pInRange {α : Type} {encIn : α ↪ List Bool} {lo hi a : α → ℕ}
    (hlo : ComputableInPolyTime lo encIn encUnary)
    (hhi : ComputableInPolyTime hi encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => decide (lo x ≤ a x) && decide (a x < hi x)) encIn encBool :=
  pAnd (pULe hlo ha) (pULt ha hhi)

/-! ### Polynomial-Time Computability of `gcToEncNFA` and `gcToWidthInstance` -/

private theorem computableInPolyTime_gcNv : ComputableInPolyTime gcNv encGcInstance encUnary :=
  ComputableInPolyTime.length_bits.comp computableInPolyTime_gcInitVal

private theorem computableInPolyTime_gcN0 : ComputableInPolyTime gcN0 encGcInstance encUnary :=
  ComputableInPolyTime.binary_min_unary' computableInPolyTime_gcNv computableInPolyTime_gcNumVars0

private theorem computableInPolyTime_gcN1 : ComputableInPolyTime gcN1 encGcInstance encUnary :=
  ComputableInPolyTime.binary_min_unary' computableInPolyTime_gcNv computableInPolyTime_gcNumVars1

private theorem computableInPolyTime_gcM : ComputableInPolyTime gcM encGcInstance encUnary :=
  (ComputableInPolyTime.length_list encGcClause).comp computableInPolyTime_gcClauses

private theorem computableInPolyTime_gcRedNumB :
    ComputableInPolyTime gcRedNumB encGcInstance encUnary :=
  pUAdd (.const 1) (pUMul (.const 2) computableInPolyTime_gcNv)

private theorem computableInPolyTime_gcRedNumC :
    ComputableInPolyTime gcRedNumC encGcInstance encUnary :=
  pUAdd (pUAdd computableInPolyTime_gcN1 computableInPolyTime_gcM) (.const 7)

private theorem computableInPolyTime_gcRedNumStates :
    ComputableInPolyTime gcRedNumStates encGcInstance encUnary :=
  pUAdd (.const 1) (pUMul computableInPolyTime_gcRedNumB computableInPolyTime_gcRedNumC)

private theorem computableInPolyTime_gcRedNumAlpha :
    ComputableInPolyTime gcRedNumAlpha encGcInstance encUnary :=
  pUAdd (pUAdd (pUAdd (pUMul (.const 5) computableInPolyTime_gcNv)
    (pUMul (.const 2) computableInPolyTime_gcN1)) computableInPolyTime_gcM) (.const 2)

private theorem computableInPolyTime_gcWellFormedBool :
    ComputableInPolyTime GcInstance.wellFormedBool encGcInstance encBool := by
  have hn0 : ComputableInPolyTime GcInstance.numVars0 encGcInstance encNat :=
    computableInPolyTime_gcNumVars0
  have hn1 : ComputableInPolyTime GcInstance.numVars1 encGcInstance encNat :=
    computableInPolyTime_gcNumVars1
  have hsum : ComputableInPolyTime (fun I => I.numVars0 + I.numVars1 + 1)
      encGcInstance encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hn0 hn1) (.const 1)
  have hlen : ComputableInPolyTime (fun I => I.initVal.length) encGcInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_gcNv
  have h1 := ComputableInPolyTime.decide_eq' hlen hsum
  have hcl : ComputableInPolyTime
      (fun p : GcInstance × GcClause =>
        decide (p.2.1.1.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.1.2.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.2.1.1 < p.1.numVars0 + p.1.numVars1 + 1) &&
        decide (p.2.2.2.1 < p.1.numVars0 + p.1.numVars1 + 1))
      (encPair encGcInstance encGcClause) encBool := by
    have hS := hsum.comp (ComputableInPolyTime.fst encGcInstance encGcClause)
    have hc := ComputableInPolyTime.snd encGcInstance encGcClause
    have hl1 := (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.fst encGcLit encGcLit).comp
        ((ComputableInPolyTime.fst (encPair encGcLit encGcLit)
          (encPair encGcLit encGcLit)).comp hc))
    have hl2 := (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.snd encGcLit encGcLit).comp
        ((ComputableInPolyTime.fst (encPair encGcLit encGcLit)
          (encPair encGcLit encGcLit)).comp hc))
    have hl3 := (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.fst encGcLit encGcLit).comp
        ((ComputableInPolyTime.snd (encPair encGcLit encGcLit)
          (encPair encGcLit encGcLit)).comp hc))
    have hl4 := (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.snd encGcLit encGcLit).comp
        ((ComputableInPolyTime.snd (encPair encGcLit encGcLit)
          (encPair encGcLit encGcLit)).comp hc))
    exact pAnd (pAnd (pAnd (ComputableInPolyTime.binary_lt' hl1 hS)
      (ComputableInPolyTime.binary_lt' hl2 hS))
      (ComputableInPolyTime.binary_lt' hl3 hS))
      (ComputableInPolyTime.binary_lt' hl4 hS)
  have hall : ComputableInPolyTime
      (fun I : GcInstance => I.clauses.all fun c =>
        decide (c.1.1.1 < I.numVars0 + I.numVars1 + 1) &&
        decide (c.1.2.1 < I.numVars0 + I.numVars1 + 1) &&
        decide (c.2.1.1 < I.numVars0 + I.numVars1 + 1) &&
        decide (c.2.2.1 < I.numVars0 + I.numVars1 + 1))
      encGcInstance encBool :=
    ComputableInPolyTime.allWithInput computableInPolyTime_gcClauses hcl
  refine (pAnd h1 hall).of_enc_eq fun I => congrArg encBool ?_
  rw [Bool.eq_iff_iff, GcInstance.wellFormedBool_eq_true_iff, GcInstance.wellFormed_iff,
    GcInstance.numVars_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private theorem computableInPolyTime_clauseHasLitExec (b : Bool) :
    ComputableInPolyTime (fun p : GcClause × ℕ => clauseHasLitExec p.1 p.2 b)
      (encPair encGcClause encUnary) encBool := by
  let encP := encPair encGcClause encUnary
  have hc := ComputableInPolyTime.fst encGcClause encUnary
  have hv := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encGcClause encUnary)
  have hvb := hv.prod (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) b)
  have hl1 := (ComputableInPolyTime.fst encGcLit encGcLit).comp
    ((ComputableInPolyTime.fst (encPair encGcLit encGcLit) (encPair encGcLit encGcLit)).comp hc)
  have hl2 := (ComputableInPolyTime.snd encGcLit encGcLit).comp
    ((ComputableInPolyTime.fst (encPair encGcLit encGcLit) (encPair encGcLit encGcLit)).comp hc)
  have hl3 := (ComputableInPolyTime.fst encGcLit encGcLit).comp
    ((ComputableInPolyTime.snd (encPair encGcLit encGcLit) (encPair encGcLit encGcLit)).comp hc)
  have hl4 := (ComputableInPolyTime.snd encGcLit encGcLit).comp
    ((ComputableInPolyTime.snd (encPair encGcLit encGcLit) (encPair encGcLit encGcLit)).comp hc)
  have hdec := pOr (pOr (pOr
    (ComputableInPolyTime.decide_eq' hl1 hvb)
    (ComputableInPolyTime.decide_eq' hl2 hvb))
    (ComputableInPolyTime.decide_eq' hl3 hvb))
    (ComputableInPolyTime.decide_eq' hl4 hvb)
  refine hdec.of_enc_eq fun p => congrArg encBool ?_
  rw [Bool.eq_iff_iff, clauseHasLitExec_eq, gcClauseHasLit_eq_true_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  rfl

private theorem computableInPolyTime_redStartLoopCNat :
    ComputableInPolyTime (fun p : GcInstance × ℕ => redStartLoopCNat p.1 p.2)
      (encPair encGcInstance encUnary) encUnary := by
  have hI := ComputableInPolyTime.fst encGcInstance encUnary
  have ha := ComputableInPolyTime.snd encGcInstance encUnary
  have hnv := computableInPolyTime_gcNv.comp hI
  have hn1 := computableInPolyTime_gcN1.comp hI
  have hnC := computableInPolyTime_gcRedNumC.comp hI
  have hlo := pUAdd (.const 2) (pUMul (.const 2) hnv)
  have hhi := pUAdd hlo (pUMul (.const 2) hn1)
  exact ComputableInPolyTime.ite' (pULt (.const 0) hn1)
    (ComputableInPolyTime.ite' (pInRange hlo hhi ha) (.const 6) hnC)
    (ComputableInPolyTime.ite' (pUEq ha (.const 1)) (pUAdd (.const 6) hn1) hnC)

private theorem computableInPolyTime_redStepCNat :
    ComputableInPolyTime (fun p : (GcInstance × ℕ) × ℕ => redStepCNat p.1.1 p.1.2 p.2)
      (encPair (encPair encGcInstance encUnary) encUnary) encUnary := by
  let encP := encPair (encPair encGcInstance encUnary) encUnary
  have hI := (ComputableInPolyTime.fst encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have hqc := (ComputableInPolyTime.snd encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have ha := ComputableInPolyTime.snd (encPair encGcInstance encUnary) encUnary
  have hnv := computableInPolyTime_gcNv.comp hI
  have hn1 := computableInPolyTime_gcN1.comp hI
  have hm := computableInPolyTime_gcM.comp hI
  have hnC := computableInPolyTime_gcRedNumC.comp hI
  have hloop := computableInPolyTime_redStartLoopCNat.comp (hI.prod ha)
  have h2nv := pUAdd (.const 2) (pUMul (.const 2) hnv)
  have h2nv2n1 := pUAdd h2nv (pUMul (.const 2) hn1)
  have h4nv2n1 := pUAdd (pUAdd (.const 2) (pUMul (.const 4) hnv)) (pUMul (.const 2) hn1)
  have h4nv2n1m := pUAdd h4nv2n1 hm
  have h5nv2n1m := pUAdd (pUAdd (pUAdd (.const 2) (pUMul (.const 5) hnv)) (pUMul (.const 2) hn1)) hm
  have h5n1 := pUAdd (.const 5) hn1
  have h6n1 := pUAdd (.const 6) hn1
  have h6n1m := pUAdd h6n1 hm
  have hcl : ComputableInPolyTime
      (fun p : (GcInstance × ℕ) × ℕ => p.1.1.clauses.getD (p.1.2 - (6 + gcN1 p.1.1)) default)
      encP encGcClause :=
    ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_gcClauses.comp hI) (pUSub hqc h6n1) default
  have hrange : ComputableInPolyTime (fun p : (GcInstance × ℕ) × ℕ => List.range (gcNv p.1.1))
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp hnv
  have hcheck : ComputableInPolyTime
      (fun q : ((GcInstance × ℕ) × ℕ) × ℕ =>
        (decide (q.1.2 = 2 + 2 * q.2) &&
          clauseHasLitExec (q.1.1.1.clauses.getD (q.1.1.2 - (6 + gcN1 q.1.1.1)) default)
            q.2 false) ||
        (decide (q.1.2 = 2 + 2 * q.2 + 1) &&
          clauseHasLitExec (q.1.1.1.clauses.getD (q.1.1.2 - (6 + gcN1 q.1.1.1)) default)
            q.2 true))
      (encPair encP encUnary) encBool := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have h2v := pUAdd (.const 2) (pUMul (.const 2) hv)
    have h2v1 := pUAdd h2v (.const 1)
    have hcl' := hcl.comp hp
    have ha' := ha.comp hp
    exact pOr
      (pAnd (pUEq ha' h2v) ((computableInPolyTime_clauseHasLitExec false).comp (hcl'.prod hv)))
      (pAnd (pUEq ha' h2v1) ((computableInPolyTime_clauseHasLitExec true).comp (hcl'.prod hv)))
  have hany : ComputableInPolyTime
      (fun p : (GcInstance × ℕ) × ℕ =>
        (List.range (gcNv p.1.1)).any fun v =>
          (decide (p.2 = 2 + 2 * v) &&
            clauseHasLitExec (p.1.1.clauses.getD (p.1.2 - (6 + gcN1 p.1.1)) default) v false) ||
          (decide (p.2 = 2 + 2 * v + 1) &&
            clauseHasLitExec (p.1.1.clauses.getD (p.1.2 - (6 + gcN1 p.1.1)) default) v true))
      encP encBool :=
    ComputableInPolyTime.anyWithInput hrange hcheck
  exact ComputableInPolyTime.ite' (pUEq hqc (.const 0))
    (ComputableInPolyTime.ite' (pUEq ha (.const 0)) (.const 1) hnC)
    (ComputableInPolyTime.ite' (pUEq hqc (.const 1))
      (ComputableInPolyTime.ite' (pInRange h2nv2n1 h4nv2n1 ha) (.const 2) hnC)
      (ComputableInPolyTime.ite' (pUEq hqc (.const 2))
        (ComputableInPolyTime.ite' (pInRange h4nv2n1m h5nv2n1m ha) (.const 5) hloop)
        (ComputableInPolyTime.ite' (pUEq hqc (.const 3))
          (ComputableInPolyTime.ite' (pInRange h4nv2n1m h5nv2n1m ha) (.const 4)
            (ComputableInPolyTime.ite' (pInRange h4nv2n1 h4nv2n1m ha) (.const 5) hloop))
          (ComputableInPolyTime.ite' (pUEq hqc (.const 4))
            (ComputableInPolyTime.ite' (pInRange h4nv2n1 h4nv2n1m ha) (.const 5) hloop)
            (ComputableInPolyTime.ite' (pULt hqc h5n1)
              (ComputableInPolyTime.ite' (pInRange h2nv h2nv2n1 ha) (pUAdd hqc (.const 1)) hnC)
              (ComputableInPolyTime.ite' (pUEq hqc h5n1)
                (ComputableInPolyTime.ite' (pUEq ha (.const 1)) h6n1 hnC)
                (ComputableInPolyTime.ite' (pULt hqc h6n1m)
                  (ComputableInPolyTime.ite' hany (pUAdd hqc (.const 1)) hnC)
                  (ComputableInPolyTime.ite' (pUEq hqc h6n1m)
                    (ComputableInPolyTime.ite' (pUEq ha (.const 0)) (.const 3) hnC)
                    hnC))))))))

private theorem computableInPolyTime_redStepBToSinkLit (b : Bool) :
    ComputableInPolyTime (fun p : (GcInstance × ℕ) × ℕ => redStepBToSinkLit p.1.1 p.1.2 b p.2)
      (encPair (encPair encGcInstance encUnary) encUnary) encBool := by
  let encP := encPair (encPair encGcInstance encUnary) encUnary
  have hI := (ComputableInPolyTime.fst encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have hv := (ComputableInPolyTime.snd encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have ha := ComputableInPolyTime.snd (encPair encGcInstance encUnary) encUnary
  have hnv := computableInPolyTime_gcNv.comp hI
  have hn1 := computableInPolyTime_gcN1.comp hI
  have hm := computableInPolyTime_gcM.comp hI
  have h1 := pUEq ha (pUAdd (pUAdd (pUAdd (pUAdd (.const 2) (pUMul (.const 2) hnv))
    (pUMul (.const 2) hn1)) (pUMul (.const 2) hv)) (.const b.toNat))
  have h2 := pUEq ha (pUAdd (pUAdd (.const 2) (pUMul (.const 2) hv)) (.const (!b).toNat))
  have h3 := pUEq ha (pUAdd (pUAdd (pUAdd (pUAdd (.const 2) (pUMul (.const 4) hnv))
    (pUMul (.const 2) hn1)) hm) hv)
  have hrange : ComputableInPolyTime (fun p : (GcInstance × ℕ) × ℕ => List.range (gcM p.1.1))
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  have hcl : ComputableInPolyTime
      (fun q : ((GcInstance × ℕ) × ℕ) × ℕ =>
        decide (q.1.2 = 2 + 4 * gcNv q.1.1.1 + 2 * gcN1 q.1.1.1 + q.2) &&
          clauseHasLitExec (q.1.1.1.clauses.getD q.2 default) q.1.1.2 b)
      (encPair encP encUnary) encBool := by
    have hp := ComputableInPolyTime.fst encP encUnary
    have hi := ComputableInPolyTime.snd encP encUnary
    have hc := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_gcClauses.comp (hI.comp hp)) hi default
    have heq := pUEq (ha.comp hp)
      (pUAdd (pUAdd (pUAdd (.const 2) (pUMul (.const 4) (hnv.comp hp)))
        (pUMul (.const 2) (hn1.comp hp))) hi)
    exact pAnd heq ((computableInPolyTime_clauseHasLitExec b).comp (hc.prod (hv.comp hp)))
  exact pOr (pOr (pOr h1 h2) h3) (ComputableInPolyTime.anyWithInput hrange hcl)

private theorem computableInPolyTime_redStepBToSink :
    ComputableInPolyTime (fun p : (GcInstance × ℕ) × ℕ => redStepBToSink p.1.1 p.1.2 p.2)
      (encPair (encPair encGcInstance encUnary) encUnary) encBool := by
  let encP := encPair (encPair encGcInstance encUnary) encUnary
  have hI := (ComputableInPolyTime.fst encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have hqb := (ComputableInPolyTime.snd encGcInstance encUnary).comp
    (ComputableInPolyTime.fst (encPair encGcInstance encUnary) encUnary)
  have ha := ComputableInPolyTime.snd (encPair encGcInstance encUnary) encUnary
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_gcNv.comp hI)) ?_
  have hp := ComputableInPolyTime.fst encP encUnary
  have hv := ComputableInPolyTime.snd encP encUnary
  have h1 := pUAdd (.const 1) (pUMul (.const 2) hv)
  have h2 := pUAdd h1 (.const 1)
  have harg := ((hI.comp hp).prod hv).prod (ha.comp hp)
  exact pOr
    (pAnd (pUEq (hqb.comp hp) h1) ((computableInPolyTime_redStepBToSinkLit false).comp harg))
    (pAnd (pUEq (hqb.comp hp) h2) ((computableInPolyTime_redStepBToSinkLit true).comp harg))

private theorem computableInPolyTime_redStepBToNonSinkLit (b : Bool) :
    ComputableInPolyTime
      (fun p : ((GcInstance × ℕ) × ℕ) × ℕ => redStepBToNonSinkLit p.1.1.1 p.1.1.2 b p.1.2 p.2)
      (encPair (encPair (encPair encGcInstance encUnary) encUnary) encUnary) encBool := by
  let encP1 := encPair encGcInstance encUnary
  let encP2 := encPair encP1 encUnary
  have hI := (ComputableInPolyTime.fst encGcInstance encUnary).comp
    ((ComputableInPolyTime.fst encP1 encUnary).comp (ComputableInPolyTime.fst encP2 encUnary))
  have hv := (ComputableInPolyTime.snd encGcInstance encUnary).comp
    ((ComputableInPolyTime.fst encP1 encUnary).comp (ComputableInPolyTime.fst encP2 encUnary))
  have ha := (ComputableInPolyTime.snd encP1 encUnary).comp
    (ComputableInPolyTime.fst encP2 encUnary)
  have hqb' := ComputableInPolyTime.snd encP2 encUnary
  have hnv := computableInPolyTime_gcNv.comp hI
  have hn0 := computableInPolyTime_gcN0.comp hI
  have hn1 := computableInPolyTime_gcN1.comp hI
  have h2v := pUAdd (.const 1) (pUMul (.const 2) hv)
  have h2v1 := pUAdd h2v (.const 1)
  have hqb := pUAdd h2v (.const b.toNat)
  have h2nv := pUAdd (.const 2) (pUMul (.const 2) hnv)
  have h2nv2n1 := pUAdd h2nv (pUMul (.const 2) hn1)
  have h4nv2n1 := pUAdd (pUAdd (.const 2) (pUMul (.const 4) hnv)) (pUMul (.const 2) hn1)
  have hn0n1 := pUAdd hn0 hn1
  have hinitNat : ComputableInPolyTime
      (fun p : ((GcInstance × ℕ) × ℕ) × ℕ => (bitAt p.1.1.1.initVal p.1.1.2).toNat)
      (encPair encP2 encUnary) encUnary :=
    (ComputableInPolyTime.of_finite (encOut := encUnary) Bool.toNat).comp
      (computableInPolyTime_bitAt (computableInPolyTime_gcInitVal.comp hI) hv)
  have hbrD := pAnd
    (pNot (pUEq ha (pUAdd (pUAdd h2nv2n1 (pUMul (.const 2) hv)) (.const b.toNat))))
    (pUEq hqb' (pUAdd h2v hinitNat))
  have hvX1 := pAnd (pULe hn0 hv) (pULt hv hn0n1)
  have hf1_0 := pUAdd h2nv (pUMul (.const 2) (pUSub hv hn0))
  have hbrF := ComputableInPolyTime.ite' (pAnd hvX1 (pUEq ha hf1_0)) (pUEq hqb' h2v)
    (ComputableInPolyTime.ite' (pAnd hvX1 (pUEq ha (pUAdd hf1_0 (.const 1)))) (pUEq hqb' h2v1)
      (pUEq hqb' hqb))
  have hbrFt := ComputableInPolyTime.ite' (pUEq hv hn0n1) (pUEq hqb' h2v1) (pUEq hqb' hqb)
  have hbrA := ComputableInPolyTime.ite' (pULt hv hn0) (pOr (pUEq hqb' h2v) (pUEq hqb' h2v1))
    (ComputableInPolyTime.ite' (pULt hv hn0n1) (pUEq hqb' hqb) (pUEq hqb' h2v))
  have hbrALit := pAnd
    (pNot (pUEq ha (pUAdd (pUAdd (.const 2) (pUMul (.const 2) hv)) (.const (!b).toNat))))
    (pUEq hqb' hqb)
  exact ComputableInPolyTime.ite' (pInRange h2nv2n1 h4nv2n1 ha) hbrD
    (ComputableInPolyTime.ite' (pInRange h2nv h2nv2n1 ha) hbrF
      (ComputableInPolyTime.ite' (pUEq ha (.const 1)) hbrFt
        (ComputableInPolyTime.ite' (pUEq ha (.const 0)) hbrA
          (ComputableInPolyTime.ite' (pInRange (.const 2) h2nv ha) hbrALit (.const false)))))

private theorem computableInPolyTime_redStepBToNonSink :
    ComputableInPolyTime
      (fun p : ((GcInstance × ℕ) × ℕ) × ℕ => redStepBToNonSink p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGcInstance encUnary) encUnary) encUnary) encBool := by
  let encP1 := encPair encGcInstance encUnary
  let encP2 := encPair encP1 encUnary
  let encP3 := encPair encP2 encUnary
  have hI := (ComputableInPolyTime.fst encGcInstance encUnary).comp
    ((ComputableInPolyTime.fst encP1 encUnary).comp (ComputableInPolyTime.fst encP2 encUnary))
  have hqb := (ComputableInPolyTime.snd encGcInstance encUnary).comp
    ((ComputableInPolyTime.fst encP1 encUnary).comp (ComputableInPolyTime.fst encP2 encUnary))
  have ha := (ComputableInPolyTime.snd encP1 encUnary).comp
    (ComputableInPolyTime.fst encP2 encUnary)
  have hqb' := ComputableInPolyTime.snd encP2 encUnary
  have hnv := computableInPolyTime_gcNv.comp hI
  have hinitBr := pAnd (pAnd (pUEq ha (.const 0)) (pULe (.const 1) hqb'))
    (pULt hqb' (pUAdd (.const 1) (pUMul (.const 2) hnv)))
  have hlitBr : ComputableInPolyTime
      (fun p : ((GcInstance × ℕ) × ℕ) × ℕ =>
        (List.range (gcNv p.1.1.1)).any fun v =>
          (decide (p.1.1.2 = 1 + 2 * v) && redStepBToNonSinkLit p.1.1.1 v false p.1.2 p.2) ||
          (decide (p.1.1.2 = 1 + 2 * v + 1) && redStepBToNonSinkLit p.1.1.1 v true p.1.2 p.2))
      encP3 encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hnv) ?_
    have hp := ComputableInPolyTime.fst encP3 encUnary
    have hv := ComputableInPolyTime.snd encP3 encUnary
    have h1 := pUAdd (.const 1) (pUMul (.const 2) hv)
    have h2 := pUAdd h1 (.const 1)
    have harg := (((hI.comp hp).prod hv).prod (ha.comp hp)).prod (hqb'.comp hp)
    exact pOr
      (pAnd (pUEq (hqb.comp hp) h1) ((computableInPolyTime_redStepBToNonSinkLit false).comp harg))
      (pAnd (pUEq (hqb.comp hp) h2) ((computableInPolyTime_redStepBToNonSinkLit true).comp harg))
  exact ComputableInPolyTime.ite' (pUEq hqb (.const 0)) hinitBr hlitBr

private theorem computableInPolyTime_listSingleton {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x => [f x]) encA (encList encB) :=
  (ComputableInPolyTime.mapWithInput (f := fun x (_ : Bool) => f x)
    (ComputableInPolyTime.const (encIn := encA) (encOut := encList encBool) [true])
    (hf.comp (ComputableInPolyTime.fst encA encBool))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_gcRedNonSinkList :
    ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        ((List.range (gcRedNumB z.1.1.1)).filter fun qb' =>
          redStepBToNonSink z.1.1.1 z.1.1.2 z.2 qb').map fun qb' =>
            (1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2, z.2,
              1 + qb' * gcRedNumC z.1.1.1 + redStepCNat z.1.1.1 z.1.2 z.2))
      (encPair (encPair (encPair encGcInstance encUnary) encUnary) encUnary)
      (encList (encPair encNat (encPair encNat encNat))) := by
  let encQ1 := encPair encGcInstance encUnary
  let encQ2 := encPair encQ1 encUnary
  let encQ3 := encPair encQ2 encUnary
  let encTr := encPair encNat (encPair encNat encNat)
  have hI : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.1.1)
      encQ3 encGcInstance :=
    (ComputableInPolyTime.fst encGcInstance encUnary).comp
      ((ComputableInPolyTime.fst encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary))
  have hqb : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.1.2)
      encQ3 encUnary :=
    (ComputableInPolyTime.snd encGcInstance encUnary).comp
      ((ComputableInPolyTime.fst encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary))
  have hqc : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.2)
      encQ3 encUnary :=
    (ComputableInPolyTime.snd encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary)
  have ha : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.2) encQ3 encUnary :=
    ComputableInPolyTime.snd encQ2 encUnary
  have hnB : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => gcRedNumB z.1.1.1)
      encQ3 encUnary := computableInPolyTime_gcRedNumB.comp hI
  have hnC : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => gcRedNumC z.1.1.1)
      encQ3 encUnary := computableInPolyTime_gcRedNumC.comp hI
  have hpBin : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => 1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2)
      encQ3 encNat :=
    ComputableInPolyTime.unary_to_binary.comp (pUAdd (pUAdd (.const 1) (pUMul hqb hnC)) hqc)
  have haBin : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.2) encQ3 encNat :=
    ComputableInPolyTime.unary_to_binary.comp ha
  have hqc' : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => redStepCNat z.1.1.1 z.1.2 z.2) encQ3 encUnary :=
    computableInPolyTime_redStepCNat.comp ((hI.prod hqc).prod ha)
  have hfilt : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        (List.range (gcRedNumB z.1.1.1)).filter fun qb' =>
          redStepBToNonSink z.1.1.1 z.1.1.2 z.2 qb')
      encQ3 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hnB) ?_
    have hz := ComputableInPolyTime.fst encQ3 encUnary
    have hqb' := ComputableInPolyTime.snd encQ3 encUnary
    exact computableInPolyTime_redStepBToNonSink.comp
      ((((hI.comp hz).prod (hqb.comp hz)).prod (ha.comp hz)).prod hqb')
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hz : ComputableInPolyTime (fun p : (((GcInstance × ℕ) × ℕ) × ℕ) × ℕ => p.1)
      (encPair encQ3 encUnary) encQ3 := ComputableInPolyTime.fst encQ3 encUnary
  have hqb' : ComputableInPolyTime (fun p : (((GcInstance × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      (encPair encQ3 encUnary) encUnary := ComputableInPolyTime.snd encQ3 encUnary
  have hrBin : ComputableInPolyTime
      (fun p : (((GcInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        1 + p.2 * gcRedNumC p.1.1.1.1 + redStepCNat p.1.1.1.1 p.1.1.2 p.1.2)
      (encPair encQ3 encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (pUAdd (pUAdd (.const 1) (pUMul hqb' (hnC.comp hz))) (hqc'.comp hz))
  exact (hpBin.comp hz).prod ((haBin.comp hz).prod hrBin)

private theorem computableInPolyTime_gcRedCellTrans :
    ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        let p := 1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2
        let qc' := redStepCNat z.1.1.1 z.1.2 z.2
        if decide (qc' < gcRedNumC z.1.1.1) then
          (if redStepBToSink z.1.1.1 z.1.1.2 z.2 then [(p, z.2, 0)] else []) ++
            ((List.range (gcRedNumB z.1.1.1)).filter fun qb' =>
              redStepBToNonSink z.1.1.1 z.1.1.2 z.2 qb').map fun qb' =>
                (p, z.2, 1 + qb' * gcRedNumC z.1.1.1 + qc')
        else [(p, z.2, 0)])
      (encPair (encPair (encPair encGcInstance encUnary) encUnary) encUnary)
      (encList (encPair encNat (encPair encNat encNat))) := by
  let encQ1 := encPair encGcInstance encUnary
  let encQ2 := encPair encQ1 encUnary
  let encQ3 := encPair encQ2 encUnary
  let encTr := encPair encNat (encPair encNat encNat)
  have hI : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.1.1)
      encQ3 encGcInstance :=
    (ComputableInPolyTime.fst encGcInstance encUnary).comp
      ((ComputableInPolyTime.fst encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary))
  have hqb : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.1.2)
      encQ3 encUnary :=
    (ComputableInPolyTime.snd encGcInstance encUnary).comp
      ((ComputableInPolyTime.fst encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary))
  have hqc : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.1.2)
      encQ3 encUnary :=
    (ComputableInPolyTime.snd encQ1 encUnary).comp (ComputableInPolyTime.fst encQ2 encUnary)
  have ha : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.2) encQ3 encUnary :=
    ComputableInPolyTime.snd encQ2 encUnary
  have hnC : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => gcRedNumC z.1.1.1)
      encQ3 encUnary := computableInPolyTime_gcRedNumC.comp hI
  have hpBin : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => 1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2)
      encQ3 encNat :=
    ComputableInPolyTime.unary_to_binary.comp (pUAdd (pUAdd (.const 1) (pUMul hqb hnC)) hqc)
  have haBin : ComputableInPolyTime (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => z.2) encQ3 encNat :=
    ComputableInPolyTime.unary_to_binary.comp ha
  have hqc' : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ => redStepCNat z.1.1.1 z.1.2 z.2) encQ3 encUnary :=
    computableInPolyTime_redStepCNat.comp ((hI.prod hqc).prod ha)
  have htr : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        (1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2, z.2, 0))
      encQ3 encTr :=
    hpBin.prod (haBin.prod (ComputableInPolyTime.const (encOut := encNat) 0))
  have hsing : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        [(1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2, z.2, 0)])
      encQ3 (encList encTr) :=
    computableInPolyTime_listSingleton htr
  have hskList : ComputableInPolyTime
      (fun z : ((GcInstance × ℕ) × ℕ) × ℕ =>
        if redStepBToSink z.1.1.1 z.1.1.2 z.2 then
          [(1 + z.1.1.2 * gcRedNumC z.1.1.1 + z.1.2, z.2, 0)]
        else [])
      encQ3 (encList encTr) :=
    ComputableInPolyTime.ite'
      (computableInPolyTime_redStepBToSink.comp ((hI.prod hqb).prod ha)) hsing (.const [])
  exact ComputableInPolyTime.ite' (pULt hqc' hnC)
    (ComputableInPolyTime.listAppend' hskList computableInPolyTime_gcRedNonSinkList) hsing

private theorem computableInPolyTime_gcRedTrans :
    ComputableInPolyTime gcRedTrans encGcInstance
      (encList (encPair encNat (encPair encNat encNat))) := by
  let encTr := encPair encNat (encPair encNat encNat)
  have hSink : ComputableInPolyTime
      (fun I : GcInstance => (List.range (gcRedNumAlpha I)).map (fun a => (0, a, 0)))
      encGcInstance (encList encTr) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_gcRedNumAlpha) ?_
    have ha := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encGcInstance encUnary)
    exact (ComputableInPolyTime.const 0).prod (ha.prod (.const 0))
  have hNonSink : ComputableInPolyTime
      (fun I : GcInstance =>
        (List.range (gcRedNumB I)).flatMap fun qb =>
          (List.range (gcRedNumC I)).flatMap fun qc =>
            (List.range (gcRedNumAlpha I)).flatMap fun a =>
              let p := 1 + qb * gcRedNumC I + qc
              let qc' := redStepCNat I qc a
              if decide (qc' < gcRedNumC I) then
                (if redStepBToSink I qb a then [(p, a, 0)] else []) ++
                  ((List.range (gcRedNumB I)).filter fun qb' =>
                    redStepBToNonSink I qb a qb').map fun qb' =>
                      (p, a, 1 + qb' * gcRedNumC I + qc')
              else [(p, a, 0)])
      encGcInstance (encList encTr) := by
    let encQ1 := encPair encGcInstance encUnary
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_gcRedNumB) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_gcRedNumC.comp (ComputableInPolyTime.fst encGcInstance encUnary))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_gcRedNumAlpha.comp
          ((ComputableInPolyTime.fst encGcInstance encUnary).comp
            (ComputableInPolyTime.fst encQ1 encUnary)))) ?_
    exact computableInPolyTime_gcRedCellTrans
  exact ComputableInPolyTime.listAppend' hSink hNonSink

theorem computableInPolyTime_gcToEncNFA :
    ComputableInPolyTime gcToEncNFA encGcInstance encNFA := by
  have hacc : ComputableInPolyTime (fun I : GcInstance => List.range (gcRedNumStates I))
      encGcInstance (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun (_ : GcInstance) (n : ℕ) => n)
      (ComputableInPolyTime.range.comp computableInPolyTime_gcRedNumStates)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encGcInstance encUnary))).of_enc_eq
      fun I => congrArg (encList encNat) (by simp)
  exact computableInPolyTime_encNFAMk
    computableInPolyTime_gcRedNumStates
    computableInPolyTime_gcRedNumAlpha
    (.const 1)
    computableInPolyTime_gcRedTrans
    hacc

theorem computableInPolyTime_gcToWidthInstance_unary :
    ComputableInPolyTime gcToWidthInstance encGcInstance (encPair encNFA encUnary) :=
  ComputableInPolyTime.ite' computableInPolyTime_gcWellFormedBool
    (computableInPolyTime_gcToEncNFA.prod computableInPolyTime_gcNv)
    (.const (badUnivSafetyNFA, 1))

theorem computableInPolyTime_gcToWidthInstance :
    ComputableInPolyTime gcToWidthInstance encGcInstance (encPair encNFA encNat) :=
  ((ComputableInPolyTime.fst encNFA encUnary).prod
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNFA encUnary))).comp
    computableInPolyTime_gcToWidthInstance_unary

/-! ### Correctness Spec and Section 6 EXPTIME-Completeness / Hardness Theorems -/

private theorem expHard_of_gcRed {β : Type} {encB : β ↪ List Bool} {P : Set β}
    {f : GcInstance → β} (hf : ComputableInPolyTime f encGcInstance encB)
    (hiff : ∀ I, I ∈ GcProblem ↔ f I ∈ P) :
    PolyTimeHard @EXP encB P := by
  intro α enc L hL
  obtain ⟨g, hg, hgiff⟩ := gcProblem_expHard enc L hL
  exact ⟨fun a => f (g a), hf.comp hg, fun a => (hgiff a).trans (hiff (g a))⟩

private theorem gcToWidthInstance_spec (I : GcInstance) :
    ∃ hwf : (gcToWidthInstance I).1.WellFormed,
      ((gcToWidthInstance I).1.toFinAutomaton hwf).IsSafety ∧
      ((gcToWidthInstance I).1.toFinAutomaton hwf).IsUniversal ∧
      (∀ w, w ∈ ((gcToWidthInstance I).1.toFinAutomaton hwf).toPointedNA.omegaLanguage
        safetyCond) ∧
      (I ∈ GcProblem ↔ ((gcToWidthInstance I).1.toFinAutomaton hwf).WidthLe
        (gcToWidthInstance I).2) ∧
      (I ∈ GcProblem ↔ ((gcToWidthInstance I).1.toFinAutomaton hwf).WidthNoDupLe
        (gcToWidthInstance I).2) := by
  by_cases hwfI : I.WellFormed
  · rw [gcToWidthInstance_of_wellFormed hwfI]
    refine ⟨gcToEncNFA_wellFormed I, ?_, ?_, ?_, ?_, ?_⟩
    · exact (gcToEncNFA_iso hwfI).isSafety_iff.1 (redAutomaton_isSafety I)
    · exact (gcToEncNFA_iso hwfI).isUniversal_iff.1 (redAutomaton_isUniversal I)
    · intro w
      let iso := gcToEncNFA_iso hwfI
      let w0 : ωSequence (RedAlpha I) := ⟨fun n => iso.alphaEquiv.symm (w n)⟩
      have hpre := redAutomaton_mem_omegaLanguage_safety I w0
      have htr := (iso.omegaLanguage_safety_iff w0).1 hpre
      have heq : ωSequence.map (⇑iso.alphaEquiv) w0 = w := by
        ext n; exact congrArg Fin.val (iso.alphaEquiv.apply_symm_apply (w n))
      exact heq ▸ htr
    · rw [mem_gcProblem_iff]
      simp only [hwfI, true_and]
      exact (gcPlayer0Wins_iff_redAutomaton_widthLe hwfI).trans
        ((gcToEncNFA_iso hwfI).widthLe_iff I.numVars)
    · rw [mem_gcProblem_iff]
      simp only [hwfI, true_and]
      exact (gcPlayer0Wins_iff_redAutomaton_widthNoDupLe hwfI).trans
        ((gcToEncNFA_iso hwfI).widthNoDupLe_iff I.numVars)
  · rw [gcToWidthInstance_of_not_wellFormed hwfI]
    have hnotGc : I ∉ GcProblem := by rw [mem_gcProblem_iff]; exact fun h => hwfI h.1
    exact ⟨badUnivSafetyNFA_wellFormed, badUnivSafetyNFA_isSafety, badUnivSafetyNFA_isUniversal,
      badUnivSafetyNFA_mem_omegaLanguage_safety,
      ⟨fun h => absurd h hnotGc, fun h => absurd h badUnivSafetyNFA_not_widthLe_one⟩,
      ⟨fun h => absurd h hnotGc, fun h => absurd h badUnivSafetyNFA_not_widthNoDupLe_one⟩⟩

/-- **Theorem `thm:EXPc` (`arXiv:1811.00483`, Section 6, `main.tex:755, 1289`)**:
deciding whether an NFA has width at most `k` is EXPTIME-complete. -/
theorem widthProblem_expComplete :
    PolyTimeComplete @EXP (encPair encNFA encNat) WidthProblem := by
  refine ⟨widthProblem_mem_EXP, expHard_of_gcRed computableInPolyTime_gcToWidthInstance fun I => ?_⟩
  obtain ⟨hwf, _, _, _, hw, _⟩ := gcToWidthInstance_spec I
  rw [mem_widthProblem_iff]
  exact hw.trans ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Theorem (`arXiv:1811.00483`, Section 6.3, `main.tex:1295`)**:
deciding the width problem restricted to universal safety NFAs is EXPTIME-complete. -/
theorem univSafetyWidthProblem_expComplete :
    PolyTimeComplete @EXP (encPair encNFA encNat) UnivSafetyWidthProblem := by
  refine ⟨univSafetyWidthProblem_mem_EXP,
    expHard_of_gcRed computableInPolyTime_gcToWidthInstance fun I => ?_⟩
  obtain ⟨hwf, hsafe, huniv, _, hw, _⟩ := gcToWidthInstance_spec I
  rw [mem_univSafetyWidthProblem_iff]
  exact hw.trans ⟨fun h => ⟨hwf, hsafe, huniv, h⟩, fun ⟨_, _, _, h⟩ => h⟩

private theorem gcToSim_computable_unary :
    ComputableInPolyTime
      (fun I : GcInstance =>
        let p := gcToWidthInstance I; ((EncNFA.triv p.1.numAlpha, p.1), p.2))
      encGcInstance (encPair (encPair encNFA encNFA) encUnary) := by
  have h1 := (ComputableInPolyTime.fst encNFA encUnary).comp
    computableInPolyTime_gcToWidthInstance_unary
  have h2 := (ComputableInPolyTime.snd encNFA encUnary).comp
    computableInPolyTime_gcToWidthInstance_unary
  exact ((computableInPolyTime_encNFATriv.comp (computableInPolyTime_encNFANumAlpha.comp h1)).prod
    h1).prod h2

private theorem gcToSim_computable :
    ComputableInPolyTime
      (fun I : GcInstance =>
        let p := gcToWidthInstance I; ((EncNFA.triv p.1.numAlpha, p.1), p.2))
      encGcInstance (encPair (encPair encNFA encNFA) encNat) := by
  have h1 := (ComputableInPolyTime.fst encNFA encNat).comp
    computableInPolyTime_gcToWidthInstance
  have h2 := (ComputableInPolyTime.snd encNFA encNat).comp
    computableInPolyTime_gcToWidthInstance
  exact ((computableInPolyTime_encNFATriv.comp (computableInPolyTime_encNFANumAlpha.comp h1)).prod
    h1).prod h2

private theorem trivAt_det {m : ℕ} (hm : 0 < m) :
    ((EncNFA.triv m).toFinAutomatonAt (EncNFA.triv_wellFormed hm)
      (EncNFA.triv_numAlpha m)).toPointedNA.IsDeterministic := by
  have hdet := (EncNFA.triv_det_and_universal hm).1
  rw [PointedNA.isDeterministic_iff] at hdet ⊢
  intro p a q₁ h1 q₂ h2
  rw [EncNFA.mem_toFinAutomatonAt_step] at h1 h2
  let a' : Fin (EncNFA.triv m).numAlpha := ⟨a.val, by rw [EncNFA.triv_numAlpha]; exact a.isLt⟩
  exact hdet p a'
    ((EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 h1)
    ((EncNFA.mem_toFinAutomaton_step _ _ _ _ _).2 h2)

private theorem gcToWidth_triv_spec {B : EncNFA} (hwfB : B.WellFormed)
    (hunivB : (B.toFinAutomaton hwfB).IsUniversal) :
    ∃ (hwfT : (EncNFA.triv B.numAlpha).WellFormed) (hα : (EncNFA.triv B.numAlpha).numAlpha =
        B.numAlpha),
      ((EncNFA.triv B.numAlpha).toFinAutomatonAt hwfT hα).toPointedNA.IsDeterministic ∧
      ((EncNFA.triv B.numAlpha).toFinAutomatonAt hwfT hα).language =
        (B.toFinAutomaton hwfB).language := by
  have hm : 0 < B.numAlpha := hwfB.numAlpha_pos
  have hwfT : (EncNFA.triv B.numAlpha).WellFormed := EncNFA.triv_wellFormed hm
  have hα : (EncNFA.triv B.numAlpha).numAlpha = B.numAlpha := EncNFA.triv_numAlpha _
  have hunivT := (EncNFA.triv_det_and_universal hm).2
  have hT := (EncNFA.toFinAutomatonAtIso _ hwfT hα).isUniversal_iff.1 hunivT
  exact ⟨hwfT, hα, trivAt_det hm,
    (FinAutomaton.isUniversal_iff.1 hT).trans (FinAutomaton.isUniversal_iff.1 hunivB).symm⟩

/-- **Corollary (`arXiv:1811.00483`, Section 6.3, `main.tex:1302`)**:
deciding multipebble simulation between two NFAs is EXPTIME-complete. -/
theorem multipebbleSim_expComplete :
    PolyTimeComplete @EXP (encPair (encPair encNFA encNFA) encNat) MultipebbleSimProblem := by
  refine ⟨multipebbleSim_mem_EXP, expHard_of_gcRed gcToSim_computable fun I => ?_⟩
  obtain ⟨hwfB, _, hunivB, _, hw, _⟩ := gcToWidthInstance_spec I
  obtain ⟨hwfT, hα, hdet, hlang⟩ := gcToWidth_triv_spec hwfB hunivB
  rw [mem_multipebbleSimProblem_iff]
  refine hw.trans ⟨fun h => ⟨hwfT, hwfB, hα, ?_⟩, fun ⟨_, _, _, h⟩ => ?_⟩
  · exact (widthLe_iff_det_kSim _ _ hdet hlang _).1 h
  · exact (widthLe_iff_det_kSim _ _ hdet hlang _).2 h

/-- **Corollary (`arXiv:1811.00483`, Section 6.3, `main.tex:1302`)**:
multipebble simulation remains EXPTIME-complete when the left NFA is the 1-state trivial universal
automaton and the right NFA is a universal safety NFA. -/
theorem trivUnivSafetySim_expComplete :
    PolyTimeComplete @EXP (encPair (encPair encNFA encNFA) encNat) TrivUnivSafetySimProblem := by
  refine ⟨trivUnivSafetySim_mem_EXP, expHard_of_gcRed gcToSim_computable fun I => ?_⟩
  obtain ⟨hwfB, hsafeB, hunivB, _, hw, _⟩ := gcToWidthInstance_spec I
  obtain ⟨hwfT, hα, hdet, hlang⟩ := gcToWidth_triv_spec hwfB hunivB
  rw [mem_trivUnivSafetySimProblem_iff]
  refine hw.trans ⟨fun h => ⟨rfl, hwfT, hwfB, hα, hsafeB, hunivB, ?_⟩,
    fun ⟨_, _, _, _, _, _, h⟩ => ?_⟩
  · exact (widthLe_iff_det_kSim _ _ hdet hlang _).1 h
  · exact (widthLe_iff_det_kSim _ _ hdet hlang _).2 h

/-- **Remark `rem:notdup` (`arXiv:1811.00483`, Section 6.3, `main.tex:1308`)**:
deciding non-duplicating pebble width (with `k` in unary) is EXPTIME-complete. -/
theorem widthNoDup_expComplete :
    PolyTimeComplete @EXP (encPair encNFA encUnary) WidthNoDupProblem := by
  refine ⟨widthNoDup_mem_EXP,
    expHard_of_gcRed computableInPolyTime_gcToWidthInstance_unary fun I => ?_⟩
  obtain ⟨hwf, _, _, _, _, hnd⟩ := gcToWidthInstance_spec I
  rw [mem_widthNoDupProblem_iff]
  exact hnd.trans ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Remark `rem:notdup` (`arXiv:1811.00483`, Section 6.3, `main.tex:1308`)**:
deciding non-duplicating multipebble simulation (with `k` in unary) is EXPTIME-complete. -/
theorem ksimNoDup_expComplete :
    PolyTimeComplete @EXP (encPair (encPair encNFA encNFA) encUnary) KSimNoDupProblem := by
  refine ⟨ksimNoDup_mem_EXP, expHard_of_gcRed gcToSim_computable_unary fun I => ?_⟩
  obtain ⟨hwfB, _, hunivB, _, _, hnd⟩ := gcToWidthInstance_spec I
  obtain ⟨hwfT, hα, hdet, hlang⟩ := gcToWidth_triv_spec hwfB hunivB
  rw [mem_kSimNoDupProblem_iff]
  refine hnd.trans ⟨fun h => ⟨hwfT, hwfB, hα, ?_⟩, fun ⟨_, _, _, h⟩ => ?_⟩
  · exact (widthNoDupLe_iff_det_kSimNoDup _ _ hdet hlang _).1 h
  · exact (widthNoDupLe_iff_det_kSimNoDup _ _ hdet hlang _).2 h

/-- **Remark `rem:omega` (`arXiv:1811.00483`, Section 6.3, `main.tex:1312`)**:
the width problem for safety $\omega$-automata is EXPTIME-hard. -/
theorem safetyOmegaWidth_expHard :
    PolyTimeHard @EXP (encPair encNFA encNat) SafetyOmegaWidthProblem := by
  refine expHard_of_gcRed computableInPolyTime_gcToWidthInstance fun I => ?_
  obtain ⟨hwf, hsafe, huniv, hunivInf, hw, _⟩ := gcToWidthInstance_spec I
  have : Nonempty (Fin (gcToWidthInstance I).1.numAlpha) := ⟨⟨0, hwf.numAlpha_pos⟩⟩
  rw [mem_safetyOmegaWidthProblem_iff]
  exact hw.trans ((widthLe_iff_widthInfLe_safety_of_universal _ hsafe huniv hunivInf _).trans
    ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩)

/-- **Remark `rem:omega` (`arXiv:1811.00483`, Section 6.3, `main.tex:1312`)**:
the width problem for Büchi $\omega$-automata is EXPTIME-hard. -/
theorem buchiWidth_expHard :
    PolyTimeHard @EXP (encPair encNFA encNat) BuchiWidthProblem := by
  refine expHard_of_gcRed computableInPolyTime_gcToWidthInstance fun I => ?_
  obtain ⟨hwf, hsafe, huniv, hunivInf, hw, _⟩ := gcToWidthInstance_spec I
  have : Nonempty (Fin (gcToWidthInstance I).1.numAlpha) := ⟨⟨0, hwf.numAlpha_pos⟩⟩
  rw [mem_buchiWidthProblem_iff]
  have hacc : ((gcToWidthInstance I).1.toFinAutomaton hwf).accept = Set.univ :=
    FinAutomaton.isSafety_iff.1 hsafe
  refine hw.trans ((widthLe_iff_widthInfLe_safety_of_universal _ hsafe huniv hunivInf _).trans ?_)
  rw [← widthInfLe_buchi_univ_iff_safety, ← hacc]
  exact ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Remark `rem:omega` (`arXiv:1811.00483`, Section 6.3, `main.tex:1312`)**:
the width problem for coBüchi $\omega$-automata is EXPTIME-hard. -/
theorem coBuchiWidth_expHard :
    PolyTimeHard @EXP (encPair encNFA encNat) CoBuchiWidthProblem := by
  refine expHard_of_gcRed computableInPolyTime_gcToWidthInstance fun I => ?_
  obtain ⟨hwf, hsafe, huniv, hunivInf, hw, _⟩ := gcToWidthInstance_spec I
  have : Nonempty (Fin (gcToWidthInstance I).1.numAlpha) := ⟨⟨0, hwf.numAlpha_pos⟩⟩
  rw [mem_coBuchiWidthProblem_iff]
  have hacc : ((gcToWidthInstance I).1.toFinAutomaton hwf).accept = Set.univ :=
    FinAutomaton.isSafety_iff.1 hsafe
  refine hw.trans ((widthLe_iff_widthInfLe_safety_of_universal _ hsafe huniv hunivInf _).trans ?_)
  rw [← widthInfLe_coBuchi_univ_iff_safety, ← hacc]
  exact ⟨fun h => ⟨hwf, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Remark `rem:omega` (`arXiv:1811.00483`, Section 6.3, `main.tex:1312`)**:
the width problem for parity $\omega$-automata is EXPTIME-hard. -/
theorem parityWidth_expHard :
    PolyTimeHard @EXP (encPair encParity encNat) ParityWidthProblem := by
  let f : GcInstance → EncParity × ℕ := fun I =>
    let p := gcToWidthInstance I
    (⟨p.1, List.replicate p.1.numStates 0⟩, p.2)
  have hf : ComputableInPolyTime f encGcInstance (encPair encParity encNat) := by
    have hp1 := (ComputableInPolyTime.fst encNFA encNat).comp
      computableInPolyTime_gcToWidthInstance
    have hp2 := (ComputableInPolyTime.snd encNFA encNat).comp
      computableInPolyTime_gcToWidthInstance
    have hzeros : ComputableInPolyTime
        (fun I : GcInstance => List.replicate (gcToWidthInstance I).1.numStates 0)
        encGcInstance (encList encNat) := by
      have hmap := ComputableInPolyTime.mapWithInput (f := fun (_ : GcInstance) (_ : ℕ) => (0 : ℕ))
        (ComputableInPolyTime.range.comp (computableInPolyTime_encNFANumStates.comp hp1))
        (ComputableInPolyTime.const (encIn := encPair encGcInstance encUnary) (encOut := encNat) 0)
      refine hmap.of_enc_eq fun I => congrArg (encList encNat) ?_
      simp [List.map_const']
    exact (computableInPolyTime_encParityMk hp1 hzeros).prod hp2
  refine expHard_of_gcRed hf fun I => ?_
  obtain ⟨hwf, hsafe, huniv, hunivInf, hw, _⟩ := gcToWidthInstance_spec I
  have : Nonempty (Fin (gcToWidthInstance I).1.numAlpha) := ⟨⟨0, hwf.numAlpha_pos⟩⟩
  have hwfP : (f I).1.WellFormed := ⟨hwf, List.length_replicate⟩
  have hcond : (f I).1.toParityCond = parityCond (fun _ => 0) := by
    rw [EncParity.toParityCond_eq]
    congr 1; funext q
    simp [f, List.getD_eq_getElem?_getD, q.isLt]
  rw [mem_parityWidthProblem_iff]
  refine hw.trans ((widthLe_iff_widthInfLe_safety_of_universal _ hsafe huniv hunivInf _).trans ?_)
  rw [← widthInfLe_parity_zero_iff_safety]
  exact ⟨fun h => ⟨hwfP, by simpa [f, hcond] using h⟩,
    fun ⟨_, h⟩ => by simpa [f, hcond] using h⟩

end Papers.arxiv_1811_00483
