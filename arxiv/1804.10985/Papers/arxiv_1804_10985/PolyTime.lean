module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.PolyTimeExec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Complexity Certificates for VASS Termination Algorithms

Proves deterministic polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`)
and `Cslib.Complexity.P` membership for the VASS algorithms defined and verified in
`Papers.arxiv_1804_10985.PolyTimeExec`, unconditionally under standard Lean axioms:

* **Corollary `coro:lin-polytime`** (`main.tex:843-848`): `linearVASSLang ∈ P encVASS`.
* **Lemma `lem:positive-QRF-check`** (`main.tex:1141-1144`): `positiveQRFVASSLang ∈ P encVASS`.
* **Theorem `thm:termination-dimension`** (`main.tex:1046-1051`):
  `ComputableInPolyTime algoMainExec encVASS encAlgoOutput` (combined with
  `algoMainExec_eq_classifyVASS` from `PolyTimeExec`).

## Main results

* `Papers.arxiv_1804_10985.linearVASSLang_mem_P`: Corollary `coro:lin-polytime`.
* `Papers.arxiv_1804_10985.positiveQRFVASSLang_mem_P`: Lemma `lem:positive-QRF-check`.
* `Papers.arxiv_1804_10985.computableInPolyTime_algoMainExec`: Theorem `thm:termination-dimension`
  (polynomial running time of Algorithm 1).
-/

public section

namespace Papers.arxiv_1804_10985

open Cslib.Complexity Cslib.Complexity.LPFeasibility Turing.MultiTapeTM ComputableInPolyTime

private theorem length_encList_sublist {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [encList_cons, List.length_append]
    omega
  | cons_cons a _ ih =>
    simp only [encList_cons, List.length_append]
    omega

private theorem computableInPolyTime_validVASSDecide :
    ComputableInPolyTime validVASSDecide encVASS encBool := by
  have h1 : ComputableInPolyTime (fun I : VASSInstance => decide (1 ≤ I.dim)) encVASS encBool :=
    unary_le' (const 1) (by fun_prop)
  have h2 : ComputableInPolyTime (fun I : VASSInstance => decide (1 ≤ I.numStates))
      encVASS encBool :=
    unary_le' (const 1) (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun I : VASSInstance =>
        I.transitions.all fun t =>
          decide (t.1 < I.numStates) && decide (t.2.2 < I.numStates) && (t.2.1.length == I.dim))
      encVASS encBool := by
    refine allWithInput (encA := encTransTuple) (by fun_prop) ?_
    have ht1 : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.2.1)
        (encPair encVASS encTransTuple) encUnary :=
      (snd encVASS encTransTuple).trans (fst encUnary (encPair (encList encIntBin) encUnary))
    have ht2 : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.2.2)
        (encPair encVASS encTransTuple) (encPair (encList encIntBin) encUnary) :=
      (snd encVASS encTransTuple).trans (snd encUnary (encPair (encList encIntBin) encUnary))
    have ht21 : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.2.2.1)
        (encPair encVASS encTransTuple) (encList encIntBin) :=
      ht2.trans (fst (encList encIntBin) encUnary)
    have ht22 : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.2.2.2)
        (encPair encVASS encTransTuple) encUnary :=
      ht2.trans (snd (encList encIntBin) encUnary)
    have hm : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.1.numStates)
        (encPair encVASS encTransTuple) encUnary := by fun_prop
    have hd : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.1.dim)
        (encPair encVASS encTransTuple) encUnary := by fun_prop
    have hlt1 := unary_lt' ht1 hm
    have hlt2 := unary_lt' ht22 hm
    have hlen : ComputableInPolyTime (fun p : VASSInstance × TransTuple => p.2.2.1.length)
        (encPair encVASS encTransTuple) encUnary :=
      ht21.trans (length (α := ℤ) (enc := encIntBin) (encL := encList encIntBin))
    exact bool_and' (bool_and' hlt1 hlt2) (unary_beq hlen hd)
  have h4 : ComputableInPolyTime
      (fun I : VASSInstance =>
        (List.range I.numStates).all fun q => I.transitions.any fun t => t.1 == q)
      encVASS encBool := by
    refine allWithInput (encA := encUnary) (by fun_prop) ?_
    refine anyWithInput (encA := encTransTuple) (by fun_prop) ?_
    have ht1 : ComputableInPolyTime (fun p : (VASSInstance × ℕ) × TransTuple => p.2.1)
        (encPair (encPair encVASS encUnary) encTransTuple) encUnary :=
      (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
    have hq : ComputableInPolyTime (fun p : (VASSInstance × ℕ) × TransTuple => p.1.2)
        (encPair (encPair encVASS encUnary) encTransTuple) encUnary := by fun_prop
    exact unary_beq ht1 hq
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

private theorem computableInPolyTime_adj1 :
    ComputableInPolyTime (fun p : ℕ × List TransTuple => adj1 p.1 p.2)
      (encPair encUnary (encList encTransTuple)) (encList (encList encBool)) := by
  let encME := encPair encUnary (encList encTransTuple)
  refine mapWithInput (by fun_prop) ?_
  refine mapWithInput (by fun_prop) ?_
  refine anyWithInput (encA := encTransTuple) (by fun_prop) ?_
  let encW := encPair (encPair (encPair encME encUnary) encUnary) encTransTuple
  have ht1 : ComputableInPolyTime
      (fun w : (((ℕ × List TransTuple) × ℕ) × ℕ) × TransTuple => w.2.1) encW encUnary :=
    (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
  have ht22 : ComputableInPolyTime
      (fun w : (((ℕ × List TransTuple) × ℕ) × ℕ) × TransTuple => w.2.2.2) encW encUnary :=
    (snd _ _).trans
      ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
        (snd (encList encIntBin) encUnary))
  have hu : ComputableInPolyTime
      (fun w : (((ℕ × List TransTuple) × ℕ) × ℕ) × TransTuple => w.1.1.2) encW encUnary := by
    fun_prop
  have hv : ComputableInPolyTime
      (fun w : (((ℕ × List TransTuple) × ℕ) × ℕ) × TransTuple => w.1.2) encW encUnary := by
    fun_prop
  exact bool_and' (unary_beq ht1 hu) (unary_beq ht22 hv)

private theorem computableInPolyTime_boolMatStep :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List (List Bool) =>
      boolMatStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) (encList (encList encBool)))
      (encList (encList encBool)) := by
  let encB := encList (encList encBool)
  let encP := encPair (encPair encUnary encB) encB
  refine mapWithInput (by fun_prop) ?_
  refine mapWithInput (by fun_prop) ?_
  let encPUV := encPair (encPair encP encUnary) encUnary
  have hRuv : ComputableInPolyTime
      (fun w : (((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ =>
        (w.1.1.2.getD w.1.2 []).getD w.2 false) encPUV encBool :=
    listGetDWithInput (listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop) false
  have hAny : ComputableInPolyTime
      (fun w : (((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ =>
        (List.range w.1.1.1.1).any fun k =>
          (w.1.1.2.getD w.1.2 []).getD k false && (w.1.1.1.2.getD k []).getD w.2 false)
      encPUV encBool := by
    refine anyWithInput (by fun_prop) ?_
    let encW := encPair encPUV encUnary
    have hR : ComputableInPolyTime
        (fun z : ((((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ) × ℕ => z.1.1.1.2)
        encW encB :=
      (((fst _ _).trans (fst _ _)).trans (fst _ _)).trans (snd _ _)
    have hA : ComputableInPolyTime
        (fun z : ((((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2)
        encW encB :=
      ((((fst _ _).trans (fst _ _)).trans (fst _ _)).trans (fst _ _)).trans (snd _ _)
    have hu : ComputableInPolyTime
        (fun z : ((((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ) × ℕ => z.1.1.2)
        encW encUnary :=
      ((fst _ _).trans (fst _ _)).trans (snd _ _)
    have hv : ComputableInPolyTime
        (fun z : ((((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ) × ℕ => z.1.2)
        encW encUnary :=
      (fst _ _).trans (snd _ _)
    have hk : ComputableInPolyTime
        (fun z : ((((ℕ × List (List Bool)) × List (List Bool)) × ℕ) × ℕ) × ℕ => z.2)
        encW encUnary :=
      snd _ _
    have hRuk := listGetDWithInput (listGetDWithInput hR hu []) hk false
    have hAkv := listGetDWithInput (listGetDWithInput hA hk []) hv false
    exact bool_and' hRuk hAkv
  exact bool_or' hRuv hAny

private theorem computableInPolyTime_posReachMat :
    ComputableInPolyTime (fun p : ℕ × List TransTuple => posReachMat p.1 p.2)
      (encPair encUnary (encList encTransTuple)) (encList (encList encBool)) := by
  let encME := encPair encUnary (encList encTransTuple)
  let encB := encList (encList encBool)
  have hPar : ComputableInPolyTime (fun p : ℕ × List TransTuple => (p.1, adj1 p.1 p.2))
      encME (encPair encUnary encB) :=
    (fst encUnary (encList encTransTuple)).prod computableInPolyTime_adj1
  have hCount : ComputableInPolyTime (fun p : ℕ × List TransTuple => p.1) encME encUnary :=
    fst encUnary (encList encTransTuple)
  let boundFn : ℕ × List TransTuple → ℕ := fun p => p.1 * (2 * (p.1 * 3) + 1)
  have hBoundPoly : PolyBounded (fun p => (encME p).length) boundFn :=
    hCount.polyBounded.mul (((PolyBounded.const 2).mul (hCount.polyBounded.mul (.const 3))).add
      (.const 1))
  have hIter := iterateWith (step := fun (q : ℕ × List (List Bool)) R => boolMatStep q.1 q.2 R)
    hPar hCount computableInPolyTime_adj1 computableInPolyTime_boolMatStep
    (bound := boundFn) hBoundPoly (fun p i _ => by
      obtain ⟨hLen, hRow⟩ := posReachIter_dims p.1 p.2 i
      have hBoolLen : ∀ b : Bool, (encBool b).length ≤ 1 := fun b => by cases b <;> decide
      have hRowEnc : ∀ row ∈ (boolMatStep p.1 (adj1 p.1 p.2))^[i] (adj1 p.1 p.2),
          (encList encBool row).length ≤ p.1 * 3 := fun row hr => by
        have h1 := length_encList_le encBool row (b := 1) fun b _ => hBoolLen b
        rw [hRow row hr] at h1
        exact h1
      have hMatEnc := length_encList_le (encList encBool)
        ((boolMatStep p.1 (adj1 p.1 p.2))^[i] (adj1 p.1 p.2)) (b := p.1 * 3) hRowEnc
      rw [hLen] at hMatEnc
      exact hMatEnc)
  exact hIter.of_enc_eq fun p => congrArg encB rfl

private theorem computableInPolyTime_normalLowerIneqs (b : ℤ) :
    ComputableInPolyTime (fun d : ℕ => normalLowerIneqs d b) encUnary LPFeasibility.encSystem := by
  refine mapWithInput (by fun_prop) ?_
  have hcoeffs : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => if p.2 == j then (-1 : ℤ) else 0)
      (encPair encUnary encUnary) (encList encIntBin) := by
    refine mapWithInput (by fun_prop) ?_
    exact (unary_beq (by fun_prop) (by fun_prop)).ite'
      (const (encOut := encIntBin) (-1)) (const (encOut := encIntBin) 0)
  exact encLinearInequality_mk_polyTime hcoeffs (const b)

private theorem computableInPolyTime_transIneq (b : ℤ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × TransTuple => transIneq p.1.1 p.1.2 p.2 b)
      (encPair (encPair encUnary encUnary) encTransTuple) encLinearInequality := by
  let encP := encPair (encPair encUnary encUnary) encTransTuple
  have ht1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × TransTuple => p.2.1) encP encUnary :=
    (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
  have ht21 : ComputableInPolyTime (fun p : (ℕ × ℕ) × TransTuple => p.2.2.1)
      encP (encList encIntBin) :=
    (snd _ _).trans
      ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
        (fst (encList encIntBin) encUnary))
  have ht22 : ComputableInPolyTime (fun p : (ℕ × ℕ) × TransTuple => p.2.2.2) encP encUnary :=
    (snd _ _).trans
      ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
        (snd (encList encIntBin) encUnary))
  have huPart : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × TransTuple => (List.range p.1.1).map fun i => p.2.2.1.getD i 0)
      encP (encList encIntBin) := by
    refine mapWithInput (by fun_prop) ?_
    exact listGetDWithInput ((fst encP encUnary).trans ht21) (snd encP encUnary) 0
  have hwPart : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × TransTuple =>
        (List.range p.1.2).map fun q =>
          (if q == p.2.2.2 then (1 : ℤ) else 0) - (if q == p.2.1 then (1 : ℤ) else 0))
      encP (encList encIntBin) := by
    refine mapWithInput (by fun_prop) ?_
    have hq2 : ComputableInPolyTime
        (fun w : ((ℕ × ℕ) × TransTuple) × ℕ => if w.2 == w.1.2.2.2 then (1 : ℤ) else 0)
        (encPair encP encUnary) encIntBin :=
      (unary_beq (snd encP encUnary) ((fst encP encUnary).trans ht22)).ite'
        (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) 0)
    have hq1 : ComputableInPolyTime
        (fun w : ((ℕ × ℕ) × TransTuple) × ℕ => if w.2 == w.1.2.1 then (1 : ℤ) else 0)
        (encPair encP encUnary) encIntBin :=
      (unary_beq (snd encP encUnary) ((fst encP encUnary).trans ht1)).ite'
        (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) 0)
    exact intBin_sub' hq2 hq1
  have hcoeffs := (huPart.prod hwPart).trans (listAppend encIntBin)
  exact encLinearInequality_mk_polyTime hcoeffs (const b)

private theorem computableInPolyTime_rfLP :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List TransTuple => rfLP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encTransTuple)) LPFeasibility.encSystem := by
  let encP := encPair (encPair encUnary encUnary) (encList encTransTuple)
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List TransTuple => normalLowerIneqs p.1.1 0)
      encP LPFeasibility.encSystem :=
    ((fst _ _).trans (fst encUnary encUnary)).trans (computableInPolyTime_normalLowerIneqs 0)
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List TransTuple => p.2.map fun t => transIneq p.1.1 p.1.2 t (-1))
      encP LPFeasibility.encSystem := by
    refine mapWithInput (encA := encTransTuple) (snd _ _) ?_
    exact (((fst _ _).trans (fst _ _)).prod (snd _ _)).trans (computableInPolyTime_transIneq (-1))
  exact (h1.prod h2).trans (listAppend encLinearInequality)

private theorem computableInPolyTime_posQRFLP :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List TransTuple => posQRFLP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encTransTuple)) LPFeasibility.encSystem := by
  let encP := encPair (encPair encUnary encUnary) (encList encTransTuple)
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List TransTuple => normalLowerIneqs p.1.1 (-1))
      encP LPFeasibility.encSystem :=
    ((fst _ _).trans (fst encUnary encUnary)).trans (computableInPolyTime_normalLowerIneqs (-1))
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List TransTuple => p.2.map fun t => transIneq p.1.1 p.1.2 t 0)
      encP LPFeasibility.encSystem := by
    refine mapWithInput (encA := encTransTuple) (snd _ _) ?_
    exact (((fst _ _).trans (fst _ _)).prod (snd _ _)).trans (computableInPolyTime_transIneq 0)
  exact (h1.prod h2).trans (listAppend encLinearInequality)

private theorem computableInPolyTime_rankTransLP :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List TransTuple) × TransTuple => rankTransLP p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encTransTuple)) encTransTuple)
      LPFeasibility.encSystem := by
  let encP := encPair (encPair (encPair encUnary encUnary) (encList encTransTuple)) encTransTuple
  have h1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List TransTuple) × TransTuple => normalLowerIneqs p.1.1.1 0)
      encP LPFeasibility.encSystem :=
    (((fst _ _).trans (fst _ _)).trans (fst encUnary encUnary)).trans
      (computableInPolyTime_normalLowerIneqs 0)
  have hHead : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List TransTuple) × TransTuple => transIneq p.1.1.1 p.1.1.2 p.2 (-1))
      encP encLinearInequality :=
    (((fst _ _).trans (fst _ _)).prod (snd _ _)).trans (computableInPolyTime_transIneq (-1))
  have hTail : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List TransTuple) × TransTuple =>
        p.1.2.map fun t => transIneq p.1.1.1 p.1.1.2 t 0)
      encP LPFeasibility.encSystem := by
    refine mapWithInput (encA := encTransTuple) ((fst _ _).trans (snd _ _)) ?_
    exact ((((fst _ _).trans (fst _ _)).trans (fst _ _)).prod (snd _ _)).trans
      (computableInPolyTime_transIneq 0)
  have hCons := (hHead.prod hTail).trans (cons encLinearInequality)
  exact (h1.prod hCons).trans (listAppend encLinearInequality)

private theorem computableInPolyTime_linearVASSDecide :
    ComputableInPolyTime linearVASSDecide encVASS encBool := by
  let encB := encList (encList encBool)
  have hReach : ComputableInPolyTime
      (fun I : VASSInstance => posReachMat I.numStates I.transitions) encVASS encB :=
    ((encVASS_numStates_polyTime id').prod (encVASS_transitions_polyTime id')).trans
      computableInPolyTime_posReachMat
  have hInner : ComputableInPolyTime
      (fun I : VASSInstance =>
        (List.range I.numStates).all fun q =>
          if ((posReachMat I.numStates I.transitions).getD q []).getD q false then
            let sccE := I.transitions.filter fun t =>
              ((posReachMat I.numStates I.transitions).getD q []).getD t.1 false &&
              ((posReachMat I.numStates I.transitions).getD t.1 []).getD q false &&
              ((posReachMat I.numStates I.transitions).getD q []).getD t.2.2 false &&
              ((posReachMat I.numStates I.transitions).getD t.2.2 []).getD q false
            ellipsoidDecide (rfLP I.dim I.numStates sccE)
          else true)
      encVASS encBool := by
    refine allWithInput (by fun_prop) ?_
    let encIQ := encPair encVASS encUnary
    have hRq : ComputableInPolyTime
        (fun p : VASSInstance × ℕ => posReachMat p.1.numStates p.1.transitions) encIQ encB :=
      (fst encVASS encUnary).trans hReach
    have hRqq : ComputableInPolyTime
        (fun p : VASSInstance × ℕ =>
          ((posReachMat p.1.numStates p.1.transitions).getD p.2 []).getD p.2 false)
        encIQ encBool :=
      listGetDWithInput (listGetDWithInput hRq (snd encVASS encUnary) []) (snd encVASS encUnary)
        false
    have hSccE : ComputableInPolyTime
        (fun p : VASSInstance × ℕ =>
          p.1.transitions.filter fun t =>
            ((posReachMat p.1.numStates p.1.transitions).getD p.2 []).getD t.1 false &&
            ((posReachMat p.1.numStates p.1.transitions).getD t.1 []).getD p.2 false &&
            ((posReachMat p.1.numStates p.1.transitions).getD p.2 []).getD t.2.2 false &&
            ((posReachMat p.1.numStates p.1.transitions).getD t.2.2 []).getD p.2 false)
        encIQ (encList encTransTuple) := by
      refine filterWithInput (encA := encTransTuple) (by fun_prop) ?_
      let encIQT := encPair encIQ encTransTuple
      have hRt : ComputableInPolyTime
          (fun w : (VASSInstance × ℕ) × TransTuple =>
            posReachMat w.1.1.numStates w.1.1.transitions) encIQT encB :=
        (fst encIQ encTransTuple).trans hRq
      have hq : ComputableInPolyTime (fun w : (VASSInstance × ℕ) × TransTuple => w.1.2)
          encIQT encUnary := by fun_prop
      have ht1 : ComputableInPolyTime (fun w : (VASSInstance × ℕ) × TransTuple => w.2.1)
          encIQT encUnary :=
        (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
      have ht22 : ComputableInPolyTime (fun w : (VASSInstance × ℕ) × TransTuple => w.2.2.2)
          encIQT encUnary :=
        (snd _ _).trans
          ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
            (snd (encList encIntBin) encUnary))
      have ha1 := listGetDWithInput (listGetDWithInput hRt hq []) ht1 false
      have ha2 := listGetDWithInput (listGetDWithInput hRt ht1 []) hq false
      have ha3 := listGetDWithInput (listGetDWithInput hRt hq []) ht22 false
      have ha4 := listGetDWithInput (listGetDWithInput hRt ht22 []) hq false
      exact bool_and' (bool_and' (bool_and' ha1 ha2) ha3) ha4
    have hDec : ComputableInPolyTime
        (fun p : VASSInstance × ℕ =>
          ellipsoidDecide (rfLP p.1.dim p.1.numStates
            (p.1.transitions.filter fun t =>
              ((posReachMat p.1.numStates p.1.transitions).getD p.2 []).getD t.1 false &&
              ((posReachMat p.1.numStates p.1.transitions).getD t.1 []).getD p.2 false &&
              ((posReachMat p.1.numStates p.1.transitions).getD p.2 []).getD t.2.2 false &&
              ((posReachMat p.1.numStates p.1.transitions).getD t.2.2 []).getD p.2 false)))
        encIQ encBool :=
      (((((fst _ _).trans (encVASS_dim_polyTime id')).prod
        ((fst _ _).trans (encVASS_numStates_polyTime id'))).prod hSccE).trans
        computableInPolyTime_rfLP).trans computableInPolyTime_ellipsoidDecide
    exact hRqq.ite' hDec (const true)
  exact (bool_not.comp computableInPolyTime_validVASSDecide).ite' (const false) hInner

/-- **Corollary `coro:lin-polytime`** (`main.tex:843-848`):
Deciding whether an arbitrary binary-encoded VASS has linear termination complexity is in `P`. -/
theorem linearVASSLang_mem_P : linearVASSLang ∈ Cslib.Complexity.P encVASS :=
  ⟨linearVASSDecide, computableInPolyTime_linearVASSDecide,
    fun I => (linearVASSDecide_eq_true_iff I).symm⟩

private theorem computableInPolyTime_posQRFVASSDecide :
    ComputableInPolyTime posQRFVASSDecide encVASS encBool := by
  have hLP : ComputableInPolyTime
      (fun I : VASSInstance => ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions))
      encVASS encBool :=
    ((((encVASS_dim_polyTime id').prod (encVASS_numStates_polyTime id')).prod
      (encVASS_transitions_polyTime id')).trans computableInPolyTime_posQRFLP).trans
      computableInPolyTime_ellipsoidDecide
  exact bool_and' computableInPolyTime_validVASSDecide hLP

/-- **Lemma `lem:positive-QRF-check`** (`main.tex:1141-1144`):
Deciding whether a binary-encoded VASS admits a positive QRF is in `P`. -/
theorem positiveQRFVASSLang_mem_P : positiveQRFVASSLang ∈ Cslib.Complexity.P encVASS :=
  ⟨posQRFVASSDecide, computableInPolyTime_posQRFVASSDecide,
    fun I => (posQRFVASSDecide_eq_true_iff I).symm⟩

private theorem computableInPolyTime_decompStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × DecompState => decompStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encDecompState) encDecompState := by
  let encB := encList (encList encBool)
  let encP := encPair (encPair encUnary encUnary) encDecompState
  let rFn : (ℕ × ℕ) × DecompState → List (List Bool) := fun p =>
    posReachMat p.1.2 p.2.activeEdges
  have hR : ComputableInPolyTime rFn encP encB :=
    (((fst _ _).trans (snd encUnary encUnary)).prod
      (encDecompState_activeEdges_polyTime (snd _ _))).trans computableInPolyTime_posReachMat
  let sccEdgesFn : (ℕ × ℕ) × DecompState → List TransTuple := fun p =>
    p.2.activeEdges.filter fun t =>
      ((rFn p).getD t.1 []).getD t.2.2 false && ((rFn p).getD t.2.2 []).getD t.1 false
  have hSccEdges : ComputableInPolyTime sccEdgesFn encP (encList encTransTuple) := by
    refine filterWithInput (encA := encTransTuple)
      (encDecompState_activeEdges_polyTime (snd _ _)) ?_
    let encPT := encPair encP encTransTuple
    have hRp := (fst encP encTransTuple).trans hR
    have ht1 : ComputableInPolyTime (fun w : ((ℕ × ℕ) × DecompState) × TransTuple => w.2.1)
        encPT encUnary :=
      (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
    have ht22 : ComputableInPolyTime (fun w : ((ℕ × ℕ) × DecompState) × TransTuple => w.2.2.2)
        encPT encUnary :=
      (snd _ _).trans
        ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
          (snd (encList encIntBin) encUnary))
    exact bool_and'
      (listGetDWithInput (listGetDWithInput hRp ht1 []) ht22 false)
      (listGetDWithInput (listGetDWithInput hRp ht22 []) ht1 false)
  let compOfFn : ((ℕ × ℕ) × DecompState) × TransTuple → List TransTuple := fun w =>
    (sccEdgesFn w.1).filter fun e =>
      ((rFn w.1).getD w.2.1 []).getD e.1 false && ((rFn w.1).getD e.1 []).getD w.2.1 false &&
      ((rFn w.1).getD w.2.1 []).getD e.2.2 false && ((rFn w.1).getD e.2.2 []).getD w.2.1 false
  let encPT := encPair encP encTransTuple
  have hCompOf : ComputableInPolyTime compOfFn encPT (encList encTransTuple) := by
    refine filterWithInput (encA := encTransTuple) ((fst encP encTransTuple).trans hSccEdges) ?_
    let encPTE := encPair encPT encTransTuple
    have hRw := ((fst encPT encTransTuple).trans (fst encP encTransTuple)).trans hR
    have ht1 : ComputableInPolyTime
        (fun z : (((ℕ × ℕ) × DecompState) × TransTuple) × TransTuple => z.1.2.1)
        encPTE encUnary :=
      ((fst _ _).trans (snd _ _)).trans (fst encUnary (encPair (encList encIntBin) encUnary))
    have he1 : ComputableInPolyTime
        (fun z : (((ℕ × ℕ) × DecompState) × TransTuple) × TransTuple => z.2.1)
        encPTE encUnary :=
      (snd _ _).trans (fst encUnary (encPair (encList encIntBin) encUnary))
    have he22 : ComputableInPolyTime
        (fun z : (((ℕ × ℕ) × DecompState) × TransTuple) × TransTuple => z.2.2.2)
        encPTE encUnary :=
      (snd _ _).trans
        ((snd encUnary (encPair (encList encIntBin) encUnary)).trans
          (snd (encList encIntBin) encUnary))
    have ha1 := listGetDWithInput (listGetDWithInput hRw ht1 []) he1 false
    have ha2 := listGetDWithInput (listGetDWithInput hRw he1 []) ht1 false
    have ha3 := listGetDWithInput (listGetDWithInput hRw ht1 []) he22 false
    have ha4 := listGetDWithInput (listGetDWithInput hRw he22 []) ht1 false
    exact bool_and' (bool_and' (bool_and' ha1 ha2) ha3) ha4
  let anyAllNeutFn : (ℕ × ℕ) × DecompState → Bool := fun p =>
    (sccEdgesFn p).any fun t =>
      (compOfFn (p, t)).all fun e => !ellipsoidDecide (rankTransLP p.1.1 p.1.2 (compOfFn (p, t)) e)
  have hAnyAllNeut : ComputableInPolyTime anyAllNeutFn encP encBool := by
    refine anyWithInput (encA := encTransTuple) hSccEdges ?_
    refine allWithInput (encA := encTransTuple) hCompOf ?_
    have hDM := (fst encPT encTransTuple).trans ((fst encP encTransTuple).trans (fst _ _))
    have hC := (fst encPT encTransTuple).trans hCompOf
    have hE := snd encPT encTransTuple
    exact bool_not.comp
      ((((hDM.prod hC).prod hE).trans computableInPolyTime_rankTransLP).trans
        computableInPolyTime_ellipsoidDecide)
  let nextEdgesFn : (ℕ × ℕ) × DecompState → List TransTuple := fun p =>
    (sccEdgesFn p).filter fun t =>
      !ellipsoidDecide (rankTransLP p.1.1 p.1.2 (compOfFn (p, t)) t)
  have hNextEdges : ComputableInPolyTime nextEdgesFn encP (encList encTransTuple) := by
    refine filterWithInput (encA := encTransTuple) hSccEdges ?_
    have hDM := (fst encP encTransTuple).trans (fst _ _)
    have hT := snd encP encTransTuple
    exact bool_not.comp
      ((((hDM.prod hCompOf).prod hT).trans computableInPolyTime_rankTransLP).trans
        computableInPolyTime_ellipsoidDecide)
  have hEmptyState : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × DecompState => { p.2 with halted := true, nonTerm := false })
      encP encDecompState :=
    encDecompState_mk_polyTime (const true) (const false)
      (encDecompState_depth_polyTime (snd _ _)) (encDecompState_activeEdges_polyTime (snd _ _))
  have hNTState : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × DecompState => { p.2 with halted := true, nonTerm := true })
      encP encDecompState :=
    encDecompState_mk_polyTime (const true) (const true)
      (encDecompState_depth_polyTime (snd _ _)) (encDecompState_activeEdges_polyTime (snd _ _))
  have hDoneState : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × DecompState =>
        DecompState.mk true false (p.2.depth + 1) [])
      encP encDecompState :=
    encDecompState_mk_polyTime (const true) (const false)
      (unary_add' (encDecompState_depth_polyTime (snd _ _)) (const 1)) (const [])
  have hContState : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × DecompState =>
        DecompState.mk false false (p.2.depth + 1) (nextEdgesFn p))
      encP encDecompState :=
    encDecompState_mk_polyTime (const false) (const false)
      (unary_add' (encDecompState_depth_polyTime (snd _ _)) (const 1)) hNextEdges
  have hBody :=
    (encDecompState_halted_polyTime (snd _ _)).ite' (snd _ _)
      (((listIsEmpty' encTransTuple).comp hSccEdges).ite' hEmptyState
        (hAnyAllNeut.ite' hNTState
          (((listIsEmpty' encTransTuple).comp hNextEdges).ite' hDoneState hContState)))
  exact hBody.of_enc_eq fun ⟨⟨d, m⟩, s⟩ => congrArg encDecompState rfl

private theorem computableInPolyTime_decompRun :
    ComputableInPolyTime decompRun encVASS encDecompState := by
  have hPar : ComputableInPolyTime (fun I : VASSInstance => (I.dim, I.numStates))
      encVASS (encPair encUnary encUnary) :=
    (encVASS_dim_polyTime id').prod (encVASS_numStates_polyTime id')
  have hCount : ComputableInPolyTime (fun I : VASSInstance => I.dim + 1) encVASS encUnary :=
    unary_add' (encVASS_dim_polyTime id') (const 1)
  have hInit : ComputableInPolyTime
      (fun I : VASSInstance =>
        DecompState.mk false false 0 I.transitions) encVASS encDecompState :=
    encDecompState_mk_polyTime (const false) (const false) (const 0)
      (encVASS_transitions_polyTime id')
  let boundFn : VASSInstance → ℕ := fun I => 4 * (encVASS I).length + 20
  have hBoundPoly : PolyBounded (fun I => (encVASS I).length) boundFn :=
    ((PolyBounded.const 4).mul .self).add (.const 20)
  have hIter := iterateWith (step := fun (q : ℕ × ℕ) s => decompStep q.1 q.2 s)
    hPar hCount hInit computableInPolyTime_decompStep
    (bound := boundFn) hBoundPoly (fun I i hi => by
      obtain ⟨hSub, hDep⟩ := decompIter_sublist_and_depth I i
      set st := (decompStep I.dim I.numStates)^[i]
        { halted := false, nonTerm := false, depth := 0, activeEdges := I.transitions }
      have hlenSt : (encDecompState st).length =
          2 * st.depth + (encList encTransTuple st.activeEdges).length + 7 := by
        simp [encDecompState_apply, encDecompStateFields]
        omega
      have hSubLen : (encList encTransTuple st.activeEdges).length ≤
          (encList encTransTuple I.transitions).length :=
        length_encList_sublist encTransTuple hSub
      have hTransLe : (encList encTransTuple I.transitions).length ≤ (encVASS I).length :=
        encVASS_transitions_length_le I
      have hDimLe : I.dim ≤ (encVASS I).length := by
        have := encVASS_dim_length_le I
        simpa only [encUnary_apply, List.length_replicate] using this
      dsimp only [boundFn]
      omega)
  exact hIter.of_enc_eq fun I => congrArg encDecompState rfl

/-- **Theorem `thm:termination-dimension`** (`main.tex:1046-1051`, polynomial-time computability):
The lockstep realization `algoMainExec` of Algorithm 1 (`algo:main`) is computable in deterministic
polynomial time on multi-tape Turing machines, proved unconditionally under standard Lean axioms. -/
theorem computableInPolyTime_algoMainExec :
    ComputableInPolyTime algoMainExec encVASS encAlgoOutput := by
  have hTight : ComputableInPolyTime
      (fun I : VASSInstance => ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions))
      encVASS encBool :=
    ((((encVASS_dim_polyTime id').prod (encVASS_numStates_polyTime id')).prod
      (encVASS_transitions_polyTime id')).trans computableInPolyTime_posQRFLP).trans
      computableInPolyTime_ellipsoidDecide
  have hOpt : ComputableInPolyTime
      (fun I : VASSInstance =>
        if (decompRun I).nonTerm then (none : Option (ℕ × Bool))
        else some ((decompRun I).depth,
          ellipsoidDecide (posQRFLP I.dim I.numStates I.transitions)))
      encVASS (encOption (encPair encUnary encBool)) :=
    (encDecompState_nonTerm_polyTime computableInPolyTime_decompRun).ite'
      (const none)
      (((encDecompState_depth_polyTime computableInPolyTime_decompRun).prod hTight).trans
        (optionSome (encPair encUnary encBool)))
  refine hOpt.of_enc_eq fun I => ?_
  rw [algoMainExec_eq]
  by_cases hNT : (decompRun I).nonTerm = true
  · simp only [hNT, ↓reduceIte, encAlgoOutput_nonTerminating]
  · simp only [hNT, Bool.false_eq_true, ↓reduceIte, encAlgoOutput_bound]

end Papers.arxiv_1804_10985
