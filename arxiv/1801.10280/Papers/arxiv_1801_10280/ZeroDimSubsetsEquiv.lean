module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Basic
public import Papers.arxiv_1801_10280.ZeroDimSubsets

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.BasisReducibility
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.SeparationT4

/-!
# Zero-Dimensional Subsets: Reductions and Computability Equivalences

This module establishes the Weihrauch reductions and computability equivalence cycle among the
six zero-dimensionality operations (`N`, `N_0`, `M`, `B`, `\tilde{S}`, `S`) and
`UniformlyEffectivelyZeroDim` from Section 4 (Remark 3) and Section 6 of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):

- `zdNormality_weihrauchLe_zdRelNormality` (`N ≤_W N_0`),
  `zdRelNormality_strongWeihrauchLe_zdNormality` (`N_0 ≤_{sW} N`), and
  `zdNormality_weihrauchEquiv_zdRelNormality` (`N ≡_W N_0`).
- `zdRelNormality_strongWeihrauchLe_zdShrink` (`N_0 ≤_{sW} S`),
  `zdShrink_strongWeihrauchLe_zdCoverShrink` (`S ≤_{sW} \tilde{S}`), and
  `zdMinSep_strongWeihrauchLe_zdNormality` (`M ≤_{sW} N` under `ZeroDimensionalSpace`).
- `isComputableProblem_zdClopenBasis_of_zdMinSep` (`M` computable implies `B` computable),
  `isComputableProblem_zdCoverShrink_of_zdClopenBasis` (`B` computable implies `\tilde{S}`
  computable under `ZeroDimensionalSpace`), and `zeroDimSubsets_computable_tfae`, all proved
  under standard Lean axioms.

## Source correspondence

- `short5crev2.tex`:
  - Section 4 (Remark 3, L1887–1906): `zdShrink_strongWeihrauchLe_zdCoverShrink`,
    `isComputableProblem_zdCoverShrink_of_zdClopenBasis`.
  - Section 6 (Propositions 7–8, L2914–3015): `zdNormality_weihrauchLe_zdRelNormality`,
    `zdRelNormality_strongWeihrauchLe_zdRelNormality` / `zdNormality_weihrauchEquiv_zdRelNormality`,
    `zdRelNormality_strongWeihrauchLe_zdShrink`, `zdMinSep_strongWeihrauchLe_zdNormality`,
    `isComputableProblem_zdClopenBasis_of_zdMinSep`, `zeroDimSubsets_computable_tfae`.
-/

public section

open scoped Topology
open Weihrauch Computability TopologicalSpace

namespace Papers.arxiv_1801_10280

/-! ### Internal distance, word-machine, and encoding helpers -/

section Helpers

private lemma isComputableMap_openCompl_closed {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    IsComputableMap (openSetRep M.stdBallNum) (closedSetRep M.stdBallNum)
      ((fun U : OpenSets X ↦ (⟨U.1ᶜ, U.2.isClosed_compl⟩ : ClosedSets X)) :
        OpenSets X →. ClosedSets X) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun p U hUp ↦ ?_⟩
  rw [mem_openSetRep_iff] at hUp
  exact ⟨p, Part.mem_some p, mem_closedSetRep_iff.mpr (by simp [hUp])⟩

private lemma exists_dist_rat_approx {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧ ∀ i j ℓ : ℕ,
      |dist (M.denseSeq i) (M.denseSeq j) - (μ (Nat.pair i j) ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hdist : IsComputableMap Representation.natRep cauchyRepReal
      (PFun.lift fun n : ℕ ↦ dist (M.denseSeq n.unpair.1) (M.denseSeq n.unpair.2)) :=
    M.computable_dist.comp_total isComputableMap_natRep_unpair
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hdist
  exact ⟨μ, hμ_comp, fun i j ℓ ↦ by simpa using hμ_approx (Nat.pair i j) ℓ⟩

private lemma exists_ball_formalIncl_finset {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) (S : Finset ℕ) {x : X}
    (hx : ∀ b ∈ S, x ∈ M.stdBallNum b) :
    ∃ e : ℕ, x ∈ M.stdBallNum e ∧ ∀ b ∈ S, M.stdBallFormalIncl e b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) 1 one_pos
    refine ⟨Nat.pair a (posRatCode 1), ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    rw [M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode one_pos, Metric.mem_ball]
    simpa [dist_comm] using hxa
  | insert b s _ ih =>
    obtain ⟨e₁, hxe₁, hs₁⟩ := ih fun c hc ↦ hx c (Finset.mem_insert_of_mem hc)
    obtain ⟨e, hxe, heb, hee₁⟩ := (formalInclAx3_iff.mp M.formalInclAx3_stdBall) b e₁ x
      ⟨hx b (Finset.mem_insert_self b s), hxe₁⟩
    refine ⟨e, hxe, fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ heb) fun hcs ↦ ?_⟩
    have h1 := hee₁; have h2 := hs₁ c hcs; rw [M.stdBallFormalIncl_def] at h1 h2 ⊢
    have := dist_triangle (M.denseSeq e.unpair.1) (M.denseSeq e₁.unpair.1) (M.denseSeq c.unpair.1)
    linarith

private lemma maxRange_mono {f : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    maxRange m f ≤ maxRange n f := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hmn; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      rw [maxRange_def (n + 1), maxRange_def n]
      exact le_max_right _ _
    · exact le_rfl

private lemma openSetOfName_succ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    openSetOfName M.stdBallNum (fun n ↦ n + 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) 1 one_pos
  refine mem_openSetOfName_iff.mpr ⟨Nat.pair a (posRatCode 1), by omega, ?_⟩
  rw [Nat.add_sub_cancel, M.stdBallNum_apply, Nat.unpair_pair, posRatNum_posRatCode one_pos,
    Metric.mem_ball]
  simpa [dist_comm] using hxa

private lemma mem_openSetRep_const_succ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    (c : ℕ) :
    (⟨M.stdBallNum c, M.stdBallNum.isOpen_apply c⟩ : OpenSets X) ∈
      openSetRep M.stdBallNum (fun _ ↦ c + 1) := by
  rw [mem_openSetRep_iff]; ext z; simp only [mem_openSetOfName_iff]
  exact ⟨fun hz ↦ ⟨0, by omega, by simpa using hz⟩, fun ⟨_, _, hz⟩ ↦ by simpa using hz⟩

private lemma isType2Computable_wordMachineOfStep {step : List ℕ → ℕ → Option ℕ}
    (hcomp : Computable₂ step) (hcons : IsPrefixConsistent step) :
    IsType2Computable (evalWordMachine (wordMachineOfStep step)) :=
  IsType2Computable.of_step hcomp hcons fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff

private def zdReqM (m : ℕ) : ℕ := 4 * max m.unpair.1 (m.unpair.2.unpair.1 + 1) + 4
private def zdReqPrefix (m : ℕ) : ℕ := maxRange (m + 1) zdReqM
private def zdBallCode (u : List ℕ) (k : ℕ) : ℕ :=
  Nat.pair (u.getD (4 * (k + 1)) 0) (Nat.pair 0 (2 ^ k - 1))
private def zdTestStream (step : ℕ → ℕ → ℕ → Bool) (u : List ℕ) (m : ℕ) : Bool :=
  let rj := u.getD (4 * m.unpair.1 + 2) 0
  decide (1 ≤ rj) && step (zdBallCode u m.unpair.2.unpair.1) (rj - 1) m.unpair.2.unpair.2
private def zdCandPred (step : ℕ → ℕ → ℕ → Bool) (wk : List ℕ × ℕ) (m : ℕ) : Bool :=
  decide (zdReqPrefix m ≤ wk.1.length) && zdTestStream step wk.1 m
private def zdFindWitness (step : ℕ → ℕ → ℕ → Bool) (u : List ℕ) : Option ℕ :=
  firstHit (zdCandPred step) (u, 0) u.length
private def zdOutStep (step : ℕ → ℕ → ℕ → Bool) (ψ : ℕ → ℕ → ℕ)
    (u : List ℕ) (idx : ℕ) : Option ℕ :=
  if idx.bodd then if decide (idx < u.length) then some (u.getD idx 0) else none
  else (zdFindWitness step u).casesOn none fun m₀ ↦
    if idx.div2.bodd then some (u.getD (4 * m₀.unpair.1 + 2) 0)
    else some (ψ (zdBallCode u m₀.unpair.2.unpair.1) idx.div2.div2)

private lemma computable_zdBallCode : Computable₂ zdBallCode :=
  Computable₂.mk <| (comp_npair (comp_getD 0 Computable.fst
      (comp_mul (Computable.const 4) (Primrec.succ.to_comp.comp Computable.snd)))
    (comp_npair (Computable.const 0)
      (Primrec.pred.to_comp.comp (Primrec.nat_pow.to_comp.comp (Computable.const 2)
        Computable.snd)))).of_eq fun _ ↦ rfl

private lemma computable_zdOutStep {step : ℕ → ℕ → ℕ → Bool} {ψ : ℕ → ℕ → ℕ}
    (hstep : Computable fun t : (ℕ × ℕ) × ℕ ↦ step t.1.1 t.1.2 t.2) (hψ : Computable₂ ψ) :
    Computable₂ (zdOutStep step ψ) := by
  have hreqM : Computable zdReqM := comp_add (comp_mul (Computable.const 4)
    (Primrec.nat_max.to_comp.comp computable_unpair1
      (Primrec.succ.to_comp.comp computable_unpair21))) (Computable.const 4)
  have hreqP : Computable zdReqPrefix := computable_maxRange
    (Primrec.succ.to_comp.comp Computable.id) (hreqM.comp Computable.snd).to₂
  have htest : Computable₂ (zdTestStream step) := by
    have hrj := comp_getD 0 (Computable.fst : Computable fun p : List ℕ × ℕ ↦ p.1)
      (comp_add (comp_mul (Computable.const 4) (computable_unpair1.comp Computable.snd))
        (Computable.const 2))
    have hc := computable_zdBallCode.comp Computable.fst (computable_unpair21.comp Computable.snd)
    exact Computable₂.mk <| (comp_and (comp_le (Computable.const 1) hrj) (hstep.comp
      ((hc.pair (Primrec.pred.to_comp.comp hrj)).pair (computable_unpair22.comp Computable.snd)))
      ).of_eq fun _ ↦ rfl
  have hcand : Computable₂ (zdCandPred step) := Computable₂.mk <|
    (comp_and (comp_le (hreqP.comp Computable.snd)
      (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
      (htest.comp (Computable.fst.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl
  have hfind : Computable (zdFindWitness step) :=
    (computable_firstHit hcand (Computable.list_length.comp Computable.fst)).comp
      (Computable.id.pair (Computable.const 0))
  have hsome : Computable₂ fun (p : List ℕ × ℕ) (m₀ : ℕ) ↦
      if p.2.div2.bodd then some (p.1.getD (4 * m₀.unpair.1 + 2) 0)
      else some (ψ (zdBallCode p.1 m₀.unpair.2.unpair.1) p.2.div2.div2) := by
    have hp1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
    have hp2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
    have hm1 := comp_getD 0 hp1 (comp_add (comp_mul (Computable.const 4)
      (computable_unpair1.comp Computable.snd)) (Computable.const 2))
    have hc := computable_zdBallCode.comp hp1 (computable_unpair21.comp Computable.snd)
    exact Computable₂.mk <| (Computable.cond (Primrec.nat_bodd.to_comp.comp
        (Primrec.nat_div2.to_comp.comp hp2)) (Computable.option_some.comp hm1)
      (Computable.option_some.comp (hψ.comp hc (Primrec.nat_div2.to_comp.comp
        (Primrec.nat_div2.to_comp.comp hp2))))).of_eq fun q ↦ by cases q.1.2.div2.bodd <;> rfl
  exact Computable₂.mk <| (Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
    (Computable.cond (comp_lt Computable.snd (Computable.list_length.comp Computable.fst))
      (Computable.option_some.comp (comp_getD 0 Computable.fst Computable.snd))
      (Computable.const none))
    (Computable.option_casesOn (hfind.comp Computable.fst) (Computable.const none) hsome)).of_eq
    fun p ↦ by dsimp only [zdOutStep]; cases p.2.bodd <;> simp

private lemma zdTestStream_agree (step : ℕ → ℕ → ℕ → Bool) {u v : List ℕ} {m : ℕ}
    (huv : u <+: v) (hle : zdReqM m ≤ u.length) :
    zdTestStream step v m = zdTestStream step u m := by
  have hj : 4 * m.unpair.1 + 2 < u.length := by dsimp [zdReqM] at hle; omega
  have hk : 4 * (m.unpair.2.unpair.1 + 1) < u.length := by dsimp [zdReqM] at hle; omega
  dsimp only [zdTestStream, zdBallCode]
  rw [getD_prefixWord_of_lt_le huv hj, getD_prefixWord_of_lt_le huv hk]

private lemma zdFindWitness_mono (step : ℕ → ℕ → ℕ → Bool) {u v : List ℕ} {m₀ : ℕ}
    (huv : u <+: v) (hu : zdFindWitness step u = some m₀) :
    zdFindWitness step v = some m₀ := by
  obtain ⟨hm₀u, hcand, hmin⟩ := (firstHit_spec (zdCandPred step) (u, 0) u.length).2 m₀ |>.mp hu
  simp only [zdCandPred, Bool.and_eq_true, decide_eq_true_eq] at hcand
  refine (firstHit_spec (zdCandPred step) (v, 0) v.length).2 m₀ |>.mpr
    ⟨lt_of_lt_of_le hm₀u huv.length_le, ?_, fun m' hm' ↦ ?_⟩
  · simp only [zdCandPred, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hcand.1.trans huv.length_le, (zdTestStream_agree step huv
      ((le_maxRange zdReqM (Nat.lt_succ_self m₀)).trans hcand.1)).trans hcand.2⟩
  · have hm'_le : zdReqPrefix m' ≤ u.length :=
      (maxRange_mono (Nat.succ_le_succ hm'.le)).trans hcand.1
    have hfalse := hmin m' hm'
    simp only [zdCandPred, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hfalse
    simp only [zdCandPred, Bool.and_eq_false_iff]
    exact Or.inr ((zdTestStream_agree step huv
      ((le_maxRange zdReqM (Nat.lt_succ_self m')).trans hm'_le)).trans
        (hfalse.resolve_left (not_lt.mpr hm'_le)))

private lemma isPrefixConsistent_zdOutStep (step : ℕ → ℕ → ℕ → Bool) (ψ : ℕ → ℕ → ℕ) :
    IsPrefixConsistent (zdOutStep step ψ) :=
  isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [zdOutStep] at hb ⊢
    cases hodd : idx.bodd <;> simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    · cases hf : zdFindWitness step u with
      | none => rw [hf] at hb; cases hb
      | some m₀ =>
        rw [hf] at hb; rw [zdFindWitness_mono step huv hf]
        obtain ⟨_, hcand, _⟩ := (firstHit_spec (zdCandPred step) (u, 0) u.length).2 m₀ |>.mp hf
        simp only [zdCandPred, Bool.and_eq_true, decide_eq_true_eq] at hcand
        have hreq := (le_maxRange zdReqM (Nat.lt_succ_self m₀)).trans hcand.1
        have hj : 4 * m₀.unpair.1 + 2 < u.length := by dsimp [zdReqM] at hreq; omega
        have hk : 4 * (m₀.unpair.2.unpair.1 + 1) < u.length := by dsimp [zdReqM] at hreq; omega
        dsimp only [zdBallCode] at hb ⊢
        rw [getD_prefixWord_of_lt_le huv hj, getD_prefixWord_of_lt_le huv hk]; exact hb
    · split_ifs at hb with hlt
      · have hlt' := of_decide_eq_true hlt
        rw [ite_eq_left_iff.mpr
            fun h ↦ absurd (decide_eq_true (lt_of_lt_of_le hlt' huv.length_le)) h,
          getD_prefixWord_of_lt_le huv hlt']
        exact hb

private def zdExtU (u : List ℕ) (i : ℕ) : ℕ :=
  if i < u.length then u.getD i 0 else u.getD (u.length - 1) 0

private def zdInWord (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range w.length).map fun i ↦
    if i.bodd then w.getD i.div2 0
    else if i.div2.bodd then m.unpair.2.unpair.1 + 1 else zdExtU (decList m.unpair.1) i.div2.div2

private lemma computable_zdInWord : Computable₂ zdInWord := by
  have hm : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hw : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hi : Computable fun p : (ℕ × List ℕ) × ℕ ↦ p.2 := Computable.snd
  have ha := Primrec.nat_div2.to_comp.comp hi; have hadiv := Primrec.nat_div2.to_comp.comp ha
  have hu := computable_decList.comp (computable_unpair1.comp hm)
  have hextU := Computable.cond (comp_lt hadiv (Computable.list_length.comp hu))
    (comp_getD 0 hu hadiv)
    (comp_getD 0 hu (Primrec.pred.to_comp.comp (Computable.list_length.comp hu)))
  have hbody : Computable₂ fun (p : ℕ × List ℕ) (i : ℕ) ↦
      if i.bodd then p.2.getD i.div2 0
      else if i.div2.bodd then p.1.unpair.2.unpair.1 + 1
      else zdExtU (decList p.1.unpair.1) i.div2.div2 :=
    Computable₂.mk <| (Computable.cond (Primrec.nat_bodd.to_comp.comp hi) (comp_getD 0 hw ha)
      (Computable.cond (Primrec.nat_bodd.to_comp.comp ha)
        (Primrec.succ.to_comp.comp (computable_unpair21.comp hm)) hextU)).of_eq fun q ↦ by
          cases q.2.bodd <;> cases q.2.div2.bodd <;> simp [zdExtU]
  exact Computable₂.mk <| (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.list_length.comp Computable.snd)) hbody).of_eq
    fun _ ↦ rfl

private lemma zdInWord_prefix {m : ℕ} {u v : List ℕ} (huv : u <+: v) :
    zdInWord m u <+: zdInWord m v := by
  refine ⟨((List.range (v.length - u.length)).map (u.length + ·)).map fun i ↦
    if i.bodd then v.getD i.div2 0
    else if i.div2.bodd then m.unpair.2.unpair.1 + 1
    else zdExtU (decList m.unpair.1) i.div2.div2, ?_⟩
  dsimp only [zdInWord]
  have hvlen : v.length = u.length + (v.length - u.length) := (Nat.add_sub_of_le huv.length_le).symm
  conv_rhs => rw [hvlen, List.range_add, List.map_append]
  congr 1; refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi; cases hodd : i.bodd
  · rfl
  · have hid : i.div2 < u.length := by have := Nat.div2_val i ▸ Nat.div_le_self i 2; omega
    simp only [ite_true]; rw [getD_prefixWord_of_lt_le huv hid]

private lemma zdInWord_prefixWord (m : ℕ) (p : ℕ → ℕ) (N : ℕ) :
    zdInWord m (prefixWord p N) =
      prefixWord (pairStream (pairStream (zdExtU (decList m.unpair.1))
        (fun _ ↦ m.unpair.2.unpair.1 + 1)) p) N := by
  refine List.ext_getElem (by simp [zdInWord]) fun i hi1 hi2 ↦ ?_
  simp only [zdInWord, length_prefixWord, List.getElem_map, List.getElem_range] at hi1 ⊢
  rw [getElem_prefixWord _ N i hi2, pairStream_apply]
  cases hodd : i.bodd
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, pairStream_apply]
    cases hodd2 : i.div2.bodd <;> simp
  · have hlt : i < N := by simpa [zdInWord] using hi1
    have hid : i.div2 < N := by have := Nat.div2_val i ▸ Nat.div_le_self i 2; omega
    rw [getD_prefixWord p hid 0]; simp

private def zdBasisPasses (μ : ℕ → ℕ → ℚ) (m : ℕ) : Bool :=
  let u := decList m.unpair.1; let c := m.unpair.2.unpair.1; let s := m.unpair.2.unpair.2
  decide (1 ≤ u.length) &&
    allLt u.length (fun i ↦ allLt u.length (fun j ↦
      !decide (i < j) ||
        decide (μ (Nat.pair (u.getD i 0) (u.getD j 0)) s + (2 : ℚ)⁻¹ ^ s < (2 : ℚ)⁻¹ ^ i))) &&
    decide (μ (Nat.pair (u.getD (u.length - 1) 0) c.unpair.1) s + (2 : ℚ)⁻¹ ^ s <
      posRatNum c.unpair.2)

private lemma computable_zdBasisPasses {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable (zdBasisPasses μ) := by
  have hu := computable_decList.comp computable_unpair1
  have hc := computable_unpair21; have hs := computable_unpair22
  have hinner : Computable₂ fun (mi : ℕ × ℕ) (j : ℕ) ↦
      !decide (mi.2 < j) || decide (μ (Nat.pair ((decList mi.1.unpair.1).getD mi.2 0)
        ((decList mi.1.unpair.1).getD j 0)) mi.1.unpair.2.unpair.2 +
        (2 : ℚ)⁻¹ ^ mi.1.unpair.2.unpair.2 < (2 : ℚ)⁻¹ ^ mi.2) := by
    have hm := Computable.fst.comp (Computable.fst : Computable fun q : (ℕ × ℕ) × ℕ ↦ q.1)
    have hi := Computable.snd.comp (Computable.fst : Computable fun q : (ℕ × ℕ) × ℕ ↦ q.1)
    have hj : Computable fun q : (ℕ × ℕ) × ℕ ↦ q.2 := Computable.snd
    have hlhs := computable_rat_add.comp (hμ.comp
        (comp_npair (comp_getD 0 (hu.comp hm) hi) (comp_getD 0 (hu.comp hm) hj)) (hs.comp hm))
      (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) (hs.comp hm))
    exact Computable₂.mk <| (comp_or (comp_not (comp_lt hi hj)) (computable_rat_lt_decide.comp
      (hlhs.pair (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) hi)))).of_eq fun _ ↦ rfl
  have houter := computable₂_mk (computable_allLt (Computable.list_length.comp
    (hu.comp Computable.fst)) hinner) fun _ _ ↦ rfl
  have hlast := computable_rat_lt_decide.comp ((computable_rat_add.comp (hμ.comp (comp_npair
      (comp_getD 0 hu (Primrec.pred.to_comp.comp (Computable.list_length.comp hu)))
      (computable_unpair1.comp hc)) hs)
    (computable_rat_pow.comp (Computable.const ((2 : ℚ)⁻¹)) hs)).pair
    (computable_posRatNum.comp (computable_unpair2.comp hc)))
  exact (comp_and (comp_and (comp_le (Computable.const 1) (Computable.list_length.comp hu))
    (computable_allLt (Computable.list_length.comp hu) houter)) hlast).of_eq fun _ ↦ rfl

private def zdCoverValid (z : List ℕ) (t : ℕ) : Bool :=
  let vt := z.getD (2 * Nat.pair t.unpair.1 t.unpair.2.unpair.1) 0
  let et := z.getD (4 * t.unpair.2.unpair.2.unpair.2 + 3) 0
  decide (1 ≤ vt) && decide (et = Nat.pair t.unpair.2.unpair.2.unpair.1 (vt - 1) + 1)

private def zdCoverCoordT (idx t : ℕ) : ℕ :=
  let it := (epField t idx.unpair.2.unpair.2.unpair.2).unpair.1
  let m := t.unpair.2.unpair.2.unpair.1
  max (max (2 * Nat.pair t.unpair.1 t.unpair.2.unpair.1 + 1)
        (4 * t.unpair.2.unpair.2.unpair.2 + 4))
    (max (4 * Nat.pair m (2 * it) + 2) (4 * Nat.pair m (2 * it + 1) + 2))

private def zdCoverReq (idx : ℕ) : ℕ :=
  maxRange (Nat.pair idx.unpair.1 idx.unpair.2.unpair.1 + 1) (zdCoverCoordT idx)

private def zdCoverStepOut (step : ℕ → ℕ → ℕ → Bool) (z : List ℕ) (idx : ℕ) : ℕ :=
  let n := Nat.pair idx.unpair.1 idx.unpair.2.unpair.1
  let b := idx.unpair.2.unpair.2.unpair.1; let code := idx.unpair.2.unpair.2.unpair.2
  if zdCoverValid z n && allLt (n + 1) (fun t ↦
      let pr := (epField t code).unpair; let m := t.unpair.2.unpair.2.unpair.1
      if t = n then
        let a := z.getD (4 * Nat.pair m (2 * pr.1) + 1) 0
        decide (1 ≤ a) && step b (a - 1) pr.2
      else if zdCoverValid z t then
        let a := z.getD (4 * Nat.pair m (2 * pr.1 + 1) + 1) 0
        decide (1 ≤ a) && step b (a - 1) pr.2
      else true)
  then b + 1 else 0

private lemma zdCoverReq_lt_v {idx t : ℕ} (ht : t ≤ Nat.pair idx.unpair.1 idx.unpair.2.unpair.1) :
    2 * Nat.pair t.unpair.1 t.unpair.2.unpair.1 < zdCoverReq idx := by
  have h1 := le_maxRange (zdCoverCoordT idx) (Nat.lt_add_one_of_le ht)
  have h2 : 2 * Nat.pair t.unpair.1 t.unpair.2.unpair.1 + 1 ≤ zdCoverCoordT idx t := by
    dsimp only [zdCoverCoordT]; exact (le_max_left _ _).trans (le_max_left _ _)
  dsimp only [zdCoverReq]; omega

private lemma zdCoverReq_lt_e {idx t : ℕ} (ht : t ≤ Nat.pair idx.unpair.1 idx.unpair.2.unpair.1) :
    4 * t.unpair.2.unpair.2.unpair.2 + 3 < zdCoverReq idx := by
  have h1 := le_maxRange (zdCoverCoordT idx) (Nat.lt_add_one_of_le ht)
  have h2 : 4 * t.unpair.2.unpair.2.unpair.2 + 4 ≤ zdCoverCoordT idx t := by
    dsimp only [zdCoverCoordT]; exact (le_max_right _ _).trans (le_max_left _ _)
  dsimp only [zdCoverReq]; omega

private lemma zdCoverReq_lt_u {idx t : ℕ} (ht : t ≤ Nat.pair idx.unpair.1 idx.unpair.2.unpair.1) :
    4 * Nat.pair t.unpair.2.unpair.2.unpair.1
      (2 * (epField t idx.unpair.2.unpair.2.unpair.2).unpair.1) + 1 < zdCoverReq idx := by
  have h1 := le_maxRange (zdCoverCoordT idx) (Nat.lt_add_one_of_le ht)
  have h2 : 4 * Nat.pair t.unpair.2.unpair.2.unpair.1
      (2 * (epField t idx.unpair.2.unpair.2.unpair.2).unpair.1) + 2 ≤ zdCoverCoordT idx t := by
    dsimp only [zdCoverCoordT]; exact (le_max_left _ _).trans (le_max_right _ _)
  dsimp only [zdCoverReq]; omega

private lemma zdCoverReq_lt_v' {idx t : ℕ} (ht : t ≤ Nat.pair idx.unpair.1 idx.unpair.2.unpair.1) :
    4 * Nat.pair t.unpair.2.unpair.2.unpair.1
      (2 * (epField t idx.unpair.2.unpair.2.unpair.2).unpair.1 + 1) + 1 < zdCoverReq idx := by
  have h1 := le_maxRange (zdCoverCoordT idx) (Nat.lt_add_one_of_le ht)
  have h2 : 4 * Nat.pair t.unpair.2.unpair.2.unpair.1
      (2 * (epField t idx.unpair.2.unpair.2.unpair.2).unpair.1 + 1) + 2 ≤ zdCoverCoordT idx t := by
    dsimp only [zdCoverCoordT]; exact (le_max_right _ _).trans (le_max_right _ _)
  dsimp only [zdCoverReq]; omega

private lemma computable_zdCoverValid : Computable₂ zdCoverValid := by
  have hz : Computable fun p : List ℕ × ℕ ↦ p.1 := Computable.fst
  have ht : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
  have hvt := comp_getD 0 hz (comp_mul (Computable.const 2)
    (comp_npair (computable_unpair1.comp ht) (computable_unpair21.comp ht)))
  have het := comp_getD 0 hz (comp_add (comp_mul (Computable.const 4)
    (computable_unpair222.comp ht)) (Computable.const 3))
  exact Computable₂.mk <| (comp_and (comp_le (Computable.const 1) hvt)
    (comp_eq het (Primrec.succ.to_comp.comp (comp_npair (computable_unpair221.comp ht)
      (Primrec.pred.to_comp.comp hvt))))).of_eq fun _ ↦ rfl

private lemma computable_zdCoverReq : Computable zdCoverReq := by
  have hidx : Computable fun p : ℕ × ℕ ↦ p.1 := Computable.fst
  have ht : Computable fun p : ℕ × ℕ ↦ p.2 := Computable.snd
  have hit := computable_unpair1.comp (comp_getD 0
    (computable_decList.comp (computable_unpair222.comp hidx)) ht)
  have hm := computable_unpair221.comp ht
  have h1 := Primrec.nat_max.to_comp.comp
    (Primrec.succ.to_comp.comp (comp_mul (Computable.const 2)
      (comp_npair (computable_unpair1.comp ht) (computable_unpair21.comp ht))))
    (Primrec.succ.to_comp.comp (comp_add (comp_mul (Computable.const 4)
      (computable_unpair222.comp ht)) (Computable.const 3)))
  have h2 := Primrec.nat_max.to_comp.comp
    (Primrec.succ.to_comp.comp (comp_add (comp_mul (Computable.const 4)
      (comp_npair hm (comp_mul (Computable.const 2) hit))) (Computable.const 1)))
    (Primrec.succ.to_comp.comp (comp_add (comp_mul (Computable.const 4)
      (comp_npair hm (Primrec.succ.to_comp.comp (comp_mul (Computable.const 2) hit))))
      (Computable.const 1)))
  have hcoord : Computable₂ zdCoverCoordT :=
    Computable₂.mk <| (Primrec.nat_max.to_comp.comp h1 h2).of_eq fun p ↦ by
      dsimp only [zdCoverCoordT]; rw [epField_apply]
  exact computable_maxRange
    (Primrec.succ.to_comp.comp (comp_npair computable_unpair1 computable_unpair21)) hcoord

private lemma computable_zdCoverStepOut {step : ℕ → ℕ → ℕ → Bool}
    (hstep : Computable fun t : (ℕ × ℕ) × ℕ ↦ step t.1.1 t.1.2 t.2) :
    Computable₂ (zdCoverStepOut step) := by
  have hz : Computable fun p : List ℕ × ℕ ↦ p.1 := Computable.fst
  have hidx : Computable fun p : List ℕ × ℕ ↦ p.2 := Computable.snd
  have hn := comp_npair (computable_unpair1.comp hidx) (computable_unpair21.comp hidx)
  have hb := computable_unpair221.comp hidx
  have hcond_t : Computable₂ fun (p : List ℕ × ℕ) (t : ℕ) ↦
      let pr := (epField t p.2.unpair.2.unpair.2.unpair.2).unpair
      let m := t.unpair.2.unpair.2.unpair.1
      if t = Nat.pair p.2.unpair.1 p.2.unpair.2.unpair.1 then
        let a := p.1.getD (4 * Nat.pair m (2 * pr.1) + 1) 0
        decide (1 ≤ a) && step p.2.unpair.2.unpair.2.unpair.1 (a - 1) pr.2
      else if zdCoverValid p.1 t then
        let a := p.1.getD (4 * Nat.pair m (2 * pr.1 + 1) + 1) 0
        decide (1 ≤ a) && step p.2.unpair.2.unpair.2.unpair.1 (a - 1) pr.2
      else true := by
    have hp1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1 := Computable.fst.comp Computable.fst
    have hp2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 := Computable.snd.comp Computable.fst
    have ht : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2 := Computable.snd
    have hqn := comp_npair (computable_unpair1.comp hp2) (computable_unpair21.comp hp2)
    have hqb := computable_unpair221.comp hp2; have hm := computable_unpair221.comp ht
    have hpair := comp_getD 0 (computable_decList.comp (computable_unpair222.comp hp2)) ht
    have hidxt := computable_unpair1.comp hpair; have hstt := computable_unpair2.comp hpair
    have hau := comp_getD 0 hp1 (comp_add (comp_mul (Computable.const 4)
      (comp_npair hm (comp_mul (Computable.const 2) hidxt))) (Computable.const 1))
    have hav := comp_getD 0 hp1 (comp_add (comp_mul (Computable.const 4)
      (comp_npair hm (Primrec.succ.to_comp.comp (comp_mul (Computable.const 2) hidxt))))
      (Computable.const 1))
    exact Computable₂.mk <| (Computable.cond (comp_eq ht hqn)
      (comp_and (comp_le (Computable.const 1) hau)
        (hstep.comp ((hqb.pair (Primrec.pred.to_comp.comp hau)).pair hstt)))
      (Computable.cond (computable_zdCoverValid.comp hp1 ht)
        (comp_and (comp_le (Computable.const 1) hav)
          (hstep.comp ((hqb.pair (Primrec.pred.to_comp.comp hav)).pair hstt)))
        (Computable.const true))).of_eq fun q ↦ by
      by_cases h1 : q.2 = Nat.pair q.1.2.unpair.1 q.1.2.unpair.2.unpair.1 <;>
        by_cases h2 : zdCoverValid q.1.1 q.2 = true <;> simp [h1, h2, epField_apply]
  have hfull := comp_and (computable_zdCoverValid.comp hz hn)
    (computable_allLt (Primrec.succ.to_comp.comp hn) hcond_t)
  exact Computable₂.mk <| (computable_ite_bool hfull (Primrec.succ.to_comp.comp hb)
    (Computable.const 0)).of_eq fun _ ↦ rfl

end Helpers

/-! ### Weihrauch reductions among `N`, `N_0`, `M`, `S`, and `\tilde{S}` -/

section Reductions

/-- Weihrauch reduction `zdNormalityOp ≤_W zdRelNormalityOp` (`N ≤_W N_0`) for classes of closed
subsets uniformly reducible to `closedSetSubtypeRep`. -/
theorem zdNormality_weihrauchLe_zdRelNormality {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed)) :
    WeihrauchReducible (zdNormalityOp M δY) (zdRelNormalityOp M δY) := by
  let ρIn := ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY
  let ρUV := (openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)
  let g : ((ClosedSets X × ClosedSets X) × {Y : Set X // Y ∈ Yset}) × (OpenSets X × OpenSets X) →
      ClosedSets X × ClosedSets X := fun ⟨⟨⟨A, B⟩, Y⟩, ⟨U, V⟩⟩ ↦
    (⟨A.1 ∪ (Y.1 ∩ V.1ᶜ), A.2.union ((hclosed Y.1 Y.2).inter V.2.isClosed_compl)⟩,
     ⟨B.1 ∪ (Y.1 ∩ U.1ᶜ), B.2.union ((hclosed Y.1 Y.2).inter U.2.isClosed_compl)⟩)
  have hYcl : IsComputableMap (ρIn.prod ρUV) (closedSetRep M.stdBallNum)
      (PFun.lift fun x ↦ (⟨x.1.2.1, hclosed x.1.2.1 x.1.2.2⟩ : ClosedSets X)) :=
    ((repLe_closedSetSubtypeRep_iff hclosed).mp hrep).comp_total
      ((isComputableMap_snd _ _).comp_total (isComputableMap_fst ρIn ρUV))
  have hC : IsComputableMap (ρIn.prod ρUV) (closedSetRep M.stdBallNum)
      (PFun.lift fun x ↦ (g x).1) :=
    (isComputableMap_closedSet_union M).comp_total
      (((isComputableMap_fst _ _).comp_total ((isComputableMap_fst _ _).comp_total
          (isComputableMap_fst ρIn ρUV))).prodMk_total
        ((isComputableMap_closedSet_inter M.stdBallNum).comp_total
          (hYcl.prodMk_total ((isComputableMap_openCompl_closed M).comp_total
            ((isComputableMap_snd _ _).comp_total (isComputableMap_snd ρIn ρUV))))))
  have hD : IsComputableMap (ρIn.prod ρUV) (closedSetRep M.stdBallNum)
      (PFun.lift fun x ↦ (g x).2) :=
    (isComputableMap_closedSet_union M).comp_total
      (((isComputableMap_snd _ _).comp_total ((isComputableMap_fst _ _).comp_total
          (isComputableMap_fst ρIn ρUV))).prodMk_total
        ((isComputableMap_closedSet_inter M.stdBallNum).comp_total
          (hYcl.prodMk_total ((isComputableMap_openCompl_closed M).comp_total
            ((isComputableMap_fst _ _).comp_total (isComputableMap_snd ρIn ρUV))))))
  obtain ⟨Fg, hFg_comp, hFg_real⟩ := isComputableMap_iff.mp (hC.prodMk_total hD)
  obtain ⟨Ft4, hFt4_comp, hFt4_real⟩ :=
    isComputableProblem_iff.mp (isComputableProblem_t4Problem M)
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), fun pr ↦ (Fg pr).bind Ft4, IsType2Computable.id,
      hFt4_comp.comp hFg_comp, fun p ⟨⟨A, B⟩, Y⟩ hp ⟨⟨U₀, V₀⟩, hUV₀⟩ ↦ ?_⟩
  simp only [zdNormalityOp_ρX, zdNormalityOp_ρY, zdRelNormalityOp_ρX, zdRelNormalityOp_ρY] at *
  rw [mem_zdNormalityOp_iff] at hUV₀
  refine ⟨p, Part.mem_some p, ((A, B), Y), hp,
    ⟨(U₀, V₀), mem_zdRelNormalityOp_iff.mpr
      ⟨hUV₀.1.mono Set.inter_subset_left Set.inter_subset_left,
       Set.inter_subset_left.trans hUV₀.2.1, Set.inter_subset_left.trans hUV₀.2.2.1,
       hUV₀.2.2.2.2.mono Set.inter_subset_left Set.inter_subset_left, hUV₀.2.2.2.1⟩⟩,
    fun r ⟨U, V⟩ hr hUV ↦ ?_⟩
  rw [mem_zdRelNormalityOp_iff] at hUV
  have hpr : (((A, B), Y), (U, V)) ∈ (ρIn.prod ρUV) (pairStream p r) :=
    Representation.mem_prod_iff.mpr ⟨by simpa [ρIn, fstStream_eq_evenSubseq] using hp,
      by simpa [ρUV, sndStream_eq_oddSubseq] using hr⟩
  obtain ⟨w, hwp, hw⟩ := isRealizer_lift_iff.mp hFg_real hpr
  have hdisjCD : Disjoint (g (((A, B), Y), (U, V))).1.1 (g (((A, B), Y), (U, V))).2.1 :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx1 with hxA | ⟨hxY, hxV⟩ <;> rcases hx2 with hxB | ⟨hxY', hxU⟩
      · exact Set.disjoint_left.mp hUV₀.1 hxA hxB
      · exact hxU (hUV.2.1 ⟨hxA, hxY'⟩)
      · exact hxV (hUV.2.2.1 ⟨hxB, hxY⟩)
      · exact (hUV.2.2.2.2 hxY).elim hxU hxV
  have hwt4 : g (((A, B), Y), (U, V)) ∈ (t4Problem M).ρX w := by rw [t4Problem_def]; exact hw
  obtain ⟨q, hqt4, ⟨U', V'⟩, hUV'_mem, hUV'_spec⟩ :=
    hFt4_real hwt4 ((t4Problem_dom M).mpr hdisjCD)
  rw [t4Problem_def] at hUV'_mem hUV'_spec
  obtain ⟨hsubC, hsubD, hdisj'⟩ := hUV'_spec
  refine ⟨q, Part.mem_bind_iff.mpr ⟨w, hwp, hqt4⟩, (U', V'), hUV'_mem,
    mem_zdNormalityOp_iff.mpr ⟨hUV₀.1, Set.subset_union_left.trans hsubC,
      Set.subset_union_left.trans hsubD, fun y hy ↦ ?_, hdisj'⟩⟩
  rcases hUV.2.2.2.2 hy with hyU | hyV
  · exact Or.inl (hsubC (Or.inr ⟨hy, fun hyV ↦
      Set.disjoint_left.mp hUV.2.2.2.1 ⟨hyU, hy⟩ ⟨hyV, hy⟩⟩))
  · exact Or.inr (hsubD (Or.inr ⟨hy, fun hyU ↦
      Set.disjoint_left.mp hUV.2.2.2.1 ⟨hyU, hy⟩ ⟨hyV, hy⟩⟩))

/-- Strong Weihrauch reduction `zdRelNormalityOp ≤_{sW} zdNormalityOp` (`N_0 ≤_{sW} N`) for
classes of closed subsets uniformly reducible to `closedSetSubtypeRep`. -/
theorem zdRelNormality_strongWeihrauchLe_zdNormality {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed)) :
    StrongWeihrauchReducible (zdRelNormalityOp M δY) (zdNormalityOp M δY) := by
  let ρIn := ((closedSetRep M.stdBallNum).prod (closedSetRep M.stdBallNum)).prod δY
  let f : (ClosedSets X × ClosedSets X) × {Y : Set X // Y ∈ Yset} →
      (ClosedSets X × ClosedSets X) × {Y : Set X // Y ∈ Yset} := fun ⟨⟨A, B⟩, Y⟩ ↦
    ((⟨A.1 ∩ Y.1, A.2.inter (hclosed Y.1 Y.2)⟩,
      ⟨B.1 ∩ Y.1, B.2.inter (hclosed Y.1 Y.2)⟩), Y)
  have hcYcl : IsComputableMap ρIn (closedSetRep M.stdBallNum)
      (PFun.lift fun x ↦ (⟨x.2.1, hclosed x.2.1 x.2.2⟩ : ClosedSets X)) :=
    ((repLe_closedSetSubtypeRep_iff hclosed).mp hrep).comp_total (isComputableMap_snd _ _)
  have hf : IsComputableMap ρIn ρIn (PFun.lift f) :=
    (((isComputableMap_closedSet_inter M.stdBallNum).comp_total
        (((isComputableMap_fst _ _).comp_total (isComputableMap_fst _ _)).prodMk_total
          hcYcl)).prodMk_total
      ((isComputableMap_closedSet_inter M.stdBallNum).comp_total
        (((isComputableMap_snd _ _).comp_total (isComputableMap_fst _ _)).prodMk_total
          hcYcl))).prodMk_total (isComputableMap_snd _ _)
  obtain ⟨H, hH_comp, hH_real⟩ := isComputableMap_iff.mp hf
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, PFun.id (ℕ → ℕ), hH_comp, IsType2Computable.id, fun p ⟨⟨A, B⟩, Y⟩ hp ⟨⟨U₀, V₀⟩, hUV₀⟩ ↦ ?_⟩
  simp only [zdNormalityOp_ρX, zdNormalityOp_ρY, zdRelNormalityOp_ρX, zdRelNormalityOp_ρY] at *
  rw [mem_zdRelNormalityOp_iff] at hUV₀
  have hdisjY : Disjoint (Y.1 \ V₀.1) (Y.1 \ U₀.1) := Set.disjoint_left.mpr fun y hy0 hy1 ↦
    (hUV₀.2.2.2.2 hy0.1).elim hy1.2 hy0.2
  obtain ⟨U₁, V₁, hU₁o, hV₁o, hsub0, hsub1, hUV₁⟩ := normal_separation
    ((hclosed Y.1 Y.2).sdiff V₀.2) ((hclosed Y.1 Y.2).sdiff U₀.2) hdisjY
  obtain ⟨hp', hHp', hhp'⟩ := isRealizer_lift_iff.mp hH_real (show ((A, B), Y) ∈ ρIn p from hp)
  refine ⟨hp', hHp', f ((A, B), Y), hhp', ⟨(⟨U₁, hU₁o⟩, ⟨V₁, hV₁o⟩),
    mem_zdNormalityOp_iff.mpr ⟨hUV₀.1, fun x ⟨hxA, hxY⟩ ↦ hsub0 ⟨hxY, fun hxV ↦
        Set.disjoint_left.mp hUV₀.2.2.2.1 ⟨hUV₀.2.1 ⟨hxA, hxY⟩, hxY⟩ ⟨hxV, hxY⟩⟩,
      fun x ⟨hxB, hxY⟩ ↦ hsub1 ⟨hxY, fun hxU ↦
        Set.disjoint_left.mp hUV₀.2.2.2.1 ⟨hxU, hxY⟩ ⟨hUV₀.2.2.1 ⟨hxB, hxY⟩, hxY⟩⟩,
      fun y hy ↦ (hUV₀.2.2.2.2 hy).elim
        (fun hyU ↦ Or.inl (hsub0 ⟨hy, fun hyV ↦
          Set.disjoint_left.mp hUV₀.2.2.2.1 ⟨hyU, hy⟩ ⟨hyV, hy⟩⟩))
        (fun hyV ↦ Or.inr (hsub1 ⟨hy, fun hyU ↦
          Set.disjoint_left.mp hUV₀.2.2.2.1 ⟨hyU, hy⟩ ⟨hyV, hy⟩⟩)), hUV₁⟩⟩,
    fun r ⟨U, V⟩ hr hUV ↦ ?_⟩
  rw [mem_zdNormalityOp_iff] at hUV
  exact ⟨r, Part.mem_some r, (U, V), hr, mem_zdRelNormalityOp_iff.mpr
    ⟨hUV₀.1, hUV.2.1, hUV.2.2.1, hUV.2.2.2.2.mono Set.inter_subset_left Set.inter_subset_left,
     hUV.2.2.2.1⟩⟩

/-- Weihrauch equivalence `zdNormalityOp ≡_W zdRelNormalityOp` (`N ≡_W N_0`). -/
theorem zdNormality_weihrauchEquiv_zdRelNormality {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed)) :
    WeihrauchEquiv (zdNormalityOp M δY) (zdRelNormalityOp M δY) :=
  ⟨zdNormality_weihrauchLe_zdRelNormality M δY hclosed hrep,
   (zdRelNormality_strongWeihrauchLe_zdNormality M δY hclosed hrep).weihrauchReducible⟩

/-- Strong Weihrauch reduction `zdRelNormalityOp ≤_{sW} zdShrinkOp` (`N_0 ≤_{sW} S`) under
`∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem zdRelNormality_strongWeihrauchLe_zdShrink {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y) :
    StrongWeihrauchReducible (zdRelNormalityOp M δY) (zdShrinkOp M δY) := by
  let step : List ℕ → ℕ → ℕ → ℕ := fun u j m ↦
    if j = 0 then u.getD (4 * m + 2) 0 else if j = 1 then u.getD (4 * m) 0 else 0
  let F : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun p j m ↦
    if j = 0 then p (4 * m + 2) else if j = 1 then p (4 * m) else 0
  let req₀ : ℕ → ℕ := fun k ↦ 4 * k.unpair.2 + 3
  have hstep : Computable fun p : (List ℕ × ℕ) × ℕ ↦ step p.1.1 p.1.2 p.2 := by
    have hj := Computable.snd.comp (Computable.fst : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1)
    have hu := Computable.fst.comp (Computable.fst : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1)
    have hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := Computable.snd
    exact (Computable.cond (comp_eq hj (Computable.const 0))
        (comp_getD 0 hu (comp_add (comp_mul (Computable.const 4) hm) (Computable.const 2)))
        (Computable.cond (comp_eq hj (Computable.const 1))
          (comp_getD 0 hu (comp_mul (Computable.const 4) hm)) (Computable.const 0))).of_eq
      fun p ↦ by
        dsimp only [step]; by_cases h0 : p.1.2 = 0 <;> by_cases h1 : p.1.2 = 1 <;> simp [h0, h1]
  have hF_comp := isType2Computable_pairSeq_of_prefixRead (F := F)
    (comp_add (comp_mul (Computable.const 4) computable_unpair2) (Computable.const 3))
    hstep fun p j m ↦ by
      dsimp only [F, step, req₀]; rw [Nat.unpair_pair]
      rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some (interleaveSeq (pairSeq (F p)) (sndStream p))
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun r ↦
    (Part.some (untupleStream r 0)).bind fun q₁ ↦
      (Part.some (untupleStream r 1)).map fun q₂ ↦ pairStream q₁ q₂
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, K, isType2Computable_interleave hF_comp isType2Computable_sndStream,
      (isType2Computable_untupleStream 0).pair (isType2Computable_untupleStream 1),
      fun p ⟨⟨A, B⟩, Y⟩ hp ⟨_, hUV₀⟩ ↦ ?_⟩
  simp only [zdRelNormalityOp_ρX, zdRelNormalityOp_ρY, zdShrinkOp_ρX, zdShrinkOp_ρY] at *
  rw [mem_zdRelNormalityOp_iff] at hUV₀
  obtain ⟨hpAB, hpY⟩ := Representation.mem_prod_iff.mp hp
  obtain ⟨hpA, hpB⟩ := Representation.mem_prod_iff.mp hpAB
  rw [mem_closedSetRep_iff] at hpA hpB
  let V : ℕ → OpenSets X := fun k ↦ match k with
    | 0 => ⟨B.1ᶜ, B.2.isOpen_compl⟩ | 1 => ⟨A.1ᶜ, A.2.isOpen_compl⟩ | _ + 2 => ⟨∅, isOpen_empty⟩
  let hp' : ℕ → ℕ := interleaveSeq (pairSeq (F p)) (sndStream p)
  have hseq : V ∈ (openSetRep M.stdBallNum).seqRep (evenSubseq hp') := by
    rw [Representation.mem_seqRep_iff]; intro k
    rw [evenSubseq_interleaveSeq, ← tupleStream_eq_pairSeq, ← untupleStream_eq_unpairSeq,
      untupleStream_tupleStream]
    rcases k with _ | _ | k <;> rw [mem_openSetRep_iff]
    · have : F p 0 = sndStream (fstStream p) := by
        ext m; simp only [F, sndStream_apply, fstStream_apply]; exact congrArg p (by omega)
      simpa [V, this, fstStream_eq_evenSubseq, sndStream_eq_oddSubseq] using congrArg compl hpB
    · have : F p 1 = fstStream (fstStream p) := by
        ext m; simp only [F, fstStream_apply]; exact congrArg p (by omega)
      simpa [V, this, fstStream_eq_evenSubseq] using congrArg compl hpA
    · ext x; simp [V, F, mem_openSetOfName_iff]
  have hY' : Y ∈ δY (oddSubseq hp') := by rwa [oddSubseq_interleaveSeq, sndStream_eq_oddSubseq]
  have hcov : Y.1 ⊆ ⋃ i : ℕ, (V i).1 := fun y hy ↦ by
    by_cases hyB : y ∈ B.1
    · exact Set.mem_iUnion.mpr ⟨1, fun hyA ↦ Set.disjoint_left.mp hUV₀.1 ⟨hyA, hy⟩ ⟨hyB, hy⟩⟩
    · exact Set.mem_iUnion.mpr ⟨0, hyB⟩
  obtain ⟨W₀, hW₀⟩ := (mem_zdShrinkOp_dom_iff hdim).mpr hcov
  refine ⟨hp', Part.mem_some hp', (V, Y), Representation.mem_prod_iff.mpr ⟨hseq, hY'⟩, ⟨W₀, hW₀⟩,
    fun r W hr hW ↦ ?_⟩
  rw [mem_zdShrinkOp_iff] at hW; rw [Representation.mem_seqRep_iff] at hr
  have hKmem : (pairStream (untupleStream r 0) (untupleStream r 1)) ∈ K r :=
    Part.mem_bind_iff.mpr ⟨untupleStream r 0, Part.mem_some _,
      (Part.mem_map_iff _).mpr ⟨untupleStream r 1, Part.mem_some _, rfl⟩⟩
  have hY01 : Y.1 ⊆ (W 0).1 ∪ (W 1).1 := fun y hy ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hW.2.2.1 hy)
    rcases k with _ | _ | k
    · exact Or.inl hk
    · exact Or.inr hk
    · exact False.elim (hW.2.1 _ hk)
  refine ⟨_, hKmem, (W 0, W 1), Representation.mem_prod_iff.mpr
    ⟨by simpa [fstStream_eq_evenSubseq, untupleStream_eq_unpairSeq] using hr 0,
     by simpa [sndStream_eq_oddSubseq, untupleStream_eq_unpairSeq] using hr 1⟩,
    mem_zdRelNormalityOp_iff.mpr ⟨hUV₀.1,
      fun x ⟨hxA, hxY⟩ ↦ (hY01 hxY).elim id fun hx1 ↦ False.elim (hW.2.1 1 hx1 hxA),
      fun x ⟨hxB, hxY⟩ ↦ (hY01 hxY).elim (fun hx0 ↦ False.elim (hW.2.1 0 hx0 hxB)) id,
      (hW.2.2.2 (by decide : (0 : ℕ) ≠ 1)).mono Set.inter_subset_left Set.inter_subset_left, hY01⟩⟩

/-- Strong Weihrauch reduction `zdShrinkOp ≤_{sW} zdCoverShrinkOp` (`S ≤_{sW} \tilde{S}`). -/
theorem zdShrink_strongWeihrauchLe_zdCoverShrink {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset}) :
    StrongWeihrauchReducible (zdShrinkOp M δY) (zdCoverShrinkOp M δY) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun p ⟨V, Y⟩ hp ⟨W₀, hW₀⟩ ↦ ?_⟩
  simp only [zdShrinkOp_ρX, zdShrinkOp_ρY, zdCoverShrinkOp_ρX, zdCoverShrinkOp_ρY] at *
  rw [mem_zdShrinkOp_iff] at hW₀
  have hcov_eq : (⋃ i : ℕ, (W₀ i).1) ∩ Y.1 = (⋃ i : ℕ, (V i).1) ∩ Y.1 := by
    rw [Set.inter_eq_right.mpr hW₀.2.2.1, Set.inter_eq_right.mpr hW₀.1]
  refine ⟨p, Part.mem_some p, (V, Y), hp,
    ⟨W₀, mem_zdCoverShrinkOp_iff.mpr ⟨hW₀.2.1, hcov_eq, hW₀.2.2.2⟩⟩, fun r W hr hW ↦ ?_⟩
  rw [mem_zdCoverShrinkOp_iff] at hW
  have hWY : Y.1 ⊆ ⋃ i : ℕ, (W i).1 := fun y hy ↦ by
    have hyV : y ∈ (⋃ i, (V i).1) ∩ Y.1 := ⟨hW₀.1 hy, hy⟩
    rw [← hW.2.1] at hyV; exact hyV.1
  exact ⟨r, Part.mem_some r, W, hr, mem_zdShrinkOp_iff.mpr ⟨hW₀.1, hW.1, hWY, hW.2.2⟩⟩

/-- Strong Weihrauch reduction `zdMinSepOp ≤_{sW} zdNormalityOp` (`M ≤_{sW} N`) under
`∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem zdMinSep_strongWeihrauchLe_zdNormality {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y) :
    StrongWeihrauchReducible (zdMinSepOp M δY) (zdNormalityOp M δY) := by
  obtain ⟨step, hstep_comp, hstep_iff⟩ :=
    exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
  obtain ⟨Fball, hFball_comp, hFball_real⟩ :=
    isComputableMap_iff.mp (isComputableMap_stdClosedBall_closedSet M)
  have hball_dom : ∀ c : ℕ, (Fball (fun _ ↦ c)).Dom := fun c ↦ by
    obtain ⟨q, hq, _⟩ := isRealizer_lift_iff.mp hFball_real
      (Representation.mem_natRep_iff.mpr rfl : c ∈ Representation.natRep (fun _ ↦ c))
    exact Part.dom_iff_mem.mpr ⟨q, hq⟩
  obtain ⟨ψ, hψ_comp, hψ_mem⟩ := hFball_comp.exists_computable₂_mem_const hball_dom
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep (zdOutStep step ψ))
  have hcons := isPrefixConsistent_zdOutStep step ψ
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, PFun.id (ℕ → ℕ),
      isType2Computable_wordMachineOfStep (computable_zdOutStep hstep_comp hψ_comp) hcons,
      IsType2Computable.id, fun w ⟨⟨x, U⟩, Y⟩ hw ⟨_, hmin0⟩ ↦ ?_⟩
  simp only [zdMinSepOp_ρX, zdMinSepOp_ρY, zdNormalityOp_ρX, zdNormalityOp_ρY] at *
  rw [mem_zdMinSepOp_iff] at hmin0
  obtain ⟨hpxU, hwY⟩ := Representation.mem_prod_iff.mp hw
  obtain ⟨hpx0, hwU0⟩ := Representation.mem_prod_iff.mp hpxU
  let p := fstStream (fstStream w); let r := sndStream (fstStream w)
  have hpx : x ∈ M.cauchyRep p := by simpa [p, fstStream_eq_evenSubseq] using hpx0
  have hwU : U.1 = openSetOfName M.stdBallNum r := by
    simpa [r, fstStream_eq_evenSubseq, sndStream_eq_oddSubseq] using mem_openSetRep_iff.mp hwU0
  have hp_idx : ∀ i, w (4 * i) = p i := fun i ↦ by
    dsimp [p]; rw [fstStream_apply, fstStream_apply]; exact congrArg w (by omega)
  have hr_idx : ∀ j, w (4 * j + 2) = r j := fun j ↦ by
    dsimp [r]; rw [sndStream_apply, fstStream_apply]; exact congrArg w (by omega)
  let testInf : ℕ → Bool := fun m ↦
    let rj := r m.unpair.1; let k := m.unpair.2.unpair.1
    decide (1 ≤ rj) && step (Nat.pair (p (k + 1)) (Nat.pair 0 (2 ^ k - 1))) (rj - 1)
      m.unpair.2.unpair.2
  have htest_prefix : ∀ N m, zdReqM m ≤ N → zdTestStream step (prefixWord w N) m = testInf m := by
    intro N m hN
    have hj : 4 * m.unpair.1 + 2 < N := by dsimp [zdReqM] at hN; omega
    have hk : 4 * (m.unpair.2.unpair.1 + 1) < N := by dsimp [zdReqM] at hN; omega
    dsimp only [zdTestStream, zdBallCode, testInf]
    rw [getD_prefixWord w hj 0, getD_prefixWord w hk 0, hp_idx, hr_idx]
  have hex_witness : ∃ m : ℕ, testInf m = true := by
    obtain ⟨j, hj, hxj⟩ := mem_openSetOfName_iff.mp (hwU ▸ hmin0.1)
    rw [M.stdBallNum_apply, Metric.mem_ball] at hxj
    set δ := (posRatNum (r j - 1).unpair.2 : ℝ) - dist x (M.denseSeq (r j - 1).unpair.1)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 3 by linarith)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have h2k : (2 : ℝ) ^ (-(k : ℤ)) < (2 / 3 : ℝ) * δ := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; linarith
    have h2k1 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < δ / 3 := by
      rw [show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; linarith
    set c := Nat.pair (p (k + 1)) (Nat.pair 0 (2 ^ k - 1))
    have hc_rad : (posRatNum c.unpair.2 : ℝ) = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show c.unpair.2 = Nat.pair 0 (2 ^ k - 1) by simp [c], posRatNum_def, Nat.unpair_pair,
        Nat.sub_add_cancel Nat.one_le_two_pow]; push_cast; rw [one_div, zpow_neg, zpow_natCast]
    have hdist_x := M.dist_denseSeq_le_of_mem_cauchyRep hpx (k + 1)
    have hformal : M.stdBallFormalIncl c (r j - 1) := by
      rw [M.stdBallFormalIncl_def, show c.unpair.1 = p (k + 1) by simp [c], hc_rad]
      have := dist_triangle (M.denseSeq (p (k + 1))) x (M.denseSeq (r j - 1).unpair.1)
      linarith
    obtain ⟨s, hs⟩ := (hstep_iff c (r j - 1)).mp hformal
    refine ⟨Nat.pair j (Nat.pair k s), ?_⟩
    dsimp only [testInf]; simp only [Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hj, hs⟩
  classical
  let m₀ := Nat.find hex_witness
  have hm₀_spec : testInf m₀ = true := Nat.find_spec hex_witness
  have hm₀_min : ∀ m' < m₀, testInf m' = false := fun m' hm' ↦
    Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex_witness hm' h
  let N₀ := max (m₀ + 1) (zdReqPrefix m₀)
  have hfind_N₀ : zdFindWitness step (prefixWord w N₀) = some m₀ := by
    have hlen0 : m₀ < (prefixWord w N₀).length := by
      rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    refine (firstHit_spec (zdCandPred step) (prefixWord w N₀, 0) (prefixWord w N₀).length).2 m₀
      |>.mpr ⟨hlen0, ?_, fun m' hm' ↦ ?_⟩
    · simp only [zdCandPred, length_prefixWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_max_right _ _, (htest_prefix N₀ m₀
        ((le_maxRange zdReqM (Nat.lt_succ_self m₀)).trans (le_max_right _ _))).trans hm₀_spec⟩
    · have hm'_le : zdReqPrefix m' ≤ N₀ :=
        (maxRange_mono (Nat.succ_le_succ hm'.le)).trans (le_max_right _ _)
      simp only [zdCandPred, Bool.and_eq_false_iff]
      exact Or.inr ((htest_prefix N₀ m'
        ((le_maxRange zdReqM (Nat.lt_succ_self m')).trans hm'_le)).trans (hm₀_min m' hm'))
  let c₀ := Nat.pair (p (m₀.unpair.2.unpair.1 + 1)) (Nat.pair 0 (2 ^ m₀.unpair.2.unpair.1 - 1))
  let outStream : ℕ → ℕ := pairStream (pairStream (ψ c₀) (fun _ ↦ r m₀.unpair.1)) (sndStream w)
  have hout_mem : outStream ∈ H w := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ?_
    let N := max (idx + 1) N₀
    have hfind_N : zdFindWitness step (prefixWord w N) = some m₀ :=
      zdFindWitness_mono step (prefixWord_isPrefix_iff.mpr (le_max_right _ _)) hfind_N₀
    refine ⟨N, ?_⟩; dsimp only [zdOutStep]
    cases hodd : idx.bodd <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hfind_N]
      have hreq := (le_maxRange zdReqM (Nat.lt_succ_self m₀)).trans
        (le_max_right (m₀ + 1) (zdReqPrefix m₀))
      have hjN : 4 * m₀.unpair.1 + 2 < N := by dsimp [zdReqM] at hreq; omega
      have hkN : 4 * (m₀.unpair.2.unpair.1 + 1) < N := by dsimp [zdReqM] at hreq; omega
      dsimp only [zdBallCode]
      rw [getD_prefixWord w hjN 0, getD_prefixWord w hkN 0, hp_idx, hr_idx]
      simp only [outStream, pairStream_apply, hodd, Bool.cond_false]
      cases hodd2 : idx.div2.bodd <;> simp [c₀]
    · have hlt : idx < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      rw [ite_eq_left_iff.mpr
          fun h ↦ absurd (decide_eq_true (by simpa [length_prefixWord] using hlt)) h,
        getD_prefixWord w hlt 0]
      have hidx : idx = 2 * idx.div2 + 1 := by
        have := Nat.bodd_add_div2 idx; rw [hodd, Bool.toNat_true] at this; omega
      conv_rhs => dsimp only [outStream]; rw [hidx, pairStream_two_mul_add_one, sndStream_apply]
      conv_lhs => rw [hidx]
  dsimp only [testInf] at hm₀_spec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm₀_spec
  have hformal₀ : M.stdBallFormalIncl c₀ (r m₀.unpair.1 - 1) :=
    (hstep_iff c₀ (r m₀.unpair.1 - 1)).mpr ⟨_, hm₀_spec.2⟩
  let A : ClosedSets X := ⟨M.stdClosedBallNum c₀, by
    rw [M.stdClosedBallNum_def]; exact Metric.isClosed_closedBall⟩
  let B : ClosedSets X := ⟨(M.stdBallNum (r m₀.unpair.1 - 1))ᶜ,
    (M.stdBallNum.isOpen_apply _).isClosed_compl⟩
  have hxA : x ∈ A.1 := by
    rw [show A.1 = M.stdClosedBallNum c₀ from rfl, M.stdClosedBallNum_def, Metric.mem_closedBall]
    have hc_rad : (posRatNum c₀.unpair.2 : ℝ) = (2 : ℝ) ^ (-(m₀.unpair.2.unpair.1 : ℤ)) := by
      rw [show c₀.unpair.2 = Nat.pair 0 (2 ^ m₀.unpair.2.unpair.1 - 1) by simp [c₀], posRatNum_def,
        Nat.unpair_pair, Nat.sub_add_cancel Nat.one_le_two_pow]
      push_cast; rw [one_div, zpow_neg, zpow_natCast]
    rw [show c₀.unpair.1 = p (m₀.unpair.2.unpair.1 + 1) by simp [c₀], hc_rad]
    exact dist_comm (M.denseSeq (p (m₀.unpair.2.unpair.1 + 1))) x ▸
      (M.dist_denseSeq_le_of_mem_cauchyRep hpx (m₀.unpair.2.unpair.1 + 1)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hA_rep : A ∈ closedSetRep M.stdBallNum (ψ c₀) := by
    obtain ⟨A', hA', hA'_mem⟩ := isRealizer_lift_iff.mp hFball_real
      (Representation.mem_natRep_iff.mpr rfl : c₀ ∈ Representation.natRep (fun _ ↦ c₀))
    exact Part.mem_unique hA' (hψ_mem c₀) ▸ hA'_mem
  have hB_rep : B ∈ closedSetRep M.stdBallNum (fun _ ↦ r m₀.unpair.1) := by
    rw [mem_closedSetRep_iff]; ext z; simp only [B, Set.mem_compl_iff, mem_openSetOfName_iff]
    exact not_congr ⟨fun hz ↦ ⟨0, hm₀_spec.1, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  obtain ⟨VW₀, hVW₀⟩ := (mem_zdNormalityOp_dom_iff (A := A) (B := B) (Y := Y) hdim).mpr
    (Disjoint.mono_left (M.stdClosedBall_subset_of_formalIncl hformal₀) disjoint_compl_right)
  refine ⟨outStream, hout_mem, ((A, B), Y), Representation.mem_prod_iff.mpr
    ⟨Representation.mem_prod_iff.mpr
      ⟨by simpa [outStream, ← fstStream_eq_evenSubseq, fstStream_pairStream] using hA_rep,
       by simpa [outStream, ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
         fstStream_pairStream, sndStream_pairStream] using hB_rep⟩,
     by simpa [outStream, ← sndStream_eq_oddSubseq, sndStream_pairStream] using hwY⟩,
    ⟨VW₀, hVW₀⟩, fun q ⟨V, W⟩ hq hVW ↦ ?_⟩
  rw [mem_zdNormalityOp_iff] at hVW
  have hVU : V.1 ⊆ U.1 := fun z hzV ↦ by
    have hzB : z ∉ B.1 := fun hzB ↦ Set.disjoint_left.mp hVW.2.2.2.2 hzV (hVW.2.2.1 hzB)
    rw [show B.1 = (M.stdBallNum (r m₀.unpair.1 - 1))ᶜ from rfl, Set.mem_compl_iff, not_not] at hzB
    exact hwU ▸ mem_openSetOfName_iff.mpr ⟨m₀.unpair.1, hm₀_spec.1, hzB⟩
  exact ⟨q, Part.mem_some q, (V, W), hq, mem_zdMinSepOp_iff.mpr
    ⟨hmin0.1, hVW.2.1 hxA, hVU, hVW.2.2.2.1, hVW.2.2.2.2⟩⟩

end Reductions

/-! ### From `M` to `B` and from `B` to `\tilde{S}`, and full TFAE -/

section CycleImplications

/-- Computability of `zdMinSepOp` implies computability of `zdClopenBasisOp` under
`∀ Y ∈ Yset, ZeroDimensionalSpace Y`. -/
theorem isComputableProblem_zdClopenBasis_of_zdMinSep {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hM : IsComputableProblem (zdMinSepOp M δY)) :
    IsComputableProblem (zdClopenBasisOp M δY) := by
  obtain ⟨G, hG_comp, hG_real⟩ := isComputableProblem_iff.mp hM
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hG_comp
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := exists_dist_rat_approx M
  have hμ_ub : ∀ a b s (q : ℚ), (μ (Nat.pair a b) s + (2 : ℚ)⁻¹ ^ s : ℚ) < q →
      dist (M.denseSeq a) (M.denseSeq b) < (q : ℝ) := fun a b s q hq ↦ by
    have hq' : (μ (Nat.pair a b) s : ℝ) + (2 : ℝ) ^ (-(s : ℤ)) < q := by
      have : ((μ (Nat.pair a b) s + (2 : ℚ)⁻¹ ^ s : ℚ) : ℝ) < q := by exact_mod_cast hq
      push_cast at this; simpa [inv_pow, zpow_neg, zpow_natCast] using this
    linarith [(abs_sub_le_iff.mp (hμ_approx a b s)).1]
  have hμ_lb : ∀ a b (s : ℕ) (q : ℚ), dist (M.denseSeq a) (M.denseSeq b) +
      2 * (2 : ℝ) ^ (-(s : ℤ)) < q → (μ (Nat.pair a b) s + (2 : ℚ)⁻¹ ^ s : ℚ) < q :=
    fun a b s q hlt ↦ by
      have hμu := (abs_sub_le_iff.mp (hμ_approx a b s)).2
      have hq' : ((μ (Nat.pair a b) s + (2 : ℚ)⁻¹ ^ s : ℚ) : ℝ) < q := by
        push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]; linarith
      exact_mod_cast hq'
  let passes := zdBasisPasses μ
  have hpasses_comp : Computable passes := computable_zdBasisPasses hμ_comp
  let eR : ℕ → ℕ := fun m ↦ if passes m then Nat.pair m m.unpair.2.unpair.1 + 1 else 0
  have heR_comp : Computable eR := computable_ite_bool hpasses_comp
    (Primrec.succ.to_comp.comp (comp_npair Computable.id computable_unpair21)) (Computable.const 0)
  let stepOut : List ℕ → ℕ → Option ℕ := fun w idx ↦
    if idx.bodd then some (eR idx.div2)
    else
      let m := idx.div2.unpair.1; let k := idx.div2.unpair.2
      if passes m then (φ (zdInWord m w))[k]? else some (if k.bodd then k.div2 + 1 else 0)
  have hstepOut_comp : Computable₂ stepOut := by
    have hd := Primrec.nat_div2.to_comp.comp (Computable.snd : Computable fun p : List ℕ × ℕ ↦ p.2)
    have hm := computable_unpair1.comp hd; have hk := computable_unpair2.comp hd
    have hfail := Computable.option_some.comp (Computable.cond (Primrec.nat_bodd.to_comp.comp hk)
      (Primrec.succ.to_comp.comp (Primrec.nat_div2.to_comp.comp hk)) (Computable.const 0))
    have heven := Computable.cond (hpasses_comp.comp hm)
      (Primrec.list_getElem?.to_comp.comp
        (hφ_comp.comp (computable_zdInWord.comp hm Computable.fst)) hk)
      hfail
    exact Computable₂.mk <| (Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
      (Computable.option_some.comp (heR_comp.comp hd)) heven).of_eq fun p ↦ by
        dsimp only [stepOut]
        cases p.2.bodd <;> cases passes p.2.div2.unpair.1 <;> cases p.2.div2.unpair.2.bodd <;> simp
  have hcons : IsPrefixConsistent stepOut := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [stepOut] at hb ⊢
    cases hodd : idx.bodd <;> simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    · cases hp : passes idx.div2.unpair.1 <;>
        simp only [hp, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      · exact hb
      · exact hφ_mono.getElem?_eq_some (zdInWord_prefix huv) hb
    · exact hb
  let F : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep stepOut)
  refine isComputableProblem_iff.mpr
    ⟨F, isType2Computable_wordMachineOfStep hstepOut_comp hcons, fun p Y hYp _ ↦ ?_⟩
  simp only [zdClopenBasisOp_ρX, zdClopenBasisOp_ρY] at *
  have hpass_dom : ∀ m : ℕ, passes m = true →
      ∃ q ∈ evalWordMachine φ (pairStream (pairStream (zdExtU (decList m.unpair.1))
          (fun _ ↦ m.unpair.2.unpair.1 + 1)) p),
        ∃ VW : OpenSets X × OpenSets X,
          VW ∈ ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)) q ∧
          VW ∈ (zdMinSepOp M δY).toMultifunction
            ((M.denseSeq ((decList m.unpair.1).getD ((decList m.unpair.1).length - 1) 0),
              ⟨M.stdBallNum m.unpair.2.unpair.1, M.stdBallNum.isOpen_apply _⟩), Y) := by
    intro m hm
    let u := decList m.unpair.1; let c := m.unpair.2.unpair.1; let s := m.unpair.2.unpair.2
    simp only [passes, zdBasisPasses, Bool.and_eq_true, allLt_eq_true_iff, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at hm
    obtain ⟨⟨hlen, hrc⟩, hend⟩ := hm
    have hext_eq : ∀ n, zdExtU u n = u.getD (min n (u.length - 1)) 0 := fun n ↦ by
      dsimp only [zdExtU]; split_ifs with hn
      · rw [min_eq_left (by omega)]
      · rw [min_eq_right (by omega)]
    have hext_rc : M.IsRapidCauchy (zdExtU u) := by
      rw [M.isRapidCauchy_def]; intro i j; rw [hext_eq i, hext_eq j]
      wlog hij : i ≤ j generalizing i j
      · rw [dist_comm, min_comm (i : ℤ) (j : ℤ)]; exact this j i (le_of_not_ge hij)
      rw [show min (i : ℤ) (j : ℤ) = (i : ℤ) by exact_mod_cast min_eq_left hij]
      rcases lt_or_ge (min i (u.length - 1)) (min j (u.length - 1)) with hlt | hge
      · have h1 : min i (u.length - 1) < (decList m.unpair.1).length := by dsimp [u]; omega
        have h2 : min j (u.length - 1) < (decList m.unpair.1).length := by dsimp [u]; omega
        have hq := (hrc _ h1 _ h2).resolve_left (not_le.mpr hlt)
        have hdt := hμ_ub _ _ s _ hq
        rw [show min i (u.length - 1) = i by omega] at hdt ⊢
        simpa [inv_pow, zpow_neg, zpow_natCast] using hdt
      · rw [le_antisymm (min_le_min_right _ hij) hge, dist_self]; exact zpow_pos (by norm_num) _
    have hx_rep : M.denseSeq (u.getD (u.length - 1) 0) ∈ M.cauchyRep (zdExtU u) :=
      M.mem_cauchyRep_iff.mpr ⟨hext_rc, tendsto_atTop_of_eventually_const (i₀ := u.length)
        fun i hi ↦ by rw [hext_eq i, min_eq_right (by omega)]⟩
    have hx_ball : M.denseSeq (u.getD (u.length - 1) 0) ∈ M.stdBallNum c := by
      rw [M.stdBallNum_apply, Metric.mem_ball]; exact hμ_ub _ _ s _ hend
    have hdom := (mem_zdMinSepOp_dom_iff (M := M) (δY := δY)
      (U := ⟨M.stdBallNum c, M.stdBallNum.isOpen_apply _⟩) (Y := Y) hdim).mpr hx_ball
    have hin_rep : ((M.denseSeq (u.getD (u.length - 1) 0),
          ⟨M.stdBallNum c, M.stdBallNum.isOpen_apply _⟩), Y) ∈ (zdMinSepOp M δY).ρX
          (pairStream (pairStream (zdExtU u) (fun _ ↦ c + 1)) p) := by
      rw [zdMinSepOp_ρX, Representation.mem_prod_iff]
      exact ⟨Representation.mem_prod_iff.mpr
          ⟨by simpa [← fstStream_eq_evenSubseq, fstStream_pairStream] using hx_rep,
           by simpa [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
             fstStream_pairStream, sndStream_pairStream] using mem_openSetRep_const_succ M c⟩,
        by simpa [← sndStream_eq_oddSubseq, sndStream_pairStream] using hYp⟩
    simpa [zdMinSepOp_ρY] using hG_real hin_rep hdom
  choose qPass hqPass_mem VWPass hVWPass_rep hVWPass_spec using hpass_dom
  let qSeq : ℕ → ℕ → ℕ := fun m ↦
    if hm : passes m = true then qPass m hm else pairStream (fun _ ↦ 0) (fun n ↦ n + 1)
  let outStream : ℕ → ℕ := pairStream (tupleStream qSeq) eR
  have hout_mem : outStream ∈ F p := by
    refine hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ?_
    cases hodd : idx.bodd
    · let m := idx.div2.unpair.1; let k := idx.div2.unpair.2
      by_cases hm : passes m = true
      · obtain ⟨N, hN⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp (hqPass_mem m hm)) k
        refine ⟨N, ?_⟩; dsimp only [stepOut]
        rw [hodd, ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h),
          ite_eq_left_iff.mpr fun h ↦ absurd hm h, zdInWord_prefixWord, hN]
        simp only [outStream, pairStream_apply, hodd, Bool.cond_false, tupleStream_apply, qSeq]
        rw [dite_eq_left hm]
      · refine ⟨0, ?_⟩; dsimp only [stepOut]
        rw [hodd, ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h),
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        simp only [outStream, pairStream_apply, hodd, Bool.cond_false, tupleStream_apply, qSeq]
        rw [dite_eq_right hm]
        cases hk : idx.div2.unpair.2.bodd <;> simp [pairStream_apply, hk]
    · refine ⟨0, ?_⟩; dsimp only [stepOut]; rw [hodd, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [outStream, pairStream_apply, hodd, Bool.cond_true]
  let UV : ℕ → OpenSets X × OpenSets X := fun m ↦
    if hm : passes m = true then VWPass m hm else (⟨∅, isOpen_empty⟩, ⟨Set.univ, isOpen_univ⟩)
  let R : Set (ℕ × ℕ) := {(m, c) : ℕ × ℕ | passes m = true ∧ m.unpair.2.unpair.1 = c}
  have hUV_rep : UV ∈ ((openSetRep M.stdBallNum).prod (openSetRep M.stdBallNum)).seqRep
      (tupleStream qSeq) := by
    rw [Representation.mem_seqRep_iff]; intro m
    rw [← untupleStream_eq_unpairSeq, untupleStream_tupleStream]
    by_cases hm : passes m = true
    · simp only [UV, qSeq, dite_eq_left hm]; exact hVWPass_rep m hm
    · simp only [UV, qSeq, dite_eq_right hm]
      refine Representation.mem_prod_iff.mpr ⟨mem_openSetRep_iff.mpr ?_, mem_openSetRep_iff.mpr ?_⟩
      · ext x; simp [← fstStream_eq_evenSubseq, mem_openSetOfName_iff]
      · simp [← sndStream_eq_oddSubseq, openSetOfName_succ M]
  have hR_rep : R ∈ cePairSetRep eR := by
    rw [mem_cePairSetRep_iff]; intro m c; simp only [R, Set.mem_ofPred_eq, eR]
    refine ⟨fun ⟨hm, rfl⟩ ↦ ⟨m, by simp [hm]⟩, fun ⟨l, hl⟩ ↦ ?_⟩
    split_ifs at hl with hpl
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj hl); exact ⟨hpl, rfl⟩
  refine ⟨outStream, hout_mem, (UV, R), Representation.mem_prod_iff.mpr
    ⟨by simpa [outStream, ← fstStream_eq_evenSubseq, fstStream_pairStream] using hUV_rep,
     by simpa [outStream, ← sndStream_eq_oddSubseq, sndStream_pairStream] using hR_rep⟩,
    mem_zdClopenBasisOp_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro m; by_cases hm : passes m = true
    · simp only [UV, hm, dite_true]
      have hspec := mem_zdMinSepOp_iff.mp (hVWPass_spec m hm); exact ⟨hspec.2.2.2.2, hspec.2.2.2.1⟩
    · simp only [UV, dite_eq_right hm]; exact ⟨Set.empty_disjoint _, fun _ _ ↦ Or.inr trivial⟩
  · intro m c ⟨hm, hcm⟩; simp only [UV, hm, dite_true, ← hcm]
    exact (mem_zdMinSepOp_iff.mp (hVWPass_spec m hm)).2.2.1
  · intro c y hyY hyc
    obtain ⟨q, hqy⟩ := M.cauchyRep.exists_mem y
    let q' : ℕ → ℕ := fun i ↦ q (i + 1)
    have hq'_tend : Filter.Tendsto (fun i ↦ M.denseSeq (q' i)) Filter.atTop (𝓝 y) :=
      (M.mem_cauchyRep_iff.mp hqy).2.comp (Filter.tendsto_add_atTop_nat 1)
    have hq'_rep : y ∈ M.cauchyRep q' := by
      rw [M.mem_cauchyRep_iff]; refine ⟨?_, hq'_tend⟩
      rw [M.isRapidCauchy_def]; intro i j
      have hrc := (M.mem_cauchyRep_iff.mp hqy).1; rw [M.isRapidCauchy_def] at hrc
      exact (hrc (i + 1) (j + 1)).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))
    let inSt : ℕ → ℕ := pairStream (pairStream q' (fun _ ↦ c + 1)) p
    have hinSt_rep : ((y, ⟨M.stdBallNum c, M.stdBallNum.isOpen_apply c⟩), Y) ∈
        (zdMinSepOp M δY).ρX inSt := by
      rw [zdMinSepOp_ρX, Representation.mem_prod_iff]
      exact ⟨Representation.mem_prod_iff.mpr
          ⟨by simpa [inSt, ← fstStream_eq_evenSubseq, fstStream_pairStream] using hq'_rep,
           by simpa [inSt, ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
             fstStream_pairStream, sndStream_pairStream] using mem_openSetRep_const_succ M c⟩,
        by simpa [inSt, ← sndStream_eq_oddSubseq, sndStream_pairStream] using hYp⟩
    obtain ⟨out, hout, ⟨V, W⟩, hVW_rep, hVW_spec⟩ :=
      hG_real hinSt_rep ((mem_zdMinSepOp_dom_iff hdim).mpr hyc)
    rw [mem_zdMinSepOp_iff] at hVW_spec; rw [zdMinSepOp_ρY, Representation.mem_prod_iff] at hVW_rep
    have hV_rep : V ∈ openSetRep M.stdBallNum (fstStream out) := by
      simpa [← fstStream_eq_evenSubseq] using hVW_rep.1
    obtain ⟨j, hj_ge, hyj⟩ :=
      mem_openSetOfName_iff.mp ((mem_openSetRep_iff.mp hV_rep) ▸ hVW_spec.2.1)
    obtain ⟨L, hL⟩ := hG_comp.isType2Continuous.exists_cylinder_eq_of_mem hout (2 * j + 1)
    obtain ⟨N_end, hN_end⟩ := Filter.eventually_atTop.mp
      (hq'_tend.eventually ((M.stdBallNum.isOpen_apply c).mem_nhds hyc))
    let K := max (max L 1) (N_end + 1); let u := prefixWord q' K
    have hK_pos : 1 ≤ u.length := by
      rw [length_prefixWord]; exact (le_max_right L 1).trans (le_max_left _ _)
    have hgap : 0 < min ((2 : ℝ) ^ (-(K : ℤ))) ((posRatNum c.unpair.2 : ℝ) -
        dist (M.denseSeq (u.getD (u.length - 1) 0)) (M.denseSeq c.unpair.1)) := by
      refine lt_min (zpow_pos (by norm_num) _) (sub_pos.mpr ?_)
      rw [length_prefixWord, getD_prefixWord q' (by omega) 0]
      simpa [Metric.mem_ball, dist_comm] using hN_end (K - 1) (by omega)
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < _ / 3 by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have h2s : 2 * (2 : ℝ) ^ (-(s : ℤ)) < min ((2 : ℝ) ^ (-(K : ℤ)))
        ((posRatNum c.unpair.2 : ℝ) -
          dist (M.denseSeq (u.getD (u.length - 1) 0)) (M.denseSeq c.unpair.1)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; linarith
    let m := Nat.pair (Encodable.encode u) (Nat.pair c s)
    have hm_u : decList m.unpair.1 = u := by simp [m]
    have hm_c : m.unpair.2.unpair.1 = c := by simp [m]
    have hm_s : m.unpair.2.unpair.2 = s := by simp [m]
    have hm_pass : passes m = true := by
      simp only [passes, zdBasisPasses, hm_u, hm_c, hm_s, Bool.and_eq_true, allLt_eq_true_iff,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
      refine ⟨⟨hK_pos, fun i hi j' hj' ↦ ?_⟩, ?_⟩
      · by_cases hij : i < j'
        · right; rw [length_prefixWord] at hi hj'
          rw [getD_prefixWord q' hi 0, getD_prefixWord q' hj' 0]
          have hrc := (M.mem_cauchyRep_iff.mp hqy).1; rw [M.isRapidCauchy_def] at hrc
          have hrc' := hrc (i + 1) (j' + 1)
          rw [show min ((i + 1 : ℕ) : ℤ) ((j' + 1 : ℕ) : ℤ) = (i + 1 : ℕ) from
            min_eq_left (by exact_mod_cast Nat.succ_le_succ hij.le)] at hrc'
          have hleK : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2i : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) =
              (2 : ℝ) ^ (-(i : ℤ)) := by
            rw [show (-((i + 1 : ℕ) : ℤ)) = -(i : ℤ) - 1 by omega,
              zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
          have hqrat := hμ_lb (q' i) (q' j') s ((2 : ℚ)⁻¹ ^ i) (by
            have := lt_of_lt_of_le h2s (min_le_left _ _)
            push_cast; rw [inv_pow, ← zpow_natCast, ← zpow_neg]; linarith)
          exact_mod_cast hqrat
        · exact Or.inl (not_lt.mp hij)
      · exact hμ_lb (u.getD (u.length - 1) 0) c.unpair.1 s (posRatNum c.unpair.2)
          (by have := lt_of_lt_of_le h2s (min_le_right _ _); linarith)
    have hcyl : pairStream (pairStream (zdExtU (decList m.unpair.1))
        (fun _ ↦ m.unpair.2.unpair.1 + 1)) p ∈ PiNat.cylinder inSt L := by
      refine PiNat.mem_cylinder_iff.mpr fun t ht ↦ ?_
      have hKL : L ≤ K := (le_max_left L 1).trans (le_max_left _ _)
      dsimp only [inSt]; rw [pairStream_apply]
      cases ht1 : t.bodd
      · simp only [Bool.cond_false]; rw [pairStream_apply]
        cases ht2 : t.div2.bodd
        · have htd : t.div2.div2 < K := by
            have := Nat.div2_val t ▸ Nat.div_le_self t 2
            have := Nat.div2_val t.div2 ▸ Nat.div_le_self t.div2 2; omega
          simp only [Bool.cond_false, hm_u]; dsimp only [zdExtU]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rwa [length_prefixWord]) h,
            getD_prefixWord q' htd 0, pairStream_apply, ht1, Bool.cond_false, pairStream_apply,
            ht2, Bool.cond_false]
        · simp only [ht2, Bool.cond_true, hm_c, pairStream_apply, ht1, Bool.cond_false]
      · simp [ht1, pairStream_apply]
    have heq_out := hL _ hcyl (qPass m hm_pass) (hqPass_mem m hm_pass) (2 * j) (by omega)
    have hVm_rep : (UV m).1 ∈ openSetRep M.stdBallNum (fstStream (qPass m hm_pass)) := by
      simp only [UV, hm_pass, dite_true]
      simpa [← fstStream_eq_evenSubseq] using
        (Representation.mem_prod_iff.mp (hVWPass_rep m hm_pass)).1
    refine ⟨m, ?_, hm_pass, hm_c⟩
    rw [mem_openSetRep_iff.mp hVm_rep]
    exact mem_openSetOfName_iff.mpr ⟨j, by simpa [fstStream_apply, heq_out] using hj_ge,
      by simpa [fstStream_apply, heq_out] using hyj⟩

/-- Computability of `zdClopenBasisOp` implies computability of `zdCoverShrinkOp` under
`∀ Y ∈ Yset, ZeroDimensionalSpace Y` (Remark 3). -/
theorem isComputableProblem_zdCoverShrink_of_zdClopenBasis {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hB : IsComputableProblem (zdClopenBasisOp M δY)) :
    IsComputableProblem (zdCoverShrinkOp M δY) := by
  obtain ⟨GB, hGB_comp, hGB_real⟩ := isComputableProblem_iff.mp hB
  obtain ⟨step, hstep_comp, hstep_iff⟩ :=
    exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
  let F₂ : (ℕ → ℕ) →. (ℕ → ℕ) := fun z ↦
    Part.some fun idx ↦ zdCoverStepOut step (prefixWord z (zdCoverReq idx)) idx
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun w ↦
    ((Part.some (fstStream w)).bind fun q₁ ↦
      ((Part.some (sndStream w)).bind GB).map fun q₂ ↦ pairStream q₁ q₂).bind F₂
  have hK_comp : IsType2Computable K :=
    (isType2Computable_of_prefixRead computable_zdCoverReq (computable_zdCoverStepOut hstep_comp)
      fun _ _ ↦ rfl).comp
      (isType2Computable_fstStream.pair (hGB_comp.comp isType2Computable_sndStream))
  refine isComputableProblem_iff.mpr ⟨K, hK_comp, fun w ⟨V, Y⟩ hw _ ↦ ?_⟩
  simp only [zdCoverShrinkOp_ρX, zdCoverShrinkOp_ρY] at *
  obtain ⟨hV_rep, hY_rep⟩ := Representation.mem_prod_iff.mp hw
  rw [Representation.mem_seqRep_iff] at hV_rep
  obtain ⟨qB, hqB, ⟨UV, R⟩, hUVR_rep, hUVR_spec⟩ := hGB_real
    (by simpa [zdClopenBasisOp_ρX, ← sndStream_eq_oddSubseq] using hY_rep)
    (mem_zdClopenBasisOp_dom hdim Y)
  rw [mem_zdClopenBasisOp_iff] at hUVR_spec
  rw [zdClopenBasisOp_ρY, Representation.mem_prod_iff] at hUVR_rep
  have hUV_rep := hUVR_rep.1; have hR_rep := hUVR_rep.2
  rw [Representation.mem_seqRep_iff] at hUV_rep; rw [mem_cePairSetRep_iff] at hR_rep
  let v := evenSubseq w; let uvSt := evenSubseq qB; let e := oddSubseq qB
  let z := pairStream v qB
  have hz_v : ∀ i j, z (2 * Nat.pair i j) = unpairSeq v i j := fun i j ↦ by
    dsimp only [z]; rw [pairStream_two_mul, unpairSeq_apply]
  have hz_e : ∀ l, z (4 * l + 3) = e l := fun l ↦ by
    dsimp only [z, e]
    rw [show 4 * l + 3 = 2 * (2 * l + 1) + 1 by omega, pairStream_two_mul_add_one,
      ← sndStream_eq_oddSubseq, sndStream_apply]
  have hz_u : ∀ m k, z (4 * Nat.pair m (2 * k) + 1) = fstStream (unpairSeq uvSt m) k :=
    fun m k ↦ by
      dsimp only [z, uvSt]
      rw [show 4 * Nat.pair m (2 * k) + 1 = 2 * (2 * Nat.pair m (2 * k)) + 1 by omega,
        pairStream_two_mul_add_one, ← fstStream_eq_evenSubseq, fstStream_apply, unpairSeq_apply,
        fstStream_apply]
  have hz_v' : ∀ m k, z (4 * Nat.pair m (2 * k + 1) + 1) = sndStream (unpairSeq uvSt m) k :=
    fun m k ↦ by
      dsimp only [z, uvSt]
      rw [show 4 * Nat.pair m (2 * k + 1) + 1 = 2 * (2 * Nat.pair m (2 * k + 1)) + 1 by omega,
        pairStream_two_mul_add_one, ← fstStream_eq_evenSubseq, sndStream_apply, unpairSeq_apply,
        fstStream_apply]
  let out := fun idx ↦ zdCoverStepOut step (prefixWord z (zdCoverReq idx)) idx
  have hout_mem : out ∈ K w := Part.mem_bind_iff.mpr
    ⟨z, Part.mem_bind_iff.mpr
      ⟨v, by dsimp only [v]; rw [← fstStream_eq_evenSubseq]; exact Part.mem_some _,
        (Part.mem_map_iff _).mpr ⟨qB, Part.mem_bind_iff.mpr
          ⟨sndStream w, Part.mem_some _, hqB⟩, rfl⟩⟩, Part.mem_some out⟩
  let iN : ℕ → ℕ := fun n ↦ n.unpair.1
  let jN : ℕ → ℕ := fun n ↦ n.unpair.2.unpair.1
  let mN : ℕ → ℕ := fun n ↦ n.unpair.2.unpair.2.unpair.1
  let lN : ℕ → ℕ := fun n ↦ n.unpair.2.unpair.2.unpair.2
  let valid : ℕ → Prop := fun n ↦
    1 ≤ unpairSeq v (iN n) (jN n) ∧ e (lN n) = Nat.pair (mN n) (unpairSeq v (iN n) (jN n) - 1) + 1
  let C : ℕ → Set X := fun n ↦
    if valid n then (UV (mN n)).1.1 ∩ ⋂ t : Fin n, if valid t.1 then (UV (mN t.1)).2.1 else Set.univ
    else ∅
  have hCo : ∀ n, IsOpen (C n) := fun n ↦ by
    dsimp only [C]; split_ifs
    · exact (UV (mN n)).1.2.inter (isOpen_iInter_of_finite fun t ↦
        by split_ifs; exacts [(UV (mN t.1)).2.2, isOpen_univ])
    · exact isOpen_empty
  let W : ℕ → OpenSets X := fun i ↦
    ⟨⋃ (n : ℕ) (_ : iN n = i), C n, isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ hCo _⟩
  have hvalid_iff : ∀ idx t, t ≤ Nat.pair idx.unpair.1 idx.unpair.2.unpair.1 →
      (zdCoverValid (prefixWord z (zdCoverReq idx)) t = true ↔ valid t) := fun idx t ht ↦ by
    rw [zdCoverValid, getD_prefixWord z (zdCoverReq_lt_v ht) 0,
      getD_prefixWord z (zdCoverReq_lt_e ht) 0, hz_v, hz_e]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hW_rep : W ∈ (openSetRep M.stdBallNum).seqRep out := by
    rw [Representation.mem_seqRep_iff]; intro i; rw [mem_openSetRep_iff]
    ext x; simp only [W, Set.mem_iUnion, mem_openSetOfName_iff, unpairSeq_apply]
    constructor
    · rintro ⟨n, rfl, hxn⟩
      have hvn : valid n := by by_contra hf; simp [C, hf] at hxn
      simp only [C, hvn, ite_true, Set.mem_inter_iff, Set.mem_iInter] at hxn
      have hU_mem : x ∈ openSetOfName M.stdBallNum (fstStream (unpairSeq uvSt (mN n))) := by
        rw [← mem_openSetRep_iff.mp (by
          simpa [uvSt, fstStream_eq_evenSubseq] using
            (Representation.mem_prod_iff.mp (hUV_rep (mN n))).1)]
        exact hxn.1
      obtain ⟨idx_n, hidxn_ge, hxn_ball⟩ := mem_openSetOfName_iff.mp hU_mem
      have hfin : ∀ t : Fin n, ∃ idx_t : ℕ, valid t.1 →
          1 ≤ sndStream (unpairSeq uvSt (mN t.1)) idx_t ∧
          x ∈ M.stdBallNum (sndStream (unpairSeq uvSt (mN t.1)) idx_t - 1) := fun t ↦ by
        by_cases hvt : valid t.1
        · have hxVt := hxn.2 t; simp only [hvt, ite_true] at hxVt
          rw [mem_openSetRep_iff.mp (by
            simpa [uvSt, sndStream_eq_oddSubseq] using
              (Representation.mem_prod_iff.mp (hUV_rep (mN t.1))).2)] at hxVt
          obtain ⟨idx_t, h1, h2⟩ := mem_openSetOfName_iff.mp hxVt
          exact ⟨idx_t, fun _ ↦
            ⟨by simpa [uvSt, sndStream_eq_oddSubseq] using h1,
             by simpa [uvSt, sndStream_eq_oddSubseq] using h2⟩⟩
        · exact ⟨0, fun h ↦ (hvt h).elim⟩
      choose idxF hidxF using hfin
      let S : Finset ℕ := insert (fstStream (unpairSeq uvSt (mN n)) idx_n - 1)
        ((Finset.univ.filter fun t : Fin n ↦ valid t.1).image fun t ↦
          sndStream (unpairSeq uvSt (mN t.1)) (idxF t) - 1)
      obtain ⟨b, hxb, hb_incl⟩ := exists_ball_formalIncl_finset M S fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hxn_ball
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
          exact (hidxF t (Finset.mem_filter.mp ht).2).2
      have hst : ∀ t : Fin (n + 1), ∃ st : ℕ,
          (t.1 = n → step b (fstStream (unpairSeq uvSt (mN n)) idx_n - 1) st = true) ∧
          (∀ h : t.1 < n, valid t.1 →
            step b (sndStream (unpairSeq uvSt (mN t.1)) (idxF ⟨t.1, h⟩) - 1) st = true) :=
        fun t ↦ by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp t.2) with htn | hteq
          · by_cases hvt : valid t.1
            · obtain ⟨st, hst⟩ := (hstep_iff b
                (sndStream (unpairSeq uvSt (mN t.1)) (idxF ⟨t.1, htn⟩) - 1)).mp
                (hb_incl _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨⟨t.1, htn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvt⟩, rfl⟩)))
              exact ⟨st, fun heq ↦ (Nat.ne_of_lt htn heq).elim, fun _ _ ↦ hst⟩
            · exact ⟨0, fun heq ↦ (Nat.ne_of_lt htn heq).elim, fun _ hv ↦ (hvt hv).elim⟩
          · obtain ⟨st, hst⟩ := (hstep_iff b (fstStream (unpairSeq uvSt (mN n)) idx_n - 1)).mp
              (hb_incl _ (Finset.mem_insert_self _ _))
            exact ⟨st, fun _ ↦ hst, fun h _ ↦ (Nat.ne_of_lt h hteq).elim⟩
      choose stF hstF using hst
      let xs : List ℕ := List.ofFn fun t : Fin (n + 1) ↦
        Nat.pair (if h : t.1 < n then idxF ⟨t.1, h⟩ else idx_n) (stF t)
      let code := Encodable.encode xs; let k := Nat.pair n.unpair.2 (Nat.pair b code)
      have hn_eq : Nat.pair (iN n) k.unpair.1 = n := by
        simp only [k, iN, Nat.unpair_pair, Nat.pair_unpair]
      have hout_k : out (Nat.pair (iN n) k) = b + 1 := by
        dsimp only [out]; rw [zdCoverStepOut]
        simp only [Nat.unpair_pair, k, iN, Nat.pair_unpair]
        rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
        rw [Bool.and_eq_true, allLt_eq_true_iff]
        refine ⟨(hvalid_iff _ n (by simp)).mpr hvn, fun t ht ↦ ?_⟩
        have hep : epField t code =
            Nat.pair (if h : t < n then idxF ⟨t, h⟩ else idx_n) (stF ⟨t, ht⟩) := by
          dsimp only [code]
          rw [epField_apply, decList_encode, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, dite_eq_left ht]
          rfl
        have ht_le : t ≤
            Nat.pair (Nat.pair (iN n) k).unpair.1 (Nat.pair (iN n) k).unpair.2.unpair.1 := by
          simp only [k, iN, Nat.unpair_pair, Nat.pair_unpair]; exact Nat.lt_succ_iff.mp ht
        have hu := zdCoverReq_lt_u ht_le; have hv' := zdCoverReq_lt_v' ht_le
        simp only [Nat.unpair_pair, k, hep] at hu hv'
        rw [hep, Nat.unpair_pair]; dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htn | rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt htn)]
          by_cases hvt : valid t
          · have hvl := (hvalid_iff (Nat.pair (iN n) k) t ht_le).mpr hvt
            rw [dite_eq_left htn] at hv' ⊢
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hvl h, getD_prefixWord z hv' 0, hz_v']
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨(hidxF ⟨t, htn⟩ hvt).1, (hstF ⟨t, ht⟩).2 htn hvt⟩
          · have hvl :
                zdCoverValid (prefixWord z (zdCoverReq (Nat.pair (iN n) k))) t = false :=
              Bool.eq_false_iff.mpr fun h ↦
                hvt ((hvalid_iff (Nat.pair (iN n) k) t ht_le).mp h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hvl.symm.trans h) Bool.false_ne_true]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [dite_eq_right (lt_irrefl t)] at hu ⊢
          rw [getD_prefixWord z hu 0, hz_u]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hidxn_ge, (hstF ⟨t, ht⟩).1 rfl⟩
      exact ⟨k, by rw [hout_k]; omega, by rwa [hout_k, Nat.add_sub_cancel]⟩
    · rintro ⟨k, hk_ge, hxk⟩
      dsimp only [out] at hk_ge hxk; rw [zdCoverStepOut] at hk_ge hxk
      split_ifs at hk_ge hxk with hcond
      · rcases Bool.and_eq_true_iff.mp hcond with ⟨hvn, hall⟩; rw [allLt_eq_true_iff] at hall
        let n := Nat.pair (Nat.pair i k).unpair.1 (Nat.pair i k).unpair.2.unpair.1
        have hin : iN n = i := by simp [n, iN]
        have hv_n : valid n := (hvalid_iff _ n (by simp [n])).mp hvn
        rw [Nat.add_sub_cancel] at hxk; refine ⟨n, hin, ?_⟩
        simp only [C, hv_n, ite_true, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨?_, fun t ↦ ?_⟩
        · have hspec := hall n (Nat.lt_succ_self _)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hspec
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
          rw [getD_prefixWord z (zdCoverReq_lt_u (by simp [n])) 0, hz_u] at hspec
          have hinc := isFormalInclusion_iff.mp M.isFormalInclusion_stdBall
            ((hstep_iff _ _).mpr ⟨_, hspec.2⟩)
          simp only [uvSt, fstStream_eq_evenSubseq] at hspec hinc
          rw [mem_openSetRep_iff.mp (by
            simpa [uvSt, fstStream_eq_evenSubseq] using
              (Representation.mem_prod_iff.mp (hUV_rep (mN n))).1)]
          exact mem_openSetOfName_iff.mpr ⟨_, hspec.1, hinc hxk⟩
        · by_cases hvt : valid t.1
          · simp only [hvt, ite_true]
            have hspec := hall t.1 (Nat.lt_succ_of_lt t.2)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt t.2),
              ite_eq_left_iff.mpr fun h ↦
                absurd ((hvalid_iff _ t.1 (by simpa [n] using t.2.le)).mpr hvt) h] at hspec
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
            rw [getD_prefixWord z (zdCoverReq_lt_v' (by simpa [n] using t.2.le)) 0, hz_v'] at hspec
            have hinc := isFormalInclusion_iff.mp M.isFormalInclusion_stdBall
              ((hstep_iff _ _).mpr ⟨_, hspec.2⟩)
            simp only [uvSt, sndStream_eq_oddSubseq] at hspec hinc
            rw [mem_openSetRep_iff.mp (by
              simpa [uvSt, sndStream_eq_oddSubseq] using
                (Representation.mem_prod_iff.mp (hUV_rep (mN t.1))).2)]
            exact mem_openSetOfName_iff.mpr ⟨_, hspec.1, hinc hxk⟩
          · simp [hvt]
      · omega
  have hC_sub : ∀ n, C n ⊆ (V (iN n)).1 := fun n x hxn ↦ by
    have hvn : valid n := by by_contra hf; simp [C, hf] at hxn
    simp only [C, hvn, ite_true, Set.mem_inter_iff] at hxn
    have hsub := hUVR_spec.2.1 _ _
      ((hR_rep (mN n) (unpairSeq v (iN n) (jN n) - 1)).mpr ⟨lN n, hvn.2⟩) hxn.1
    rw [mem_openSetRep_iff.mp (hV_rep (iN n))]
    exact mem_openSetOfName_iff.mpr ⟨jN n, hvn.1, hsub⟩
  refine ⟨out, hout_mem, W, hW_rep, mem_zdCoverShrinkOp_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i x hx; obtain ⟨n, rfl, hxn⟩ := Set.mem_iUnion₂.mp hx; exact hC_sub n hxn
  · refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hyW, hyY⟩; obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyW
      obtain ⟨n, rfl, hyn⟩ := Set.mem_iUnion₂.mp hyi
      exact ⟨Set.mem_iUnion.mpr ⟨iN n, hC_sub n hyn⟩, hyY⟩
    · rintro y ⟨hyV, hyY⟩; obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyV
      rw [mem_openSetRep_iff.mp (hV_rep i)] at hyi
      obtain ⟨j, hj, hyj⟩ := mem_openSetOfName_iff.mp hyi
      obtain ⟨m, hym, hRmc⟩ := hUVR_spec.2.2 _ y hyY hyj
      obtain ⟨l, hl⟩ := (hR_rep m (unpairSeq v i j - 1)).mp hRmc
      let n₀_ex : ∃ n : ℕ, valid n ∧ y ∈ (UV (mN n)).1.1 :=
        ⟨Nat.pair i (Nat.pair j (Nat.pair m l)), ⟨by simpa [iN, jN], by simpa [iN, jN, mN, lN]⟩,
          by simpa [mN] using hym⟩
      classical
      let n₀ := Nat.find n₀_ex; have hn₀ := Nat.find_spec n₀_ex
      refine ⟨Set.mem_iUnion.mpr ⟨iN n₀, Set.mem_iUnion₂.mpr ⟨n₀, rfl, ?_⟩⟩, hyY⟩
      dsimp only [C]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn₀.1 h]
      refine ⟨hn₀.2, Set.mem_iInter.mpr fun t ↦ ?_⟩
      by_cases hvt : valid t.1
      · simp only [hvt, ite_true]
        exact (hUVR_spec.1 (mN t.1)).2 hyY |>.resolve_left fun hyu ↦
          Nat.find_min n₀_ex t.2 ⟨hvt, hyu⟩
      · simp [hvt]
  · intro i₁ i₂ hij; refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    obtain ⟨n₁, rfl, hyn₁⟩ := Set.mem_iUnion₂.mp hy1
    obtain ⟨n₂, heq₂, hyn₂⟩ := Set.mem_iUnion₂.mp hy2
    have hne : n₁ ≠ n₂ := fun heq ↦ hij (heq ▸ heq₂)
    have hvn₁ : valid n₁ := by by_contra hf; simp [C, hf] at hyn₁
    have hvn₂ : valid n₂ := by by_contra hf; simp [C, hf] at hyn₂
    simp only [C, hvn₁, hvn₂, ite_true, Set.mem_inter_iff, Set.mem_iInter] at hyn₁ hyn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hyV' := hyn₂.2 ⟨n₁, hlt⟩; simp only [hvn₁, ite_true] at hyV'
      exact Set.disjoint_left.mp (hUVR_spec.1 (mN n₁)).1 hyn₁.1 hyV'
    · have hyV' := hyn₁.2 ⟨n₂, hgt⟩; simp only [hvn₂, ite_true] at hyV'
      exact Set.disjoint_left.mp (hUVR_spec.1 (mN n₂)).1 hyn₂.1 hyV'

/-- Equivalence of all six zero-dimensionality operations and uniform effective
zero-dimensionality for classes of closed zero-dimensional subsets uniformly reducible to
`closedSetSubtypeRep`. -/
theorem zeroDimSubsets_computable_tfae {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {Yset : Set (Set X)}
    (δY : Representation {Y : Set X // Y ∈ Yset})
    (hclosed : ∀ Y ∈ Yset, IsClosed Y)
    (hdim : ∀ Y ∈ Yset, ZeroDimensionalSpace Y)
    (hrep : RepLe δY (closedSetSubtypeRep M Yset hclosed)) :
    List.TFAE
      [IsComputableProblem (zdNormalityOp M δY),
       IsComputableProblem (zdRelNormalityOp M δY),
       IsComputableProblem (zdMinSepOp M δY),
       IsComputableProblem (zdClopenBasisOp M δY),
       IsComputableProblem (zdCoverShrinkOp M δY),
       IsComputableProblem (zdShrinkOp M δY),
       UniformlyEffectivelyZeroDim M δY] := by
  tfae_have 1 → 2 := fun h ↦
    h.of_strongWeihrauchReducible (zdRelNormality_strongWeihrauchLe_zdNormality M δY hclosed hrep)
  tfae_have 2 → 1 := fun h ↦
    h.of_weihrauchReducible (zdNormality_weihrauchLe_zdRelNormality M δY hclosed hrep)
  tfae_have 1 → 3 := fun h ↦
    h.of_strongWeihrauchReducible (zdMinSep_strongWeihrauchLe_zdNormality M δY hdim)
  tfae_have 3 → 4 := fun h ↦ isComputableProblem_zdClopenBasis_of_zdMinSep M δY hdim h
  tfae_have 4 → 5 := fun h ↦ isComputableProblem_zdCoverShrink_of_zdClopenBasis M δY hdim h
  tfae_have 5 → 6 := fun h ↦
    h.of_strongWeihrauchReducible (zdShrink_strongWeihrauchLe_zdCoverShrink M δY)
  tfae_have 6 → 2 := fun h ↦
    h.of_strongWeihrauchReducible (zdRelNormality_strongWeihrauchLe_zdShrink M δY hdim)
  tfae_have 6 ↔ 7 := (uniformlyEffectivelyZeroDim_iff_isComputableProblem_zdShrinkOp hdim).symm
  tfae_finish

end CycleImplications

end Papers.arxiv_1801_10280
