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

public import Papers.arxiv_1801_10280.LocallyFinite
public import Papers.arxiv_1801_10280.RelContSpace

import Papers.arxiv_1801_10280.CompTools

/-!
# Repaired Lemma 6: Effective Countable Paracompactness

This module formalizes the effective countable paracompactness problem `effParacProblem` (`L`) and
its sharp repaired theorem `isComputableProblem_effParac` from Section 3 of Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):

- `effParacProblem`, `effParacProblem_def`, `effParacProblem_ρX`, `effParacProblem_ρY`.
- `isComputableProblem_effParac`: computability of `L` under `FormalInclAx3` (in place of the
  weaker Axiom 1 in the literal print statement, which is refuted in
  `ParacompactnessCounterexample.lean`).

## Source correspondence

- `short5crev2.tex`, Section 3
  (Lemma 6, L1140–1221): `effParacProblem`, `isComputableProblem_effParac`.

## Formalization Notes

- Lemma 6 (`short5crev2.tex` L1140–1164) states `IsRefinedInclusion`
  (Axiom 1) for `sqsubset`, whereas its proof (L1168, L1212–1215) uses Axiom 3
  (`FormalInclAx3`).
  The Axiom-1-only version is false in general on Cantor space `ℕ → Bool`
  (`ParacompactnessCounterexample.not_isComputableProblem_effParac_ax1`).
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Repaired Lemma 6: Effective countable paracompactness (L1140–1221) -/

section EffParac

/-- The effective countable paracompactness problem `L : Σ⁰₁(X)^ℕ ⇉ Σ⁰₁(X)^ℕ × LF'_{Π⁰₁(X)} × ℕ^ℕ`
from Lemma 6 (Section 3, L1154–1160). -/
noncomputable def effParacProblem {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    Problem (ℕ → OpenSets X) ((ℕ → OpenSets X) × LF' IsClosed α × (ℕ → ℕ)) where
  ρX := (openSetRep α).seqRep
  ρY := (openSetRep α).seqRep.prod
    ((lfRep2 (closedSetRep α) α hEmpty).prod Representation.idBaire)
  toMultifunction := ⟨fun U ↦ {res |
    (∀ i : ℕ, (res.1 i).1 ⊆ (res.2.1.1 i).1 ∧ (res.2.1.1 i).1 ⊆ (U (res.2.2 i)).1) ∧
    (⋃ i : ℕ, (res.1 i).1) = ⋃ i : ℕ, (U i).1}⟩

/-- Definitional equality for `effParacProblem`. -/
theorem effParacProblem_def {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    effParacProblem α hEmpty =
      { ρX := (openSetRep α).seqRep
        ρY := (openSetRep α).seqRep.prod
          ((lfRep2 (closedSetRep α) α hEmpty).prod Representation.idBaire)
        toMultifunction := ⟨fun U ↦ {res |
          (∀ i : ℕ, (res.1 i).1 ⊆ (res.2.1.1 i).1 ∧ (res.2.1.1 i).1 ⊆ (U (res.2.2 i)).1) ∧
          (⋃ i : ℕ, (res.1 i).1) = ⋃ i : ℕ, (U i).1}⟩ } := by rfl

/-- Input representation of `effParacProblem`. -/
@[simp] theorem effParacProblem_ρX {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    (effParacProblem α hEmpty).ρX = (openSetRep α).seqRep := by rfl

/-- Output representation of `effParacProblem`. -/
@[simp] theorem effParacProblem_ρY {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    (effParacProblem α hEmpty).ρY =
      (openSetRep α).seqRep.prod
        ((lfRep2 (closedSetRep α) α hEmpty).prod Representation.idBaire) := by rfl

private def epPack (n k l a b i s₁ s₂ : ℕ) : ℕ := Encodable.encode [n, k, l, a, b, i, s₁, s₂]
private def epMPack (c l s₁ s₂ : List ℕ) : ℕ :=
  Encodable.encode
    [Encodable.encode c, Encodable.encode l, Encodable.encode s₁, Encodable.encode s₂]
private def epStageIdx (j : ℕ) : ℕ := Nat.pair (epField 5 j) (epField 2 j)

private lemma computable_epStageIdx : Computable epStageIdx :=
  Primrec₂.natPair.to_comp.comp (computable_epField 5) (computable_epField 2)

private def epStageTri (a₀ : ℕ) (t : ℕ → ℕ → ℕ) (sqStage : ℕ → ℕ → ℕ → Bool)
    (j uVal : ℕ) : ℕ × ℕ × ℕ :=
  if decide (t (epField 0 j) (epField 1 j) = epField 3 j) &&
      sqStage (epField 3 j) (epField 4 j) (epField 6 j) &&
      decide (1 ≤ uVal) && sqStage (epField 4 j) (uVal - 1) (epField 7 j) then
    (epField 3 j, epField 4 j, epField 5 j)
  else (a₀, a₀, 0)

private lemma computable_epStageTri (a₀ : ℕ) {t : ℕ → ℕ → ℕ} {sqStage : ℕ → ℕ → ℕ → Bool}
    (ht : Computable₂ t) (hsq : Computable fun x : (ℕ × ℕ) × ℕ ↦ sqStage x.1.1 x.1.2 x.2) :
    Computable₂ (epStageTri a₀ t sqStage) := by
  have f0 := (computable_epField 0).comp (Computable.fst (α := ℕ) (β := ℕ))
  have f1 := (computable_epField 1).comp (Computable.fst (α := ℕ) (β := ℕ))
  have f3 := (computable_epField 3).comp (Computable.fst (α := ℕ) (β := ℕ))
  have f4 := (computable_epField 4).comp (Computable.fst (α := ℕ) (β := ℕ))
  have f5 := (computable_epField 5).comp (Computable.fst (α := ℕ) (β := ℕ))
  have hc := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (ht.comp f0 f1) f3)
      (hsq.comp ((f3.pair f4).pair ((computable_epField 6).comp Computable.fst))))
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) Computable.snd))
    (hsq.comp ((f4.pair (Primrec.pred.to_comp.comp Computable.snd)).pair
      ((computable_epField 7).comp Computable.fst)))
  exact computable₂_mk (computable_ite_bool hc (f3.pair (f4.pair f5))
    (Computable.const (a₀, a₀, 0))) fun _ _ ↦ rfl

private def epCheckR (a₀ : ℕ) (t hatName : ℕ → ℕ → ℕ)
    (sqStage : ℕ → ℕ → ℕ → Bool) (pref : List ℕ) (m r : ℕ) : Bool :=
  let tri := epStageTri a₀ t sqStage r (pref.getD (epStageIdx r) 0)
  let cList := decList (epField 0 m)
  let hr := hatName tri.1 ((decList (epField 1 m)).getD r 0)
  sqStage (cList.getD (r + 1) 0) (cList.getD r 0) ((decList (epField 2 m)).getD r 0) &&
    decide (1 ≤ hr) &&
    sqStage (cList.getD (r + 1) 0) (hr - 1) ((decList (epField 3 m)).getD r 0)

private lemma computable_epCheckR (a₀ : ℕ) {t hatName : ℕ → ℕ → ℕ}
    {sqStage : ℕ → ℕ → ℕ → Bool} (ht : Computable₂ t) (hhat : Computable₂ hatName)
    (hsq : Computable fun x : (ℕ × ℕ) × ℕ ↦ sqStage x.1.1 x.1.2 x.2) :
    Computable₂ fun (pm : List ℕ × ℕ) (r : ℕ) ↦ epCheckR a₀ t hatName sqStage pm.1 pm.2 r := by
  have hm : Computable fun x : (List ℕ × ℕ) × ℕ ↦ x.1.2 := Computable.snd.comp Computable.fst
  have hr : Computable fun x : (List ℕ × ℕ) × ℕ ↦ x.2 := Computable.snd
  have hget : Computable₂ fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0 := (Primrec.list_getD 0).to_comp
  have htri := (computable_epStageTri a₀ ht hsq).comp hr
    (hget.comp (Computable.fst.comp Computable.fst) (computable_epStageIdx.comp hr))
  have hcl := computable_decList.comp ((computable_epField 0).comp hm)
  have hhr := hhat.comp (Computable.fst.comp htri)
    (hget.comp (computable_decList.comp ((computable_epField 1).comp hm)) hr)
  exact computable₂_mk (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (hsq.comp (((hget.comp hcl (Computable.succ.comp hr)).pair (hget.comp hcl hr)).pair
      (hget.comp (computable_decList.comp ((computable_epField 2).comp hm)) hr)))
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hhr))
    (hsq.comp (((hget.comp hcl (Computable.succ.comp hr)).pair
      (Primrec.pred.to_comp.comp hhr)).pair
      (hget.comp (computable_decList.comp ((computable_epField 3).comp hm)) hr)))) fun _ _ ↦ rfl

private def epStepV (a₀ : ℕ) (t hatName : ℕ → ℕ → ℕ)
    (sqStage : ℕ → ℕ → ℕ → Bool) (pref : List ℕ) (j m : ℕ) : ℕ :=
  let triJ := epStageTri a₀ t sqStage j (pref.getD (epStageIdx j) 0)
  let cList := decList (epField 0 m)
  if decide (cList.getD 0 0 = triJ.2.1) &&
      allRange j (epCheckR a₀ t hatName sqStage pref m) then cList.getD j 0 + 1 else 0

private def epStepP (a₀ : ℕ) (t hatName : ℕ → ℕ → ℕ)
    (sqStage : ℕ → ℕ → ℕ → Bool) (pref : List ℕ) (j m : ℕ) : ℕ :=
  if m < j then (epStageTri a₀ t sqStage m (pref.getD (epStageIdx m) 0)).1 + 1
  else hatName (epStageTri a₀ t sqStage j (pref.getD (epStageIdx j) 0)).2.1 (m - j)

private def epReqV (k : ℕ) : ℕ := maxRange (k.unpair.1 + 1) epStageIdx + 1
private def epReqP (k : ℕ) : ℕ := maxRange (max k.unpair.1 k.unpair.2 + 1) epStageIdx + 1

private lemma exists_total_realizer_effParac {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) (a₀ : ℕ) (ha₀ : α a₀ = ∅)
    (sqsubset : ℕ → ℕ → Prop) (hCE : IsCERel sqsubset)
    (hForm : IsFormalInclusion α α sqsubset) (hAx3 : FormalInclAx3 α α sqsubset)
    (αHat : ℕ → ClosedSets X)
    (hαHat_comp : IsComputableMap Representation.natRep (closedSetRep α)
      (αHat : ℕ →. ClosedSets X))
    (hαHat_zero : (αHat a₀).1 = ∅) (hsub_hat : ∀ a, α a ⊆ (αHat a).1)
    (hhat_sub : ∀ ⦃a b⦄, sqsubset a b → (αHat a).1 ⊆ α b)
    (t : ℕ → ℕ → ℕ)
    (ht_comp : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)))
    (ht_dense : Dense {x : X | ∃ n : ℕ, x ∈ stdUnpaddedRep α (t n)}) :
    ∃ F : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun u ↦ Part.some (F u)) ∧
      ∀ ⦃u : ℕ → ℕ⦄ ⦃U : ℕ → OpenSets X⦄, U ∈ (openSetRep α).seqRep u →
        ∃ res ∈ (effParacProblem α ⟨a₀, ha₀⟩).ρY (F u),
          res ∈ (effParacProblem α ⟨a₀, ha₀⟩).toMultifunction U := by
  obtain ⟨hatName, hhatComp, hhatMem⟩ := isComputableMap_natRep_iff.mp hαHat_comp
  obtain ⟨tName, htComp, htMem⟩ := isComputableMap_natRep_iff.mp ht_comp
  rw [(funext fun n ↦ (Part.mem_some_iff.mp (htMem n)).symm : tName = t)] at htComp
  obtain ⟨sqStage, hsqComp, hsqSpec⟩ := exists_computable_stage_of_isCERel hCE
  let reqS : ℕ → ℕ := fun k ↦ epStageIdx k + 1
  have hreqS : Computable reqS := Computable.succ.comp computable_epStageIdx
  let hget : Computable₂ fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0 := (Primrec.list_getD 0).to_comp
  let vStream : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun u j m ↦
    epStepV a₀ t hatName sqStage (prefixWord u (epReqV (Nat.pair j m))) j m
  let pStream : (ℕ → ℕ) → ℕ → ℕ → ℕ := fun u j m ↦
    epStepP a₀ t hatName sqStage (prefixWord u (epReqP (Nat.pair j m))) j m
  let qStream : (ℕ → ℕ) → ℕ → ℕ := fun u r ↦
    (epStageTri a₀ t sqStage r ((prefixWord u (reqS r)).getD (epStageIdx r) 0)).1
  let rStream : (ℕ → ℕ) → ℕ → ℕ := fun _ r ↦ Finset.equivBitIndices.symm (Finset.range (r + 1))
  let eOut : (ℕ → ℕ) → ℕ → ℕ := fun u j ↦
    (epStageTri a₀ t sqStage j ((prefixWord u (reqS j)).getD (epStageIdx j) 0)).2.2
  have hreqV : Computable epReqV := (Computable.succ.comp (computable_maxRange
    (Computable.succ.comp primrec_fst_unpair.to_comp)
    (computable_epStageIdx.comp Computable.snd).to₂) : Computable epReqV)
  have hreqP : Computable epReqP := (Computable.succ.comp (computable_maxRange
    (Computable.succ.comp (Primrec.nat_max.to_comp.comp
      primrec_fst_unpair.to_comp primrec_snd_unpair.to_comp))
    (computable_epStageIdx.comp Computable.snd).to₂) : Computable epReqP)
  have hFV : IsType2Computable (fun p ↦ Part.some (pairSeq (vStream p))) := by
    refine isType2Computable_pairSeq_of_prefixRead (step := epStepV a₀ t hatName sqStage)
      hreqV ?_ fun _ _ _ ↦ rfl
    have hj : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := Computable.snd
    have htriJ := (computable_epStageTri a₀ htComp hsqComp).comp hj
      (hget.comp (Computable.fst.comp Computable.fst) (computable_epStageIdx.comp hj))
    have hcl := computable_decList.comp ((computable_epField 0).comp hm)
    have hall := computable_allRange hj (computable₂_mk
      ((computable_epCheckR a₀ htComp hhatComp hsqComp).comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)) Computable.snd) fun _ _ ↦ rfl)
    exact (computable_ite_bool (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (hget.comp hcl (Computable.const 0))
        (Computable.fst.comp (Computable.snd.comp htriJ))) hall)
      (Computable.succ.comp (hget.comp hcl hj)) (Computable.const 0)).of_eq fun _ ↦ rfl
  have hFP : IsType2Computable (fun p ↦ Part.some (pairSeq (pStream p))) := by
    refine isType2Computable_pairSeq_of_prefixRead (step := epStepP a₀ t hatName sqStage)
      hreqP ?_ fun _ _ _ ↦ rfl
    have hp : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1 := Computable.fst.comp Computable.fst
    have hj : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hm : Computable fun p : (List ℕ × ℕ) × ℕ ↦ p.2 := Computable.snd
    have htriM := (computable_epStageTri a₀ htComp hsqComp).comp hm
      (hget.comp hp (computable_epStageIdx.comp hm))
    have htriJ := (computable_epStageTri a₀ htComp hsqComp).comp hj
      (hget.comp hp (computable_epStageIdx.comp hj))
    exact (computable_ite_bool (Primrec.nat_lt.decide.to_comp.comp hm hj)
      (Computable.succ.comp (Computable.fst.comp htriM))
      (hhatComp.comp (Computable.fst.comp (Computable.snd.comp htriJ))
        (Primrec.nat_sub.to_comp.comp hm hj))).of_eq fun _ ↦ by dsimp only [epStepP]; simp
  have hFq : IsType2Computable (fun u ↦ Part.some (qStream u)) :=
    isType2Computable_of_prefixRead hreqS (Computable.fst.comp
      ((computable_epStageTri a₀ htComp hsqComp).comp Computable.snd
        (hget.comp Computable.fst (computable_epStageIdx.comp Computable.snd)))).to₂
      fun _ _ ↦ rfl
  have hFr : IsType2Computable (fun u ↦ Part.some (rStream u)) :=
    IsType2Computable.const (Primrec.equivBitIndices_symm_range.to_comp.comp Computable.succ)
  have hFe : IsType2Computable (fun u ↦ Part.some (eOut u)) :=
    isType2Computable_of_prefixRead hreqS (Computable.snd.comp (Computable.snd.comp
      ((computable_epStageTri a₀ htComp hsqComp).comp Computable.snd
        (hget.comp Computable.fst (computable_epStageIdx.comp Computable.snd))))).to₂
      fun _ _ ↦ rfl
  let F : (ℕ → ℕ) → ℕ → ℕ := fun u ↦ interleaveSeq (pairSeq (vStream u)) (interleaveSeq
    (interleaveSeq (pairSeq (pStream u)) (interleaveSeq (qStream u) (rStream u))) (eOut u))
  refine ⟨F, isType2Computable_interleave hFV (isType2Computable_interleave
      (isType2Computable_interleave hFP (isType2Computable_interleave hFq hFr)) hFe),
      fun u U hUu ↦ ?_⟩
  rw [Representation.mem_seqRep_iff] at hUu
  have hU_eq : ∀ i, (U i).1 = openSetOfName α (unpairSeq u i) :=
    fun i ↦ mem_openSetRep_iff.mp (hUu i)
  let tri : ℕ → ℕ × ℕ × ℕ := fun r ↦ epStageTri a₀ t sqStage r (u (epStageIdx r))
  let aSeq : ℕ → ℕ := fun r ↦ (tri r).1
  let bSeq : ℕ → ℕ := fun r ↦ (tri r).2.1
  let eSeq : ℕ → ℕ := fun r ↦ (tri r).2.2
  have htri_V : ∀ j m r, r ≤ j →
      epStageTri a₀ t sqStage r ((prefixWord u (epReqV (Nat.pair j m))).getD (epStageIdx r) 0) =
        tri r := fun j m r hr ↦ by
    have hlt : epStageIdx r < epReqV (Nat.pair j m) := by
      dsimp only [epReqV]; rw [Nat.unpair_pair]
      exact Nat.lt_of_le_of_lt (le_maxRange epStageIdx (Nat.lt_succ_of_le hr)) (Nat.lt_add_one _)
    rw [getD_prefixWord u hlt 0]
  have htri_P : ∀ j m r, r ≤ max j m →
      epStageTri a₀ t sqStage r ((prefixWord u (epReqP (Nat.pair j m))).getD (epStageIdx r) 0) =
        tri r := fun j m r hr ↦ by
    have hlt : epStageIdx r < epReqP (Nat.pair j m) := by
      dsimp only [epReqP]; rw [Nat.unpair_pair]
      exact Nat.lt_of_le_of_lt (le_maxRange epStageIdx (Nat.lt_succ_of_le hr)) (Nat.lt_add_one _)
    rw [getD_prefixWord u hlt 0]
  have hq_eq : qStream u = aSeq := funext fun r ↦ by
    dsimp only [qStream, aSeq, tri, reqS]; rw [getD_prefixWord u (Nat.lt_succ_self _) 0]
  have he_eq : eOut u = eSeq := funext fun j ↦ by
    dsimp only [eOut, eSeq, tri, reqS]; rw [getD_prefixWord u (Nat.lt_succ_self _) 0]
  have htri_prop : ∀ j, (sqsubset (aSeq j) (bSeq j) ∧ (αHat (bSeq j)).1 ⊆ (U (eSeq j)).1) ∨
      (aSeq j = a₀ ∧ bSeq j = a₀ ∧ eSeq j = 0) := fun j ↦ by
    dsimp only [aSeq, bSeq, eSeq, tri, epStageTri]; split_ifs with hc
    · left; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨(hsqSpec _ _).mpr ⟨_, hc.1.1.2⟩,
        (hhat_sub ((hsqSpec _ _).mpr ⟨_, hc.2⟩)).trans fun x hx ↦ ?_⟩
      rw [hU_eq, mem_openSetOfName_iff]
      exact ⟨epField 2 j, by simpa [epStageIdx, unpairSeq_apply] using hc.1.2,
        by simpa [epStageIdx, unpairSeq_apply] using hx⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  have hhat_sub_b : ∀ j, (αHat (aSeq j)).1 ⊆ α (bSeq j) := fun j ↦
    (htri_prop j).elim (fun h ↦ hhat_sub h.1) fun ⟨ha, hb, _⟩ ↦ by rw [ha, hb, hαHat_zero]; simp
  have hsub_U : ∀ j, (αHat (bSeq j)).1 ⊆ (U (eSeq j)).1 := fun j ↦
    (htri_prop j).elim (fun h ↦ h.2) fun ⟨_, hb, _⟩ ↦ by rw [hb, hαHat_zero]; simp
  let V : ℕ → OpenSets X := fun j ↦ ⟨α (bSeq j) \ ⋃ r ∈ Finset.range j, (αHat (aSeq r)).1,
    (α.isOpen_apply (bSeq j)).sdiff (isClosed_biUnion_finset fun r _ ↦ (αHat (aSeq r)).2)⟩
  let A : ℕ → ClosedSets X := fun j ↦ ⟨(αHat (bSeq j)).1 \ ⋃ r ∈ Finset.range j, α (aSeq r),
    (αHat (bSeq j)).2.sdiff (isOpen_biUnion fun r _ ↦ α.isOpen_apply (aSeq r))⟩
  have hVA : ∀ j, (V j).1 ⊆ (A j).1 := fun j x ⟨hxb, hxn⟩ ↦
    ⟨hsub_hat (bSeq j) hxb, fun hxU ↦ hxn (Set.mem_iUnion₂.mpr (by
      obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxU; exact ⟨r, hr, hsub_hat (aSeq r) hxr⟩))⟩
  have hAU : ∀ j, (A j).1 ⊆ (U (eSeq j)).1 := fun j x ⟨hxb, _⟩ ↦ hsub_U j hxb
  have hU_sub_a : (⋃ i, (U i).1) ⊆ ⋃ j, α (aSeq j) := by
    intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; rw [hU_eq] at hxi
    obtain ⟨l, hl, hxl⟩ := mem_openSetOfName_iff.mp hxi
    obtain ⟨b, hxb, hb⟩ := formalInclAx1_iff.mp hAx3.ax1 (unpairSeq u i l - 1) x hxl
    obtain ⟨a, hxa, hab⟩ := formalInclAx1_iff.mp hAx3.ax1 b x hxb
    obtain ⟨y, hya, n, hyn⟩ :=
      dense_iff_inter_open.mp ht_dense (α a) (α.isOpen_apply a) ⟨x, hxa⟩
    obtain ⟨k, hk⟩ := (mem_stdUnpaddedRep_iff.mp hyn a).mp hya
    obtain ⟨s₁, hs₁⟩ := (hsqSpec a b).mp hab
    obtain ⟨s₂, hs₂⟩ := (hsqSpec b (unpairSeq u i l - 1)).mp hb
    let j : ℕ := epPack n k l a b i s₁ s₂
    have hf : epField 0 j = n ∧ epField 1 j = k ∧ epField 2 j = l ∧ epField 3 j = a ∧
        epField 4 j = b ∧ epField 5 j = i ∧ epField 6 j = s₁ ∧ epField 7 j = s₂ := by
      simp only [j, epPack, epField_apply, decList_encode]; simp
    have haj : aSeq j = a := by
      dsimp only [aSeq, tri, epStageTri]
      rw [hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2,
        show epStageIdx j = Nat.pair i l by simp [epStageIdx, hf.2.2.1, hf.2.2.2.2.2.1]]
      rw [unpairSeq_apply] at hl hs₂
      have hc : (decide (t n k = a) && sqStage a b s₁ && decide (1 ≤ u (Nat.pair i l)) &&
          sqStage b (u (Nat.pair i l) - 1) s₂) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hk, hs₁⟩, hl⟩, hs₂⟩
      simp [hc]
    exact Set.mem_iUnion.mpr ⟨j, haj ▸ hxa⟩
  have ha_sub_V : (⋃ j, α (aSeq j)) ⊆ ⋃ j, (V j).1 := by
    classical
    intro x hx; obtain ⟨j₀, hxj₀⟩ := Set.mem_iUnion.mp hx
    have hxb₀ : x ∈ α (bSeq j₀) := (htri_prop j₀).elim
      (fun h ↦ isFormalInclusion_iff.mp hForm h.1 hxj₀)
      fun ⟨ha, _, _⟩ ↦ False.elim (by rw [ha, ha₀] at hxj₀; exact hxj₀)
    have hex : ∃ j, x ∈ α (bSeq j) := ⟨j₀, hxb₀⟩
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hxU ↦ ?_⟩
    obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxU
    exact Nat.find_min hex (Finset.mem_range.mp hr) (hhat_sub_b r hxr)
  have hV_eq_U : (⋃ j, (V j).1) = ⋃ i, (U i).1 := Set.Subset.antisymm (fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨eSeq j, hAU j (hVA j hxj)⟩)
    (hU_sub_a.trans ha_sub_V)
  have hA_eq_a : (⋃ j, (A j).1) = ⋃ j, α (aSeq j) := Set.Subset.antisymm
    (fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact hU_sub_a (Set.mem_iUnion.mpr ⟨eSeq j, hAU j hxj⟩))
    (ha_sub_V.trans fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨j, hVA j hxj⟩)
  have hA_lf : IsLFInUnion α (fun j ↦ (A j).1) := by
    rw [isLFInUnion_def]; intro x j hxj
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp (hA_eq_a ▸ Set.mem_iUnion.mpr ⟨j, hxj⟩)
    refine ⟨aSeq r, Finset.range (r + 1), hxr, fun m ⟨y, hym, hyr⟩ ↦ Finset.mem_range.mpr ?_⟩
    by_contra hnot; exact hym.2 (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hyr⟩)
  have hA_open : IsOpen (⋃ j, (A j).1) := by
    have heq : (⋃ j, (A j).1) = ⋃ i, (U i).1 := Set.Subset.antisymm
      (fun _ hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨eSeq j, hAU j hxj⟩)
      (hV_eq_U.symm.subset.trans fun _ hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨j, hVA j hxj⟩)
    rw [heq]; exact isOpen_iUnion fun i ↦ (U i).2
  refine ⟨(V, ⟨A, hA_lf, hA_open⟩, eSeq), ?_, fun i ↦ ⟨hVA i, hAU i⟩, hV_eq_U⟩
  rw [effParacProblem_ρY, Representation.mem_prod_iff, Representation.mem_prod_iff,
    Representation.mem_seqRep_iff, mem_lfRep2_iff, Representation.mem_idBaire_iff]
  simp only [F, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq, unpairSeq_pairSeq]
  refine ⟨fun j ↦ mem_openSetRep_iff.mpr ?_, ⟨fun j ↦ mem_closedSetRep_iff.mpr ?_, ?_, ?_⟩, ?_⟩
  · ext x; simp only [mem_openSetOfName_iff]; constructor
    · rintro ⟨hxb, hxn⟩
      have hex_l : ∀ r : ℕ, ∃ lr : ℕ,
          r < j → 1 ≤ hatName (aSeq r) lr ∧ x ∈ α (hatName (aSeq r) lr - 1) := fun r ↦ by
        by_cases hr : r < j
        · have hnot : x ∉ (αHat (aSeq r)).1 := fun hm ↦
            hxn (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr, hm⟩)
          rw [mem_closedSetRep_iff.mp (hhatMem (aSeq r)), Set.notMem_compl_iff] at hnot
          obtain ⟨lr, hlr⟩ := mem_openSetOfName_iff.mp hnot; exact ⟨lr, fun _ ↦ hlr⟩
        · exact ⟨0, fun h ↦ absurd h hr⟩
      choose lFun hlFun using hex_l
      let stepChain : ∀ r : ℕ, {c : ℕ // x ∈ α c} := fun r ↦ Nat.rec ⟨bSeq j, hxb⟩
        (fun k ⟨ck, hxk⟩ ↦ if hk : k < j then
          let h := formalInclAx3_iff.mp hAx3 ck (hatName (aSeq k) (lFun k) - 1) x
            ⟨hxk, (hlFun k hk).2⟩
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        else ⟨ck, hxk⟩) r
      let cList := List.ofFn fun r : Fin (j + 1) ↦ (stepChain r).1
      let lList := List.ofFn fun r : Fin j ↦ lFun r
      have hex_s : ∀ r : ℕ, ∃ s₁ s₂ : ℕ, r < j →
          sqStage (stepChain (r + 1)).1 (stepChain r).1 s₁ = true ∧
          sqStage (stepChain (r + 1)).1 (hatName (aSeq r) (lFun r) - 1) s₂ = true := fun r ↦ by
        by_cases hr : r < j
        · let h := formalInclAx3_iff.mp hAx3 (stepChain r).1 (hatName (aSeq r) (lFun r) - 1) x
            ⟨(stepChain r).2, (hlFun r hr).2⟩
          have heq : (stepChain (r + 1)).1 = Classical.choose h := by
            dsimp only [stepChain]; simp only [hr, dite_true]
          obtain ⟨s₁, hs₁⟩ := (hsqSpec _ _).mp (heq ▸ (Classical.choose_spec h).2.1)
          obtain ⟨s₂, hs₂⟩ := (hsqSpec _ _).mp (heq ▸ (Classical.choose_spec h).2.2)
          exact ⟨s₁, s₂, fun _ ↦ ⟨hs₁, hs₂⟩⟩
        · exact ⟨0, 0, fun h ↦ absurd h hr⟩
      choose s₁Fun s₂Fun hsFun using hex_s
      let m := epMPack cList lList
        (List.ofFn fun r : Fin j ↦ s₁Fun r) (List.ofFn fun r : Fin j ↦ s₂Fun r)
      have hm_eq : decList (epField 0 m) = cList ∧ decList (epField 1 m) = lList ∧
          decList (epField 2 m) = (List.ofFn fun r : Fin j ↦ s₁Fun r) ∧
          decList (epField 3 m) = (List.ofFn fun r : Fin j ↦ s₂Fun r) := by
        simp only [m, epMPack, epField_apply, decList_encode]; simp
      have hok : epStepV a₀ t hatName sqStage (prefixWord u (epReqV (Nat.pair j m))) j m =
          (stepChain j).1 + 1 := by
        dsimp only [epStepV]
        have hok0 : cList.getD 0 0 = (epStageTri a₀ t sqStage j
            ((prefixWord u (epReqV (Nat.pair j m))).getD (epStageIdx j) 0)).2.1 := by
          rw [htri_V j m j le_rfl, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [cList]), List.getElem_ofFn]; rfl
        have hokAll : allRange j (epCheckR a₀ t hatName sqStage
            (prefixWord u (epReqV (Nat.pair j m))) m) = true := by
          rw [allRange_eq_true]; intro r hr; dsimp only [epCheckR]
          rw [hm_eq.1, hm_eq.2.1, hm_eq.2.2.1, hm_eq.2.2.2, htri_V j m r hr.le]
          simp only [cList, lList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr,
            Nat.lt_succ_of_lt hr, Nat.succ_lt_succ hr, Option.getD_some, dite_true]
          have h1 := (hsFun r hr).1; have h2 := (hlFun r hr).1; have h3 := (hsFun r hr).2
          change sqStage _ _ _ && decide (1 ≤ hatName (aSeq r) (lFun r)) && sqStage _ _ _ = true
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
        have hcj : cList.getD j 0 = (stepChain j).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cList]),
            List.getElem_ofFn]; rfl
        rw [hm_eq.1, hok0, hokAll, hcj]; simp
      exact ⟨m, by dsimp only [vStream]; rw [hok]; omega,
        by dsimp only [vStream]; rw [hok, Nat.add_sub_cancel]; exact (stepChain j).2⟩
    · rintro ⟨m, hge, hx⟩; dsimp only [vStream, epStepV] at hge hx; split_ifs at hge hx with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_eq_true] at hc
        rcases hc with ⟨hok0, hall⟩; rw [htri_V j m j le_rfl] at hok0
        have hx_c : x ∈ α ((decList (epField 0 m)).getD j 0) := by simpa using hx
        have hsub_c : ∀ r ≤ j,
            α ((decList (epField 0 m)).getD j 0) ⊆ α ((decList (epField 0 m)).getD r 0) := by
          intro r hr; induction hj : j - r generalizing r with
          | zero => rw [show r = j by omega]
          | succ d ih =>
            have hr_lt : r < j := by omega
            have hs := hall r hr_lt; dsimp only [epCheckR] at hs; rw [htri_V j m r hr_lt.le] at hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            exact (ih (r + 1) hr_lt (by omega)).trans
              (isFormalInclusion_iff.mp hForm ((hsqSpec _ _).mpr ⟨_, hs.1.1⟩))
        refine ⟨by change x ∈ α (tri j).2.1; rw [← hok0]; exact hsub_c 0 (Nat.zero_le j) hx_c,
          fun hxU ↦ ?_⟩
        obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxU; have hr_lt := Finset.mem_range.mp hr
        have hs := hall r hr_lt; dsimp only [epCheckR] at hs; rw [htri_V j m r hr_lt.le] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hxc := isFormalInclusion_iff.mp hForm ((hsqSpec _ _).mpr ⟨_, hs.2⟩)
          (hsub_c (r + 1) hr_lt hx_c)
        rw [mem_closedSetRep_iff.mp (hhatMem (aSeq r))] at hxr
        exact hxr (mem_openSetOfName_iff.mpr ⟨(decList (epField 1 m)).getD r 0, hs.1.2, hxc⟩)
      · omega
  · refine Set.ext fun x ↦ ?_; dsimp only [A]
    rw [Set.mem_sdiff, mem_closedSetRep_iff.mp (hhatMem (bSeq j)), Set.mem_compl_iff,
      Set.mem_compl_iff, ← not_or, not_iff_not, Set.mem_iUnion₂]
    simp only [Finset.mem_range, mem_openSetOfName_iff]; constructor
    · rintro (⟨m, hm1, hm2⟩ | ⟨r, hr, hxr⟩)
      · refine ⟨j + m, ?_, ?_⟩ <;> dsimp only [pStream, epStepP] <;>
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            htri_P j (j + m) j (le_max_left _ _), Nat.add_sub_cancel_left] <;>
          [exact hm1; exact hm2]
      · refine ⟨r, ?_, ?_⟩ <;> dsimp only [pStream, epStepP] <;>
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
            htri_P j r r (hr.le.trans (le_max_left _ _))] <;> [omega; simpa using hxr]
    · rintro ⟨m, hge, hx⟩; dsimp only [pStream, epStepP] at hge hx; by_cases hm : m < j
      · right; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
          htri_P j m m (hm.le.trans (le_max_left _ _))] at hx; exact ⟨m, hm, by simpa using hx⟩
      · left; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
          htri_P j m j (le_max_left _ _)] at hge hx; exact ⟨m - j, hge, hx⟩
  · rw [hq_eq]; exact hA_eq_a
  · intro r m ⟨y, hym, hyr⟩
    rw [hq_eq] at hyr; dsimp only [rStream]
    rw [mem_fsNat_iff, Finset.equivBitIndices.apply_symm_apply, Finset.mem_range]
    by_contra hnot; exact hym.2 (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hyr⟩)
  · rw [he_eq]

/-- Sharp repaired **Lemma 6** (Section 3, L1140–1221): assuming `FormalInclAx3`
(in place of the weaker Axiom 1 of the printed statement, which fails in general by
`not_isComputableProblem_effParac_ax1`), the countable paracompactness refinement problem `L` is
computable. -/
theorem isComputableProblem_effParac {X : Type*} [TopologicalSpace X] [T0Space X]
    (α : BasisNumbering X) (a₀ : ℕ) (ha₀ : α a₀ = ∅)
    (sqsubset : ℕ → ℕ → Prop) (hCE : IsCERel sqsubset)
    (hForm : IsFormalInclusion α α sqsubset) (hAx3 : FormalInclAx3 α α sqsubset)
    (αHat : ℕ → ClosedSets X)
    (hαHat_comp : IsComputableMap Representation.natRep (closedSetRep α)
      (αHat : ℕ →. ClosedSets X))
    (hαHat_zero : (αHat a₀).1 = ∅) (hsub_hat : ∀ a, α a ⊆ (αHat a).1)
    (hhat_sub : ∀ ⦃a b⦄, sqsubset a b → (αHat a).1 ⊆ α b)
    (t : ℕ → ℕ → ℕ)
    (ht_comp : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)))
    (ht_dense : Dense {x : X | ∃ n : ℕ, x ∈ stdUnpaddedRep α (t n)}) :
    IsComputableProblem (effParacProblem α ⟨a₀, ha₀⟩) := by
  obtain ⟨F, hF_comp, hF_real⟩ := exists_total_realizer_effParac α a₀ ha₀ sqsubset hCE hForm hAx3
    αHat hαHat_comp hαHat_zero hsub_hat hhat_sub t ht_comp ht_dense
  exact isComputableProblem_iff.mpr ⟨fun u ↦ Part.some (F u), hF_comp,
    Problem.isPartialRealizer_iff.mpr fun u U hUu _ ↦ ⟨F u, Part.mem_some _, hF_real hUu⟩⟩

end EffParac

end Papers.arxiv_1801_10280
