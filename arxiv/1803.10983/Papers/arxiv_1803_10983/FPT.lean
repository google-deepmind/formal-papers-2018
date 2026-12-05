module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.FPTBranching
public import CslibFrontier.Computability.Complexity.Parameterized

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Machine-Level Fixed-Parameter Tractability in `Cslib.Complexity` (Theorem 3)

This module proves Theorem 3 (`\label{theo:fpt}`, `main.tex` lines 635–640) at the multi-tape
Turing machine level using `Cslib.Complexity.FPT`, `Cslib.Complexity.PromiseProblem`,
`Cslib.Complexity.PromiseP`, and `Cslib.Complexity.DecidableInExpTime.of_exhaustiveSearch`:

- `computableInPolyTime_branchLeaf`: computing any leaf `branchLeaf x r` of the `3`-way search
  tree takes polynomial time on a multi-tape Turing machine.
- `theorem3_fpt_of_planar_mem_PromiseP`: assuming `PlanarMaxCutPromise ∈ PromiseP encMaxCut`,
  `OnePlanarMaxCutPromise` belongs to
  `promiseClass (FPT encOnePlanarMaxCut OnePlanarMaxCutInstance.numCrossings)`.
- `rawK4Instance` and `onePlanarMaxCutPromise_nonvacuity_k4`: concrete non-vacuity witness
  certifying both yes- and no-instances of `OnePlanarMaxCutPromise` with `numCrossings = 1`.

## References

* C. Dahn, N. M. Kriege, P. Mutzel, *A Fixed-Parameter Algorithm for the Max-Cut Problem on
  Embedded 1-Planar Graphs*, arXiv:1803.10983, IWOCA 2018, LNCS 10979, pp. 141–152, Theorem 3.
-/

public section

namespace Papers.arxiv_1803_10983

open Cslib.Complexity Turing.MultiTapeTM

section PolyTimeBranchLeaf

open ComputableInPolyTime

private theorem encRawCrossing_fields_polyTime :
    ComputableInPolyTime (fun χ : RawCrossing ↦ (χ.v, (χ.y, (χ.w, χ.z))))
      encRawCrossing (encPair encNat (encPair encNat (encPair encNat encNat))) :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ ↦ rfl

private theorem encRawCrossing_mk_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × (ℕ × ℕ)) ↦ RawCrossing.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encNat (encPair encNat (encPair encNat encNat))) encRawCrossing :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ ↦ rfl

private theorem encOnePlanarMaxCut_fields_polyTime :
    ComputableInPolyTime (fun x : OnePlanarMaxCutInstance ↦ (x.edges, (x.crossings, x.bound)))
      encOnePlanarMaxCut
      (encPair (encList MaxCut.encWeightedEdge) (encPair (encList encRawCrossing) encNat)) :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ ↦ rfl

private theorem poly_raw_v {γ : Type} {eγ : γ ↪ List Bool} {f : γ → RawCrossing}
    (hf : ComputableInPolyTime f eγ encRawCrossing) :
    ComputableInPolyTime (fun a ↦ (f a).v) eγ encNat :=
  (ComputableInPolyTime.fst _ _).comp (encRawCrossing_fields_polyTime.comp hf)

private theorem poly_raw_y {γ : Type} {eγ : γ ↪ List Bool} {f : γ → RawCrossing}
    (hf : ComputableInPolyTime f eγ encRawCrossing) :
    ComputableInPolyTime (fun a ↦ (f a).y) eγ encNat :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (encRawCrossing_fields_polyTime.comp hf)

private theorem poly_raw_w {γ : Type} {eγ : γ ↪ List Bool} {f : γ → RawCrossing}
    (hf : ComputableInPolyTime f eγ encRawCrossing) :
    ComputableInPolyTime (fun a ↦ (f a).w) eγ encNat :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp (encRawCrossing_fields_polyTime.comp hf)

private theorem poly_raw_z {γ : Type} {eγ : γ ↪ List Bool} {f : γ → RawCrossing}
    (hf : ComputableInPolyTime f eγ encRawCrossing) :
    ComputableInPolyTime (fun a ↦ (f a).z) eγ encNat :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp (encRawCrossing_fields_polyTime.comp hf)

private theorem poly_raw_mk {γ : Type} {eγ : γ ↪ List Bool} {fv fy fw fz : γ → ℕ}
    (hv : ComputableInPolyTime fv eγ encNat) (hy : ComputableInPolyTime fy eγ encNat)
    (hw : ComputableInPolyTime fw eγ encNat) (hz : ComputableInPolyTime fz eγ encNat) :
    ComputableInPolyTime (fun a ↦ RawCrossing.mk (fv a) (fy a) (fw a) (fz a)) eγ encRawCrossing :=
  encRawCrossing_mk_polyTime.comp (hv.prod (hy.prod (hw.prod hz)))

private theorem poly_inst_edges {γ : Type} {eγ : γ ↪ List Bool} {f : γ → OnePlanarMaxCutInstance}
    (hf : ComputableInPolyTime f eγ encOnePlanarMaxCut) :
    ComputableInPolyTime (fun a ↦ (f a).edges) eγ (encList MaxCut.encWeightedEdge) :=
  (ComputableInPolyTime.fst _ _).comp (encOnePlanarMaxCut_fields_polyTime.comp hf)

private theorem poly_inst_crossings {γ : Type} {eγ : γ ↪ List Bool}
    {f : γ → OnePlanarMaxCutInstance} (hf : ComputableInPolyTime f eγ encOnePlanarMaxCut) :
    ComputableInPolyTime (fun a ↦ (f a).crossings) eγ (encList encRawCrossing) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (encOnePlanarMaxCut_fields_polyTime.comp hf)

private theorem poly_inst_bound {γ : Type} {eγ : γ ↪ List Bool} {f : γ → OnePlanarMaxCutInstance}
    (hf : ComputableInPolyTime f eγ encOnePlanarMaxCut) :
    ComputableInPolyTime (fun a ↦ (f a).bound) eγ encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (encOnePlanarMaxCut_fields_polyTime.comp hf)

private theorem poly_contractEdgeList {γ : Type} {eγ : γ ↪ List Bool}
    {fE : γ → List MaxCut.WeightedEdge} {fa fb : γ → ℕ}
    (hE : ComputableInPolyTime fE eγ (encList MaxCut.encWeightedEdge))
    (ha : ComputableInPolyTime fa eγ encNat) (hb : ComputableInPolyTime fb eγ encNat) :
    ComputableInPolyTime (fun x ↦ contractEdgeList (fE x) (fa x) (fb x))
      eγ (encList MaxCut.encWeightedEdge) := by
  simp_rw [contractEdgeList_eq_map]
  refine ComputableInPolyTime.mapWithInput hE ?_
  have h1 := fst eγ MaxCut.encWeightedEdge
  have h2 := snd eγ MaxCut.encWeightedEdge
  have ha' := ha.comp h1
  have hb' := hb.comp h1
  fun_prop

private theorem poly_deleteEdgeList {γ : Type} {eγ : γ ↪ List Bool}
    {fE : γ → List MaxCut.WeightedEdge} {fw fz : γ → ℕ}
    (hE : ComputableInPolyTime fE eγ (encList MaxCut.encWeightedEdge))
    (hw : ComputableInPolyTime fw eγ encNat) (hz : ComputableInPolyTime fz eγ encNat) :
    ComputableInPolyTime (fun x ↦ deleteEdgeList (fE x) (fw x) (fz x))
      eγ (encList MaxCut.encWeightedEdge) := by
  simp_rw [deleteEdgeList_eq_filter]
  refine ComputableInPolyTime.filterWithInput hE ?_
  have h1 := fst eγ MaxCut.encWeightedEdge
  have h2 := snd eγ MaxCut.encWeightedEdge
  have hw' := hw.comp h1
  have hz' := hz.comp h1
  fun_prop

private theorem poly_hasEdgeBool {γ : Type} {eγ : γ ↪ List Bool}
    {fE : γ → List MaxCut.WeightedEdge} {fu fv : γ → ℕ}
    (hE : ComputableInPolyTime fE eγ (encList MaxCut.encWeightedEdge))
    (hu : ComputableInPolyTime fu eγ encNat) (hv : ComputableInPolyTime fv eγ encNat) :
    ComputableInPolyTime (fun x ↦ hasEdgeBool (fE x) (fu x) (fv x)) eγ encBool := by
  simp_rw [hasEdgeBool_eq_and]
  have hany : ComputableInPolyTime
      (fun x ↦ (fE x).any fun e ↦ (e.u == fu x && e.v == fv x) || (e.u == fv x && e.v == fu x))
      eγ encBool := by
    refine ComputableInPolyTime.anyWithInput hE ?_
    have h1 := fst eγ MaxCut.encWeightedEdge
    have h2 := snd eγ MaxCut.encWeightedEdge
    have hu' := hu.comp h1
    have hv' := hv.comp h1
    fun_prop
  fun_prop

private theorem poly_edgeConflictBool {γ : Type} {eγ : γ ↪ List Bool}
    {fE : γ → List MaxCut.WeightedEdge} {fa fb fu fv : γ → ℕ}
    (hE : ComputableInPolyTime fE eγ (encList MaxCut.encWeightedEdge))
    (ha : ComputableInPolyTime fa eγ encNat) (hb : ComputableInPolyTime fb eγ encNat)
    (hu : ComputableInPolyTime fu eγ encNat) (hv : ComputableInPolyTime fv eγ encNat) :
    ComputableInPolyTime (fun x ↦ edgeConflictBool (fE x) (fa x) (fb x) (fu x) (fv x))
      eγ encBool := by
  simp_rw [edgeConflictBool_eq_or]
  have h1 := poly_hasEdgeBool hE hv ha
  have h2 := poly_hasEdgeBool hE hu ha
  fun_prop

private theorem poly_updateCrossingsList {γ : Type} {eγ : γ ↪ List Bool}
    {fE : γ → List MaxCut.WeightedEdge} {fX : γ → List RawCrossing} {fa fb : γ → ℕ}
    (hE : ComputableInPolyTime fE eγ (encList MaxCut.encWeightedEdge))
    (hX : ComputableInPolyTime fX eγ (encList encRawCrossing))
    (ha : ComputableInPolyTime fa eγ encNat) (hb : ComputableInPolyTime fb eγ encNat) :
    ComputableInPolyTime (fun x ↦ updateCrossingsList (fE x) (fX x) (fa x) (fb x))
      eγ (encList encRawCrossing) := by
  simp_rw [updateCrossingsList_eq_map_filter]
  have hfilt : ComputableInPolyTime
      (fun x ↦ (fX x).filter (crossingSurvivesBool (fE x) (fa x) (fb x)))
      eγ (encList encRawCrossing) := by
    refine ComputableInPolyTime.filterWithInput hX ?_
    simp_rw [crossingSurvivesBool_eq_and]
    have h1 := fst eγ encRawCrossing
    have h2 := snd eγ encRawCrossing
    have hE' := hE.comp h1
    have ha' := ha.comp h1
    have hb' := hb.comp h1
    have hv' := poly_raw_v h2
    have hy' := poly_raw_y h2
    have hw' := poly_raw_w h2
    have hz' := poly_raw_z h2
    have hc1 := poly_edgeConflictBool hE' ha' hb' hv' hy'
    have hc2 := poly_edgeConflictBool hE' ha' hb' hw' hz'
    have hA1 : ComputableInPolyTime
        (fun q : γ × RawCrossing ↦ q.2.v == fa q.1 || q.2.y == fa q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hA2 : ComputableInPolyTime (fun q : γ × RawCrossing ↦ q.2.w == fa q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hA3 : ComputableInPolyTime (fun q : γ × RawCrossing ↦ q.2.z == fa q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hA := bool_or.comp ((bool_or.comp (hA1.prod hA2)).prod hA3)
    have hB1 : ComputableInPolyTime
        (fun q : γ × RawCrossing ↦ q.2.v == fb q.1 || q.2.y == fb q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hB2 : ComputableInPolyTime (fun q : γ × RawCrossing ↦ q.2.w == fb q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hB3 : ComputableInPolyTime (fun q : γ × RawCrossing ↦ q.2.z == fb q.1)
        (encPair eγ encRawCrossing) encBool := by fun_prop
    have hB := bool_or.comp ((bool_or.comp (hB1.prod hB2)).prod hB3)
    exact bool_and' (bool_and' (bool_not.comp (bool_and' hA hB)) (bool_not.comp hc1))
      (bool_not.comp hc2)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  simp_rw [relabelCrossing_eq_mk]
  have h1 := fst eγ encRawCrossing
  have h2 := snd eγ encRawCrossing
  have ha' := ha.comp h1
  have hb' := hb.comp h1
  have hv' := poly_raw_v h2
  have hy' := poly_raw_y h2
  have hw' := poly_raw_w h2
  have hz' := poly_raw_z h2
  exact poly_raw_mk (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem poly_sameCrossingBool {γ : Type} {eγ : γ ↪ List Bool} {f₁ f₂ : γ → RawCrossing}
    (h₁ : ComputableInPolyTime f₁ eγ encRawCrossing)
    (h₂ : ComputableInPolyTime f₂ eγ encRawCrossing) :
    ComputableInPolyTime (fun x ↦ sameCrossingBool (f₁ x) (f₂ x)) eγ encBool := by
  simp_rw [sameCrossingBool_eq_or, sameUnorderedEdge_eq_or]
  have hv₁ := poly_raw_v h₁; have hy₁ := poly_raw_y h₁
  have hw₁ := poly_raw_w h₁; have hz₁ := poly_raw_z h₁
  have hv₂ := poly_raw_v h₂; have hy₂ := poly_raw_y h₂
  have hw₂ := poly_raw_w h₂; have hz₂ := poly_raw_z h₂
  fun_prop

private theorem computableInPolyTime_branchStep :
    ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ branchStep p.1 p.2)
      (encPair encBranchState (encPair encBool encBool)) encBranchState := by
  let eP := encPair encBranchState (encPair encBool encBool)
  have hst : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1) eP encBranchState :=
    fst _ _
  have hok : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1.1) eP encBool :=
    (fst _ _).comp hst
  have hE : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1.2.1)
      eP (encList MaxCut.encWeightedEdge) :=
    (fst _ _).comp ((snd _ _).comp hst)
  have hX : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1.2.2)
      eP (encList encRawCrossing) :=
    (snd _ _).comp ((snd _ _).comp hst)
  have hb0 : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.2.1) eP encBool :=
    (fst _ _).comp (snd _ _)
  have hb1 : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.2.2) eP encBool :=
    (snd _ _).comp (snd _ _)
  have hempty : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1.2.2.isEmpty)
      eP encBool := (listIsEmpty' encRawCrossing).comp hX
  have hhd : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦ p.1.2.2.headD ⟨0, 0, 0, 0⟩) eP encRawCrossing :=
    listHeadDWithInput hX (const (⟨0, 0, 0, 0⟩ : RawCrossing))
  have htl : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.1.2.2.drop 1)
      eP (encList encRawCrossing) := listDropWithInput hX (const 1)
  have hχw := poly_raw_w hhd
  have hχy := poly_raw_y hhd
  have hχz := poly_raw_z hhd
  have hbr0 : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦
        (p.1.1, (contractEdgeList p.1.2.1 (p.1.2.2.headD ⟨0, 0, 0, 0⟩).w
            (p.1.2.2.headD ⟨0, 0, 0, 0⟩).y,
          updateCrossingsList p.1.2.1 (p.1.2.2.drop 1) (p.1.2.2.headD ⟨0, 0, 0, 0⟩).w
            (p.1.2.2.headD ⟨0, 0, 0, 0⟩).y))) eP encBranchState :=
    hok.prod ((poly_contractEdgeList hE hχw hχy).prod (poly_updateCrossingsList hE htl hχw hχy))
  have hbr1 : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦
        (p.1.1, (contractEdgeList p.1.2.1 (p.1.2.2.headD ⟨0, 0, 0, 0⟩).y
            (p.1.2.2.headD ⟨0, 0, 0, 0⟩).z,
          updateCrossingsList p.1.2.1 (p.1.2.2.drop 1) (p.1.2.2.headD ⟨0, 0, 0, 0⟩).y
            (p.1.2.2.headD ⟨0, 0, 0, 0⟩).z))) eP encBranchState :=
    hok.prod ((poly_contractEdgeList hE hχy hχz).prod (poly_updateCrossingsList hE htl hχy hχz))
  have hfilt : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦
        (p.1.2.2.drop 1).filter fun c ↦ !sameCrossingBool c (p.1.2.2.headD ⟨0, 0, 0, 0⟩))
      eP (encList encRawCrossing) := by
    refine filterWithInput htl ?_
    have h1 := fst eP encRawCrossing
    have h2 := snd eP encRawCrossing
    have hs := poly_sameCrossingBool h2 (hhd.comp h1)
    fun_prop
  have hbr2 : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦
        (p.1.1, (deleteEdgeList p.1.2.1 (p.1.2.2.headD ⟨0, 0, 0, 0⟩).w
            (p.1.2.2.headD ⟨0, 0, 0, 0⟩).z,
          (p.1.2.2.drop 1).filter fun c ↦ !sameCrossingBool c (p.1.2.2.headD ⟨0, 0, 0, 0⟩))))
      eP encBranchState :=
    hok.prod ((poly_deleteEdgeList hE hχw hχz).prod hfilt)
  have hbr3 : ComputableInPolyTime
      (fun p : BranchState × (Bool × Bool) ↦ (false, (p.1.2.1, p.1.2.2.drop 1)))
      eP encBranchState :=
    (const false).prod (hE.prod htl)
  have hc0 : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ !p.2.1 && !p.2.2)
      eP encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ !p.2.1 && p.2.2)
      eP encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : BranchState × (Bool × Bool) ↦ p.2.1 && !p.2.2)
      eP encBool := by fun_prop
  have hcomb := hempty.ite hst (hc0.ite hbr0 (hc1.ite hbr1 (hc2.ite hbr2 hbr3)))
  refine hcomb.of_enc_eq fun p ↦ ?_
  rcases p with ⟨⟨ok, E, X⟩, b0, b1⟩
  cases X with
  | nil => rfl
  | cons χ rest =>
    simp [branchStep_cons]

private theorem computableInPolyTime_branchChoices :
    ComputableInPolyTime
      (fun p : OnePlanarMaxCutInstance × ℕ ↦ branchChoices p.1.crossings.length p.2)
      (encPair encOnePlanarMaxCut encNat) (encList (encPair encBool encBool)) := by
  let eIn := encPair encOnePlanarMaxCut encNat
  have hlen : ComputableInPolyTime
      (fun p : OnePlanarMaxCutInstance × ℕ ↦ p.1.crossings.length) eIn encUnary :=
    (ComputableInPolyTime.length_list encRawCrossing).comp (poly_inst_crossings (fst _ _))
  have hr : ComputableInPolyTime (fun p : OnePlanarMaxCutInstance × ℕ ↦ encNat p.2)
      eIn encBits :=
    (of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ ↦ rfl).comp (snd _ _)
  have heq : (fun p : OnePlanarMaxCutInstance × ℕ ↦ branchChoices p.1.crossings.length p.2) =
      fun p ↦ (List.range p.1.crossings.length).map fun j ↦
        ((encNat p.2).getD (j + j) false, (encNat p.2).getD (j + j + 1) false) := by
    funext p
    simp only [branchChoices_eq_map]
    congr 1 with j : 1
    have h2 : 2 * j = j + j := by omega
    rw [h2, Nat.testBit_eq_inth, Nat.testBit_eq_inth]
    rfl
  rw [heq]
  refine mapWithInput (range.comp hlen) ?_
  have h1 := fst eIn encUnary
  have h2 := snd eIn encUnary
  have h2j : ComputableInPolyTime (fun s : (OnePlanarMaxCutInstance × ℕ) × ℕ ↦ s.2 + s.2)
      (encPair eIn encUnary) encUnary := unary_add.comp (h2.prod h2)
  have h2j1 : ComputableInPolyTime (fun s : (OnePlanarMaxCutInstance × ℕ) × ℕ ↦ s.2 + s.2 + 1)
      (encPair eIn encUnary) encUnary := unary_add.comp (h2j.prod (const 1))
  exact (bitsGetDWithInput (hr.comp h1) h2j false).prod
    (bitsGetDWithInput (hr.comp h1) h2j1 false)

private theorem length_encRawCrossing (χ : RawCrossing) :
    (encRawCrossing χ).length =
      (encPair encNat (encPair encNat (encPair encNat encNat))
        (χ.v, (χ.y, (χ.w, χ.z)))).length :=
  rfl

private theorem length_encOnePlanarMaxCut (x : OnePlanarMaxCutInstance) :
    (encOnePlanarMaxCut x).length =
      (encPair (encList MaxCut.encWeightedEdge) (encPair (encList encRawCrossing) encNat)
        (x.edges, (x.crossings, x.bound))).length :=
  rfl

private theorem length_encNat_le_of_mem_edges {x : OnePlanarMaxCutInstance}
    {e : MaxCut.WeightedEdge} (he : e ∈ x.edges) :
    (encNat e.u).length ≤ (encOnePlanarMaxCut x).length ∧
      (encNat e.v).length ≤ (encOnePlanarMaxCut x).length ∧
      (encNat e.weight).length ≤ (encOnePlanarMaxCut x).length := by
  have hlist :
      (MaxCut.encWeightedEdge e).length ≤ (encList MaxCut.encWeightedEdge x.edges).length :=
    length_le_encList_of_mem MaxCut.encWeightedEdge he
  have hpair : (encList MaxCut.encWeightedEdge x.edges).length ≤ (encOnePlanarMaxCut x).length := by
    simp only [length_encOnePlanarMaxCut, length_encPair]
    omega
  have hu := MaxCut.encWeightedEdge_u_length_le e
  have hv := MaxCut.encWeightedEdge_v_length_le e
  have hw := MaxCut.encWeightedEdge_weight_length_le e
  omega

private theorem length_encNat_le_of_mem_crossings {x : OnePlanarMaxCutInstance}
    {χ : RawCrossing} (hχ : χ ∈ x.crossings) :
    (encNat χ.v).length ≤ (encOnePlanarMaxCut x).length ∧
      (encNat χ.y).length ≤ (encOnePlanarMaxCut x).length ∧
      (encNat χ.w).length ≤ (encOnePlanarMaxCut x).length ∧
      (encNat χ.z).length ≤ (encOnePlanarMaxCut x).length := by
  have hlist : (encRawCrossing χ).length ≤ (encList encRawCrossing x.crossings).length :=
    length_le_encList_of_mem encRawCrossing hχ
  have hpair : (encList encRawCrossing x.crossings).length ≤ (encOnePlanarMaxCut x).length := by
    simp only [length_encOnePlanarMaxCut, length_encPair]
    omega
  have hfields : (encNat χ.v).length ≤ (encRawCrossing χ).length ∧
      (encNat χ.y).length ≤ (encRawCrossing χ).length ∧
      (encNat χ.w).length ≤ (encRawCrossing χ).length ∧
      (encNat χ.z).length ≤ (encRawCrossing χ).length := by
    simp only [length_encRawCrossing, length_encPair]
    omega
  omega

private theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (B : ℕ) (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hB a (by simp)
    have hl := ih fun b hb ↦ hB b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Computing the branching leaf `branchLeaf x r` is polynomial-time on a multi-tape Turing
machine. -/
theorem computableInPolyTime_branchLeaf :
    ComputableInPolyTime (fun p : OnePlanarMaxCutInstance × ℕ ↦ branchLeaf p.1 p.2)
      (encPair encOnePlanarMaxCut encNat) (encPair encBool encMaxCut) := by
  let eIn := encPair encOnePlanarMaxCut encNat
  let inv (p : OnePlanarMaxCutInstance × ℕ) (_ : List (Bool × Bool)) (st : BranchState) : Prop :=
    let L := (encOnePlanarMaxCut p.1).length
    st.2.1.length ≤ p.1.edges.length ∧
      st.2.2.length ≤ p.1.crossings.length ∧
      (∀ e ∈ st.2.1, (encNat e.u).length ≤ L ∧ (encNat e.v).length ≤ L ∧
        (encNat e.weight).length ≤ L) ∧
      (∀ χ ∈ st.2.2, (encNat χ.v).length ≤ L ∧ (encNat χ.y).length ≤ L ∧
        (encNat χ.w).length ≤ L ∧ (encNat χ.z).length ≤ L)
  have hinit : ComputableInPolyTime
      (fun p : OnePlanarMaxCutInstance × ℕ ↦ (true, (p.1.edges, p.1.crossings)))
      eIn encBranchState :=
    (const true).prod ((poly_inst_edges (fst _ _)).prod (poly_inst_crossings (fst _ _)))
  have hbase : ∀ p : OnePlanarMaxCutInstance × ℕ, inv p [] (true, (p.1.edges, p.1.crossings)) := by
    intro p
    exact ⟨le_rfl, le_rfl, fun e he ↦ length_encNat_le_of_mem_edges he,
      fun χ hχ ↦ length_encNat_le_of_mem_crossings hχ⟩
  have hpres : ∀ (p : OnePlanarMaxCutInstance × ℕ) (consumed : List (Bool × Bool))
      (st : BranchState) (c : Bool × Bool),
      consumed ++ [c] <+: branchChoices p.1.crossings.length p.2 →
      inv p consumed st → inv p (consumed ++ [c]) (branchStep st c) := by
    intro p consumed st c _ ⟨hElen, hXlen, hEb, hXb⟩
    rcases st with ⟨ok, E, X⟩
    cases X with
    | nil => exact ⟨hElen, hXlen, hEb, hXb⟩
    | cons χ₀ rest =>
      have hχ₀b := hXb χ₀ (by simp)
      have hrest_b : ∀ χ ∈ rest, (encNat χ.v).length ≤ (encOnePlanarMaxCut p.1).length ∧
          (encNat χ.y).length ≤ (encOnePlanarMaxCut p.1).length ∧
          (encNat χ.w).length ≤ (encOnePlanarMaxCut p.1).length ∧
          (encNat χ.z).length ≤ (encOnePlanarMaxCut p.1).length :=
        fun χ hχ ↦ hXb χ (List.mem_cons_of_mem χ₀ hχ)
      have hcontract_inv : ∀ {a b : ℕ}, (encNat a).length ≤ (encOnePlanarMaxCut p.1).length →
          inv p (consumed ++ [c])
            (ok, (contractEdgeList E a b, updateCrossingsList E rest a b)) := by
        intro a b ha
        refine ⟨by rw [length_contractEdgeList]; exact hElen, ?_, ?_, ?_⟩
        · calc
            (updateCrossingsList E rest a b).length ≤ rest.length :=
              length_updateCrossingsList_le E rest a b
            _ ≤ (χ₀ :: rest).length := Nat.le_succ _
            _ ≤ p.1.crossings.length := hXlen
        · intro e he
          rw [contractEdgeList_eq_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          obtain ⟨hu, hv, hw⟩ := hEb e₀ he₀
          exact ⟨by split_ifs <;> assumption, by split_ifs <;> assumption, hw⟩
        · intro χ hχ
          rw [updateCrossingsList_eq_map_filter] at hχ
          obtain ⟨χ₁, hχ₁f, rfl⟩ := List.mem_map.mp hχ
          obtain ⟨hv, hy, hw, hz⟩ := hrest_b χ₁ (List.mem_filter.mp hχ₁f).1
          exact ⟨by rw [relabelCrossing_v]; split_ifs <;> assumption,
            by rw [relabelCrossing_y]; split_ifs <;> assumption,
            by rw [relabelCrossing_w]; split_ifs <;> assumption,
            by rw [relabelCrossing_z]; split_ifs <;> assumption⟩
      rcases c with ⟨b0, b1⟩
      cases b0 <;> cases b1
      · simp only [branchStep_cons, Bool.not_false, Bool.and_self, ↓reduceIte]
        exact hcontract_inv hχ₀b.2.2.1
      · simp only [branchStep_cons, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte]
        exact hcontract_inv hχ₀b.2.1
      · simp only [branchStep_cons, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [deleteEdgeList_eq_filter]; exact (List.length_filter_le _ _).trans hElen,
          ((List.length_filter_le _ _).trans (Nat.le_succ _)).trans hXlen,
          fun e he ↦ by rw [deleteEdgeList_eq_filter] at he; exact hEb e (List.mem_filter.mp he).1,
          fun χ hχ ↦ hrest_b χ (List.mem_filter.mp hχ).1⟩
      · simp only [branchStep_cons, Bool.not_true, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨hElen, (Nat.le_succ _).trans hXlen, hEb, hrest_b⟩
  let size : OnePlanarMaxCutInstance × ℕ → ℕ :=
    fun p ↦ 100 * ((eIn p).length + 1) ^ 2 + 100
  have hsize : PolyBounded (fun p ↦ (eIn p).length) size :=
    ((PolyBounded.const 100).mul ((PolyBounded.self.add (.const 1)).pow 2)).add (.const 100)
  have hbound : ∀ (p : OnePlanarMaxCutInstance × ℕ) (consumed : List (Bool × Bool))
      (st : BranchState),
      consumed <+: branchChoices p.1.crossings.length p.2 → inv p consumed st →
      (encBranchState st).length ≤ size p := by
    intro p _ st _ ⟨hElen, hXlen, hEb, hXb⟩
    set L := (encOnePlanarMaxCut p.1).length
    have hL_le : L ≤ (eIn p).length := by
      simp only [eIn, L, length_encPair]; omega
    have hE_len_L : p.1.edges.length ≤ L := by
      have h1 := length_le_length_encList MaxCut.encWeightedEdge p.1.edges
      have h2 : (encList MaxCut.encWeightedEdge p.1.edges).length ≤ L := by
        simp only [L, length_encOnePlanarMaxCut, length_encPair]
        omega
      omega
    have hX_len_L : p.1.crossings.length ≤ L := by
      have h1 := length_le_length_encList encRawCrossing p.1.crossings
      have h2 : (encList encRawCrossing p.1.crossings).length ≤ L := by
        simp only [L, length_encOnePlanarMaxCut, length_encPair]
        omega
      omega
    have hencE : (encList MaxCut.encWeightedEdge st.2.1).length ≤ L * (12 * L + 9) := by
      have h1 := length_encList_le_of_forall MaxCut.encWeightedEdge st.2.1 (6 * L + 4) fun e he ↦ by
        obtain ⟨hu, hv, hw⟩ := hEb e he
        simp only [MaxCut.encWeightedEdge_apply, MaxCut.encWeightedEdgeFields, length_encPair]
        omega
      have h2 : 2 * (6 * L + 4) + 1 = 12 * L + 9 := by omega
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul_right (12 * L + 9) (hElen.trans hE_len_L))
    have hencX : (encList encRawCrossing st.2.2).length ≤ L * (28 * L + 29) := by
      have h1 := length_encList_le_of_forall encRawCrossing st.2.2 (14 * L + 14) fun χ hχ ↦ by
        obtain ⟨hv, hy, hw, hz⟩ := hXb χ hχ
        simp only [length_encRawCrossing, length_encPair]
        omega
      have h2 : 2 * (14 * L + 14) + 1 = 28 * L + 29 := by omega
      rw [h2] at h1
      exact h1.trans (Nat.mul_le_mul_right (28 * L + 29) (hXlen.trans hX_len_L))
    have hst_len : (encBranchState st).length ≤
        2 * (encList MaxCut.encWeightedEdge st.2.1).length +
          (encList encRawCrossing st.2.2).length + 6 :=
      length_encBranchState_le st
    have hsq : L * (12 * L + 9) + L * (12 * L + 9) + L * (28 * L + 29) + 6 ≤
        100 * (L + 1) ^ 2 + 100 := by
      nlinarith
    have hmono : 100 * (L + 1) ^ 2 + 100 ≤ size p := by
      dsimp only [size]
      have : (L + 1) ^ 2 ≤ ((eIn p).length + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hL_le 1) 2
      omega
    omega
  have hfold := (foldl_spec computableInPolyTime_branchChoices hinit computableInPolyTime_branchStep
    inv hbase hpres hsize hbound).1
  have hok_out : ComputableInPolyTime (fun p : OnePlanarMaxCutInstance × ℕ ↦ (branchLeaf p.1 p.2).1)
      eIn encBool :=
    ((fst encBool (encPair (encList MaxCut.encWeightedEdge)
      (encList encRawCrossing))).comp hfold).of_enc_eq fun _ ↦ rfl
  have hE_out : ComputableInPolyTime
      (fun p : OnePlanarMaxCutInstance × ℕ ↦ (branchLeaf p.1 p.2).2.edges)
      eIn (encList MaxCut.encWeightedEdge) :=
    ((fst (encList MaxCut.encWeightedEdge) (encList encRawCrossing)).comp
      ((snd encBool (encPair (encList MaxCut.encWeightedEdge)
        (encList encRawCrossing))).comp hfold)).of_enc_eq fun _ ↦ rfl
  have hb_out : ComputableInPolyTime
      (fun p : OnePlanarMaxCutInstance × ℕ ↦ (branchLeaf p.1 p.2).2.bound) eIn encNat :=
    poly_inst_bound (fst _ _)
  exact hok_out.prod (encMaxCut_mk_polyTime hE_out hb_out)

end PolyTimeBranchLeaf

/-- **Theorem 3 (`\label{theo:fpt}`, machine-level `Cslib.Complexity.FPT`)**:
assuming planar weighted Max-Cut belongs to `Cslib.Complexity.PromiseP encMaxCut` (e.g., via
Shih–Wu–Kuo 1990 or Liers–Pardella 2009), embedded `1`-planar weighted Max-Cut
(`OnePlanarMaxCutPromise`) belongs to
`Cslib.Complexity.promiseClass (Cslib.Complexity.FPT encOnePlanarMaxCut numCrossings)`
(decidable within `DecidableInExpTime` exponent `2`, i.e. `O(4^k * poly(|x|))` on a multi-tape
Turing machine). -/
theorem theorem3_fpt_of_planar_mem_PromiseP
    (hplanar : PlanarMaxCutPromise ∈ PromiseP encMaxCut) :
    OnePlanarMaxCutPromise ∈
      promiseClass (FPT encOnePlanarMaxCut OnePlanarMaxCutInstance.numCrossings) := by
  obtain ⟨g, hg_poly, hg_yes, hg_no⟩ := mem_PromiseP_iff.mp hplanar
  let B : Set (Bool × MaxCutInstance) := {q | (q.1 && g q.2) = true}
  have hB_poly : ComputableInPolyTime (fun q : Bool × MaxCutInstance ↦ q.1 && g q.2)
      (encPair encBool encMaxCut) encBool := by
    have h1 := ComputableInPolyTime.fst encBool encMaxCut
    have h2 := hg_poly.comp (ComputableInPolyTime.snd encBool encMaxCut)
    exact ComputableInPolyTime.bool_and' h1 h2
  have hB_exp : DecidableInExpTime B (encPair encBool encMaxCut) (fun _ ↦ 0) 0 :=
    .of_computableInPolyTime hB_poly (fun _ ↦ Iff.rfl)
  let ν : OnePlanarMaxCutInstance → ℕ := fun x ↦ 2 * x.crossings.length
  have hν_poly : ComputableInPolyTime ν encOnePlanarMaxCut encUnary := by
    have hlen : ComputableInPolyTime
        (fun x : OnePlanarMaxCutInstance ↦ x.crossings.length) encOnePlanarMaxCut encUnary :=
      (ComputableInPolyTime.length_list encRawCrossing).comp
        (poly_inst_crossings ComputableInPolyTime.id')
    have heq : ν = fun x ↦ x.crossings.length + x.crossings.length := by
      funext x; simp only [ν]; omega
    rw [heq]
    exact ComputableInPolyTime.unary_add.comp (hlen.prod hlen)
  let A : Set OnePlanarMaxCutInstance :=
    {x | ∃ r < 2 ^ ν x, branchLeaf x r ∈ B}
  have hA_fpt : A ∈ FPT encOnePlanarMaxCut OnePlanarMaxCutInstance.numCrossings := by
    have h2 : DecidableInExpTime A encOnePlanarMaxCut (fun x ↦ 2 * x.numCrossings) 1 := by
      have hA_exp2 := DecidableInExpTime.of_exhaustiveSearch (A := A)
        (μA := fun x : OnePlanarMaxCutInstance ↦ 2 * x.numCrossings)
        computableInPolyTime_branchLeaf hν_poly (fun _ ↦ Iff.rfl) (c := 0)
        (fun _ _ ↦ Nat.zero_le _) (M := 1) (K := 0)
        (fun x ↦ by simp [ν, OnePlanarMaxCutInstance.numCrossings_eq]) le_rfl hB_exp
      simpa using hA_exp2
    have hFPT2 : A ∈ FPT encOnePlanarMaxCut (fun x ↦ 2 * x.numCrossings) := h2.mem_FPT
    exact FPT_subset_FPT_of_le_comp (h := fun k ↦ 2 * k) (fun _ ↦ le_rfl) hFPT2
  refine ⟨A, hA_fpt, ?_, ?_⟩
  · intro x hx
    obtain ⟨hval, hmem⟩ := mem_onePlanarMaxCutPromise_yes.mp hx
    obtain ⟨r, hr, hok, hleaf_mem⟩ := (mem_MaxCut_iff_exists_branchLeaf x).mp hmem
    refine ⟨r, hr, ?_⟩
    have hpl := isPlanarMaxCutInstance_branchLeaf hval r hok
    have hgt : g (branchLeaf x r).2 = true :=
      hg_yes _ (mem_planarMaxCutPromise_yes.mpr ⟨hpl, hleaf_mem⟩)
    simp [B, hok, hgt]
  · refine Set.disjoint_left.mpr fun x hA hx ↦ ?_
    obtain ⟨hval, hnot⟩ := mem_onePlanarMaxCutPromise_no.mp hx
    obtain ⟨r, hr, hBmem⟩ := hA
    simp only [B, Set.mem_ofPred_eq, Bool.and_eq_true] at hBmem
    obtain ⟨hok, hgt⟩ := hBmem
    have hpl := isPlanarMaxCutInstance_branchLeaf hval r hok
    have hleaf_mem : (branchLeaf x r).2 ∈ MaxCut := by
      by_contra hleaf_not
      have hgf : g (branchLeaf x r).2 = false :=
        hg_no _ (mem_planarMaxCutPromise_no.mpr ⟨hpl, hleaf_not⟩)
      exact Bool.false_ne_true (hgf.symm.trans hgt)
    exact hnot ((mem_MaxCut_iff_exists_branchLeaf x).mpr ⟨r, hr, hok, hleaf_mem⟩)

/-! ### Non-Vacuity Witness for `OnePlanarMaxCutPromise` on `K₄` -/

/-- Concrete unit-weighted `K₄` instance with single crossing `{{0, 2}, {1, 3}}` and target bound
`bound`. -/
@[expose]
def rawK4Instance (bound : ℕ) : OnePlanarMaxCutInstance where
  edges := [⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩, ⟨1, 2, 1⟩, ⟨1, 3, 1⟩, ⟨2, 3, 1⟩]
  crossings := [⟨0, 2, 1, 3⟩]
  bound := bound

/-- **Joint non-vacuity witness for Theorem 3 (`OnePlanarMaxCutPromise`)**: `rawK4Instance 4` is a
valid yes-instance and `rawK4Instance 5` is a valid no-instance of `OnePlanarMaxCutPromise`, with
`numCrossings = 1`. -/
theorem onePlanarMaxCutPromise_nonvacuity_k4 :
    (rawK4Instance 4).numCrossings = 1 ∧
      rawK4Instance 4 ∈ OnePlanarMaxCutPromise.yes ∧
      rawK4Instance 5 ∈ OnePlanarMaxCutPromise.no := by
  have hvalid : ∀ b : ℕ, IsValidOnePlanarInstance (rawK4Instance b) := by
    intro b
    classical
    let V : Finset ℕ := {0, 1, 2, 3}
    let eqv : Fin 4 ≃ V :=
      { toFun := fun i ↦ ⟨i.val, by fin_cases i <;> decide⟩
        invFun := fun x ↦ ⟨x.1, by
          have hx := x.2
          simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h <;> omega⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> rfl }
    let hiso : SimpleGraph.completeGraph (Fin 4) ≃g edgeListFinGraph V (rawK4Instance b).edges :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [eqv, edgeListFinGraph_adj_iff, edgeListGraph_adj_iff, rawK4Instance] }
    have hiso_adj : ∀ i j : Fin 4,
        (edgeListFinGraph V (rawK4Instance b).edges).Adj (eqv i) (eqv j) ↔
          (SimpleGraph.completeGraph (Fin 4)).Adj i j := fun i j ↦ hiso.map_rel_iff'
    let X : Finset (Sym2 (Sym2 V)) :=
      onePlanarEmbedding_completeGraph_fin4.crossings.image (Sym2.map (Sym2.map eqv))
    have hinj : Function.Injective (Sym2.map (Sym2.map eqv)) :=
      Sym2.map.injective (Sym2.map.injective eqv.injective)
    have hX_eq : X = {s(s(eqv 0, eqv 2), s(eqv 1, eqv 3))} := by
      simp [X, onePlanarEmbedding_completeGraph_fin4_crossings]
    have hvalX : IsOnePlanarCrossingSet (edgeListFinGraph V (rawK4Instance b).edges) X := by
      rw [isOnePlanarCrossingSet_iff]
      refine ⟨fun χ hχ ↦ ?_, fun χ₁ h₁ χ₂ h₂ _ _ _ ↦ ?_⟩
      · rw [hX_eq, Finset.mem_singleton] at hχ; subst hχ
        refine isCrossingPair_iff.mpr ⟨s(eqv 0, eqv 2), s(eqv 1, eqv 3), rfl,
          (hiso_adj 0 2).mpr (by decide), (hiso_adj 1 3).mpr (by decide), ?_⟩
        rintro ⟨x, hx⟩ ⟨h1, h2⟩
        simp only [Sym2.mem_iff, eqv, Equiv.coe_fn_mk, Subtype.mk.injEq] at h1 h2
        omega
      · rw [hX_eq, Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm
    have hpiso : planarization (SimpleGraph.completeGraph (Fin 4))
        onePlanarEmbedding_completeGraph_fin4.crossings ≃g
        planarization (edgeListFinGraph V (rawK4Instance b).edges) X :=
      { toEquiv := Equiv.sumCongr eqv
          { toFun := fun p ↦ ⟨p.1.map (Sym2.map eqv), Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
            invFun := fun q ↦
              let h := Finset.mem_image.mp q.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := fun p ↦ by
              dsimp only
              have h := (Finset.mem_image (s := onePlanarEmbedding_completeGraph_fin4.crossings)
                (f := Sym2.map (Sym2.map eqv))).mp (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)
              exact Subtype.ext (hinj h.choose_spec.2)
            right_inv := fun q ↦ by
              dsimp only
              have h := Finset.mem_image.mp q.2
              exact Subtype.ext h.choose_spec.2 }
        map_rel_iff' := by
          intro x y
          cases x with
          | inl u₁ =>
            cases y with
            | inl u₂ =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl, planarization_adj_inl_inl]
              constructor
              · rintro ⟨hadj, hnot⟩
                refine ⟨(hiso_adj u₁ u₂).mp hadj, fun p hp hm ↦ ?_⟩
                exact hnot _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
                  (Sym2.mem_map.mpr ⟨s(u₁, u₂), hm, rfl⟩)
              · rintro ⟨hadj, hnot⟩
                refine ⟨(hiso_adj u₁ u₂).mpr hadj, fun q hq hm ↦ ?_⟩
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
                obtain ⟨e, hep, heq⟩ := Sym2.mem_map.mp hm
                have he : e = s(u₁, u₂) := (Sym2.map.injective eqv.injective) heq
                exact hnot p hp (he ▸ hep)
            | inr p₂ =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, planarization_adj_inl_inr]
              constructor
              · rintro ⟨e', he', hu'⟩
                obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
                obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
                exact ⟨e, he, eqv.injective hxEq ▸ hx⟩
              · rintro ⟨e, he, hu⟩
                exact ⟨e.map eqv, Sym2.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u₁, hu, rfl⟩⟩
          | inr p₁ =>
            cases y with
            | inl u₂ =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, planarization_adj_inr_inl]
              constructor
              · rintro ⟨e', he', hu'⟩
                obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
                obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
                exact ⟨e, he, eqv.injective hxEq ▸ hx⟩
              · rintro ⟨e, he, hu⟩
                exact ⟨e.map eqv, Sym2.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u₂, hu, rfl⟩⟩
            | inr _ => simp [planarization_adj_inr_inr] }
    let Eemb : OnePlanarEmbedding (edgeListFinGraph V (rawK4Instance b).edges) :=
      ⟨X, hvalX, (SimpleGraph.Iso.isTopologicallyPlanar_iff hpiso).mp
        onePlanarEmbedding_completeGraph_fin4.planar_planarization⟩
    rw [isValidOnePlanarInstance_iff]
    refine ⟨V, Eemb, ?_, ?_, ?_⟩
    · intro e he
      simp only [rawK4Instance, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro χ hχ
      simp only [rawK4Instance, List.mem_cons, List.not_mem_nil, or_false] at hχ
      subst hχ
      exact ⟨by decide, by decide, by decide, by decide, by simp [Eemb, hX_eq, eqv]⟩
    · intro p hp
      simp only [Eemb, hX_eq, Finset.mem_singleton] at hp
      subst hp
      exact ⟨⟨0, 2, 1, 3⟩, by simp [rawK4Instance], by decide, by decide, by decide, by decide, rfl⟩
  have hyes : (rawK4Instance 4).toMaxCutInstance ∈ MaxCut :=
    ⟨{0, 1}, by decide⟩
  have hno : (rawK4Instance 5).toMaxCutInstance ∉ MaxCut := by
    rintro ⟨S, hS⟩
    have hle4 : ∀ b0 b1 b2 b3 : Bool,
        MaxCut.cutWeight (rawK4Instance 5).edges
          (fun v ↦ if v = 0 then b0 else if v = 1 then b1 else if v = 2 then b2 else b3) ≤ 4 := by
      decide
    have hcongr : MaxCut.cutWeight (rawK4Instance 5).edges (fun v ↦ decide (v ∈ S)) =
        MaxCut.cutWeight (rawK4Instance 5).edges
          (fun v ↦ if v = 0 then decide (0 ∈ S) else if v = 1 then decide (1 ∈ S)
            else if v = 2 then decide (2 ∈ S) else decide (3 ∈ S)) :=
      MaxCut.cutWeight_congr fun u hu ↦ by
        have hlt : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
          simp only [MaxCut.endpoints, rawK4Instance, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          omega
        rcases hlt with rfl | rfl | rfl | rfl <;> simp
    have h4 := hle4 (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))
    rw [OnePlanarMaxCutInstance.toMaxCutInstance_edges,
      OnePlanarMaxCutInstance.toMaxCutInstance_bound] at hS
    rw [hcongr] at hS
    have hbound : (rawK4Instance 5).bound = 5 := rfl
    rw [hbound] at hS
    omega
  exact ⟨rfl, mem_onePlanarMaxCutPromise_yes.mpr ⟨hvalid 4, hyes⟩,
    mem_onePlanarMaxCutPromise_no.mpr ⟨hvalid 5, hno⟩⟩

end Papers.arxiv_1803_10983
