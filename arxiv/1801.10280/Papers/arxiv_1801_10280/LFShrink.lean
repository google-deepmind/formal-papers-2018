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

public import Papers.arxiv_1801_10280.EffParacompactness

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import Papers.arxiv_1801_10280.SeparationT4
import TauCeti.Computability.RE

/-!
# Locally Finite Open Shrinking (Proposition 1 and Corollary 2)

This module formalizes the Section 3 locally finite open shrinking operations from Robert Kenny,
*"Dugundji systems and a retract characterization of effective zero-dimensionality"*
(`arXiv:1801.10280v5`):

- Proposition 1 (`lfShrinkExtendedOp`, `isComputableProblem_lfShrinkExtendedOp`).
- Corollary 2 (`lfShrinkOp`, `isComputableProblem_lfShrinkOp`), together with shared
  classical helpers `effParacProblem_nonempty` and `exists_shiftBallData`.

## Source correspondence

- `short5crev2.tex`, Section 3:
  - Proposition 1 (L1227–1353): `lfShrinkExtendedOp`,
    `isComputableProblem_lfShrinkExtendedOp`.
  - Corollary 2 (L1355–1381): `lfShrinkOp`, `isComputableProblem_lfShrinkOp`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Proposition 1: Extended locally finite shrinking (L1227–1353) -/

section LFShrink

/-- Extended locally finite open shrinking problem `L''` (Proposition 1, L1239–1246):
given `(U_i)_i`, produce `((W_i)_i, (V_i)_i)` with `(V_i)_i ∈ LF'_{Σ⁰₁(X)}` and
`V_i ⊆ Y \ W_i ⊆ U_i` where `Y = ⋃ i, V_i = ⋃ i, U_i`. -/
noncomputable def lfShrinkExtendedOp {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    Problem (ℕ → OpenSets X) ((ℕ → OpenSets X) × LF' IsOpen α) where
  ρX := (openSetRep α).seqRep
  ρY := (openSetRep α).seqRep.prod (lfRep2 (openSetRep α) α hEmpty)
  toMultifunction := ⟨fun U ↦ {WV | ∃ Y : OpenSets X,
    Y.1 = (⋃ i, (WV.2.1 i).1) ∧ Y.1 = (⋃ i, (U i).1) ∧
    ∀ i, (WV.2.1 i).1 ⊆ Y.1 \ (WV.1 i).1 ∧ Y.1 \ (WV.1 i).1 ⊆ (U i).1}⟩

/-- Definitional equality for `lfShrinkExtendedOp`. -/
theorem lfShrinkExtendedOp_def {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    lfShrinkExtendedOp α hEmpty =
      { ρX := (openSetRep α).seqRep
        ρY := (openSetRep α).seqRep.prod (lfRep2 (openSetRep α) α hEmpty)
        toMultifunction := ⟨fun U ↦ {WV | ∃ Y : OpenSets X,
          Y.1 = (⋃ i, (WV.2.1 i).1) ∧ Y.1 = (⋃ i, (U i).1) ∧
          ∀ i, (WV.2.1 i).1 ⊆ Y.1 \ (WV.1 i).1 ∧ Y.1 \ (WV.1 i).1 ⊆ (U i).1}⟩ } := by rfl

/-- Input representation of `lfShrinkExtendedOp`. -/
@[simp] theorem lfShrinkExtendedOp_ρX {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    (lfShrinkExtendedOp α hEmpty).ρX = (openSetRep α).seqRep := by rfl

/-- Output representation of `lfShrinkExtendedOp`. -/
@[simp] theorem lfShrinkExtendedOp_ρY {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (hEmpty : ∃ a₀ : ℕ, α a₀ = ∅) :
    (lfShrinkExtendedOp α hEmpty).ρY =
      (openSetRep α).seqRep.prod (lfRep2 (openSetRep α) α hEmpty) := by rfl

/-- Solution membership characterization for `lfShrinkExtendedOp`. -/
@[simp] theorem mem_lfShrinkExtendedOp_iff {X : Type*} [TopologicalSpace X]
    {α : BasisNumbering X} {hEmpty : ∃ a₀ : ℕ, α a₀ = ∅} {U : ℕ → OpenSets X}
    {WV : (ℕ → OpenSets X) × LF' IsOpen α} :
    WV ∈ (lfShrinkExtendedOp α hEmpty).toMultifunction U ↔
      ∃ Y : OpenSets X, Y.1 = (⋃ i, (WV.2.1 i).1) ∧ Y.1 = (⋃ i, (U i).1) ∧
        ∀ i, (WV.2.1 i).1 ⊆ Y.1 \ (WV.1 i).1 ∧ Y.1 \ (WV.1 i).1 ⊆ (U i).1 := Iff.rfl

/-- Classical witness that `effParacProblem α ⟨a₀, ha₀⟩` is total under `FormalInclAx3`. -/
theorem effParacProblem_nonempty {X : Type*} [TopologicalSpace X] (α : BasisNumbering X)
    (a₀ : ℕ) (ha₀ : α a₀ = ∅) (sqsubset : ℕ → ℕ → Prop)
    (hForm : IsFormalInclusion α α sqsubset) (hAx3 : FormalInclAx3 α α sqsubset)
    (αHat : ℕ → ClosedSets X) (hαHat_zero : (αHat a₀).1 = ∅)
    (hsub_hat : ∀ a, α a ⊆ (αHat a).1) (hhat_sub : ∀ ⦃a b⦄, sqsubset a b → (αHat a).1 ⊆ α b)
    (U : ℕ → OpenSets X) :
    ((effParacProblem α ⟨a₀, ha₀⟩).toMultifunction U).Nonempty := by
  classical
  let P : ℕ → Prop := fun j ↦
    sqsubset j.unpair.1 j.unpair.2.unpair.1 ∧
      (αHat j.unpair.2.unpair.1).1 ⊆ (U j.unpair.2.unpair.2).1
  let aSeq : ℕ → ℕ := fun j ↦ if P j then j.unpair.1 else a₀
  let bSeq : ℕ → ℕ := fun j ↦ if P j then j.unpair.2.unpair.1 else a₀
  let eSeq : ℕ → ℕ := fun j ↦ if P j then j.unpair.2.unpair.2 else 0
  have hhat_sub_b : ∀ j, (αHat (aSeq j)).1 ⊆ α (bSeq j) := fun j ↦ by
    dsimp only [aSeq, bSeq]; split_ifs with h
    · exact hhat_sub h.1
    · rw [hαHat_zero]; simp
  have hsub_U : ∀ j, (αHat (bSeq j)).1 ⊆ (U (eSeq j)).1 := fun j ↦ by
    dsimp only [bSeq, eSeq]; split_ifs with h
    · exact h.2
    · rw [hαHat_zero]; simp
  let G : ℕ → OpenSets X := fun j ↦ ⟨α (bSeq j) \ ⋃ r ∈ Finset.range j, (αHat (aSeq r)).1,
    (α.isOpen_apply (bSeq j)).sdiff (isClosed_biUnion_finset fun r _ ↦ (αHat (aSeq r)).2)⟩
  let F : ℕ → ClosedSets X := fun j ↦ ⟨(αHat (bSeq j)).1 \ ⋃ r ∈ Finset.range j, α (aSeq r),
    (αHat (bSeq j)).2.sdiff (isOpen_biUnion fun r _ ↦ α.isOpen_apply (aSeq r))⟩
  have hGF : ∀ j, (G j).1 ⊆ (F j).1 := fun j x ⟨hxb, hxn⟩ ↦
    ⟨hsub_hat (bSeq j) hxb, fun hxU ↦ hxn (Set.mem_iUnion₂.mpr (by
      obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxU; exact ⟨r, hr, hsub_hat (aSeq r) hxr⟩))⟩
  have hU_sub_a : (⋃ i, (U i).1) ⊆ ⋃ j, α (aSeq j) := by
    intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, ⟨c, rfl⟩, hxc, hcU⟩ :=
      α.isTopologicalBasis_range.exists_subset_of_mem_open hxi (U i).2
    obtain ⟨b, hxb, hbc⟩ := formalInclAx1_iff.mp hAx3.ax1 c x hxc
    obtain ⟨a, hxa, hab⟩ := formalInclAx1_iff.mp hAx3.ax1 b x hxb
    let j := Nat.pair a (Nat.pair b i)
    have hPj : P j := by simp only [P, j, Nat.unpair_pair]; exact ⟨hab, (hhat_sub hbc).trans hcU⟩
    have haj : aSeq j = a := by simp [aSeq, j, hPj]
    exact Set.mem_iUnion.mpr ⟨j, haj ▸ hxa⟩
  have ha_sub_G : (⋃ j, α (aSeq j)) ⊆ ⋃ j, (G j).1 := by
    intro x hx; obtain ⟨j₀, hxj₀⟩ := Set.mem_iUnion.mp hx
    have hxb₀ : x ∈ α (bSeq j₀) := by
      dsimp only [aSeq, bSeq] at hxj₀ ⊢
      by_cases h : P j₀ <;> simp only [h, ↓reduceIte] at hxj₀ ⊢
      · exact isFormalInclusion_iff.mp hForm h.1 hxj₀
      · rw [ha₀] at hxj₀; exact hxj₀.elim
    have hex : ∃ j, x ∈ α (bSeq j) := ⟨j₀, hxb₀⟩
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hxU ↦ ?_⟩
    obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxU
    exact Nat.find_min hex (Finset.mem_range.mp hr) (hhat_sub_b r hxr)
  have hG_eq_U : (⋃ j, (G j).1) = ⋃ i, (U i).1 := Set.Subset.antisymm (fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨eSeq j, hsub_U j (hGF j hxj).1⟩)
    (hU_sub_a.trans ha_sub_G)
  have hF_eq_U : (⋃ j, (F j).1) = ⋃ i, (U i).1 := Set.Subset.antisymm (fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨eSeq j, hsub_U j hxj.1⟩)
    (hG_eq_U.symm.subset.trans fun _ hx ↦ by
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨j, hGF j hxj⟩)
  have hF_lf : IsLFInUnion α (fun j ↦ (F j).1) := by
    rw [isLFInUnion_def]; intro x j hxj
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp (hU_sub_a (hF_eq_U ▸ Set.mem_iUnion.mpr ⟨j, hxj⟩))
    refine ⟨aSeq r, Finset.range (r + 1), hxr, fun m ⟨y, hym, hyr⟩ ↦ Finset.mem_range.mpr ?_⟩
    by_contra hnot; exact hym.2 (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hyr⟩)
  rw [effParacProblem_def]
  exact ⟨(G, ⟨F, hF_lf, hF_eq_U ▸ isOpen_iUnion fun i ↦ (U i).2⟩, eSeq),
    fun j ↦ ⟨hGF j, Set.sdiff_subset.trans (hsub_U j)⟩, hG_eq_U⟩

private lemma imgMask_congr {r : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ Finset.equivBitIndices r, f i = g i) : imgMask r f = imgMask r g :=
  Finset.equivBitIndices.injective (by
    rw [equivBitIndices_imgMask, equivBitIndices_imgMask]
    exact Finset.image_congr h)

private def listMax (l : List ℕ) : ℕ := List.recOn l 0 fun a _ ih ↦ max a ih

private lemma le_listMax_getD {l : List ℕ} (t : ℕ) : l.getD t 0 ≤ listMax l := by
  induction l generalizing t with
  | nil => simp [listMax]
  | cons a l ih =>
    cases t with
    | zero => simp [listMax]
    | succ t => simpa [listMax] using (ih t).trans (le_max_right _ _)

private lemma primrec_listMax : Primrec listMax :=
  Primrec.list_rec Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂

private lemma natPair_lt_add_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  rw [Nat.pair]
  by_cases h : a < b
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; nlinarith
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; nlinarith

private def lfsIsList (pref : List ℕ) (rVal j : ℕ) : List ℕ :=
  (List.range (rVal + 1)).filter fun i ↦
    decide (i ∈ Finset.equivBitIndices rVal ∧ pref.getD (4 * i + 3) 0 = j)

private lemma mem_lfsIsList_iff {pref : List ℕ} {rVal j i : ℕ} :
    i ∈ lfsIsList pref rVal j ↔ i ∈ fsNat rVal ∧ pref.getD (4 * i + 3) 0 = j := by
  simp only [lfsIsList, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_fsNat_iff]
  exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨mem_equivBitIndices_lt_succ hi.1, hi⟩⟩

private lemma computable_lfsIsList {pref : List ℕ × ℕ → List ℕ} {rVal j : List ℕ × ℕ → ℕ}
    (hp : Computable pref) (hr : Computable rVal) (hj : Computable j) :
    Computable fun x ↦ lfsIsList (pref x) (rVal x) (j x) := by
  have hstep : Computable₂ fun (x : List ℕ × ℕ) (i : ℕ) ↦ decide
      (i ∈ Finset.equivBitIndices (rVal x) ∧ (pref x).getD (4 * i + 3) 0 = j x) := by
    have h1 := Primrec.mem_equivBitIndices.decide.to_comp.comp
      (hr.comp Computable.fst) Computable.snd
    have h2 := comp_eq (comp_getD (0 : ℕ) (hp.comp Computable.fst)
      (comp_add (comp_mul (Computable.const 4) Computable.snd) (Computable.const 3)))
      (hj.comp Computable.fst)
    exact (comp_and h1 h2).to₂.of_eq fun _ ↦ (Bool.decide_and _ _).symm
  have hrec := Computable.nat_rec (Computable.succ.comp hr) (Computable.const ([] : List ℕ))
    (computable_ite_bool (hstep.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun x ↦ ?_
  suffices H : ∀ n, Nat.rec ([] : List ℕ) (fun i acc ↦
      if decide (i ∈ Finset.equivBitIndices (rVal x) ∧ (pref x).getD (4 * i + 3) 0 = j x) = true
      then acc ++ [i] else acc) n = (List.range n).filter fun i ↦
        decide (i ∈ Finset.equivBitIndices (rVal x) ∧ (pref x).getD (4 * i + 3) 0 = j x) from
    H (rVal x + 1)
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only; rw [ih, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    split_ifs <;> simp

private def lfsStepW (sqStage : ℕ → ℕ → ℕ → Bool) (pref : List ℕ) (jm : ℕ) : ℕ :=
  let j := jm.unpair.1; let m := jm.unpair.2
  let k := epField 0 m; let cL := decList (epField 1 m)
  let lL := decList (epField 2 m); let s1 := decList (epField 3 m); let s2 := decList (epField 4 m)
  let rVal := pref.getD (16 * k + 13) 0; let qVal := pref.getD (16 * k + 5) 0
  let isL := lfsIsList pref rVal j
  let ok := decide (cL.length = isL.length + 1) && decide (cL.getD 0 0 = qVal) &&
    allLt isL.length fun t ↦
      let u := pref.getD (8 * Nat.pair (isL.getD t 0) (lL.getD t 0) + 1) 0
      sqStage (cL.getD (t + 1) 0) (cL.getD t 0) (s1.getD t 0) &&
        decide (1 ≤ u) && sqStage (cL.getD (t + 1) 0) (u - 1) (s2.getD t 0)
  if ok then cL.getD isL.length 0 + 1 else 0

private lemma computable_lfsStepW {sqStage : ℕ → ℕ → ℕ → Bool}
    (hsq : Computable fun t : (ℕ × ℕ) × ℕ ↦ sqStage t.1.1 t.1.2 t.2) :
    Computable₂ (lfsStepW sqStage) := by
  have hp : Computable fun x : List ℕ × ℕ ↦ x.1 := Computable.fst
  have hj : Computable fun x : List ℕ × ℕ ↦ x.2.unpair.1 := computable_unpair1.comp Computable.snd
  have hm : Computable fun x : List ℕ × ℕ ↦ x.2.unpair.2 := computable_unpair2.comp Computable.snd
  have hk := (computable_epField 0).comp hm
  have hcL := computable_decList.comp ((computable_epField 1).comp hm)
  have hlL := computable_decList.comp ((computable_epField 2).comp hm)
  have hs1 := computable_decList.comp ((computable_epField 3).comp hm)
  have hs2 := computable_decList.comp ((computable_epField 4).comp hm)
  have hrVal := comp_getD (0 : ℕ) hp
    (comp_add (comp_mul (Computable.const 16) hk) (Computable.const 13))
  have hqVal := comp_getD (0 : ℕ) hp
    (comp_add (comp_mul (Computable.const 16) hk) (Computable.const 5))
  have hisL := computable_lfsIsList hp hrVal hj
  have hpred : Computable₂ fun (x : List ℕ × ℕ) (t : ℕ) ↦
      let u := x.1.getD (8 * Nat.pair ((lfsIsList x.1
        (x.1.getD (16 * epField 0 x.2.unpair.2 + 13) 0) x.2.unpair.1).getD t 0)
        ((decList (epField 2 x.2.unpair.2)).getD t 0) + 1) 0
      sqStage ((decList (epField 1 x.2.unpair.2)).getD (t + 1) 0)
        ((decList (epField 1 x.2.unpair.2)).getD t 0)
        ((decList (epField 3 x.2.unpair.2)).getD t 0) &&
      decide (1 ≤ u) &&
      sqStage ((decList (epField 1 x.2.unpair.2)).getD (t + 1) 0) (u - 1)
        ((decList (epField 4 x.2.unpair.2)).getD t 0) := by
    have ht : Computable fun xt : (List ℕ × ℕ) × ℕ ↦ xt.2 := Computable.snd
    have hc1 := comp_getD (0 : ℕ) (hcL.comp Computable.fst) (Computable.succ.comp ht)
    have hc0 := comp_getD (0 : ℕ) (hcL.comp Computable.fst) ht
    have hs1t := comp_getD (0 : ℕ) (hs1.comp Computable.fst) ht
    have hs2t := comp_getD (0 : ℕ) (hs2.comp Computable.fst) ht
    have hit := comp_getD (0 : ℕ) (hisL.comp Computable.fst) ht
    have hlt := comp_getD (0 : ℕ) (hlL.comp Computable.fst) ht
    have hu := comp_getD (0 : ℕ) (hp.comp Computable.fst)
      (comp_add (comp_mul (Computable.const 8) (comp_npair hit hlt)) (Computable.const 1))
    exact (comp_and (comp_and (hsq.comp ((hc1.pair hc0).pair hs1t))
      (comp_le (Computable.const 1) hu))
      (hsq.comp ((hc1.pair (Primrec.pred.to_comp.comp hu)).pair hs2t))).to₂
  have hok := comp_and (comp_and (comp_eq (Computable.list_length.comp hcL)
      (Computable.succ.comp (Computable.list_length.comp hisL)))
    (comp_eq (comp_getD (0 : ℕ) hcL (Computable.const 0)) hqVal))
    (computable_allLt (Computable.list_length.comp hisL) hpred)
  exact computable₂_mk (computable_ite_bool hok
    (Computable.succ.comp (comp_getD (0 : ℕ) hcL (Computable.list_length.comp hisL)))
    (Computable.const 0)) fun _ _ ↦ rfl

private lemma exists_realizer_lfShrinkExtendedOp {X : Type*} [TopologicalSpace X] [T0Space X]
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
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃u : ℕ → ℕ⦄ ⦃U : ℕ → OpenSets X⦄, U ∈ (openSetRep α).seqRep u →
        ∃ w ∈ F u, ∃ res ∈ (lfShrinkExtendedOp α ⟨a₀, ha₀⟩).ρY w,
          res ∈ (lfShrinkExtendedOp α ⟨a₀, ha₀⟩).toMultifunction U := by
  obtain ⟨F₀, hF₀_comp, hF₀_part⟩ := isComputableProblem_iff.mp
    (isComputableProblem_effParac α a₀ ha₀ sqsubset hCE hForm hAx3 αHat hαHat_comp hαHat_zero
      hsub_hat hhat_sub t ht_comp ht_dense)
  obtain ⟨sqStage, hsqComp, hsqSpec⟩ := exists_computable_stage_of_isCERel hCE
  let stepV : List ℕ → ℕ → ℕ := fun pref km ↦
    if pref.getD (4 * km.unpair.2.unpair.1 + 3) 0 = km.unpair.1 then
      pref.getD (2 * km.unpair.2) 0
    else 0
  let reqV : ℕ → ℕ := fun km ↦ max (4 * km.unpair.2.unpair.1 + 4) (2 * km.unpair.2 + 1)
  have hFV : IsType2Computable (fun w₀ ↦ Part.some fun km ↦ stepV (prefixWord w₀ (reqV km)) km) :=
    isType2Computable_of_prefixRead
      (Primrec.nat_max.to_comp.comp
        (comp_add (comp_mul (Computable.const 4) computable_unpair21) (Computable.const 4))
        (comp_add (comp_mul (Computable.const 2) computable_unpair2) (Computable.const 1)))
      (computable_ite_bool
        (comp_eq (comp_getD (0 : ℕ) Computable.fst
          (comp_add (comp_mul (Computable.const 4) (computable_unpair21.comp Computable.snd))
            (Computable.const 3))) (computable_unpair1.comp Computable.snd))
        (comp_getD (0 : ℕ) Computable.fst
          (comp_mul (Computable.const 2) (computable_unpair2.comp Computable.snd)))
        (Computable.const 0)).to₂ fun p km ↦ by
          dsimp only [stepV]
          rw [getD_prefixWord p (by dsimp only [reqV]; omega) 0,
            getD_prefixWord p (by dsimp only [reqV]; omega) 0]
          simp only [decide_eq_true_eq]
  let rIdxR : ℕ → ℕ := fun k ↦ 16 * k + 13
  let bndR : ℕ → ℕ → ℕ := fun rVal _ ↦ 4 * rVal + 4
  let stepR : List ℕ → ℕ → ℕ := fun pref k ↦
    imgMask (pref.getD (16 * k + 13) 0) fun i ↦ pref.getD (4 * i + 3) 0
  have hFR : IsType2Computable (fun w₀ ↦ Part.some fun k ↦
      stepR (prefixWord w₀ (max (rIdxR k + 1) (bndR (w₀ (rIdxR k)) k))) k) :=
    isType2Computable_of_twoStageRead
      (comp_add (comp_mul (Computable.const 16) Computable.id) (Computable.const 13))
      (comp_add (comp_mul (Computable.const 4) Computable.fst) (Computable.const 4)).to₂
      (computable_imgMask
        (comp_getD (0 : ℕ) Computable.fst
          (comp_add (comp_mul (Computable.const 16) Computable.snd) (Computable.const 13)))
        (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst)
          (comp_add (comp_mul (Computable.const 4) Computable.snd) (Computable.const 3))).to₂).to₂
      fun _ _ ↦ rfl
  have hFq : IsType2Computable (fun w₀ : ℕ → ℕ ↦ Part.some fun k ↦ w₀ (16 * k + 5)) :=
    isType2Computable_precomp
      (comp_add (comp_mul (Computable.const 16) Computable.id) (Computable.const 5))
  let rIdxW : ℕ → ℕ := fun jm ↦ 16 * epField 0 jm.unpair.2 + 13
  let bndW : ℕ → ℕ → ℕ := fun rVal jm ↦
    8 * (rVal + listMax (decList (epField 2 jm.unpair.2)) + 1) ^ 2 + 2
  have hFW : IsType2Computable (fun w₀ ↦ Part.some fun jm ↦
      lfsStepW sqStage (prefixWord w₀ (max (rIdxW jm + 1) (bndW (w₀ (rIdxW jm)) jm))) jm) :=
    isType2Computable_of_twoStageRead
      (comp_add (comp_mul (Computable.const 16) ((computable_epField 0).comp computable_unpair2))
        (Computable.const 13))
      (comp_add (comp_mul (Computable.const 8)
        (Primrec.nat_pow.to_comp.comp
          (Computable.succ.comp (comp_add Computable.fst (primrec_listMax.to_comp.comp
            (computable_decList.comp ((computable_epField 2).comp
              (computable_unpair2.comp Computable.snd))))))
          (Computable.const 2))) (Computable.const 2)).to₂
      (computable_lfsStepW hsqComp) fun _ _ ↦ rfl
  let G : (ℕ → ℕ) → ℕ → ℕ := fun w₀ ↦ interleaveSeq
    (fun jm ↦ lfsStepW sqStage (prefixWord w₀ (max (rIdxW jm + 1) (bndW (w₀ (rIdxW jm)) jm))) jm)
    (interleaveSeq
      (fun km ↦ stepV (prefixWord w₀ (reqV km)) km)
      (interleaveSeq (fun k ↦ w₀ (16 * k + 5))
        (fun k ↦ stepR (prefixWord w₀ (max (rIdxR k + 1) (bndR (w₀ (rIdxR k)) k))) k)))
  have hG_comp : IsType2Computable (fun w₀ ↦ Part.some (G w₀)) :=
    isType2Computable_interleave hFW (isType2Computable_interleave hFV
      (isType2Computable_interleave hFq hFR))
  refine ⟨fun u ↦ (F₀ u).bind (fun w₀ ↦ Part.some (G w₀)), hG_comp.comp hF₀_comp, fun u U hUu ↦ ?_⟩
  have hU_dom : ((effParacProblem α ⟨a₀, ha₀⟩).toMultifunction U).Nonempty :=
    effParacProblem_nonempty α a₀ ha₀ sqsubset hForm hAx3 αHat hαHat_zero hsub_hat hhat_sub U
  rw [← effParacProblem_ρX α ⟨a₀, ha₀⟩] at hUu
  obtain ⟨w₀, hw₀_mem, ⟨G_seq, F_lf, e⟩, hw₀_rep, hGF_sol⟩ :=
    Problem.isPartialRealizer_iff.mp hF₀_part hUu hU_dom
  rw [effParacProblem_ρY, Representation.mem_prod_iff, Representation.mem_prod_iff,
    Representation.mem_seqRep_iff, mem_lfRep2_iff, Representation.mem_idBaire_iff] at hw₀_rep
  rcases hw₀_rep with ⟨hG_rep, ⟨hF_p, hF_q, hF_r⟩, he_rep⟩
  rw [effParacProblem_def] at hGF_sol
  dsimp only at hG_rep he_rep hF_p hF_q hF_r
  have hGF_sub := hGF_sol.1; have hG_union := hGF_sol.2
  dsimp only at hGF_sub hG_union
  let p := evenSubseq (evenSubseq (oddSubseq w₀))
  let q := evenSubseq (oddSubseq (evenSubseq (oddSubseq w₀)))
  let r := oddSubseq (oddSubseq (evenSubseq (oddSubseq w₀)))
  have he_idx : ∀ i, e i = w₀ (4 * i + 3) := fun i ↦ by
    have h := congrFun he_rep i
    simp only [oddSubseq_apply] at h
    exact h.trans (congrArg w₀ (by omega))
  have hq_idx : ∀ k, q k = w₀ (16 * k + 5) := fun k ↦ by
    simp only [q, evenSubseq_apply, oddSubseq_apply]; exact congrArg w₀ (by omega)
  have hr_idx : ∀ k, r k = w₀ (16 * k + 13) := fun k ↦ by
    simp only [r, evenSubseq_apply, oddSubseq_apply]; exact congrArg w₀ (by omega)
  have hp_idx : ∀ i l, unpairSeq p i l = w₀ (8 * Nat.pair i l + 1) := fun i l ↦ by
    simp only [p, unpairSeq_apply, evenSubseq_apply, oddSubseq_apply]; exact congrArg w₀ (by omega)
  have hG_idx : ∀ i l, unpairSeq (evenSubseq w₀) i l = w₀ (2 * Nat.pair i l) := fun i l ↦ by
    simp only [unpairSeq_apply, evenSubseq_apply]
  have hV_name : ∀ j, openSetOfName α (unpairSeq (fun km ↦ stepV (prefixWord w₀ (reqV km)) km) j) =
      ⋃ (i : ℕ) (_ : e i = j), (G_seq i).1 := fun j ↦ by
    ext x; simp only [mem_openSetOfName_iff, Set.mem_iUnion, unpairSeq_apply]
    constructor
    · rintro ⟨m, hm, hxm⟩
      have hev : w₀ (4 * m.unpair.1 + 3) = j := by
        dsimp only [stepV] at hm hxm
        rw [Nat.unpair_pair,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0] at hm
        split_ifs at hm with heq
        · exact heq
        · omega
      refine ⟨m.unpair.1, (he_idx _).trans hev, ?_⟩
      rw [mem_openSetRep_iff.mp (hG_rep m.unpair.1), mem_openSetOfName_iff]
      refine ⟨m.unpair.2, ?_, ?_⟩ <;> rw [hG_idx, Nat.pair_unpair]
      · dsimp only [stepV] at hm
        rw [Nat.unpair_pair,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hm
        exact hm
      · dsimp only [stepV] at hxm
        rw [Nat.unpair_pair,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hxm
        exact hxm
    · rintro ⟨i, hij, hxi⟩
      rw [mem_openSetRep_iff.mp (hG_rep i), mem_openSetOfName_iff] at hxi
      obtain ⟨l, hl, hxl⟩ := hxi; rw [hG_idx] at hl hxl
      refine ⟨Nat.pair i l, ?_, ?_⟩ <;> dsimp only [stepV] <;>
        rw [Nat.unpair_pair, Nat.unpair_pair,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          getD_prefixWord w₀ (by dsimp [reqV]; simp only [Nat.unpair_pair]; omega) 0,
          ite_eq_left_iff.mpr fun h ↦ absurd ((he_idx i).symm.trans hij) h] <;> assumption
  let V : ℕ → OpenSets X := fun j ↦
    ⟨⋃ (i : ℕ) (_ : e i = j), (G_seq i).1,
      isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (G_seq i).2⟩
  let A : ℕ → Set X := fun j ↦ ⋃ (i : ℕ) (_ : e i = j), (F_lf.1 i).1
  let Y : OpenSets X := ⟨⋃ i, (U i).1, isOpen_iUnion fun i ↦ (U i).2⟩
  have hV_eq_U : (⋃ j, (V j).1) = Y.1 := Set.Subset.antisymm
    (Set.iUnion_subset fun j ↦ Set.iUnion₂_subset fun i _ ↦
      (Set.subset_iUnion (fun t ↦ (G_seq t).1) i).trans hG_union.subset)
    (hG_union.symm.subset.trans (Set.iUnion_subset fun i ↦ Set.subset_iUnion_of_subset (e i)
      (Set.subset_iUnion₂ (s := fun t (_ : e t = e i) ↦ (G_seq t).1) i rfl)))
  have hY_eq_q : Y.1 = ⋃ k, α (q k) := by
    refine (Set.Subset.antisymm ?_ ?_).trans hF_q
    · exact hG_union.symm.subset.trans (Set.iUnion_subset fun i ↦
        Set.subset_iUnion_of_subset i (hGF_sub i).1)
    · exact Set.iUnion_subset fun i ↦
        (hGF_sub i).2.trans (Set.subset_iUnion (fun t ↦ (U t).1) (e i))
  have hR_eq : ∀ k, stepR (prefixWord w₀ (max (rIdxR k + 1) (bndR (w₀ (rIdxR k)) k))) k =
      imgMask (r k) e := fun k ↦ by
    dsimp only [stepR]
    let nR := max (rIdxR k + 1) (bndR (w₀ (rIdxR k)) k)
    have hrk : w₀ (rIdxR k) = r k := by dsimp only [rIdxR]; exact (hr_idx k).symm
    change imgMask ((prefixWord w₀ nR).getD (16 * k + 13) 0)
      (fun i ↦ (prefixWord w₀ nR).getD (4 * i + 3) 0) = imgMask (r k) e
    have hlt1 : 16 * k + 13 < nR := by dsimp [nR, rIdxR]; omega
    have heq1 : (prefixWord w₀ nR).getD (16 * k + 13) 0 = r k :=
      (getD_prefixWord w₀ hlt1 0).trans (hr_idx k).symm
    rw [heq1]
    refine imgMask_congr fun i hi ↦ ?_
    have hi_lt := mem_equivBitIndices_lt_succ hi
    have hlt2 : 4 * i + 3 < nR := by dsimp [nR, rIdxR, bndR]; rw [hrk]; omega
    rw [getD_prefixWord w₀ hlt2 0, he_idx i]
  have hV_lf : IsLFInUnion α (fun j ↦ (V j).1) := by
    rw [isLFInUnion_def]; intro x j hxj
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hY_eq_q ▸ hV_eq_U ▸ Set.mem_iUnion.mpr ⟨j, hxj⟩)
    refine ⟨q k, fsNat (imgMask (r k) e), hxk, fun m ⟨y, hym, hyk⟩ ↦ ?_⟩
    obtain ⟨i, hei, hyi⟩ := Set.mem_iUnion₂.mp hym
    have hi_r : i ∈ fsNat (r k) := hF_r k i ⟨y, (hGF_sub i).1 hyi, hyk⟩
    rw [mem_fsNat_iff, equivBitIndices_imgMask]
    exact Finset.mem_image.mpr ⟨i, mem_fsNat_iff.mp hi_r, hei⟩
  have hW_eq : ∀ j, openSetOfName α (unpairSeq (fun jm ↦
      lfsStepW sqStage (prefixWord w₀ (max (rIdxW jm + 1) (bndW (w₀ (rIdxW jm)) jm))) jm) j) =
      Y.1 \ A j := by
    intro j; ext x; simp only [mem_openSetOfName_iff, Set.mem_sdiff, unpairSeq_apply]
    constructor
    · rintro ⟨m, hge, hxm⟩
      let k := epField 0 m; let cL := decList (epField 1 m)
      let lL := decList (epField 2 m); let s1 := decList (epField 3 m)
      let s2 := decList (epField 4 m)
      let pref := prefixWord w₀ (max (rIdxW (Nat.pair j m) + 1) (bndW (w₀ (rIdxW (Nat.pair j m)))
        (Nat.pair j m)))
      have hlen_r : 16 * k + 13 < pref.length := by
        rw [length_prefixWord]; dsimp [rIdxW]; simp only [Nat.unpair_pair]; omega
      have hlen_q : 16 * k + 5 < pref.length := by
        rw [length_prefixWord]; dsimp [rIdxW]; simp only [Nat.unpair_pair]; omega
      have hr_eq : pref.getD (16 * k + 13) 0 = r k := by
        rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlen_r) 0, hr_idx]
      have hq_eq : pref.getD (16 * k + 5) 0 = q k := by
        rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlen_q) 0, hq_idx]
      have hisL_eq : lfsIsList pref (r k) j =
          (List.range (r k + 1)).filter
            fun i ↦ decide (i ∈ Finset.equivBitIndices (r k) ∧ e i = j) := by
        refine List.filter_congr fun i hi ↦ ?_
        have hilt := List.mem_range.mp hi
        have hlt_e : 4 * i + 3 < pref.length := by
          rw [length_prefixWord]
          refine lt_of_lt_of_le ?_ (le_max_right _ _)
          dsimp only [bndW]
          have hri : w₀ (rIdxW (Nat.pair j m)) = r k := by
            dsimp [rIdxW]; simp only [Nat.unpair_pair]; exact (hr_idx k).symm
          rw [Nat.unpair_pair, hri]
          calc 4 * i + 3 < 8 * (r k + 1) ^ 2 + 2 := by nlinarith
            _ ≤ 8 * (r k + listMax (decList (epField 2 (j, m).2)) + 1) ^ 2 + 2 := by
              gcongr; omega
        rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlt_e) 0, he_idx]
      dsimp only [lfsStepW] at hge hxm
      rw [Nat.unpair_pair] at hge hxm; dsimp only at hge hxm
      change (if _ then _ else _) ≥ 1 at hge
      split_ifs at hge hxm with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff] at hok
        rcases hok with ⟨⟨hc_len, hc0⟩, hall⟩
        rw [hq_eq] at hc0; rw [hr_eq] at hxm hc_len hall
        set isL := lfsIsList pref (r k) j
        have hc_sub : ∀ t ≤ isL.length, α (cL.getD isL.length 0) ⊆ α (cL.getD t 0) := by
          intro t ht; induction hd : isL.length - t generalizing t with
          | zero => rw [show t = isL.length by omega]
          | succ d ih =>
            have ht_lt : t < isL.length := by omega
            have hstep := hall t ht_lt
            exact (ih (t + 1) ht_lt (by omega)).trans
              (isFormalInclusion_iff.mp hForm ((hsqSpec _ _).mpr ⟨_, hstep.1.1⟩))
        have hxc : x ∈ α (cL.getD isL.length 0) := by
          rw [Nat.add_sub_cancel] at hxm; exact hxm
        have hxq : x ∈ α (q k) := hc0 ▸ hc_sub 0 (Nat.zero_le _) hxc
        refine ⟨hY_eq_q.symm ▸ Set.mem_iUnion.mpr ⟨k, hxq⟩, fun hxA ↦ ?_⟩
        obtain ⟨i, hei, hxi⟩ := Set.mem_iUnion₂.mp hxA
        have hi_r : i ∈ fsNat (r k) := hF_r k i ⟨x, hxi, hxq⟩
        have hi_mem : i ∈ isL := by
          rw [hisL_eq, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨mem_equivBitIndices_lt_succ (mem_fsNat_iff.mp hi_r), mem_fsNat_iff.mp hi_r, hei⟩
        obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hi_mem
        have hstep := hall t ht_lt
        have hit : isL.getD t 0 = i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]; exact ht_eq
        have hle_lt : lL.getD t 0 ≤ listMax lL := le_listMax_getD t
        have hlt_p : 8 * Nat.pair (isL.getD t 0) (lL.getD t 0) + 1 < pref.length := by
          rw [length_prefixWord]
          refine lt_of_lt_of_le ?_ (le_max_right _ _)
          dsimp only [bndW]
          have hri : w₀ (rIdxW (Nat.pair j m)) = r k := by
            dsimp [rIdxW]; simp only [Nat.unpair_pair]; exact (hr_idx k).symm
          rw [Nat.unpair_pair, hri]
          have hir := mem_equivBitIndices_lt_succ (mem_fsNat_iff.mp hi_r)
          have hnp := natPair_lt_add_sq (isL.getD t 0) (lL.getD t 0)
          have hsum : isL.getD t 0 + lL.getD t 0 + 1 ≤ r k + listMax lL + 1 := by omega
          have hsq' : (isL.getD t 0 + lL.getD t 0 + 1) ^ 2 ≤
              (r k + listMax (decList (epField 2 (j, m).2)) + 1) ^ 2 :=
            Nat.pow_le_pow_left hsum 2
          omega
        have hu_eq : pref.getD (8 * Nat.pair (isL.getD t 0) (lL.getD t 0) + 1) 0 =
            unpairSeq p i (lL.getD t 0) := by
          rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlt_p) 0, hit, hp_idx]
        rw [hu_eq] at hstep
        have hx_sub := isFormalInclusion_iff.mp hForm ((hsqSpec _ _).mpr ⟨_, hstep.2⟩)
          (hc_sub (t + 1) ht_lt hxc)
        rw [mem_closedSetRep_iff.mp (hF_p i)] at hxi
        exact hxi (mem_openSetOfName_iff.mpr ⟨lL.getD t 0, hstep.1.2, hx_sub⟩)
      · omega
    · rintro ⟨hxY, hxA⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hY_eq_q ▸ hxY)
      let isList : List ℕ := (List.range (r k + 1)).filter fun i ↦
        decide (i ∈ Finset.equivBitIndices (r k) ∧ e i = j)
      have hex_l : ∀ t : ℕ, ∃ lt : ℕ, t < isList.length →
          1 ≤ unpairSeq p (isList.getD t 0) lt ∧
            x ∈ α (unpairSeq p (isList.getD t 0) lt - 1) := fun t ↦ by
        by_cases ht : t < isList.length
        · have hi_mem : isList[t] ∈ isList := List.getElem_mem ht
          have hei : e isList[t] = j := by
            rw [List.mem_filter] at hi_mem; exact (of_decide_eq_true hi_mem.2).2
          have hnot : x ∉ (F_lf.1 isList[t]).1 := fun hm ↦
            hxA (Set.mem_iUnion₂.mpr ⟨isList[t], hei, hm⟩)
          rw [mem_closedSetRep_iff.mp (hF_p isList[t]), Set.notMem_compl_iff] at hnot
          obtain ⟨lt, hlt⟩ := mem_openSetOfName_iff.mp hnot
          refine ⟨lt, fun _ ↦ ?_⟩
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        · exact ⟨0, fun h ↦ absurd h ht⟩
      choose lFun hlFun using hex_l
      let chain : ∀ t : ℕ, {c : ℕ // x ∈ α c} := fun t ↦ Nat.rec ⟨q k, hxk⟩
        (fun s ⟨cs, hxs⟩ ↦ if hs : s < isList.length then
          let h := formalInclAx3_iff.mp hAx3 cs (unpairSeq p (isList.getD s 0) (lFun s) - 1) x
            ⟨hxs, (hlFun s hs).2⟩
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        else ⟨cs, hxs⟩) t
      let cL := List.ofFn fun t : Fin (isList.length + 1) ↦ (chain t).1
      let lL := List.ofFn fun t : Fin isList.length ↦ lFun t
      have hex_s : ∀ t : ℕ, ∃ s1 s2 : ℕ, t < isList.length →
          sqStage (chain (t + 1)).1 (chain t).1 s1 = true ∧
          sqStage (chain (t + 1)).1 (unpairSeq p (isList.getD t 0) (lFun t) - 1) s2 = true := by
        intro t; by_cases ht : t < isList.length
        · let h := formalInclAx3_iff.mp hAx3 (chain t).1
            (unpairSeq p (isList.getD t 0) (lFun t) - 1) x ⟨(chain t).2, (hlFun t ht).2⟩
          have heq : (chain (t + 1)).1 = Classical.choose h := by
            dsimp only [chain]; simp only [ht, dite_true]
          obtain ⟨s1, hs1⟩ := (hsqSpec _ _).mp (heq ▸ (Classical.choose_spec h).2.1)
          obtain ⟨s2, hs2⟩ := (hsqSpec _ _).mp (heq ▸ (Classical.choose_spec h).2.2)
          exact ⟨s1, s2, fun _ ↦ ⟨hs1, hs2⟩⟩
        · exact ⟨0, 0, fun h ↦ absurd h ht⟩
      choose s1Fun s2Fun hsFun using hex_s
      let m := Encodable.encode [k, Encodable.encode cL, Encodable.encode lL,
        Encodable.encode (List.ofFn fun t : Fin isList.length ↦ s1Fun t),
        Encodable.encode (List.ofFn fun t : Fin isList.length ↦ s2Fun t)]
      have hm_eq : epField 0 m = k ∧ decList (epField 1 m) = cL ∧ decList (epField 2 m) = lL ∧
          decList (epField 3 m) = (List.ofFn fun t : Fin isList.length ↦ s1Fun t) ∧
          decList (epField 4 m) = (List.ofFn fun t : Fin isList.length ↦ s2Fun t) := by
        simp only [m, epField_apply, decList_encode]; simp
      let pref := prefixWord w₀ (max (rIdxW (Nat.pair j m) + 1)
        (bndW (w₀ (rIdxW (Nat.pair j m))) (Nat.pair j m)))
      have hr_eq : pref.getD (16 * k + 13) 0 = r k := by
        rw [getD_prefixWord w₀ (by dsimp [rIdxW]; rw [Nat.unpair_pair, hm_eq.1]; omega) 0, hr_idx]
      have hq_eq : pref.getD (16 * k + 5) 0 = q k := by
        rw [getD_prefixWord w₀ (by dsimp [rIdxW]; rw [Nat.unpair_pair, hm_eq.1]; omega) 0, hq_idx]
      have hisL_eq : lfsIsList pref (r k) j = isList := by
        refine List.filter_congr fun i hi ↦ ?_
        have hilt := List.mem_range.mp hi
        have hlt_e : 4 * i + 3 < pref.length := by
          rw [length_prefixWord]
          refine lt_of_lt_of_le ?_ (le_max_right _ _)
          dsimp only [bndW]
          have hri : w₀ (rIdxW (Nat.pair j m)) = r k := by
            dsimp [rIdxW]; rw [Nat.unpair_pair, hm_eq.1, hr_idx]
          rw [Nat.unpair_pair, hri]
          calc 4 * i + 3 < 8 * (r k + 1) ^ 2 + 2 := by nlinarith
            _ ≤ 8 * (r k + listMax (decList (epField 2 (j, m).2)) + 1) ^ 2 + 2 := by
              gcongr; omega
        rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlt_e) 0, he_idx]
      have hok : lfsStepW sqStage pref (Nat.pair j m) = (chain isList.length).1 + 1 := by
        dsimp only [lfsStepW]
        rw [Nat.unpair_pair, hm_eq.1, hm_eq.2.1, hm_eq.2.2.1, hm_eq.2.2.2.1, hm_eq.2.2.2.2,
          hr_eq, hq_eq, hisL_eq]
        have hc0 : cL.getD 0 0 = q k := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cL]),
            List.getElem_ofFn]; rfl
        have hall : allLt isList.length (fun t ↦
            let u := pref.getD (8 * Nat.pair (isList.getD t 0) (lL.getD t 0) + 1) 0
            sqStage (cL.getD (t + 1) 0) (cL.getD t 0)
              ((List.ofFn fun t : Fin isList.length ↦ s1Fun t).getD t 0) &&
            decide (1 ≤ u) &&
            sqStage (cL.getD (t + 1) 0) (u - 1)
              ((List.ofFn fun t : Fin isList.length ↦ s2Fun t).getD t 0)) = true := by
          rw [allLt_eq_true_iff]; intro t ht
          have hilt : isList.getD t 0 < r k + 1 := by
            have hmem : isList[t] ∈ isList := List.getElem_mem ht
            rw [List.mem_filter, List.mem_range] at hmem
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
            exact hmem.1
          have hle_lt : lL.getD t 0 ≤ listMax lL := le_listMax_getD t
          have hlt_p : 8 * Nat.pair (isList.getD t 0) (lL.getD t 0) + 1 < pref.length := by
            rw [length_prefixWord]
            refine lt_of_lt_of_le ?_ (le_max_right _ _)
            dsimp only [bndW]
            have hri : w₀ (rIdxW (Nat.pair j m)) = r k := by
              dsimp [rIdxW]; rw [Nat.unpair_pair, hm_eq.1, hr_idx]
            rw [Nat.unpair_pair, hm_eq.2.2.1, hri]
            have hnp := natPair_lt_add_sq (isList.getD t 0) (lL.getD t 0)
            have hsum : isList.getD t 0 + lL.getD t 0 + 1 ≤ r k + listMax lL + 1 := by omega
            have hsq' : (isList.getD t 0 + lL.getD t 0 + 1) ^ 2 ≤ (r k + listMax lL + 1) ^ 2 :=
              Nat.pow_le_pow_left hsum 2
            omega
          have hl_eq : lL.getD t 0 = lFun t := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [lL, ht]),
              List.getElem_ofFn]; rfl
          rw [getD_prefixWord w₀ (by rwa [length_prefixWord] at hlt_p) 0, ← hp_idx, hl_eq]
          simp only [cL, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ht,
            Nat.lt_succ_of_lt ht, Nat.succ_lt_succ ht, Option.getD_some, dite_true]
          have h1 := (hsFun t ht).1; have h2 := (hlFun t ht).1; have h3 := (hsFun t ht).2
          change sqStage _ _ _ && decide (1 ≤ unpairSeq p _ _) && sqStage _ _ _ = true
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
        have hclast : cL.getD isList.length 0 = (chain isList.length).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cL]),
            List.getElem_ofFn]; rfl
        rw [show cL.length = isList.length + 1 by simp [cL], hc0, hall, hclast]; simp
      exact ⟨m, by dsimp only [pref] at hok; rw [hok]; omega,
        by dsimp only [pref] at hok; rw [hok, Nat.add_sub_cancel]; exact (chain isList.length).2⟩
  let W : ℕ → OpenSets X := fun j ↦ ⟨Y.1 \ A j, by
    rw [← hW_eq j]; exact isOpen_openSetOfName α _⟩
  refine ⟨G w₀, Part.mem_bind_iff.mpr ⟨w₀, hw₀_mem, Part.mem_some _⟩,
    (W, ⟨V, hV_lf, hV_eq_U.symm ▸ Y.2⟩), ?_, ⟨Y, hV_eq_U.symm, rfl, fun j ↦ ?_⟩⟩
  · rw [lfShrinkExtendedOp_ρY, Representation.mem_prod_iff, Representation.mem_seqRep_iff,
      mem_lfRep2_iff]
    simp only [G, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
    refine ⟨fun j ↦ mem_openSetRep_iff.mpr (hW_eq j).symm,
      fun j ↦ mem_openSetRep_iff.mpr (hV_name j).symm, ?_, ?_⟩
    · refine hV_eq_U.trans (hY_eq_q.trans (Set.iUnion_congr fun k ↦ by rw [hq_idx]))
    · intro k j ⟨y, hyj, hyk⟩
      obtain ⟨i, hei, hyi⟩ := Set.mem_iUnion₂.mp hyj
      have hyk' : y ∈ α (q k) := (hq_idx k).symm ▸ hyk
      have hi_r : i ∈ fsNat (r k) := hF_r k i ⟨y, (hGF_sub i).1 hyi, hyk'⟩
      rw [hR_eq k, mem_fsNat_iff, equivBitIndices_imgMask]
      exact Finset.mem_image.mpr ⟨i, mem_fsNat_iff.mp hi_r, hei⟩
  · have hA_sub_U : A j ⊆ (U j).1 := Set.iUnion₂_subset fun i hei ↦ hei ▸ (hGF_sub i).2
    have hV_sub_A : (V j).1 ⊆ A j := Set.iUnion₂_subset fun i hei ↦
      Set.subset_iUnion₂_of_subset i hei (hGF_sub i).1
    have hA_sub_Y : A j ⊆ Y.1 := hA_sub_U.trans (Set.subset_iUnion (fun i ↦ (U i).1) j)
    have hdiff : Y.1 \ (W j).1 = A j := Set.Subset.antisymm
      (fun x ⟨hxY, hxn⟩ ↦ by_contra fun hxA ↦ hxn ⟨hxY, hxA⟩)
      (fun x hxA ↦ ⟨hA_sub_Y hxA, fun h ↦ h.2 hxA⟩)
    exact ⟨hV_sub_A.trans hdiff.symm.subset, hdiff.subset.trans hA_sub_U⟩

/-- **Proposition 1** (Section 3, L1227–1353): the extended locally finite shrinking
operation `L''` is computable. -/
theorem isComputableProblem_lfShrinkExtendedOp {X : Type*} [TopologicalSpace X] [T0Space X]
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
    IsComputableProblem (lfShrinkExtendedOp α ⟨a₀, ha₀⟩) := by
  obtain ⟨F, hF_comp, hF_real⟩ := exists_realizer_lfShrinkExtendedOp α a₀ ha₀ sqsubset hCE hForm
    hAx3 αHat hαHat_comp hαHat_zero hsub_hat hhat_sub t ht_comp ht_dense
  exact isComputableProblem_iff.mpr
    ⟨F, hF_comp, Problem.isPartialRealizer_iff.mpr fun _ _ hUu _ ↦ hF_real hUu⟩

end LFShrink

/-! ### Corollary 2: Locally finite open shrinking (L1355–1381) -/

section CorLFShrink

/-- Locally finite open shrinking problem `L'` (Corollary 2, L1356–1363) for a
computable metric space `(X, d, ν)`: given `(U_i)_i`, produce `(V_i)_i ∈ LF'_{Σ⁰₁(X)}` with
`V_i ⊆ U_i` and `⋃ i, V_i = ⋃ i, U_i`. -/
noncomputable def lfShrinkOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ℕ → OpenSets X) (LF' IsOpen M.stdBallNum.shift) where
  ρX := (openSetRep M.stdBallNum).seqRep
  ρY := lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty
  toMultifunction := ⟨fun U ↦
    {V | (∀ i, (V.1 i).1 ⊆ (U i).1) ∧ (⋃ i, (V.1 i).1) = ⋃ i, (U i).1}⟩

/-- Definitional equality for `lfShrinkOp`. -/
theorem lfShrinkOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    lfShrinkOp M =
      { ρX := (openSetRep M.stdBallNum).seqRep
        ρY := lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty
        toMultifunction := ⟨fun U ↦
          {V | (∀ i, (V.1 i).1 ⊆ (U i).1) ∧ (⋃ i, (V.1 i).1) = ⋃ i, (U i).1}⟩ } := by rfl

/-- Input representation of `lfShrinkOp`. -/
@[simp] theorem lfShrinkOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (lfShrinkOp M).ρX = (openSetRep M.stdBallNum).seqRep := by rfl

/-- Output representation of `lfShrinkOp`. -/
@[simp] theorem lfShrinkOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (lfShrinkOp M).ρY =
      lfRep2 (openSetRep M.stdBallNum) M.stdBallNum.shift M.stdBallNum.shift_exists_empty := by rfl

/-- Solution membership characterization for `lfShrinkOp`. -/
@[simp] theorem mem_lfShrinkOp_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {U : ℕ → OpenSets X} {V : LF' IsOpen M.stdBallNum.shift} :
    V ∈ (lfShrinkOp M).toMultifunction U ↔
      (∀ i, (V.1 i).1 ⊆ (U i).1) ∧ (⋃ i, (V.1 i).1) = ⋃ i, (U i).1 := Iff.rfl

/-- Auxiliary formal inclusion and closed-ball data for the shifted standard ball numbering
`M.stdBallNum.shift` (Section 3, L1364–1375). -/
theorem exists_shiftBallData {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ∃ (sq : ℕ → ℕ → Prop) (αHat : ℕ → ClosedSets X),
      (∀ a b, sq a b ↔ 1 ≤ a ∧ 1 ≤ b ∧ M.stdBallFormalIncl (a - 1) (b - 1)) ∧
      (∀ n, (αHat (n + 1)).1 = M.stdClosedBallNum n) ∧
      IsFormalInclusion M.stdBallNum.shift M.stdBallNum.shift sq ∧
      FormalInclAx3 M.stdBallNum.shift M.stdBallNum.shift sq ∧
      (αHat 0).1 = ∅ ∧ (∀ a, M.stdBallNum.shift a ⊆ (αHat a).1) ∧
      (∀ ⦃a b⦄, sq a b → (αHat a).1 ⊆ M.stdBallNum.shift b) := by
  let sq : ℕ → ℕ → Prop := fun a b ↦ 1 ≤ a ∧ 1 ≤ b ∧ M.stdBallFormalIncl (a - 1) (b - 1)
  let αHat : ℕ → ClosedSets X
    | 0 => ⟨∅, isClosed_empty⟩
    | n + 1 => ⟨M.stdClosedBallNum n, by
        rw [M.stdClosedBallNum_def]; exact Metric.isClosed_closedBall⟩
  refine ⟨sq, αHat, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, ?_, ?_, rfl, ?_, ?_⟩
  · rw [isFormalInclusion_iff]; intro a b ⟨ha, hb, h⟩; cases a <;> cases b <;> try omega
    simpa [M.stdBallNum.shift_succ] using
      (isFormalInclusion_iff.mp M.isFormalInclusion_stdBall) h
  · rw [formalInclAx3_iff]; intro a b x ⟨hxa, hxb⟩; cases a with
    | zero => rw [M.stdBallNum.shift_zero] at hxa; exact False.elim hxa
    | succ a' => cases b with
      | zero => rw [M.stdBallNum.shift_zero] at hxb; exact False.elim hxb
      | succ b' =>
        rw [M.stdBallNum.shift_succ] at hxa hxb
        obtain ⟨c, hxc, hca, hcb⟩ :=
          (formalInclAx3_iff.mp M.formalInclAx3_stdBall) a' b' x ⟨hxa, hxb⟩
        exact ⟨c + 1, by rw [M.stdBallNum.shift_succ]; exact hxc,
          ⟨by omega, by omega, hca⟩, ⟨by omega, by omega, hcb⟩⟩
  · intro a; cases a with
    | zero => rw [M.stdBallNum.shift_zero]
    | succ n =>
      rw [M.stdBallNum.shift_succ, M.stdBallNum_apply]
      change Metric.ball _ _ ⊆ M.stdClosedBallNum n
      rw [M.stdClosedBallNum_def]
      exact Metric.ball_subset_closedBall
  · intro a b ⟨ha, hb, h⟩; cases a <;> cases b <;> try omega
    simpa [M.stdBallNum.shift_succ] using M.stdClosedBall_subset_of_formalIncl h

/-- **Corollary 2** (Section 3, L1355–1381): the locally finite open shrinking
operation `L'` on a computable metric space is computable. -/
theorem isComputableProblem_lfShrinkOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    IsComputableProblem (lfShrinkOp M) := by
  obtain ⟨sq, αHat, hsq_iff, hαHat_succ, hForm, hAx3, hzero, hsub_hat, hhat_sub⟩ :=
    exists_shiftBallData M
  have hCE : IsCERel sq := by
    obtain ⟨st, hst_comp, hst_spec⟩ :=
      exists_computable_stage_of_isCERel M.isCERel_stdBallFormalIncl
    have hst' : Computable fun x : (ℕ × ℕ) × ℕ ↦
        decide (1 ≤ x.1.1) && decide (1 ≤ x.1.2) && st (x.1.1 - 1) (x.1.2 - 1) x.2 :=
      comp_and (comp_and
        (comp_le (Computable.const 1) (Computable.fst.comp Computable.fst))
        (comp_le (Computable.const 1) (Computable.snd.comp Computable.fst)))
        (hst_comp.comp (((Primrec.pred.to_comp.comp (Computable.fst.comp Computable.fst)).pair
          (Primrec.pred.to_comp.comp (Computable.snd.comp Computable.fst))).pair Computable.snd))
    have hpred : ComputablePred fun x : (ℕ × ℕ) × ℕ ↦
        (decide (1 ≤ x.1.1) && decide (1 ≤ x.1.2) && st (x.1.1 - 1) (x.1.2 - 1) x.2) = true :=
      (comp_eq hst' (Computable.const true)).computablePred
    rw [isCERel_iff]
    refine (ComputablePred.rePred_exists (p := fun p s ↦
      (decide (1 ≤ p.1) && decide (1 ≤ p.2) && st (p.1 - 1) (p.2 - 1) s) = true)
      hpred).of_eq fun p ↦ ?_
    rw [hsq_iff]; constructor
    · rintro ⟨s, hs⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨hs.1.1, hs.1.2, (hst_spec _ _).mpr ⟨s, hs.2⟩⟩
    · rintro ⟨h1, h2, h⟩
      obtain ⟨s, hs⟩ := (hst_spec _ _).mp h
      exact ⟨s, by simp [h1, h2, hs]⟩
  obtain ⟨ψ, hψ_comp, hψ_mem⟩ :=
    isComputableMap_natRep_iff.mp (isComputableMap_stdClosedBall_closedSet M)
  let g₁ : ℕ → ℕ := fun a ↦ if a = 0 then 0 else a + 1
  let g₂ : ℕ → ℕ := fun a ↦ if a ≤ 1 then 0 else a - 1
  have hg₁ : Computable g₁ := (computable_ite_bool
    (comp_eq Computable.id (Computable.const 0)) (Computable.const 0) Computable.succ).of_eq
    fun _ ↦ by simp [g₁]
  have hg₂ : Computable g₂ := (computable_ite_bool
    (comp_le Computable.id (Computable.const 1)) (Computable.const 0) Primrec.pred.to_comp).of_eq
    fun _ ↦ by simp [g₂]
  have hαHat_comp : IsComputableMap Representation.natRep (closedSetRep M.stdBallNum.shift)
      (αHat : ℕ →. ClosedSets X) := by
    refine isComputableMap_natRep_iff.mpr ⟨fun a k ↦ if a = 0 then k + 2 else g₁ (ψ (a - 1) k),
      (computable_ite_bool (comp_eq Computable.fst (Computable.const 0))
        (comp_add Computable.snd (Computable.const 2))
        (hg₁.comp (hψ_comp.comp (Primrec.pred.to_comp.comp Computable.fst)
          Computable.snd))).to₂.of_eq fun p ↦ by
        rcases p with ⟨a, k⟩; simp [Nat.pred_eq_sub_one],
      fun a ↦ ?_⟩
    rw [mem_closedSetRep_iff]; cases a with
    | zero =>
      ext x; simp only [hzero, Set.mem_compl_iff, Set.mem_empty_iff_false, mem_openSetOfName_iff]
      refine ⟨False.elim, fun hnot ↦ hnot ?_⟩
      obtain ⟨_, ⟨b, rfl⟩, hxb, _⟩ :=
        M.stdBallNum.isTopologicalBasis_range.exists_subset_of_mem_open
          (Set.mem_univ x) isOpen_univ
      exact ⟨b, by simp, by simpa [M.stdBallNum.shift_succ] using hxb⟩
    | succ n =>
      have h0 := mem_closedSetRep_iff.mp (hψ_mem n)
      have h1 : (αHat (n + 1)).1 = (openSetOfName M.stdBallNum (ψ n))ᶜ := by
        simpa [hαHat_succ n] using h0
      refine h1.trans (congrArg compl (Set.ext fun x ↦ ?_))
      simp only [mem_openSetOfName_iff]; refine exists_congr fun k ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      cases hψ : ψ n k with
      | zero => simp [g₁]
      | succ m =>
        rw [Nat.add_sub_cancel]
        simp [g₁]
  obtain ⟨F₁, hF₁_comp, hF₁_real⟩ := isComputableMap_iff.mp M.isComputableMap_denseSeq
  obtain ⟨F₂, hF₂_comp, hF₂_real⟩ :=
    isComputableMap_iff.mp (repLe_iff.mp M.repLe_cauchyRep_stdUnpaddedRep)
  let F₃ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some fun k ↦ p k + 1
  have hF₃_comp : IsType2Computable F₃ :=
    isType2Computable_coordMap (Computable.succ.comp Computable.snd).to₂
  let Ftot : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ ((F₁ p).bind F₂).bind F₃
  have hFtot_dom : ∀ n : ℕ, (Ftot (fun _ ↦ n)).Dom := fun n ↦ by
    obtain ⟨q₁, hq₁, hmem₁⟩ :=
      isRealizer_lift_iff.mp hF₁_real (Representation.mem_natRep_iff.mpr rfl)
    obtain ⟨q₂, hq₂, hmem₂⟩ := isRealizer_lift_iff.mp hF₂_real hmem₁
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind_iff.mpr
      ⟨_, Part.mem_bind_iff.mpr ⟨q₁, hq₁, hq₂⟩, Part.mem_some _⟩⟩
  obtain ⟨t, ht_c, ht_mem⟩ :=
    (hF₃_comp.comp (hF₂_comp.comp hF₁_comp)).exists_computable₂_mem_const hFtot_dom
  have ht_comp : IsComputableMap Representation.natRep Representation.idBaire (t : ℕ →. (ℕ → ℕ)) :=
    isComputableMap_iff.mpr ⟨_, isType2Computable_apply_zero ht_c,
      isRealizer_lift_iff.mpr fun p n hn ↦
        ⟨t (p 0), Part.mem_some _, Representation.mem_idBaire_iff.mpr
          (congrArg t (Representation.mem_natRep_iff.mp hn))⟩⟩
  have ht_dense : Dense {x : X | ∃ n : ℕ, x ∈ stdUnpaddedRep M.stdBallNum.shift (t n)} := by
    have hsub :
        Set.range M.denseSeq ⊆ {x : X | ∃ n : ℕ, x ∈ stdUnpaddedRep M.stdBallNum.shift (t n)} := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨q₁, hq₁, hmem₁⟩ :=
        isRealizer_lift_iff.mp hF₁_real (Representation.mem_natRep_iff.mpr rfl)
      obtain ⟨q₂, hq₂, hmem₂⟩ := isRealizer_lift_iff.mp hF₂_real hmem₁
      have heq : t n = fun k ↦ q₂ k + 1 :=
        Part.mem_unique (ht_mem n) (Part.mem_bind_iff.mpr ⟨q₂, Part.mem_bind_iff.mpr ⟨q₁, hq₁, hq₂⟩,
          Part.mem_some _⟩)
      refine ⟨n, mem_stdUnpaddedRep_iff.mpr fun a ↦ ?_⟩
      cases a with
      | zero => simp [M.stdBallNum.shift_zero, heq]
      | succ b =>
        rw [M.stdBallNum.shift_succ, mem_stdUnpaddedRep_iff.mp hmem₂ b, heq]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg (· + 1) hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Nat.succ.inj hk⟩⟩
    exact M.denseRange_denseSeq.mono hsub
  obtain ⟨Fext, hFext_comp, hFext_real⟩ := exists_realizer_lfShrinkExtendedOp M.stdBallNum.shift
    0 M.stdBallNum.shift_zero sq hCE hForm hAx3 αHat hαHat_comp hzero hsub_hat hhat_sub t ht_comp
    ht_dense
  have hPre : IsType2Computable (fun u ↦ Part.some fun k ↦ g₁ (u k)) :=
    isType2Computable_coordMap (hg₁.comp Computable.snd).to₂
  have hPost : IsType2Computable (fun w ↦ Part.some fun k ↦ if k % 2 = 0 then g₂ (w k) else w k) :=
    isType2Computable_coordMap (computable₂_mk (f := fun k w ↦ if k % 2 = 0 then g₂ w else w)
      (computable_ite_bool
        (comp_eq (Primrec.nat_mod.to_comp.comp Computable.fst (Computable.const 2))
          (Computable.const 0))
        (hg₂.comp Computable.snd) Computable.snd)
      fun _ _ ↦ by simp)
  let F : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun u ↦ (Fext (fun k ↦ g₁ (u k))).bind fun w ↦ Part.some (fun k ↦
      if k % 2 = 0 then g₂ (oddSubseq w k) else oddSubseq w k)
  have hF_eq : F = fun u ↦ ((Part.some (fun k ↦ g₁ (u k))).bind Fext).bind fun w ↦
      ((Part.some (sndStream w)).bind fun w' ↦ Part.some fun k ↦
        if k % 2 = 0 then g₂ (w' k) else w' k) := by
    have hsb : ∀ {α : Type} {β : Type} (x : α) (f : α → Part β), (Part.some x).bind f = f x :=
      fun x f ↦ Part.ext' (by simp) fun _ _ ↦ rfl
    funext u
    have h1 : (Part.some (fun k ↦ g₁ (u k))).bind Fext = Fext (fun k ↦ g₁ (u k)) := hsb _ _
    rw [h1]; dsimp only [F]; congr 1; funext w
    have h2 : (Part.some (sndStream w)).bind (fun w' ↦ Part.some fun k ↦
        if k % 2 = 0 then g₂ (w' k) else w' k) =
        Part.some fun k ↦ if k % 2 = 0 then g₂ (sndStream w k) else sndStream w k := hsb _ _
    rw [h2, sndStream_eq_oddSubseq]
  have hF_comp : IsType2Computable F := by
    rw [hF_eq]; exact (hPost.comp isType2Computable_sndStream).comp (hFext_comp.comp hPre)
  refine isComputableProblem_iff.mpr
    ⟨F, hF_comp, Problem.isPartialRealizer_iff.mpr fun u U hUu _ ↦ ?_⟩
  rw [lfShrinkOp_ρX, Representation.mem_seqRep_iff] at hUu
  have hUu' : U ∈ (openSetRep M.stdBallNum.shift).seqRep (fun k ↦ g₁ (u k)) := by
    rw [Representation.mem_seqRep_iff]; intro i
    have h0 := mem_openSetRep_iff.mp (hUu i)
    refine mem_openSetRep_iff.mpr (h0.trans (Set.ext fun x ↦ ?_))
    simp only [mem_openSetOfName_iff, unpairSeq_apply]; refine exists_congr fun l ↦ ?_
    cases u (Nat.pair i l) <;> simp [g₁]
  obtain ⟨w, hw, ⟨W, V⟩, hw_rep, Y, hYV, hYU, hWV⟩ := hFext_real hUu'
  rw [lfShrinkExtendedOp_ρY, Representation.mem_prod_iff, mem_lfRep2_iff] at hw_rep
  rcases hw_rep.2 with ⟨hV_p, hV_q, hV_r⟩
  let w' : ℕ → ℕ := fun k ↦ if k % 2 = 0 then g₂ (oddSubseq w k) else oddSubseq w k
  have hev : evenSubseq w' = fun k ↦ g₂ (evenSubseq (oddSubseq w) k) := by
    ext k; simp only [w', evenSubseq_apply]; rw [ite_eq_left_iff.mpr fun h ↦ by omega]
  have hodd : oddSubseq w' = oddSubseq (oddSubseq w) := by
    ext k; simp only [w', oddSubseq_apply]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  refine ⟨w', Part.mem_bind_iff.mpr ⟨w, hw, Part.mem_some _⟩, V, ?_,
    fun i ↦ (hWV i).1.trans (hWV i).2, hYV.symm.trans hYU⟩
  rw [lfShrinkOp_ρY, mem_lfRep2_iff, hev, hodd]
  refine ⟨fun i ↦ mem_openSetRep_iff.mpr ?_, hV_q, hV_r⟩
  have h0 := mem_openSetRep_iff.mp (hV_p i)
  refine h0.trans (Set.ext fun x ↦ ?_); simp only [mem_openSetOfName_iff, unpairSeq_apply]
  refine exists_congr fun l ↦ ?_
  rcases evenSubseq (oddSubseq w) (Nat.pair i l) with _ | _ | b <;>
    simp [g₂, M.stdBallNum.shift_zero]

end CorLFShrink

end Papers.arxiv_1801_10280
