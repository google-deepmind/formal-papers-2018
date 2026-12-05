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

public import Papers.arxiv_1801_10280.RelContSpace

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Relative Continuity Preimage Operations (Lemma 5 and Corollary 1)

This module formalizes Lemma 5 and its closed-set preimage Corollary 1 (`a_Z`) from
Section 2 of Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`):

- `preimgProblem` (`v_Z`), `isComputableProblem_preimgProblem`: computing open sets `V` with
  `V ∩ dom f = f⁻¹(U)` for `f ∈ RelCont (stdUnpaddedRep αX) (stdUnpaddedRep αY) Z`.
- `closedPreimgProblem` (`a_Z`), `isComputableProblem_closedPreimgProblem`: closed-set preimage
  operation `C ∩ dom f = f⁻¹(A)`.

## Source correspondence

- `short5crev2.tex`, Section 2:
  - Lemma 5 (L870–946): `preimgProblem`, `isComputableProblem_preimgProblem`.
  - Corollary 1 (L947–979): `closedPreimgProblem`, `isComputableProblem_closedPreimgProblem`.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Open-set preimage Lemma 5 and closed-set Corollary 1 (`a_Z`, L870–979) -/

section PreimageLemmas

/-- Open-set preimage problem `v_Z : C_Z(X, Y) × Σ⁰₁(Y) ⇉ Σ⁰₁(X)` sending `(f, U)` to open
sets `V` with `V ∩ dom f = f⁻¹(U)` (Lemma 5, L874–877). -/
noncomputable def preimgProblem {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    Problem (RelCont (stdUnpaddedRep αX) (stdUnpaddedRep αY) Z × OpenSets Y) (OpenSets X) where
  ρX := (relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (openSetRep αY)
  ρY := openSetRep αX
  toMultifunction := ⟨fun fU ↦
    {V : OpenSets X | V.1 ∩ fU.1.1.Dom = {x : X | ∃ y ∈ fU.1.1 x, y ∈ fU.2.1}}⟩

/-- Definitional equality for `preimgProblem`. -/
theorem preimgProblem_def {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    preimgProblem αX αY δZ =
      ⟨(relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (openSetRep αY),
       openSetRep αX,
       ⟨fun fU ↦ {V : OpenSets X |
         V.1 ∩ fU.1.1.Dom = {x : X | ∃ y ∈ fU.1.1 x, y ∈ fU.2.1}}⟩⟩ := by rfl

/-- Closed-set preimage problem `a_Z : C_Z(X, Y) × Π⁰₁(Y) ⇉ Π⁰₁(X)` sending `(f, A)` to closed
sets `C` with `C ∩ dom f = f⁻¹(A)` (Corollary 1, L949–952). -/
noncomputable def closedPreimgProblem {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    Problem (RelCont (stdUnpaddedRep αX) (stdUnpaddedRep αY) Z × ClosedSets Y) (ClosedSets X) where
  ρX := (relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (closedSetRep αY)
  ρY := closedSetRep αX
  toMultifunction := ⟨fun fA ↦
    {C : ClosedSets X | C.1 ∩ fA.1.1.Dom = {x : X | ∃ y ∈ fA.1.1 x, y ∈ fA.2.1}}⟩

/-- Definitional equality for `closedPreimgProblem`. -/
theorem closedPreimgProblem_def {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    closedPreimgProblem αX αY δZ =
      ⟨(relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (closedSetRep αY),
       closedSetRep αX,
       ⟨fun fA ↦ {C : ClosedSets X |
         C.1 ∩ fA.1.1.Dom = {x : X | ∃ y ∈ fA.1.1 x, y ∈ fA.2.1}}⟩⟩ := by rfl

private def checkChain (rX : (ℕ × ℕ) → ℕ → Bool) (c d : ℕ) (ch : List (ℕ × ℕ)) : Bool :=
  decide (0 < ch.length) && decide ((ch.getD (ch.length - 1) (0, 0)).1 = d) &&
    allLt ch.length fun i ↦
      let prev := bif decide (i = 0) then c else (ch.getD (i - 1) (0, 0)).1
      rX (prev, (ch.getD i (0, 0)).1) (ch.getD i (0, 0)).2

private lemma exists_checkChain_of_transGen {sqX : ℕ → ℕ → Prop} {rX : (ℕ × ℕ) → ℕ → Bool}
    (hrX : ∀ a b, sqX a b ↔ ∃ s, rX (a, b) s = true) {c d : ℕ} (h : Relation.TransGen sqX c d) :
    ∃ ch : List (ℕ × ℕ), checkChain rX c d ch = true := by
  induction h with
  | @single b hcb =>
    obtain ⟨s, hs⟩ := (hrX _ _).mp hcb
    refine ⟨[(b, s)], ?_⟩; dsimp only [checkChain]; simp [allLt_def, hs]
  | @tail b d _ hbd ih =>
    obtain ⟨ch, hch⟩ := ih; obtain ⟨s, hs⟩ := (hrX b d).mp hbd
    dsimp only [checkChain] at hch ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff] at hch ⊢
    obtain ⟨⟨hlen, hend⟩, hall⟩ := hch
    have hget_lt : ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ) {i : ℕ}, i < l.length →
        (l ++ [x]).getD i (0, 0) = l.getD i (0, 0) := fun l x i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have hget_last : ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ), (l ++ [x]).getD l.length (0, 0) = x :=
      fun l x ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
    refine ⟨ch ++ [(d, s)], ⟨⟨by simp, ?_⟩, fun i hi ↦ ?_⟩⟩
    · rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, hget_last]
    · simp only [List.length_append, List.length_singleton] at hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · have hg1 := hget_lt ch (d, s) hlt
        have hg2 := hget_lt ch (d, s) (by omega : i - 1 < ch.length)
        cases i with
        | zero => rw [hg1]; exact hall 0 hlt
        | succ k => rw [hg1, hg2]; exact hall (k + 1) hlt
      · have hne0 : ch.length ≠ 0 := by omega
        rw [hget_last, hget_lt ch (d, s) (by omega : ch.length - 1 < ch.length)]
        simp only [hne0, decide_false, Bool.cond_false, hend]; exact hs

private lemma transGen_of_checkChain {sqX : ℕ → ℕ → Prop} {rX : (ℕ × ℕ) → ℕ → Bool}
    (hrX : ∀ a b, sqX a b ↔ ∃ s, rX (a, b) s = true) {c d : ℕ} {ch : List (ℕ × ℕ)}
    (h : checkChain rX c d ch = true) : Relation.TransGen sqX c d := by
  dsimp only [checkChain] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff] at h
  obtain ⟨⟨hlen, hend⟩, hall⟩ := h
  have hreach : ∀ k < ch.length, Relation.TransGen sqX c (ch.getD k (0, 0)).1 := by
    intro k; induction k with
    | zero =>
      intro hk; have h0 := hall 0 hk; simp only [decide_true, Bool.cond_true] at h0
      exact Relation.TransGen.single ((hrX _ _).mpr ⟨_, h0⟩)
    | succ k ih =>
      intro hk; have hs := hall (k + 1) hk
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.cond_false,
        Nat.add_sub_cancel] at hs
      exact Relation.TransGen.tail (ih (by omega)) ((hrX _ _).mpr ⟨_, hs⟩)
  exact hend ▸ hreach (ch.length - 1) (by omega)

private lemma computable_checkChain {rX : (ℕ × ℕ) → ℕ → Bool} (hrX : Primrec₂ rX) :
    Computable fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ checkChain rX p.1.1 p.1.2 p.2 := by
  have hc : Computable fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hd : Computable fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ p.1.2 :=
    Computable.snd.comp Computable.fst
  have hch : Computable fun p : (ℕ × ℕ) × List (ℕ × ℕ) ↦ p.2 := Computable.snd
  have hlen := Computable.list_length.comp hch
  have hlast := comp_getD (0, 0) hch (Computable.pred.comp hlen)
  have hhead :=
    comp_and (comp_lt (Computable.const 0) hlen) (comp_eq (Computable.fst.comp hlast) hd)
  have hcur := comp_getD (0, 0) (hch.comp Computable.fst) Computable.snd
  have hprev := Computable.cond (comp_eq Computable.snd (Computable.const 0))
    (hc.comp Computable.fst)
    (Computable.fst.comp
      (comp_getD (0, 0) (hch.comp Computable.fst) (Computable.pred.comp Computable.snd)))
  have hstep : Computable₂ fun (p : (ℕ × ℕ) × List (ℕ × ℕ)) (i : ℕ) ↦
      rX (bif decide (i = 0) then p.1.1 else (p.2.getD (i - 1) (0, 0)).1,
        (p.2.getD i (0, 0)).1) (p.2.getD i (0, 0)).2 :=
    (hrX.to_comp.comp (hprev.pair (Computable.fst.comp hcur)) (Computable.snd.comp hcur)).to₂
  exact (comp_and hhead (computable_allLt hlen hstep)).of_eq fun _ ↦ rfl

private lemma isFormalInclusion_transGen {X : Type*} {α : ℕ → Set X} {sq : ℕ → ℕ → Prop}
    (hform : IsFormalInclusion α α sq) : IsFormalInclusion α α (Relation.TransGen sq) := by
  rw [isFormalInclusion_iff] at hform ⊢
  intro a b hab; induction hab with
  | single h => exact hform h
  | tail _ hbc ih => exact ih.trans (hform hbc)

private lemma exists_transGen_of_mem_list {X : Type*} {α : ℕ → Set X} {sq : ℕ → ℕ → Prop}
    (hax3 : FormalInclAx3 α α sq) :
    ∀ (w : List ℕ), w ≠ [] → ∀ {x : X}, (∀ j < w.length, x ∈ α (w.getD j 0)) →
      ∃ c : ℕ, x ∈ α c ∧ ∀ j < w.length, Relation.TransGen sq c (w.getD j 0) := by
  have hax1 := formalInclAx1_iff.mp hax3.ax1; rw [formalInclAx3_iff] at hax3
  intro w; induction w with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ x hx; cases rest with
    | nil =>
      obtain ⟨c, hxc, hca⟩ := hax1 a x (hx 0 (by simp))
      exact ⟨c, hxc, fun j hj ↦ match j with | 0 => .single hca | _ + 1 => by simp at hj⟩
    | cons b ws =>
      obtain ⟨c₁, hxc₁, hc₁⟩ := ih (by simp) fun j hj ↦ by
        simpa using hx (j + 1) (by simp at hj ⊢; omega)
      obtain ⟨c, hxc, hcc₁, hca⟩ := hax3 c₁ a x ⟨hxc₁, hx 0 (by simp)⟩
      exact ⟨c, hxc, fun j hj ↦ match j with
        | 0 => .single hca
        | k + 1 => .head hcc₁ (hc₁ k (by simp at hj ⊢; omega))⟩

private lemma exists_stdUnpaddedRep_extending {X : Type*} [TopologicalSpace X] [T0Space X]
    {α : BasisNumbering X} {w : List ℕ} {x : X} (hxw : ∀ j < w.length, x ∈ α (w.getD j 0)) :
    ∃ r : ℕ → ℕ, x ∈ stdUnpaddedRep α r ∧ prefixWord r w.length = w := by
  obtain ⟨r₀, hr₀⟩ := (stdUnpaddedRep α).exists_mem x; rw [mem_stdUnpaddedRep_iff] at hr₀
  let r : ℕ → ℕ := fun k ↦ if h : k < w.length then w[k] else r₀ (k - w.length)
  refine ⟨r, mem_stdUnpaddedRep_iff.mpr fun a ↦ ⟨fun hxa ↦ ?_, ?_⟩,
    List.ext_getElem (by simp) fun j hj _ ↦ by
      have hj' : j < w.length := by simpa using hj
      simp [r, hj']⟩
  · obtain ⟨m, hm⟩ := (hr₀ a).mp hxa
    refine ⟨w.length + m, ?_⟩; dsimp only [r]; split_ifs with hlt; · omega
    · rw [Nat.add_sub_cancel_left, hm]
  · rintro ⟨k, rfl⟩; dsimp only [r]; split_ifs with hk
    · simpa [List.getD_eq_getElem?_getD, hk] using hxw k hk
    · exact (hr₀ _).mpr ⟨k - w.length, rfl⟩

private lemma exists_chains_of_forall {rX : (ℕ × ℕ) → ℕ → Bool} {sqX : ℕ → ℕ → Prop}
    (hrX : ∀ a b, sqX a b ↔ ∃ s, rX (a, b) s = true) {c : ℕ} :
    ∀ w : List ℕ, (∀ j < w.length, Relation.TransGen sqX c (w.getD j 0)) →
      ∃ chains : List (List (ℕ × ℕ)), chains.length = w.length ∧
        ∀ j < w.length, checkChain rX c (w.getD j 0) (chains.getD j []) = true := by
  intro w; induction w with
  | nil => intro _; exact ⟨[], rfl, fun j hj ↦ by simp at hj⟩
  | cons a rest ih =>
    intro hall; obtain ⟨ch, hch⟩ := exists_checkChain_of_transGen hrX (hall 0 (by simp))
    obtain ⟨chains, hlen, hrest⟩ := ih fun j hj ↦ by
      simpa using hall (j + 1) (by simp at hj ⊢; omega)
    refine ⟨ch :: chains, by simp [hlen], fun j hj ↦ ?_⟩
    cases j with | zero => simpa using hch | succ k => simpa using hrest k (by simp at hj ⊢; omega)

private abbrev PreimgCode := (List ℕ × List (List (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))

private def interleaveFromList (u w : List ℕ) : List ℕ :=
  (List.range (2 * w.length)).map fun k ↦ bif k.bodd then w.getD k.div2 0 else u.getD (2 * k.div2) 0

private lemma primrec₂_interleaveFromList : Primrec₂ interleaveFromList :=
  (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.list_length.comp Primrec.snd)))
    (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_div2.comp Primrec.snd))
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div2.comp Primrec.snd)))).to₂).to₂

private def preimgCond (φ : List ℕ → List ℕ) (rY rX : (ℕ × ℕ) → ℕ → Bool)
    (u : List ℕ) (d : PreimgCode) : Bool :=
  let w := d.1.1; let chains := d.1.2
  let c := d.2.1.1; let a := d.2.1.2; let i := d.2.2.1; let t := d.2.2.2
  let si := u.getD (2 * i + 1) 0
  let outφ := φ (interleaveFromList u w)
  decide (0 < w.length) && decide (1 ≤ si) && rY (a, si - 1) t &&
    decide (chains.length = w.length) &&
    allLt w.length (fun j ↦ checkChain rX c (w.getD j 0) (chains.getD j [])) &&
    anyLt outφ.length (fun k ↦ decide (outφ.getD k 0 = a))

private lemma computable₂_preimgCond {φ : List ℕ → List ℕ} (hφ : Computable φ)
    {rY rX : (ℕ × ℕ) → ℕ → Bool} (hrY : Primrec₂ rY) (hrX : Primrec₂ rX) :
    Computable₂ (preimgCond φ rY rX) := by
  have hw : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hch : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hc : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have ha : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hi : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have ht : Computable fun ud : List ℕ × PreimgCode ↦ ud.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hsi := comp_getD (0 : ℕ) Computable.fst
    (Computable.succ.comp (comp_mul (Computable.const 2) hi))
  have houtφ := hφ.comp (primrec₂_interleaveFromList.to_comp.comp Computable.fst hw)
  have hchains := computable_allLt (Computable.list_length.comp hw)
    ((computable_checkChain hrX).comp (((hc.comp Computable.fst).pair
      (comp_getD (0 : ℕ) (hw.comp Computable.fst) Computable.snd)).pair
      (comp_getD ([] : List (ℕ × ℕ)) (hch.comp Computable.fst) Computable.snd))).to₂
  have hany := computable_anyLt (Computable.list_length.comp houtφ)
    (comp_eq (comp_getD (0 : ℕ) (houtφ.comp Computable.fst) Computable.snd)
      (ha.comp Computable.fst)).to₂
  have hb12 := comp_and (comp_lt (Computable.const 0) (Computable.list_length.comp hw))
    (comp_le (Computable.const 1) hsi)
  have hb34 := comp_and (hrY.to_comp.comp (ha.pair (Computable.pred.comp hsi)) ht)
    (comp_eq (Computable.list_length.comp hch) (Computable.list_length.comp hw))
  exact (comp_and (comp_and hb12 hb34) (comp_and hchains hany)).to₂.of_eq fun _ ↦ by
    simp [preimgCond, Bool.and_assoc]

private lemma preimgProblem_exists_total_realizer {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {sqX sqY : ℕ → ℕ → Prop} (hXce : IsCERel sqX) (hXform : IsFormalInclusion αX αX sqX)
    (hXax3 : FormalInclAx3 αX αX sqX) (hYce : IsCERel sqY)
    (hYform : IsFormalInclusion αY αY sqY) (hYax1 : FormalInclAx1 αY αY sqY)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧
      ∀ ⦃pqs : ℕ → ℕ⦄ ⦃fU : RelCont (stdUnpaddedRep αX) (stdUnpaddedRep αY) Z × OpenSets Y⦄,
        fU ∈ ((relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (openSetRep αY)) pqs →
        ∃ Vname ∈ F pqs,
          openSetOfName αX Vname ∩ fU.1.1.Dom = {x : X | ∃ y ∈ fU.1.1 x, y ∈ fU.2.1} := by
  obtain ⟨I, hI_comp, hI_real⟩ :=
    isComputableMap_iff.mp (isComputableMap_relContEval (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ)
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hI_comp
  obtain ⟨rX, hrX_prim, hrX_iff⟩ := rePred_iff_exists_primrec₂_bool.mp (isCERel_iff.mp hXce)
  obtain ⟨rY, hrY_prim, hrY_iff⟩ := rePred_iff_exists_primrec₂_bool.mp (isCERel_iff.mp hYce)
  let req : ℕ → ℕ := fun m ↦ (Encodable.decode m : Option PreimgCode).casesOn 0 fun d ↦
    2 * max d.1.1.length (d.2.2.1 + 1)
  let out : List ℕ → ℕ → ℕ := fun u m ↦
    (Encodable.decode m : Option PreimgCode).casesOn 0 fun d ↦
      bif preimgCond φ rY rX u d then d.2.1.1 + 1 else 0
  have hreq : Computable req := (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.snd)))))).to₂).to_comp
  have hout : Computable₂ out :=
    (Computable.option_casesOn (Primrec.decode.comp Primrec.snd).to_comp (Computable.const 0)
      (Computable.cond ((computable₂_preimgCond hφ_comp hrY_prim hrX_prim).comp
        (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.snd.comp Computable.snd))))
        (Computable.const 0)).to₂).to₂
  have hF := isType2Computable_of_fixed_req hreq hout
    (fun u v m huv hle ↦ by
      dsimp only [out, req] at hle ⊢
      cases hdec : (Encodable.decode m : Option PreimgCode) with
      | none => rfl
      | some d =>
        rw [hdec] at hle; dsimp only [Option.casesOn] at hle ⊢
        have hinter_eq : interleaveFromList v d.1.1 = interleaveFromList u d.1.1 :=
          List.map_congr_left fun k hk ↦ by
            have hk_lt : k < 2 * d.1.1.length := List.mem_range.mp hk
            cases k.bodd
            · simp only [Bool.cond_false]; rw [Nat.div2_val]
              exact getD_prefixWord_of_lt_le huv (by omega)
            · rfl
        have hsi_eq := getD_prefixWord_of_lt_le huv (by omega : 2 * d.2.2.1 + 1 < u.length)
        dsimp only [preimgCond]; rw [hinter_eq, hsi_eq])
    (fun _ _ ↦ rfl)
  refine ⟨_, hF, fun pqs fU hfU ↦ ?_⟩
  obtain ⟨hf_mem, hU_mem⟩ := Representation.mem_prod_iff.mp hfU; rw [mem_openSetRep_iff] at hU_mem
  let pq := evenSubseq pqs; let s := oddSubseq pqs
  let Vname : ℕ → ℕ := fun m ↦ out (prefixWord pqs (req m)) m
  refine ⟨Vname, Part.mem_some _, ?_⟩
  have hinter_prefix : ∀ {u w : List ℕ} {r : ℕ → ℕ}, u = prefixWord pqs u.length →
      2 * w.length ≤ u.length → prefixWord r w.length = w →
      interleaveFromList u w = prefixWord (interleaveSeq pq r) (2 * w.length) := by
    intro u w r hu hlen hr
    refine List.ext_getElem (by simp [interleaveFromList]) fun k hk _ ↦ ?_
    simp only [interleaveFromList, List.length_map, List.length_range] at hk
    simp only [interleaveFromList, List.getElem_map, List.getElem_range, getElem_prefixWord]
    have hk2 : k.div2 < w.length := by rw [Nat.div2_val]; omega
    rw [← pairStream_eq_interleaveSeq, pairStream_apply]; cases k.bodd
    · dsimp only [Bool.cond_false]; rw [hu, getD_prefixWord pqs (by rw [Nat.div2_val]; omega) 0]
      rfl
    · dsimp only [Bool.cond_true]; rw [← hr, getD_prefixWord r hk2 0]
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hxV, hxdom⟩; obtain ⟨y, hy⟩ := (PFun.mem_dom _ _).mp hxdom
    obtain ⟨m, hm_ge, hxm⟩ := mem_openSetOfName_iff.mp hxV
    dsimp only [Vname, out] at hm_ge hxm
    cases hdec : (Encodable.decode m : Option PreimgCode) with
    | none => rw [hdec] at hm_ge; dsimp only [Option.casesOn] at hm_ge; omega
    | some d =>
      rw [hdec] at hm_ge hxm; dsimp only [Option.casesOn] at hm_ge hxm
      cases hcond : preimgCond φ rY rX (prefixWord pqs (req m)) d <;> rw [hcond] at hm_ge hxm
      · simp at hm_ge
      simp only [Bool.cond_true, Nat.add_sub_cancel] at hxm; dsimp only [preimgCond] at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff, anyLt_eq_true_iff] at hcond
      obtain ⟨⟨⟨⟨⟨_, hsi⟩, hrY⟩, _⟩, hch⟩, ⟨k, hk, hka⟩⟩ := hcond
      have hreq_eq : req m = 2 * max d.1.1.length (d.2.2.1 + 1) := by dsimp only [req]; rw [hdec]
      have hsi_val : (prefixWord pqs (req m)).getD (2 * d.2.2.1 + 1) 0 = s d.2.2.1 := by
        rw [getD_prefixWord pqs (by rw [hreq_eq]; omega) 0]; rfl
      rw [hsi_val] at hsi hrY
      have hx_w : ∀ j < d.1.1.length, x ∈ αX (d.1.1.getD j 0) := fun j hj ↦
        (isFormalInclusion_iff.mp (isFormalInclusion_transGen hXform))
          (transGen_of_checkChain (fun a b ↦ hrX_iff (a, b)) (hch j hj)) hxm
      obtain ⟨r, hr_rep, hr_pref⟩ := exists_stdUnpaddedRep_extending hx_w
      have hprod : (fU.1, x) ∈ ((relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod
          (stdUnpaddedRep αX)) (interleaveSeq pq r) :=
        Representation.mem_prod_iff.mpr ⟨by simpa [pq] using hf_mem, by simpa using hr_rep⟩
      obtain ⟨q', hq'_mem, hq'_rep⟩ := isRealizer_iff.mp hI_real hprod
        ((relContEval_def (fU.1, x)).symm ▸ hy)
      have hinter := hinter_prefix (u := prefixWord pqs (req m)) (by rw [length_prefixWord])
        (by rw [length_prefixWord, hreq_eq]; omega) hr_pref
      rw [hinter] at hk hka
      have hq'k : q' k = d.2.1.2 := by
        have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq'_mem).2 (2 * d.1.1.length)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hka
        exact (PiNat.mem_wordCylinder_iff.mp hcyl k hk).trans hka
      rw [mem_stdUnpaddedRep_iff] at hq'_rep
      exact ⟨y, hy, hU_mem ▸ mem_openSetOfName_iff.mpr ⟨d.2.2.1, hsi,
        isFormalInclusion_iff.mp hYform ((hrY_iff (d.2.1.2, s d.2.2.1 - 1)).mpr ⟨d.2.2.2, hrY⟩)
          ((hq'_rep _).mpr ⟨k, hq'k⟩)⟩⟩
  · rintro ⟨y, hy, hyU⟩
    rw [hU_mem, mem_openSetOfName_iff] at hyU; obtain ⟨i, hsi, hy_si⟩ := hyU
    obtain ⟨a, hya, hsqY⟩ := (formalInclAx1_iff.mp hYax1) (s i - 1) y hy_si
    obtain ⟨t, ht⟩ := (hrY_iff (a, s i - 1)).mp hsqY
    obtain ⟨r, hr_rep⟩ := (stdUnpaddedRep αX).exists_mem x
    have hprod : (fU.1, x) ∈ ((relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod
        (stdUnpaddedRep αX)) (interleaveSeq pq r) :=
      Representation.mem_prod_iff.mpr ⟨by simpa [pq] using hf_mem, by simpa using hr_rep⟩
    obtain ⟨q', hq'_mem, hq'_rep⟩ := isRealizer_iff.mp hI_real hprod
      ((relContEval_def (fU.1, x)).symm ▸ hy)
    rw [mem_stdUnpaddedRep_iff] at hq'_rep hr_rep
    obtain ⟨k, hqk⟩ := (hq'_rep a).mp hya
    obtain ⟨n₀, hn₀⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq'_mem) k
    let n := max 1 n₀; obtain ⟨hk_len, hk_val⟩ := List.getElem?_eq_some_iff.mp hn₀
    have hpre_φ := (isPrefixMonotone_iff.mp hφ_mono)
      ((prefixWord_isPrefix_iff (p := interleaveSeq pq r) (m := n₀) (n := 2 * n)).mpr (by omega))
    have hk_2n : k < (φ (prefixWord (interleaveSeq pq r) (2 * n))).length :=
      lt_of_lt_of_le hk_len hpre_φ.length_le
    have hk_eq : (φ (prefixWord (interleaveSeq pq r) (2 * n))).getD k 0 = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_2n, Option.getD_some,
        ← hqk, ← hk_val]
      exact (hpre_φ.getElem hk_len).symm
    let w := prefixWord r n; have hw_len : w.length = n := length_prefixWord r n
    obtain ⟨c, hxc, htrans⟩ := exists_transGen_of_mem_list hXax3 w
      (List.ne_nil_of_length_pos (by omega)) fun j hj ↦ by
        rw [getD_prefixWord r (hw_len ▸ hj) 0]; exact (hr_rep (r j)).mpr ⟨j, rfl⟩
    obtain ⟨chains, hch_len, hchains⟩ :=
      exists_chains_of_forall (fun a b ↦ hrX_iff (a, b)) w htrans
    let d : PreimgCode := ((w, chains), ((c, a), (i, t)))
    let m := Encodable.encode d
    have hreq_eq : req m = 2 * max w.length (i + 1) := by
      dsimp only [req, m]; rw [Encodable.encodek]
    have hinter : interleaveFromList (prefixWord pqs (req m)) w =
        prefixWord (interleaveSeq pq r) (2 * n) := by
      have h1 := hinter_prefix (u := prefixWord pqs (req m)) (w := w) (r := r)
        (by rw [length_prefixWord pqs]) (by rw [length_prefixWord pqs, hreq_eq, hw_len]; omega)
        (by rw [hw_len])
      rwa [hw_len] at h1
    have hsi_val : (prefixWord pqs (req m)).getD (2 * i + 1) 0 = s i := by
      rw [getD_prefixWord pqs (by rw [hreq_eq]; omega) 0]; rfl
    have hcond : preimgCond φ rY rX (prefixWord pqs (req m)) d = true := by
      dsimp only [preimgCond, d]; rw [hinter, hsi_val]
      simp only [Bool.and_eq_true, decide_eq_true_eq, allLt_eq_true_iff, anyLt_eq_true_iff]
      refine ⟨⟨⟨⟨⟨by omega, hsi⟩, ht⟩, hch_len⟩, hchains⟩, k, hk_2n, hk_eq⟩
    have hm_val : Vname m = c + 1 := by
      dsimp only [Vname, out, m]; rw [Encodable.encodek]
      dsimp only [Option.casesOn, d]; rw [hcond, Bool.cond_true]
    exact ⟨mem_openSetOfName_iff.mpr
      ⟨m, by rw [hm_val]; omega, by rwa [hm_val, Nat.add_sub_cancel]⟩,
      (PFun.mem_dom _ _).mpr ⟨y, hy⟩⟩

/-- **Lemma 5** (Section 2, L870–946): under c.e. formal inclusions `sqX` (Axiom 3)
and `sqY` (Axiom 1), the open-set preimage operation `preimgProblem` is computable. -/
theorem isComputableProblem_preimgProblem {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {sqX sqY : ℕ → ℕ → Prop} (hXce : IsCERel sqX) (hXform : IsFormalInclusion αX αX sqX)
    (hXax3 : FormalInclAx3 αX αX sqX) (hYce : IsCERel sqY)
    (hYform : IsFormalInclusion αY αY sqY) (hYax1 : FormalInclAx1 αY αY sqY)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    IsComputableProblem (preimgProblem αX αY δZ) := by
  obtain ⟨F, hF_comp, hF⟩ := preimgProblem_exists_total_realizer αX αY hXce hXform hXax3
    hYce hYform hYax1 δZ
  refine isComputableProblem_iff.mpr ⟨F, hF_comp, Problem.isPartialRealizer_iff.mpr
    fun pqs fU hfU _ ↦ ?_⟩
  obtain ⟨Vname, hV_mem, hV_eq⟩ := hF hfU
  exact ⟨Vname, hV_mem, ⟨openSetOfName αX Vname, isOpen_openSetOfName αX Vname⟩,
    mem_openSetRep_iff.mpr rfl, hV_eq⟩

/-- **Corollary 1 (closed-preimage `a_Z`)** (Section 2, L947–979): under the conditions of
Lemma 5, the closed-set preimage operation `closedPreimgProblem` is computable. -/
theorem isComputableProblem_closedPreimgProblem {X Y : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Y] [T0Space Y] (αX : BasisNumbering X) (αY : BasisNumbering Y)
    {sqX sqY : ℕ → ℕ → Prop} (hXce : IsCERel sqX) (hXform : IsFormalInclusion αX αX sqX)
    (hXax3 : FormalInclAx3 αX αX sqX) (hYce : IsCERel sqY)
    (hYform : IsFormalInclusion αY αY sqY) (hYax1 : FormalInclAx1 αY αY sqY)
    {Z : Set X → Prop} (δZ : Representation {S : Set X // Z S}) :
    IsComputableProblem (closedPreimgProblem αX αY δZ) := by
  obtain ⟨F, hF_comp, hF⟩ := preimgProblem_exists_total_realizer αX αY hXce hXform hXax3
    hYce hYform hYax1 δZ
  refine isComputableProblem_iff.mpr ⟨F, hF_comp, Problem.isPartialRealizer_iff.mpr
    fun pqs fA hfA _ ↦ ?_⟩
  obtain ⟨hf_mem, hA_mem⟩ := Representation.mem_prod_iff.mp hfA
  rw [mem_closedSetRep_iff] at hA_mem
  let U : OpenSets Y := ⟨fA.2.1ᶜ, fA.2.2.isOpen_compl⟩
  have hfU_mem : (fA.1, U) ∈
      ((relContRep (stdUnpaddedRep αX) (stdUnpaddedRep αY) δZ).prod (openSetRep αY)) pqs :=
    Representation.mem_prod_iff.mpr
      ⟨hf_mem, mem_openSetRep_iff.mpr (by simpa [U] using congrArg (compl : Set Y → Set Y) hA_mem)⟩
  obtain ⟨Vname, hV_mem, hV_eq⟩ := hF hfU_mem
  let C : ClosedSets X :=
    ⟨(openSetOfName αX Vname)ᶜ, (isOpen_openSetOfName αX Vname).isClosed_compl⟩
  refine ⟨Vname, hV_mem, C, mem_closedSetRep_iff.mpr rfl, ?_⟩
  change C.1 ∩ fA.1.1.Dom = {x : X | ∃ y ∈ fA.1.1 x, y ∈ fA.2.1}
  ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, C]; constructor
  · rintro ⟨hxV, hxdom⟩; obtain ⟨y, hy⟩ := (PFun.mem_dom _ _).mp hxdom
    refine ⟨y, hy, ?_⟩
    by_contra hy_not
    exact hxV ((hV_eq.symm ▸ ⟨y, hy, show y ∈ U.1 from hy_not⟩ :
      x ∈ openSetOfName αX Vname ∩ fA.1.1.Dom).1)
  · rintro ⟨y, hy, hyA⟩
    refine ⟨fun hxV ↦ ?_, (PFun.mem_dom _ _).mpr ⟨y, hy⟩⟩
    obtain ⟨y', hy', hy'U⟩ := (hV_eq ▸ ⟨hxV, (PFun.mem_dom _ _).mpr ⟨y, hy⟩⟩ :
      x ∈ {x : X | ∃ y ∈ fA.1.1 x, y ∈ U.1})
    exact hy'U (Part.mem_unique hy' hy ▸ hyA)

end PreimageLemmas

end Papers.arxiv_1801_10280
