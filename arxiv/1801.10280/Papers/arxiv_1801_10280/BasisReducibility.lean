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

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools
import TauCeti.Computability.RE

/-!
# Basis Formal-Inclusion Reducibility and Hyperspace Operations

This module formalizes Section 2 hyperspace computability operations and formal-inclusion
reducibility (Lemma 1) from Robert Kenny, *"Dugundji systems and a retract characterization
of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- Binary and countable union/intersection computability for `openSetRep` and `closedSetRep`.
- Repaired Lemma 1 (`repLe_openSetRep_of_isRefinedInclusion`,
  `repLe_closedSetRep_of_isRefinedInclusion`), proving `δ' ≤ δ` from a c.e. refined inclusion.
- Explicit halting-set counterexamples (`exists_not_repLe_openSetRep_of_isRefinedInclusion`,
  `exists_not_repLe_closedSetRep_of_isRefinedInclusion`) refuting the reversed inequality `δ ≤ δ'`
  printed in `short5crev2.tex` (L551–559).

## Source correspondence

- `short5crev2.tex`, Section 2:
  - Lemma 1 (L551–582): `repLe_openSetRep_of_isRefinedInclusion`,
    `repLe_closedSetRep_of_isRefinedInclusion`,
    `exists_not_repLe_openSetRep_of_isRefinedInclusion`,
    `exists_not_repLe_closedSetRep_of_isRefinedInclusion`.

## Formalization Notes

- Lemma 1 (`short5crev2.tex` L551–559) concludes `δ ≤ δ'`
  (`RepLe (openSetRep α) (openSetRep β)`), whereas its proof (L560–582) maps a `β`-name `p`
  to an
  `α`-name `F(p)`, establishing `δ' ≤ δ` (`RepLe (openSetRep β) (openSetRep α)`). Both the
  open-set and closed-set forms of the stated `δ ≤ δ'` direction fail in general even on `X = ℕ`
  with nonempty basis elements.
-/

public section

open scoped Topology
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Basic union and intersection helpers for `openSetRep` and `closedSetRep` -/

section HyperspaceHelpers

/-- Interleaving two `openSetRep α`-names produces an `openSetRep α`-name of the union. -/
theorem openSetOfName_interleaveSeq {X : Type*} (α : ℕ → Set X) (p q : ℕ → ℕ) :
    openSetOfName α (interleaveSeq p q) = openSetOfName α p ∪ openSetOfName α q := by
  ext x; simp only [mem_openSetOfName_iff, Set.mem_union]; constructor
  · rintro ⟨i, hge, hx⟩; rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by simpa [← pairStream_eq_interleaveSeq] using hge,
        by simpa [← pairStream_eq_interleaveSeq] using hx⟩
    · exact Or.inr ⟨k, by simpa [← pairStream_eq_interleaveSeq] using hge,
        by simpa [← pairStream_eq_interleaveSeq] using hx⟩
  · rintro (⟨k, hge, hx⟩ | ⟨k, hge, hx⟩)
    · exact ⟨2 * k, by simpa [← pairStream_eq_interleaveSeq] using hge,
        by simpa [← pairStream_eq_interleaveSeq] using hx⟩
    · exact ⟨2 * k + 1, by simpa [← pairStream_eq_interleaveSeq] using hge,
        by simpa [← pairStream_eq_interleaveSeq] using hx⟩

private lemma eq_interleaveSeq_subseq (w : ℕ → ℕ) :
    w = interleaveSeq (evenSubseq w) (oddSubseq w) := by
  rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, ← pairStream_eq_interleaveSeq,
    pairStream_fstStream_sndStream]

/-- Binary union on `OpenSets X` is computable with respect to `openSetRep α`. -/
theorem isComputableMap_openSet_union {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    IsComputableMap ((openSetRep α).prod (openSetRep α)) (openSetRep α)
      ((fun UV : OpenSets X × OpenSets X ↦
          (⟨UV.1.1 ∪ UV.2.1, UV.1.2.union UV.2.2⟩ : OpenSets X)) :
        OpenSets X × OpenSets X →. OpenSets X) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w UV hUV ↦ ?_⟩
  obtain ⟨hU, hV⟩ := Representation.mem_prod_iff.mp hUV; rw [mem_openSetRep_iff] at hU hV
  refine ⟨w, Part.mem_some w, mem_openSetRep_iff.mpr ?_⟩
  conv_rhs => rw [eq_interleaveSeq_subseq w]
  rw [openSetOfName_interleaveSeq, ← hU, ← hV]

/-- Binary intersection on `ClosedSets X` is computable with respect to `closedSetRep α`. -/
theorem isComputableMap_closedSet_inter {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) :
    IsComputableMap ((closedSetRep α).prod (closedSetRep α)) (closedSetRep α)
      ((fun AB : ClosedSets X × ClosedSets X ↦
          (⟨AB.1.1 ∩ AB.2.1, AB.1.2.inter AB.2.2⟩ : ClosedSets X)) :
        ClosedSets X × ClosedSets X →. ClosedSets X) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w AB hAB ↦ ?_⟩
  obtain ⟨hA, hB⟩ := Representation.mem_prod_iff.mp hAB; rw [mem_closedSetRep_iff] at hA hB
  refine ⟨w, Part.mem_some w, mem_closedSetRep_iff.mpr ?_⟩
  conv_rhs => rw [eq_interleaveSeq_subseq w]
  rw [openSetOfName_interleaveSeq, Set.compl_union, ← hA, ← hB]

/-- Countably tupling `openSetRep α`-names produces an `openSetRep α`-name of the union. -/
theorem openSetOfName_tupleStream {X : Type*} (α : ℕ → Set X) (ps : ℕ → ℕ → ℕ) :
    openSetOfName α (tupleStream ps) = ⋃ k : ℕ, openSetOfName α (ps k) := by
  ext x; simp only [mem_openSetOfName_iff, Set.mem_iUnion]
  exact ⟨fun ⟨idx, hge, hx⟩ ↦ ⟨idx.unpair.1, idx.unpair.2,
      by simpa [tupleStream_apply] using hge, by simpa [tupleStream_apply] using hx⟩,
    fun ⟨k, i, hge, hx⟩ ↦ ⟨Nat.pair k i, by rwa [tupleStream_pair], by rwa [tupleStream_pair]⟩⟩

/-- Countable union on `OpenSets X` is computable with respect to `(openSetRep α).seqRep`. -/
theorem isComputableMap_openSet_iUnion {X : Type*} [TopologicalSpace X] (α : BasisNumbering X) :
    IsComputableMap (openSetRep α).seqRep (openSetRep α)
      ((fun U : ℕ → OpenSets X ↦
          (⟨⋃ k, (U k).1, isOpen_iUnion fun k ↦ (U k).2⟩ : OpenSets X)) :
        (ℕ → OpenSets X) →. OpenSets X) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w U hU ↦ ?_⟩
  rw [Representation.mem_seqRep_iff] at hU
  refine ⟨w, Part.mem_some w, mem_openSetRep_iff.mpr ?_⟩
  conv_rhs => rw [show w = tupleStream (unpairSeq w) by
    rw [← untupleStream_eq_unpairSeq, tupleStream_untupleStream]]
  rw [openSetOfName_tupleStream]; ext x; simp only [Set.mem_iUnion]
  exact exists_congr fun k ↦ by rw [mem_openSetRep_iff.mp (hU k)]

/-- Countable intersection on `ClosedSets X` is computable with respect to
`(closedSetRep α).seqRep`. -/
theorem isComputableMap_closedSet_iInter {X : Type*} [TopologicalSpace X]
    (α : BasisNumbering X) :
    IsComputableMap (closedSetRep α).seqRep (closedSetRep α)
      ((fun A : ℕ → ClosedSets X ↦
          (⟨⋂ k, (A k).1, isClosed_iInter fun k ↦ (A k).2⟩ : ClosedSets X)) :
        (ℕ → ClosedSets X) →. ClosedSets X) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w A hA ↦ ?_⟩
  rw [Representation.mem_seqRep_iff] at hA
  refine ⟨w, Part.mem_some w, mem_closedSetRep_iff.mpr ?_⟩
  conv_rhs => rw [show w = tupleStream (unpairSeq w) by
    rw [← untupleStream_eq_unpairSeq, tupleStream_untupleStream]]
  rw [openSetOfName_tupleStream, Set.compl_iUnion]; ext x; simp only [Set.mem_iInter]
  exact forall_congr' fun k ↦ by rw [mem_closedSetRep_iff.mp (hA k), Set.mem_compl_iff]

end HyperspaceHelpers

/-! ### Lemma 1 (L551–582), closed-set corollary, and counterexample witness -/

section FormalInclReducibility

private noncomputable def refineOpenName (r : (ℕ × ℕ) → ℕ → Bool) (p : ℕ → ℕ) (k : ℕ) : ℕ :=
  let i := k.unpair.1; let a := k.unpair.2.unpair.1; let s := k.unpair.2.unpair.2
  if 1 ≤ p i ∧ r (a, p i - 1) s = true then a + 1 else 0

private lemma isType2Computable_refineOpenName {r : (ℕ × ℕ) → ℕ → Bool} (hr : Primrec₂ r) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (refineOpenName r p)) := by
  let req : ℕ → ℕ := fun k ↦ k.unpair.1 + 1
  let out : List ℕ → ℕ → ℕ := fun w k ↦
    let pi := w.getD k.unpair.1 0; let a := k.unpair.2.unpair.1; let s := k.unpair.2.unpair.2
    if 1 ≤ pi ∧ r (a, pi - 1) s = true then a + 1 else 0
  have hpi : Computable fun wk : List ℕ × ℕ ↦ wk.1.getD wk.2.unpair.1 0 :=
    comp_getD (0 : ℕ) Computable.fst (computable_unpair1.comp Computable.snd)
  have ha : Computable fun wk : List ℕ × ℕ ↦ wk.2.unpair.2.unpair.1 :=
    computable_unpair21.comp Computable.snd
  have hs : Computable fun wk : List ℕ × ℕ ↦ wk.2.unpair.2.unpair.2 :=
    computable_unpair22.comp Computable.snd
  have hout : Computable₂ out :=
    (Computable.cond (comp_and (comp_le (Computable.const 1) hpi)
      (hr.to_comp.comp (ha.pair (Computable.pred.comp hpi)) hs))
      (Computable.succ.comp ha) (Computable.const 0)).to₂.of_eq fun _ ↦ by simp [out]
  exact isType2Computable_of_fixed_req (Computable.succ.comp computable_unpair1) hout
    (fun u v k huv hle ↦ by
      dsimp only [out, req] at hle ⊢; rw [getD_prefixWord_of_lt_le huv (by omega)])
    (fun p k ↦ by
      dsimp only [out, req, refineOpenName]; rw [getD_prefixWord p (Nat.lt_succ_self _) 0])

private lemma openSetOfName_refineOpenName {X : Type*} {α β : ℕ → Set X} {rel : ℕ → ℕ → Prop}
    {r : (ℕ × ℕ) → ℕ → Bool} (hform : IsFormalInclusion α β rel)
    (hax1 : FormalInclAx1 α β rel) (hr : ∀ a b, rel a b ↔ ∃ s, r (a, b) s = true)
    (p : ℕ → ℕ) : openSetOfName α (refineOpenName r p) = openSetOfName β p := by
  rw [isFormalInclusion_iff] at hform; rw [formalInclAx1_iff] at hax1
  ext x; simp only [mem_openSetOfName_iff]; constructor
  · rintro ⟨k, hge, hx⟩
    dsimp only [refineOpenName] at hge hx; split_ifs at hge hx with hcond
    · rw [Nat.add_sub_cancel] at hx
      exact ⟨k.unpair.1, hcond.1, hform ((hr _ _).mpr ⟨k.unpair.2.unpair.2, hcond.2⟩) hx⟩
    · omega
  · rintro ⟨i, hge, hx⟩
    obtain ⟨a, hxa, hrel⟩ := hax1 (p i - 1) x hx; obtain ⟨s, hs⟩ := (hr a (p i - 1)).mp hrel
    let k := Nat.pair i (Nat.pair a s)
    have hval : refineOpenName r p k = a + 1 := by
      dsimp only [refineOpenName, k]
      rw [Nat.unpair_pair, Nat.unpair_pair, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, hs⟩ h]
    exact ⟨k, by omega, by rwa [hval, Nat.add_sub_cancel]⟩

/-- **Lemma 1 (repaired direction, Section 2, L551–582)**: if `rel` is a c.e.
refined inclusion of `α` with respect to `β`, then `openSetRep β ≤ openSetRep α`. -/
theorem repLe_openSetRep_of_isRefinedInclusion {X : Type*} [TopologicalSpace X]
    {α β : BasisNumbering X} {rel : ℕ → ℕ → Prop}
    (hce : IsCERel rel) (href : IsRefinedInclusion α β rel) :
    RepLe (openSetRep β) (openSetRep α) := by
  obtain ⟨r, hr, hr_iff⟩ := rePred_iff_exists_primrec₂_bool.mp (isCERel_iff.mp hce)
  rw [isRefinedInclusion_iff] at href; rw [repLe_iff, isComputableMap_iff]
  refine ⟨_, isType2Computable_refineOpenName hr, isRealizer_lift_iff.mpr fun p U hUp ↦ ?_⟩
  rw [mem_openSetRep_iff] at hUp
  refine ⟨refineOpenName r p, Part.mem_some _, mem_openSetRep_iff.mpr ?_⟩
  rw [openSetOfName_refineOpenName href.1 href.2 (fun a b ↦ hr_iff (a, b)) p, ← hUp]

/-- Closed-set corollary to Lemma 1: if `rel` is a c.e. refined inclusion of `α` with
respect to `β`, then `closedSetRep β ≤ closedSetRep α`. -/
theorem repLe_closedSetRep_of_isRefinedInclusion {X : Type*} [TopologicalSpace X]
    {α β : BasisNumbering X} {rel : ℕ → ℕ → Prop}
    (hce : IsCERel rel) (href : IsRefinedInclusion α β rel) :
    RepLe (closedSetRep β) (closedSetRep α) := by
  obtain ⟨r, hr, hr_iff⟩ := rePred_iff_exists_primrec₂_bool.mp (isCERel_iff.mp hce)
  rw [isRefinedInclusion_iff] at href; rw [repLe_iff, isComputableMap_iff]
  refine ⟨_, isType2Computable_refineOpenName hr, isRealizer_lift_iff.mpr fun p A hAp ↦ ?_⟩
  rw [mem_closedSetRep_iff] at hAp
  refine ⟨refineOpenName r p, Part.mem_some _, mem_closedSetRep_iff.mpr ?_⟩
  rw [openSetOfName_refineOpenName href.1 href.2 (fun a b ↦ hr_iff (a, b)) p, ← hAp]

private noncomputable def ceCounterAlphaFun (K : Set ℕ) (n : ℕ) : Set ℕ := by
  classical
  exact if n.unpair.2 % 2 = 0 then {n.unpair.2 / 2}
    else if n.unpair.1 ∈ K then {n.unpair.2 / 2 + 1} else {0, n.unpair.2 / 2 + 1}

private def ceCounterBetaFun (n : ℕ) : Set ℕ :=
  if n % 2 = 0 then {n / 2} else {0, n / 2 + 1}

private lemma exists_ceCounter_basis :
    ∃ (α β : BasisNumbering ℕ) (rel : ℕ → ℕ → Prop),
      (∀ a, (α a).Nonempty) ∧ (∀ b, (β b).Nonempty) ∧
      IsCERel rel ∧ IsRefinedInclusion α β rel ∧
      (∀ m, α (Nat.pair m 1) =
        by classical exact if m ∈ Nat.Partrec.diagonalHaltingSet then {1} else {0, 1}) ∧
      (∀ b, β b = ceCounterBetaFun b) := by
  classical
  let K : Set ℕ := Nat.Partrec.diagonalHaltingSet
  have hm₀_ex : ∃ m₀ : ℕ, m₀ ∉ K := by
    by_contra h; push Not at h
    exact PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
      ((show (· ∈ Kᶜ) = fun _ ↦ False by ext m; simp [h m]) ▸ PaperLib.REPred.false)
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  let α : BasisNumbering ℕ :=
    { toFun := ceCounterAlphaFun K, isOpen_apply := fun _ ↦ isOpen_discrete _
      isTopologicalBasis_range := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ _ ↦ isOpen_discrete _) fun x U hxU _ ↦
          ⟨{x}, ⟨Nat.pair m₀ (2 * x), by
            dsimp only [ceCounterAlphaFun]; rw [Nat.unpair_pair, ite_eq_left_iff.mpr (by omega)]
            simp⟩, rfl, Set.singleton_subset_iff.mpr hxU⟩ }
  let β : BasisNumbering ℕ :=
    { toFun := ceCounterBetaFun, isOpen_apply := fun _ ↦ isOpen_discrete _
      isTopologicalBasis_range := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ _ ↦ isOpen_discrete _) fun x U hxU _ ↦
          ⟨{x}, ⟨2 * x, by
              dsimp only [ceCounterBetaFun]; rw [ite_eq_left_iff.mpr (by omega)]; simp⟩,
            rfl, Set.singleton_subset_iff.mpr hxU⟩ }
  let rel : ℕ → ℕ → Prop := fun a b ↦ a.unpair.2 = b
  have hce : IsCERel rel := isCERel_iff.mpr (Computable.computablePred
    (comp_eq (computable_unpair2.comp Computable.fst) Computable.snd)).to_re
  have href : IsRefinedInclusion α β rel := by
    rw [isRefinedInclusion_iff, isFormalInclusion_iff, formalInclAx1_iff]
    refine ⟨fun a b hab x hx ↦ ?_, fun b x hx ↦ ?_⟩
    · change a.unpair.2 = b at hab; change x ∈ ceCounterAlphaFun K a at hx
      change x ∈ ceCounterBetaFun b; dsimp only [ceCounterAlphaFun, ceCounterBetaFun] at hx ⊢
      rw [hab] at hx; split_ifs at hx with hev hmem
      · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]; simp only [Set.mem_singleton_iff] at hx
        simp [hx]
      · rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hev]
    · refine ⟨Nat.pair m₀ b, ?_, congrArg Prod.snd (Nat.unpair_pair m₀ b)⟩
      change x ∈ ceCounterAlphaFun K (Nat.pair m₀ b); change x ∈ ceCounterBetaFun b at hx
      dsimp only [ceCounterAlphaFun, ceCounterBetaFun] at hx ⊢; rw [Nat.unpair_pair]
      by_cases hev : b % 2 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hx ⊢; exact hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev] at hx ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm₀]; exact hx
  refine ⟨α, β, rel, fun a ↦ ?_, fun b ↦ ?_, hce, href, fun m ↦ ?_, fun _ ↦ rfl⟩
  · change (ceCounterAlphaFun K a).Nonempty; dsimp only [ceCounterAlphaFun]; split_ifs <;> simp
  · change (ceCounterBetaFun b).Nonempty; dsimp only [ceCounterBetaFun]; split_ifs <;> simp
  · change ceCounterAlphaFun K (Nat.pair m 1) = _
    dsimp only [ceCounterAlphaFun, K]; rw [Nat.unpair_pair, ite_eq_right_iff.mpr (by omega)]; simp

/-- Counterexample showing the verbatim direction `δ ≤ δ'` (`RepLe (openSetRep α) (openSetRep β)`)
stated in Lemma 1 (`short5crev2.tex` L558) is false in general, even on `X = ℕ` with
nonempty basis elements. -/
theorem exists_not_repLe_openSetRep_of_isRefinedInclusion :
    ∃ (X : Type) (_ : TopologicalSpace X) (α β : BasisNumbering X) (rel : ℕ → ℕ → Prop),
      (∀ a, (α a).Nonempty) ∧ (∀ b, (β b).Nonempty) ∧
      IsCERel rel ∧ IsRefinedInclusion α β rel ∧ ¬ RepLe (openSetRep α) (openSetRep β) := by
  obtain ⟨α, β, rel, hαne, hβne, hce, href, hαm, hβ⟩ := exists_ceCounter_basis
  refine ⟨ℕ, inferInstance, α, β, rel, hαne, hβne, hce, href, fun hrep ↦ ?_⟩
  obtain ⟨F, hF_comp, hF_real⟩ := repLe_iff_exists_realizer.mp hrep
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF_comp
  let test : List ℕ → Bool := fun l ↦ anyLt l.length fun i ↦
    let c := l.getD i 0; decide (1 ≤ c) && (decide (c - 1 = 0) || decide ((c - 1) % 2 = 1))
  have htest_comp : Computable test := by
    have hc : Computable fun li : List ℕ × ℕ ↦ li.1.getD li.2 0 :=
      comp_getD (0 : ℕ) Computable.fst Computable.snd
    exact computable_anyLt Computable.list_length (comp_and (comp_le (Computable.const 1) hc)
      (comp_or (comp_eq (Computable.pred.comp hc) (Computable.const 0))
        (comp_eq (Primrec.nat_mod.to_comp.comp (Computable.pred.comp hc) (Computable.const 2))
          (Computable.const 1)))).to₂
  have hpref : Computable fun mn : ℕ × ℕ ↦ prefixWord (fun _ : ℕ ↦ Nat.pair mn.1 1 + 1) mn.2 :=
    (Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (Computable.succ.comp (comp_npair (Computable.fst.comp Computable.fst)
        (Computable.const 1))).to₂).of_eq fun _ ↦
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hpred : ComputablePred fun mn : ℕ × ℕ ↦
      test (φ (prefixWord (fun _ : ℕ ↦ Nat.pair mn.1 1 + 1) mn.2)) = true :=
    Computable.computablePred
      (comp_eq (htest_comp.comp (hφ_comp.comp hpref)) (Computable.const true))
  have hre : REPred (· ∈ (Nat.Partrec.diagonalHaltingSet : Set ℕ)ᶜ) := by
    refine (ComputablePred.rePred_exists (p := fun m n ↦
        test (φ (prefixWord (fun _ : ℕ ↦ Nat.pair m 1 + 1) n)) = true) hpred).of_eq fun m ↦ ?_
    let p : ℕ → ℕ := fun _ ↦ Nat.pair m 1 + 1
    have hU_mem : (⟨α (Nat.pair m 1), isOpen_discrete _⟩ : OpenSets ℕ) ∈ openSetRep α p := by
      refine mem_openSetRep_iff.mpr (Set.ext fun x ↦ ?_); simp only [mem_openSetOfName_iff, p]
      exact ⟨fun hx ↦ ⟨0, by omega, by rwa [Nat.add_sub_cancel]⟩,
        fun ⟨_, _, hx⟩ ↦ by rwa [Nat.add_sub_cancel] at hx⟩
    obtain ⟨q, hq_mem, hq_rep⟩ := hF_real hU_mem
    have hU_eq : α (Nat.pair m 1) = openSetOfName β q := mem_openSetRep_iff.mp hq_rep
    have h0_iff : (0 : ℕ) ∈ α (Nat.pair m 1) ↔ m ∉ Nat.Partrec.diagonalHaltingSet := by
      rw [hαm m]; by_cases hm : m ∈ Nat.Partrec.diagonalHaltingSet <;> simp [hm]
    have h0_beta : ∀ b, (0 : ℕ) ∈ β b ↔ b = 0 ∨ b % 2 = 1 := fun b ↦ by
      rw [hβ b]; dsimp only [ceCounterBetaFun]; by_cases hev : b % 2 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]; simp only [Set.mem_singleton_iff]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]; simp; omega
    constructor
    · rintro ⟨n, hn⟩; dsimp only [test] at hn; rw [anyLt_eq_true_iff] at hn
      obtain ⟨i, hi, hci⟩ := hn
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hci
      have hqi : q i = (φ (prefixWord p n)).getD i 0 := by
        have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp hq_mem).2 n
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact PiNat.mem_wordCylinder_iff.mp hcyl i hi
      exact h0_iff.mp (hU_eq ▸ mem_openSetOfName_iff.mpr
        ⟨i, hqi ▸ hci.1, (h0_beta (q i - 1)).mpr (hqi ▸ hci.2)⟩)
    · intro hm
      obtain ⟨i, hqi_ge, h0β⟩ := mem_openSetOfName_iff.mp (hU_eq ▸ (h0_iff.mpr hm))
      obtain ⟨n, hn⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hq_mem) i
      obtain ⟨hi_len, hi_val⟩ := List.getElem?_eq_some_iff.mp hn
      have hget : (φ (prefixWord p n)).getD i 0 = q i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some, hi_val]
      refine ⟨n, ?_⟩; dsimp only [test]; rw [anyLt_eq_true_iff]; refine ⟨i, hi_len, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; rw [hget]
      exact ⟨hqi_ge, (h0_beta (q i - 1)).mp h0β⟩
  exact PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet hre

/-- Closed-set counterexample showing `RepLe (closedSetRep α) (closedSetRep β)` is likewise false
under the hypotheses of Lemma 1 (`short5crev2.tex` L558). -/
theorem exists_not_repLe_closedSetRep_of_isRefinedInclusion :
    ∃ (X : Type) (_ : TopologicalSpace X) (α β : BasisNumbering X) (rel : ℕ → ℕ → Prop),
      (∀ a, (α a).Nonempty) ∧ (∀ b, (β b).Nonempty) ∧
      IsCERel rel ∧ IsRefinedInclusion α β rel ∧ ¬ RepLe (closedSetRep α) (closedSetRep β) := by
  obtain ⟨X, hT, α, β, rel, hαne, hβne, hce, href, hnot⟩ :=
    exists_not_repLe_openSetRep_of_isRefinedInclusion
  refine ⟨X, hT, α, β, rel, hαne, hβne, hce, href, fun hclosed ↦ hnot ?_⟩
  obtain ⟨F, hF_comp, hF_real⟩ := repLe_iff_exists_realizer.mp hclosed
  refine repLe_iff_exists_realizer.mpr ⟨F, hF_comp, fun p U hUp ↦ ?_⟩
  rw [mem_openSetRep_iff] at hUp
  obtain ⟨q, hq, hAq⟩ := hF_real (show (⟨U.1ᶜ, U.2.isClosed_compl⟩ : ClosedSets X) ∈
    closedSetRep α p by rw [mem_closedSetRep_iff]; change U.1ᶜ = (openSetOfName α p)ᶜ; rw [hUp])
  rw [mem_closedSetRep_iff] at hAq
  exact ⟨q, hq, mem_openSetRep_iff.mpr
    (by simpa using congrArg (compl : Set X → Set X) (show U.1ᶜ = (openSetOfName β q)ᶜ from hAq))⟩

end FormalInclReducibility

end Papers.arxiv_1801_10280
