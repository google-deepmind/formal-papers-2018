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

public import Papers.arxiv_1801_10280.LFShrink
public import Papers.arxiv_1801_10280.MetricSubspace
public import Papers.arxiv_1801_10280.BasisShiftEquiv

import PaperLib.Computability.Primrec.NormalForm
import Papers.arxiv_1801_10280.CompTools

/-!
# Sequence Reordering, Continuous Lindelöf Lemma, and Classical Dugundji Systems

This module formalizes Section 3 auxiliary lemmas and classical Dugundji system properties from
Robert Kenny, *"Dugundji systems and a retract characterization of effective
zero-dimensionality"* (`arXiv:1801.10280v5`):

- Lemma 7 (`reorderOp`, `isComputableProblem_reorderOp`).
- Lemma 8 (`iUnion_apply_denseSeq_eq_iUnion`,
  `isComputableMap_totCont_evalDenseSeq`, `isOpen_iUnion_totCont_apply`,
  `isComputableMap_totCont_iUnion`).
- Classical Dugundji facts (`frontier_subset_closure_range_of_isDugundjiSystem`,
  `exists_dugundjiSystem_subset_of_dense`).

## Source correspondence

- `short5crev2.tex`, Section 3:
  - L1117–1126: `frontier_subset_closure_range_of_isDugundjiSystem`,
    `exists_dugundjiSystem_subset_of_dense`.
  - Lemma 7 (L1427–1438): `reorderOp`, `isComputableProblem_reorderOp`.
  - Lemma 8 (L1440–1478): `iUnion_apply_denseSeq_eq_iUnion`,
    `isComputableMap_totCont_evalDenseSeq`, `isOpen_iUnion_totCont_apply`,
    `isComputableMap_totCont_iUnion`.
-/

public section

open scoped Topology ENNReal
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Lemma 7: Reordering nonempty open sets (L1427–1438) -/

section Reorder

/-- Reordering problem `σ` (Lemma 7, L1409–1420): given a sequence `(U_i)_i` of open
sets with infinitely many nonempty members, output an injection `r : ℕ → ℕ` enumerating
`{i | (U i).1.Nonempty}`. -/
def reorderOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    Problem (ℕ → OpenSets X) (ℕ → ℕ) where
  ρX := (openSetRep M.stdBallNum).seqRep
  ρY := Representation.idBaire
  toMultifunction := ⟨fun U ↦ {r | Function.Injective r ∧ Set.range r = {i | (U i).1.Nonempty}}⟩

/-- Definitional equality for `reorderOp`. -/
theorem reorderOp_def {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    reorderOp M =
      { ρX := (openSetRep M.stdBallNum).seqRep
        ρY := Representation.idBaire
        toMultifunction := ⟨fun U ↦
          {r | Function.Injective r ∧ Set.range r = {i | (U i).1.Nonempty}}⟩ } := by rfl

/-- Input representation of `reorderOp`. -/
@[simp] theorem reorderOp_ρX {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (reorderOp M).ρX = (openSetRep M.stdBallNum).seqRep := by rfl

/-- Output representation of `reorderOp`. -/
@[simp] theorem reorderOp_ρY {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    (reorderOp M).ρY = Representation.idBaire := by rfl

/-- Solution membership characterization for `reorderOp`. -/
@[simp] theorem mem_reorderOp_iff {X : Type*} [MetricSpace X] {M : ComputableMetricSpace X}
    {U : ℕ → OpenSets X} {r : ℕ → ℕ} :
    r ∈ (reorderOp M).toMultifunction U ↔
      Function.Injective r ∧ Set.range r = {i | (U i).1.Nonempty} := Iff.rfl

/-- Domain characterization for `reorderOp`. -/
theorem reorderOp_dom {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X)
    {U : ℕ → OpenSets X} :
    U ∈ (reorderOp M).dom ↔ Set.Infinite {i | (U i).1.Nonempty} := by
  rw [Problem.dom_eq, Multifunction.dom_def]
  change (∃ r : ℕ → ℕ, Function.Injective r ∧ Set.range r = {i | (U i).1.Nonempty}) ↔ _
  refine ⟨fun ⟨r, hr, hrg⟩ ↦ hrg ▸ Set.infinite_range_of_injective hr, fun hinf ↦ ?_⟩
  exact ⟨Nat.nth (· ∈ {i | (U i).1.Nonempty}), Nat.nth_strictMono hinf |>.injective,
    Nat.range_nth_of_infinite hinf⟩

private def reorderLoop (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let acc := reorderLoop w n
    if 1 ≤ w.getD n 0 ∧ !anyLt acc.length fun k ↦ decide (acc.getD k 0 = n.unpair.1) then
      acc ++ [n.unpair.1]
    else acc

private def reorderWord (w : List ℕ) : List ℕ := reorderLoop w w.length

private lemma reorderLoop_mono {w : List ℕ} {m n : ℕ} (h : m ≤ n) :
    reorderLoop w m <+: reorderLoop w n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      dsimp only [reorderLoop]; split_ifs
      · exact List.prefix_append _ _
      · exact List.prefix_refl _
    · exact List.prefix_refl _

private lemma reorderLoop_eq_of_prefix {u v : List ℕ} (huv : u <+: v) {n : ℕ} (hn : n ≤ u.length) :
    reorderLoop u n = reorderLoop v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [reorderLoop]
    rw [ih (Nat.le_of_succ_le hn), getD_prefixWord_of_lt_le huv hn]

private lemma reorderLoop_nodup_and_mem {p : ℕ → ℕ} (N : ℕ) :
    (reorderLoop (prefixWord p N) N).Nodup ∧
    ∀ i, i ∈ reorderLoop (prefixWord p N) N ↔ ∃ n < N, 1 ≤ p n ∧ n.unpair.1 = i := by
  induction N with
  | zero => simp [reorderLoop]
  | succ N ih =>
    have heq : reorderLoop (prefixWord p (N + 1)) N = reorderLoop (prefixWord p N) N :=
      (reorderLoop_eq_of_prefix (prefixWord_isPrefix_iff.mpr (Nat.le_succ N))
        (length_prefixWord p N).ge).symm
    obtain ⟨hnodup, hmem⟩ := ih
    dsimp only [reorderLoop]; rw [heq, getD_prefixWord p (Nat.lt_succ_self N) 0]
    have hnot : (!anyLt (reorderLoop (prefixWord p N) N).length fun k ↦
        decide ((reorderLoop (prefixWord p N) N).getD k 0 = N.unpair.1)) = true ↔
        N.unpair.1 ∉ reorderLoop (prefixWord p N) N := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, anyLt_eq_true_iff]
      simp only [decide_eq_true_eq, List.mem_iff_getElem]
      refine not_congr
        ⟨fun ⟨k, hk, heq'⟩ ↦ ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using heq'⟩,
          fun ⟨k, hk, heq'⟩ ↦ ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using heq'⟩⟩
    split_ifs with hc
    · rw [hnot] at hc
      refine ⟨by simpa [List.concat_eq_append] using hnodup.concat hc.2, fun i ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, hmem]
      constructor
      · rintro (⟨n, hn, hp, rfl⟩ | rfl)
        · exact ⟨n, Nat.lt_succ_of_lt hn, hp, rfl⟩
        · exact ⟨N, Nat.lt_succ_self N, hc.1, rfl⟩
      · rintro ⟨n, hn, hp, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact Or.inl ⟨n, hlt, hp, rfl⟩
        · exact Or.inr rfl
    · have hc' : ¬ (1 ≤ p N ∧ N.unpair.1 ∉ reorderLoop (prefixWord p N) N) := by
        simpa only [hnot] using hc
      refine ⟨hnodup, fun i ↦ ?_⟩
      rw [hmem]; constructor
      · rintro ⟨n, hn, hp, rfl⟩; exact ⟨n, Nat.lt_succ_of_lt hn, hp, rfl⟩
      · rintro ⟨n, hn, hp, hni⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact ⟨n, hlt, hp, hni⟩
        · have hmemN : n.unpair.1 ∈ reorderLoop (prefixWord p n) n :=
            by_contra fun hnN ↦ hc' ⟨hp, hnN⟩
          exact (hmem i).mp (hni ▸ hmemN)

/-- **Lemma 7** (Section 3, L1427–1438): the reordering operation `σ` on open-set
sequences with infinitely many nonempty members is computable. -/
theorem isComputableProblem_reorderOp {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    IsComputableProblem (reorderOp M) := by
  have hmono : IsPrefixMonotone reorderWord := isPrefixMonotone_iff.mpr fun u v huv ↦ by
    dsimp only [reorderWord]
    rw [reorderLoop_eq_of_prefix huv le_rfl]
    exact reorderLoop_mono huv.length_le
  have hcomp : Computable reorderWord := by
    have hstep : Computable₂ fun (w : List ℕ) (nacc : ℕ × List ℕ) ↦
        if 1 ≤ w.getD nacc.1 0 ∧
            !anyLt nacc.2.length (fun k ↦ decide (nacc.2.getD k 0 = nacc.1.unpair.1)) then
          nacc.2 ++ [nacc.1.unpair.1]
        else nacc.2 := by
      have hc1 : Computable fun q : List ℕ × (ℕ × List ℕ) ↦ decide (1 ≤ q.1.getD q.2.1 0) :=
        comp_le (Computable.const 1)
          (comp_getD (0 : ℕ) Computable.fst (Computable.fst.comp Computable.snd))
      have hget : Computable fun x : (List ℕ × (ℕ × List ℕ)) × ℕ ↦ x.1.2.2.getD x.2 0 :=
        comp_getD (0 : ℕ) (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd
      have hu1 : Computable fun x : (List ℕ × (ℕ × List ℕ)) × ℕ ↦ x.1.2.1.unpair.1 :=
        computable_unpair1.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      have hc2 : Computable fun q : List ℕ × (ℕ × List ℕ) ↦
          !anyLt q.2.2.length (fun k ↦ decide (q.2.2.getD k 0 = q.2.1.unpair.1)) :=
        comp_not (computable_anyLt
          (Computable.list_length.comp (Computable.snd.comp Computable.snd))
          (comp_eq hget hu1).to₂)
      exact computable₂_mk
        (computable_ite_bool (comp_and hc1 hc2)
          (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
            (computable_unpair1.comp (Computable.fst.comp Computable.snd)))
          (Computable.snd.comp Computable.snd))
        fun _ _ ↦ by simp [Bool.and_eq_true, decide_eq_true_eq]
    exact (Computable.nat_rec Computable.list_length (Computable.const ([] : List ℕ)) hstep).of_eq
      fun w ↦ by
        suffices ∀ n, Nat.rec ([] : List ℕ) (fun n acc ↦
            if 1 ≤ w.getD n 0 ∧
                !anyLt acc.length (fun k ↦ decide (acc.getD k 0 = n.unpair.1)) = true
            then acc ++ [n.unpair.1] else acc) n = reorderLoop w n from this w.length
        intro n; induction n with
        | zero => rfl
        | succ n ih => dsimp only [reorderLoop]; rw [ih]; simp
  refine isComputableProblem_iff.mpr
    ⟨evalWordMachine reorderWord, isType2Computable_iff.mpr ⟨reorderWord, hcomp, hmono, rfl⟩,
      Problem.isPartialRealizer_iff.mpr fun p U hUp hne ↦ ?_⟩
  rw [reorderOp_ρX, Representation.mem_seqRep_iff] at hUp
  have hinf : Set.Infinite {i | (U i).1.Nonempty} := (reorderOp_dom M).mp hne
  have hne_iff : ∀ i, (U i).1.Nonempty ↔ ∃ l : ℕ, 1 ≤ p (Nat.pair i l) := fun i ↦ by
    rw [mem_openSetRep_iff.mp (hUp i)]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
    · obtain ⟨l, hl, _⟩ := mem_openSetOfName_iff.mp hx; exact ⟨l, by simpa using hl⟩
    · refine ⟨M.denseSeq (p (Nat.pair i l) - 1).unpair.1,
        mem_openSetOfName_iff.mpr ⟨l, by simpa using hl, ?_⟩⟩
      rw [unpairSeq_apply, M.stdBallNum_apply, Metric.mem_ball, dist_self]
      exact_mod_cast posRatNum_pos _
  have hword_eq : ∀ n, reorderWord (prefixWord p n) = reorderLoop (prefixWord p n) n :=
    fun n ↦ by dsimp only [reorderWord]; rw [length_prefixWord]
  have hlen : ∀ k : ℕ, ∃ N : ℕ, k < (reorderWord (prefixWord p N)).length := fun k ↦ by
    obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (k + 1)
    have hex : ∀ i ∈ S, ∃ l, 1 ≤ p (Nat.pair i l) := fun i hi ↦ (hne_iff i).mp (hSsub hi)
    choose lFn hlFn using hex
    let N : ℕ := S.sup fun i ↦ if hi : i ∈ S then Nat.pair i (lFn i hi) + 1 else 0
    refine ⟨N, ?_⟩
    have hsub : S ⊆ (reorderWord (prefixWord p N)).toFinset := fun i hi ↦ by
      rw [List.mem_toFinset, hword_eq, (reorderLoop_nodup_and_mem N).2]
      have hle : Nat.pair i (lFn i hi) + 1 ≤ N := by
        simpa [N, hi] using Finset.le_sup
          (f := fun j ↦ if hj : j ∈ S then Nat.pair j (lFn j hj) + 1 else 0) hi
      exact ⟨Nat.pair i (lFn i hi), by omega, hlFn i hi, by simp⟩
    have hle := Finset.card_le_card hsub
    rw [hScard] at hle
    exact lt_of_lt_of_le (Nat.lt_succ_self k) (hle.trans (List.toFinset_card_le _))
  have hdom : (evalWordMachine reorderWord p).Dom := hmono.evalWordMachine_dom_iff.mpr hlen
  let r : ℕ → ℕ := (evalWordMachine reorderWord p).get hdom
  refine ⟨r, Part.get_mem hdom, r, Representation.mem_idBaire_iff.mpr rfl, ?_, ?_⟩
  · intro a b hab
    obtain ⟨N₁, hN₁⟩ := hlen a; obtain ⟨N₂, hN₂⟩ := hlen b
    set N := max N₁ N₂
    have hNa : a < (reorderWord (prefixWord p N)).length :=
      lt_of_lt_of_le hN₁ (hmono.monotone_length_prefixWord p (le_max_left _ _))
    have hNb : b < (reorderWord (prefixWord p N)).length :=
      lt_of_lt_of_le hN₂ (hmono.monotone_length_prefixWord p (le_max_right _ _))
    dsimp only [r] at hab
    rw [hmono.evalWordMachine_get_apply hNa, hmono.evalWordMachine_get_apply hNb] at hab
    have hnd : (reorderWord (prefixWord p N)).Nodup :=
      hword_eq N ▸ (reorderLoop_nodup_and_mem N).1
    exact hnd.getElem_inj_iff.mp hab
  · ext i; constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨N, hN⟩ := hlen k
      dsimp only [r]; rw [hmono.evalWordMachine_get_apply hN]
      have hmem :=
        ((hword_eq N ▸ (reorderLoop_nodup_and_mem N).2) _).mp (List.getElem_mem hN)
      obtain ⟨n, _, hp, hni⟩ := hmem
      rw [← hni]
      exact (hne_iff _).mpr ⟨n.unpair.2, by rwa [Nat.pair_unpair]⟩
    · intro hi
      obtain ⟨l, hl⟩ := (hne_iff i).mp hi
      have hmem : i ∈ reorderWord (prefixWord p (Nat.pair i l + 1)) := by
        rw [hword_eq, (reorderLoop_nodup_and_mem _).2]
        exact ⟨Nat.pair i l, Nat.lt_succ_self _, hl, by simp⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      exact ⟨k, by dsimp only [r]; rw [hmono.evalWordMachine_get_apply hk, hget]⟩

end Reorder

/-! ### Lemma 8: Continuous Lindelöf property (L1440–1478) -/

section CtsLindelof

/-- **Lemma 8 (classical part)** (Section 3, L1440–1449): for any
`(δ_Z, δ_{Σ⁰₁(X)})`-continuous `u : Z → OpenSets X`, `⋃ i, u (ν' i) = ⋃ z, u z`. -/
theorem iUnion_apply_denseSeq_eq_iUnion {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    (M : ComputableMetricSpace X) (M' : ComputableMetricSpace Z) {u : Z → OpenSets X}
    (hu : IsContinuousMap M'.cauchyRep (openSetRep M.stdBallNum) (u : Z →. OpenSets X)) :
    (⋃ i : ℕ, (u (M'.denseSeq i)).1) = ⋃ z : Z, (u z).1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ Set.subset_iUnion (fun z ↦ (u z).1) _) ?_
  intro x hx; obtain ⟨z, hxz⟩ := Set.mem_iUnion.mp hx
  obtain ⟨F, hF_cont, hF_real⟩ := isContinuousMap_iff.mp hu
  obtain ⟨q, hq⟩ := M'.cauchyRep.exists_mem z
  obtain ⟨s, hs, hsu⟩ := isRealizer_lift_iff.mp hF_real hq
  rw [mem_openSetRep_iff] at hsu; rw [hsu, mem_openSetOfName_iff] at hxz
  obtain ⟨k, hk, hxk⟩ := hxz
  obtain ⟨m, hm⟩ := hF_cont.exists_cylinder_eq_of_mem hs (k + 1)
  let M₀ := max m 1
  let j := q (M₀ - 1)
  let r : ℕ → ℕ := fun n ↦ if n < M₀ then q n else j
  have hrc : M'.IsRapidCauchy r := by
    rw [M'.isRapidCauchy_def]; intro a b
    have hq_rc := (M'.isRapidCauchy_def q).mp (M'.mem_cauchyRep_iff.mp hq).1
    dsimp only [r]; by_cases ha : a < M₀ <;> by_cases hb : b < M₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      exact hq_rc a b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hmin : min (a : ℤ) (b : ℤ) = min (a : ℤ) ((M₀ - 1 : ℕ) : ℤ) := by omega
      rw [hmin]; exact hq_rc a (M₀ - 1)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      have hmin : min (a : ℤ) (b : ℤ) = min ((M₀ - 1 : ℕ) : ℤ) (b : ℤ) := by omega
      rw [hmin]; exact hq_rc (M₀ - 1) b
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        dist_self]
      exact zpow_pos (by norm_num) _
  have htend : Filter.Tendsto (fun n ↦ M'.denseSeq (r n)) Filter.atTop (𝓝 (M'.denseSeq j)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M₀, fun n hn ↦ by
      simp [r, Nat.not_lt.mpr hn]⟩)
  have hr_mem : M'.denseSeq j ∈ M'.cauchyRep r := M'.mem_cauchyRep_iff.mpr ⟨hrc, htend⟩
  have hr_cyl : r ∈ PiNat.cylinder q m := PiNat.mem_cylinder_iff.mpr fun n hn ↦ by
    have hlt : n < M₀ := lt_of_lt_of_le hn (le_max_left m 1)
    simp [r, hlt]
  obtain ⟨s', hs', hsu'⟩ := isRealizer_lift_iff.mp hF_real hr_mem
  have hsk : s' k = s k := hm r hr_cyl s' hs' k (Nat.lt_succ_self k)
  rw [mem_openSetRep_iff] at hsu'
  exact Set.mem_iUnion.mpr ⟨j, hsu' ▸ mem_openSetOfName_iff.mpr ⟨k, hsk ▸ hk, hsk ▸ hxk⟩⟩

/-- **Lemma 8 (restriction map `L'`)** (Section 3, L1451–1467): evaluating
`u ∈ C(Z, Σ⁰₁(X))` along `M'.denseSeq` is `([δ_Z → δ_{Σ⁰₁(X)}], δ_{Σ⁰₁(X)}^ω)`-computable. -/
theorem isComputableMap_totCont_evalDenseSeq {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    (M : ComputableMetricSpace X) (M' : ComputableMetricSpace Z) :
    IsComputableMap (totContRep M'.cauchyRep (openSetRep M.stdBallNum))
      (openSetRep M.stdBallNum).seqRep
      ((fun u : TotCont M'.cauchyRep (openSetRep M.stdBallNum) ↦
        fun i ↦ u.apply (M'.denseSeq i)) :
        TotCont M'.cauchyRep (openSetRep M.stdBallNum) →. (ℕ → OpenSets X)) := by
  obtain ⟨E, hE_comp, hE_real⟩ := isComputableMap_iff.mp
    (isComputableMap_relContEval M'.cauchyRep (openSetRep M.stdBallNum) (univSetRep Z))
  obtain ⟨φE, hφE_comp, hφE_mono, rfl⟩ := isType2Computable_iff.mp hE_comp
  let icList : List ℕ → ℕ → List ℕ := fun wPref i ↦
    (List.range (2 * wPref.length)).map fun t ↦ bif t.bodd then i else wPref.getD t.div2 0
  have hic_pref : ∀ i {u v : List ℕ}, u <+: v → icList u i <+: icList v i := by
    intro i u v huv; rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [icList, huv.length_le]) fun t ht _ ↦ ?_
    simp only [icList, List.length_map, List.length_range] at ht
    have hdiv : t.div2 < u.length := by rw [Nat.div2_val]; omega
    simp only [icList, List.getElem_take, List.getElem_map, List.getElem_range]
    cases t.bodd
    · simp only [Bool.cond_false]; rw [getD_prefixWord_of_lt_le huv hdiv]
    · simp
  have hic_pw : ∀ (w : ℕ → ℕ) (n i : ℕ),
      icList (prefixWord w n) i = prefixWord (interleaveSeq w (fun _ ↦ i)) (2 * n) := by
    intro w n i; refine List.ext_getElem (by simp [icList]) fun t ht _ ↦ ?_
    simp only [icList, length_prefixWord, List.length_map, List.length_range] at ht
    have hdiv : t.div2 < n := by rw [Nat.div2_val]; omega
    simp only [icList, List.getElem_map, List.getElem_range, getElem_prefixWord,
      ← pairStream_eq_interleaveSeq, pairStream_apply]
    cases t.bodd
    · simp only [Bool.cond_false]; rw [getD_prefixWord w hdiv 0]
    · simp
  let step : List ℕ → ℕ → Option ℕ := fun wPref k ↦
    (φE (icList wPref k.unpair.1))[k.unpair.2]?
  have hic_comp : Computable₂ icList :=
    computable₂_mk
      (Computable.list_map
        (Primrec.list_range.to_comp.comp
          (comp_mul (Computable.const 2) (Computable.list_length.comp Computable.fst)))
        (Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
          (Computable.snd.comp Computable.fst)
          (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst)
            (Primrec.nat_div2.to_comp.comp Computable.snd))).to₂)
      fun _ _ ↦ rfl
  have hstep_comp : Computable₂ step :=
    (Computable.list_getElem?.comp
      (hφE_comp.comp (hic_comp.comp Computable.fst (computable_unpair1.comp Computable.snd)))
      (computable_unpair2.comp Computable.snd)).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦
    hφE_mono.getElem?_eq_some (hic_pref k.unpair.1 huv) hb
  refine isComputableMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep step),
    IsType2Computable.of_step hstep_comp hcons
      (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff),
    isRealizer_lift_iff.mpr fun w u hu ↦ ?_⟩
  have hq : ∀ i : ℕ, ∃ qᵢ ∈ evalWordMachine φE (interleaveSeq w (fun _ ↦ i)),
      u.apply (M'.denseSeq i) ∈ openSetRep M.stdBallNum qᵢ := fun i ↦ by
    have hev : u.apply (M'.denseSeq i) ∈ relContEval ((u, M'.denseSeq i) :
        TotCont M'.cauchyRep (openSetRep M.stdBallNum) × Z) := by
      rw [relContEval_def]; exact u.apply_mem (M'.denseSeq i)
    have hu' : u ∈ relContRep M'.cauchyRep (openSetRep M.stdBallNum) (univSetRep Z) w := by
      rwa [← totContRep_def]
    exact isRealizer_iff.mp hE_real
      (Representation.mem_prod_iff.mpr
        ⟨by simpa using hu', by simpa using M'.mem_cauchyRep_const i⟩)
      hev
  choose qFn hqFn using hq
  let r := pairSeq qFn
  refine ⟨r, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ?_,
    Representation.mem_seqRep_iff.mpr fun i ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hφE_mono.mem_evalWordMachine_iff_exists_getElem?.mp (hqFn k.unpair.1).1)
      k.unpair.2
    refine ⟨n, ?_⟩; dsimp only [step, r]
    rw [hic_pw, hφE_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hn,
      pairSeq_apply]
  · simpa [r, unpairSeq_pairSeq] using (hqFn i).2

/-- The union `⋃ z : Z, (u.apply z).1` for `u ∈ TotCont M'.cauchyRep (openSetRep M.stdBallNum)`
is open in `X`. -/
theorem isOpen_iUnion_totCont_apply {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    (M : ComputableMetricSpace X) (M' : ComputableMetricSpace Z)
    (u : TotCont M'.cauchyRep (openSetRep M.stdBallNum)) :
    IsOpen (⋃ z : Z, (u.apply z).1) := by
  rw [← iUnion_apply_denseSeq_eq_iUnion M M' (u.coe_apply_eq ▸ u.2.1)]
  exact isOpen_iUnion fun i ↦ (u.apply (M'.denseSeq i)).2

/-- **Lemma 8 (union operator `⋃`)** (Section 3, L1454–1467): the countable
union operator `u ↦ ⋃ z, u(z)` on `C(Z, Σ⁰₁(X))` is computable. -/
theorem isComputableMap_totCont_iUnion {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    (M : ComputableMetricSpace X) (M' : ComputableMetricSpace Z) :
    IsComputableMap (totContRep M'.cauchyRep (openSetRep M.stdBallNum))
      (openSetRep M.stdBallNum)
      ((fun u : TotCont M'.cauchyRep (openSetRep M.stdBallNum) ↦
        (⟨⋃ z : Z, (u.apply z).1, isOpen_iUnion_totCont_apply M M' u⟩ : OpenSets X)) :
        TotCont M'.cauchyRep (openSetRep M.stdBallNum) →. OpenSets X) := by
  obtain ⟨F, hF_comp, hF_real⟩ :=
    isComputableMap_iff.mp (isComputableMap_totCont_evalDenseSeq M M')
  refine isComputableMap_iff.mpr ⟨F, hF_comp, isRealizer_lift_iff.mpr fun w u hu ↦ ?_⟩
  obtain ⟨p, hp, hseq⟩ := isRealizer_lift_iff.mp hF_real hu
  rw [Representation.mem_seqRep_iff] at hseq
  refine ⟨p, hp, mem_openSetRep_iff.mpr ?_⟩
  change (⋃ z : Z, (u.apply z).1) = openSetOfName M.stdBallNum p
  rw [← iUnion_apply_denseSeq_eq_iUnion M M' (u.coe_apply_eq ▸ u.2.1)]
  ext x; simp only [Set.mem_iUnion, mem_openSetOfName_iff]
  constructor
  · rintro ⟨i, hxi⟩; rw [mem_openSetRep_iff.mp (hseq i), mem_openSetOfName_iff] at hxi
    obtain ⟨l, hl, hxl⟩ := hxi; exact ⟨Nat.pair i l, by simpa using hl, by simpa using hxl⟩
  · rintro ⟨k, hk, hxk⟩
    exact ⟨k.unpair.1, mem_openSetRep_iff.mp (hseq k.unpair.1) ▸
      mem_openSetOfName_iff.mpr ⟨k.unpair.2, by simpa using hk, by simpa using hxk⟩⟩

end CtsLindelof

/-! ### Classical Dugundji system properties (Section 3, L1117–1126) -/

section ClassicalDugundji

/-- If `(V, y)` is a Dugundji system for closed `A`, then `frontier A ⊆ closure (Set.range y)`
(Section 3, L1117–1124). -/
theorem frontier_subset_closure_range_of_isDugundjiSystem {X : Type*} [MetricSpace X]
    {ε : ℝ} (hε : 0 < ε) {A : Set X} (hAc : IsClosed A) {V : ℕ → OpenSets X} {y : ℕ → X}
    (hD : IsDugundjiSystem ε A V y) :
    frontier A ⊆ closure (Set.range y) := by
  intro p hp; rw [Metric.mem_closure_iff]; intro δ hδ
  have hp_A : p ∈ A := hAc.frontier_subset hp
  have hp_not : p ∉ interior A := hp.2
  have h2ε : 0 < 2 + ε := by linarith
  have hnot_sub : ¬ Metric.ball p (δ / (2 + ε)) ⊆ A := fun hsub ↦
    hp_not (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨δ / (2 + ε), div_pos hδ h2ε, hsub⟩))
  obtain ⟨x, hx_ball, hx_nA⟩ := Set.not_subset.mp hnot_sub
  have hx_U : x ∈ ⋃ i, (V i).1 := hD.iUnion_eq_compl.symm ▸ hx_nA
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_U
  have hdist_xy := hD.dist_le i x hxi
  have hinf_le : Metric.infDist x A ≤ dist x p := Metric.infDist_le_dist_of_mem hp_A
  have htri : dist p (y i) ≤ dist p x + dist x (y i) := dist_triangle _ _ _
  rw [Metric.mem_ball, dist_comm] at hx_ball
  have hle : dist p (y i) ≤ (2 + ε) * dist p x := by
    rw [dist_comm x p] at hinf_le
    nlinarith [Metric.infDist_nonneg (x := x) (s := A)]
  refine ⟨y i, Set.mem_range_self i, hle.trans_lt ?_⟩
  calc (2 + ε) * dist p x < (2 + ε) * (δ / (2 + ε)) := mul_lt_mul_of_pos_left hx_ball h2ε
    _ = δ := mul_div_cancel₀ δ h2ε.ne'

/-- Classical existence of a Dugundji system for nonempty closed `A` with reference points in a
dense subset `A' ⊆ A` (Section 3, L1125–1126). -/
theorem exists_dugundjiSystem_subset_of_dense {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) {A A' : Set X} (hAc : IsClosed A) (hAne : A.Nonempty)
    (hsub : A' ⊆ A) (hdense : A ⊆ closure A') :
    ∃ D : DugundjiSys X, (dugundjiProj D).1.1 = A ∧ ∀ i : ℕ, D.1.2 i ∈ A' := by
  classical
  have ⟨a₀, ha₀⟩ := hAne
  obtain ⟨y₀, hy₀, _⟩ := Metric.mem_closure_iff.mp (hdense ha₀) 1 one_pos
  by_cases hAu : A = Set.univ
  · let V : ℕ → OpenSets X := fun _ ↦ ⟨∅, isOpen_empty⟩
    let y : ℕ → X := fun _ ↦ y₀
    have hV_c : (⋃ i, (V i).1)ᶜ = A := by simp [V, hAu]
    have hD : IsDugundjiSystem 1 (⋃ i, (V i).1)ᶜ V y :=
      { isClosed_A := hV_c ▸ hAc, nonempty_A := hV_c ▸ hAne, pos_eps := one_pos,
        locallyFinite_union := fun x hx ↦ by simp [V] at hx,
        iUnion_eq_compl := (compl_compl _).symm, mem_A := fun _ ↦ by rw [hV_c]; exact hsub hy₀,
        dist_le := fun _ _ h ↦ False.elim h,
        tendsto_diam_zero := fun n h ↦ by
          simp only [V, setEDist_empty, tendsto_const_nhds_iff] at h
          exact False.elim (ENNReal.top_ne_zero h) }
    exact ⟨⟨(V, y), hD⟩, by rw [dugundjiProj_val_val]; exact hV_c, fun _ ↦ hy₀⟩
  · let U : ℕ → OpenSets X := fun k ↦
      if (posRatNum k.unpair.2 : ℝ) ≤ Metric.infDist (M.denseSeq k.unpair.1) A / 4 then
        ⟨M.stdBallNum k, M.stdBallNum.isOpen_apply k⟩
      else ⟨∅, isOpen_empty⟩
    have hU_eq : (⋃ k, (U k).1) = Aᶜ := by
      ext x; constructor
      · intro hx; obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx; dsimp only [U] at hxk
        split_ifs at hxk with hk
        · change x ∈ M.stdBallNum k at hxk; rw [M.stdBallNum_apply, Metric.mem_ball] at hxk
          have hqp : (0 : ℝ) < (posRatNum k.unpair.2 : ℝ) := by exact_mod_cast posRatNum_pos _
          have hpos : 0 < Metric.infDist (M.denseSeq k.unpair.1) A := by linarith
          have htri := Metric.infDist_le_infDist_add_dist
            (x := M.denseSeq k.unpair.1) (y := x) (s := A)
          rw [dist_comm] at htri
          have hx_pos : 0 < Metric.infDist x A := by linarith
          exact (hAc.notMem_iff_infDist_pos hAne).mpr hx_pos
        · exact False.elim hxk
      · intro hx
        have hx_pos : 0 < Metric.infDist x A := (hAc.notMem_iff_infDist_pos hAne).mp hx
        obtain ⟨q, hq_pos, hq_lt⟩ :=
          exists_rat_btwn (show (0 : ℝ) < Metric.infDist x A / 8 by linarith)
        have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
        obtain ⟨_, ⟨a, rfl⟩, hxa⟩ :=
          Metric.mem_closure_iff.mp (M.denseRange_denseSeq x) (q : ℝ) hq_pos
        have htri : Metric.infDist x A ≤
            Metric.infDist (M.denseSeq a) A + dist x (M.denseSeq a) :=
          Metric.infDist_le_infDist_add_dist
        have hk_ok : (posRatNum (Nat.pair a (posRatCode q)).unpair.2 : ℝ) ≤
            Metric.infDist (M.denseSeq (Nat.pair a (posRatCode q)).unpair.1) A / 4 := by
          rw [Nat.unpair_pair, posRatNum_posRatCode hq_rat]; linarith
        refine Set.mem_iUnion.mpr ⟨Nat.pair a (posRatCode q), ?_⟩
        dsimp only [U]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_ok h]
        change x ∈ M.stdBallNum (Nat.pair a (posRatCode q))
        rw [M.stdBallNum_apply]
        simp only [Nat.unpair_pair, posRatNum_posRatCode hq_rat, Metric.mem_ball]
        exact hxa
    obtain ⟨sq, αHat, -, -, hForm, hAx3, hzero, hsub_hat, hhat_sub⟩ := exists_shiftBallData M
    obtain ⟨⟨G, F, e⟩, hGF_sol⟩ := effParacProblem_nonempty M.stdBallNum.shift 0
      M.stdBallNum.shift_zero sq hForm hAx3 αHat hzero hsub_hat hhat_sub U
    rw [effParacProblem_def] at hGF_sol
    obtain ⟨hGF, hG_eq⟩ := hGF_sol
    dsimp only at hGF hG_eq
    let V : ℕ → OpenSets X := fun j ↦
      ⟨⋃ (i : ℕ) (_ : e i = j), (G i).1, isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (G i).2⟩
    have hVU : ∀ j, (V j).1 ⊆ (U j).1 := fun j _ hx ↦ by
      obtain ⟨i, hei, hxi⟩ := Set.mem_iUnion₂.mp hx; exact hei ▸ (hGF i).2 ((hGF i).1 hxi)
    have hV_eq : (⋃ j, (V j).1) = Aᶜ := Set.Subset.antisymm
      (Set.iUnion_subset fun j ↦ (hVU j).trans (hU_eq ▸ Set.subset_iUnion (fun k ↦ (U k).1) j))
      (hU_eq ▸ hG_eq ▸ Set.iUnion_subset fun i ↦ Set.subset_iUnion_of_subset (e i)
        (Set.subset_iUnion₂ (s := fun t (_ : e t = e i) ↦ (G t).1) i rfl))
    have hex_y : ∀ j, ∃ yj ∈ A', (V j).1.Nonempty →
        dist (M.denseSeq j.unpair.1) yj <
          (9 / 8 : ℝ) * Metric.infDist (M.denseSeq j.unpair.1) A := by
      intro j; by_cases hj : (V j).1.Nonempty
      · obtain ⟨z, hz⟩ := hj
        have hzU := hVU j hz; dsimp only [U] at hzU
        split_ifs at hzU with hok
        · have hqp : (0 : ℝ) < (posRatNum j.unpair.2 : ℝ) := by exact_mod_cast posRatNum_pos _
          have hd_pos : 0 < Metric.infDist (M.denseSeq j.unpair.1) A := by linarith
          have hcl : closure A' = A := Set.Subset.antisymm (hAc.closure_subset_iff.mpr hsub) hdense
          have hlt : Metric.infDist (M.denseSeq j.unpair.1) A' <
              (9 / 8 : ℝ) * Metric.infDist (M.denseSeq j.unpair.1) A := by
            rw [← Metric.infDist_closure, hcl]; linarith
          obtain ⟨yj, hyj, hdist⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp hlt
          exact ⟨yj, hyj, fun _ ↦ hdist⟩
        · exact False.elim hzU
      · exact ⟨y₀, hy₀, fun h ↦ absurd h hj⟩
    choose y hyA' hyDist using hex_y
    have hV_lf : ∀ x ∈ ⋃ j, (V j).1, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        {j : ℕ | ((V j).1 ∩ W).Nonempty}.Finite := by
      intro x hx; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hxj
      have hFlf := F.2.1; rw [isLFInUnion_def] at hFlf
      obtain ⟨a, S, hxa, hS⟩ := hFlf x i ((hGF i).1 hxi)
      refine ⟨M.stdBallNum.shift a, M.stdBallNum.shift.isOpen_apply a, hxa,
        (S.image e).finite_toSet.subset fun m ⟨z, hzm, hza⟩ ↦ ?_⟩
      obtain ⟨t, het, hzt⟩ := Set.mem_iUnion₂.mp hzm
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, hS t ⟨z, (hGF t).1 hzt, hza⟩, het⟩)
    have hdist_le : ∀ j, ∀ x ∈ (V j).1, dist x (y j) ≤ (1 + 1) * Metric.infDist x A := by
      intro j x hxj; have hne : (V j).1.Nonempty := ⟨x, hxj⟩
      have hxU := hVU j hxj; dsimp only [U] at hxU
      split_ifs at hxU with hok
      · change x ∈ M.stdBallNum j at hxU; rw [M.stdBallNum_apply, Metric.mem_ball] at hxU
        have htri1 : Metric.infDist (M.denseSeq j.unpair.1) A ≤
            Metric.infDist x A + dist x (M.denseSeq j.unpair.1) := by
          rw [dist_comm x]; exact Metric.infDist_le_infDist_add_dist
        have hdx : (3 / 4 : ℝ) * Metric.infDist (M.denseSeq j.unpair.1) A ≤ Metric.infDist x A := by
          linarith
        have htri2 := dist_triangle x (M.denseSeq j.unpair.1) (y j)
        linarith [hyDist j hne, Metric.infDist_nonneg (x := M.denseSeq j.unpair.1) (s := A)]
      · exact False.elim hxU
    have hediam : ∀ k : ℕ, Metric.ediam (V k).1 ≤ setEDist (V k).1 A := fun k ↦ by
      by_cases hk : (V k).1.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hk; have hxU := hVU k hx₀; dsimp only [U] at hxU
        split_ifs at hxU with hok
        · have hdiam : Metric.ediam (V k).1 ≤ ENNReal.ofReal ((1 / 2 : ℝ) *
              Metric.infDist (M.denseSeq k.unpair.1) A) := by
            refine Metric.ediam_le_of_forall_dist_le fun x hx z hz ↦ ?_
            have hxB := hVU k hx; have hzB := hVU k hz
            simp only [U, ite_eq_left_iff.mpr fun h ↦ absurd hok h] at hxB hzB
            change x ∈ M.stdBallNum k at hxB; change z ∈ M.stdBallNum k at hzB
            rw [M.stdBallNum_apply, Metric.mem_ball] at hxB hzB
            have htri := dist_triangle x (M.denseSeq k.unpair.1) z
            rw [dist_comm (M.denseSeq k.unpair.1) z] at htri; linarith
          refine hdiam.trans (le_setEDist fun x hx ↦ ?_)
          have hxB := hVU k hx
          simp only [U, ite_eq_left_iff.mpr fun h ↦ absurd hok h] at hxB
          change x ∈ M.stdBallNum k at hxB
          rw [M.stdBallNum_apply, Metric.mem_ball, dist_comm] at hxB
          have htri : Metric.infDist (M.denseSeq k.unpair.1) A ≤
              Metric.infDist x A + dist (M.denseSeq k.unpair.1) x :=
            Metric.infDist_le_infDist_add_dist
          have hle :
              (1 / 2 : ℝ) * Metric.infDist (M.denseSeq k.unpair.1) A ≤ Metric.infDist x A := by
            linarith [Metric.infDist_nonneg (x := M.denseSeq k.unpair.1) (s := A)]
          rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hAne)]
          exact ENNReal.ofReal_le_ofReal hle
        · exact False.elim hxU
      · rw [Set.not_nonempty_iff_eq_empty.mp hk, Metric.ediam_empty]; exact bot_le
    have hD : IsDugundjiSystem 1 (⋃ i, (V i).1)ᶜ V y :=
      { isClosed_A := by rw [hV_eq, compl_compl]; exact hAc
        nonempty_A := by rw [hV_eq, compl_compl]; exact hAne
        pos_eps := one_pos, locallyFinite_union := hV_lf, iUnion_eq_compl := (compl_compl _).symm,
        mem_A := fun i ↦ by rw [hV_eq, compl_compl]; exact hsub (hyA' i),
        dist_le := fun i x hx ↦ by rw [hV_eq, compl_compl]; exact hdist_le i x hx,
        tendsto_diam_zero := fun n htend ↦
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            htend (fun _ ↦ bot_le) fun i ↦ by
              rw [hV_eq, compl_compl]; exact hediam (n i) }
    exact ⟨⟨(V, y), hD⟩, by rw [dugundjiProj_val_val, hV_eq, compl_compl], hyA'⟩

end ClassicalDugundji

end Papers.arxiv_1801_10280
