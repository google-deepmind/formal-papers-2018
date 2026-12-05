module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_07422.Defs
public import Papers.arxiv_1810_07422.UnitMongeCompress
import Mathlib.Order.Fin.Basic

/-!
# Seaweed Combing Primitives for Tiskin's LIS-in-Range Construction

This module provides the position-subsequence LIS helpers, linear-time position merging, and
diagonal sub-permutation lifting used by divide-and-conquer seaweed combing in
`Papers.arxiv_1810_07422.TiskinLIS`.

## Main definitions

* `Papers.arxiv_1810_07422.lisInPos`: length of a longest increasing subsequence of `S`
  restricted to indices appearing in a slice `pos[a..b)`.
* `Papers.arxiv_1810_07422.MergePosOut`, `mergePosLoop`: linear-time merge of two disjoint
  strictly increasing position arrays with back-maps and source tags.
* `Papers.arxiv_1810_07422.liftDiagSubPerm`: lift an `mA × mA` sub-permutation into `m × m`
  along a sorted position map, placing diagonal entries on complementary slots.

## Main results

* `Papers.arxiv_1810_07422.rankInSorted_sub_le`: Lipschitz bound
  `rankInSorted mapA y - rankInSorted mapA x ≤ y - x` for strictly increasing `mapA`.
* `Papers.arxiv_1810_07422.lisInPos_eq_lisRange`: on a full strictly increasing array of
  `Fin n`, `lisInPos S pos a b = lisRange S a b`.
* `Papers.arxiv_1810_07422.mergePosLoop_spec`: correctness and exact linear time of
  `mergePosLoop`.
* `Papers.arxiv_1810_07422.liftDiagSubPerm_spec`: exact distribution-matrix formula and
  `3 * m` tick bound for `liftDiagSubPerm`.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Helpers

/-- Lipschitz bound on `rankInSorted`: advancing the threshold by `y - x` increases the rank
in a strictly increasing array by at most `y - x`. -/
theorem rankInSorted_sub_le {m : ℕ} {mapA : Array (Fin m)}
    (hpwA : mapA.toList.Pairwise (· < ·)) {x y : ℕ} (hxy : x ≤ y) :
    rankInSorted mapA y - rankInSorted mapA x ≤ y - x := by
  suffices ∀ k, rankInSorted mapA (x + k) ≤ rankInSorted mapA x + k by
    have h := this (y - x)
    have heq : x + (y - x) = y := by omega
    rw [heq] at h; omega
  intro k
  induction k with
  | zero => simp
  | succ k ihk =>
    by_cases hmem : ∃ (u : ℕ) (hu : u < mapA.size), (mapA[u]'hu).val = x + k
    · obtain ⟨u, hu, heq⟩ := hmem
      have hst := rankInSorted_step_mem hpwA hu heq
      have hadd : x + (k + 1) = (x + k) + 1 := by omega
      rw [hadd, hst.2, ← hst.1]; omega
    · have hno : ∀ u (hu : u < mapA.size), (mapA[u]'hu).val ≠ x + k :=
        fun u hu heq => hmem ⟨u, hu, heq⟩
      have hst := rankInSorted_step_not_mem hpwA hno
      have hadd : x + (k + 1) = (x + k) + 1 := by omega
      rw [hadd, ← hst]; omega

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Length of a longest increasing subsequence of `S` whose indices all belong to `pos[a..b)`. -/
noncomputable def lisInPos (S : Fin n → α) (pos : Array (Fin n)) (a b : ℕ) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    (∀ i ∈ finsetToIdx t, ∃ (u : ℕ) (hu : u < pos.size), a ≤ u ∧ u < b ∧ pos[u]'hu = i) ∧
    IsIncSubseq S (finsetToIdx t)).sup Finset.card

/-- Upper bound: any increasing subsequence supported in `pos[a..b)` has length
`≤ lisInPos S pos a b`. -/
theorem length_le_lisInPos {S : Fin n → α} {pos : Array (Fin n)} {a b : ℕ}
    {idx : List (Fin n)}
    (hmem : ∀ i ∈ idx, ∃ (u : ℕ) (hu : u < pos.size), a ≤ u ∧ u < b ∧ pos[u]'hu = i)
    (hinc : IsIncSubseq S idx) : idx.length ≤ lisInPos S pos a b := by
  classical
  have hsub := hinc.isSubseqIdx
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hsub]
  rw [hcard, lisInPos]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hsub]
  exact ⟨hmem, hinc⟩

/-- Existence of an increasing subsequence supported in `pos[a..b)` attaining
`lisInPos S pos a b`. -/
theorem exists_lisInPos (S : Fin n → α) (pos : Array (Fin n)) (a b : ℕ) :
    ∃ idx : List (Fin n),
      (∀ i ∈ idx, ∃ (u : ℕ) (hu : u < pos.size), a ≤ u ∧ u < b ∧ pos[u]'hu = i) ∧
      IsIncSubseq S idx ∧ idx.length = lisInPos S pos a b := by
  classical
  let F := (allSubsets n).filter fun t =>
    (∀ i ∈ finsetToIdx t, ∃ (u : ℕ) (hu : u < pos.size), a ≤ u ∧ u < b ∧ pos[u]'hu = i) ∧
    IsIncSubseq S (finsetToIdx t)
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    have hemp : finsetToIdx (∅ : Finset (Fin n)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_finsetToIdx, Finset.card_empty])
    simp [F, mem_allSubsets, hemp, isIncSubseq_iff]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht.1, ht.2, by rw [length_finsetToIdx, ← hmax]; rfl⟩

/-- `lisInPos S pos a b ≤ b - a` for any position array `pos`. -/
theorem lisInPos_le_sub (S : Fin n → α) (pos : Array (Fin n)) (a b : ℕ) :
    lisInPos S pos a b ≤ b - a := by
  obtain ⟨idx, hmem, hinc, hlen⟩ := exists_lisInPos S pos a b
  rw [← hlen]
  classical
  let slots : Finset ℕ := (Finset.Ico a b).filter fun u =>
    ∃ (hu : u < pos.size), pos[u]'hu ∈ idx
  have hcard_le : slots.card ≤ b - a := by
    calc slots.card ≤ (Finset.Ico a b).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = b - a := Nat.card_Ico a b
  have hlen_le : idx.length ≤ slots.card := by
    have hnodup : idx.Nodup := hinc.isSubseqIdx.nodup
    have hcard_idx : idx.length = idx.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    rw [hcard_idx]
    refine Finset.card_le_card_of_injOn
      (fun i =>
        if h : ∃ (u : ℕ) (hu : u < pos.size), a ≤ u ∧ u < b ∧ pos[u]'hu = i then h.choose else 0)
      (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    · have hi' : i ∈ idx := List.mem_toFinset.mp hi
      have hex := hmem i hi'
      simp only [hex, ↓reduceDIte]
      obtain ⟨hu, ha, hb, hpeq⟩ := hex.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, hb⟩, ⟨hu, hpeq.symm ▸ hi'⟩⟩
    · have hi1' := hmem i₁ (List.mem_toFinset.mp hi₁)
      have hi2' := hmem i₂ (List.mem_toFinset.mp hi₂)
      simp only [hi1', hi2', ↓reduceDIte] at heq
      obtain ⟨hu1, _, _, hp1⟩ := hi1'.choose_spec
      obtain ⟨hu2, _, _, hp2⟩ := hi2'.choose_spec
      rw [← hp1, ← hp2]
      congr 1
  exact le_trans hlen_le hcard_le

/-- A strictly increasing array of `n` elements in `Fin n` is the identity `pos[u] = u`. -/
private theorem pairwise_fin_eq_id {pos : Array (Fin n)} (hsz : pos.size = n)
    (hpw : pos.toList.Pairwise (· < ·)) (u : ℕ) (hu : u < n) :
    (pos[u]'(hsz.symm ▸ hu)).val = u := by
  have hge : ∀ k (hk : k < n), k ≤ (pos[k]'(hsz.symm ▸ hk)).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt := (List.pairwise_iff_getElem.mp hpw) k (k + 1)
        (by simp only [Array.length_toList, hsz]; omega)
        (by simp only [Array.length_toList, hsz]; exact hk) (by omega)
      simp only [Array.getElem_toList] at hlt
      have := Fin.lt_def.mp hlt; omega
  have hle : ∀ d (hd : d < n), (pos[n - 1 - d]'(by omega)).val + d ≤ n - 1 := by
    intro d
    induction d with
    | zero =>
      intro hd; simp only [Nat.sub_zero, Nat.add_zero]
      have := (pos[n - 1]'(by omega)).isLt; omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hlt := (List.pairwise_iff_getElem.mp hpw) (n - 1 - (d + 1)) (n - 1 - d)
        (by simp [hsz]; omega) (by simp [hsz]; omega) (by omega)
      simp only [Array.getElem_toList] at hlt
      have := Fin.lt_def.mp hlt; omega
  have h1 := hge u hu
  have h2 := hle (n - 1 - u) (by omega)
  have hsub : n - 1 - (n - 1 - u) = u := by omega
  have hget : pos[n - 1 - (n - 1 - u)]'(by omega) = pos[u]'(hsz.symm ▸ hu) := by congr 1
  rw [hget] at h2
  omega

/-- On a full strictly increasing array of `Fin n`, `lisInPos S pos a b` equals
`lisRange S a b`. -/
theorem lisInPos_eq_lisRange {S : Fin n → α} {pos : Array (Fin n)}
    (hsz : pos.size = n) (hpw : pos.toList.Pairwise (· < ·))
    (a b : ℕ) : lisInPos S pos a b = lisRange S a b := by
  apply le_antisymm
  · obtain ⟨idx, hmem, hinc, hlen⟩ := exists_lisInPos S pos a b
    rw [← hlen]
    apply length_le_lisRange _ hinc
    rw [inRange_iff]
    intro i hi
    obtain ⟨u, hu, ha, hbu, hpeq⟩ := hmem i hi
    have hval := pairwise_fin_eq_id hsz hpw u (by omega)
    rw [← hpeq]; omega
  · obtain ⟨idx, hrg, hinc, hlen⟩ := exists_lisRange (S := S) a b
    rw [← hlen]
    apply length_le_lisInPos _ hinc
    intro i hi
    obtain ⟨ha, hbi⟩ := inRange_iff.mp hrg i hi
    refine ⟨i.val, by omega, ha, hbi, Fin.ext (pairwise_fin_eq_id hsz hpw i.val i.isLt)⟩

end Helpers

section MergePos

/-- Output of merging two disjoint strictly increasing position arrays `posL` and `posR`. -/
structure MergePosOut (n mL mR : ℕ) where
  /-- Merged strictly increasing array of positions. -/
  pos : Array (Fin n)
  /-- Placement of each left position inside `pos`. -/
  mapL : Array (Fin (mL + mR))
  /-- Placement of each right position inside `pos`. -/
  mapR : Array (Fin (mL + mR))
  /-- Inverse tag identifying whether each merged slot came from the left or right array. -/
  tag : Array (Sum (Fin mL) (Fin mR))

/-- Linear-time merge of two disjoint strictly increasing position arrays `posL` and `posR`. -/
def mergePosLoop {n mL mR : ℕ} (posL posR : Array (Fin n))
    (hmL : posL.size = mL) (hmR : posR.size = mR) (i j : ℕ)
    (pos : Array (Fin n)) (mapL mapR : Array (Fin (mL + mR)))
    (tag : Array (Sum (Fin mL) (Fin mR))) : TimeM ℕ (MergePosOut n mL mR) :=
  if hi : i < mL then
    if hj : j < mR then
      if (posL[i]'(hmL.symm ▸ hi)) < (posR[j]'(hmR.symm ▸ hj)) then do
        TimeM.tick 1
        let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
        mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
          (mapL.push idx) mapR (tag.push (.inl ⟨i, hi⟩))
      else do
        TimeM.tick 1
        let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
        mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
          mapL (mapR.push idx) (tag.push (.inr ⟨j, hj⟩))
    else do
      TimeM.tick 1
      let idx : Fin (mL + mR) := ⟨min (i + j) (mL + mR - 1), by omega⟩
      mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
        (mapL.push idx) mapR (tag.push (.inl ⟨i, hi⟩))
  else if hj : j < mR then do
    TimeM.tick 1
    let idx : Fin (mL + mR) := ⟨min (i + j) (mL + mR - 1), by omega⟩
    mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
      mapL (mapR.push idx) (tag.push (.inr ⟨j, hj⟩))
  else
    pure ⟨pos, mapL, mapR, tag⟩
termination_by (mL - i) + (mR - j)

/-- Exact correctness and `(mL - i) + (mR - j)`-tick specification of `mergePosLoop`. -/
theorem mergePosLoop_spec {n mL mR : ℕ} {posL posR : Array (Fin n)}
    (hmL : posL.size = mL) (hmR : posR.size = mR)
    (hpwL : posL.toList.Pairwise (· < ·)) (hpwR : posR.toList.Pairwise (· < ·))
    (hdisj : ∀ (a : Fin mL) (b : Fin mR),
      posL[a.val]'(hmL.symm ▸ a.isLt) ≠ posR[b.val]'(hmR.symm ▸ b.isLt)) :
    ∀ (d i j : ℕ), (mL - i) + (mR - j) = d → (hi_le : i ≤ mL) → (hj_le : j ≤ mR) →
      ∀ (pos : Array (Fin n)) (mapL mapR : Array (Fin (mL + mR)))
        (tag : Array (Sum (Fin mL) (Fin mR))),
        (hszP : pos.size = i + j) → (hszL : mapL.size = i) →
        (hszR : mapR.size = j) → (hszT : tag.size = i + j) →
        pos.toList.Pairwise (· < ·) →
        (∀ (u : ℕ) (hu : u < pos.size) (hi : i < mL),
          pos[u]'hu < posL[i]'(hmL.symm ▸ hi)) →
        (∀ (u : ℕ) (hu : u < pos.size) (hj : j < mR),
          pos[u]'hu < posR[j]'(hmR.symm ▸ hj)) →
        (∀ (a : ℕ) (ha : a < i),
          ∃ (hlt : (mapL[a]'(by omega)).val < i + j),
            pos[(mapL[a]'(by omega)).val]'(by omega) = posL[a]'(by omega) ∧
            tag[(mapL[a]'(by omega)).val]'(by omega) = .inl ⟨a, by omega⟩) →
        (∀ (b : ℕ) (hb : b < j),
          ∃ (hlt : (mapR[b]'(by omega)).val < i + j),
            pos[(mapR[b]'(by omega)).val]'(by omega) = posR[b]'(by omega) ∧
            tag[(mapR[b]'(by omega)).val]'(by omega) = .inr ⟨b, by omega⟩) →
        (∀ (u : ℕ) (hu : u < i + j),
          match tag[u]'(by omega) with
          | .inl a => ∃ (ha : a.val < i), (mapL[a.val]'(by omega)).val = u
          | .inr b => ∃ (hb : b.val < j), (mapR[b.val]'(by omega)).val = u) →
        let out := mergePosLoop posL posR hmL hmR i j pos mapL mapR tag
        let res := out.ret
        ∃ (hszP : res.pos.size = mL + mR) (hszL : res.mapL.size = mL)
          (hszR : res.mapR.size = mR) (hszT : res.tag.size = mL + mR),
          res.pos.toList.Pairwise (· < ·) ∧
          (∀ (a : Fin mL),
            res.pos[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) =
              posL[a.val]'(hmL.symm ▸ a.isLt) ∧
            res.tag[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) = .inl a) ∧
          (∀ (b : Fin mR),
            res.pos[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) =
              posR[b.val]'(hmR.symm ▸ b.isLt) ∧
            res.tag[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) = .inr b) ∧
          (∀ (u : Fin (mL + mR)),
            match res.tag[u.val]'(hszT.symm ▸ u.isLt) with
            | .inl a => res.mapL[a.val]'(hszL.symm ▸ a.isLt) = u
            | .inr b => res.mapR[b.val]'(hszR.symm ▸ b.isLt) = u) ∧
          out.time = d := by
  intro d
  induction d with
  | zero =>
    intro i j hrem hi_le hj_le pos mapL mapR tag hszP hszL hszR hszT hpw hltL hltR hmL' hmR' htag
    have hnot1 : ¬ i < mL := by omega
    have hnot2 : ¬ j < mR := by omega
    have hret : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).ret =
        ⟨pos, mapL, mapR, tag⟩ := by rw [mergePosLoop]; simp [hnot1, hnot2]
    have htime : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).time = 0 := by
      rw [mergePosLoop]; simp [hnot1, hnot2]
    dsimp only; simp only [hret, htime]
    refine ⟨by omega, by omega, by omega, by omega, hpw, fun a => ?_, fun b => ?_, fun u => ?_,
      trivial⟩
    · obtain ⟨_, h1, h2⟩ := hmL' a.val (by omega)
      exact ⟨h1, h2⟩
    · obtain ⟨_, h1, h2⟩ := hmR' b.val (by omega)
      exact ⟨h1, h2⟩
    · have h1 := htag u.val (by omega)
      cases ht : tag[u.val]'(by omega) with
      | inl a => rw [ht] at h1; exact Fin.ext h1.2
      | inr b => rw [ht] at h1; exact Fin.ext h1.2
  | succ d ih =>
    intro i j hrem hi_le hj_le pos mapL mapR tag hszP hszL hszR hszT hpw hltL hltR hmL' hmR' htag
    have pushLeft : ∀ (hi : i < mL)
        (hord : ∀ hj : j < mR, posL[i]'(hmL.symm ▸ hi) < posR[j]'(hmR.symm ▸ hj)),
        let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
        let out := mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
          (mapL.push idx) mapR (tag.push (.inl ⟨i, hi⟩))
        let res := out.ret
        ∃ (hszP : res.pos.size = mL + mR) (hszL : res.mapL.size = mL)
          (hszR : res.mapR.size = mR) (hszT : res.tag.size = mL + mR),
          res.pos.toList.Pairwise (· < ·) ∧
          (∀ (a : Fin mL),
            res.pos[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) =
              posL[a.val]'(hmL.symm ▸ a.isLt) ∧
            res.tag[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) = .inl a) ∧
          (∀ (b : Fin mR),
            res.pos[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) =
              posR[b.val]'(hmR.symm ▸ b.isLt) ∧
            res.tag[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) = .inr b) ∧
          (∀ (u : Fin (mL + mR)),
            match res.tag[u.val]'(hszT.symm ▸ u.isLt) with
            | .inl a => res.mapL[a.val]'(hszL.symm ▸ a.isLt) = u
            | .inr b => res.mapR[b.val]'(hszR.symm ▸ b.isLt) = u) ∧
          out.time = d := by
      intro hi hord
      let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
      apply ih (i + 1) j (by omega) (by omega) hj_le _ _ _ _
        (by simp [hszP]; omega) (by simp [hszL]) hszR (by simp [hszT]; omega)
      · simp only [Array.toList_push, List.pairwise_append, List.pairwise_singleton, true_and,
          List.mem_singleton, forall_eq]
        refine ⟨hpw, fun x hx => ?_⟩
        rw [List.mem_iff_getElem] at hx; obtain ⟨u, hu, rfl⟩ := hx
        simp only [Array.getElem_toList]; exact hltL u (by simpa using hu) hi
      · intro u hu hi'
        by_cases hult : u < pos.size
        · rw [Array.getElem_push_lt hult]
          exact lt_trans (hltL u hult hi) (by
            have h := (List.pairwise_iff_getElem.mp hpwL) i (i + 1)
              (by simp only [Array.length_toList, hmL]; exact hi)
              (by simp only [Array.length_toList, hmL]; exact hi') (by omega)
            simpa only [Array.getElem_toList] using h)
        · have hueq : u = pos.size := by simp at hu; omega
          subst hueq; simp only [Array.getElem_push_eq]
          have h := (List.pairwise_iff_getElem.mp hpwL) i (i + 1)
            (by simp only [Array.length_toList, hmL]; exact hi)
            (by simp only [Array.length_toList, hmL]; exact hi') (by omega)
          simpa only [Array.getElem_toList] using h
      · intro u hu hj
        by_cases hult : u < pos.size
        · rw [Array.getElem_push_lt hult]; exact hltR u hult hj
        · have hueq : u = pos.size := by simp at hu; omega
          subst hueq; simp only [Array.getElem_push_eq]; exact hord hj
      · intro a ha
        by_cases halt : a < i
        · obtain ⟨h1lt, h1p, h1t⟩ := hmL' a halt
          have hget : (mapL.push idx)[a]'(by simp [hszL]; omega) = mapL[a]'(by omega) :=
            Array.getElem_push_lt (by omega)
          refine ⟨by rw [hget]; omega, ?_, ?_⟩
          · simp_rw [Array.getElem_push_lt (by omega : a < mapL.size)]
            rw [Array.getElem_push_lt (by omega)]; exact h1p
          · simp_rw [Array.getElem_push_lt (by omega : a < mapL.size)]
            rw [Array.getElem_push_lt (by omega)]; exact h1t
        · have haeq : a = i := by omega
          subst a
          have hget : (mapL.push idx)[i]'(by simp [hszL]) = idx := by simp [← hszL]
          refine ⟨by rw [hget]; dsimp [idx]; omega, ?_, ?_⟩
          · have h1 :
                (pos.push (posL[i]'(hmL.symm ▸ hi)))[((mapL.push idx)[i]'(by simp [hszL])).val]'
                  (by rw [hget]; dsimp [idx]; simp [hszP]) =
                (pos.push (posL[i]'(hmL.symm ▸ hi)))[pos.size]'(by simp) := by
              congr 1; rw [hget]; dsimp [idx]; omega
            exact h1.trans Array.getElem_push_eq
          · have h1 :
                (tag.push (.inl ⟨i, hi⟩))[((mapL.push idx)[i]'(by simp [hszL])).val]'
                  (by rw [hget]; dsimp [idx]; simp [hszT]) =
                (tag.push (.inl ⟨i, hi⟩))[tag.size]'(by simp) := by
              congr 1; rw [hget]; dsimp [idx]; omega
            exact h1.trans Array.getElem_push_eq
      · intro b hb
        obtain ⟨h1lt, h1p, h1t⟩ := hmR' b hb
        exact ⟨by omega, by rw [Array.getElem_push_lt (by omega)]; exact h1p,
          by rw [Array.getElem_push_lt (by omega)]; exact h1t⟩
      · intro u hu
        by_cases hult : u < i + j
        · rw [Array.getElem_push_lt (by omega)]
          have h1 := htag u hult
          cases ht : tag[u]'(by omega) with
          | inl a =>
            rw [ht] at h1
            obtain ⟨ha, hmap⟩ := h1
            refine ⟨by omega, ?_⟩
            rw [Array.getElem_push_lt (by omega)]; exact hmap
          | inr b => rw [ht] at h1; exact h1
        · have hueq : u = i + j := by omega
          subst u
          have hget : (tag.push (.inl ⟨i, hi⟩))[i + j]'(by simp [hszT]) = .inl ⟨i, hi⟩ := by
            simp [← hszT]
          rw [hget]; dsimp only
          exact ⟨Nat.lt_succ_self i, by simp [← hszL]⟩
    have pushRight : ∀ (hj : j < mR)
        (hord : ∀ hi : i < mL, posR[j]'(hmR.symm ▸ hj) < posL[i]'(hmL.symm ▸ hi)),
        let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
        let out := mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
          mapL (mapR.push idx) (tag.push (.inr ⟨j, hj⟩))
        let res := out.ret
        ∃ (hszP : res.pos.size = mL + mR) (hszL : res.mapL.size = mL)
          (hszR : res.mapR.size = mR) (hszT : res.tag.size = mL + mR),
          res.pos.toList.Pairwise (· < ·) ∧
          (∀ (a : Fin mL),
            res.pos[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) =
              posL[a.val]'(hmL.symm ▸ a.isLt) ∧
            res.tag[(res.mapL[a.val]'(hszL.symm ▸ a.isLt)).val]'(by omega) = .inl a) ∧
          (∀ (b : Fin mR),
            res.pos[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) =
              posR[b.val]'(hmR.symm ▸ b.isLt) ∧
            res.tag[(res.mapR[b.val]'(hszR.symm ▸ b.isLt)).val]'(by omega) = .inr b) ∧
          (∀ (u : Fin (mL + mR)),
            match res.tag[u.val]'(hszT.symm ▸ u.isLt) with
            | .inl a => res.mapL[a.val]'(hszL.symm ▸ a.isLt) = u
            | .inr b => res.mapR[b.val]'(hszR.symm ▸ b.isLt) = u) ∧
          out.time = d := by
      intro hj hord
      let idx : Fin (mL + mR) := ⟨i + j, by omega⟩
      apply ih i (j + 1) (by omega) hi_le (by omega) _ _ _ _
        (by simp [hszP]; omega) hszL (by simp [hszR]) (by simp [hszT]; omega)
      · simp only [Array.toList_push, List.pairwise_append, List.pairwise_singleton, true_and,
          List.mem_singleton, forall_eq]
        refine ⟨hpw, fun x hx => ?_⟩
        rw [List.mem_iff_getElem] at hx; obtain ⟨u, hu, rfl⟩ := hx
        simp only [Array.getElem_toList]; exact hltR u (by simpa using hu) hj
      · intro u hu hi
        by_cases hult : u < pos.size
        · rw [Array.getElem_push_lt hult]; exact hltL u hult hi
        · have hueq : u = pos.size := by simp at hu; omega
          subst hueq; simp only [Array.getElem_push_eq]; exact hord hi
      · intro u hu hj'
        by_cases hult : u < pos.size
        · rw [Array.getElem_push_lt hult]
          exact lt_trans (hltR u hult hj) (by
            have h := (List.pairwise_iff_getElem.mp hpwR) j (j + 1)
              (by simp only [Array.length_toList, hmR]; exact hj)
              (by simp only [Array.length_toList, hmR]; exact hj') (by omega)
            simpa only [Array.getElem_toList] using h)
        · have hueq : u = pos.size := by simp at hu; omega
          subst hueq; simp only [Array.getElem_push_eq]
          have h := (List.pairwise_iff_getElem.mp hpwR) j (j + 1)
            (by simp only [Array.length_toList, hmR]; exact hj)
            (by simp only [Array.length_toList, hmR]; exact hj') (by omega)
          simpa only [Array.getElem_toList] using h
      · intro a ha
        obtain ⟨h1lt, h1p, h1t⟩ := hmL' a ha
        exact ⟨by omega, by rw [Array.getElem_push_lt (by omega)]; exact h1p,
          by rw [Array.getElem_push_lt (by omega)]; exact h1t⟩
      · intro b hb
        by_cases hblt : b < j
        · obtain ⟨h1lt, h1p, h1t⟩ := hmR' b hblt
          have hget : (mapR.push idx)[b]'(by simp [hszR]; omega) = mapR[b]'(by omega) :=
            Array.getElem_push_lt (by omega)
          refine ⟨by rw [hget]; omega, ?_, ?_⟩
          · simp_rw [Array.getElem_push_lt (by omega : b < mapR.size)]
            rw [Array.getElem_push_lt (by omega)]; exact h1p
          · simp_rw [Array.getElem_push_lt (by omega : b < mapR.size)]
            rw [Array.getElem_push_lt (by omega)]; exact h1t
        · have hbeq : b = j := by omega
          subst b
          have hget : (mapR.push idx)[j]'(by simp [hszR]) = idx := by simp [← hszR]
          refine ⟨by rw [hget]; dsimp [idx]; omega, ?_, ?_⟩
          · have h1 :
                (pos.push (posR[j]'(hmR.symm ▸ hj)))[((mapR.push idx)[j]'(by simp [hszR])).val]'
                  (by rw [hget]; dsimp [idx]; simp [hszP]) =
                (pos.push (posR[j]'(hmR.symm ▸ hj)))[pos.size]'(by simp) := by
              congr 1; rw [hget]; dsimp [idx]; omega
            exact h1.trans Array.getElem_push_eq
          · have h1 :
                (tag.push (.inr ⟨j, hj⟩))[((mapR.push idx)[j]'(by simp [hszR])).val]'
                  (by rw [hget]; dsimp [idx]; simp [hszT]) =
                (tag.push (.inr ⟨j, hj⟩))[tag.size]'(by simp) := by
              congr 1; rw [hget]; dsimp [idx]; omega
            exact h1.trans Array.getElem_push_eq
      · intro u hu
        by_cases hult : u < i + j
        · rw [Array.getElem_push_lt (by omega)]
          have h1 := htag u hult
          cases ht : tag[u]'(by omega) with
          | inl a => rw [ht] at h1; exact h1
          | inr b =>
            rw [ht] at h1
            obtain ⟨hb, hmap⟩ := h1
            refine ⟨by omega, ?_⟩
            rw [Array.getElem_push_lt (by omega)]; exact hmap
        · have hueq : u = i + j := by omega
          subst u
          have hget : (tag.push (.inr ⟨j, hj⟩))[i + j]'(by simp [hszT]) = .inr ⟨j, hj⟩ := by
            simp [← hszT]
          rw [hget]; dsimp only
          exact ⟨Nat.lt_succ_self j, by simp [← hszR]⟩
    by_cases hi : i < mL
    · by_cases hj : j < mR
      · by_cases hcmp : posL[i]'(hmL.symm ▸ hi) < posR[j]'(hmR.symm ▸ hj)
        · have hrec := pushLeft hi (fun _ => hcmp)
          have hret : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).ret =
              (mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
                (mapL.push ⟨i + j, by omega⟩) mapR (tag.push (.inl ⟨i, hi⟩))).ret := by
            rw [mergePosLoop]; simp [hi, hj, hcmp]
          have htime : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).time =
              1 + (mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
                (mapL.push ⟨i + j, by omega⟩) mapR (tag.push (.inl ⟨i, hi⟩))).time := by
            rw [mergePosLoop]; simp [hi, hj, hcmp]
          dsimp only; simp only [hret, htime]
          rcases hrec with ⟨a1, a2, a3, a4, a5, a6, a7, a8, at'⟩
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩
        · have hltR' : posR[j]'(hmR.symm ▸ hj) < posL[i]'(hmL.symm ▸ hi) :=
            lt_of_le_of_ne (not_lt.mp hcmp) (Ne.symm (hdisj ⟨i, hi⟩ ⟨j, hj⟩))
          have hrec := pushRight hj (fun _ => hltR')
          have hret : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).ret =
              (mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
                mapL (mapR.push ⟨i + j, by omega⟩) (tag.push (.inr ⟨j, hj⟩))).ret := by
            rw [mergePosLoop]; simp [hi, hj, hcmp]
          have htime : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).time =
              1 + (mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
                mapL (mapR.push ⟨i + j, by omega⟩) (tag.push (.inr ⟨j, hj⟩))).time := by
            rw [mergePosLoop]; simp [hi, hj, hcmp]
          dsimp only; simp only [hret, htime]
          rcases hrec with ⟨a1, a2, a3, a4, a5, a6, a7, a8, at'⟩
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩
      · have hrec := pushLeft hi (fun hj' => absurd hj' hj)
        have hmin : (⟨min (i + j) (mL + mR - 1), by omega⟩ : Fin (mL + mR)) =
            ⟨i + j, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
        have hret : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).ret =
            (mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
              (mapL.push ⟨i + j, by omega⟩) mapR (tag.push (.inl ⟨i, hi⟩))).ret := by
          rw [mergePosLoop]; simp [hi, hj, hmin]
        have htime : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).time =
            1 + (mergePosLoop posL posR hmL hmR (i + 1) j (pos.push (posL[i]'(hmL.symm ▸ hi)))
              (mapL.push ⟨i + j, by omega⟩) mapR (tag.push (.inl ⟨i, hi⟩))).time := by
          rw [mergePosLoop]; simp [hi, hj, hmin]
        dsimp only; simp only [hret, htime]
        rcases hrec with ⟨a1, a2, a3, a4, a5, a6, a7, a8, at'⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩
    · have hj : j < mR := by omega
      have hrec := pushRight hj (fun hi' => absurd hi' hi)
      have hmin : (⟨min (i + j) (mL + mR - 1), by omega⟩ : Fin (mL + mR)) =
          ⟨i + j, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hret : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).ret =
          (mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
            mapL (mapR.push ⟨i + j, by omega⟩) (tag.push (.inr ⟨j, hj⟩))).ret := by
        rw [mergePosLoop]; simp [hi, hj, hmin]
      have htime : (mergePosLoop posL posR hmL hmR i j pos mapL mapR tag).time =
          1 + (mergePosLoop posL posR hmL hmR i (j + 1) (pos.push (posR[j]'(hmR.symm ▸ hj)))
            mapL (mapR.push ⟨i + j, by omega⟩) (tag.push (.inr ⟨j, hj⟩))).time := by
        rw [mergePosLoop]; simp [hi, hj, hmin]
      dsimp only; simp only [hret, htime]
      rcases hrec with ⟨a1, a2, a3, a4, a5, a6, a7, a8, at'⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩

end MergePos

section LiftDiag

private def buildLiftRowLoop {m mA : ℕ} (P : SubPerm mA mA) (mapA : Array (Fin m))
    (isA : Fin m → Option (Fin mA)) (cur : ℕ) (acc : Array (Option (Fin m))) :
    TimeM ℕ (Array (Option (Fin m))) :=
  if h : cur < m then do
    TimeM.tick 1
    let entry : Option (Fin m) :=
      match isA ⟨cur, h⟩ with
      | some a =>
        match P.rowToCol[a.val]? with
        | some (some a') => mapA[a'.val]?
        | _ => none
      | none => some ⟨cur, h⟩
    buildLiftRowLoop P mapA isA (cur + 1) (acc.push entry)
  else
    pure acc
termination_by m - cur

/-- Lift `P : SubPerm mA mA` into `SubPerm m m` along `mapA : Array (Fin m)` and its partial
inverse `isA : Fin m → Option (Fin mA)`, placing diagonal `1`s on slots outside `mapA`,
in `3 * m` ticks. -/
def liftDiagSubPerm {m mA : ℕ} (P : SubPerm mA mA) (mapA : Array (Fin m))
    (isA : Fin m → Option (Fin mA)) : TimeM ℕ (SubPerm m m) := do
  let rowMap ← buildLiftRowLoop P mapA isA 0 #[]
  let colMap ← invertPartialMap (r := m) rowMap
  return ⟨rowMap, colMap⟩

private theorem buildLiftRowLoop_size {m mA : ℕ} (P : SubPerm mA mA) (mapA : Array (Fin m))
    (isA : Fin m → Option (Fin mA)) :
    ∀ (cur : ℕ) (acc : Array (Option (Fin m))),
      (buildLiftRowLoop P mapA isA cur acc).ret.size = acc.size + (m - cur) := by
  intro cur
  induction hrem : m - cur generalizing cur with
  | zero =>
    intro acc; have hnot : ¬ cur < m := by omega
    rw [buildLiftRowLoop]; simp [hnot]
  | succ d ih =>
    intro acc; have hlt : cur < m := by omega
    rw [buildLiftRowLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega)]; simp; omega

private theorem buildLiftRowLoop_spec {m mA : ℕ} {P : SubPerm mA mA} (hP : P.Valid)
    {mapA : Array (Fin m)} (hmapSz : mapA.size = mA)
    (isA : Fin m → Option (Fin mA)) :
    ∀ (d cur : ℕ), m - cur = d → (hcur : cur ≤ m) →
      ∀ (acc : Array (Option (Fin m))) (hacc : acc.size = cur),
      (∀ (u : Fin m) (hu : u.val < cur),
        acc[u.val]'(by omega) =
          match isA u with
          | some a =>
            match P.rowToCol[a.val]'(hP.row_size.symm ▸ a.isLt) with
            | some a' => some (mapA[a'.val]'(hmapSz.symm ▸ a'.isLt))
            | none => none
          | none => some u) →
      let out := buildLiftRowLoop P mapA isA cur acc
      out.ret.size = m ∧
        (∀ (u : Fin m),
          out.ret[u.val]'(by rw [buildLiftRowLoop_size]; omega) =
            match isA u with
            | some a =>
              match P.rowToCol[a.val]'(hP.row_size.symm ▸ a.isLt) with
              | some a' => some (mapA[a'.val]'(hmapSz.symm ▸ a'.isLt))
              | none => none
            | none => some u) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur acc hacc hprev
    have hnot : ¬ cur < m := by omega
    have hret : (buildLiftRowLoop P mapA isA cur acc).ret = acc := by
      rw [buildLiftRowLoop]; simp [hnot]
    have htime : (buildLiftRowLoop P mapA isA cur acc).time = 0 := by
      rw [buildLiftRowLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun u => hprev u (by omega), trivial⟩
  | succ d ih =>
    intro cur hrem hcur acc hacc hprev
    have hlt : cur < m := by omega
    let entry : Option (Fin m) :=
      match isA ⟨cur, hlt⟩ with
      | some a =>
        match P.rowToCol[a.val]'(hP.row_size.symm ▸ a.isLt) with
        | some a' => some (mapA[a'.val]'(hmapSz.symm ▸ a'.isLt))
        | none => none
      | none => some ⟨cur, hlt⟩
    have hentry_eq : (match isA ⟨cur, hlt⟩ with
        | some a =>
          match P.rowToCol[a.val]? with
          | some (some a') => mapA[a'.val]?
          | _ => none
        | none => some ⟨cur, hlt⟩) = entry := by
      dsimp only [entry]
      cases isA ⟨cur, hlt⟩ with
      | none => rfl
      | some a =>
        dsimp only
        have ha : a.val < P.rowToCol.size := by rw [hP.row_size]; exact a.isLt
        have hget : P.rowToCol[a.val]? = some (P.rowToCol[a.val]'ha) :=
          Array.getElem?_eq_getElem ha
        rw [hget]
        cases P.rowToCol[a.val]'ha with
        | none => rfl
        | some a' =>
          have ha' : a'.val < mapA.size := by rw [hmapSz]; exact a'.isLt
          exact Array.getElem?_eq_getElem ha'
    have hrec := ih (cur + 1) (by omega) (by omega) (acc.push entry) (by simp [hacc])
      (fun u hu => by
        by_cases hult : u.val < cur
        · rw [Array.getElem_push_lt (by omega)]; exact hprev u hult
        · have heq : u = ⟨cur, hlt⟩ := Fin.ext (by dsimp; omega)
          subst heq; simp only [← hacc, Array.getElem_push_eq, entry])
    have hret : (buildLiftRowLoop P mapA isA cur acc).ret =
        (buildLiftRowLoop P mapA isA (cur + 1) (acc.push entry)).ret := by
      rw [buildLiftRowLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hentry_eq]
    have htime : (buildLiftRowLoop P mapA isA cur acc).time =
        1 + (buildLiftRowLoop P mapA isA (cur + 1) (acc.push entry)).time := by
      rw [buildLiftRowLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, hentry_eq]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by have := hrec.2.2; omega⟩

/-- Exact distribution-matrix and `3 * m`-tick specification of `liftDiagSubPerm`. -/
theorem liftDiagSubPerm_spec {m mA : ℕ} {P : SubPerm mA mA} (hP : P.Valid)
    {mapA : Array (Fin m)} (hmapSz : mapA.size = mA)
    (hpwA : mapA.toList.Pairwise (· < ·))
    (isA : Fin m → Option (Fin mA))
    (hbiL : ∀ (a : Fin mA), isA (mapA[a.val]'(hmapSz.symm ▸ a.isLt)) = some a)
    (hbiR : ∀ (u : Fin m) (a : Fin mA),
      isA u = some a → mapA[a.val]'(hmapSz.symm ▸ a.isLt) = u) :
    let out := liftDiagSubPerm P mapA isA
    out.ret.Valid ∧
      (∀ (x y : Fin (m + 1)),
        out.ret.dist x y =
          P.dist
            ⟨rankInSorted mapA x.val, by have := rankInSorted_le mapA x.val; omega⟩
            ⟨rankInSorted mapA y.val, by have := rankInSorted_le mapA y.val; omega⟩ +
          if x.val ≤ y.val then
            (y.val - x.val) - (rankInSorted mapA y.val - rankInSorted mapA x.val)
          else 0) ∧
      out.time = 3 * m := by
  have hlp := buildLiftRowLoop_spec hP hmapSz isA m 0 (by omega) (Nat.zero_le m) #[] rfl
    (fun _ hu => by omega)
  set lpOut := buildLiftRowLoop P mapA isA 0 #[]
  have hmap_inj : ∀ {a₁ a₂ : Fin mA},
      mapA[a₁.val]'(hmapSz.symm ▸ a₁.isLt) = mapA[a₂.val]'(hmapSz.symm ▸ a₂.isLt) → a₁ = a₂ := by
    intro a₁ a₂ heq
    have h1 := hbiL a₁
    rw [heq, hbiL a₂] at h1
    exact Option.some.inj h1.symm
  have hinj : ∀ (u₁ u₂ : Fin m) (v : Fin m),
      lpOut.ret[u₁.val]'(hlp.1.symm ▸ u₁.isLt) = some v →
      lpOut.ret[u₂.val]'(hlp.1.symm ▸ u₂.isLt) = some v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    rw [hlp.2.1 u₁] at h1; rw [hlp.2.1 u₂] at h2
    cases hi1 : isA u₁ with
    | none =>
      rw [hi1] at h1; have hv1 : u₁ = v := Option.some.inj h1
      cases hi2 : isA u₂ with
      | none => rw [hi2] at h2; exact hv1.trans (Option.some.inj h2).symm
      | some a₂ =>
        rw [hi2] at h2
        cases hr2 : P.rowToCol[a₂.val]'(hP.row_size.symm ▸ a₂.isLt) with
        | none => simp only [hr2] at h2; cases h2
        | some a₂' =>
          simp only [hr2] at h2
          have hv2 : mapA[a₂'.val]'(hmapSz.symm ▸ a₂'.isLt) = v := Option.some.inj h2
          have := hbiL a₂'; rw [hv2, ← hv1, hi1] at this; cases this
    | some a₁ =>
      rw [hi1] at h1
      cases hr1 : P.rowToCol[a₁.val]'(hP.row_size.symm ▸ a₁.isLt) with
      | none => simp only [hr1] at h1; cases h1
      | some a₁' =>
        simp only [hr1] at h1
        have hv1 : mapA[a₁'.val]'(hmapSz.symm ▸ a₁'.isLt) = v := Option.some.inj h1
        cases hi2 : isA u₂ with
        | none =>
          rw [hi2] at h2; have hv2 : u₂ = v := Option.some.inj h2
          have := hbiL a₁'; rw [hv1, ← hv2, hi2] at this; cases this
        | some a₂ =>
          rw [hi2] at h2
          cases hr2 : P.rowToCol[a₂.val]'(hP.row_size.symm ▸ a₂.isLt) with
          | none => simp only [hr2] at h2; cases h2
          | some a₂' =>
            simp only [hr2] at h2
            have hv2 : mapA[a₂'.val]'(hmapSz.symm ▸ a₂'.isLt) = v := Option.some.inj h2
            have ha'_eq : a₁' = a₂' := hmap_inj (hv1.trans hv2.symm)
            subst ha'_eq
            have ha_eq : a₁ = a₂ := by
              have c1 := (hP.inv_iff a₁ a₁').mp hr1
              have c2 := (hP.inv_iff a₂ a₁').mp hr2
              rw [c1] at c2; exact Option.some.inj c2
            subst ha_eq
            rw [← hbiR u₁ a₁ hi1, hbiR u₂ a₁ hi2]
  have hinv := invertPartialMap_spec lpOut.ret hlp.1 hinj
  set invOut := invertPartialMap (r := m) lpOut.ret
  obtain ⟨hinv_sz, hinv_iff, hinv_t⟩ := hinv
  let res : SubPerm m m := ⟨lpOut.ret, invOut.ret⟩
  have hres_v : res.Valid := ⟨hlp.1, hinv_sz, fun i j => (hinv_iff j i).symm⟩
  have hret : (liftDiagSubPerm P mapA isA).ret = res := by
    simp [liftDiagSubPerm, lpOut, invOut, res]
  have htime : (liftDiagSubPerm P mapA isA).time = lpOut.time + invOut.time := by
    simp [liftDiagSubPerm, lpOut, invOut]
  have hlp_t : lpOut.time = m := hlp.2.2
  dsimp only; rw [hret, htime]
  refine ⟨hres_v, fun x y => ?_, by omega⟩
  suffices ∀ (d : ℕ) (hd : d ≤ m),
      res.dist ⟨m - d, by omega⟩ y =
        P.dist
          ⟨rankInSorted mapA (m - d), by have := rankInSorted_le mapA (m - d); omega⟩
          ⟨rankInSorted mapA y.val, by have := rankInSorted_le mapA y.val; omega⟩ +
        if m - d ≤ y.val then
          (y.val - (m - d)) - (rankInSorted mapA y.val - rankInSorted mapA (m - d))
        else 0 by
    have h' := this (m - x.val) (by omega)
    have hx_eq : m - (m - x.val) = x.val := by omega
    have hfx : (⟨m - (m - x.val), by omega⟩ : Fin (m + 1)) = x := Fin.ext hx_eq
    simpa [hx_eq, hfx] using h'
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, rankInSorted_top, hmapSz, SubPerm.dist_eq, distributionMatrix_last_row]
    split_ifs <;> omega
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let uf : Fin m := ⟨m - (d + 1), by omega⟩
    have hstep := res.dist_row_step hres_v uf y
    have hx1 : uf.castSucc = ⟨m - (d + 1), by omega⟩ := Fin.ext rfl
    have hx2 : uf.succ = ⟨m - d, by omega⟩ := Fin.ext (by dsimp [uf]; omega)
    rw [hx1, hx2] at hstep
    have hrow_uf : res.rowToCol[uf.val]'(hres_v.row_size.symm ▸ uf.isLt) =
        match isA uf with
        | some a =>
          match P.rowToCol[a.val]'(hP.row_size.symm ▸ a.isLt) with
          | some a' => some (mapA[a'.val]'(hmapSz.symm ▸ a'.isLt))
          | none => none
        | none => some uf := hlp.2.1 uf
    cases his : isA uf with
    | some a =>
      have hmap_eq : mapA[a.val]'(hmapSz.symm ▸ a.isLt) = uf := hbiR uf a his
      have hst := rankInSorted_step_mem hpwA (hmapSz.symm ▸ a.isLt)
        (show (mapA[a.val]'(hmapSz.symm ▸ a.isLt)).val = m - (d + 1) by rw [hmap_eq])
      have hrk2 : rankInSorted mapA (m - d) = a.val + 1 := by
        simpa [show m - (d + 1) + 1 = m - d by omega] using hst.2
      have hPstep := P.dist_row_step hP a
        ⟨rankInSorted mapA y.val, by have := rankInSorted_le mapA y.val; omega⟩
      have hfa1 : a.castSucc =
          ⟨rankInSorted mapA (m - (d + 1)),
            by have := rankInSorted_le mapA (m - (d + 1)); omega⟩ :=
        Fin.ext hst.1.symm
      have hfa2 : a.succ =
          ⟨rankInSorted mapA (m - d), by have := rankInSorted_le mapA (m - d); omega⟩ :=
        Fin.ext hrk2.symm
      rw [hfa1, hfa2] at hPstep
      have hmono_rk : m - (d + 1) ≤ y.val →
          rankInSorted mapA (m - (d + 1)) ≤ rankInSorted mapA y.val :=
        fun hle => rankInSorted_mono hpwA hle
      have hmono_rk2 : m - d ≤ y.val →
          rankInSorted mapA (m - d) ≤ rankInSorted mapA y.val :=
        fun hle => rankInSorted_mono hpwA hle
      rw [hstep, hrow_uf, his, hprev, hPstep]
      cases hrc : P.rowToCol[a.val]'(hP.row_size.symm ▸ a.isLt) with
      | none =>
        simp only [hrc]
        by_cases hle1 : m - d ≤ y.val
        · have hle0 : m - (d + 1) ≤ y.val := by omega
          have := hmono_rk hle0; have := hmono_rk2 hle1
          have := rankInSorted_sub_le hpwA hle1
          have := rankInSorted_sub_le hpwA hle0
          simp only [hle1, hle0, ↓reduceIte, hst.1, hrk2] at *; omega
        · by_cases hle0 : m - (d + 1) ≤ y.val
          · have hyeq : y.val = m - (d + 1) := by omega
            simp only [hle1, hle0, ↓reduceIte]; omega
          · simp only [hle1, hle0, ↓reduceIte]
      | some a' =>
        simp only [hrc]
        have hiff : (mapA[a'.val]'(hmapSz.symm ▸ a'.isLt)).val < y.val ↔
            a'.val < rankInSorted mapA y.val :=
          (lt_rankInSorted_iff hpwA y.val (hmapSz.symm ▸ a'.isLt)).symm
        by_cases hle1 : m - d ≤ y.val
        · have hle0 : m - (d + 1) ≤ y.val := by omega
          have := hmono_rk hle0; have := hmono_rk2 hle1
          have := rankInSorted_sub_le hpwA hle1
          have := rankInSorted_sub_le hpwA hle0
          simp only [hle1, hle0, ↓reduceIte, hiff, hst.1, hrk2] at *; omega
        · by_cases hle0 : m - (d + 1) ≤ y.val
          · have hyeq : y.val = m - (d + 1) := by omega
            simp only [hle1, hle0, ↓reduceIte, hiff]; omega
          · simp only [hle1, hle0, ↓reduceIte, hiff]; omega
    | none =>
      have hno : ∀ u (hu : u < mapA.size), (mapA[u]'hu).val ≠ m - (d + 1) := by
        intro u hu heq
        have hfeq : mapA[u]'hu = uf := Fin.ext heq
        have h1' := hbiL ⟨u, by omega⟩
        have hget : mapA[u]'(hmapSz.symm ▸ (by omega : u < mA)) = uf := hfeq
        rw [hget, his] at h1'; cases h1'
      have hrk : rankInSorted mapA (m - (d + 1)) = rankInSorted mapA (m - d) := by
        simpa [show m - (d + 1) + 1 = m - d by omega] using rankInSorted_step_not_mem hpwA hno
      have hfeq : (⟨rankInSorted mapA (m - (d + 1)),
          by have := rankInSorted_le mapA (m - (d + 1)); omega⟩ : Fin (mA + 1)) =
          ⟨rankInSorted mapA (m - d), by have := rankInSorted_le mapA (m - d); omega⟩ :=
        Fin.ext hrk
      rw [hstep, hrow_uf, his, hprev, hfeq]; dsimp only [uf]
      by_cases hle1 : m - d ≤ y.val
      · have hle0 : m - (d + 1) ≤ y.val := by omega
        have hlt_y : m - (d + 1) < y.val := by omega
        have := rankInSorted_sub_le hpwA hle1
        have := rankInSorted_mono hpwA hle1
        simp only [hle1, hle0, hlt_y, ↓reduceIte, hrk]; omega
      · by_cases hle0 : m - (d + 1) ≤ y.val
        · have hyeq : y.val = m - (d + 1) := by omega
          have hnot_lt : ¬ m - (d + 1) < y.val := by omega
          simp only [hle1, hle0, hnot_lt, ↓reduceIte]; omega
        · have hnot_lt : ¬ m - (d + 1) < y.val := by omega
          simp only [hle1, hle0, hnot_lt, ↓reduceIte]

end LiftDiag

end Papers.arxiv_1810_07422
