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

public import Papers.arxiv_1810_07422.UnitMongeCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Active Row/Column Compression for Sub-Permutation Matrices

This module implements the linear-time active row/column splitting (`splitSubPermA`,
`splitSubPermB`) and lifting (`uncompressSubPerm`) primitives used inside Tiskin's $O(n \log n)$
unit-Monge sub-permutation multiplication (`UnitMongeMul.lean`, Algorithm 8.2 in `main.tex:620`).

## Main definitions

* `Papers.arxiv_1810_07422.rankInSorted`: rank of a threshold in a strictly increasing array.
* `Papers.arxiv_1810_07422.SplitAOut`, `splitSubPermA`: active-row compression of `A`.
* `Papers.arxiv_1810_07422.SplitBOut`, `splitSubPermB`: active-column compression of `B`.
* `Papers.arxiv_1810_07422.uncompressSubPerm`: linear-time lifting of a sub-permutation.

## Main results

* `Papers.arxiv_1810_07422.splitSubPermA_spec`, `splitSubPermB_spec`, `uncompressSubPerm_spec`:
  validity, exact distribution-matrix identities, and linear time bounds.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section ActiveCompression

/-- Count of elements in `arr` strictly smaller than `x`. -/
def rankInSorted {n : ℕ} (arr : Array (Fin n)) (x : ℕ) : ℕ :=
  (arr.toList.filter fun v => decide (v.val < x)).length

/-- For strictly increasing `arr`, `rankInSorted arr x` is the exact partition boundary:
`u < rankInSorted arr x ↔ (arr[u]).val < x`. -/
theorem lt_rankInSorted_iff {n : ℕ} {arr : Array (Fin n)} (hpw : arr.toList.Pairwise (· < ·))
    (x : ℕ) {u : ℕ} (hu : u < arr.size) :
    u < rankInSorted arr x ↔ (arr[u]'hu).val < x := by
  have haux : ∀ (ls : List (Fin n)), ls.Pairwise (· < ·) →
      ∀ (u : ℕ) (hu : u < ls.length),
        u < (ls.filter fun v => decide (v.val < x)).length ↔ (ls[u]'hu).val < x := by
    intro ls
    induction ls with
    | nil => intro _ _ hu; simp at hu
    | cons a as ih =>
      intro hpw u hu
      obtain ⟨ha_lt, hpw_as⟩ := List.pairwise_cons.mp hpw
      by_cases hax : a.val < x
      · simp only [List.filter_cons, hax, decide_true, ↓reduceIte, List.length_cons]
        cases u with
        | zero => simp [hax]
        | succ u' =>
          have hu' : u' < as.length := by simp at hu; omega
          simp only [Nat.add_lt_add_iff_right, List.getElem_cons_succ]
          exact ih hpw_as u' hu'
      · have hall_ge : ∀ v ∈ as, ¬ v.val < x := fun v hv => by
          have := Fin.lt_def.mp (ha_lt v hv); omega
        have hfilt : (a :: as).filter (fun v => decide (v.val < x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · simp [hax]
          · simp [hall_ge v hv']
        rw [hfilt]; simp only [List.length_nil, Nat.not_lt_zero, false_iff]
        cases u with
        | zero => exact hax
        | succ u' =>
          have hu' : u' < as.length := by simp at hu; omega
          exact hall_ge (as[u']'hu') (List.getElem_mem hu')
  have h := haux arr.toList hpw u (by simpa using hu)
  simp only [Array.getElem_toList] at h
  exact h

/-- `rankInSorted arr x ≤ arr.size`. -/
theorem rankInSorted_le {n : ℕ} (arr : Array (Fin n)) (x : ℕ) :
    rankInSorted arr x ≤ arr.size := by
  simpa [rankInSorted] using List.length_filter_le (fun v : Fin n => decide (v.val < x)) arr.toList

/-- `rankInSorted arr n = arr.size` for any `arr : Array (Fin n)`. -/
theorem rankInSorted_top {n : ℕ} (arr : Array (Fin n)) : rankInSorted arr n = arr.size := by
  unfold rankInSorted
  have h : arr.toList.filter (fun v : Fin n => decide (v.val < n)) = arr.toList := by
    rw [List.filter_eq_self]; intro v _; simp [v.isLt]
  rw [h]; simp

/-- `rankInSorted arr 0 = 0`. -/
theorem rankInSorted_zero {n : ℕ} (arr : Array (Fin n)) : rankInSorted arr 0 = 0 := by
  simp [rankInSorted]

/-- Monotonicity of `rankInSorted`. -/
theorem rankInSorted_mono {n : ℕ} {arr : Array (Fin n)} (hpw : arr.toList.Pairwise (· < ·))
    {x y : ℕ} (hxy : x ≤ y) : rankInSorted arr x ≤ rankInSorted arr y := by
  by_contra hgt
  have hlt : rankInSorted arr y < arr.size := by have := rankInSorted_le arr x; omega
  have h1 := (lt_rankInSorted_iff hpw x hlt).mp (by omega)
  have h2 := (lt_rankInSorted_iff hpw y hlt).mpr (by omega)
  omega

/-- If `arr[u] = ⟨x, hx⟩`, then `rankInSorted arr x = u` and `rankInSorted arr (x + 1) = u + 1`. -/
theorem rankInSorted_step_mem {n : ℕ} {arr : Array (Fin n)} (hpw : arr.toList.Pairwise (· < ·))
    {x : ℕ} {u : ℕ} (hu : u < arr.size) (heq : (arr[u]'hu).val = x) :
    rankInSorted arr x = u ∧ rankInSorted arr (x + 1) = u + 1 := by
  have h1 : rankInSorted arr x = u := by
    have hnot : ¬ u < rankInSorted arr x := by
      rw [lt_rankInSorted_iff hpw x hu]; omega
    by_contra hne
    have hlt_u : rankInSorted arr x < u := by omega
    have hlt_sz : rankInSorted arr x < arr.size := by omega
    have hp := (List.pairwise_iff_getElem.mp hpw) (rankInSorted arr x) u
      (by simp [hlt_sz]) (by simp [hu]) hlt_u
    simp only [Array.getElem_toList] at hp
    have hval := Fin.lt_def.mp hp
    have := (lt_rankInSorted_iff hpw x hlt_sz).mpr (by omega)
    omega
  have h2 : rankInSorted arr (x + 1) = u + 1 := by
    have hge : u + 1 ≤ rankInSorted arr (x + 1) := by
      have := (lt_rankInSorted_iff hpw (x + 1) hu).mpr (by omega); omega
    by_contra hne
    have hlt_sz : u + 1 < arr.size := by have := rankInSorted_le arr (x + 1); omega
    have hlt1 := (lt_rankInSorted_iff hpw (x + 1) hlt_sz).mp (by omega)
    have hp := (List.pairwise_iff_getElem.mp hpw) u (u + 1)
      (by simp [hu]) (by simp [hlt_sz]) (by omega)
    simp only [Array.getElem_toList] at hp
    have := Fin.lt_def.mp hp
    omega
  exact ⟨h1, h2⟩

/-- If no element of `arr` equals `x`, then `rankInSorted arr x = rankInSorted arr (x + 1)`. -/
theorem rankInSorted_step_not_mem {n : ℕ} {arr : Array (Fin n)} (hpw : arr.toList.Pairwise (· < ·))
    {x : ℕ} (hno : ∀ u (hu : u < arr.size), (arr[u]'hu).val ≠ x) :
    rankInSorted arr x = rankInSorted arr (x + 1) := by
  have hle := rankInSorted_mono hpw (Nat.le_add_right x 1)
  by_contra hne
  have hlt : rankInSorted arr x < arr.size := by have := rankInSorted_le arr (x + 1); omega
  have h1 := (lt_rankInSorted_iff hpw (x + 1) hlt).mp (by omega)
  have h2 : ¬ (arr[rankInSorted arr x]'hlt).val < x := by
    rw [← lt_rankInSorted_iff hpw x hlt]; exact Nat.lt_irrefl _
  exact hno (rankInSorted arr x) hlt (by omega)

/-- Result of splitting `A : SubPerm r h` at middle column `h1 ≤ h` into compressed left/right
sub-permutations with strictly increasing active row lists. -/
structure SplitAOut (r h h1 : ℕ) where
  /-- Active rows of `A` whose `1` falls in `[0, h1)`, strictly increasing. -/
  rowsL : Array (Fin r)
  /-- Compressed left sub-permutation `A_L` on `rowsL.size × h1`. -/
  AL : SubPerm rowsL.size h1
  /-- Active rows of `A` whose `1` falls in `[h1, h)`, strictly increasing. -/
  rowsR : Array (Fin r)
  /-- Compressed right sub-permutation `A_R` on `rowsR.size × (h - h1)`. -/
  AR : SubPerm rowsR.size (h - h1)

/-- Result of splitting `B : SubPerm h c` at middle row `h1 ≤ h` into compressed top/bottom
sub-permutations with strictly increasing active column lists. -/
structure SplitBOut (h c h1 : ℕ) where
  /-- Active columns of `B` whose `1` falls in `[0, h1)`, strictly increasing. -/
  colsT : Array (Fin c)
  /-- Compressed top sub-permutation `B_T` on `h1 × colsT.size`. -/
  BT : SubPerm h1 colsT.size
  /-- Active columns of `B` whose `1` falls in `[h1, h)`, strictly increasing. -/
  colsB : Array (Fin c)
  /-- Compressed bottom sub-permutation `B_B` on `(h - h1) × colsB.size`. -/
  BB : SubPerm (h - h1) colsB.size

private def splitALoop {r h : ℕ} (A : SubPerm r h) (h1 : ℕ) (cur : ℕ)
    (rowsL : Array (Fin r)) (rowMapL : Array (Option (Fin h1)))
    (rowsR : Array (Fin r)) (rowMapR : Array (Option (Fin (h - h1)))) :
    TimeM ℕ (Array (Fin r) × Array (Option (Fin h1)) ×
      Array (Fin r) × Array (Option (Fin (h - h1)))) :=
  if hcur : cur < r then do
    TimeM.tick 1
    match A.rowToCol[cur]? with
    | some (some z) =>
      if hz : z.val < h1 then
        splitALoop A h1 (cur + 1)
          (rowsL.push ⟨cur, hcur⟩) (rowMapL.push (some ⟨z.val, hz⟩)) rowsR rowMapR
      else
        splitALoop A h1 (cur + 1)
          rowsL rowMapL (rowsR.push ⟨cur, hcur⟩) (rowMapR.push (some ⟨z.val - h1, by omega⟩))
    | _ =>
      splitALoop A h1 (cur + 1) rowsL rowMapL rowsR rowMapR
  else
    pure (rowsL, rowMapL, rowsR, rowMapR)
termination_by r - cur

/-- Split `A : SubPerm r h` at `h1 ≤ h` into active-compressed left and right sub-permutations in
`≤ 2 * r + h` ticks. -/
def splitSubPermA {r h : ℕ} (A : SubPerm r h) (h1 : ℕ) : TimeM ℕ (SplitAOut r h h1) := do
  let (rowsL, rowMapL, rowsR, rowMapR) ← splitALoop A h1 0 #[] #[] #[] #[]
  let colMapL ← invertPartialMap (r := rowsL.size) rowMapL
  let colMapR ← invertPartialMap (r := rowsR.size) rowMapR
  return ⟨rowsL, ⟨rowMapL, colMapL⟩, rowsR, ⟨rowMapR, colMapR⟩⟩

private theorem splitALoop_full_spec {r h : ℕ} {A : SubPerm r h} (hA : A.Valid)
    (h1 : ℕ) (hh1 : h1 ≤ h) :
    ∀ (d cur : ℕ), r - cur = d → ∀ (_hcur : cur ≤ r)
      (rowsL : Array (Fin r)) (rowMapL : Array (Option (Fin h1)))
      (rowsR : Array (Fin r)) (rowMapR : Array (Option (Fin (h - h1))))
      (hszL : rowMapL.size = rowsL.size) (hszR : rowMapR.size = rowsR.size),
      rowsL.size + rowsR.size ≤ cur →
      rowsL.toList.Pairwise (· < ·) → rowsR.toList.Pairwise (· < ·) →
      (∀ u (hu : u < rowsL.size), (rowsL[u]'hu).val < cur) →
      (∀ u (hu : u < rowsR.size), (rowsR[u]'hu).val < cur) →
      (∀ u (hu : u < rowsL.size), ∃ z : Fin h1,
        rowMapL[u]'(hszL.symm ▸ hu) = some z ∧
          A.rowToCol[(rowsL[u]'hu).val]'(hA.row_size.symm ▸ (rowsL[u]'hu).isLt) =
            some ⟨z.val, by omega⟩) →
      (∀ u (hu : u < rowsR.size), ∃ z : Fin (h - h1),
        rowMapR[u]'(hszR.symm ▸ hu) = some z ∧
          A.rowToCol[(rowsR[u]'hu).val]'(hA.row_size.symm ▸ (rowsR[u]'hu).isLt) =
            some ⟨h1 + z.val, by omega⟩) →
      (∀ (i : Fin r) (z : Fin h), i.val < cur →
        A.rowToCol[i.val]'(hA.row_size.symm ▸ i.isLt) = some z →
        (z.val < h1 → ∃ u, ∃ hu : u < rowsL.size, rowsL[u]'hu = i) ∧
        (h1 ≤ z.val → ∃ u, ∃ hu : u < rowsR.size, rowsR[u]'hu = i)) →
      let out := splitALoop A h1 cur rowsL rowMapL rowsR rowMapR
      let (rL, mL, rR, mR) := out.ret
      ∃ (hsL : mL.size = rL.size) (hsR : mR.size = rR.size),
        rL.size + rR.size ≤ r ∧
        rL.toList.Pairwise (· < ·) ∧ rR.toList.Pairwise (· < ·) ∧
        (∀ u (hu : u < rL.size), ∃ z : Fin h1,
          mL[u]'(hsL.symm ▸ hu) = some z ∧
            A.rowToCol[(rL[u]'hu).val]'(hA.row_size.symm ▸ (rL[u]'hu).isLt) =
              some ⟨z.val, by omega⟩) ∧
        (∀ u (hu : u < rR.size), ∃ z : Fin (h - h1),
          mR[u]'(hsR.symm ▸ hu) = some z ∧
            A.rowToCol[(rR[u]'hu).val]'(hA.row_size.symm ▸ (rR[u]'hu).isLt) =
              some ⟨h1 + z.val, by omega⟩) ∧
        (∀ (i : Fin r) (z : Fin h),
          A.rowToCol[i.val]'(hA.row_size.symm ▸ i.isLt) = some z →
          (z.val < h1 → ∃ u, ∃ hu : u < rL.size, rL[u]'hu = i) ∧
          (h1 ≤ z.val → ∃ u, ∃ hu : u < rR.size, rR[u]'hu = i)) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur rowsL rowMapL rowsR rowMapR hszL hszR hsum hpwL hpwR hltL hltR hmL hmR hcov
    have hnot : ¬ cur < r := by omega
    have hret : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).1 =
        (rowsL, rowMapL, rowsR, rowMapR) := by rw [splitALoop]; simp [hnot]
    have htime : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).time = 0 := by
      rw [splitALoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨hszL, hszR, by omega, hpwL, hpwR, hmL, hmR,
      fun i z hz => hcov i z (by omega) hz, trivial⟩
  | succ d ih =>
    intro cur hrem hcur rowsL rowMapL rowsR rowMapR hszL hszR hsum hpwL hpwR hltL hltR hmL hmR hcov
    have hlt : cur < r := by omega
    have hget : A.rowToCol[cur]? = some (A.rowToCol[cur]'(by rw [hA.row_size]; exact hlt)) :=
      Array.getElem?_eq_getElem (by rw [hA.row_size]; exact hlt)
    cases hrc : A.rowToCol[cur]'(by rw [hA.row_size]; exact hlt) with
    | none =>
      have hrec := ih (cur + 1) (by omega) (by omega) rowsL rowMapL rowsR rowMapR hszL hszR
        (by omega) hpwL hpwR (fun u hu => by have := hltL u hu; omega)
        (fun u hu => by have := hltR u hu; omega) hmL hmR (fun i z hi hiz => by
          by_cases hic : i.val < cur
          · exact hcov i z hic hiz
          · have heq : i.val = cur := by omega
            have h1' : A.rowToCol[i.val]'(hA.row_size.symm ▸ i.isLt) =
                A.rowToCol[cur]'(by rw [hA.row_size]; exact hlt) := by congr 1
            rw [h1', hrc] at hiz; cases hiz)
      have hret : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).1 =
          (splitALoop A h1 (cur + 1) rowsL rowMapL rowsR rowMapR).1 := by
        rw [splitALoop]; simp [hlt, hget, hrc]
      have htime : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).time =
          1 + (splitALoop A h1 (cur + 1) rowsL rowMapL rowsR rowMapR).time := by
        rw [splitALoop]; simp [hlt, hget, hrc]
      dsimp only; simp only [hret, htime]
      rcases hrec with ⟨a, b, c1, c2, c3, c4, c5, c6, ct⟩
      exact ⟨a, b, c1, c2, c3, c4, c5, c6, by omega⟩
    | some z0 =>
      by_cases hz : z0.val < h1
      · let rL1 := rowsL.push ⟨cur, hlt⟩
        let mL1 := rowMapL.push (some ⟨z0.val, hz⟩)
        have hpwL1 : rL1.toList.Pairwise (· < ·) := by
          simp only [rL1, Array.toList_push, List.pairwise_append, List.pairwise_singleton,
            true_and, List.mem_singleton, forall_eq]
          refine ⟨hpwL, fun x hx => ?_⟩
          rw [List.mem_iff_getElem] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          have hu' : u < rowsL.size := by simpa using hu
          simp only [Array.getElem_toList]
          exact Fin.lt_def.mpr (hltL u hu')
        have hrec := ih (cur + 1) (by omega) (by omega) rL1 mL1 rowsR rowMapR
          (by simp [rL1, mL1, hszL]) hszR (by simp [rL1]; omega) hpwL1 hpwR
          (fun u hu => by
            by_cases hu' : u < rowsL.size
            · rw [Array.getElem_push_lt hu']; have := hltL u hu'; omega
            · have heq : u = rowsL.size := by simp [rL1] at hu; omega
              subst heq; simp [rL1])
          (fun u hu => by have := hltR u hu; omega)
          (fun u hu => by
            by_cases hu' : u < rowsL.size
            · obtain ⟨z, hz1, hz2⟩ := hmL u hu'
              exact ⟨z, by rw [Array.getElem_push_lt (by omega)]; exact hz1,
                by rw [Array.getElem_push_lt hu']; exact hz2⟩
            · have heq : u = rowsL.size := by simp [rL1] at hu; omega
              subst heq
              refine ⟨⟨z0.val, hz⟩, by simp [mL1, ← hszL], ?_⟩
              simp [rL1, hrc])
          hmR
          (fun i z hi hiz => by
            by_cases hic : i.val < cur
            · obtain ⟨h1', h2'⟩ := hcov i z hic hiz
              exact ⟨fun hzh => by
                obtain ⟨u, hu, rfl⟩ := h1' hzh
                exact ⟨u, by simp [rL1]; omega, Array.getElem_push_lt hu⟩, h2'⟩
            · have heq : i.val = cur := by omega
              have hi_eq : i = ⟨cur, hlt⟩ := Fin.ext heq
              subst hi_eq
              rw [hrc] at hiz; cases hiz
              exact ⟨fun _ => ⟨rowsL.size, by simp [rL1], by simp [rL1]⟩, fun hge => by omega⟩)
        have hret : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).1 =
            (splitALoop A h1 (cur + 1) rL1 mL1 rowsR rowMapR).1 := by
          rw [splitALoop]; simp [hlt, hget, hrc, hz, rL1, mL1]
        have htime : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).time =
            1 + (splitALoop A h1 (cur + 1) rL1 mL1 rowsR rowMapR).time := by
          rw [splitALoop]; simp [hlt, hget, hrc, hz, rL1, mL1]
        dsimp only; simp only [hret, htime]
        rcases hrec with ⟨a, b, c1, c2, c3, c4, c5, c6, ct⟩
        exact ⟨a, b, c1, c2, c3, c4, c5, c6, by omega⟩
      · let rR1 := rowsR.push ⟨cur, hlt⟩
        let mR1 := rowMapR.push (some ⟨z0.val - h1, by omega⟩)
        have hpwR1 : rR1.toList.Pairwise (· < ·) := by
          simp only [rR1, Array.toList_push, List.pairwise_append, List.pairwise_singleton,
            true_and, List.mem_singleton, forall_eq]
          refine ⟨hpwR, fun x hx => ?_⟩
          rw [List.mem_iff_getElem] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          have hu' : u < rowsR.size := by simpa using hu
          simp only [Array.getElem_toList]
          exact Fin.lt_def.mpr (hltR u hu')
        have hrec := ih (cur + 1) (by omega) (by omega) rowsL rowMapL rR1 mR1
          hszL (by simp [rR1, mR1, hszR]) (by simp [rR1]; omega) hpwL hpwR1
          (fun u hu => by have := hltL u hu; omega)
          (fun u hu => by
            by_cases hu' : u < rowsR.size
            · rw [Array.getElem_push_lt hu']; have := hltR u hu'; omega
            · have heq : u = rowsR.size := by simp [rR1] at hu; omega
              subst heq; simp [rR1])
          hmL
          (fun u hu => by
            by_cases hu' : u < rowsR.size
            · obtain ⟨z, hz1, hz2⟩ := hmR u hu'
              exact ⟨z, by rw [Array.getElem_push_lt (by omega)]; exact hz1,
                by rw [Array.getElem_push_lt hu']; exact hz2⟩
            · have heq : u = rowsR.size := by simp [rR1] at hu; omega
              subst heq
              refine ⟨⟨z0.val - h1, by omega⟩, by simp [mR1, ← hszR], ?_⟩
              have hfin : (⟨h1 + (z0.val - h1), by omega⟩ : Fin h) = z0 := Fin.ext (by dsimp; omega)
              simp [rR1, hrc, hfin])
          (fun i z hi hiz => by
            by_cases hic : i.val < cur
            · obtain ⟨h1', h2'⟩ := hcov i z hic hiz
              exact ⟨h1', fun hzh => by
                obtain ⟨u, hu, rfl⟩ := h2' hzh
                exact ⟨u, by simp [rR1]; omega, Array.getElem_push_lt hu⟩⟩
            · have heq : i.val = cur := by omega
              have hi_eq : i = ⟨cur, hlt⟩ := Fin.ext heq
              subst hi_eq
              rw [hrc] at hiz; cases hiz
              exact ⟨fun hlt' => by omega, fun _ => ⟨rowsR.size, by simp [rR1], by simp [rR1]⟩⟩)
        have hret : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).1 =
            (splitALoop A h1 (cur + 1) rowsL rowMapL rR1 mR1).1 := by
          rw [splitALoop]; simp [hlt, hget, hrc, hz, rR1, mR1]
        have htime : (splitALoop A h1 cur rowsL rowMapL rowsR rowMapR).time =
            1 + (splitALoop A h1 (cur + 1) rowsL rowMapL rR1 mR1).time := by
          rw [splitALoop]; simp [hlt, hget, hrc, hz, rR1, mR1]
        dsimp only; simp only [hret, htime]
        rcases hrec with ⟨a, b, c1, c2, c3, c4, c5, c6, ct⟩
        exact ⟨a, b, c1, c2, c3, c4, c5, c6, by omega⟩

private theorem pairwise_fin_inj {n : ℕ} {arr : Array (Fin n)} (hpw : arr.toList.Pairwise (· < ·))
    {a b : ℕ} (ha : a < arr.size) (hb : b < arr.size) (heq : arr[a]'ha = arr[b]'hb) : a = b := by
  rcases lt_trichotomy a b with hlt | h | hgt
  · have := (List.pairwise_iff_getElem.mp hpw) a b (by simp [ha]) (by simp [hb]) hlt
    simp only [Array.getElem_toList, heq] at this; exact (lt_irrefl _ this).elim
  · exact h
  · have := (List.pairwise_iff_getElem.mp hpw) b a (by simp [hb]) (by simp [ha]) hgt
    simp only [Array.getElem_toList, heq] at this; exact (lt_irrefl _ this).elim

/-- Specification of `splitSubPermA`: valid compressed sub-permutations, `rL.size + rR.size ≤ r`,
exact distribution-matrix preservation, and time `≤ 2 * r + h`. -/
theorem splitSubPermA_spec {r h : ℕ} {A : SubPerm r h} (hA : A.Valid) (h1 : ℕ) (hh1 : h1 ≤ h) :
    let out := splitSubPermA A h1
    let res := out.ret
    res.AL.Valid ∧ res.AR.Valid ∧
      res.rowsL.size + res.rowsR.size ≤ r ∧
      res.rowsL.toList.Pairwise (· < ·) ∧ res.rowsR.toList.Pairwise (· < ·) ∧
      (∀ (x : Fin (r + 1)) (z : Fin (h1 + 1)),
        res.AL.dist ⟨rankInSorted res.rowsL x.val, by
          have := rankInSorted_le res.rowsL x.val; omega⟩ z =
          A.dist x ⟨z.val, by omega⟩) ∧
      (∀ (x : Fin (r + 1)) (z : Fin (h - h1 + 1)),
        A.dist x ⟨h1 + z.val, by omega⟩ =
          A.dist x ⟨h1, by omega⟩ +
            res.AR.dist ⟨rankInSorted res.rowsR x.val, by
              have := rankInSorted_le res.rowsR x.val; omega⟩ z) ∧
      out.time ≤ 2 * r + h := by
  have hsp := splitALoop_full_spec hA h1 hh1 r 0 (by omega) (Nat.zero_le r) #[] #[] #[] #[]
    rfl rfl (by simp) (by simp) (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ _ h => by omega)
  set spOut := splitALoop A h1 0 #[] #[] #[] #[]
  let rL := spOut.ret.1
  let mL := spOut.ret.2.1
  let rR := spOut.ret.2.2.1
  let mR := spOut.ret.2.2.2
  dsimp only at hsp
  obtain ⟨hsL, hsR, hsum, hpwL, hpwR, hmL, hmR, hcov, hsp_t⟩ := hsp
  have hinjL : ∀ (i₁ i₂ : Fin rL.size) (z : Fin h1),
      mL[i₁.val]'(hsL.symm ▸ i₁.isLt) = some z →
      mL[i₂.val]'(hsL.symm ▸ i₂.isLt) = some z → i₁ = i₂ := by
    intro i₁ i₂ z h1' h2'
    obtain ⟨z1, hz1a, hz1b⟩ := hmL i₁.val i₁.isLt
    obtain ⟨z2, hz2a, hz2b⟩ := hmL i₂.val i₂.isLt
    rw [hz1a] at h1'; rw [hz2a] at h2'; cases h1'; cases h2'
    have hrow_eq : rL[i₁.val]'i₁.isLt = rL[i₂.val]'i₂.isLt := by
      have c1 := (hA.inv_iff _ _).mp hz1b
      have c2 := (hA.inv_iff _ _).mp hz2b
      rw [c1] at c2; exact Option.some.inj c2
    exact Fin.ext (pairwise_fin_inj hpwL i₁.isLt i₂.isLt hrow_eq)
  have hinjR : ∀ (i₁ i₂ : Fin rR.size) (z : Fin (h - h1)),
      mR[i₁.val]'(hsR.symm ▸ i₁.isLt) = some z →
      mR[i₂.val]'(hsR.symm ▸ i₂.isLt) = some z → i₁ = i₂ := by
    intro i₁ i₂ z h1' h2'
    obtain ⟨z1, hz1a, hz1b⟩ := hmR i₁.val i₁.isLt
    obtain ⟨z2, hz2a, hz2b⟩ := hmR i₂.val i₂.isLt
    rw [hz1a] at h1'; rw [hz2a] at h2'; cases h1'; cases h2'
    have hrow_eq : rR[i₁.val]'i₁.isLt = rR[i₂.val]'i₂.isLt := by
      have c1 := (hA.inv_iff _ _).mp hz1b
      have c2 := (hA.inv_iff _ _).mp hz2b
      rw [c1] at c2; exact Option.some.inj c2
    exact Fin.ext (pairwise_fin_inj hpwR i₁.isLt i₂.isLt hrow_eq)
  have hinvL := invertPartialMap_spec mL hsL hinjL
  set cLOut := invertPartialMap (r := rL.size) mL
  obtain ⟨hcL_sz, hcL_inv, hcL_t⟩ := hinvL
  have hinvR := invertPartialMap_spec mR hsR hinjR
  set cROut := invertPartialMap (r := rR.size) mR
  obtain ⟨hcR_sz, hcR_inv, hcR_t⟩ := hinvR
  let AL : SubPerm rL.size h1 := ⟨mL, cLOut.ret⟩
  let AR : SubPerm rR.size (h - h1) := ⟨mR, cROut.ret⟩
  have hAL_v : AL.Valid := ⟨hsL, hcL_sz, fun i j => (hcL_inv j i).symm⟩
  have hAR_v : AR.Valid := ⟨hsR, hcR_sz, fun i j => (hcR_inv j i).symm⟩
  dsimp only
  simp only [splitSubPermA, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
    Nat.add_zero]
  refine ⟨hAL_v, hAR_v, hsum, hpwL, hpwR, ?_, ?_,
    by change spOut.time + (cLOut.time + cROut.time) ≤ 2 * r + h; omega⟩
  · intro x z
    suffices ∀ (d : ℕ) (hd : d ≤ r),
        AL.dist ⟨rankInSorted rL (r - d), by have := rankInSorted_le rL (r - d); omega⟩ z =
          A.dist ⟨r - d, by omega⟩ ⟨z.val, by omega⟩ by
      have h' := this (r - x.val) (by omega)
      have hx_eq : r - (r - x.val) = x.val := by omega
      have hfx : (⟨r - (r - x.val), by omega⟩ : Fin (r + 1)) = x := Fin.ext hx_eq
      simpa [hx_eq, hfx] using h'
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, rankInSorted_top, SubPerm.dist_eq, distributionMatrix_last_row]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let xf : Fin r := ⟨r - (d + 1), by omega⟩
      have hstepA := A.dist_row_step hA xf ⟨z.val, by omega⟩
      have hx1 : xf.castSucc = ⟨r - (d + 1), by omega⟩ := Fin.ext rfl
      have hx2 : xf.succ = ⟨r - d, by omega⟩ := Fin.ext (by dsimp [xf]; omega)
      rw [hx1, hx2] at hstepA
      cases hrc : A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) with
      | none =>
        have hrk : rankInSorted rL (r - (d + 1)) = rankInSorted rL (r - d) := by
          have h1' := rankInSorted_step_not_mem hpwL (x := r - (d + 1)) fun u hu heq => by
            obtain ⟨z', _, hza⟩ := hmL u hu
            have hget_eq : A.rowToCol[(spOut.1.1[u]'hu).val]'(hA.row_size.symm ▸
                (spOut.1.1[u]'hu).isLt) = A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
              congr 1
            rw [hget_eq, hrc] at hza; cases hza
          simpa [show r - (d + 1) + 1 = r - d by omega] using h1'
        rw [hstepA, hrc]; simp only [Nat.add_zero]; rw [← hprev]
        congr 1; exact Fin.ext hrk
      | some z0 =>
        by_cases hz0 : z0.val < h1
        · obtain ⟨u, hu, hru⟩ := (hcov xf z0 hrc).1 hz0
          have hst := rankInSorted_step_mem hpwL hu (show (rL[u]'hu).val = r - (d + 1) by rw [hru])
          have hrk2 : rankInSorted rL (r - d) = u + 1 := by
            simpa [show r - (d + 1) + 1 = r - d by omega] using hst.2
          obtain ⟨z1, hz1a, hz1b⟩ := hmL u hu
          have hget_eq : A.rowToCol[(spOut.1.1[u]'hu).val]'(hA.row_size.symm ▸
              (spOut.1.1[u]'hu).isLt) = A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
            congr 1; exact congrArg Fin.val hru
          rw [hget_eq, hrc] at hz1b
          have hz1v : z1.val = z0.val := by
            have := congrArg Fin.val (Option.some.inj hz1b.symm); simpa using this
          have hstepAL := AL.dist_row_step hAL_v ⟨u, hu⟩ z
          have hfx1 : (⟨u, hu⟩ : Fin rL.size).castSucc =
              ⟨rankInSorted rL (r - (d + 1)), by have := rankInSorted_le rL (r - (d + 1)); omega⟩ :=
            Fin.ext hst.1.symm
          have hfx2 : (⟨u, hu⟩ : Fin rL.size).succ =
              ⟨rankInSorted rL (r - d), by have := rankInSorted_le rL (r - d); omega⟩ :=
            Fin.ext hrk2.symm
          rw [hfx1, hfx2] at hstepAL
          have hmL_eq : AL.rowToCol[u]'(hAL_v.row_size.symm ▸ hu) = some z1 := hz1a
          rw [hstepAL, hmL_eq, hstepA, hrc, hprev]; dsimp only; rw [hz1v]
        · have hrk : rankInSorted rL (r - (d + 1)) = rankInSorted rL (r - d) := by
            have h1' := rankInSorted_step_not_mem hpwL (x := r - (d + 1)) fun u hu heq => by
              obtain ⟨z', _, hza⟩ := hmL u hu
              have hget_eq : A.rowToCol[(spOut.1.1[u]'hu).val]'(hA.row_size.symm ▸
                  (spOut.1.1[u]'hu).isLt) = A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
                congr 1
              rw [hget_eq, hrc] at hza
              have hzv : z'.val = z0.val := by
                have := congrArg Fin.val (Option.some.inj hza.symm); simpa using this
              omega
            simpa [show r - (d + 1) + 1 = r - d by omega] using h1'
          have hnot_lt : ¬ z0.val < z.val := by omega
          rw [hstepA, hrc]; simp only [hnot_lt, ↓reduceIte, Nat.add_zero]; rw [← hprev]
          congr 1; exact Fin.ext hrk
  · intro x z
    suffices ∀ (d : ℕ) (hd : d ≤ r),
        A.dist ⟨r - d, by omega⟩ ⟨h1 + z.val, by omega⟩ =
          A.dist ⟨r - d, by omega⟩ ⟨h1, by omega⟩ +
            AR.dist ⟨rankInSorted rR (r - d), by have := rankInSorted_le rR (r - d); omega⟩ z by
      have h' := this (r - x.val) (by omega)
      have hx_eq : r - (r - x.val) = x.val := by omega
      have hfx : (⟨r - (r - x.val), by omega⟩ : Fin (r + 1)) = x := Fin.ext hx_eq
      simpa [hx_eq, hfx] using h'
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, rankInSorted_top, SubPerm.dist_eq, distributionMatrix_last_row,
        Nat.add_zero]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let xf : Fin r := ⟨r - (d + 1), by omega⟩
      have hstepA1 := A.dist_row_step hA xf ⟨h1 + z.val, by omega⟩
      have hstepA2 := A.dist_row_step hA xf ⟨h1, by omega⟩
      have hx1 : xf.castSucc = ⟨r - (d + 1), by omega⟩ := Fin.ext rfl
      have hx2 : xf.succ = ⟨r - d, by omega⟩ := Fin.ext (by dsimp [xf]; omega)
      rw [hx1, hx2] at hstepA1 hstepA2
      cases hrc : A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) with
      | none =>
        have hrk : rankInSorted rR (r - (d + 1)) = rankInSorted rR (r - d) := by
          have h1' := rankInSorted_step_not_mem hpwR (x := r - (d + 1)) fun u hu heq => by
            obtain ⟨z', _, hza⟩ := hmR u hu
            have hget_eq : A.rowToCol[(spOut.1.2.2.1[u]'hu).val]'(hA.row_size.symm ▸
                (spOut.1.2.2.1[u]'hu).isLt) = A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
              congr 1
            rw [hget_eq, hrc] at hza; cases hza
          simpa [show r - (d + 1) + 1 = r - d by omega] using h1'
        rw [hstepA1, hstepA2, hrc]; simp only [Nat.add_zero]; rw [hprev]
        congr 2; exact Fin.ext hrk.symm
      | some z0 =>
        by_cases hz0 : h1 ≤ z0.val
        · obtain ⟨u, hu, hru⟩ := (hcov xf z0 hrc).2 hz0
          have hst := rankInSorted_step_mem hpwR hu (show (rR[u]'hu).val = r - (d + 1) by rw [hru])
          have hrk2 : rankInSorted rR (r - d) = u + 1 := by
            simpa [show r - (d + 1) + 1 = r - d by omega] using hst.2
          obtain ⟨z1, hz1a, hz1b⟩ := hmR u hu
          have hget_eq : A.rowToCol[(spOut.1.2.2.1[u]'hu).val]'(hA.row_size.symm ▸
              (spOut.1.2.2.1[u]'hu).isLt) = A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
            congr 1; exact congrArg Fin.val hru
          rw [hget_eq, hrc] at hz1b
          have hz1v : h1 + z1.val = z0.val := by
            have := congrArg Fin.val (Option.some.inj hz1b.symm); simpa using this
          have hstepAR := AR.dist_row_step hAR_v ⟨u, hu⟩ z
          have hfx1 : (⟨u, hu⟩ : Fin rR.size).castSucc =
              ⟨rankInSorted rR (r - (d + 1)), by have := rankInSorted_le rR (r - (d + 1)); omega⟩ :=
            Fin.ext hst.1.symm
          have hfx2 : (⟨u, hu⟩ : Fin rR.size).succ =
              ⟨rankInSorted rR (r - d), by have := rankInSorted_le rR (r - d); omega⟩ :=
            Fin.ext hrk2.symm
          rw [hfx1, hfx2] at hstepAR
          have hmR_eq : AR.rowToCol[u]'(hAR_v.row_size.symm ▸ hu) = some z1 := hz1a
          rw [hstepAR, hmR_eq, hstepA1, hstepA2, hrc, hprev]; dsimp only
          split_ifs <;> omega
        · have hrk : rankInSorted rR (r - (d + 1)) = rankInSorted rR (r - d) := by
            have h1' := rankInSorted_step_not_mem hpwR (x := r - (d + 1)) fun u hu heq => by
              obtain ⟨z', _, hza⟩ := hmR u hu
              have hget_eq : A.rowToCol[(spOut.1.2.2.1[u]'hu).val]'(hA.row_size.symm ▸
                  (spOut.1.2.2.1[u]'hu).isLt) =
                  A.rowToCol[xf.val]'(hA.row_size.symm ▸ xf.isLt) := by
                congr 1
              rw [hget_eq, hrc] at hza
              have hzv : h1 + z'.val = z0.val := by
                have := congrArg Fin.val (Option.some.inj hza.symm); simpa using this
              omega
            simpa [show r - (d + 1) + 1 = r - d by omega] using h1'
          rw [hstepA1, hstepA2, hrc, hprev]
          have hfeq : (⟨rankInSorted rR (r - (d + 1)), by
              have := rankInSorted_le rR (r - (d + 1)); omega⟩ : Fin (rR.size + 1)) =
              ⟨rankInSorted rR (r - d), by have := rankInSorted_le rR (r - d); omega⟩ :=
            Fin.ext hrk
          rw [hfeq]; dsimp only
          split_ifs <;> omega

/-- Transpose a `SubPerm r c` into a `SubPerm c r` in `0` ticks. -/
def SubPerm.transpose {r c : ℕ} (P : SubPerm r c) : SubPerm c r :=
  ⟨P.colToRow, P.rowToCol⟩

/-- Transposing preserves `SubPerm.Valid`. -/
theorem SubPerm.transpose_valid {r c : ℕ} {P : SubPerm r c} (hP : P.Valid) :
    P.transpose.Valid :=
  ⟨hP.col_size, hP.row_size, fun j i => (hP.inv_iff i j).symm⟩

/-- Split `B : SubPerm h c` at middle row `h1 ≤ h` into active-compressed top and bottom
sub-permutations in `≤ 2 * c + h` ticks. -/
def splitSubPermB {h c : ℕ} (B : SubPerm h c) (h1 : ℕ) : TimeM ℕ (SplitBOut h c h1) := do
  let sp ← splitSubPermA B.transpose h1
  return ⟨sp.rowsL, sp.AL.transpose, sp.rowsR, sp.AR.transpose⟩

/-- Specification of `splitSubPermB`: valid compressed sub-permutations,
`colsT.size + colsB.size ≤ c`, exact distribution-matrix preservation, and time `≤ 2 * c + h`. -/
theorem splitSubPermB_spec {h c : ℕ} {B : SubPerm h c} (hB : B.Valid) (h1 : ℕ) (hh1 : h1 ≤ h) :
    let out := splitSubPermB B h1
    let res := out.ret
    res.BT.Valid ∧ res.BB.Valid ∧
      res.colsT.size + res.colsB.size ≤ c ∧
      res.colsT.toList.Pairwise (· < ·) ∧ res.colsB.toList.Pairwise (· < ·) ∧
      (∀ (z : Fin (h1 + 1)) (y : Fin (c + 1)),
        B.dist ⟨z.val, by omega⟩ y =
          res.BT.dist z ⟨rankInSorted res.colsT y.val, by
            have := rankInSorted_le res.colsT y.val; omega⟩ +
            B.dist ⟨h1, by omega⟩ y) ∧
      (∀ (z : Fin (h - h1 + 1)) (y : Fin (c + 1)),
        res.BB.dist z ⟨rankInSorted res.colsB y.val, by
          have := rankInSorted_le res.colsB y.val; omega⟩ =
          B.dist ⟨h1 + z.val, by omega⟩ y) ∧
      out.time ≤ 2 * c + h := by
  set spOut := splitSubPermA B.transpose h1
  set sp := spOut.ret
  have hsp := splitSubPermA_spec (SubPerm.transpose_valid hB) h1 hh1
  have htrans_rel : ∀ {p q : ℕ} (Q : SubPerm p q) (hQ : Q.Valid)
      (a : Fin (q + 1)) (b : Fin (p + 1)),
      Q.dist b a + Q.transpose.dist ⟨0, Nat.zero_lt_succ q⟩ b +
        Q.transpose.dist a ⟨p, Nat.lt_succ_self p⟩ =
      Q.transpose.dist ⟨0, Nat.zero_lt_succ q⟩ ⟨p, Nat.lt_succ_self p⟩ +
        Q.transpose.dist a b := by
    intro p q Q hQ a b
    have hcd := distributionMatrix_crossDiff Q.transpose.mat
      (x := ⟨0, Nat.zero_lt_succ q⟩) (x' := a) (Fin.le_def.mpr (Nat.zero_le _))
      (y := b) (y' := ⟨p, Nat.lt_succ_self p⟩) (Fin.le_def.mpr (by dsimp; omega))
    have hrect :
        (∑ j : Fin q, ∑ i : Fin p,
          if 0 ≤ j.val ∧ j.val < a.val ∧ b.val ≤ i.val ∧ i.val < p then
            Q.transpose.mat j i
          else 0) = Q.dist b a := by
      conv_rhs => rw [SubPerm.dist_eq, distributionMatrix_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      have hmeq : Q.transpose.mat j i = Q.mat i j := by
        rw [Q.transpose.mat_eq_row (SubPerm.transpose_valid hQ), Q.mat_eq_col hQ]; rfl
      simp [hmeq, i.isLt, and_comm]
    rw [hrect] at hcd
    simp only [← SubPerm.dist_eq] at hcd
    omega
  dsimp only at hsp ⊢
  simp only [splitSubPermB, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
    Nat.add_zero]
  refine ⟨SubPerm.transpose_valid hsp.1, SubPerm.transpose_valid hsp.2.1, hsp.2.2.1, hsp.2.2.2.1,
    hsp.2.2.2.2.1, ?_, ?_, hsp.2.2.2.2.2.2.2⟩
  · intro z y
    have h1' := htrans_rel B hB y ⟨z.val, by omega⟩
    have h2' := htrans_rel B hB y ⟨h1, by omega⟩
    have h3' := htrans_rel sp.AL.transpose (SubPerm.transpose_valid hsp.1)
      ⟨rankInSorted sp.rowsL y.val, by have := rankInSorted_le sp.rowsL y.val; omega⟩ z
    have hAL_tt : sp.AL.transpose.transpose = sp.AL := rfl
    rw [hAL_tt] at h3'
    have eq1 := hsp.2.2.2.2.2.1 y z
    have eq2 := hsp.2.2.2.2.2.1 y ⟨h1, Nat.lt_succ_self h1⟩
    have eq3 := hsp.2.2.2.2.2.1 ⟨0, Nat.zero_lt_succ c⟩ z
    have eq4 := hsp.2.2.2.2.2.1 ⟨0, Nat.zero_lt_succ c⟩ ⟨h1, Nat.lt_succ_self h1⟩
    simp only [rankInSorted_zero] at eq3 eq4
    dsimp only [sp, spOut] at h3' ⊢
    have heq_f : (⟨(⟨h1, Nat.lt_succ_self h1⟩ : Fin (h1 + 1)).val, by omega⟩ : Fin (h + 1)) =
        ⟨h1, by omega⟩ := rfl
    rw [heq_f] at eq2 eq4
    omega
  · intro z y
    have h1' := htrans_rel B hB y ⟨h1 + z.val, by omega⟩
    have h2' := htrans_rel sp.AR.transpose (SubPerm.transpose_valid hsp.2.1)
      ⟨rankInSorted sp.rowsR y.val, by have := rankInSorted_le sp.rowsR y.val; omega⟩ z
    have hAR_tt : sp.AR.transpose.transpose = sp.AR := rfl
    rw [hAR_tt] at h2'
    have eq1 := hsp.2.2.2.2.2.2.1 y z
    have eq2 := hsp.2.2.2.2.2.2.1 y ⟨h - h1, Nat.lt_succ_self (h - h1)⟩
    have eq3 := hsp.2.2.2.2.2.2.1 ⟨0, Nat.zero_lt_succ c⟩ z
    have eq4 := hsp.2.2.2.2.2.2.1 ⟨0, Nat.zero_lt_succ c⟩ ⟨h - h1, Nat.lt_succ_self (h - h1)⟩
    simp only [rankInSorted_zero] at eq3 eq4
    have hh_eq : (⟨h1 + (h - h1), by omega⟩ : Fin (h + 1)) = ⟨h, Nat.lt_succ_self h⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hh_eq] at eq2 eq4
    dsimp only [sp, spOut] at h2' ⊢
    omega

private def uncompressLoop {r c : ℕ} (rows : Array (Fin r)) (cols : Array (Fin c))
    (C : SubPerm rows.size cols.size) (u : ℕ) (rowMap : Array (Option (Fin c))) :
    TimeM ℕ (Array (Option (Fin c))) :=
  if hu : u < rows.size then do
    TimeM.tick 1
    let rowMap' :=
      match C.rowToCol[u]? with
      | some (some v) =>
        let rIdx := (rows[u]'hu).val
        if hr : rIdx < rowMap.size then
          rowMap.set rIdx (some (cols[v.val]'v.isLt)) hr
        else rowMap
      | _ => rowMap
    uncompressLoop rows cols C (u + 1) rowMap'
  else
    pure rowMap
termination_by rows.size - u

/-- Lift a compressed sub-permutation `C : SubPerm rows.size cols.size` back to `SubPerm r c`
along strictly increasing index arrays `rows` and `cols`, in `2 * r + c + rows.size` ticks. -/
def uncompressSubPerm {r c : ℕ} (rows : Array (Fin r)) (cols : Array (Fin c))
    (C : SubPerm rows.size cols.size) : TimeM ℕ (SubPerm r c) := do
  TimeM.tick r
  let rowMap ← uncompressLoop rows cols C 0 (Array.replicate r none)
  let colMap ← invertPartialMap (r := r) rowMap
  return ⟨rowMap, colMap⟩

private theorem uncompressLoop_size {r c : ℕ} (rows : Array (Fin r)) (cols : Array (Fin c))
    (C : SubPerm rows.size cols.size) :
    ∀ (u : ℕ) (rowMap : Array (Option (Fin c))),
      (uncompressLoop rows cols C u rowMap).ret.size = rowMap.size := by
  intro u
  induction hrem : rows.size - u generalizing u with
  | zero =>
    intro rowMap; have hnot : ¬ u < rows.size := by omega
    rw [uncompressLoop]; simp [hnot]
  | succ d ih =>
    intro rowMap; have hlt : u < rows.size := by omega
    rw [uncompressLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (u + 1) (by omega)]
    cases C.rowToCol[u]? with
    | none => rfl
    | some o => cases o with | none => rfl | some v => split_ifs <;> simp

private theorem uncompressLoop_spec {r c : ℕ} (rows : Array (Fin r)) (cols : Array (Fin c))
    (hpwR : rows.toList.Pairwise (· < ·)) (C : SubPerm rows.size cols.size) (hC : C.Valid) :
    ∀ (d u : ℕ), rows.size - u = d → ∀ (_hu : u ≤ rows.size)
      (rowMap : Array (Option (Fin c))) (hrm : rowMap.size = r),
      (∀ (i : Fin r) (j : Fin c),
        rowMap[i.val]'(hrm.symm ▸ i.isLt) = some j ↔
          ∃ (a : Fin rows.size) (b : Fin cols.size),
            a.val < u ∧ rows[a.val]'a.isLt = i ∧ cols[b.val]'b.isLt = j ∧
              C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) = some b) →
      let out := uncompressLoop rows cols C u rowMap
      out.ret.size = r ∧
        (∀ (i : Fin r) (j : Fin c),
          out.ret[i.val]'(by rw [uncompressLoop_size, hrm]; exact i.isLt) = some j ↔
            ∃ (a : Fin rows.size) (b : Fin cols.size),
              rows[a.val]'a.isLt = i ∧ cols[b.val]'b.isLt = j ∧
                C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) = some b) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro u hrem hu rowMap hrm hprev
    have hnot : ¬ u < rows.size := by omega
    have hret : (uncompressLoop rows cols C u rowMap).ret = rowMap := by
      rw [uncompressLoop]; simp [hnot]
    have htime : (uncompressLoop rows cols C u rowMap).time = 0 := by
      rw [uncompressLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    refine ⟨hrm, fun i j => ?_, trivial⟩
    rw [hprev i j]
    exact ⟨fun ⟨a, b, _, h1, h2, h3⟩ => ⟨a, b, h1, h2, h3⟩,
      fun ⟨a, b, h1, h2, h3⟩ => ⟨a, b, by omega, h1, h2, h3⟩⟩
  | succ d ih =>
    intro u hrem hu rowMap hrm hprev
    have hlt : u < rows.size := by omega
    have hget : C.rowToCol[u]? = some (C.rowToCol[u]'(by rw [hC.row_size]; exact hlt)) :=
      Array.getElem?_eq_getElem (by rw [hC.row_size]; exact hlt)
    let rIdx := (rows[u]'hlt).val
    let rowMap' : Array (Option (Fin c)) :=
      match C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) with
      | some v => rowMap.set rIdx (some (cols[v.val]'v.isLt)) (hrm.symm ▸ (rows[u]'hlt).isLt)
      | none => rowMap
    have hrm' : rowMap'.size = r := by
      dsimp only [rowMap']; cases C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) <;> simp [hrm]
    have hprev' : ∀ (i : Fin r) (j : Fin c),
        rowMap'[i.val]'(hrm'.symm ▸ i.isLt) = some j ↔
          ∃ (a : Fin rows.size) (b : Fin cols.size),
            a.val < u + 1 ∧ rows[a.val]'a.isLt = i ∧ cols[b.val]'b.isLt = j ∧
              C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) = some b := by
      intro i j
      cases hcu : C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) with
      | none =>
        have heq : rowMap' = rowMap := by simp [rowMap', hcu]
        simp only [heq, hprev i j]
        constructor
        · rintro ⟨a, b, ha, h1, h2, h3⟩; exact ⟨a, b, by omega, h1, h2, h3⟩
        · rintro ⟨a, b, ha, h1, h2, h3⟩
          refine ⟨a, b, ?_, h1, h2, h3⟩
          by_contra hge
          have hae : a.val = u := by omega
          have hce : C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) =
              C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) := by congr 1
          rw [hce, hcu] at h3; cases h3
      | some v0 =>
        have heq : rowMap' = rowMap.set rIdx (some (cols[v0.val]'v0.isLt))
            (hrm.symm ▸ (rows[u]'hlt).isLt) := by simp [rowMap', hcu]
        by_cases hi : i = rows[u]'hlt
        · subst hi
          have hget' : rowMap'[(rows[u]'hlt).val]'(hrm'.symm ▸ (rows[u]'hlt).isLt) =
              some (cols[v0.val]'v0.isLt) := by simp [heq, rIdx]
          rw [hget']
          constructor
          · intro hj
            exact ⟨⟨u, hlt⟩, v0, by dsimp; omega, rfl, Option.some.inj hj, hcu⟩
          · rintro ⟨a, b, _, ha_eq, hb_eq, hcb⟩
            have hau : a.val = u := pairwise_fin_inj hpwR a.isLt hlt ha_eq
            have hce : C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) =
                C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) := by congr 1
            rw [hce, hcu] at hcb
            have hbv : b = v0 := (Option.some.inj hcb).symm
            subst hbv; rw [hb_eq]
        · have hne : rIdx ≠ i.val := fun h => hi (Fin.ext h.symm)
          have hget' : rowMap'[i.val]'(hrm'.symm ▸ i.isLt) = rowMap[i.val]'(hrm.symm ▸ i.isLt) := by
            simp only [heq]
            exact Array.getElem_set_ne (hrm.symm ▸ (rows[u]'hlt).isLt) (hrm.symm ▸ i.isLt) hne
          rw [hget', hprev i j]
          constructor
          · rintro ⟨a, b, ha, h1, h2, h3⟩; exact ⟨a, b, by omega, h1, h2, h3⟩
          · rintro ⟨a, b, ha, h1, h2, h3⟩
            refine ⟨a, b, ?_, h1, h2, h3⟩
            by_contra hge
            have hae : a.val = u := by omega
            have hre : rows[a.val]'a.isLt = rows[u]'hlt := by congr 1
            rw [hre] at h1; exact hi h1.symm
    have hrec := ih (u + 1) (by omega) (by omega) rowMap' hrm' hprev'
    have hret : (uncompressLoop rows cols C u rowMap).ret =
        (uncompressLoop rows cols C (u + 1) rowMap').ret := by
      rw [uncompressLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hget]
      cases hcu : C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) with
      | none => simp [rowMap', hcu]
      | some v0 => simp [rowMap', hcu, rIdx, hrm]
    have htime : (uncompressLoop rows cols C u rowMap).time =
        1 + (uncompressLoop rows cols C (u + 1) rowMap').time := by
      rw [uncompressLoop]; simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, hget]
      cases hcu : C.rowToCol[u]'(by rw [hC.row_size]; exact hlt) with
      | none => simp [rowMap', hcu]
      | some v0 => simp [rowMap', hcu, rIdx, hrm]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

/-- Specification of `uncompressSubPerm`: returns a valid `SubPerm r c` whose distribution matrix
matches `C.dist` at `(rankInSorted rows x, rankInSorted cols y)`, in `2 * r + c + rows.size`
ticks. -/
theorem uncompressSubPerm_spec {r c : ℕ} (rows : Array (Fin r)) (cols : Array (Fin c))
    (hpwR : rows.toList.Pairwise (· < ·)) (hpwC : cols.toList.Pairwise (· < ·))
    (C : SubPerm rows.size cols.size) (hC : C.Valid) :
    let out := uncompressSubPerm rows cols C
    ∃ (hv : out.ret.Valid),
      (∀ (i : Fin r) (j : Fin c),
        out.ret.rowToCol[i.val]'(hv.row_size.symm ▸ i.isLt) = some j ↔
          ∃ (a : Fin rows.size) (b : Fin cols.size),
            rows[a.val]'a.isLt = i ∧ cols[b.val]'b.isLt = j ∧
              C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) = some b) ∧
      (∀ (x : Fin (r + 1)) (y : Fin (c + 1)),
        out.ret.dist x y = C.dist
          ⟨rankInSorted rows x.val, by have := rankInSorted_le rows x.val; omega⟩
          ⟨rankInSorted cols y.val, by have := rankInSorted_le cols y.val; omega⟩) ∧
      out.time = 2 * r + c + rows.size := by
  have hlp := uncompressLoop_spec rows cols hpwR C hC rows.size 0 (by omega) (Nat.zero_le _)
    (Array.replicate r none) (by simp) (fun i j => by simp)
  set lpOut := uncompressLoop rows cols C 0 (Array.replicate r none)
  have hinj : ∀ (i₁ i₂ : Fin r) (j : Fin c),
      lpOut.ret[i₁.val]'(hlp.1.symm ▸ i₁.isLt) = some j →
      lpOut.ret[i₂.val]'(hlp.1.symm ▸ i₂.isLt) = some j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    obtain ⟨a₁, b₁, hr1, hc1, hm1⟩ := (hlp.2.1 i₁ j).mp h1
    obtain ⟨a₂, b₂, hr2, hc2, hm2⟩ := (hlp.2.1 i₂ j).mp h2
    have hb_eq : b₁ = b₂ := Fin.ext (pairwise_fin_inj hpwC b₁.isLt b₂.isLt (hc1.trans hc2.symm))
    subst hb_eq
    have ha_eq : a₁ = a₂ := by
      have c1 := (hC.inv_iff a₁ b₁).mp hm1
      have c2 := (hC.inv_iff a₂ b₁).mp hm2
      rw [c1] at c2; exact Option.some.inj c2
    subst ha_eq; rw [← hr1, hr2]
  have hinv := invertPartialMap_spec lpOut.ret hlp.1 hinj
  set invOut := invertPartialMap (r := r) lpOut.ret
  obtain ⟨hinv_sz, hinv_iff, hinv_t⟩ := hinv
  let res : SubPerm r c := ⟨lpOut.ret, invOut.ret⟩
  have hres_v : res.Valid := ⟨hlp.1, hinv_sz, fun i j => (hinv_iff j i).symm⟩
  have hret : (uncompressSubPerm rows cols C).ret = res := by
    simp [uncompressSubPerm, lpOut, invOut, res]
  have htime : (uncompressSubPerm rows cols C).time = r + (lpOut.time + invOut.time) := by
    simp [uncompressSubPerm, lpOut, invOut]
  have hlp_t : lpOut.time = rows.size := hlp.2.2
  dsimp only; rw [hret, htime]
  refine ⟨hres_v, fun i j => hlp.2.1 i j, ?_, by omega⟩
  intro x y
  suffices ∀ (d : ℕ) (hd : d ≤ r),
      res.dist ⟨r - d, by omega⟩ y = C.dist
        ⟨rankInSorted rows (r - d), by have := rankInSorted_le rows (r - d); omega⟩
        ⟨rankInSorted cols y.val, by have := rankInSorted_le cols y.val; omega⟩ by
    have h' := this (r - x.val) (by omega)
    have hx_eq : r - (r - x.val) = x.val := by omega
    have hfx : (⟨r - (r - x.val), by omega⟩ : Fin (r + 1)) = x := Fin.ext hx_eq
    simpa [hx_eq, hfx] using h'
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, rankInSorted_top, SubPerm.dist_eq, distributionMatrix_last_row]
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    let xf : Fin r := ⟨r - (d + 1), by omega⟩
    have hres_step := res.dist_row_step hres_v xf y
    have hx1 : xf.castSucc = ⟨r - (d + 1), by omega⟩ := Fin.ext rfl
    have hx2 : xf.succ = ⟨r - d, by omega⟩ := Fin.ext (by dsimp [xf]; omega)
    rw [hx1, hx2] at hres_step
    by_cases hex : ∃ (a : Fin rows.size), rows[a.val]'a.isLt = xf
    · obtain ⟨a, ha_eq⟩ := hex
      have hst := rankInSorted_step_mem hpwR a.isLt
        (show (rows[a.val]'a.isLt).val = r - (d + 1) by rw [ha_eq])
      have hrk2 : rankInSorted rows (r - d) = a.val + 1 := by
        simpa [show r - (d + 1) + 1 = r - d by omega] using hst.2
      have hC_step := C.dist_row_step hC a
        ⟨rankInSorted cols y.val, by have := rankInSorted_le cols y.val; omega⟩
      have hfa1 : a.castSucc = ⟨rankInSorted rows (r - (d + 1)), by
          have := rankInSorted_le rows (r - (d + 1)); omega⟩ := Fin.ext hst.1.symm
      have hfa2 : a.succ = ⟨rankInSorted rows (r - d), by
          have := rankInSorted_le rows (r - d); omega⟩ := Fin.ext hrk2.symm
      rw [hfa1, hfa2] at hC_step
      cases hca : C.rowToCol[a.val]'(hC.row_size.symm ▸ a.isLt) with
      | none =>
        have hres_none : res.rowToCol[xf.val]'(hres_v.row_size.symm ▸ xf.isLt) = none := by
          cases hrx : res.rowToCol[xf.val]'(hres_v.row_size.symm ▸ xf.isLt) with
          | none => rfl
          | some j0 =>
            obtain ⟨a', _, ha', _, hcb⟩ := (hlp.2.1 xf j0).mp hrx
            have ha_eq' : a' = a :=
              Fin.ext (pairwise_fin_inj hpwR a'.isLt a.isLt (ha'.trans ha_eq.symm))
            subst ha_eq'; rw [hca] at hcb; cases hcb
        rw [hres_step, hres_none, hC_step, hca, hprev]
      | some b =>
        have hres_some : res.rowToCol[xf.val]'(hres_v.row_size.symm ▸ xf.isLt) =
            some (cols[b.val]'b.isLt) :=
          (hlp.2.1 xf (cols[b.val]'b.isLt)).mpr ⟨a, b, ha_eq, rfl, hca⟩
        rw [hres_step, hres_some, hC_step, hca, hprev]
        have hiff := lt_rankInSorted_iff hpwC y.val b.isLt
        simp only [hiff]
    · have hrk : rankInSorted rows (r - (d + 1)) = rankInSorted rows (r - d) := by
        have h1' := rankInSorted_step_not_mem hpwR (x := r - (d + 1)) fun u hu heq =>
          hex ⟨⟨u, hu⟩, Fin.ext heq⟩
        simpa [show r - (d + 1) + 1 = r - d by omega] using h1'
      have hres_none : res.rowToCol[xf.val]'(hres_v.row_size.symm ▸ xf.isLt) = none := by
        cases hrx : res.rowToCol[xf.val]'(hres_v.row_size.symm ▸ xf.isLt) with
        | none => rfl
        | some j0 =>
          obtain ⟨a', _, ha', _, _⟩ := (hlp.2.1 xf j0).mp hrx
          exact absurd ⟨a', ha'⟩ hex
      rw [hres_step, hres_none, Nat.add_zero, hprev]
      congr 1; exact Fin.ext hrk.symm

end ActiveCompression

end Papers.arxiv_1810_07422
