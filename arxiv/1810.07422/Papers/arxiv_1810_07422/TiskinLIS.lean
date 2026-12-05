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
public import Papers.arxiv_1810_07422.PatienceLIS
public import Papers.arxiv_1810_07422.TiskinCombing
public import Papers.arxiv_1810_07422.UnitMongeMul
public import Papers.arxiv_1810_07422.DominanceCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tiskin's LIS-in-Range / LDS-in-Range Implicit Matrix and Lemma 5

This module formalizes Section 4's LIS-in-range / LDS-in-range matrix `M`, **Lemma 5**,
**Tiskin's Theorem 4.10** (`main.tex:613-620`), and the $O(n \log^2 n)$-build,
$O(\log n)$-query implicit range-LIS and range-LDS data structures (`main.tex:550-625`) of
Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.lisMatrix`: the `(n + 1) × (n + 1)` matrix `M[i, j]` equal to
  `lisRange S i j` for `i < j` and `j - i` otherwise (`main.tex:552-554`).
* `Papers.arxiv_1810_07422.ldsMatrix`: the dual LDS-in-range matrix (`main.tex:623-624`).
* `Papers.arxiv_1810_07422.buildTiskinSubPerm`: $O(n \log^2 n)$ divide-and-conquer seaweed
  combing computing Tiskin's sub-permutation representation `P : SubPerm n n`.
* `Papers.arxiv_1810_07422.TiskinLISOracle`, `buildTiskinLISOracle`, `TiskinLISOracle.query`:
  $O(n \log^2 n)$-preprocessing, $O(\log n)$-query oracle for `lisMatrix S i j`.
* `Papers.arxiv_1810_07422.TiskinLDSOracle`, `buildTiskinLDSOracle`, `TiskinLDSOracle.query`:
  $O(n \log^2 n)$-preprocessing, $O(\log n)$-query oracle for `ldsMatrix S i j`.

## Main results

* `Papers.arxiv_1810_07422.lisMatrix_isAntiMonge` (**Lemma 5**):
  `lisMatrix S` is anti-Monge for any injective `S : Fin n → α`.
* `Papers.arxiv_1810_07422.ldsMatrix_isAntiMonge`: `ldsMatrix S` is anti-Monge.
* `Papers.arxiv_1810_07422.tiskin_perm_matrix_exists` (**Tiskin Theorem 4.10**,
  `main.tex:618-620`): there exists a `2n × 2n` permutation matrix `P` representing `lisMatrix S`.
* `Papers.arxiv_1810_07422.buildTiskinLISOracle_spec`, `buildTiskinLDSOracle_spec`:
  $O(n \log^2 n)$ preprocessing and $O(\log n)$ exact query guarantees.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section MatrixDefs

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The `(n + 1) × (n + 1)` LIS-in-range matrix `M` (`main.tex:552-554`):
`M[i, j] = lisRange S i j` for `i < j`, and `M[i, j] = j - i` otherwise. -/
noncomputable def lisMatrix (S : Fin n → α) (i j : Fin (n + 1)) : ℤ :=
  if i.val < j.val then (lisRange S i.val j.val : ℤ) else (j.val : ℤ) - (i.val : ℤ)

/-- The `(n + 1) × (n + 1)` LDS-in-range matrix (`main.tex:623-624`):
`M_LDS[i, j] = ldsRange S i j` for `i < j`, and `M_LDS[i, j] = j - i` otherwise. -/
noncomputable def ldsMatrix (S : Fin n → α) (i j : Fin (n + 1)) : ℤ :=
  if i.val < j.val then (ldsRange S i.val j.val : ℤ) else (j.val : ℤ) - (i.val : ℤ)

/-- Value of `lisMatrix S i j` in the strictly upper-triangular region `i < j`. -/
theorem lisMatrix_of_lt (S : Fin n → α) {i j : Fin (n + 1)} (h : i.val < j.val) :
    lisMatrix S i j = (lisRange S i.val j.val : ℤ) := by
  simp only [lisMatrix, h, ↓reduceIte]

/-- Value of `lisMatrix S i j` on or below the diagonal `j ≤ i`. -/
theorem lisMatrix_of_ge (S : Fin n → α) {i j : Fin (n + 1)} (h : j.val ≤ i.val) :
    lisMatrix S i j = (j.val : ℤ) - (i.val : ℤ) := by
  have hnot : ¬ i.val < j.val := Nat.not_lt.mpr h
  simp only [lisMatrix, hnot, ↓reduceIte]

/-- Value of `ldsMatrix S i j` in the strictly upper-triangular region `i < j`. -/
theorem ldsMatrix_of_lt (S : Fin n → α) {i j : Fin (n + 1)} (h : i.val < j.val) :
    ldsMatrix S i j = (ldsRange S i.val j.val : ℤ) := by
  simp only [ldsMatrix, h, ↓reduceIte]

/-- Value of `ldsMatrix S i j` on or below the diagonal `j ≤ i`. -/
theorem ldsMatrix_of_ge (S : Fin n → α) {i j : Fin (n + 1)} (h : j.val ≤ i.val) :
    ldsMatrix S i j = (j.val : ℤ) - (i.val : ℤ) := by
  have hnot : ¬ i.val < j.val := Nat.not_lt.mpr h
  simp only [ldsMatrix, hnot, ↓reduceIte]

/-- Order-dual identity relating `ldsMatrix` to `lisMatrix`. -/
theorem ldsMatrix_eq_lisMatrix_dual (S : Fin n → α) (i j : Fin (n + 1)) :
    ldsMatrix S i j = lisMatrix (OrderDual.toDual ∘ S) i j := by
  simp only [ldsMatrix, lisMatrix, ldsRange_eq_lisRange_dual]

end MatrixDefs

section SeaweedCombing

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Output of divide-and-conquer seaweed combing on value-rank slice `[vLo, vHi)`. -/
private structure CombingOut (n m : ℕ) where
  pos : Array (Fin n)
  P : SubPerm m m

private theorem subPerm_valid_cast {a b : ℕ} (h : a = b) {P : SubPerm a a} (hP : P.Valid) :
    (h ▸ P).Valid := by
  subst h; exact hP

private theorem subPerm_dist_cast {a b : ℕ} (h : a = b) (P : SubPerm a a) (x y : Fin (b + 1)) :
    (h ▸ P).dist x y = P.dist ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
  subst h; rfl

/-- Divide-and-conquer seaweed combing (`combingDC`): given `sortedIdx` (indices of `S` sorted
strictly by `S`-value) and a value-rank slice `[vLo, vHi)`, computes `(pos, P)` where `pos` lists
the positions in `[vLo, vHi)` in strictly increasing order and
`P.dist a b = if a ≤ b then (b - a) - lisInPos S pos a b else 0`
in $O(m \log^2 m)$ ticks. -/
private def combingDC {n : ℕ} (sortedIdx : Array (Fin n)) (vLo vHi : ℕ) :
    TimeM ℕ (CombingOut n (vHi - vLo)) :=
  if h0 : vHi - vLo = 0 then do
    TimeM.tick 1
    let P ← SubPerm.empty (vHi - vLo) (vHi - vLo)
    return ⟨#[], P⟩
  else if h1 : vHi - vLo = 1 then do
    TimeM.tick 2
    let P ← SubPerm.empty (vHi - vLo) (vHi - vLo)
    if hv : vLo < sortedIdx.size then
      return ⟨#[sortedIdx[vLo]'hv], P⟩
    else
      return ⟨#[], P⟩
  else do
    let m := vHi - vLo
    let vMid := vLo + m / 2
    let outL ← combingDC sortedIdx vLo vMid
    let outR ← combingDC sortedIdx vMid vHi
    let mL := vMid - vLo
    let mR := vHi - vMid
    if hsz : outL.pos.size = mL ∧ outR.pos.size = mR then do
      let mg ← mergePosLoop outL.pos outR.pos hsz.1 hsz.2 0 0 #[] #[] #[] #[]
      let isL : Fin (mL + mR) → Option (Fin mL) := fun u =>
        match mg.tag[u.val]? with
        | some (.inl a) => some a
        | _ => none
      let isR : Fin (mL + mR) → Option (Fin mR) := fun u =>
        match mg.tag[u.val]? with
        | some (.inr b) => some b
        | _ => none
      let PL_hat ← liftDiagSubPerm outL.P mg.mapL isL
      let PR_hat ← liftDiagSubPerm outR.P mg.mapR isR
      let C ← unitMongeMul PL_hat PR_hat
      let hmEq : mL + mR = vHi - vLo := by omega
      return ⟨mg.pos, hmEq ▸ C⟩
    else do
      let P ← SubPerm.empty (vHi - vLo) (vHi - vLo)
      return ⟨#[], P⟩
termination_by vHi - vLo

private theorem combingDC_time_step {m mL mR k tL tR tMg tLL tLR tMul : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hsum : mL + mR = m)
    (htL : tL ≤ 58 * mL * (k ^ 2) + 10) (htR : tR ≤ 58 * mR * (k ^ 2) + 10)
    (htMg : tMg = m) (htLL : tLL = 3 * m) (htLR : tLR = 3 * m)
    (htMul : tMul ≤ 16 * (m + m + m) * (k + 1)) :
    tL + (tR + (tMg + (tLL + (tLR + tMul)))) ≤ 58 * m * ((k + 1) ^ 2) + 10 := by
  have h1 : tL + tR ≤ 58 * m * (k ^ 2) + 20 := by
    have hEq : 58 * mL * k ^ 2 + 58 * mR * k ^ 2 = 58 * m * k ^ 2 := by
      rw [← hsum]; ring
    omega
  have h2 : 58 * m * (k + 1) ^ 2 = 58 * m * k ^ 2 + 116 * m * k + 58 * m := by ring
  have h3 : 16 * (m + m + m) * (k + 1) = 48 * m * k + 48 * m := by ring
  have hmk : 2 ≤ m * k := by nlinarith
  have h4 : 48 * m * k + 10 ≤ 116 * m * k := by nlinarith
  omega

/-- Key LIS-splitting identity: if `pos` is the strictly increasing merge of `posL` and `posR`
where every element of `posL` has strictly smaller `S`-value than every element of `posR`,
then `min_{a ≤ z ≤ b} (((z - a) - lisL) + ((b - z) - lisR)) = (b - a) - lisInPos S pos a b`. -/
private theorem combing_merge_lis_eq {S : Fin n → α} {m mL mR : ℕ}
    {pos posL posR : Array (Fin n)} {mapL : Array (Fin m)} {mapR : Array (Fin m)}
    (hszP : pos.size = m) (hszL : posL.size = mL) (hszR : posR.size = mR)
    (hmL : mapL.size = mL) (hmR : mapR.size = mR)
    (hpwP : pos.toList.Pairwise (· < ·))
    (hpwML : mapL.toList.Pairwise (· < ·)) (hpwMR : mapR.toList.Pairwise (· < ·))
    (hmapL_pos : ∀ (a : Fin mL),
      pos[(mapL[a.val]'(hmL.symm ▸ a.isLt)).val]'(by omega) = posL[a.val]'(hszL.symm ▸ a.isLt))
    (hmapR_pos : ∀ (b : Fin mR),
      pos[(mapR[b.val]'(hmR.symm ▸ b.isLt)).val]'(by omega) = posR[b.val]'(hszR.symm ▸ b.isLt))
    (hcov : ∀ (u : Fin m),
      (∃ (a : Fin mL), mapL[a.val]'(hmL.symm ▸ a.isLt) = u) ∨
      (∃ (b : Fin mR), mapR[b.val]'(hmR.symm ▸ b.isLt) = u))
    (hval_lt : ∀ (a : Fin mL) (b : Fin mR),
      S (posL[a.val]'(hszL.symm ▸ a.isLt)) < S (posR[b.val]'(hszR.symm ▸ b.isLt)))
    {PL PR : SubPerm m m}
    (hPL_dist : ∀ (x y : Fin (m + 1)),
      PL.dist x y = if x.val ≤ y.val then
        (y.val - x.val) - lisInPos S posL (rankInSorted mapL x.val) (rankInSorted mapL y.val)
      else 0)
    (hPR_dist : ∀ (x y : Fin (m + 1)),
      PR.dist x y = if x.val ≤ y.val then
        (y.val - x.val) - lisInPos S posR (rankInSorted mapR x.val) (rankInSorted mapR y.val)
      else 0)
    (x y : Fin (m + 1)) :
    minPlusDist PL PR x y =
      if x.val ≤ y.val then (y.val - x.val) - lisInPos S pos x.val y.val else 0 := by
  by_cases hxy : x.val ≤ y.val
  · simp only [hxy, ↓reduceIte]
    have hlis_le_sub : lisInPos S pos x.val y.val ≤ y.val - x.val := lisInPos_le_sub S pos _ _
    apply le_antisymm
    · obtain ⟨idx, hmem, hinc, hlen⟩ := exists_lisInPos S pos x.val y.val
      classical
      let isInL : Fin n → Bool :=
        fun i => decide (∃ (a : Fin mL), posL[a.val]'(hszL.symm ▸ a.isLt) = i)
      let idxL := idx.filter fun i => isInL i
      let idxR := idx.filter fun i => !(isInL i)
      have hlen_sum : idxL.length + idxR.length = idx.length := by
        have aux : ∀ l : List (Fin n),
            (l.filter fun i => isInL i).length +
              (l.filter fun i => !(isInL i)).length = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons z zs ihz =>
            cases hb : isInL z <;> simp [hb] <;> omega
        exact aux idx
      have hincL : IsIncSubseq S idxL :=
        isIncSubseq_iff.mpr ((isIncSubseq_iff.mp hinc).sublist List.filter_sublist)
      have hincR : IsIncSubseq S idxR :=
        isIncSubseq_iff.mpr ((isIncSubseq_iff.mp hinc).sublist List.filter_sublist)
      have hL_lt_R : ∀ i ∈ idxL, ∀ j ∈ idxR, i < j := by
        intro i hi j hj
        have hi' := List.mem_filter.mp hi
        have hj' := List.mem_filter.mp hj
        have hSi : ∃ (a : Fin mL), posL[a.val]'(hszL.symm ▸ a.isLt) = i := by
          simpa [isInL] using hi'.2
        have hSj : ∃ (b : Fin mR), posR[b.val]'(hszR.symm ▸ b.isLt) = j := by
          obtain ⟨u, hu, _, _, hpeq⟩ := hmem j hj'.1
          rcases hcov ⟨u, by omega⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
          · exfalso
            have h1' : posL[a.val]'(hszL.symm ▸ a.isLt) = j := by
              rw [← hmapL_pos a, ← hpeq]; congr 1; exact congrArg Fin.val ha
            have hnot : ¬ (∃ a : Fin mL, posL[a.val]'(hszL.symm ▸ a.isLt) = j) := by
              simpa [isInL] using hj'.2
            exact hnot ⟨a, h1'⟩
          · refine ⟨b, ?_⟩
            rw [← hmapR_pos b, ← hpeq]; congr 1; exact congrArg Fin.val hb
        obtain ⟨a, rfl⟩ := hSi
        obtain ⟨b, rfl⟩ := hSj
        have hSlt :
            S (posL[a.val]'(hszL.symm ▸ a.isLt)) < S (posR[b.val]'(hszR.symm ▸ b.isLt)) :=
          hval_lt a b
        obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hi'.1
        obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hj'.1
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · have h1' := (List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hinc)) p q hp hq hpq
          rw [hpe, hqe] at h1'; exact h1'.1
        · rw [hpe] at hqe; rw [hqe] at hSlt; exact absurd hSlt (lt_irrefl _)
        · have h1' := (List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hinc)) q p hq hp hqp
          rw [hpe, hqe] at h1'; exact absurd (lt_trans hSlt h1'.2) (lt_irrefl _)
      have hex_z : ∃ (z : Fin (m + 1)), x.val ≤ z.val ∧ z.val ≤ y.val ∧
          (∀ i ∈ idxL, ∃ (a : ℕ) (ha : a < posL.size),
            rankInSorted mapL x.val ≤ a ∧ a < rankInSorted mapL z.val ∧ posL[a]'ha = i) ∧
          (∀ j ∈ idxR, ∃ (b : ℕ) (hb : b < posR.size),
            rankInSorted mapR z.val ≤ b ∧ b < rankInSorted mapR y.val ∧ posR[b]'hb = j) := by
        cases hL_empty : idxL.reverse with
        | nil =>
          have hLnil : idxL = [] := List.reverse_eq_nil_iff.mp hL_empty
          refine ⟨x, le_rfl, hxy, fun i hi => by simp [hLnil] at hi, fun j hj => ?_⟩
          have hj' := List.mem_filter.mp hj
          obtain ⟨u, hu, hxu, huy, hpeq⟩ := hmem j hj'.1
          rcases hcov ⟨u, by omega⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
          · exfalso
            have h1' : posL[a.val]'(hszL.symm ▸ a.isLt) = j := by
              rw [← hmapL_pos a, ← hpeq]; congr 1; exact congrArg Fin.val ha
            have hnot : ¬ (∃ a : Fin mL, posL[a.val]'(hszL.symm ▸ a.isLt) = j) := by
              simpa [isInL] using hj'.2
            exact hnot ⟨a, h1'⟩
          · have hbR : b.val < mapR.size := by omega
            refine ⟨b.val, hszR.symm ▸ b.isLt, ?_, ?_, ?_⟩
            · by_contra hlt'
              have := (lt_rankInSorted_iff hpwMR x.val hbR).mp (not_le.mp hlt')
              have hbu : (mapR[b.val]'hbR).val = u := congrArg Fin.val hb
              omega
            · rw [lt_rankInSorted_iff hpwMR y.val hbR]
              have hbu : (mapR[b.val]'hbR).val = u := congrArg Fin.val hb
              omega
            · rw [← hmapR_pos b, ← hpeq]; congr 1; exact congrArg Fin.val hb
        | cons lastL _ =>
          have hlast_mem : lastL ∈ idxL := List.mem_reverse.mp (by rw [hL_empty]; simp)
          have hlast_in : lastL ∈ idx := (List.mem_filter.mp hlast_mem).1
          obtain ⟨uLast, huLast, hxL, hLy, hlast_eq⟩ := hmem lastL hlast_in
          have hy_lt : y.val < m + 1 := y.isLt
          refine ⟨⟨uLast + 1, by omega⟩, by dsimp; omega, by dsimp; omega, fun i hi => ?_,
            fun j hj => ?_⟩
          · have hi_in : i ∈ idx := (List.mem_filter.mp hi).1
            obtain ⟨u, hu, hxu, huy, hpeq⟩ := hmem i hi_in
            have hi_le_last : i ≤ lastL := by
              by_cases heq : i = lastL
              · exact heq.le
              · have hrev_mem : i ∈ idxL.reverse := List.mem_reverse.mpr hi
                rw [hL_empty] at hrev_mem
                rcases List.mem_cons.mp hrev_mem with rfl | htail
                · exact le_rfl
                · have hrev_pw : idxL.reverse.Pairwise (· > ·) := by
                    rw [List.pairwise_reverse]; exact isSubseqIdx_iff.mp hincL.isSubseqIdx
                  rw [hL_empty] at hrev_pw
                  exact le_of_lt ((List.pairwise_cons.mp hrev_pw).1 i htail)
            have hu_le : u ≤ uLast := by
              by_contra hgt
              have hlt' := (List.pairwise_iff_getElem.mp hpwP) uLast u
                (by simp [huLast]) (by simp [hu]) (by omega)
              simp only [Array.getElem_toList, hlast_eq, hpeq] at hlt'
              exact not_le_of_gt hlt' hi_le_last
            have hSi : ∃ (a : Fin mL), posL[a.val]'(hszL.symm ▸ a.isLt) = i := by
              simpa [isInL] using (List.mem_filter.mp hi).2
            obtain ⟨a, ha_eq⟩ := hSi
            have haL : a.val < mapL.size := by omega
            have hmap_u : (mapL[a.val]'haL).val = u := by
              have hp1 := hmapL_pos a
              rw [ha_eq, ← hpeq] at hp1
              by_contra hne
              rcases lt_trichotomy (mapL[a.val]'haL).val u with h1' | h1' | h1'
              · have hlt2 := (List.pairwise_iff_getElem.mp hpwP) _ u
                  (by simp; omega) (by simp [hu]) h1'
                simp only [Array.getElem_toList, hp1] at hlt2; exact lt_irrefl _ hlt2
              · exact hne h1'
              · have hlt2 := (List.pairwise_iff_getElem.mp hpwP) u _
                  (by simp [hu]) (by simp; omega) h1'
                simp only [Array.getElem_toList, hp1] at hlt2; exact lt_irrefl _ hlt2
            refine ⟨a.val, hszL.symm ▸ a.isLt, ?_, ?_, ha_eq⟩
            · by_contra hlt'
              have := (lt_rankInSorted_iff hpwML x.val haL).mp (not_le.mp hlt')
              omega
            · rw [lt_rankInSorted_iff hpwML (uLast + 1) haL]; omega
          · have hj' := List.mem_filter.mp hj
            obtain ⟨u, hu, hxu, huy, hpeq⟩ := hmem j hj'.1
            have hlt_j : lastL < j := hL_lt_R lastL hlast_mem j hj
            have hu_gt : uLast < u := by
              by_contra hle
              rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt'
              · rw [hlast_eq] at hpeq; rw [hpeq] at hlt_j; exact lt_irrefl _ hlt_j
              · have h1' := (List.pairwise_iff_getElem.mp hpwP) u uLast
                  (by simp [hu]) (by simp [huLast]) hlt'
                simp only [Array.getElem_toList, hlast_eq, hpeq] at h1'
                exact lt_asymm hlt_j h1'
            rcases hcov ⟨u, by omega⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
            · exfalso
              have h1' : posL[a.val]'(hszL.symm ▸ a.isLt) = j := by
                rw [← hmapL_pos a, ← hpeq]; congr 1; exact congrArg Fin.val ha
              have hnot : ¬ (∃ a : Fin mL, posL[a.val]'(hszL.symm ▸ a.isLt) = j) := by
                simpa [isInL] using hj'.2
              exact hnot ⟨a, h1'⟩
            · have hbR : b.val < mapR.size := by omega
              have hmap_u : (mapR[b.val]'hbR).val = u := congrArg Fin.val hb
              refine ⟨b.val, hszR.symm ▸ b.isLt, ?_, ?_, ?_⟩
              · by_contra hlt'
                have := (lt_rankInSorted_iff hpwMR (uLast + 1) hbR).mp (not_le.mp hlt')
                omega
              · rw [lt_rankInSorted_iff hpwMR y.val hbR]; omega
              · rw [← hmapR_pos b, ← hpeq]; congr 1
      obtain ⟨z, hxz, hzy, hmemL, hmemR⟩ := hex_z
      have hlenL := length_le_lisInPos hmemL hincL
      have hlenR := length_le_lisInPos hmemR hincR
      have hmin_le := minPlusDist_le PL PR x y z
      rw [hPL_dist x z, hPR_dist z y] at hmin_le
      simp only [hxz, hzy, ↓reduceIte] at hmin_le
      have hleL :
          lisInPos S posL (rankInSorted mapL x.val) (rankInSorted mapL z.val) ≤ z.val - x.val :=
        le_trans (lisInPos_le_sub S posL _ _) (rankInSorted_sub_le hpwML hxz)
      have hleR :
          lisInPos S posR (rankInSorted mapR z.val) (rankInSorted mapR y.val) ≤ y.val - z.val :=
        le_trans (lisInPos_le_sub S posR _ _) (rankInSorted_sub_le hpwMR hzy)
      omega
    · apply le_minPlusDist; intro z
      by_cases hxz : x.val ≤ z.val
      · by_cases hzy : z.val ≤ y.val
        · rw [hPL_dist x z, hPR_dist z y]
          simp only [hxz, hzy, ↓reduceIte]
          obtain ⟨idxL, hmemL, hincL, hlenL⟩ := exists_lisInPos S posL
            (rankInSorted mapL x.val) (rankInSorted mapL z.val)
          obtain ⟨idxR, hmemR, hincR, hlenR⟩ := exists_lisInPos S posR
            (rankInSorted mapR z.val) (rankInSorted mapR y.val)
          have hmem_cat : ∀ i ∈ idxL ++ idxR,
              ∃ (u : ℕ) (hu : u < pos.size), x.val ≤ u ∧ u < y.val ∧ pos[u]'hu = i := by
            intro i hi
            rcases List.mem_append.mp hi with hiL | hiR
            · obtain ⟨a, ha, hax, haz, hpeq⟩ := hmemL i hiL
              let u := (mapL[a]'(by omega)).val
              have hxu : x.val ≤ u := by
                by_contra hlt'
                have := (lt_rankInSorted_iff hpwML x.val (by omega : a < mapL.size)).mpr
                  (not_le.mp hlt')
                omega
              have huz : u < z.val :=
                (lt_rankInSorted_iff hpwML z.val (by omega : a < mapL.size)).mp haz
              refine ⟨u, by omega, hxu, by omega, ?_⟩
              have := hmapL_pos ⟨a, by omega⟩; rw [hpeq] at this; exact this
            · obtain ⟨b, hb, hbz, hby, hpeq⟩ := hmemR i hiR
              let u := (mapR[b]'(by omega)).val
              have hzu : z.val ≤ u := by
                by_contra hlt'
                have := (lt_rankInSorted_iff hpwMR z.val (by omega : b < mapR.size)).mpr
                  (not_le.mp hlt')
                omega
              have huy : u < y.val :=
                (lt_rankInSorted_iff hpwMR y.val (by omega : b < mapR.size)).mp hby
              refine ⟨u, by omega, by omega, huy, ?_⟩
              have := hmapR_pos ⟨b, by omega⟩; rw [hpeq] at this; exact this
          have hinc_cat : IsIncSubseq S (idxL ++ idxR) := by
            rw [isIncSubseq_iff, List.pairwise_append]
            refine ⟨isIncSubseq_iff.mp hincL, isIncSubseq_iff.mp hincR, fun i hiL j hiR => ?_⟩
            obtain ⟨a, ha, _, haz, ha_eq⟩ := hmemL i hiL
            obtain ⟨b, hb, hbz, _, hb_eq⟩ := hmemR j hiR
            have huL : (mapL[a]'(by omega)).val < z.val :=
              (lt_rankInSorted_iff hpwML z.val (by omega : a < mapL.size)).mp haz
            have huR : z.val ≤ (mapR[b]'(by omega)).val := by
              by_contra hlt'
              have := (lt_rankInSorted_iff hpwMR z.val (by omega : b < mapR.size)).mpr
                (not_le.mp hlt')
              omega
            have hij : i < j := by
              have hlt' := (List.pairwise_iff_getElem.mp hpwP) (mapL[a]'(by omega)).val
                (mapR[b]'(by omega)).val (by simp [hszP]) (by simp [hszP]) (by omega)
              simp only [Array.getElem_toList] at hlt'
              rw [hmapL_pos ⟨a, by omega⟩, hmapR_pos ⟨b, by omega⟩, ha_eq, hb_eq] at hlt'
              exact hlt'
            have hSij : S i < S j := by
              rw [← ha_eq, ← hb_eq]; exact hval_lt ⟨a, by omega⟩ ⟨b, by omega⟩
            exact ⟨hij, hSij⟩
          have hcat_le := length_le_lisInPos hmem_cat hinc_cat
          rw [List.length_append, hlenL, hlenR] at hcat_le
          omega
        · have hPL_mono : PL.dist x y ≤ PL.dist x z := by
            have hcd := distributionMatrix_crossDiff PL.mat
              (x := x) (x' := ⟨m, Nat.lt_succ_self m⟩) (Fin.le_def.mpr (by dsimp; omega))
              (y := y) (y' := z) (Fin.le_def.mpr (by omega))
            simp only [← SubPerm.dist_eq, distributionMatrix_last_row] at hcd
            omega
          have hxy_le : (y.val - x.val) - lisInPos S pos x.val y.val ≤ PL.dist x y := by
            rw [hPL_dist x y]; simp only [hxy, ↓reduceIte]
            obtain ⟨idxL, hmemL, hincL, hlenL⟩ := exists_lisInPos S posL
              (rankInSorted mapL x.val) (rankInSorted mapL y.val)
            have hmem' : ∀ i ∈ idxL,
                ∃ (u : ℕ) (hu : u < pos.size), x.val ≤ u ∧ u < y.val ∧ pos[u]'hu = i := by
              intro i hi
              obtain ⟨a, ha, hax, hay, hpeq⟩ := hmemL i hi
              let u := (mapL[a]'(by omega)).val
              have hxu : x.val ≤ u := by
                by_contra hlt'
                have := (lt_rankInSorted_iff hpwML x.val (by omega : a < mapL.size)).mpr
                  (not_le.mp hlt')
                omega
              have huy : u < y.val :=
                (lt_rankInSorted_iff hpwML y.val (by omega : a < mapL.size)).mp hay
              refine ⟨u, by omega, hxu, huy, ?_⟩
              have := hmapL_pos ⟨a, by omega⟩; rw [hpeq] at this; exact this
            have := length_le_lisInPos hmem' hincL
            omega
          omega
      · have hPR_anti : PR.dist x y ≤ PR.dist z y := by
          have hcd := distributionMatrix_crossDiff PR.mat
            (x := z) (x' := x) (Fin.le_def.mpr (by omega))
            (y := ⟨0, Nat.zero_lt_succ m⟩) (y' := y) (Fin.le_def.mpr (Nat.zero_le _))
          simp only [← SubPerm.dist_eq, distributionMatrix_zero_col] at hcd
          omega
        have hxy_le : (y.val - x.val) - lisInPos S pos x.val y.val ≤ PR.dist x y := by
          rw [hPR_dist x y]; simp only [hxy, ↓reduceIte]
          obtain ⟨idxR, hmemR, hincR, hlenR⟩ := exists_lisInPos S posR
            (rankInSorted mapR x.val) (rankInSorted mapR y.val)
          have hmem' : ∀ i ∈ idxR,
              ∃ (u : ℕ) (hu : u < pos.size), x.val ≤ u ∧ u < y.val ∧ pos[u]'hu = i := by
            intro i hi
            obtain ⟨b, hb, hbx, hby, hpeq⟩ := hmemR i hi
            let u := (mapR[b]'(by omega)).val
            have hxu : x.val ≤ u := by
              by_contra hlt'
              have := (lt_rankInSorted_iff hpwMR x.val (by omega : b < mapR.size)).mpr
                (not_le.mp hlt')
              omega
            have huy : u < y.val :=
              (lt_rankInSorted_iff hpwMR y.val (by omega : b < mapR.size)).mp hby
            refine ⟨u, by omega, hxu, huy, ?_⟩
            have := hmapR_pos ⟨b, by omega⟩; rw [hpeq] at this; exact this
          have := length_le_lisInPos hmem' hincR
          omega
        omega
  · simp only [hxy, ↓reduceIte]
    apply Nat.eq_zero_of_le_zero
    have h1 := minPlusDist_le PL PR x y x
    rw [hPL_dist x x, hPR_dist x y] at h1
    simp only [le_rfl, hxy, ↓reduceIte, Nat.sub_self, Nat.zero_sub, Nat.add_zero] at h1
    exact h1

/-- Full correctness and $O(m \log^2 m)$ time specification of `combingDC`. -/
private theorem combingDC_spec {S : Fin n → α} {sortedIdx : Array (Fin n)}
    (hszS : sortedIdx.size = n)
    (hstrict : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      S (sortedIdx[a]'(hszS.symm ▸ ha)) < S (sortedIdx[b]'(hszS.symm ▸ hb))) :
    ∀ (m vLo vHi : ℕ), vHi - vLo = m → vLo ≤ vHi → vHi ≤ n →
      let out := combingDC sortedIdx vLo vHi
      let res := out.ret
      res.pos.size = m ∧
        res.pos.toList.Pairwise (· < ·) ∧
        (∀ i : Fin n, i ∈ res.pos.toList ↔
          ∃ (k : ℕ) (hk : k < n), vLo ≤ k ∧ k < vHi ∧ sortedIdx[k]'(hszS.symm ▸ hk) = i) ∧
        res.P.Valid ∧
        (∀ (x y : Fin (vHi - vLo + 1)),
          res.P.dist x y =
            if x.val ≤ y.val then (y.val - x.val) - lisInPos S res.pos x.val y.val else 0) ∧
        out.time ≤ 58 * m * ((Nat.clog 2 m + 1) ^ 2) + 10 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro vLo vHi hrem hle hhi
    by_cases h0 : vHi - vLo = 0
    · have hm0 : m = 0 := by omega
      have hE := SubPerm.empty_spec (vHi - vLo) (vHi - vLo)
      have hret : (combingDC sortedIdx vLo vHi).ret =
          ⟨#[], (SubPerm.empty (vHi - vLo) (vHi - vLo)).ret⟩ := by
        rw [combingDC.eq_def]; simp [h0]
      have htime : (combingDC sortedIdx vLo vHi).time =
          1 + (SubPerm.empty (vHi - vLo) (vHi - vLo)).time := by
        rw [combingDC.eq_def]; simp [h0]
      dsimp only; rw [hret, htime]
      refine ⟨by simp [hm0], by simp, fun i => by simp; omega, hE.1, fun x y => ?_,
        by rw [hE.2.2]; omega⟩
      rw [hE.2.1]; split_ifs <;> omega
    · by_cases h1 : vHi - vLo = 1
      · have hm1 : m = 1 := by omega
        have hv : vLo < sortedIdx.size := by omega
        let i0 := sortedIdx[vLo]'hv
        have hE := SubPerm.empty_spec (vHi - vLo) (vHi - vLo)
        have hret : (combingDC sortedIdx vLo vHi).ret =
            ⟨#[i0], (SubPerm.empty (vHi - vLo) (vHi - vLo)).ret⟩ := by
          rw [combingDC.eq_def]; simp [h1, hv, i0]
        have htime : (combingDC sortedIdx vLo vHi).time =
            2 + (SubPerm.empty (vHi - vLo) (vHi - vLo)).time := by
          rw [combingDC.eq_def]; simp [h1, hv]
        dsimp only; rw [hret, htime]
        refine ⟨by simp [hm1], by simp, fun i => ?_, hE.1, fun x y => ?_,
          by rw [hE.2.2, hm1]; omega⟩
        · change i ∈ [i0] ↔ _
          simp only [List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨vLo, by omega, le_rfl, by omega, rfl⟩
          · rintro ⟨k, hk, h1', h2', rfl⟩
            have hkeq : k = vLo := by omega
            subst hkeq; rfl
        · rw [hE.2.1]
          have hx_lt := x.isLt
          have hy_lt := y.isLt
          split_ifs with hxy
          · by_cases hlt : x.val < y.val
            · have hx0 : x.val = 0 := by omega
              have hy1 : y.val = 1 := by omega
              have hlis1 : lisInPos S #[i0] x.val y.val = 1 := by
                apply le_antisymm
                · have := lisInPos_le_sub S #[i0] x.val y.val; omega
                · have := length_le_lisInPos (S := S) (pos := #[i0]) (a := x.val) (b := y.val)
                    (idx := [i0]) (fun i hi => by
                      simp only [List.mem_singleton] at hi; subst hi
                      exact ⟨0, by simp, by omega, by omega, rfl⟩) (by simp [isIncSubseq_iff])
                  simpa using this
              dsimp only; rw [hlis1, hx0, hy1]
            · have heq : x.val = y.val := by omega
              simp [heq]
          · rfl
      · have hge2 : 2 ≤ m := by omega
        let vMid := vLo + (vHi - vLo) / 2
        let mL := vMid - vLo
        let mR := vHi - vMid
        have hmL_lt : mL < m := by omega
        have hmR_lt : mR < m := by omega
        have hsum : mL + mR = m := by omega
        have hL := ih mL hmL_lt vLo vMid rfl (by omega) (by omega)
        set outL := combingDC sortedIdx vLo vMid
        have hR := ih mR hmR_lt vMid vHi rfl (by omega) hhi
        set outR := combingDC sortedIdx vMid vHi
        have hsz : outL.ret.pos.size = mL ∧ outR.ret.pos.size = mR := ⟨hL.1, hR.1⟩
        have hval_lt : ∀ (a : Fin mL) (b : Fin mR),
            S (outL.ret.pos[a.val]'(hsz.1.symm ▸ a.isLt)) <
              S (outR.ret.pos[b.val]'(hsz.2.symm ▸ b.isLt)) := by
          intro a b
          have hmemL : outL.ret.pos[a.val]'(hsz.1.symm ▸ a.isLt) ∈ outL.ret.pos.toList := by
            rw [← Array.getElem_toList]; exact List.getElem_mem _
          have hmemR : outR.ret.pos[b.val]'(hsz.2.symm ▸ b.isLt) ∈ outR.ret.pos.toList := by
            rw [← Array.getElem_toList]; exact List.getElem_mem _
          obtain ⟨k1, hk1, hk1a, hk1b, hke1⟩ := (hL.2.2.1 _).mp hmemL
          obtain ⟨k2, hk2, hk2a, hk2b, hke2⟩ := (hR.2.2.1 _).mp hmemR
          rw [← hke1, ← hke2]
          exact hstrict k1 k2 hk1 hk2 (by omega)
        have hdisj : ∀ (a : Fin mL) (b : Fin mR),
            outL.ret.pos[a.val]'(hsz.1.symm ▸ a.isLt) ≠
              outR.ret.pos[b.val]'(hsz.2.symm ▸ b.isLt) :=
          fun a b heq => lt_irrefl _ (heq ▸ hval_lt a b)
        have hmg := mergePosLoop_spec hsz.1 hsz.2 hL.2.1 hR.2.1 hdisj (mL + mR) 0 0
          (by omega) (Nat.zero_le _) (Nat.zero_le _) #[] #[] #[] #[] rfl rfl rfl rfl (by simp)
          (fun _ h => by simp at h) (fun _ h => by simp at h)
          (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
        set mgOut := mergePosLoop outL.ret.pos outR.ret.pos hsz.1 hsz.2 0 0 #[] #[] #[] #[]
        set mg := mgOut.ret
        obtain ⟨hmg_szP, hmg_szL, hmg_szR, hmg_szT, hmg_pwP, hmg_L, hmg_R, hmg_tag, hmg_t⟩ := hmg
        let isL : Fin (mL + mR) → Option (Fin mL) := fun u =>
          match mg.tag[u.val]? with | some (.inl a) => some a | _ => none
        let isR : Fin (mL + mR) → Option (Fin mR) := fun u =>
          match mg.tag[u.val]? with | some (.inr b) => some b | _ => none
        have hpwML : mg.mapL.toList.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a₁ a₂ ha₁ ha₂ hlt
          simp only [Array.length_toList] at ha₁ ha₂
          have ha₁' : a₁ < mL := by rw [← hmg_szL]; exact ha₁
          have ha₂' : a₂ < mL := by rw [← hmg_szL]; exact ha₂
          simp only [Array.getElem_toList]
          by_contra hnot
          have hle' := not_lt.mp hnot
          have hpos_lt := (List.pairwise_iff_getElem.mp hL.2.1) a₁ a₂
            (by simp only [Array.length_toList, hsz.1]; exact ha₁')
            (by simp only [Array.length_toList, hsz.1]; exact ha₂') hlt
          simp only [Array.getElem_toList] at hpos_lt
          have heq1 := (hmg_L ⟨a₁, ha₁'⟩).1
          have heq2 := (hmg_L ⟨a₂, ha₂'⟩).1
          rcases eq_or_lt_of_le hle' with heq | hgt'
          · have hpeq :
                mg.pos[(mg.mapL[a₁]'ha₁).val]'(by rw [hmg_szP]; exact (mg.mapL[a₁]'ha₁).isLt) =
                mg.pos[(mg.mapL[a₂]'ha₂).val]'(by rw [hmg_szP]; exact (mg.mapL[a₂]'ha₂).isLt) := by
              congr 1; exact congrArg Fin.val heq.symm
            rw [heq1, heq2] at hpeq; exact lt_irrefl _ (hpeq ▸ hpos_lt)
          · have h2' := (List.pairwise_iff_getElem.mp hmg_pwP)
              (mg.mapL[a₂]'ha₂).val (mg.mapL[a₁]'ha₁).val
              (by simp [hmg_szP]) (by simp [hmg_szP]) hgt'
            simp only [Array.getElem_toList] at h2'
            rw [heq1, heq2] at h2'; exact lt_asymm hpos_lt h2'
        have hpwMR : mg.mapR.toList.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro b₁ b₂ hb₁ hb₂ hlt
          simp only [Array.length_toList] at hb₁ hb₂
          have hb₁' : b₁ < mR := by rw [← hmg_szR]; exact hb₁
          have hb₂' : b₂ < mR := by rw [← hmg_szR]; exact hb₂
          simp only [Array.getElem_toList]
          by_contra hnot
          have hle' := not_lt.mp hnot
          have hpos_lt := (List.pairwise_iff_getElem.mp hR.2.1) b₁ b₂
            (by simp only [Array.length_toList, hsz.2]; exact hb₁')
            (by simp only [Array.length_toList, hsz.2]; exact hb₂') hlt
          simp only [Array.getElem_toList] at hpos_lt
          have heq1 := (hmg_R ⟨b₁, hb₁'⟩).1
          have heq2 := (hmg_R ⟨b₂, hb₂'⟩).1
          rcases eq_or_lt_of_le hle' with heq | hgt'
          · have hpeq :
                mg.pos[(mg.mapR[b₁]'hb₁).val]'(by rw [hmg_szP]; exact (mg.mapR[b₁]'hb₁).isLt) =
                mg.pos[(mg.mapR[b₂]'hb₂).val]'(by rw [hmg_szP]; exact (mg.mapR[b₂]'hb₂).isLt) := by
              congr 1; exact congrArg Fin.val heq.symm
            rw [heq1, heq2] at hpeq; exact lt_irrefl _ (hpeq ▸ hpos_lt)
          · have h2' := (List.pairwise_iff_getElem.mp hmg_pwP)
              (mg.mapR[b₂]'hb₂).val (mg.mapR[b₁]'hb₁).val
              (by simp [hmg_szP]) (by simp [hmg_szP]) hgt'
            simp only [Array.getElem_toList] at h2'
            rw [heq1, heq2] at h2'; exact lt_asymm hpos_lt h2'
        have hbiL1 : ∀ a : Fin mL, isL (mg.mapL[a.val]'(hmg_szL.symm ▸ a.isLt)) = some a := by
          intro a; dsimp only [isL]
          have hlt' : (mg.mapL[a.val]'(hmg_szL.symm ▸ a.isLt)).val < mg.tag.size := by
            rw [hmg_szT]; exact (mg.mapL[a.val]'(hmg_szL.symm ▸ a.isLt)).isLt
          rw [Array.getElem?_eq_getElem hlt', (hmg_L a).2]
        have hbiL2 : ∀ (u : Fin (mL + mR)) (a : Fin mL), isL u = some a →
            mg.mapL[a.val]'(hmg_szL.symm ▸ a.isLt) = u := by
          intro u a h; dsimp only [isL] at h
          rw [Array.getElem?_eq_getElem (hmg_szT.symm ▸ u.isLt)] at h
          have ht := hmg_tag u
          cases htu : mg.tag[u.val]'(hmg_szT.symm ▸ u.isLt) with
          | inl a' => rw [htu] at h ht; cases h; exact ht
          | inr b' => rw [htu] at h; cases h
        have hbiR1 : ∀ b : Fin mR, isR (mg.mapR[b.val]'(hmg_szR.symm ▸ b.isLt)) = some b := by
          intro b; dsimp only [isR]
          have hlt' : (mg.mapR[b.val]'(hmg_szR.symm ▸ b.isLt)).val < mg.tag.size := by
            rw [hmg_szT]; exact (mg.mapR[b.val]'(hmg_szR.symm ▸ b.isLt)).isLt
          rw [Array.getElem?_eq_getElem hlt', (hmg_R b).2]
        have hbiR2 : ∀ (u : Fin (mL + mR)) (b : Fin mR), isR u = some b →
            mg.mapR[b.val]'(hmg_szR.symm ▸ b.isLt) = u := by
          intro u b h; dsimp only [isR] at h
          rw [Array.getElem?_eq_getElem (hmg_szT.symm ▸ u.isLt)] at h
          have ht := hmg_tag u
          cases htu : mg.tag[u.val]'(hmg_szT.symm ▸ u.isLt) with
          | inl a' => rw [htu] at h; cases h
          | inr b' => rw [htu] at h ht; cases h; exact ht
        have hLL := liftDiagSubPerm_spec hL.2.2.2.1 hmg_szL hpwML isL hbiL1 hbiL2
        set PL_hatOut := liftDiagSubPerm outL.ret.P mg.mapL isL
        have hLR := liftDiagSubPerm_spec hR.2.2.2.1 hmg_szR hpwMR isR hbiR1 hbiR2
        set PR_hatOut := liftDiagSubPerm outR.ret.P mg.mapR isR
        have hMul := unitMongeMul_spec (mL + mR) (mL + mR) (mL + mR) PL_hatOut.ret PR_hatOut.ret
          hLL.1 hLR.1
        set COut := unitMongeMul PL_hatOut.ret PR_hatOut.ret
        have hmEq : mL + mR = vHi - vLo := by omega
        have hPL_dist : ∀ (x y : Fin (mL + mR + 1)),
            PL_hatOut.ret.dist x y = if x.val ≤ y.val then
              (y.val - x.val) -
                lisInPos S outL.ret.pos (rankInSorted mg.mapL x.val) (rankInSorted mg.mapL y.val)
            else 0 := by
          intro x y
          rw [hLL.2.1 x y, hL.2.2.2.2.1]
          dsimp only [mg, mgOut]
          by_cases hxy : x.val ≤ y.val
          · have hrk_le : rankInSorted mg.mapL x.val ≤ rankInSorted mg.mapL y.val :=
              rankInSorted_mono hpwML hxy
            have hlis_le := lisInPos_le_sub S outL.ret.pos
              (rankInSorted mg.mapL x.val) (rankInSorted mg.mapL y.val)
            have hgap := rankInSorted_sub_le hpwML hxy
            dsimp only [mg, mgOut] at hrk_le hlis_le hgap
            simp only [hxy, hrk_le, ↓reduceIte]; omega
          · have hnot_rk := rankInSorted_mono hpwML (by omega : y.val ≤ x.val)
            dsimp only [mg, mgOut] at hnot_rk
            simp only [hxy, ↓reduceIte, Nat.add_zero]
            split_ifs with hrk_le
            · have heq : rankInSorted mg.mapL x.val = rankInSorted mg.mapL y.val := by
                dsimp only [mg, mgOut]; omega
              dsimp only [mg, mgOut] at heq
              rw [heq, Nat.sub_self, Nat.zero_sub]
            · rfl
        have hPR_dist : ∀ (x y : Fin (mL + mR + 1)),
            PR_hatOut.ret.dist x y = if x.val ≤ y.val then
              (y.val - x.val) -
                lisInPos S outR.ret.pos (rankInSorted mg.mapR x.val) (rankInSorted mg.mapR y.val)
            else 0 := by
          intro x y
          rw [hLR.2.1 x y, hR.2.2.2.2.1]
          dsimp only [mg, mgOut]
          by_cases hxy : x.val ≤ y.val
          · have hrk_le : rankInSorted mg.mapR x.val ≤ rankInSorted mg.mapR y.val :=
              rankInSorted_mono hpwMR hxy
            have hlis_le := lisInPos_le_sub S outR.ret.pos
              (rankInSorted mg.mapR x.val) (rankInSorted mg.mapR y.val)
            have hgap := rankInSorted_sub_le hpwMR hxy
            dsimp only [mg, mgOut] at hrk_le hlis_le hgap
            simp only [hxy, hrk_le, ↓reduceIte]; omega
          · have hnot_rk := rankInSorted_mono hpwMR (by omega : y.val ≤ x.val)
            dsimp only [mg, mgOut] at hnot_rk
            simp only [hxy, ↓reduceIte, Nat.add_zero]
            split_ifs with hrk_le
            · have heq : rankInSorted mg.mapR x.val = rankInSorted mg.mapR y.val := by
                dsimp only [mg, mgOut]; omega
              dsimp only [mg, mgOut] at heq
              rw [heq, Nat.sub_self, Nat.zero_sub]
            · rfl
        have hcov : ∀ (u : Fin (mL + mR)),
            (∃ (a : Fin mL), mg.mapL[a.val]'(hmg_szL.symm ▸ a.isLt) = u) ∨
            (∃ (b : Fin mR), mg.mapR[b.val]'(hmg_szR.symm ▸ b.isLt) = u) := by
          intro u
          have ht := hmg_tag u
          cases htu : mg.tag[u.val]'(hmg_szT.symm ▸ u.isLt) with
          | inl a => rw [htu] at ht; exact Or.inl ⟨a, ht⟩
          | inr b => rw [htu] at ht; exact Or.inr ⟨b, ht⟩
        have hC_dist : ∀ x y : Fin (mL + mR + 1),
            COut.ret.dist x y =
              if x.val ≤ y.val then (y.val - x.val) - lisInPos S mg.pos x.val y.val else 0 := by
          intro x y
          rw [hMul.2.1 x y]
          exact combing_merge_lis_eq hmg_szP hsz.1 hsz.2 hmg_szL hmg_szR hmg_pwP
            hpwML hpwMR (fun a => (hmg_L a).1) (fun b => (hmg_R b).1) hcov hval_lt
            hPL_dist hPR_dist x y
        have hret : (combingDC sortedIdx vLo vHi).ret = ⟨mg.pos, hmEq ▸ COut.ret⟩ := by
          rw [combingDC.eq_def]
          simp only [h0, h1, ↓reduceDIte, TimeM.ret_bind]
          have hsz' : (combingDC sortedIdx vLo (vLo + (vHi - vLo) / 2)).ret.pos.size =
              vLo + (vHi - vLo) / 2 - vLo ∧
              (combingDC sortedIdx (vLo + (vHi - vLo) / 2) vHi).ret.pos.size =
              vHi - (vLo + (vHi - vLo) / 2) := hsz
          simp only [hsz']
          rfl
        have htime : (combingDC sortedIdx vLo vHi).time =
            outL.time + (outR.time + (mgOut.time +
              (PL_hatOut.time + (PR_hatOut.time + COut.time)))) := by
          rw [combingDC.eq_def]
          simp only [h0, h1, ↓reduceDIte, TimeM.time_bind]
          have hsz' : (combingDC sortedIdx vLo (vLo + (vHi - vLo) / 2)).ret.pos.size =
              vLo + (vHi - vLo) / 2 - vLo ∧
              (combingDC sortedIdx (vLo + (vHi - vLo) / 2) vHi).ret.pos.size =
              vHi - (vLo + (vHi - vLo) / 2) := hsz
          simp only [hsz']
          rfl
        dsimp only; rw [hret, htime]
        refine ⟨by rw [hmg_szP, hsum], hmg_pwP, fun i => ?_, ?_, ?_, ?_⟩
        · constructor
          · intro hi
            rw [List.mem_iff_getElem] at hi
            obtain ⟨u, hu, rfl⟩ := hi
            have hu' : u < mL + mR := by rw [← hmg_szP]; simpa using hu
            simp only [Array.getElem_toList]
            rcases hcov ⟨u, hu'⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
            · have heq :
                  mg.pos[u]'(hmg_szP.symm ▸ hu') = outL.ret.pos[a.val]'(hsz.1.symm ▸ a.isLt) := by
                rw [← (hmg_L a).1]; congr 1; exact (congrArg Fin.val ha).symm
              rw [heq]
              have hmemL : outL.ret.pos[a.val]'(hsz.1.symm ▸ a.isLt) ∈ outL.ret.pos.toList := by
                rw [← Array.getElem_toList]; exact List.getElem_mem _
              obtain ⟨k, hk, hk1, hk2, hke⟩ := (hL.2.2.1 _).mp hmemL
              exact ⟨k, hk, hk1, by omega, hke⟩
            · have heq :
                  mg.pos[u]'(hmg_szP.symm ▸ hu') = outR.ret.pos[b.val]'(hsz.2.symm ▸ b.isLt) := by
                rw [← (hmg_R b).1]; congr 1; exact (congrArg Fin.val hb).symm
              rw [heq]
              have hmemR : outR.ret.pos[b.val]'(hsz.2.symm ▸ b.isLt) ∈ outR.ret.pos.toList := by
                rw [← Array.getElem_toList]; exact List.getElem_mem _
              obtain ⟨k, hk, hk1, hk2, hke⟩ := (hR.2.2.1 _).mp hmemR
              exact ⟨k, hk, by omega, hk2, hke⟩
          · rintro ⟨k, hk, hk1, hk2, rfl⟩
            by_cases hkm : k < vMid
            · have hmemL := (hL.2.2.1 _).mpr ⟨k, hk, hk1, hkm, rfl⟩
              rw [List.mem_iff_getElem] at hmemL
              obtain ⟨a, ha, ha_eq⟩ := hmemL
              simp only [Array.length_toList, hsz.1] at ha
              simp only [Array.getElem_toList] at ha_eq
              rw [← ha_eq, ← (hmg_L ⟨a, ha⟩).1, ← Array.getElem_toList]
              exact List.getElem_mem _
            · have hmemR := (hR.2.2.1 _).mpr ⟨k, hk, by omega, hk2, rfl⟩
              rw [List.mem_iff_getElem] at hmemR
              obtain ⟨b, hb, hb_eq⟩ := hmemR
              simp only [Array.length_toList, hsz.2] at hb
              simp only [Array.getElem_toList] at hb_eq
              rw [← hb_eq, ← (hmg_R ⟨b, hb⟩).1, ← Array.getElem_toList]
              exact List.getElem_mem _
        · exact subPerm_valid_cast hmEq hMul.1
        · intro x y; rw [subPerm_dist_cast hmEq]; exact hC_dist _ _
        · have hclog1 : Nat.clog 2 mL + 1 ≤ Nat.clog 2 m := by
            have hceil : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 :=
              Nat.clog_of_one_lt (by omega) (by omega)
            have hmono := Nat.clog_mono_right 2 (show mL ≤ (m + 1) / 2 by omega)
            omega
          have hclog2 : Nat.clog 2 mR + 1 ≤ Nat.clog 2 m := by
            have hceil : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 :=
              Nat.clog_of_one_lt (by omega) (by omega)
            have heq : mR = (m + 1) / 2 := by omega
            rw [heq]; omega
          have hclog_pos : 1 ≤ Nat.clog 2 m := by
            have := Nat.clog_of_one_lt (b := 2) (n := m) (by omega) (by omega); omega
          have htL : outL.time ≤ 58 * mL * (Nat.clog 2 m) ^ 2 + 10 := by
            have h1' := hL.2.2.2.2.2
            have hsq : (Nat.clog 2 mL + 1) ^ 2 ≤ (Nat.clog 2 m) ^ 2 :=
              Nat.pow_le_pow_left hclog1 2
            have hmul := Nat.mul_le_mul_left (58 * mL) hsq
            omega
          have htR : outR.time ≤ 58 * mR * (Nat.clog 2 m) ^ 2 + 10 := by
            have h1' := hR.2.2.2.2.2
            have hsq : (Nat.clog 2 mR + 1) ^ 2 ≤ (Nat.clog 2 m) ^ 2 :=
              Nat.pow_le_pow_left hclog2 2
            have hmul := Nat.mul_le_mul_left (58 * mR) hsq
            omega
          have htMg : mgOut.time = m := by rw [hmg_t, hsum]
          have htLL : PL_hatOut.time = 3 * m := by rw [hLL.2.2, hsum]
          have htLR : PR_hatOut.time = 3 * m := by rw [hLR.2.2, hsum]
          have htMul : COut.time ≤ 16 * (m + m + m) * (Nat.clog 2 m + 1) := by
            have := hMul.2.2; simpa only [hsum] using this
          exact combingDC_time_step hge2 hclog_pos hsum htL htR htMg htLL htLR htMul

/-- Build the `n × n` Tiskin sub-permutation `P : SubPerm n n` for an injective `S : Fin n → α`
in $O(n \log^2 n)$ ticks (`≤ 61 * n * (Nat.clog 2 n + 1)^2 + 12`). -/
def buildTiskinSubPerm (S : Fin n → α) : TimeM ℕ (SubPerm n n) := do
  let sortedList ← mergeSortBy (fun i j : Fin n => decide (S i ≤ S j)) (List.finRange n)
  TimeM.tick n
  let sortedArr := sortedList.toArray
  let out ← combingDC sortedArr 0 n
  have hsub : n - 0 = n := Nat.sub_zero n
  return hsub ▸ out.P

/-- Exact specification of `buildTiskinSubPerm`: returns a valid `P : SubPerm n n` whose
distribution matrix satisfies `lisMatrix S i j = j - i - P.dist i j` in $O(n \log^2 n)$ time. -/
theorem buildTiskinSubPerm_spec {S : Fin n → α} (hS : Function.Injective S) :
    let out := buildTiskinSubPerm S
    out.ret.Valid ∧
      (∀ (i j : Fin (n + 1)),
        lisMatrix S i j = (j.val : ℤ) - (i.val : ℤ) - (out.ret.dist i j : ℤ)) ∧
      out.time ≤ 61 * n * ((Nat.clog 2 n + 1) ^ 2) + 12 := by
  let leFn : Fin n → Fin n → Bool := fun i j => decide (S i ≤ S j)
  have hms := mergeSortBy_spec leFn
    (fun a b => by
      rcases le_total (S a) (S b) with h | h
      · exact Or.inl (by simp [leFn, h])
      · exact Or.inr (by simp [leFn, h]))
    (fun a b c h1 h2 => by
      simp only [leFn, decide_eq_true_eq] at h1 h2 ⊢
      exact le_trans h1 h2)
    (List.finRange n)
  set sortOut := mergeSortBy leFn (List.finRange n)
  let sortedArr := sortOut.ret.toArray
  have hlenS : sortOut.ret.length = n := by simpa using hms.1.length_eq
  have hszS : sortedArr.size = n := by simp [sortedArr, hlenS]
  have hnodup : sortOut.ret.Nodup := hms.1.nodup_iff.mpr (List.nodup_finRange n)
  have hstrict : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      S (sortedArr[a]'(hszS.symm ▸ ha)) < S (sortedArr[b]'(hszS.symm ▸ hb)) := by
    intro a b ha hb hlt
    have hle' := (List.pairwise_iff_getElem.mp hms.2.1) a b (by omega) (by omega) hlt
    simp only [leFn, decide_eq_true_eq] at hle'
    have hne : sortedArr[a]'(hszS.symm ▸ ha) ≠ sortedArr[b]'(hszS.symm ▸ hb) := by
      intro heq
      have h1' := (List.pairwise_iff_getElem.mp hnodup) a b (by omega) (by omega) hlt
      exact h1' heq
    exact lt_of_le_of_ne hle' (fun h => hne (hS h))
  have hcb := combingDC_spec hszS hstrict n 0 n (by omega) (Nat.zero_le n) le_rfl
  set cbOut := combingDC sortedArr 0 n
  have hret : (buildTiskinSubPerm S).ret = (Nat.sub_zero n ▸ cbOut.ret.P) := by
    simp [buildTiskinSubPerm, leFn, sortOut, sortedArr, cbOut]
  have htime : (buildTiskinSubPerm S).time = sortOut.time + (n + cbOut.time) := by
    simp [buildTiskinSubPerm, leFn, sortOut, sortedArr, cbOut]
  dsimp only; rw [hret, htime]
  refine ⟨by simpa using hcb.2.2.2.1, fun i j => ?_, ?_⟩
  · have hdist := hcb.2.2.2.2.1 (⟨i.val, by omega⟩ : Fin (n - 0 + 1))
      (⟨j.val, by omega⟩ : Fin (n - 0 + 1))
    have hcast : (Nat.sub_zero n ▸ cbOut.ret.P).dist i j =
        cbOut.ret.P.dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      cases Nat.sub_zero n; rfl
    rw [hcast, hdist]
    dsimp only [lisMatrix]
    by_cases hij : i.val < j.val
    · have hle : i.val ≤ j.val := le_of_lt hij
      have hlis_eq : lisInPos S cbOut.ret.pos i.val j.val = lisRange S i.val j.val :=
        lisInPos_eq_lisRange hcb.1 hcb.2.1 i.val j.val
      have hlis_le := lisRange_le_sub S i.val j.val
      simp only [hij, hle, ↓reduceIte, hlis_eq]
      omega
    · by_cases heq : i.val = j.val
      · simp [heq]
      · have hnot_le : ¬ i.val ≤ j.val := by omega
        simp [hij, hnot_le]
  · have ht1 : sortOut.time ≤ n + (n + 1) * Nat.clog 2 n := by
      simpa using hms.2.2
    have ht2 : cbOut.time ≤ 58 * n * (Nat.clog 2 n + 1) ^ 2 + 10 := hcb.2.2.2.2.2
    have h1' : n + (n + 1) * Nat.clog 2 n + n ≤ 3 * n * (Nat.clog 2 n + 1) ^ 2 + 2 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := by omega
        have hexp : 3 * n * (Nat.clog 2 n + 1) ^ 2 =
            3 * n * (Nat.clog 2 n) ^ 2 + 6 * (n * Nat.clog 2 n) + 3 * n := by ring
        have hmul_c : (n + 1) * Nat.clog 2 n = n * Nat.clog 2 n + Nat.clog 2 n := by ring
        have hc_le : Nat.clog 2 n ≤ n * Nat.clog 2 n := Nat.le_mul_of_pos_left _ hn1
        omega
    have h2' : 61 * n * (Nat.clog 2 n + 1) ^ 2 =
        58 * n * (Nat.clog 2 n + 1) ^ 2 + 3 * n * (Nat.clog 2 n + 1) ^ 2 := by ring
    omega

end SeaweedCombing

section Lemma5AndTiskinTheorem

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **Lemma 5** (`\label{lem:amon}`, `main.tex:560-563`):
for any injective sequence `S : Fin n → α`, the `(n + 1) × (n + 1)` LIS-in-range matrix
`lisMatrix S` is anti-Monge. -/
theorem lisMatrix_isAntiMonge {S : Fin n → α} (hS : Function.Injective S) :
    IsAntiMonge (lisMatrix S) := by
  have hsp := buildTiskinSubPerm_spec hS
  set P := (buildTiskinSubPerm S).ret
  have hneg : IsAntiMonge (fun i j => -(P.dist i j : ℤ)) := by
    have h1 := isAntiMonge_iff.mp (neg_distributionMatrix_isAntiMonge P.mat)
    rw [isAntiMonge_iff]
    intro i₁ i₂ hi j₁ j₂ hj
    simpa only [SubPerm.dist_eq] using h1 i₁ i₂ hi j₁ j₂ hj
  have hshift := isAntiMonge_iff.mp (obs_monge_row_col_shift hneg
    (fun i => -(i.val : ℤ)) (fun j => (j.val : ℤ)))
  rw [isAntiMonge_iff]
  intro i₁ i₂ hi j₁ j₂ hj
  have h1 := hshift i₁ i₂ hi j₁ j₂ hj
  have heq : ∀ i j, -(P.dist i j : ℤ) + -(i.val : ℤ) + (j.val : ℤ) = lisMatrix S i j := by
    intro i j; dsimp only [P]; rw [hsp.2.1 i j]; omega
  rw [heq, heq, heq, heq] at h1
  exact h1

/-- Dual of **Lemma 5** (`main.tex:623-624`): the `(n + 1) × (n + 1)` LDS-in-range matrix
`ldsMatrix S` is anti-Monge for any injective `S : Fin n → α`. -/
theorem ldsMatrix_isAntiMonge {S : Fin n → α} (hS : Function.Injective S) :
    IsAntiMonge (ldsMatrix S) := by
  have hdual : Function.Injective (OrderDual.toDual ∘ S) :=
    OrderDual.toDual.injective.comp hS
  have h := isAntiMonge_iff.mp (lisMatrix_isAntiMonge hdual)
  rw [isAntiMonge_iff]
  intro i₁ i₂ hi j₁ j₂ hj
  simpa only [ldsMatrix_eq_lisMatrix_dual] using h i₁ i₂ hi j₁ j₂ hj

/-- **Tiskin's Theorem 4.10** (`main.tex:613-620`): for any injective `S : Fin n → α`, there exists
a `2n × 2n` full permutation matrix `P` (`IsPermutationMatrix P`) whose distribution matrix
represents `lisMatrix S` via
`lisMatrix S i j = j - i - distributionMatrix P ⟨n + i, _⟩ ⟨j, _⟩`. -/
theorem tiskin_perm_matrix_exists {S : Fin n → α} (hS : Function.Injective S) :
    ∃ P : Fin (2 * n) → Fin (2 * n) → ℕ,
      IsPermutationMatrix P ∧
      ∀ (i j : Fin (n + 1)),
        lisMatrix S i j = (j.val : ℤ) - (i.val : ℤ) -
          ((distributionMatrix P (⟨n + i.val, by omega⟩ : Fin (2 * n + 1))
            (⟨j.val, by omega⟩ : Fin (2 * n + 1)) : ℕ) : ℤ) := by
  classical
  have hsp := buildTiskinSubPerm_spec hS
  set Q := (buildTiskinSubPerm S).ret
  have hQ : Q.Valid := hsp.1
  let R_un : Finset (Fin n) := Finset.univ.filter fun i =>
    Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt) = none
  let C_un : Finset (Fin n) := Finset.univ.filter fun j =>
    Q.colToRow[j.val]'(hQ.col_size.symm ▸ j.isLt) = none
  let R_m : Finset (Fin n) := Finset.univ.filter fun i =>
    (Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt)).isSome
  let C_m : Finset (Fin n) := Finset.univ.filter fun j =>
    (Q.colToRow[j.val]'(hQ.col_size.symm ▸ j.isLt)).isSome
  have hcard_m : R_m.card = C_m.card := by
    refine Finset.card_bij (fun i hi =>
        (Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt)).get
          (Finset.mem_filter.mp hi).2)
      (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun j hj => ?_)
    · simp only [C_m, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsome : Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt) =
          some ((Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt)).get
            (Finset.mem_filter.mp hi).2) := (Option.some_get _).symm
      rw [(hQ.inv_iff i _).mp hsome]; rfl
    · have h1 : Q.rowToCol[i₁.val]'(hQ.row_size.symm ▸ i₁.isLt) =
          some ((Q.rowToCol[i₁.val]'(hQ.row_size.symm ▸ i₁.isLt)).get
            (Finset.mem_filter.mp hi₁).2) := (Option.some_get _).symm
      have h2 : Q.rowToCol[i₂.val]'(hQ.row_size.symm ▸ i₂.isLt) =
          some ((Q.rowToCol[i₂.val]'(hQ.row_size.symm ▸ i₂.isLt)).get
            (Finset.mem_filter.mp hi₂).2) := (Option.some_get _).symm
      rw [heq] at h1
      have c1 := (hQ.inv_iff i₁ _).mp h1
      have c2 := (hQ.inv_iff i₂ _).mp h2
      rw [c1] at c2; exact Option.some.inj c2
    · have hj' := (Finset.mem_filter.mp hj).2
      let i := (Q.colToRow[j.val]'(hQ.col_size.symm ▸ j.isLt)).get hj'
      have hci : Q.colToRow[j.val]'(hQ.col_size.symm ▸ j.isLt) = some i := (Option.some_get _).symm
      have hri : Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt) = some j := (hQ.inv_iff i j).mpr hci
      refine ⟨i, by simp [R_m, hri], ?_⟩
      simp [hri]
  have hcard_R : R_un.card + R_m.card = n := by
    have hdisj : Disjoint R_un R_m := Finset.disjoint_filter.mpr fun i _ h1 h2 => by
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : R_un ∪ R_m = Finset.univ := by
      ext i; simp only [R_un, R_m, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Q.rowToCol[i.val]'(hQ.row_size.symm ▸ i.isLt) <;> simp
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hcard_C : C_un.card + C_m.card = n := by
    have hdisj : Disjoint C_un C_m := Finset.disjoint_filter.mpr fun j _ h1 h2 => by
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : C_un ∪ C_m = Finset.univ := by
      ext j; simp only [C_un, C_m, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Q.colToRow[j.val]'(hQ.col_size.symm ▸ j.isLt) <;> simp
    rw [hun, Finset.card_univ, Fintype.card_fin]
  let u := R_un.card
  have hu_C : C_un.card = u := by omega
  have hu_le : u ≤ n := by omega
  let eR : R_un ≃ Fin u := Fintype.equivFinOfCardEq (Fintype.card_coe R_un)
  let eC : C_un ≃ Fin u := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hu_C])
  let σ : Fin (2 * n) → Fin (2 * n) := fun i =>
    if hi : i.val < n then
      if hu : i.val < u then
        ⟨(eC.symm ⟨i.val, hu⟩).1.val, by omega⟩
      else
        ⟨n + i.val, by omega⟩
    else
      let i' : Fin n := ⟨i.val - n, by omega⟩
      match hrc : Q.rowToCol[i'.val]'(hQ.row_size.symm ▸ i'.isLt) with
      | some j' => ⟨j'.val, by omega⟩
      | none => ⟨n + (eR ⟨i', by simp [R_un, hrc]⟩).val, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ heq
    dsimp only [σ] at heq
    by_cases h1 : i₁.val < n <;> by_cases h2 : i₂.val < n
    · simp only [h1, h2, ↓reduceDIte] at heq
      by_cases hu1 : i₁.val < u <;> by_cases hu2 : i₂.val < u
      · simp only [hu1, hu2, ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have hv : (eC.symm ⟨i₁.val, hu1⟩).1 = (eC.symm ⟨i₂.val, hu2⟩).1 := Fin.ext hval
        have he := congrArg Fin.val (eC.symm.injective (Subtype.ext hv)); dsimp at he
        exact Fin.ext he
      · simp only [hu1, hu2, ↓reduceDIte] at heq
        have := congrArg Fin.val heq; dsimp at this
        have := (eC.symm ⟨i₁.val, hu1⟩).1.isLt; omega
      · simp only [hu1, hu2, ↓reduceDIte] at heq
        have := congrArg Fin.val heq; dsimp at this
        have := (eC.symm ⟨i₂.val, hu2⟩).1.isLt; omega
      · simp only [hu1, hu2, ↓reduceDIte] at heq
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at heq
      let i₂' : Fin n := ⟨i₂.val - n, by omega⟩
      by_cases hu1 : i₁.val < u
      · simp only [hu1, ↓reduceDIte] at heq
        split at heq
        · rename_i j' hrc
          have hval := congrArg Fin.val heq; dsimp at hval
          have hj' : (eC.symm ⟨i₁.val, hu1⟩).1 = j' := Fin.ext hval
          have hmem : j' ∈ C_un := hj' ▸ (eC.symm ⟨i₁.val, hu1⟩).2
          have hnone : Q.colToRow[j'.val]'(hQ.col_size.symm ▸ j'.isLt) = none :=
            (Finset.mem_filter.mp hmem).2
          have hsome := (hQ.inv_iff i₂' j').mp hrc
          rw [hnone] at hsome; cases hsome
        · rename_i hrc
          have := congrArg Fin.val heq; dsimp at this
          have := (eC.symm ⟨i₁.val, hu1⟩).1.isLt; omega
      · simp only [hu1, ↓reduceDIte] at heq
        split at heq
        · rename_i j' _
          have := congrArg Fin.val heq; dsimp at this; omega
        · rename_i hrc
          have := congrArg Fin.val heq; dsimp at this
          have := (eR ⟨i₂', by simp [R_un, i₂', hrc]⟩).isLt; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      let i₁' : Fin n := ⟨i₁.val - n, by omega⟩
      by_cases hu2 : i₂.val < u
      · simp only [hu2, ↓reduceDIte] at heq
        split at heq
        · rename_i j' hrc
          have hval := congrArg Fin.val heq; dsimp at hval
          have hj' : j' = (eC.symm ⟨i₂.val, hu2⟩).1 := Fin.ext hval
          have hmem : j' ∈ C_un := hj'.symm ▸ (eC.symm ⟨i₂.val, hu2⟩).2
          have hnone : Q.colToRow[j'.val]'(hQ.col_size.symm ▸ j'.isLt) = none :=
            (Finset.mem_filter.mp hmem).2
          have hsome := (hQ.inv_iff i₁' j').mp hrc
          rw [hnone] at hsome; cases hsome
        · rename_i hrc
          have := congrArg Fin.val heq; dsimp at this
          have := (eC.symm ⟨i₂.val, hu2⟩).1.isLt; omega
      · simp only [hu2, ↓reduceDIte] at heq
        split at heq
        · rename_i j' _
          have := congrArg Fin.val heq; dsimp at this; omega
        · rename_i hrc
          have := congrArg Fin.val heq; dsimp at this
          have := (eR ⟨i₁', by simp [R_un, i₁', hrc]⟩).isLt; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      let i₁' : Fin n := ⟨i₁.val - n, by omega⟩
      let i₂' : Fin n := ⟨i₂.val - n, by omega⟩
      split at heq <;> split at heq
      · rename_i j₁' hrc1 j₂' hrc2
        have hval := congrArg Fin.val heq; dsimp at hval
        have hjeq : j₁' = j₂' := Fin.ext hval
        subst hjeq
        have c1 := (hQ.inv_iff i₁' j₁').mp hrc1
        have c2 := (hQ.inv_iff i₂' j₁').mp hrc2
        rw [c1] at c2
        have := congrArg Fin.val (Option.some.inj c2)
        exact Fin.ext (by dsimp [i₁', i₂'] at this; omega)
      · rename_i j₁' _ hrc2
        have := congrArg Fin.val heq; dsimp at this; omega
      · rename_i hrc1 j₂' _
        have := congrArg Fin.val heq; dsimp at this; omega
      · rename_i hrc1 hrc2
        have hval :
            (eR ⟨i₁', by simp [R_un, i₁', hrc1]⟩).val =
              (eR ⟨i₂', by simp [R_un, i₂', hrc2]⟩).val := by
          have := congrArg Fin.val heq; dsimp only [i₁', i₂'] at this ⊢; omega
        have he := eR.injective (Fin.ext hval)
        have hv : i₁'.val = i₂'.val := congrArg (fun x => x.1.val) he
        exact Fin.ext (by dsimp [i₁', i₂'] at hv; omega)
  have hσ_bij : Function.Bijective σ := (Finite.injective_iff_bijective).mp hσ_inj
  let P : Fin (2 * n) → Fin (2 * n) → ℕ := fun i j => if σ i = j then 1 else 0
  refine ⟨P, isPermutationMatrix_iff.mpr ⟨fun i j => by dsimp only [P]; split_ifs <;> simp,
    fun i => ?_, fun j => ?_⟩, fun x y => ?_⟩
  · dsimp only [P]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  · obtain ⟨i0, rfl⟩ := hσ_bij.2 j
    dsimp only [P]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne
      have hne' : σ i ≠ σ i0 := fun h => hne (hσ_inj h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [hsp.2.1 x y]
    suffices distributionMatrix P (⟨n + x.val, by omega⟩ : Fin (2 * n + 1))
        (⟨y.val, by omega⟩ : Fin (2 * n + 1)) = Q.dist x y by
      rw [this]
    rw [Q.dist_eq, distributionMatrix_eq, distributionMatrix_eq]
    have hsplit_sum :
        (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          if n + x.val ≤ i.val ∧ j.val < y.val then P i j else 0) =
        ∑ i' : Fin n, ∑ j' : Fin n,
          if x.val ≤ i'.val ∧ j'.val < y.val then
            P ⟨n + i'.val, by omega⟩ ⟨j'.val, by omega⟩
          else 0 := by
      have hinner : ∀ i : Fin (2 * n),
          (∑ j : Fin (2 * n), if n + x.val ≤ i.val ∧ j.val < y.val then P i j else 0) =
          ∑ j' : Fin n,
            if n + x.val ≤ i.val ∧ j'.val < y.val then P i ⟨j'.val, by omega⟩ else 0 := by
        intro i
        let emb : Fin n ↪ Fin (2 * n) :=
          ⟨fun j' => ⟨j'.val, by omega⟩,
            fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩
        have hmap :
            (∑ j ∈ (Finset.univ : Finset (Fin n)).map emb,
              if n + x.val ≤ i.val ∧ j.val < y.val then P i j else 0) =
            ∑ j' : Fin n,
              if n + x.val ≤ i.val ∧ j'.val < y.val then P i ⟨j'.val, by omega⟩ else 0 :=
          Finset.sum_map (Finset.univ : Finset (Fin n)) emb
            (fun j : Fin (2 * n) => if n + x.val ≤ i.val ∧ j.val < y.val then P i j else 0)
        rw [← hmap]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hnot
        have hj_ge : n ≤ j.val := by
          by_contra hlt'
          exact hnot (Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hnot_lt : ¬ (n + x.val ≤ i.val ∧ j.val < y.val) := by omega
        simp [hnot_lt]
      simp_rw [hinner]
      let embI : Fin n ↪ Fin (2 * n) :=
        ⟨fun i' => ⟨n + i'.val, by omega⟩,
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hmapI := Finset.sum_map (Finset.univ : Finset (Fin n)) embI
        (fun i : Fin (2 * n) =>
          ∑ j' : Fin n, if n + x.val ≤ i.val ∧ j'.val < y.val then P i ⟨j'.val, by omega⟩ else 0)
      have hsubI :
          (∑ i : Fin (2 * n), ∑ j' : Fin n,
            if n + x.val ≤ i.val ∧ j'.val < y.val then P i ⟨j'.val, by omega⟩ else 0) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)).map embI, ∑ j' : Fin n,
            if n + x.val ≤ i.val ∧ j'.val < y.val then P i ⟨j'.val, by omega⟩ else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hnot
        have hi_lt : i.val < n := by
          by_contra hge'
          have hi_ub := i.isLt
          exact hnot (Finset.mem_map.mpr ⟨⟨i.val - n, by omega⟩, Finset.mem_univ _,
            Fin.ext (by change n + (i.val - n) = i.val; omega)⟩)
        apply Finset.sum_eq_zero; intro j' _
        have hnot_ge : ¬ (n + x.val ≤ i.val ∧ j'.val < y.val) := by omega
        simp [hnot_ge]
      rw [hsubI, hmapI]
      apply Finset.sum_congr rfl; intro i' _
      apply Finset.sum_congr rfl; intro j' _
      have hcond : (n + x.val ≤ (embI i').val) ↔ x.val ≤ i'.val := by
        change n + x.val ≤ n + i'.val ↔ x.val ≤ i'.val
        omega
      simp only [hcond]
      rfl
    rw [hsplit_sum]
    apply Finset.sum_congr rfl; intro i' _
    apply Finset.sum_congr rfl; intro j' _
    have hP_eq : P ⟨n + i'.val, by omega⟩ ⟨j'.val, by omega⟩ = Q.mat i' j' := by
      rw [Q.mat_eq_row hQ]
      dsimp only [P, σ]
      have hnot : ¬ n + i'.val < n := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub_nat : n + i'.val - n = i'.val := Nat.add_sub_cancel_left n i'.val
      split
      · rename_i j0 hrc
        have hrc' : Q.rowToCol[i'.val]'(hQ.row_size.symm ▸ i'.isLt) = some j0 := by
          simpa [hsub_nat] using hrc
        rw [hrc']
        have hiff : (⟨j0.val, by omega⟩ : Fin (2 * n)) = ⟨j'.val, by omega⟩ ↔ j0 = j' :=
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; exact this),
            fun h => Fin.ext (by rw [h])⟩
        simp [hiff]
      · rename_i hrc
        have hrc' : Q.rowToCol[i'.val]'(hQ.row_size.symm ▸ i'.isLt) = none := by
          simpa [hsub_nat] using hrc
        rw [hrc']
        simp only [reduceCtorEq, ↓reduceIte]
        split_ifs with heq
        · exfalso
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        · rfl
    rw [hP_eq]

end Lemma5AndTiskinTheorem

section Oracles

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- $O(n \log^2 n)$-build, $O(\log n)$-query oracle for `lisMatrix S` (`main.tex:620-624`). -/
structure TiskinLISOracle (n : ℕ) where
  /-- Persistent dominance counting oracle for the Tiskin sub-permutation `P`. -/
  dom : DominanceOracle n

/-- Construct a `TiskinLISOracle n` for `S : Fin n → α` in $O(n \log^2 n)$ time. -/
def buildTiskinLISOracle (S : Fin n → α) : TimeM ℕ (TiskinLISOracle n) := do
  let P ← buildTiskinSubPerm S
  let dom ← buildDominanceOracle P
  return ⟨dom⟩

/-- Query `lisMatrix S i j` in $O(\log n)$ time using `TiskinLISOracle`. -/
def TiskinLISOracle.query (oracle : TiskinLISOracle n) (i j : Fin (n + 1)) : TimeM ℕ ℤ := do
  let d ← oracle.dom.query i j
  TimeM.tick 1
  return (j.val : ℤ) - (i.val : ℤ) - (d : ℤ)

/-- **Specification of `buildTiskinLISOracle` and `TiskinLISOracle.query`** (`main.tex:620-624`):
preprocessing takes `≤ 67 * n * (Nat.clog 2 n + 1)^2 + 18` ticks ($O(n \log^2 n)$) and every
query returns `lisMatrix S i j` in `≤ Nat.clog 2 n + 3` ticks ($O(\log n)$). -/
theorem buildTiskinLISOracle_spec {S : Fin n → α} (hS : Function.Injective S) :
    let out := buildTiskinLISOracle S
    out.time ≤ 67 * n * ((Nat.clog 2 n + 1) ^ 2) + 18 ∧
      ∀ (i j : Fin (n + 1)),
        let q := out.ret.query i j
        q.ret = lisMatrix S i j ∧ q.time ≤ Nat.clog 2 n + 3 := by
  have hsp := buildTiskinSubPerm_spec hS
  set spOut := buildTiskinSubPerm S
  have hdom := buildDominanceOracle_spec hsp.1
  set domOut := buildDominanceOracle spOut.ret
  have hret : (buildTiskinLISOracle S).ret = ⟨domOut.ret⟩ := by
    simp [buildTiskinLISOracle, spOut, domOut]
  have htime : (buildTiskinLISOracle S).time = spOut.time + domOut.time := by
    simp [buildTiskinLISOracle, spOut, domOut]
  dsimp only; rw [hret, htime]
  refine ⟨?_, fun i j => ?_⟩
  · have ht1 := hsp.2.2
    have ht2 := hdom.1
    by_cases hn0 : n = 0
    · subst hn0; simp at ht1 ht2 ⊢; omega
    · have hn1 : 1 ≤ n := by omega
      have hdom_le : (n + 1) * (Nat.clog 2 n + 5) ≤ 6 * n * (Nat.clog 2 n + 1) ^ 2 + 6 := by
        have hsq : Nat.clog 2 n + 5 ≤ 6 * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        have h1' : n * (Nat.clog 2 n + 5) ≤ 6 * n * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        have h2' : Nat.clog 2 n + 5 ≤ 6 * (Nat.clog 2 n + 1) ^ 2 := hsq
        have h3' : 1 ≤ (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        nlinarith
      have hsum_c : 67 * n * (Nat.clog 2 n + 1) ^ 2 =
          61 * n * (Nat.clog 2 n + 1) ^ 2 + 6 * n * (Nat.clog 2 n + 1) ^ 2 := by ring
      omega
  · have hq := hdom.2 i j
    have hqret : ((TiskinLISOracle.mk domOut.ret).query i j).ret =
        (j.val : ℤ) - (i.val : ℤ) - ((domOut.ret.query i j).ret : ℤ) := by
      simp [TiskinLISOracle.query]
    have hqtime : ((TiskinLISOracle.mk domOut.ret).query i j).time =
        (domOut.ret.query i j).time + 1 := by
      simp [TiskinLISOracle.query]
    rw [hqret, hqtime, hq.1, ← hsp.2.1 i j]
    exact ⟨rfl, by have := hq.2; omega⟩

/-- $O(n \log^2 n)$-build, $O(\log n)$-query oracle for `ldsMatrix S` (`main.tex:623-624`). -/
structure TiskinLDSOracle (n : ℕ) where
  /-- Underlying `TiskinLISOracle` built on `OrderDual.toDual ∘ S`. -/
  dual : TiskinLISOracle n

/-- Construct a `TiskinLDSOracle n` for `S : Fin n → α` in $O(n \log^2 n)$ time. -/
def buildTiskinLDSOracle (S : Fin n → α) : TimeM ℕ (TiskinLDSOracle n) := do
  let o ← buildTiskinLISOracle (OrderDual.toDual ∘ S)
  return ⟨o⟩

/-- Query `ldsMatrix S i j` in $O(\log n)$ time using `TiskinLDSOracle`. -/
def TiskinLDSOracle.query (oracle : TiskinLDSOracle n) (i j : Fin (n + 1)) : TimeM ℕ ℤ :=
  oracle.dual.query i j

/-- **Specification of `buildTiskinLDSOracle` and `TiskinLDSOracle.query`** (`main.tex:623-624`):
preprocessing takes `≤ 67 * n * (Nat.clog 2 n + 1)^2 + 18` ticks ($O(n \log^2 n)$) and every
query returns `ldsMatrix S i j` in `≤ Nat.clog 2 n + 3` ticks ($O(\log n)$). -/
theorem buildTiskinLDSOracle_spec {S : Fin n → α} (hS : Function.Injective S) :
    let out := buildTiskinLDSOracle S
    out.time ≤ 67 * n * ((Nat.clog 2 n + 1) ^ 2) + 18 ∧
      ∀ (i j : Fin (n + 1)),
        let q := out.ret.query i j
        q.ret = ldsMatrix S i j ∧ q.time ≤ Nat.clog 2 n + 3 := by
  have hdual : Function.Injective (OrderDual.toDual ∘ S) :=
    OrderDual.toDual.injective.comp hS
  have hspec := buildTiskinLISOracle_spec hdual
  refine ⟨by simpa [buildTiskinLDSOracle] using hspec.1, fun i j => ?_⟩
  simpa [buildTiskinLDSOracle, TiskinLDSOracle.query, ldsMatrix_eq_lisMatrix_dual] using hspec.2 i j

end Oracles

end Papers.arxiv_1810_07422
