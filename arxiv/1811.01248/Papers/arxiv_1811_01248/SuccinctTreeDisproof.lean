module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.TrieEntropyAndTrees
import Papers.arxiv_1811_01248.PerfectHashing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Caterpillar Counting Lower Bound and Disproof of Literal Lemma 4

This module constructs the caterpillar family of DFS-numbered rooted trees on `m + 1` vertices
with `d ≥ 2` internal vertices (`≥ C(m + d - 2, 2d - 2)` distinct trees) and derives a public
standard-Lean-axioms disproof of the literal constant-1 space bound `d log₂(m / d) + O(d) + o(m)`
stated in Lemma 4 (`lemma:ultra_succinct_tree`, `main.tex:187-190`) of Dmitry Kosolobov and
Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), together with an
unconditional non-vacuity witness.

## Main definitions

* `Papers.arxiv_1811_01248.caterpillarTree`: caterpillar tree with left/right leaf counts.

## Main results

* `Papers.arxiv_1811_01248.caterpillarTree_internalVertices_card`: exact internal-vertex count.
* `Papers.arxiv_1811_01248.caterpillarTree_injective`: injectivity of the caterpillar encoding.
* `Papers.arxiv_1811_01248.card_trees_internal_ge_choose`: lower bound `C(m + d - 2, 2d - 2)`.
* `Papers.arxiv_1811_01248.lemma_ultra_succinct_tree_literal_disproof`: public disproof of the
  literal constant-1 space bound of Lemma 4 (`main.tex:189`).
* `Papers.arxiv_1811_01248.caterpillarTree_nonvacuous_witness`: concrete non-vacuity witness for
  `{T : RootedTreeDFS m // T.internalVertices.card = d}`.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Caterpillar counting lower bound and disproof of literal Lemma 4 (`main.tex:189`) -/

/-- Spine vertex DFS positions `sPos comp k = k + ∑_{j < k} comp j` (`k < d`) of a caterpillar
tree with `d ≥ 2` internal vertices and weak composition `comp : Fin (2 * d - 1) → ℕ`. -/
private def catSPos {d : ℕ} (comp : Fin (2 * d - 1) → ℕ) (k : ℕ) : ℕ :=
  k + ((List.range k).map fun j => if hj : j < 2 * d - 1 then comp ⟨j, hj⟩ else 0).sum

private theorem catSPos_zero {d : ℕ} (comp : Fin (2 * d - 1) → ℕ) : catSPos comp 0 = 0 := by
  simp [catSPos]

private theorem catSPos_succ {d : ℕ} (comp : Fin (2 * d - 1) → ℕ) {k : ℕ} (hk : k < 2 * d - 1) :
    catSPos comp (k + 1) = catSPos comp k + 1 + comp ⟨k, hk⟩ := by
  unfold catSPos
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  simp [hk]; omega

private theorem catSPos_strictMono {d : ℕ} (comp : Fin (2 * d - 1) → ℕ) {a b : ℕ}
    (hab : a < b) (hb : b ≤ d) : catSPos comp a < catSPos comp b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hlt : b < 2 * d - 1 := by omega
    rw [catSPos_succ comp hlt]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
    · omega
    · have := ih hlt' (by omega); omega

/-- Right-leaf ending DFS position for spine vertex `k < d - 1` (decreasing in `k`). -/
private def catREnd {d : ℕ} (comp : Fin (2 * d - 1) → ℕ) (k : ℕ) : ℕ :=
  catSPos comp (d - 1) + (if h : d - 1 < 2 * d - 1 then comp ⟨d - 1, h⟩ else 0) + 1 +
    ((List.range (d - 1 - k)).map fun j =>
      if hj : d + (k + j) < 2 * d - 1 then comp ⟨d + (k + j), hj⟩ else 0).sum

private theorem catREnd_eq_add_succ {d : ℕ} (comp : Fin (2 * d - 1) → ℕ)
    {k : ℕ} (hk : k + 1 < d - 1) :
    catREnd comp k = catREnd comp (k + 1) + comp ⟨d + k, by omega⟩ := by
  unfold catREnd
  have hlen : d - 1 - k = (d - 1 - (k + 1)) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero, show d + k < 2 * d - 1 by omega, ↓reduceDIte]
  have hcongr : (List.range (d - 1 - (k + 1))).map
      ((fun j => if hj : d + (k + j) < 2 * d - 1 then comp ⟨d + (k + j), hj⟩ else 0) ∘
        Nat.succ) =
      (List.range (d - 1 - (k + 1))).map
        (fun j => if hj : d + (k + 1 + j) < 2 * d - 1 then comp ⟨d + (k + 1 + j), hj⟩ else 0) := by
    apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, show k + (j + 1) = k + 1 + j by omega]
  rw [hcongr]; omega

private theorem catREnd_last {d : ℕ} (hd : 2 ≤ d) (comp : Fin (2 * d - 1) → ℕ) :
    catREnd comp (d - 2) =
      catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 + comp ⟨2 * d - 2, by omega⟩ := by
  unfold catREnd
  have h1 : d - 1 - (d - 2) = 1 := by omega
  rw [h1, List.range_one, List.map_singleton, List.sum_singleton]
  simp only [Nat.add_zero, show d - 1 < 2 * d - 1 by omega,
    show d + (d - 2) = 2 * d - 2 by omega, show 2 * d - 2 < 2 * d - 1 by omega, ↓reduceDIte]

private theorem catREnd_zero_eq_sum {m d : ℕ} (hd : 2 ≤ d) (comp : Fin (2 * d - 1) → ℕ)
    (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) (hdm : d ≤ m) :
    catREnd comp 0 = m := by
  have hsplit : ∑ i : Fin (2 * d - 1), comp i =
      ((List.range (d - 1)).map fun j =>
        if hj : j < 2 * d - 1 then comp ⟨j, hj⟩ else 0).sum +
      comp ⟨d - 1, by omega⟩ +
      ((List.range (d - 1)).map fun j =>
        if hj : d + j < 2 * d - 1 then comp ⟨d + j, hj⟩ else 0).sum := by
    have htot : ∑ i : Fin (2 * d - 1), comp i =
        ((List.range (2 * d - 1)).map fun j =>
          if hj : j < 2 * d - 1 then comp ⟨j, hj⟩ else 0).sum := by
      have hgen : ∀ k ≤ 2 * d - 1,
          (∑ i ∈ Finset.range k, if hj : i < 2 * d - 1 then comp ⟨i, hj⟩ else 0) =
            ((List.range k).map fun j => if hj : j < 2 * d - 1 then comp ⟨j, hj⟩ else 0).sum := by
        intro k _; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ih (by omega)]
      have htot1 : ∑ i : Fin (2 * d - 1), comp i =
          ∑ i ∈ Finset.range (2 * d - 1), if hj : i < 2 * d - 1 then comp ⟨i, hj⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        congr 1; funext i; simp [i.isLt]
      rw [htot1, hgen (2 * d - 1) le_rfl]
    rw [htot]
    have hr : List.range (2 * d - 1) =
        List.range (d - 1) ++ [d - 1] ++ (List.range (d - 1)).map (· + d) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_range]
        by_cases h1 : i < d - 1
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp [h1]), List.getElem_range]
        · by_cases h2 : i = d - 1
          · subst h2; rw [List.getElem_append_left (by simp),
              List.getElem_append_right (by simp)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_range, List.length_singleton,
              List.getElem_map, List.getElem_range]; omega
    rw [hr, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.map_map]
    simp only [show d - 1 < 2 * d - 1 by omega, ↓reduceDIte]
    congr 1; congr 1
    apply List.map_congr_left; intro j _; simp only [Function.comp_apply, Nat.add_comm]
  unfold catREnd catSPos
  simp only [Nat.sub_zero, Nat.zero_add, show d - 1 < 2 * d - 1 by omega, ↓reduceDIte]
  omega

private theorem catSPos_lt_succ {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m)
    (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) :
    ∀ k < d, catSPos comp k < m + 1 := fun k hk => by
  have hRE0 := catREnd_zero_eq_sum hd comp hsum hdm
  have h1 : catSPos comp k ≤ catSPos comp (d - 1) := by
    rcases eq_or_lt_of_le (show k ≤ d - 1 by omega) with rfl | hlt
    · exact le_rfl
    · exact (catSPos_strictMono comp hlt (by omega)).le
  have h2 : catSPos comp (d - 1) < catREnd comp 0 := by unfold catREnd; omega
  omega

private theorem catLeft_ne {d : ℕ} (hd : 2 ≤ d) (comp : Fin (2 * d - 1) → ℕ)
    {x : ℕ} (hx : 0 < x) :
    ((Finset.range (d - 1)).filter fun k => catSPos comp k < x).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [catSPos_zero]; omega⟩⟩

private theorem catRight_ne {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m) (comp : Fin (2 * d - 1) → ℕ)
    (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) {x : ℕ} (hx : x ≤ m) :
    ((Finset.range (d - 1)).filter fun k => x ≤ catREnd comp k).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rw [catREnd_zero_eq_sum hd comp hsum hdm]; exact hx⟩⟩

/-- Parent function of the caterpillar tree `caterpillarTree`. -/
private noncomputable def caterpillarParent (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d)
    (v : Fin (m + 1)) : Fin (m + 1) :=
  if hv0 : v.val = 0 then 0
  else if hv1 : v.val ≤ catSPos comp (d - 1) then
    let S := (Finset.range (d - 1)).filter fun k => catSPos comp k < v.val
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [catSPos_zero]; omega⟩⟩
    let k := S.max' hne
    ⟨catSPos comp k, catSPos_lt_succ hd hdm comp hsum k (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1; omega)⟩
  else if hv2 : v.val ≤ catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 then
    ⟨catSPos comp (d - 1), catSPos_lt_succ hd hdm comp hsum (d - 1) (by omega)⟩
  else
    let S := (Finset.range (d - 1)).filter fun k => v.val ≤ catREnd comp k
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),
        by rw [catREnd_zero_eq_sum hd comp hsum hdm]; exact Nat.le_of_lt_succ v.isLt⟩⟩
    let k := S.max' hne
    ⟨catSPos comp k, catSPos_lt_succ hd hdm comp hsum k (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1; omega)⟩

/-- Caterpillar tree on `m + 1` vertices with `d ≥ 2` internal vertices determined by a weak
composition `comp : Fin (2 * d - 1) → ℕ` summing to `m - d`. -/
noncomputable def caterpillarTree (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) :
    RootedTreeDFS m where
  parent := caterpillarParent m d hd hdm comp hsum
  parent_zero := by simp [caterpillarParent]
  parent_lt v hv := by
    dsimp only [caterpillarParent]
    have hv0 : v.val ≠ 0 := by omega
    simp only [hv0, ↓reduceDIte]
    split_ifs with hv1 hv2
    · exact (Finset.mem_filter.mp (Finset.max'_mem
        ((Finset.range (d - 1)).filter fun k => catSPos comp k < v.val) _)).2
    · simp only; omega
    · have hne : ((Finset.range (d - 1)).filter fun k => v.val ≤ catREnd comp k).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [catREnd_zero_eq_sum hd comp hsum hdm]; exact Nat.le_of_lt_succ v.isLt⟩⟩
      have hk_lt : ((Finset.range (d - 1)).filter fun k => v.val ≤ catREnd comp k).max' hne <
          d - 1 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
      have := (catSPos_strictMono comp hk_lt (by omega)).le
      simp only; omega
  dfs_order a b hab hpb_a := by
    have hb0 : b.val ≠ 0 := by omega
    have ha0 : a.val ≠ 0 := by omega
    dsimp only [caterpillarParent] at hpb_a ⊢
    simp only [hb0, ha0, ↓reduceDIte] at hpb_a ⊢
    split_ifs at hpb_a ⊢ with hb1 hb2 ha1 ha2 ha1' ha2' ha1'' ha2''
    · -- both `a, b ≤ catSPos (d - 1)`
      have hneb := catLeft_ne hd comp (by omega : 0 < b.val)
      have hnea := catLeft_ne hd comp (by omega : 0 < a.val)
      set kb := ((Finset.range (d - 1)).filter fun k => catSPos comp k < b.val).max' hneb
      set ka := ((Finset.range (d - 1)).filter fun k => catSPos comp k < a.val).max' hnea
      have hkb_mem := Finset.mem_filter.mp (Finset.max'_mem _ hneb)
      have hkb_in_a : kb ∈ (Finset.range (d - 1)).filter fun k => catSPos comp k < a.val :=
        Finset.mem_filter.mpr ⟨hkb_mem.1, hpb_a⟩
      have hle : kb ≤ ka := Finset.le_max' _ kb hkb_in_a
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (congrArg (catSPos comp) heq)
      · exact (catSPos_strictMono comp hlt (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hnea)).1; omega)).le
    · omega
    · omega
    · simp only at hpb_a; omega
    · exact le_rfl
    · omega
    · -- `b` in right leaves (`k_b`), `a ≤ catSPos (d - 1)`
      have hneb := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ b.isLt)
      have hnea := catLeft_ne hd comp (by omega : 0 < a.val)
      set kb := ((Finset.range (d - 1)).filter fun k => b.val ≤ catREnd comp k).max' hneb
      set ka := ((Finset.range (d - 1)).filter fun k => catSPos comp k < a.val).max' hnea
      have hkb_mem := Finset.mem_filter.mp (Finset.max'_mem _ hneb)
      have hkb_in_a : kb ∈ (Finset.range (d - 1)).filter fun k => catSPos comp k < a.val :=
        Finset.mem_filter.mpr ⟨hkb_mem.1, hpb_a⟩
      have hle : kb ≤ ka := Finset.le_max' _ kb hkb_in_a
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (congrArg (catSPos comp) heq)
      · exact (catSPos_strictMono comp hlt (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hnea)).1; omega)).le
    · -- `b` in right leaves (`k_b`), `a` in bottom leaves (`parent a = catSPos (d - 1)`)
      have hneb := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ b.isLt)
      have hkb_lt : (((Finset.range (d - 1)).filter fun k => b.val ≤ catREnd comp k).max' hneb) <
          d - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hneb)).1
      exact (catSPos_strictMono comp hkb_lt (by omega)).le
    · -- both `a, b` in right leaves
      have hneb := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ b.isLt)
      have hnea := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ a.isLt)
      set kb := ((Finset.range (d - 1)).filter fun k => b.val ≤ catREnd comp k).max' hneb
      set ka := ((Finset.range (d - 1)).filter fun k => a.val ≤ catREnd comp k).max' hnea
      have hkb_mem := Finset.mem_filter.mp (Finset.max'_mem _ hneb)
      have hkb_in_a : kb ∈ (Finset.range (d - 1)).filter fun k => a.val ≤ catREnd comp k :=
        Finset.mem_filter.mpr ⟨hkb_mem.1, le_trans hab.le hkb_mem.2⟩
      have hle : kb ≤ ka := Finset.le_max' _ kb hkb_in_a
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (congrArg (catSPos comp) heq)
      · exact (catSPos_strictMono comp hlt (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hnea)).1
          omega)).le

private theorem caterpillarTree_parent (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d)
    (v : Fin (m + 1)) :
    (caterpillarTree m d hd hdm comp hsum).parent v =
      caterpillarParent m d hd hdm comp hsum v := rfl

theorem caterpillarTree_internalVertices_card (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) :
    (caterpillarTree m d hd hdm comp hsum).internalVertices.card = d := by
  classical
  have hRE0 := catREnd_zero_eq_sum hd comp hsum hdm
  have hs_le_m : ∀ k < d, catSPos comp k < m + 1 := fun k hk => by
    have h1 : catSPos comp k ≤ catSPos comp (d - 1) := by
      rcases eq_or_lt_of_le (show k ≤ d - 1 by omega) with rfl | hlt
      · exact le_rfl
      · exact (catSPos_strictMono comp hlt (by omega)).le
    have h2 : catSPos comp (d - 1) < catREnd comp 0 := by unfold catREnd; omega
    omega
  set T := caterpillarTree m d hd hdm comp hsum
  have hint_eq : T.internalVertices =
      (Finset.univ : Finset (Fin d)).image
        (fun k => ⟨catSPos comp k.val, hs_le_m k.val k.isLt⟩) := by
    ext u
    rw [RootedTreeDFS.mem_internalVertices_iff, Finset.mem_image]
    constructor
    · rintro ⟨v, hv_pos, hv_eq⟩
      rw [show T.parent v = caterpillarParent m d hd hdm comp hsum v from rfl] at hv_eq
      dsimp only [caterpillarParent] at hv_eq
      simp only [show v.val ≠ 0 by omega, ↓reduceDIte] at hv_eq
      split_ifs at hv_eq with h1 h2
      · have hne := catLeft_ne hd comp hv_pos
        set k0 := ((Finset.range (d - 1)).filter fun k => catSPos comp k < v.val).max' hne
        have hk_lt : k0 < d - 1 :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        exact ⟨⟨k0, by omega⟩, Finset.mem_univ _, hv_eq⟩
      · exact ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, hv_eq⟩
      · have hne := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ v.isLt)
        set k0 := ((Finset.range (d - 1)).filter fun k => v.val ≤ catREnd comp k).max' hne
        have hk_lt : k0 < d - 1 :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        exact ⟨⟨k0, by omega⟩, Finset.mem_univ _, hv_eq⟩
    · rintro ⟨k, _, rfl⟩
      by_cases hlast : k.val = d - 1
      · -- Child `catSPos (d - 1) + 1` has parent `catSPos (d - 1)`
        have hc_lt : catSPos comp (d - 1) + 1 < m + 1 := by
          have : catSPos comp (d - 1) + 1 ≤ catREnd comp 0 := by unfold catREnd; omega
          omega
        refine ⟨⟨catSPos comp (d - 1) + 1, hc_lt⟩, by simp, ?_⟩
        apply Fin.ext
        rw [show T.parent _ = caterpillarParent m d hd hdm comp hsum _ from rfl]
        dsimp only [caterpillarParent]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, show ¬ catSPos comp (d - 1) + 1 ≤
          catSPos comp (d - 1) by omega, show catSPos comp (d - 1) + 1 ≤
          catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 by omega, hlast]
      · -- Child `catSPos (k + 1)` has parent `catSPos k`
        have hk_lt : k.val < d - 1 := by omega
        refine ⟨⟨catSPos comp (k.val + 1), hs_le_m (k.val + 1) (by omega)⟩,
          by have := catSPos_strictMono comp (a := 0) (b := k.val + 1) (by omega) (by omega)
             rw [catSPos_zero] at this; exact this, ?_⟩
        apply Fin.ext
        rw [show T.parent _ = caterpillarParent m d hd hdm comp hsum _ from rfl]
        dsimp only [caterpillarParent]
        have hpos : catSPos comp (k.val + 1) ≠ 0 := by
          have := catSPos_strictMono comp (a := 0) (b := k.val + 1) (by omega) (by omega)
          rw [catSPos_zero] at this; omega
        have hle : catSPos comp (k.val + 1) ≤ catSPos comp (d - 1) := by
          rcases eq_or_lt_of_le (show k.val + 1 ≤ d - 1 by omega) with h | h
          · rw [h]
          · exact (catSPos_strictMono comp h (by omega)).le
        simp only [hpos, hle, ↓reduceDIte]
        have hne_mx := catLeft_ne hd comp (Nat.pos_of_ne_zero hpos)
        have hmax_eq : ((Finset.range (d - 1)).filter fun j =>
            catSPos comp j < catSPos comp (k.val + 1)).max' hne_mx = k.val := by
          apply le_antisymm
          · apply Finset.max'_le; intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            by_contra hgt; push Not at hgt
            have hge : catSPos comp (k.val + 1) ≤ catSPos comp j := by
              rcases eq_or_lt_of_le (show k.val + 1 ≤ j by omega) with h | h
              · rw [h]
              · exact (catSPos_strictMono comp h
                  (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)).le
            omega
          · exact Finset.le_max' _ k.val (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk_lt, catSPos_strictMono comp (by omega) (by omega)⟩)
        rw [hmax_eq]
  rw [hint_eq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval := congrArg Fin.val hab; simp only at hval
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd hval (catSPos_strictMono comp h b.isLt.le).ne
    · exact Fin.ext h
    · exact absurd hval.symm (catSPos_strictMono comp h a.isLt.le).ne

theorem caterpillarTree_injective (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    {c₁ c₂ : Fin (2 * d - 1) → ℕ}
    (hs₁ : ∑ i : Fin (2 * d - 1), c₁ i = m - d)
    (hs₂ : ∑ i : Fin (2 * d - 1), c₂ i = m - d)
    (heq : caterpillarTree m d hd hdm c₁ hs₁ = caterpillarTree m d hd hdm c₂ hs₂) :
    c₁ = c₂ := by
  classical
  -- Helper: compute exact number of children of `catSPos comp k` for any `comp`
  have hchild_cnt : ∀ (comp : Fin (2 * d - 1) → ℕ)
      (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d) (k : ℕ) (hk : k < d),
      (Finset.univ.filter fun v : Fin (m + 1) =>
        0 < v.val ∧ ((caterpillarTree m d hd hdm comp hsum).parent v).val = catSPos comp k).card =
      if h : k < d - 1 then
        comp ⟨k, by omega⟩ + 1 + comp ⟨d + k, by omega⟩
      else
        comp ⟨d - 1, by omega⟩ + 1 := by
    intro comp hsum k hk
    have hRE0 := catREnd_zero_eq_sum hd comp hsum hdm
    have hRE_anti : ∀ a b, a ≤ b → b < d - 1 → catREnd comp b ≤ catREnd comp a := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have := catREnd_eq_add_succ comp (k := j) (by omega)
        have := ih (by omega); omega
    by_cases hkd : k < d - 1
    · simp only [hkd, ↓reduceDIte]
      -- Children of `catSPos k` are `(catSPos k, catSPos (k + 1)] ⊔ (rLo, catREnd k]`
      set rLo := if h : k + 1 < d - 1 then catREnd comp (k + 1) else
        catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1
      have hrEnd_eq : catREnd comp k = rLo + comp ⟨d + k, by omega⟩ := by
        by_cases h1 : k + 1 < d - 1
        · dsimp only [rLo]; simp only [h1, ↓reduceDIte]; exact catREnd_eq_add_succ comp h1
        · have hkeq : k = d - 2 := by omega
          subst hkeq; dsimp only [rLo]; simp only [h1, ↓reduceDIte]
          have := catREnd_last hd comp; simpa [show d + (d - 2) = 2 * d - 2 by omega] using this
      have hfilt : (Finset.univ.filter fun v : Fin (m + 1) =>
          0 < v.val ∧ ((caterpillarTree m d hd hdm comp hsum).parent v).val = catSPos comp k) =
          (Finset.univ.filter fun v : Fin (m + 1) =>
            catSPos comp k < v.val ∧ v.val ≤ catSPos comp (k + 1)) ∪
          (Finset.univ.filter fun v : Fin (m + 1) => rLo < v.val ∧ v.val ≤ catREnd comp k) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hv0, hpv⟩
          rw [caterpillarTree_parent] at hpv
          dsimp only [caterpillarParent] at hpv
          simp only [show v.val ≠ 0 by omega, ↓reduceDIte] at hpv
          split_ifs at hpv with hv1 hv2
          · left
            have hne := catLeft_ne hd comp hv0
            have hkm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
            have hk_eq : ((Finset.range (d - 1)).filter fun j => catSPos comp j < v.val).max' hne =
                k := by
              rcases lt_trichotomy (((Finset.range (d - 1)).filter
                fun j => catSPos comp j < v.val).max' hne) k with h | h | h
              · exact absurd hpv (catSPos_strictMono comp h (by omega)).ne
              · exact h
              · exact absurd hpv.symm (catSPos_strictMono comp h
                  (by have := Finset.mem_range.mp hkm.1; omega)).ne
            refine ⟨by rw [← hk_eq]; exact hkm.2, ?_⟩
            by_contra hgt; push Not at hgt
            by_cases hk1 : k + 1 < d - 1
            · have := Finset.le_max' ((Finset.range (d - 1)).filter fun j => catSPos comp j < v.val)
                (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hgt⟩)
              omega
            · have : k + 1 = d - 1 := by omega
              rw [this] at hgt; omega
          · exfalso
            exact (catSPos_strictMono comp hkd (by omega)).ne hpv.symm
          · right
            have hne := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ v.isLt)
            have hkm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
            have hk_eq : ((Finset.range (d - 1)).filter fun j => v.val ≤ catREnd comp j).max' hne =
                k := by
              rcases lt_trichotomy (((Finset.range (d - 1)).filter
                fun j => v.val ≤ catREnd comp j).max' hne) k with h | h | h
              · exact absurd hpv (catSPos_strictMono comp h (by omega)).ne
              · exact h
              · exact absurd hpv.symm (catSPos_strictMono comp h
                  (by have := Finset.mem_range.mp hkm.1; omega)).ne
            refine ⟨?_, by rw [← hk_eq]; exact hkm.2⟩
            dsimp only [rLo]; split_ifs with hk1
            · by_contra hle; push Not at hle
              have := Finset.le_max' ((Finset.range (d - 1)).filter fun j => v.val ≤ catREnd comp j)
                (k + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hle⟩)
              omega
            · omega
        · intro hor; rcases hor with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · refine ⟨by omega, ?_⟩
            have hv1 : v.val ≤ catSPos comp (d - 1) := by
              rcases eq_or_lt_of_le (show k + 1 ≤ d - 1 by omega) with h | h
              · rw [← h]; exact hhi
              · exact hhi.trans (catSPos_strictMono comp h (by omega)).le
            rw [caterpillarTree_parent]
            dsimp only [caterpillarParent]
            simp only [show v.val ≠ 0 by omega, hv1, ↓reduceDIte]
            have hne_mx := catLeft_ne hd comp (by omega : 0 < v.val)
            have hmx : ((Finset.range (d - 1)).filter fun j => catSPos comp j < v.val).max' hne_mx =
                k := by
              apply le_antisymm
              · apply Finset.max'_le; intro j hj
                have hlt := (Finset.mem_filter.mp hj).2
                by_contra hgt; push Not at hgt
                have hge : catSPos comp (k + 1) ≤ catSPos comp j := by
                  rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with h | h
                  · rw [h]
                  · exact (catSPos_strictMono comp h
                      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)).le
                omega
              · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkd, hlo⟩)
            rw [hmx]
          · have hrLo_ge : catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 ≤ rLo := by
              dsimp only [rLo]; split_ifs with hk1
              · unfold catREnd; simp only [show d - 1 < 2 * d - 1 by omega, ↓reduceDIte]; omega
              · exact le_rfl
            refine ⟨by omega, ?_⟩
            rw [caterpillarTree_parent]
            dsimp only [caterpillarParent]
            simp only [show v.val ≠ 0 by omega, show ¬ v.val ≤ catSPos comp (d - 1) by omega,
              show ¬ v.val ≤ catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 by omega,
              ↓reduceDIte]
            have hne_mx := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ v.isLt)
            have hmx : ((Finset.range (d - 1)).filter fun j => v.val ≤ catREnd comp j).max' hne_mx =
                k := by
              apply le_antisymm
              · apply Finset.max'_le; intro j hj
                have hle := (Finset.mem_filter.mp hj).2
                have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
                by_contra hgt; push Not at hgt
                have hk1 : k + 1 < d - 1 := by omega
                have hanti := hRE_anti (k + 1) j (by omega) hjlt
                dsimp only [rLo] at hlo; simp only [hk1, ↓reduceDIte] at hlo; omega
              · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkd, hhi⟩)
            rw [hmx]
      rw [hfilt, Finset.card_union_of_disjoint]
      · have hcard_Ioc : ∀ a b, a ≤ b → b ≤ m →
            (Finset.univ.filter fun v : Fin (m + 1) => a < v.val ∧ v.val ≤ b).card = b - a := by
          intro a b hab hbm
          have hbij : (Finset.univ.filter fun v : Fin (m + 1) => a < v.val ∧ v.val ≤ b).card =
              (Finset.Ioc a b).card := by
            refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
            · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ioc] at hv ⊢; exact hv
            · intro v₁ _ v₂ _ h; exact Fin.ext h
            · intro x hx; simp only [Finset.mem_Ioc] at hx
              exact ⟨⟨x, by omega⟩, by simp [Finset.mem_filter, hx.1, hx.2], rfl⟩
          rw [hbij, Nat.card_Ioc]
        have hs_k1_le : catSPos comp (k + 1) ≤ m := by
          have : catSPos comp (k + 1) ≤ catSPos comp (d - 1) := by
            rcases eq_or_lt_of_le (show k + 1 ≤ d - 1 by omega) with h | h
            · rw [h]
            · exact (catSPos_strictMono comp h (by omega)).le
          have : catSPos comp (d - 1) < catREnd comp 0 := by unfold catREnd; omega
          omega
        have hrk_le : catREnd comp k ≤ m := (hRE_anti 0 k (Nat.zero_le _) hkd).trans hRE0.le
        rw [hcard_Ioc _ _ (catSPos_strictMono comp (by omega) (by omega)).le hs_k1_le,
          hcard_Ioc _ _ (by omega) hrk_le, catSPos_succ comp (by omega), hrEnd_eq]
        omega
      · rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have : catSPos comp (k + 1) ≤ catSPos comp (d - 1) := by
          rcases eq_or_lt_of_le (show k + 1 ≤ d - 1 by omega) with h | h
          · rw [h]
          · exact (catSPos_strictMono comp h (by omega)).le
        have : catSPos comp (d - 1) + 1 ≤ rLo := by
          dsimp only [rLo]; split_ifs <;> [unfold catREnd; skip] <;> omega
        omega
    · have hkeq : k = d - 1 := by omega
      subst hkeq; simp only [hkd, ↓reduceDIte]
      have hfilt : (Finset.univ.filter fun v : Fin (m + 1) =>
          0 < v.val ∧ ((caterpillarTree m d hd hdm comp hsum).parent v).val =
            catSPos comp (d - 1)) =
          (Finset.univ.filter fun v : Fin (m + 1) =>
            catSPos comp (d - 1) < v.val ∧
              v.val ≤ catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv0, hpv⟩
          rw [caterpillarTree_parent] at hpv
          dsimp only [caterpillarParent] at hpv
          simp only [show v.val ≠ 0 by omega, ↓reduceDIte] at hpv
          split_ifs at hpv with h1 h2
          · exfalso
            have hne := catLeft_ne hd comp hv0
            have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
            exact (catSPos_strictMono comp hk_lt (by omega)).ne hpv
          · omega
          · exfalso
            have hne := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ v.isLt)
            have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
            exact (catSPos_strictMono comp hk_lt (by omega)).ne hpv
        · rintro ⟨hlo, hhi⟩
          refine ⟨by omega, ?_⟩
          rw [caterpillarTree_parent]
          dsimp only [caterpillarParent]
          simp only [show v.val ≠ 0 by omega, show ¬ v.val ≤ catSPos comp (d - 1) by omega,
            hhi, ↓reduceDIte]
      rw [hfilt]
      have hbm : catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 ≤ m := by
        have : catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1 ≤ catREnd comp 0 := by
          unfold catREnd; simp only [show d - 1 < 2 * d - 1 by omega, ↓reduceDIte]; omega
        omega
      have hbij : (Finset.univ.filter fun v : Fin (m + 1) =>
          catSPos comp (d - 1) < v.val ∧
            v.val ≤ catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1).card =
          (Finset.Ioc (catSPos comp (d - 1))
            (catSPos comp (d - 1) + comp ⟨d - 1, by omega⟩ + 1)).card := by
        refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ioc] at hv ⊢; exact hv
        · intro v₁ _ v₂ _ h; exact Fin.ext h
        · intro x hx; simp only [Finset.mem_Ioc] at hx
          exact ⟨⟨x, by omega⟩, by simp [Finset.mem_filter, hx.1, hx.2], rfl⟩
      rw [hbij, Nat.card_Ioc]; omega
  -- Step 1: Equal internal vertex sets ⇒ `catSPos c₁ k = catSPos c₂ k` for all `k < d`
  have hint_set : ∀ (comp : Fin (2 * d - 1) → ℕ) (hsum : ∑ i : Fin (2 * d - 1), comp i = m - d),
      ((caterpillarTree m d hd hdm comp hsum).internalVertices.image Fin.val) =
        (Finset.range d).image (catSPos comp) := by
    intro comp hsum
    ext x
    simp only [Finset.mem_image, RootedTreeDFS.mem_internalVertices_iff, Finset.mem_range]
    constructor
    · rintro ⟨u, ⟨v, hv0, hpu⟩, rfl⟩
      rw [caterpillarTree_parent] at hpu
      dsimp only [caterpillarParent] at hpu
      simp only [show v.val ≠ 0 by omega, ↓reduceDIte] at hpu
      split_ifs at hpu with h1 h2
      · have hne := catLeft_ne hd comp hv0
        have hk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        exact ⟨_, by omega, congrArg Fin.val hpu⟩
      · exact ⟨d - 1, by omega, congrArg Fin.val hpu⟩
      · have hne := catRight_ne hd hdm comp hsum (Nat.le_of_lt_succ v.isLt)
        have hk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        exact ⟨_, by omega, congrArg Fin.val hpu⟩
    · rintro ⟨k, hk, rfl⟩
      have hcnt := hchild_cnt comp hsum k hk
      have hpos : 0 < (Finset.univ.filter fun v : Fin (m + 1) =>
          0 < v.val ∧
            ((caterpillarTree m d hd hdm comp hsum).parent v).val = catSPos comp k).card := by
        rw [hcnt]; split_ifs <;> omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have ⟨hv0, hpv⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨(caterpillarTree m d hd hdm comp hsum).parent v, ⟨v, hv0, rfl⟩, hpv⟩
  have himg_eq : (Finset.range d).image (catSPos c₁) = (Finset.range d).image (catSPos c₂) := by
    rw [← hint_set c₁ hs₁, ← hint_set c₂ hs₂, heq]
  have hsPos_eq : ∀ k < d, catSPos c₁ k = catSPos c₂ k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hmem1 : catSPos c₁ k ∈ (Finset.range d).image (catSPos c₂) :=
        himg_eq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hmem1
      have hj_lt := Finset.mem_range.mp hj
      have hmem2 : catSPos c₂ k ∈ (Finset.range d).image (catSPos c₁) :=
        himg_eq.symm ▸ Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hmem2
      have hi_lt := Finset.mem_range.mp hi
      have hge1 : k ≤ j := by
        by_contra hlt; push Not at hlt
        have := ih j hlt (by omega)
        have := catSPos_strictMono c₁ hlt hk.le; omega
      have hge2 : k ≤ i := by
        by_contra hlt; push Not at hlt
        have := ih i hlt (by omega)
        have := catSPos_strictMono c₂ hlt hk.le; omega
      have hle1 : catSPos c₂ k ≤ catSPos c₁ k := by
        rw [← hjk]
        rcases eq_or_lt_of_le hge1 with rfl | hlt
        · exact le_rfl
        · exact (catSPos_strictMono c₂ hlt hj_lt.le).le
      have hle2 : catSPos c₁ k ≤ catSPos c₂ k := by
        rw [← hik]
        rcases eq_or_lt_of_le hge2 with rfl | hlt
        · exact le_rfl
        · exact (catSPos_strictMono c₁ hlt hi_lt.le).le
      omega
  -- Step 2: Recover `c₁ = c₂` pointwise
  funext i
  by_cases hi1 : i.val < d - 1
  · have h1 := catSPos_succ c₁ (k := i.val) (by omega)
    have h2 := catSPos_succ c₂ (k := i.val) (by omega)
    have hs1 := hsPos_eq i.val (by omega)
    have hs2 := hsPos_eq (i.val + 1) (by omega)
    have heq_fin : (⟨i.val, by omega⟩ : Fin (2 * d - 1)) = i := Fin.ext rfl
    rw [heq_fin] at h1 h2; omega
  · by_cases hi2 : i.val = d - 1
    · have h1 := hchild_cnt c₁ hs₁ (d - 1) (by omega)
      have h2 := hchild_cnt c₂ hs₂ (d - 1) (by omega)
      rw [heq, hsPos_eq (d - 1) (by omega)] at h1
      simp only [lt_irrefl, ↓reduceDIte] at h1 h2
      have heq_fin : (⟨d - 1, by omega⟩ : Fin (2 * d - 1)) = i := Fin.ext hi2.symm
      rw [heq_fin] at h1 h2; omega
    · set k := i.val - d
      have hkd : k < d - 1 := by have := i.isLt; omega
      have h1 := hchild_cnt c₁ hs₁ k (by omega)
      have h2 := hchild_cnt c₂ hs₂ k (by omega)
      rw [heq, hsPos_eq k (by omega)] at h1
      simp only [hkd, ↓reduceDIte] at h1 h2
      have ha_eq : c₁ ⟨k, by omega⟩ = c₂ ⟨k, by omega⟩ := by
        have ha1 := catSPos_succ c₁ (k := k) (by omega)
        have ha2 := catSPos_succ c₂ (k := k) (by omega)
        have hs1 := hsPos_eq k (by omega); have hs2 := hsPos_eq (k + 1) (by omega); omega
      have heq_fin : (⟨d + k, by omega⟩ : Fin (2 * d - 1)) = i := Fin.ext (by simp [k]; omega)
      rw [heq_fin] at h1 h2; omega

/-- Stars-and-bars lower bound: there are at least `C(m + d - 2, 2d - 2)` distinct DFS-numbered
trees with `m` edges and `d` internal vertices (`2 ≤ d ≤ m`). -/
theorem card_trees_internal_ge_choose {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m) :
    Nat.choose (m + d - 2) (2 * d - 2) ≤
      Fintype.card {T : RootedTreeDFS m // T.internalVertices.card = d} := by
  classical
  set N := m + d - 2
  set K := 2 * d - 2
  set subsets := (Finset.univ : Finset (Fin N)).powersetCard K
  have hsub_card : subsets.card = Nat.choose N K := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Map each `S ∈ subsets` (sorted `x₀ < x₁ < ... < x_{K-1} < N`) to a weak composition of `m - d`
  let toComp : {S : Finset (Fin N) // S ∈ subsets} → Fin (K + 1) → ℕ := fun S i =>
    let xs : List (Fin N) := S.1.sort (· ≤ ·)
    have hlen : xs.length = K := by
      rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp S.2).2
    if h0 : i.val = 0 then
      (xs[0]'(by rw [hlen]; omega)).val
    else if hK : i.val < K then
      (xs[i.val]'(by rw [hlen]; exact hK)).val - (xs[i.val - 1]'(by rw [hlen]; omega)).val - 1
    else
      N - 1 - (xs[K - 1]'(by rw [hlen]; omega)).val
  have hcomp_sum : ∀ S : {S : Finset (Fin N) // S ∈ subsets},
      ∑ i : Fin (K + 1), toComp S i = m - d := by
    intro S
    set xs : List (Fin N) := S.1.sort (· ≤ ·)
    have hlen : xs.length = K := by
      rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp S.2).2
    have hsort : xs.Pairwise (· < ·) := S.1.pairwise_sort (· ≤ ·) |> fun h => by
      have hnd := List.nodup_iff_pairwise_ne.mp (S.1.sort_nodup (· ≤ ·))
      rw [List.pairwise_iff_getElem] at h hnd ⊢
      intro a b ha hb hab
      have hle := h a b ha hb hab
      have hne := hnd a b ha hb hab
      exact lt_of_le_of_ne hle hne
    have hstrict : ∀ j (hj : j + 1 < K),
        (xs[j]'(by rw [hlen]; omega)).val < (xs[j + 1]'(by rw [hlen]; omega)).val := fun j hj => by
      rw [List.pairwise_iff_getElem] at hsort
      exact hsort j (j + 1) (by rw [hlen]; omega) (by rw [hlen]; omega) (by omega)
    have hpref : ∀ t (ht : t < K),
        (∑ i ∈ Finset.range (t + 1), if hi : i < K + 1 then toComp S ⟨i, hi⟩ else 0) + t =
          (xs[t]'(by rw [hlen]; exact ht)).val := by
      intro t; induction t with
      | zero =>
        intro ht; simp [toComp, xs]
      | succ t ih =>
        intro ht
        rw [Finset.sum_range_succ]
        simp only [show t + 1 < K + 1 by omega, ↓reduceDIte]
        have hih := ih (by omega)
        have hst := hstrict t ht
        have hstep : toComp S ⟨t + 1, by omega⟩ =
            (xs[t + 1]'(by rw [hlen]; exact ht)).val -
              (xs[t]'(by rw [hlen]; omega)).val - 1 := by
          dsimp only [toComp, xs]
          simp only [Nat.succ_ne_zero, ht, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hstep]
        omega
    have hcongr : ∑ x : Fin (K + 1), toComp S x =
        ∑ i ∈ Finset.range (K + 1), if hi : i < K + 1 then toComp S ⟨i, hi⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]; congr 1; funext x; simp [x.isLt]
    rw [hcongr, Finset.sum_range_succ]
    simp only [Nat.lt_succ_self K, ↓reduceDIte]
    have hlast := hpref (K - 1) (by omega)
    rw [show K - 1 + 1 = K by omega] at hlast
    have hlt_N := (xs[K - 1]'(by rw [hlen]; omega)).isLt
    have htop : toComp S ⟨K, Nat.lt_succ_self K⟩ =
        N - 1 - (xs[K - 1]'(by rw [hlen]; omega)).val := by
      dsimp only [toComp, xs]
      simp only [show K ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
    rw [htop]
    omega
  have hcomp_inj : Function.Injective toComp := by
    intro S₁ S₂ heq
    apply Subtype.ext
    set xs₁ := S₁.1.sort (· ≤ ·)
    set xs₂ := S₂.1.sort (· ≤ ·)
    have hlen1 : xs₁.length = K := by
      rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp S₁.2).2
    have hlen2 : xs₂.length = K := by
      rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp S₂.2).2
    have hxs_eq : ∀ t (ht : t < K),
        (xs₁[t]'(by rw [hlen1]; exact ht)).val = (xs₂[t]'(by rw [hlen2]; exact ht)).val := by
      intro t; induction t with
      | zero =>
        intro ht
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [toComp] at h0
        simp only [↓reduceDIte] at h0
        exact h0
      | succ t ih =>
        intro ht
        have ht' := congrFun heq ⟨t + 1, by omega⟩
        dsimp only [toComp] at ht'
        simp only [Nat.succ_ne_zero, ht, ↓reduceDIte, Nat.add_sub_cancel] at ht'
        have hprev := ih (by omega)
        have hstrict1 : (xs₁[t]'(by rw [hlen1]; omega)).val <
            (xs₁[t + 1]'(by rw [hlen1]; exact ht)).val := by
          have hs := S₁.1.pairwise_sort (· ≤ ·)
          have hnd := List.nodup_iff_pairwise_ne.mp (S₁.1.sort_nodup (· ≤ ·))
          rw [List.pairwise_iff_getElem] at hs hnd
          exact lt_of_le_of_ne
            (hs t (t + 1) (by rw [hlen1]; omega) (by rw [hlen1]; exact ht) (by omega))
            (Fin.val_ne_of_ne
              (hnd t (t + 1) (by rw [hlen1]; omega) (by rw [hlen1]; exact ht) (by omega)))
        have hstrict2 : (xs₂[t]'(by rw [hlen2]; omega)).val <
            (xs₂[t + 1]'(by rw [hlen2]; exact ht)).val := by
          have hs := S₂.1.pairwise_sort (· ≤ ·)
          have hnd := List.nodup_iff_pairwise_ne.mp (S₂.1.sort_nodup (· ≤ ·))
          rw [List.pairwise_iff_getElem] at hs hnd
          exact lt_of_le_of_ne
            (hs t (t + 1) (by rw [hlen2]; omega) (by rw [hlen2]; exact ht) (by omega))
            (Fin.val_ne_of_ne
              (hnd t (t + 1) (by rw [hlen2]; omega) (by rw [hlen2]; exact ht) (by omega)))
        dsimp only [xs₁, xs₂] at hprev hstrict1 hstrict2 ⊢
        omega
    have hlist_eq : xs₁ = xs₂ := by
      apply List.ext_getElem (by omega)
      intro t ht1 ht2; exact Fin.ext (hxs_eq t (by omega))
    ext x
    dsimp only [xs₁, xs₂] at hlist_eq
    rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), hlist_eq]
  have hK1 : K + 1 = 2 * d - 1 := by omega
  let toTree : {S : Finset (Fin N) // S ∈ subsets} →
      {T : RootedTreeDFS m // T.internalVertices.card = d} := fun S =>
    let comp' : Fin (2 * d - 1) → ℕ := fun i => toComp S ⟨i.val, by omega⟩
    have hs' : ∑ i : Fin (2 * d - 1), comp' i = m - d := by
      have := hcomp_sum S
      rw [← this]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    ⟨caterpillarTree m d hd hdm comp' hs',
      caterpillarTree_internalVertices_card m d hd hdm comp' hs'⟩
  have htree_inj : Function.Injective toTree := by
    intro S₁ S₂ h
    have hT := congrArg Subtype.val h
    have hce := caterpillarTree_injective m d hd hdm _ _ hT
    apply hcomp_inj; funext i
    have hi := congrFun hce ⟨i.val, by omega⟩
    exact hi
  have hcard_le := Fintype.card_le_of_injective toTree htree_inj
  rw [Fintype.card_coe, hsub_card] at hcard_le
  exact hcard_le

/-- **Disproof of literal Lemma 4 (`lemma:ultra_succinct_tree`, `main.tex:187-190`)**:
No injective binary encoding of DFS-numbered rooted trees with `m` edges and `d` internal vertices
can achieve `d log₂(m / d) + O(d) + o(m)` bits (the true leading term is `2 d log₂(m / d)`). -/
theorem lemma_ultra_succinct_tree_literal_disproof :
    ¬ (∃ (C : ℝ) (g : ℕ → ℝ),
        (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → g m ≤ ε * (m : ℝ)) ∧
        ∀ (m d : ℕ), 1 ≤ d → d ≤ m →
          ∃ enc : {T : RootedTreeDFS m // T.internalVertices.card = d} → List Bool,
            Function.Injective enc ∧
            ∀ T, ((enc T).length : ℝ) ≤
              (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) + C * (d : ℝ) + g m) := by
  classical
  rintro ⟨C, g, hg_sub, henc⟩
  -- Pick integer `k ≥ max 4 (⌈C⌉ + 12)` and ratio `K = 2 ^ k`
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max C 0 + 12)
  set k := max k₀ 4
  set K := 2 ^ k
  have hk_ge4 : 4 ≤ k := le_max_right _ _
  have hK_ge16 : 16 ≤ K :=
    le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hk_ge4)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨M₀, hM₀⟩ := hg_sub (1 / (K : ℝ)) (by positivity)
  set d := max M₀ (k + 20)
  set m := K * d
  have hd_ge2 : 2 ≤ d := by omega
  have hdm : d ≤ m := Nat.le_mul_of_pos_left d (by omega)
  have hm_ge : M₀ ≤ m := (le_max_left M₀ (k + 20)).trans hdm
  have hgm : g m ≤ (1 / (K : ℝ)) * (m : ℝ) := hM₀ m hm_ge
  have hgm_d : g m ≤ (d : ℝ) := by
    have hm_eq : (m : ℝ) = (K : ℝ) * (d : ℝ) := by exact_mod_cast (rfl : m = K * d)
    rw [hm_eq] at hgm
    have : (1 / (K : ℝ)) * ((K : ℝ) * (d : ℝ)) = (d : ℝ) := by field_simp [hK_pos.ne']
    linarith
  obtain ⟨enc, hinj, hlen⟩ := henc m d (by omega) hdm
  -- Upper bound `B = ⌊d * k + C * d + d⌋`: every codeword has length `≤ B`
  set B_R : ℝ := (d : ℝ) * (k : ℝ) + C * (d : ℝ) + (d : ℝ)
  have hlogK : Real.logb 2 ((m : ℝ) / (d : ℝ)) = (k : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hm_eq : (m : ℝ) = (K : ℝ) * (d : ℝ) := by exact_mod_cast (rfl : m = K * d)
    rw [hm_eq, mul_div_cancel_right₀ _ hd_pos.ne']
    have hKR : (K : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast (rfl : K = 2 ^ k)
    rw [hKR, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlen_le_BR : ∀ T, ((enc T).length : ℝ) ≤ B_R := fun T => by
    have h1 := hlen T; rw [hlogK] at h1; linarith
  -- There is a finite `L_max : ℕ` with `(L_max : ℝ) ≤ B_R` and `∀ T, (enc T).length ≤ L_max`
  set L_max := Nat.floor (max B_R 0)
  have hB_nn : 0 ≤ B_R := by
    -- Wait: `T` is inhabited since `Nat.choose (m + d - 2) (2 * d - 2) ≥ 1`!
    have hpos : 0 < Fintype.card {T : RootedTreeDFS m // T.internalVertices.card = d} :=
      lt_of_lt_of_le (Nat.choose_pos (by omega)) (card_trees_internal_ge_choose hd_ge2 hdm)
    obtain ⟨T₀⟩ := Fintype.card_pos_iff.mp hpos
    exact (Nat.cast_nonneg _).trans (hlen_le_BR T₀)
  have hLmax_le : (L_max : ℝ) ≤ B_R := by
    dsimp only [L_max]; rw [max_eq_left hB_nn]; exact Nat.floor_le hB_nn
  have hlen_nat : ∀ T, (enc T).length ≤ L_max := fun T => by
    dsimp only [L_max]; rw [max_eq_left hB_nn]; exact Nat.le_floor (hlen_le_BR T)
  -- Pigeonhole: injective map into `{l : List Bool // l.length ≤ L_max}` has `< 2^(L_max+1)` elems
  have hcard_lt : Fintype.card {T : RootedTreeDFS m // T.internalVertices.card = d} <
      2 ^ (L_max + 1) := by
    let encodeToNat : List Bool → ℕ := fun l => 2 ^ l.length + readBits l 0 l.length
    have hcode_inj : Function.Injective encodeToNat := by
      intro l₁ l₂ heq
      dsimp only [encodeToNat] at heq
      have hr1 := readBits_lt_two_pow l₁ 0 l₁.length
      have hr2 := readBits_lt_two_pow l₂ 0 l₂.length
      have hlen_eq : l₁.length = l₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : 2 ^ (l₁.length + 1) ≤ 2 ^ l₂.length := Nat.pow_le_pow_right (by norm_num) h
          rw [Nat.pow_succ] at this; omega
        · have : 2 ^ (l₂.length + 1) ≤ 2 ^ l₁.length := Nat.pow_le_pow_right (by norm_num) h
          rw [Nat.pow_succ] at this; omega
      have hread_eq : readBits l₁ 0 l₁.length = readBits l₂ 0 l₂.length := by
        rw [hlen_eq] at heq ⊢; omega
      apply List.ext_getElem hlen_eq
      intro i hi1 hi2
      have hbit : ∀ (l : List Bool) (i : ℕ) (hi : i < l.length),
          (readBits l 0 l.length / 2 ^ i) % 2 = if l[i]'hi then 1 else 0 := by
        intro l i hi
        have hb : ∀ (off len : ℕ) (hle : off + len ≤ l.length) (j : ℕ) (hj : j < len),
            (readBits l off len / 2 ^ j) % 2 = if l[off + j]'(by omega) then 1 else 0 := by
          intro off len; induction len generalizing off with
          | zero => intro _ j hj; omega
          | succ len ih =>
            intro hle j hj
            rw [readBits_succ]
            cases j with
            | zero =>
              simp only [pow_zero, Nat.div_one, Nat.add_zero]
              have hget : l[off]?.getD false = l[off]'(by omega) := by
                rw [List.getElem?_eq_getElem (by omega)]; rfl
              rw [hget]; cases l[off]'(by omega) <;> simp
            | succ j =>
              rw [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
              have hdiv2 : ((if l[off]?.getD false then 1 else 0) +
                  2 * readBits l (off + 1) len) / 2 = readBits l (off + 1) len := by
                cases l[off]?.getD false
                · simp
                · simp only [↓reduceIte]; omega
              rw [hdiv2, ih (off + 1) (by omega) j (by omega)]
              have hidx : off + 1 + j = off + (j + 1) := by omega
              simp only [hidx]
        simpa only [Nat.zero_add] using hb 0 l.length (by simp) i hi
      have h1 := hbit l₁ i hi1; have h2 := hbit l₂ i hi2
      rw [hread_eq] at h1
      cases hL1 : l₁[i]'hi1 <;> cases hL2 : l₂[i]'hi2 <;> simp_all
    let fFin : {T : RootedTreeDFS m // T.internalVertices.card = d} → Fin (2 ^ (L_max + 1)) :=
      fun T => ⟨encodeToNat (enc T), by
        dsimp only [encodeToNat]
        have h1 := readBits_lt_two_pow (enc T) 0 (enc T).length
        have h2 : 2 ^ (enc T).length ≤ 2 ^ L_max :=
          Nat.pow_le_pow_right (by norm_num) (hlen_nat T)
        rw [Nat.pow_succ]; omega⟩
    have hfFin_inj : Function.Injective fFin := fun T₁ T₂ h =>
      hinj (hcode_inj (congrArg Fin.val h))
    -- Note `0` is never hit by `encodeToNat` (`≥ 1`), so strictly `< 2 ^ (L_max + 1)`
    have hnot0 : ∀ T, fFin T ≠ 0 := fun T h => by
      have hv := congrArg Fin.val h
      dsimp only [fFin, encodeToNat] at hv
      simp only [Fin.val_zero] at hv
      have : 1 ≤ 2 ^ (enc T).length := Nat.one_le_two_pow
      omega
    let gFin : {T : RootedTreeDFS m // T.internalVertices.card = d} → Fin (2 ^ (L_max + 1) - 1) :=
      fun T => ⟨(fFin T).val - 1, by
        have := (fFin T).isLt
        have hne := hnot0 T
        have hpos : 0 < (fFin T).val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        omega⟩
    have hgFin_inj : Function.Injective gFin := fun T₁ T₂ h => by
      apply hfFin_inj; apply Fin.ext
      have hv := congrArg Fin.val h; dsimp only [gFin] at hv
      have h1 : 0 < (fFin T₁).val := Nat.pos_of_ne_zero (fun h0 => hnot0 T₁ (Fin.ext h0))
      have h2 : 0 < (fFin T₂).val := Nat.pos_of_ne_zero (fun h0 => hnot0 T₂ (Fin.ext h0))
      omega
    have hle := Fintype.card_le_of_injective gFin hgFin_inj
    rw [Fintype.card_fin] at hle
    have : 1 ≤ 2 ^ (L_max + 1) := Nat.one_le_two_pow
    omega
  -- Lower bound `C(m + d - 2, 2d - 2) ≥ (K / 2) ^ (2d - 2) = 2 ^ ((2d - 2) * (k - 1))`
  have hch_ge : 2 ^ ((2 * d - 2) * (k - 1)) ≤ Nat.choose (m + d - 2) (2 * d - 2) := by
    have hdiv_ge : 2 ^ (k - 1) ≤ (m + d - 2) / (2 * d - 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hK2 : 2 ^ (k - 1) * 2 = K := by
        dsimp only [K]; rw [← Nat.pow_succ, show (k - 1).succ = k by omega]
      have h1 : 2 ^ (k - 1) * (2 * d - 2) ≤ 2 ^ (k - 1) * (2 * d) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ (k - 1) * (2 * d) = K * d := by rw [← Nat.mul_assoc, hK2]
      omega
    -- Elementary lower bound `(N / r) ^ r ≤ Nat.choose N r`
    have hpow_le : ∀ N r : ℕ, r ≤ N → (N / r) ^ r ≤ Nat.choose N r := by
      intro N r hr
      by_cases hr0 : r = 0
      · subst hr0; simp
      have hfac : ∀ j < r, (N / r) * (r - j) ≤ N - j := fun j hj => by
        have h1 : (N / r) * r ≤ N := Nat.div_mul_le_self N r
        have h2 : j ≤ (N / r) * j := Nat.le_mul_of_pos_left j
          (Nat.div_pos hr (Nat.pos_of_ne_zero hr0))
        have h3 : (N / r) * (r - j) + (N / r) * j = (N / r) * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj.le]
        omega
      have hprod : (N / r) ^ r * Nat.factorial r ≤ N.descFactorial r := by
        rw [Nat.descFactorial_eq_prod_range]
        have hfac_prod : Nat.factorial r = ∏ j ∈ Finset.range r, (r - j) := by
          clear hfac hr hr0
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.factorial_succ, ih, Finset.prod_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; ring
        rw [hfac_prod, show (N / r) ^ r = ∏ _j ∈ Finset.range r, (N / r) by
          simp [Finset.prod_const], ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun j hj => hfac j (Finset.mem_range.mp hj)
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm (Nat.factorial r)] at hprod
      exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos r)
    have h1 := hpow_le (m + d - 2) (2 * d - 2) (by omega)
    have h2 : (2 ^ (k - 1)) ^ (2 * d - 2) ≤ ((m + d - 2) / (2 * d - 2)) ^ (2 * d - 2) :=
      Nat.pow_le_pow_left hdiv_ge _
    rw [← Nat.pow_mul, Nat.mul_comm (k - 1)] at h2
    exact h2.trans h1
  have hpow_lt : 2 ^ ((2 * d - 2) * (k - 1)) < 2 ^ (L_max + 1) :=
    lt_of_le_of_lt (hch_ge.trans (card_trees_internal_ge_choose hd_ge2 hdm)) hcard_lt
  have hexp_lt : (2 * d - 2) * (k - 1) < L_max + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have hexp_R : ((2 * d - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) < B_R + 1 := by
    have : (((2 * d - 2) * (k - 1) : ℕ) : ℝ) < (L_max : ℝ) + 1 := by exact_mod_cast hexp_lt
    push_cast at this; linarith
  have hcast1 : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
    have : 2 ≤ 2 * d := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hcast2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : 1 ≤ k := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hcast1, hcast2] at hexp_R
  have hk_gt : C + 12 < (k : ℝ) := by
    have h1 : C + 12 ≤ max C 0 + 12 := by linarith [le_max_left C 0]
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 4
    linarith
  have hd_R : (k : ℝ) + 20 ≤ (d : ℝ) := by exact_mod_cast (le_max_right M₀ (k + 20))
  have hk_R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  dsimp only [B_R] at hexp_R
  nlinarith only [hexp_R, hk_gt, hd_R, hk_R]

/-- Unconditional non-vacuity witness for `{T : RootedTreeDFS m // T.internalVertices.card = d}`:
at `m = 10, d = 3`, there are at least `C(11, 4) = 330` distinct DFS-numbered trees with 10 edges
and 3 internal vertices, exhibiting two distinct concrete caterpillar trees. -/
theorem caterpillarTree_nonvacuous_witness :
    ∃ T₁ T₂ : {T : RootedTreeDFS 10 // T.internalVertices.card = 3},
      T₁ ≠ T₂ ∧ 330 ≤ Fintype.card {T : RootedTreeDFS 10 // T.internalVertices.card = 3} := by
  let c₁ : Fin 5 → ℕ := ![7, 0, 0, 0, 0]
  let c₂ : Fin 5 → ℕ := ![0, 7, 0, 0, 0]
  have hs₁ : ∑ i : Fin 5, c₁ i = 10 - 3 := by decide
  have hs₂ : ∑ i : Fin 5, c₂ i = 10 - 3 := by decide
  refine ⟨⟨caterpillarTree 10 3 (by norm_num) (by norm_num) c₁ hs₁,
      caterpillarTree_internalVertices_card 10 3 (by norm_num) (by norm_num) c₁ hs₁⟩,
    ⟨caterpillarTree 10 3 (by norm_num) (by norm_num) c₂ hs₂,
      caterpillarTree_internalVertices_card 10 3 (by norm_num) (by norm_num) c₂ hs₂⟩,
    ?_, ?_⟩
  · intro heq
    have hc := caterpillarTree_injective 10 3 (by norm_num) (by norm_num) hs₁ hs₂
      (congrArg Subtype.val heq)
    have h0 := congrFun hc 0
    simp [c₁, c₂] at h0
  · have h := card_trees_internal_ge_choose (m := 10) (d := 3) (by norm_num) (by norm_num)
    exact le_trans (by decide : 330 ≤ Nat.choose (10 + 3 - 2) (2 * 3 - 2)) h

end Papers.arxiv_1811_01248
