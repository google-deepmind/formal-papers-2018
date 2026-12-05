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

public import Papers.arxiv_1811_01248.InducedSubtree
import Papers.arxiv_1811_01248.SuccinctBitVectorSparseQueryCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset-Restricted Tree Compression and Important-Vertex Transformation (Lemma 8)

This module formalizes the important-vertex tree transformation (`importantTransform`,
`main.tex:331`) and proves Lemma 8 (`lemma_tree_compression`, `main.tex:308-311`) of Dmitry
Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), with
exact leading constant `2`: `2 |W| log₂((m + 1) / |W|) + O(|W|) + o(m)` bits and universal constant
Word-RAM time for both `v ∈ W` membership and `parent(v)` for `v ∈ W`.

## Main definitions

* `Papers.arxiv_1811_01248.importantVertices`, `Papers.arxiv_1811_01248.importantTransform`:
  the paper's important-vertex tree transformation (`≤ |W| + 1` internal vertices, preserving
  DFS preorder and `parent` on `W`).
* `Papers.arxiv_1811_01248.treeCompSkeleton`, `Papers.arxiv_1811_01248.encodeTreeComp`:
  encoding of `(T, W)` on skeleton `S = {0} ∪ W ∪ T.parent '' W` (`|W| ≤ |S| ≤ 2 |W| + 1`).
* `Papers.arxiv_1811_01248.treeCompMemExpr`, `Papers.arxiv_1811_01248.treeCompParentExpr`:
  fixed `O(1)` Word-RAM expressions answering `v ∈ W` and `parent(v)` (`v ∈ W`).

## Main results

* `Papers.arxiv_1811_01248.importantTransform_spec`: `importantTransform T W` preserves `parent`
  on `W` and has at most `|W| + 1` internal vertices.
* `Papers.arxiv_1811_01248.lemma_tree_compression_explicit`: explicit non-asymptotic space
  (`2 |W| log₂((m + 1) / |W|) + C_w · |W| + ultraTreeOverhead m` bits) and `O(1)` Word-RAM
  `memW` / `parent` theorem.
* `Papers.arxiv_1811_01248.lemma_tree_compression`: Lemma 8 (`lemma:tree_compression`,
  `main.tex:308-311`).
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Paper's important-vertex transformation (`main.tex:331`) -/

/-- Important vertices of `T` with respect to `W` (`main.tex:331`): the root `0` and every vertex
that has a child in `W` (`T.parent '' W`). -/
def importantVertices {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    Finset (Fin (m + 1)) :=
  insert 0 (W.image T.parent)

private noncomputable def strictImpAncs {m : ℕ} (T : RootedTreeDFS m)
    (W : Finset (Fin (m + 1))) (u : Fin (m + 1)) : Finset (Fin (m + 1)) := by
  classical
  exact (importantVertices T W).filter fun a => a.val < u.val ∧ T.isAncestor a u

private theorem mem_strictImpAncs_iff {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1)))
    {u a : Fin (m + 1)} :
    a ∈ strictImpAncs T W u ↔ a ∈ importantVertices T W ∧ a.val < u.val ∧ T.isAncestor a u := by
  classical
  simp [strictImpAncs]

private theorem strictImpAncs_nonempty {m : ℕ} (T : RootedTreeDFS m)
    (W : Finset (Fin (m + 1))) {u : Fin (m + 1)} (hu : 0 < u.val) :
    (strictImpAncs T W u).Nonempty :=
  ⟨0, mem_strictImpAncs_iff T W |>.mpr ⟨Finset.mem_insert_self 0 _, hu, T.zero_isAncestor u⟩⟩

/-- Important-vertex tree transformation (`main.tex:331`): maps every non-root vertex `u` to its
nearest strict ancestor in `importantVertices T W`, preserving DFS preorder and `parent` on `W`. -/
noncomputable def importantTransform {m : ℕ} (T : RootedTreeDFS m)
    (W : Finset (Fin (m + 1))) : RootedTreeDFS m where
  parent u :=
    if hu : 0 < u.val then
      (strictImpAncs T W u).max' (strictImpAncs_nonempty T W hu)
    else 0
  parent_zero := by simp
  parent_lt u hu := by
    simp only [hu, ↓reduceDIte]
    exact ((mem_strictImpAncs_iff T W).mp
      (Finset.max'_mem _ (strictImpAncs_nonempty T W hu))).2.1
  dfs_order a b hab hpb_a := by
    have hb_pos : 0 < b.val := by omega
    simp only [hb_pos, ↓reduceDIte] at hpb_a ⊢
    by_cases ha0 : a.val = 0
    · omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      simp only [ha_pos, ↓reduceDIte]
      set pb := (strictImpAncs T W b).max' (strictImpAncs_nonempty T W hb_pos)
      have hpb_mem := (mem_strictImpAncs_iff T W).mp
        (Finset.max'_mem _ (strictImpAncs_nonempty T W hb_pos))
      have hpb_anc_a : T.isAncestor pb a :=
        T.isAncestor_of_between hpb_mem.2.2 hpb_a.le hab.le
      have hpb_in_a : pb ∈ strictImpAncs T W a :=
        (mem_strictImpAncs_iff T W).mpr ⟨hpb_mem.1, hpb_a, hpb_anc_a⟩
      exact Finset.le_max' _ pb hpb_in_a

/-- Specification of `importantTransform T W` (`main.tex:331`): at most `|W| + 1` internal vertices,
and `(importantTransform T W).parent v = T.parent v` for every `v ∈ W`. -/
theorem importantTransform_spec {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    (importantTransform T W).internalVertices.card ≤ W.card + 1 ∧
    (∀ v ∈ W, (importantTransform T W).parent v = T.parent v) := by
  refine ⟨?_, ?_⟩
  · have hsub : (importantTransform T W).internalVertices ⊆ importantVertices T W := by
      intro u hu
      obtain ⟨v, hv_pos, hv_eq⟩ := ((importantTransform T W).mem_internalVertices_iff u).mp hu
      have hpar : (importantTransform T W).parent v =
          (strictImpAncs T W v).max' (strictImpAncs_nonempty T W hv_pos) := by
        change (if hv : 0 < v.val then _ else 0) = _
        simp only [hv_pos, ↓reduceDIte]
      rw [← hv_eq, hpar]
      exact ((mem_strictImpAncs_iff T W).mp
        (Finset.max'_mem _ (strictImpAncs_nonempty T W hv_pos))).1
    calc (importantTransform T W).internalVertices.card
        ≤ (importantVertices T W).card := Finset.card_le_card hsub
      _ ≤ (W.image T.parent).card + 1 := Finset.card_insert_le _ _
      _ ≤ W.card + 1 := by have := Finset.card_image_le (s := W) (f := T.parent); omega
  · intro v hv
    by_cases hv0 : v.val = 0
    · have : v = 0 := Fin.ext hv0; rw [this, (importantTransform T W).parent_zero, T.parent_zero]
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
      have hpar : (importantTransform T W).parent v =
          (strictImpAncs T W v).max' (strictImpAncs_nonempty T W hv_pos) := by
        change (if hv : 0 < v.val then _ else 0) = _
        simp only [hv_pos, ↓reduceDIte]
      rw [hpar]
      set a := (strictImpAncs T W v).max' (strictImpAncs_nonempty T W hv_pos)
      have ha_mem := (mem_strictImpAncs_iff T W).mp
        (Finset.max'_mem _ (strictImpAncs_nonempty T W hv_pos))
      have hpv_in : T.parent v ∈ strictImpAncs T W v :=
        (mem_strictImpAncs_iff T W).mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem T.parent hv),
            T.parent_lt v hv_pos, T.isAncestor_parent v⟩
      have hle1 : (T.parent v).val ≤ a.val := Finset.le_max' _ (T.parent v) hpv_in
      have hle2 : a.val ≤ (T.parent v).val :=
        T.val_le_of_isAncestor (T.isAncestor_parent_of_lt ha_mem.2.2 ha_mem.2.1)
      exact Fin.ext (le_antisymm hle2 hle1)

/-! ## Exact constant-2 skeleton encoding and `O(1)` Word-RAM queries (Lemma 8) -/

/-- Skeleton `S = {0} ∪ W ∪ T.parent '' W` (`|W| ≤ |S| ≤ 2 |W| + 1`, `0 ∈ S`). -/
def treeCompSkeleton {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    Finset (Fin (m + 1)) :=
  insert 0 (W ∪ W.image T.parent)

theorem zero_mem_treeCompSkeleton {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    (0 : Fin (m + 1)) ∈ treeCompSkeleton T W :=
  Finset.mem_insert_self 0 _

theorem subset_treeCompSkeleton {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    W ⊆ treeCompSkeleton T W :=
  Finset.subset_union_left.trans (Finset.subset_insert 0 _)

theorem parent_mem_treeCompSkeleton {m : ℕ} (T : RootedTreeDFS m) {W : Finset (Fin (m + 1))}
    {v : Fin (m + 1)} (hv : v ∈ W) :
    T.parent v ∈ treeCompSkeleton T W :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem T.parent hv))

theorem card_treeCompSkeleton_bounds {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    W.card ≤ (treeCompSkeleton T W).card ∧
    (treeCompSkeleton T W).card ≤ 2 * W.card + 1 ∧
    (treeCompSkeleton T W).card ≤ m + 1 := by
  have h1 : W.card ≤ (treeCompSkeleton T W).card :=
    Finset.card_le_card (subset_treeCompSkeleton T W)
  have h2 : (treeCompSkeleton T W).card ≤ 2 * W.card + 1 := by
    unfold treeCompSkeleton
    have ha := Finset.card_insert_le (0 : Fin (m + 1)) (W ∪ W.image T.parent)
    have hb := Finset.card_union_le W (W.image T.parent)
    have hc := Finset.card_image_le (s := W) (f := T.parent)
    omega
  have h3 : (treeCompSkeleton T W).card ≤ m + 1 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact ⟨h1, h2, h3⟩

/-- Register `200`: regime tag (`0` small, `1` large). -/
@[expose] def regTCTag : ℕ := 200
/-- Register `201`: body base `base + 1`. -/
@[expose] def regTCBase : ℕ := 201
/-- Register `202`: small-regime entry width / large-regime header width. -/
@[expose] def regTCW : ℕ := 202
/-- Register `203`: header array bit-offset. -/
@[expose] def regTCHdr : ℕ := 203
/-- Register `204`: payload body bit-offset. -/
@[expose] def regTCBody : ℕ := 204
/-- Register `205`: saved query vertex `v`. -/
@[expose] def regTCV : ℕ := 205
/-- Register `206`: skeleton partial-rank result `r`. -/
@[expose] def regTCR : ℕ := 206

/-- Read word `idx` from the 5-word Lemma 8 header. -/
@[expose] def eTCHdr (idx : ℕ) : RamExpr :=
  eReadArr (.var regTCHdr) (.const idx) (.var regTCW)

/-- Fixed `O(1)` Word-RAM expression deciding `v ∈ W` (`1` if `v ∈ W`, `0` otherwise) on
`encodeTreeComp T W` (`regDenseBase = base`, `regDenseHb = denseHb (2 * (m + 1))`,
`regDenseArg = v`). -/
@[expose] def treeCompMemExpr : RamExpr :=
  RamExpr.letIn regTCTag (.readBits (.var regDenseBase) (.const 1))
  (RamExpr.letIn regTCBase (eAdd (.var regDenseBase) (.const 1))
    (.ite (.eq (.var regTCTag) (.const 0))
      (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.const 27))
        (eMod (eReadArr (eAdd (.var regTCBase) (.const 27)) (.var regDenseArg) (.var regTCW))
          (.const 2)))
      (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.var regDenseHb))
      (RamExpr.letIn regTCHdr (eAdd (.var regTCBase) (.var regDenseHb))
      (RamExpr.letIn regTCBody (eAdd (.var regTCHdr) (eMul (.const 5) (.var regTCW)))
      (RamExpr.letIn regTCV (.var regDenseArg)
      (RamExpr.letIn regTCR
        (callDense densePartialRankExpr (eAdd (.var regTCBody) (eTCHdr 2)) (eTCHdr 0) (.var regTCV))
        (.ite (.eq (.var regTCR) (.const 0)) (.const 0)
          (.readBits
            (eAdd (eAdd (.var regTCBody) (eTCHdr 3)) (eSub (.var regTCR) (.const 1)))
            (.const 1))))))))))

/-- Non-root dispatch body of `treeCompParentExpr`. -/
@[expose] def treeCompParentBody : RamExpr :=
  RamExpr.letIn regTCTag (.readBits (.var regDenseBase) (.const 1))
  (RamExpr.letIn regTCBase (eAdd (.var regDenseBase) (.const 1))
    (.ite (.eq (.var regTCTag) (.const 0))
      (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.const 27))
        (eDiv (eReadArr (eAdd (.var regTCBase) (.const 27)) (.var regDenseArg) (.var regTCW))
          (.const 2)))
      (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.var regDenseHb))
      (RamExpr.letIn regTCHdr (eAdd (.var regTCBase) (.var regDenseHb))
      (RamExpr.letIn regTCBody (eAdd (.var regTCHdr) (eMul (.const 5) (.var regTCW)))
      (RamExpr.letIn regTCV (.var regDenseArg)
      (RamExpr.letIn regTCR
        (callDense densePartialRankExpr (eAdd (.var regTCBody) (eTCHdr 2)) (eTCHdr 0) (.var regTCV))
        (callDense denseSelectExpr (eAdd (.var regTCBody) (eTCHdr 2)) (eTCHdr 0)
          (eAdd
            (callDense treeParentExpr (eAdd (.var regTCBody) (eTCHdr 4)) (eTCHdr 1)
              (eSub (.var regTCR) (.const 1)))
            (.const 1))))))))))

/-- Fixed `O(1)` Word-RAM expression computing `(T.parent v).val` for `v ∈ W` on
`encodeTreeComp T W` (`regDenseBase = base`, `regDenseHb = denseHb (2 * (m + 1))`,
`regDenseArg = v`). -/
@[expose] def treeCompParentExpr : RamExpr :=
  .ite (.eq (.var regDenseArg) (.const 0)) (.const 0) treeCompParentBody

/-- Unified 1-bit-tagged encoding of `(T, W)` achieving `2 |W| log₂((m + 1) / |W|) + O(|W|) + o(m)`
bits with exact `O(1)` Word-RAM `memW` and `parent` (`v ∈ W`). -/
noncomputable def encodeTreeComp {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))) :
    List Bool :=
  if Nat.log 2 (m + 1) < denseThresholdL then
    let wEnt := Nat.log 2 (m + 1) + 2
    encodeNat 1 0 ++ encodeNat 27 wEnt ++
      encodeArray wEnt ((List.range (m + 1)).map fun v =>
        if hv : v < m + 1 then
          (if (⟨v, hv⟩ : Fin (m + 1)) ∈ W then 1 else 0) + 2 * (T.parent ⟨v, hv⟩).val
        else 0)
  else
    let S := treeCompSkeleton T W
    let h0 := zero_mem_treeCompSkeleton T W
    let E := finsetIndicator S
    let cE := encodeDense (m + 1) E
    let isW : List ℕ := (List.range S.card).map fun i =>
      if h : i < S.card then
        if (⟨selPos E (i + 1), selPos_lt E (by omega)
            (by rw [popcount_finsetIndicator]; omega)⟩ : Fin (m + 1)) ∈ W then 1
        else 0
      else 0
    let cW := encodeArray 1 isW
    let cSub := encodeSuccinctTree (inducedSubtree T S h0)
    let payLen := cE.length + cW.length + cSub.length
    let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
    let hdr : List ℕ := [denseHb (m + 1), denseHb (2 * S.card), 0, cE.length, cE.length + cW.length]
    encodeNat 1 1 ++ encodeNat (denseHb (2 * (m + 1))) wHdr ++ encodeArray wHdr hdr ++
      cE ++ cW ++ cSub

/-- Universal non-asymptotic version of Lemma 8 (`lemma:tree_compression`, `main.tex:308-311`):
for any tree `T : RootedTreeDFS m` and nonempty subset `W ⊆ Fin (m + 1)` (`1 ≤ |W|`),
`encodeTreeComp T W` occupies at most
`2 |W| log₂((m + 1) / |W|) + 800000010 |W| + 2 * ultraTreeOverhead m` bits and answers both `v ∈ W`
and `parent(v)` (`v ∈ W`) in universal constant Word-RAM time. -/
theorem lemma_tree_compression_explicit {m : ℕ} (T : RootedTreeDFS m)
    (W : Finset (Fin (m + 1))) (hW : 1 ≤ W.card) :
    ((encodeTreeComp T W).length : ℝ) ≤
      2 * (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) +
        800000010 * (W.card : ℝ) + 2 * ultraTreeOverhead m ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (encodeTreeComp T W) →
      ∀ (env : ℕ → ℕ),
        env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
        (∀ (v : Fin (m + 1)), env regDenseArg = v.val →
          ∃ t ≤ treeCompMemExpr.stepBound,
            evalExpr w enc S_work scratch text env treeCompMemExpr =
              some (if v ∈ W then 1 else 0, t)) ∧
        (∀ (v : Fin (m + 1)), v ∈ W → env regDenseArg = v.val →
          ∃ t ≤ treeCompParentExpr.stepBound,
            evalExpr w enc S_work scratch text env treeCompParentExpr =
              some ((T.parent v).val, t))) := by
  have hWm : W.card ≤ m + 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hlog_nn : 0 ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div (Nat.cast_pos.mpr hW)]; exact_mod_cast hWm
  have hw_facts : ∀ {w : ℕ}, 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      50 ≤ w ∧ denseHb (2 * (m + 1)) ≤ w ∧ 64 * ((m + 1) + 16) ^ 4 ≤ 2 ^ w ∧
      m + 16 < 2 ^ w ∧ Nat.log 2 (m + 1) + 2 ≤ w := fun {w} hw => by
    have h50 : 50 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hw)
    have hN64 : 64 * (2 * (m + 1) + 16) ^ 4 ≤ 2 ^ w := by
      have h1 : (2 * (m + 1) + 16) ^ 4 ≤ (2 * (m + 16)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (2 * (m + 16)) ^ 4 = 16 * (m + 16) ^ 4 := by ring
      have h3 : (m + 16) ^ 4 ≤ (m + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : 64 * 16 ≤ 2 ^ 50 := by decide
      calc 64 * (2 * (m + 1) + 16) ^ 4 ≤ 64 * (16 * (m + 16) ^ 4) := by
              rw [← h2]; exact Nat.mul_le_mul_left 64 h1
        _ = (64 * 16) * (m + 16) ^ 4 := by ring
        _ ≤ 2 ^ 50 * (m + 16) ^ 6 := Nat.mul_le_mul h4 h3
        _ ≤ 2 ^ w := hw
    have hm1_64 : 64 * ((m + 1) + 16) ^ 4 ≤ 2 ^ w :=
      le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 4)) hN64
    have hm16 : m + 16 < 2 ^ w := by
      have h1 : m + 16 ≤ (m + 16) ^ 6 := le_self_pow₀ (by omega) (by decide)
      have h2 : 1 < 2 ^ 50 := by decide
      nlinarith only [hw, h1, h2]
    have hlog2_w : Nat.log 2 (m + 1) + 2 ≤ w := by
      have h1 : 2 ^ (Nat.log 2 (m + 1) + 2) ≤ 4 * (m + 1) := by
        rw [show Nat.log 2 (m + 1) + 2 = 2 + Nat.log 2 (m + 1) by omega, Nat.pow_add]
        exact Nat.mul_le_mul_left 4 (two_pow_log_le (Nat.succ_pos m))
      have h2 : 4 * (m + 1) ≤ 2 ^ w := by
        have ha : 4 * (m + 1) ≤ 64 * ((m + 1) + 16) ^ 4 := by
          have : m + 1 ≤ ((m + 1) + 16) ^ 4 :=
            le_trans (by omega) (le_self_pow₀ (by omega) (by decide))
          omega
        exact ha.trans hm1_64
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
    exact ⟨h50, denseHb_le_w hN64, hm1_64, hm16, hlog2_w⟩
  by_cases hsm : Nat.log 2 (m + 1) < denseThresholdL
  · -- Small regime (`tag = 0`): direct `(wEnt = Nat.log 2 (m + 1) + 2)`-bit packed array!
    set wEnt := Nat.log 2 (m + 1) + 2
    let arr : List ℕ := (List.range (m + 1)).map fun v =>
      if hv : v < m + 1 then
        (if (⟨v, hv⟩ : Fin (m + 1)) ∈ W then 1 else 0) + 2 * (T.parent ⟨v, hv⟩).val
      else 0
    have henc_eq : encodeTreeComp T W =
        encodeNat 1 0 ++ encodeNat 27 wEnt ++ encodeArray wEnt arr := by
      unfold encodeTreeComp; simp only [hsm, ↓reduceIte]; rfl
    refine ⟨?_, ?_⟩
    · rw [henc_eq, List.length_append, List.length_append, length_encodeNat, length_encodeNat,
        length_encodeArray]
      have harr_len : arr.length = m + 1 := by simp [arr]
      rw [harr_len]
      have hm_le : m + 1 ≤ 2 ^ denseThresholdL :=
        (lt_two_pow_log_succ (m + 1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen_le : 1 + 27 + (m + 1) * wEnt ≤ 2 * treeSmallConst := by
        rw [treeSmallConst_eq]
        have h1 : 1 + 27 ≤ 2 * 28 := by decide
        have hw_le : wEnt ≤ 2 * denseThresholdL := by
          dsimp [wEnt]; rw [denseThresholdL_eq] at hsm ⊢; omega
        have h2 : (m + 1) * wEnt ≤ 2 * (2 ^ denseThresholdL * denseThresholdL) := by
          have hmul := Nat.mul_le_mul hm_le hw_le
          calc (m + 1) * wEnt ≤ 2 ^ denseThresholdL * (2 * denseThresholdL) := hmul
            _ = 2 * (2 ^ denseThresholdL * denseThresholdL) := by ring
        calc 1 + 27 + (m + 1) * wEnt ≤ 2 * 28 + 2 * (2 ^ denseThresholdL * denseThresholdL) :=
              Nat.add_le_add h1 h2
          _ = 2 * (28 + 2 ^ denseThresholdL * denseThresholdL) := by ring
      have hlen_R : ((1 + 27 + (m + 1) * wEnt : ℕ) : ℝ) ≤ 2 * (treeSmallConst : ℝ) := by
        exact_mod_cast hlen_le
      have hnn1 : (0 : ℝ) ≤ 2 * (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) := by
        positivity
      have hnn2 : (0 : ℝ) ≤ 800000010 * (W.card : ℝ) := by positivity
      have hnn_u : 2 * (treeSmallConst : ℝ) ≤ 2 * ultraTreeOverhead m := by
        simp only [ultraTreeOverhead_eq]
        have h1 : (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) *
            (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by positivity
        have h2 : (0 : ℝ) ≤ treeOverhead m := by simp only [treeOverhead_eq]; positivity
        have h3 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (treeSmallConst : ℝ) := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ (Nat.log 2 (m + 1) : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase _eHb
      obtain ⟨hw50, _, _, hm16, hlog2_w⟩ := hw_facts hw
      have hw1 : 1 ≤ w := by omega
      rw [henc_eq] at hs
      have hwEnt_lt : wEnt < 2 ^ 27 := by
        have h1 : Nat.log 2 (m + 1) < 2 ^ 26 := by rwa [denseThresholdL_eq] at hsm
        have : 2 ^ 27 = 2 * 2 ^ 26 := by decide
        dsimp only [wEnt]; omega
      have hsTag : HasSlice enc base (encodeNat 1 0) := hasSlice_left (hasSlice_left hs)
      have hsW : HasSlice enc (base + 1) (encodeNat 27 wEnt) := by
        have h := hasSlice_right (hasSlice_left hs); rwa [length_encodeNat] at h
      have hsArr : HasSlice enc (base + 1 + 27) (encodeArray wEnt arr) := by
        have h := hasSlice_right hs
        rwa [List.length_append, length_encodeNat, length_encodeNat, ← Nat.add_assoc] at h
      have hbase_w : base + 28 < 2 ^ w := by
        have := hsW.le_length; rw [length_encodeNat] at this; omega
      have hread_ent : ∀ (v : Fin (m + 1)),
          readBits enc (base + 1 + 27 + v.val * wEnt) wEnt =
            (if v ∈ W then 1 else 0) + 2 * (T.parent v).val := fun v => by
        have hv_lt : v.val < arr.length := by simp [arr, v.isLt]
        have hval_lt : arr[v.val]'hv_lt < 2 ^ wEnt := by
          simp only [arr, List.getElem_map, List.getElem_range, v.isLt, ↓reduceDIte]
          have h1 : (T.parent v).val < 2 ^ (Nat.log 2 (m + 1) + 1) :=
            lt_trans (T.parent v).isLt (lt_two_pow_log_succ (m + 1))
          have h2 : 2 ^ wEnt = 2 * 2 ^ (Nat.log 2 (m + 1) + 1) := by
            dsimp only [wEnt]; rw [Nat.pow_succ, Nat.mul_comm]
          have hpar_eq : T.parent ⟨v.val, v.isLt⟩ = T.parent v := rfl
          rw [hpar_eq]
          split_ifs <;> omega
        have hr := hasSlice_readBits_encodeArray hsArr (i := v.val) hv_lt hval_lt
        simpa only [arr, List.getElem_map, List.getElem_range, v.isLt, ↓reduceDIte] using hr
      -- Shared evaluation of the small-regime entry read for any `v : Fin (m + 1)`
      have evSmallEnt : ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
          ∃ t, evalExpr w enc S_work scratch text env
            (RamExpr.letIn regTCTag (.readBits (.var regDenseBase) (.const 1))
            (RamExpr.letIn regTCBase (eAdd (.var regDenseBase) (.const 1))
              (.ite (.eq (.var regTCTag) (.const 0))
                (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.const 27))
                  (eMod (eReadArr (eAdd (.var regTCBase) (.const 27)) (.var regDenseArg)
                    (.var regTCW)) (.const 2)))
                (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.var regDenseHb))
                (RamExpr.letIn regTCHdr (eAdd (.var regTCBase) (.var regDenseHb))
                (RamExpr.letIn regTCBody (eAdd (.var regTCHdr) (eMul (.const 5) (.var regTCW)))
                (RamExpr.letIn regTCV (.var regDenseArg)
                (RamExpr.letIn regTCR
                  (callDense densePartialRankExpr (eAdd (.var regTCBody) (eTCHdr 2)) (eTCHdr 0)
                    (.var regTCV))
                  (.ite (.eq (.var regTCR) (.const 0)) (.const 0)
                    (.readBits
                      (eAdd (eAdd (.var regTCBody) (eTCHdr 3)) (eSub (.var regTCR) (.const 1)))
                      (.const 1))))))))))) = some (if v ∈ W then 1 else 0, t) := by
        intro v eArg
        have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
          (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
        set e1 := Function.update env regTCTag 0
        have heB1 : e1 regDenseBase = base := by
          dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
        have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
        set e2 := Function.update e1 regTCBase (base + 1)
        have heTag2 : e2 regTCTag = 0 := by
          dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
        have heArg2 : e2 regDenseArg = v.val := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eArg
        have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.two_pow_pos _))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e2 0 (Nat.two_pow_pos _))
        simp only [↓reduceIte] at evTag0
        have evW := evalExpr_readBits
          (evalDenseVar (env := e2) (v := regTCBase) (val := base + 1) (by simp [e2]) (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e2 27 (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
              (Nat.pow_le_pow_right (by decide) hw50)))
          (by omega) (by have := hsW.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsW hwEnt_lt] at evW
        set e3 := Function.update e2 regTCW wEnt
        have heTB3 : e3 regTCBase = base + 1 := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
        have heArg3 : e3 regDenseArg = v.val := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
        have hfit :=
          encodeArray_slot_fit (W := wEnt) (b := v.val) (xs := arr) (by simp [arr, v.isLt])
        obtain ⟨_, evEnt⟩ := evalExpr_eReadArr
          (evalExpr_eAdd (evalDenseVar heTB3 (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e3 27 (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
                (Nat.pow_le_pow_right (by decide) hw50))) (by omega))
          (evalDenseVar heArg3 (by have := v.isLt; omega))
          (evalDenseVar (env := e3) (v := regTCW) (val := wEnt) (by simp [e3])
            (evalExpr_val_lt evW))
          hlog2_w (hasSlice_slot_le hsArr hfit) (by have := hsArr.le_length; omega)
        rw [hread_ent v] at evEnt
        have evMod := evalExpr_eMod evEnt
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e3 2 (by omega))
        rw [show ((if v ∈ W then 1 else 0) + 2 * (T.parent v).val) % 2 = if v ∈ W then 1 else 0 by
          split_ifs <;> omega] at evMod
        exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evBase1
          (evalExpr_ite_true evTag0 (by decide) (evalExpr_letIn evW evMod)))⟩
      refine ⟨fun v eArg => ?_, fun v _hvW eArg => ?_⟩
      · obtain ⟨t, ht⟩ := evSmallEnt v eArg
        exact ⟨t, evalExpr_steps_le ht, ht⟩
      · have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            env 0 (Nat.two_pow_pos _))
        by_cases hv0 : v.val = 0
        · simp only [hv0, ↓reduceIte] at evArg0
          have hpar0 : (T.parent v).val = 0 := by
            rw [show v = 0 from Fin.ext hv0, T.parent_zero]; rfl
          rw [hpar0]
          have ev := evalExpr_ite_true (f := treeCompParentBody) evArg0 (by decide)
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              env 0 (Nat.two_pow_pos _))
          exact ⟨_, evalExpr_steps_le ev, ev⟩
        · simp only [hv0, ↓reduceIte] at evArg0
          have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
            (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
          rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
          set e1 := Function.update env regTCTag 0
          have heB1 : e1 regDenseBase = base := by
            dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
          have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
          set e2 := Function.update e1 regTCBase (base + 1)
          have heTag2 : e2 regTCTag = 0 := by
            dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
          have heArg2 : e2 regDenseArg = v.val := by
            dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact eArg
          have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.two_pow_pos _))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e2 0 (Nat.two_pow_pos _))
          simp only [↓reduceIte] at evTag0
          have evW := evalExpr_readBits
            (evalDenseVar (env := e2) (v := regTCBase) (val := base + 1) (by simp [e2]) (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e2 27 (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
                (Nat.pow_le_pow_right (by decide) hw50)))
            (by omega) (by have := hsW.le_length; rw [length_encodeNat] at this; exact this)
          rw [hasSlice_readBits_encodeNat hsW hwEnt_lt] at evW
          set e3 := Function.update e2 regTCW wEnt
          have heTB3 : e3 regTCBase = base + 1 := by
            dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
          have heArg3 : e3 regDenseArg = v.val := by
            dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
          have hfit := encodeArray_slot_fit (W := wEnt) (b := v.val) (xs := arr)
            (by simp [arr, v.isLt])
          obtain ⟨_, evEnt⟩ := evalExpr_eReadArr
            (evalExpr_eAdd (evalDenseVar heTB3 (by omega))
              (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
                e3 27 (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
                  (Nat.pow_le_pow_right (by decide) hw50))) (by omega))
            (evalDenseVar heArg3 (by have := v.isLt; omega))
            (evalDenseVar (env := e3) (v := regTCW) (val := wEnt) (by simp [e3])
              (evalExpr_val_lt evW))
            hlog2_w (hasSlice_slot_le hsArr hfit) (by have := hsArr.le_length; omega)
          rw [hread_ent v] at evEnt
          have evDiv := evalExpr_eDiv evEnt
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e3 2 (by omega))
          rw [show ((if v ∈ W then 1 else 0) + 2 * (T.parent v).val) / 2 = (T.parent v).val by
            by_cases hv : v ∈ W
            · simp only [hv, ↓reduceIte]; omega
            · simp only [hv, ↓reduceIte]; omega] at evDiv
          have ev : evalExpr w enc S_work scratch text env treeCompParentExpr =
              some ((T.parent v).val, _) :=
            evalExpr_ite_false (t := .const 0) evArg0 (evalExpr_letIn evTag
              (evalExpr_letIn evBase1 (evalExpr_ite_true evTag0 (by decide)
                (evalExpr_letIn evW evDiv))))
          exact ⟨_, evalExpr_steps_le ev, ev⟩
  · -- Large regime (`tag = 1`, `L = Nat.log 2 (m + 1) ≥ 2 ^ 26`)
    have hL : 2 ^ 26 ≤ Nat.log 2 (m + 1) := by
      have : denseThresholdL ≤ Nat.log 2 (m + 1) := by omega
      rwa [denseThresholdL_eq] at this
    set L := Nat.log 2 (m + 1)
    let S := treeCompSkeleton T W
    have h0 := zero_mem_treeCompSkeleton T W
    let E := finsetIndicator S
    let cE := encodeDense (m + 1) E
    let isW : List ℕ := (List.range S.card).map fun i =>
      if h : i < S.card then
        if (⟨selPos E (i + 1), selPos_lt E (by omega)
            (by rw [popcount_finsetIndicator]; omega)⟩ : Fin (m + 1)) ∈ W then 1
        else 0
      else 0
    let cW := encodeArray 1 isW
    let cSub := encodeSuccinctTree (inducedSubtree T S h0)
    let payLen := cE.length + cW.length + cSub.length
    let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
    let hdr : List ℕ := [denseHb (m + 1), denseHb (2 * S.card), 0, cE.length, cE.length + cW.length]
    have henc_eq : encodeTreeComp T W =
        encodeNat 1 1 ++ encodeNat (denseHb (2 * (m + 1))) wHdr ++ encodeArray wHdr hdr ++
          cE ++ cW ++ cSub := by
      unfold encodeTreeComp
      simp only [show ¬ Nat.log 2 (m + 1) < denseThresholdL from hsm, ↓reduceIte]
      rfl
    have hSk := card_treeCompSkeleton_bounds T W
    have hSk2 : S.card ≤ 2 * W.card + 1 := hSk.2.1
    have hpop_E : popcount E = S.card := popcount_finsetIndicator S
    have hpop_le : popcount E ≤ m + 1 := by rw [hpop_E]; exact hSk.2.2
    have hm1_le18 : m + 1 ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hcE_le := (dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).1
    have hch_le : Real.logb 2 (Nat.choose (m + 1) (popcount E) : ℝ) ≤
        2 * (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) + 6 * (W.card : ℝ) +
          (L : ℝ) + 4 := by
      rw [hpop_E]; exact logb_choose_two_k_succ_le hW hSk.1 hSk.2.1 hSk.2.2
    have hcW_len : cW.length = S.card := by simp [cW, isW, length_encodeArray]
    have hcW_le : (cW.length : ℝ) ≤ 2 * (W.card : ℝ) + 1 := by
      rw [hcW_len]; exact_mod_cast hSk.2.1
    have hcSub_le : (cSub.length : ℝ) ≤
        800000000 * (W.card : ℝ) + 400000000 + (denseSmallConst : ℝ) + (treeSmallConst : ℝ) := by
      have h1 := length_encodeSuccinctTree_linear (inducedSubtree T S h0)
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      have h2 : ((S.card - 1 : ℕ) : ℝ) + 1 ≤ 2 * (W.card : ℝ) + 1 := by
        have : S.card - 1 + 1 ≤ 2 * W.card + 1 := by omega
        exact_mod_cast this
      nlinarith only [h1, h2]
    have hpay_pow : (payLen : ℝ) ≤ (2 : ℝ) ^ (4 * L) := by
      have := compound_tree_payLen_le_pow4 T S h0 hL
      simpa only [payLen, hcW_len] using this
    obtain ⟨hwHdr_le, hwHdr_lt_hb⟩ := ultra_wHdr_bounds hL hpay_pow
    refine ⟨?_, ?_⟩
    · rw [henc_eq]
      simp only [List.length_append, length_encodeNat, length_encodeArray]
      have hhdr_len : hdr.length = 5 := rfl
      rw [hhdr_len]
      have hhb_le_L : (denseHb (2 * (m + 1)) : ℝ) ≤ 4 * (L : ℝ) + 1 := by
        exact_mod_cast (le_trans (le_max_right _ _) hwHdr_le)
      have hwHdr_R : (wHdr : ℝ) ≤ 4 * (L : ℝ) + 1 := by exact_mod_cast hwHdr_le
      have h400_le : (400000000 : ℝ) ≤ (treeSmallConst : ℝ) := by
        have : 400000000 ≤ treeSmallConst := by
          rw [treeSmallConst_eq]
          have h1 : 400000000 ≤ 2 ^ 29 := by decide
          have h2 : 2 ^ 29 ≤ 2 ^ denseThresholdL :=
            Nat.pow_le_pow_right (by decide) (by rw [denseThresholdL_eq]; decide)
          have h3 : 2 ^ denseThresholdL ≤ 2 ^ denseThresholdL * denseThresholdL :=
            Nat.le_mul_of_pos_right _ (by rw [denseThresholdL_eq]; decide)
          exact ((h1.trans h2).trans h3).trans (Nat.le_add_left _ 28)
        exact_mod_cast this
      have hnn_tree : (0 : ℝ) ≤ treeOverhead m := by simp only [treeOverhead_eq]; positivity
      have hnn_tsc : (0 : ℝ) ≤ (treeSmallConst : ℝ) := Nat.cast_nonneg _
      have hnn_dsc : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
      have hnn_den : (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) *
          (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by positivity
      simp only [ultraTreeOverhead_eq]
      push_cast at hcE_le hch_le ⊢
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb
      obtain ⟨hw50, hhb_w, hm1_64, hm16, _⟩ := hw_facts hw
      have hw1 : 1 ≤ w := by omega
      rw [henc_eq] at hs
      have hs0123 := hasSlice_left (hasSlice_left hs)
      have hs012 := hasSlice_left hs0123
      have hs01 := hasSlice_left hs012
      have hs0 : HasSlice enc base (encodeNat 1 1) := hasSlice_left hs01
      have hs1 : HasSlice enc (base + 1) (encodeNat (denseHb (2 * (m + 1))) wHdr) := by
        have h := hasSlice_right hs01; rwa [length_encodeNat] at h
      have hs2 : HasSlice enc (base + 1 + denseHb (2 * (m + 1))) (encodeArray wHdr hdr) := by
        have h := hasSlice_right hs012
        rwa [List.length_append, length_encodeNat, length_encodeNat, ← Nat.add_assoc] at h
      set bodyB := base + 1 + denseHb (2 * (m + 1)) + 5 * wHdr
      have hhdr_len_bits : (encodeArray wHdr hdr).length = 5 * wHdr := by
        rw [length_encodeArray]; rfl
      have hsE : HasSlice enc bodyB cE := by
        have h := hasSlice_right hs0123
        simp only [List.length_append, length_encodeNat, hhdr_len_bits] at h
        simpa only [bodyB, Nat.add_assoc] using h
      have hsW : HasSlice enc (bodyB + cE.length) cW := by
        have h := hasSlice_right (hasSlice_left hs)
        simp only [List.length_append, length_encodeNat, hhdr_len_bits] at h
        simpa only [bodyB, Nat.add_assoc] using h
      have hsSub : HasSlice enc (bodyB + (cE.length + cW.length)) cSub := by
        have h := hasSlice_right hs
        simp only [List.length_append, length_encodeNat, hhdr_len_bits] at h
        simpa only [bodyB, Nat.add_assoc] using h
      have hpay_le_enc : payLen ≤ enc.length := by
        have := hsSub.le_length; dsimp only [payLen]; omega
      have hwHdr_w : wHdr ≤ w := by
        refine max_le ?_ hhb_w
        exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
      have hhdr_lt : ∀ x ∈ hdr, x < 2 ^ wHdr := by
        intro x hx
        simp only [hdr, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hhb1_le : denseHb (m + 1) ≤ denseHb (2 * (m + 1)) := by
          rw [denseHb_eq, denseHb_eq]
          have h1 := Nat.log_mono_right (b := 2) (by omega : m + 1 + 16 ≤ 2 * (m + 1) + 16)
          have h2 := Nat.log_mono_right (b := 2) (by omega :
            4 * Nat.log 2 (m + 1 + 16) + 64 ≤ 4 * Nat.log 2 (2 * (m + 1) + 16) + 64)
          omega
        have hhb2_le : denseHb (2 * S.card) ≤ denseHb (2 * (m + 1)) := by
          rw [denseHb_eq, denseHb_eq]
          have h1 := Nat.log_mono_right (b := 2) (by omega : 2 * S.card + 16 ≤ 2 * (m + 1) + 16)
          have h2 := Nat.log_mono_right (b := 2) (by omega :
            4 * Nat.log 2 (2 * S.card + 16) + 64 ≤ 4 * Nat.log 2 (2 * (m + 1) + 16) + 64)
          omega
        have hpay_lt : payLen < 2 ^ wHdr :=
          lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self payLen)
            (lt_two_pow_log_succ (payLen + 1)).le)
            (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact lt_of_le_of_lt (hhb1_le.trans (le_max_right _ _)) Nat.lt_two_pow_self
        · exact lt_of_le_of_lt (hhb2_le.trans (le_max_right _ _)) Nat.lt_two_pow_self
        · exact Nat.two_pow_pos _
        · dsimp only [payLen] at hpay_lt; omega
        · dsimp only [payLen] at hpay_lt; omega
      have hbody_le : bodyB ≤ enc.length := le_trans (Nat.le_add_right _ _) hsE.le_length
      have evHdrAt : ∀ (env' : ℕ → ℕ),
          env' regTCW = wHdr → env' regTCHdr = base + 1 + denseHb (2 * (m + 1)) →
          ∀ (idx : ℕ) (hidx : idx < 5) (val : ℕ), hdr[idx]'hidx = val →
            ∃ t, evalExpr w enc S_work scratch text env' (eTCHdr idx) = some (val, t) := by
        intro env' hW' hH' idx hidx val hval
        have hfit := encodeArray_slot_fit (W := wHdr) (b := idx) (xs := hdr) hidx
        obtain ⟨t, ht⟩ := evalExpr_eReadArr (evalDenseVar hH' (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            env' idx (by omega))
          (evalDenseVar hW' (by omega)) hwHdr_w (hasSlice_slot_le hs2 hfit)
          (by have := hs2.le_length; omega)
        rw [hasSlice_readBits_encodeArray hs2 (i := idx) hidx (hhdr_lt _ (List.getElem_mem _)),
          hval] at ht
        exact ⟨t, ht⟩
      -- Shared prefix evaluator binding `tag=1`, `base+1`, `wHdr`, `hdrBase`, `bodyB`, `v`,
      -- and `r = partialRankVal E v`!
      have evPrefix : ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
          ∀ (body : RamExpr) (res : ℕ),
          (∀ e7 : ℕ → ℕ,
            e7 regTCW = wHdr → e7 regTCHdr = base + 1 + denseHb (2 * (m + 1)) →
            e7 regTCBody = bodyB → e7 regTCR = partialRankVal E v →
            ∃ t, evalExpr w enc S_work scratch text e7 body = some (res, t)) →
          ∃ t, evalExpr w enc S_work scratch text env
            (RamExpr.letIn regTCTag (.readBits (.var regDenseBase) (.const 1))
            (RamExpr.letIn regTCBase (eAdd (.var regDenseBase) (.const 1))
              (.ite (.eq (.var regTCTag) (.const 0))
                (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.const 27))
                  (eMod (eReadArr (eAdd (.var regTCBase) (.const 27)) (.var regDenseArg)
                    (.var regTCW)) (.const 2)))
                (RamExpr.letIn regTCW (.readBits (.var regTCBase) (.var regDenseHb))
                (RamExpr.letIn regTCHdr (eAdd (.var regTCBase) (.var regDenseHb))
                (RamExpr.letIn regTCBody (eAdd (.var regTCHdr) (eMul (.const 5) (.var regTCW)))
                (RamExpr.letIn regTCV (.var regDenseArg)
                (RamExpr.letIn regTCR
                  (callDense densePartialRankExpr (eAdd (.var regTCBody) (eTCHdr 2)) (eTCHdr 0)
                    (.var regTCV)) body)))))))) = some (res, t) := by
        intro v eArg body res hCont
        have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
          (by have := hs0.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hs0 (by decide)] at evTag
        set e1 := Function.update env regTCTag 1
        have heB1 : e1 regDenseBase = base := by
          dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
        have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
        set e2 := Function.update e1 regTCBase (base + 1)
        have heTag2 : e2 regTCTag = 1 := by
          dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
        have heHb2 : e2 regDenseHb = denseHb (2 * (m + 1)) := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eHb
        have heArg2 : e2 regDenseArg = v.val := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eArg
        have evTag0 := evalExpr_eq hw1
          (evalDenseVar heTag2 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e2 0 (Nat.two_pow_pos _))
        simp only [Nat.one_ne_zero, ↓reduceIte] at evTag0
        have evWhdr := evalExpr_readBits (S_work := S_work) (scratch := scratch) (text := text)
          (evalDenseVar (env := e2) (v := regTCBase) (val := base + 1) (by simp [e2]) (by omega))
          (evalDenseVar heHb2 (by omega)) hhb_w
          (by have := hs1.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hs1 hwHdr_lt_hb] at evWhdr
        set e3 := Function.update e2 regTCW wHdr
        have heB3 : e3 regTCBase = base + 1 := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
        have heHb3 : e3 regDenseHb = denseHb (2 * (m + 1)) := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heHb2
        have heArg3 : e3 regDenseArg = v.val := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
        have evHdrB := evalExpr_eAdd (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
          (text := text) (evalDenseVar heB3 (by omega))
          (evalDenseVar heHb3 (by omega)) (by omega)
        set e4 := Function.update e3 regTCHdr (base + 1 + denseHb (2 * (m + 1)))
        have heWh4 : e4 regTCW = wHdr := by
          dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
        have heArg4 : e4 regDenseArg = v.val := by
          dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heArg3
        have evBodyB := evalExpr_eAdd (w := w)
          (evalDenseVar (env := e4) (v := regTCHdr) (val := base + 1 + denseHb (2 * (m + 1)))
            (by simp [e4]) (by omega))
          (evalExpr_eMul
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e4 5 (by omega)) (evalDenseVar heWh4 (by omega)) (by omega)) (by omega)
        set e5 := Function.update e4 regTCBody bodyB
        have heArg5 : e5 regDenseArg = v.val := by
          dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heArg4
        have evV := evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
          (text := text) heArg5 (by have := v.isLt; omega)
        set e6 := Function.update e5 regTCV v.val
        have hF6 : e6 regTCW = wHdr ∧ e6 regTCHdr = base + 1 + denseHb (2 * (m + 1)) ∧
            e6 regTCBody = bodyB := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact heWh4
          · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp [e4]
          · dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
        have evBaseE6 : ∃ t, evalExpr w enc S_work scratch text e6
            (eAdd (.var regTCBody) (eTCHdr 2)) = some (bodyB, t) := by
          obtain ⟨_, h0e⟩ := evHdrAt e6 hF6.1 hF6.2.1 2 (by decide) 0 rfl
          exact ⟨_, by simpa only [Nat.add_zero] using
            evalExpr_eAdd (evalDenseVar hF6.2.2 (by omega)) h0e (by omega)⟩
        obtain ⟨_, evPR⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
          (text := text) (N := m + 1) (env := e6) evBaseE6
          (evHdrAt (Function.update e6 regDenseBase bodyB)
            (by rw [Function.update_of_ne (by decide)]; exact hF6.1)
            (by rw [Function.update_of_ne (by decide)]; exact hF6.2.1)
            0 (by decide) (denseHb (m + 1)) rfl)
          ⟨_, evalDenseVar (env := Function.update (Function.update e6 regDenseBase bodyB)
            regDenseHb (denseHb (m + 1))) (v := regTCV) (val := v.val)
            (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                simp [e6])
            (by have := v.isLt; omega)⟩
          (fun env' eB' eH' eA' =>
            ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
              hm1_64 henc hsE eB' eH').2.1 v.val v.isLt eA')
        set e7 := Function.update e6 regTCR (partialRankVal E v)
        obtain ⟨_, evB⟩ := hCont e7
          (by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.1)
          (by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.2.1)
          (by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.2.2)
          (by simp [e7])
        exact ⟨_, evalExpr_letIn evTag (evalExpr_letIn evBase1 (evalExpr_ite_false evTag0
          (evalExpr_letIn evWhdr (evalExpr_letIn evHdrB (evalExpr_letIn evBodyB
            (evalExpr_letIn evV (evalExpr_letIn evPR evB)))))))⟩
      refine ⟨fun v eArg => ?_, fun v hvW eArg => ?_⟩
      · -- Membership query `treeCompMemExpr`!
        obtain ⟨t, ht⟩ := evPrefix v eArg
          (.ite (.eq (.var regTCR) (.const 0)) (.const 0)
            (.readBits
              (eAdd (eAdd (.var regTCBody) (eTCHdr 3)) (eSub (.var regTCR) (.const 1)))
              (.const 1)))
          (if v ∈ W then 1 else 0)
          (fun e7 hW7 hH7 hB7 hR7 => by
            have h0S : (0 : Fin (m + 1)) ∈ S := h0
            have hE0 : E 0 = true := by simp [E, finsetIndicator_eq, h0S]
            have hr_w : partialRankVal E v < 2 ^ w := by
              by_cases hvE : E v = true
              · have hrv : partialRankVal E v = rank1 E v.val :=
                  ((partialRankVal_eq_iff E v (rank1 E v.val)).1.mp
                    (by rw [partialRank1_apply]; simp [hvE])).2
                have := (rank1_le_popcount E v.val).trans_eq hpop_E
                omega
              · have hrv : partialRankVal E v = 0 :=
                  (partialRankVal_eq_iff E v 0).2.mp (by rw [partialRank1_apply]; simp [hvE])
                rw [hrv]; exact Nat.two_pow_pos _
            have evR0 := evalExpr_eq hw1 (evalDenseVar hR7 hr_w)
              (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
                e7 0 (Nat.two_pow_pos _))
            by_cases hvS : v ∈ S
            · have hvE : E v = true := by simp [E, finsetIndicator_eq, hvS]
              have hr_eq : partialRankVal E v = rank1 E v.val :=
                ((partialRankVal_eq_iff E v (rank1 E v.val)).1.mp
                  (by rw [partialRank1_apply]; simp [hvE])).2
              have hr1 : 1 ≤ rank1 E v.val := rank1_pos_of_zero_true E hE0 v.val
              have hr2 : rank1 E v.val ≤ S.card :=
                (rank1_le_popcount E v.val).trans_eq hpop_E
              have hr_ne0 : partialRankVal E v ≠ 0 := by omega
              simp only [hr_ne0, ↓reduceIte] at evR0
              obtain ⟨_, evOffW⟩ := evHdrAt e7 hW7 hH7 3 (by decide) cE.length rfl
              have hfitW : (partialRankVal E v - 1) + 1 ≤ cW.length := by rw [hcW_len]; omega
              have evBit := evalExpr_readBits
                (evalExpr_eAdd
                  (evalExpr_eAdd (evalDenseVar hB7 (by omega)) evOffW
                    (by have := hsW.le_length; omega))
                  (evalExpr_eSub (evalDenseVar hR7 hr_w)
                    (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch)
                      (text := text) e7 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))))
                  (by have := hsW.le_length; omega))
                (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch)
                  (text := text) e7 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
                (hasSlice_slot_le hsW hfitW)
              have hrd := hasSlice_readBits_encodeArray hsW (i := partialRankVal E v - 1)
                (by simp [isW]; omega)
                (by simp only [isW, List.getElem_map, List.getElem_range]; split_ifs <;> decide)
              have hsel_eq : (⟨selPos E (partialRankVal E v - 1 + 1),
                  selPos_lt E (by omega) (by rw [hpop_E]; omega)⟩ : Fin (m + 1)) = v := by
                apply Fin.ext
                change selPos E (partialRankVal E v - 1 + 1) = v.val
                rw [show partialRankVal E v - 1 + 1 = rank1 E v.val by omega]
                exact selPos_rank1_eq_of_true E hvE
              simp only [Nat.mul_one, isW, List.getElem_map, List.getElem_range,
                show partialRankVal E v - 1 < S.card by omega, ↓reduceDIte, hsel_eq] at hrd
              rw [hrd] at evBit
              exact ⟨_, evalExpr_ite_false evR0 evBit⟩
            · have hvW : v ∉ W := fun h => hvS (subset_treeCompSkeleton T W h)
              have hvE : E v = false := by simp [E, finsetIndicator_eq, hvS]
              have hr_eq : partialRankVal E v = 0 :=
                (partialRankVal_eq_iff E v 0).2.mp (by rw [partialRank1_apply]; simp [hvE])
              simp only [hr_eq, ↓reduceIte, hvW] at evR0 ⊢
              exact ⟨_, evalExpr_ite_true evR0 (by decide)
                (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch)
                  (text := text) e7 0 (Nat.two_pow_pos _))⟩)
        exact ⟨t, evalExpr_steps_le ht, ht⟩
      · -- Parent query `treeCompParentExpr` for `v ∈ W`!
        have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            env 0 (Nat.two_pow_pos _))
        by_cases hv0 : v.val = 0
        · simp only [hv0, ↓reduceIte] at evArg0
          have hpar0 : (T.parent v).val = 0 := by
            rw [show v = 0 from Fin.ext hv0, T.parent_zero]; rfl
          rw [hpar0]
          have ev := evalExpr_ite_true (f := treeCompParentBody) evArg0 (by decide)
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              env 0 (Nat.two_pow_pos _))
          exact ⟨_, evalExpr_steps_le ev, ev⟩
        · simp only [hv0, ↓reduceIte] at evArg0
          have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
          have hvS : v ∈ S := subset_treeCompSkeleton T W hvW
          have hparS : T.parent v ∈ S := parent_mem_treeCompSkeleton T hvW
          have hvE : E v = true := by simp [E, finsetIndicator_eq, hvS]
          have h0S : (0 : Fin (m + 1)) ∈ S := h0
          have hE0 : E 0 = true := by simp [E, finsetIndicator_eq, h0S]
          have hr_eq : partialRankVal E v = rank1 E v.val :=
            ((partialRankVal_eq_iff E v (rank1 E v.val)).1.mp
              (by rw [partialRank1_apply]; simp [hvE])).2
          have hr1 : 1 ≤ rank1 E v.val := rank1_pos_of_zero_true E hE0 v.val
          have hr2 : rank1 E v.val ≤ S.card := (rank1_le_popcount E v.val).trans_eq hpop_E
          have hind := inducedSubtree_parent_of_parent_mem T h0 hvS hv_pos hparS
          -- Reuse the identical large-regime prefix evaluation (replacing `eMod` branch with `eDiv`
          -- since `tag = 1` skips the `tag = 0` branch!).
          have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              env 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
            (by have := hs0.le_length; rw [length_encodeNat] at this; exact this)
          rw [hasSlice_readBits_encodeNat hs0 (by decide)] at evTag
          set e1 := Function.update env regTCTag 1
          have heB1 : e1 regDenseBase = base := by
            dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
          have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e1 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
          set e2 := Function.update e1 regTCBase (base + 1)
          have heTag2 : e2 regTCTag = 1 := by
            dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
          have heHb2 : e2 regDenseHb = denseHb (2 * (m + 1)) := by
            dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact eHb
          have heArg2 : e2 regDenseArg = v.val := by
            dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact eArg
          have evTag0 := evalExpr_eq hw1
            (evalDenseVar heTag2 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e2 0 (Nat.two_pow_pos _))
          simp only [Nat.one_ne_zero, ↓reduceIte] at evTag0
          have evWhdr := evalExpr_readBits (S_work := S_work) (scratch := scratch) (text := text)
            (evalDenseVar (env := e2) (v := regTCBase) (val := base + 1) (by simp [e2]) (by omega))
            (evalDenseVar heHb2 (by omega)) hhb_w
            (by have := hs1.le_length; rw [length_encodeNat] at this; exact this)
          rw [hasSlice_readBits_encodeNat hs1 hwHdr_lt_hb] at evWhdr
          set e3 := Function.update e2 regTCW wHdr
          have heB3 : e3 regTCBase = base + 1 := by
            dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
          have heHb3 : e3 regDenseHb = denseHb (2 * (m + 1)) := by
            dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heHb2
          have heArg3 : e3 regDenseArg = v.val := by
            dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
          have evHdrB := evalExpr_eAdd (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
            (text := text) (evalDenseVar heB3 (by omega))
            (evalDenseVar heHb3 (by omega)) (by omega)
          set e4 := Function.update e3 regTCHdr (base + 1 + denseHb (2 * (m + 1)))
          have heWh4 : e4 regTCW = wHdr := by
            dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
          have heArg4 : e4 regDenseArg = v.val := by
            dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heArg3
          have evBodyB := evalExpr_eAdd (w := w)
            (evalDenseVar (env := e4) (v := regTCHdr) (val := base + 1 + denseHb (2 * (m + 1)))
              (by simp [e4]) (by omega))
            (evalExpr_eMul
              (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
                e4 5 (by omega)) (evalDenseVar heWh4 (by omega)) (by omega)) (by omega)
          set e5 := Function.update e4 regTCBody bodyB
          have heArg5 : e5 regDenseArg = v.val := by
            dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heArg4
          have evV := evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
            (text := text) heArg5 (by have := v.isLt; omega)
          set e6 := Function.update e5 regTCV v.val
          have hF6 : e6 regTCW = wHdr ∧ e6 regTCHdr = base + 1 + denseHb (2 * (m + 1)) ∧
              e6 regTCBody = bodyB := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heWh4
            · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; simp [e4]
            · dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
          have evBaseE6 : ∃ t, evalExpr w enc S_work scratch text e6
              (eAdd (.var regTCBody) (eTCHdr 2)) = some (bodyB, t) := by
            obtain ⟨_, h0e⟩ := evHdrAt e6 hF6.1 hF6.2.1 2 (by decide) 0 rfl
            exact ⟨_, by simpa only [Nat.add_zero] using
              evalExpr_eAdd (evalDenseVar hF6.2.2 (by omega)) h0e (by omega)⟩
          obtain ⟨_, evPR⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
            (text := text) (N := m + 1) (env := e6) evBaseE6
            (evHdrAt (Function.update e6 regDenseBase bodyB)
              (by rw [Function.update_of_ne (by decide)]; exact hF6.1)
              (by rw [Function.update_of_ne (by decide)]; exact hF6.2.1)
              0 (by decide) (denseHb (m + 1)) rfl)
            ⟨_, evalDenseVar (env := Function.update (Function.update e6 regDenseBase bodyB)
              regDenseHb (denseHb (m + 1))) (v := regTCV) (val := v.val)
              (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                  simp [e6])
              (by have := v.isLt; omega)⟩
            (fun env' eB' eH' eA' =>
              ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
                hm1_64 henc hsE eB' eH').2.1 v.val v.isLt eA')
          rw [hr_eq] at evPR
          set r := rank1 E v.val
          have hr_w : r < 2 ^ w := evalExpr_val_lt evPR
          set e7 := Function.update e6 regTCR r
          have hF7 : e7 regTCW = wHdr ∧ e7 regTCHdr = base + 1 + denseHb (2 * (m + 1)) ∧
              e7 regTCBody = bodyB := by
            refine ⟨by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.1,
              by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.2.1,
              by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hF6.2.2⟩
          have evBaseE7 : ∃ t, evalExpr w enc S_work scratch text e7
              (eAdd (.var regTCBody) (eTCHdr 2)) = some (bodyB, t) := by
            obtain ⟨_, h0e⟩ := evHdrAt e7 hF7.1 hF7.2.1 2 (by decide) 0 rfl
            exact ⟨_, by simpa only [Nat.add_zero] using
              evalExpr_eAdd (evalDenseVar hF7.2.2 (by omega)) h0e (by omega)⟩
          set e7a := Function.update (Function.update e7 regDenseBase bodyB)
            regDenseHb (denseHb (m + 1))
          have hF7a : e7a regTCW = wHdr ∧ e7a regTCHdr = base + 1 + denseHb (2 * (m + 1)) ∧
              e7a regTCBody = bodyB := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [e7a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hF7.1
            · dsimp only [e7a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hF7.2.1
            · dsimp only [e7a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hF7.2.2
          have heR7a : e7a regTCR = r := by
            dsimp only [e7a]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp [e7]
          have evBaseSub : ∃ t, evalExpr w enc S_work scratch text e7a
              (eAdd (.var regTCBody) (eTCHdr 4)) = some (bodyB + (cE.length + cW.length), t) := by
            obtain ⟨_, h4e⟩ := evHdrAt e7a hF7a.1 hF7a.2.1 4 (by decide) (cE.length + cW.length) rfl
            exact ⟨_, evalExpr_eAdd (evalDenseVar hF7a.2.2 (by omega)) h4e
              (by have := hsSub.le_length; omega)⟩
          have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
          have hsub_hw : 2 ^ 50 * (S.card - 1 + 16) ^ 6 ≤ 2 ^ w :=
            le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)) hw
          have h2S_eq : 2 * (S.card - 1 + 1) = 2 * S.card := by omega
          obtain ⟨_, evSubPar⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
            (text := text) (N := 2 * (S.card - 1 + 1)) (env := e7a) evBaseSub
            (evHdrAt (Function.update e7a regDenseBase (bodyB + (cE.length + cW.length)))
              (by rw [Function.update_of_ne (by decide)]; exact hF7a.1)
              (by rw [Function.update_of_ne (by decide)]; exact hF7a.2.1)
              1 (by decide) (denseHb (2 * (S.card - 1 + 1))) (by simp [hdr, h2S_eq]))
            ⟨_, evalExpr_eSub
              (evalDenseVar (env := Function.update
                (Function.update e7a regDenseBase (bodyB + (cE.length + cW.length)))
                regDenseHb (denseHb (2 * (S.card - 1 + 1)))) (v := regTCR) (val := r)
                (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                    exact heR7a) hr_w)
              (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
                _ 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))⟩
            (fun env' eB' eH' eA' =>
              (lemma_succinct_tree_explicit (inducedSubtree T S h0)).2
                hsub_hw henc hsSub env' eB' eH' (inducedIdx S h0 v) eA')
          set subPar := ((inducedSubtree T S h0).parent (inducedIdx S h0 v)).val
          have hsp_lt : subPar < S.card := by
            have := ((inducedSubtree T S h0).parent (inducedIdx S h0 v)).isLt; omega
          have evArgSel : ∃ t, evalExpr w enc S_work scratch text e7a
              (eAdd
                (callDense treeParentExpr (eAdd (.var regTCBody) (eTCHdr 4)) (eTCHdr 1)
                  (eSub (.var regTCR) (.const 1)))
                (.const 1)) = some (subPar + 1, t) :=
            ⟨_, evalExpr_eAdd evSubPar
              (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
                e7a 1 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
              (by omega)⟩
          obtain ⟨_, evSel⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
            (text := text) (N := m + 1) (env := e7) evBaseE7
            (evHdrAt (Function.update e7 regDenseBase bodyB)
              (by rw [Function.update_of_ne (by decide)]; exact hF7.1)
              (by rw [Function.update_of_ne (by decide)]; exact hF7.2.1)
              0 (by decide) (denseHb (m + 1)) rfl)
            evArgSel
            (fun env' eB' eH' eA' =>
              ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
                hm1_64 henc hsE eB' eH').2.2 (subPar + 1) (by omega)
                (by rw [hpop_E]; omega) eA')
          have hval_eq : selPos E (subPar + 1) = (T.parent v).val := by
            have := congrArg Fin.val hind
            simpa only [inducedEmb_eq, subPar] using this
          rw [hval_eq] at evSel
          have ev : evalExpr w enc S_work scratch text env treeCompParentExpr =
              some ((T.parent v).val, _) :=
            evalExpr_ite_false (t := .const 0) evArg0 (evalExpr_letIn evTag
              (evalExpr_letIn evBase1 (evalExpr_ite_false evTag0 (evalExpr_letIn evWhdr
                (evalExpr_letIn evHdrB (evalExpr_letIn evBodyB
                  (evalExpr_letIn evV (evalExpr_letIn evPR evSel))))))))
          exact ⟨_, evalExpr_steps_le ev, ev⟩

/-- **Lemma 8 (`lemma:tree_compression`, `main.tex:308-311`)**: For any rooted DFS-numbered tree
`T : RootedTreeDFS m` and nonempty subset `W ⊆ Fin (m + 1)`, there is an encoding occupying
`2 |W| log₂((m + 1) / |W|) + O(|W|) + o(m)` bits that supports `v ∈ W` membership and
`parent(v)` (for `v ∈ W`) in universal constant Word-RAM time `C_q`. -/
theorem lemma_tree_compression :
    ∃ (C_q C_w : ℕ) (err : ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → err m ≤ ε * (m : ℝ)) ∧
      (∀ {m : ℕ} (T : RootedTreeDFS m) (W : Finset (Fin (m + 1))), 1 ≤ W.card →
        ∃ payload : List Bool,
          (payload.length : ℝ) ≤
            2 * (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) +
              (C_w : ℝ) * (W.card : ℝ) + err m ∧
          (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
            2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
            enc.length + 16 < 2 ^ w →
            HasSlice enc base payload →
            ∀ (env : ℕ → ℕ),
              env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
              (∀ (v : Fin (m + 1)), env regDenseArg = v.val →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env treeCompMemExpr =
                    some (if v ∈ W then 1 else 0, t)) ∧
              (∀ (v : Fin (m + 1)), v ∈ W → env regDenseArg = v.val →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env treeCompParentExpr =
                    some ((T.parent v).val, t)))) := by
  refine ⟨max treeCompMemExpr.stepBound treeCompParentExpr.stepBound, 800000010,
    fun m => 2 * ultraTreeOverhead m, ?_, fun {m} T W hW => ?_⟩
  · intro ε hε
    obtain ⟨M₀, hM₀⟩ := ultraTreeOverhead_sublinear (ε / 2) (by linarith)
    exact ⟨M₀, fun m hm => by have := hM₀ m hm; linarith⟩
  · obtain ⟨hspace, hq⟩ := lemma_tree_compression_explicit T W hW
    refine ⟨encodeTreeComp T W, hspace, fun hw henc hs env eB eH => ?_⟩
    obtain ⟨hmem, hpar⟩ := hq hw henc hs env eB eH
    refine ⟨fun v eA => ?_, fun v hv eA => ?_⟩
    · obtain ⟨t, ht1, ht2⟩ := hmem v eA
      exact ⟨t, ht1.trans (le_max_left _ _), ht2⟩
    · obtain ⟨t, ht1, ht2⟩ := hpar v hv eA
      exact ⟨t, ht1.trans (le_max_right _ _), ht2⟩

end Papers.arxiv_1811_01248
