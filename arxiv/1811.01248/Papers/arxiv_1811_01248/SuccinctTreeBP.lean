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
public import Papers.arxiv_1811_01248.SuccinctBitVectorDenseEnc
import Papers.arxiv_1811_01248.SuccinctBitVectorSparseLargeAux
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Parentheses and Macro-Pioneers for DFS-Numbered Rooted Trees

This module develops the balanced-parentheses (BP) foundations for succinct DFS-numbered trees
(`RootedTreeDFS`) in Dmitry Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching*
(`arXiv:1811.01248`):

* Balanced-parentheses sequence `bpOfTree` of length `2(m + 1)` with exact open positions
  `openPos T v = 2 * v - depth T v`, excess `bpExcess`, and the `parent`-via-`bwd_search` theorem.
* The crossing-free graph bound (`≤ 2K`) and macro-pioneer cardinality & block-preservation
  theorems for 2-level `O(1)` Word-RAM BP navigation (used in Lemma 3).

## Main definitions

* `Papers.arxiv_1811_01248.RootedTreeDFS.depth`: vertex depth in a DFS-numbered rooted tree.
* `Papers.arxiv_1811_01248.bpOfTree`: balanced-parentheses bitvector of length `2(m + 1)`.
* `Papers.arxiv_1811_01248.openPos`: DFS open-parenthesis position `2 * v - depth T v`.
* `Papers.arxiv_1811_01248.bpExcess`: prefix excess `2 * rank1 (bpOfTree T) j - (j + 1)`.
* `Papers.arxiv_1811_01248.isMacroPio`: macro-pioneer indicator for BP block size `B₁`.

## Main results

* `Papers.arxiv_1811_01248.bpExcess_parent_spec`: characterization of `openPos T (T.parent v)` via
  nearest preceding excess strictly below `depth T v`.
* `Papers.arxiv_1811_01248.popcount_isMacroPio_le`: at most `2 * ⌈2(m+1)/B₁⌉` macro-pioneers.
* `Papers.arxiv_1811_01248.macroPio_same_target_block`: every far open shares its parent's
  macro-chunk with the last preceding macro-pioneer in the same macro-chunk.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Depth and balanced-parentheses representation of `RootedTreeDFS` -/

/-- Vertex depth in a DFS-numbered rooted tree (`depth 0 = 0`, `depth v = depth (parent v) + 1`). -/
def RootedTreeDFS.depth {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) : ℕ :=
  if h : 0 < v.val then
    have : (T.parent v).val < v.val := T.parent_lt v h
    T.depth (T.parent v) + 1
  else 0
termination_by v.val

theorem RootedTreeDFS.depth_zero {m : ℕ} (T : RootedTreeDFS m) : T.depth 0 = 0 := by
  rw [RootedTreeDFS.depth]; simp

theorem RootedTreeDFS.depth_pos {m : ℕ} (T : RootedTreeDFS m) {v : Fin (m + 1)} (hv : 0 < v.val) :
    T.depth v = T.depth (T.parent v) + 1 := by
  rw [RootedTreeDFS.depth]; simp [hv]

theorem RootedTreeDFS.depth_le_val {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    T.depth v ≤ v.val := by
  suffices ∀ k (v : Fin (m + 1)), v.val ≤ k → T.depth v ≤ v.val from this v.val v le_rfl
  intro k; induction k with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hv0, T.depth_zero]; omega
  | succ k ih =>
    intro v hv
    by_cases h0 : 0 < v.val
    · rw [T.depth_pos h0]
      have hlt := T.parent_lt v h0
      have := ih (T.parent v) (by omega)
      omega
    · have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hv0, T.depth_zero]; omega

theorem RootedTreeDFS.depth_le_of_isAncestor {m : ℕ} (T : RootedTreeDFS m) {u v : Fin (m + 1)}
    (h : T.isAncestor u v) : T.depth u ≤ T.depth v := by
  rcases (T.isAncestor_iff u v).mp h with ⟨k, rfl⟩
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : 0 < (T.parent^[k] v).val
    · have := T.depth_pos h0; omega
    · have hz : T.parent^[k] v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hz, T.parent_zero, T.depth_zero]; exact Nat.zero_le _

theorem RootedTreeDFS.depth_lt_of_isAncestor_ne {m : ℕ} (T : RootedTreeDFS m) {u v : Fin (m + 1)}
    (h : T.isAncestor u v) (hne : u ≠ v) : T.depth u < T.depth v := by
  rcases (T.isAncestor_iff u v).mp h with ⟨k, rfl⟩
  clear h
  cases k with
  | zero => exact absurd rfl hne
  | succ k =>
    rw [Function.iterate_succ_apply]
    have hv : 0 < v.val := by
      by_contra h0
      have hv0 : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hfix : ∀ t, T.parent^[t] 0 = 0 := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih, T.parent_zero]
      rw [hv0, hfix (k + 1)] at hne
      exact hne rfl
    have h1 := T.depth_le_of_isAncestor
      ((T.isAncestor_iff (T.parent^[k] (T.parent v)) (T.parent v)).mpr ⟨k, rfl⟩)
    rw [T.depth_pos hv]; omega

theorem RootedTreeDFS.parent_succ_isAncestor {m : ℕ} (T : RootedTreeDFS m) {v : ℕ} (hv : v < m) :
    T.isAncestor (T.parent ⟨v + 1, by omega⟩) ⟨v, by omega⟩ := by
  have hlt := T.parent_lt ⟨v + 1, by omega⟩ (by simp)
  exact T.isAncestor_of_between (T.isAncestor_parent ⟨v + 1, by omega⟩) (by simp at hlt ⊢; omega)
    (by simp)

theorem RootedTreeDFS.depth_parent_succ_le {m : ℕ} (T : RootedTreeDFS m) {v : ℕ} (hv : v < m) :
    T.depth (T.parent ⟨v + 1, by omega⟩) ≤ T.depth ⟨v, by omega⟩ :=
  T.depth_le_of_isAncestor (T.parent_succ_isAncestor hv)

theorem RootedTreeDFS.depth_succ_le_succ {m : ℕ} (T : RootedTreeDFS m) {v : ℕ} (hv : v < m) :
    T.depth ⟨v + 1, by omega⟩ ≤ T.depth ⟨v, by omega⟩ + 1 := by
  rw [T.depth_pos (by simp)]
  have := T.depth_parent_succ_le hv; omega

/-- Open-parenthesis position of vertex `v` in `bpOfTree T`: `2 * v - depth T v`. -/
def openPos {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) : ℕ :=
  2 * v.val - T.depth v

theorem openPos_zero {m : ℕ} (T : RootedTreeDFS m) : openPos T 0 = 0 := by
  simp [openPos, T.depth_zero]

theorem openPos_succ_eq {m : ℕ} (T : RootedTreeDFS m) {v : ℕ} (hv : v < m) :
    openPos T ⟨v + 1, by omega⟩ =
      openPos T ⟨v, by omega⟩ + (T.depth ⟨v, by omega⟩ -
        T.depth (T.parent ⟨v + 1, by omega⟩)) + 1 := by
  have hd1 : T.depth ⟨v, by omega⟩ ≤ v := T.depth_le_val ⟨v, by omega⟩
  have hd2 : T.depth ⟨v + 1, by omega⟩ ≤ v + 1 := T.depth_le_val ⟨v + 1, by omega⟩
  have hdp := T.depth_pos (v := ⟨v + 1, by omega⟩) (by simp)
  have hle := T.depth_parent_succ_le hv
  dsimp only [openPos]
  omega

theorem openPos_strictMono {m : ℕ} (T : RootedTreeDFS m) {u v : Fin (m + 1)} (h : u.val < v.val) :
    openPos T u < openPos T v := by
  suffices ∀ d (u v : Fin (m + 1)), v.val - u.val = d → u.val < v.val → openPos T u < openPos T v
    from this (v.val - u.val) u v rfl h
  intro d; induction d with
  | zero => intro u v hd hlt; omega
  | succ k ih =>
    intro u v hd hlt
    have hv_pos : 0 < v.val := by omega
    have hstep := openPos_succ_eq T (v := v.val - 1) (by have := v.isLt; omega)
    have hv_eq : (⟨v.val - 1 + 1, by have := v.isLt; omega⟩ : Fin (m + 1)) = v :=
      Fin.ext (by dsimp only; omega)
    rw [hv_eq] at hstep
    by_cases hk0 : k = 0
    · have hu_eq : (⟨v.val - 1, by have := v.isLt; omega⟩ : Fin (m + 1)) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hu_eq] at hstep; omega
    · have hih := ih u ⟨v.val - 1, by have := v.isLt; omega⟩ (by simp; omega) (by simp; omega)
      omega

theorem openPos_lt {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    openPos T v < 2 * (m + 1) := by
  dsimp only [openPos]; have := v.isLt; omega

/-- List form of the balanced-parentheses encoding of `T` (`true` = `(`, `false` = `)`). -/
def bpListOfTree {m : ℕ} (T : RootedTreeDFS m) : List Bool :=
  true ::
    (((List.range m).map fun v =>
      if hv : v < m then
        List.replicate (T.depth ⟨v, by omega⟩ - T.depth (T.parent ⟨v + 1, by omega⟩)) false ++
          [true]
      else []).flatten) ++
    List.replicate (T.depth ⟨m, by omega⟩ + 1) false

private theorem bpChunk_sum_len {m : ℕ} (T : RootedTreeDFS m) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (((List.range k).map fun v =>
        if hv : v < m then
          List.replicate (T.depth ⟨v, by omega⟩ - T.depth (T.parent ⟨v + 1, by omega⟩)) false ++
            [true]
        else []).map List.length).sum = openPos T ⟨k, by omega⟩ := by
  intro k; induction k with
  | zero => intro _; simp [openPos_zero]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ih (by omega)]
    have hkm : k < m := by omega
    simp only [hkm, ↓reduceDIte, List.length_append, List.length_replicate, List.length_singleton]
    have hstep := openPos_succ_eq T hkm
    omega

private theorem bpChunk_sum_true {m : ℕ} (T : RootedTreeDFS m) :
    ∀ k ≤ m,
      (((List.range k).map fun v =>
        if hv : v < m then
          List.replicate (T.depth ⟨v, by omega⟩ - T.depth (T.parent ⟨v + 1, by omega⟩)) false ++
            [true]
        else []).map fun l => l.count true).sum = k := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, ih (by omega)]
    have hkm : k < m := by omega
    simp [hkm, List.count_append, List.count_replicate]

theorem length_bpListOfTree {m : ℕ} (T : RootedTreeDFS m) :
    (bpListOfTree T).length = 2 * (m + 1) := by
  unfold bpListOfTree
  rw [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
    List.length_flatten, bpChunk_sum_len T m le_rfl]
  dsimp only [openPos]
  have := T.depth_le_val ⟨m, by omega⟩
  simp only at this ⊢; omega

theorem count_true_bpListOfTree {m : ℕ} (T : RootedTreeDFS m) :
    (bpListOfTree T).count true = m + 1 := by
  unfold bpListOfTree
  rw [List.cons_append, List.count_cons, List.count_append, List.count_replicate,
    count_flatten_eq_sum, bpChunk_sum_true T m le_rfl]
  simp

private theorem bpListOfTree_prefix_open {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    (bpListOfTree T)[openPos T v]'(by rw [length_bpListOfTree]; exact openPos_lt T v) = true ∧
    ((bpListOfTree T).take (openPos T v)).count true = v.val := by
  let chunk : ℕ → List Bool := fun u =>
    if hv : u < m then
      List.replicate (T.depth ⟨u, by omega⟩ - T.depth (T.parent ⟨u + 1, by omega⟩)) false ++ [true]
    else []
  let mid : List Bool := ((List.range m).map chunk).flatten
  have hbp : bpListOfTree T =
      [true] ++ mid ++ List.replicate (T.depth ⟨m, by omega⟩ + 1) false := rfl
  rcases v with ⟨val, hval_lt⟩
  cases val with
  | zero =>
    have hvz : (⟨0, hval_lt⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [hvz]
    simp [openPos_zero, bpListOfTree]
  | succ k =>
    have hkm : k < m := by omega
    set gap := T.depth ⟨k, by omega⟩ - T.depth (T.parent ⟨k + 1, by omega⟩)
    have hpre_len : (((List.range m).map chunk).take k |>.map List.length).sum =
        openPos T ⟨k, by omega⟩ := by
      rw [← List.map_take, take_range_of_le hkm.le]
      exact bpChunk_sum_len T k hkm.le
    have hmid_len : mid.length = openPos T ⟨m, by omega⟩ := by
      dsimp only [mid]; rw [List.length_flatten]; exact bpChunk_sum_len T m le_rfl
    have hpos_eq : openPos T ⟨k + 1, by omega⟩ = 1 + (openPos T ⟨k, by omega⟩ + gap) := by
      have := openPos_succ_eq T hkm; dsimp only [gap]; omega
    have hidx_mid : openPos T ⟨k, by omega⟩ + gap < mid.length := by
      have hle : openPos T ⟨k + 1, by omega⟩ ≤ openPos T ⟨m, by omega⟩ := by
        by_cases hlast : k + 1 = m
        · subst hlast; exact le_rfl
        · exact (openPos_strictMono T (u := ⟨k + 1, by omega⟩) (v := ⟨m, by omega⟩)
            (by simp; omega)).le
      omega
    have hchunk_k : ((List.range m).map chunk)[k]'(by simp [hkm]) =
        List.replicate gap false ++ [true] := by
      simp [chunk, hkm, gap]
    have hget_mid : mid[openPos T ⟨k, by omega⟩ + gap]'hidx_mid = true := by
      have hpos_ck : gap < (((List.range m).map chunk)[k]'(by simp [hkm])).length := by
        rw [hchunk_k]; simp
      have hg := flatten_getElem_at ((List.range m).map chunk) (t := k) (pos := gap)
        (by simp [hkm]) hpos_ck (by rw [hpre_len]; exact hidx_mid)
      have hval : (((List.range m).map chunk)[k]'(by simp [hkm]))[gap]'hpos_ck = true := by
        have : some ((((List.range m).map chunk)[k]'(by simp [hkm]))[gap]'hpos_ck) = some true := by
          rw [← List.getElem?_eq_getElem hpos_ck, hchunk_k, List.getElem?_append_right (by simp)]
          simp
        exact Option.some.inj this
      rw [hval] at hg
      have hsome : some (mid[openPos T ⟨k, by omega⟩ + gap]'hidx_mid) = some true := by
        rw [← List.getElem?_eq_getElem hidx_mid, ← hpre_len,
          List.getElem?_eq_getElem (by rw [hpre_len]; exact hidx_mid), hg]
      exact Option.some.inj hsome
    have htk_mid : (mid.take (openPos T ⟨k, by omega⟩ + gap)).count true = k := by
      have hpos_ck : gap ≤ (((List.range m).map chunk)[k]'(by simp [hkm])).length := by
        rw [hchunk_k]; simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      have htk := flatten_take_at ((List.range m).map chunk) (t := k) (pos := gap)
        (by simp [hkm]) hpos_ck
      rw [hpre_len] at htk
      rw [htk, List.count_append, count_flatten_eq_sum]
      have h1 : ((((List.range m).map chunk).take k).map fun l => l.count true).sum = k := by
        rw [← List.map_take, take_range_of_le hkm.le]; exact bpChunk_sum_true T k hkm.le
      have h2 : ((((List.range m).map chunk)[k]'(by simp [hkm])).take gap).count true = 0 := by
        rw [hchunk_k, List.take_append_of_le_length (by simp), List.take_replicate,
          min_self, List.count_replicate]; simp
      rw [h1, h2, Nat.add_zero]
    constructor
    · have hsome : some ((bpListOfTree T)[openPos T ⟨k + 1, by omega⟩]'(by
          rw [length_bpListOfTree]; exact openPos_lt T _)) = some true := by
        rw [← List.getElem?_eq_getElem, hbp, List.append_assoc, hpos_eq,
          List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
          List.getElem?_append_left hidx_mid, List.getElem?_eq_getElem hidx_mid, hget_mid]
      exact Option.some.inj hsome
    · rw [hbp, List.append_assoc, hpos_eq, List.take_append, List.length_singleton,
        List.take_of_length_le (by simp), Nat.add_sub_cancel_left,
        List.take_append_of_le_length hidx_mid.le, List.count_append, htk_mid]
      simp; omega

private theorem bpListOfTree_between_false {m : ℕ} (T : RootedTreeDFS m) {j : ℕ}
    (hj : j < 2 * (m + 1)) (hnot : ∀ v : Fin (m + 1), openPos T v ≠ j) :
    (bpListOfTree T)[j]'(by rw [length_bpListOfTree]; exact hj) = false := by
  by_contra hne
  have htrue : (bpListOfTree T)[j]'(by rw [length_bpListOfTree]; exact hj) = true := by
    cases h : (bpListOfTree T)[j]'(by rw [length_bpListOfTree]; exact hj) <;> simp_all
  -- Count trues before `j`: it must be `< m + 1`, giving a vertex `v` whose `openPos T v = j`!
  set k := ((bpListOfTree T).take j).count true
  have hk_lt : k < m + 1 := by
    have hsplit : bpListOfTree T = (bpListOfTree T).take j ++
        (bpListOfTree T)[j]'(by rw [length_bpListOfTree]; exact hj) ::
          (bpListOfTree T).drop (j + 1) := by
      have ha := List.take_append_getElem (by rw [length_bpListOfTree]; exact hj :
        j < (bpListOfTree T).length)
      have hb := List.take_append_drop (j + 1) (bpListOfTree T)
      rw [← ha, List.append_assoc, List.singleton_append] at hb; exact hb.symm
    have hcnt := count_true_bpListOfTree T
    conv_lhs at hcnt => rw [hsplit]
    rw [List.count_append, List.count_cons, htrue] at hcnt; simp at hcnt; omega
  have hvk := bpListOfTree_prefix_open T ⟨k, hk_lt⟩
  have heq : openPos T ⟨k, hk_lt⟩ = j := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hsub : (bpListOfTree T).take j =
          (bpListOfTree T).take (openPos T ⟨k, hk_lt⟩) ++
            (bpListOfTree T)[openPos T ⟨k, hk_lt⟩]'(by
              rw [length_bpListOfTree]; exact openPos_lt T _) ::
            ((bpListOfTree T).drop (openPos T ⟨k, hk_lt⟩ + 1)).take
              (j - (openPos T ⟨k, hk_lt⟩ + 1)) := by
        have hlen : openPos T ⟨k, hk_lt⟩ < (bpListOfTree T).length := by
          rw [length_bpListOfTree]; exact openPos_lt T _
        have ha := List.take_append_getElem hlen
        have hb := List.take_append_drop (openPos T ⟨k, hk_lt⟩ + 1) (bpListOfTree T)
        rw [← ha, List.append_assoc, List.singleton_append] at hb
        have htk := congrArg (List.take j) hb.symm
        conv_rhs at htk =>
          rw [List.take_append,
            List.take_of_length_le (by rw [List.length_take_of_le hlen.le]; omega),
            List.length_take_of_le hlen.le,
            show j - openPos T ⟨k, hk_lt⟩ = (j - (openPos T ⟨k, hk_lt⟩ + 1)) + 1 by omega,
            List.take_succ_cons]
        exact htk
      have hk_eq : k = ((bpListOfTree T).take j).count true := rfl
      rw [hsub, List.count_append, List.count_cons, hvk.1, hvk.2] at hk_eq; simp at hk_eq
    · have hsub : (bpListOfTree T).take (openPos T ⟨k, hk_lt⟩) =
          (bpListOfTree T).take j ++
            (bpListOfTree T)[j]'(by rw [length_bpListOfTree]; exact hj) ::
            ((bpListOfTree T).drop (j + 1)).take (openPos T ⟨k, hk_lt⟩ - (j + 1)) := by
        have hlen : j < (bpListOfTree T).length := by rw [length_bpListOfTree]; exact hj
        have ha := List.take_append_getElem hlen
        have hb := List.take_append_drop (j + 1) (bpListOfTree T)
        rw [← ha, List.append_assoc, List.singleton_append] at hb
        have htk := congrArg (List.take (openPos T ⟨k, hk_lt⟩)) hb.symm
        conv_rhs at htk =>
          rw [List.take_append,
            List.take_of_length_le (by rw [List.length_take_of_le hlen.le]; omega),
            List.length_take_of_le hlen.le,
            show openPos T ⟨k, hk_lt⟩ - j = (openPos T ⟨k, hk_lt⟩ - (j + 1)) + 1 by omega,
            List.take_succ_cons]
        exact htk
      have h2 := hvk.2
      rw [hsub, List.count_append, List.count_cons, htrue] at h2; simp at h2; omega
  exact hnot ⟨k, hk_lt⟩ heq

/-- Balanced-parentheses bitvector `bpOfTree T : Fin (2 * (m + 1)) → Bool` (`true` = `(`,
`false` = `)`). -/
def bpOfTree {m : ℕ} (T : RootedTreeDFS m) : Fin (2 * (m + 1)) → Bool :=
  fun i => (bpListOfTree T)[i.val]'(by rw [length_bpListOfTree]; exact i.isLt)

theorem bpOfTree_openPos {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    bpOfTree T ⟨openPos T v, openPos_lt T v⟩ = true :=
  (bpListOfTree_prefix_open T v).1

/-- Entry `openPos T v` of `bpListOfTree T` is `true` (`(`). -/
theorem bpListOfTree_openPos {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    (bpListOfTree T)[openPos T v]'(by rw [length_bpListOfTree]; exact openPos_lt T v) = true :=
  (bpListOfTree_prefix_open T v).1

theorem bpOfTree_eq_true_iff {m : ℕ} (T : RootedTreeDFS m) (j : Fin (2 * (m + 1))) :
    bpOfTree T j = true ↔ ∃ v : Fin (m + 1), openPos T v = j.val := by
  constructor
  · intro ht
    by_contra hno; push Not at hno
    have hf := bpListOfTree_between_false T j.isLt hno
    exact Bool.false_ne_true (hf.symm.trans ht)
  · rintro ⟨v, hv⟩
    have hfin : (⟨openPos T v, openPos_lt T v⟩ : Fin (2 * (m + 1))) = j := Fin.ext hv
    rw [← hfin]; exact bpOfTree_openPos T v

theorem rank1_bpOfTree_eq_count {m : ℕ} (T : RootedTreeDFS m) {j : ℕ} (hj : j < 2 * (m + 1)) :
    rank1 (bpOfTree T) j = ((bpListOfTree T).take (j + 1)).count true := by
  have hbij : rank1 (bpOfTree T) j =
      ((Finset.range (j + 1)).filter fun i =>
        if hi : i < 2 * (m + 1) then bpOfTree T ⟨i, hi⟩ = true else False).card := by
    rw [rank1_eq_card_filter]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      exact ⟨by omega, by simp [x.isLt, hx.2]⟩
    · intro x _ y _ heq; exact Fin.ext heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hilt : i < 2 * (m + 1) := by omega
      simp only [hilt, ↓reduceDIte] at hi
      exact ⟨⟨i, hilt⟩, by simp [Finset.mem_filter, hi.2]; omega, rfl⟩
  rw [hbij]
  have hgen : ∀ k ≤ 2 * (m + 1),
      ((Finset.range k).filter fun i =>
        if hi : i < 2 * (m + 1) then bpOfTree T ⟨i, hi⟩ = true else False).card =
      ((bpListOfTree T).take k).count true := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < 2 * (m + 1) := by omega
      rw [Finset.range_add_one, Finset.filter_insert]
      have hstep : ((bpListOfTree T).take (k + 1)).count true =
          ((bpListOfTree T).take k).count true +
            if (bpListOfTree T)[k]'(by rw [length_bpListOfTree]; exact hklt) = true
            then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem (by rw [length_bpListOfTree]; exact hklt),
          List.count_append, List.count_singleton]
        cases (bpListOfTree T)[k]'(by rw [length_bpListOfTree]; exact hklt) <;> simp
      rw [hstep, ← ih (by omega)]
      simp only [hklt, ↓reduceDIte, bpOfTree]
      split_ifs with ht
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
  exact hgen (j + 1) (by omega)

theorem popcount_bpOfTree {m : ℕ} (T : RootedTreeDFS m) : popcount (bpOfTree T) = m + 1 := by
  have h1 : popcount (bpOfTree T) = rank1 (bpOfTree T) (2 * (m + 1) - 1) := by
    rw [popcount_eq_card_filter, rank1_eq_card_filter]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by have := x.isLt; omega, h⟩, fun h => h.2⟩
  rw [h1, rank1_bpOfTree_eq_count T (by omega), show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega,
    List.take_of_length_le (by rw [length_bpListOfTree]), count_true_bpListOfTree]

theorem rank1_bpOfTree_openPos {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    rank1 (bpOfTree T) (openPos T v) = v.val + 1 := by
  rw [rank1_bpOfTree_eq_count T (openPos_lt T v)]
  have hlen : openPos T v < (bpListOfTree T).length := by
    rw [length_bpListOfTree]; exact openPos_lt T v
  rw [List.take_succ_eq_append_getElem hlen, List.count_append, List.count_singleton,
    (bpListOfTree_prefix_open T v).1, (bpListOfTree_prefix_open T v).2]
  simp

theorem selPos_bpOfTree {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    selPos (bpOfTree T) (v.val + 1) = openPos T v := by
  have hs1 : select1 (bpOfTree T) (v.val + 1) = some ⟨openPos T v, openPos_lt T v⟩ :=
    (select1_eq_some_iff _ _ _).mpr ⟨bpOfTree_openPos T v, rank1_bpOfTree_openPos T v⟩
  have hs2 := select1_eq_some_selPos (bpOfTree T) (Nat.succ_pos v.val)
    (by rw [popcount_bpOfTree]; exact v.isLt)
  exact congrArg Fin.val (Option.some.inj (hs2.symm.trans hs1))

/-- Prefix excess `2 * rank1 (bpOfTree T) j - (j + 1)` at position `j < 2 * (m + 1)`. -/
def bpExcess {m : ℕ} (T : RootedTreeDFS m) (j : ℕ) : ℕ :=
  2 * rank1 (bpOfTree T) j - (j + 1)

theorem bpExcess_eq {m : ℕ} (T : RootedTreeDFS m) (j : ℕ) :
    bpExcess T j = 2 * rank1 (bpOfTree T) j - (j + 1) := by
  unfold bpExcess; rfl

theorem rank1_bpOfTree_between {m : ℕ} (T : RootedTreeDFS m) {v : ℕ} (hv : v < m) {j : ℕ}
    (hlo : openPos T ⟨v, by omega⟩ ≤ j) (hhi : j < openPos T ⟨v + 1, by omega⟩) :
    rank1 (bpOfTree T) j = v + 1 := by
  have h1 : v + 1 ≤ rank1 (bpOfTree T) j := by
    have := rank1_mono (bpOfTree T) hlo
    rwa [rank1_bpOfTree_openPos] at this
  have h2 : rank1 (bpOfTree T) j ≤ v + 1 := by
    have hlt := openPos_lt T ⟨v + 1, by omega⟩
    have hlen : openPos T ⟨v + 1, by omega⟩ < (bpListOfTree T).length := by
      rw [length_bpListOfTree]; exact hlt
    rw [rank1_bpOfTree_eq_count T (by omega)]
    have hsub : (bpListOfTree T).take (openPos T ⟨v + 1, by omega⟩) =
        (bpListOfTree T).take (j + 1) ++
          ((bpListOfTree T).drop (j + 1)).take (openPos T ⟨v + 1, by omega⟩ - (j + 1)) := by
      rw [← List.take_add, show j + 1 + (openPos T ⟨v + 1, by omega⟩ - (j + 1)) =
        openPos T ⟨v + 1, by omega⟩ by omega]
    have hc := (bpListOfTree_prefix_open T ⟨v + 1, by omega⟩).2
    rw [hsub, List.count_append] at hc; simp only at hc; omega
  omega

theorem rank1_bpOfTree_after_last {m : ℕ} (T : RootedTreeDFS m) {j : ℕ}
    (hlo : openPos T ⟨m, by omega⟩ ≤ j) (_hhi : j < 2 * (m + 1)) :
    rank1 (bpOfTree T) j = m + 1 := by
  have h1 : m + 1 ≤ rank1 (bpOfTree T) j := by
    have := rank1_mono (bpOfTree T) hlo
    rwa [rank1_bpOfTree_openPos] at this
  have h2 : rank1 (bpOfTree T) j ≤ m + 1 := by
    have hle := rank1_le_popcount (bpOfTree T) j
    rwa [popcount_bpOfTree T] at hle
  omega

theorem two_mul_rank1_bpOfTree_ge {m : ℕ} (T : RootedTreeDFS m) {j : ℕ} (hj : j < 2 * (m + 1)) :
    j + 1 ≤ 2 * rank1 (bpOfTree T) j := by
  by_cases hlast : openPos T ⟨m, by omega⟩ ≤ j
  · rw [rank1_bpOfTree_after_last T hlast hj]; omega
  · -- Find largest `v < m` with `openPos T v ≤ j < openPos T (v + 1)`
    let S := Finset.univ.filter fun v : Fin (m + 1) => openPos T v ≤ j
    have hne : S.Nonempty := ⟨0, by simp [S, openPos_zero]⟩
    obtain ⟨vmax, hmem, hmax⟩ := Finset.exists_max_image S Fin.val hne
    have hlo : openPos T vmax ≤ j := (Finset.mem_filter.mp hmem).2
    have hvm : vmax.val < m := by
      have hv_le : vmax.val ≤ m := Nat.le_of_lt_succ vmax.isLt
      by_contra heq
      have hve : vmax = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hve] at hlo; exact hlast hlo
    have hhi : j < openPos T ⟨vmax.val + 1, by omega⟩ := by
      by_contra hge; push Not at hge
      have := hmax ⟨vmax.val + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      simp at this
    have hlo' : openPos T ⟨vmax.val, by omega⟩ ≤ j := hlo
    rw [rank1_bpOfTree_between T hvm hlo' hhi]
    have hstep := openPos_succ_eq T hvm
    have hd_le : T.depth ⟨vmax.val, by omega⟩ ≤ vmax.val := T.depth_le_val ⟨vmax.val, by omega⟩
    dsimp only [openPos] at hstep hhi ⊢
    omega

theorem bpExcess_openPos {m : ℕ} (T : RootedTreeDFS m) (v : Fin (m + 1)) :
    bpExcess T (openPos T v) = T.depth v + 1 := by
  unfold bpExcess
  rw [rank1_bpOfTree_openPos]
  dsimp only [openPos]
  have := T.depth_le_val v
  omega

theorem bpExcess_parent_spec {m : ℕ} (T : RootedTreeDFS m) {v : Fin (m + 1)} (hv : 0 < v.val) :
    bpExcess T (openPos T (T.parent v)) = T.depth v ∧
    (∀ k, openPos T (T.parent v) ≤ k → k < openPos T v → T.depth v ≤ bpExcess T k) ∧
    (0 < openPos T (T.parent v) → bpExcess T (openPos T (T.parent v) - 1) = T.depth v - 1) := by
  set p := T.parent v
  have hp_lt : p.val < v.val := T.parent_lt v hv
  have hdv : T.depth v = T.depth p + 1 := T.depth_pos hv
  refine ⟨by rw [bpExcess_openPos, hdv], ?_, ?_⟩
  · intro k hk_lo hk_hi
    -- Find largest vertex `u` with `openPos T u ≤ k`
    let S := Finset.univ.filter fun u : Fin (m + 1) => openPos T u ≤ k
    have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lo⟩⟩
    obtain ⟨u, hmem, hmax⟩ := Finset.exists_max_image S Fin.val hne
    have hu_lo : openPos T u ≤ k := (Finset.mem_filter.mp hmem).2
    have hp_le_u : p.val ≤ u.val := hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lo⟩)
    have hu_lt_v : u.val < v.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have : v = u := Fin.ext heq; rw [this] at hk_hi; omega
      · have := openPos_strictMono T hlt; omega
    have hum : u.val < m := lt_of_lt_of_le hu_lt_v (Nat.le_of_lt_succ v.isLt)
    have hu_hi : k < openPos T ⟨u.val + 1, by omega⟩ := by
      by_contra hge; push Not at hge
      have := hmax ⟨u.val + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      simp at this
    rw [bpExcess, rank1_bpOfTree_between T hum hu_lo hu_hi]
    have hstep := openPos_succ_eq T hum
    -- `p` is an ancestor of `⟨u + 1, _⟩` since `p < u + 1 ≤ v` and `p` is an ancestor of `v`!
    have hp_anc_u1 : T.isAncestor p ⟨u.val + 1, by omega⟩ :=
      T.isAncestor_of_between (T.isAncestor_parent v) (by simp; omega) (by simp; omega)
    have hp_ne_u1 : p ≠ ⟨u.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hpa : T.isAncestor p (T.parent ⟨u.val + 1, by omega⟩) := by
      rcases (T.isAncestor_iff _ _).mp hp_anc_u1 with ⟨t, ht⟩
      cases t with
      | zero => exact absurd ht.symm hp_ne_u1
      | succ t => rw [Function.iterate_succ_apply] at ht; exact (T.isAncestor_iff _ _).mpr ⟨t, ht⟩
    have hdp_le : T.depth p ≤ T.depth (T.parent ⟨u.val + 1, by omega⟩) :=
      T.depth_le_of_isAncestor hpa
    have hd_u_le : T.depth ⟨u.val, by omega⟩ ≤ u.val := T.depth_le_val ⟨u.val, by omega⟩
    have hdp_u1_le := T.depth_parent_succ_le hum
    dsimp only [openPos] at hstep hu_hi ⊢
    omega
  · intro hp_pos
    have hp_lt_N := openPos_lt T p
    have hstep_rk : rank1 (bpOfTree T) (openPos T p) =
        rank1 (bpOfTree T) (openPos T p - 1) + 1 := by
      rw [rank1_bpOfTree_eq_count T hp_lt_N, rank1_bpOfTree_eq_count T (by omega),
        show openPos T p - 1 + 1 = openPos T p by omega]
      rw [List.take_succ_eq_append_getElem (by rw [length_bpListOfTree]; exact hp_lt_N),
        List.count_append, List.count_singleton, (bpListOfTree_prefix_open T p).1]
      simp
    have hexc_p := bpExcess_openPos T p
    have hge1 := two_mul_rank1_bpOfTree_ge T (j := openPos T p - 1) (by omega)
    unfold bpExcess at hexc_p ⊢
    omega

/-! ## Crossing-free pair bound and macro-pioneers -/

/-- Every crossing-free set of directed pairs `(a, b)` with `l ≤ a < b < r` and `r - l ≥ 2` has
cardinality at most `2 * (r - l) - 3`. -/
private theorem crossingFree_card_le_interval :
    ∀ n l r : ℕ, r - l = n → 2 ≤ n →
    ∀ E : Finset (ℕ × ℕ),
      (∀ e ∈ E, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < r) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) →
      E.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l r hrl hn E hmem hnc
    by_cases hn2 : n = 2
    · have hsub : E ⊆ {(l, l + 1)} := by
        intro e he; obtain ⟨h1, h2, h3⟩ := hmem e he
        simp only [Finset.mem_singleton]; ext <;> simp <;> omega
      have := Finset.card_le_card hsub; simp at this; omega
    · -- `n ≥ 3`: remove spanning edge `(l, r - 1)` if present, then pick maximal-span edge
      set E' := E.erase (l, r - 1)
      have hE_le : E.card ≤ E'.card + 1 := by
        by_cases hsp : (l, r - 1) ∈ E
        · rw [Finset.card_erase_of_mem hsp]; have := Finset.card_pos.mpr ⟨_, hsp⟩; omega
        · have hEq : E' = E := Finset.erase_eq_of_notMem hsp; rw [hEq]; omega
      by_cases hne : E'.Nonempty
      · obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image E' (fun e => e.2 - e.1) hne
        have he₀E : e₀ ∈ E := Finset.mem_of_mem_erase he₀
        obtain ⟨ha_l, hab, hb_r⟩ := hmem e₀ he₀E
        have hne_sp : e₀ ≠ (l, r - 1) := Finset.ne_of_mem_erase he₀
        have hspan_lt : e₀.2 - e₀.1 < n - 1 := by
          by_contra hge
          have h1 : e₀.1 = l := by omega
          have h2 : e₀.2 = r - 1 := by omega
          exact hne_sp (Prod.ext h1 h2)
        set a := e₀.1
        set b := e₀.2
        set E_mid := E'.filter fun e => a ≤ e.1 ∧ e.2 ≤ b
        set E_out := E'.filter fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b)
        have hE'_card : E'.card = E_mid.card + E_out.card :=
          (Finset.card_filter_add_card_filter_not (s := E') (p := fun e => a ≤ e.1 ∧ e.2 ≤ b)).symm
        -- `E_mid` lives on `[a, b + 1)` of span `n₂ = b + 1 - a` (`2 ≤ n₂ < n`)
        have hmid_le : E_mid.card ≤ 2 * (b + 1 - a) - 3 :=
          ih (b + 1 - a) (by omega) a (b + 1) (by omega) (by omega) E_mid
            (fun e he => by
              have ⟨he', h1, h2⟩ := Finset.mem_filter.mp he
              have ⟨_, h3, _⟩ := hmem e (Finset.mem_of_mem_erase he')
              exact ⟨h1, h3, by omega⟩)
            (fun e₁ h1 e₂ h2 => hnc e₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
              e₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1))
        -- Every `e ∈ E_out` satisfies `e.2 ≤ a ∨ b ≤ e.1` (by maximality of `e₀` and `hnc`)
        have hout_disj : ∀ e ∈ E_out, e.2 ≤ a ∨ b ≤ e.1 := by
          intro e he
          have ⟨he', hnot⟩ := Finset.mem_filter.mp he
          have heE := Finset.mem_of_mem_erase he'
          have ⟨_, hlt, _⟩ := hmem e heE
          have hm := hmax e he'
          by_contra hbad; push Not at hbad
          obtain ⟨hgt_a, hlt_b⟩ := hbad
          by_cases h1 : e.1 < a
          · by_cases h2 : e.2 < b
            · exact hnc e heE e₀ he₀E ⟨h1, hgt_a, h2⟩
            · omega
          · by_cases h2 : b < e.2
            · by_cases h3 : a < e.1
              · exact hnc e₀ he₀E e heE ⟨h3, hlt_b, h2⟩
              · omega
            · exact hnot ⟨by omega, by omega⟩
        -- Collapse `[a, b]` to `a` via `φ(x) = if x ≤ a then x else x - (b - a)`
        let φ : ℕ → ℕ := fun x => if x ≤ a then x else x - (b - a)
        let ψ : ℕ × ℕ → ℕ × ℕ := fun e => (φ e.1, φ e.2)
        have hφ_inj : Set.InjOn ψ (E_out : Set (ℕ × ℕ)) := by
          intro e₁ h1 e₂ h2 heq
          have he1 := hout_disj e₁ h1; have he2 := hout_disj e₂ h2
          have ⟨_, hl1, _⟩ := hmem e₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
          have ⟨_, hl2, _⟩ := hmem e₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1)
          have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq
          dsimp only [ψ, φ] at hf1 hf2
          rcases he1 with h1L | h1R <;> rcases he2 with h2L | h2R
          · simp only [show e₁.1 ≤ a by omega, show e₁.2 ≤ a by omega, show e₂.1 ≤ a by omega,
              show e₂.2 ≤ a by omega, ↓reduceIte] at hf1 hf2
            exact Prod.ext hf1 hf2
          · simp only [show e₁.1 ≤ a by omega, show ¬ e₂.1 ≤ a by omega, ↓reduceIte] at hf1
            omega
          · simp only [show ¬ e₁.1 ≤ a by omega, show e₂.1 ≤ a by omega, ↓reduceIte] at hf1
            omega
          · simp only [show ¬ e₁.1 ≤ a by omega, show ¬ e₁.2 ≤ a by omega,
              show ¬ e₂.1 ≤ a by omega, show ¬ e₂.2 ≤ a by omega, ↓reduceIte] at hf1 hf2
            exact Prod.ext (by omega) (by omega)
        have hout_le : (E_out.image ψ).card ≤ 2 * (n - (b - a)) - 3 := by
          refine ih (n - (b - a)) (by omega) l (r - (b - a)) (by omega) (by omega)
            (E_out.image ψ) ?_ ?_
          · intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
            have ⟨h1, h2, h3⟩ := hmem e (Finset.mem_of_mem_erase (Finset.mem_filter.mp he).1)
            rcases hout_disj e he with hL | hR
            · dsimp only [ψ, φ]
              simp only [show e.1 ≤ a by omega, show e.2 ≤ a by omega, ↓reduceIte]
              omega
            · dsimp only [ψ, φ]; simp only [show ¬ e.1 ≤ a by omega, show ¬ e.2 ≤ a by omega,
                ↓reduceIte]; omega
          · intro p₁ hp₁ p₂ hp₂ hcr
            obtain ⟨e₁, h1, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨e₂, h2, rfl⟩ := Finset.mem_image.mp hp₂
            have he1E := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
            have he2E := Finset.mem_of_mem_erase (Finset.mem_filter.mp h2).1
            have ⟨_, hl1, _⟩ := hmem e₁ he1E; have ⟨_, hl2, _⟩ := hmem e₂ he2E
            dsimp only [ψ, φ] at hcr
            rcases hout_disj e₁ h1 with h1L | h1R <;> rcases hout_disj e₂ h2 with h2L | h2R
            · simp only [show e₁.1 ≤ a by omega, show e₁.2 ≤ a by omega, show e₂.1 ≤ a by omega,
                show e₂.2 ≤ a by omega, ↓reduceIte] at hcr
              exact hnc e₁ he1E e₂ he2E hcr
            · simp only [show e₁.1 ≤ a by omega, show e₁.2 ≤ a by omega,
                show ¬ e₂.1 ≤ a by omega, show ¬ e₂.2 ≤ a by omega, ↓reduceIte] at hcr
              omega
            · simp only [show ¬ e₁.1 ≤ a by omega, show ¬ e₁.2 ≤ a by omega,
                show e₂.1 ≤ a by omega, show e₂.2 ≤ a by omega, ↓reduceIte] at hcr
              omega
            · simp only [show ¬ e₁.1 ≤ a by omega, show ¬ e₁.2 ≤ a by omega,
                show ¬ e₂.1 ≤ a by omega, show ¬ e₂.2 ≤ a by omega, ↓reduceIte] at hcr
              exact hnc e₁ he1E e₂ he2E ⟨by omega, by omega, by omega⟩
        rw [Finset.card_image_of_injOn hφ_inj] at hout_le
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty] at hE_le; omega

/-- Any crossing-free set of pairs `(a, b)` with `a < b < K` has cardinality at most `2 * K`. -/
theorem crossingFree_card_le {K : ℕ} (E : Finset (ℕ × ℕ))
    (hmem : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < K)
    (hnc : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) :
    E.card ≤ 2 * K := by
  by_cases hK : K < 2
  · have hem : E = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he; have := hmem e he; omega
    rw [hem, Finset.card_empty]; omega
  · have h := crossingFree_card_le_interval K 0 K (by omega) (by omega) E
      (fun e he => ⟨Nat.zero_le _, hmem e he⟩) hnc
    omega

/-- Macro-pioneer indicator on `bpOfTree T` for macro-chunk size `B₁ ≥ 1`: `j = openPos T v`
in block `b = j / B₁` is a macro-pioneer iff `v > 0`, `parent v` lies in an earlier block
`b' < b`, and no strictly smaller vertex `u < v` in the same block `b` also has `parent u` in `b'`.
-/
noncomputable def isMacroPio {m : ℕ} (T : RootedTreeDFS m) (B₁ : ℕ) : Fin (2 * (m + 1)) → Bool :=
  fun j =>
    by
      classical
      exact decide (∃ v : Fin (m + 1), 0 < v.val ∧ openPos T v = j.val ∧
        openPos T (T.parent v) / B₁ < j.val / B₁ ∧
        ∀ u : Fin (m + 1), 0 < u.val → u.val < v.val →
          openPos T u / B₁ = j.val / B₁ →
          openPos T (T.parent u) / B₁ ≠ openPos T (T.parent v) / B₁)

theorem popcount_isMacroPio_le {m B₁ : ℕ} (T : RootedTreeDFS m) (hB₁ : 1 ≤ B₁) :
    popcount (isMacroPio T B₁) ≤ 2 * ((2 * (m + 1) + B₁ - 1) / B₁) := by
  classical
  set K := (2 * (m + 1) + B₁ - 1) / B₁
  have hdiv_lt : ∀ x < 2 * (m + 1), x / B₁ < K := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul hB₁]
    have h1 : K * B₁ + (2 * (m + 1) + B₁ - 1) % B₁ = 2 * (m + 1) + B₁ - 1 := by
      have := Nat.div_add_mod (2 * (m + 1) + B₁ - 1) B₁; rwa [Nat.mul_comm] at this
    have h2 : (2 * (m + 1) + B₁ - 1) % B₁ < B₁ := Nat.mod_lt _ hB₁
    omega
  set P := Finset.univ.filter fun j : Fin (2 * (m + 1)) => isMacroPio T B₁ j = true
  have hpop : popcount (isMacroPio T B₁) = P.card := popcount_eq_card_filter _
  -- Map each pioneer `j ∈ P` to the block pair `(parentBlock, block)`
  have hspec : ∀ j ∈ P, ∃ v : Fin (m + 1), 0 < v.val ∧ openPos T v = j.val ∧
      openPos T (T.parent v) / B₁ < j.val / B₁ ∧
      ∀ u : Fin (m + 1), 0 < u.val → u.val < v.val →
        openPos T u / B₁ = j.val / B₁ →
        openPos T (T.parent u) / B₁ ≠ openPos T (T.parent v) / B₁ := fun j hj => by
    have ht := (Finset.mem_filter.mp hj).2
    dsimp only [isMacroPio] at ht
    exact of_decide_eq_true ht
  let fPair : Fin (2 * (m + 1)) → ℕ × ℕ := fun j =>
    if hj : j ∈ P then
      let v := (hspec j hj).choose
      (openPos T (T.parent v) / B₁, j.val / B₁)
    else (0, 0)
  have hinj : Set.InjOn fPair (P : Set (Fin (2 * (m + 1)))) := by
    intro j₁ h1 j₂ h2 heq
    have h1' : j₁ ∈ P := h1
    have h2' : j₂ ∈ P := h2
    dsimp only [fPair] at heq
    simp only [h1', h2', ↓reduceDIte] at heq
    set v₁ := (hspec j₁ h1).choose
    set v₂ := (hspec j₂ h2).choose
    obtain ⟨hv1_pos, hv1_eq, _, hv1_min⟩ := (hspec j₁ h1).choose_spec
    obtain ⟨hv2_pos, hv2_eq, _, hv2_min⟩ := (hspec j₂ h2).choose_spec
    have hp_eq : openPos T (T.parent v₁) / B₁ = openPos T (T.parent v₂) / B₁ :=
      congrArg Prod.fst heq
    have hb_eq : j₁.val / B₁ = j₂.val / B₁ := congrArg Prod.snd heq
    rcases lt_trichotomy v₁.val v₂.val with hlt | heqv | hgt
    · exact absurd hp_eq (hv2_min v₁ hv1_pos hlt (by rw [hv1_eq, hb_eq]))
    · exact Fin.ext (by rw [← hv1_eq, ← hv2_eq]; exact congrArg (openPos T) (Fin.ext heqv))
    · exact absurd hp_eq.symm (hv1_min v₂ hv2_pos hgt (by rw [hv2_eq, ← hb_eq]))
  set E := P.image fPair
  have hcard : P.card = E.card := (Finset.card_image_of_injOn hinj).symm
  rw [hpop, hcard]
  refine crossingFree_card_le E ?_ ?_
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    dsimp only [fPair]; simp only [hj, ↓reduceDIte]
    exact ⟨(hspec j hj).choose_spec.2.2.1, hdiv_lt j.val j.isLt⟩
  · intro e₁ h1 e₂ h2 ⟨hA, hB, hC⟩
    obtain ⟨j₁, hj1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, hj2, rfl⟩ := Finset.mem_image.mp h2
    dsimp only [fPair] at hA hB hC
    simp only [hj1, hj2, ↓reduceDIte] at hA hB hC
    set v₁ := (hspec j₁ hj1).choose
    set v₂ := (hspec j₂ hj2).choose
    have hv1_eq := (hspec j₁ hj1).choose_spec.2.1
    have hv2_eq := (hspec j₂ hj2).choose_spec.2.1
    have hlt_v : v₁.val < v₂.val := by
      by_contra hge; push Not at hge
      have : openPos T v₂ ≤ openPos T v₁ := by
        rcases eq_or_lt_of_le hge with h | h
        · rw [Fin.ext h]
        · exact (openPos_strictMono T h).le
      have := Nat.div_le_div_right (c := B₁) this; rw [hv1_eq, hv2_eq] at this; omega
    have hlt_p2_v1 : (T.parent v₂).val < v₁.val := by
      by_contra hge; push Not at hge
      have : openPos T v₁ ≤ openPos T (T.parent v₂) := by
        rcases eq_or_lt_of_le hge with h | h
        · rw [Fin.ext h]
        · exact (openPos_strictMono T h).le
      have := Nat.div_le_div_right (c := B₁) this; rw [hv1_eq] at this; omega
    have hord := T.dfs_order v₁ v₂ hlt_v hlt_p2_v1
    have hpos_le : openPos T (T.parent v₂) ≤ openPos T (T.parent v₁) := by
      rcases eq_or_lt_of_le hord with h | h
      · rw [Fin.ext h]
      · exact (openPos_strictMono T h).le
    have := Nat.div_le_div_right (c := B₁) hpos_le; omega

/-- Key pioneer theorem: for any far open `j = openPos T v` with
`openPos T (T.parent v) / B₁ < j / B₁`, `rank1 (isMacroPio T B₁) j ≥ 1`, and the last
macro-pioneer `j* = selPos (isMacroPio T B₁) r` (`≤ j`)
has a unique vertex `v*` whose parent lies in the EXACT same macro-chunk as `T.parent v`. -/
theorem macroPio_same_target_block {m B₁ : ℕ} (T : RootedTreeDFS m) (_hB₁ : 1 ≤ B₁)
    {v : Fin (m + 1)} (hv : 0 < v.val)
    (hfar : openPos T (T.parent v) / B₁ < openPos T v / B₁) :
    1 ≤ rank1 (isMacroPio T B₁) (openPos T v) ∧
    ∃ vstar : Fin (m + 1),
      openPos T vstar = selPos (isMacroPio T B₁) (rank1 (isMacroPio T B₁) (openPos T v)) ∧
      openPos T (T.parent vstar) / B₁ = openPos T (T.parent v) / B₁ := by
  classical
  set b := openPos T v / B₁
  set bp := openPos T (T.parent v) / B₁
  -- Find the FIRST vertex `v₀` in block `b` with `openPos T (T.parent v₀) / B₁ = bp`
  have hex : ∃ u : ℕ, ∃ hu : u < m + 1, 0 < u ∧ openPos T ⟨u, hu⟩ / B₁ = b ∧
      openPos T (T.parent ⟨u, hu⟩) / B₁ = bp := ⟨v.val, v.isLt, hv, rfl, rfl⟩
  set u₀ := Nat.find hex
  obtain ⟨hu₀_lt, hu₀_pos, hu₀_b, hu₀_bp⟩ := Nat.find_spec hex
  let v₀ : Fin (m + 1) := ⟨u₀, hu₀_lt⟩
  have hv₀_le_v : v₀.val ≤ v.val := Nat.find_min' hex ⟨v.isLt, hv, rfl, rfl⟩
  have hpio_v₀ : isMacroPio T B₁ ⟨openPos T v₀, openPos_lt T v₀⟩ = true := by
    dsimp only [isMacroPio]; rw [decide_eq_true_eq]
    refine ⟨v₀, hu₀_pos, rfl, by rw [hu₀_b, hu₀_bp]; exact hfar, ?_⟩
    intro u hu_pos hu_lt hu_b heq_bp
    exact Nat.find_min hex hu_lt ⟨u.isLt, hu_pos, by rw [hu_b, hu₀_b], by rw [heq_bp, hu₀_bp]⟩
  have hv₀_pos_le : openPos T v₀ ≤ openPos T v := by
    rcases eq_or_lt_of_le hv₀_le_v with h | h
    · rw [Fin.ext h]
    · exact (openPos_strictMono T h).le
  set r := rank1 (isMacroPio T B₁) (openPos T v)
  have hr1 : 1 ≤ r :=
    (Nat.succ_le_of_lt (rank1_pos_of_true (isMacroPio T B₁) hpio_v₀)).trans
      (rank1_mono _ hv₀_pos_le)
  have hr2 : r ≤ popcount (isMacroPio T B₁) := rank1_le_popcount _ _
  set jstar := selPos (isMacroPio T B₁) r
  have hjstar_lt : jstar < 2 * (m + 1) := selPos_lt _ hr1 hr2
  have hs := (select1_eq_some_iff (isMacroPio T B₁) r ⟨jstar, hjstar_lt⟩).mp
    (select1_eq_some_selPos _ hr1 hr2)
  have hjstar_le : jstar ≤ openPos T v := by
    by_contra hgt; push Not at hgt
    have hlt_rk : rank1 (isMacroPio T B₁) (openPos T v) < rank1 (isMacroPio T B₁) jstar := by
      rw [rank1_eq_card_filter, rank1_eq_card_filter]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1.trans hgt.le, hx.2⟩
      · have hmem : (⟨jstar, hjstar_lt⟩ : Fin (2 * (m + 1))) ∈
            Finset.univ.filter (fun x : Fin (2 * (m + 1)) =>
              x.1 ≤ jstar ∧ isMacroPio T B₁ x = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨le_rfl, hs.1⟩
        rw [← heq] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
    rw [hs.2] at hlt_rk; omega
  have hv₀_le_jstar : openPos T v₀ ≤ jstar := by
    by_contra hlt; push Not at hlt
    have hlt_rk : rank1 (isMacroPio T B₁) jstar < rank1 (isMacroPio T B₁) (openPos T v₀) := by
      rw [rank1_eq_card_filter, rank1_eq_card_filter]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1.trans hlt.le, hx.2⟩
      · have hmem : (⟨openPos T v₀, openPos_lt T v₀⟩ : Fin (2 * (m + 1))) ∈
            Finset.univ.filter (fun x : Fin (2 * (m + 1)) =>
              x.1 ≤ openPos T v₀ ∧ isMacroPio T B₁ x = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨le_rfl, hpio_v₀⟩
        rw [← heq] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
    have hmono := rank1_mono (isMacroPio T B₁) hv₀_pos_le
    rw [hs.2] at hlt_rk; omega
  have hstar_spec := of_decide_eq_true (by dsimp only [isMacroPio] at hs; exact hs.1)
  obtain ⟨vstar, hvstar_pos, hvstar_eq, hvstar_far, _⟩ := hstar_spec
  refine ⟨hr1, vstar, hvstar_eq, ?_⟩
  -- `openPos T v₀ ≤ openPos T vstar ≤ openPos T v`, all in block `b`, and all far opens!
  -- By `T.dfs_order`, `T.parent v ≤ T.parent vstar ≤ T.parent v₀`, so their blocks are sandwiched!
  have hv₀_le_vs : v₀.val ≤ vstar.val := by
    by_contra hgt; push Not at hgt
    have := openPos_strictMono T hgt; omega
  have hvs_le_v : vstar.val ≤ v.val := by
    by_contra hgt; push Not at hgt
    have := openPos_strictMono T hgt; omega
  have hvs_b : openPos T vstar / B₁ = b := by
    have h1 := Nat.div_le_div_right (c := B₁) (hvstar_eq ▸ hv₀_le_jstar)
    have h2 := Nat.div_le_div_right (c := B₁) (hvstar_eq ▸ hjstar_le)
    have h0 : openPos T v₀ / B₁ = b := hu₀_b
    dsimp only [b] at h0 ⊢; omega
  have hpv_le_pvs : (T.parent v).val ≤ (T.parent vstar).val := by
    rcases eq_or_lt_of_le hvs_le_v with heq | hlt
    · rw [Fin.ext heq]
    · apply T.dfs_order vstar v hlt
      by_contra hge; push Not at hge
      have : openPos T vstar ≤ openPos T (T.parent v) := by
        rcases eq_or_lt_of_le hge with h | h
        · rw [Fin.ext h]
        · exact (openPos_strictMono T h).le
      have := Nat.div_le_div_right (c := B₁) this
      dsimp only [b, bp] at hvs_b hfar; omega
  have hpvs_le_pv₀ : (T.parent vstar).val ≤ (T.parent v₀).val := by
    rcases eq_or_lt_of_le hv₀_le_vs with heq | hlt
    · rw [Fin.ext heq]
    · apply T.dfs_order v₀ vstar hlt
      by_contra hge; push Not at hge
      have : openPos T v₀ ≤ openPos T (T.parent vstar) := by
        rcases eq_or_lt_of_le hge with h | h
        · rw [Fin.ext h]
        · exact (openPos_strictMono T h).le
      have := Nat.div_le_div_right (c := B₁) this
      have h0 : openPos T v₀ / B₁ = b := hu₀_b
      rw [← hvstar_eq] at hvstar_far
      dsimp only [b] at h0 hvs_b; omega
  have h1 : openPos T (T.parent v) ≤ openPos T (T.parent vstar) := by
    rcases eq_or_lt_of_le hpv_le_pvs with h | h
    · rw [Fin.ext h]
    · exact (openPos_strictMono T h).le
  have h2 : openPos T (T.parent vstar) ≤ openPos T (T.parent v₀) := by
    rcases eq_or_lt_of_le hpvs_le_pv₀ with h | h
    · rw [Fin.ext h]
    · exact (openPos_strictMono T h).le
  have hd1 := Nat.div_le_div_right (c := B₁) h1
  have hd2 := Nat.div_le_div_right (c := B₁) h2
  have h0p : openPos T (T.parent v₀) / B₁ = bp := hu₀_bp
  dsimp only [bp] at h0p; omega

end Papers.arxiv_1811_01248
