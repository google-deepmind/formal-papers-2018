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

public import Papers.arxiv_1811_01248.SuccinctTree
import Papers.arxiv_1811_01248.SuccinctBitVector
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DFS-Preserving Induced Subtrees and Shared Space Bounds (Lemmas 4 and 8)

This module defines the Boolean indicator `finsetIndicator`, the order-preserving bijection
`inducedEmb` / `inducedIdx`, and the DFS-preserving induced subtree `inducedSubtree T S h0` for
any subset `S ⊆ Fin (m + 1)` containing the root `0`, together with the shared sublinear overhead
`ultraTreeOverhead` and binomial space inequalities reused by both the sharp constant-2 repair of
Lemma 4 (`SuccinctTreeUltra.lean`) and Lemma 8 (`TreeCompression.lean`) of Kosolobov and Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.finsetIndicator`: Boolean indicator `Fin n → Bool` of a `Finset`.
* `Papers.arxiv_1811_01248.inducedEmb`, `Papers.arxiv_1811_01248.inducedIdx`: exact
  order-preserving bijection between `Fin S.card` and `S ∋ 0` via `rank1` / `selPos`.
* `Papers.arxiv_1811_01248.inducedSubtree`: DFS-preserving induced subtree on `S ∋ 0`.
* `Papers.arxiv_1811_01248.ultraTreeOverhead`: explicit `o(m)` overhead shared by Lemmas 4 and 8.

## Main results

* `Papers.arxiv_1811_01248.inducedSubtree_parent_of_parent_mem`: exact parent preservation when
  `x ∈ S` and `T.parent x ∈ S`.
* `Papers.arxiv_1811_01248.length_encodeSuccinctTree_linear`: universal linear bound on
  `(encodeSuccinctTree T).length`.
* `Papers.arxiv_1811_01248.ultraTreeOverhead_sublinear`: `ultraTreeOverhead m = o(m)`.
* `Papers.arxiv_1811_01248.logb_choose_two_d_le`: binomial space inequality
  `log₂ C(m + 1, s) ≤ 2 d log₂(m / d) + 5 d`.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Finset indicators, `rank1` / `selPos` bridges, and `inducedSubtree` -/

/-- Boolean indicator `Fin n → Bool` of a finite subset `S ⊆ Fin n`. -/
@[expose] def finsetIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun v => decide (v ∈ S)

theorem popcount_finsetIndicator {n : ℕ} (S : Finset (Fin n)) :
    popcount (finsetIndicator S) = S.card := by
  rw [popcount_eq_card_filter]
  congr 1; ext v; simp [finsetIndicator]

theorem finsetIndicator_selPos_mem {n : ℕ} (S : Finset (Fin n)) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ S.card) :
    (⟨selPos (finsetIndicator S) r,
      selPos_lt (finsetIndicator S) hr1 (by rwa [popcount_finsetIndicator])⟩ : Fin n) ∈ S := by
  have h := (select1_eq_some_iff (finsetIndicator S) r _).mp
    (select1_eq_some_selPos (finsetIndicator S) hr1 (by rwa [popcount_finsetIndicator]))
  simpa [finsetIndicator] using h.1

theorem rank1_selPos_eq {n : ℕ} (f : Fin n → Bool) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ popcount f) :
    rank1 f (selPos f r) = r :=
  ((select1_eq_some_iff f r _).mp (select1_eq_some_selPos f hr1 hr2)).2

theorem selPos_rank1_eq_of_true {n : ℕ} (f : Fin n → Bool) {x : Fin n} (hx : f x = true) :
    selPos f (rank1 f x.val) = x.val := by
  have hr1 : 1 ≤ rank1 f x.val := rank1_pos_of_true f hx
  have hr2 : rank1 f x.val ≤ popcount f := rank1_le_popcount f x.val
  have h1 := select1_eq_some_selPos f hr1 hr2
  have h2 := select1_rank1 f hx
  exact congrArg Fin.val (Option.some.inj (h1.symm.trans h2))

theorem rank1_pos_of_zero_true {m : ℕ} (f : Fin (m + 1) → Bool) (h0 : f 0 = true) (v : ℕ) :
    1 ≤ rank1 f v := by
  have hmem : (0 : Fin (m + 1)) ∈
      Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ v ∧ f i = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le v, h0⟩
  rw [rank1_eq_card_filter]
  exact Finset.card_pos.mpr ⟨0, hmem⟩

theorem selPos_one_eq_zero {m : ℕ} (f : Fin (m + 1) → Bool) (h0 : f 0 = true) :
    selPos f 1 = 0 := by
  have hrk : rank1 f 0 = 1 := by
    rw [rank1_eq_card_filter]
    have heq : (Finset.univ.filter fun i : Fin (m + 1) => i.val ≤ 0 ∧ f i = true) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, _⟩; exact Fin.ext (by simp only [Fin.val_zero]; omega)
      · rintro rfl; exact ⟨le_rfl, h0⟩
    rw [heq, Finset.card_singleton]
  have := selPos_rank1_eq_of_true f h0
  simpa [hrk] using this

/-- For `f 0 = true`, `u = selPos f (rank1 f v)` is the largest `1`-position `≤ v`. -/
theorem selPos_rank1_le_and_gap {m : ℕ} (f : Fin (m + 1) → Bool) (h0 : f 0 = true)
    (v : Fin (m + 1)) :
    let r := rank1 f v.val
    let u := selPos f r
    1 ≤ r ∧ r ≤ popcount f ∧ u ≤ v.val ∧ (u = v.val ↔ f v = true) ∧
      ∀ x : Fin (m + 1), u < x.val → x.val ≤ v.val → f x = false := by
  intro r u
  have hr1 : 1 ≤ r := rank1_pos_of_zero_true f h0 v.val
  have hr2 : r ≤ popcount f := rank1_le_popcount f v.val
  have hu_lt : u < m + 1 := selPos_lt f hr1 hr2
  have hu_spec := (select1_eq_some_iff f r ⟨u, hu_lt⟩).mp (select1_eq_some_selPos f hr1 hr2)
  have hu_le : u ≤ v.val := by
    by_contra hgt
    push Not at hgt
    have hlt : rank1 f v.val < rank1 f u := by
      rw [rank1_eq_card_filter, rank1_eq_card_filter]
      refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.1.trans hgt.le, hi.2⟩
      · have hmem : (⟨u, hu_lt⟩ : Fin (m + 1)) ∈
            Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ u ∧ f i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hu_spec.1⟩
        have hin := hsub hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hin; omega
    dsimp only [r] at hu_spec; omega
  have heq_iff : u = v.val ↔ f v = true := by
    constructor
    · intro heq
      have : (⟨u, hu_lt⟩ : Fin (m + 1)) = v := Fin.ext heq
      rw [← this]; exact hu_spec.1
    · intro hv; exact selPos_rank1_eq_of_true f hv
  have hgap : ∀ x : Fin (m + 1), u < x.val → x.val ≤ v.val → f x = false := by
    intro x hux hxv
    by_contra hne
    have hx : f x = true := by cases hf : f x <;> simp_all
    have hlt : rank1 f u < rank1 f x.val :=
      rank1_strictMono_on_ones f (i := ⟨u, hu_lt⟩) (j := x) hux hx
    have hle : rank1 f x.val ≤ rank1 f v.val := rank1_mono f hxv
    dsimp only [r] at hu_spec; omega
  exact ⟨hr1, hr2, hu_le, heq_iff, hgap⟩

/-- Order-preserving embedding `Fin (S.card - 1 + 1) → Fin (m + 1)` onto `S ∋ 0`. -/
@[expose] def inducedEmb {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    (i : Fin (S.card - 1 + 1)) : Fin (m + 1) :=
  ⟨selPos (finsetIndicator S) (i.val + 1),
    selPos_lt (finsetIndicator S) (by omega)
      (by rw [popcount_finsetIndicator]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega)⟩

theorem inducedEmb_mem {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    (i : Fin (S.card - 1 + 1)) : inducedEmb S h0 i ∈ S :=
  finsetIndicator_selPos_mem S (by omega)
    (by have := Finset.card_pos.mpr ⟨0, h0⟩; have := i.isLt; omega)

theorem inducedEmb_zero {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S) :
    inducedEmb S h0 0 = 0 := by
  apply Fin.ext
  exact selPos_one_eq_zero (finsetIndicator S) (by simp [finsetIndicator, h0])

theorem inducedEmb_strictMono {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    {i j : Fin (S.card - 1 + 1)} (hij : i.val < j.val) :
    (inducedEmb S h0 i).val < (inducedEmb S h0 j).val :=
  selPos_strictMono (finsetIndicator S) (by omega) (by omega)
    (by rw [popcount_finsetIndicator]; have := Finset.card_pos.mpr ⟨0, h0⟩; have := j.isLt; omega)

/-- Inverse index `x ∈ S ↦ rank1 (finsetIndicator S) x - 1`. -/
@[expose] def inducedIdx {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    (x : Fin (m + 1)) : Fin (S.card - 1 + 1) :=
  ⟨rank1 (finsetIndicator S) x.val - 1, by
    have h1 := rank1_pos_of_zero_true (finsetIndicator S) (by simp [finsetIndicator, h0]) x.val
    have h2 := (rank1_le_popcount (finsetIndicator S) x.val).trans_eq (popcount_finsetIndicator S)
    omega⟩

theorem inducedEmb_inducedIdx {m : ℕ} {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S)
    {x : Fin (m + 1)} (hx : x ∈ S) :
    inducedEmb S h0 (inducedIdx S h0 x) = x := by
  apply Fin.ext
  have h1 := rank1_pos_of_zero_true (finsetIndicator S) (by simp [finsetIndicator, h0]) x.val
  dsimp only [inducedEmb, inducedIdx]
  rw [show rank1 (finsetIndicator S) x.val - 1 + 1 = rank1 (finsetIndicator S) x.val by omega]
  exact selPos_rank1_eq_of_true (finsetIndicator S) (by simp [finsetIndicator, hx])

theorem inducedIdx_inducedEmb {m : ℕ} {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S)
    (i : Fin (S.card - 1 + 1)) :
    inducedIdx S h0 (inducedEmb S h0 i) = i := by
  apply Fin.ext
  dsimp only [inducedIdx, inducedEmb]
  rw [rank1_selPos_eq (finsetIndicator S) (by omega)
    (by rw [popcount_finsetIndicator]; have := Finset.card_pos.mpr ⟨0, h0⟩; have := i.isLt; omega)]
  omega

/-- Strict-ancestor set of `x` inside `S`. -/
private noncomputable def strictAncsIn {m : ℕ} (T : RootedTreeDFS m) (S : Finset (Fin (m + 1)))
    (x : Fin (m + 1)) : Finset (Fin (m + 1)) := by
  classical
  exact S.filter fun a => a.val < x.val ∧ T.isAncestor a x

private theorem mem_strictAncsIn_iff {m : ℕ} {T : RootedTreeDFS m} {S : Finset (Fin (m + 1))}
    {x a : Fin (m + 1)} :
    a ∈ strictAncsIn T S x ↔ a ∈ S ∧ a.val < x.val ∧ T.isAncestor a x := by
  classical
  simp [strictAncsIn]

private theorem strictAncsIn_nonempty {m : ℕ} (T : RootedTreeDFS m) {S : Finset (Fin (m + 1))}
    (h0 : (0 : Fin (m + 1)) ∈ S) {x : Fin (m + 1)} (hx : 0 < x.val) :
    (strictAncsIn T S x).Nonempty :=
  ⟨0, mem_strictAncsIn_iff.mpr ⟨h0, hx, T.zero_isAncestor x⟩⟩

/-- DFS-preserving induced subtree of `T : RootedTreeDFS m` on any subset `S ⊆ Fin (m + 1)`
containing the root `0`, where the parent of each `x ∈ S \ {0}` is its nearest strict ancestor in
`S`. -/
noncomputable def inducedSubtree {m : ℕ} (T : RootedTreeDFS m) (S : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∈ S) : RootedTreeDFS (S.card - 1) where
  parent i :=
    if hi : 0 < i.val then
      let x := inducedEmb S h0 i
      have hx : 0 < x.val := by
        have := inducedEmb_strictMono S h0 (i := 0) (j := i) hi
        rwa [inducedEmb_zero] at this
      inducedIdx S h0 ((strictAncsIn T S x).max' (strictAncsIn_nonempty T h0 hx))
    else 0
  parent_zero := by simp
  parent_lt i hi := by
    simp only [hi, ↓reduceDIte]
    have hx : 0 < (inducedEmb S h0 i).val := by
      have := inducedEmb_strictMono S h0 (i := 0) (j := i) hi
      rwa [inducedEmb_zero] at this
    set a := (strictAncsIn T S (inducedEmb S h0 i)).max' (strictAncsIn_nonempty T h0 hx)
    have ha_mem := mem_strictAncsIn_iff.mp (Finset.max'_mem _ (strictAncsIn_nonempty T h0 hx))
    by_contra hge
    push Not at hge
    have hlt_emb : (inducedEmb S h0 i).val ≤ (inducedEmb S h0 (inducedIdx S h0 a)).val := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact le_of_eq (congrArg (fun k => (inducedEmb S h0 k).val) (Fin.ext heq))
      · exact (inducedEmb_strictMono S h0 hlt).le
    rw [inducedEmb_inducedIdx h0 ha_mem.1] at hlt_emb
    exact absurd ha_mem.2.1 (not_lt.mpr hlt_emb)
  dfs_order a b hab hpb_a := by
    have hb_pos : 0 < b.val := by omega
    simp only [hb_pos, ↓reduceDIte] at hpb_a ⊢
    by_cases ha0 : a.val = 0
    · omega
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
      simp only [ha_pos, ↓reduceDIte]
      have hxb_pos : 0 < (inducedEmb S h0 b).val := by
        have := inducedEmb_strictMono S h0 (i := 0) (j := b) hb_pos
        rwa [inducedEmb_zero] at this
      have hxa_pos : 0 < (inducedEmb S h0 a).val := by
        have := inducedEmb_strictMono S h0 (i := 0) (j := a) ha_pos
        rwa [inducedEmb_zero] at this
      set pb := (strictAncsIn T S (inducedEmb S h0 b)).max' (strictAncsIn_nonempty T h0 hxb_pos)
      set pa := (strictAncsIn T S (inducedEmb S h0 a)).max' (strictAncsIn_nonempty T h0 hxa_pos)
      have hpb_mem :=
        mem_strictAncsIn_iff.mp (Finset.max'_mem _ (strictAncsIn_nonempty T h0 hxb_pos))
      have hpa_mem :=
        mem_strictAncsIn_iff.mp (Finset.max'_mem _ (strictAncsIn_nonempty T h0 hxa_pos))
      have hpb_lt_xa : pb.val < (inducedEmb S h0 a).val := by
        have h1 := inducedEmb_strictMono S h0 hpb_a
        rwa [inducedEmb_inducedIdx h0 hpb_mem.1] at h1
      have hxa_lt_xb : (inducedEmb S h0 a).val < (inducedEmb S h0 b).val :=
        inducedEmb_strictMono S h0 hab
      have hpb_anc_xa : T.isAncestor pb (inducedEmb S h0 a) :=
        T.isAncestor_of_between hpb_mem.2.2 hpb_lt_xa.le hxa_lt_xb.le
      have hpb_in_a : pb ∈ strictAncsIn T S (inducedEmb S h0 a) :=
        mem_strictAncsIn_iff.mpr ⟨hpb_mem.1, hpb_lt_xa, hpb_anc_xa⟩
      have hpb_le_pa : pb.val ≤ pa.val := Finset.le_max' _ pb hpb_in_a
      by_contra hgt
      push Not at hgt
      have h1 := inducedEmb_strictMono S h0 hgt
      rw [inducedEmb_inducedIdx h0 hpa_mem.1, inducedEmb_inducedIdx h0 hpb_mem.1] at h1
      omega

/-- Any proper ancestor of `v` is an ancestor of `T.parent v`. -/
theorem RootedTreeDFS.isAncestor_parent_of_lt {m : ℕ} (T : RootedTreeDFS m)
    {a v : Fin (m + 1)} (hanc : T.isAncestor a v) (hlt : a.val < v.val) :
    T.isAncestor a (T.parent v) := by
  rcases (T.isAncestor_iff a v).mp hanc with ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hk
    rw [hk] at hlt; exact absurd hlt (lt_irrefl _)
  | succ k => rw [Function.iterate_succ_apply] at hk; exact (T.isAncestor_iff a _).mpr ⟨k, hk⟩

/-- When `x ∈ S` and `T.parent x ∈ S`, `inducedSubtree T S h0` computes the exact parent
`T.parent x` under the embedding `inducedEmb S h0`. -/
theorem inducedSubtree_parent_of_parent_mem {m : ℕ} (T : RootedTreeDFS m)
    {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S)
    {x : Fin (m + 1)} (hx : x ∈ S) (hx_pos : 0 < x.val) (hpx : T.parent x ∈ S) :
    inducedEmb S h0 ((inducedSubtree T S h0).parent (inducedIdx S h0 x)) = T.parent x := by
  have hi_pos : 0 < (inducedIdx S h0 x).val := by
    by_contra h0i
    have hi0 : inducedIdx S h0 x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have h1 := inducedEmb_inducedIdx h0 hx
    rw [hi0, inducedEmb_zero] at h1; rw [← h1] at hx_pos; exact lt_irrefl 0 hx_pos
  have hne : (strictAncsIn T S (inducedEmb S h0 (inducedIdx S h0 x))).Nonempty :=
    strictAncsIn_nonempty T h0 (by rw [inducedEmb_inducedIdx h0 hx]; exact hx_pos)
  have hpar_def : (inducedSubtree T S h0).parent (inducedIdx S h0 x) =
      inducedIdx S h0 ((strictAncsIn T S (inducedEmb S h0 (inducedIdx S h0 x))).max' hne) := by
    change (if hi : 0 < (inducedIdx S h0 x).val then _ else 0) = _
    simp only [hi_pos, ↓reduceDIte]
  rw [hpar_def]
  set a := (strictAncsIn T S (inducedEmb S h0 (inducedIdx S h0 x))).max' hne
  have ha_mem := mem_strictAncsIn_iff.mp
    (Finset.max'_mem (strictAncsIn T S (inducedEmb S h0 (inducedIdx S h0 x))) hne)
  rw [inducedEmb_inducedIdx h0 ha_mem.1]
  have ha_lt : a.val < x.val := by
    have h1 : a.val < (inducedEmb S h0 (inducedIdx S h0 x)).val := ha_mem.2.1
    rwa [inducedEmb_inducedIdx h0 hx] at h1
  have ha_anc : T.isAncestor a x := by
    have h1 : T.isAncestor a (inducedEmb S h0 (inducedIdx S h0 x)) := ha_mem.2.2
    rwa [inducedEmb_inducedIdx h0 hx] at h1
  have hpx_in : T.parent x ∈ strictAncsIn T S (inducedEmb S h0 (inducedIdx S h0 x)) := by
    rw [inducedEmb_inducedIdx h0 hx]
    exact mem_strictAncsIn_iff.mpr ⟨hpx, T.parent_lt x hx_pos, T.isAncestor_parent x⟩
  have hle1 : (T.parent x).val ≤ a.val := Finset.le_max' _ (T.parent x) hpx_in
  have hle2 : a.val ≤ (T.parent x).val :=
    T.val_le_of_isAncestor (T.isAncestor_parent_of_lt ha_anc ha_lt)
  exact Fin.ext (le_antisymm hle2 hle1)

/-! ## Shared space bounds and `ultraTreeOverhead` (`o(m)`) -/

/-- Explicit sublinear overhead `o(m)` shared by Repaired Lemma 4 and Lemma 8. -/
@[expose] noncomputable def ultraTreeOverhead (m : ℕ) : ℝ :=
  1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) +
    2 * treeOverhead m + 20 * (Nat.log 2 (m + 1) : ℝ) +
    3 * (denseSmallConst : ℝ) + 2 * (treeSmallConst : ℝ) + 1000

/-- Universal linear-in-`m` bound on `(encodeSuccinctTree T).length` for every `m : ℕ`. -/
theorem length_encodeSuccinctTree_linear {m : ℕ} (T : RootedTreeDFS m) :
    ((encodeSuccinctTree T).length : ℝ) ≤
      (400000000 : ℝ) * ((m : ℝ) + 1) + (denseSmallConst : ℝ) + (treeSmallConst : ℝ) := by
  have h1 := (lemma_succinct_tree_explicit T).1
  have hratio : (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ 128 := by
    set x : ℝ := (Nat.log 2 (m + 1) : ℝ) + 4
    have hx : (4 : ℝ) ≤ x := by
      dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 1))]
    have hlog2 : Nat.log 2 (2 * (m + 1)) ≤ Nat.log 2 (m + 1) + 1 := by
      have hlt : 2 * (m + 1) < 2 ^ (Nat.log 2 (m + 1) + 2) := by
        have hlt0 := lt_two_pow_log_succ (m + 1)
        have hpow : 2 ^ (Nat.log 2 (m + 1) + 2) = 2 * 2 ^ (Nat.log 2 (m + 1) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
    have harg : (Nat.log 2 (2 * (m + 1)) : ℝ) + 4 ≤ x + 1 := by
      dsimp only [x]
      have : (Nat.log 2 (2 * (m + 1)) : ℝ) ≤ (Nat.log 2 (m + 1) : ℝ) + 1 := by
        exact_mod_cast hlog2
      linarith
    have hlog_le : Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) ≤
        Real.logb 2 (x + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) harg
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hy_pos : (0 : ℝ) < (x + 1) ^ ((1 : ℝ) / 4) := by positivity
    have hln_y : Real.log ((x + 1) ^ ((1 : ℝ) / 4)) ≤ (x + 1) ^ ((1 : ℝ) / 4) :=
      (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have hln_x1 : Real.log (x + 1) = 4 * Real.log ((x + 1) ^ ((1 : ℝ) / 4)) := by
      rw [Real.log_rpow (by linarith)]; ring
    have hlb_x1 : Real.logb 2 (x + 1) ≤ 8 * (x + 1) ^ ((1 : ℝ) / 4) := by
      rw [Real.logb, hln_x1, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith only [hln2, hln_y, hy_pos]
    have hlb_nn : 0 ≤ Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) :=
      Real.logb_nonneg (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * (m + 1)))])
    have hsq : (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 ≤
        64 * Real.sqrt (x + 1) := by
      have h1' : Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) ≤
          8 * (x + 1) ^ ((1 : ℝ) / 4) := hlog_le.trans hlb_x1
      have hpow : ((x + 1) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (x + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2
          ≤ (8 * (x + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith only [hlb_nn, h1']
        _ = 64 * ((x + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 64 * Real.sqrt (x + 1) := by rw [hpow]
    have hrt : Real.sqrt (x + 1) ≤ 2 * Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    nlinarith only [hsq, hrt]
  have hmul : 3000000 * ((m : ℝ) + 1) *
      (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ 384000000 * ((m : ℝ) + 1) := by
    have heq : 3000000 * ((m : ℝ) + 1) *
        (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) =
        3000000 * ((m : ℝ) + 1) *
          ((Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)) := by ring
    rw [heq]
    have hnn : (0 : ℝ) ≤ 3000000 * ((m : ℝ) + 1) := by positivity
    nlinarith only [hratio, hnn]
  simp only [treeOverhead_eq] at h1
  linarith

/-- Sublinear decay `ultraTreeOverhead m = o(m)` as `m → ∞`. -/
theorem ultraTreeOverhead_sublinear :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ultraTreeOverhead m ≤ ε * (m : ℝ) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := treeOverhead_sublinear (ε / 8) (by linarith)
  obtain ⟨M₂, hM₂⟩ := rrrOverhead_sublinear (ε / 8) (by linarith)
  let C : ℝ := 3 * (denseSmallConst : ℝ) + 2 * (treeSmallConst : ℝ) + 1000
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (8 * C / ε + 1000 / ε + 100)
  refine ⟨max (max M₁ M₂) (max M₃ 16), fun m hm => ?_⟩
  have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : M₂ ≤ m + 1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (hm.trans (Nat.le_succ m))
  have hm3 : M₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm16 : 16 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have htree := hM₁ m hm1
  have hrrr := hM₂ (m + 1) hm2
  have hdense_part : 1000000 * ((m : ℝ) + 1) *
      (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ ε / 4 * (m : ℝ) := by
    have hnn1 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (sparseSmallConst : ℝ) := Nat.cast_nonneg _
    have hle1 : 1000000 * ((m : ℝ) + 1) *
        (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤
        700000000 * ((m + 1 : ℕ) : ℝ) *
          (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by
      push_cast
      have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) *
          (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by positivity
      have ha : 1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) =
          1000000 * (((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)) := by ring
      have hb : 700000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) =
          700000000 * (((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
            Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)) := by ring
      linarith
    have hm16R : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    have hm_succ : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
    have hrrr' : 700000000 * ((m + 1 : ℕ) : ℝ) *
        (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ ε / 8 * ((m + 1 : ℕ) : ℝ) := by linarith
    nlinarith only [hle1, hrrr', hm_succ, hε]
  have hC_le : C ≤ ε / 4 * (m : ℝ) := by
    have hmR : (8 * C / ε + 1000 / ε + 100 : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le hM₃ (by exact_mod_cast hm3)
    have h1 : 8 * C / ε < (m : ℝ) := by
      have : (0 : ℝ) < 1000 / ε := by positivity
      linarith
    have h2 : 8 * C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have hlog_le : 20 * (Nat.log 2 (m + 1) : ℝ) ≤ ε / 4 * (m : ℝ) := by
    have hlog_sub : 20 * (Nat.log 2 (m + 1) : ℝ) ≤
        1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by
      have hlog_le_m : (Nat.log 2 (m + 1) : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (Nat.log_le_self 2 (m + 1))
      have hlg_ge2 : (2 : ℝ) ≤ Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
          _ ≤ Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4) :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
                (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 1))])
      have h3 : (4 : ℝ) ≤ (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 := by
        nlinarith only [hlg_ge2]
      have hL2 : (Nat.log 2 (m + 1)) ^ 2 ≤ 4 * (m + 1) := by
        have h2L : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
        set L := Nat.log 2 (m + 1)
        have hsqL : L ^ 2 ≤ 4 * 2 ^ L := by
          clear h2L hdense_part htree hrrr hC_le h3 hlog_le_m hlg_ge2 hm1 hm2 hm3 hm16 hm
          induction L with
          | zero => decide
          | succ k ih =>
            rcases le_or_gt k 3 with hk | hk
            · interval_cases k <;> decide
            · have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
              have hk2 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hk]
              omega
        omega
      have hL2R : ((Nat.log 2 (m + 1) : ℝ)) ^ 2 ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast hL2
      have hrtL : Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ (Nat.log 2 (m + 1) : ℝ) + 2 := by
        calc Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)
            ≤ Real.sqrt (((Nat.log 2 (m + 1) : ℝ) + 2) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 1))])
          _ = (Nat.log 2 (m + 1) : ℝ) + 2 := Real.sqrt_sq (by positivity)
      have hnnL : (0 : ℝ) ≤ (Nat.log 2 (m + 1) : ℝ) := Nat.cast_nonneg _
      have hprod : (Nat.log 2 (m + 1) : ℝ) * Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤
          6 * ((m : ℝ) + 1) := by nlinarith only [hL2R, hrtL, hnnL, hlog_le_m]
      rw [le_div_iff₀ (by positivity)]
      have h4m : 4 * (1000000 * ((m : ℝ) + 1)) ≤
          1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 := by
        nlinarith only [h3, show (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) by positivity]
      linarith
    exact hlog_sub.trans hdense_part
  dsimp only [ultraTreeOverhead]
  linarith

/-- Binomial space inequality for `d ≤ s ≤ 2 * d`, `s ≤ m + 1`, `1 ≤ d ≤ m`:
`log₂ C(m + 1, s) ≤ 2 * d * log₂(m / d) + 5 * d`. -/
theorem logb_choose_two_d_le {m d s : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (hds1 : d ≤ s) (hds2 : s ≤ 2 * d) (hsm : s ≤ m + 1) :
    Real.logb 2 (Nat.choose (m + 1) s : ℝ) ≤
      2 * (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) + 5 * (d : ℝ) := by
  have hs_pos : 0 < s := by omega
  have h1 := logb_two_choose_le hs_pos hsm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le : ((m + 1 : ℕ) : ℝ) / (s : ℝ) ≤ 2 * ((m : ℝ) / (d : ℝ)) := by
    rw [div_le_iff₀ hs_posR]
    have hdsR : (d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hds1
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hmul : 2 * ((m : ℝ) / (d : ℝ)) * (d : ℝ) = 2 * (m : ℝ) := by field_simp [hd_pos.ne']
    have hmono : 2 * ((m : ℝ) / (d : ℝ)) * (d : ℝ) ≤ 2 * ((m : ℝ) / (d : ℝ)) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hdsR (by positivity)
    linarith
  have hlog_le : Real.logb 2 (((m + 1 : ℕ) : ℝ) / (s : ℝ)) ≤
      Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1 := by
    have ha := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_le
    rw [Real.logb_mul (by norm_num) (div_pos hm_pos hd_pos).ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at ha
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((m : ℝ) / (d : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hd_pos]; exact_mod_cast hdm
  have hs_leR : (s : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hds2
  have hle_exp : Real.logb 2 (Real.exp 1) < 1.443 := logb_two_exp_one_lt
  have hterm1 : (s : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (s : ℝ)) ≤
      2 * (d : ℝ) * (Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1) := by
    have ha : (s : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (s : ℝ)) ≤
        (s : ℝ) * (Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1) :=
      mul_le_mul_of_nonneg_left hlog_le hs_posR.le
    have hb : (s : ℝ) * (Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1) ≤
        2 * (d : ℝ) * (Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1) :=
      mul_le_mul_of_nonneg_right hs_leR (by linarith)
    exact ha.trans hb
  nlinarith only [h1, hterm1, hle_exp, hs_leR, hs_posR, hd_pos]

/-- Variant binomial bound for Lemma 8 (`k ≤ s ≤ 2 * k + 1`, `1 ≤ k`, `s ≤ m + 1`):
`log₂ C(m + 1, s) ≤ 2 * k * log₂((m + 1) / k) + 6 * k + Nat.log 2 (m + 1) + 4`. -/
theorem logb_choose_two_k_succ_le {m k s : ℕ} (hk : 1 ≤ k) (hks1 : k ≤ s)
    (hks2 : s ≤ 2 * k + 1) (hsm : s ≤ m + 1) :
    Real.logb 2 (Nat.choose (m + 1) s : ℝ) ≤
      2 * (k : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ)) + 6 * (k : ℝ) +
        (Nat.log 2 (m + 1) : ℝ) + 4 := by
  have hs_pos : 0 < s := by omega
  have h1 := logb_two_choose_le hs_pos hsm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hkm : k ≤ m + 1 := hks1.trans hsm
  have hratio_le : ((m + 1 : ℕ) : ℝ) / (s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hk_pos (by exact_mod_cast hks1)
  have hlog_le : Real.logb 2 (((m + 1 : ℕ) : ℝ) / (s : ℝ)) ≤
      Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio_le
  have hlog_nn : 0 ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hk_pos]; exact_mod_cast hkm
  have hlog_top : Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (Nat.log 2 (m + 1) : ℝ) + 1 := by
    have hlt : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
      have ha : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast hk)
      have hb : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
        exact_mod_cast (lt_two_pow_log_succ (m + 1)).le
      exact ha.trans hb
    calc Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ))
        ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 (m + 1) + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt
      _ = (Nat.log 2 (m + 1) : ℝ) + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have hs_leR : (s : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hks2
  have hle_exp : Real.logb 2 (Real.exp 1) < 1.443 := logb_two_exp_one_lt
  have hterm1 : (s : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (s : ℝ)) ≤
      (2 * (k : ℝ) + 1) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    have ha := mul_le_mul_of_nonneg_left hlog_le hs_posR.le
    have hb := mul_le_mul_of_nonneg_right hs_leR hlog_nn
    exact ha.trans hb
  nlinarith only [h1, hterm1, hlog_top, hle_exp, hs_leR, hs_posR, hk_pos]

/-- Helper bounding the header bit-width `wHdr < 2 ^ denseHb (2 * (m + 1))` for compound
`encodeDense + raw bits + encodeSuccinctTree` encodings when `2 ^ 26 ≤ Nat.log 2 (m + 1)`. -/
theorem ultra_wHdr_bounds {m payLen : ℕ} (hL : 2 ^ 26 ≤ Nat.log 2 (m + 1))
    (hpay : (payLen : ℝ) ≤ (2 : ℝ) ^ (4 * Nat.log 2 (m + 1))) :
    let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
    wHdr ≤ 4 * Nat.log 2 (m + 1) + 1 ∧ wHdr < 2 ^ denseHb (2 * (m + 1)) := by
  intro wHdr
  set L := Nat.log 2 (m + 1)
  have hpay_nat : payLen ≤ 2 ^ (4 * L) := by exact_mod_cast hpay
  have hlog_pay : Nat.log 2 (payLen + 1) + 1 ≤ 4 * L + 1 := by
    have hlt : payLen + 1 < 2 ^ (4 * L + 1) := by
      have : 2 ^ (4 * L + 1) = 2 * 2 ^ (4 * L) := by rw [Nat.pow_succ, Nat.mul_comm]
      have : 2 ≤ 2 ^ (4 * L) := le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    omega
  have hhb_le : denseHb (2 * (m + 1)) ≤ 4 * L + 1 := by
    rw [denseHb_eq]
    have h1 : Nat.log 2 (2 * (m + 1) + 16) ≤ L + 2 := by
      have hlt_pow : 2 * (m + 1) + 16 < 2 ^ (L + 3) := by
        have hlt : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
        have h2_26 : 16 ≤ 2 ^ L := le_trans (by decide : 16 ≤ 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (by omega))
        have hpow3 : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt_pow)
    have h3 : 4 * (L + 2) + 64 < 2 ^ L := by
      have := Nat.lt_two_pow_self (n := L - 4)
      have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
        calc 2 ^ L = 2 ^ (4 + (L - 4)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 4 * 2 ^ (L - 4) := Nat.pow_add 2 4 _
          _ = 16 * 2 ^ (L - 4) := rfl
      omega
    have h4 : Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) ≤ L :=
      Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
    omega
  have hw_le : wHdr ≤ 4 * L + 1 := max_le hlog_pay hhb_le
  have hw_lt_hb : wHdr < 2 ^ denseHb (2 * (m + 1)) := by
    rw [denseHb_eq]
    have h1 : 4 * Nat.log 2 (2 * (m + 1) + 16) + 64 <
        2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 1) := lt_two_pow_log_succ _
    have h2 : 2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 2) =
        2 * 2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : L ≤ Nat.log 2 (2 * (m + 1) + 16) := Nat.log_mono_right (by omega)
    omega
  exact ⟨hw_le, hw_lt_hb⟩

/-- Shared payload size bound `cE + cB + cSub ≤ 2 ^ (4 * L)` for `L = Nat.log 2 (m + 1) ≥ 2 ^ 26`
and any subset `S ∋ 0` of `Fin (m + 1)`. -/
theorem compound_tree_payLen_le_pow4 {m : ℕ} (T : RootedTreeDFS m) (S : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∈ S) (hL : 2 ^ 26 ≤ Nat.log 2 (m + 1)) :
    (((encodeDense (m + 1) (finsetIndicator S)).length + S.card +
        (encodeSuccinctTree (inducedSubtree T S h0)).length : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * Nat.log 2 (m + 1)) := by
  set L := Nat.log 2 (m + 1)
  have hS_le : S.card ≤ m + 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hpop_E : popcount (finsetIndicator S) = S.card := popcount_finsetIndicator S
  have hpop_le : popcount (finsetIndicator S) ≤ m + 1 := by rw [hpop_E]; exact hS_le
  have hm1_le18 : m + 1 ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hL_ge : denseThresholdL ≤ L := by rwa [denseThresholdL_eq]
  have hsmF : denseIsSmall (m + 1) (m + 1) = false := by
    cases h : denseIsSmall (m + 1) (m + 1)
    · rfl
    · rcases (denseIsSmall_eq_true_iff (m + 1) (m + 1)).mp h with h1 | h1 | h1
      · omega
      · omega
      · exact absurd h1 (Nat.not_lt.mpr hL_ge)
  have hcE_le : ((encodeDense (m + 1) (finsetIndicator S)).length : ℝ) ≤
      Real.logb 2 (Nat.choose (m + 1) (popcount (finsetIndicator S)) : ℝ) +
        1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) := by
    rw [encodeDense_of_large _ hsmF]
    simpa only [Nat.cast_add, Nat.cast_one] using
      length_encodeDenseLarge_le (M_ref := m + 1) (finsetIndicator S) hL_ge
        (Nat.succ_pos m) hpop_le hm1_le18
  have h2L : (m : ℝ) + 1 < (2 : ℝ) ^ (L + 1) := by exact_mod_cast (lt_two_pow_log_succ (m + 1))
  have hch_m : Real.logb 2 (Nat.choose (m + 1) (popcount (finsetIndicator S)) : ℝ) ≤
      (m : ℝ) + 1 := by
    have hch_pos : (0 : ℝ) < (Nat.choose (m + 1) (popcount (finsetIndicator S)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hpop_le)
    have hle2 : Nat.choose (m + 1) (popcount (finsetIndicator S)) ≤ 2 ^ (m + 1) :=
      Nat.choose_le_two_pow _ _
    calc Real.logb 2 (Nat.choose (m + 1) (popcount (finsetIndicator S)) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (m + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hch_pos (by exact_mod_cast hle2)
      _ = (m : ℝ) + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have hdens_ratio : (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) ≤ 128 := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hy : (0 : ℝ) < ((L : ℝ) + 4) ^ ((1 : ℝ) / 4) := by positivity
    have hln_y : Real.log (((L : ℝ) + 4) ^ ((1 : ℝ) / 4)) ≤ ((L : ℝ) + 4) ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_sub_one_of_pos hy; linarith
    have hln_eq : Real.log ((L : ℝ) + 4) = 4 * Real.log (((L : ℝ) + 4) ^ ((1 : ℝ) / 4)) := by
      rw [Real.log_rpow (by positivity)]; ring
    have hlb : Real.logb 2 ((L : ℝ) + 4) ≤ 8 * ((L : ℝ) + 4) ^ ((1 : ℝ) / 4) := by
      rw [Real.logb, hln_eq, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith only [hln2, hln_y, hy]
    have hlb_nn : 0 ≤ Real.logb 2 ((L : ℝ) + 4) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hpow : (((L : ℝ) + 4) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((L : ℝ) + 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have hsq : (Real.logb 2 ((L : ℝ) + 4)) ^ 2 ≤ 64 * Real.sqrt ((L : ℝ) + 4) := by
      calc (Real.logb 2 ((L : ℝ) + 4)) ^ 2
          ≤ (8 * ((L : ℝ) + 4) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith only [hlb_nn, hlb]
        _ = 64 * Real.sqrt ((L : ℝ) + 4) := by rw [mul_pow, hpow]; norm_num
    linarith [Real.sqrt_nonneg ((L : ℝ) + 4)]
  have hdens_lin : 1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
      Real.sqrt ((L : ℝ) + 4) ≤ 128000000 * ((m : ℝ) + 1) := by
    have heq : 1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) =
        1000000 * ((m : ℝ) + 1) *
          ((Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4)) := by ring
    rw [heq]; nlinarith only [hdens_ratio, show (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) by positivity]
  have htsc_le : treeSmallConst ≤ 2 ^ (3 * L) := by
    rw [treeSmallConst_eq]
    have hdt_lt : denseThresholdL ≤ 2 ^ denseThresholdL := Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : 2 ^ denseThresholdL * denseThresholdL ≤ 2 ^ (2 * denseThresholdL) := by
      calc 2 ^ denseThresholdL * denseThresholdL
          ≤ 2 ^ denseThresholdL * 2 ^ denseThresholdL := Nat.mul_le_mul_left _ hdt_lt
        _ = 2 ^ (2 * denseThresholdL) := by rw [← Nat.pow_add, Nat.two_mul]
    have h2 : 28 ≤ 2 ^ (2 * denseThresholdL) := le_trans (by decide : 28 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by rw [denseThresholdL_eq]; decide))
    have h3 : 28 + 2 ^ denseThresholdL * denseThresholdL ≤
        2 ^ (2 * denseThresholdL) + 2 ^ (2 * denseThresholdL) := Nat.add_le_add h2 h1
    have h4 : 2 ^ (2 * denseThresholdL) + 2 ^ (2 * denseThresholdL) =
        2 ^ (2 * denseThresholdL + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have h5 : 2 ^ (2 * denseThresholdL + 1) ≤ 2 ^ (3 * L) :=
      Nat.pow_le_pow_right (by decide) (by rw [denseThresholdL_eq]; omega)
    exact (h3.trans_eq h4).trans h5
  have hcSub_pow3 : ((encodeSuccinctTree (inducedSubtree T S h0)).length : ℝ) ≤
      (2 : ℝ) ^ (3 * L) := by
    set m' := S.card - 1
    have hm'_eq : m' + 1 = S.card := by omega
    by_cases hsm' : Nat.log 2 (m' + 1) < denseThresholdL
    · have hlen_sm : (encodeSuccinctTree (inducedSubtree T S h0)).length ≤ treeSmallConst :=
        length_encodeSuccinctTree_le_small (inducedSubtree T S h0) hsm'
      exact_mod_cast hlen_sm.trans htsc_le
    · have hL' : 2 ^ 26 ≤ Nat.log 2 (m' + 1) := by
        have : denseThresholdL ≤ Nat.log 2 (m' + 1) := by omega
        rwa [denseThresholdL_eq] at this
      have hL'_le : Nat.log 2 (m' + 1) ≤ L := Nat.log_mono_right (by omega)
      have hlg : (encodeSuccinctTree (inducedSubtree T S h0)).length ≤
          2 ^ treeWhdr (Nat.log 2 (m' + 1)) :=
        length_encodeSuccinctTree_le_large (inducedSubtree T S h0) hL'
      have hlen_lg : (encodeSuccinctTree (inducedSubtree T S h0)).length ≤ 2 ^ (3 * L) := by
        have hwh_le : treeWhdr (Nat.log 2 (m' + 1)) ≤ 3 * L := by
          simp only [treeWhdr_eq]; omega
        exact hlg.trans (Nat.pow_le_pow_right (by decide) hwh_le)
      exact_mod_cast hlen_lg
  have hbig_m : (1000000000 : ℝ) * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * L) := by
    have h1 : (1000000000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (30 : ℕ) * (2 : ℝ) ^ (L + 1) = (2 : ℝ) ^ (L + 31) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (2 : ℝ) ^ (L + 31) ≤ (2 : ℝ) ^ (3 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [h1, h2, h3, h2L]
  have hpow4 : 4 * (2 : ℝ) ^ (3 * L) ≤ (2 : ℝ) ^ (4 * L) := by
    have : (4 : ℝ) * (2 : ℝ) ^ (3 * L) = (2 : ℝ) ^ (3 * L + 2) := by
      rw [pow_add]; norm_num; ring
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hSR : (S.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hS_le
  push_cast
  linarith

theorem finsetIndicator_eq {n : ℕ} (S : Finset (Fin n)) :
    finsetIndicator S = fun v => decide (v ∈ S) := rfl

theorem inducedEmb_eq {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    (i : Fin (S.card - 1 + 1)) :
    (inducedEmb S h0 i).val = selPos (finsetIndicator S) (i.val + 1) := rfl

theorem inducedIdx_eq {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ S)
    (x : Fin (m + 1)) :
    (inducedIdx S h0 x).val = rank1 (finsetIndicator S) x.val - 1 := rfl

theorem ultraTreeOverhead_eq (m : ℕ) :
    ultraTreeOverhead m =
      1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) +
        2 * treeOverhead m + 20 * (Nat.log 2 (m + 1) : ℝ) +
        3 * (denseSmallConst : ℝ) + 2 * (treeSmallConst : ℝ) + 1000 := rfl

end Papers.arxiv_1811_01248
