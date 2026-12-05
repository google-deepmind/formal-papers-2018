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
# Sharp Constant-2 Repair of Ultra-Succinct Trees (Lemma 4)

This module defines the return-vertex skeleton `ultraSkeleton T = {0} ∪ internalVertices(T) ∪
ultraReturnSet(T)`, proves the sharp cardinality bound `d ≤ |ultraSkeleton T| ≤ 2d - 1`, and
establishes the sharp constant-2 repair (`lemma_ultra_succinct_tree_repaired`) of Lemma 4
(`lemma:ultra_succinct_tree`, `main.tex:187-190`) of Dmitry Kosolobov and Nikita Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), matching the caterpillar counting
lower bound `(2d - 2) log₂(m / (2d)) - O(d)` proved in `SuccinctTreeDisproof.lean`.

## Main definitions

* `Papers.arxiv_1811_01248.ultraReturnSet`, `Papers.arxiv_1811_01248.ultraSkeleton`:
  internal vertices plus leaf-block return vertices (`d ≤ |S| ≤ 2d - 1`).
* `Papers.arxiv_1811_01248.encodeUltraTree`, `Papers.arxiv_1811_01248.ultraTreeParentExpr`:
  encoding and fixed `O(1)` Word-RAM `parent` query expression.

## Main results

* `Papers.arxiv_1811_01248.card_ultraSkeleton_bounds`: `d ≤ |ultraSkeleton T| ≤ 2d - 1`.
* `Papers.arxiv_1811_01248.lemma_ultra_succinct_tree_explicit`: universal non-asymptotic
  `2 d log₂(m / d) + C_d · d + ultraTreeOverhead m` space bound and `O(1)` Word-RAM `parent`.
* `Papers.arxiv_1811_01248.lemma_ultra_succinct_tree_repaired`: sharp constant-2 repaired
  Lemma 4 (`2 d log₂(m / d) + O(d) + o(m)` bits, universal constant Word-RAM `parent` time).
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Return-vertex skeleton `ultraSkeleton T` (`d ≤ |S| ≤ 2 d - 1`) -/

/-- Return vertices of `T`: non-root vertices `v` whose predecessor `v - 1` is a leaf with a
different parent (`T.parent v ≠ T.parent (v - 1)`). -/
def ultraReturnSet {m : ℕ} (T : RootedTreeDFS m) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun v =>
    ∃ hv : 0 < v.val,
      (⟨v.val - 1, by omega⟩ : Fin (m + 1)) ∉ T.internalVertices ∧
      T.parent v ≠ T.parent ⟨v.val - 1, by omega⟩

/-- Skeleton vertex subset `S = {0} ∪ internalVertices(T) ∪ ultraReturnSet(T)`. -/
def ultraSkeleton {m : ℕ} (T : RootedTreeDFS m) : Finset (Fin (m + 1)) :=
  insert 0 (T.internalVertices ∪ ultraReturnSet T)

theorem zero_mem_ultraSkeleton {m : ℕ} (T : RootedTreeDFS m) :
    (0 : Fin (m + 1)) ∈ ultraSkeleton T :=
  Finset.mem_insert_self 0 _

theorem internalVertices_subset_ultraSkeleton {m : ℕ} (T : RootedTreeDFS m) :
    T.internalVertices ⊆ ultraSkeleton T :=
  Finset.subset_union_left.trans (Finset.subset_insert 0 _)

theorem zero_mem_internalVertices_of_pos {m : ℕ} (T : RootedTreeDFS m) (hm : 0 < m) :
    (0 : Fin (m + 1)) ∈ T.internalVertices := by
  rw [T.mem_internalVertices_iff]
  let v1 : Fin (m + 1) := ⟨1, by omega⟩
  refine ⟨v1, by simp [v1], ?_⟩
  have hlt : (T.parent v1).val < 1 := T.parent_lt v1 (by simp [v1])
  exact Fin.ext (by simp only [Fin.val_zero]; omega)

private theorem exists_child_ancestor {m : ℕ} (T : RootedTreeDFS m) {a w : Fin (m + 1)}
    (hanc : T.isAncestor a w) (hlt : a.val < w.val) :
    ∃ u : Fin (m + 1), T.parent u = a ∧ a.val < u.val ∧ T.isAncestor u w := by
  rcases (T.isAncestor_iff a w).mp hanc with ⟨k, hk⟩
  suffices ∀ k (w : Fin (m + 1)), a.val < w.val → T.parent^[k] w = a →
      ∃ u : Fin (m + 1), T.parent u = a ∧ a.val < u.val ∧ T.isAncestor u w from this k w hlt hk
  intro k
  induction k with
  | zero =>
    intro w hw h0
    simp only [Function.iterate_zero, id_eq] at h0
    rw [h0] at hw
    exact absurd hw (lt_irrefl _)
  | succ k ih =>
    intro w hw hk
    rw [Function.iterate_succ_apply] at hk
    by_cases heq : T.parent w = a
    · exact ⟨w, heq, hw, T.isAncestor_refl w⟩
    · have hle := T.val_le_of_isAncestor ((T.isAncestor_iff a (T.parent w)).mpr ⟨k, hk⟩)
      have hlt' : a.val < (T.parent w).val := lt_of_le_of_ne hle (fun h => heq (Fin.ext h.symm))
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (T.parent w) hlt' hk
      exact ⟨u, hu1, hu2, T.isAncestor_trans hu3 (T.isAncestor_parent w)⟩

/-- Injection `ultraReturnSet T → T.internalVertices.erase 0`: for each return vertex `v`, the
unique child `u` of `T.parent v` whose subtree contains `v - 1` is a non-root internal vertex whose
rightmost descendant is `v - 1`. -/
theorem card_ultraReturnSet_le {m : ℕ} (T : RootedTreeDFS m) :
    (ultraReturnSet T).card ≤ (T.internalVertices.erase 0).card := by
  have hex : ∀ v ∈ ultraReturnSet T,
      ∃ u ∈ T.internalVertices.erase 0,
        (∀ z : Fin (m + 1), T.isAncestor u z → z.val ≤ v.val - 1) ∧
        T.isAncestor u ⟨v.val - 1, by omega⟩ := by
    intro v hv
    simp only [ultraReturnSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv_pos, hw_leaf, hpar_ne⟩ := hv
    let w : Fin (m + 1) := ⟨v.val - 1, by omega⟩
    have hpw_le : (T.parent v).val ≤ w.val := by have := T.parent_lt v hv_pos; dsimp [w]; omega
    have hpw_ne : T.parent v ≠ w := fun heq =>
      hw_leaf ((T.mem_internalVertices_iff w).mpr ⟨v, hv_pos, heq⟩)
    have hpw_lt : (T.parent v).val < w.val :=
      lt_of_le_of_ne hpw_le (fun h => hpw_ne (Fin.ext h))
    have hanc_w : T.isAncestor (T.parent v) w :=
      T.isAncestor_of_between (T.isAncestor_parent v) hpw_lt.le (by dsimp [w]; omega)
    obtain ⟨u, hpu, hu_gt, hu_anc_w⟩ := exists_child_ancestor T hanc_w hpw_lt
    have hu_ne0 : u ≠ 0 := fun h => by rw [h] at hu_gt; simp at hu_gt
    have hu_ne_w : u ≠ w := fun h => hpar_ne (by rw [← hpu, h])
    have hu_int : u ∈ T.internalVertices := by
      have hu_lt_w : u.val < w.val :=
        lt_of_le_of_ne (T.val_le_of_isAncestor hu_anc_w) (fun h => hu_ne_w (Fin.ext h))
      obtain ⟨c, hpc, hc_gt, _⟩ := exists_child_ancestor T hu_anc_w hu_lt_w
      exact (T.mem_internalVertices_iff u).mpr ⟨c, by omega, hpc⟩
    refine ⟨u, Finset.mem_erase.mpr ⟨hu_ne0, hu_int⟩, ?_, hu_anc_w⟩
    intro z huz
    by_contra hgt
    push Not at hgt
    have hv_le_z : v.val ≤ z.val := by omega
    have hu_le_v : u.val ≤ v.val :=
      (T.val_le_of_isAncestor hu_anc_w).trans (by dsimp [w]; omega)
    have hu_anc_v : T.isAncestor u v := T.isAncestor_of_between huz hu_le_v hv_le_z
    have hu_lt_v : u.val < v.val :=
      lt_of_le_of_lt (T.val_le_of_isAncestor hu_anc_w) (by dsimp [w]; omega)
    have hu_anc_pv := T.isAncestor_parent_of_lt hu_anc_v hu_lt_v
    have hle := T.val_le_of_isAncestor hu_anc_pv
    omega
  choose f hf_mem hf_max hf_anc using hex
  refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ ultraReturnSet T then f v hv else 0)
    (fun v hv => by
      rw [Finset.mem_coe] at hv ⊢
      simp only [hv, ↓reduceDIte]
      exact hf_mem v hv)
    (fun v₁ hv₁ v₂ hv₂ heq => ?_)
  rw [Finset.mem_coe] at hv₁ hv₂
  simp only [hv₁, hv₂, ↓reduceDIte] at heq
  have hv1_pos : 0 < v₁.val :=
    (Finset.mem_filter.mp (show v₁ ∈ Finset.univ.filter _ from hv₁)).2.1
  have hv2_pos : 0 < v₂.val :=
    (Finset.mem_filter.mp (show v₂ ∈ Finset.univ.filter _ from hv₂)).2.1
  have h1 := hf_max v₁ hv₁ ⟨v₂.val - 1, by omega⟩ (by rw [heq]; exact hf_anc v₂ hv₂)
  have h2 := hf_max v₂ hv₂ ⟨v₁.val - 1, by omega⟩ (by rw [← heq]; exact hf_anc v₁ hv₁)
  exact Fin.ext (by dsimp only at h1 h2; omega)

/-- Exact skeleton cardinality bounds for `1 ≤ m`: `d ≤ |ultraSkeleton T| ≤ 2 * d - 1` (and
`|ultraSkeleton T| ≤ m + 1`). -/
theorem card_ultraSkeleton_bounds {m : ℕ} (T : RootedTreeDFS m) (hm : 0 < m) :
    T.internalVertices.card ≤ (ultraSkeleton T).card ∧
    (ultraSkeleton T).card ≤ 2 * T.internalVertices.card - 1 ∧
    (ultraSkeleton T).card ≤ m + 1 := by
  have h0I := zero_mem_internalVertices_of_pos T hm
  have hd_pos : 1 ≤ T.internalVertices.card := Finset.card_pos.mpr ⟨0, h0I⟩
  have hsk_eq : ultraSkeleton T = T.internalVertices ∪ ultraReturnSet T := by
    dsimp only [ultraSkeleton]
    exact Finset.insert_eq_of_mem (Finset.mem_union_left _ h0I)
  have hle1 : T.internalVertices.card ≤ (ultraSkeleton T).card :=
    Finset.card_le_card (internalVertices_subset_ultraSkeleton T)
  have hret := card_ultraReturnSet_le T
  rw [Finset.card_erase_of_mem h0I] at hret
  have hle2 : (ultraSkeleton T).card ≤ 2 * T.internalVertices.card - 1 := by
    rw [hsk_eq]
    have := Finset.card_union_le T.internalVertices (ultraReturnSet T)
    omega
  have hle3 : (ultraSkeleton T).card ≤ m + 1 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact ⟨hle1, hle2, hle3⟩

/-- First-child property: if `u ∈ T.internalVertices` and `u + 1 < m + 1`, then
`T.parent (u + 1) = u`. -/
private theorem parent_succ_of_internal {m : ℕ} (T : RootedTreeDFS m) {u : Fin (m + 1)}
    (hu : u ∈ T.internalVertices) (hsucc : u.val + 1 < m + 1) :
    T.parent ⟨u.val + 1, hsucc⟩ = u := by
  obtain ⟨c, hc_pos, hpc⟩ := (T.mem_internalVertices_iff u).mp hu
  have hu_lt_c : u.val < c.val := by rw [← hpc]; exact T.parent_lt c hc_pos
  have hu_anc : T.isAncestor u ⟨u.val + 1, hsucc⟩ :=
    T.isAncestor_of_between (hpc ▸ T.isAncestor_parent c) (by dsimp only; omega)
      (by dsimp only; omega)
  have hu_anc_par := T.isAncestor_parent_of_lt hu_anc (by simp)
  have hle1 := T.val_le_of_isAncestor hu_anc_par
  have hle2 := T.parent_lt ⟨u.val + 1, hsucc⟩ (by simp)
  exact Fin.ext (by dsimp only at hle2; omega)

/-- Exact `O(1)` parent recovery formula from `ultraSkeleton T` and `inducedSubtree`. -/
theorem ultra_parent_formula {m : ℕ} (T : RootedTreeDFS m) {v : Fin (m + 1)} (hv : 0 < v.val) :
    let S := ultraSkeleton T
    let E := finsetIndicator S
    let r := rank1 E v.val
    let u := selPos E r
    have h0 : (0 : Fin (m + 1)) ∈ S := zero_mem_ultraSkeleton T
    have hr1 : 1 ≤ r := rank1_pos_of_zero_true E (by simp [E, finsetIndicator_eq, h0]) v.val
    have hr2 : r ≤ S.card := (rank1_le_popcount E v.val).trans_eq (popcount_finsetIndicator S)
    have hu_lt : u < m + 1 := selPos_lt E hr1 (by rw [popcount_finsetIndicator]; exact hr2)
    (T.parent v).val =
      if u < v.val ∧ (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices then u
      else selPos E (((inducedSubtree T S h0).parent ⟨r - 1, by omega⟩).val + 1) := by
  intro S E r u h0 hr1 hr2 hu_lt
  have hgap_all := selPos_rank1_le_and_gap E (by simp [E, finsetIndicator_eq, h0]) v
  have hu_le : u ≤ v.val := hgap_all.2.2.1
  have hgap : ∀ x : Fin (m + 1), u < x.val → x.val ≤ v.val → x ∉ S := fun x h1 h2 hx => by
    have hf := hgap_all.2.2.2.2 x h1 h2
    simp [E, finsetIndicator_eq, hx] at hf
  have hconst : ∀ a : ℕ, (ha : a ≤ v.val) →
      (∀ x : ℕ, (hx : x < m + 1) → a < x → x ≤ v.val →
        (⟨x, hx⟩ : Fin (m + 1)) ∉ ultraReturnSet T ∧
        (⟨x - 1, by omega⟩ : Fin (m + 1)) ∉ T.internalVertices) →
      T.parent v = T.parent ⟨a, by omega⟩ := by
    intro a ha hstep
    suffices ∀ d (x : Fin (m + 1)), x.val ≤ v.val → a ≤ x.val → x.val - a = d →
        T.parent x = T.parent ⟨a, by omega⟩ from this (v.val - a) v le_rfl ha rfl
    intro d
    induction d with
    | zero => intro x _ hax hd; exact congrArg T.parent (Fin.ext (by dsimp only; omega))
    | succ d ih =>
      intro x hxv hax hd
      have hx_gt : a < x.val := by omega
      have hst := hstep x.val x.isLt hx_gt hxv
      have hpar_eq : T.parent x = T.parent ⟨x.val - 1, by omega⟩ := by
        by_contra hne
        exact hst.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hst.2, hne⟩)
      rw [hpar_eq]
      exact ih ⟨x.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
  have hu_mem : (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ S := finsetIndicator_selPos_mem S hr1 hr2
  split_ifs with hcond
  · have hpar_u1 : T.parent ⟨u + 1, by have := v.isLt; omega⟩ = ⟨u, hu_lt⟩ :=
      parent_succ_of_internal T hcond.2 (by dsimp only; have := v.isLt; omega)
    have hEq := hconst (u + 1) (by omega) (fun x hx h1 h2 => by
      have hx_notS := hgap ⟨x, hx⟩ (by dsimp only; omega) h2
      have hxm_notS := hgap ⟨x - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      exact ⟨fun hR => hx_notS (Finset.mem_insert_of_mem (Finset.mem_union_right _ hR)),
        fun hI => hxm_notS (internalVertices_subset_ultraSkeleton T hI)⟩)
    rw [hEq, hpar_u1]
  · have hpar_eq_u : T.parent v = T.parent ⟨u, hu_lt⟩ := by
      rcases eq_or_lt_of_le hu_le with heq | hlt
      · exact congrArg T.parent (Fin.ext heq.symm)
      · have hu_notI : (⟨u, hu_lt⟩ : Fin (m + 1)) ∉ T.internalVertices :=
          fun hI => hcond ⟨hlt, hI⟩
        exact hconst u hu_le (fun x hx h1 h2 => by
          have hx_notS := hgap ⟨x, hx⟩ h1 h2
          have hxm_notI : (⟨x - 1, by omega⟩ : Fin (m + 1)) ∉ T.internalVertices := by
            by_cases hx1 : x - 1 = u
            · have hfeq : (⟨x - 1, by omega⟩ : Fin (m + 1)) = ⟨u, hu_lt⟩ := Fin.ext hx1
              rwa [hfeq]
            · exact fun hI => hgap ⟨x - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                (internalVertices_subset_ultraSkeleton T hI)
          exact ⟨fun hR => hx_notS (Finset.mem_insert_of_mem (Finset.mem_union_right _ hR)),
            hxm_notI⟩)
    have hu_pos : 0 < u := by
      by_contra hu0
      have hu_eq0 : (⟨u, hu_lt⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rcases eq_or_lt_of_le hu_le with heq | hlt
      · omega
      · exact hcond ⟨hlt, hu_eq0 ▸ zero_mem_internalVertices_of_pos T (by have := v.isLt; omega)⟩
    have hpu_inS : T.parent ⟨u, hu_lt⟩ ∈ S :=
      internalVertices_subset_ultraSkeleton T
        ((T.mem_internalVertices_iff _).mpr ⟨⟨u, hu_lt⟩, hu_pos, rfl⟩)
    have hidx_eq : inducedIdx S h0 ⟨u, hu_lt⟩ = ⟨r - 1, by omega⟩ := by
      apply Fin.ext; simp only [inducedIdx_eq]
      rw [rank1_selPos_eq E hr1 (by rw [popcount_finsetIndicator]; exact hr2)]
    have hind := inducedSubtree_parent_of_parent_mem T h0 hu_mem hu_pos hpu_inS
    rw [hidx_eq] at hind
    rw [hpar_eq_u, ← hind]; rfl

/-! ## Word-RAM expression `ultraTreeParentExpr` and encoding `encodeUltraTree` -/

/-- Register `190`: ultra-tree regime tag (`0` small, `1` large). -/
@[expose] def regUTTag : ℕ := 190
/-- Register `191`: ultra-tree body base (`base + 1`). -/
@[expose] def regUTBase : ℕ := 191
/-- Register `192`: header word bit-width `wHdr`. -/
@[expose] def regUTWhdr : ℕ := 192
/-- Register `193`: header array bit-offset. -/
@[expose] def regUTHdr : ℕ := 193
/-- Register `194`: payload body start bit-offset. -/
@[expose] def regUTBody : ℕ := 194
/-- Register `195`: saved query vertex `v`. -/
@[expose] def regUTV : ℕ := 195
/-- Register `196`: skeleton rank `r = rank1 E v`. -/
@[expose] def regUTR : ℕ := 196
/-- Register `197`: skeleton predecessor `u = selPos E r`. -/
@[expose] def regUTU : ℕ := 197
/-- Register `198`: `isInternal[r - 1]` bit. -/
@[expose] def regUTInt : ℕ := 198
/-- Register `199`: combined flag `u < v ∧ isInternal[r - 1] = 1`. -/
@[expose] def regUTDirect : ℕ := 199

/-- Read word `idx` from the 5-word ultra-tree header. -/
@[expose] def eUTHdr (idx : ℕ) : RamExpr :=
  eReadArr (.var regUTHdr) (.const idx) (.var regUTWhdr)

/-- Non-root dispatch body of `ultraTreeParentExpr`. -/
@[expose] def ultraTreeParentBody : RamExpr :=
  RamExpr.letIn regUTTag (.readBits (.var regDenseBase) (.const 1))
  (RamExpr.letIn regUTBase (eAdd (.var regDenseBase) (.const 1))
    (.ite (.eq (.var regUTTag) (.const 0))
      (callDense treeParentExpr (.var regUTBase) (.var regDenseHb) (.var regDenseArg))
      (RamExpr.letIn regUTWhdr (.readBits (.var regUTBase) (.var regDenseHb))
      (RamExpr.letIn regUTHdr (eAdd (.var regUTBase) (.var regDenseHb))
      (RamExpr.letIn regUTBody (eAdd (.var regUTHdr) (eMul (.const 5) (.var regUTWhdr)))
      (RamExpr.letIn regUTV (.var regDenseArg)
      (RamExpr.letIn regUTR
        (callDense denseRankExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0) (.var regUTV))
      (RamExpr.letIn regUTU
        (callDense denseSelectExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0) (.var regUTR))
      (RamExpr.letIn regUTInt
        (.readBits
          (eAdd (eAdd (.var regUTBody) (eUTHdr 3)) (eSub (.var regUTR) (.const 1))) (.const 1))
      (RamExpr.letIn regUTDirect
        (.ite (.lt (.var regUTU) (.var regUTV)) (.var regUTInt) (.const 0))
        (.ite (.eq (.var regUTDirect) (.const 1)) (.var regUTU)
          (callDense denseSelectExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0)
            (eAdd
              (callDense treeParentExpr (eAdd (.var regUTBody) (eUTHdr 4)) (eUTHdr 1)
                (eSub (.var regUTR) (.const 1)))
              (.const 1))))))))))))))

/-- Fixed `O(1)` Word-RAM expression computing `parent(v)` on `encodeUltraTree T`
(`regDenseBase = base`, `regDenseHb = denseHb (2 * (m + 1))`, `regDenseArg = v`). -/
@[expose] def ultraTreeParentExpr : RamExpr :=
  .ite (.eq (.var regDenseArg) (.const 0)) (.const 0) ultraTreeParentBody

/-- Unified 1-bit-tagged ultra-succinct encoding of `T : RootedTreeDFS m` achieving
`2 d log₂(m / d) + O(d) + o(m)` bits with `O(1)` Word-RAM `parent(v)`. -/
noncomputable def encodeUltraTree {m : ℕ} (T : RootedTreeDFS m) : List Bool :=
  if Nat.log 2 (m + 1) < denseThresholdL then
    encodeNat 1 0 ++ encodeSuccinctTree T
  else
    let S := ultraSkeleton T
    let h0 := zero_mem_ultraSkeleton T
    let E := finsetIndicator S
    let cE := encodeDense (m + 1) E
    let isInt : List ℕ := (List.range S.card).map fun i =>
      if h : i < S.card then
        if (⟨selPos E (i + 1), selPos_lt E (by omega)
            (by rw [popcount_finsetIndicator]; omega)⟩ : Fin (m + 1)) ∈ T.internalVertices then 1
        else 0
      else 0
    let cI := encodeArray 1 isInt
    let cSub := encodeSuccinctTree (inducedSubtree T S h0)
    let payLen := cE.length + cI.length + cSub.length
    let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
    let hdr : List ℕ := [denseHb (m + 1), denseHb (2 * S.card), 0, cE.length, cE.length + cI.length]
    encodeNat 1 1 ++ encodeNat (denseHb (2 * (m + 1))) wHdr ++ encodeArray wHdr hdr ++
      cE ++ cI ++ cSub

private theorem evalUltraTreeParentLarge {m : ℕ} (T : RootedTreeDFS m) (hm : 1 ≤ m)
    (hsm : ¬ Nat.log 2 (m + 1) < denseThresholdL)
    {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ}
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w)
    (henc : enc.length + 16 < 2 ^ w)
    (hs : HasSlice enc base (encodeUltraTree T))
    (env : ℕ → ℕ)
    (eBase : env regDenseBase = base) (eHb : env regDenseHb = denseHb (2 * (m + 1)))
    (v : Fin (m + 1)) (eArg : env regDenseArg = v.val) :
    ∃ t ≤ ultraTreeParentExpr.stepBound,
      evalExpr w enc S_work scratch text env ultraTreeParentExpr =
        some ((T.parent v).val, t) := by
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
  have hhb_w : denseHb (2 * (m + 1)) ≤ w := denseHb_le_w hN64
  have hm1_64 : 64 * ((m + 1) + 16) ^ 4 ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 4)) hN64
  have hm16 : m + 16 < 2 ^ w := by
    have h1 : m + 16 ≤ (m + 16) ^ 6 := le_self_pow₀ (by omega) (by decide)
    have h2 : 1 < 2 ^ 50 := by decide
    nlinarith only [hw, h1, h2]
  have hw1 : 1 ≤ w := by omega
  have hL : 2 ^ 26 ≤ Nat.log 2 (m + 1) := by
    have : denseThresholdL ≤ Nat.log 2 (m + 1) := by omega
    rwa [denseThresholdL_eq] at this
  set L := Nat.log 2 (m + 1)
  let S := ultraSkeleton T
  have h0 := zero_mem_ultraSkeleton T
  let E := finsetIndicator S
  let cE := encodeDense (m + 1) E
  let isInt : List ℕ := (List.range S.card).map fun i =>
    if h : i < S.card then
      if (⟨selPos E (i + 1), selPos_lt E (by omega)
          (by rw [popcount_finsetIndicator]; omega)⟩ : Fin (m + 1)) ∈ T.internalVertices then 1
      else 0
    else 0
  let cI := encodeArray 1 isInt
  let cSub := encodeSuccinctTree (inducedSubtree T S h0)
  let payLen := cE.length + cI.length + cSub.length
  let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
  let hdr : List ℕ := [denseHb (m + 1), denseHb (2 * S.card), 0, cE.length, cE.length + cI.length]
  have henc_eq : encodeUltraTree T =
      encodeNat 1 1 ++ encodeNat (denseHb (2 * (m + 1))) wHdr ++ encodeArray wHdr hdr ++
        cE ++ cI ++ cSub := by
    unfold encodeUltraTree
    simp only [show ¬ Nat.log 2 (m + 1) < denseThresholdL from hsm, ↓reduceIte]
    rfl
  have hSk := card_ultraSkeleton_bounds T hm
  have hSk3 : S.card ≤ m + 1 := hSk.2.2
  have hpop_E : popcount E = S.card := popcount_finsetIndicator S
  have hpop_le : popcount E ≤ m + 1 := by rw [hpop_E]; exact hSk3
  have hm1_le18 : m + 1 ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hcI_len : cI.length = S.card := by simp [cI, isInt, length_encodeArray]
  have hpay_pow : (payLen : ℝ) ≤ (2 : ℝ) ^ (4 * L) := by
    have := compound_tree_payLen_le_pow4 T S h0 hL
    simpa only [payLen, hcI_len] using this
  obtain ⟨_, hwHdr_lt_hb⟩ := ultra_wHdr_bounds hL hpay_pow
  rw [henc_eq] at hs
  have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
    (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
      (Nat.two_pow_pos _))
  by_cases hv0 : v.val = 0
  · simp only [hv0, ↓reduceIte] at evArg0
    have hpar0 : (T.parent v).val = 0 := by rw [show v = 0 from Fin.ext hv0, T.parent_zero]; rfl
    rw [hpar0]
    have ev := evalExpr_ite_true (f := ultraTreeParentBody) evArg0 (by decide)
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
        (Nat.two_pow_pos _))
    exact ⟨_, evalExpr_steps_le ev, ev⟩
  · simp only [hv0, ↓reduceIte] at evArg0
    have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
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
    have hsI : HasSlice enc (bodyB + cE.length) cI := by
      have h := hasSlice_right (hasSlice_left hs)
      simp only [List.length_append, length_encodeNat, hhdr_len_bits] at h
      simpa only [bodyB, Nat.add_assoc] using h
    have hsSub : HasSlice enc (bodyB + (cE.length + cI.length)) cSub := by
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
        have h1 := Nat.log_mono_right (b := 2)
          (by omega : 2 * S.card + 16 ≤ 2 * (m + 1) + 16)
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
    have hbody_w : bodyB < 2 ^ w := by omega
    have hbodySub_w : bodyB + (cE.length + cI.length) < 2 ^ w := by
      have := hsSub.le_length; omega
    have h1_w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega : w ≠ 0)
    have hv_w : v.val < 2 ^ w := by have := v.isLt; omega
    have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 1
        h1_w) hw1 (by have := hs0.le_length; rw [length_encodeNat] at this; exact this)
    rw [hasSlice_readBits_encodeNat hs0 (by decide)] at evTag
    set e1 := Function.update env regUTTag 1
    have heB1 : e1 regDenseBase = base := by
      dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
    have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e1 1
        h1_w) (by omega)
    set e2 := Function.update e1 regUTBase (base + 1)
    have heTag2 : e2 regUTTag = 1 := by
      dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
    have heHb2 : e2 regDenseHb = denseHb (2 * (m + 1)) := by
      dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact eHb
    have heArg2 : e2 regDenseArg = v.val := by
      dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact eArg
    have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 h1_w)
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 0
        (Nat.two_pow_pos _))
    simp only [Nat.one_ne_zero, ↓reduceIte] at evTag0
    have evWhdr := evalExpr_readBits (S_work := S_work) (scratch := scratch) (text := text)
      (evalDenseVar (env := e2) (v := regUTBase) (val := base + 1) (by simp [e2]) (by omega))
      (evalDenseVar heHb2 (by omega)) hhb_w
      (by have := hs1.le_length; rw [length_encodeNat] at this; exact this)
    rw [hasSlice_readBits_encodeNat hs1 hwHdr_lt_hb] at evWhdr
    set e3 := Function.update e2 regUTWhdr wHdr
    have heB3 : e3 regUTBase = base + 1 := by
      dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
    have heHb3 : e3 regDenseHb = denseHb (2 * (m + 1)) := by
      dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heHb2
    have heArg3 : e3 regDenseArg = v.val := by
      dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
    have evHdrB := evalExpr_eAdd (w := w) (enc := enc) (S_work := S_work) (scratch := scratch)
      (text := text) (evalDenseVar heB3 (by omega))
      (evalDenseVar heHb3 (by omega)) (by omega)
    set e4 := Function.update e3 regUTHdr (base + 1 + denseHb (2 * (m + 1)))
    have heWh4 : e4 regUTWhdr = wHdr := by
      dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
    have heArg4 : e4 regDenseArg = v.val := by
      dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heArg3
    have evBodyB := evalExpr_eAdd (w := w)
      (evalDenseVar (env := e4) (v := regUTHdr) (val := base + 1 + denseHb (2 * (m + 1)))
        (by simp [e4]) (by omega))
      (evalExpr_eMul (evalDenseConst
        (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        e4 5 (by omega)) (evalDenseVar heWh4 (by omega)) (by omega))
      (by omega)
    set e5 := Function.update e4 regUTBody bodyB
    have heArg5 : e5 regDenseArg = v.val := by
      dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heArg4
    have evV := evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
      (text := text) heArg5 hv_w
    set e6 := Function.update e5 regUTV v.val
    have evHdrAt : ∀ (env' : ℕ → ℕ),
        env' regUTWhdr = wHdr → env' regUTHdr = base + 1 + denseHb (2 * (m + 1)) →
        ∀ (idx : ℕ) (hidx : idx < 5) (val : ℕ), hdr[idx]'hidx = val →
          ∃ t, evalExpr w enc S_work scratch text env' (eUTHdr idx) = some (val, t) := by
      intro env' hW hH idx hidx val hval
      have hfit := encodeArray_slot_fit (W := wHdr) (b := idx) (xs := hdr) hidx
      obtain ⟨t, ht⟩ := evalExpr_eReadArr (evalDenseVar hH (by omega))
        (evalDenseConst
          (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env' idx
          (by omega))
        (evalDenseVar hW (by omega)) hwHdr_w
        (hasSlice_slot_le hs2 hfit)
        (by have := hs2.le_length; omega)
      rw [hasSlice_readBits_encodeArray hs2 (i := idx) hidx (hhdr_lt _ (List.getElem_mem _)),
        hval] at ht
      exact ⟨t, ht⟩
    have evBaseEAt : ∀ (env' : ℕ → ℕ),
        env' regUTWhdr = wHdr → env' regUTHdr = base + 1 + denseHb (2 * (m + 1)) →
        env' regUTBody = bodyB →
        ∃ t, evalExpr w enc S_work scratch text env'
          (eAdd (.var regUTBody) (eUTHdr 2)) = some (bodyB, t) := by
      intro env' hW hH hB
      obtain ⟨_, h0e⟩ := evHdrAt env' hW hH 2 (by decide) 0 rfl
      exact ⟨_, by simpa only [Nat.add_zero] using
        evalExpr_eAdd (evalDenseVar hB hbody_w) h0e (by simpa only [Nat.add_zero] using hbody_w)⟩
    have hFrame6 : e6 regUTWhdr = wHdr ∧ e6 regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧
        e6 regUTBody = bodyB := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact heWh4
      · dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp [e4]
      · dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
    obtain ⟨_, evR⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
      (text := text) (N := m + 1) (env := e6) (evBaseEAt e6 hFrame6.1 hFrame6.2.1 hFrame6.2.2)
      (evHdrAt (Function.update e6 regDenseBase bodyB)
        (by rw [Function.update_of_ne (by decide)]; exact hFrame6.1)
        (by rw [Function.update_of_ne (by decide)]; exact hFrame6.2.1)
        0 (by decide) (denseHb (m + 1)) rfl)
      ⟨_, evalDenseVar (env := Function.update (Function.update e6 regDenseBase bodyB)
        regDenseHb (denseHb (m + 1))) (v := regUTV) (val := v.val)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e6])
        hv_w⟩
      (fun env' eB' eH' eA' =>
        ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
          hm1_64 henc hsE eB' eH').1 v.val v.isLt eA')
    set r := rank1 E v.val
    have h0S : (0 : Fin (m + 1)) ∈ S := h0
    have hr1 : 1 ≤ r := rank1_pos_of_zero_true E (by simp [E, finsetIndicator_eq, h0S]) v.val
    have hr2 : r ≤ S.card := (rank1_le_popcount E v.val).trans_eq hpop_E
    have hr_w : r < 2 ^ w := evalExpr_val_lt evR
    set e7 := Function.update e6 regUTR r
    have hFrame7 : e7 regUTWhdr = wHdr ∧ e7 regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧
        e7 regUTBody = bodyB :=
      ⟨by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hFrame6.1,
       by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hFrame6.2.1,
       by dsimp [e7]; rw [Function.update_of_ne (by decide)]; exact hFrame6.2.2⟩
    have heV7 : e7 regUTV = v.val := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
    obtain ⟨_, evU⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
      (text := text) (N := m + 1) (env := e7) (evBaseEAt e7 hFrame7.1 hFrame7.2.1 hFrame7.2.2)
      (evHdrAt (Function.update e7 regDenseBase bodyB)
        (by rw [Function.update_of_ne (by decide)]; exact hFrame7.1)
        (by rw [Function.update_of_ne (by decide)]; exact hFrame7.2.1)
        0 (by decide) (denseHb (m + 1)) rfl)
      ⟨_, evalDenseVar (env := Function.update (Function.update e7 regDenseBase bodyB)
        regDenseHb (denseHb (m + 1))) (v := regUTR) (val := r)
        (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp [e7])
        hr_w⟩
      (fun env' eB' eH' eA' =>
        ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
          hm1_64 henc hsE eB' eH').2.2 r hr1 (by rw [hpop_E]; exact hr2) eA')
    set u := selPos E r
    have hu_lt : u < m + 1 := selPos_lt E hr1 (by rw [hpop_E]; exact hr2)
    have hu_w : u < 2 ^ w := evalExpr_val_lt evU
    set e8 := Function.update e7 regUTU u
    have hFrame8 : e8 regUTWhdr = wHdr ∧ e8 regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧
        e8 regUTBody = bodyB :=
      ⟨by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact hFrame7.1,
       by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact hFrame7.2.1,
       by dsimp [e8]; rw [Function.update_of_ne (by decide)]; exact hFrame7.2.2⟩
    have heV8 : e8 regUTV = v.val := by
      dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heV7
    have heR8 : e8 regUTR = r := by
      dsimp only [e8]; rw [Function.update_of_ne (by decide)]; simp [e7]
    obtain ⟨_, evOffI8⟩ := evHdrAt e8 hFrame8.1 hFrame8.2.1 3 (by decide) cE.length rfl
    have hfitI' : (r - 1) + 1 ≤ cI.length := by rw [hcI_len]; omega
    have hbodyE_w : bodyB + cE.length < 2 ^ w := by have := hsI.le_length; omega
    have hbodyER_w : bodyB + cE.length + (r - 1) < 2 ^ w := by have := hsI.le_length; omega
    have evInt := evalExpr_readBits
      (evalExpr_eAdd
        (evalExpr_eAdd (evalDenseVar hFrame8.2.2 hbody_w) evOffI8 hbodyE_w)
        (evalExpr_eSub (evalDenseVar heR8 hr_w)
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e8 1 h1_w))
        hbodyER_w)
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        e8 1 h1_w) hw1 (hasSlice_slot_le hsI hfitI')
    have hreadI := hasSlice_readBits_encodeArray hsI (i := r - 1) (by simp [isInt]; omega)
      (by simp only [isInt, List.getElem_map, List.getElem_range]; split_ifs <;> decide)
    simp only [Nat.mul_one, isInt, List.getElem_map, List.getElem_range,
      show r - 1 < S.card by omega, ↓reduceDIte, show r - 1 + 1 = r by omega] at hreadI
    rw [hreadI] at evInt
    set intBit := if (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices then 1 else 0
    set e9 := Function.update e8 regUTInt intBit
    have hFrame9 : e9 regUTWhdr = wHdr ∧ e9 regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧
        e9 regUTBody = bodyB :=
      ⟨by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact hFrame8.1,
       by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact hFrame8.2.1,
       by dsimp [e9]; rw [Function.update_of_ne (by decide)]; exact hFrame8.2.2⟩
    have heU9 : e9 regUTU = u := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; simp [e8]
    have heV9 : e9 regUTV = v.val := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heV8
    have heR9 : e9 regUTR = r := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heR8
    have evLtUV := evalExpr_lt (enc := enc) (S_work := S_work) (scratch := scratch)
      (text := text) hw1 (evalDenseVar heU9 hu_w) (evalDenseVar heV9 hv_w)
    have evDirect : ∃ t, evalExpr w enc S_work scratch text e9
        (.ite (.lt (.var regUTU) (.var regUTV)) (.var regUTInt) (.const 0)) =
        some (if u < v.val ∧ (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices
          then 1 else 0, t) := by
      by_cases huv : u < v.val
      · simp only [huv, ↓reduceIte, true_and] at evLtUV ⊢
        exact ⟨_, evalExpr_ite_true evLtUV (by decide)
          (evalDenseVar (env := e9) (v := regUTInt) (val := intBit) (by simp [e9])
            (by dsimp [intBit]; split_ifs <;> [exact h1_w; exact Nat.two_pow_pos _]))⟩
      · simp only [huv, ↓reduceIte, false_and] at evLtUV ⊢
        exact ⟨_, evalExpr_ite_false evLtUV
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e9 0 (Nat.two_pow_pos _))⟩
    obtain ⟨_, evDir⟩ := evDirect
    set dirBit := if u < v.val ∧ (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices then 1 else 0
    set e10 := Function.update e9 regUTDirect dirBit
    have hFrame10 : e10 regUTWhdr = wHdr ∧ e10 regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧
        e10 regUTBody = bodyB :=
      ⟨by dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact hFrame9.1,
       by dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact hFrame9.2.1,
       by dsimp [e10]; rw [Function.update_of_ne (by decide)]; exact hFrame9.2.2⟩
    have heU10 : e10 regUTU = u := by
      dsimp only [e10]; rw [Function.update_of_ne (by decide)]; exact heU9
    have heR10 : e10 regUTR = r := by
      dsimp only [e10]; rw [Function.update_of_ne (by decide)]; exact heR9
    have evCmpDir := evalExpr_eq hw1
      (evalDenseVar (env := e10) (v := regUTDirect) (val := dirBit) (by simp [e10])
        (by dsimp [dirBit]; split_ifs <;> [exact h1_w; exact Nat.two_pow_pos _]))
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e10 1
        h1_w)
    have hform : (T.parent v).val =
        if u < v.val ∧ (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices then u
        else selPos E (((inducedSubtree T S h0).parent ⟨r - 1, by omega⟩).val + 1) :=
      ultra_parent_formula T hv_pos
    have evFinal : ∃ t, evalExpr w enc S_work scratch text e10
        (.ite (.eq (.var regUTDirect) (.const 1)) (.var regUTU)
          (callDense denseSelectExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0)
            (eAdd
              (callDense treeParentExpr (eAdd (.var regUTBody) (eUTHdr 4)) (eUTHdr 1)
                (eSub (.var regUTR) (.const 1)))
              (.const 1)))) = some ((T.parent v).val, t) := by
      by_cases hcond : u < v.val ∧ (⟨u, hu_lt⟩ : Fin (m + 1)) ∈ T.internalVertices
      · have hdb1 : dirBit = 1 := by simp [dirBit, hcond]
        simp only [hdb1, ↓reduceIte] at evCmpDir
        have hpar_eq : (T.parent v).val = u := by rw [hform]; simp [hcond]
        rw [hpar_eq]
        exact ⟨_, evalExpr_ite_true evCmpDir (by decide) (evalDenseVar heU10 hu_w)⟩
      · have hdb0 : dirBit = 0 := by simp [dirBit, hcond]
        simp only [hdb0, Nat.zero_ne_one, ↓reduceIte] at evCmpDir
        have hpar_eq : (T.parent v).val =
            selPos E (((inducedSubtree T S h0).parent ⟨r - 1, by omega⟩).val + 1) := by
          rw [hform]; simp [hcond]
        rw [hpar_eq]
        set e10a := Function.update (Function.update e10 regDenseBase bodyB)
          regDenseHb (denseHb (m + 1))
        have hFrame10a : e10a regUTWhdr = wHdr ∧
            e10a regUTHdr = base + 1 + denseHb (2 * (m + 1)) ∧ e10a regUTBody = bodyB :=
          ⟨by dsimp [e10a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hFrame10.1,
           by dsimp [e10a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hFrame10.2.1,
           by dsimp [e10a]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hFrame10.2.2⟩
        have heR10a : e10a regUTR = r := by
          dsimp only [e10a]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact heR10
        have evBaseSub : ∃ t, evalExpr w enc S_work scratch text e10a
            (eAdd (.var regUTBody) (eUTHdr 4)) =
            some (bodyB + (cE.length + cI.length), t) := by
          obtain ⟨_, h4e⟩ := evHdrAt e10a hFrame10a.1 hFrame10a.2.1 4 (by decide)
            (cE.length + cI.length) rfl
          exact ⟨_, evalExpr_eAdd (evalDenseVar hFrame10a.2.2 hbody_w) h4e hbodySub_w⟩
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
        have hsub_hw : 2 ^ 50 * (S.card - 1 + 16) ^ 6 ≤ 2 ^ w :=
          le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)) hw
        have h2S_eq : 2 * (S.card - 1 + 1) = 2 * S.card := by omega
        have hr_sub : r - 1 < S.card - 1 + 1 := by omega
        set subPar := ((inducedSubtree T S h0).parent ⟨r - 1, hr_sub⟩).val
        obtain ⟨_, evSubPar⟩ := evalDenseCallGen (fn := treeParentExpr) (res := subPar)
          (S_work := S_work) (scratch := scratch)
          (text := text) (N := 2 * (S.card - 1 + 1)) (env := e10a) evBaseSub
          (evHdrAt (Function.update e10a regDenseBase (bodyB + (cE.length + cI.length)))
            (by rw [Function.update_of_ne (by decide)]; exact hFrame10a.1)
            (by rw [Function.update_of_ne (by decide)]; exact hFrame10a.2.1)
            1 (by decide) (denseHb (2 * (S.card - 1 + 1))) (by simp [hdr, h2S_eq]))
          ⟨_, evalExpr_eSub
            (evalDenseVar (env := Function.update
              (Function.update e10a regDenseBase (bodyB + (cE.length + cI.length)))
              regDenseHb (denseHb (2 * (S.card - 1 + 1)))) (v := regUTR) (val := r)
              (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                  exact heR10a) hr_w)
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              _ 1 h1_w)⟩
          (fun env' eB' eH' eA' =>
            (lemma_succinct_tree_explicit (inducedSubtree T S h0)).2
              (S_work := S_work) (scratch := scratch) (text := text)
              hsub_hw henc hsSub env' eB' eH' ⟨r - 1, hr_sub⟩ eA')
        have hsp_lt : subPar < S.card := by
          have := ((inducedSubtree T S h0).parent ⟨r - 1, hr_sub⟩).isLt; omega
        have hsp_w : subPar + 1 < 2 ^ w := by omega
        have evArgSel : ∃ t, evalExpr w enc S_work scratch text e10a
            (eAdd
              (callDense treeParentExpr (eAdd (.var regUTBody) (eUTHdr 4)) (eUTHdr 1)
                (eSub (.var regUTR) (.const 1)))
              (.const 1)) = some (subPar + 1, t) :=
          ⟨_, evalExpr_eAdd evSubPar
            (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
              e10a 1 h1_w) hsp_w⟩
        obtain ⟨_, evSel⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
          (text := text) (N := m + 1) (env := e10)
          (evBaseEAt e10 hFrame10.1 hFrame10.2.1 hFrame10.2.2)
          (evHdrAt (Function.update e10 regDenseBase bodyB)
            (by rw [Function.update_of_ne (by decide)]; exact hFrame10.1)
            (by rw [Function.update_of_ne (by decide)]; exact hFrame10.2.1)
            0 (by decide) (denseHb (m + 1)) rfl)
          evArgSel
          (fun env' eB' eH' eA' =>
            ((dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).2
              hm1_64 henc hsE eB' eH').2.2 (subPar + 1) (Nat.succ_pos _)
              (by rw [hpop_E]; exact hsp_lt) eA')
        exact ⟨_, evalExpr_ite_false evCmpDir evSel⟩
    obtain ⟨_, evF⟩ := evFinal
    have ev : evalExpr w enc S_work scratch text env ultraTreeParentExpr =
        some ((T.parent v).val, _) :=
      evalExpr_ite_false (t := .const 0) evArg0 (evalExpr_letIn evTag
        (evalExpr_letIn evBase1 (evalExpr_ite_false evTag0 (evalExpr_letIn evWhdr
          (evalExpr_letIn evHdrB (evalExpr_letIn evBodyB (evalExpr_letIn evV
            (evalExpr_letIn evR (evalExpr_letIn evU (evalExpr_letIn evInt
              (evalExpr_letIn evDir evF)))))))))))
    exact ⟨_, evalExpr_steps_le ev, ev⟩

/-- Universal non-asymptotic sharp constant-2 repair of Lemma 4 (`lemma:ultra_succinct_tree`,
`main.tex:187-190`): every tree `T : RootedTreeDFS m` with `m ≥ 1` and `d = |internalVertices T|`
internal vertices is encoded in at most `2 d log₂(m / d) + 800000010 d + 2 * ultraTreeOverhead m`
bits with exact `O(1)` Word-RAM `parent(v)` via `ultraTreeParentExpr`. -/
theorem lemma_ultra_succinct_tree_explicit {m : ℕ} (T : RootedTreeDFS m) (hm : 1 ≤ m) :
    let d := T.internalVertices.card
    ((encodeUltraTree T).length : ℝ) ≤
      2 * (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) + 800000010 * (d : ℝ) +
        2 * ultraTreeOverhead m ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (encodeUltraTree T) →
      ∀ (env : ℕ → ℕ),
        env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
        ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
          ∃ t ≤ ultraTreeParentExpr.stepBound,
            evalExpr w enc S_work scratch text env ultraTreeParentExpr =
              some ((T.parent v).val, t)) := by
  intro d
  have h0I := zero_mem_internalVertices_of_pos T hm
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨0, h0I⟩
  have hdm : d ≤ m := by
    have hm_leaf : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉ T.internalVertices := by
      rw [T.mem_internalVertices_iff]; rintro ⟨v, hv_pos, hv_eq⟩
      have hlt := T.parent_lt v hv_pos; rw [hv_eq] at hlt
      exact absurd v.isLt (by simp at hlt; omega)
    have hsub : T.internalVertices ⊆ Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩ :=
      fun u hu => Finset.mem_erase.mpr ⟨fun h => hm_leaf (h ▸ hu), Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc; omega
  have hlog_nn : 0 ≤ Real.logb 2 ((m : ℝ) / (d : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div (Nat.cast_pos.mpr hd_pos)]; exact_mod_cast hdm
  have hw_facts : ∀ {w : ℕ}, 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      50 ≤ w ∧ denseHb (2 * (m + 1)) ≤ w ∧ 64 * ((m + 1) + 16) ^ 4 ≤ 2 ^ w ∧
      m + 16 < 2 ^ w := fun {w} hw => by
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
    exact ⟨h50, denseHb_le_w hN64, hm1_64, hm16⟩
  by_cases hsm : Nat.log 2 (m + 1) < denseThresholdL
  · have henc_eq : encodeUltraTree T = encodeNat 1 0 ++ encodeSuccinctTree T := by
      simp [encodeUltraTree, hsm]
    refine ⟨?_, ?_⟩
    · rw [henc_eq, List.length_append, length_encodeNat, Nat.cast_add, Nat.cast_one]
      have h1 := (lemma_succinct_tree_explicit T).1
      have hm_le : m + 1 ≤ 2 ^ denseThresholdL :=
        (lt_two_pow_log_succ (m + 1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h2m_le : (2 * (m : ℝ)) ≤ (treeSmallConst : ℝ) := by
        have hnat : 2 * m ≤ treeSmallConst := by
          rw [treeSmallConst_eq]
          have h1 : 2 * m ≤ (m + 1) * 2 := by omega
          have h2 : (m + 1) * 2 ≤ 2 ^ denseThresholdL * denseThresholdL :=
            Nat.mul_le_mul hm_le (by rw [denseThresholdL_eq]; decide)
          exact (h1.trans h2).trans (Nat.le_add_left _ 28)
        exact_mod_cast hnat
      have hnn1 : (0 : ℝ) ≤ 2 * (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) := by positivity
      have hnn2 : (0 : ℝ) ≤ 800000010 * (d : ℝ) := by positivity
      have hnn3 : (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) *
          (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by positivity
      have hnn4 : (0 : ℝ) ≤ treeOverhead m := by simp only [treeOverhead_eq]; positivity
      have hnn5 : (0 : ℝ) ≤ 20 * (Nat.log 2 (m + 1) : ℝ) := by positivity
      have hnn6 : (0 : ℝ) ≤ 3 * (denseSmallConst : ℝ) := by positivity
      have hnn7 : (0 : ℝ) ≤ (treeSmallConst : ℝ) := Nat.cast_nonneg _
      simp only [ultraTreeOverhead_eq]
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb v eArg
      obtain ⟨hw50, hhb_w, _, hm16⟩ := hw_facts hw
      have hw1 : 1 ≤ w := by omega
      rw [henc_eq] at hs
      have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
          (Nat.two_pow_pos _))
      by_cases hv0 : v.val = 0
      · simp only [hv0, ↓reduceIte] at evArg0
        have hpar0 : (T.parent v).val = 0 := by rw [show v = 0 from Fin.ext hv0, T.parent_zero]; rfl
        rw [hpar0]
        have ev := evalExpr_ite_true (f := ultraTreeParentBody) evArg0 (by decide)
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
            (Nat.two_pow_pos _))
        exact ⟨_, evalExpr_steps_le ev, ev⟩
      · simp only [hv0, ↓reduceIte] at evArg0
        have hsTag : HasSlice enc base (encodeNat 1 0) := hasSlice_left hs
        have hsSub : HasSlice enc (base + 1) (encodeSuccinctTree T) := by
          have h1 := hasSlice_right hs; rwa [length_encodeNat] at h1
        have hbase_w : base + 1 < 2 ^ w := by
          have := hsTag.le_length; rw [length_encodeNat] at this; omega
        have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 1
            (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
          (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
        set e1 := Function.update env regUTTag 0
        have heB1 : e1 regDenseBase = base := by
          dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
        have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e1 1
            (Nat.one_lt_two_pow (by omega : w ≠ 0))) hbase_w
        set e2 := Function.update e1 regUTBase (base + 1)
        have heTag2 : e2 regUTTag = 0 := by
          dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
        have heHb2 : e2 regDenseHb = denseHb (2 * (m + 1)) := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eHb
        have heArg2 : e2 regDenseArg = v.val := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eArg
        have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.two_pow_pos _))
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 0
            (Nat.two_pow_pos _))
        simp only [↓reduceIte] at evTag0
        obtain ⟨_, evCall⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
          (text := text) (N := 2 * (m + 1)) (env := e2)
          ⟨_, evalDenseVar (env := e2) (v := regUTBase) (val := base + 1) (by simp [e2]) hbase_w⟩
          ⟨_, evalDenseVar (env := Function.update e2 regDenseBase (base + 1))
            (v := regDenseHb) (val := denseHb (2 * (m + 1)))
            (by rw [Function.update_of_ne (by decide)]; exact heHb2)
            (lt_of_le_of_lt hhb_w Nat.lt_two_pow_self)⟩
          ⟨_, evalDenseVar
            (env := Function.update (Function.update e2 regDenseBase (base + 1))
              regDenseHb (denseHb (2 * (m + 1))))
            (v := regDenseArg) (val := v.val)
            (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                exact heArg2) (by have := v.isLt; omega)⟩
          (fun env' eB' eH' eA' =>
            (lemma_succinct_tree_explicit T).2 hw henc hsSub env' eB' eH' v eA')
        have ev := evalExpr_ite_false (t := .const 0) evArg0 (evalExpr_letIn evTag
          (evalExpr_letIn evBase1 (evalExpr_ite_true
            (f := RamExpr.letIn regUTWhdr (.readBits (.var regUTBase) (.var regDenseHb))
              (RamExpr.letIn regUTHdr (eAdd (.var regUTBase) (.var regDenseHb))
              (RamExpr.letIn regUTBody (eAdd (.var regUTHdr) (eMul (.const 5) (.var regUTWhdr)))
              (RamExpr.letIn regUTV (.var regDenseArg)
              (RamExpr.letIn regUTR
                (callDense denseRankExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0)
                  (.var regUTV))
              (RamExpr.letIn regUTU
                (callDense denseSelectExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0)
                  (.var regUTR))
              (RamExpr.letIn regUTInt
                (.readBits
                  (eAdd (eAdd (.var regUTBody) (eUTHdr 3)) (eSub (.var regUTR) (.const 1)))
                  (.const 1))
              (RamExpr.letIn regUTDirect
                (.ite (.lt (.var regUTU) (.var regUTV)) (.var regUTInt) (.const 0))
                (.ite (.eq (.var regUTDirect) (.const 1)) (.var regUTU)
                  (callDense denseSelectExpr (eAdd (.var regUTBody) (eUTHdr 2)) (eUTHdr 0)
                    (eAdd
                      (callDense treeParentExpr (eAdd (.var regUTBody) (eUTHdr 4)) (eUTHdr 1)
                        (eSub (.var regUTR) (.const 1)))
                      (.const 1))))))))))))
            evTag0 (by decide) evCall)))
        exact ⟨_, evalExpr_steps_le ev, ev⟩
  · have hL : 2 ^ 26 ≤ Nat.log 2 (m + 1) := by
      have : denseThresholdL ≤ Nat.log 2 (m + 1) := by omega
      rwa [denseThresholdL_eq] at this
    set L := Nat.log 2 (m + 1)
    let S := ultraSkeleton T
    have h0 := zero_mem_ultraSkeleton T
    let E := finsetIndicator S
    let cE := encodeDense (m + 1) E
    let isInt : List ℕ := (List.range S.card).map fun i =>
      if h : i < S.card then
        if (⟨selPos E (i + 1), selPos_lt E (by omega)
            (by rw [popcount_finsetIndicator]; omega)⟩ : Fin (m + 1)) ∈ T.internalVertices then 1
        else 0
      else 0
    let cI := encodeArray 1 isInt
    let cSub := encodeSuccinctTree (inducedSubtree T S h0)
    let payLen := cE.length + cI.length + cSub.length
    let wHdr := max (Nat.log 2 (payLen + 1) + 1) (denseHb (2 * (m + 1)))
    let hdr : List ℕ := [denseHb (m + 1), denseHb (2 * S.card), 0, cE.length, cE.length + cI.length]
    have henc_eq : encodeUltraTree T =
        encodeNat 1 1 ++ encodeNat (denseHb (2 * (m + 1))) wHdr ++ encodeArray wHdr hdr ++
          cE ++ cI ++ cSub := by
      unfold encodeUltraTree
      simp only [show ¬ Nat.log 2 (m + 1) < denseThresholdL from hsm, ↓reduceIte]
      rfl
    have hSk := card_ultraSkeleton_bounds T hm
    have hSk1 : d ≤ S.card := hSk.1
    have hSk2 : S.card ≤ 2 * d - 1 := hSk.2.1
    have hSk3 : S.card ≤ m + 1 := hSk.2.2
    have hpop_E : popcount E = S.card := popcount_finsetIndicator S
    have hpop_le : popcount E ≤ m + 1 := by rw [hpop_E]; exact hSk3
    have hm1_le18 : m + 1 ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hcE_le := (dense_bitvector_exists (M_ref := m + 1) E hpop_le le_rfl hm1_le18).1
    have hch_le : Real.logb 2 (Nat.choose (m + 1) (popcount E) : ℝ) ≤
        2 * (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) + 5 * (d : ℝ) := by
      rw [hpop_E]; exact logb_choose_two_d_le hd_pos hdm hSk1 (by omega) hSk3
    have hcI_len : cI.length = S.card := by simp [cI, isInt, length_encodeArray]
    have hcI_le : (cI.length : ℝ) ≤ 2 * (d : ℝ) := by
      rw [hcI_len]; exact_mod_cast (show S.card ≤ 2 * d by omega)
    have hcSub_le : (cSub.length : ℝ) ≤
        800000000 * (d : ℝ) + (denseSmallConst : ℝ) + (treeSmallConst : ℝ) := by
      have h1 := length_encodeSuccinctTree_linear (inducedSubtree T S h0)
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      have h2 : ((S.card - 1 : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) := by
        have : S.card - 1 + 1 ≤ 2 * d := by omega
        exact_mod_cast this
      nlinarith only [h1, h2]
    have hpay_pow : (payLen : ℝ) ≤ (2 : ℝ) ^ (4 * L) := by
      have := compound_tree_payLen_le_pow4 T S h0 hL
      simpa only [payLen, hcI_len] using this
    obtain ⟨hwHdr_le, hwHdr_lt_hb⟩ := ultra_wHdr_bounds hL hpay_pow
    refine ⟨?_, ?_⟩
    · rw [henc_eq]
      simp only [List.length_append, length_encodeNat, length_encodeArray]
      have hhdr_len : hdr.length = 5 := rfl
      rw [hhdr_len]
      have hhb_le_L : (denseHb (2 * (m + 1)) : ℝ) ≤ 4 * (L : ℝ) + 1 := by
        exact_mod_cast (le_trans (le_max_right _ _) hwHdr_le)
      have hwHdr_R : (wHdr : ℝ) ≤ 4 * (L : ℝ) + 1 := by exact_mod_cast hwHdr_le
      have hnn_tree : (0 : ℝ) ≤ treeOverhead m := by simp only [treeOverhead_eq]; positivity
      have hnn_tsc : (0 : ℝ) ≤ (treeSmallConst : ℝ) := Nat.cast_nonneg _
      have hnn_dsc : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
      have hnn_den : (0 : ℝ) ≤ 1000000 * ((m : ℝ) + 1) *
          (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by positivity
      simp only [ultraTreeOverhead_eq]
      push_cast at hcE_le ⊢
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb v eArg
      exact evalUltraTreeParentLarge T hm hsm hw henc hs env eBase eHb v eArg

/-- **Sharp Constant-2 Repair of Lemma 4 (`lemma:ultra_succinct_tree`, `main.tex:187-190`)**:
Every DFS-numbered rooted tree with `m ≥ 1` edges and `d` internal vertices can be encoded in
`2 d log₂(m / d) + O(d) + o(m)` bits with universal constant Word-RAM `parent(v)` time `C_q`.
The leading constant `2` is best possible by `lemma_ultra_succinct_tree_literal_disproof`. -/
theorem lemma_ultra_succinct_tree_repaired :
    ∃ (C_q C_d : ℕ) (err : ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → err m ≤ ε * (m : ℝ)) ∧
      (∀ {m : ℕ} (T : RootedTreeDFS m), 1 ≤ m →
        let d := T.internalVertices.card
        ∃ payload : List Bool,
          (payload.length : ℝ) ≤
            2 * (d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)) + (C_d : ℝ) * (d : ℝ) + err m ∧
          (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
            2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
            enc.length + 16 < 2 ^ w →
            HasSlice enc base payload →
            ∀ (env : ℕ → ℕ),
              env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
              ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env ultraTreeParentExpr =
                    some ((T.parent v).val, t))) := by
  refine ⟨ultraTreeParentExpr.stepBound, 800000010, fun m => 2 * ultraTreeOverhead m,
    fun ε hε => by
      obtain ⟨M₀, hM₀⟩ := ultraTreeOverhead_sublinear (ε / 2) (by linarith)
      exact ⟨M₀, fun m hm => by have := hM₀ m hm; linarith⟩,
    fun {m} T hm => ?_⟩
  exact ⟨encodeUltraTree T, lemma_ultra_succinct_tree_explicit T hm⟩

end Papers.arxiv_1811_01248
