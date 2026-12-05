module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.ShallowTree

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-!
# Heavy-First DFS Numbering (`dfn`) and HLD Lowest Common Ancestor

This module develops the heavy-first DFS numbering (`main.tex:192-194`, `306-312`) and `O(log n)`
HLD-based Lowest Common Ancestor on top of `HeavyLightDecomp` (`ShallowTree.lean`):

1. **Heavy-first DFS numbering (`dfn`, `vertexOfDfn`, `lastDfn`)**: traversing the solid child
   first at every vertex yields a bijection `dfn : V ≃ Fin n` such that every subtree `T(x)` and
   every solid path `path(a, b)` occupies a contiguous interval of `dfn` numbers, and
   `T(a) \ path(a, b)` is precisely `[dfn(b) + 1, lastDfn(a)]`.
2. **HLD Lowest Common Ancestor (`lca`, `lcaSteps`)**: computes `lca u v` in at most
   `2 * Nat.log 2 n + 1` path-top jumps.

## Main definitions

- `Papers.arxiv_1810_01726.HeavyLightDecomp.heavyFirstOrder`: heavy-first preorder list of `T(v)`.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.dfnVal`, `HeavyLightDecomp.dfn`,
  `HeavyLightDecomp.vertexOfDfn`, `HeavyLightDecomp.lastDfn`: heavy-first DFS numbering.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.lca`, `HeavyLightDecomp.lcaSteps`: `O(log n)` LCA.

## Main results

- `Papers.arxiv_1810_01726.HeavyLightDecomp.dfn_subtree_iff`: subtree interval characterization.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.dfnVal_solid_child`,
  `Papers.arxiv_1810_01726.HeavyLightDecomp.dfn_solidPath_iff`: solid-path consecutive `dfn`.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.dfn_strict_descendants_of_solidPath_iff`:
  descendant `dfn` range `[dfn b + 1, lastDfn a]` (`main.tex:309`).
- `Papers.arxiv_1810_01726.HeavyLightDecomp.dfnVal_lt_iff_dist_lt_of_ancestors`:
  order equivalence between `dfn` and root distance on ancestors (`main.tex:270-275`).
- `Papers.arxiv_1810_01726.HeavyLightDecomp.isAncestor_lca_iff`,
  `Papers.arxiv_1810_01726.HeavyLightDecomp.lcaSteps_le`: correctness and `O(log n)` time of LCA.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

namespace HeavyLightDecomp

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}
variable (hld : HeavyLightDecomp hT r)

private lemma flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x ↦ f x.val) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f a ++ ·) ih

/-- Ordered list of children of `v` placing the solid child `heavyChild v` first
(`main.tex:193`). -/
noncomputable def childList (v : V) : List V := by
  classical
  exact (match hld.heavyChild v with | some hc => [hc] | none => []) ++
    (Finset.univ.filter fun c ↦ hld.isDashedChild v c).toList

theorem mem_childList_iff {v c : V} : c ∈ hld.childList v ↔ hT.IsChild r v c := by
  classical
  unfold childList
  rw [List.mem_append, Finset.mem_toList, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hld.isDashedChild_iff]
  cases hh : hld.heavyChild v with
  | none =>
    simp
  | some hc =>
    simp only [List.mem_singleton]
    constructor
    · rintro (rfl | ⟨hchild, _⟩)
      · exact hld.heavyChild_isChild v c hh
      · exact hchild
    · intro hchild
      by_cases hEq : c = hc
      · exact Or.inl hEq
      · exact Or.inr ⟨hchild, fun h ↦ hEq (Option.some.inj h).symm⟩

theorem nodup_childList (v : V) : (hld.childList v).Nodup := by
  classical
  unfold childList
  rw [List.nodup_append]
  cases hh : hld.heavyChild v with
  | none =>
    simp [Finset.nodup_toList]
  | some hc =>
    refine ⟨List.nodup_singleton hc, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hEq
    simp only [List.mem_singleton] at ha
    rw [Finset.mem_toList, Finset.mem_filter] at hb
    subst ha hEq
    exact hb.2.2 hh

/-- Heavy-first preorder traversal of subtree `T(v)` (`main.tex:193`). -/
noncomputable def heavyFirstOrder (v : V) : List V :=
  v :: (hld.childList v).attach.flatMap (fun ⟨c, hc⟩ ↦
    have : subtreeSize hT r c < subtreeSize hT r v :=
      subtreeSize_lt_of_isChild hT (hld.mem_childList_iff.mp hc)
    heavyFirstOrder c)
termination_by subtreeSize hT r v

theorem heavyFirstOrder_eq (v : V) :
    hld.heavyFirstOrder v = v :: (hld.childList v).flatMap (fun c ↦ hld.heavyFirstOrder c) := by
  rw [heavyFirstOrder]
  exact congrArg (v :: ·) (flatMap_attach_eq (hld.childList v) (fun c ↦ hld.heavyFirstOrder c))

theorem mem_heavyFirstOrder_iff (v w : V) :
    w ∈ hld.heavyFirstOrder v ↔ hT.IsAncestor r v w := by
  induction hs : subtreeSize hT r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [hld.heavyFirstOrder_eq, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hwc⟩)
      · exact hT.isAncestor_refl r w
      · have hchild := hld.mem_childList_iff.mp hc
        have hlt := subtreeSize_lt_of_isChild hT hchild
        have hcw := (ih (subtreeSize hT r c) (by omega) c rfl).mp hwc
        exact hT.isAncestor_trans hchild.isAncestor hcw
    · intro hvw
      by_cases hEq : w = v
      · exact Or.inl hEq
      · right
        obtain ⟨c, ⟨hchild, hcw⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hvw, hEq⟩
        have hlt := subtreeSize_lt_of_isChild hT hchild
        exact ⟨c, hld.mem_childList_iff.mpr hchild,
          (ih (subtreeSize hT r c) (by omega) c rfl).mpr hcw⟩

theorem nodup_heavyFirstOrder (v : V) : (hld.heavyFirstOrder v).Nodup := by
  induction hs : subtreeSize hT r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [hld.heavyFirstOrder_eq, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨c, hc, hvc⟩ := hmem
      have hchild := hld.mem_childList_iff.mp hc
      exact hT.notMem_sector_of_isChild hchild ((hld.mem_heavyFirstOrder_iff c v).mp hvc)
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · have hlt := subtreeSize_lt_of_isChild hT (hld.mem_childList_iff.mp hc)
        exact ih (subtreeSize hT r c) (by omega) c rfl
      · apply List.Pairwise.imp_of_mem _ (hld.nodup_childList v)
        intro c₁ c₂ hc₁ hc₂ hne
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro a ha b hb hEq
        subst hEq
        have h1 := (hld.mem_heavyFirstOrder_iff c₁ a).mp ha
        have h2 := (hld.mem_heavyFirstOrder_iff c₂ a).mp hb
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne (hld.mem_childList_iff.mp hc₁)
            (hld.mem_childList_iff.mp hc₂) hne) h1 h2

theorem length_heavyFirstOrder (v : V) :
    (hld.heavyFirstOrder v).length = subtreeSize hT r v := by
  classical
  rw [← List.toFinset_card_of_nodup (hld.nodup_heavyFirstOrder v)]
  exact card_eq_subtreeSize hT r v (fun w ↦ by simp [hld.mem_heavyFirstOrder_iff])

/-- Every subtree `T(x)` appears as a contiguous slice of `heavyFirstOrder v` whenever `v` is an
ancestor of `x`. -/
theorem heavyFirstOrder_decomp {v x : V} (hvx : hT.IsAncestor r v x) :
    ∃ pre suf : List V, hld.heavyFirstOrder v = pre ++ hld.heavyFirstOrder x ++ suf := by
  induction hs : subtreeSize hT r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hEq : x = v
    · subst hEq
      exact ⟨[], [], by simp⟩
    · obtain ⟨c, ⟨hchild, hcx⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hvx, hEq⟩
      have hlt := subtreeSize_lt_of_isChild hT hchild
      obtain ⟨pre₁, suf₁, hdec₁⟩ := ih (subtreeSize hT r c) (by omega) hcx rfl
      have hcmem : c ∈ hld.childList v := hld.mem_childList_iff.mpr hchild
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hcmem
      rw [hld.heavyFirstOrder_eq, hsplit, List.flatMap_append, List.flatMap_cons, hdec₁]
      refine ⟨v :: (l₁.flatMap (fun d ↦ hld.heavyFirstOrder d) ++ pre₁),
        suf₁ ++ l₂.flatMap (fun d ↦ hld.heavyFirstOrder d), ?_⟩
      simp [List.append_assoc]

/-- Along any solid edge `(y, z)`, `heavyFirstOrder z` immediately follows `y` in
`heavyFirstOrder y`. -/
theorem heavyFirstOrder_solid_decomp {y z : V} (hs : hld.isSolidChild y z) :
    ∃ suf : List V, hld.heavyFirstOrder y = y :: (hld.heavyFirstOrder z ++ suf) := by
  classical
  rw [hld.heavyFirstOrder_eq]
  have hcl : hld.childList y =
      z :: (Finset.univ.filter fun c ↦ hld.isDashedChild y c).toList := by
    rw [hld.isSolidChild_iff] at hs
    simp [childList, hs]
  rw [hcl, List.flatMap_cons]
  exact ⟨_, rfl⟩

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have hEq : l[(⟨l.idxOf l[i], hlt⟩ : Fin l.length).val] = l[(⟨i, hi⟩ : Fin l.length).val] :=
    List.getElem_idxOf hlt
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl) hEq)

private lemma length_takeUntil_getVert_of_isPath {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ j, j ≤ p.length →
      (p.takeUntil (p.getVert j) (p.getVert_mem_support j)).length = j := by
  induction p with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rfl
  | @cons u v w hadj rest ih =>
    intro j hj
    have hrest : rest.IsPath := hp.of_cons
    have hu_not_rest : u ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    cases j with
    | zero =>
      simp only [Walk.getVert_zero, Walk.takeUntil, ↓reduceDIte]
      rfl
    | succ j' =>
      have hj' : j' ≤ rest.length := by simpa [Walk.length_cons] using hj
      have hne : u ≠ rest.getVert j' := fun hEq ↦ hu_not_rest (hEq ▸ rest.getVert_mem_support j')
      simp only [Walk.getVert_cons_succ, Walk.takeUntil, hne, ↓reduceDIte, Walk.length_cons]
      exact congrArg Nat.succ (ih hrest j' hj')

/-- Heavy-first DFS number `dfn(v) ∈ ℕ` (`main.tex:53, 192-194`). -/
noncomputable def dfnVal (v : V) : ℕ := by
  classical
  exact (hld.heavyFirstOrder r).idxOf v

theorem dfnVal_lt_card (v : V) : hld.dfnVal v < Fintype.card V := by
  classical
  have hlen : (hld.heavyFirstOrder r).length = Fintype.card V := by
    rw [hld.length_heavyFirstOrder, subtreeSize_root]
  rw [← hlen]
  exact List.idxOf_lt_length_of_mem ((hld.mem_heavyFirstOrder_iff r v).mpr (hT.isAncestor_root r v))

/-- Heavy-first DFS numbering as an explicit bijection `V ≃ Fin (Fintype.card V)`. -/
noncomputable def dfn : V ≃ Fin (Fintype.card V) := by
  classical
  have hlen : (hld.heavyFirstOrder r).length = Fintype.card V := by
    rw [hld.length_heavyFirstOrder, subtreeSize_root]
  refine
    { toFun := fun v ↦ ⟨hld.dfnVal v, hld.dfnVal_lt_card v⟩
      invFun := fun i ↦ (hld.heavyFirstOrder r)[i.val]'(by omega)
      left_inv := fun v ↦ by
        simp [dfnVal, List.getElem_idxOf]
      right_inv := fun i ↦ by
        apply Fin.ext
        simp only [dfnVal]
        exact idxOf_getElem_of_nodup (hld.nodup_heavyFirstOrder r) i.val (by omega) }

/-- Inverse of `dfn`: `vertexOfDfn i` is the vertex `v(i)` with `dfn(v(i)) = i` (`main.tex:54`). -/
noncomputable def vertexOfDfn : Fin (Fintype.card V) ≃ V := hld.dfn.symm

@[simp]
theorem dfn_vertexOfDfn (i : Fin (Fintype.card V)) : hld.dfn (hld.vertexOfDfn i) = i :=
  hld.dfn.apply_symm_apply i

@[simp]
theorem vertexOfDfn_dfn (v : V) : hld.vertexOfDfn (hld.dfn v) = v :=
  hld.dfn.symm_apply_apply v

theorem dfnVal_vertexOfDfn (i : Fin (Fintype.card V)) :
    hld.dfnVal (hld.vertexOfDfn i) = i.val :=
  congrArg Fin.val (hld.dfn_vertexOfDfn i)

theorem dfn_val_eq (v : V) : (hld.dfn v).val = hld.dfnVal v := by
  rfl

@[simp]
theorem vertexOfDfn_dfnVal (v : V) :
    hld.vertexOfDfn ⟨hld.dfnVal v, hld.dfnVal_lt_card v⟩ = v := by
  exact hld.vertexOfDfn_dfn v

theorem dfnVal_injective : Function.Injective hld.dfnVal := by
  intro _ _ h
  exact hld.dfn.injective (Fin.ext h)

/-- Largest `dfn` in subtree `T(x)` (`dfn(last(x))`, `main.tex:308`). -/
noncomputable def lastDfn (x : V) : ℕ :=
  hld.dfnVal x + subtreeSize hT r x - 1

/-- **Subtree `dfn` interval property** (`main.tex:307-308`): `w ∈ T(x)` iff
`dfn(x) ≤ dfn(w) ≤ lastDfn(x)`. -/
theorem dfn_subtree_iff (x w : V) :
    hT.IsAncestor r x w ↔ hld.dfnVal x ≤ hld.dfnVal w ∧ hld.dfnVal w ≤ hld.lastDfn x := by
  classical
  obtain ⟨pre, suf, hdec⟩ := hld.heavyFirstOrder_decomp (hT.isAncestor_root r x)
  have hnodup := hld.nodup_heavyFirstOrder r
  have hlen_x : (hld.heavyFirstOrder x).length = subtreeSize hT r x := hld.length_heavyFirstOrder x
  have hpos_x : 0 < subtreeSize hT r x := subtreeSize_pos hT r x
  have hx_head : hld.heavyFirstOrder x =
      x :: (hld.childList x).flatMap (fun c ↦ hld.heavyFirstOrder c) := hld.heavyFirstOrder_eq x
  have hx_not_pre : x ∉ pre := by
    rw [hdec, List.append_assoc, List.nodup_append] at hnodup
    intro hmp
    exact hnodup.2.2 x hmp x (List.mem_append_left suf ((hld.mem_heavyFirstOrder_iff x x).mpr
      (hT.isAncestor_refl r x))) rfl
  have hdfnx : hld.dfnVal x = pre.length := by
    unfold dfnVal
    rw [hdec, List.append_assoc, List.idxOf_append_of_notMem hx_not_pre,
      List.idxOf_append_of_mem ((hld.mem_heavyFirstOrder_iff x x).mpr (hT.isAncestor_refl r x)),
      hx_head, List.idxOf_cons_self, add_zero]
  have hw_mem_r : w ∈ hld.heavyFirstOrder r :=
    (hld.mem_heavyFirstOrder_iff r w).mpr (hT.isAncestor_root r w)
  have hget : (hld.heavyFirstOrder r)[hld.dfnVal w]'(List.idxOf_lt_length_of_mem hw_mem_r) = w :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hw_mem_r)
  constructor
  · intro hxw
    have hw_in_x : w ∈ hld.heavyFirstOrder x := (hld.mem_heavyFirstOrder_iff x w).mpr hxw
    have hw_not_pre : w ∉ pre := by
      rw [hdec, List.append_assoc, List.nodup_append] at hnodup
      intro hmp
      exact hnodup.2.2 w hmp w (List.mem_append_left suf hw_in_x) rfl
    have hdfnw : hld.dfnVal w = pre.length + (hld.heavyFirstOrder x).idxOf w := by
      unfold dfnVal
      rw [hdec, List.append_assoc, List.idxOf_append_of_notMem hw_not_pre,
        List.idxOf_append_of_mem hw_in_x]
    have hidx_lt : (hld.heavyFirstOrder x).idxOf w < (hld.heavyFirstOrder x).length :=
      List.idxOf_lt_length_of_mem hw_in_x
    unfold lastDfn
    omega
  · rintro ⟨hlo, hhi⟩
    unfold lastDfn at hhi
    have hidx_in : hld.dfnVal w - pre.length < (hld.heavyFirstOrder x).length := by omega
    have hget_x : (hld.heavyFirstOrder x)[hld.dfnVal w - pre.length]'hidx_in = w := by
      have h1 := hget
      simp only [hdec, List.append_assoc] at h1
      rw [List.getElem_append_right (by omega), List.getElem_append_left hidx_in] at h1
      exact h1
    have hw_in_x : w ∈ hld.heavyFirstOrder x := by
      rw [← hget_x]
      exact List.getElem_mem hidx_in
    exact (hld.mem_heavyFirstOrder_iff x w).mp hw_in_x

theorem lastDfn_lt_card (x : V) : hld.lastDfn x < Fintype.card V := by
  classical
  obtain ⟨pre, suf, hdec⟩ := hld.heavyFirstOrder_decomp (hT.isAncestor_root r x)
  have hlen_r : (hld.heavyFirstOrder r).length = Fintype.card V := by
    rw [hld.length_heavyFirstOrder, subtreeSize_root]
  have hlen_x : (hld.heavyFirstOrder x).length = subtreeSize hT r x := hld.length_heavyFirstOrder x
  have hpos_x : 0 < subtreeSize hT r x := subtreeSize_pos hT r x
  have hnodup := hld.nodup_heavyFirstOrder r
  have hx_not_pre : x ∉ pre := by
    rw [hdec, List.append_assoc, List.nodup_append] at hnodup
    intro hmp
    exact hnodup.2.2 x hmp x (List.mem_append_left suf ((hld.mem_heavyFirstOrder_iff x x).mpr
      (hT.isAncestor_refl r x))) rfl
  have hdfnx : hld.dfnVal x = pre.length := by
    unfold dfnVal
    rw [hdec, List.append_assoc, List.idxOf_append_of_notMem hx_not_pre,
      List.idxOf_append_of_mem ((hld.mem_heavyFirstOrder_iff x x).mpr (hT.isAncestor_refl r x)),
      hld.heavyFirstOrder_eq x, List.idxOf_cons_self, add_zero]
  have hlen_eq : (pre ++ hld.heavyFirstOrder x ++ suf).length = Fintype.card V := by
    rw [← hdec, hlen_r]
  simp only [List.length_append, hlen_x] at hlen_eq
  unfold lastDfn
  omega

/-- Strict ancestor implies strictly smaller `dfn`. -/
theorem dfnVal_lt_of_isAncestor_ne {u v : V} (huv : hT.IsAncestor r u v) (hne : u ≠ v) :
    hld.dfnVal u < hld.dfnVal v := by
  have hle := ((hld.dfn_subtree_iff u v).mp huv).1
  have hne_dfn : hld.dfnVal u ≠ hld.dfnVal v := fun hEq ↦
    hne (hld.dfn.injective (Fin.ext hEq))
  omega

/-- Along any solid edge `(y, z)`, `dfn(z) = dfn(y) + 1` (`main.tex:192-193`). -/
theorem dfnVal_solid_child {y z : V} (hs : hld.isSolidChild y z) :
    hld.dfnVal z = hld.dfnVal y + 1 := by
  classical
  obtain ⟨pre, suf, hdec⟩ := hld.heavyFirstOrder_decomp (hT.isAncestor_root r y)
  obtain ⟨suf', hdec_y⟩ := hld.heavyFirstOrder_solid_decomp hs
  have hnodup := hld.nodup_heavyFirstOrder r
  have hy_not_pre : y ∉ pre := by
    rw [hdec, List.append_assoc, List.nodup_append] at hnodup
    intro hmp
    exact hnodup.2.2 y hmp y (List.mem_append_left suf ((hld.mem_heavyFirstOrder_iff y y).mpr
      (hT.isAncestor_refl r y))) rfl
  have hz_not_pre : z ∉ pre := by
    rw [hdec, List.append_assoc, List.nodup_append] at hnodup
    intro hmp
    exact hnodup.2.2 z hmp z (List.mem_append_left suf ((hld.mem_heavyFirstOrder_iff y z).mpr
      (hld.heavyChild_isChild y z hs).isAncestor)) rfl
  have hyz_ne : y ≠ z := (hld.heavyChild_isChild y z hs).ne
  have hdfny : hld.dfnVal y = pre.length := by
    unfold dfnVal
    rw [hdec, List.append_assoc, List.idxOf_append_of_notMem hy_not_pre,
      List.idxOf_append_of_mem ((hld.mem_heavyFirstOrder_iff y y).mpr (hT.isAncestor_refl r y)),
      hdec_y, List.idxOf_cons_self, add_zero]
  have hdfnz : hld.dfnVal z = pre.length + 1 := by
    unfold dfnVal
    rw [hdec, List.append_assoc, List.idxOf_append_of_notMem hz_not_pre,
      List.idxOf_append_of_mem ((hld.mem_heavyFirstOrder_iff y z).mpr
        (hld.heavyChild_isChild y z hs).isAncestor),
      hdec_y, List.idxOf_cons_ne _ hyz_ne,
      List.idxOf_append_of_mem ((hld.mem_heavyFirstOrder_iff z z).mpr (hT.isAncestor_refl r z)),
      hld.heavyFirstOrder_eq z, List.idxOf_cons_self]
  omega

/-- Along a single solid path (`pathTop a = pathTop b` with `a` ancestor of `b`), `dfn` increments
by `1` per tree edge: `dfn(b) = dfn(a) + dist_T(a, b)`. -/
theorem dfnVal_eq_add_dist_of_same_pathTop {a b : V}
    (hab : hT.IsAncestor r a b) (hsame : hld.pathTop a = hld.pathTop b) :
    hld.dfnVal b = hld.dfnVal a + T.dist a b := by
  classical
  induction hd : T.dist r b using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    by_cases hEq : a = b
    · subst hEq; simp
    · have hb_ne : b ≠ r := by
        intro hbr; subst hbr; exact hEq (hT.isAncestor_root_iff.mp hab)
      have hb_not_top : ¬ hld.isPathTop b := by
        intro hbt
        have htop_b : (hld.pathTop b).val = b := by rw [hld.pathTop_of_isPathTop hbt]
        have ha_anc := hld.pathTop_isAncestor_self a
        rw [hsame, htop_b] at ha_anc
        exact hEq (hT.isAncestor_antisymm hab ha_anc)
      have hsolid : hld.isSolidChild (hT.treeParent r b) b := by
        by_contra hns
        exact hb_not_top (Or.inr ⟨hT.isChild_treeParent hb_ne, hns⟩)
      have hap : hT.IsAncestor r a (hT.treeParent r b) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hb_ne).mp hab with rfl | h
        · exact (hEq rfl).elim
        · exact h
      have hsame_p : hld.pathTop a = hld.pathTop (hT.treeParent r b) := by
        rw [hsame, hld.pathTop_of_solid hsolid]
      have hlen_p := hT.vertexLength_treeParent_add_one hb_ne
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen_p
      have hrec := ih (T.dist r (hT.treeParent r b)) (by omega) hap hsame_p rfl
      have hstep := hld.dfnVal_solid_child hsolid
      have hda := hT.isAncestor_iff_dist_add_dist_eq.mp hab
      have hdap := hT.isAncestor_iff_dist_add_dist_eq.mp hap
      omega

/-- **Consecutive `dfn` on solid paths** (`main.tex:192-194`): if `a` is an ancestor of `b` on the
same solid path (`pathTop a = pathTop b`), then a vertex `w` lies on `path(a, b)` iff
`dfn(a) ≤ dfn(w) ≤ dfn(b)`. -/
theorem dfn_solidPath_iff {a b : V} (hab : hT.IsAncestor r a b)
    (hsame : hld.pathTop a = hld.pathTop b) (w : V) :
    w ∈ (hT.uniquePath a b).support ↔
      hld.dfnVal a ≤ hld.dfnVal w ∧ hld.dfnVal w ≤ hld.dfnVal b := by
  classical
  constructor
  · intro hw
    have hcat := hT.uniquePath_append_of_mem_support hab
    have hwb : hT.IsAncestor r w b := by
      rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]
      exact Or.inr hw
    have haw : hT.IsAncestor r a w := by
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hab
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hwb
      have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact ⟨((hld.dfn_subtree_iff a w).mp haw).1, ((hld.dfn_subtree_iff w b).mp hwb).1⟩
  · rintro ⟨hlo, hhi⟩
    have hex : ∀ j ≤ T.dist a b, ∃ u ∈ (hT.uniquePath a b).support,
        hld.dfnVal u = hld.dfnVal a + j := by
      intro j hj
      let u := (hT.uniquePath a b).getVert j
      have hu_mem : u ∈ (hT.uniquePath a b).support := Walk.getVert_mem_support _ j
      have hcat := hT.uniquePath_append_of_mem_support hab
      have hub : hT.IsAncestor r u b := by
        rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]
        exact Or.inr hu_mem
      have hau : hT.IsAncestor r a u := by
        have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hab
        have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hub
        have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem
        exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have hsame_u : hld.pathTop a = hld.pathTop u := by
        have htop_u : hT.IsAncestor r (hld.pathTop b).val u := by
          rw [← hsame]
          exact hT.isAncestor_trans (hld.pathTop_isAncestor_self a) hau
        rw [hsame]
        exact (hld.pathTop_eq_of_isAncestor_of_pathTop_eq hub htop_u).symm
      have hdist_au : T.dist a u = j := by
        have hlen : (hT.uniquePath a b).length = T.dist a b := hT.uniquePath_length_eq_dist a b
        have htake : ((hT.uniquePath a b).takeUntil u hu_mem).IsPath :=
          (hT.uniquePath_isPath a b).takeUntil hu_mem
        have htake_eq := hT.uniquePath_eq_of_isPath htake
        have hlen_u : ((hT.uniquePath a b).takeUntil u hu_mem).length = j :=
          length_takeUntil_getVert_of_isPath (hT.uniquePath a b) (hT.uniquePath_isPath a b)
            j (by omega)
        rw [← hT.uniquePath_length_eq_dist a u, ← htake_eq, hlen_u]
      exact ⟨u, hu_mem, by rw [hld.dfnVal_eq_add_dist_of_same_pathTop hau hsame_u, hdist_au]⟩
    have hdb := hld.dfnVal_eq_add_dist_of_same_pathTop hab hsame
    obtain ⟨u, hu_mem, hudfn⟩ := hex (hld.dfnVal w - hld.dfnVal a) (by omega)
    have hEq : u = w := hld.dfn.injective (Fin.ext (by change hld.dfnVal u = hld.dfnVal w; omega))
    exact hEq ▸ hu_mem

/-- **Descendant `dfn` range** (`main.tex:309`): for any solid sub-path `path(a, b)` (`a` ancestor
of `b`, `pathTop a = pathTop b`), the strict descendants of `a` lying outside `path(a, b)` are
precisely the vertices `w` with `dfn(b) + 1 ≤ dfn(w) ≤ lastDfn(a)`. -/
theorem dfn_strict_descendants_of_solidPath_iff {a b : V} (hab : hT.IsAncestor r a b)
    (hsame : hld.pathTop a = hld.pathTop b) (w : V) :
    (hT.IsAncestor r a w ∧ w ∉ (hT.uniquePath a b).support) ↔
      hld.dfnVal b + 1 ≤ hld.dfnVal w ∧ hld.dfnVal w ≤ hld.lastDfn a := by
  rw [hld.dfn_subtree_iff a w, hld.dfn_solidPath_iff hab hsame w]
  have hab_dfn : hld.dfnVal a ≤ hld.dfnVal b := ((hld.dfn_subtree_iff a b).mp hab).1
  omega

/-- Ancestors of `u` in `T` have `dfn` strictly ordered identically to distance from root `r`
(`main.tex:270-275`). -/
theorem dfnVal_lt_iff_dist_lt_of_ancestors {u a b : V}
    (ha : hT.IsAncestor r a u) (hb : hT.IsAncestor r b u) :
    hld.dfnVal a < hld.dfnVal b ↔ T.dist r a < T.dist r b := by
  have hlin : hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
    have hcat := hT.uniquePath_append_of_mem_support ha
    have hbm : b ∈ (hT.uniquePath r u).support := hb
    rw [← hcat, Walk.mem_support_append_iff] at hbm
    rcases hbm with hba | hab
    · exact Or.inr hba
    · left
      have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp ha
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hb
      have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hab
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  constructor
  · intro hlt
    have hne : a ≠ b := fun hEq ↦ by rw [hEq] at hlt; omega
    rcases hlin with hab | hba
    · have h := hT.vertexLength_lt_of_isAncestor_ne hab hne
      simpa [SimpleGraph.vertexLength_def] using h
    · exfalso
      have := hld.dfnVal_lt_of_isAncestor_ne hba hne.symm
      omega
  · intro hlt
    have hne : a ≠ b := fun hEq ↦ by rw [hEq] at hlt; omega
    rcases hlin with hab | hba
    · exact hld.dfnVal_lt_of_isAncestor_ne hab hne
    · exfalso
      have h := hT.vertexLength_lt_of_isAncestor_ne hba hne.symm
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h
      omega

/-- Vertices on the same solid path are comparable under `IsAncestor`. -/
theorem same_pathTop_comparable {u v : V} (hsame : hld.pathTop u = hld.pathTop v) :
    hT.IsAncestor r u v ∨ hT.IsAncestor r v u := by
  classical
  have hchain : ∀ m (a b : V), T.dist r a + T.dist r b = m →
      hld.pathTop a = hld.pathTop b → hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro a b hsum hpb
      have htop_a := hld.pathTop_isAncestor_self a
      have htop_b := hld.pathTop_isAncestor_self b
      rw [← hpb] at htop_b
      by_cases hab_le : T.dist r a ≤ T.dist r b
      · by_cases hbt : b = (hld.pathTop a).val
        · subst hbt
          have hle := hT.vertexLength_le_of_isAncestor htop_a
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
          have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp htop_a
          have h0 : T.dist (hld.pathTop a).val a = 0 := by omega
          have hae : a = (hld.pathTop a).val := (hT.connected.dist_eq_zero_iff.mp h0).symm
          exact Or.inl (hae ▸ hT.isAncestor_refl r _)
        · have hb_ne_r : b ≠ r := by
            intro hbr; subst hbr
            exact hbt (hT.isAncestor_root_iff.mp htop_b).symm
          have hb_not_top : ¬ hld.isPathTop b := by
            intro ht
            have := hld.pathTop_of_isPathTop ht
            rw [← hpb] at this
            exact hbt (congrArg Subtype.val this).symm
          have hsolid_b : hld.isSolidChild (hT.treeParent r b) b := by
            by_contra hns; exact hb_not_top (Or.inr ⟨hT.isChild_treeParent hb_ne_r, hns⟩)
          have hpb' : hld.pathTop a = hld.pathTop (hT.treeParent r b) := by
            rw [hpb, hld.pathTop_of_solid hsolid_b]
          have hlb := hT.vertexLength_treeParent_add_one hb_ne_r
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlb
          rcases ihm (T.dist r a + T.dist r (hT.treeParent r b)) (by omega)
              a (hT.treeParent r b) rfl hpb' with h1 | h2
          · exact Or.inl (hT.isAncestor_trans h1 (hT.treeParent_isAncestor hb_ne_r))
          · by_cases haeq : a = hT.treeParent r b
            · subst haeq; exact Or.inl (hT.treeParent_isAncestor hb_ne_r)
            · obtain ⟨c, ⟨hca, hca'⟩, _⟩ :=
                (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨h2, haeq⟩
              have htp_anc : hT.IsAncestor r (hld.pathTop a).val (hT.treeParent r b) := by
                rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hb_ne_r).mp htop_b with
                  hEq | h
                · exact (hbt hEq.symm).elim
                · exact h
              have htop_c : hld.pathTop c = hld.pathTop a :=
                hld.pathTop_eq_of_isAncestor_of_pathTop_eq hca'
                  (hT.isAncestor_trans htp_anc hca.isAncestor)
              have hc_not_top : ¬ hld.isPathTop c := by
                intro hct
                have hce : c = (hld.pathTop a).val := by
                  have := hld.pathTop_of_isPathTop hct
                  rw [htop_c] at this
                  exact (congrArg Subtype.val this).symm
                have h1 := hca.vertexLength_eq
                have h2 := hT.vertexLength_le_of_isAncestor htp_anc
                rw [hce] at h1
                omega
              have hsolid_c : hld.isSolidChild (hT.treeParent r c) c := by
                by_contra hns; exact hc_not_top (Or.inr ⟨hT.isChild_treeParent hca.ne_root, hns⟩)
              rw [hT.isAncestor_treeParent_of_isChild hca] at hsolid_c
              have hcb : c = b := Option.some.inj (hsolid_c.symm.trans hsolid_b)
              subst hcb
              exact Or.inr hca'
      · -- Symmetric case `T.dist r b < T.dist r a`: step `a` up to `treeParent a` directly.
        have ha_ne_top : a ≠ (hld.pathTop a).val := by
          intro hat
          have hle := hT.vertexLength_le_of_isAncestor htop_b
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, ← hat] at hle
          omega
        have ha_ne_r : a ≠ r := by
          intro har; subst har
          exact ha_ne_top (hT.isAncestor_root_iff.mp htop_a).symm
        have ha_not_top : ¬ hld.isPathTop a := by
          intro ht
          have := hld.pathTop_of_isPathTop ht
          exact ha_ne_top (congrArg Subtype.val this).symm
        have hsolid_a : hld.isSolidChild (hT.treeParent r a) a := by
          by_contra hns; exact ha_not_top (Or.inr ⟨hT.isChild_treeParent ha_ne_r, hns⟩)
        have hpa' : hld.pathTop (hT.treeParent r a) = hld.pathTop b := by
          rw [← hld.pathTop_of_solid hsolid_a, hpb]
        have hla := hT.vertexLength_treeParent_add_one ha_ne_r
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hla
        rcases ihm (T.dist r (hT.treeParent r a) + T.dist r b) (by omega)
            (hT.treeParent r a) b rfl hpa' with h1 | h2
        · by_cases hbeq : b = hT.treeParent r a
          · subst hbeq; exact Or.inr (hT.treeParent_isAncestor ha_ne_r)
          · obtain ⟨c, ⟨hcb, hcb'⟩, _⟩ :=
              (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨h1, hbeq⟩
            have htp_anc : hT.IsAncestor r (hld.pathTop a).val (hT.treeParent r a) := by
              rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent ha_ne_r).mp htop_a with
                hEq | h
              · exact (ha_ne_top hEq.symm).elim
              · exact h
            have htop_c : hld.pathTop c = hld.pathTop a := by
              have := hld.pathTop_eq_of_isAncestor_of_pathTop_eq hcb'
                (by rw [← hpb]; exact hT.isAncestor_trans htp_anc hcb.isAncestor)
              rwa [← hpb] at this
            have hc_not_top : ¬ hld.isPathTop c := by
              intro hct
              have hce : c = (hld.pathTop a).val := by
                have := hld.pathTop_of_isPathTop hct
                rw [htop_c] at this
                exact (congrArg Subtype.val this).symm
              have h1' := hcb.vertexLength_eq
              have h2' := hT.vertexLength_le_of_isAncestor htp_anc
              rw [hce] at h1'
              omega
            have hsolid_c : hld.isSolidChild (hT.treeParent r c) c := by
              by_contra hns; exact hc_not_top (Or.inr ⟨hT.isChild_treeParent hcb.ne_root, hns⟩)
            rw [hT.isAncestor_treeParent_of_isChild hcb] at hsolid_c
            have hca : c = a := Option.some.inj (hsolid_c.symm.trans hsolid_a)
            subst hca
            exact Or.inl hcb'
        · exact Or.inr (hT.isAncestor_trans h2 (hT.treeParent_isAncestor ha_ne_r))
  exact hchain (T.dist r u + T.dist r v) u v rfl hsame

/-- HLD-based Lowest Common Ancestor `(lca, steps)` (`main.tex:273`), jumping the deeper path-top
up one dashed edge at a time in `O(log n)` steps. -/
noncomputable def lcaWithSteps (u v : V) (steps : ℕ) : V × ℕ := by
  classical
  exact if hsame : hld.pathTop u = hld.pathTop v then
    (if T.dist r u ≤ T.dist r v then u else v, steps + 1)
  else if hdu : T.dist r (hld.pathTop u).val ≥ T.dist r (hld.pathTop v).val then
    have hne : (hld.pathTop u).val ≠ r := by
      intro hEq
      have hdist_u : T.dist r (hld.pathTop u).val = 0 := by rw [hEq, SimpleGraph.dist_self]
      have hdist_v : T.dist r (hld.pathTop v).val = 0 := by omega
      have hv_r : (hld.pathTop v).val = r :=
        (hT.connected.dist_eq_zero_iff.mp hdist_v).symm
      exact hsame (Subtype.ext (hEq.trans hv_r.symm))
    lcaWithSteps (hT.treeParent r (hld.pathTop u).val) v (steps + 1)
  else
    have hne : (hld.pathTop v).val ≠ r := by
      intro hEq
      rw [hEq, SimpleGraph.dist_self] at hdu
      omega
    lcaWithSteps u (hT.treeParent r (hld.pathTop v).val) (steps + 1)
termination_by T.dist r u + T.dist r v
decreasing_by
  · have h1 := hld.dist_pathTop_le u
    have h2 := hT.vertexLength_treeParent_add_one hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
    omega
  · have h1 := hld.dist_pathTop_le v
    have h2 := hT.vertexLength_treeParent_add_one hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
    omega

/-- Lowest common ancestor `lca u v` computed via HLD. -/
noncomputable def lca (u v : V) : V := (hld.lcaWithSteps u v 0).1

/-- Number of HLD jumps performed by `lcaWithSteps u v 0`. -/
noncomputable def lcaSteps (u v : V) : ℕ := (hld.lcaWithSteps u v 0).2

private lemma lcaWithSteps_spec :
    ∀ k (u v : V) (steps : ℕ), T.dist r u + T.dist r v = k →
      (∀ w : V, hT.IsAncestor r w (hld.lcaWithSteps u v steps).1 ↔
        hT.IsAncestor r w u ∧ hT.IsAncestor r w v) ∧
      (hld.lcaWithSteps u v steps).2 ≤
        steps + hld.shallowTree.dist hld.shallowRoot (hld.pathTop u) +
          hld.shallowTree.dist hld.shallowRoot (hld.pathTop v) + 1 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v steps hk
    rw [lcaWithSteps]
    by_cases hsame : hld.pathTop u = hld.pathTop v
    · simp only [hsame, ↓reduceDIte]
      have hlin := hld.same_pathTop_comparable hsame
      refine ⟨fun w ↦ ?_, by omega⟩
      by_cases hle : T.dist r u ≤ T.dist r v
      · simp only [hle, ↓reduceIte]
        have huv : hT.IsAncestor r u v := by
          rcases hlin with h | h
          · exact h
          · by_cases hEq : u = v
            · subst hEq; exact hT.isAncestor_refl r u
            · exfalso
              have hlt := hT.vertexLength_lt_of_isAncestor_ne h (Ne.symm hEq)
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
              omega
        exact ⟨fun hwu ↦ ⟨hwu, hT.isAncestor_trans hwu huv⟩, fun h ↦ h.1⟩
      · simp only [hle, ↓reduceIte]
        have hvu : hT.IsAncestor r v u := by
          rcases hlin with h | h
          · exfalso
            have h1 := hT.vertexLength_le_of_isAncestor h
            rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1
            omega
          · exact h
        exact ⟨fun hwv ↦ ⟨hT.isAncestor_trans hwv hvu, hwv⟩, fun h ↦ h.2⟩
    · simp only [hsame, ↓reduceDIte]
      by_cases hdu : T.dist r (hld.pathTop u).val ≥ T.dist r (hld.pathTop v).val
      · simp only [hdu, ↓reduceDIte]
        have htop_u_ne : hld.pathTop u ≠ hld.shallowRoot := by
          intro hEq
          have h0 : T.dist r (hld.pathTop u).val = 0 := by rw [hEq]; exact SimpleGraph.dist_self
          have hv0 : T.dist r (hld.pathTop v).val = 0 := by omega
          have hvr : (hld.pathTop v).val = r := (hT.connected.dist_eq_zero_iff.mp hv0).symm
          exact hsame (hEq.trans (Subtype.ext hvr.symm))
        have hne_r : (hld.pathTop u).val ≠ r := fun hEq ↦ htop_u_ne (Subtype.ext hEq)
        have hdu_lt : T.dist r (hT.treeParent r (hld.pathTop u).val) < T.dist r u := by
          have h1 := hld.dist_pathTop_le u
          have h2 := hT.vertexLength_treeParent_add_one hne_r
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
          omega
        have hrec := ih (T.dist r (hT.treeParent r (hld.pathTop u).val) + T.dist r v)
          (by omega) (hT.treeParent r (hld.pathTop u).val) v (steps + 1) rfl
        have hpar_eq : hld.pathTop (hT.treeParent r (hld.pathTop u).val) =
            hld.shallowParent (hld.pathTop u) :=
          (hld.shallowParent_eq_of_ne (hld.pathTop u) hne_r).symm
        have hdist_u : hld.shallowTree.dist hld.shallowRoot (hld.pathTop u) =
            hld.shallowTree.dist hld.shallowRoot
              (hld.pathTop (hT.treeParent r (hld.pathTop u).val)) + 1 := by
          rw [hpar_eq]
          exact hld.shallowTree_dist_eq_parent_add_one (hld.pathTop u) htop_u_ne
        refine ⟨fun w ↦ ?_, by omega⟩
        rw [hrec.1 w]
        constructor
        · rintro ⟨hwu', hwv⟩
          exact ⟨hT.isAncestor_trans hwu' (hT.isAncestor_trans (hT.treeParent_isAncestor hne_r)
            (hld.pathTop_isAncestor_self u)), hwv⟩
        · rintro ⟨hwu, hwv⟩
          refine ⟨?_, hwv⟩
          have hnot_below : ¬ hT.IsAncestor r (hld.pathTop u).val w := by
            intro hbw
            have htop_v_anc : hT.IsAncestor r (hld.pathTop u).val v :=
              hT.isAncestor_trans hbw hwv
            have hcat := hT.uniquePath_append_of_mem_support (hld.pathTop_isAncestor_self v)
            have hmem : (hld.pathTop u).val ∈ (hT.uniquePath r v).support := htop_v_anc
            rw [← hcat, Walk.mem_support_append_iff] at hmem
            rcases hmem with hleft | hright
            · have hle := hT.vertexLength_le_of_isAncestor hleft
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
              have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hleft
              have h0 : T.dist (hld.pathTop u).val (hld.pathTop v).val = 0 := by omega
              exact hsame (Subtype.ext (hT.connected.dist_eq_zero_iff.mp h0))
            · have htop_u_below_v : hT.IsAncestor r (hld.pathTop v).val (hld.pathTop u).val := by
                have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp (hld.pathTop_isAncestor_self v)
                have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp htop_v_anc
                have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
                exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
              have hsame' := hld.pathTop_eq_of_isAncestor_of_pathTop_eq htop_v_anc htop_u_below_v
              rw [hld.pathTop_of_isPathTop (hld.pathTop u).property] at hsame'
              exact hsame hsame'
          have hcat := hT.uniquePath_append_of_mem_support (hld.pathTop_isAncestor_self u)
          have hwm : w ∈ (hT.uniquePath r u).support := hwu
          rw [← hcat, Walk.mem_support_append_iff] at hwm
          rcases hwm with hleft | hright
          · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_r).mp hleft with rfl | h
            · exact (hnot_below (hT.isAncestor_refl r _)).elim
            · exact h
          · exfalso
            have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp (hld.pathTop_isAncestor_self u)
            have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hwu
            have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
            exact hnot_below (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
      · simp only [hdu, ↓reduceDIte]
        have htop_v_ne : hld.pathTop v ≠ hld.shallowRoot := by
          intro hEq
          have h0 : T.dist r (hld.pathTop v).val = 0 := by rw [hEq]; exact SimpleGraph.dist_self
          omega
        have hne_r : (hld.pathTop v).val ≠ r := fun hEq ↦ htop_v_ne (Subtype.ext hEq)
        have hdv_lt : T.dist r (hT.treeParent r (hld.pathTop v).val) < T.dist r v := by
          have h1 := hld.dist_pathTop_le v
          have h2 := hT.vertexLength_treeParent_add_one hne_r
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
          omega
        have hrec := ih (T.dist r u + T.dist r (hT.treeParent r (hld.pathTop v).val))
          (by omega) u (hT.treeParent r (hld.pathTop v).val) (steps + 1) rfl
        have hpar_eq : hld.pathTop (hT.treeParent r (hld.pathTop v).val) =
            hld.shallowParent (hld.pathTop v) :=
          (hld.shallowParent_eq_of_ne (hld.pathTop v) hne_r).symm
        have hdist_v : hld.shallowTree.dist hld.shallowRoot (hld.pathTop v) =
            hld.shallowTree.dist hld.shallowRoot
              (hld.pathTop (hT.treeParent r (hld.pathTop v).val)) + 1 := by
          rw [hpar_eq]
          exact hld.shallowTree_dist_eq_parent_add_one (hld.pathTop v) htop_v_ne
        refine ⟨fun w ↦ ?_, by omega⟩
        rw [hrec.1 w]
        constructor
        · rintro ⟨hwu, hwv'⟩
          exact ⟨hwu, hT.isAncestor_trans hwv' (hT.isAncestor_trans (hT.treeParent_isAncestor hne_r)
            (hld.pathTop_isAncestor_self v))⟩
        · rintro ⟨hwu, hwv⟩
          refine ⟨hwu, ?_⟩
          have hnot_below : ¬ hT.IsAncestor r (hld.pathTop v).val w := by
            intro hbw
            have htop_u_anc : hT.IsAncestor r (hld.pathTop v).val u :=
              hT.isAncestor_trans hbw hwu
            have hcat := hT.uniquePath_append_of_mem_support (hld.pathTop_isAncestor_self u)
            have hmem : (hld.pathTop v).val ∈ (hT.uniquePath r u).support := htop_u_anc
            rw [← hcat, Walk.mem_support_append_iff] at hmem
            rcases hmem with hleft | hright
            · have hle := hT.vertexLength_le_of_isAncestor hleft
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
              omega
            · have htop_v_below_u : hT.IsAncestor r (hld.pathTop u).val (hld.pathTop v).val := by
                have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp (hld.pathTop_isAncestor_self u)
                have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp htop_u_anc
                have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
                exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
              have hsame' := hld.pathTop_eq_of_isAncestor_of_pathTop_eq htop_u_anc htop_v_below_u
              rw [hld.pathTop_of_isPathTop (hld.pathTop v).property] at hsame'
              exact hsame hsame'.symm
          have hcat := hT.uniquePath_append_of_mem_support (hld.pathTop_isAncestor_self v)
          have hwm : w ∈ (hT.uniquePath r v).support := hwv
          rw [← hcat, Walk.mem_support_append_iff] at hwm
          rcases hwm with hleft | hright
          · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_r).mp hleft with rfl | h
            · exact (hnot_below (hT.isAncestor_refl r _)).elim
            · exact h
          · exfalso
            have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp (hld.pathTop_isAncestor_self v)
            have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hwv
            have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
            exact hnot_below (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))

/-- Universal LCA property: `w` is an ancestor of `lca u v` iff `w` is a common ancestor of `u` and
`v`. -/
theorem isAncestor_lca_iff (u v w : V) :
    hT.IsAncestor r w (hld.lca u v) ↔ hT.IsAncestor r w u ∧ hT.IsAncestor r w v :=
  (hld.lcaWithSteps_spec (T.dist r u + T.dist r v) u v 0 rfl).1 w

/-- `lca u v` is computed in at most `2 * Nat.log 2 n + 1` HLD jumps (`O(log n)`). -/
theorem lcaSteps_le (u v : V) : hld.lcaSteps u v ≤ 2 * Nat.log 2 (Fintype.card V) + 1 := by
  have h1 := (hld.lcaWithSteps_spec (T.dist r u + T.dist r v) u v 0 rfl).2
  have h2 := hld.shallowTree_dist_le_log (hld.pathTop u)
  have h3 := hld.shallowTree_dist_le_log (hld.pathTop v)
  unfold lcaSteps
  omega

end HeavyLightDecomp

end Papers.arxiv_1810_01726
