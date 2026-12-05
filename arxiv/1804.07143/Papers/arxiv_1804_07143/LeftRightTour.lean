module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_1804_07143.LeftRightContraction
public import Papers.arxiv_1804_07143.LeftRightOrder
public import Papers.arxiv_1804_07143.LeftRightReduction
public import Papers.arxiv_1804_07143.LeftRightTheory

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List

/-!
# Section 5 (Euler Tour Construction): Bottom-Up Subtree Tour and Local Rotation

This module constructs the deterministic bottom-up subtree Euler tour `lrSubtreeTour`, the local
vertex dart lists `lrVertexDartList`, the vertex-cyclic rotation `lrRot`, and the full single-cycle
tour `lrFullTour` for any 2-connected Trémaux tree (`IsTwoConnTremaux`) equipped with a Left-Right
coloring, together with all structural invariants (`lrFullTour_spec`, `lrSubtreeTour_contiguous`,
`lrItemTour_contiguous`) used by `LeftRightEmbedding.lean` to verify planarity.
-/

public section

open Equiv Equiv.Perm SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. Deterministic `ℕ`-Key Sorting and Contiguous Sublist Utilities -/

section ListOrderUtils

variable {α β : Type*}

/-- Private injective `ℕ` sort key refining `key : α → ℕ` on a finite type. -/
private noncomputable def sortNatKey [Finite α] (key : α → ℕ) (a : α) : ℕ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  exact key a * (Fintype.card α + 1) + (Fintype.equivFin α a).1

private lemma sortNatKey_injective [Finite α] (key : α → ℕ) :
    Function.Injective (sortNatKey key) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e₀ : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  intro a b hab
  change key a * (Fintype.card α + 1) + (e₀ a).1 =
    key b * (Fintype.card α + 1) + (e₀ b).1 at hab
  have ha : (e₀ a).1 < Fintype.card α + 1 := Nat.lt_succ_of_lt (e₀ a).2
  have hb : (e₀ b).1 < Fintype.card α + 1 := Nat.lt_succ_of_lt (e₀ b).2
  have hkeq : key a = key b := by
    rcases lt_trichotomy (key a) (key b) with hlt | heq | hgt
    · have h1 : (key a + 1) * (Fintype.card α + 1) ≤ key b * (Fintype.card α + 1) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · exact heq
    · have h1 : (key b + 1) * (Fintype.card α + 1) ≤ key a * (Fintype.card α + 1) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have heeq : (e₀ a).1 = (e₀ b).1 := by rw [hkeq] at hab; omega
  exact e₀.injective (Fin.ext heeq)

private lemma sortNatKey_lt_of_lt [Finite α] (key : α → ℕ) {a b : α} (hlt : key a < key b) :
    sortNatKey key a < sortNatKey key b := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e₀ : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have ha : (e₀ a).1 < Fintype.card α + 1 := Nat.lt_succ_of_lt (e₀ a).2
  have h1 : (key a + 1) * (Fintype.card α + 1) ≤ key b * (Fintype.card α + 1) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at h1
  change key a * (Fintype.card α + 1) + (e₀ a).1 < key b * (Fintype.card α + 1) + (e₀ b).1
  omega

/-- Sort a `Finset α` on a finite type in ascending order of `key : α → ℕ`, breaking ties by a
fixed enumeration of `α`. -/
noncomputable def sortByNat [Finite α] (s : Finset α) (key : α → ℕ) : List α := by
  classical
  let r : α → α → Prop := fun a b ↦ sortNatKey key a ≤ sortNatKey key b
  have : IsTrans α r := ⟨fun _ _ _ ↦ le_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ sortNatKey_injective key (le_antisymm h1 h2)⟩
  have : Std.Total r := ⟨fun _ _ ↦ le_total _ _⟩
  exact s.sort r

theorem mem_sortByNat [Finite α] (s : Finset α) (key : α → ℕ) {x : α} :
    x ∈ sortByNat s key ↔ x ∈ s := by
  classical
  simp only [sortByNat, Finset.mem_sort]

theorem nodup_sortByNat [Finite α] (s : Finset α) (key : α → ℕ) :
    (sortByNat s key).Nodup := by
  classical
  simp only [sortByNat, Finset.sort_nodup]

theorem idxOf_lt_of_sortByNat_lt [Finite α] [DecidableEq α] (s : Finset α) (key : α → ℕ)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hlt : key a < key b) :
    (sortByNat s key).idxOf a < (sortByNat s key).idxOf b := by
  classical
  let r : α → α → Prop := fun x y ↦ sortNatKey key x ≤ sortNatKey key y
  have : IsTrans α r := ⟨fun _ _ _ ↦ le_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ sortNatKey_injective key (le_antisymm h1 h2)⟩
  have : Std.Total r := ⟨fun _ _ ↦ le_total _ _⟩
  have hka_lt_kb : sortNatKey key a < sortNatKey key b := sortNatKey_lt_of_lt key hlt
  set l := sortByNat s key
  have ha_l : a ∈ l := (mem_sortByNat s key).mpr ha
  have hb_l : b ∈ l := (mem_sortByNat s key).mpr hb
  have hne : a ≠ b := fun h ↦ by subst h; omega
  have hpw : l.Pairwise r := by
    dsimp only [l, sortByNat]
    exact Finset.pairwise_sort s r
  by_contra hge
  have hlt_idx : l.idxOf b < l.idxOf a := by
    have hne_idx : l.idxOf a ≠ l.idxOf b := fun h ↦ hne (by
      have h1 := List.getElem_idxOf (xs := l) (x := a) (List.idxOf_lt_length_of_mem ha_l)
      have h2 := List.getElem_idxOf (xs := l) (x := b) (List.idxOf_lt_length_of_mem hb_l)
      rw [← h1, ← h2]; simp [h])
    omega
  have hkb_le_ka : sortNatKey key b ≤ sortNatKey key a := by
    have h1 := List.pairwise_iff_getElem.mp hpw (l.idxOf b) (l.idxOf a)
      (List.idxOf_lt_length_of_mem hb_l) (List.idxOf_lt_length_of_mem ha_l) hlt_idx
    rwa [List.getElem_idxOf, List.getElem_idxOf] at h1
  omega

theorem idxOf_lt_of_append [DecidableEq α] {l₁ l₂ : List α} (hnd : (l₁ ++ l₂).Nodup)
    {a b : α} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (l₁ ++ l₂).idxOf a < (l₁ ++ l₂).idxOf b := by
  have hnb : b ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 b h b hb rfl
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hnb]
  have := List.idxOf_lt_length_of_mem ha
  omega

theorem idxOf_append_left [DecidableEq α] {l₁ l₂ : List α} {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₁) :
    (l₁ ++ l₂).idxOf a < (l₁ ++ l₂).idxOf b ↔ l₁.idxOf a < l₁.idxOf b := by
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb]

theorem idxOf_append_right [DecidableEq α] {l₁ l₂ : List α} (hnd : (l₁ ++ l₂).Nodup)
    {a b : α} (ha : a ∈ l₂) (hb : b ∈ l₂) :
    (l₁ ++ l₂).idxOf a < (l₁ ++ l₂).idxOf b ↔ l₂.idxOf a < l₂.idxOf b := by
  have hna : a ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 a h a ha rfl
  have hnb : b ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 b h b hb rfl
  rw [List.idxOf_append_of_notMem hna, List.idxOf_append_of_notMem hnb]
  omega

theorem idxOf_flatMap_lt_of_idxOf_lt [DecidableEq α] [DecidableEq β]
    {xs : List α} {f : α → List β} (hnd : (xs.flatMap f).Nodup)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : xs.idxOf x < xs.idxOf y)
    {a b : β} (ha : a ∈ f x) (hb : b ∈ f y) :
    (xs.flatMap f).idxOf a < (xs.flatMap f).idxOf b := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.flatMap_cons] at hnd ⊢
    by_cases hxz : x = z
    · subst hxz
      have hyz : y ≠ x := by
        intro h; subst h; omega
      have hy_zs : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
      exact idxOf_lt_of_append hnd ha (List.mem_flatMap.mpr ⟨y, hy_zs, hb⟩)
    · have hyz : y ≠ z := by
        intro h; subst h
        rw [List.idxOf_cons_self] at hxy; omega
      have hx_zs : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
      have hy_zs : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
      rw [List.idxOf_cons_ne _ (Ne.symm hxz), List.idxOf_cons_ne _ (Ne.symm hyz)] at hxy
      have hnd_zs : (zs.flatMap f).Nodup := (List.nodup_append.mp hnd).2.1
      rw [idxOf_append_right hnd (List.mem_flatMap.mpr ⟨x, hx_zs, ha⟩)
        (List.mem_flatMap.mpr ⟨y, hy_zs, hb⟩)]
      exact ih hnd_zs hx_zs hy_zs (by omega)

/-- `sub` occurs as a contiguous block `pre ++ sub ++ suf` inside `full`. -/
def ContiguousSublist (sub full : List α) : Prop :=
  ∃ pre suf : List α, full = pre ++ sub ++ suf

theorem ContiguousSublist.refl (l : List α) : ContiguousSublist l l :=
  ⟨[], [], by simp⟩

theorem ContiguousSublist.trans {l₁ l₂ l₃ : List α}
    (h1 : ContiguousSublist l₁ l₂) (h2 : ContiguousSublist l₂ l₃) :
    ContiguousSublist l₁ l₃ := by
  rcases h1 with ⟨p1, s1, rfl⟩
  rcases h2 with ⟨p2, s2, rfl⟩
  exact ⟨p2 ++ p1, s1 ++ s2, by simp [List.append_assoc]⟩

theorem ContiguousSublist.append_left (l₁ l₂ : List α) :
    ContiguousSublist l₁ (l₁ ++ l₂) :=
  ⟨[], l₂, by simp⟩

theorem ContiguousSublist.append_right (l₁ l₂ : List α) :
    ContiguousSublist l₂ (l₁ ++ l₂) :=
  ⟨l₁, [], by simp⟩

theorem ContiguousSublist.cons (x : α) (l : List α) :
    ContiguousSublist l (x :: l) :=
  ⟨[x], [], by simp⟩

theorem ContiguousSublist.of_mem_flatMap {xs : List α} {f : α → List β} {x : α}
    (hx : x ∈ xs) : ContiguousSublist (f x) (xs.flatMap f) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hx with rfl | hzs
    · exact ContiguousSublist.append_left _ _
    · exact (ih hzs).trans (ContiguousSublist.append_right _ _)

theorem ContiguousSublist.idxOf_lt_iff [DecidableEq α] {sub full : List α}
    (hnd : full.Nodup) (hsub : ContiguousSublist sub full) {a b : α}
    (ha : a ∈ sub) (hb : b ∈ sub) :
    full.idxOf a < full.idxOf b ↔ sub.idxOf a < sub.idxOf b := by
  rcases hsub with ⟨pre, suf, rfl⟩
  have hnd1 : (pre ++ sub).Nodup := (List.nodup_append.mp hnd).1
  rw [idxOf_append_left (List.mem_append_right pre ha) (List.mem_append_right pre hb),
    idxOf_append_right hnd1 ha hb]

theorem ContiguousSublist.mem_of_idxOf_between [DecidableEq α] {sub full : List α}
    (hnd : full.Nodup) (hsub : ContiguousSublist sub full) {a b c : α}
    (ha : a ∈ sub) (hc : c ∈ sub) (hb_full : b ∈ full)
    (h1 : full.idxOf a ≤ full.idxOf b) (h2 : full.idxOf b ≤ full.idxOf c) :
    b ∈ sub := by
  rcases hsub with ⟨pre, suf, rfl⟩
  have hnd_ps : (pre ++ sub).Nodup := (List.nodup_append.mp hnd).1
  have ha_ps : a ∈ pre ++ sub := List.mem_append_right pre ha
  have hc_ps : c ∈ pre ++ sub := List.mem_append_right pre hc
  rcases List.mem_append.mp hb_full with hb_ps | hb_suf
  · rcases List.mem_append.mp hb_ps with hb_pre | hb_sub
    · have hlt := idxOf_lt_of_append hnd_ps hb_pre ha
      rw [List.idxOf_append_of_mem ha_ps, List.idxOf_append_of_mem hb_ps] at h1
      omega
    · exact hb_sub
  · have hlt := idxOf_lt_of_append hnd hc_ps hb_suf
    omega

/-- Generic Euler-tour step invariant under `L.flatMap sub`: if each `sub x` is nonempty with last
element `x`, internal steps satisfy `τ`, and seams between consecutive `x, y` in `L` satisfy
`τ x = (sub y).head`, then every consecutive pair in `L.flatMap sub` satisfies `τ` and the last
element is `L.getLast`. -/
private lemma flatMap_tau_steps {τ : α → α} {sub : α → List α} :
    ∀ (L : List α) (hL : L ≠ []) (hne : ∀ x ∈ L, sub x ≠ []),
      (∀ (x : α) (hx : x ∈ L), (sub x).getLast (hne x hx) = x) →
      (∀ x ∈ L, ∀ i (hi : i + 1 < (sub x).length), τ (sub x)[i] = (sub x)[i + 1]) →
      (∀ i (hi : i + 1 < L.length),
        τ L[i] = (sub L[i + 1]).head (hne L[i + 1] (List.getElem_mem _))) →
      ∃ hM : L.flatMap sub ≠ [],
        (L.flatMap sub).head hM = (sub (L.head hL)).head (hne _ (List.head_mem hL)) ∧
        (L.flatMap sub).getLast hM = L.getLast hL ∧
        (∀ i (hi : i + 1 < (L.flatMap sub).length),
          τ (L.flatMap sub)[i] = (L.flatMap sub)[i + 1]) := by
  intro L
  induction L with
  | nil => intro hL; exact (hL rfl).elim
  | cons x xs ih =>
    intro _ hne hlast hinner hseam
    have hx_ne : sub x ≠ [] := hne x List.mem_cons_self
    cases xs with
    | nil =>
      refine ⟨by simpa using hx_ne, ?_, ?_, ?_⟩
      · simp
      · simpa using hlast x List.mem_cons_self
      · intro i hi
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hi ⊢
        exact hinner x List.mem_cons_self i hi
    | cons y ys =>
      have hys_ne : y :: ys ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hM_tl, hhd_tl, hlast_tl, hstep_tl⟩ := ih hys_ne
        (fun z hz ↦ hne z (List.mem_cons_of_mem x hz))
        (fun z hz ↦ hlast z (List.mem_cons_of_mem x hz))
        (fun z hz ↦ hinner z (List.mem_cons_of_mem x hz))
        (fun i hi ↦ by
          have := hseam (i + 1) (by simpa using hi)
          simpa using this)
      have hM : (x :: y :: ys).flatMap sub ≠ [] := by
        simp only [List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil hx_ne _
      refine ⟨hM, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.head_append_of_ne_nil hx_ne, List.head_cons]
      · have hgl : (sub x ++ (y :: ys).flatMap sub).getLast
            (List.append_ne_nil_of_right_ne_nil _ hM_tl) =
            ((y :: ys).flatMap sub).getLast hM_tl := List.getLast_append_of_ne_nil _ hM_tl
        simpa only [List.flatMap_cons, List.getLast_cons hys_ne] using hgl.trans hlast_tl
      · intro i hi
        have hlen_M : ((x :: y :: ys).flatMap sub).length =
            (sub x).length + ((y :: ys).flatMap sub).length := by
          rw [List.flatMap_cons, List.length_append]
        have hpos_tl : 0 < ((y :: ys).flatMap sub).length := List.length_pos_of_ne_nil hM_tl
        have hi' : i + 1 < (sub x ++ (y :: ys).flatMap sub).length := by
          rw [List.length_append]; omega
        change τ ((sub x ++ (y :: ys).flatMap sub)[i]'(by omega)) =
          (sub x ++ (y :: ys).flatMap sub)[i + 1]'hi'
        by_cases h1 : i + 1 < (sub x).length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact hinner x List.mem_cons_self i h1
        · by_cases h2 : i < (sub x).length
          · have heq : i = (sub x).length - 1 := by omega
            have hidx0 : i + 1 - (sub x).length = 0 := by omega
            rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
            simp only [hidx0]
            have hgetLast : (sub x)[i] = (sub x).getLast hx_ne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [hgetLast, hlast x List.mem_cons_self]
            have hhead0 : ((y :: ys).flatMap sub)[0]'hpos_tl =
                ((y :: ys).flatMap sub).head hM_tl := (List.head_eq_getElem_zero hM_tl).symm
            rw [hhead0, hhd_tl]
            simpa using hseam 0 (by simp)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hsub_eq : i + 1 - (sub x).length = (i - (sub x).length) + 1 := by omega
            simp only [hsub_eq]
            exact hstep_tl (i - (sub x).length) (by omega)

end ListOrderUtils

/-! ### 2. Bottom-Up Euler Tour and Local Rotation System on 2-Connected Trémaux Trees -/

section TwoConnEmbedding

variable {V : Type*}

/-- Tree dart from non-root `v ≠ r` to its tree parent `treeParent r v`. -/
noncomputable def lrParentDart {H T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (hTH : T ≤ H) {v : V} (hv : v ≠ r) : H.Dart :=
  ⟨(v, hT.treeParent r v), hTH (hT.adj_treeParent hv).symm⟩

/-- Tree dart from `v` down to a child `c` of `v`. -/
def lrChildDart {H T : SimpleGraph V} {r : V} {hT : T.IsTree}
    (hTH : T ≤ H) {v c : V} (hc : hT.IsChild r v c) : H.Dart :=
  ⟨(v, c), hTH hc.adj⟩

private lemma lrChildDart_symm {H T : SimpleGraph V} {r : V} {hT : T.IsTree}
    (hTH : T ≤ H) {v c : V} (hc : hT.IsChild r v c) :
    (lrChildDart hTH hc).symm = lrParentDart hT hTH hc.ne_root := by
  apply Dart.ext
  exact Prod.ext rfl (hT.isAncestor_treeParent_of_isChild hc).symm

private lemma lrParentDart_symm {H T : SimpleGraph V} {r : V} {hT : T.IsTree}
    (hTH : T ≤ H) {v c : V} (hc : hT.IsChild r v c) :
    (lrParentDart hT hTH hc.ne_root).symm = lrChildDart hTH hc := by
  rw [← lrChildDart_symm hTH hc, Dart.symm_symm]

/-- Top dart of an edge `e` of `H` (based at `tgt e`, pointing to `src e`). -/
noncomputable def lrTopDart {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) : H.Dart :=
  ⟨(tremauxTgt hTr e, tremauxSrc hTr e), (tremauxSrc_adj_tgt hTr e).symm⟩

/-- Bottom dart of an edge `e` of `H` (based at `src e`, pointing to `tgt e`). -/
noncomputable def lrBotDart {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) : H.Dart :=
  ⟨(tremauxSrc hTr e, tremauxTgt hTr e), tremauxSrc_adj_tgt hTr e⟩

theorem lrTopDart_symm {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrTopDart hTr e).symm = lrBotDart hTr e := by
  unfold lrTopDart lrBotDart; rfl

theorem lrBotDart_symm {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrBotDart hTr e).symm = lrTopDart hTr e := by
  unfold lrTopDart lrBotDart; rfl

theorem lrTopDart_edge {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrTopDart hTr e).edge = e.1 := by
  change s(tremauxTgt hTr e, tremauxSrc hTr e) = e.1
  rw [Sym2.eq_swap, tremauxSrc_tgt_eq]

theorem lrBotDart_edge {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrBotDart hTr e).edge = e.1 :=
  tremauxSrc_tgt_eq hTr e

theorem lrTopDart_injective {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) : Function.Injective (lrTopDart hTr) := by
  intro e₁ e₂ h
  apply Subtype.ext
  rw [← lrTopDart_edge hTr e₁, ← lrTopDart_edge hTr e₂, h]

private lemma lrBotDart_injective {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) : Function.Injective (lrBotDart hTr) := by
  intro e₁ e₂ h
  apply Subtype.ext
  rw [← lrBotDart_edge hTr e₁, ← lrBotDart_edge hTr e₂, h]

/-- Canonical `Finset` of all items around a non-root vertex `v ≠ r` (avoids `Fintype` diamonds). -/
private noncomputable def lrItemsFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (v : V) : Finset (LRItem hTr v) :=
  @Finset.univ (LRItem hTr v) (Fintype.ofFinite (LRItem hTr v))

private lemma mem_lrItemsFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (v : V) (X : LRItem hTr v) :
    X ∈ lrItemsFinset hTr v :=
  @Finset.mem_univ (LRItem hTr v) (Fintype.ofFinite (LRItem hTr v)) X

/-- Sorted list of items (`LRTopEdge ⊕ LRChildOf`) around a non-root vertex `v ≠ r`. -/
noncomputable def lrItemsList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) : List (LRItem hTr v) :=
  sortByNat (lrItemsFinset hTr v) (lrItemRank h2c col hv)

/-- Cotree bottom darts based at `v` going into child sector `c` with color `b`. -/
noncomputable def lrBotFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (col : H.edgeSet → Bool) (v c : V) (b : Bool) : Finset H.Dart := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  exact Finset.univ.filter fun d : H.Dart ↦
    d.edge ∉ T.edgeSet ∧ d.fst = v ∧ hTr.isTree.IsAncestor r c d.snd ∧
      col ⟨d.edge, d.edge_mem⟩ = b

/-- All cotree bottom darts based at the root `r`. -/
noncomputable def lrRootBotFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (_hTr : IsTremauxTree H r T) : Finset H.Dart := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  exact Finset.univ.filter fun d : H.Dart ↦ d.edge ∉ T.edgeSet ∧ d.fst = r

theorem mem_lrBotFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (col : H.edgeSet → Bool) (v c : V) (b : Bool) (d : H.Dart) :
    d ∈ lrBotFinset hTr col v c b ↔
      d.edge ∉ T.edgeSet ∧ d.fst = v ∧ hTr.isTree.IsAncestor r c d.snd ∧
        col ⟨d.edge, d.edge_mem⟩ = b := by
  classical
  simp only [lrBotFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_lrRootBotFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (d : H.Dart) :
    d ∈ lrRootBotFinset hTr ↔ d.edge ∉ T.edgeSet ∧ d.fst = r := by
  classical
  simp only [lrRootBotFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Bottom-up subtree Euler tour `lrSubtreeTour` rooted at any non-root vertex `v ≠ r`. -/
noncomputable def lrSubtreeTour [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (v : V) (hv : v ≠ r) : List H.Dart := by
  classical
  let hT := hTr.isTree
  let hTH := hTr.le
  exact lrParentDart hT hTH hv ::
    (lrItemsList h2c col hv).flatMap fun X ↦
      match X with
      | Sum.inl e => [lrTopDart hTr e.1]
      | Sum.inr c =>
        have _hdec : Fintype.card V - T.dist r c.1 < Fintype.card V - T.dist r v := by
          have h1 := (hT.isChild_iff_adj_and_dist_eq.mp c.2).2
          have h2 := treeDist_lt_card hT r c.1
          omega
        let tc := lrSubtreeTour h2c col c.1 c.2.ne_root
        let key : H.Dart → ℕ := fun d ↦ tc.length - tc.idxOf d.symm
        let L := sortByNat (lrBotFinset hTr col v c.1 false) key
        let R := sortByNat (lrBotFinset hTr col v c.1 true) key
        L ++ tc ++ [lrChildDart hTH c.2] ++ R
termination_by Fintype.card V - T.dist r v

/-- Left cotree bottom darts at `v ≠ r` for child `c`, sorted by decreasing top position in
`lrSubtreeTour c`. -/
noncomputable def lrLeftBotList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) : List H.Dart := by
  classical
  let tc := lrSubtreeTour h2c col c.1 c.2.ne_root
  exact sortByNat (lrBotFinset hTr col v c.1 false) (fun d ↦ tc.length - tc.idxOf d.symm)

/-- Right cotree bottom darts at `v ≠ r` for child `c`, sorted by decreasing top position in
`lrSubtreeTour c`. -/
noncomputable def lrRightBotList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) : List H.Dart := by
  classical
  let tc := lrSubtreeTour h2c col c.1 c.2.ne_root
  exact sortByNat (lrBotFinset hTr col v c.1 true) (fun d ↦ tc.length - tc.idxOf d.symm)

/-- The contiguous block of `lrSubtreeTour v` belonging to item `X : LRItem hTr v`. -/
noncomputable def lrItemTour [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (X : LRItem hTr v) : List H.Dart :=
  match X with
  | Sum.inl e => [lrTopDart hTr e.1]
  | Sum.inr c =>
    lrLeftBotList h2c col c ++ lrSubtreeTour h2c col c.1 c.2.ne_root ++
      [lrChildDart hTr.le c.2] ++ lrRightBotList h2c col c

theorem lrSubtreeTour_eq [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) :
    lrSubtreeTour h2c col v hv =
      lrParentDart hTr.isTree hTr.le hv ::
        (lrItemsList h2c col hv).flatMap (lrItemTour h2c col) := by
  rw [lrSubtreeTour]
  rfl

/-- Cyclic dart list at a non-root vertex `v ≠ r`. -/
private noncomputable def lrNonRootDartList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) : List H.Dart :=
  lrParentDart hTr.isTree hTr.le hv ::
    (lrItemsList h2c col hv).flatMap fun X ↦
      match X with
      | Sum.inl e => [lrTopDart hTr e.1]
      | Sum.inr c =>
        lrLeftBotList h2c col c ++ [lrChildDart hTr.le c.2] ++ lrRightBotList h2c col c

/-- The unique child of the root `r` guaranteed by `IsTwoConnTremaux`. -/
noncomputable def lrRootChild {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) : V :=
  (((isTwoConnTremaux_iff hTr).mp h2c).1).choose

theorem lrRootChild_spec {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) :
    hTr.isTree.IsChild r r (lrRootChild h2c) ∧
      ∀ y, hTr.isTree.IsChild r r y → y = lrRootChild h2c :=
  (((isTwoConnTremaux_iff hTr).mp h2c).1).choose_spec

/-- Cotree bottom darts at root `r`, sorted by decreasing top position in the unique child's
subtree tour. -/
noncomputable def lrRootBotList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) : List H.Dart := by
  classical
  let c₀ := lrRootChild h2c
  let hc₀ := (lrRootChild_spec h2c).1
  let tc₀ := lrSubtreeTour h2c col c₀ hc₀.ne_root
  exact sortByNat (lrRootBotFinset hTr) (fun d ↦ tc₀.length - tc₀.idxOf d.symm)

/-- Cyclic dart list at any vertex `v : V`. -/
private noncomputable def lrVertexDartList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (v : V) : List H.Dart := by
  classical
  exact if hv : v ≠ r then lrNonRootDartList h2c col hv
    else lrChildDart hTr.le (lrRootChild_spec h2c).1 :: lrRootBotList h2c col

private lemma lrVertexDartList_of_ne [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) :
    lrVertexDartList h2c col v = lrNonRootDartList h2c col hv := by
  unfold lrVertexDartList
  split_ifs
  rfl

private lemma lrVertexDartList_root [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    lrVertexDartList h2c col r =
      lrChildDart hTr.le (lrRootChild_spec h2c).1 :: lrRootBotList h2c col := by
  unfold lrVertexDartList
  split_ifs with h
  · exact (h rfl).elim
  · rfl

private lemma mem_lrVertexDartList_iff [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (v : V) (d : H.Dart) :
    d ∈ lrVertexDartList h2c col v ↔ d.fst = v := by
  classical
  have hT := hTr.isTree
  by_cases hv : v ≠ r
  · rw [lrVertexDartList_of_ne h2c col hv]
    simp only [lrNonRootDartList, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨X, _, hX⟩)
      · rfl
      · cases X with
        | inl e =>
          simp only [List.mem_singleton] at hX; rw [hX]; exact e.2.2
        | inr c =>
          simp only [List.mem_append, List.mem_singleton] at hX
          rcases hX with (hL | rfl) | hR
          · exact ((mem_lrBotFinset hTr col v c.1 false d).mp ((mem_sortByNat _ _).mp hL)).2.1
          · rfl
          · exact ((mem_lrBotFinset hTr col v c.1 true d).mp ((mem_sortByNat _ _).mp hR)).2.1
    · intro hfst
      by_cases hTadj : T.Adj d.fst d.snd
      · rcases hTr.ancestor_or_ancestor d.adj with h1 | h2
        · have hc : hT.IsChild r v d.snd := ⟨hfst ▸ hTadj, hfst ▸ h1⟩
          refine Or.inr ⟨Sum.inr ⟨d.snd, hc⟩,
            (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr v _), ?_⟩
          simp only [List.mem_append, List.mem_singleton]
          exact Or.inl (Or.inr (Dart.ext _ _ (Prod.ext hfst rfl)))
        · have hc : hT.IsChild r d.snd v := ⟨hfst ▸ hTadj.symm, hfst ▸ h2⟩
          have hpar : hT.treeParent r v = d.snd := hT.isAncestor_treeParent_of_isChild hc
          exact Or.inl (Dart.ext _ _ (Prod.ext hfst hpar.symm))
      · have hcot : d.edge ∉ T.edgeSet := hTadj
        rcases hTr.ancestor_or_ancestor d.adj with h1 | h2
        · have hanc : hT.IsAncestor r v d.snd := hfst ▸ h1
          have hne : d.snd ≠ v := fun h ↦ d.adj.ne (hfst.trans h.symm)
          obtain ⟨c, ⟨hc, hc_snd⟩, -⟩ :=
            hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hanc, hne⟩
          refine Or.inr ⟨Sum.inr ⟨c, hc⟩, (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr v _), ?_⟩
          simp only [List.mem_append, List.mem_singleton]
          cases hcb : col ⟨d.edge, d.edge_mem⟩
          · exact Or.inl (Or.inl ((mem_sortByNat _ _).mpr
              ((mem_lrBotFinset hTr col v c false d).mpr ⟨hcot, hfst, hc_snd, hcb⟩)))
          · exact Or.inr ((mem_sortByNat _ _).mpr
              ((mem_lrBotFinset hTr col v c true d).mpr ⟨hcot, hfst, hc_snd, hcb⟩))
        · let e : H.edgeSet := ⟨d.edge, d.edge_mem⟩
          have hsym : e.1 = s(d.snd, d.fst) := Sym2.eq_swap
          obtain ⟨hsrc, htgt⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr hsym h2
          refine Or.inr ⟨Sum.inl ⟨e, hcot, htgt.trans hfst⟩,
            (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr v _), ?_⟩
          simp only [List.mem_singleton]
          exact Dart.ext _ _ (Prod.ext htgt.symm hsrc.symm)
  · push Not at hv; subst hv
    rw [lrVertexDartList_root h2c col]
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | hR)
      · rfl
      · exact ((mem_lrRootBotFinset hTr d).mp ((mem_sortByNat _ _).mp hR)).2
    · intro hfst
      by_cases hTadj : T.Adj d.fst d.snd
      · have hc : hT.IsChild v v d.snd := ⟨hfst ▸ hTadj, hT.isAncestor_root v d.snd⟩
        have heq : d.snd = lrRootChild h2c := (lrRootChild_spec h2c).2 d.snd hc
        exact Or.inl (Dart.ext _ _ (Prod.ext hfst heq))
      · exact Or.inr ((mem_sortByNat _ _).mpr ((mem_lrRootBotFinset hTr d).mpr ⟨hTadj, hfst⟩))

/-- Full single-cycle Euler tour of the contracted Trémaux tree on all darts of `H`. -/
noncomputable def lrFullTour [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) : List H.Dart :=
  lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root ++
    [lrChildDart hTr.le (lrRootChild_spec h2c).1] ++ lrRootBotList h2c col

/-- Local vertex rotation permutation `ρ d = (lrVertexDartList d.fst).formPerm d`. -/
noncomputable def lrRot [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) : Perm H.Dart := by
  classical
  exact
    { toFun := fun d ↦ (lrVertexDartList h2c col d.fst).formPerm d
      invFun := fun d ↦ (lrVertexDartList h2c col d.fst).formPerm⁻¹ d
      left_inv := fun d ↦ by
        dsimp only
        have hm : d ∈ lrVertexDartList h2c col d.fst :=
          (mem_lrVertexDartList_iff h2c col d.fst d).mpr rfl
        have hmem_eq : ((lrVertexDartList h2c col d.fst).formPerm d).fst = d.fst :=
          (mem_lrVertexDartList_iff h2c col d.fst _).mp (List.formPerm_apply_mem_of_mem hm)
        rw [hmem_eq, Perm.inv_def, Equiv.symm_apply_apply]
      right_inv := fun d ↦ by
        dsimp only
        have hm : d ∈ lrVertexDartList h2c col d.fst :=
          (mem_lrVertexDartList_iff h2c col d.fst d).mpr rfl
        have hm' : (lrVertexDartList h2c col d.fst).formPerm⁻¹ d ∈
            lrVertexDartList h2c col d.fst := by
          rw [← List.formPerm_mem_iff_mem, Perm.inv_def, Equiv.apply_symm_apply]; exact hm
        have hmem_eq : ((lrVertexDartList h2c col d.fst).formPerm⁻¹ d).fst = d.fst :=
          (mem_lrVertexDartList_iff h2c col d.fst _).mp hm'
        rw [hmem_eq, Perm.inv_def, Equiv.apply_symm_apply] }

private lemma lrRot_apply [Fintype V] {H T : SimpleGraph V} [DecidableEq H.Dart] {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (d : H.Dart) :
    lrRot h2c col d = (lrVertexDartList h2c col d.fst).formPerm d := by
  unfold lrRot
  simp only [Equiv.coe_fn_mk]
  congr!

private lemma nodup_lrVertexDartList [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (v : V) : (lrVertexDartList h2c col v).Nodup := by
  classical
  have hT := hTr.isTree
  by_cases hv : v ≠ r
  · rw [lrVertexDartList_of_ne h2c col hv]
    simp only [lrNonRootDartList, List.nodup_cons]
    have hpar_T : T.Adj (lrParentDart hT hTr.le hv).fst (lrParentDart hT hTr.le hv).snd :=
      (hT.adj_treeParent hv).symm
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨X, _, hX⟩ := List.mem_flatMap.mp hmem
      cases X with
      | inl e =>
        simp only [List.mem_singleton] at hX
        exact e.2.1 (by rw [← lrTopDart_edge hTr e.1, ← hX]; exact hpar_T)
      | inr c =>
        simp only [List.mem_append, List.mem_singleton] at hX
        rcases hX with (hL | hEq) | hR
        · exact ((mem_lrBotFinset hTr col v c.1 false _).mp ((mem_sortByNat _ _).mp hL)).1 hpar_T
        · have hsnd : hT.treeParent r v = c.1 := congrArg (fun d : H.Dart ↦ d.snd) hEq
          have h1 : hT.IsAncestor r (hT.treeParent r v) v := hT.treeParent_isAncestor hv
          rw [hsnd] at h1
          exact c.2.ne (hT.isAncestor_antisymm c.2.isAncestor h1)
        · exact ((mem_lrBotFinset hTr col v c.1 true _).mp ((mem_sortByNat _ _).mp hR)).1 hpar_T
    · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro X _
        cases X with
        | inl e => exact List.nodup_singleton _
        | inr c =>
          have hndL : (lrLeftBotList h2c col c).Nodup := nodup_sortByNat _ _
          have hndR : (lrRightBotList h2c col c).Nodup := nodup_sortByNat _ _
          have hndLc : (lrLeftBotList h2c col c ++ [lrChildDart hTr.le c.2]).Nodup := by
            refine List.nodup_append.mpr ⟨hndL, List.nodup_singleton _, ?_⟩
            intro d hd d' hd' hEq
            simp only [List.mem_singleton] at hd'
            subst hd'; subst hEq
            exact ((mem_lrBotFinset hTr col v c.1 false _).mp ((mem_sortByNat _ _).mp hd)).1 c.2.adj
          refine List.nodup_append.mpr ⟨hndLc, hndR, ?_⟩
          intro d hd1 d' hd2 hEq; subst hEq
          have hR := (mem_lrBotFinset hTr col v c.1 true d).mp ((mem_sortByNat _ _).mp hd2)
          simp only [List.mem_append, List.mem_singleton] at hd1
          rcases hd1 with hL | rfl
          · have hL' := (mem_lrBotFinset hTr col v c.1 false d).mp ((mem_sortByNat _ _).mp hL)
            rw [hL'.2.2.2] at hR; exact Bool.noConfusion hR.2.2.2
          · exact hR.1 c.2.adj
      · refine (nodup_sortByNat _ _).imp_of_mem ?_
        intro X Y _ _ hXY d hdX hdY
        cases X with
        | inl ex =>
          simp only [List.mem_singleton] at hdX; subst hdX
          cases Y with
          | inl ey =>
            simp only [List.mem_singleton] at hdY
            exact hXY (congrArg Sum.inl (Subtype.ext (lrTopDart_injective hTr hdY)))
          | inr cy =>
            simp only [List.mem_append, List.mem_singleton] at hdY
            rcases hdY with (hL | hEq) | hR
            · have hanc := ((mem_lrBotFinset hTr col v cy.1 false _).mp
                ((mem_sortByNat _ _).mp hL)).2.2.1
              have hlt := tremauxSrc_lt_tgt hTr ex.1
              rw [ex.2.2] at hlt
              have := hT.isAncestor_trans cy.2.isAncestor hanc
              exact hlt.ne (hT.isAncestor_antisymm hlt.isAncestor this)
            · exact ex.2.1 (by rw [← lrTopDart_edge hTr ex.1, hEq]; exact cy.2.adj)
            · have hanc := ((mem_lrBotFinset hTr col v cy.1 true _).mp
                ((mem_sortByNat _ _).mp hR)).2.2.1
              have hlt := tremauxSrc_lt_tgt hTr ex.1
              rw [ex.2.2] at hlt
              have := hT.isAncestor_trans cy.2.isAncestor hanc
              exact hlt.ne (hT.isAncestor_antisymm hlt.isAncestor this)
        | inr cx =>
          cases Y with
          | inl ey =>
            simp only [List.mem_singleton] at hdY; subst hdY
            simp only [List.mem_append, List.mem_singleton] at hdX
            rcases hdX with (hL | hEq) | hR
            · have hanc := ((mem_lrBotFinset hTr col v cx.1 false _).mp
                ((mem_sortByNat _ _).mp hL)).2.2.1
              have hlt := tremauxSrc_lt_tgt hTr ey.1
              rw [ey.2.2] at hlt
              exact hlt.ne (hT.isAncestor_antisymm hlt.isAncestor
                (hT.isAncestor_trans cx.2.isAncestor hanc))
            · exact ey.2.1 (by rw [← lrTopDart_edge hTr ey.1, hEq]; exact cx.2.adj)
            · have hanc := ((mem_lrBotFinset hTr col v cx.1 true _).mp
                ((mem_sortByNat _ _).mp hR)).2.2.1
              have hlt := tremauxSrc_lt_tgt hTr ey.1
              rw [ey.2.2] at hlt
              exact hlt.ne (hT.isAncestor_antisymm hlt.isAncestor
                (hT.isAncestor_trans cx.2.isAncestor hanc))
          | inr cy =>
            have hcx_anc : hT.IsAncestor r cx.1 d.snd := by
              simp only [List.mem_append, List.mem_singleton] at hdX
              rcases hdX with (hL | rfl) | hR
              · exact ((mem_lrBotFinset hTr col v cx.1 false d).mp
                  ((mem_sortByNat _ _).mp hL)).2.2.1
              · exact hT.isAncestor_refl r cx.1
              · exact ((mem_lrBotFinset hTr col v cx.1 true d).mp
                  ((mem_sortByNat _ _).mp hR)).2.2.1
            have hcy_anc : hT.IsAncestor r cy.1 d.snd := by
              simp only [List.mem_append, List.mem_singleton] at hdY
              rcases hdY with (hL | rfl) | hR
              · exact ((mem_lrBotFinset hTr col v cy.1 false d).mp
                  ((mem_sortByNat _ _).mp hL)).2.2.1
              · exact hT.isAncestor_refl r cy.1
              · exact ((mem_lrBotFinset hTr col v cy.1 true d).mp
                  ((mem_sortByNat _ _).mp hR)).2.2.1
            have hcne : cx.1 ≠ cy.1 := fun h ↦ hXY (congrArg Sum.inr (Subtype.ext h))
            exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne cx.2 cy.2 hcne)
              hcx_anc hcy_anc
  · push Not at hv; subst hv
    rw [lrVertexDartList_root h2c col]
    simp only [List.nodup_cons]
    refine ⟨?_, nodup_sortByNat _ _⟩
    intro hmem
    exact ((mem_lrRootBotFinset hTr _).mp ((mem_sortByNat _ _).mp hmem)).1
      (lrRootChild_spec h2c).1.adj

theorem lrRot_fst [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (d : H.Dart) : (lrRot h2c col d).fst = d.fst := by
  classical
  rw [lrRot_apply]
  have hm : d ∈ lrVertexDartList h2c col d.fst := (mem_lrVertexDartList_iff h2c col d.fst d).mpr rfl
  exact (mem_lrVertexDartList_iff h2c col d.fst _).mp (List.formPerm_apply_mem_of_mem hm)

theorem lrRot_sameCycle [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {d₁ d₂ : H.Dart} (hfst : d₁.fst = d₂.fst) :
    (lrRot h2c col).SameCycle d₁ d₂ := by
  classical
  set v := d₁.fst
  set L := lrVertexDartList h2c col v
  have hnd : L.Nodup := nodup_lrVertexDartList h2c col v
  have h1 : d₁ ∈ L := (mem_lrVertexDartList_iff h2c col v d₁).mpr rfl
  have h2 : d₂ ∈ L := (mem_lrVertexDartList_iff h2c col v d₂).mpr hfst.symm
  have hpow : ∀ (n : ℕ) (x : H.Dart), x.fst = v →
      ((lrRot h2c col) ^ n) x = (L.formPerm ^ n) x := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [pow_succ', Perm.mul_apply, ih x hx]
      have hx' : ((L.formPerm ^ k) x).fst = v := by
        have hm : x ∈ L := (mem_lrVertexDartList_iff h2c col v x).mpr hx
        have hm' : (L.formPerm ^ k) x ∈ L := by
          clear ih
          induction k with
          | zero => simpa using hm
          | succ m ihm =>
            rw [pow_succ', Perm.mul_apply]
            exact List.formPerm_apply_mem_of_mem ihm
        exact (mem_lrVertexDartList_iff h2c col v _).mp hm'
      rw [pow_succ', Perm.mul_apply, lrRot_apply, hx']
  set i := L.idxOf d₁
  set j := L.idxOf d₂
  have hi : i < L.length := List.idxOf_lt_length_of_mem h1
  have hj : j < L.length := List.idxOf_lt_length_of_mem h2
  set k := (j + L.length - i) % L.length
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, hpow k d₁ rfl]
  have hget1 : L[i]'hi = d₁ := List.getElem_idxOf hi
  have hget2 : L[j]'hj = d₂ := List.getElem_idxOf hj
  rw [← hget1, List.formPerm_pow_apply_getElem L hnd k i hi]
  have hmod : (i + k) % L.length = j := by
    have h1' : (i + k) % L.length = (i + (j + L.length - i)) % L.length := by
      simp only [k, Nat.add_mod_mod]
    rw [h1']
    have h2' : i + (j + L.length - i) = j + L.length := by omega
    rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp only [hmod, hget2]

/-- Combined structural and Euler-tour step invariant for `lrSubtreeTour` at every non-root `v ≠ r`,
proved by strong induction on `Fintype.card V - T.dist r v`. -/
private lemma lrSubtreeTour_spec [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    ∀ k : ℕ, ∀ (v : V) (hv : v ≠ r), Fintype.card V - T.dist r v = k →
      (∀ d : H.Dart, d ∈ lrSubtreeTour h2c col v hv ↔ hTr.isTree.IsAncestor r v d.fst) ∧
      (lrSubtreeTour h2c col v hv).Nodup ∧
      (∃ hne : lrSubtreeTour h2c col v hv ≠ [],
        (lrSubtreeTour h2c col v hv).head hne = lrParentDart hTr.isTree hTr.le hv ∧
        (treeEdgeSwap H T hTr.le * lrRot h2c col) ((lrSubtreeTour h2c col v hv).getLast hne) =
          (lrParentDart hTr.isTree hTr.le hv).symm ∧
        ∀ i (hi : i + 1 < (lrSubtreeTour h2c col v hv).length),
          (treeEdgeSwap H T hTr.le * lrRot h2c col) (lrSubtreeTour h2c col v hv)[i] =
            (lrSubtreeTour h2c col v hv)[i + 1]) := by
  classical
  have hT := hTr.isTree
  have hTH := hTr.le
  set τ : Perm H.Dart := treeEdgeSwap H T hTH * lrRot h2c col
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv hk
    have ihc : ∀ c : LRChildOf hT r v,
        (∀ d : H.Dart, d ∈ lrSubtreeTour h2c col c.1 c.2.ne_root ↔ hT.IsAncestor r c.1 d.fst) ∧
        (lrSubtreeTour h2c col c.1 c.2.ne_root).Nodup ∧
        (∃ hne : lrSubtreeTour h2c col c.1 c.2.ne_root ≠ [],
          (lrSubtreeTour h2c col c.1 c.2.ne_root).head hne = lrParentDart hT hTH c.2.ne_root ∧
          τ ((lrSubtreeTour h2c col c.1 c.2.ne_root).getLast hne) = lrChildDart hTH c.2 ∧
          ∀ i (hi : i + 1 < (lrSubtreeTour h2c col c.1 c.2.ne_root).length),
            τ (lrSubtreeTour h2c col c.1 c.2.ne_root)[i] =
              (lrSubtreeTour h2c col c.1 c.2.ne_root)[i + 1]) := by
      intro c
      have hlt : Fintype.card V - T.dist r c.1 < k := by
        have h1 := (hT.isChild_iff_adj_and_dist_eq.mp c.2).2
        have h2 := treeDist_lt_card hT r c.1
        omega
      obtain ⟨hmem, hnd, hne, hhd, hlast, hstep⟩ := ih _ hlt c.1 c.2.ne_root rfl
      rw [lrParentDart_symm hTH c.2] at hlast
      exact ⟨hmem, hnd, hne, hhd, hlast, hstep⟩
    -- Define the vertex-to-subtree expansion `sub` on `lrVertexDartList v`.
    let sub : H.Dart → List H.Dart := fun d ↦
      if hc : hT.IsChild r v d.snd ∧ d.fst = v then
        lrSubtreeTour h2c col d.snd hc.1.ne_root ++ [d]
      else [d]
    have hsub_pos : ∀ (d : H.Dart) (hc : hT.IsChild r v d.snd ∧ d.fst = v),
        sub d = lrSubtreeTour h2c col d.snd hc.1.ne_root ++ [d] := fun d hc ↦ by
      dsimp only [sub]; split_ifs; rfl
    have hsub_neg : ∀ (d : H.Dart), ¬ (hT.IsChild r v d.snd ∧ d.fst = v) →
        sub d = [d] := fun d hnot ↦ by
      dsimp only [sub]; split_ifs; rfl
    have hsub_flat : lrSubtreeTour h2c col v hv =
        (lrVertexDartList h2c col v).flatMap sub := by
      rw [lrSubtreeTour_eq, lrVertexDartList_of_ne h2c col hv]
      simp only [lrNonRootDartList, List.flatMap_cons, List.flatMap_assoc]
      have hpar_sub : sub (lrParentDart hT hTH hv) = [lrParentDart hT hTH hv] := by
        refine hsub_neg _ ?_
        rintro ⟨hc, _⟩
        exact hc.ne (hT.isAncestor_antisymm hc.isAncestor (hT.treeParent_isAncestor hv))
      rw [hpar_sub, List.singleton_append]
      congr 1
      apply List.flatMap_congr
      intro X _
      cases X with
      | inl e =>
        simp only [lrItemTour, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine (hsub_neg _ ?_).symm
        rintro ⟨hc, hfst⟩
        exact e.2.1 (by
          rw [← lrTopDart_edge hTr e.1]
          exact show T.Adj (lrTopDart hTr e.1).fst (lrTopDart hTr e.1).snd from hfst.symm ▸ hc.adj)
      | inr c =>
        simp only [lrItemTour, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hL : (lrLeftBotList h2c col c).flatMap sub = lrLeftBotList h2c col c := by
          have h1 : ∀ d ∈ lrLeftBotList h2c col c, sub d = [d] := by
            intro d hd
            have hcot := ((mem_lrBotFinset hTr col v c.1 false d).mp ((mem_sortByNat _ _).mp hd)).1
            refine hsub_neg _ ?_
            rintro ⟨hc, hfst⟩; exact hcot (show T.Adj d.fst d.snd from hfst.symm ▸ hc.adj)
          rw [List.flatMap_congr h1, List.flatMap_singleton']
        have hR : (lrRightBotList h2c col c).flatMap sub = lrRightBotList h2c col c := by
          have h1 : ∀ d ∈ lrRightBotList h2c col c, sub d = [d] := by
            intro d hd
            have hcot := ((mem_lrBotFinset hTr col v c.1 true d).mp ((mem_sortByNat _ _).mp hd)).1
            refine hsub_neg _ ?_
            rintro ⟨hc, hfst⟩; exact hcot (show T.Adj d.fst d.snd from hfst.symm ▸ hc.adj)
          rw [List.flatMap_congr h1, List.flatMap_singleton']
        have hC : sub (lrChildDart hTH c.2) =
            lrSubtreeTour h2c col c.1 c.2.ne_root ++ [lrChildDart hTH c.2] :=
          hsub_pos (lrChildDart hTH c.2) ⟨c.2, rfl⟩
        rw [hL, hR, hC]; simp only [List.append_assoc]
    -- Part 1: Membership characterization.
    have hmem : ∀ d : H.Dart, d ∈ lrSubtreeTour h2c col v hv ↔ hT.IsAncestor r v d.fst := by
      intro d
      rw [hsub_flat, List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hdx⟩
        have hxfst : x.fst = v := (mem_lrVertexDartList_iff h2c col v x).mp hx
        by_cases hc : hT.IsChild r v x.snd ∧ x.fst = v
        · rw [hsub_pos x hc] at hdx
          simp only [List.mem_append, List.mem_singleton] at hdx
          rcases hdx with hsubc | rfl
          · have hanc := (ihc ⟨x.snd, hc.1⟩).1 d |>.mp hsubc
            exact hT.isAncestor_trans hc.1.isAncestor hanc
          · rw [hxfst]; exact hT.isAncestor_refl r v
        · rw [hsub_neg x hc, List.mem_singleton] at hdx
          rw [hdx, hxfst]; exact hT.isAncestor_refl r v
      · intro hanc
        by_cases hdv : d.fst = v
        · refine ⟨d, (mem_lrVertexDartList_iff h2c col v d).mpr hdv, ?_⟩
          by_cases hc : hT.IsChild r v d.snd ∧ d.fst = v
          · rw [hsub_pos d hc, List.mem_append, List.mem_singleton]; exact Or.inr rfl
          · rw [hsub_neg d hc, List.mem_singleton]
        · obtain ⟨c, ⟨hc, hc_d⟩, -⟩ :=
            hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hanc, hdv⟩
          refine ⟨lrChildDart hTH hc, (mem_lrVertexDartList_iff h2c col v _).mpr rfl, ?_⟩
          rw [hsub_pos (lrChildDart hTH hc) ⟨hc, rfl⟩, List.mem_append]
          exact Or.inl (((ihc ⟨c, hc⟩).1 d).mpr hc_d)
    -- Part 2: Nodup.
    have hnd : (lrSubtreeTour h2c col v hv).Nodup := by
      rw [hsub_flat, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x _
        by_cases hc : hT.IsChild r v x.snd ∧ x.fst = v
        · rw [hsub_pos x hc]
          rcases hc with ⟨hc1, hc2⟩
          refine List.nodup_append.mpr ⟨(ihc ⟨x.snd, hc1⟩).2.1, List.nodup_singleton _, ?_⟩
          rintro a ha b hb rfl
          simp only [List.mem_singleton] at hb
          have ha_anc : hT.IsAncestor r x.snd x.fst := ((ihc ⟨x.snd, hc1⟩).1 x).mp (hb ▸ ha)
          rw [hc2] at ha_anc
          exact hc1.ne (hT.isAncestor_antisymm hc1.isAncestor ha_anc)
        · rw [hsub_neg x hc]; exact List.nodup_singleton _
      · refine (nodup_lrVertexDartList h2c col v).imp_of_mem ?_
        intro x y hx hy hxy a hax hay
        have hxf : x.fst = v := (mem_lrVertexDartList_iff h2c col v x).mp hx
        have hyf : y.fst = v := (mem_lrVertexDartList_iff h2c col v y).mp hy
        have hmem_sub : ∀ (z : H.Dart), z.fst = v → a ∈ sub z →
            a = z ∨ (∃ hz : hT.IsChild r v z.snd, hT.IsAncestor r z.snd a.fst) := by
          intro z hzf haz
          by_cases hzc : hT.IsChild r v z.snd ∧ z.fst = v
          · rw [hsub_pos z hzc, List.mem_append, List.mem_singleton] at haz
            rcases haz with hsubc | rfl
            · exact Or.inr ⟨hzc.1, ((ihc ⟨z.snd, hzc.1⟩).1 a).mp hsubc⟩
            · exact Or.inl rfl
          · rw [hsub_neg z hzc, List.mem_singleton] at haz
            exact Or.inl haz
        rcases hmem_sub x hxf hax with rfl | ⟨hxc, hxanc⟩
        · rcases hmem_sub y hyf hay with hEq | ⟨hyc, hyanc⟩
          · exact hxy hEq
          · rw [hxf] at hyanc
            exact hyc.ne (hT.isAncestor_antisymm hyc.isAncestor hyanc)
        · rcases hmem_sub y hyf hay with rfl | ⟨hyc, hyanc⟩
          · rw [hyf] at hxanc
            exact hxc.ne (hT.isAncestor_antisymm hxc.isAncestor hxanc)
          · have hne_snd : x.snd ≠ y.snd := fun h ↦
              hxy (Dart.ext _ _ (Prod.ext (hxf.trans hyf.symm) h))
            exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hxc hyc hne_snd)
              hxanc hyanc
    -- Part 3: Euler-tour step invariant via `flatMap_tau_steps`.
    set L := lrVertexDartList h2c col v
    have hL_eq : L = lrNonRootDartList h2c col hv := lrVertexDartList_of_ne h2c col hv
    have hL_ne : L ≠ [] := by rw [hL_eq]; exact List.cons_ne_nil _ _
    have hL_hd : L.head hL_ne = lrParentDart hT hTH hv := by
      simp only [hL_eq, lrNonRootDartList, List.head_cons]
    have hL_nd : L.Nodup := nodup_lrVertexDartList h2c col v
    obtain ⟨hM_ne, hM_hd, hM_last, hM_step⟩ := flatMap_tau_steps (τ := τ) (sub := sub) L hL_ne
      (fun x _ ↦ by
        by_cases hc : hT.IsChild r v x.snd ∧ x.fst = v
        · rw [hsub_pos x hc]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        · rw [hsub_neg x hc]; exact List.cons_ne_nil _ _)
      (fun x _ ↦ by
        by_cases hc : hT.IsChild r v x.snd ∧ x.fst = v
        · simp only [hsub_pos x hc, List.getLast_append_singleton]
        · simp only [hsub_neg x hc, List.getLast_singleton])
      (fun x _ i hi ↦ by
        by_cases hc : hT.IsChild r v x.snd ∧ x.fst = v
        · simp only [hsub_pos x hc] at hi ⊢
          obtain ⟨hne_c, _, hlast_c, hstep_c⟩ := (ihc ⟨x.snd, hc.1⟩).2.2
          simp only [List.length_append, List.length_singleton] at hi
          by_cases h1 : i + 1 < (lrSubtreeTour h2c col x.snd hc.1.ne_root).length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hstep_c i h1
          · have heq : i = (lrSubtreeTour h2c col x.snd hc.1.ne_root).length - 1 := by omega
            have hidx0 : i + 1 - (lrSubtreeTour h2c col x.snd hc.1.ne_root).length = 0 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hidx0, List.getElem_singleton]
            have hgl : (lrSubtreeTour h2c col x.snd hc.1.ne_root)[i]'(by omega) =
                (lrSubtreeTour h2c col x.snd hc.1.ne_root).getLast hne_c := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [hgl, hlast_c]
            exact Dart.ext _ _ (Prod.ext hc.2.symm rfl)
        · simp only [hsub_neg x hc, List.length_singleton] at hi; omega)
      (fun i hi ↦ by
        have hxi_fst : L[i].fst = v :=
          (mem_lrVertexDartList_iff h2c col v L[i]).mp (List.getElem_mem _)
        have hyi_fst : L[i + 1].fst = v :=
          (mem_lrVertexDartList_iff h2c col v L[i + 1]).mp (List.getElem_mem _)
        have hrot_step : lrRot h2c col L[i] = L[i + 1] := by
          rw [lrRot_apply, hxi_fst]
          exact List.formPerm_apply_lt_getElem L hL_nd i hi
        change treeEdgeSwap H T hTH (lrRot h2c col L[i]) = _
        rw [hrot_step]
        by_cases hc : hT.IsChild r v L[i + 1].snd ∧ L[i + 1].fst = v
        · simp only [hsub_pos _ hc]
          rcases hc with ⟨hc1, hc2⟩
          obtain ⟨hne_c, hhd_c, _, _⟩ := (ihc ⟨L[i + 1].snd, hc1⟩).2.2
          rw [List.head_append_of_ne_nil hne_c, hhd_c]
          have hadjT : T.Adj L[i + 1].fst L[i + 1].snd := hc2.symm ▸ hc1.adj
          rw [treeEdgeSwap_apply_of_adj hTH hadjT]
          apply Dart.ext
          exact Prod.ext rfl (by
            change L[i + 1].fst = hT.treeParent r L[i + 1].snd
            rw [hc2, hT.isAncestor_treeParent_of_isChild hc1])
        · simp only [hsub_neg _ hc, List.head_cons]
          have hnotT : ¬ T.Adj L[i + 1].fst L[i + 1].snd := by
            intro hadjT
            rcases hTr.ancestor_or_ancestor L[i + 1].adj with h1 | h2
            · exact hc ⟨⟨hyi_fst ▸ hadjT, hyi_fst ▸ h1⟩, hyi_fst⟩
            · have hchild : hT.IsChild r L[i + 1].snd v := ⟨hyi_fst ▸ hadjT.symm, hyi_fst ▸ h2⟩
              have hpar : L[i + 1] = lrParentDart hT hTH hv :=
                Dart.ext _ _ (Prod.ext hyi_fst (hT.isAncestor_treeParent_of_isChild hchild).symm)
              have h0 : L[0]'(by omega) = lrParentDart hT hTH hv := by
                rw [← List.head_eq_getElem_zero hL_ne, hL_hd]
              have hidx := (List.Nodup.getElem_inj_iff hL_nd).mp (hpar.trans h0.symm)
              omega
          exact treeEdgeSwap_apply_of_not_adj hTH hnotT)
    refine ⟨hmem, hnd, ?_⟩
    simp only [hsub_flat]
    refine ⟨hM_ne, ?_, ?_, hM_step⟩
    · rw [hM_hd, hL_hd]
      have hnot : ¬ (hT.IsChild r v (lrParentDart hT hTH hv).snd ∧
          (lrParentDart hT hTH hv).fst = v) := by
        rintro ⟨hc, _⟩
        exact hc.ne (hT.isAncestor_antisymm hc.isAncestor (hT.treeParent_isAncestor hv))
      simp only [hsub_neg _ hnot, List.head_cons]
    · rw [hM_last]
      have hlast_fst : (L.getLast hL_ne).fst = v :=
        (mem_lrVertexDartList_iff h2c col v _).mp (List.getLast_mem hL_ne)
      change treeEdgeSwap H T hTH (lrRot h2c col (L.getLast hL_ne)) = _
      rw [lrRot_apply, hlast_fst]
      have hL_cons : L = lrParentDart hT hTH hv :: L.tail := by
        rw [← hL_hd]; exact (List.cons_head_tail hL_ne).symm
      have hfp : L.formPerm (L.getLast hL_ne) = lrParentDart hT hTH hv := by
        have h := List.formPerm_apply_getLast (lrParentDart hT hTH hv) L.tail
        simp only [← hL_cons] at h
        exact h
      rw [hfp, treeEdgeSwap_apply_of_adj hTH (hT.adj_treeParent hv).symm]

theorem mem_lrSubtreeTour_iff [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (d : H.Dart) :
    d ∈ lrSubtreeTour h2c col v hv ↔ hTr.isTree.IsAncestor r v d.fst :=
  (lrSubtreeTour_spec h2c col _ v hv rfl).1 d

theorem nodup_lrSubtreeTour [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) :
    (lrSubtreeTour h2c col v hv).Nodup :=
  (lrSubtreeTour_spec h2c col _ v hv rfl).2.1

theorem lrFullTour_spec [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    (∀ d : H.Dart, d ∈ lrFullTour h2c col) ∧
    (lrFullTour h2c col).Nodup ∧
    (∀ i (hi : i < (lrFullTour h2c col).length),
      (treeEdgeSwap H T hTr.le * lrRot h2c col) (lrFullTour h2c col)[i] =
        (lrFullTour h2c col)[(i + 1) % (lrFullTour h2c col).length]'(Nat.mod_lt _ (by omega))) := by
  classical
  have hT := hTr.isTree
  have hTH := hTr.le
  set c₀ := lrRootChild h2c
  have hc₀ : hT.IsChild r r c₀ := (lrRootChild_spec h2c).1
  set tc₀ := lrSubtreeTour h2c col c₀ hc₀.ne_root
  set Rr := lrRootBotList h2c col
  set dr := lrChildDart hTH hc₀
  set τ : Perm H.Dart := treeEdgeSwap H T hTH * lrRot h2c col
  obtain ⟨hmem_c, hnd_c, hne_c, hhd_c, hlast_c, hstep_c⟩ :=
    lrSubtreeTour_spec h2c col _ c₀ hc₀.ne_root rfl
  rw [lrParentDart_symm hTH hc₀] at hlast_c
  have hLr_eq : lrVertexDartList h2c col r = dr :: Rr := lrVertexDartList_root h2c col
  have hLr_nd : (dr :: Rr).Nodup := hLr_eq ▸ nodup_lrVertexDartList h2c col r
  have hfull_eq : lrFullTour h2c col = tc₀ ++ (dr :: Rr) := by
    simp only [lrFullTour, List.append_assoc, List.singleton_append]; rfl
  have hmem_full : ∀ d : H.Dart, d ∈ lrFullTour h2c col := by
    intro d
    rw [hfull_eq, List.mem_append, ← hLr_eq, mem_lrVertexDartList_iff]
    by_cases hdr : d.fst = r
    · exact Or.inr hdr
    · obtain ⟨c, ⟨hc, hc_d⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root r d.fst, hdr⟩
      have hceq : c = c₀ := (lrRootChild_spec h2c).2 c hc
      exact Or.inl ((hmem_c d).mpr (hceq ▸ hc_d))
  have hnd_full : (lrFullTour h2c col).Nodup := by
    rw [hfull_eq]
    refine List.nodup_append.mpr ⟨hnd_c, hLr_nd, ?_⟩
    intro a ha b hb hEq; subst hEq
    have h1 := (hmem_c a).mp ha
    have h2 : a.fst = r := (mem_lrVertexDartList_iff h2c col r a).mp (hLr_eq.symm ▸ hb)
    exact hc₀.ne_root (hT.isAncestor_root_iff.mp (h2 ▸ h1))
  have hstep_full : ∀ i (hi : i < (lrFullTour h2c col).length),
      τ (lrFullTour h2c col)[i] =
        (lrFullTour h2c col)[(i + 1) % (lrFullTour h2c col).length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hlen_F : (lrFullTour h2c col).length = (tc₀ ++ dr :: Rr).length :=
      congrArg List.length hfull_eq
    simp only [hfull_eq] at hi ⊢
    set N := (tc₀ ++ dr :: Rr).length
    have hN : N = tc₀.length + (dr :: Rr).length := List.length_append
    by_cases hlast_i : i + 1 = N
    · -- Wrap-around from last element of `dr :: Rr` back to `tc₀[0] = parentDart c₀`.
      have hmod0 : (i + 1) % (tc₀ ++ dr :: Rr).length = 0 := by
        change (i + 1) % N = 0; rw [hlast_i, Nat.mod_self]
      simp only [hmod0]
      have hpos_tc : 0 < tc₀.length := List.length_pos_of_ne_nil hne_c
      have hge_tc : tc₀.length ≤ i := by
        have : 1 ≤ (dr :: Rr).length := Nat.succ_le_succ (Nat.zero_le _)
        omega
      rw [List.getElem_append_left hpos_tc, List.getElem_append_right hge_tc]
      have hidx_last : i - tc₀.length = (dr :: Rr).length - 1 := by omega
      have hgl : (dr :: Rr)[i - tc₀.length]'(by omega) =
          (dr :: Rr).getLast (List.cons_ne_nil _ _) := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hgl]
      have hfst_r : ((dr :: Rr).getLast (List.cons_ne_nil _ _)).fst = r :=
        (mem_lrVertexDartList_iff h2c col r _).mp (hLr_eq.symm ▸ List.getLast_mem _)
      change treeEdgeSwap H T hTH (lrRot h2c col _) = _
      rw [lrRot_apply, hfst_r, hLr_eq, List.formPerm_apply_getLast,
        treeEdgeSwap_apply_of_adj hTH hc₀.adj, lrChildDart_symm]
      rw [← List.head_eq_getElem_zero hne_c, hhd_c]
    · have hltN : i + 1 < (tc₀ ++ dr :: Rr).length := by omega
      have hmod : (i + 1) % (tc₀ ++ dr :: Rr).length = i + 1 := Nat.mod_eq_of_lt hltN
      simp only [hmod]
      by_cases h1 : i + 1 < tc₀.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hstep_c i h1
      · by_cases h2 : i < tc₀.length
        · have heq : i = tc₀.length - 1 := by omega
          have hidx0 : i + 1 - tc₀.length = 0 := by omega
          rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          simp only [hidx0, List.getElem_cons_zero]
          have hgl : tc₀[i] = tc₀.getLast hne_c := by rw [List.getLast_eq_getElem]; congr 1
          rw [hgl, hlast_c]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          set j := i - tc₀.length
          have hj : j + 1 < (dr :: Rr).length := by omega
          have hsub : i + 1 - tc₀.length = j + 1 := by omega
          simp only [hsub]
          have hfst_r : (dr :: Rr)[j].fst = r :=
            (mem_lrVertexDartList_iff h2c col r _).mp (hLr_eq.symm ▸ List.getElem_mem _)
          change treeEdgeSwap H T hTH (lrRot h2c col (dr :: Rr)[j]) = _
          rw [lrRot_apply, hfst_r, hLr_eq, List.formPerm_apply_lt_getElem (dr :: Rr) hLr_nd j hj]
          have hmem_R : (dr :: Rr)[j + 1] ∈ Rr := by
            simp only [List.getElem_cons_succ]; exact List.getElem_mem _
          have hcot : ¬ T.Adj (dr :: Rr)[j + 1].fst (dr :: Rr)[j + 1].snd :=
            ((mem_lrRootBotFinset hTr _).mp ((mem_sortByNat _ _).mp hmem_R)).1
          exact treeEdgeSwap_apply_of_not_adj hTH hcot
  exact ⟨hmem_full, hnd_full, hstep_full⟩

theorem lrSubtreeTour_contiguous [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    ∀ k : ℕ, ∀ (v : V) (hv : v ≠ r), T.dist r v = k →
      ContiguousSublist (lrSubtreeTour h2c col v hv) (lrFullTour h2c col) := by
  have hT := hTr.isTree
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv hk
    by_cases hv_c0 : v = lrRootChild h2c
    · subst hv_c0
      simpa only [lrFullTour, List.append_assoc] using ContiguousSublist.append_left _ _
    · have hpar_ne : hT.treeParent r v ≠ r := by
        intro hr
        have hch : hT.IsChild r r v := by
          have := hT.adj_treeParent hv; rw [hr] at this
          exact ⟨this, hT.isAncestor_root r v⟩
        exact hv_c0 ((lrRootChild_spec h2c).2 v hch)
      have hch_pv : hT.IsChild r (hT.treeParent r v) v :=
        ⟨hT.adj_treeParent hv, hT.treeParent_isAncestor hv⟩
      have hdist_lt : T.dist r (hT.treeParent r v) < k := by
        have := (hT.isChild_iff_adj_and_dist_eq.mp hch_pv).2; omega
      have hpar_cont := ih _ hdist_lt (hT.treeParent r v) hpar_ne rfl
      have hitem_mem : (Sum.inr ⟨v, hch_pv⟩ : LRItem hTr (hT.treeParent r v)) ∈
          lrItemsList h2c col hpar_ne :=
        (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr _ _)
      have h1 : ContiguousSublist (lrSubtreeTour h2c col v hv)
          (lrItemTour h2c col (Sum.inr ⟨v, hch_pv⟩)) := by
        simp only [lrItemTour]
        exact (ContiguousSublist.append_right _ _).trans
          ((ContiguousSublist.append_left _ _).trans (ContiguousSublist.append_left _ _))
      have h2 : ContiguousSublist (lrItemTour h2c col (Sum.inr ⟨v, hch_pv⟩))
          (lrSubtreeTour h2c col (hT.treeParent r v) hpar_ne) := by
        rw [lrSubtreeTour_eq]
        exact (ContiguousSublist.of_mem_flatMap hitem_mem).trans (ContiguousSublist.cons _ _)
      exact h1.trans (h2.trans hpar_cont)

theorem lrItemTour_contiguous [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (X : LRItem hTr v) :
    ContiguousSublist (lrItemTour h2c col X) (lrFullTour h2c col) := by
  have hitem_mem : X ∈ lrItemsList h2c col hv := (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr _ _)
  have h1 : ContiguousSublist (lrItemTour h2c col X) (lrSubtreeTour h2c col v hv) := by
    rw [lrSubtreeTour_eq]
    exact (ContiguousSublist.of_mem_flatMap hitem_mem).trans (ContiguousSublist.cons _ _)
  exact h1.trans (lrSubtreeTour_contiguous h2c col _ v hv rfl)


theorem ContiguousSublist.nodup {α : Type*} {sub full : List α}
    (hnd : full.Nodup) (hsub : ContiguousSublist sub full) : sub.Nodup := by
  rcases hsub with ⟨pre, suf, rfl⟩
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

theorem lrTopDart_fst {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrTopDart hTr e).fst = tremauxTgt hTr e := by unfold lrTopDart; rfl

theorem lrTopDart_snd {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrTopDart hTr e).snd = tremauxSrc hTr e := by unfold lrTopDart; rfl

theorem lrBotDart_fst {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrBotDart hTr e).fst = tremauxSrc hTr e := by unfold lrBotDart; rfl

theorem lrBotDart_snd {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (e : H.edgeSet) :
    (lrBotDart hTr e).snd = tremauxTgt hTr e := by unfold lrBotDart; rfl

theorem lrChildDart_fst {H T : SimpleGraph V} {r : V} {hT : T.IsTree} (hTH : T ≤ H)
    {v c : V} (hc : hT.IsChild r v c) : (lrChildDart hTH hc).fst = v := by unfold lrChildDart; rfl

theorem lrChildDart_snd {H T : SimpleGraph V} {r : V} {hT : T.IsTree} (hTH : T ≤ H)
    {v c : V} (hc : hT.IsChild r v c) : (lrChildDart hTH hc).snd = c := by unfold lrChildDart; rfl

theorem lrItemsList_mem [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (X : LRItem hTr v) :
    X ∈ lrItemsList h2c col hv :=
  (mem_sortByNat _ _).mpr (mem_lrItemsFinset hTr v X)

theorem lrItemsList_idxOf_lt [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} [DecidableEq (LRItem hTr v)] (hv : v ≠ r)
    {X Y : LRItem hTr v} (hrank : lrItemRank h2c col hv X < lrItemRank h2c col hv Y) :
    (lrItemsList h2c col hv).idxOf X < (lrItemsList h2c col hv).idxOf Y :=
  idxOf_lt_of_sortByNat_lt (lrItemsFinset hTr v) (lrItemRank h2c col hv)
    (mem_lrItemsFinset hTr v X) (mem_lrItemsFinset hTr v Y) hrank

theorem lrItemTour_inl [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (e : LRTopEdge hTr v) :
    lrItemTour h2c col (Sum.inl e) = [lrTopDart hTr e.1] := by unfold lrItemTour; rfl

theorem lrItemTour_inr [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) :
    lrItemTour h2c col (Sum.inr c) =
      lrLeftBotList h2c col c ++ lrSubtreeTour h2c col c.1 c.2.ne_root ++
        [lrChildDart hTr.le c.2] ++ lrRightBotList h2c col c := by unfold lrItemTour; rfl

theorem lrFullTour_eq [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    lrFullTour h2c col =
      lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root ++
        (lrChildDart hTr.le (lrRootChild_spec h2c).1 :: lrRootBotList h2c col) := by
  simp only [lrFullTour, List.append_assoc, List.singleton_append]

theorem mem_lrLeftBotList_iff [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) (d : H.Dart) :
    d ∈ lrLeftBotList h2c col c ↔ d ∈ lrBotFinset hTr col v c.1 false := by
  classical
  exact mem_sortByNat _ _

theorem mem_lrRightBotList_iff [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) (d : H.Dart) :
    d ∈ lrRightBotList h2c col c ↔ d ∈ lrBotFinset hTr col v c.1 true := by
  classical
  exact mem_sortByNat _ _

theorem mem_lrRootBotList_iff [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) (d : H.Dart) :
    d ∈ lrRootBotList h2c col ↔ d ∈ lrRootBotFinset hTr := by
  classical
  exact mem_sortByNat _ _

theorem idxOf_lt_lrLeftBotList [Fintype V] {H T : SimpleGraph V} [DecidableEq H.Dart] {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) {a b : H.Dart}
    (ha : a ∈ lrLeftBotList h2c col c) (hb : b ∈ lrLeftBotList h2c col c)
    (ha_sub : a.symm ∈ lrSubtreeTour h2c col c.1 c.2.ne_root)
    (hlt : (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf b.symm <
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf a.symm) :
    (lrLeftBotList h2c col c).idxOf a < (lrLeftBotList h2c col c).idxOf b := by
  have : Finite H.Dart := Finite.of_injective Dart.toProd (fun _ _ h ↦ Dart.ext _ _ h)
  have hlen := List.idxOf_lt_length_of_mem ha_sub
  unfold lrLeftBotList
  refine idxOf_lt_of_sortByNat_lt (lrBotFinset hTr col v c.1 false) _
    ((mem_lrLeftBotList_iff h2c col c a).mp ha) ((mem_lrLeftBotList_iff h2c col c b).mp hb) ?_
  convert (show (lrSubtreeTour h2c col c.1 c.2.ne_root).length -
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf a.symm <
    (lrSubtreeTour h2c col c.1 c.2.ne_root).length -
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf b.symm by omega)

theorem idxOf_lt_lrRightBotList [Fintype V] {H T : SimpleGraph V} [DecidableEq H.Dart] {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (c : LRChildOf hTr.isTree r v) {a b : H.Dart}
    (ha : a ∈ lrRightBotList h2c col c) (hb : b ∈ lrRightBotList h2c col c)
    (ha_sub : a.symm ∈ lrSubtreeTour h2c col c.1 c.2.ne_root)
    (hlt : (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf b.symm <
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf a.symm) :
    (lrRightBotList h2c col c).idxOf a < (lrRightBotList h2c col c).idxOf b := by
  have : Finite H.Dart := Finite.of_injective Dart.toProd (fun _ _ h ↦ Dart.ext _ _ h)
  have hlen := List.idxOf_lt_length_of_mem ha_sub
  unfold lrRightBotList
  refine idxOf_lt_of_sortByNat_lt (lrBotFinset hTr col v c.1 true) _
    ((mem_lrRightBotList_iff h2c col c a).mp ha) ((mem_lrRightBotList_iff h2c col c b).mp hb) ?_
  convert (show (lrSubtreeTour h2c col c.1 c.2.ne_root).length -
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf a.symm <
    (lrSubtreeTour h2c col c.1 c.2.ne_root).length -
      (lrSubtreeTour h2c col c.1 c.2.ne_root).idxOf b.symm by omega)

theorem idxOf_lt_lrRootBotList [Fintype V] {H T : SimpleGraph V} [DecidableEq H.Dart] {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {a b : H.Dart}
    (ha : a ∈ lrRootBotList h2c col) (hb : b ∈ lrRootBotList h2c col)
    (ha_sub : a.symm ∈ lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root)
    (hlt : (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).idxOf b.symm <
      (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).idxOf a.symm) :
    (lrRootBotList h2c col).idxOf a < (lrRootBotList h2c col).idxOf b := by
  have : Finite H.Dart := Finite.of_injective Dart.toProd (fun _ _ h ↦ Dart.ext _ _ h)
  have hlen := List.idxOf_lt_length_of_mem ha_sub
  unfold lrRootBotList
  refine idxOf_lt_of_sortByNat_lt (lrRootBotFinset hTr) _
    ((mem_lrRootBotList_iff h2c col a).mp ha) ((mem_lrRootBotList_iff h2c col b).mp hb) ?_
  convert (show (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).length -
      (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).idxOf a.symm <
    (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).length -
      (lrSubtreeTour h2c col (lrRootChild h2c) (lrRootChild_spec h2c).1.ne_root).idxOf b.symm by
    omega)

theorem lrLeftBotList_contiguous [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (c : LRChildOf hTr.isTree r v) :
    ContiguousSublist (lrLeftBotList h2c col c) (lrFullTour h2c col) :=
  ((ContiguousSublist.append_left _ _).trans
    ((ContiguousSublist.append_left _ _).trans
      (ContiguousSublist.append_left _ _))).trans
    (lrItemTour_contiguous h2c col hv (Sum.inr c))

theorem lrRightBotList_contiguous [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (c : LRChildOf hTr.isTree r v) :
    ContiguousSublist (lrRightBotList h2c col c) (lrFullTour h2c col) :=
  (ContiguousSublist.append_right _ _).trans (lrItemTour_contiguous h2c col hv (Sum.inr c))

theorem lrRootBotList_contiguous [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) :
    ContiguousSublist (lrRootBotList h2c col) (lrFullTour h2c col) :=
  ContiguousSublist.append_right _ _

end TwoConnEmbedding

end Papers.arxiv_1804_07143
