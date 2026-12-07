module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.BadBlocksZ

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subclaim 4: $(K_4^3 - e)$-Free Trace Bound (`arXiv:1807.11211v1`)

Formalizes Subclaim 4 (`main.tex:300–320`) from Section 2 of András Gyárfás,
*The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`):
when `H` is $(K_4^3 - e)$-free and contains a $5$-vertex tight path on $n \ge 6$ vertices
(`¬ ContainsBoundedBergeK4 H 9`), `#(traceEdges H B.base) ≤ traceBound (Fintype.card V - 3)`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Additional vector helpers and `BergeTriangle` reversal -/

section Helpers

/-- Injectivity of a $7$-element vector `![x₀, x₁, x₂, x₃, x₄, x₅, x₆]` from `Nodup`. -/
theorem vec7_injective {V : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : V}
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄, x₅, x₆] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩,
    ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, -⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Helper: `{a, b, c} = {c, b, a}` as finsets. -/
theorem finset_triple_rev {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, b, a} := by
  ext v; simp only [mem_insert, mem_singleton]; tauto

/-- Reverse a `BergeTriangle H` by swapping `(v₁, x) ↔ (v₃, y)`, preserving `base` as a finset. -/
@[expose]
def BergeTriangle.symm {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) : BergeTriangle H where
  v₁ := B.v₃
  v₂ := B.v₂
  v₃ := B.v₁
  x := B.y
  y := B.x
  ne₁₂ := B.ne₂₃.symm
  ne₁₃ := B.ne₁₃.symm
  ne₂₃ := B.ne₁₂.symm
  x_not_mem := by rw [finset_triple_rev]; exact B.y_not_mem
  y_not_mem := by rw [finset_triple_rev]; exact B.x_not_mem
  base_mem := by rw [finset_triple_rev]; exact B.base_mem
  left_loop_mem := by rw [finset_triple_swap12]; exact B.right_loop_mem
  right_loop_mem := by rw [finset_triple_swap12]; exact B.left_loop_mem

@[simp]
theorem BergeTriangle.symm_base {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) : B.symm.base = B.base :=
  finset_triple_rev B.v₃ B.v₂ B.v₁

/-- Extract `e = {p, a, b}` whenever `e ∈ H.edges`, `a, b ∈ e`, `a, b ∉ A`, `a ≠ b`, and
`e ∩ A = {p}`. -/
theorem trace_pair_edge_eq {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {A e : Finset V} (heH : e ∈ H.edges) {a b p : V}
    (haA : a ∉ A) (hbA : b ∉ A) (hab : a ≠ b)
    (hae : a ∈ e) (hbe : b ∈ e) (hp_eq : e ∩ A = {p}) :
    e = {p, a, b} := by
  have hsdiff : e \ A = {a, b} := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_sdiff.mpr ⟨hae, haA⟩
      · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨hbe, hbA⟩
    · have hc := card_sdiff_add_card_inter e A
      rw [H.edge_card e heH, hp_eq, card_singleton] at hc
      rw [card_pair hab]
      omega
  rw [← sdiff_union_inter e A, hsdiff, hp_eq, finset_pair_union_singleton]

/-- Exhaustive case split for `i < j` in `Fin 3`. -/
theorem fin3_lt_cases {i j : Fin 3} (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  revert h; revert j; revert i; decide

end Helpers

/-! ### 2. Subclaim 4 (`main.tex:300–320`): $(K_4^3 - e)$-Free Trace Bound -/

section Subclaim4

private lemma fin_xy_mult3_bergeK4 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4} } :
      Finset (Finset (Fin 5))) := by
  decide

private lemma fin_xy_double_extra_bk4_or_k4m (i j l : Fin 3) (hij : i < j) :
    let E₀ : Finset (Finset (Fin 6)) :=
      { {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
        {⟨i.1, by omega⟩, 3, 4}, {⟨j.1, by omega⟩, 3, 4}, {⟨l.1, by omega⟩, 3, 5} }
    HasFinBergeK4 E₀ ∨ HasFinK4MinusEdge E₀ := by
  rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (fin_cases l <;> decide)

private lemma fin_xz_zy_double_bk4_or_k4m (i j : Fin 3) (hij : i < j) :
    let E₀ : Finset (Finset (Fin 6)) :=
      { {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
        {⟨i.1, by omega⟩, 3, 5}, {⟨j.1, by omega⟩, 3, 5},
        {⟨i.1, by omega⟩, 4, 5}, {⟨j.1, by omega⟩, 4, 5} }
    HasFinBergeK4 E₀ ∨ HasFinK4MinusEdge E₀ := by
  rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma fin_xz_zz_double_bk4_or_k4m (i j : Fin 3) (hij : i < j) :
    let E₀ : Finset (Finset (Fin 7)) :=
      { {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
        {⟨i.1, by omega⟩, 3, 5}, {⟨j.1, by omega⟩, 3, 5},
        {⟨i.1, by omega⟩, 5, 6}, {⟨j.1, by omega⟩, 5, 6} }
    HasFinBergeK4 E₀ ∨ HasFinK4MinusEdge E₀ := by
  rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Helper: map `i ∈ B.base` to its index in `Fin 3` (`v₁, v₂, v₃`). -/
theorem mem_base_fin3 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) {a : V} (ha : a ∈ B.base) :
    ∃ idx : Fin 3, (![B.v₁, B.v₂, B.v₃] idx) = a := by
  simp only [BergeTriangle.base_def, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Helper: map distinct `i, j ∈ B.base` (`i ≠ j`) to ordered indices `idx₁ < idx₂` in `Fin 3`. -/
theorem pair_mem_base_fin3 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) {i j : V} (hi : i ∈ B.base) (hj : j ∈ B.base) (hij : i ≠ j) :
    ∃ idx₁ idx₂ : Fin 3, idx₁ < idx₂ ∧
      ({![B.v₁, B.v₂, B.v₃] idx₁, ![B.v₁, B.v₂, B.v₃] idx₂} : Finset V) = {i, j} := by
  rcases mem_base_fin3 B hi with ⟨a, rfl⟩
  rcases mem_base_fin3 B hj with ⟨b, rfl⟩
  have hab : a ≠ b := fun h ↦ hij (congrArg _ h)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact absurd rfl hab
  · exact ⟨b, a, hgt, pair_comm _ _⟩

/-- When `¬ k4MinusEdge.Embeds H`, `loopMult H B.base B.x = 1` (`main.tex:302`). -/
theorem loopMult_x_eq_one_of_k4MinusEdge_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H) (hk4m : ¬ k4MinusEdge.Embeds H) :
    loopMult H B.base B.x = 1 := by
  have he_in : ({B.v₁, B.v₂, B.x} : Finset V) ∈ traceLoops H B.base B.x := by
    refine (mem_traceLoops_iff B.x_not_mem).mpr ⟨B.left_loop_mem, by simp, ?_⟩
    have hi : ({B.v₁, B.v₂, B.x} : Finset V) ∩ B.base = {B.v₁, B.v₂} := by
      apply (eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
        · rw [mem_singleton.mp hu']; exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
      · have hc := card_sdiff_add_card_inter ({B.v₁, B.v₂, B.x} : Finset V) B.base
        have hxs : ({B.x} : Finset V) ⊆ ({B.v₁, B.v₂, B.x} : Finset V) \ B.base :=
          singleton_subset_iff.mpr (mem_sdiff.mpr ⟨by simp, B.x_not_mem⟩)
        have := card_le_card hxs
        rw [H.edge_card _ B.left_loop_mem] at hc
        rw [card_singleton] at this
        rw [card_pair B.ne₁₂]
        omega
    change #({B.v₁, B.v₂, B.x} ∩ B.base) = 2
    rw [hi, card_pair B.ne₁₂]
  have hpos : 1 ≤ loopMult H B.base B.x := card_pos.mpr ⟨_, he_in⟩
  by_contra hne1
  have hge2 : 2 ≤ #(traceLoops H B.base B.x) := by change 2 ≤ loopMult H B.base B.x; omega
  rcases one_lt_card.mp (by omega : 1 < #(traceLoops H B.base B.x)) with
    ⟨e₁, he₁, e₂, he₂, hne12⟩
  -- Pick whichever of `e₁, e₂` is distinct from `{B.v₁, B.v₂, B.x}`:
  obtain ⟨e', he'L, hne_left⟩ :
      ∃ e' ∈ traceLoops H B.base B.x, e' ≠ {B.v₁, B.v₂, B.x} := by
    by_cases h1 : e₁ = {B.v₁, B.v₂, B.x}
    · exact ⟨e₂, he₂, h1 ▸ hne12.symm⟩
    · exact ⟨e₁, he₁, h1⟩
  rcases (mem_traceLoops_iff B.x_not_mem).mp he'L with ⟨he'H, hx', hc2'_raw⟩
  have hc2' : #(e' ∩ B.base) = 2 := hc2'_raw
  -- `e' ∩ B.base` is a 2-subset of `B.base` distinct from `{B.v₁, B.v₂}`, so `B.v₃ ∈ e'` and one
  -- of `B.v₁, B.v₂` is in `e'`!
  have hnot12 : e' ∩ B.base ≠ {B.v₁, B.v₂} := fun hEq ↦ by
    apply hne_left
    rw [← sdiff_union_inter e' B.base, (mem_filter.mp he'L).2, hEq, finset_singleton_union_pair]
  have hv3_in : B.v₃ ∈ e' ∩ B.base := by
    by_contra hv3_not
    have hsub12 : e' ∩ B.base ⊆ {B.v₁, B.v₂} := by
      intro u hu
      rcases mem_inter.mp hu with ⟨_, huB⟩
      simp only [BergeTriangle.base_def, mem_insert, mem_singleton] at huB
      rcases huB with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hu hv3_not
    exact hnot12 (eq_of_subset_of_card_le hsub12 (by rw [hc2', card_pair B.ne₁₂]))
  have h12_in : B.v₁ ∈ e' ∩ B.base ∨ B.v₂ ∈ e' ∩ B.base := by
    by_contra hneither
    push Not at hneither
    have hsub3 : e' ∩ B.base ⊆ {B.v₃} := by
      intro u hu
      have huB := (mem_inter.mp hu).2
      simp only [BergeTriangle.base_def, mem_insert, mem_singleton] at huB
      rcases huB with rfl | rfl | rfl
      · exact absurd hu hneither.1
      · exact absurd hu hneither.2
      · simp
    have := (card_le_card hsub3).trans_eq (card_singleton B.v₃)
    omega
  have hxv : B.x ≠ B.v₁ ∧ B.x ≠ B.v₂ ∧ B.x ≠ B.v₃ := by
    have hxB := B.x_not_mem
    simp only [mem_insert, mem_singleton, not_or] at hxB
    exact hxB
  rcases h12_in with hv1_in | hv2_in
  · have he'_eq : e' = {B.v₁, B.v₃, B.x} := by
      have hi_eq : e' ∩ B.base = {B.v₁, B.v₃} := by
        apply (eq_of_subset_of_card_le ?_ (by rw [hc2', card_pair B.ne₁₃])).symm
        intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact hv1_in
        · rw [mem_singleton.mp hu']; exact hv3_in
      rw [← sdiff_union_inter e' B.base, (mem_filter.mp he'L).2, hi_eq,
        finset_singleton_union_pair]
    exact hk4m (embeds_k4MinusEdge_of_four_verts (u₀ := B.v₂) (u₁ := B.v₁) (u₂ := B.v₃)
      (u₃ := B.x)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨B.ne₁₂.symm, B.ne₂₃, hxv.2.1.symm⟩, ⟨B.ne₁₃, hxv.1.symm⟩, hxv.2.2.symm⟩)
      (by rw [finset_triple_swap12]; exact B.base_mem)
      (by rw [finset_triple_swap12]; exact B.left_loop_mem)
      (he'_eq ▸ he'H))
  · have he'_eq : e' = {B.v₂, B.v₃, B.x} := by
      have hi_eq : e' ∩ B.base = {B.v₂, B.v₃} := by
        apply (eq_of_subset_of_card_le ?_ (by rw [hc2', card_pair B.ne₂₃])).symm
        intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact hv2_in
        · rw [mem_singleton.mp hu']; exact hv3_in
      rw [← sdiff_union_inter e' B.base, (mem_filter.mp he'L).2, hi_eq,
        finset_singleton_union_pair]
    exact hk4m (embeds_k4MinusEdge_of_four_verts (u₀ := B.v₁) (u₁ := B.v₂) (u₂ := B.v₃)
      (u₃ := B.x)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨B.ne₁₂, B.ne₁₃, hxv.1.symm⟩, ⟨B.ne₂₃, hxv.2.1.symm⟩, hxv.2.2.symm⟩)
      B.base_mem B.left_loop_mem (he'_eq ▸ he'H))

/-- In the $(K_4^3 - e)$-free case (`B.x ≠ B.y`), `edgeMult H B.base B.x B.y ≤ 2`, and if
`2 ≤ edgeMult H B.base B.x B.y`, then `{x₀, y₀}` has no crossing `G*`-edges and spans $4$ trace
edges (`main.tex:303–305`). -/
theorem xy_double_edge_isolated_of_k4MinusEdge_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H) (hxy : B.x ≠ B.y)
    (hk4m : ¬ k4MinusEdge.Embeds H) (hfree : ¬ ContainsBoundedBergeK4 H 9)
    (hsurp_xy : 2 ≤ edgeMult H B.base B.x B.y) :
    let x₀ : {v : V // v ∉ B.base} := ⟨B.x, B.x_not_mem⟩
    let y₀ : {v : V // v ∉ B.base} := ⟨B.y, B.y_not_mem⟩
    edgeMult H B.base B.x B.y = 2 ∧
      #(traceSubEdges H B.base ({x₀, y₀} : Finset _)) = 4 ∧
      ∀ w : {v : V // v ∉ B.base}, w ∉ ({x₀, y₀} : Finset _) →
        ¬ (traceSimpleGraph H B.base).Adj x₀ w ∧ ¬ (traceSimpleGraph H B.base).Adj y₀ w := by
  intro x₀ y₀
  have hxy_sub : x₀ ≠ y₀ := fun h ↦ hxy (congrArg Subtype.val h)
  have hxB := B.x_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxB
  have hyB := B.y_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hyB
  -- First show `edgeMult H B.base B.x B.y ≤ 2`:
  have hm_le2 : edgeMult H B.base B.x B.y ≤ 2 := by
    by_contra hgt2
    have h3 : 3 ≤ #(tracePairEdges H B.base B.x B.y) := by
      change 3 ≤ edgeMult H B.base B.x B.y; omega
    have hinj : ∀ e₁ ∈ tracePairEdges H B.base B.x B.y, ∀ e₂ ∈ tracePairEdges H B.base B.x B.y,
        traceEdgeLabel B.base e₁ = traceEdgeLabel B.base e₂ → e₁ = e₂ :=
      fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_tracePairEdges h1 h2 hEq
    have hsub1 : (tracePairEdges H B.base B.x B.y).image (traceEdgeLabel B.base) ⊆
        B.base.powersetCard 1 := by
      intro L hL
      rcases mem_image.mp hL with ⟨e, he, rfl⟩
      exact mem_powersetCard.mpr ⟨inter_subset_right,
        ((mem_tracePairEdges_iff B.x_not_mem B.y_not_mem hxy).mp he).2.2.2⟩
    have hp3 : #(B.base.powersetCard 1) = 3 := by rw [card_powersetCard, B.card_base]; decide
    have himg_eq : (tracePairEdges H B.base B.x B.y).image (traceEdgeLabel B.base) =
        B.base.powersetCard 1 :=
      eq_of_subset_of_card_le hsub1 (by rw [card_image_of_injOn hinj, hp3]; exact h3)
    have hex_lbl : ∀ a ∈ B.base, ({a, B.x, B.y} : Finset V) ∈ H.edges := by
      intro a haB
      have hm : ({a} : Finset V) ∈ (tracePairEdges H B.base B.x B.y).image
          (traceEdgeLabel B.base) := by
        rw [himg_eq]
        exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr haB, card_singleton a⟩
      rcases mem_image.mp hm with ⟨e, heP, hl_eq⟩
      rcases (mem_tracePairEdges_iff B.x_not_mem B.y_not_mem hxy).mp heP with ⟨heH, hxe, hye, _⟩
      exact (trace_pair_edge_eq heH B.x_not_mem B.y_not_mem hxy hxe hye hl_eq) ▸ heH
    let f5 : Fin 5 → V := ![B.v₁, B.v₂, B.v₃, B.x, B.y]
    have hf5 : Function.Injective f5 := by
      apply vec5_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨B.ne₁₂, B.ne₁₃, hxB.1.symm, hyB.1.symm⟩,
        ⟨B.ne₂₃, hxB.2.1.symm, hyB.2.1.symm⟩, ⟨hxB.2.2.symm, hyB.2.2.symm⟩, hxy⟩
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
      (E₀ := { {0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4} })
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [f5, image_insert, image_singleton] using B.base_mem
          · simpa [f5, image_insert, image_singleton] using B.left_loop_mem
          · simpa [f5, image_insert, image_singleton] using B.right_loop_mem
          · simpa [f5, image_insert, image_singleton] using
              hex_lbl B.v₁ (by simp [BergeTriangle.base_def])
          · simpa [f5, image_insert, image_singleton] using
              hex_lbl B.v₂ (by simp [BergeTriangle.base_def])
          · simpa [f5, image_insert, image_singleton] using
              hex_lbl B.v₃ (by simp [BergeTriangle.base_def]))
      fin_xy_mult3_bergeK4)
  have hm_eq2 : edgeMult H B.base B.x B.y = 2 := by omega
  have hlx1 : loopMult H B.base B.x = 1 := loopMult_x_eq_one_of_k4MinusEdge_free B hk4m
  have hly1 : loopMult H B.base B.y = 1 := by
    have hsym := loopMult_x_eq_one_of_k4MinusEdge_free B.symm hk4m
    rw [BergeTriangle.symm_base] at hsym
    exact hsym
  -- Compute `#(traceSubEdges H B.base {x₀, y₀}) = 4`:
  have hp_set : (({x₀, y₀} : Finset _).sym2.filter (fun p ↦ ¬ p.IsDiag)) = {s(x₀, y₀)} := by
    ext p
    refine Sym2.ind (fun a b ↦ ?_) p
    simp only [mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff, mem_singleton, Sym2.eq_iff,
      mem_insert]
    constructor
    · rintro ⟨hab_mem, hab_ne⟩
      have ha_in := hab_mem a (Sym2.mem_mk_left a b)
      have hb_in := hab_mem b (Sym2.mem_mk_right a b)
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab_ne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨fun z hz ↦ ?_, hxy_sub⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      · refine ⟨fun z hz ↦ ?_, hxy_sub.symm⟩; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
  have hsurp3 : traceSurplus H B.base {x₀, y₀} = 3 := by
    rw [traceSurplus_def, sum_pair hxy_sub, hp_set, sum_singleton, edgeMultSym2_mk]
    simp only [hxy_sub, ↓reduceIte]
    change loopMult H B.base B.x + loopMult H B.base B.y + (edgeMult H B.base B.x B.y - 1) = 3
    omega
  have hsimp1 : #(traceSimpleSubEdges H B.base {x₀, y₀}) = 1 := by
    have hflt : traceSimpleSubEdges H B.base {x₀, y₀} = {s(x₀, y₀)} := by
      rw [traceSimpleSubEdges_def, hp_set, filter_singleton]
      have h1_le : 1 ≤ edgeMultSym2 H B.base s(x₀, y₀) := by
        rw [edgeMultSym2_mk]
        simp only [hxy_sub, ↓reduceIte]
        change 1 ≤ edgeMult H B.base B.x B.y
        omega
      simp only [h1_le, ↓reduceIte]
    rw [hflt, card_singleton]
  have hcard4 : #(traceSubEdges H B.base {x₀, y₀}) = 4 := by
    rw [card_traceSubEdges_eq_simple_add_surplus, hsimp1, hsurp3]
  -- Helper proving `x` of any `B'` with `B'.x ≠ B'.y` and `edgeMult B'.x B'.y = 2` has no other
  -- `G*`-neighbor `w ∉ {x', y'}`!
  have hno_x_adj : ∀ (B' : BergeTriangle H), B'.x ≠ B'.y →
      edgeMult H B'.base B'.x B'.y = 2 →
      ∀ (w : {v : V // v ∉ B'.base}), w.1 ≠ B'.x → w.1 ≠ B'.y →
      ¬ (traceSimpleGraph H B'.base).Adj ⟨B'.x, B'.x_not_mem⟩ w := by
    intro B' hxy' hm2' w hwx hwy hadj_xw
    rcases card_eq_two.mp hm2' with ⟨e₁, e₂, hne12, hp_eq⟩
    have he1P : e₁ ∈ tracePairEdges H B'.base B'.x B'.y := by rw [hp_eq]; simp
    have he2P : e₂ ∈ tracePairEdges H B'.base B'.x B'.y := by rw [hp_eq]; simp
    rcases (mem_tracePairEdges_iff B'.x_not_mem B'.y_not_mem hxy').mp he1P with
      ⟨he1H, hx1, hy1, hc1_1⟩
    rcases (mem_tracePairEdges_iff B'.x_not_mem B'.y_not_mem hxy').mp he2P with
      ⟨he2H, hx2, hy2, hc1_2⟩
    rcases card_eq_one.mp hc1_1 with ⟨i, hi_eq_raw⟩
    rcases card_eq_one.mp hc1_2 with ⟨j, hj_eq_raw⟩
    have hi_eq : e₁ ∩ B'.base = {i} := hi_eq_raw
    have hj_eq : e₂ ∩ B'.base = {j} := hj_eq_raw
    have hiB : i ∈ B'.base := (mem_inter.mp (hi_eq ▸ mem_singleton_self i)).2
    have hjB : j ∈ B'.base := (mem_inter.mp (hj_eq ▸ mem_singleton_self j)).2
    have hij : i ≠ j := fun h ↦
      hne12 (traceEdgeLabel_injOn_tracePairEdges he1P he2P
        (by change e₁ ∩ B'.base = e₂ ∩ B'.base; rw [hi_eq, hj_eq, h]))
    have he1_form := trace_pair_edge_eq he1H B'.x_not_mem B'.y_not_mem hxy' hx1 hy1 hi_eq
    have he2_form := trace_pair_edge_eq he2H B'.x_not_mem B'.y_not_mem hxy' hx2 hy2 hj_eq
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_xw with ⟨_, e₃, he3H, hx3, hw3, hc1_3⟩
    rcases card_eq_one.mp hc1_3 with ⟨l, hl_eq_raw⟩
    have hl_eq : e₃ ∩ B'.base = {l} := hl_eq_raw
    have hlB : l ∈ B'.base := (mem_inter.mp (hl_eq ▸ mem_singleton_self l)).2
    have he3_form := trace_pair_edge_eq he3H B'.x_not_mem w.2 hwx.symm hx3 hw3 hl_eq
    rcases pair_mem_base_fin3 B' hiB hjB hij with ⟨idx₁, idx₂, hlt12, hpair_idx⟩
    rcases mem_base_fin3 B' hlB with ⟨idx₃, hl_idx⟩
    have hxB' := B'.x_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxB'
    have hyB' := B'.y_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hyB'
    have hwB' := w.2
    simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hwB'
    let f6 : Fin 6 → V := ![B'.v₁, B'.v₂, B'.v₃, B'.x, B'.y, w.1]
    have hf6 : Function.Injective f6 := by
      apply vec6_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨B'.ne₁₂, B'.ne₁₃, hxB'.1.symm, hyB'.1.symm, hwB'.1.symm⟩,
        ⟨B'.ne₂₃, hxB'.2.1.symm, hyB'.2.1.symm, hwB'.2.1.symm⟩,
        ⟨hxB'.2.2.symm, hyB'.2.2.symm, hwB'.2.2.symm⟩,
        ⟨hxy', hwx.symm⟩, hwy.symm⟩
    have hi_or_j : ∀ idx : Fin 3, idx = idx₁ ∨ idx = idx₂ →
        ({![B'.v₁, B'.v₂, B'.v₃] idx, B'.x, B'.y} : Finset V) ∈ H.edges := by
      intro idx hidx
      have hm_ij : (![B'.v₁, B'.v₂, B'.v₃] idx) ∈ ({i, j} : Finset V) := by
        rw [← hpair_idx]; rcases hidx with rfl | rfl <;> simp
      rcases mem_insert.mp hm_ij with h_eq_i | h_eq_j
      · rw [h_eq_i]; exact he1_form ▸ he1H
      · rw [mem_singleton.mp h_eq_j]; exact he2_form ▸ he2H
    have hsub6 : ∀ t ∈ ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
        {⟨idx₁.1, by omega⟩, 3, 4}, {⟨idx₂.1, by omega⟩, 3, 4},
        {⟨idx₃.1, by omega⟩, 3, 5} } : Finset (Finset (Fin 6))), t.image f6 ∈ H.edges := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [f6, image_insert, image_singleton] using B'.base_mem
      · simpa [f6, image_insert, image_singleton] using B'.left_loop_mem
      · simpa [f6, image_insert, image_singleton] using B'.right_loop_mem
      · have hq : ({⟨idx₁.1, by omega⟩, 3, 4} : Finset (Fin 6)).image f6 =
            {![B'.v₁, B'.v₂, B'.v₃] idx₁, B'.x, B'.y} := by
          fin_cases idx₁ <;> (ext u; simp [f6])
        rw [hq]; exact hi_or_j idx₁ (Or.inl rfl)
      · have hq : ({⟨idx₂.1, by omega⟩, 3, 4} : Finset (Fin 6)).image f6 =
            {![B'.v₁, B'.v₂, B'.v₃] idx₂, B'.x, B'.y} := by
          fin_cases idx₂ <;> (ext u; simp [f6])
        rw [hq]; exact hi_or_j idx₂ (Or.inr rfl)
      · have hq : ({⟨idx₃.1, by omega⟩, 3, 5} : Finset (Fin 6)).image f6 = e₃ := by
          rw [he3_form, ← hl_idx]; fin_cases idx₃ <;> (ext u; simp [f6])
        rw [hq]; exact he3H
    rcases fin_xy_double_extra_bk4_or_k4m idx₁ idx₂ idx₃ hlt12 with hbk4 | hk4m_fin
    · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6 hsub6 hbk4)
    · exact hk4m (embeds_k4MinusEdge_of_hasFinK4MinusEdge hf6 hsub6 hk4m_fin)
  refine ⟨hm_eq2, hcard4, fun w hw ↦ ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hw
  have hwx : w.1 ≠ B.x := fun h ↦ hw.1 (Subtype.ext h)
  have hwy : w.1 ≠ B.y := fun h ↦ hw.2 (Subtype.ext h)
  refine ⟨hno_x_adj B hxy hm_eq2 w hwx hwy, fun hadj_yw ↦ ?_⟩
  have hm_yx : edgeMult H B.symm.base B.symm.x B.symm.y = 2 := by
    rw [BergeTriangle.symm_base]
    change edgeMult H B.base B.y B.x = 2
    rwa [edgeMult_comm]
  let w' : {v : V // v ∉ B.symm.base} := ⟨w.1, by rw [BergeTriangle.symm_base]; exact w.2⟩
  have hadj_yw' : (traceSimpleGraph H B.symm.base).Adj ⟨B.symm.x, B.symm.x_not_mem⟩ w' := by
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_yw with ⟨hne_yw, e, heH, hye, hwe, hc1⟩
    exact traceSimpleGraph_adj_iff_exists.mpr
      ⟨fun h ↦ hwy (congrArg (fun u : {v // v ∉ B.symm.base} ↦ u.1) h).symm, e, heH, hye, hwe,
       by rwa [BergeTriangle.symm_base]⟩
  exact hno_x_adj B.symm hxy.symm hm_yx w' hwy hwx hadj_yw'

/-- **Subclaim 4 Dichotomy**: when `H` is $(K_4^3 - e)$-free, `¬ ContainsBoundedBergeK4 H 9`, and
`B : BergeTriangle H` has `B.x ≠ B.y`, either `{x₀, y₀}` splits off an isolated dumbbell
(`#(traceEdges H B.base) ≤ componentBound 2 + componentBound (Fintype.card V - 5)`), or `univ` is a
good trace set (`¬ IsBadTraceSet H B.base univ`). -/
theorem dumbbell_or_good_of_k4MinusEdge_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H) (hxy : B.x ≠ B.y)
    (hk4m : ¬ k4MinusEdge.Embeds H) (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    #(traceEdges H B.base) ≤ componentBound 2 + componentBound (Fintype.card V - 5) ∨
      ¬ IsBadTraceSet H B.base (univ : Finset {v : V // v ∉ B.base}) := by
  classical
  let x₀ : {v : V // v ∉ B.base} := ⟨B.x, B.x_not_mem⟩
  let y₀ : {v : V // v ∉ B.base} := ⟨B.y, B.y_not_mem⟩
  have hxy_sub : x₀ ≠ y₀ := fun h ↦ hxy (congrArg Subtype.val h)
  by_cases hsurp_xy : (surplusGraph H B.base).Adj x₀ y₀
  · -- `{x₀, y₀}` is an isolated 2-vertex dumbbell (`#trace = 4 = componentBound 2`):
    left
    rcases xy_double_edge_isolated_of_k4MinusEdge_free B hxy hk4m hfree hsurp_xy.2 with
      ⟨_, hcard4, hiso_xy⟩
    set R := (univ : Finset {v : V // v ∉ B.base}) \ {x₀, y₀}
    have hdisj : Disjoint ({x₀, y₀} : Finset _) R := disjoint_sdiff_self_right
    have hunion : ({x₀, y₀} : Finset _) ∪ R = univ := union_sdiff_of_subset (subset_univ _)
    have hno_cross : ∀ u ∈ ({x₀, y₀} : Finset _), ∀ w ∈ R,
        ¬ (traceSimpleGraph H B.base).Adj u w := by
      intro u hu w hwR
      have hw_not : w ∉ ({x₀, y₀} : Finset _) := (mem_sdiff.mp hwR).2
      rcases mem_insert.mp hu with rfl | hu'
      · exact (hiso_xy w hw_not).1
      · rw [mem_singleton.mp hu']; exact (hiso_xy w hw_not).2
    have hRclosed : ∀ u ∈ R, ∀ w, (traceSimpleGraph H B.base).Adj u w → w ∈ R := by
      intro u huR w hadj
      exact mem_sdiff.mpr ⟨mem_univ w, fun hw_xy ↦ hno_cross w hw_xy u huR hadj.symm⟩
    have hR_bound : #(traceSubEdges H B.base R) ≤ componentBound #R :=
      card_traceSubEdges_le_componentBound_of_closed hRclosed fun C hC hCR ↦
        card_traceSubEdges_le_componentBound_of_subset_Z B hfree hC fun u hu ↦ by
          have hnot := (mem_sdiff.mp (hCR hu)).2
          simp only [mem_insert, mem_singleton, not_or] at hnot
          exact ⟨fun h ↦ hnot.1 (Subtype.ext h), fun h ↦ hnot.2 (Subtype.ext h)⟩
    have hsplit := card_traceSubEdges_union_of_no_cross_edge H B.base hdisj hno_cross
    rw [hunion, traceSubEdges_univ] at hsplit
    have huniv_card : #(univ : Finset {v : V // v ∉ B.base}) = Fintype.card V - 3 := by
      rw [card_traceVerts_univ, B.card_base]
    have hR_card : #R = Fintype.card V - 5 := by
      have hsum_card : 2 + #R = Fintype.card V - 3 := by
        rw [← huniv_card, ← hunion, card_union_of_disjoint hdisj, card_pair hxy_sub]
      omega
    rw [hsplit, hcard4, ← hR_card, componentBound_two]
    exact Nat.add_le_add_left hR_bound 4
  · -- `¬ (surplusGraph).Adj x₀ y₀`: show NO surplus block in `univ` is bad!
    right
    -- Key helper: for any `B'` with `B'.x ≠ B'.y`, any `z ∈ Z` with `2 ≤ edgeMult B'.x z` has
    -- `loopMult z = 0` and no `surplusGraph`-neighbor other than `x'`.
    have hx_star_leaf : ∀ (B' : BergeTriangle H), B'.x ≠ B'.y →
        ∀ (z : {v : V // v ∉ B'.base}), z.1 ≠ B'.x → z.1 ≠ B'.y →
        2 ≤ edgeMult H B'.base B'.x z.1 →
        loopMult H B'.base z.1 = 0 ∧
        ∀ (w : {v : V // v ∉ B'.base}), w.1 ≠ B'.x →
          ¬ (surplusGraph H B'.base).Adj z w := by
      intro B' hxy' z hzx hzy hm_xz
      have hm_zx : 2 ≤ edgeMult H B'.base z.1 B'.x := by rwa [edgeMult_comm]
      rcases multiedge_mem_Z_pair B' hfree z.2 hzx hzy B'.x_not_mem hzx hm_zx with
        ⟨i, hiB, j, hjB, hij, he_izx, he_jzx, hZz⟩
      have hlz0 : loopMult H B'.base z.1 = 0 := by
        by_contra hl_pos
        rcases card_pos.mp (Nat.pos_of_ne_zero hl_pos) with ⟨eL, heL⟩
        rcases (mem_traceLoops_iff z.2).mp heL with ⟨heLH, hzeL, hc2L⟩
        have hsub_ij : eL ∩ B'.base ⊆ {i, j} := by
          rw [← hZz]
          intro a ha
          exact mem_biUnion.mpr ⟨eL, mem_filter.mpr ⟨(mem_filter.mp heL).1, hzeL⟩, ha⟩
        have hi_eq : eL ∩ B'.base = {i, j} :=
          eq_of_subset_of_card_le hsub_ij (by rw [hc2L, card_pair hij])
        have heL_eq : eL = {i, j, z.1} := by
          rw [← sdiff_union_inter eL B'.base, (mem_filter.mp heL).2, hi_eq,
            finset_singleton_union_pair]
        exact hk4m (embeds_k4MinusEdge_of_four_verts (u₀ := i) (u₁ := z.1) (u₂ := j) (u₃ := B'.x)
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                or_false, not_or, not_false_eq_true, and_true]
              exact ⟨⟨fun h ↦ z.2 (h ▸ hiB), hij, fun h ↦ B'.x_not_mem (h ▸ hiB)⟩,
                ⟨fun h ↦ z.2 (h ▸ hjB), hzx⟩, fun h ↦ B'.x_not_mem (h ▸ hjB)⟩)
          (by rw [finset_triple_swap23]; exact heL_eq ▸ heLH)
          he_izx
          (by rw [finset_triple_swap12]; exact he_jzx))
      refine ⟨hlz0, fun w hwx hadj_zw ↦ ?_⟩
      have he_zw := mem_edges_of_multiedge_and_label_pair B' hfree z.2 hzx hzy w.2
        (fun h ↦ hadj_zw.1 (Subtype.ext h)) hij hZz hadj_zw.2
      rcases pair_mem_base_fin3 B' hiB hjB hij with ⟨idx₁, idx₂, hlt12, hpair_idx⟩
      have hxB' := B'.x_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxB'
      have hyB' := B'.y_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hyB'
      have hzB' := z.2
      simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hzB'
      have he_xz_idx : ∀ idx : Fin 3, idx = idx₁ ∨ idx = idx₂ →
          ({![B'.v₁, B'.v₂, B'.v₃] idx, B'.x, z.1} : Finset V) ∈ H.edges := by
        intro idx hidx
        have hm_ij : (![B'.v₁, B'.v₂, B'.v₃] idx) ∈ ({i, j} : Finset V) := by
          rw [← hpair_idx]; rcases hidx with rfl | rfl <;> simp
        rcases mem_insert.mp hm_ij with h_i | h_j
        · rw [h_i, finset_triple_swap23]; exact he_izx
        · rw [mem_singleton.mp h_j, finset_triple_swap23]; exact he_jzx
      by_cases hwy : w.1 = B'.y
      · -- `w.1 = B'.y`: lift `fin_xz_zy_double_bk4_or_k4m` on `Fin 6`!
        let f6 : Fin 6 → V := ![B'.v₁, B'.v₂, B'.v₃, B'.x, B'.y, z.1]
        have hf6 : Function.Injective f6 := by
          apply vec6_injective
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨B'.ne₁₂, B'.ne₁₃, hxB'.1.symm, hyB'.1.symm, hzB'.1.symm⟩,
            ⟨B'.ne₂₃, hxB'.2.1.symm, hyB'.2.1.symm, hzB'.2.1.symm⟩,
            ⟨hxB'.2.2.symm, hyB'.2.2.symm, hzB'.2.2.symm⟩,
            ⟨hxy', hzx.symm⟩, hzy.symm⟩
        have he_yz_idx : ∀ idx : Fin 3, idx = idx₁ ∨ idx = idx₂ →
            ({![B'.v₁, B'.v₂, B'.v₃] idx, B'.y, z.1} : Finset V) ∈ H.edges := by
          intro idx hidx
          have hm_ij : (![B'.v₁, B'.v₂, B'.v₃] idx) ∈ ({i, j} : Finset V) := by
            rw [← hpair_idx]; rcases hidx with rfl | rfl <;> simp
          rcases mem_insert.mp hm_ij with h_i | h_j
          · rw [h_i, ← hwy, finset_triple_swap23]; exact he_zw.1
          · rw [mem_singleton.mp h_j, ← hwy, finset_triple_swap23]; exact he_zw.2
        have hsub6 : ∀ t ∈ ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
            {⟨idx₁.1, by omega⟩, 3, 5}, {⟨idx₂.1, by omega⟩, 3, 5},
            {⟨idx₁.1, by omega⟩, 4, 5}, {⟨idx₂.1, by omega⟩, 4, 5} } :
            Finset (Finset (Fin 6))), t.image f6 ∈ H.edges := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [f6, image_insert, image_singleton] using B'.base_mem
          · simpa [f6, image_insert, image_singleton] using B'.left_loop_mem
          · simpa [f6, image_insert, image_singleton] using B'.right_loop_mem
          · have hq : ({⟨idx₁.1, by omega⟩, 3, 5} : Finset (Fin 6)).image f6 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₁, B'.x, z.1} := by
              fin_cases idx₁ <;> (ext u; simp [f6])
            rw [hq]; exact he_xz_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 3, 5} : Finset (Fin 6)).image f6 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₂, B'.x, z.1} := by
              fin_cases idx₂ <;> (ext u; simp [f6])
            rw [hq]; exact he_xz_idx idx₂ (Or.inr rfl)
          · have hq : ({⟨idx₁.1, by omega⟩, 4, 5} : Finset (Fin 6)).image f6 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₁, B'.y, z.1} := by
              fin_cases idx₁ <;> (ext u; simp [f6])
            rw [hq]; exact he_yz_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 4, 5} : Finset (Fin 6)).image f6 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₂, B'.y, z.1} := by
              fin_cases idx₂ <;> (ext u; simp [f6])
            rw [hq]; exact he_yz_idx idx₂ (Or.inr rfl)
        rcases fin_xz_zy_double_bk4_or_k4m idx₁ idx₂ hlt12 with hbk4 | hk4m_fin
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6 hsub6 hbk4)
        · exact hk4m (embeds_k4MinusEdge_of_hasFinK4MinusEdge hf6 hsub6 hk4m_fin)
      · -- `w ∈ Z`: lift `fin_xz_zz_double_bk4_or_k4m` on `Fin 7`!
        have hwB' := w.2
        simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hwB'
        let f7 : Fin 7 → V := ![B'.v₁, B'.v₂, B'.v₃, B'.x, B'.y, z.1, w.1]
        have hf7 : Function.Injective f7 := by
          apply vec7_injective
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨B'.ne₁₂, B'.ne₁₃, hxB'.1.symm, hyB'.1.symm, hzB'.1.symm, hwB'.1.symm⟩,
            ⟨B'.ne₂₃, hxB'.2.1.symm, hyB'.2.1.symm, hzB'.2.1.symm, hwB'.2.1.symm⟩,
            ⟨hxB'.2.2.symm, hyB'.2.2.symm, hzB'.2.2.symm, hwB'.2.2.symm⟩,
            ⟨hxy', hzx.symm, hwx.symm⟩, ⟨hzy.symm, Ne.symm hwy⟩,
            fun h ↦ hadj_zw.1 (Subtype.ext h)⟩
        have he_zw_idx : ∀ idx : Fin 3, idx = idx₁ ∨ idx = idx₂ →
            ({![B'.v₁, B'.v₂, B'.v₃] idx, z.1, w.1} : Finset V) ∈ H.edges := by
          intro idx hidx
          have hm_ij : (![B'.v₁, B'.v₂, B'.v₃] idx) ∈ ({i, j} : Finset V) := by
            rw [← hpair_idx]; rcases hidx with rfl | rfl <;> simp
          rcases mem_insert.mp hm_ij with h_i | h_j
          · rw [h_i]; exact he_zw.1
          · rw [mem_singleton.mp h_j]; exact he_zw.2
        have hsub7 : ∀ t ∈ ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 4},
            {⟨idx₁.1, by omega⟩, 3, 5}, {⟨idx₂.1, by omega⟩, 3, 5},
            {⟨idx₁.1, by omega⟩, 5, 6}, {⟨idx₂.1, by omega⟩, 5, 6} } :
            Finset (Finset (Fin 7))), t.image f7 ∈ H.edges := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [f7, image_insert, image_singleton] using B'.base_mem
          · simpa [f7, image_insert, image_singleton] using B'.left_loop_mem
          · simpa [f7, image_insert, image_singleton] using B'.right_loop_mem
          · have hq : ({⟨idx₁.1, by omega⟩, 3, 5} : Finset (Fin 7)).image f7 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₁, B'.x, z.1} := by
              fin_cases idx₁ <;> (ext u; simp [f7])
            rw [hq]; exact he_xz_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 3, 5} : Finset (Fin 7)).image f7 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₂, B'.x, z.1} := by
              fin_cases idx₂ <;> (ext u; simp [f7])
            rw [hq]; exact he_xz_idx idx₂ (Or.inr rfl)
          · have hq : ({⟨idx₁.1, by omega⟩, 5, 6} : Finset (Fin 7)).image f7 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₁, z.1, w.1} := by
              fin_cases idx₁ <;> (ext u; simp [f7])
            rw [hq]; exact he_zw_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 5, 6} : Finset (Fin 7)).image f7 =
                {![B'.v₁, B'.v₂, B'.v₃] idx₂, z.1, w.1} := by
              fin_cases idx₂ <;> (ext u; simp [f7])
            rw [hq]; exact he_zw_idx idx₂ (Or.inr rfl)
        rcases fin_xz_zz_double_bk4_or_k4m idx₁ idx₂ hlt12 with hbk4 | hk4m_fin
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 7 ≤ 9) hf7 hsub7 hbk4)
        · exact hk4m (embeds_k4MinusEdge_of_hasFinK4MinusEdge hf7 hsub7 hk4m_fin)
    -- Deduce that any surplus block containing the `x`-vertex of `B'` (when `¬ Adj x' y'`) is good!
    have hgood_block_of_mem_x : ∀ (B' : BergeTriangle H), B'.x ≠ B'.y →
        ¬ (surplusGraph H B'.base).Adj ⟨B'.x, B'.x_not_mem⟩ ⟨B'.y, B'.y_not_mem⟩ →
        ∀ Q : Finset {v : V // v ∉ B'.base},
        IsSurplusBlock H B'.base Q → ⟨B'.x, B'.x_not_mem⟩ ∈ Q →
        ¬ IsBadTraceSet H B'.base Q := by
      intro B' hxy' hnot_xy' Q hQblk hx'Q
      let c := (⟨B'.x, B'.x_not_mem⟩ : {v : V // v ∉ B'.base})
      set L := Q.filter (fun w ↦ (surplusGraph H B'.base).Adj c w)
      have hc_not_L : c ∉ L := fun h ↦ ((mem_filter.mp h).2).1 rfl
      have hL_Z : ∀ w ∈ L, w.1 ≠ B'.x ∧ w.1 ≠ B'.y := by
        intro w hwL
        have hadj := (mem_filter.mp hwL).2
        refine ⟨fun h ↦ hadj.1 (Subtype.ext h.symm), fun h ↦ hnot_xy' ?_⟩
        have heq_y : w = ⟨B'.y, B'.y_not_mem⟩ := Subtype.ext h
        rwa [← heq_y]
      have hQ_eq : Q = insert c L := by
        apply Subset.antisymm
        · intro w hwQ
          have hclosed_star : ∀ a ∈ insert c L,
              ∀ b, (surplusGraph H B'.base).Adj a b → b ∈ insert c L := by
            intro a ha b hadj
            rcases mem_insert.mp ha with rfl | haL
            · exact mem_insert_of_mem
                (mem_filter.mpr ⟨(hQblk.2 c hx'Q b).mp hadj.reachable, hadj⟩)
            · by_cases hbc : b = c
              · rw [hbc]; exact mem_insert_self c L
              · have haZ := hL_Z a haL
                have hleaf := hx_star_leaf B' hxy' a haZ.1 haZ.2 ((mem_filter.mp haL).2).2
                exact absurd hadj (hleaf.2 b (fun h ↦ hbc (Subtype.ext h)))
          exact mem_of_reachable_of_adj_closed hclosed_star (mem_insert_self c L)
            ((hQblk.2 c hx'Q w).mpr hwQ)
        · exact insert_subset_iff.mpr ⟨hx'Q, filter_subset _ Q⟩
      have hl_c : loopMult H B'.base c.1 = 1 := loopMult_x_eq_one_of_k4MinusEdge_free B' hk4m
      have hloops_sum : ∑ u ∈ Q, loopMult H B'.base u.1 = 1 := by
        rw [hQ_eq, sum_insert hc_not_L, hl_c, sum_eq_zero, add_zero]
        intro w hwL
        have hwZ := hL_Z w hwL
        exact (hx_star_leaf B' hxy' w hwZ.1 hwZ.2 ((mem_filter.mp hwL).2).2).1
      have hpairs_le :
          ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B'.base p - 1) ≤ #L := by
        set Ppos := (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
          (fun p ↦ 0 < edgeMultSym2 H B'.base p - 1)
        have hsub_img : Ppos ⊆ L.image (fun w ↦ s(c, w)) := by
          intro p hp
          rcases mem_filter.mp hp with ⟨hp_nd, hpos_p⟩
          refine Sym2.ind (fun a b hp_nd' hpos_p' ↦ ?_) p hp_nd hpos_p
          rcases mem_filter.mp hp_nd' with ⟨habQ, hab_ne⟩
          have hne_ab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab_ne
          simp only [edgeMultSym2_mk, hne_ab, ↓reduceIte] at hpos_p'
          have hadj_ab : (surplusGraph H B'.base).Adj a b := ⟨hne_ab, by omega⟩
          have ha_mem : a ∈ insert c L := hQ_eq ▸ (mem_sym2_iff.mp habQ) a (Sym2.mem_mk_left a b)
          have hb_mem : b ∈ insert c L := hQ_eq ▸ (mem_sym2_iff.mp habQ) b (Sym2.mem_mk_right a b)
          rcases mem_insert.mp ha_mem with rfl | haL
          · rcases mem_insert.mp hb_mem with rfl | hbL
            · exact absurd rfl hne_ab
            · exact mem_image.mpr ⟨b, hbL, rfl⟩
          · by_cases hbc : b = c
            · rw [hbc, Sym2.eq_swap]; exact mem_image.mpr ⟨a, haL, rfl⟩
            · have haZ := hL_Z a haL
              have hleaf := hx_star_leaf B' hxy' a haZ.1 haZ.2 ((mem_filter.mp haL).2).2
              exact absurd hadj_ab (hleaf.2 b (fun h ↦ hbc (Subtype.ext h)))
        have hle1_all : ∀ p ∈ Ppos, edgeMultSym2 H B'.base p - 1 ≤ 1 := by
          intro p hp
          rcases mem_filter.mp hp with ⟨hp_nd, _⟩
          have hp_img := hsub_img hp
          rcases mem_image.mp hp_img with ⟨w, hwL, rfl⟩
          have hwZ := hL_Z w hwL
          have hcw_ne : c ≠ w := fun h ↦ hc_not_L (h ▸ hwL)
          have hm2 := (mult_le_two_at_Z B' hfree w.2 hwZ.1 hwZ.2).2 c.1 c.2
            (fun h ↦ hcw_ne (Subtype.ext h.symm))
          rw [edgeMult_comm] at hm2
          simp only [edgeMultSym2_mk, hcw_ne, ↓reduceIte]
          omega
        have hsum_eq : ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B'.base p - 1) =
            ∑ p ∈ Ppos, (edgeMultSym2 H B'.base p - 1) := by
          rw [← sum_filter_add_sum_filter_not (Q.sym2.filter (fun p ↦ ¬ p.IsDiag))
            (fun p ↦ 0 < edgeMultSym2 H B'.base p - 1)]
          have hzero : ∑ p ∈ (Q.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
              (fun p ↦ ¬ 0 < edgeMultSym2 H B'.base p - 1),
              (edgeMultSym2 H B'.base p - 1) = 0 :=
            sum_eq_zero fun p hp ↦ by have := (mem_filter.mp hp).2; omega
          rw [hzero, add_zero]
        calc ∑ p ∈ Q.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B'.base p - 1)
            = ∑ p ∈ Ppos, (edgeMultSym2 H B'.base p - 1) := hsum_eq
          _ ≤ ∑ _p ∈ Ppos, 1 := sum_le_sum fun p hp ↦ hle1_all p hp
          _ = #Ppos := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ #(L.image (fun w ↦ s(c, w))) := card_le_card hsub_img
          _ ≤ #L := card_image_le
      have hQ_card : #Q = 1 + #L := by rw [hQ_eq, card_insert_of_notMem hc_not_L, add_comm]
      rw [isBadTraceSet_iff, not_lt, traceSurplus_def, hloops_sum]
      omega
    -- Therefore `univ` is good (`¬ IsBadTraceSet H B.base univ`)!
    have hgood_univ : ¬ IsBadTraceSet H B.base (univ : Finset {v : V // v ∉ B.base}) := by
      intro hbad_u
      rcases exists_bad_surplusBlock_of_isBadTraceSet (fun _ _ _ _ ↦ mem_univ _) hbad_u with
        ⟨Q, hQblk, _, hQbad⟩
      by_cases hxQ : x₀ ∈ Q
      · exact hgood_block_of_mem_x B hxy hsurp_xy Q hQblk hxQ hQbad
      · by_cases hyQ : y₀ ∈ Q
        · -- Map `Q` along `{v // v ∉ B.base} ≃ {v // v ∉ B.symm.base}`!
          let eSymm : {v : V // v ∉ B.base} ≃ {v : V // v ∉ B.symm.base} :=
            { toFun := fun u ↦ ⟨u.1, by rw [BergeTriangle.symm_base]; exact u.2⟩
              invFun := fun u ↦ ⟨u.1, by rw [← BergeTriangle.symm_base]; exact u.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          set Q' := Q.map eSymm.toEmbedding
          have hnot_yx : ¬ (surplusGraph H B.symm.base).Adj
              ⟨B.symm.x, B.symm.x_not_mem⟩ ⟨B.symm.y, B.symm.y_not_mem⟩ := by
            intro hadj
            apply hsurp_xy
            refine ⟨hxy_sub, ?_⟩
            have hm : 2 ≤ edgeMult H B.base B.y B.x := by
              rw [← BergeTriangle.symm_base]; exact hadj.2
            rwa [edgeMult_comm] at hm
          have hadj_iff : ∀ a b : {v : V // v ∉ B.base},
              (surplusGraph H B.symm.base).Adj (eSymm a) (eSymm b) ↔
              (surplusGraph H B.base).Adj a b := by
            intro a b
            simp only [surplusGraph_adj, ne_eq, eSymm.injective.eq_iff]
            refine and_congr_right fun _ ↦ ?_
            simp [eSymm, BergeTriangle.symm_base]
          have hreach_iff : ∀ a b : {v : V // v ∉ B.base},
              (surplusGraph H B.symm.base).Reachable (eSymm a) (eSymm b) ↔
              (surplusGraph H B.base).Reachable a b := by
            intro a b
            constructor
            · rintro ⟨p⟩
              have htr : ∀ {u' w'}, (surplusGraph H B.symm.base).Walk u' w' →
                  (surplusGraph H B.base).Reachable (eSymm.symm u') (eSymm.symm w') := by
                intro u' w' pw
                induction pw with
                | nil => exact SimpleGraph.Reachable.refl _
                | cons hadj _ ih =>
                  have hadj0 : (surplusGraph H B.base).Adj (eSymm.symm _) (eSymm.symm _) :=
                    (hadj_iff _ _).mp (by simpa using hadj)
                  exact hadj0.reachable.trans ih
              simpa using htr p
            · rintro ⟨p⟩
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | cons hadj _ ih => exact ((hadj_iff _ _).mpr hadj).reachable.trans ih
          have hQ'blk : IsSurplusBlock H B.symm.base Q' := by
            rcases hQblk.1 with ⟨u₀, hu₀⟩
            refine ⟨⟨eSymm u₀, mem_map_of_mem _ hu₀⟩, fun u hu w ↦ ?_⟩
            rcases mem_map.mp hu with ⟨a, haQ, rfl⟩
            obtain ⟨b, rfl⟩ : ∃ b, eSymm b = w := ⟨eSymm.symm w, eSymm.apply_symm_apply w⟩
            change (surplusGraph H B.symm.base).Reachable (eSymm a) (eSymm b) ↔ eSymm b ∈ Q'
            rw [hreach_iff, hQblk.2 a haQ b]
            refine ⟨fun hbQ ↦ mem_map_of_mem _ hbQ, fun hmem ↦ ?_⟩
            rcases mem_map.mp hmem with ⟨b', hb'Q, hb'eq⟩
            exact (eSymm.injective hb'eq) ▸ hb'Q
          have hy'Q' : ⟨B.symm.x, B.symm.x_not_mem⟩ ∈ Q' :=
            mem_map.mpr ⟨y₀, hyQ, rfl⟩
          have hQ'surp : traceSurplus H B.symm.base Q' = traceSurplus H B.base Q := by
            rw [traceSurplus_def, traceSurplus_def, sum_map]
            congr 1
            · refine sum_congr rfl fun u _ ↦ ?_
              simp [eSymm, BergeTriangle.symm_base]
            · symm
              refine sum_bij (fun p _ ↦ Sym2.map eSymm p) ?_ ?_ ?_ ?_
              · intro p hp
                refine Sym2.ind (fun a b hp' ↦ ?_) p hp
                rcases mem_filter.mp hp' with ⟨habQ, hnd_p⟩
                have hne_ab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd_p
                simp only [Sym2.map_mk, mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff,
                  eSymm.injective.ne hne_ab, not_false_eq_true, and_true]
                intro z hz
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact mem_map_of_mem _ ((mem_sym2_iff.mp habQ) a (Sym2.mem_mk_left a b))
                · exact mem_map_of_mem _ ((mem_sym2_iff.mp habQ) b (Sym2.mem_mk_right a b))
              · intro p₁ _ p₂ _ hEq
                exact Sym2.map.injective eSymm.injective hEq
              · intro p' hp'
                refine Sym2.ind (fun a' b' hp'' ↦ ?_) p' hp'
                rcases mem_filter.mp hp'' with ⟨habQ', hnd_p'⟩
                have hne' : a' ≠ b' := by simpa [Sym2.mk_isDiag_iff] using hnd_p'
                rcases mem_map.mp ((mem_sym2_iff.mp habQ') a' (Sym2.mem_mk_left a' b')) with
                  ⟨a, haQ, rfl⟩
                rcases mem_map.mp ((mem_sym2_iff.mp habQ') b' (Sym2.mem_mk_right _ b')) with
                  ⟨b, hbQ, rfl⟩
                have hne_ab : a ≠ b := fun h ↦ hne' (congrArg eSymm h)
                refine ⟨s(a, b), mem_filter.mpr ⟨mem_sym2_iff.mpr fun z hz ↦ ?_,
                  by simp [hne_ab]⟩, rfl⟩
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
              · intro p hp
                refine Sym2.ind (fun a b _ ↦ ?_) p hp
                by_cases hab : a = b
                · subst hab; simp
                · have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
                  simp [edgeMultSym2_mk, hab, hab_val, eSymm, BergeTriangle.symm_base]
          have hQ'bad : IsBadTraceSet H B.symm.base Q' := by
            rw [isBadTraceSet_iff, card_map, hQ'surp]
            exact hQbad
          exact hgood_block_of_mem_x B.symm hxy.symm hnot_yx Q' hQ'blk hy'Q' hQ'bad
        · -- `Q ⊆ Z`: any bad surplus block in `Z` embeds `k4MinusEdge`, contradicting `hk4m`!
          have hQZ : ∀ u ∈ Q, u.1 ≠ B.x ∧ u.1 ≠ B.y := fun u hu ↦
            ⟨fun h ↦ hxQ ((Subtype.ext h : u = x₀) ▸ hu),
             fun h ↦ hyQ ((Subtype.ext h : u = y₀) ▸ hu)⟩
          exact hk4m (bad_surplusBlock_in_Z_structure B hfree hQblk hQZ hQbad).2.2.2
    exact hgood_univ

/-- **Subclaim 4 of Lemma 8 (`main.tex:300–320`)**: if `H` is $(K_4^3 - e)$-free
(`¬ k4MinusEdge.Embeds H`), `¬ ContainsBoundedBergeK4 H 9`, `6 ≤ Fintype.card V`, and
`(tightPath 3 5).Embeds H`, then there exists `A ∈ H.edges` with
`#(traceEdges H A) ≤ traceBound (Fintype.card V - 3)`. -/
theorem exists_base_traceEdges_le_of_k4MinusEdge_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 6 ≤ Fintype.card V)
    (hk4m : ¬ k4MinusEdge.Embeds H) (hfree : ¬ ContainsBoundedBergeK4 H 9)
    (hp5 : (tightPath 3 5).Embeds H) :
    ∃ A ∈ H.edges, #(traceEdges H A) ≤ traceBound (Fintype.card V - 3) := by
  rcases BergeTriangle.exists_of_tightPath hp5 with ⟨B, hxy⟩
  refine ⟨B.base, B.base_mem, ?_⟩
  rcases dumbbell_or_good_of_k4MinusEdge_free B hxy hk4m hfree with hsplit | hgood
  · calc #(traceEdges H B.base)
        ≤ componentBound 2 + componentBound (Fintype.card V - 5) := hsplit
      _ ≤ componentBound (2 + (Fintype.card V - 5)) := componentBound_add_le _ _
      _ = traceBound (Fintype.card V - 3) := by
          have h2 : 2 + (Fintype.card V - 5) = Fintype.card V - 3 := by omega
          rw [h2, componentBound_eq_traceBound (by omega)]
  · have hbound := card_traceSubEdges_le_traceBound_of_good B.card_base hfree hgood
    rwa [traceSubEdges_univ, card_traceVerts_univ, B.card_base] at hbound

end Subclaim4


end Papers.arxiv_1807_11211
