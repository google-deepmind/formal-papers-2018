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

public import Papers.arxiv_1807_11211.K4MinusEdgeFree

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Subclaim 3 and Master Trace Bound (`arXiv:1807.11211v1`)

Formalizes the repaired Subclaim 3 (`main.tex:285–295`) and the Master Trace Bound from Section 2
of András Gyárfás, *The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`):

1. **Repaired Subclaim 3 (`exists_base_traceEdges_le_of_k4MinusEdge_without_k4`)**: when `H`
   contains $K_4^3 - e$ and is $K_4^3$-free (`¬ completeTripleFour.Embeds H`,
   `¬ ContainsBoundedBergeK4 H 9`), every connected component `C` of $G_H(B.\text{base})$ satisfies
   `#(traceSubEdges H B.base C) ≤ componentBound #C`, combining $s(C_x) \le |C_x| + 1$ with
   Mathlib's Turán graph characterization `isTuranMaximal_iff_nonempty_iso_turanGraph` when
   $|E(G^*[C_x])| = \lfloor |C_x|^2 / 3 \rfloor$.
2. **Master Trace Bound (`exists_base_traceEdges_le_traceBound`)**: for every triple system `H` on
   $n \ge 7$ vertices with `#H.edges ≥ f(n) + 1` and `¬ ContainsBoundedBergeK4 H 9`, there exists
   `A ∈ H.edges` with `#(traceEdges H A) ≤ traceBound (n - 3)`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Repaired Subclaim 3 (`main.tex:285–295`): $K_4^3 - e$ Present and $K_4^3$-Free -/

section Subclaim3

private lemma fin_xz_double_extra_loop_bergeK4 (i j a b : Fin 3) (hij : i < j) (hab : a < b) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨i.1, by omega⟩, 3, 4}, {⟨j.1, by omega⟩, 3, 4},
      {⟨a.1, by omega⟩, ⟨b.1, by omega⟩, 4} } : Finset (Finset (Fin 5))) := by
  rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin3_lt_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma fin_xz_double_extra_edge_bergeK4 (i j l : Fin 3) (hij : i < j) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨i.1, by omega⟩, 3, 4}, {⟨j.1, by omega⟩, 3, 4},
      {⟨l.1, by omega⟩, 4, 5} } : Finset (Finset (Fin 6))) := by
  rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (fin_cases l <;> decide)

private lemma fin_triangle_at_x_loop01_bergeK4 (l₁ l₂ l₃ : Fin 3) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨l₁.1, by omega⟩, 3, 4}, {⟨l₂.1, by omega⟩, 3, 5},
      {⟨l₃.1, by omega⟩, 4, 5}, {0, 1, 4} } : Finset (Finset (Fin 6))) := by
  fin_cases l₁ <;> fin_cases l₂ <;>
    (fin_cases l₃ <;> decide)

private lemma fin_triangle_at_x_loop02_bergeK4 (l₁ l₂ l₃ : Fin 3) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨l₁.1, by omega⟩, 3, 4}, {⟨l₂.1, by omega⟩, 3, 5},
      {⟨l₃.1, by omega⟩, 4, 5}, {0, 2, 4} } : Finset (Finset (Fin 6))) := by
  fin_cases l₁ <;> fin_cases l₂ <;>
    (fin_cases l₃ <;> decide)

private lemma fin_triangle_at_x_loop12_bergeK4 (l₁ l₂ l₃ : Fin 3) :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨l₁.1, by omega⟩, 3, 4}, {⟨l₂.1, by omega⟩, 3, 5},
      {⟨l₃.1, by omega⟩, 4, 5}, {1, 2, 4} } : Finset (Finset (Fin 6))) := by
  fin_cases l₁ <;> fin_cases l₂ <;>
    (fin_cases l₃ <;> decide)

/-- In `turanGraph m 3` for `3 ≤ m`, every vertex `i : Fin m` lies in a triangle `i - j - k - i`
(and in particular has at least two distinct neighbors `j, k`). -/
theorem turanGraph_three_exists_triangle {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∃ j k : Fin m, j ≠ k ∧
      (SimpleGraph.turanGraph m 3).Adj i j ∧
      (SimpleGraph.turanGraph m 3).Adj i k ∧
      (SimpleGraph.turanGraph m 3).Adj j k := by
  have hmod : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun h ↦ by injection h with h'; omega, ?_, ?_, ?_⟩ <;>
      (rw [SimpleGraph.turanGraph_adj]; dsimp; omega)
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h ↦ by injection h with h'; omega, ?_, ?_, ?_⟩ <;>
      (rw [SimpleGraph.turanGraph_adj]; dsimp; omega)
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by injection h with h'; omega, ?_, ?_, ?_⟩ <;>
      (rw [SimpleGraph.turanGraph_adj]; dsimp; omega)

/-- When `B.x = B.y` and `¬ completeTripleFour.Embeds H`, `loopMult H B.base B.x = 2`. -/
theorem loopMult_x_eq_two_of_completeTripleFour_free {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H) (hxy : B.x = B.y)
    (hk4_free : ¬ completeTripleFour.Embeds H) :
    loopMult H B.base B.x = 2 := by
  have he12x : ({B.v₁, B.v₂, B.x} : Finset V) ∈ traceLoops H B.base B.x := by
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
        have h1 := card_le_card hxs
        rw [H.edge_card _ B.left_loop_mem] at hc
        rw [card_singleton] at h1
        rw [card_pair B.ne₁₂]
        omega
    change #({B.v₁, B.v₂, B.x} ∩ B.base) = 2
    rw [hi, card_pair B.ne₁₂]
  have he23x_H : ({B.v₂, B.v₃, B.x} : Finset V) ∈ H.edges := hxy ▸ B.right_loop_mem
  have he23x : ({B.v₂, B.v₃, B.x} : Finset V) ∈ traceLoops H B.base B.x := by
    refine (mem_traceLoops_iff B.x_not_mem).mpr ⟨he23x_H, by simp, ?_⟩
    have hi : ({B.v₂, B.v₃, B.x} : Finset V) ∩ B.base = {B.v₂, B.v₃} := by
      apply (eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
        · rw [mem_singleton.mp hu']; exact mem_inter.mpr ⟨by simp, by simp [BergeTriangle.base_def]⟩
      · have hc := card_sdiff_add_card_inter ({B.v₂, B.v₃, B.x} : Finset V) B.base
        have hxs : ({B.x} : Finset V) ⊆ ({B.v₂, B.v₃, B.x} : Finset V) \ B.base :=
          singleton_subset_iff.mpr (mem_sdiff.mpr ⟨by simp, B.x_not_mem⟩)
        have h1 := card_le_card hxs
        rw [H.edge_card _ he23x_H] at hc
        rw [card_singleton] at h1
        rw [card_pair B.ne₂₃]
        omega
    change #({B.v₂, B.v₃, B.x} ∩ B.base) = 2
    rw [hi, card_pair B.ne₂₃]
  have hne_loops : ({B.v₁, B.v₂, B.x} : Finset V) ≠ {B.v₂, B.v₃, B.x} := fun h ↦ by
    have hm : B.v₁ ∈ ({B.v₂, B.v₃, B.x} : Finset V) := by rw [← h]; simp
    rcases mem_insert.mp hm with h1 | hm'
    · exact B.ne₁₂ h1
    · rcases mem_insert.mp hm' with h2 | hm''
      · exact B.ne₁₃ h2
      · exact B.x_not_mem (by rw [← mem_singleton.mp hm'']; simp)
  have hge2 : 2 ≤ loopMult H B.base B.x := by
    have hsub : ({ {B.v₁, B.v₂, B.x}, {B.v₂, B.v₃, B.x} } : Finset (Finset V)) ⊆
        traceLoops H B.base B.x := by
      intro e he; rcases mem_insert.mp he with rfl | he'
      · exact he12x
      · rw [mem_singleton.mp he']; exact he23x
    exact (card_pair hne_loops) ▸ card_le_card hsub
  -- Cannot be `≥ 3`, else `{v₁, v₃, x} ∈ H.edges` as well, embedding `completeTripleFour`!
  by_contra hne2
  have hge3 : 3 ≤ #(traceLoops H B.base B.x) := by change 3 ≤ loopMult H B.base B.x; omega
  have hinj : ∀ e₁ ∈ traceLoops H B.base B.x, ∀ e₂ ∈ traceLoops H B.base B.x,
      traceEdgeLabel B.base e₁ = traceEdgeLabel B.base e₂ → e₁ = e₂ :=
    fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_traceLoops h1 h2 hEq
  have hsub2 : (traceLoops H B.base B.x).image (traceEdgeLabel B.base) ⊆
      B.base.powersetCard 2 := by
    intro L hL
    rcases mem_image.mp hL with ⟨e, he, rfl⟩
    exact mem_powersetCard.mpr ⟨inter_subset_right, ((mem_traceLoops_iff B.x_not_mem).mp he).2.2⟩
  have hp3 : #(B.base.powersetCard 2) = 3 := by rw [card_powersetCard, B.card_base]; decide
  have himg_eq : (traceLoops H B.base B.x).image (traceEdgeLabel B.base) =
      B.base.powersetCard 2 :=
    eq_of_subset_of_card_le hsub2 (by rw [card_image_of_injOn hinj, hp3]; exact hge3)
  have hm13 : ({B.v₁, B.v₃} : Finset V) ∈ (traceLoops H B.base B.x).image
      (traceEdgeLabel B.base) := by
    rw [himg_eq]
    refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, card_pair B.ne₁₃⟩
    rcases mem_insert.mp hu with rfl | hu'
    · simp [BergeTriangle.base_def]
    · rw [mem_singleton.mp hu']; simp [BergeTriangle.base_def]
  rcases mem_image.mp hm13 with ⟨e13, he13L, hl13⟩
  have he13_H : ({B.v₁, B.v₃, B.x} : Finset V) ∈ H.edges := by
    have hl13' : e13 ∩ B.base = {B.v₁, B.v₃} := hl13
    have heq : e13 = {B.v₁, B.v₃, B.x} := by
      rw [← sdiff_union_inter e13 B.base, (mem_filter.mp he13L).2, hl13',
        finset_singleton_union_pair]
    exact heq ▸ ((mem_traceLoops_iff B.x_not_mem).mp he13L).1
  apply hk4_free
  let g4 : Fin 4 → V := ![B.v₁, B.v₂, B.v₃, B.x]
  have hxB := B.x_not_mem; simp only [mem_insert, mem_singleton, not_or] at hxB
  have hg4 : Function.Injective g4 := by
    have h12 := B.ne₁₂; have h13 := B.ne₁₃; have h23 := B.ne₂₃
    have hx1 := hxB.1; have hx2 := hxB.2.1; have hx3 := hxB.2.2
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g4]
  refine embeds_iff.mpr ⟨g4, isEmbed_iff.mpr ⟨hg4, isHom_iff.mpr fun t ht ↦ ?_⟩⟩
  rw [completeTripleFour_def, mem_edges_complete] at ht
  have ht_cases : t = {0, 1, 2} ∨ t = {0, 1, 3} ∨ t = {0, 2, 3} ∨ t = {1, 2, 3} := by
    revert ht; revert t; decide
  rcases ht_cases with rfl | rfl | rfl | rfl
  · simpa [g4, image_insert, image_singleton] using B.base_mem
  · simpa [g4, image_insert, image_singleton] using B.left_loop_mem
  · simpa [g4, image_insert, image_singleton] using he13_H
  · simpa [g4, image_insert, image_singleton] using he23x_H

/-- **Double-edge leaf lemma at `x` (`main.tex:289–290`)**: when `B.x = B.y` and `z ∈ Z` satisfies
`2 ≤ edgeMult H B.base B.x z`, `z` has `loopMult H B.base z = 0` and `x₀` is its unique neighbor in
`traceSimpleGraph H B.base`. -/
theorem double_edge_at_x_leaf {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) (hxy : B.x = B.y) (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z : {v : V // v ∉ B.base}} (hzx : z.1 ≠ B.x)
    (hm_xz : 2 ≤ edgeMult H B.base B.x z.1) :
    loopMult H B.base z.1 = 0 ∧
      ∀ w : {v : V // v ∉ B.base}, w.1 ≠ B.x →
        ¬ (traceSimpleGraph H B.base).Adj z w := by
  have hzy : z.1 ≠ B.y := hxy ▸ hzx
  have hm_zx : 2 ≤ edgeMult H B.base z.1 B.x := by rwa [edgeMult_comm]
  rcases multiedge_mem_Z_pair B hfree z.2 hzx hzy B.x_not_mem hzx hm_zx with
    ⟨i, hiB, j, hjB, hij, he_izx, he_jzx, _⟩
  rcases pair_mem_base_fin3 B hiB hjB hij with ⟨idx₁, idx₂, hlt12, hpair_idx⟩
  have he23x : ({B.v₂, B.v₃, B.x} : Finset V) ∈ H.edges := hxy ▸ B.right_loop_mem
  have hxB := B.x_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxB
  have hzB := z.2
  simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hzB
  have he_xz_idx : ∀ idx : Fin 3, idx = idx₁ ∨ idx = idx₂ →
      ({![B.v₁, B.v₂, B.v₃] idx, B.x, z.1} : Finset V) ∈ H.edges := by
    intro idx hidx
    have hm_ij : (![B.v₁, B.v₂, B.v₃] idx) ∈ ({i, j} : Finset V) := by
      rw [← hpair_idx]; rcases hidx with rfl | rfl <;> simp
    rcases mem_insert.mp hm_ij with h_i | h_j
    · rw [h_i, finset_triple_swap23]; exact he_izx
    · rw [mem_singleton.mp h_j, finset_triple_swap23]; exact he_jzx
  refine ⟨?_, fun w hwx hadj_zw ↦ ?_⟩
  · by_contra hl_pos
    rcases card_pos.mp (Nat.pos_of_ne_zero hl_pos) with ⟨eL, heL⟩
    rcases (mem_traceLoops_iff z.2).mp heL with ⟨heLH, _, hc2L⟩
    rcases card_eq_two.mp hc2L with ⟨a, b, hab, hab_eq_raw⟩
    have hab_eq : eL ∩ B.base = {a, b} := hab_eq_raw
    have haB : a ∈ B.base := (mem_inter.mp (hab_eq ▸ mem_insert_self a {b})).2
    have hbB : b ∈ B.base :=
      (mem_inter.mp (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have heL_form : eL = {a, b, z.1} := by
      rw [← sdiff_union_inter eL B.base, (mem_filter.mp heL).2, hab_eq,
        finset_singleton_union_pair]
    rcases pair_mem_base_fin3 B haB hbB hab with ⟨a_idx, b_idx, hab_lt, hab_pair⟩
    let f5 : Fin 5 → V := ![B.v₁, B.v₂, B.v₃, B.x, z.1]
    have hf5 : Function.Injective f5 := by
      apply vec5_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨B.ne₁₂, B.ne₁₃, hxB.1.symm, hzB.1.symm⟩,
        ⟨B.ne₂₃, hxB.2.1.symm, hzB.2.1.symm⟩, ⟨hxB.2.2.symm, hzB.2.2.symm⟩, hzx.symm⟩
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [f5, image_insert, image_singleton] using B.base_mem
          · simpa [f5, image_insert, image_singleton] using B.left_loop_mem
          · simpa [f5, image_insert, image_singleton] using he23x
          · have hq : ({⟨idx₁.1, by omega⟩, 3, 4} : Finset (Fin 5)).image f5 =
                {![B.v₁, B.v₂, B.v₃] idx₁, B.x, z.1} := by
              fin_cases idx₁ <;> simp [f5, image_insert, image_singleton]
            rw [hq]; exact he_xz_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 3, 4} : Finset (Fin 5)).image f5 =
                {![B.v₁, B.v₂, B.v₃] idx₂, B.x, z.1} := by
              fin_cases idx₂ <;> simp [f5, image_insert, image_singleton]
            rw [hq]; exact he_xz_idx idx₂ (Or.inr rfl)
          · have hq : ({⟨a_idx.1, by omega⟩, ⟨b_idx.1, by omega⟩, 4} : Finset (Fin 5)).image f5 =
                eL := by
              rw [heL_form, ← finset_singleton_union_pair z.1 a b, ← hab_pair,
                finset_singleton_union_pair]
              rcases fin3_lt_cases hab_lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [f5, image_insert, image_singleton]
            rw [hq]; exact heLH)
      (fin_xz_double_extra_loop_bergeK4 idx₁ idx₂ a_idx b_idx hlt12 hab_lt))
  · rcases traceSimpleGraph_adj_iff_exists.mp hadj_zw with ⟨hzw_sub, e_zw, he_zwH, hz_e, hw_e, hc1⟩
    rcases card_eq_one.mp hc1 with ⟨l, hl_eq_raw⟩
    have hl_eq : e_zw ∩ B.base = {l} := hl_eq_raw
    have hlB : l ∈ B.base := (mem_inter.mp (hl_eq ▸ mem_singleton_self l)).2
    have he_zw_form := trace_pair_edge_eq he_zwH z.2 w.2 (fun h ↦ hzw_sub (Subtype.ext h))
      hz_e hw_e hl_eq
    rcases mem_base_fin3 B hlB with ⟨l_idx, hl_idx⟩
    have hwB := w.2
    simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hwB
    let f6 : Fin 6 → V := ![B.v₁, B.v₂, B.v₃, B.x, z.1, w.1]
    have hf6 : Function.Injective f6 := by
      apply vec6_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨B.ne₁₂, B.ne₁₃, hxB.1.symm, hzB.1.symm, hwB.1.symm⟩,
        ⟨B.ne₂₃, hxB.2.1.symm, hzB.2.1.symm, hwB.2.1.symm⟩,
        ⟨hxB.2.2.symm, hzB.2.2.symm, hwB.2.2.symm⟩,
        ⟨hzx.symm, hwx.symm⟩, fun h ↦ hzw_sub (Subtype.ext h)⟩
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa [f6, image_insert, image_singleton] using B.base_mem
          · simpa [f6, image_insert, image_singleton] using B.left_loop_mem
          · simpa [f6, image_insert, image_singleton] using he23x
          · have hq : ({⟨idx₁.1, by omega⟩, 3, 4} : Finset (Fin 6)).image f6 =
                {![B.v₁, B.v₂, B.v₃] idx₁, B.x, z.1} := by
              fin_cases idx₁ <;> simp [f6, image_insert, image_singleton]
            rw [hq]; exact he_xz_idx idx₁ (Or.inl rfl)
          · have hq : ({⟨idx₂.1, by omega⟩, 3, 4} : Finset (Fin 6)).image f6 =
                {![B.v₁, B.v₂, B.v₃] idx₂, B.x, z.1} := by
              fin_cases idx₂ <;> simp [f6, image_insert, image_singleton]
            rw [hq]; exact he_xz_idx idx₂ (Or.inr rfl)
          · have hq : ({⟨l_idx.1, by omega⟩, 4, 5} : Finset (Fin 6)).image f6 = e_zw := by
              rw [he_zw_form, ← hl_idx]
              fin_cases l_idx <;> simp [f6, image_insert, image_singleton]
            rw [hq]; exact he_zwH)
      (fin_xz_double_extra_edge_bergeK4 idx₁ idx₂ l_idx hlt12))

/-- **Triangle-at-`x` no-loop lemma**: when `B.x = B.y` and `x₀ - z₁ - z₂ - x₀` is a triangle in
`traceSimpleGraph H B.base`, `loopMult H B.base z₁.1 = 0`. -/
theorem loopMult_eq_zero_of_triangle_at_x {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H) (hxy : B.x = B.y)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z₁ z₂ : {v : V // v ∉ B.base}}
    (hadj_xz1 : (traceSimpleGraph H B.base).Adj ⟨B.x, B.x_not_mem⟩ z₁)
    (hadj_xz2 : (traceSimpleGraph H B.base).Adj ⟨B.x, B.x_not_mem⟩ z₂)
    (hadj_12 : (traceSimpleGraph H B.base).Adj z₁ z₂) :
    loopMult H B.base z₁.1 = 0 := by
  by_contra hl_pos
  rcases card_pos.mp (Nat.pos_of_ne_zero hl_pos) with ⟨eL, heL⟩
  rcases (mem_traceLoops_iff z₁.2).mp heL with ⟨heLH, _, hc2L⟩
  rcases card_eq_two.mp hc2L with ⟨a, b, hab, hab_eq_raw⟩
  have hab_eq : eL ∩ B.base = {a, b} := hab_eq_raw
  have haB : a ∈ B.base := (mem_inter.mp (hab_eq ▸ mem_insert_self a {b})).2
  have hbB : b ∈ B.base :=
    (mem_inter.mp (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))).2
  have heL_form : eL = {z₁.1} ∪ {a, b} := by
    rw [← sdiff_union_inter eL B.base, (mem_filter.mp heL).2, hab_eq]
  rcases pair_mem_base_fin3 B haB hbB hab with ⟨a_idx, b_idx, hab_lt, hab_pair⟩
  rcases traceSimpleGraph_adj_iff_exists.mp hadj_xz1 with ⟨hxz1, e₁, he1H, hx1, hz1_1, hc1_1⟩
  rcases traceSimpleGraph_adj_iff_exists.mp hadj_xz2 with ⟨hxz2, e₂, he2H, hx2, hz2_2, hc1_2⟩
  rcases traceSimpleGraph_adj_iff_exists.mp hadj_12 with ⟨hz12, e₃, he3H, hz1_3, hz2_3, hc1_3⟩
  rcases card_eq_one.mp hc1_1 with ⟨p₁, hp1_eq_raw⟩
  rcases card_eq_one.mp hc1_2 with ⟨p₂, hp2_eq_raw⟩
  rcases card_eq_one.mp hc1_3 with ⟨p₃, hp3_eq_raw⟩
  have hp1_eq : e₁ ∩ B.base = {p₁} := hp1_eq_raw
  have hp2_eq : e₂ ∩ B.base = {p₂} := hp2_eq_raw
  have hp3_eq : e₃ ∩ B.base = {p₃} := hp3_eq_raw
  have hp1B : p₁ ∈ B.base := (mem_inter.mp (hp1_eq ▸ mem_singleton_self p₁)).2
  have hp2B : p₂ ∈ B.base := (mem_inter.mp (hp2_eq ▸ mem_singleton_self p₂)).2
  have hp3B : p₃ ∈ B.base := (mem_inter.mp (hp3_eq ▸ mem_singleton_self p₃)).2
  have he1_form := trace_pair_edge_eq he1H B.x_not_mem z₁.2 (fun h ↦ hxz1 (Subtype.ext h))
    hx1 hz1_1 hp1_eq
  have he2_form := trace_pair_edge_eq he2H B.x_not_mem z₂.2 (fun h ↦ hxz2 (Subtype.ext h))
    hx2 hz2_2 hp2_eq
  have he3_form := trace_pair_edge_eq he3H z₁.2 z₂.2 (fun h ↦ hz12 (Subtype.ext h))
    hz1_3 hz2_3 hp3_eq
  rcases mem_base_fin3 B hp1B with ⟨l₁, hl₁⟩
  rcases mem_base_fin3 B hp2B with ⟨l₂, hl₂⟩
  rcases mem_base_fin3 B hp3B with ⟨l₃, hl₃⟩
  have he23x : ({B.v₂, B.v₃, B.x} : Finset V) ∈ H.edges := hxy ▸ B.right_loop_mem
  have hxB := B.x_not_mem; simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxB
  have hz1B := z₁.2
  simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hz1B
  have hz2B := z₂.2
  simp only [BergeTriangle.base_def, mem_insert, mem_singleton, not_or, ← ne_eq] at hz2B
  let f6 : Fin 6 → V := ![B.v₁, B.v₂, B.v₃, B.x, z₁.1, z₂.1]
  have hf6 : Function.Injective f6 := by
    apply vec6_injective
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨B.ne₁₂, B.ne₁₃, hxB.1.symm, hz1B.1.symm, hz2B.1.symm⟩,
      ⟨B.ne₂₃, hxB.2.1.symm, hz1B.2.1.symm, hz2B.2.1.symm⟩,
      ⟨hxB.2.2.symm, hz1B.2.2.symm, hz2B.2.2.symm⟩,
      ⟨fun h ↦ hxz1 (Subtype.ext h), fun h ↦ hxz2 (Subtype.ext h)⟩,
      fun h ↦ hz12 (Subtype.ext h)⟩
  have hsub_common : ∀ t ∈ ({ {0, 1, 2}, {0, 1, 3}, {1, 2, 3},
      {⟨l₁.1, by omega⟩, 3, 4}, {⟨l₂.1, by omega⟩, 3, 5},
      {⟨l₃.1, by omega⟩, 4, 5} } : Finset (Finset (Fin 6))), t.image f6 ∈ H.edges := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [f6, image_insert, image_singleton] using B.base_mem
    · simpa [f6, image_insert, image_singleton] using B.left_loop_mem
    · simpa [f6, image_insert, image_singleton] using he23x
    · have hq : ({⟨l₁.1, by omega⟩, 3, 4} : Finset (Fin 6)).image f6 = e₁ := by
        rw [he1_form, ← hl₁]; fin_cases l₁ <;> simp [f6, image_insert, image_singleton]
      rw [hq]; exact he1H
    · have hq : ({⟨l₂.1, by omega⟩, 3, 5} : Finset (Fin 6)).image f6 = e₂ := by
        rw [he2_form, ← hl₂]; fin_cases l₂ <;> simp [f6, image_insert, image_singleton]
      rw [hq]; exact he2H
    · have hq : ({⟨l₃.1, by omega⟩, 4, 5} : Finset (Fin 6)).image f6 = e₃ := by
        rw [he3_form, ← hl₃]; fin_cases l₃ <;> simp [f6, image_insert, image_singleton]
      rw [hq]; exact he3H
  rcases fin3_lt_cases hab_lt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hloop01 : ({0, 1, 4} : Finset (Fin 6)).image f6 ∈ H.edges := by
      have hq : ({0, 1, 4} : Finset (Fin 6)).image f6 = eL := by
        rw [heL_form, ← hab_pair, finset_singleton_union_pair]
        simp [f6, image_insert, image_singleton]
      rw [hq]; exact heLH
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
      (fun t ht ↦ by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hloop01)
      (fin_triangle_at_x_loop01_bergeK4 l₁ l₂ l₃))
  · have hloop02 : ({0, 2, 4} : Finset (Fin 6)).image f6 ∈ H.edges := by
      have hq : ({0, 2, 4} : Finset (Fin 6)).image f6 = eL := by
        rw [heL_form, ← hab_pair, finset_singleton_union_pair]
        simp [f6, image_insert, image_singleton]
      rw [hq]; exact heLH
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
      (fun t ht ↦ by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hloop02)
      (fin_triangle_at_x_loop02_bergeK4 l₁ l₂ l₃))
  · have hloop12 : ({1, 2, 4} : Finset (Fin 6)).image f6 ∈ H.edges := by
      have hq : ({1, 2, 4} : Finset (Fin 6)).image f6 = eL := by
        rw [heL_form, ← hab_pair, finset_singleton_union_pair]
        simp [f6, image_insert, image_singleton]
      rw [hq]; exact heLH
    exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
      (fun t ht ↦ by
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hsub_common _ (by simp)
        · exact hloop12)
      (fin_triangle_at_x_loop12_bergeK4 l₁ l₂ l₃))

/-- **Loop-plus-double-edge isolation lemma in $Z$**: if `z₁, w ∈ Z` satisfy
`2 ≤ edgeMult H B.base z₁ w`, and BOTH `z₁` and `w` have another neighbor (`u₁ ≠ w` and `u₂ ≠ z₁`)
in `traceSimpleGraph H B.base`, then `loopMult H B.base w = 0`. -/
theorem loopMult_eq_zero_of_double_edge_and_deg_two_in_Z {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z₁ w u₁ u₂ : {v : V // v ∉ B.base}}
    (hz1Z : z₁.1 ≠ B.x ∧ z₁.1 ≠ B.y) (hwZ : w.1 ≠ B.x ∧ w.1 ≠ B.y)
    (hsurp_1w : (surplusGraph H B.base).Adj z₁ w)
    (hu1_ne_w : u₁ ≠ w) (hadj_1 : (traceSimpleGraph H B.base).Adj z₁ u₁)
    (hu2_ne_1 : u₂ ≠ z₁) (hadj_w : (traceSimpleGraph H B.base).Adj w u₂) :
    loopMult H B.base w.1 = 0 := by
  by_contra hl_pos
  have h1w_val : z₁.1 ≠ w.1 := fun h ↦ hsurp_1w.1 (Subtype.ext h)
  rcases multiedge_mem_Z_pair B hfree z₁.2 hz1Z.1 hz1Z.2 w.2 h1w_val hsurp_1w.2 with
    ⟨i, hiB, j, hjB, hij, he_i1w, he_j1w, hZ1⟩
  have hm_w1 : 2 ≤ edgeMult H B.base w.1 z₁.1 := by rw [edgeMult_comm]; exact hsurp_1w.2
  rcases multiedge_mem_Z_pair B hfree w.2 hwZ.1 hwZ.2 z₁.2 h1w_val.symm hm_w1 with
    ⟨i', _, j', _, _, _, _, hZw⟩
  -- `vertexLabelUnion H B.base w.1 = {i, j}` as well:
  have hZw_ij : vertexLabelUnion H B.base w.1 = {i, j} := by
    have hsub : ({i, j} : Finset V) ⊆ vertexLabelUnion H B.base w.1 := by
      have hmi : ({i, z₁.1, w.1} : Finset V) ∈ traceEdges H B.base := by
        have hp : ({i, z₁.1, w.1} : Finset V) ∈ tracePairEdges H B.base z₁.1 w.1 := by
          refine (mem_tracePairEdges_iff z₁.2 w.2 h1w_val).mpr ⟨he_i1w, by simp, by simp, ?_⟩
          have hi_inter : ({i, z₁.1, w.1} : Finset V) ∩ B.base = {i} := by
            ext v; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) z₁.2)
              (fun hv ↦ absurd (hv ▸ hvB) w.2)), fun hv ↦ ⟨Or.inl hv, hv ▸ hiB⟩⟩
          rw [hi_inter, card_singleton]
        exact (mem_filter.mp hp).1
      have hmj : ({j, z₁.1, w.1} : Finset V) ∈ traceEdges H B.base := by
        have hp : ({j, z₁.1, w.1} : Finset V) ∈ tracePairEdges H B.base z₁.1 w.1 := by
          refine (mem_tracePairEdges_iff z₁.2 w.2 h1w_val).mpr ⟨he_j1w, by simp, by simp, ?_⟩
          have hj_inter : ({j, z₁.1, w.1} : Finset V) ∩ B.base = {j} := by
            ext v; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) z₁.2)
              (fun hv ↦ absurd (hv ▸ hvB) w.2)), fun hv ↦ ⟨Or.inl hv, hv ▸ hjB⟩⟩
          rw [hj_inter, card_singleton]
        exact (mem_filter.mp hp).1
      intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact mem_biUnion.mpr ⟨{a, z₁.1, w.1}, mem_filter.mpr ⟨hmi, by simp⟩,
          mem_inter.mpr ⟨by simp, hiB⟩⟩
      · rw [mem_singleton.mp ha']
        exact mem_biUnion.mpr ⟨{j, z₁.1, w.1}, mem_filter.mpr ⟨hmj, by simp⟩,
          mem_inter.mpr ⟨by simp, hjB⟩⟩
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [hZw, card_pair hij]
    exact (card_insert_le i' {j'}).trans (by simp)
  -- Extract loop `eL = {i, j, w.1} ∈ H.edges`:
  rcases card_pos.mp (Nat.pos_of_ne_zero hl_pos) with ⟨eL, heL⟩
  rcases (mem_traceLoops_iff w.2).mp heL with ⟨heLH, hweL, hc2L_raw⟩
  have hc2L : #(eL ∩ B.base) = 2 := hc2L_raw
  have heL_ij : eL ∩ B.base = {i, j} := by
    apply eq_of_subset_of_card_le ?_ (by rw [hc2L, card_pair hij])
    rw [← hZw_ij]
    intro a ha
    exact mem_biUnion.mpr ⟨eL, mem_filter.mpr ⟨(mem_filter.mp heL).1, hweL⟩, ha⟩
  have heL_form : eL = {i, j, w.1} := by
    rw [← sdiff_union_inter eL B.base, (mem_filter.mp heL).2, heL_ij, finset_singleton_union_pair]
  -- Extract `e₁ = {p, z₁.1, u₁.1}` (`p ∈ {i, j}`) and `e₂ = {q, w.1, u₂.1}` (`q ∈ {i, j}`):
  rcases traceSimpleGraph_adj_iff_exists.mp hadj_1 with ⟨h1u1, e₁, he1H, hz1_e1, hu1_e1, hc1_1_raw⟩
  rcases traceSimpleGraph_adj_iff_exists.mp hadj_w with ⟨hwu2, e₂, he2H, hw_e2, hu2_e2, hc1_2_raw⟩
  have hc1_1 : #(e₁ ∩ B.base) = 1 := hc1_1_raw
  have hc1_2 : #(e₂ ∩ B.base) = 1 := hc1_2_raw
  rcases card_eq_one.mp hc1_1 with ⟨p, hp_eq⟩
  rcases card_eq_one.mp hc1_2 with ⟨q, hq_eq⟩
  have hp_ij : p ∈ ({i, j} : Finset V) := by
    rw [← hZ1]
    exact mem_biUnion.mpr ⟨e₁,
      mem_filter.mpr ⟨mem_traceEdges_iff.mpr ⟨he1H, by omega, by omega⟩, hz1_e1⟩,
      by change p ∈ e₁ ∩ B.base; rw [hp_eq]; exact mem_singleton_self p⟩
  have hq_ij : q ∈ ({i, j} : Finset V) := by
    rw [← hZw_ij]
    exact mem_biUnion.mpr ⟨e₂,
      mem_filter.mpr ⟨mem_traceEdges_iff.mpr ⟨he2H, by omega, by omega⟩, hw_e2⟩,
      by change q ∈ e₂ ∩ B.base; rw [hq_eq]; exact mem_singleton_self q⟩
  have he1_form := trace_pair_edge_eq he1H z₁.2 u₁.2 (fun h ↦ h1u1 (Subtype.ext h))
    hz1_e1 hu1_e1 hp_eq
  have he2_form := trace_pair_edge_eq he2H w.2 u₂.2 (fun h ↦ hwu2 (Subtype.ext h))
    hw_e2 hu2_e2 hq_eq
  -- Pick the complementary elements `p' ∈ {i, j} \ {p}` and `q' ∈ {i, j} \ {q}`:
  obtain ⟨p', hp'B, hpp', hp_pair, he_p1w, he_p'1w⟩ :
      ∃ p' ∈ B.base, p ≠ p' ∧ ({p, p'} : Finset V) = {i, j} ∧
      ({p, z₁.1, w.1} : Finset V) ∈ H.edges ∧ ({p', z₁.1, w.1} : Finset V) ∈ H.edges := by
    rcases mem_insert.mp hp_ij with rfl | hp_j
    · exact ⟨j, hjB, hij, rfl, he_i1w, he_j1w⟩
    · rw [mem_singleton.mp hp_j]
      exact ⟨i, hiB, hij.symm, pair_comm j i, he_j1w, he_i1w⟩
  have hpB : p ∈ B.base := (mem_inter.mp (hp_eq ▸ mem_singleton_self p)).2
  -- Build Berge-$K_4$ on core `{p, p', z₁.1, w.1}` inside `S := B.base ∪ {z₁.1, w.1, u₁.1, u₂.1}`!
  let S : Finset V := B.base ∪ {z₁.1, w.1, u₁.1, u₂.1}
  have hS_le9 : #S ≤ 9 := by
    have h4 : #({z₁.1, w.1, u₁.1, u₂.1} : Finset V) ≤ 4 := by
      calc #({z₁.1, w.1, u₁.1, u₂.1} : Finset V)
          ≤ #({w.1, u₁.1, u₂.1} : Finset V) + 1 := card_insert_le _ _
        _ ≤ (#({u₁.1, u₂.1} : Finset V) + 1) + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ ((#({u₂.1} : Finset V) + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
        _ = 4 := by simp
    calc #S ≤ #B.base + #({z₁.1, w.1, u₁.1, u₂.1} : Finset V) := card_union_le _ _
      _ ≤ 3 + 4 := by rw [B.card_base]; omega
      _ ≤ 9 := by decide
  have hw_not_e1 : w.1 ∉ e₁ := by
    rw [he1_form]; simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ w.2 (h ▸ hpB), h1w_val.symm, fun h ↦ hu1_ne_w (Subtype.ext h.symm)⟩
  have hz1_not_e2 : z₁.1 ∉ e₂ := by
    have hqB : q ∈ B.base := (mem_inter.mp (hq_eq ▸ mem_singleton_self q)).2
    rw [he2_form]; simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ z₁.2 (h ▸ hqB), h1w_val, fun h ↦ hu2_ne_1 (Subtype.ext h.symm)⟩
  have hsub_eL : eL ⊆ S := by
    rw [heL_form]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ hiB
    · exact mem_union_left _ hjB
    · exact mem_union_right _ (by simp)
  have hsub_e1 : e₁ ⊆ S := by
    rw [he1_form]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ hpB
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  have hsub_e2 : e₂ ⊆ S := by
    have hqB : q ∈ B.base := (mem_inter.mp (hq_eq ▸ mem_singleton_self q)).2
    rw [he2_form]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ hqB
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  have hsub_p1w : ({p, z₁.1, w.1} : Finset V) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ hpB
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  have hsub_p'1w : ({p', z₁.1, w.1} : Finset V) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ hp'B
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  have hne_p_p'1w : ({p, z₁.1, w.1} : Finset V) ≠ {p', z₁.1, w.1} := fun h ↦ by
    have hm : p ∈ ({p', z₁.1, w.1} : Finset V) := by rw [← h]; simp
    rcases mem_insert.mp hm with h1 | hm'
    · exact hpp' h1
    · rcases mem_insert.mp hm' with h2 | hm''
      · exact z₁.2 (h2 ▸ hpB)
      · exact w.2 (mem_singleton.mp hm'' ▸ hpB)
  have hqe_in : q ∈ ({p, p'} : Finset V) := hp_pair.symm ▸ hq_ij
  have hp_in_eL : p ∈ eL := by
    rw [heL_form, ← finset_singleton_union_pair, ← hp_pair]; simp
  have hp'_in_eL : p' ∈ eL := by
    rw [heL_form, ← finset_singleton_union_pair, ← hp_pair]; simp
  have hz1_in_p' : z₁.1 ∈ ({p', z₁.1, w.1} : Finset V) := by simp
  have hz1_in_p : z₁.1 ∈ ({p, z₁.1, w.1} : Finset V) := by simp
  have hw_in_p' : w.1 ∈ ({p', z₁.1, w.1} : Finset V) := by simp
  have hw_in_p : w.1 ∈ ({p, z₁.1, w.1} : Finset V) := by simp
  apply hfree
  rcases mem_insert.mp hqe_in with hqp | hqp'
  · -- `q = p`: `{p, w} -> e₂`, `{p', w} -> eL`!
    refine containsBoundedBergeK4_of_six_triples
      (u₀ := p) (u₁ := p') (u₂ := z₁.1) (u₃ := w.1)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨hpp', fun h ↦ z₁.2 (h ▸ hpB), fun h ↦ w.2 (h ▸ hpB)⟩,
            ⟨fun h ↦ z₁.2 (h ▸ hp'B), fun h ↦ w.2 (h ▸ hp'B)⟩, h1w_val⟩)
      (e₀₁ := B.base) (e₀₂ := e₁) (e₀₃ := e₂)
      (e₁₂ := {p', z₁.1, w.1}) (e₁₃ := eL) (e₂₃ := {p, z₁.1, w.1})
      ⟨B.base_mem, he1H, he2H, he_p'1w, heLH, he_p1w⟩
      ?_
      ⟨⟨hpB, hp'B⟩, ⟨by rw [he1_form]; simp, hz1_e1⟩, ⟨by rw [he2_form, hqp]; simp, hw_e2⟩,
       ⟨by simp, by simp⟩, ⟨hp'_in_eL, hweL⟩, ⟨by simp, by simp⟩⟩
      ⟨subset_union_left, hsub_e1, hsub_e2, hsub_p'1w, hsub_eL, hsub_p1w⟩
      hS_le9
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨fun h ↦ z₁.2 (h.symm.subset hz1_e1),
             fun h ↦ w.2 (h.symm.subset hw_e2),
             fun h ↦ z₁.2 (h.symm.subset hz1_in_p'),
             fun h ↦ w.2 (h.symm.subset hweL),
             fun h ↦ z₁.2 (h.symm.subset hz1_in_p)⟩,
            ⟨fun h ↦ hw_not_e1 (h.symm.subset hw_e2),
             fun h ↦ hw_not_e1 (h.symm.subset hw_in_p'),
             fun h ↦ hw_not_e1 (h.symm.subset hweL),
             fun h ↦ hw_not_e1 (h.symm.subset hw_in_p)⟩,
            ⟨fun h ↦ hz1_not_e2 (h.symm.subset hz1_in_p'),
             fun h ↦ by
               have := congrArg (fun s ↦ #(s ∩ B.base)) h; rw [hc1_2, hc2L] at this; omega,
             fun h ↦ hz1_not_e2 (h.symm.subset hz1_in_p)⟩,
            ⟨fun h ↦ z₁.2 (by
               have hm : z₁.1 ∈ eL := h.subset hz1_in_p'
               rw [heL_form] at hm
               rcases mem_insert.mp hm with h1 | hm'
               · exact h1 ▸ hiB
               · rcases mem_insert.mp hm' with h2 | hm''
                 · exact h2 ▸ hjB
                 · exact absurd (mem_singleton.mp hm'') h1w_val),
             hne_p_p'1w.symm⟩,
            fun h ↦ z₁.2 (by
              have hm : z₁.1 ∈ eL := h.symm.subset hz1_in_p
              rw [heL_form] at hm
              rcases mem_insert.mp hm with h1 | hm'
              · exact h1 ▸ hiB
              · rcases mem_insert.mp hm' with h2 | hm''
                · exact h2 ▸ hjB
                · exact absurd (mem_singleton.mp hm'') h1w_val)⟩
  · -- `q = p'`: `{p, w} -> eL`, `{p', w} -> e₂`!
    have hqp'_eq : q = p' := mem_singleton.mp hqp'
    refine containsBoundedBergeK4_of_six_triples
      (u₀ := p) (u₁ := p') (u₂ := z₁.1) (u₃ := w.1)
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨hpp', fun h ↦ z₁.2 (h ▸ hpB), fun h ↦ w.2 (h ▸ hpB)⟩,
            ⟨fun h ↦ z₁.2 (h ▸ hp'B), fun h ↦ w.2 (h ▸ hp'B)⟩, h1w_val⟩)
      (e₀₁ := B.base) (e₀₂ := e₁) (e₀₃ := eL)
      (e₁₂ := {p', z₁.1, w.1}) (e₁₃ := e₂) (e₂₃ := {p, z₁.1, w.1})
      ⟨B.base_mem, he1H, heLH, he_p'1w, he2H, he_p1w⟩
      ?_
      ⟨⟨hpB, hp'B⟩, ⟨by rw [he1_form]; simp, hz1_e1⟩, ⟨hp_in_eL, hweL⟩,
       ⟨by simp, by simp⟩, ⟨by rw [he2_form, hqp'_eq]; simp, hw_e2⟩, ⟨by simp, by simp⟩⟩
      ⟨subset_union_left, hsub_e1, hsub_eL, hsub_p'1w, hsub_e2, hsub_p1w⟩
      hS_le9
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨fun h ↦ z₁.2 (h.symm.subset hz1_e1),
             fun h ↦ w.2 (h.symm.subset hweL),
             fun h ↦ z₁.2 (h.symm.subset hz1_in_p'),
             fun h ↦ w.2 (h.symm.subset hw_e2),
             fun h ↦ z₁.2 (h.symm.subset hz1_in_p)⟩,
            ⟨fun h ↦ hw_not_e1 (h.symm.subset hweL),
             fun h ↦ hw_not_e1 (h.symm.subset hw_in_p'),
             fun h ↦ hw_not_e1 (h.symm.subset hw_e2),
             fun h ↦ hw_not_e1 (h.symm.subset hw_in_p)⟩,
            ⟨fun h ↦ z₁.2 (by
               have hm : z₁.1 ∈ eL := h.symm.subset hz1_in_p'
               rw [heL_form] at hm
               rcases mem_insert.mp hm with h1 | hm'
               · exact h1 ▸ hiB
               · rcases mem_insert.mp hm' with h2 | hm''
                 · exact h2 ▸ hjB
                 · exact absurd (mem_singleton.mp hm'') h1w_val),
             fun h ↦ by
               have := congrArg (fun s ↦ #(s ∩ B.base)) h; rw [hc2L, hc1_2] at this; omega,
             fun h ↦ z₁.2 (by
               have hm : z₁.1 ∈ eL := h.symm.subset hz1_in_p
               rw [heL_form] at hm
               rcases mem_insert.mp hm with h1 | hm'
               · exact h1 ▸ hiB
               · rcases mem_insert.mp hm' with h2 | hm''
                 · exact h2 ▸ hjB
                 · exact absurd (mem_singleton.mp hm'') h1w_val)⟩,
            ⟨fun h ↦ hz1_not_e2 (h.subset hz1_in_p'), hne_p_p'1w.symm⟩,
            fun h ↦ hz1_not_e2 (h.symm.subset hz1_in_p)⟩

/-- **Component & Surplus Bound for Subclaim 3**: when `B.x = B.y`,
`¬ completeTripleFour.Embeds H`, and `¬ ContainsBoundedBergeK4 H 9`, every `G*`-component `C`
satisfies `#(traceSubEdges H B.base C) ≤ componentBound #C` and, if `⟨B.x, B.x_not_mem⟩ ∈ C`,
`traceSurplus H B.base C ≤ #C + 1`. -/
theorem component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 {V : Type*}
    [DecidableEq V] {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hxy : B.x = B.y) (hk4_free : ¬ completeTripleFour.Embeds H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {C : Finset {v : V // v ∉ B.base}} (hC : IsTraceComponent H B.base C) :
    #(traceSubEdges H B.base C) ≤ componentBound #C ∧
      (⟨B.x, B.x_not_mem⟩ ∈ C → traceSurplus H B.base C ≤ #C + 1) := by
  classical
  let x₀ : {v : V // v ∉ B.base} := ⟨B.x, B.x_not_mem⟩
  have hlx2 : loopMult H B.base B.x = 2 :=
    loopMult_x_eq_two_of_completeTripleFour_free B hxy hk4_free
  by_cases hxC : x₀ ∈ C
  · -- Component `C` containing `x₀`:
    have hposC : 1 ≤ #C := card_pos.mpr ⟨x₀, hxC⟩
    -- Helper: any `surplusGraph`-closed subset `S₀ ⊆ C \ {x₀}` (`⊆ Z`) is good
    -- (`traceSurplus ≤ #S₀`), since any bad surplus block inside `Z` is an isolated
    -- `G*`-component, whereas `x₀ ∈ C \ S₀`!
    have hgood_sub_Z : ∀ S₀ : Finset {v : V // v ∉ B.base},
        S₀ ⊆ C \ {x₀} →
        (∀ u ∈ S₀, ∀ w, (surplusGraph H B.base).Adj u w → w ∈ S₀) →
        traceSurplus H B.base S₀ ≤ #S₀ := by
      intro S₀ hS₀_sub hS₀_closed
      by_contra hgt
      have hS₀_bad : IsBadTraceSet H B.base S₀ := Nat.lt_of_not_le hgt
      rcases exists_bad_surplusBlock_of_isBadTraceSet hS₀_closed hS₀_bad with
        ⟨Q, hQblk, hQS₀, hQbad⟩
      have hQZ : ∀ u ∈ Q, u.1 ≠ B.x ∧ u.1 ≠ B.y := by
        intro u huQ
        have hunot : u ≠ x₀ := mem_singleton.not.mp (mem_sdiff.mp (hS₀_sub (hQS₀ huQ))).2
        have hval : u.1 ≠ B.x := fun h ↦ hunot (Subtype.ext h)
        exact ⟨hval, hxy ▸ hval⟩
      rcases bad_surplusBlock_in_Z_structure B hfree hQblk hQZ hQbad with
        ⟨_, hQcomp, _, _⟩
      rcases hQcomp.1 with ⟨u₀, hu₀Q⟩
      have hu₀C : u₀ ∈ C := (mem_sdiff.mp (hS₀_sub (hQS₀ hu₀Q))).1
      have hx₀Q : x₀ ∈ Q := (hQcomp.2 u₀ hu₀Q x₀).mp ((hC.2 u₀ hu₀C x₀).mpr hxC)
      exact (mem_sdiff.mp (hS₀_sub (hQS₀ hx₀Q))).2 (mem_singleton_self x₀)
    -- Surplus block `Q_x` of `x₀` inside `C` is the star `insert x₀ L_x` with surplus `#Q_x + 1`:
    set L_x := C.filter (fun w ↦ (surplusGraph H B.base).Adj x₀ w)
    have hx_not_Lx : x₀ ∉ L_x := fun h ↦ ((mem_filter.mp h).2).1 rfl
    set Q_x := insert x₀ L_x
    have hQx_sub : Q_x ⊆ C := insert_subset_iff.mpr ⟨hxC, filter_subset _ C⟩
    have hQx_closed : ∀ u ∈ Q_x, ∀ w, (surplusGraph H B.base).Adj u w → w ∈ Q_x := by
      intro u hu w hadj
      rcases mem_insert.mp hu with rfl | huL
      · exact mem_insert_of_mem (mem_filter.mpr
          ⟨(hC.2 x₀ hxC w).mp (surplusGraph_le_traceSimpleGraph H B.base hadj).reachable, hadj⟩)
      · by_cases hwx : w = x₀
        · rw [hwx]; exact mem_insert_self x₀ L_x
        · have huz : u.1 ≠ B.x := fun h ↦ hx_not_Lx ((Subtype.ext h : u = x₀) ▸ huL)
          have hleaf := double_edge_at_x_leaf B hxy hfree huz ((mem_filter.mp huL).2).2
          exact absurd (surplusGraph_le_traceSimpleGraph H B.base hadj)
            (hleaf.2 w (fun h ↦ hwx (Subtype.ext h)))
    have hQx_surp : traceSurplus H B.base Q_x = #Q_x + 1 := by
      have hloops_Qx : ∑ u ∈ Q_x, loopMult H B.base u.1 = 2 := by
        rw [sum_insert hx_not_Lx, hlx2, sum_eq_zero, add_zero]
        intro w hwL
        have hwz : w.1 ≠ B.x := fun h ↦ hx_not_Lx ((Subtype.ext h : w = x₀) ▸ hwL)
        exact (double_edge_at_x_leaf B hxy hfree hwz ((mem_filter.mp hwL).2).2).1
      -- Non-diagonal pairs in `Q_x` with `edgeMultSym2 ≥ 2` are precisely `{s(x₀, w) | w ∈ L_x}`!
      have hpairs_Qx :
          ∑ p ∈ Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1) = #L_x := by
        have hbij : ∑ w ∈ L_x, 1 =
            ∑ p ∈ Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1) := by
          set Ppos := (Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
            (fun p ↦ 0 < edgeMultSym2 H B.base p - 1)
          have hsum_ppos :
              ∑ p ∈ Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag), (edgeMultSym2 H B.base p - 1) =
              ∑ p ∈ Ppos, (edgeMultSym2 H B.base p - 1) := by
            rw [← sum_filter_add_sum_filter_not (Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag))
              (fun p ↦ 0 < edgeMultSym2 H B.base p - 1)]
            have hz0 : ∑ p ∈ (Q_x.sym2.filter (fun p ↦ ¬ p.IsDiag)).filter
                (fun p ↦ ¬ 0 < edgeMultSym2 H B.base p - 1),
                (edgeMultSym2 H B.base p - 1) = 0 :=
              sum_eq_zero fun p hp ↦ by have := (mem_filter.mp hp).2; omega
            rw [hz0, add_zero]
          rw [hsum_ppos]
          refine sum_bij (fun w _ ↦ s(x₀, w)) ?_ ?_ ?_ ?_
          · intro w hwL
            have hwx : x₀ ≠ w := fun h ↦ hx_not_Lx (h ▸ hwL)
            have hadj := (mem_filter.mp hwL).2
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sym2_iff.mpr fun z hz ↦ ?_,
              by simp [hwx]⟩, ?_⟩
            · rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact mem_insert_self x₀ L_x
              · exact mem_insert_of_mem hwL
            · simp only [edgeMultSym2_mk, hwx, ↓reduceIte]; have := hadj.2; omega
          · intro w₁ _ w₂ _ hEq
            rcases Sym2.eq_iff.mp hEq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          · intro p hp
            rcases mem_filter.mp hp with ⟨hp_nd, hpos_p⟩
            refine Sym2.ind (fun a b hp_nd' hpos_p' ↦ ?_) p hp_nd hpos_p
            rcases mem_filter.mp hp_nd' with ⟨habQ, hab_ne⟩
            have hne_ab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hab_ne
            simp only [edgeMultSym2_mk, hne_ab, ↓reduceIte] at hpos_p'
            have hadj_ab : (surplusGraph H B.base).Adj a b := ⟨hne_ab, by omega⟩
            have ha_m := (mem_sym2_iff.mp habQ) a (Sym2.mem_mk_left a b)
            have hb_m := (mem_sym2_iff.mp habQ) b (Sym2.mem_mk_right a b)
            rcases mem_insert.mp ha_m with rfl | haL
            · rcases mem_insert.mp hb_m with rfl | hbL
              · exact absurd rfl hne_ab
              · exact ⟨b, hbL, rfl⟩
            · by_cases hbx : b = x₀
              · exact ⟨a, haL, by rw [hbx, Sym2.eq_swap]⟩
              · have haz : a.1 ≠ B.x := fun h ↦ hx_not_Lx ((Subtype.ext h : a = x₀) ▸ haL)
                have hleaf := double_edge_at_x_leaf B hxy hfree haz ((mem_filter.mp haL).2).2
                exact absurd (surplusGraph_le_traceSimpleGraph H B.base hadj_ab)
                  (hleaf.2 b (fun h ↦ hbx (Subtype.ext h)))
          · intro w hwL
            have hwx : x₀ ≠ w := fun h ↦ hx_not_Lx (h ▸ hwL)
            have hwz : w.1 ≠ B.x := fun h ↦ hwx (Subtype.ext h.symm)
            have hm_le2 := (mult_le_two_at_Z B hfree w.2 hwz (hxy ▸ hwz)).2 B.x B.x_not_mem hwz
            rw [edgeMult_comm] at hm_le2
            have hm_ge2 : 2 ≤ edgeMult H B.base B.x w.1 := ((mem_filter.mp hwL).2).2
            simp only [edgeMultSym2_mk, hwx, ↓reduceIte]
            change 1 = edgeMult H B.base B.x w.1 - 1
            omega
        rw [← hbij, sum_const, smul_eq_mul, mul_one]
      rw [traceSurplus_def, hloops_Qx, hpairs_Qx, card_insert_of_notMem hx_not_Lx]
      omega
    -- Conclude `traceSurplus H B.base C ≤ #C + 1`:
    have hsurp_C_le : traceSurplus H B.base C ≤ #C + 1 := by
      set R_x := C \ Q_x
      have hdisj : Disjoint Q_x R_x := disjoint_sdiff_self_right
      have hunion : Q_x ∪ R_x = C := union_sdiff_of_subset hQx_sub
      have hno_cross : ∀ u ∈ Q_x, ∀ w ∈ R_x, ¬ (surplusGraph H B.base).Adj u w :=
        fun u hu w hwR hadj ↦ (mem_sdiff.mp hwR).2 (hQx_closed u hu w hadj)
      have hRx_closed : ∀ u ∈ R_x, ∀ w, (surplusGraph H B.base).Adj u w → w ∈ R_x := by
        intro u huR w hadj
        exact mem_sdiff.mpr ⟨(isSurplusClosed_of_isTraceComponent hC) u (mem_sdiff.mp huR).1 w
          hadj, fun hwQ ↦ hno_cross w hwQ u huR hadj.symm⟩
      have hRx_sub_Z : R_x ⊆ C \ {x₀} := fun u hu ↦
        mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hx ↦ (mem_sdiff.mp hu).2 ((mem_singleton.mp hx) ▸ mem_insert_self x₀ L_x)⟩
      have hRx_good := hgood_sub_Z R_x hRx_sub_Z hRx_closed
      have hadd := traceSurplus_union_of_no_cross_multiedge H B.base hdisj hno_cross
      rw [hunion] at hadd
      have hcard_split : #C = #Q_x + #R_x := by rw [← hunion, card_union_of_disjoint hdisj]
      omega
    refine ⟨?_, fun _ ↦ hsurp_C_le⟩
    -- Now split on `#C = 1`, `#C = 2`, or `3 ≤ #C`!
    rcases lt_or_ge #C 3 with hlt3 | hge3
    · have h12 : #C = 1 ∨ #C = 2 := by omega
      rcases h12 with hc1 | hc2
      · rcases card_eq_one.mp hc1 with ⟨u₀, hu₀_eq⟩
        have hx_u0 : x₀ = u₀ := mem_singleton.mp (hu₀_eq ▸ hxC)
        subst hx_u0
        rw [hu₀_eq]
        have hsimp0 : #(traceSimpleSubEdges H B.base {x₀}) = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro p hp
          refine Sym2.ind (fun a b hp' ↦ ?_) p hp
          rcases mem_filter.mp (mem_filter.mp hp').1 with ⟨hmem, hnd_p⟩
          have h1 : a = x₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) a (Sym2.mem_mk_left a b))
          have h2 : b = x₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) b (Sym2.mem_mk_right a b))
          exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
        rw [card_traceSubEdges_eq_simple_add_surplus, hsimp0, zero_add, card_singleton,
          componentBound_one]
        -- On `{x₀}`, `L_x = ∅` so `Q_x = {x₀}`, `traceSurplus {x₀} = 2`:
        have hLx_emp : L_x = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦
          hx_not_Lx ((mem_singleton.mp (hu₀_eq ▸ (mem_filter.mp hw).1) : w = x₀) ▸ hw)
        have hQx_single : Q_x = {x₀} := by simp [Q_x, hLx_emp]
        rw [← hQx_single, hQx_surp, hQx_single, card_singleton]
      · have hsimp_le1 := card_traceSimpleSubEdges_le_sq_div_three B.card_base hfree C
        rw [hc2] at hsimp_le1 hsurp_C_le ⊢
        rw [card_traceSubEdges_eq_simple_add_surplus, componentBound_two]
        omega
    · -- `3 ≤ #C`: compare `#(traceSimpleSubEdges H B.base C)` with `#C ^ 2 / 3`!
      rw [componentBound_eq_traceBound hge3, card_traceSubEdges_eq_simple_add_surplus,
        traceBound_def]
      have hsimp_le := card_traceSimpleSubEdges_le_sq_div_three B.card_base hfree C
      rcases lt_or_eq_of_le hsimp_le with hstrict | hmax
      · omega
      · -- Turán-extremal case `#(traceSimpleSubEdges H B.base C) = #C ^ 2 / 3`:
        -- Show `traceSurplus H B.base C ≤ #C`!
        suffices hsurp_tight : traceSurplus H B.base C ≤ #C by omega
        let G_C := (traceSimpleGraph H B.base).induce (C : Set {v : V // v ∉ B.base})
        have hcard_GC : Fintype.card ↥(C : Set {v : V // v ∉ B.base}) = #C := Fintype.card_coe C
        have hcf_GC : G_C.CliqueFree 4 := by
          intro K ⟨hclique, hK4⟩
          exact cliqueFree_four_traceSimpleGraph B.card_base hfree
            (K.map (Function.Embedding.subtype _))
            ⟨fun a ha b hb hab ↦ by
              rcases mem_map.mp ha with ⟨a', ha', rfl⟩
              rcases mem_map.mp hb with ⟨b', hb', rfl⟩
              exact hclique ha' hb' (fun h ↦ hab (congrArg _ h)),
             by rw [card_map, hK4]⟩
        have hedges_GC :
            #G_C.edgeFinset = Fintype.card ↥(C : Set {v : V // v ∉ B.base}) ^ 2 / 3 := by
          have hind := (card_traceSimpleSubEdges_eq_card_edgeFinset_induce H B.base C).symm
          rw [hmax, ← hcard_GC] at hind
          convert hind
        have htm_GC : G_C.IsTuranMaximal 3 := by
          refine ⟨hcf_GC, fun H' _ hcf' ↦ ?_⟩
          have hle := hcf'.card_edgeFinset_le
          rwa [SimpleGraph.turanNumber_three, ← hedges_GC] at hle
        obtain ⟨φ⟩ := htm_GC.nonempty_iso_turanGraph
        have hm3 : 3 ≤ Fintype.card ↥(C : Set {v : V // v ∉ B.base}) := hcard_GC ▸ hge3
        -- Every vertex in `C` lies in a triangle inside `C`
        -- (and hence has ≥ 2 neighbors in `G*`)!
        have hex_tri_in_C : ∀ u : ↥(C : Set {v : V // v ∉ B.base}),
            ∃ v₁ v₂ : ↥(C : Set {v : V // v ∉ B.base}), v₁ ≠ v₂ ∧
              G_C.Adj u v₁ ∧ G_C.Adj u v₂ ∧ G_C.Adj v₁ v₂ := by
          intro u
          rcases turanGraph_three_exists_triangle hm3 (φ u) with ⟨j, k, hjk, hij, hik, hadj_jk⟩
          exact ⟨φ.symm j, φ.symm k, fun h ↦ hjk (φ.symm.injective h),
            (φ.map_adj_iff).mp (by simpa using hij),
            (φ.map_adj_iff).mp (by simpa using hik),
            (φ.map_adj_iff).mp (by simpa using hadj_jk)⟩
        -- 1. `L_x = ∅` (`Q_x = {x₀}`), since every `w ∈ C` has ≥ 2 neighbors in `G*`!
        have hLx_emp : L_x = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro w hwL
          rcases mem_filter.mp hwL with ⟨hwC, hadj_xw⟩
          have hwz : w.1 ≠ B.x := fun h ↦ hx_not_Lx ((Subtype.ext h : w = x₀) ▸ hwL)
          have hleaf := double_edge_at_x_leaf B hxy hfree hwz hadj_xw.2
          rcases hex_tri_in_C ⟨w, hwC⟩ with ⟨v₁, v₂, hv12, hwv1, hwv2, _⟩
          by_cases hv1x : v₁.1 = x₀
          · have hv2_not_x : v₂.1.1 ≠ B.x := fun h ↦ hv12 (Subtype.ext (hv1x.trans
              (Subtype.ext h).symm))
            exact hleaf.2 v₂.1 hv2_not_x hwv2
          · exact hleaf.2 v₁.1 (fun h ↦ hv1x (Subtype.ext h)) hwv1
        -- 2. `x₀` lies in a triangle `x₀ - z₁ - z₂ - x₀` inside `C`!
        rcases hex_tri_in_C ⟨x₀, hxC⟩ with ⟨z₁', z₂', hz12', hxz1', hxz2', hz12_adj⟩
        set z₁ := z₁'.1
        set z₂ := z₂'.1
        have hz₁C : z₁ ∈ C := z₁'.2
        have hz₁_ne_x : z₁ ≠ x₀ := fun h ↦ (G_C.ne_of_adj hxz1').symm (Subtype.ext h)
        have hz₁_loop0 : loopMult H B.base z₁.1 = 0 :=
          loopMult_eq_zero_of_triangle_at_x B hxy hfree hxz1' hxz2' hz12_adj
        -- 3. Consider `z₁`'s surplus block `Q₁ := C.filter (Reachable z₁ ·)`!
        set Q₁ := C.filter (fun w ↦ (surplusGraph H B.base).Reachable z₁ w)
        have hz₁_in_Q1 : z₁ ∈ Q₁ := mem_filter.mpr ⟨hz₁C, SimpleGraph.Reachable.refl z₁⟩
        have hQ1_sub_Cx : Q₁ ⊆ C \ {x₀} := by
          intro w hw
          rcases mem_filter.mp hw with ⟨hwC, hreach⟩
          refine mem_sdiff.mpr ⟨hwC, fun hwx ↦ ?_⟩
          -- Since `L_x = ∅`, `{x₀}` is isolated in `surplusGraph` inside `C`, whereas `z₁ ≠ x₀`!
          have hclosed_x : ∀ a ∈ ({x₀} : Finset {v : V // v ∉ B.base}),
              ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({x₀} : Finset _) := by
            intro a ha b hadj
            have hadj_x : (surplusGraph H B.base).Adj x₀ b := (mem_singleton.mp ha) ▸ hadj
            have hbL : b ∈ L_x := mem_filter.mpr ⟨(hC.2 x₀ hxC b).mp
              (surplusGraph_le_traceSimpleGraph H B.base hadj_x).reachable, hadj_x⟩
            rw [hLx_emp] at hbL
            exact absurd hbL (notMem_empty b)
          have hz1_in_x := mem_of_reachable_of_adj_closed hclosed_x hwx hreach.symm
          exact hz₁_ne_x (mem_singleton.mp hz1_in_x)
        have hQ1_blk : IsSurplusBlock H B.base Q₁ := by
          refine ⟨⟨z₁, hz₁_in_Q1⟩, fun u hu w ↦ ?_⟩
          have hz1u := (mem_filter.mp hu).2
          refine ⟨fun huw ↦ mem_filter.mpr ⟨?_, hz1u.trans huw⟩,
            fun hw ↦ hz1u.symm.trans (mem_filter.mp hw).2⟩
          exact mem_of_reachable_of_adj_closed (isSurplusClosed_of_isTraceComponent hC) hz₁C
            (hz1u.trans huw)
        -- Show `traceSurplus H B.base Q₁ ≤ #Q₁ - 1`!
        have hQ1_surp_lt : traceSurplus H B.base Q₁ + 1 ≤ #Q₁ := by
          have hQ1_Z : ∀ u ∈ Q₁, u.1 ≠ B.x ∧ u.1 ≠ B.y := by
            intro u hu
            have hunx : u ≠ x₀ := mem_singleton.not.mp (mem_sdiff.mp (hQ1_sub_Cx hu)).2
            have hv : u.1 ≠ B.x := fun h ↦ hunx (Subtype.ext h)
            exact ⟨hv, hxy ▸ hv⟩
          -- Can `#Q₁ ≥ 3`? No! Because any `IsSurplusBlock` of size ≥ 3 in `Z` has a degree-1
          -- vertex in `G*` (by Prop 6.4), contradicting `hex_tri_in_C`!
          rcases lt_or_ge #Q₁ 3 with hQ1_lt3 | hQ1_ge3
          · have hQ1_pos : 1 ≤ #Q₁ := card_pos.mpr ⟨z₁, hz₁_in_Q1⟩
            have h12_Q1 : #Q₁ = 1 ∨ #Q₁ = 2 := by omega
            rcases h12_Q1 with hQ1_1 | hQ1_2
            · rcases card_eq_one.mp hQ1_1 with ⟨u₀, hu₀_eq⟩
              have hu0_z1 : z₁ = u₀ := mem_singleton.mp (hu₀_eq ▸ hz₁_in_Q1)
              subst hu0_z1
              rw [hu₀_eq]
              have hp_emp : (({z₁} : Finset _).sym2.filter (fun p ↦ ¬ p.IsDiag)) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro p hp
                refine Sym2.ind (fun a b hp' ↦ ?_) p hp
                rcases mem_filter.mp hp' with ⟨hm, hnd_p⟩
                have h1 : a = z₁ :=
                  mem_singleton.mp ((mem_sym2_iff.mp hm) a (Sym2.mem_mk_left _ _))
                have h2 : b = z₁ :=
                  mem_singleton.mp ((mem_sym2_iff.mp hm) b (Sym2.mem_mk_right _ _))
                exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
              rw [traceSurplus_def, sum_singleton, hz₁_loop0, hp_emp, sum_empty, card_singleton]
              omega
            · -- `#Q₁ = 2`: `Q₁ = {z₁, w}` with `(surplusGraph).Adj z₁ w` and `loopMult w = 0`!
              have hcard_sdiff1 : #(Q₁ \ {z₁}) = 1 := by
                rw [card_sdiff_of_subset (singleton_subset_iff.mpr hz₁_in_Q1), hQ1_2,
                  card_singleton]
              rcases card_eq_one.mp hcard_sdiff1 with ⟨w, hw_eq⟩
              have hw_in : w ∈ Q₁ \ {z₁} := by rw [hw_eq]; simp
              have hwQ1 : w ∈ Q₁ := (mem_sdiff.mp hw_in).1
              have hw_ne_z1 : w ≠ z₁ := mem_singleton.not.mp (mem_sdiff.mp hw_in).2
              have hQ1_pair : Q₁ = {z₁, w} := by
                apply (eq_of_subset_of_card_le ?_ (by rw [hQ1_2, card_pair hw_ne_z1.symm])).symm
                intro u hu; rcases mem_insert.mp hu with rfl | hu'
                · exact hz₁_in_Q1
                · rw [mem_singleton.mp hu']; exact hwQ1
              -- `z₁` and `w` are adjacent in `surplusGraph`:
              have hadj_1w : (surplusGraph H B.base).Adj z₁ w := by
                by_contra hnot_adj
                have hcl1 : ∀ a ∈ ({z₁} : Finset _),
                    ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({z₁} : Finset _) := by
                  intro a ha b hadj
                  have hadj1 : (surplusGraph H B.base).Adj z₁ b := (mem_singleton.mp ha) ▸ hadj
                  have hbQ1 : b ∈ {z₁, w} :=
                    hQ1_pair ▸ (hQ1_blk.2 z₁ hz₁_in_Q1 b).mp hadj1.reachable
                  rcases mem_insert.mp hbQ1 with hb1 | hbw
                  · exact absurd (hb1 ▸ hadj1) ((surplusGraph H B.base).loopless.irrefl z₁)
                  · exact absurd ((mem_singleton.mp hbw) ▸ hadj1) hnot_adj
                have hw_in1 := mem_of_reachable_of_adj_closed hcl1 (mem_singleton_self z₁)
                  ((hQ1_blk.2 z₁ hz₁_in_Q1 w).mpr hwQ1)
                exact hw_ne_z1 (mem_singleton.mp hw_in1)
              -- Both `z₁` and `w` have another neighbor in `G_C` (hence in `G*`)!
              rcases hex_tri_in_C ⟨z₁, hz₁C⟩ with ⟨u₁', u₁'', hu1_ne, hadj_1a, hadj_1b, _⟩
              obtain ⟨u₁, hu1_ne_w, hadj_z1_u1⟩ :
                  ∃ u₁ : {v : V // v ∉ B.base}, u₁ ≠ w ∧
                  (traceSimpleGraph H B.base).Adj z₁ u₁ := by
                by_cases h1 : u₁'.1 = w
                · exact ⟨u₁''.1, fun h2 ↦ hu1_ne (Subtype.ext (h1.trans h2.symm)), hadj_1b⟩
                · exact ⟨u₁'.1, h1, hadj_1a⟩
              have hwC : w ∈ C := (mem_filter.mp hwQ1).1
              rcases hex_tri_in_C ⟨w, hwC⟩ with ⟨u₂', u₂'', hu2_ne, hadj_wa, hadj_wb, _⟩
              obtain ⟨u₂, hu2_ne_z1, hadj_w_u2⟩ :
                  ∃ u₂ : {v : V // v ∉ B.base}, u₂ ≠ z₁ ∧
                  (traceSimpleGraph H B.base).Adj w u₂ := by
                by_cases h1 : u₂'.1 = z₁
                · exact ⟨u₂''.1, fun h2 ↦ hu2_ne (Subtype.ext (h1.trans h2.symm)), hadj_wb⟩
                · exact ⟨u₂'.1, h1, hadj_wa⟩
              have hw_loop0 := loopMult_eq_zero_of_double_edge_and_deg_two_in_Z B hfree
                (hQ1_Z z₁ hz₁_in_Q1) (hQ1_Z w hwQ1) hadj_1w hu1_ne_w hadj_z1_u1
                hu2_ne_z1 hadj_w_u2
              have hp_pair : (({z₁, w} : Finset _).sym2.filter (fun p ↦ ¬ p.IsDiag)) =
                  {s(z₁, w)} := by
                ext p; refine Sym2.ind (fun a b ↦ ?_) p
                simp only [mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff, mem_singleton,
                  Sym2.eq_iff, mem_insert]
                constructor
                · rintro ⟨hm, hne_ab⟩
                  have ha_m := hm a (Sym2.mem_mk_left a b)
                  have hb_m := hm b (Sym2.mem_mk_right a b)
                  rcases ha_m with rfl | rfl <;> rcases hb_m with rfl | rfl
                  · exact absurd rfl hne_ab
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact absurd rfl hne_ab
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · refine ⟨fun z hz ↦ ?_, hw_ne_z1.symm⟩
                    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
                  · refine ⟨fun z hz ↦ ?_, hw_ne_z1⟩
                    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
              have hm_1w_le2 := (mult_le_two_at_Z B hfree z₁.2 (hQ1_Z z₁ hz₁_in_Q1).1
                (hQ1_Z z₁ hz₁_in_Q1).2).2 w.1 w.2 (fun h ↦ hw_ne_z1.symm (Subtype.ext h))
              rw [hQ1_pair, traceSurplus_def, sum_pair hw_ne_z1.symm, hz₁_loop0, hw_loop0,
                hp_pair, sum_singleton, edgeMultSym2_mk, card_pair hw_ne_z1.symm]
              simp only [hw_ne_z1.symm, ↓reduceIte]
              have := hadj_1w.2
              omega
          · -- `#Q₁ ≥ 3`: impossible! Extract 2-edge `surplusGraph` path `v₁ - c - v₂` in `Q₁`;
            -- Prop 6.4 forces `v₂` to have unique `G*`-neighbor `c`,
            -- contradicting `hex_tri_in_C`!
            exfalso
            have hex_u2 : ∃ u₂ ∈ Q₁, (surplusGraph H B.base).Adj z₁ u₂ := by
              by_contra hno; push Not at hno
              have hcl1 : ∀ a ∈ ({z₁} : Finset _),
                  ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({z₁} : Finset _) := by
                intro a ha b hadj
                have hadj1 : (surplusGraph H B.base).Adj z₁ b := (mem_singleton.mp ha) ▸ hadj
                exact absurd hadj1 (hno b ((hQ1_blk.2 z₁ hz₁_in_Q1 b).mp hadj1.reachable))
              have hsub1 : Q₁ ⊆ {z₁} := fun w hw ↦ mem_of_reachable_of_adj_closed hcl1
                (mem_singleton_self z₁) ((hQ1_blk.2 z₁ hz₁_in_Q1 w).mpr hw)
              have := (card_le_card hsub1).trans_eq (card_singleton z₁)
              omega
            rcases hex_u2 with ⟨u₂, hu₂Q1, hadj_12'⟩
            have hex_u3 : ∃ a ∈ ({z₁, u₂} : Finset _), ∃ u₃ ∈ Q₁ \ {z₁, u₂},
                (surplusGraph H B.base).Adj a u₃ := by
              by_contra hno; push Not at hno
              have hcl2 : ∀ a ∈ ({z₁, u₂} : Finset _),
                  ∀ b, (surplusGraph H B.base).Adj a b → b ∈ ({z₁, u₂} : Finset _) := by
                intro a ha b hadj
                have haQ1 : a ∈ Q₁ := by
                  rcases mem_insert.mp ha with rfl | ha'
                  · exact hz₁_in_Q1
                  · rw [mem_singleton.mp ha']; exact hu₂Q1
                have hbQ1 : b ∈ Q₁ := (hQ1_blk.2 a haQ1 b).mp hadj.reachable
                by_contra hb_not
                exact hno a ha b (mem_sdiff.mpr ⟨hbQ1, hb_not⟩) hadj
              have hsub2 : Q₁ ⊆ {z₁, u₂} := fun w hw ↦ mem_of_reachable_of_adj_closed hcl2
                (by simp) ((hQ1_blk.2 z₁ hz₁_in_Q1 w).mpr hw)
              have hle2 := (card_le_card hsub2).trans (card_insert_le z₁ {u₂})
              rw [card_singleton] at hle2; omega
            rcases hex_u3 with ⟨a, ha12, u₃, hu₃_sd, hadj_au3⟩
            rcases mem_sdiff.mp hu₃_sd with ⟨hu₃Q1, hu₃_not12⟩
            obtain ⟨c, hcQ1, p₁, hp₁Q1, p₂, hp₂Q1, hp12, hcp1, hcp2⟩ :
                ∃ c ∈ Q₁, ∃ p₁ ∈ Q₁, ∃ p₂ ∈ Q₁, p₁ ≠ p₂ ∧
                (surplusGraph H B.base).Adj c p₁ ∧ (surplusGraph H B.base).Adj c p₂ := by
              rcases mem_insert.mp ha12 with rfl | ha2
              · exact ⟨z₁, hz₁_in_Q1, u₂, hu₂Q1, u₃, hu₃Q1,
                  fun h ↦ hu₃_not12 (h ▸ by simp), hadj_12', hadj_au3⟩
              · rw [mem_singleton.mp ha2] at hadj_au3
                exact ⟨u₂, hu₂Q1, z₁, hz₁_in_Q1, u₃, hu₃Q1,
                  fun h ↦ hu₃_not12 (h ▸ by simp), hadj_12'.symm, hadj_au3⟩
            have hcZ := hQ1_Z c hcQ1
            have hp₂Z := hQ1_Z p₂ hp₂Q1
            rcases multiedge_mem_Z_pair B hfree c.2 hcZ.1 hcZ.2 p₁.2
              (fun h ↦ hcp1.1 (Subtype.ext h)) hcp1.2 with ⟨i, hiB, j, hjB, hij, _, _, hZc⟩
            have he_cp1 := mem_edges_of_multiedge_and_label_pair B hfree c.2 hcZ.1 hcZ.2 p₁.2
              (fun h ↦ hcp1.1 (Subtype.ext h)) hij hZc hcp1.2
            have he_cp2 := mem_edges_of_multiedge_and_label_pair B hfree c.2 hcZ.1 hcZ.2 p₂.2
              (fun h ↦ hcp2.1 (Subtype.ext h)) hij hZc hcp2.2
            have hp64 := no_further_edge_or_loop_of_double_edge_path B hfree p₁.2 c.2 p₂.2
              hp₂Z.1 hp₂Z.2 (fun h ↦ hcp1.1.symm (Subtype.ext h)) (fun h ↦ hp12 (Subtype.ext h))
              (fun h ↦ hcp2.1 (Subtype.ext h)) hiB hjB hij
              (by rw [finset_triple_swap23]; exact he_cp1.1)
              (by rw [finset_triple_swap23]; exact he_cp1.2)
              he_cp2.1 he_cp2.2
            rcases hex_tri_in_C ⟨p₂, (mem_filter.mp hp₂Q1).1⟩ with
              ⟨q₁, q₂, hq12, hp2q1, hp2q2, _⟩
            by_cases hq1c : q₁.1 = c
            · have hq2_nec : q₂.1.1 ≠ c.1 := fun h ↦ hq12 (Subtype.ext (hq1c.trans
                (Subtype.ext h).symm))
              exact hp64.2.2 q₂.1 hq2_nec hp2q2
            · exact hp64.2.2 q₁.1 (fun h ↦ hq1c (Subtype.ext h)) hp2q1
        -- 4. Partition `C` into `{x₀}` (`surplus = 2`), `Q₁` (`surplus ≤ #Q₁ - 1`), and
        -- `R₂ := C \ ({x₀} ∪ Q₁)` (`surplus ≤ #R₂`)!
        have hQx_single : Q_x = {x₀} := by simp [Q_x, hLx_emp]
        have hx_surp2 : traceSurplus H B.base {x₀} = 2 := by
          rw [← hQx_single, hQx_surp, hQx_single, card_singleton]
        have hdisj_x_Q1 : Disjoint ({x₀} : Finset _) Q₁ :=
          disjoint_singleton_left.mpr fun hxQ1 ↦
            (mem_sdiff.mp (hQ1_sub_Cx hxQ1)).2 (mem_singleton_self x₀)
        have hno_cross_x_Q1 : ∀ u ∈ ({x₀} : Finset _), ∀ w ∈ Q₁,
            ¬ (surplusGraph H B.base).Adj u w := by
          intro u hu w _ hadj
          have hadj_x : (surplusGraph H B.base).Adj x₀ w := (mem_singleton.mp hu) ▸ hadj
          have hwL : w ∈ L_x := mem_filter.mpr ⟨(hC.2 x₀ hxC w).mp
            (surplusGraph_le_traceSimpleGraph H B.base hadj_x).reachable, hadj_x⟩
          rw [hLx_emp] at hwL
          exact notMem_empty w hwL
        set U₁ := ({x₀} : Finset _) ∪ Q₁
        have hU1_sub : U₁ ⊆ C :=
          union_subset (singleton_subset_iff.mpr hxC) (filter_subset _ C)
        have hU1_closed : ∀ u ∈ U₁, ∀ w, (surplusGraph H B.base).Adj u w → w ∈ U₁ := by
          intro u hu w hadj
          rcases mem_union.mp hu with hux | huQ1
          · have := hQx_closed u (hQx_single.symm ▸ hux) w hadj
            rw [hQx_single] at this
            exact mem_union_left _ this
          · exact mem_union_right _ ((hQ1_blk.2 u huQ1 w).mp hadj.reachable)
        set R₂ := C \ U₁
        have hdisj_U1_R2 : Disjoint U₁ R₂ := disjoint_sdiff_self_right
        have hunion_C : U₁ ∪ R₂ = C := union_sdiff_of_subset hU1_sub
        have hno_cross_U1_R2 : ∀ u ∈ U₁, ∀ w ∈ R₂, ¬ (surplusGraph H B.base).Adj u w :=
          fun u hu w hwR hadj ↦ (mem_sdiff.mp hwR).2 (hU1_closed u hu w hadj)
        have hR2_closed : ∀ u ∈ R₂, ∀ w, (surplusGraph H B.base).Adj u w → w ∈ R₂ := by
          intro u huR w hadj
          exact mem_sdiff.mpr ⟨(isSurplusClosed_of_isTraceComponent hC) u (mem_sdiff.mp huR).1 w
            hadj, fun hwU ↦ hno_cross_U1_R2 w hwU u huR hadj.symm⟩
        have hR2_sub_Z : R₂ ⊆ C \ {x₀} := fun u hu ↦
          mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
            fun hx ↦ (mem_sdiff.mp hu).2 (mem_union_left _ hx)⟩
        have hR2_good := hgood_sub_Z R₂ hR2_sub_Z hR2_closed
        have hsurp_U1 := traceSurplus_union_of_no_cross_multiedge H B.base hdisj_x_Q1
          hno_cross_x_Q1
        change traceSurplus H B.base U₁ = _ at hsurp_U1
        have hsurp_C := traceSurplus_union_of_no_cross_multiedge H B.base hdisj_U1_R2
          hno_cross_U1_R2
        rw [hunion_C] at hsurp_C
        have hcard_C : #C = 1 + #Q₁ + #R₂ := by
          rw [← hunion_C, card_union_of_disjoint hdisj_U1_R2,
            card_union_of_disjoint hdisj_x_Q1, card_singleton]
        omega
  · -- `x₀ ∉ C`: `C ⊆ Z`!
    refine ⟨card_traceSubEdges_le_componentBound_of_subset_Z B hfree hC fun u hu ↦ ?_,
      fun hx ↦ absurd hx hxC⟩
    have hunx : u ≠ x₀ := fun h ↦ hxC (h ▸ hu)
    have hv : u.1 ≠ B.x := fun h ↦ hunx (Subtype.ext h)
    exact ⟨hv, hxy ▸ hv⟩

/-- **Repaired Subclaim 3 of Lemma 8 (`main.tex:285–295`)**: if
`k4MinusEdge.Embeds H`, `¬ completeTripleFour.Embeds H`, `¬ ContainsBoundedBergeK4 H 9`, and
`6 ≤ Fintype.card V`, then there exists `A ∈ H.edges` with
`#(traceEdges H A) ≤ traceBound (Fintype.card V - 3)`. -/
theorem exists_base_traceEdges_le_of_k4MinusEdge_without_k4 {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 6 ≤ Fintype.card V)
    (hk4m : k4MinusEdge.Embeds H) (hk4_free : ¬ completeTripleFour.Embeds H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    ∃ A ∈ H.edges, #(traceEdges H A) ≤ traceBound (Fintype.card V - 3) := by
  classical
  rcases BergeTriangle.exists_of_k4MinusEdge hk4m with ⟨B, hxy⟩
  refine ⟨B.base, B.base_mem, ?_⟩
  have huniv_le := card_traceSubEdges_le_componentBound_of_closed
    (U := (univ : Finset {v : V // v ∉ B.base})) (fun _ _ _ _ ↦ mem_univ _)
    (fun C hC _ ↦
      (component_traceSubEdges_and_surplus_of_k4MinusEdge_without_k4 B hxy hk4_free hfree hC).1)
  rw [traceSubEdges_univ, card_traceVerts_univ, B.card_base,
    componentBound_eq_traceBound (by omega)] at huniv_le
  exact huniv_le

end Subclaim3

/-! ### 2. Master Trace Bound (`exists_base_traceEdges_le_traceBound`) -/

/-- **Master Trace Bound**: for every triple system `H` on $n \ge 7$ vertices with at least
$f(n) + 1$ triples and no Berge-$K_4$ spanning at most $9$ vertices, there exists a base triple
`A ∈ H.edges` such that `#(traceEdges H A) ≤ traceBound (Fintype.card V - 3)`. -/
theorem exists_base_traceEdges_le_traceBound {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 7 ≤ Fintype.card V)
    (hedges : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    ∃ A ∈ H.edges, #(traceEdges H A) ≤ traceBound (Fintype.card V - 3) := by
  by_cases hk4 : completeTripleFour.Embeds H
  · rcases exists_base_traceEdges_le_of_completeTripleFour hfree hk4 with ⟨A, hA, hle⟩
    refine ⟨A, hA, hle.trans ?_⟩
    have hm4 : 4 ≤ Fintype.card V - 3 := by omega
    have h4 : Fintype.card V - 4 = (Fintype.card V - 3) - 1 := by omega
    rw [h4]
    exact three_add_componentBound_sub_one_le_traceBound hm4
  · by_cases hk4m : k4MinusEdge.Embeds H
    · exact exists_base_traceEdges_le_of_k4MinusEdge_without_k4 (by omega) hk4m hk4 hfree
    · rcases exists_k4MinusEdge_or_tightPath (by omega) hedges with hk4m' | hp5
      · exact absurd hk4m' hk4m
      · exact exists_base_traceEdges_le_of_k4MinusEdge_free (by omega) hk4m hfree hp5

end Papers.arxiv_1807_11211
