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

public import Papers.arxiv_1807_11211.TraceMultigraph

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berge-Triangles and Propositions 4, 5, and 6 (`arXiv:1807.11211v1`)

Formalizes Section 2's Berge-triangle dichotomy and trace label structure in $Z$ from
András Gyárfás, *The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`):

1. **Proposition 4 (`main.tex:171–177`)**: star-forest edge bound for
   $\{K_3, P_4\}$-free simple graphs (`card_edgeFinset_le_pred_of_cliqueFree_three_and_no_p4`)
   and existence of $K_4^3 - e$ or a $5$-vertex tight path (`exists_k4MinusEdge_or_tightPath`).
2. **Proposition 5 (`main.tex:191–195`)**: `BergeTriangle`,
   `no_distinct_representatives_at_Z`, and `no_distinct_representatives_perm_at_Z`.
3. **Proposition 6 (`main.tex:199–208`)**: $Z_\emptyset$ isolation,
   `mult_le_two_at_Z`, `double_loop_isolated_at_Z`, `multiedge_mem_Z_pair`, and
   `no_further_edge_or_loop_of_double_edge_path`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Proposition 4 (`main.tex:171–177`): Star Forests -/

section Proposition4

universe u

/-- `HasPathFour G` holds when the simple graph `G` contains a $4$-vertex path $P_4$. -/
def HasPathFour {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ u₀ u₁ u₂ u₃ : W, [u₀, u₁, u₂, u₃].Nodup ∧ G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃

/-- **Star-forest edge bound (`main.tex:174–175`)**: any simple graph `G` on a finite vertex type
`W` that is triangle-free (`CliqueFree 3`) and $P_4$-free (`¬ HasPathFour G`) has at most
`Fintype.card W - 1` edges. -/
theorem card_edgeFinset_le_pred_of_cliqueFree_three_and_no_p4 {W : Type u} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hp4 : ¬ HasPathFour G) :
    #G.edgeFinset ≤ Fintype.card W - 1 := by
  classical
  suffices ∀ m (U : Type u) [Fintype U] (L : SimpleGraph U) [DecidableRel L.Adj],
      Fintype.card U = m → L.CliqueFree 3 → ¬ HasPathFour L → #L.edgeFinset ≤ m - 1 from
    this (Fintype.card W) W G rfl htri hp4
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U _ L _ hm hLtri hLp4
    rcases isEmpty_or_nonempty U with hEmp | hNe
    · have hm0 : m = 0 := by rw [← hm]; exact Fintype.card_eq_zero
      subst hm0
      have he0 : L.edgeFinset = ∅ := eq_empty_of_isEmpty _
      simp [he0]
    · -- Pick a vertex `c` maximizing `L.degree`.
      obtain ⟨c, _, hc_max⟩ := exists_max_image (univ : Finset U) (fun v ↦ L.degree v)
        univ_nonempty
      by_cases hdeg0 : L.degree c = 0
      · have hall0 : ∀ v : U, L.degree v = 0 := fun v ↦
          Nat.eq_zero_of_le_zero ((hc_max v (mem_univ v)).trans_eq hdeg0)
        have h2e := L.sum_degrees_eq_twice_card_edges
        have hsum0 : ∑ v : U, L.degree v = 0 := sum_eq_zero fun v _ ↦ hall0 v
        omega
      · set N := L.neighborFinset c
        have hcN : c ∉ N := L.notMem_neighborFinset_self c
        set S := insert c N
        -- No edge inside `N` (by triangle-freeness).
        have hN_indep : ∀ u ∈ N, ∀ w ∈ N, ¬ L.Adj u w := by
          intro u hu w hw hadj
          have hcu : L.Adj c u := (L.mem_neighborFinset _ _).mp hu
          have hcw : L.Adj c w := (L.mem_neighborFinset _ _).mp hw
          have hne_uw : u ≠ w := L.ne_of_adj hadj
          refine hLtri {c, u, w} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact hcu
            · exact hcw
            · exact hcu.symm
            · exact absurd rfl hxy
            · exact hadj
            · exact hcw.symm
            · exact hadj.symm
            · exact absurd rfl hxy
          · rw [card_insert_of_notMem (by simp [L.ne_of_adj hcu, L.ne_of_adj hcw]),
              card_pair hne_uw]
        -- No edge crosses between `S = insert c N` and `univ \ S`.
        have hno_cross : ∀ u ∈ S, ∀ w ∉ S, ¬ L.Adj u w := by
          intro u huS w hw_notS hadj
          rcases mem_insert.mp huS with rfl | huN
          · exact hw_notS (mem_insert_of_mem ((L.mem_neighborFinset _ _).mpr hadj))
          · have hcu : L.Adj c u := (L.mem_neighborFinset _ _).mp huN
            have hwc : w ≠ c := fun h ↦ hw_notS (h ▸ mem_insert_self c N)
            have hwN : w ∉ N := fun h ↦ hw_notS (mem_insert_of_mem h)
            by_cases hdeg1 : L.degree c = 1
            · -- `u` is adjacent to both `c` and `w` (`c ≠ w`), so `L.degree u ≥ 2 > 1`!
              have hsub_u : ({c, w} : Finset U) ⊆ L.neighborFinset u := by
                intro z hz
                rcases mem_insert.mp hz with rfl | hz'
                · exact (L.mem_neighborFinset _ _).mpr hcu.symm
                · rw [mem_singleton.mp hz']
                  exact (L.mem_neighborFinset _ _).mpr hadj
              have h2 : 2 ≤ L.degree u := by
                rw [← L.card_neighborFinset_eq_degree]
                exact (card_pair hwc.symm) ▸ card_le_card hsub_u
              have hle1 : L.degree u ≤ 1 := (hc_max u (mem_univ u)).trans_eq hdeg1
              omega
            · have hdeg2 : 2 ≤ #N := by
                rw [L.card_neighborFinset_eq_degree]
                omega
              have hpos_sdiff : 0 < #(N \ {u}) := by
                rw [card_sdiff_of_subset (singleton_subset_iff.mpr huN), card_singleton]
                omega
              rcases card_pos.mp hpos_sdiff with ⟨u', hu'⟩
              rcases mem_sdiff.mp hu' with ⟨hu'N, hu'ne⟩
              have hcu' : L.Adj c u' := (L.mem_neighborFinset _ _).mp hu'N
              apply hLp4
              refine ⟨u', c, u, w, ?_, hcu'.symm, hcu, hadj⟩
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                or_false, not_or, not_false_eq_true, and_true]
              refine ⟨⟨L.ne_of_adj hcu'.symm, mem_singleton.not.mp hu'ne,
                fun h ↦ hwN (h ▸ hu'N)⟩,
                ⟨L.ne_of_adj hcu, hwc.symm⟩, L.ne_of_adj hadj⟩
        -- Partition `L.edgeFinset` into edges at `c` (`#N`) and edges inside `univ \ S`.
        set R := univ \ S
        let L_R := L.induce (R : Set U)
        have hedge_split : #L.edgeFinset = #N + #L_R.edgeFinset := by
          have hpart_e : L.edgeFinset =
              L.edgeFinset.filter (fun p ↦ c ∈ p) ∪ L.edgeFinset.filter (fun p ↦ c ∉ p) :=
            (filter_union_filter_not_eq (fun p ↦ c ∈ p) L.edgeFinset).symm
          have hdisj_e : Disjoint (L.edgeFinset.filter (fun p ↦ c ∈ p))
              (L.edgeFinset.filter (fun p ↦ c ∉ p)) :=
            disjoint_filter_filter_not _ _ _
          have hc_bij : #(L.edgeFinset.filter (fun p ↦ c ∈ p)) = #N := by
            symm
            refine card_bij (fun u _ ↦ s(c, u)) ?_ ?_ ?_
            · intro u hu
              exact mem_filter.mpr
                ⟨L.mem_edgeFinset.mpr ((L.mem_neighborFinset _ _).mp hu), Sym2.mem_mk_left c u⟩
            · intro u₁ _ u₂ _ hEq
              rcases Sym2.eq_iff.mp hEq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · rfl
            · intro p hp
              rcases mem_filter.mp hp with ⟨hpE, hcp⟩
              refine Sym2.ind (fun x y hpE' hcp' ↦ ?_) p hpE hcp
              have hadj : L.Adj x y := L.mem_edgeFinset.mp hpE'
              rcases Sym2.mem_iff.mp hcp' with rfl | rfl
              · exact ⟨y, (L.mem_neighborFinset _ _).mpr hadj, rfl⟩
              · exact ⟨x, (L.mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
          have hR_bij : #(L.edgeFinset.filter (fun p ↦ c ∉ p)) = #L_R.edgeFinset := by
            symm
            refine card_bij (fun p _ ↦ Sym2.map Subtype.val p) ?_ ?_ ?_
            · intro p hp
              refine Sym2.ind (fun u w hp' ↦ ?_) p hp
              have hadj : L_R.Adj u w := L_R.mem_edgeFinset.mp hp'
              simp only [Sym2.map_mk, mem_filter, L.mem_edgeFinset]
              refine ⟨hadj, ?_⟩
              intro hmem
              rcases Sym2.mem_iff.mp hmem with hcu | hcw
              · exact (mem_sdiff.mp u.2).2 (hcu ▸ mem_insert_self c N)
              · exact (mem_sdiff.mp w.2).2 (hcw ▸ mem_insert_self c N)
            · intro p₁ _ p₂ _ hEq
              exact Sym2.map.injective Subtype.val_injective hEq
            · intro p hp
              rcases mem_filter.mp hp with ⟨hpE, hc_not⟩
              refine Sym2.ind (fun x y hpE' hc_not' ↦ ?_) p hpE hc_not
              have hadj : L.Adj x y := L.mem_edgeFinset.mp hpE'
              have hxc : x ≠ c := fun h ↦ hc_not' (h ▸ Sym2.mem_mk_left x y)
              have hyc : y ≠ c := fun h ↦ hc_not' (h ▸ Sym2.mem_mk_right x y)
              have hxR : x ∈ R := by
                refine mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ ?_⟩
                rcases mem_insert.mp hxS with rfl | hxN
                · exact hxc rfl
                · by_cases hyS : y ∈ S
                  · rcases mem_insert.mp hyS with rfl | hyN
                    · exact hyc rfl
                    · exact hN_indep x hxN y hyN hadj
                  · exact hno_cross x hxS y hyS hadj
              have hyR : y ∈ R := by
                refine mem_sdiff.mpr ⟨mem_univ y, fun hyS ↦ ?_⟩
                exact hno_cross y hyS x (mem_sdiff.mp hxR).2 hadj.symm
              exact ⟨s(⟨x, hxR⟩, ⟨y, hyR⟩), L_R.mem_edgeFinset.mpr hadj, rfl⟩
          rw [hpart_e, card_union_of_disjoint hdisj_e, hc_bij, hR_bij]
        have hScard : #S = 1 + #N := by rw [card_insert_of_notMem hcN, add_comm]
        have hRcard : #R + #S = m := by
          rw [← hm, ← card_univ]
          exact card_sdiff_add_card_eq_card (subset_univ S)
        have hSpos : 2 ≤ #S := by
          have : 1 ≤ #N := by rw [L.card_neighborFinset_eq_degree]; omega
          omega
        have hLR_tri : L_R.CliqueFree 3 := by
          intro C ⟨hclique, hC3⟩
          exact hLtri (C.map (Function.Embedding.subtype _))
            ⟨fun a ha b hb hab ↦ by
              rcases mem_map.mp ha with ⟨a', ha', rfl⟩
              rcases mem_map.mp hb with ⟨b', hb', rfl⟩
              exact hclique ha' hb' (fun h ↦ hab (congrArg _ h)),
             by rw [card_map, hC3]⟩
        have hLR_p4 : ¬ HasPathFour L_R := by
          rintro ⟨u₀, u₁, u₂, u₃, hnd, h01, h12, h23⟩
          apply hLp4
          refine ⟨u₀.1, u₁.1, u₂.1, u₃.1, ?_, h01, h12, h23⟩
          simpa using hnd.map Subtype.val_injective
        have hLR_le : #L_R.edgeFinset ≤ #R - 1 :=
          ih #R (by omega) ↥R L_R (Fintype.card_coe R) hLR_tri hLR_p4
        rw [hedge_split]
        omega

/-- The vertex link graph $G_H(\{v\})$ of a vertex `v` in a $3$-uniform hypergraph `H`
(`main.tex:144`). -/
def vertexLinkGraph {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (v : V) :
    SimpleGraph {w : V // w ≠ v} where
  Adj x y := x ≠ y ∧ {v, x.1, y.1} ∈ H.edges
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    have heq : ({v, y.1, x.1} : Finset V) = {v, x.1, y.1} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    exact heq ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `vertexLinkGraph H v`. -/
local instance instDecidableRelVertexLinkGraphAdj {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    DecidableRel (vertexLinkGraph H v).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ {v, x.1, y.1} ∈ H.edges))

/-- The number of edges in `vertexLinkGraph H v` equals `H.degree v`. -/
theorem card_edgeFinset_vertexLinkGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    #(vertexLinkGraph H v).edgeFinset = H.degree v := by
  classical
  rw [degree_def, incEdges_def]
  refine card_bij (fun p _ ↦ insert v (p.map Subtype.val).toFinset) ?_ ?_ ?_
  · intro p hp
    refine Sym2.ind (fun x y hp' ↦ ?_) p hp
    have hadj : (vertexLinkGraph H v).Adj x y := (vertexLinkGraph H v).mem_edgeFinset.mp hp'
    have hset : insert v (Sym2.map Subtype.val s(x, y)).toFinset = {v, x.1, y.1} := by
      ext z; simp
    rw [hset]
    exact mem_filter.mpr ⟨hadj.2, by simp⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    refine Sym2.ind (fun x₁ y₁ h1 ↦ Sym2.ind (fun x₂ y₂ h2 hEq' ↦ ?_) p₂ hp₂) p₁ hp₁ hEq
    have hset1 : insert v (Sym2.map Subtype.val s(x₁, y₁)).toFinset = {v, x₁.1, y₁.1} := by
      ext z; simp
    have hset2 : insert v (Sym2.map Subtype.val s(x₂, y₂)).toFinset = {v, x₂.1, y₂.1} := by
      ext z; simp
    rw [hset1, hset2] at hEq'
    have hsdiff : ({v, x₁.1, y₁.1} : Finset V) \ {v} = {x₁.1, y₁.1} := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hzv⟩ ↦ h.elim (fun hv ↦ absurd hv hzv) id,
        fun h ↦ ⟨Or.inr h, h.elim (fun hx ↦ hx ▸ x₁.2) (fun hy ↦ hy ▸ y₁.2)⟩⟩
    have hsdiff2 : ({v, x₂.1, y₂.1} : Finset V) \ {v} = {x₂.1, y₂.1} := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, hzv⟩ ↦ h.elim (fun hv ↦ absurd hv hzv) id,
        fun h ↦ ⟨Or.inr h, h.elim (fun hx ↦ hx ▸ x₂.2) (fun hy ↦ hy ▸ y₂.2)⟩⟩
    have hpair : ({x₁.1, y₁.1} : Finset V) = {x₂.1, y₂.1} := by
      rw [← hsdiff, ← hsdiff2, hEq']
    have hx1 : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by rw [← hpair]; simp
    have hy1 : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by rw [← hpair]; simp
    have hne1 : x₁ ≠ y₁ := ((vertexLinkGraph H v).mem_edgeFinset.mp h1).1
    rcases mem_insert.mp hx1 with hx | hx <;> rcases mem_insert.mp hy1 with hy | hy
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hne1
    · rw [Subtype.ext hx, Subtype.ext (mem_singleton.mp hy)]
    · rw [Subtype.ext (mem_singleton.mp hx), Subtype.ext hy, Sym2.eq_swap]
    · exact absurd (Subtype.ext ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)) hne1
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hve⟩
    have hc2 : #(e \ {v}) = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hve), H.edge_card e heH, card_singleton]
    rcases card_eq_two.mp hc2 with ⟨a, b, hab, hsdiff⟩
    have ha_in : a ∈ e \ {v} := by rw [hsdiff]; exact mem_insert_self a {b}
    have hb_in : b ∈ e \ {v} := by rw [hsdiff]; exact mem_insert_of_mem (mem_singleton_self b)
    have hav : a ≠ v := mem_singleton.not.mp (mem_sdiff.mp ha_in).2
    have hbv : b ≠ v := mem_singleton.not.mp (mem_sdiff.mp hb_in).2
    have he_eq : {v, a, b} = e := by
      ext z
      by_cases hzv : z = v
      · subst hzv; simp [hve]
      · have hz_iff : z ∈ e ↔ z ∈ e \ {v} := by simp [hzv]
        rw [hz_iff, hsdiff]
        simp [hzv]
    let x : {w : V // w ≠ v} := ⟨a, hav⟩
    let y : {w : V // w ≠ v} := ⟨b, hbv⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
    refine ⟨s(x, y), (vertexLinkGraph H v).mem_edgeFinset.mpr ⟨hxy, he_eq ▸ heH⟩, ?_⟩
    rw [← he_eq]
    ext z; simp [x, y]

private lemma embeds_k4MinusEdge_of_not_cliqueFree_three {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} (h : ¬ (vertexLinkGraph H v).CliqueFree 3) :
    k4MinusEdge.Embeds H := by
  classical
  rw [SimpleGraph.CliqueFree] at h
  push Not at h
  rcases h with ⟨T, ⟨hclique, hT3⟩⟩
  rcases card_eq_three.mp hT3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h1 : (vertexLinkGraph H v).Adj x y := hclique (by simp) (by simp) hxy
  have h2 : (vertexLinkGraph H v).Adj x z := hclique (by simp) (by simp) hxz
  have h3 : (vertexLinkGraph H v).Adj y z := hclique (by simp) (by simp) hyz
  let f : Fin 4 → V := ![x.1, v, y.1, z.1]
  have hfinj : Function.Injective f := by
    have hxv := x.2; have hyv := y.2; have hzv := z.2
    have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hxz' : x.1 ≠ z.1 := fun h ↦ hxz (Subtype.ext h)
    have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Subtype.ext h)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  simp only [k4MinusEdge_edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have heq : ({0, 1, 2} : Finset (Fin 4)).image f = {v, x.1, y.1} := by
      ext u; simp [f, or_left_comm]
    rw [heq]; exact h1.2
  · have heq : ({0, 1, 3} : Finset (Fin 4)).image f = {v, x.1, z.1} := by
      ext u; simp [f, or_left_comm]
    rw [heq]; exact h2.2
  · have heq : ({1, 2, 3} : Finset (Fin 4)).image f = {v, y.1, z.1} := by
      ext u; simp [f]
    rw [heq]; exact h3.2

private lemma tightPath_three_five_edges_iff (e : Finset (Fin 5)) :
    e ∈ (tightPath 3 5).edges ↔ e = {0, 1, 2} ∨ e = {1, 2, 3} ∨ e = {2, 3, 4} := by
  rw [mem_tightPath_edges_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | _ | _ | i
    · left
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega
    · right; left
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega
    · right; right
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega
    · omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, by decide, ?_⟩
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega
    · refine ⟨1, by decide, ?_⟩
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega
    · refine ⟨2, by decide, ?_⟩
      ext j; simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton]; omega

private lemma embeds_tightPath_of_hasPathFour {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} (h : HasPathFour (vertexLinkGraph H v)) :
    (tightPath 3 5).Embeds H := by
  rcases h with ⟨u₀, u₁, u₂, u₃, hnd, h01, h12, h23⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hn01, hn02, hn03⟩, ⟨hn12, hn13⟩, hn23, -⟩
  let f : Fin 5 → V := ![u₀.1, u₁.1, v, u₂.1, u₃.1]
  have hfinj : Function.Injective f := by
    have hv0 := u₀.2; have hv1 := u₁.2; have hv2 := u₂.2; have hv3 := u₃.2
    have h01' : u₀.1 ≠ u₁.1 := fun e ↦ hn01 (Subtype.ext e)
    have h02' : u₀.1 ≠ u₂.1 := fun e ↦ hn02 (Subtype.ext e)
    have h03' : u₀.1 ≠ u₃.1 := fun e ↦ hn03 (Subtype.ext e)
    have h12' : u₁.1 ≠ u₂.1 := fun e ↦ hn12 (Subtype.ext e)
    have h13' : u₁.1 ≠ u₃.1 := fun e ↦ hn13 (Subtype.ext e)
    have h23' : u₂.1 ≠ u₃.1 := fun e ↦ hn23 (Subtype.ext e)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases (tightPath_three_five_edges_iff e).mp he with rfl | rfl | rfl
  · have heq : ({0, 1, 2} : Finset (Fin 5)).image f = {v, u₀.1, u₁.1} := by
      ext w; simp [f, or_comm, or_left_comm]
    rw [heq]; exact h01.2
  · have heq : ({1, 2, 3} : Finset (Fin 5)).image f = {v, u₁.1, u₂.1} := by
      ext w; simp [f, or_left_comm]
    rw [heq]; exact h12.2
  · have heq : ({2, 3, 4} : Finset (Fin 5)).image f = {v, u₂.1, u₃.1} := by
      ext w; simp [f]
    rw [heq]; exact h23.2

/-- **Proposition 4 (`main.tex:171–177`)**: every triple system `H` on
$n \ge 6$ vertices with at least $f(n) + 1$ triples contains either $K_4^3 - e$ (`k4MinusEdge`) or
a $5$-vertex tight path (`tightPath 3 5`). -/
theorem exists_k4MinusEdge_or_tightPath {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : 6 ≤ Fintype.card V)
    (hedges : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges) :
    k4MinusEdge.Embeds H ∨ (tightPath 3 5).Embeds H := by
  set n := Fintype.card V
  have hgt_deg : n * (n - 2) < 3 * (balancedPartiteCount n + 1) := by
    obtain ⟨k, r, hr, hnr⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
      ⟨n / 3, n % 3, Nat.mod_lt n (by decide), (Nat.div_add_mod n 3).symm⟩
    have hk2 : 2 ≤ k := by omega
    rcases r with _ | _ | _
    · rw [Nat.add_zero] at hnr
      rw [hnr, balancedPartiteCount_three_mul]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [show 3 * (2 + d) - 2 = 3 * d + 4 by omega]
      have hd3 : 0 ≤ d ^ 3 := Nat.zero_le _
      nlinarith
    · rw [hnr, balancedPartiteCount_three_mul_add_one]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [show 3 * (2 + d) + 1 - 2 = 3 * d + 5 by omega]
      have hd3 : 0 ≤ d ^ 3 := Nat.zero_le _
      nlinarith
    · rcases Nat.lt_succ_iff_lt_or_eq.mp
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)) with hlt | rfl
      · omega
      · rw [hnr, balancedPartiteCount_three_mul_add_two]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
        rw [show 3 * (2 + d) + 2 - 2 = 3 * d + 6 by omega]
        have hd3 : 0 ≤ d ^ 3 := Nat.zero_le _
        nlinarith
  have hex_v : ∃ v : V, n - 1 ≤ H.degree v := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ v : V, H.degree v ≤ n * (n - 2) := by
      calc ∑ v : V, H.degree v
          ≤ ∑ _v : V, (n - 2) := sum_le_sum fun v _ ↦ by
            have := hno v
            omega
        _ = n * (n - 2) := by rw [sum_const, card_univ, smul_eq_mul]
    have hhand := H.sum_degree_eq_mul_card_edges
    omega
  rcases hex_v with ⟨v, hv_deg⟩
  by_cases htri : (vertexLinkGraph H v).CliqueFree 3
  · by_cases hp4 : HasPathFour (vertexLinkGraph H v)
    · exact Or.inr (embeds_tightPath_of_hasPathFour hp4)
    · exfalso
      have hsf := card_edgeFinset_le_pred_of_cliqueFree_three_and_no_p4 htri hp4
      have hcard_link : Fintype.card {w : V // w ≠ v} = n - 1 := by
        rw [← card_univ]
        have hbij : #(univ : Finset {w : V // w ≠ v}) = #((univ : Finset V).erase v) :=
          card_bij (fun w _ ↦ w.1) (fun w _ ↦ mem_erase.mpr ⟨w.2, mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun x hx ↦ ⟨⟨x, (mem_erase.mp hx).1⟩, mem_univ _, rfl⟩)
        rw [hbij, card_erase_of_mem (mem_univ v), card_univ]
      rw [card_edgeFinset_vertexLinkGraph, hcard_link] at hsf
      omega
  · exact Or.inl (embeds_k4MinusEdge_of_not_cliqueFree_three htri)

end Proposition4

/-! ### 4. Berge-triangles and Propositions 5–6 (`main.tex:179–212`) -/

section Propositions5And6

variable {V : Type*} [DecidableEq V]

/-- A **Berge-triangle** configuration $B = \{v_1 v_2 v_3, v_1 v_2 x, v_2 v_3 y\}$ in `H`
(`main.tex:179–183`). -/
structure BergeTriangle (H : UniformHypergraph 3 V) where
  /-- First vertex of the base triple `A = {v₁, v₂, v₃}`. -/
  v₁ : V
  /-- Middle shared vertex of the base triple `A = {v₁, v₂, v₃}`. -/
  v₂ : V
  /-- Third vertex of the base triple `A = {v₁, v₂, v₃}`. -/
  v₃ : V
  /-- Apex vertex outside `A` forming the left loop `{v₁, v₂, x}`. -/
  x : V
  /-- Apex vertex outside `A` forming the right loop `{v₂, v₃, y}`. -/
  y : V
  /-- Distinctness `v₁ ≠ v₂`. -/
  ne₁₂ : v₁ ≠ v₂
  /-- Distinctness `v₁ ≠ v₃`. -/
  ne₁₃ : v₁ ≠ v₃
  /-- Distinctness `v₂ ≠ v₃`. -/
  ne₂₃ : v₂ ≠ v₃
  /-- `x` lies outside `{v₁, v₂, v₃}`. -/
  x_not_mem : x ∉ ({v₁, v₂, v₃} : Finset V)
  /-- `y` lies outside `{v₁, v₂, v₃}`. -/
  y_not_mem : y ∉ ({v₁, v₂, v₃} : Finset V)
  /-- `{v₁, v₂, v₃}` is an edge of `H`. -/
  base_mem : ({v₁, v₂, v₃} : Finset V) ∈ H.edges
  /-- `{v₁, v₂, x}` is an edge of `H`. -/
  left_loop_mem : ({v₁, v₂, x} : Finset V) ∈ H.edges
  /-- `{v₂, v₃, y}` is an edge of `H`. -/
  right_loop_mem : ({v₂, v₃, y} : Finset V) ∈ H.edges

/-- The $3$-element base triple $A = \{v_1, v_2, v_3\}$ of a `BergeTriangle`. -/
@[expose]
def BergeTriangle.base {H : UniformHypergraph 3 V} (B : BergeTriangle H) : Finset V :=
  {B.v₁, B.v₂, B.v₃}

/-- Definitional equation for `BergeTriangle.base`. -/
theorem BergeTriangle.base_def {H : UniformHypergraph 3 V} (B : BergeTriangle H) :
    B.base = {B.v₁, B.v₂, B.v₃} := rfl

/-- `#B.base = 3`. -/
theorem BergeTriangle.card_base {H : UniformHypergraph 3 V} (B : BergeTriangle H) :
    #B.base = 3 := by
  rw [BergeTriangle.base, card_insert_of_notMem (by simp [B.ne₁₂, B.ne₁₃]), card_pair B.ne₂₃]

/-- Construct a `BergeTriangle H` with `x = y` from `k4MinusEdge.Embeds H`. -/
theorem BergeTriangle.exists_of_k4MinusEdge {H : UniformHypergraph 3 V}
    (h : k4MinusEdge.Embeds H) :
    ∃ B : BergeTriangle H, B.x = B.y := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have hm012 : ({f 0, f 1, f 2} : Finset V) ∈ H.edges := by
    have := (isHom_iff.mp hhom) {0, 1, 2} (by decide)
    simpa [image_insert, image_singleton] using this
  have hm013 : ({f 0, f 1, f 3} : Finset V) ∈ H.edges := by
    have := (isHom_iff.mp hhom) {0, 1, 3} (by decide)
    simpa [image_insert, image_singleton] using this
  have hm123 : ({f 1, f 2, f 3} : Finset V) ∈ H.edges := by
    have := (isHom_iff.mp hhom) {1, 2, 3} (by decide)
    simpa [image_insert, image_singleton] using this
  refine ⟨{ v₁ := f 0, v₂ := f 1, v₃ := f 2, x := f 3, y := f 3,
            ne₁₂ := hinj.ne (by decide), ne₁₃ := hinj.ne (by decide),
            ne₂₃ := hinj.ne (by decide),
            x_not_mem := by simp [hinj.eq_iff],
            y_not_mem := by simp [hinj.eq_iff],
            base_mem := hm012, left_loop_mem := hm013, right_loop_mem := hm123 }, rfl⟩

/-- Construct a `BergeTriangle H` with `x ≠ y` from `(tightPath 3 5).Embeds H`. -/
theorem BergeTriangle.exists_of_tightPath {H : UniformHypergraph 3 V}
    (h : (tightPath 3 5).Embeds H) :
    ∃ B : BergeTriangle H, B.x ≠ B.y := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have hm123 : ({f 1, f 2, f 3} : Finset V) ∈ H.edges := by
    have hmem : ({1, 2, 3} : Finset (Fin 5)) ∈ (tightPath 3 5).edges :=
      (tightPath_three_five_edges_iff _).mpr (Or.inr (Or.inl rfl))
    have := (isHom_iff.mp hhom) {1, 2, 3} hmem
    simpa [image_insert, image_singleton] using this
  have hm120 : ({f 1, f 2, f 0} : Finset V) ∈ H.edges := by
    have hmem : ({0, 1, 2} : Finset (Fin 5)) ∈ (tightPath 3 5).edges :=
      (tightPath_three_five_edges_iff _).mpr (Or.inl rfl)
    have := (isHom_iff.mp hhom) {0, 1, 2} hmem
    have heq : ({f 0, f 1, f 2} : Finset V) = {f 1, f 2, f 0} := by
      ext u; simp [or_comm, or_left_comm]
    rw [← heq]
    simpa [image_insert, image_singleton] using this
  have hm234 : ({f 2, f 3, f 4} : Finset V) ∈ H.edges := by
    have hmem : ({2, 3, 4} : Finset (Fin 5)) ∈ (tightPath 3 5).edges :=
      (tightPath_three_five_edges_iff _).mpr (Or.inr (Or.inr rfl))
    have := (isHom_iff.mp hhom) {2, 3, 4} hmem
    simpa [image_insert, image_singleton] using this
  refine ⟨{ v₁ := f 1, v₂ := f 2, v₃ := f 3, x := f 0, y := f 4,
            ne₁₂ := hinj.ne (by decide), ne₁₃ := hinj.ne (by decide),
            ne₂₃ := hinj.ne (by decide),
            x_not_mem := by simp [hinj.eq_iff],
            y_not_mem := by simp [hinj.eq_iff],
            base_mem := hm123, left_loop_mem := hm120, right_loop_mem := hm234 },
          hinj.ne (by decide)⟩

/-- **Proposition 5 (`main.tex:191–196`)**: if `H` has no Berge-$K_4$ spanning at
most $9$ vertices, `B` is a Berge-triangle in `H`, `z ∉ B.base ∪ {B.x, B.y}` (`z ∈ Z`), and
`e₁, e₂, e₃` are three pairwise-distinct trace edges in `traceEdges H B.base` containing `z`,
then `(B.v₁, B.v₂, B.v₃)` cannot belong to `(e₁, e₂, e₃)` respectively (i.e., their labels
`e_r ∩ B.base` admit no system of distinct representatives). -/
theorem no_distinct_representatives_at_Z {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z : V} (hz_base : z ∉ B.base) (hzx : z ≠ B.x) (hzy : z ≠ B.y)
    {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ traceEdges H B.base) (he₂ : e₂ ∈ traceEdges H B.base)
    (he₃ : e₃ ∈ traceEdges H B.base)
    (hne₁₂ : e₁ ≠ e₂) (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃)
    (hz₁ : z ∈ e₁) (hz₂ : z ∈ e₂) (hz₃ : z ∈ e₃) :
    ¬ (B.v₁ ∈ e₁ ∧ B.v₂ ∈ e₂ ∧ B.v₃ ∈ e₃) := by
  rintro ⟨hv1, hv2, hv3⟩
  apply hfree
  -- The 3 triples of `B` avoid `z` (`z ∉ B.base ∪ {B.x, B.y}`), whereas `e₁, e₂, e₃` contain `z`.
  have hz_not_b0 : z ∉ ({B.v₁, B.v₂, B.v₃} : Finset V) := hz_base
  have hz_not_b1 : z ∉ ({B.v₁, B.v₂, B.x} : Finset V) := by
    simp only [BergeTriangle.base, mem_insert, mem_singleton, not_or] at hz_base ⊢
    exact ⟨hz_base.1, hz_base.2.1, hzx⟩
  have hz_not_b2 : z ∉ ({B.v₂, B.v₃, B.y} : Finset V) := by
    simp only [BergeTriangle.base, mem_insert, mem_singleton, not_or] at hz_base ⊢
    exact ⟨hz_base.2.1, hz_base.2.2, hzy⟩
  have hb01 : ({B.v₁, B.v₂, B.v₃} : Finset V) ≠ {B.v₁, B.v₂, B.x} := fun h ↦ by
    apply B.x_not_mem
    rw [h]; simp
  have hb02 : ({B.v₁, B.v₂, B.v₃} : Finset V) ≠ {B.v₂, B.v₃, B.y} := fun h ↦ by
    apply B.y_not_mem
    rw [h]; simp
  have hb12 : ({B.v₁, B.v₂, B.x} : Finset V) ≠ {B.v₂, B.v₃, B.y} := fun h ↦ by
    have hv1_mem : B.v₁ ∈ ({B.v₂, B.v₃, B.y} : Finset V) := by rw [← h]; simp
    rcases mem_insert.mp hv1_mem with h1 | h2
    · exact B.ne₁₂ h1
    · rcases mem_insert.mp h2 with h2' | h3'
      · exact B.ne₁₃ h2'
      · exact B.y_not_mem (by rw [← mem_singleton.mp h3']; simp)
  -- Vertex bound: `B.base ∪ {B.x, B.y, z} ∪ (e₁ \ {z}) ∪ ...` has at most `6 + 3 = 9` vertices!
  let S : Finset V := ({B.v₁, B.v₂, B.v₃, B.x, B.y, z} : Finset V) ∪
    ((e₁ \ (B.base ∪ {z})) ∪ (e₂ \ (B.base ∪ {z})) ∪ (e₃ \ (B.base ∪ {z})))
  have hextra_le : ∀ {e : Finset V} {w : V}, w ∈ B.base → w ∈ e → z ∈ e → e ∈ H.edges →
      #(e \ (B.base ∪ {z})) ≤ 1 := by
    intro e w hwB hwe hze heH
    have hwz : w ≠ z := fun h ↦ hz_base (h ▸ hwB)
    have hpair : ({w, z} : Finset V) ⊆ e ∩ (B.base ∪ {z}) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_inter.mpr ⟨hwe, mem_union_left _ hwB⟩
      · rw [mem_singleton.mp hu']
        exact mem_inter.mpr ⟨hze, mem_union_right _ (mem_singleton_self z)⟩
    have h2 : 2 ≤ #(e ∩ (B.base ∪ {z})) := (card_pair hwz) ▸ card_le_card hpair
    have hc := card_sdiff_add_card_inter e (B.base ∪ {z})
    rw [H.edge_card e heH] at hc
    omega
  have hS_le9 : #S ≤ 9 := by
    have hbase6 : #({B.v₁, B.v₂, B.v₃, B.x, B.y, z} : Finset V) ≤ 6 := by
      calc #({B.v₁, B.v₂, B.v₃, B.x, B.y, z} : Finset V)
          ≤ #({B.v₂, B.v₃, B.x, B.y, z} : Finset V) + 1 :=
            card_insert_le B.v₁ _
        _ ≤ (#({B.v₃, B.x, B.y, z} : Finset V) + 1) + 1 := by
            gcongr; exact card_insert_le B.v₂ _
        _ ≤ ((#({B.x, B.y, z} : Finset V) + 1) + 1) + 1 := by
            gcongr; exact card_insert_le B.v₃ _
        _ ≤ (((#({B.y, z} : Finset V) + 1) + 1) + 1) + 1 := by
            gcongr; exact card_insert_le B.x _
        _ ≤ ((((#({z} : Finset V) + 1) + 1) + 1) + 1) + 1 := by
            gcongr; exact card_insert_le B.y _
        _ = 6 := by simp
    have h1 := hextra_le (show B.v₁ ∈ B.base by simp [BergeTriangle.base]) hv1 hz₁
      (mem_traceEdges_iff.mp he₁).1
    have h2 := hextra_le (show B.v₂ ∈ B.base by simp [BergeTriangle.base]) hv2 hz₂
      (mem_traceEdges_iff.mp he₂).1
    have h3 := hextra_le (show B.v₃ ∈ B.base by simp [BergeTriangle.base]) hv3 hz₃
      (mem_traceEdges_iff.mp he₃).1
    have hrem3 : #((e₁ \ (B.base ∪ {z})) ∪ (e₂ \ (B.base ∪ {z})) ∪ (e₃ \ (B.base ∪ {z}))) ≤ 3 := by
      calc _ ≤ #((e₁ \ (B.base ∪ {z})) ∪ (e₂ \ (B.base ∪ {z}))) + #(e₃ \ (B.base ∪ {z})) :=
            card_union_le _ _
        _ ≤ #(e₁ \ (B.base ∪ {z})) + #(e₂ \ (B.base ∪ {z})) + #(e₃ \ (B.base ∪ {z})) := by
            gcongr; exact card_union_le _ _
        _ ≤ 3 := by omega
    exact (card_union_le _ _).trans (by omega)
  have hBz_sub : B.base ∪ {z} ⊆ {B.v₁, B.v₂, B.v₃, B.x, B.y, z} := by
    intro u hu
    simp only [BergeTriangle.base, mem_union, mem_insert, mem_singleton] at hu ⊢
    tauto
  refine containsBoundedBergeK4_of_six_triples
    (u₀ := B.v₁) (u₁ := B.v₂) (u₂ := B.v₃) (u₃ := z)
    ?hv_nd
    (e₀₁ := {B.v₁, B.v₂, B.x}) (e₀₂ := {B.v₁, B.v₂, B.v₃}) (e₀₃ := e₁)
    (e₁₂ := {B.v₂, B.v₃, B.y}) (e₁₃ := e₂) (e₂₃ := e₃)
    ⟨B.left_loop_mem, B.base_mem, (mem_traceEdges_iff.mp he₁).1,
     B.right_loop_mem, (mem_traceEdges_iff.mp he₂).1, (mem_traceEdges_iff.mp he₃).1⟩
    ?he_nd
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨hv1, hz₁⟩,
     ⟨by simp, by simp⟩, ⟨hv2, hz₂⟩, ⟨hv3, hz₃⟩⟩
    ⟨by intro u hu; apply mem_union_left; simp only [mem_insert, mem_singleton] at hu ⊢; tauto,
     by intro u hu; apply mem_union_left; simp only [mem_insert, mem_singleton] at hu ⊢; tauto,
     by intro u hu
        by_cases h : u ∈ B.base ∪ {z}
        · exact mem_union_left _ (hBz_sub h)
        · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hu, h⟩))),
     by intro u hu; apply mem_union_left; simp only [mem_insert, mem_singleton] at hu ⊢; tauto,
     by intro u hu
        by_cases h : u ∈ B.base ∪ {z}
        · exact mem_union_left _ (hBz_sub h)
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hu, h⟩))),
     by intro u hu
        by_cases h : u ∈ B.base ∪ {z}
        · exact mem_union_left _ (hBz_sub h)
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hu, h⟩))⟩
    hS_le9
  · simp only [BergeTriangle.base, mem_insert, mem_singleton, not_or] at hz_base
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    exact ⟨⟨B.ne₁₂, B.ne₁₃, Ne.symm hz_base.1⟩,
      ⟨B.ne₂₃, Ne.symm hz_base.2.1⟩, Ne.symm hz_base.2.2⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨hb01.symm, fun h ↦ hz_not_b1 (h ▸ hz₁), hb12,
             fun h ↦ hz_not_b1 (h ▸ hz₂), fun h ↦ hz_not_b1 (h ▸ hz₃)⟩,
            ⟨fun h ↦ hz_not_b0 (h ▸ hz₁), hb02,
             fun h ↦ hz_not_b0 (h ▸ hz₂), fun h ↦ hz_not_b0 (h ▸ hz₃)⟩,
            ⟨fun h ↦ hz_not_b2 (h ▸ hz₁), hne₁₂, hne₁₃⟩,
            ⟨fun h ↦ hz_not_b2 (h ▸ hz₂), fun h ↦ hz_not_b2 (h ▸ hz₃)⟩,
            hne₂₃⟩

/-- Permutation-invariant form of **Proposition 5 (`main.tex:191–196`)**: if `{a, b, c} = B.base`,
then no three distinct trace edges containing `z ∈ Z` can satisfy `a ∈ e₁ ∧ b ∈ e₂ ∧ c ∈ e₃`. -/
theorem no_distinct_representatives_perm_at_Z {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z : V} (hz_base : z ∉ B.base) (hzx : z ≠ B.x) (hzy : z ≠ B.y)
    {a b c : V} (habc : ({a, b, c} : Finset V) = B.base)
    {e₁ e₂ e₃ : Finset V}
    (he₁ : e₁ ∈ traceEdges H B.base) (he₂ : e₂ ∈ traceEdges H B.base)
    (he₃ : e₃ ∈ traceEdges H B.base)
    (hne₁₂ : e₁ ≠ e₂) (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃)
    (hz₁ : z ∈ e₁) (hz₂ : z ∈ e₂) (hz₃ : z ∈ e₃) :
    ¬ (a ∈ e₁ ∧ b ∈ e₂ ∧ c ∈ e₃) := by
  rintro ⟨ha, hb, hc⟩
  have hcard3 : #({a, b, c} : Finset V) = 3 := habc ▸ B.card_base
  have hab : a ≠ b := fun h ↦ by
    subst h
    have heq : ({a, a, c} : Finset V) = {a, c} := by ext; simp
    rw [heq] at hcard3
    have hle2 := card_insert_le a ({c} : Finset V)
    rw [card_singleton] at hle2
    omega
  have hac : a ≠ c := fun h ↦ by
    subst h
    have heq : ({a, b, a} : Finset V) = {a, b} := by ext; simp [or_comm]
    rw [heq] at hcard3
    have hle2 := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at hle2
    omega
  have hbc : b ≠ c := fun h ↦ by
    subst h
    have heq : ({a, b, b} : Finset V) = {a, b} := by ext; simp
    rw [heq] at hcard3
    have hle2 := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at hle2
    omega
  have haB : a ∈ ({B.v₁, B.v₂, B.v₃} : Finset V) := by
    change a ∈ B.base; rw [← habc]; simp
  have hbB : b ∈ ({B.v₁, B.v₂, B.v₃} : Finset V) := by
    change b ∈ B.base; rw [← habc]; simp
  have hcB : c ∈ ({B.v₁, B.v₂, B.v₃} : Finset V) := by
    change c ∈ B.base; rw [← habc]; simp
  simp only [mem_insert, mem_singleton] at haB hbB hcB
  rcases haB with ha1 | ha2 | ha3 <;>
    rcases hbB with hb1 | hb2 | hb3 <;>
    rcases hcB with hc1 | hc2 | hc3
  · exact hab (ha1.trans hb1.symm)
  · exact hab (ha1.trans hb1.symm)
  · exact hab (ha1.trans hb1.symm)
  · exact hac (ha1.trans hc1.symm)
  · exact hbc (hb2.trans hc2.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₁ he₂ he₃
      hne₁₂ hne₁₃ hne₂₃ hz₁ hz₂ hz₃ ⟨ha1 ▸ ha, hb2 ▸ hb, hc3 ▸ hc⟩
  · exact hac (ha1.trans hc1.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₁ he₃ he₂
      hne₁₃ hne₁₂ hne₂₃.symm hz₁ hz₃ hz₂ ⟨ha1 ▸ ha, hc2 ▸ hc, hb3 ▸ hb⟩
  · exact hbc (hb3.trans hc3.symm)
  · exact hbc (hb1.trans hc1.symm)
  · exact hac (ha2.trans hc2.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₂ he₁ he₃
      hne₁₂.symm hne₂₃ hne₁₃ hz₂ hz₁ hz₃ ⟨hb1 ▸ hb, ha2 ▸ ha, hc3 ▸ hc⟩
  · exact hab (ha2.trans hb2.symm)
  · exact hab (ha2.trans hb2.symm)
  · exact hab (ha2.trans hb2.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₃ he₁ he₂
      hne₁₃.symm hne₂₃.symm hne₁₂ hz₃ hz₁ hz₂ ⟨hc1 ▸ hc, ha2 ▸ ha, hb3 ▸ hb⟩
  · exact hac (ha2.trans hc2.symm)
  · exact hbc (hb3.trans hc3.symm)
  · exact hbc (hb1.trans hc1.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₂ he₃ he₁
      hne₂₃ hne₁₂.symm hne₁₃.symm hz₂ hz₃ hz₁ ⟨hb1 ▸ hb, hc2 ▸ hc, ha3 ▸ ha⟩
  · exact hac (ha3.trans hc3.symm)
  · exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy he₃ he₂ he₁
      hne₂₃.symm hne₁₃.symm hne₁₂.symm hz₃ hz₂ hz₁ ⟨hc1 ▸ hc, hb2 ▸ hb, ha3 ▸ ha⟩
  · exact hbc (hb2.trans hc2.symm)
  · exact hac (ha3.trans hc3.symm)
  · exact hab (ha3.trans hb3.symm)
  · exact hab (ha3.trans hb3.symm)
  · exact hab (ha3.trans hb3.symm)

/-- Vertices in $Z_\emptyset$ (`vertexLabelUnion H A v = ∅`) are isolated in $G_H(A)$ and have
zero loops (`main.tex:187`). -/
theorem isolated_of_vertexLabelUnion_empty {H : UniformHypergraph 3 V} {A : Finset V}
    {u : {v : V // v ∉ A}} (hemp : vertexLabelUnion H A u.1 = ∅) :
    loopMult H A u.1 = 0 ∧ ∀ w, ¬ (traceSimpleGraph H A).Adj u w := by
  have hno_edge : ∀ e ∈ traceEdges H A, u.1 ∉ e := by
    intro e heT hue
    rcases mem_traceEdges_iff.mp heT with ⟨_, h1, _⟩
    rcases card_pos.mp (by omega : 0 < #(e ∩ A)) with ⟨a, ha⟩
    have hmem : a ∈ vertexLabelUnion H A u.1 :=
      mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heT, hue⟩, ha⟩
    rw [hemp] at hmem
    exact notMem_empty a hmem
  refine ⟨?_, fun w hadj ↦ ?_⟩
  · rw [loopMult_def, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e heL
    rcases (mem_traceLoops_iff u.2).mp heL with ⟨heH, hue, hc2⟩
    exact hno_edge e (mem_traceEdges_iff.mpr ⟨heH, by omega, by omega⟩) hue
  · rcases traceSimpleGraph_adj_iff_exists.mp hadj with ⟨_, e, heH, hue, _, hc1⟩
    exact hno_edge e (mem_traceEdges_iff.mpr ⟨heH, by omega, by omega⟩) hue

/-- Vertices in $Z_{\{a\}}$ (`#vertexLabelUnion H A v ≤ 1`) are incident to no loops and no
multiple edges (`main.tex:188`). -/
theorem no_loop_or_multiedge_of_card_vertexLabelUnion_le_one
    {H : UniformHypergraph 3 V} {A : Finset V} {v : V} (hv : v ∉ A)
    (hcard : #(vertexLabelUnion H A v) ≤ 1) :
    loopMult H A v = 0 ∧ ∀ w ∉ A, w ≠ v → edgeMult H A v w ≤ 1 := by
  refine ⟨?_, fun w hw hwv ↦ ?_⟩
  · by_contra hpos
    rcases card_pos.mp (Nat.pos_of_ne_zero hpos) with ⟨e, heL⟩
    rcases (mem_traceLoops_iff hv).mp heL with ⟨_, hve, hc2⟩
    have heT : e ∈ traceEdges H A := (mem_filter.mp heL).1
    have hsub : e ∩ A ⊆ vertexLabelUnion H A v := fun a ha ↦
      mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heT, hve⟩, ha⟩
    have h2 : 2 ≤ #(vertexLabelUnion H A v) := hc2 ▸ card_le_card hsub
    omega
  · by_contra hgt
    have h2 : 2 ≤ #(tracePairEdges H A v w) := by change 2 ≤ edgeMult H A v w; omega
    rcases one_lt_card.mp (by omega : 1 < #(tracePairEdges H A v w)) with
      ⟨e₁, he₁, e₂, he₂, hne⟩
    have hne_lbl : traceEdgeLabel A e₁ ≠ traceEdgeLabel A e₂ := fun hEq ↦
      hne (traceEdgeLabel_injOn_tracePairEdges he₁ he₂ hEq)
    rcases (mem_tracePairEdges_iff hv hw hwv.symm).mp he₁ with ⟨_, hv1, _, hc1_1⟩
    rcases (mem_tracePairEdges_iff hv hw hwv.symm).mp he₂ with ⟨_, hv2, _, hc1_2⟩
    rcases card_eq_one.mp hc1_1 with ⟨a₁, ha₁⟩
    rcases card_eq_one.mp hc1_2 with ⟨a₂, ha₂⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦
      hne_lbl (by rw [traceEdgeLabel_def, traceEdgeLabel_def, ha₁, ha₂, h])
    have hsub : ({a₁, a₂} : Finset V) ⊆ vertexLabelUnion H A v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_biUnion.mpr ⟨e₁, mem_filter.mpr ⟨(mem_filter.mp he₁).1, hv1⟩,
          by rw [traceEdgeLabel_def, ha₁]; exact mem_singleton_self x⟩
      · rw [mem_singleton.mp hx']
        exact mem_biUnion.mpr ⟨e₂, mem_filter.mpr ⟨(mem_filter.mp he₂).1, hv2⟩,
          by rw [traceEdgeLabel_def, ha₂]; exact mem_singleton_self a₂⟩
    have h2' : 2 ≤ #(vertexLabelUnion H A v) := (card_pair ha_ne) ▸ card_le_card hsub
    omega

/-- **Proposition 6.1 (Proposition 6, `main.tex:200–202`)**: for every `z ∈ Z` (`z ∉ B.base`,
`z ≠ B.x`, `z ≠ B.y`), `loopMult H B.base z ≤ 2` and `edgeMult H B.base z w ≤ 2` for every
`w ∉ B.base` (`z ≠ w`). -/
theorem mult_le_two_at_Z {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z : V} (hz_base : z ∉ B.base) (hzx : z ≠ B.x) (hzy : z ≠ B.y) :
    loopMult H B.base z ≤ 2 ∧ ∀ w ∉ B.base, z ≠ w → edgeMult H B.base z w ≤ 2 := by
  refine ⟨?_, fun w hw hzw ↦ ?_⟩
  · by_contra hgt
    have h3 : 3 ≤ #(traceLoops H B.base z) := by change 3 ≤ loopMult H B.base z; omega
    have hinj : ∀ e₁ ∈ traceLoops H B.base z, ∀ e₂ ∈ traceLoops H B.base z,
        traceEdgeLabel B.base e₁ = traceEdgeLabel B.base e₂ → e₁ = e₂ :=
      fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_traceLoops h1 h2 hEq
    have hsub : (traceLoops H B.base z).image (traceEdgeLabel B.base) ⊆
        B.base.powersetCard 2 := by
      intro L hL
      rcases mem_image.mp hL with ⟨e, he, rfl⟩
      rcases (mem_traceLoops_iff hz_base).mp he with ⟨_, _, hc2⟩
      exact mem_powersetCard.mpr ⟨inter_subset_right, hc2⟩
    have hpow_card : #(B.base.powersetCard 2) = 3 := by
      rw [card_powersetCard, B.card_base]
      decide
    have himg_eq : (traceLoops H B.base z).image (traceEdgeLabel B.base) =
        B.base.powersetCard 2 :=
      eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hpow_card]; exact h3)
    have hm12 : ({B.v₁, B.v₂} : Finset V) ∈ B.base.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_, card_pair B.ne₁₂⟩
      intro u hu; simp only [BergeTriangle.base, mem_insert, mem_singleton] at hu ⊢; tauto
    have hm23 : ({B.v₂, B.v₃} : Finset V) ∈ B.base.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_, card_pair B.ne₂₃⟩
      intro u hu; simp only [BergeTriangle.base, mem_insert, mem_singleton] at hu ⊢; tauto
    have hm13 : ({B.v₁, B.v₃} : Finset V) ∈ B.base.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_, card_pair B.ne₁₃⟩
      intro u hu; simp only [BergeTriangle.base, mem_insert, mem_singleton] at hu ⊢; tauto
    rw [← himg_eq] at hm12 hm23 hm13
    rcases mem_image.mp hm12 with ⟨e₁, he₁, hl₁⟩
    rcases mem_image.mp hm23 with ⟨e₂, he₂, hl₂⟩
    rcases mem_image.mp hm13 with ⟨e₃, he₃, hl₃⟩
    have hne12 : e₁ ≠ e₂ := fun h ↦ by
      have hv1 : B.v₁ ∈ ({B.v₂, B.v₃} : Finset V) := by rw [← hl₂, ← h, hl₁]; simp
      simp [B.ne₁₂, B.ne₁₃] at hv1
    have hne13 : e₁ ≠ e₃ := fun h ↦ by
      have hv2 : B.v₂ ∈ ({B.v₁, B.v₃} : Finset V) := by rw [← hl₃, ← h, hl₁]; simp
      simp [B.ne₁₂.symm, B.ne₂₃] at hv2
    have hne23 : e₂ ≠ e₃ := fun h ↦ by
      have hv2 : B.v₂ ∈ ({B.v₁, B.v₃} : Finset V) := by rw [← hl₃, ← h, hl₂]; simp
      simp [B.ne₁₂.symm, B.ne₂₃] at hv2
    exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy
      (mem_filter.mp he₁).1 (mem_filter.mp he₂).1 (mem_filter.mp he₃).1
      hne12 hne13 hne23
      ((mem_traceLoops_iff hz_base).mp he₁).2.1
      ((mem_traceLoops_iff hz_base).mp he₂).2.1
      ((mem_traceLoops_iff hz_base).mp he₃).2.1
      ⟨(mem_inter.mp (by rw [← traceEdgeLabel_def, hl₁]; simp)).1,
       (mem_inter.mp (by rw [← traceEdgeLabel_def, hl₂]; simp)).1,
       (mem_inter.mp (by rw [← traceEdgeLabel_def, hl₃]; simp)).1⟩
  · by_contra hgt
    have h3 : 3 ≤ #(tracePairEdges H B.base z w) := by
      change 3 ≤ edgeMult H B.base z w; omega
    have hinj : ∀ e₁ ∈ tracePairEdges H B.base z w, ∀ e₂ ∈ tracePairEdges H B.base z w,
        traceEdgeLabel B.base e₁ = traceEdgeLabel B.base e₂ → e₁ = e₂ :=
      fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_tracePairEdges h1 h2 hEq
    have hsub : (tracePairEdges H B.base z w).image (traceEdgeLabel B.base) ⊆
        B.base.powersetCard 1 := by
      intro L hL
      rcases mem_image.mp hL with ⟨e, he, rfl⟩
      rcases (mem_tracePairEdges_iff hz_base hw hzw).mp he with ⟨_, _, _, hc1⟩
      exact mem_powersetCard.mpr ⟨inter_subset_right, hc1⟩
    have hpow_card : #(B.base.powersetCard 1) = 3 := by
      rw [card_powersetCard, B.card_base]
      decide
    have himg_eq : (tracePairEdges H B.base z w).image (traceEdgeLabel B.base) =
        B.base.powersetCard 1 :=
      eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hpow_card]; exact h3)
    have hm1 : ({B.v₁} : Finset V) ∈ B.base.powersetCard 1 :=
      mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr (by simp [BergeTriangle.base]), card_singleton _⟩
    have hm2 : ({B.v₂} : Finset V) ∈ B.base.powersetCard 1 :=
      mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr (by simp [BergeTriangle.base]), card_singleton _⟩
    have hm3 : ({B.v₃} : Finset V) ∈ B.base.powersetCard 1 :=
      mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr (by simp [BergeTriangle.base]), card_singleton _⟩
    rw [← himg_eq] at hm1 hm2 hm3
    rcases mem_image.mp hm1 with ⟨e₁, he₁, hl₁⟩
    rcases mem_image.mp hm2 with ⟨e₂, he₂, hl₂⟩
    rcases mem_image.mp hm3 with ⟨e₃, he₃, hl₃⟩
    have hne12 : e₁ ≠ e₂ := fun h ↦ B.ne₁₂ (singleton_injective (hl₁.symm.trans (h ▸ hl₂)))
    have hne13 : e₁ ≠ e₃ := fun h ↦ B.ne₁₃ (singleton_injective (hl₁.symm.trans (h ▸ hl₃)))
    have hne23 : e₂ ≠ e₃ := fun h ↦ B.ne₂₃ (singleton_injective (hl₂.symm.trans (h ▸ hl₃)))
    exact no_distinct_representatives_at_Z B hfree hz_base hzx hzy
      (mem_filter.mp he₁).1 (mem_filter.mp he₂).1 (mem_filter.mp he₃).1
      hne12 hne13 hne23
      ((mem_tracePairEdges_iff hz_base hw hzw).mp he₁).2.1
      ((mem_tracePairEdges_iff hz_base hw hzw).mp he₂).2.1
      ((mem_tracePairEdges_iff hz_base hw hzw).mp he₃).2.1
      ⟨(mem_inter.mp (by rw [← traceEdgeLabel_def, hl₁]; simp)).1,
       (mem_inter.mp (by rw [← traceEdgeLabel_def, hl₂]; simp)).1,
       (mem_inter.mp (by rw [← traceEdgeLabel_def, hl₃]; simp)).1⟩

/-- **Proposition 6.2 (Proposition 6, `main.tex:200, 203`)**: if `z ∈ Z` has
`loopMult H B.base z = 2`, then `vertexLabelUnion H B.base z = B.base` ($z \in Z_{123}$) and no
other trace edge contains `z` (so `{z}` is an isolated $1$-vertex component in $G$). -/
theorem double_loop_isolated_at_Z {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z : V} (hz_base : z ∉ B.base) (hzx : z ≠ B.x) (hzy : z ≠ B.y)
    (hloop2 : loopMult H B.base z = 2) :
    vertexLabelUnion H B.base z = B.base ∧
      (traceEdges H B.base).filter (z ∈ ·) = traceLoops H B.base z ∧
      ∀ w, ¬ (traceSimpleGraph H B.base).Adj ⟨z, hz_base⟩ w := by
  rcases card_eq_two.mp hloop2 with ⟨e₁, e₂, hne12, hloops_eq⟩
  have he1L : e₁ ∈ traceLoops H B.base z := by rw [hloops_eq]; simp
  have he2L : e₂ ∈ traceLoops H B.base z := by rw [hloops_eq]; simp
  rcases (mem_traceLoops_iff hz_base).mp he1L with ⟨he1H, hz1, hc1⟩
  rcases (mem_traceLoops_iff hz_base).mp he2L with ⟨he2H, hz2, hc2⟩
  have hl_ne : e₁ ∩ B.base ≠ e₂ ∩ B.base := fun hEq ↦
    hne12 (traceEdgeLabel_injOn_traceLoops he1L he2L hEq)
  have hunion_base : (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) = B.base := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [B.card_base]
    by_contra hlt
    have hle2 : #((e₁ ∩ B.base) ∪ (e₂ ∩ B.base)) ≤ 2 := by omega
    have heq1 : e₁ ∩ B.base = (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have heq2 : e₂ ∩ B.base = (e₁ ∩ B.base) ∪ (e₂ ∩ B.base) :=
      eq_of_subset_of_card_le subset_union_right (by omega)
    exact hl_ne (heq1.trans heq2.symm)
  have hfilter_eq : (traceEdges H B.base).filter (z ∈ ·) = traceLoops H B.base z := by
    apply eq_of_subset_of_card_le
    · intro e₃ he₃_mem
      rcases mem_filter.mp he₃_mem with ⟨he3T, hz3⟩
      by_contra hnotL
      have hne13 : e₁ ≠ e₃ := fun h ↦ hnotL (h ▸ he1L)
      have hne23 : e₂ ≠ e₃ := fun h ↦ hnotL (h ▸ he2L)
      rcases mem_traceEdges_iff.mp he3T with ⟨_, h1_3, _⟩
      rcases card_pos.mp (by omega : 0 < #(e₃ ∩ B.base)) with ⟨c, hc_mem⟩
      rcases mem_inter.mp hc_mem with ⟨hce3, hcB⟩
      -- Since `#(e₁ ∩ B.base) = 2`, `#(e₂ ∩ B.base) = 2`, and their union is `B.base` (`# = 3`),
      -- `(e₁ ∩ B.base) \ {c}` and `(e₂ ∩ B.base) \ {c}` cover `B.base \ {c}` (`# = 2`).
      have hc_not_both : ¬ (e₁ ∩ B.base = {c} ∨ e₂ ∩ B.base = {c}) := by
        rintro (h | h) <;> (have := congrArg Finset.card h; simp [hc1, hc2] at this)
      have hsdiff_union : ((e₁ ∩ B.base) \ {c}) ∪ ((e₂ ∩ B.base) \ {c}) = B.base \ {c} := by
        rw [← union_sdiff_distrib, hunion_base]
      have hcard_Bc : #(B.base \ {c}) = 2 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hcB), B.card_base, card_singleton]
      rcases card_eq_two.mp hcard_Bc with ⟨a, b, hab, hab_eq⟩
      have habc : ({a, b, c} : Finset V) = B.base := by
        ext u
        by_cases huc : u = c
        · subst huc; simp [hcB]
        · have hu_iff : u ∈ B.base ↔ u ∈ B.base \ {c} := by simp [huc]
          rw [hu_iff, hab_eq]
          simp [huc]
      have h1_nonempty : ((e₁ ∩ B.base) \ {c}).Nonempty := by
        apply card_pos.mp
        have hle := card_sdiff_add_card_inter (e₁ ∩ B.base) {c}
        have hinter_le : #((e₁ ∩ B.base) ∩ {c}) ≤ 1 :=
          (card_le_card inter_subset_right).trans_eq (card_singleton c)
        omega
      have h2_nonempty : ((e₂ ∩ B.base) \ {c}).Nonempty := by
        apply card_pos.mp
        have hle := card_sdiff_add_card_inter (e₂ ∩ B.base) {c}
        have hinter_le : #((e₂ ∩ B.base) ∩ {c}) ≤ 1 :=
          (card_le_card inter_subset_right).trans_eq (card_singleton c)
        omega
      -- Either `a ∈ e₁ ∧ b ∈ e₂` or `b ∈ e₁ ∧ a ∈ e₂`!
      have hex_ab : (a ∈ e₁ ∧ b ∈ e₂) ∨ (b ∈ e₁ ∧ a ∈ e₂) := by
        have ha_u : a ∈ ((e₁ ∩ B.base) \ {c}) ∪ ((e₂ ∩ B.base) \ {c}) := by
          rw [hsdiff_union, hab_eq]; simp
        have hb_u : b ∈ ((e₁ ∩ B.base) \ {c}) ∪ ((e₂ ∩ B.base) \ {c}) := by
          rw [hsdiff_union, hab_eq]; simp
        by_cases ha1 : a ∈ (e₁ ∩ B.base) \ {c}
        · by_cases hb2 : b ∈ (e₂ ∩ B.base) \ {c}
          · exact Or.inl ⟨(mem_inter.mp (mem_sdiff.mp ha1).1).1,
              (mem_inter.mp (mem_sdiff.mp hb2).1).1⟩
          · -- Then `b ∈ (e₁ ∩ B.base) \ {c}` and `(e₂ ∩ B.base) \ {c} ⊆ {a}`, so `a ∈ e₂`!
            have hb1 : b ∈ (e₁ ∩ B.base) \ {c} := by
              rcases mem_union.mp hb_u with h | h
              · exact h
              · exact absurd h hb2
            rcases h2_nonempty with ⟨x, hx2⟩
            have hx_ab : x ∈ ({a, b} : Finset V) := by
              rw [← hab_eq, ← hsdiff_union]; exact mem_union_right _ hx2
            rcases mem_insert.mp hx_ab with rfl | hx_b
            · exact Or.inr ⟨(mem_inter.mp (mem_sdiff.mp hb1).1).1,
                (mem_inter.mp (mem_sdiff.mp hx2).1).1⟩
            · rw [mem_singleton.mp hx_b] at hx2
              exact absurd hx2 hb2
        · have ha2 : a ∈ (e₂ ∩ B.base) \ {c} := by
            rcases mem_union.mp ha_u with h | h
            · exact absurd h ha1
            · exact h
          rcases h1_nonempty with ⟨x, hx1⟩
          have hx_ab : x ∈ ({a, b} : Finset V) := by
            rw [← hab_eq, ← hsdiff_union]; exact mem_union_left _ hx1
          rcases mem_insert.mp hx_ab with rfl | hx_b
          · exact absurd hx1 ha1
          · rw [mem_singleton.mp hx_b] at hx1
            exact Or.inr ⟨(mem_inter.mp (mem_sdiff.mp hx1).1).1,
              (mem_inter.mp (mem_sdiff.mp ha2).1).1⟩
      rcases hex_ab with ⟨hae1, hbe2⟩ | ⟨hbe1, hae2⟩
      · exact no_distinct_representatives_perm_at_Z B hfree hz_base hzx hzy habc
          (mem_filter.mp he1L).1 (mem_filter.mp he2L).1 he3T
          hne12 hne13 hne23 hz1 hz2 hz3 ⟨hae1, hbe2, hce3⟩
      · have hbca : ({b, a, c} : Finset V) = B.base := by
          rw [← habc]; ext u; simp only [mem_insert, mem_singleton]; tauto
        exact no_distinct_representatives_perm_at_Z B hfree hz_base hzx hzy hbca
          (mem_filter.mp he1L).1 (mem_filter.mp he2L).1 he3T
          hne12 hne13 hne23 hz1 hz2 hz3 ⟨hbe1, hae2, hce3⟩
    · apply card_le_card
      intro e heL
      exact mem_filter.mpr ⟨(mem_filter.mp heL).1, ((mem_traceLoops_iff hz_base).mp heL).2.1⟩
  refine ⟨?_, hfilter_eq, fun w hadj ↦ ?_⟩
  · have hp_ins : ({e₁, e₂} : Finset (Finset V)) = insert e₁ {e₂} := rfl
    rw [vertexLabelUnion_def, hfilter_eq, hloops_eq, hp_ins, biUnion_insert, singleton_biUnion]
    exact hunion_base
  · rcases traceSimpleGraph_adj_iff_exists.mp hadj with ⟨_, e, heH, hze, _, hc1_e⟩
    have he_in : e ∈ (traceEdges H B.base).filter (z ∈ ·) :=
      mem_filter.mpr ⟨mem_traceEdges_iff.mpr ⟨heH, by omega, by omega⟩, hze⟩
    rw [hfilter_eq] at he_in
    have hc2_e := ((mem_traceLoops_iff hz_base).mp he_in).2.2
    omega

/-- **Proposition 6.3 (Proposition 6, `main.tex:200, 204`)**: if `z ∈ Z` (`z ∉ B.base`, `z ≠ B.x`,
`z ≠ B.y`) and `w ∉ B.base` (`z ≠ w`) satisfy `2 ≤ edgeMult H B.base z w`, then there exist
distinct `i, j ∈ B.base` such that `{i, z, w} ∈ H.edges`, `{j, z, w} ∈ H.edges`, and
`vertexLabelUnion H B.base z = {i, j}` ($z \in Z_{ij}$). -/
theorem multiedge_mem_Z_pair {H : UniformHypergraph 3 V} (B : BergeTriangle H)
    (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {z w : V} (hz_base : z ∉ B.base) (hzx : z ≠ B.x) (hzy : z ≠ B.y)
    (hw_base : w ∉ B.base) (hzw : z ≠ w) (hmult : 2 ≤ edgeMult H B.base z w) :
    ∃ i ∈ B.base, ∃ j ∈ B.base, i ≠ j ∧
      ({i, z, w} : Finset V) ∈ H.edges ∧ ({j, z, w} : Finset V) ∈ H.edges ∧
      vertexLabelUnion H B.base z = {i, j} := by
  have hle2 := (mult_le_two_at_Z B hfree hz_base hzx hzy).2 w hw_base hzw
  have heq2 : #(tracePairEdges H B.base z w) = 2 := by
    change edgeMult H B.base z w = 2; omega
  rcases card_eq_two.mp heq2 with ⟨e₁, e₂, hne12, hpair_eq⟩
  have he1P : e₁ ∈ tracePairEdges H B.base z w := by rw [hpair_eq]; simp
  have he2P : e₂ ∈ tracePairEdges H B.base z w := by rw [hpair_eq]; simp
  rcases (mem_tracePairEdges_iff hz_base hw_base hzw).mp he1P with ⟨he1H, hz1, hw1, hc1_1⟩
  rcases (mem_tracePairEdges_iff hz_base hw_base hzw).mp he2P with ⟨he2H, hz2, hw2, hc1_2⟩
  rcases card_eq_one.mp hc1_1 with ⟨i, hi_eq⟩
  rcases card_eq_one.mp hc1_2 with ⟨j, hj_eq⟩
  have hiB : i ∈ B.base := (mem_inter.mp (hi_eq ▸ mem_singleton_self i)).2
  have hjB : j ∈ B.base := (mem_inter.mp (hj_eq ▸ mem_singleton_self j)).2
  have hij : i ≠ j := fun h ↦
    hne12 (traceEdgeLabel_injOn_tracePairEdges he1P he2P
      (by rw [traceEdgeLabel_def, traceEdgeLabel_def, hi_eq, hj_eq, h]))
  have he1_form : e₁ = {i, z, w} := by
    rw [← sdiff_union_inter e₁ B.base, (mem_filter.mp he1P).2, hi_eq]
    ext u; simp [or_comm, or_left_comm]
  have he2_form : e₂ = {j, z, w} := by
    rw [← sdiff_union_inter e₂ B.base, (mem_filter.mp he2P).2, hj_eq]
    ext u; simp [or_comm, or_left_comm]
  refine ⟨i, hiB, j, hjB, hij, he1_form ▸ he1H, he2_form ▸ he2H, ?_⟩
  apply Subset.antisymm
  · intro c hc_union
    rcases mem_biUnion.mp hc_union with ⟨e₃, he₃_f, hc_lbl⟩
    rcases mem_filter.mp he₃_f with ⟨he3T, hz3⟩
    rcases mem_inter.mp hc_lbl with ⟨hce3, hcB⟩
    by_contra hc_not_ij
    simp only [mem_insert, mem_singleton, not_or] at hc_not_ij
    have habc : ({i, j, c} : Finset V) = B.base := by
      apply eq_of_subset_of_card_le
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact hiB
        · rcases mem_insert.mp hu' with rfl | hu''
          · exact hjB
          · rw [mem_singleton.mp hu'']; exact hcB
      · rw [B.card_base,
          card_insert_of_notMem (by simp [hij, Ne.symm hc_not_ij.1]),
          card_pair (Ne.symm hc_not_ij.2)]
    have hne13 : e₁ ≠ e₃ := fun h ↦ hc_not_ij.1 <| by
      have hm : c ∈ ({i} : Finset V) := by rw [← hi_eq, h]; exact hc_lbl
      exact mem_singleton.mp hm
    have hne23 : e₂ ≠ e₃ := fun h ↦ hc_not_ij.2 <| by
      have hm : c ∈ ({j} : Finset V) := by rw [← hj_eq, h]; exact hc_lbl
      exact mem_singleton.mp hm
    exact no_distinct_representatives_perm_at_Z B hfree hz_base hzx hzy habc
      (mem_filter.mp he1P).1 (mem_filter.mp he2P).1 he3T
      hne12 hne13 hne23 hz1 hz2 hz3
      ⟨(mem_inter.mp (hi_eq ▸ mem_singleton_self i)).1,
       (mem_inter.mp (hj_eq ▸ mem_singleton_self j)).1, hce3⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu'
    · exact mem_biUnion.mpr ⟨e₁, mem_filter.mpr ⟨(mem_filter.mp he1P).1, hz1⟩,
        by rw [traceEdgeLabel_def, hi_eq]; exact mem_singleton_self u⟩
    · rw [mem_singleton.mp hu']
      exact mem_biUnion.mpr ⟨e₂, mem_filter.mpr ⟨(mem_filter.mp he2P).1, hz2⟩,
        by rw [traceEdgeLabel_def, hj_eq]; exact mem_singleton_self j⟩

/-- **Proposition 6.4 (Proposition 6, `main.tex:200, 205–212`)**: if `u₁, u₂, u₃ ∉ B.base` are
pairwise distinct with `u₃ ∈ Z` (`u₃ ≠ B.x`, `u₃ ≠ B.y`), and `u₁ u₂` and `u₂ u₃` are double
edges with labels `{i, j} ⊆ B.base` (`i ≠ j`), then no further trace edges or loops in
`traceEdges H B.base` contain `u₃` (`loopMult H B.base u₃ = 0` and `u₂` is the unique neighbor
of `u₃` in $G^*$). -/
theorem no_further_edge_or_loop_of_double_edge_path {H : UniformHypergraph 3 V}
    (B : BergeTriangle H) (hfree : ¬ ContainsBoundedBergeK4 H 9)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∉ B.base) (hu₂ : u₂ ∉ B.base) (hu₃ : u₃ ∉ B.base)
    (hu₃x : u₃ ≠ B.x) (hu₃y : u₃ ≠ B.y)
    (hne₁₂ : u₁ ≠ u₂) (hne₁₃ : u₁ ≠ u₃) (hne₂₃ : u₂ ≠ u₃)
    {i j : V} (hiB : i ∈ B.base) (hjB : j ∈ B.base) (hij : i ≠ j)
    (he₁₂_i : ({i, u₁, u₂} : Finset V) ∈ H.edges)
    (he₁₂_j : ({j, u₁, u₂} : Finset V) ∈ H.edges)
    (he₂₃_i : ({i, u₂, u₃} : Finset V) ∈ H.edges)
    (he₂₃_j : ({j, u₂, u₃} : Finset V) ∈ H.edges) :
    (∀ e ∈ traceEdges H B.base, u₃ ∈ e → e = {i, u₂, u₃} ∨ e = {j, u₂, u₃}) ∧
      loopMult H B.base u₃ = 0 ∧
      ∀ w : {v : V // v ∉ B.base}, w.1 ≠ u₂ →
        ¬ (traceSimpleGraph H B.base).Adj ⟨u₃, hu₃⟩ w := by
  have hmult23 : 2 ≤ edgeMult H B.base u₃ u₂ := by
    have hm_i : ({i, u₂, u₃} : Finset V) ∈ tracePairEdges H B.base u₃ u₂ := by
      refine (mem_tracePairEdges_iff hu₃ hu₂ hne₂₃.symm).mpr ⟨he₂₃_i, by simp, by simp, ?_⟩
      have heq : ({i, u₂, u₃} : Finset V) ∩ B.base = {i} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        refine ⟨?_, fun hv ↦ ⟨Or.inl hv, hv ▸ hiB⟩⟩
        rintro ⟨hv | hv | hv, hvB⟩
        · exact hv
        · exact absurd (hv ▸ hvB) hu₂
        · exact absurd (hv ▸ hvB) hu₃
      rw [heq, card_singleton]
    have hm_j : ({j, u₂, u₃} : Finset V) ∈ tracePairEdges H B.base u₃ u₂ := by
      refine (mem_tracePairEdges_iff hu₃ hu₂ hne₂₃.symm).mpr ⟨he₂₃_j, by simp, by simp, ?_⟩
      have heq : ({j, u₂, u₃} : Finset V) ∩ B.base = {j} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        refine ⟨?_, fun hv ↦ ⟨Or.inl hv, hv ▸ hjB⟩⟩
        rintro ⟨hv | hv | hv, hvB⟩
        · exact hv
        · exact absurd (hv ▸ hvB) hu₂
        · exact absurd (hv ▸ hvB) hu₃
      rw [heq, card_singleton]
    have hne_ij_e : ({i, u₂, u₃} : Finset V) ≠ {j, u₂, u₃} := fun hEq ↦ by
      have hi_mem : i ∈ ({j, u₂, u₃} : Finset V) := by rw [← hEq]; simp
      rcases mem_insert.mp hi_mem with rfl | hrest
      · exact hij rfl
      · rcases mem_insert.mp hrest with rfl | hrest'
        · exact hu₂ hiB
        · exact hu₃ (mem_singleton.mp hrest' ▸ hiB)
    have hsub : ({ {i, u₂, u₃}, {j, u₂, u₃} } : Finset (Finset V)) ⊆
        tracePairEdges H B.base u₃ u₂ := by
      intro e he
      rcases mem_insert.mp he with rfl | he'
      · exact hm_i
      · rw [mem_singleton.mp he']; exact hm_j
    exact (card_pair hne_ij_e) ▸ card_le_card hsub
  rcases multiedge_mem_Z_pair B hfree hu₃ hu₃x hu₃y hu₂ hne₂₃.symm hmult23 with
    ⟨i', _, j', _, _, _, _, hZ_eq⟩
  -- Note `{i, j} ⊆ vertexLabelUnion H B.base u₃` and `# = 2`, so `vertexLabelUnion = {i, j}`!
  have hZ_ij : vertexLabelUnion H B.base u₃ = {i, j} := by
    have hi_in : i ∈ vertexLabelUnion H B.base u₃ := by
      refine mem_biUnion.mpr ⟨{i, u₂, u₃}, mem_filter.mpr ⟨?_, by simp⟩,
        mem_inter.mpr ⟨by simp, hiB⟩⟩
      refine mem_traceEdges_iff.mpr ⟨he₂₃_i, ?_, ?_⟩
      · exact card_pos.mpr ⟨i, mem_inter.mpr ⟨by simp, hiB⟩⟩
      · have heq : ({i, u₂, u₃} : Finset V) ∩ B.base = {i} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) hu₂)
            (fun h3 ↦ absurd (h3 ▸ hvB) hu₃)),
            fun hv ↦ ⟨Or.inl hv, hv ▸ hiB⟩⟩
        rw [heq, card_singleton]; decide
    have hj_in : j ∈ vertexLabelUnion H B.base u₃ := by
      refine mem_biUnion.mpr ⟨{j, u₂, u₃}, mem_filter.mpr ⟨?_, by simp⟩,
        mem_inter.mpr ⟨by simp, hjB⟩⟩
      refine mem_traceEdges_iff.mpr ⟨he₂₃_j, ?_, ?_⟩
      · exact card_pos.mpr ⟨j, mem_inter.mpr ⟨by simp, hjB⟩⟩
      · have heq : ({j, u₂, u₃} : Finset V) ∩ B.base = {j} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hvB⟩ ↦ h.elim id (fun h2 ↦ h2.elim (fun hv ↦ absurd (hv ▸ hvB) hu₂)
            (fun h3 ↦ absurd (h3 ▸ hvB) hu₃)),
            fun hv ↦ ⟨Or.inl hv, hv ▸ hjB⟩⟩
        rw [heq, card_singleton]; decide
    have hsub_ij : ({i, j} : Finset V) ⊆ vertexLabelUnion H B.base u₃ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hi_in
      · rw [mem_singleton.mp hx']; exact hj_in
    apply (eq_of_subset_of_card_le hsub_ij ?_).symm
    rw [hZ_eq, card_pair hij]
    exact card_insert_le i' {j'} |>.trans (by simp)
  have hmain : ∀ e ∈ traceEdges H B.base, u₃ ∈ e → e = {i, u₂, u₃} ∨ e = {j, u₂, u₃} := by
    intro e heT hu₃e
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hne_i23, hne_j23⟩
    rcases mem_traceEdges_iff.mp heT with ⟨heH, h1, _⟩
    rcases card_pos.mp (by omega : 0 < #(e ∩ B.base)) with ⟨a, ha_inter⟩
    have ha_ij : a ∈ ({i, j} : Finset V) := by
      rw [← hZ_ij]
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heT, hu₃e⟩, ha_inter⟩
    -- WLOG `a = i` or `a = j`; unify by picking `(p, q) = (i, j)` or `(j, i)` so `p ∈ e`!
    have hsym : ∀ (p q : V), p ∈ B.base → q ∈ B.base → p ≠ q →
        ({p, u₁, u₂} : Finset V) ∈ H.edges → ({q, u₁, u₂} : Finset V) ∈ H.edges →
        ({p, u₂, u₃} : Finset V) ∈ H.edges → ({q, u₂, u₃} : Finset V) ∈ H.edges →
        e ≠ {p, u₂, u₃} → e ≠ {q, u₂, u₃} → p ∈ e → False := by
      intro p q hpB hqB hpq hp12 hq12 hp23 hq23 hnep23 hneq23 hpe
      apply hfree
      let S : Finset V := B.base ∪ {u₁, u₂, u₃} ∪ (e \ {p, u₃})
      have he_extra : #(e \ {p, u₃}) ≤ 1 := by
        have hpu3 : p ≠ u₃ := fun h ↦ hu₃ (h ▸ hpB)
        have hsub_pu3 : ({p, u₃} : Finset V) ⊆ e := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact hpe
          · rw [mem_singleton.mp hx']; exact hu₃e
        rw [card_sdiff_of_subset hsub_pu3, H.edge_card e heH, card_pair hpu3]
      have hS_le9 : #S ≤ 9 := by
        have h3u : #({u₁, u₂, u₃} : Finset V) ≤ 3 :=
          (card_insert_le u₁ {u₂, u₃}).trans (by have := card_insert_le u₂ {u₃}; simp at *; omega)
        calc #S ≤ #(B.base ∪ {u₁, u₂, u₃}) + #(e \ {p, u₃}) := card_union_le _ _
          _ ≤ #B.base + #({u₁, u₂, u₃} : Finset V) + #(e \ {p, u₃}) := by
              gcongr; exact card_union_le _ _
          _ ≤ 3 + 3 + 1 := by rw [B.card_base]; omega
          _ ≤ 9 := by decide
      refine containsBoundedBergeK4_of_six_triples
        (u₀ := p) (u₁ := q) (u₂ := u₂) (u₃ := u₃)
        ?hv_nd
        (e₀₁ := B.base) (e₀₂ := {p, u₁, u₂}) (e₀₃ := e)
        (e₁₂ := {q, u₁, u₂}) (e₁₃ := {q, u₂, u₃}) (e₂₃ := {p, u₂, u₃})
        ⟨B.base_mem, hp12, heH, hq12, hq23, hp23⟩
        ?he_nd
        ⟨⟨hpB, hqB⟩, ⟨by simp, by simp⟩, ⟨hpe, hu₃e⟩,
         ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
        ⟨subset_union_left.trans' subset_union_left,
         by intro x hx; apply mem_union_left
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_union_left _ hpB
            · rcases mem_insert.mp hx' with rfl | hx''
              · exact mem_union_right _ (by simp)
              · rw [mem_singleton.mp hx'']; exact mem_union_right _ (by simp),
         by intro x hx
            by_cases hx_pu : x ∈ ({p, u₃} : Finset V)
            · apply mem_union_left
              rcases mem_insert.mp hx_pu with rfl | hx'
              · exact mem_union_left _ hpB
              · rw [mem_singleton.mp hx']; exact mem_union_right _ (by simp)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hx_pu⟩),
         by intro x hx; apply mem_union_left
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_union_left _ hqB
            · rcases mem_insert.mp hx' with rfl | hx''
              · exact mem_union_right _ (by simp)
              · rw [mem_singleton.mp hx'']; exact mem_union_right _ (by simp),
         by intro x hx; apply mem_union_left
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_union_left _ hqB
            · rcases mem_insert.mp hx' with rfl | hx''
              · exact mem_union_right _ (by simp)
              · rw [mem_singleton.mp hx'']; exact mem_union_right _ (by simp),
         by intro x hx; apply mem_union_left
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_union_left _ hpB
            · rcases mem_insert.mp hx' with rfl | hx''
              · exact mem_union_right _ (by simp)
              · rw [mem_singleton.mp hx'']; exact mem_union_right _ (by simp)⟩
        hS_le9
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hpq, fun h ↦ hu₂ (h ▸ hpB), fun h ↦ hu₃ (h ▸ hpB)⟩,
          ⟨fun h ↦ hu₂ (h ▸ hqB), fun h ↦ hu₃ (h ▸ hqB)⟩, hne₂₃⟩
      · have hne_B_p12 : B.base ≠ {p, u₁, u₂} := fun h ↦ hu₁ (h ▸ by simp)
        have hne_B_e : B.base ≠ e := fun h ↦ hu₃ (h ▸ hu₃e)
        have hne_B_q12 : B.base ≠ {q, u₁, u₂} := fun h ↦ hu₁ (h ▸ by simp)
        have hne_B_q23 : B.base ≠ {q, u₂, u₃} := fun h ↦ hu₂ (h ▸ by simp)
        have hne_B_p23 : B.base ≠ {p, u₂, u₃} := fun h ↦ hu₂ (h ▸ by simp)
        have hne_p12_e : ({p, u₁, u₂} : Finset V) ≠ e := fun h ↦ by
          have hm : u₃ ∈ ({p, u₁, u₂} : Finset V) := h ▸ hu₃e
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₃ (h1 ▸ hpB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₃ h2.symm
            · exact hne₂₃ (mem_singleton.mp hm'').symm
        have hne_p12_q12 : ({p, u₁, u₂} : Finset V) ≠ {q, u₁, u₂} := fun h ↦ by
          have hm : p ∈ ({q, u₁, u₂} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hpq h1
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hu₁ (h2 ▸ hpB)
            · exact hu₂ (mem_singleton.mp hm'' ▸ hpB)
        have hne_p12_q23 : ({p, u₁, u₂} : Finset V) ≠ {q, u₂, u₃} := fun h ↦ by
          have hm : u₁ ∈ ({q, u₂, u₃} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₁ (h1 ▸ hqB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₂ h2
            · exact hne₁₃ (mem_singleton.mp hm'')
        have hne_p12_p23 : ({p, u₁, u₂} : Finset V) ≠ {p, u₂, u₃} := fun h ↦ by
          have hm : u₁ ∈ ({p, u₂, u₃} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₁ (h1 ▸ hpB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₂ h2
            · exact hne₁₃ (mem_singleton.mp hm'')
        have hne_e_q12 : e ≠ {q, u₁, u₂} := fun h ↦ by
          have hm : u₃ ∈ ({q, u₁, u₂} : Finset V) := h ▸ hu₃e
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₃ (h1 ▸ hqB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₃ h2.symm
            · exact hne₂₃ (mem_singleton.mp hm'').symm
        have hne_q12_q23 : ({q, u₁, u₂} : Finset V) ≠ {q, u₂, u₃} := fun h ↦ by
          have hm : u₁ ∈ ({q, u₂, u₃} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₁ (h1 ▸ hqB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₂ h2
            · exact hne₁₃ (mem_singleton.mp hm'')
        have hne_q12_p23 : ({q, u₁, u₂} : Finset V) ≠ {p, u₂, u₃} := fun h ↦ by
          have hm : u₁ ∈ ({p, u₂, u₃} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hu₁ (h1 ▸ hpB)
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hne₁₂ h2
            · exact hne₁₃ (mem_singleton.mp hm'')
        have hne_q23_p23 : ({q, u₂, u₃} : Finset V) ≠ {p, u₂, u₃} := fun h ↦ by
          have hm : q ∈ ({p, u₂, u₃} : Finset V) := by rw [← h]; simp
          rcases mem_insert.mp hm with h1 | hm'
          · exact hpq h1.symm
          · rcases mem_insert.mp hm' with h2 | hm''
            · exact hu₂ (h2 ▸ hqB)
            · exact hu₃ (mem_singleton.mp hm'' ▸ hqB)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true]
        exact ⟨⟨hne_B_p12, hne_B_e, hne_B_q12, hne_B_q23, hne_B_p23⟩,
          ⟨hne_p12_e, hne_p12_q12, hne_p12_q23, hne_p12_p23⟩,
          ⟨hne_e_q12, hneq23, hnep23⟩,
          ⟨hne_q12_q23, hne_q12_p23⟩, hne_q23_p23⟩
    rcases mem_insert.mp ha_ij with ha_i | ha_j
    · rw [ha_i] at ha_inter
      exact hsym i j hiB hjB hij he₁₂_i he₁₂_j he₂₃_i he₂₃_j hne_i23 hne_j23
        (mem_inter.mp ha_inter).1
    · rw [mem_singleton.mp ha_j] at ha_inter
      exact hsym j i hjB hiB hij.symm he₁₂_j he₁₂_i he₂₃_j he₂₃_i hne_j23 hne_i23
        (mem_inter.mp ha_inter).1
  refine ⟨hmain, ?_, fun w hwu2 hadj ↦ ?_⟩
  · rw [loopMult_def, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e heL
    rcases (mem_traceLoops_iff hu₃).mp heL with ⟨_, hu₃e, hc2⟩
    rcases hmain e (mem_filter.mp heL).1 hu₃e with rfl | rfl
    · have hc := card_sdiff_add_card_inter ({i, u₂, u₃} : Finset V) B.base
      have hu23_sub : ({u₂, u₃} : Finset V) ⊆ ({i, u₂, u₃} : Finset V) \ B.base := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_sdiff.mpr ⟨by simp, hu₂⟩
        · rw [mem_singleton.mp hx']; exact mem_sdiff.mpr ⟨by simp, hu₃⟩
      have h2_sdiff : 2 ≤ #(({i, u₂, u₃} : Finset V) \ B.base) :=
        (card_pair hne₂₃) ▸ card_le_card hu23_sub
      rw [H.edge_card _ he₂₃_i, hc2] at hc
      omega
    · have hc := card_sdiff_add_card_inter ({j, u₂, u₃} : Finset V) B.base
      have hu23_sub : ({u₂, u₃} : Finset V) ⊆ ({j, u₂, u₃} : Finset V) \ B.base := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_sdiff.mpr ⟨by simp, hu₂⟩
        · rw [mem_singleton.mp hx']; exact mem_sdiff.mpr ⟨by simp, hu₃⟩
      have h2_sdiff : 2 ≤ #(({j, u₂, u₃} : Finset V) \ B.base) :=
        (card_pair hne₂₃) ▸ card_le_card hu23_sub
      rw [H.edge_card _ he₂₃_j, hc2] at hc
      omega
  · rcases traceSimpleGraph_adj_iff_exists.mp hadj with ⟨_, e, heH, hu₃e, hwe, hc1⟩
    rcases hmain e (mem_traceEdges_iff.mpr ⟨heH, by omega, by omega⟩) hu₃e with rfl | rfl
    · rcases mem_insert.mp hwe with hwi | hrest
      · exact w.2 (hwi ▸ hiB)
      · rcases mem_insert.mp hrest with hwu | hwu3
        · exact hwu2 hwu
        · exact hadj.1 (Subtype.ext (mem_singleton.mp hwu3).symm)
    · rcases mem_insert.mp hwe with hwj | hrest
      · exact w.2 (hwj ▸ hjB)
      · rcases mem_insert.mp hrest with hwu | hwu3
        · exact hwu2 hwu
        · exact hadj.1 (Subtype.ext (mem_singleton.mp hwu3).symm)

end Propositions5And6

end Papers.arxiv_1807_11211
