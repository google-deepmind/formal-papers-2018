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

public import Papers.arxiv_1807_11211.BadComponents

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Small Vertex Counts & Launching the Induction (`arXiv:1807.11211v1`, Section 3)

Formalizes Section 3 (*Launching the induction*, `main.tex:410–472`) of András Gyárfás,
*The Turán number of Berge-$K_4$ in triple systems* (`arXiv:1807.11211v1`), together with the small
cases $n \in \{3, 4\}$ (`main.tex:131`):

1. **Uncovered pairs graph $W$ (`uncoveredGraph`, `main.tex:418`)**: uncovered-pair
   characterization, vertex-deletion degree identity (`main.tex:440`), and the matching bound
   $\Delta(W) \le 1$ when $|V| = 6$ and $\delta(H) \ge 4$ (`main.tex:444`).
2. **Small cases $n = 3, 4$**: $\mathrm{ex}_3(3, \mathcal{B}) = 1 = f(3)$ and
   $\mathrm{ex}_3(4, \mathcal{B}) = 4 > 2 = f(4)$.
3. **Theorem 10 (`main.tex:412`)**:
   $\mathrm{ex}_3(5, \mathcal{B}) = 5 > 4 = f(5)$ and
   $\mathrm{ex}_3(6, \mathcal{B}) = 8 = f(6)$, proved in full generality for
   `¬ ContainsBoundedBergeK4 H 9`.
-/

public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Uncovered pairs graph $W$ and degree-deletion reduction (`main.tex:418–444`) -/

section UncoveredGraph

/-- The uncovered-pairs graph $W$ of a triple system `H` (`main.tex:418`): two distinct vertices
`u, w` are adjacent in `uncoveredGraph H` iff no triple of `H` contains both `u` and `w`. -/
def uncoveredGraph {V : Type*} (H : UniformHypergraph 3 V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ ∀ e ∈ H.edges, ¬ (u ∈ e ∧ w ∈ e)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun e he ⟨hw, hu⟩ ↦ h.2 e he ⟨hu, hw⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem uncoveredGraph_adj_iff {V : Type*} {H : UniformHypergraph 3 V} {u w : V} :
    (uncoveredGraph H).Adj u w ↔ u ≠ w ∧ ∀ e ∈ H.edges, ¬ (u ∈ e ∧ w ∈ e) :=
  Iff.rfl

/-- `uncoveredGraph H = ⊥` iff every pair of distinct vertices is covered by at least one triple of
`H` (`main.tex:429, 456`). -/
theorem uncoveredGraph_eq_bot_iff {V : Type*} {H : UniformHypergraph 3 V} :
    uncoveredGraph H = ⊥ ↔ ∀ u w : V, u ≠ w → ∃ e ∈ H.edges, u ∈ e ∧ w ∈ e := by
  constructor
  · intro hbot u w huw
    have hnot : ¬ (uncoveredGraph H).Adj u w := by rw [hbot]; simp
    rw [uncoveredGraph_adj_iff, not_and, not_forall] at hnot
    rcases hnot huw with ⟨e, he⟩
    rw [not_imp, Classical.not_not] at he
    exact ⟨e, he.1, he.2⟩
  · intro hcov
    ext u w
    simp only [uncoveredGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
    rintro ⟨huw, hnone⟩
    rcases hcov u w huw with ⟨e, he, hu, hw⟩
    exact hnone e he ⟨hu, hw⟩

/-- Deleting a vertex `v` partitions `H.edges` into the `H.degree v` triples containing `v` and the
induced hypergraph `H.induce (univ \ {v})` (`main.tex:154, 440`). -/
theorem card_edges_eq_degree_add_induce_sdiff_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    #H.edges = H.degree v + #(H.induce (univ \ {v})).edges := by
  have hpart := (card_filter_add_card_filter_not (s := H.edges) (p := fun e ↦ v ∈ e)).symm
  have hdeg : #(H.edges.filter (fun e ↦ v ∈ e)) = H.degree v := by
    rw [degree_def, incEdges_def]
  have hind : #(H.edges.filter (fun e ↦ v ∉ e)) = #(H.induce (univ \ {v})).edges := by
    congr 1
    ext e
    simp only [mem_filter, mem_induce_edges_iff, subset_sdiff, subset_univ, true_and,
      disjoint_singleton_right]
  rw [hpart, hdeg, hind]

/-- Restrict `H` to a vertex finset `S : Finset V` as a $3$-uniform hypergraph on the subtype
`↥S`, with edge count equal to `#(H.induce S).edges`. -/
def restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (S : Finset V) :
    UniformHypergraph 3 ↥S where
  edges := (H.induce S).edges.image (fun e ↦ S.attach.filter (fun x ↦ x.1 ∈ e))
  edge_card e' he' := by
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_induce_edges_iff.mp he with ⟨heH, hsub⟩
    have himg : (S.attach.filter (fun x ↦ x.1 ∈ e)).image Subtype.val = e := by
      ext u
      constructor
      · intro hu
        rcases mem_image.mp hu with ⟨⟨w, _⟩, hw, rfl⟩
        exact (mem_filter.mp hw).2
      · intro hu
        exact mem_image.mpr ⟨⟨u, hsub hu⟩, mem_filter.mpr ⟨mem_attach _ _, hu⟩, rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, himg]
    exact H.edge_card e heH

theorem card_edges_restrictToFinset {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    #(restrictToFinset H S).edges = #(H.induce S).edges := by
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  have hsub₁ := (mem_induce_edges_iff.mp he₁).2
  have hsub₂ := (mem_induce_edges_iff.mp he₂).2
  ext u
  constructor
  · intro hu
    have hm : (⟨u, hsub₁ hu⟩ : ↥S) ∈ S.attach.filter (fun x ↦ x.1 ∈ e₂) := by
      rw [← hEq]; exact mem_filter.mpr ⟨mem_attach _ _, hu⟩
    exact (mem_filter.mp hm).2
  · intro hu
    have hm : (⟨u, hsub₂ hu⟩ : ↥S) ∈ S.attach.filter (fun x ↦ x.1 ∈ e₁) := by
      rw [hEq]; exact mem_filter.mpr ⟨mem_attach _ _, hu⟩
    exact (mem_filter.mp hm).2

theorem containsBoundedBergeK4_of_restrictToFinset {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {bound : ℕ}
    (h : ContainsBoundedBergeK4 (restrictToFinset H S) bound) :
    ContainsBoundedBergeK4 H bound := by
  rcases h with ⟨b, hb⟩
  have hmem_map : ∀ eG : completeGraphFour.edgeSet,
      ((b.toEdge eG).1.map (Function.Embedding.subtype _)) ∈ H.edges := by
    intro eG
    rcases mem_image.mp (b.toEdge eG).2 with ⟨e, he, hEq⟩
    rcases mem_induce_edges_iff.mp he with ⟨heH, hsub⟩
    have hm_eq : (b.toEdge eG).1.map (Function.Embedding.subtype _) = e := by
      rw [← hEq]
      ext u
      simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨_, _, hu, rfl⟩ ↦ hu, fun hu ↦ ⟨u, hsub hu, hu, rfl⟩⟩
    rwa [hm_eq]
  let bH : BergeCopy completeGraphFour H :=
    { toVert := b.toVert.trans (Function.Embedding.subtype _)
      toEdge := ⟨fun eG ↦ ⟨(b.toEdge eG).1.map (Function.Embedding.subtype _), hmem_map eG⟩,
        fun _ _ hEq ↦ b.toEdge.injective
          (Subtype.ext (Finset.map_injective _ (Subtype.mk.inj hEq)))⟩
      mem_toEdge := fun eG _ hw ↦ mem_map.mpr ⟨b.toVert _, b.mem_toEdge eG hw, rfl⟩ }
  refine ⟨bH, ?_⟩
  have hbi : (univ : Finset completeGraphFour.edgeSet).biUnion (fun eG ↦ (bH.toEdge eG).1) =
      ((univ : Finset completeGraphFour.edgeSet).biUnion
        (fun eG ↦ (b.toEdge eG).1)).map (Function.Embedding.subtype _) := by
    ext u
    constructor
    · intro hu
      rcases mem_biUnion.mp hu with ⟨eG, _, hu_e⟩
      rcases mem_map.mp hu_e with ⟨x, hx, rfl⟩
      exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨eG, mem_univ eG, hx⟩, rfl⟩
    · intro hu
      rcases mem_map.mp hu with ⟨x, hx_bi, rfl⟩
      rcases mem_biUnion.mp hx_bi with ⟨eG, _, hx⟩
      exact mem_biUnion.mpr ⟨eG, mem_univ eG, mem_map_of_mem _ hx⟩
  rw [hbi, card_map]
  exact hb

/-- On $6$ vertices, if `4 ≤ H.degree v`, then `v` has at most one neighbor in `uncoveredGraph H`
(so the edges of $W$ form a matching $M$, `main.tex:444`). -/
theorem uncoveredGraph_subsingleton_neighbors_of_card_six {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V = 6) {v : V} (hdeg : 4 ≤ H.degree v)
    {u₁ u₂ : V} (h₁ : (uncoveredGraph H).Adj v u₁) (h₂ : (uncoveredGraph H).Adj v u₂) :
    u₁ = u₂ := by
  by_contra hne
  set R := (univ : Finset V) \ {v, u₁, u₂}
  have hsub_t : ({v, u₁, u₂} : Finset V) ⊆ univ := subset_univ _
  have hcard_vu : #({v, u₁, u₂} : Finset V) = 3 := by
    rw [card_insert_of_notMem, card_pair hne]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h₁.1, h₂.1⟩
  have hcard_R : #R = 3 := by
    rw [card_sdiff_of_subset hsub_t, card_univ, hcard, hcard_vu]
  have hinj : ∀ e₁ ∈ H.incEdges v, ∀ e₂ ∈ H.incEdges v,
      e₁ \ {v} = e₂ \ {v} → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hEq
    rw [incEdges_def] at he₁ he₂
    have hv₁ : v ∈ e₁ := (mem_filter.mp he₁).2
    have hv₂ : v ∈ e₂ := (mem_filter.mp he₂).2
    rw [← insert_erase hv₁, ← sdiff_singleton_eq_erase, hEq, sdiff_singleton_eq_erase,
      insert_erase hv₂]
  have himg : (H.incEdges v).image (fun e ↦ e \ {v}) ⊆ R.powersetCard 2 := by
    intro s hs
    rcases mem_image.mp hs with ⟨e, he, rfl⟩
    rw [incEdges_def] at he
    rcases mem_filter.mp he with ⟨heH, hve⟩
    refine mem_powersetCard.mpr ⟨fun w hw ↦ ?_, ?_⟩
    · rcases mem_sdiff.mp hw with ⟨hwe, hwv⟩
      refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨mem_singleton.not.mp hwv,
        fun hwu1 ↦ h₁.2 e heH ⟨hve, hwu1 ▸ hwe⟩,
        fun hwu2 ↦ h₂.2 e heH ⟨hve, hwu2 ▸ hwe⟩⟩
    · rw [card_sdiff_of_subset (singleton_subset_iff.mpr hve), H.edge_card e heH, card_singleton]
  have hle3 : #(H.incEdges v) ≤ 3 := by
    calc #(H.incEdges v)
        = #((H.incEdges v).image (fun e ↦ e \ {v})) := (card_image_of_injOn hinj).symm
      _ ≤ #(R.powersetCard 2) := card_le_card himg
      _ = 3 := by rw [card_powersetCard, hcard_R]; decide
  rw [degree_def] at hdeg
  omega

end UncoveredGraph

/-! ### 2. Small cases $n = 3$ and $n = 4$ (`main.tex:131, 424`) -/

section SmallThreeFour

/-- Any triple system with fewer than $6$ hyperedges is Berge-$K_4$-free (`main.tex:424`). -/
theorem isBergeFree_of_card_edges_lt_six {V : Type*}
    {H : UniformHypergraph 3 V} (hlt : #H.edges < 6) :
    H.IsBergeFree completeGraphFour := by
  classical
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  have hle : Fintype.card completeGraphFour.edgeSet ≤ #H.edges := by
    have hcard_sub : Fintype.card ↥H.edges = #H.edges := Fintype.card_coe H.edges
    rw [← hcard_sub]
    exact Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  have hc6 : Fintype.card completeGraphFour.edgeSet = 6 := by
    have h6 : @Fintype.card completeGraphFour.edgeSet completeGraphFour.fintypeEdgeSet = 6 := by
      decide
    convert h6
  omega

/-- Any triple system with fewer than $6$ hyperedges contains no bounded Berge-$K_4$. -/
theorem not_containsBoundedBergeK4_of_card_edges_lt_six {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {bound : ℕ} (hlt : #H.edges < 6) :
    ¬ ContainsBoundedBergeK4 H bound :=
  fun h ↦ (isBergeFree_iff.mp (isBergeFree_of_card_edges_lt_six hlt)) h.containsBerge

/-- Helper: `#H.edges ≤ (Fintype.card V).choose 3` for any $3$-uniform hypergraph `H`. -/
theorem card_edges_le_choose_three {V : Type*} [Fintype V]
    (H : UniformHypergraph 3 V) :
    #H.edges ≤ (Fintype.card V).choose 3 := by
  classical
  have hsub : H.edges ⊆ (univ : Finset V).powersetCard 3 := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ e, H.edge_card e he⟩
  calc #H.edges ≤ #((univ : Finset V).powersetCard 3) := card_le_card hsub
    _ = (Fintype.card V).choose 3 := by rw [card_powersetCard, card_univ]

/-- For $n = 3$, $\mathrm{ex}_3(3, \mathcal{B}(K_4)) = 1 = f(3)$. -/
theorem bergeExtremalNumber_three_three :
    bergeExtremalNumber 3 3 completeGraphFour = 1 := by
  apply le_antisymm
  · rw [bergeExtremalNumber_def]
    refine csSup_le ⟨0, empty 3 (Fin 3),
      isBergeFree_empty_of_ne_bot completeGraphFour_ne_bot, by simp⟩ ?_
    rintro m ⟨H, _, rfl⟩
    have hle := card_edges_le_choose_three H
    rw [Fintype.card_fin] at hle
    exact hle.trans (by decide)
  · have hlow := balancedPartiteCount_le_bergeExtremalNumber 3
    have hf3 : balancedPartiteCount 3 = 1 := by decide
    omega

/-- For $n = 4$, $\mathrm{ex}_3(4, \mathcal{B}(K_4)) = 4 > 2 = f(4)$ (`completeTripleFour` has $4$
triples and is Berge-$K_4$-free), demonstrating sharpness of $n \ge 6$ in Theorem 1. -/
theorem bergeExtremalNumber_three_four :
    bergeExtremalNumber 3 4 completeGraphFour = 4 := by
  apply le_antisymm
  · rw [bergeExtremalNumber_def]
    refine csSup_le ⟨0, empty 3 (Fin 4),
      isBergeFree_empty_of_ne_bot completeGraphFour_ne_bot, by simp⟩ ?_
    rintro m ⟨H, _, rfl⟩
    have hle := card_edges_le_choose_three H
    rw [Fintype.card_fin] at hle
    exact hle.trans (by decide)
  · have hc4 : #completeTripleFour.edges = 4 := card_edges_k4MinusEdge_and_completeTripleFour.2
    have hfree4 : completeTripleFour.IsBergeFree completeGraphFour :=
      isBergeFree_of_card_edges_lt_six (by omega)
    have hle4 := card_edges_le_bergeExtremalNumber hfree4
    omega

/-- Strict gap $\mathrm{ex}_3(4, \mathcal{B}(K_4)) \ne f(4)$ (`4 ≠ 2`). -/
theorem bergeExtremalNumber_three_four_ne_balancedPartiteCount :
    bergeExtremalNumber 3 4 completeGraphFour ≠ balancedPartiteCount 4 := by
  rw [bergeExtremalNumber_three_four]
  decide

end SmallThreeFour

/-! ### 3. Ordered-triple Bool-tree Berge-$K_4$ verifier -/

section BoolTreeVerifier

/-- Convert `Bool` to `0` or `1` as a natural number. -/
@[expose]
def boolToNat (b : Bool) : ℕ := if b then 1 else 0

/-- Given an injective $10$-element indexing `vec : Fin 10 → α` and a subset `S ⊆ H_set` contained
in `Set.range vec`, the number of `i : Fin 10` with `vec i ∈ H_set` is at least `#S`. -/
theorem sum_bool_vec10_ge {α : Type*} [DecidableEq α] {vec : Fin 10 → α}
    (hvinj : Function.Injective vec) {S H_set : Finset α}
    (hSH : S ⊆ H_set) (hSrange : ∀ x ∈ S, ∃ i : Fin 10, vec i = x) :
    #S ≤ ([decide (vec 0 ∈ H_set), decide (vec 1 ∈ H_set), decide (vec 2 ∈ H_set),
      decide (vec 3 ∈ H_set), decide (vec 4 ∈ H_set), decide (vec 5 ∈ H_set),
      decide (vec 6 ∈ H_set), decide (vec 7 ∈ H_set), decide (vec 8 ∈ H_set),
      decide (vec 9 ∈ H_set)].map boolToNat).sum := by
  let T : Finset (Fin 10) := (univ : Finset (Fin 10)).filter (fun i ↦ vec i ∈ H_set)
  have hsub : S ⊆ T.image vec := by
    intro x hx
    rcases hSrange x hx with ⟨i, rfl⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hSH hx⟩, rfl⟩
  have hle_T : #S ≤ #T := (card_le_card hsub).trans_eq (card_image_of_injective T hvinj)
  have hT_eq : #T = ∑ i : Fin 10, boolToNat (decide (vec i ∈ H_set)) := by
    rw [card_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : vec i ∈ H_set <;> simp [boolToNat, h]
  have hsum10 : (∑ i : Fin 10, boolToNat (decide (vec i ∈ H_set))) =
      ([decide (vec 0 ∈ H_set), decide (vec 1 ∈ H_set), decide (vec 2 ∈ H_set),
        decide (vec 3 ∈ H_set), decide (vec 4 ∈ H_set), decide (vec 5 ∈ H_set),
        decide (vec 6 ∈ H_set), decide (vec 7 ∈ H_set), decide (vec 8 ∈ H_set),
        decide (vec 9 ∈ H_set)].map boolToNat).sum := by
    have huniv10 : (univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [huniv10]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Strictly ordered triple `(a, b, c)` on `Fin k` mapped to `{a, b, c} : Finset (Fin k)`. -/
@[expose]
def tripleFinset {k : ℕ} (t : Fin k × Fin k × Fin k) : Finset (Fin k) :=
  {t.1, t.2.1, t.2.2}

/-- Definitional equation for `tripleFinset`. -/
theorem tripleFinset_def {k : ℕ} (t : Fin k × Fin k × Fin k) :
    tripleFinset t = {t.1, t.2.1, t.2.2} := rfl

/-- Two strictly ordered triples `a₁ < b₁ < c₁` and `a₂ < b₂ < c₂` in `Fin k` having the same
`Finset` are equal as tuples. -/
theorem ordered_triple_eq_of_tripleFinset_eq {k : ℕ} {t₁ t₂ : Fin k × Fin k × Fin k}
    (h₁ : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h₂ : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : tripleFinset t₁ = tripleFinset t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  dsimp only at h₁ h₂
  have hm_a1 : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin k)) := by
    change a₁ ∈ tripleFinset (a₂, b₂, c₂); rw [← heq]; simp [tripleFinset]
  have hm_a2 : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin k)) := by
    change a₂ ∈ tripleFinset (a₁, b₁, c₁); rw [heq]; simp [tripleFinset]
  have hm_c1 : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin k)) := by
    change c₁ ∈ tripleFinset (a₂, b₂, c₂); rw [← heq]; simp [tripleFinset]
  have hm_c2 : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin k)) := by
    change c₂ ∈ tripleFinset (a₁, b₁, c₁); rw [heq]; simp [tripleFinset]
  have hm_b1 : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin k)) := by
    change b₁ ∈ tripleFinset (a₂, b₂, c₂); rw [← heq]; simp [tripleFinset]
  simp only [mem_insert, mem_singleton] at hm_a1 hm_a2 hm_c1 hm_c2 hm_b1
  have ha : a₁ = a₂ := by
    apply Fin.ext
    rcases hm_a1 with h_1 | h_1 | h_1 <;> rcases hm_a2 with h_2 | h_2 | h_2
    all_goals { have := congrArg Fin.val h_1; have := congrArg Fin.val h_2; omega }
  have hc : c₁ = c₂ := by
    apply Fin.ext
    rcases hm_c1 with h_1 | h_1 | h_1 <;> rcases hm_c2 with h_2 | h_2 | h_2
    all_goals { have := congrArg Fin.val h_1; have := congrArg Fin.val h_2; omega }
  have hb : b₁ = b₂ := by
    apply Fin.ext
    have := congrArg Fin.val ha
    have := congrArg Fin.val hc
    rcases hm_b1 with h_1 | h_1 | h_1
    all_goals { have := congrArg Fin.val h_1; omega }
  rw [ha, hb, hc]

/-- Boolean coverage check for vertices `u, v : Fin k` in triple tuple `t`. -/
@[expose]
def covFin {k : ℕ} (u v : Fin k) (t : Fin k × Fin k × Fin k) : Bool :=
  (u == t.1 || u == t.2.1 || u == t.2.2) && (v == t.1 || v == t.2.1 || v == t.2.2)

theorem covFin_eq_true_iff {k : ℕ} {u v : Fin k} {t : Fin k × Fin k × Fin k} :
    covFin u v t = true ↔ u ∈ tripleFinset t ∧ v ∈ tripleFinset t := by
  simp only [covFin, tripleFinset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    mem_insert, mem_singleton]
  tauto

/-- Non-recursive 6-tuple distinct representative check over `Fin k × Fin k × Fin k`. -/
@[expose]
def hasDistinctTriples6 {k : ℕ}
    (L₁ L₂ L₃ L₄ L₅ L₆ : List (Fin k × Fin k × Fin k)) : Bool :=
  L₁.any fun t₁ ↦
    L₂.any fun t₂ ↦ (t₁ != t₂) &&
      L₃.any fun t₃ ↦ (t₁ != t₃ && t₂ != t₃) &&
        L₄.any fun t₄ ↦ (t₁ != t₄ && t₂ != t₄ && t₃ != t₄) &&
          L₅.any fun t₅ ↦ (t₁ != t₅ && t₂ != t₅ && t₃ != t₅ && t₄ != t₅) &&
            L₆.any fun t₆ ↦
              (t₁ != t₆ && t₂ != t₆ && t₃ != t₆ && t₄ != t₆ && t₅ != t₆)

/-- Check whether `act` (a list of strictly ordered triples in `Fin k`) contains a Berge-$K_4$ on
one of the candidate cores in `cores`. -/
@[expose]
def checkCoresBK4 {k : ℕ} (cores : List (Fin k × Fin k × Fin k × Fin k))
    (act : List (Fin k × Fin k × Fin k)) : Bool :=
  cores.any fun (c₀, c₁, c₂, c₃) ↦
    (decide (c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃)) &&
    hasDistinctTriples6
      (act.filter (covFin c₀ c₁))
      (act.filter (covFin c₀ c₂))
      (act.filter (covFin c₀ c₃))
      (act.filter (covFin c₁ c₂))
      (act.filter (covFin c₁ c₃))
      (act.filter (covFin c₂ c₃))

/-- Soundness of `checkCoresBK4`: if every tuple `t ∈ act` is strictly ordered and `tripleFinset t`
maps into `H.edges` under `f : Fin k → V` (`k ≤ 9` injective), then `checkCoresBK4 cores act = true`
implies `ContainsBoundedBergeK4 H 9`. -/
theorem containsBoundedBergeK4_of_checkCoresBK4 {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hk : k ≤ 9)
    {f : Fin k → V} (hfinj : Function.Injective f)
    {cores : List (Fin k × Fin k × Fin k × Fin k)}
    {act : List (Fin k × Fin k × Fin k)}
    (hord : ∀ t ∈ act, t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (hmemH : ∀ t ∈ act, (tripleFinset t).image f ∈ H.edges)
    (hchk : checkCoresBK4 cores act = true) :
    ContainsBoundedBergeK4 H 9 := by
  simp only [checkCoresBK4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨c₀, c₁, c₂, c₃⟩, _, ⟨hc01, hc12, hc23⟩, hdist⟩
  simp only [hasDistinctTriples6, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.mem_filter] at hdist
  rcases hdist with ⟨t₁, ⟨ht₁A, hc₁⟩, t₂, ⟨ht₂A, hc₂⟩, h12, t₃, ⟨ht₃A, hc₃⟩, ⟨h13, h23⟩,
    t₄, ⟨ht₄A, hc₄⟩, ⟨⟨h14, h24⟩, h34⟩, t₅, ⟨ht₅A, hc₅⟩, ⟨⟨⟨h15, h25⟩, h35⟩, h45⟩,
    t₆, ⟨ht₆A, hc₆⟩, ⟨⟨⟨⟨h16, h26⟩, h36⟩, h46⟩, h56⟩⟩
  let E₀ : Finset (Finset (Fin k)) := (act.map tripleFinset).toFinset
  have hsubE₀ : ∀ s ∈ E₀, s.image f ∈ H.edges := by
    intro s hs
    rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, htA, rfl⟩
    exact hmemH t htA
  refine containsBoundedBergeK4_of_hasFinBergeK4 hk hfinj hsubE₀ ?_
  refine ⟨c₀, c₁, c₂, c₃, hc01, hc12, hc23,
    tripleFinset t₁, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₁A),
      covFin_eq_true_iff.mp hc₁⟩,
    tripleFinset t₂, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₂A),
      covFin_eq_true_iff.mp hc₂⟩,
    tripleFinset t₃, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₃A),
      covFin_eq_true_iff.mp hc₃⟩,
    tripleFinset t₄, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₄A),
      covFin_eq_true_iff.mp hc₄⟩,
    tripleFinset t₅, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₅A),
      covFin_eq_true_iff.mp hc₅⟩,
    tripleFinset t₆, mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem ht₆A),
      covFin_eq_true_iff.mp hc₆⟩, ?_⟩
  have hneq : ∀ {a b : Fin k × Fin k × Fin k}, a ∈ act → b ∈ act → a ≠ b →
      tripleFinset a ≠ tripleFinset b :=
    fun ha hb hab hEq ↦ hab (ordered_triple_eq_of_tripleFinset_eq (hord _ ha) (hord _ hb) hEq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  exact ⟨⟨hneq ht₁A ht₂A h12, hneq ht₁A ht₃A h13, hneq ht₁A ht₄A h14,
          hneq ht₁A ht₅A h15, hneq ht₁A ht₆A h16⟩,
         ⟨hneq ht₂A ht₃A h23, hneq ht₂A ht₄A h24, hneq ht₂A ht₅A h25, hneq ht₂A ht₆A h26⟩,
         ⟨hneq ht₃A ht₄A h34, hneq ht₃A ht₅A h35, hneq ht₃A ht₆A h36⟩,
         ⟨hneq ht₄A ht₅A h45, hneq ht₄A ht₆A h46⟩,
         hneq ht₅A ht₆A h56⟩

/-- Helper: filter a $10$-element list by $10$ Booleans without index bounds. -/
@[expose]
def selectByBools {α : Type*} : List α → List Bool → List α
  | x :: xs, b :: bs => if b then x :: selectByBools xs bs else selectByBools xs bs
  | _, _ => []

theorem mem_selectByBools_sub {α : Type*} {xs : List α} {bs : List Bool} {x : α}
    (h : x ∈ selectByBools xs bs) : x ∈ xs := by
  induction xs generalizing bs with
  | nil => simp [selectByBools] at h
  | cons y ys ih =>
    cases bs with
    | nil => simp [selectByBools] at h
    | cons b bs' =>
      simp only [selectByBools] at h
      split_ifs at h with hb
      · rcases List.mem_cons.mp h with rfl | hm
        · exact List.Mem.head ys
        · exact List.Mem.tail y (ih hm)
      · exact List.Mem.tail y (ih h)

theorem mem_selectByBools_decide {α : Type*} {xs : List α} (P : α → Prop)
    [DecidablePred P] {x : α}
    (hx : x ∈ selectByBools xs (xs.map (fun y ↦ decide (P y)))) : P x := by
  induction xs with
  | nil => simp [selectByBools] at hx
  | cons y ys ih =>
    simp only [List.map_cons, selectByBools] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl | hm
      · exact of_decide_eq_true h
      · exact ih hm
    · exact ih hx

theorem mem_selectByBools_ten_true {α : Type*} (v : Fin 10 → α) (P : α → Prop)
    [DecidablePred P] {x : α}
    (hx : x ∈ selectByBools [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9]
      [decide (P (v 0)), decide (P (v 1)), decide (P (v 2)), decide (P (v 3)),
       decide (P (v 4)), decide (P (v 5)), decide (P (v 6)), decide (P (v 7)),
       decide (P (v 8)), decide (P (v 9))]) : P x :=
  mem_selectByBools_decide P hx

end BoolTreeVerifier

/-! ### 4. Theorem 10: $n = 5$ and $n = 6$ (`main.tex:412–471`) -/

section FiveAndSix

/-- Enumeration of the $10$ strictly ordered triples on `Fin 5`. -/
@[expose]
def triplesFin5Vec : Fin 10 → (Fin 5 × Fin 5 × Fin 5)
  | 0 => (0, 1, 2) | 1 => (0, 1, 3) | 2 => (0, 1, 4) | 3 => (0, 2, 3) | 4 => (0, 2, 4)
  | 5 => (0, 3, 4) | 6 => (1, 2, 3) | 7 => (1, 2, 4) | 8 => (1, 3, 4) | 9 => (2, 3, 4)

/-- List of the $10$ strictly ordered triples on `Fin 5`. -/
@[expose]
def triplesFin5List : List (Fin 5 × Fin 5 × Fin 5) :=
  [triplesFin5Vec 0, triplesFin5Vec 1, triplesFin5Vec 2, triplesFin5Vec 3, triplesFin5Vec 4,
   triplesFin5Vec 5, triplesFin5Vec 6, triplesFin5Vec 7, triplesFin5Vec 8, triplesFin5Vec 9]

/-- Definitional equation for `triplesFin5List`. -/
theorem triplesFin5List_def :
    triplesFin5List =
      [triplesFin5Vec 0, triplesFin5Vec 1, triplesFin5Vec 2, triplesFin5Vec 3, triplesFin5Vec 4,
       triplesFin5Vec 5, triplesFin5Vec 6, triplesFin5Vec 7, triplesFin5Vec 8,
       triplesFin5Vec 9] := rfl

/-- List of the $5$ strictly ordered $4$-cores on `Fin 5`. -/
@[expose]
def coresFin5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)]

/-- Definitional equation for `coresFin5`. -/
theorem coresFin5_def :
    coresFin5 = [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)] := rfl

private lemma fin5_six_triples_bool (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : Bool) :
    let bs := [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉]
    ([b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉].map boolToNat).sum < 6 ||
      checkCoresBK4 coresFin5 (selectByBools triplesFin5List bs) = true := by
  decide +revert

theorem triplesFin5Vec_ordered (i : Fin 10) :
    (triplesFin5Vec i).1 < (triplesFin5Vec i).2.1 ∧
      (triplesFin5Vec i).2.1 < (triplesFin5Vec i).2.2 := by
  fin_cases i <;> decide

theorem triplesFin5_exhaustive (s : Finset (Fin 5)) (hs : #s = 3) :
    ∃ i : Fin 10, tripleFinset (triplesFin5Vec i) = s := by
  have hm : s ∈ (univ : Finset (Fin 5)).powersetCard 3 :=
    mem_powersetCard.mpr ⟨subset_univ s, hs⟩
  revert hm s; decide

/-- On $5$ vertices, any triple system `H` without a Berge-$K_4$ spanning at most $9$ vertices has
at most $5$ hyperedges (`main.tex:423–435`). -/
theorem card_edges_le_five_of_card_eq_five {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V = 5)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    #H.edges ≤ 5 := by
  by_contra hgt
  have hge6 : 6 ≤ #H.edges := by omega
  let φ : Fin 5 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let vec : Fin 10 → Finset V := fun i ↦ (tripleFinset (triplesFin5Vec i)).image φ
  have hvinj : Function.Injective vec := by
    intro i j hij
    have htf : tripleFinset (triplesFin5Vec i) = tripleFinset (triplesFin5Vec j) :=
      image_injective φ.injective hij
    have htup := ordered_triple_eq_of_tripleFinset_eq
      (triplesFin5Vec_ordered i) (triplesFin5Vec_ordered j) htf
    revert htup; fin_cases i <;> fin_cases j <;> decide
  have hrange : ∀ e ∈ H.edges, ∃ i : Fin 10, vec i = e := by
    intro e he
    have hc3 : #(e.image φ.symm) = 3 := by
      rw [card_image_of_injective _ φ.symm.injective, H.edge_card e he]
    rcases triplesFin5_exhaustive (e.image φ.symm) hc3 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp only [vec]
    rw [hi, image_image]
    ext v; simp
  have hsum := sum_bool_vec10_ge hvinj (Subset.refl H.edges) hrange
  have hchk := fin5_six_triples_bool
    (decide (vec 0 ∈ H.edges)) (decide (vec 1 ∈ H.edges)) (decide (vec 2 ∈ H.edges))
    (decide (vec 3 ∈ H.edges)) (decide (vec 4 ∈ H.edges)) (decide (vec 5 ∈ H.edges))
    (decide (vec 6 ∈ H.edges)) (decide (vec 7 ∈ H.edges)) (decide (vec 8 ∈ H.edges))
    (decide (vec 9 ∈ H.edges))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hlt6 | hbk4
  · omega
  · refine hfree (containsBoundedBergeK4_of_checkCoresBK4 (by decide : 5 ≤ 9) φ.injective ?_ ?_
      hbk4)
    · intro t ht
      have hmt := mem_selectByBools_sub ht
      simp only [triplesFin5List, List.mem_cons, List.not_mem_nil, or_false] at hmt
      rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro t ht
      exact mem_selectByBools_ten_true triplesFin5Vec
        (fun s ↦ (tripleFinset s).image φ ∈ H.edges) ht

/-- Explicit $5$-triple Berge-$K_4$-free witness on `Fin 5` (`main.tex:424`), achieving
`#edges = 5 > 4 = balancedPartiteCount 5`. -/
def fiveTripleWitness : UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

theorem fiveTripleWitness_props :
    #fiveTripleWitness.edges = 5 ∧
      fiveTripleWitness.IsBergeFree completeGraphFour ∧
      fiveTripleWitness.IsFree bergeK4WithoutExpansion := by
  have hc5 : #fiveTripleWitness.edges = 5 := by decide
  refine ⟨hc5, isBergeFree_of_card_edges_lt_six (by omega),
    isFree_bergeK4WithoutExpansion_iff.mpr (not_containsBoundedBergeK4_of_card_edges_lt_six
      (by omega))⟩

-- Fixed `K_4^3` triples on `{0, 1, 2, 3}` plus the `10` remaining triples on `Fin 6` when `3` is
-- isolated in `traceSimpleGraph H {0, 1, 2}` and has no further loops:
private def fixedK4Fin6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

private def extraFin6Vec : Fin 10 → (Fin 6 × Fin 6 × Fin 6)
  | 0 => (0, 1, 4) | 1 => (0, 2, 4) | 2 => (1, 2, 4)
  | 3 => (0, 1, 5) | 4 => (0, 2, 5) | 5 => (1, 2, 5)
  | 6 => (0, 4, 5) | 7 => (1, 4, 5) | 8 => (2, 4, 5)
  | 9 => (3, 4, 5)

private def extraFin6List : List (Fin 6 × Fin 6 × Fin 6) :=
  [extraFin6Vec 0, extraFin6Vec 1, extraFin6Vec 2, extraFin6Vec 3, extraFin6Vec 4,
   extraFin6Vec 5, extraFin6Vec 6, extraFin6Vec 7, extraFin6Vec 8, extraFin6Vec 9]

private def coresFin6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5),
   (0, 1, 4, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5),
   (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5)]

private lemma fin6_k4_five_extra_bool (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : Bool) :
    let bs := [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉]
    (bs.map boolToNat).sum < 5 ||
      checkCoresBK4 coresFin6 (fixedK4Fin6 ++ selectByBools extraFin6List bs) = true := by
  decide +revert

private lemma extraFin6Vec_ordered (i : Fin 10) :
    (extraFin6Vec i).1 < (extraFin6Vec i).2.1 ∧
      (extraFin6Vec i).2.1 < (extraFin6Vec i).2.2 := by
  fin_cases i <;> decide

private lemma fin6_allowed_exhaustive (s : Finset (Fin 6)) (hs : #s = 3)
    (hnot_k4 : ¬ s ⊆ ({0, 1, 2, 3} : Finset (Fin 6)))
    (hno_3_base : ¬ ((3 : Fin 6) ∈ s ∧ (s ∩ ({0, 1, 2} : Finset (Fin 6))).Nonempty)) :
    ∃ i : Fin 10, tripleFinset (extraFin6Vec i) = s := by
  have hm : s ∈ (univ : Finset (Fin 6)).powersetCard 3 :=
    mem_powersetCard.mpr ⟨subset_univ s, hs⟩
  revert hno_3_base hnot_k4 hm s
  decide

private lemma fin6_sub_0123_cases (s : Finset (Fin 6))
    (hs : s ⊆ ({0, 1, 2, 3} : Finset (Fin 6))) (hc : #s = 3) :
    s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3} := by
  have hm : s ∈ ({0, 1, 2, 3} : Finset (Fin 6)).powersetCard 3 :=
    mem_powersetCard.mpr ⟨hs, hc⟩
  revert hm; revert s; decide

private lemma fin_k4_five_verts_sc0 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {0, 2, 4} } : Finset (Finset (Fin 5))) := by decide

private lemma fin_k4_five_verts_sc1 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {1, 2, 4} } : Finset (Finset (Fin 5))) := by decide

private lemma fin_k4_five_verts_sc3 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {3, 2, 4} } : Finset (Finset (Fin 5))) := by decide

private lemma fin_k4_six_verts_sc0 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {0, 2, 5} } : Finset (Finset (Fin 6))) := by decide

private lemma fin_k4_six_verts_sc1 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {1, 2, 5} } : Finset (Finset (Fin 6))) := by decide

private lemma fin_k4_six_verts_sc3 :
    HasFinBergeK4 ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3, 4},
      {3, 2, 5} } : Finset (Finset (Fin 6))) := by decide

/-- Extract a $K_4^3$ copy `[a, b, c, d]` where `d` is isolated in `traceSimpleGraph H {a, b, c}`
and has `loopMult = 3` (`main.tex:267–283`). -/
theorem exists_k4_base_isolated {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ ContainsBoundedBergeK4 H 9)
    (hk4 : completeTripleFour.Embeds H) :
    ∃ a b c d : V, [a, b, c, d].Nodup ∧
      ∃ hd : d ∉ ({a, b, c} : Finset V),
      ({a, b, c} : Finset V) ∈ H.edges ∧
      ({a, b, d} : Finset V) ∈ H.edges ∧
      ({a, c, d} : Finset V) ∈ H.edges ∧
      ({b, c, d} : Finset V) ∈ H.edges ∧
      (∀ w : {v : V // v ∉ ({a, b, c} : Finset V)},
        ¬ (traceSimpleGraph H {a, b, c}).Adj ⟨d, hd⟩ w) ∧
      #(traceEdges H {a, b, c}) ≤ 3 + componentBound (Fintype.card V - 4) := by
  classical
  rcases embeds_iff.mp hk4 with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hmem4 : ∀ i j k : Fin 4, i < j → j < k → ({f i, f j, f k} : Finset V) ∈ H.edges := by
    intro i j k hij hjk
    have ht : ({i, j, k} : Finset (Fin 4)) ∈ completeTripleFour.edges := by
      rw [completeTripleFour_def, mem_edges_complete]
      rw [card_insert_of_notMem, card_pair (ne_of_lt hjk)]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ne_of_lt hij, ne_of_lt (hij.trans hjk)⟩
    have himg := (isHom_iff.mp hfhom) {i, j, k} ht
    simpa [image_insert, image_singleton] using himg
  set v₁ := f 0
  set v₂ := f 1
  set v₃ := f 2
  set x := f 3
  have he123 : ({v₁, v₂, v₃} : Finset V) ∈ H.edges := hmem4 0 1 2 (by decide) (by decide)
  have he12x : ({v₁, v₂, x} : Finset V) ∈ H.edges := hmem4 0 1 3 (by decide) (by decide)
  have he13x : ({v₁, v₃, x} : Finset V) ∈ H.edges := hmem4 0 2 3 (by decide) (by decide)
  have he23x : ({v₂, v₃, x} : Finset V) ∈ H.edges := hmem4 1 2 3 (by decide) (by decide)
  have hiso_trace_le : ∀ (a b c d : V) (hnd : [a, b, c, d].Nodup)
      (hd : d ∉ ({a, b, c} : Finset V)),
      ({a, b, c} : Finset V) ∈ H.edges → ({a, b, d} : Finset V) ∈ H.edges →
      ({b, c, d} : Finset V) ∈ H.edges →
      (∀ w : {v : V // v ∉ ({a, b, c} : Finset V)},
        ¬ (traceSimpleGraph H {a, b, c}).Adj ⟨d, hd⟩ w) →
      #(traceEdges H {a, b, c}) ≤ 3 + componentBound (Fintype.card V - 4) := by
    intro a b c d hnd hd habc habd hbcd hiso
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hac, _⟩, ⟨hbc, _⟩, _, -⟩
    let B₀ : BergeTriangle H :=
      { v₁ := a, v₂ := b, v₃ := c, x := d, y := d,
        ne₁₂ := hab, ne₁₃ := hac, ne₂₃ := hbc,
        x_not_mem := hd, y_not_mem := hd,
        base_mem := habc, left_loop_mem := habd, right_loop_mem := hbcd }
    let d₀ : {v : V // v ∉ B₀.base} := ⟨d, hd⟩
    set R := (univ : Finset {v : V // v ∉ B₀.base}) \ {d₀}
    have hdisj : Disjoint ({d₀} : Finset _) R := disjoint_sdiff_self_right
    have hunion : ({d₀} : Finset _) ∪ R = univ := union_sdiff_of_subset (subset_univ _)
    have hno_cross : ∀ u ∈ ({d₀} : Finset _), ∀ w ∈ R,
        ¬ (traceSimpleGraph H B₀.base).Adj u w := fun u hu w _ ↦ by
      rw [mem_singleton.mp hu]; exact hiso w
    have hRclosed : ∀ u ∈ R, ∀ w, (traceSimpleGraph H B₀.base).Adj u w → w ∈ R :=
      fun u hu w hadj ↦ mem_sdiff.mpr ⟨mem_univ w, fun hwd ↦ by
        rw [mem_singleton.mp hwd] at hadj; exact hiso u hadj.symm⟩
    have hd_le3 : #(traceSubEdges H B₀.base {d₀}) ≤ 3 := by
      have hp0 : #(traceSimpleSubEdges H B₀.base {d₀}) = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro p hp
        refine Sym2.ind (fun x₁ x₂ hp' ↦ ?_) p hp
        rcases mem_filter.mp (mem_filter.mp hp').1 with ⟨hmem, hnd_p⟩
        have h1 : x₁ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₁ (Sym2.mem_mk_left _ _))
        have h2 : x₂ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₂ (Sym2.mem_mk_right _ _))
        exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
      have hp_empty : (({d₀} : Finset _).sym2.filter (fun p ↦ ¬ p.IsDiag)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro p hp
        refine Sym2.ind (fun x₁ x₂ hp' ↦ ?_) p hp
        rcases mem_filter.mp hp' with ⟨hmem, hnd_p⟩
        have h1 : x₁ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₁ (Sym2.mem_mk_left _ _))
        have h2 : x₂ = d₀ := mem_singleton.mp ((mem_sym2_iff.mp hmem) x₂ (Sym2.mem_mk_right _ _))
        exact hnd_p (Sym2.mk_isDiag_iff.mpr (h1.trans h2.symm))
      rw [card_traceSubEdges_eq_simple_add_surplus, hp0, zero_add, traceSurplus_def, sum_singleton,
        hp_empty, sum_empty, add_zero, loopMult_def]
      have hinj : ∀ e₁ ∈ traceLoops H B₀.base d, ∀ e₂ ∈ traceLoops H B₀.base d,
          traceEdgeLabel B₀.base e₁ = traceEdgeLabel B₀.base e₂ → e₁ = e₂ :=
        fun _ h1 _ h2 hEq ↦ traceEdgeLabel_injOn_traceLoops h1 h2 hEq
      have hsub : (traceLoops H B₀.base d).image (traceEdgeLabel B₀.base) ⊆
          B₀.base.powersetCard 2 := fun L hL ↦ by
        rcases mem_image.mp hL with ⟨e, he, rfl⟩
        exact mem_powersetCard.mpr ⟨inter_subset_right, ((mem_traceLoops_iff d₀.2).mp he).2.2⟩
      have h3 : #(B₀.base.powersetCard 2) = 3 := by rw [card_powersetCard, B₀.card_base]; decide
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans_eq h3
    have hR_bound : #(traceSubEdges H B₀.base R) ≤ componentBound #R :=
      card_traceSubEdges_le_componentBound_of_closed hRclosed fun C hC hCR ↦
        card_traceSubEdges_le_componentBound_of_subset_Z B₀ hfree hC fun u hu ↦ by
          have hud : u ≠ d₀ := mem_singleton.not.mp (mem_sdiff.mp (hCR hu)).2
          have hval : u.1 ≠ d := fun h ↦ hud (Subtype.ext h)
          exact ⟨hval, hval⟩
    have hRcard : #R = Fintype.card V - 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_traceVerts_univ, B₀.card_base, card_singleton]
      omega
    have hsplit := card_traceSubEdges_union_of_no_cross_edge H B₀.base hdisj hno_cross
    rw [hunion, traceSubEdges_univ] at hsplit
    change #(traceEdges H B₀.base) ≤ _
    rw [hsplit, ← hRcard]
    exact Nat.add_le_add hd_le3 hR_bound
  have hnd4 : [v₁, v₂, v₃, x].Nodup := by
    have h0123 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    simpa [v₁, v₂, v₃, x] using h0123.map hfinj
  have hx_not : x ∉ ({v₁, v₂, v₃} : Finset V) := by simp [v₁, v₂, v₃, x, hfinj.eq_iff]
  by_cases hiso_x : ∀ w : {v : V // v ∉ ({v₁, v₂, v₃} : Finset V)},
      ¬ (traceSimpleGraph H {v₁, v₂, v₃}).Adj ⟨x, hx_not⟩ w
  · exact ⟨v₁, v₂, v₃, x, hnd4, hx_not, he123, he12x, he13x, he23x, hiso_x,
      hiso_trace_le v₁ v₂ v₃ x hnd4 hx_not he123 he12x he23x hiso_x⟩
  · push Not at hiso_x
    rcases hiso_x with ⟨z, hadj_xz⟩
    rcases traceSimpleGraph_adj_iff_exists.mp hadj_xz with ⟨hxz_sub, e_xz, he_xzH, hx_e, hz_e, hc1⟩
    have hxz : x ≠ z.1 := fun h ↦ hxz_sub (Subtype.ext h)
    rcases card_eq_one.mp hc1 with ⟨a_lbl, ha_lbl⟩
    have ha_in_base : a_lbl ∈ ({v₁, v₂, v₃} : Finset V) :=
      (mem_inter.mp (ha_lbl ▸ mem_singleton_self a_lbl)).2
    have he_xz_form := trace_pair_edge_eq he_xzH hx_not z.2 hxz hx_e hz_e ha_lbl
    obtain ⟨a, b, c, hnd_abcx, habc_eq, habx, hacx, hbcx, rfl⟩ : ∃ a b c : V,
        [a, b, c, x].Nodup ∧ ({a, b, c} : Finset V) = {v₁, v₂, v₃} ∧
        ({a, b, x} : Finset V) ∈ H.edges ∧ ({a, c, x} : Finset V) ∈ H.edges ∧
        ({b, c, x} : Finset V) ∈ H.edges ∧ a = a_lbl := by
      simp only [mem_insert, mem_singleton] at ha_in_base
      rcases ha_in_base with ha1 | ha2 | ha3
      · exact ⟨v₁, v₂, v₃, hnd4, rfl, he12x, he13x, he23x, ha1.symm⟩
      · refine ⟨v₂, v₁, v₃, ?_, finset_triple_swap12 v₂ v₁ v₃,
          (finset_triple_swap12 v₂ v₁ x).symm ▸ he12x, he23x, he13x, ha2.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd4 ⊢
        exact ⟨⟨hnd4.1.1.symm, hnd4.2.1.1, hnd4.2.1.2⟩, ⟨hnd4.1.2.1, hnd4.1.2.2⟩, hnd4.2.2⟩
      · refine ⟨v₃, v₁, v₂, ?_, ?_,
          (finset_triple_swap12 v₃ v₁ x).symm ▸ he13x,
          (finset_triple_swap12 v₃ v₂ x).symm ▸ he23x, he12x, ha3.symm⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd4 ⊢
          exact ⟨⟨hnd4.1.2.1.symm, hnd4.2.1.1.symm, hnd4.2.2⟩, ⟨hnd4.1.1, hnd4.1.2.2⟩,
            hnd4.2.1.2⟩
        · rw [finset_triple_swap12, finset_triple_swap23]
    have habc_H : ({a, b, c} : Finset V) ∈ H.edges := habc_eq ▸ he123
    have haxz_H : ({a, x, z.1} : Finset V) ∈ H.edges := he_xz_form ▸ he_xzH
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd_abcx
    rcases hnd_abcx with ⟨⟨hab, hac, hax⟩, ⟨hbc, hbx⟩, hcx⟩
    have hnd_abxc : [a, b, x, c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hab, hax, hac⟩, ⟨hbx, hbc⟩, hcx.symm⟩
    have hc_not_abx : c ∉ ({a, b, x} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hac.symm, hbc.symm, hcx⟩
    have hbxc_H : ({b, x, c} : Finset V) ∈ H.edges := (finset_triple_swap23 b x c).symm ▸ hbcx
    have haxc_H : ({a, x, c} : Finset V) ∈ H.edges := (finset_triple_swap23 a x c).symm ▸ hacx
    have hiso_c : ∀ w : {v : V // v ∉ ({a, b, x} : Finset V)},
        ¬ (traceSimpleGraph H {a, b, x}).Adj ⟨c, hc_not_abx⟩ w := by
      intro w hadj_cw
      rcases traceSimpleGraph_adj_iff_exists.mp hadj_cw with
        ⟨hcw_sub, e_cw, he_cwH, hc_e, hw_e, hc1'⟩
      have hcw : c ≠ w.1 := fun h ↦ hcw_sub (Subtype.ext h)
      rcases card_eq_one.mp hc1' with ⟨p_lbl, hp_lbl⟩
      have hp_abx : p_lbl ∈ ({a, b, x} : Finset V) :=
        (mem_inter.mp (hp_lbl ▸ mem_singleton_self p_lbl)).2
      have he_cw_form := trace_pair_edge_eq he_cwH hc_not_abx w.2 hcw hc_e hw_e hp_lbl
      have hz_abc : z.1 ∉ ({a, b, c} : Finset V) := habc_eq.symm ▸ z.2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hz_abc
      have hw_abx : w.1 ∉ ({a, b, x} : Finset V) := w.2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hw_abx
      by_cases hwz : w.1 = z.1
      · let f5 : Fin 5 → V := ![a, b, c, x, z.1]
        have hf5 : Function.Injective f5 := by
          apply vec5_injective
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨hab, hac, hax, hz_abc.1.symm⟩, ⟨hbc, hbx, hz_abc.2.1.symm⟩,
            ⟨hcx, hz_abc.2.2.symm⟩, hxz⟩
        simp only [mem_insert, mem_singleton] at hp_abx
        rcases hp_abx with rfl | rfl | rfl
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f5, image_insert, image_singleton] using habc_H
                · simpa [f5, image_insert, image_singleton] using habx
                · simpa [f5, image_insert, image_singleton] using hacx
                · simpa [f5, image_insert, image_singleton] using hbcx
                · simpa [f5, image_insert, image_singleton] using haxz_H
                · rw [show ({0, 2, 4} : Finset (Fin 5)).image f5 = e_cw by
                    rw [he_cw_form, hwz]; simp [f5, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_five_verts_sc0)
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f5, image_insert, image_singleton] using habc_H
                · simpa [f5, image_insert, image_singleton] using habx
                · simpa [f5, image_insert, image_singleton] using hacx
                · simpa [f5, image_insert, image_singleton] using hbcx
                · simpa [f5, image_insert, image_singleton] using haxz_H
                · rw [show ({1, 2, 4} : Finset (Fin 5)).image f5 = e_cw by
                    rw [he_cw_form, hwz]; simp [f5, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_five_verts_sc1)
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 5 ≤ 9) hf5
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f5, image_insert, image_singleton] using habc_H
                · simpa [f5, image_insert, image_singleton] using habx
                · simpa [f5, image_insert, image_singleton] using hacx
                · simpa [f5, image_insert, image_singleton] using hbcx
                · simpa [f5, image_insert, image_singleton] using haxz_H
                · rw [show ({3, 2, 4} : Finset (Fin 5)).image f5 = e_cw by
                    rw [he_cw_form, hwz]; simp [f5, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_five_verts_sc3)
      · let f6 : Fin 6 → V := ![a, b, c, x, z.1, w.1]
        have hf6 : Function.Injective f6 := by
          apply vec6_injective
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            or_false, not_or, not_false_eq_true, and_true]
          exact ⟨⟨hab, hac, hax, hz_abc.1.symm, hw_abx.1.symm⟩,
            ⟨hbc, hbx, hz_abc.2.1.symm, hw_abx.2.1.symm⟩,
            ⟨hcx, hz_abc.2.2.symm, hcw⟩,
            ⟨hxz, hw_abx.2.2.symm⟩, Ne.symm hwz⟩
        simp only [mem_insert, mem_singleton] at hp_abx
        rcases hp_abx with rfl | rfl | rfl
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f6, image_insert, image_singleton] using habc_H
                · simpa [f6, image_insert, image_singleton] using habx
                · simpa [f6, image_insert, image_singleton] using hacx
                · simpa [f6, image_insert, image_singleton] using hbcx
                · simpa [f6, image_insert, image_singleton] using haxz_H
                · rw [show ({0, 2, 5} : Finset (Fin 6)).image f6 = e_cw by
                    rw [he_cw_form]; simp [f6, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_six_verts_sc0)
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f6, image_insert, image_singleton] using habc_H
                · simpa [f6, image_insert, image_singleton] using habx
                · simpa [f6, image_insert, image_singleton] using hacx
                · simpa [f6, image_insert, image_singleton] using hbcx
                · simpa [f6, image_insert, image_singleton] using haxz_H
                · rw [show ({1, 2, 5} : Finset (Fin 6)).image f6 = e_cw by
                    rw [he_cw_form]; simp [f6, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_six_verts_sc1)
        · exact hfree (containsBoundedBergeK4_of_hasFinBergeK4 (by decide : 6 ≤ 9) hf6
            (by intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
                · simpa [f6, image_insert, image_singleton] using habc_H
                · simpa [f6, image_insert, image_singleton] using habx
                · simpa [f6, image_insert, image_singleton] using hacx
                · simpa [f6, image_insert, image_singleton] using hbcx
                · simpa [f6, image_insert, image_singleton] using haxz_H
                · rw [show ({3, 2, 5} : Finset (Fin 6)).image f6 = e_cw by
                    rw [he_cw_form]; simp [f6, image_insert, image_singleton]]
                  exact he_cwH)
            fin_k4_six_verts_sc3)
    exact ⟨a, b, x, c, hnd_abxc, hc_not_abx, habx, habc_H, haxc_H, hbxc_H, hiso_c,
      hiso_trace_le a b x c hnd_abxc hc_not_abx habx habc_H hbxc_H hiso_c⟩

/-- On $6$ vertices, any triple system `H` without a Berge-$K_4$ spanning at most $9$ vertices has
at most $8 = f(6)$ hyperedges (`main.tex:439–471`). -/
theorem card_edges_le_eight_of_card_eq_six {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card V = 6)
    (hfree : ¬ ContainsBoundedBergeK4 H 9) :
    #H.edges ≤ 8 := by
  by_contra hgt
  have hge9 : 9 ≤ #H.edges := by omega
  by_cases hk4 : completeTripleFour.Embeds H
  · rcases exists_k4_base_isolated hfree hk4 with
      ⟨a, b, c, d, hnd4, hd_not, habc, habd, hacd, hbcd, hiso_d, _⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
    rcases hnd4 with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩
    have hc4 : #({a, b, c, d} : Finset V) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    have hrem2 : #((univ : Finset V) \ {a, b, c, d}) = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, hc4]
    rcases card_eq_two.mp hrem2 with ⟨z₁, z₂, hz12, hz_eq⟩
    have hz1_in : z₁ ∈ (univ : Finset V) \ {a, b, c, d} := by rw [hz_eq]; simp
    have hz2_in : z₂ ∈ (univ : Finset V) \ {a, b, c, d} := by rw [hz_eq]; simp
    have hz1_not := (mem_sdiff.mp hz1_in).2
    have hz2_not := (mem_sdiff.mp hz2_in).2
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hz1_not hz2_not
    let f6 : Fin 6 → V := ![a, b, c, d, z₁, z₂]
    have hf6 : Function.Injective f6 := by
      apply vec6_injective
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hab, hac, had, hz1_not.1.symm, hz2_not.1.symm⟩,
        ⟨hbc, hbd, hz1_not.2.1.symm, hz2_not.2.1.symm⟩,
        ⟨hcd, hz1_not.2.2.1.symm, hz2_not.2.2.1.symm⟩,
        ⟨hz1_not.2.2.2.symm, hz2_not.2.2.2.symm⟩, hz12⟩
    have hf6_surj : (univ : Finset (Fin 6)).image f6 = univ :=
      eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ, hcard, card_image_of_injective _ hf6, card_univ, Fintype.card_fin])
    let K4_edges : Finset (Finset V) := {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}}
    have hK4_sub : K4_edges ⊆ H.edges := by
      intro e he; simp only [K4_edges, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    have hK4_le4 : #K4_edges ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    let S_extra := H.edges \ K4_edges
    have hS_ge5 : 5 ≤ #S_extra := by
      have := card_sdiff_add_card_inter H.edges K4_edges
      rw [inter_eq_right.mpr hK4_sub] at this
      change #(H.edges \ K4_edges) + #K4_edges = #H.edges at this
      change 5 ≤ #(H.edges \ K4_edges)
      omega
    let vec : Fin 10 → Finset V := fun i ↦ (tripleFinset (extraFin6Vec i)).image f6
    have hvinj : Function.Injective vec := by
      intro i j hij
      have htf := image_injective hf6 hij
      have htup := ordered_triple_eq_of_tripleFinset_eq
        (extraFin6Vec_ordered i) (extraFin6Vec_ordered j) htf
      revert htup; fin_cases i <;> fin_cases j <;> decide
    have hrange : ∀ e ∈ S_extra, ∃ i : Fin 10, vec i = e := by
      intro e heS
      rcases mem_sdiff.mp heS with ⟨heH, he_not_K4⟩
      let s : Finset (Fin 6) := univ.filter (fun idx ↦ f6 idx ∈ e)
      have hs_img : s.image f6 = e := by
        apply Subset.antisymm
        · intro v hv; rcases mem_image.mp hv with ⟨idx, hidx, rfl⟩
          exact (mem_filter.mp hidx).2
        · intro v hv
          have hvu : v ∈ (univ : Finset (Fin 6)).image f6 := hf6_surj ▸ mem_univ v
          rcases mem_image.mp hvu with ⟨idx, _, rfl⟩
          exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ idx, hv⟩, rfl⟩
      have hs3 : #s = 3 := by
        have := H.edge_card e heH
        rwa [← hs_img, card_image_of_injective _ hf6] at this
      have hnot_k4_s : ¬ s ⊆ ({0, 1, 2, 3} : Finset (Fin 6)) := by
        intro hsub4
        apply he_not_K4
        rw [← hs_img]
        rcases fin6_sub_0123_cases s hsub4 hs3 with hs0 | hs1 | hs2 | hs3
        · rw [hs0]; simp [K4_edges, f6, image_insert, image_singleton]
        · rw [hs1]; simp [K4_edges, f6, image_insert, image_singleton]
        · rw [hs2]; simp [K4_edges, f6, image_insert, image_singleton]
        · rw [hs3]; simp [K4_edges, f6, image_insert, image_singleton]
      have hno_3_base : ¬ ((3 : Fin 6) ∈ s ∧ (s ∩ ({0, 1, 2} : Finset (Fin 6))).Nonempty) := by
        rintro ⟨h3s, idx₀, hidx₀⟩
        -- Since `¬ s ⊆ {0,1,2,3}` and `#s = 3`, `s` contains some `r ∈ {4, 5}` (`f6 r ∈ {z₁, z₂}`)
        -- and `#(s ∩ {0,1,2}) = 1`!
        have hex_45 : ∃ r ∈ s, r = 4 ∨ r = 5 := by
          by_contra hno45; push Not at hno45
          apply hnot_k4_s
          intro u hu
          have hlt6 := u.2
          have hn4 := (hno45 u hu).1
          have hn5 := (hno45 u hu).2
          fin_cases u <;> simp_all
        rcases hex_45 with ⟨r, hrs, hr45⟩
        have hr_not_base : f6 r ∉ ({a, b, c} : Finset V) := by
          rcases hr45 with rfl | rfl
          · simp [f6, hz1_not.1, hz1_not.2.1, hz1_not.2.2.1]
          · simp [f6, hz2_not.1, hz2_not.2.1, hz2_not.2.2.1]
        have hdr_ne : (⟨d, hd_not⟩ : {v : V // v ∉ ({a, b, c} : Finset V)}) ≠
            ⟨f6 r, hr_not_base⟩ := by
          intro hEq
          have hv : d = f6 r := congrArg Subtype.val hEq
          rcases hr45 with rfl | rfl
          · exact hz1_not.2.2.2 hv.symm
          · exact hz2_not.2.2.2 hv.symm
        apply hiso_d ⟨f6 r, hr_not_base⟩
        refine traceSimpleGraph_adj_iff_exists.mpr
          ⟨hdr_ne, e, heH, (mem_filter.mp h3s).2, (mem_filter.mp hrs).2, ?_⟩
        -- `e ∩ {a, b, c}` has `f6 idx₀` (`≥ 1`), and `d, f6 r ∈ e \ {a, b, c}` (`≥ 2`), so `= 1`:
        have hc_all := card_sdiff_add_card_inter e {a, b, c}
        have hsub2 : ({d, f6 r} : Finset V) ⊆ e \ {a, b, c} := by
          intro u hu; rcases mem_insert.mp hu with rfl | hu'
          · exact mem_sdiff.mpr ⟨(mem_filter.mp h3s).2, hd_not⟩
          · rw [mem_singleton.mp hu']; exact mem_sdiff.mpr ⟨(mem_filter.mp hrs).2, hr_not_base⟩
        have hge2 : 2 ≤ #(e \ {a, b, c}) := by
          have hd_ne_r : d ≠ f6 r := fun h ↦ hdr_ne (Subtype.ext h)
          exact (card_pair hd_ne_r) ▸ card_le_card hsub2
        have hge1 : 1 ≤ #(e ∩ {a, b, c}) := by
          rcases mem_inter.mp hidx₀ with ⟨hidx_s, hidx_012⟩
          refine card_pos.mpr ⟨f6 idx₀, mem_inter.mpr ⟨(mem_filter.mp hidx_s).2, ?_⟩⟩
          simp only [mem_insert, mem_singleton] at hidx_012
          rcases hidx_012 with rfl | rfl | rfl <;> simp [f6]
        rw [H.edge_card e heH] at hc_all
        omega
      rcases fin6_allowed_exhaustive s hs3 hnot_k4_s hno_3_base with ⟨i, hi⟩
      exact ⟨i, by dsimp only [vec]; rw [hi, hs_img]⟩
    have hsum := sum_bool_vec10_ge hvinj sdiff_subset hrange
    change #S_extra ≤ _ at hsum
    have hchk := fin6_k4_five_extra_bool
      (decide (vec 0 ∈ H.edges)) (decide (vec 1 ∈ H.edges)) (decide (vec 2 ∈ H.edges))
      (decide (vec 3 ∈ H.edges)) (decide (vec 4 ∈ H.edges)) (decide (vec 5 ∈ H.edges))
      (decide (vec 6 ∈ H.edges)) (decide (vec 7 ∈ H.edges)) (decide (vec 8 ∈ H.edges))
      (decide (vec 9 ∈ H.edges))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt5 | hbk4
    · omega
    · refine hfree (containsBoundedBergeK4_of_checkCoresBK4 (by decide : 6 ≤ 9) hf6 ?_ ?_ hbk4)
      · intro t ht
        rcases List.mem_append.mp ht with hfix | hsel
        · simp only [fixedK4Fin6, List.mem_cons, List.not_mem_nil, or_false] at hfix
          rcases hfix with rfl | rfl | rfl | rfl <;> decide
        · have hmt := mem_selectByBools_sub hsel
          simp only [extraFin6List, List.mem_cons, List.not_mem_nil, or_false] at hmt
          rcases hmt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · intro t ht
        rcases List.mem_append.mp ht with hfix | hsel
        · simp only [fixedK4Fin6, List.mem_cons, List.not_mem_nil, or_false] at hfix
          rcases hfix with rfl | rfl | rfl | rfl
          · simpa [tripleFinset, f6, image_insert, image_singleton] using habc
          · simpa [tripleFinset, f6, image_insert, image_singleton] using habd
          · simpa [tripleFinset, f6, image_insert, image_singleton] using hacd
          · simpa [tripleFinset, f6, image_insert, image_singleton] using hbcd
        · exact mem_selectByBools_ten_true extraFin6Vec
            (fun s ↦ (tripleFinset s).image f6 ∈ H.edges) hsel
  · -- When `¬ completeTripleFour.Embeds H`, `#(traceEdges H A) ≤ 6`:
    have hexA : ∃ A ∈ H.edges, #(traceEdges H A) ≤ traceBound (Fintype.card V - 3) := by
      by_cases hk4m : k4MinusEdge.Embeds H
      · exact exists_base_traceEdges_le_of_k4MinusEdge_without_k4 (by omega) hk4m hk4 hfree
      · have hf6_eq : balancedPartiteCount (Fintype.card V) = 8 := by
          rw [hcard]; decide
        have hn6 : 6 ≤ Fintype.card V := by omega
        have he9 : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges := by omega
        rcases exists_k4MinusEdge_or_tightPath hn6 he9 with hk4m' | hp5
        · exact absurd hk4m' hk4m
        · exact exists_base_traceEdges_le_of_k4MinusEdge_free hn6 hk4m hfree hp5
    rcases hexA with ⟨A, hA, htr⟩
    have htb6 : traceBound (Fintype.card V - 3) = 6 := by rw [hcard]; decide
    have hind_le1 : #(H.induce (univ \ A)).edges ≤ 1 := by
      have hcard_c : #(univ \ A) = 3 := by
        rw [card_sdiff_of_subset (subset_univ A), card_univ, hcard, H.edge_card A hA]
      have hsub3 : (H.induce (univ \ A)).edges ⊆ (univ \ A).powersetCard 3 := fun e he ↦
        mem_powersetCard.mpr ⟨(mem_induce_edges_iff.mp he).2,
          H.edge_card e (mem_induce_edges_iff.mp he).1⟩
      calc #(H.induce (univ \ A)).edges
          ≤ #((univ \ A).powersetCard 3) := card_le_card hsub3
        _ = 1 := by rw [card_powersetCard, hcard_c]; decide
    have hpart := card_edges_eq_one_add_traceEdges_of_mem hA
    omega

/-- **Theorem 10 (`main.tex:412–413`)**:
$\mathrm{ex}_3(5, \mathcal{B}(K_4)) = 5$ and $\mathrm{ex}_3(6, \mathcal{B}(K_4)) = 8$ (along with
the stronger $\mathcal{B} \setminus \{B^*\}$-free equalities and the strict gap at $n = 5$). -/
theorem theorem_ten_bergeExtremalNumber_five_and_six :
    bergeExtremalNumber 3 5 completeGraphFour = 5 ∧
      bergeExtremalNumber 3 6 completeGraphFour = 8 ∧
      turanNumber 3 bergeK4WithoutExpansion 5 = 5 ∧
      turanNumber 3 bergeK4WithoutExpansion 6 = 8 ∧
      bergeExtremalNumber 3 5 completeGraphFour ≠ balancedPartiteCount 5 := by
  have ht5_le : turanNumber 3 bergeK4WithoutExpansion 5 ≤ 5 := by
    have hemp : (empty 3 (Fin 5)).IsFree bergeK4WithoutExpansion :=
      isFree_bergeK4WithoutExpansion_iff.mpr
        (not_containsBoundedBergeK4_of_card_edges_lt_six (by simp))
    rcases exists_isFree_card_edges_eq_turanNumber hemp with ⟨H, hH, hEq⟩
    rw [← hEq]
    exact card_edges_le_five_of_card_eq_five (Fintype.card_fin 5)
      (isFree_bergeK4WithoutExpansion_iff.mp hH)
  have hb5_ge : 5 ≤ bergeExtremalNumber 3 5 completeGraphFour := by
    rcases fiveTripleWitness_props with ⟨hc5, hbf5, _⟩
    rw [← hc5]
    exact card_edges_le_bergeExtremalNumber hbf5
  have h5_mono := bergeExtremalNumber_le_turanNumber_bergeK4WithoutExpansion 5
  have hb5 : bergeExtremalNumber 3 5 completeGraphFour = 5 := by omega
  have ht5 : turanNumber 3 bergeK4WithoutExpansion 5 = 5 := by omega
  have ht6_le : turanNumber 3 bergeK4WithoutExpansion 6 ≤ 8 := by
    have hemp : (empty 3 (Fin 6)).IsFree bergeK4WithoutExpansion :=
      isFree_bergeK4WithoutExpansion_iff.mpr
        (not_containsBoundedBergeK4_of_card_edges_lt_six (by simp))
    rcases exists_isFree_card_edges_eq_turanNumber hemp with ⟨H, hH, hEq⟩
    rw [← hEq]
    exact card_edges_le_eight_of_card_eq_six (Fintype.card_fin 6)
      (isFree_bergeK4WithoutExpansion_iff.mp hH)
  have hb6_ge : 8 ≤ bergeExtremalNumber 3 6 completeGraphFour := by
    have := balancedPartiteCount_le_bergeExtremalNumber 6
    have hf6 : balancedPartiteCount 6 = 8 := by decide
    omega
  have h6_mono := bergeExtremalNumber_le_turanNumber_bergeK4WithoutExpansion 6
  refine ⟨hb5, by omega, ht5, by omega, ?_⟩
  rw [hb5]; decide

end FiveAndSix

end Papers.arxiv_1807_11211
