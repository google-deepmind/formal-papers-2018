module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Contreras-Balbuena, Hortensia
   Galeana-Sánchez, Ilan A. Goldfeder, "Alternating Hamiltonian cycles in $2$-edge-colored
   multigraphs", arXiv:1810.04372, https://arxiv.org/abs/1810.04372, DOI:
   https://doi.org/10.23638/DMTCS-21-1-12. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_04372.ClosedFamily

import Mathlib.Tactic.FinCases

/-!
# Overlapping Alternating Cycles Witness on `K₇`

This module exhibits two alternating `4`-cycles sharing a single vertex (`overlappingCycleLeft` and
`overlappingCycleRight`) in a `2`-`M`-closed simple graph on `7` vertices (`overlappingK7Graph`,
`overlappingK7Coloring`) under standard Lean axioms that satisfy both the monochromatic `4`-cycle
edge hypothesis of Proposition 5 and the appropriate-labeling edge hypothesis of Lemma 6 and
Corollary 7 without `Disjoint`, yet admit neither a merged alternating cycle on
`V(C₁) ∪ V(C₂)` nor complete cross-adjacency (`exists_overlapping_cycles_counterexample`).

## Main declarations

- `overlappingK7Graph`, `overlappingK7PairColor`, `overlappingK7Coloring`,
  `overlappingCycleLeft`, `overlappingCycleRight`, `instSimpleOverlappingK7Graph`,
  `simple_overlappingK7Graph`, `isTwoMClosed_overlappingK7Graph`,
  `isAlternatingCycle_overlappingCycleLeft`, `isAlternatingCycle_overlappingCycleRight`,
  `not_disjoint_overlappingCycles`, `overlappingCycles_monochromatic_four_cycle`,
  `overlappingCycles_appropriately_labelled_edges`,
  `not_exists_alternatingCycle_union_overlappingCycles`,
  `not_forall_adj_overlappingCycles`, `exists_overlapping_cycles_counterexample`.

## Source correspondence

- `arXiv:1810.04372`, Section 2 (Proposition 5, Lemma 6, and Corollary 7, lines 112–128 and
  243–249): `overlappingK7Graph`, `overlappingK7Coloring`, `overlappingCycleLeft`,
  `overlappingCycleRight`, `exists_overlapping_cycles_counterexample`.

## Formalization notes

**Implicit vertex-disjointness in Proposition 5, Lemma 6, and Corollary 7** (`arXiv:1810.04372`,
lines 112–115, 125–128, 243–249): Proposition 5, Lemma 6, and Corollary 7 quantify over two
alternating cycles $C_1, C_2$ (used in Section 2 exclusively on distinct cycles of an alternating
cycle factor) without explicitly stating $V(C_1) \cap V(C_2) = \emptyset$. `overlappingK7Graph`
exhibits two alternating $4$-cycles sharing one vertex on $K_7$ where all local edge hypotheses
hold while both merged-cycle existence (`|V(C_1) \cup V(C_2)| = 7` is odd) and complete
cross-adjacency (`[0, 0] \notin E(K_7)`) fail.
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

/-- The complete simple graph `K₇` on `Fin 7` viewed as a `Graph`. -/
def overlappingK7Graph : Graph (Fin 7) (Sym2 (Fin 7)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 7))

theorem overlappingK7Graph_def :
    overlappingK7Graph = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 7)) := by rfl

/-- `overlappingK7Graph` is a simple graph. -/
instance instSimpleOverlappingK7Graph : overlappingK7Graph.Simple :=
  simple_ofSimpleGraph (⊤ : SimpleGraph (Fin 7))

/-- Explicit theorem form of simplicity of `overlappingK7Graph`. -/
theorem simple_overlappingK7Graph : overlappingK7Graph.Simple :=
  inferInstance

/-- Symmetric vertex-pair color function underlying `overlappingK7Coloring`. -/
def overlappingK7PairColor (u v : Fin 7) : EdgeColor :=
  let a := min u v
  let b := max u v
  if (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨
     (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 5) then
    .blue
  else
    .red

theorem overlappingK7PairColor_def (u v : Fin 7) :
    overlappingK7PairColor u v =
      let a := min u v
      let b := max u v
      if (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨
         (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 5) then
        .blue
      else
        .red := by rfl

theorem overlappingK7PairColor_symm (u v : Fin 7) :
    overlappingK7PairColor u v = overlappingK7PairColor v u := by
  simp only [overlappingK7PairColor, min_comm u v, max_comm u v]

/-- Two-edge-coloring of `K₇` under which `C₁ = (0, 1, 2, 3, 0)` and `C₂ = (0, 4, 5, 6, 0)` are
alternating `4`-cycles sharing vertex `0`, while `(1, 4, 5, 2, 1)` is a monochromatic blue
`4`-cycle and `(3, 6)` is blue. -/
def overlappingK7Coloring : overlappingK7Graph.TwoEdgeColoring :=
  fun e ↦ Sym2.lift ⟨overlappingK7PairColor, overlappingK7PairColor_symm⟩ e.1

@[simp, grind =]
theorem overlappingK7Coloring_sym2 {u v : Fin 7} (h : s(u, v) ∈ E(overlappingK7Graph)) :
    overlappingK7Coloring ⟨s(u, v), h⟩ = overlappingK7PairColor u v := by
  simp [overlappingK7Coloring]

theorem isLink_overlappingK7Graph {u v : Fin 7} (hne : u ≠ v) :
    overlappingK7Graph.IsLink s(u, v) u v := by
  rw [overlappingK7Graph_def, Graph.ofSimpleGraph_isLink]
  exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hne⟩

/-- Every complete graph is `2`-`M`-closed under any `2`-edge-coloring; in particular,
`overlappingK7Graph` is `2`-`M`-closed under `overlappingK7Coloring`. -/
theorem isTwoMClosed_overlappingK7Graph :
    IsTwoMClosed overlappingK7Graph overlappingK7Coloring := by
  rw [isTwoMClosed_iff]
  intro x₁ x₃ p hp _ hlen
  cases p with
  | nil => simp at hlen
  | cons e₁ _ p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | cons e₂ _ p₂ =>
      cases p₂ with
      | cons _ _ _ => simp at hlen
      | nil =>
        have hnd := (Walk.isPath_def _).mp hp
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd
        exact ⟨s(x₁, x₃), isLink_overlappingK7Graph hnd.1.2⟩

/-- Left alternating `4`-cycle `(0, 1, 2, 3, 0)` in `overlappingK7Graph`. -/
def overlappingCycleLeft : overlappingK7Graph.Walk 0 0 :=
  Walk.cons s(0, 1) (isLink_overlappingK7Graph (by decide))
    (Walk.cons s(1, 2) (isLink_overlappingK7Graph (by decide))
      (Walk.cons s(2, 3) (isLink_overlappingK7Graph (by decide))
        (Walk.cons s(3, 0) (isLink_overlappingK7Graph (by decide)) .nil)))

theorem overlappingCycleLeft_def :
    overlappingCycleLeft =
      Walk.cons s(0, 1) (isLink_overlappingK7Graph (by decide))
        (Walk.cons s(1, 2) (isLink_overlappingK7Graph (by decide))
          (Walk.cons s(2, 3) (isLink_overlappingK7Graph (by decide))
            (Walk.cons s(3, 0) (isLink_overlappingK7Graph (by decide)) .nil))) := by rfl

/-- Right alternating `4`-cycle `(0, 4, 5, 6, 0)` in `overlappingK7Graph`. -/
def overlappingCycleRight : overlappingK7Graph.Walk 0 0 :=
  Walk.cons s(0, 4) (isLink_overlappingK7Graph (by decide))
    (Walk.cons s(4, 5) (isLink_overlappingK7Graph (by decide))
      (Walk.cons s(5, 6) (isLink_overlappingK7Graph (by decide))
        (Walk.cons s(6, 0) (isLink_overlappingK7Graph (by decide)) .nil)))

theorem overlappingCycleRight_def :
    overlappingCycleRight =
      Walk.cons s(0, 4) (isLink_overlappingK7Graph (by decide))
        (Walk.cons s(4, 5) (isLink_overlappingK7Graph (by decide))
          (Walk.cons s(5, 6) (isLink_overlappingK7Graph (by decide))
            (Walk.cons s(6, 0) (isLink_overlappingK7Graph (by decide)) .nil))) := by rfl

/-- `overlappingCycleLeft` is an alternating `4`-cycle in
`(overlappingK7Graph, overlappingK7Coloring)`. -/
theorem isAlternatingCycle_overlappingCycleLeft :
    overlappingCycleLeft.IsAlternatingCycle overlappingK7Coloring := by
  rw [Walk.isAlternatingCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨by simp [overlappingCycleLeft], ?_, ?_⟩
    · simp only [overlappingCycleLeft, Walk.edges_cons, Walk.edges_nil]
      decide
    · simp only [overlappingCycleLeft, Walk.support_cons, Walk.support_nil, List.tail_cons]
      decide
  · rw [Walk.isAlternating_def]
    have hc : overlappingCycleLeft.colors overlappingK7Coloring =
        [.red, .blue, .red, .blue] := by
      simp [overlappingCycleLeft, overlappingK7PairColor]
    rw [hc]
    decide
  · intro hp
    have hf : overlappingCycleLeft.firstColor overlappingK7Coloring hp = .red := by
      simp [overlappingCycleLeft, overlappingK7PairColor]
    have hl : overlappingCycleLeft.lastColor overlappingK7Coloring hp = .blue := by
      simp [overlappingCycleLeft, overlappingK7PairColor]
    rw [hf, hl]
    decide

/-- `overlappingCycleRight` is an alternating `4`-cycle in
`(overlappingK7Graph, overlappingK7Coloring)`. -/
theorem isAlternatingCycle_overlappingCycleRight :
    overlappingCycleRight.IsAlternatingCycle overlappingK7Coloring := by
  rw [Walk.isAlternatingCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨by simp [overlappingCycleRight], ?_, ?_⟩
    · simp only [overlappingCycleRight, Walk.edges_cons, Walk.edges_nil]
      decide
    · simp only [overlappingCycleRight, Walk.support_cons, Walk.support_nil, List.tail_cons]
      decide
  · rw [Walk.isAlternating_def]
    have hc : overlappingCycleRight.colors overlappingK7Coloring =
        [.red, .blue, .red, .blue] := by
      simp [overlappingCycleRight, overlappingK7PairColor]
    rw [hc]
    decide
  · intro hp
    have hf : overlappingCycleRight.firstColor overlappingK7Coloring hp = .red := by
      simp [overlappingCycleRight, overlappingK7PairColor]
    have hl : overlappingCycleRight.lastColor overlappingK7Coloring hp = .blue := by
      simp [overlappingCycleRight, overlappingK7PairColor]
    rw [hf, hl]
    decide

theorem union_vertexSet_overlappingCycles :
    overlappingCycleLeft.vertexSet ∪ overlappingCycleRight.vertexSet = Set.univ := by
  ext x
  fin_cases x <;> simp [overlappingCycleLeft, overlappingCycleRight]

/-- `overlappingCycleLeft` and `overlappingCycleRight` share vertex `0` and are therefore not
vertex-disjoint. -/
theorem not_disjoint_overlappingCycles :
    ¬ Disjoint overlappingCycleLeft.vertexSet overlappingCycleRight.vertexSet := by
  rw [Set.disjoint_left]
  push Not
  exact ⟨0, by simp [overlappingCycleLeft], by simp [overlappingCycleRight]⟩

/-- The edges at index `1` of `overlappingCycleLeft` (`[1, 2]`) and index `1` of
`overlappingCycleRight` (`[4, 5]`) form a monochromatic blue `4`-cycle `(1, 4, 5, 2, 1)` in
`(overlappingK7Graph, overlappingK7Coloring)` (satisfying the good-pair edge condition without
vertex-disjointness). -/
theorem overlappingCycles_monochromatic_four_cycle :
    let hL := isAlternatingCycle_overlappingCycleLeft.isCycle.not_nil
    let hR := isAlternatingCycle_overlappingCycleRight.isCycle.not_nil
    overlappingK7Coloring ⟨overlappingCycleLeft.cycEdge hL 1,
        (overlappingCycleLeft.isLink_cycEdge hL 1).edge_mem⟩ = .blue ∧
      overlappingK7Coloring ⟨overlappingCycleRight.cycEdge hR 1,
        (overlappingCycleRight.isLink_cycEdge hR 1).edge_mem⟩ = .blue ∧
      (∃ (e₁ : Sym2 (Fin 7))
        (h₁ : overlappingK7Graph.IsLink e₁
          (overlappingCycleLeft.cycVert 1) (overlappingCycleRight.cycVert 1)),
        overlappingK7Coloring ⟨e₁, h₁.edge_mem⟩ = .blue) ∧
      (∃ (e₂ : Sym2 (Fin 7))
        (h₂ : overlappingK7Graph.IsLink e₂
          (overlappingCycleRight.cycVert (1 + 1)) (overlappingCycleLeft.cycVert (1 + 1))),
        overlappingK7Coloring ⟨e₂, h₂.edge_mem⟩ = .blue) := by
  intro hL hR
  have heL : overlappingCycleLeft.cycEdge hL 1 = s(1, 2) := by
    simpa [overlappingCycleLeft] using overlappingCycleLeft.cycEdge_natCast hL (k := 1)
      (by simp [overlappingCycleLeft])
  have heR : overlappingCycleRight.cycEdge hR 1 = s(4, 5) := by
    simpa [overlappingCycleRight] using overlappingCycleRight.cycEdge_natCast hR (k := 1)
      (by simp [overlappingCycleRight])
  have hvL1 : overlappingCycleLeft.cycVert 1 = 1 := by
    simpa [overlappingCycleLeft] using overlappingCycleLeft.cycVert_natCast (k := 1)
      (by simp [overlappingCycleLeft])
  have hvR1 : overlappingCycleRight.cycVert 1 = 4 := by
    simpa [overlappingCycleRight] using overlappingCycleRight.cycVert_natCast (k := 1)
      (by simp [overlappingCycleRight])
  have hvL2 : overlappingCycleLeft.cycVert (1 + 1) = 2 := by
    simpa [overlappingCycleLeft] using overlappingCycleLeft.cycVert_natCast (k := 2)
      (by simp [overlappingCycleLeft])
  have hvR2 : overlappingCycleRight.cycVert (1 + 1) = 5 := by
    simpa [overlappingCycleRight] using overlappingCycleRight.cycVert_natCast (k := 2)
      (by simp [overlappingCycleRight])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : (⟨overlappingCycleLeft.cycEdge hL 1,
        (overlappingCycleLeft.isLink_cycEdge hL 1).edge_mem⟩ : E(overlappingK7Graph)) =
        ⟨s(1, 2), (isLink_overlappingK7Graph (by decide)).edge_mem⟩ := Subtype.ext heL
    rw [hsub, overlappingK7Coloring_sym2, overlappingK7PairColor_def]
    decide
  · have hsub : (⟨overlappingCycleRight.cycEdge hR 1,
        (overlappingCycleRight.isLink_cycEdge hR 1).edge_mem⟩ : E(overlappingK7Graph)) =
        ⟨s(4, 5), (isLink_overlappingK7Graph (by decide)).edge_mem⟩ := Subtype.ext heR
    rw [hsub, overlappingK7Coloring_sym2, overlappingK7PairColor_def]
    decide
  · rw [hvL1, hvR1]
    exact ⟨s(1, 4), isLink_overlappingK7Graph (by decide), by simp [overlappingK7PairColor]⟩
  · rw [hvR2, hvL2]
    exact ⟨s(5, 2), isLink_overlappingK7Graph (by decide), by simp [overlappingK7PairColor]⟩

/-- At index `3` on both `overlappingCycleLeft` and `overlappingCycleRight`, the cycles satisfy
the appropriate-labeling color condition `c[3, 0] = c[6, 0] = c[3, 6] = blue`, yet the shifted
vertices `cycVert (3 + 1) = 0` coincide and are therefore non-adjacent in `overlappingK7Graph`. -/
theorem overlappingCycles_appropriately_labelled_edges :
    let hL := isAlternatingCycle_overlappingCycleLeft.isCycle.not_nil
    let hR := isAlternatingCycle_overlappingCycleRight.isCycle.not_nil
    overlappingK7Coloring ⟨overlappingCycleLeft.cycEdge hL 3,
        (overlappingCycleLeft.isLink_cycEdge hL 3).edge_mem⟩ = .blue ∧
      overlappingK7Coloring ⟨overlappingCycleRight.cycEdge hR 3,
        (overlappingCycleRight.isLink_cycEdge hR 3).edge_mem⟩ = .blue ∧
      (∃ (e : Sym2 (Fin 7))
        (he : overlappingK7Graph.IsLink e
          (overlappingCycleLeft.cycVert 3) (overlappingCycleRight.cycVert 3)),
        overlappingK7Coloring ⟨e, he.edge_mem⟩ = .blue) ∧
      ¬ overlappingK7Graph.Adj
        (overlappingCycleLeft.cycVert (3 + 1)) (overlappingCycleRight.cycVert (3 + 1)) := by
  intro hL hR
  have heL : overlappingCycleLeft.cycEdge hL 3 = s(3, 0) := by
    simpa [overlappingCycleLeft] using overlappingCycleLeft.cycEdge_natCast hL (k := 3)
      (by simp [overlappingCycleLeft])
  have heR : overlappingCycleRight.cycEdge hR 3 = s(6, 0) := by
    simpa [overlappingCycleRight] using overlappingCycleRight.cycEdge_natCast hR (k := 3)
      (by simp [overlappingCycleRight])
  have hvL3 : overlappingCycleLeft.cycVert 3 = 3 := by
    simpa [overlappingCycleLeft] using overlappingCycleLeft.cycVert_natCast (k := 3)
      (by simp [overlappingCycleLeft])
  have hvR3 : overlappingCycleRight.cycVert 3 = 6 := by
    simpa [overlappingCycleRight] using overlappingCycleRight.cycVert_natCast (k := 3)
      (by simp [overlappingCycleRight])
  have hvL4 : overlappingCycleLeft.cycVert (3 + 1) = 0 := by
    have hlen : (overlappingCycleLeft.length : ℤ) = 4 := by simp [overlappingCycleLeft]
    have hp := overlappingCycleLeft.cycVert_periodic 0
    rw [hlen, zero_add] at hp
    simpa using hp
  have hvR4 : overlappingCycleRight.cycVert (3 + 1) = 0 := by
    have hlen : (overlappingCycleRight.length : ℤ) = 4 := by simp [overlappingCycleRight]
    have hp := overlappingCycleRight.cycVert_periodic 0
    rw [hlen, zero_add] at hp
    simpa using hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : (⟨overlappingCycleLeft.cycEdge hL 3,
        (overlappingCycleLeft.isLink_cycEdge hL 3).edge_mem⟩ : E(overlappingK7Graph)) =
        ⟨s(3, 0), (isLink_overlappingK7Graph (by decide)).edge_mem⟩ := Subtype.ext heL
    rw [hsub, overlappingK7Coloring_sym2, overlappingK7PairColor_def]
    decide
  · have hsub : (⟨overlappingCycleRight.cycEdge hR 3,
        (overlappingCycleRight.isLink_cycEdge hR 3).edge_mem⟩ : E(overlappingK7Graph)) =
        ⟨s(6, 0), (isLink_overlappingK7Graph (by decide)).edge_mem⟩ := Subtype.ext heR
    rw [hsub, overlappingK7Coloring_sym2, overlappingK7PairColor_def]
    decide
  · rw [hvL3, hvR3]
    exact ⟨s(3, 6), isLink_overlappingK7Graph (by decide), by simp [overlappingK7PairColor]⟩
  · rw [hvL4, hvR4]
    exact overlappingK7Graph.not_adj_self 0

/-- No alternating cycle in `(overlappingK7Graph, overlappingK7Coloring)` has vertex set equal to
`overlappingCycleLeft.vertexSet ∪ overlappingCycleRight.vertexSet`, since that union has odd
cardinality `7`. -/
theorem not_exists_alternatingCycle_union_overlappingCycles :
    ¬ ∃ (z : Fin 7) (M : overlappingK7Graph.Walk z z),
      M.IsAlternatingCycle overlappingK7Coloring ∧
      M.vertexSet = overlappingCycleLeft.vertexSet ∪ overlappingCycleRight.vertexSet := by
  rintro ⟨z, M, hM, hMV⟩
  have hev : Even M.vertexSet.ncard := hM.even_ncard_vertexSet
  rw [hMV, union_vertexSet_overlappingCycles, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hev
  revert hev
  decide

/-- Not every vertex of `overlappingCycleLeft` is adjacent to every vertex of
`overlappingCycleRight`, because their shared vertex `0` has no self-loop. -/
theorem not_forall_adj_overlappingCycles :
    ¬ ∀ u ∈ overlappingCycleLeft.vertexSet, ∀ v ∈ overlappingCycleRight.vertexSet,
      overlappingK7Graph.Adj u v := by
  intro hall
  exact overlappingK7Graph.not_adj_self 0
    (hall 0 (by simp [overlappingCycleLeft]) 0 (by simp [overlappingCycleRight]))

/-- Summary witness on `K₇` showing that without `Disjoint C₁.vertexSet C₂.vertexSet`, two
alternating cycles in a `2`-`M`-closed simple graph can satisfy both the monochromatic `4`-cycle
condition and the appropriate-labeling edge condition while admitting neither a merged alternating
cycle on `C₁.vertexSet ∪ C₂.vertexSet` nor complete cross-adjacency. -/
theorem exists_overlapping_cycles_counterexample :
    ∃ (G : Graph (Fin 7) (Sym2 (Fin 7))) (c : G.TwoEdgeColoring)
      (C₁ C₂ : G.Walk 0 0) (h₁ : C₁.IsAlternatingCycle c) (h₂ : C₂.IsAlternatingCycle c),
      G.Simple ∧ IsTwoMClosed G c ∧ ¬ Disjoint C₁.vertexSet C₂.vertexSet ∧
      (c ⟨C₁.cycEdge h₁.isCycle.not_nil 1, (C₁.isLink_cycEdge h₁.isCycle.not_nil 1).edge_mem⟩ =
          .blue ∧
       c ⟨C₂.cycEdge h₂.isCycle.not_nil 1, (C₂.isLink_cycEdge h₂.isCycle.not_nil 1).edge_mem⟩ =
          .blue ∧
       (∃ (e₁ : Sym2 (Fin 7)) (he₁ : G.IsLink e₁ (C₁.cycVert 1) (C₂.cycVert 1)),
          c ⟨e₁, he₁.edge_mem⟩ = .blue) ∧
       (∃ (e₂ : Sym2 (Fin 7)) (he₂ : G.IsLink e₂ (C₂.cycVert (1 + 1)) (C₁.cycVert (1 + 1))),
          c ⟨e₂, he₂.edge_mem⟩ = .blue)) ∧
      (¬ ∃ (z : Fin 7) (M : G.Walk z z),
          M.IsAlternatingCycle c ∧ M.vertexSet = C₁.vertexSet ∪ C₂.vertexSet) ∧
      (¬ ∀ u ∈ C₁.vertexSet, ∀ v ∈ C₂.vertexSet, G.Adj u v) :=
  ⟨overlappingK7Graph, overlappingK7Coloring, overlappingCycleLeft, overlappingCycleRight,
   isAlternatingCycle_overlappingCycleLeft, isAlternatingCycle_overlappingCycleRight,
   simple_overlappingK7Graph, isTwoMClosed_overlappingK7Graph, not_disjoint_overlappingCycles,
   overlappingCycles_monochromatic_four_cycle,
   not_exists_alternatingCycle_union_overlappingCycles,
   not_forall_adj_overlappingCycles⟩

end Papers.arxiv_1810_04372
