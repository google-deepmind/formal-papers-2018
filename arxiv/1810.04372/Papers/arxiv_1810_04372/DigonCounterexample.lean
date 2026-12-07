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

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases

/-!
# Loopless `2`-`M`-Closed Multigraph Counterexample With Parallel Edges

This module constructs a finite loopless connected `2`-edge-colored multigraph on `6` vertices and
`14` edges (`digonMClosedGraph`, `digonMClosedColoring`) under standard Lean axioms consisting of
three two-colored digons `C₁ = {0, 1}`, `C₂ = {2, 3}`, `C₃ = {4, 5}` in which `C₁` red-dominates
`C₂` and blue-dominates `C₃`. It satisfies `Graph.Loopless`, `IsTwoMClosed`, `IsColorConnected`,
and `Graph.HasAlternatingCycleFactor`, yet admits no alternating Hamiltonian cycle
(`not_hasAlternatingHamiltonianCycle_digonMClosedGraph`,
`exists_loopless_twoMClosed_counterexample`), demonstrating that the main characterization in
`arXiv:1810.04372` requires excluding parallel edges (`Graph.Simple`).

## Main declarations

- `digonEdgeEnds`, `digonEdgeColor`, `digonMClosedGraph`, `digonMClosedColoring`,
  `instLooplessDigonMClosedGraph`, `loopless_digonMClosedGraph`,
  `isTwoMClosed_digonMClosedGraph`, `hasAlternatingCycleFactor_digonMClosedGraph`,
  `isColorConnected_digonMClosedGraph`, `connected_digonMClosedGraph`,
  `not_hasAlternatingHamiltonianCycle_digonMClosedGraph`,
  `exists_loopless_twoMClosed_counterexample`.

## Source correspondence

- `arXiv:1810.04372`, Section 2 (Theorem 3, lines 96–99, vs. Theorem 9, lines 291–293):
  `digonMClosedGraph`, `digonMClosedColoring`, `exists_loopless_twoMClosed_counterexample`.

## Formalization notes

**Simple-graph hypothesis in Theorem 3 vs. Theorem 9** (`arXiv:1810.04372`, lines 65 and 96–99 vs.
lines 291–293 and 368): The abstract and Theorem 3 in Section 2 formulate the characterization for
a `$2$-$\mathcal{M}$-closed multigraph` (defined in Section 1 as a loopless multigraph), whereas
Theorem 9 (lines 291–293) and Corollary 7 say `$2$-$\mathcal{M}$-closed graph`, and line 368 of the
proof uses non-emptiness of edges inside $I_{C_i}$, which requires $|I_{C_i}| \ge 2$ (automatic for
simple graphs, where every alternating cycle has length at least $4$, but not for $2$-cycles formed
by parallel edges). `digonMClosedGraph` shows that a finite loopless `$2$-$\mathcal{M}$-closed`
multigraph with parallel edges can be color-connected and have an alternating cycle factor without
having an alternating Hamiltonian cycle.
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

/-- Ordered endpoint pairs `(u, v)` (`u < v`) for the `14` edges of `digonMClosedGraph`. -/
def digonEdgeEnds : Fin 14 → Fin 6 × Fin 6
  | 0 | 1 => (0, 1)
  | 2 | 3 => (2, 3)
  | 4 | 5 => (4, 5)
  | 6 => (0, 2)
  | 7 => (0, 3)
  | 8 => (1, 2)
  | 9 => (1, 3)
  | 10 => (0, 4)
  | 11 => (0, 5)
  | 12 => (1, 4)
  | 13 => (1, 5)

/-- Edge colors of the `14` edges of `digonMClosedGraph`. -/
def digonEdgeColor : Fin 14 → EdgeColor
  | 0 | 2 | 4 | 8 | 9 | 10 | 11 => .blue
  | 1 | 3 | 5 | 6 | 7 | 12 | 13 => .red

/-- Finite loopless multigraph on `Fin 6` with `14` edges consisting of three parallel-edge
digons `{0, 1}`, `{2, 3}`, `{4, 5}` together with complete cross-edges between `{0, 1}` and
`{2, 3}` and between `{0, 1}` and `{4, 5}`. -/
def digonMClosedGraph : Graph (Fin 6) (Fin 14) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = (digonEdgeEnds e).1 ∧ v = (digonEdgeEnds e).2) ∨
    (u = (digonEdgeEnds e).2 ∧ v = (digonEdgeEnds e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(digonEdgeEnds e).1, (digonEdgeEnds e).2, Or.inl ⟨rfl, rfl⟩⟩,
     fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem digonMClosedGraph_vertexSet : V(digonMClosedGraph) = Set.univ := by rfl

@[simp, grind =]
theorem digonMClosedGraph_edgeSet : E(digonMClosedGraph) = Set.univ := by rfl

@[simp, grind =]
theorem digonMClosedGraph_isLink (e : Fin 14) (u v : Fin 6) :
    digonMClosedGraph.IsLink e u v ↔
      (u = (digonEdgeEnds e).1 ∧ v = (digonEdgeEnds e).2) ∨
      (u = (digonEdgeEnds e).2 ∧ v = (digonEdgeEnds e).1) := by rfl

/-- Two-edge-coloring of `digonMClosedGraph` in which each digon `{0, 1}`, `{2, 3}`, `{4, 5}` has
one blue edge and one red edge, `{0, 1}` red-dominates `{2, 3}`, and `{0, 1}` blue-dominates
`{4, 5}`. -/
def digonMClosedColoring : digonMClosedGraph.TwoEdgeColoring :=
  fun e ↦ digonEdgeColor e.1

@[simp, grind =]
theorem digonMClosedColoring_apply (e : E(digonMClosedGraph)) :
    digonMClosedColoring e = digonEdgeColor e.1 := by rfl

/-- Decidability of `digonMClosedGraph.IsLink`. -/
instance instDecidableIsLinkDigon (e : Fin 14) (u v : Fin 6) :
    Decidable (digonMClosedGraph.IsLink e u v) := by
  rw [digonMClosedGraph_isLink]
  infer_instance

/-- `digonMClosedGraph` has no loops. -/
instance instLooplessDigonMClosedGraph : digonMClosedGraph.Loopless where
  not_isLoopAt e x := by
    rw [Graph.IsLoopAt, digonMClosedGraph_isLink]
    fin_cases e <;> fin_cases x <;> simp [digonEdgeEnds]

/-- Explicit theorem form of looplessness of `digonMClosedGraph`. -/
theorem loopless_digonMClosedGraph : digonMClosedGraph.Loopless :=
  inferInstance

private def digonWitnessEdge : Fin 6 → Fin 6 → Fin 14
  | 0, 1 | 1, 0 => 0
  | 2, 3 | 3, 2 => 2
  | 4, 5 | 5, 4 => 4
  | 0, 2 | 2, 0 => 6
  | 0, 3 | 3, 0 => 7
  | 1, 2 | 2, 1 => 8
  | 1, 3 | 3, 1 => 9
  | 0, 4 | 4, 0 => 10
  | 0, 5 | 5, 0 => 11
  | 1, 4 | 4, 1 => 12
  | 1, 5 | 5, 1 => 13
  | _, _ => 0

private lemma digon_adj_of_not_two_three_four_five (u v : Fin 6) (hne : u ≠ v)
    (h₁ : ¬ ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 5)))
    (h₂ : ¬ ((u = 4 ∨ u = 5) ∧ (v = 2 ∨ v = 3))) :
    digonMClosedGraph.IsLink (digonWitnessEdge u v) u v := by
  rw [digonMClosedGraph_isLink]
  revert u v hne h₁ h₂
  decide

private lemma digon_edge_two_three (e : Fin 14) :
    (((digonEdgeEnds e).1 = 2 ∨ (digonEdgeEnds e).1 = 3) →
      ((digonEdgeEnds e).2 = 2 ∨ (digonEdgeEnds e).2 = 3)) ∧
    (((digonEdgeEnds e).2 = 2 ∨ (digonEdgeEnds e).2 = 3) →
      (((digonEdgeEnds e).1 = 0 ∧ digonEdgeColor e = .red) ∨
       ((digonEdgeEnds e).1 = 1 ∧ digonEdgeColor e = .blue) ∨
       ((digonEdgeEnds e).1 = 2 ∨ (digonEdgeEnds e).1 = 3))) := by
  fin_cases e <;> simp [digonEdgeEnds, digonEdgeColor]

private lemma digon_edge_four_five (e : Fin 14) :
    (((digonEdgeEnds e).1 = 4 ∨ (digonEdgeEnds e).1 = 5) →
      ((digonEdgeEnds e).2 = 4 ∨ (digonEdgeEnds e).2 = 5)) ∧
    (((digonEdgeEnds e).2 = 4 ∨ (digonEdgeEnds e).2 = 5) →
      (((digonEdgeEnds e).1 = 0 ∧ digonEdgeColor e = .blue) ∨
       ((digonEdgeEnds e).1 = 1 ∧ digonEdgeColor e = .red) ∨
       ((digonEdgeEnds e).1 = 4 ∨ (digonEdgeEnds e).1 = 5))) := by
  fin_cases e <;> simp [digonEdgeEnds, digonEdgeColor]

private lemma digon_neighbors_of_two_or_three {e : Fin 14} {u w : Fin 6}
    (hl : digonMClosedGraph.IsLink e u w) (hu : u = 2 ∨ u = 3) :
    (w = 0 ∧ digonEdgeColor e = .red) ∨
    (w = 1 ∧ digonEdgeColor e = .blue) ∨
    (w = 2 ∨ w = 3) := by
  rw [digonMClosedGraph_isLink] at hl
  have he := digon_edge_two_three e
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (he.1 hu))
  · exact he.2 hu

private lemma digon_neighbors_of_four_or_five {e : Fin 14} {u w : Fin 6}
    (hl : digonMClosedGraph.IsLink e u w) (hu : u = 4 ∨ u = 5) :
    (w = 0 ∧ digonEdgeColor e = .blue) ∨
    (w = 1 ∧ digonEdgeColor e = .red) ∨
    (w = 4 ∨ w = 5) := by
  rw [digonMClosedGraph_isLink] at hl
  have he := digon_edge_four_five e
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (he.1 hu))
  · exact he.2 hu

private lemma digon_no_monochromatic_two_three_to_four_five {e₁ e₂ : Fin 14} {x₁ x₂ x₃ : Fin 6}
    (h₁ : digonMClosedGraph.IsLink e₁ x₁ x₂) (h₂ : digonMClosedGraph.IsLink e₂ x₂ x₃)
    (hx₁ : x₁ = 2 ∨ x₁ = 3) (hx₃ : x₃ = 4 ∨ x₃ = 5) :
    digonEdgeColor e₁ ≠ digonEdgeColor e₂ := by
  have he₁ := digon_neighbors_of_two_or_three h₁ hx₁
  have he₂ := digon_neighbors_of_four_or_five h₂.symm hx₃
  rcases he₁ with ⟨rfl, hc₁⟩ | ⟨rfl, hc₁⟩ | hx₂
  · rcases he₂ with ⟨_, hc₂⟩ | ⟨h01, _⟩ | (h04 | h05)
    · rw [hc₁, hc₂]; decide
    · exact absurd h01 (by decide)
    · exact absurd h04 (by decide)
    · exact absurd h05 (by decide)
  · rcases he₂ with ⟨h10, _⟩ | ⟨_, hc₂⟩ | (h14 | h15)
    · exact absurd h10 (by decide)
    · rw [hc₁, hc₂]; decide
    · exact absurd h14 (by decide)
    · exact absurd h15 (by decide)
  · rcases he₂ with ⟨h0, _⟩ | ⟨h1, _⟩ | (h4 | h5)
    · rcases hx₂ with rfl | rfl <;> exact absurd h0 (by decide)
    · rcases hx₂ with rfl | rfl <;> exact absurd h1 (by decide)
    · rcases hx₂ with rfl | rfl <;> exact absurd h4 (by decide)
    · rcases hx₂ with rfl | rfl <;> exact absurd h5 (by decide)

/-- `digonMClosedGraph` is `2`-`M`-closed under `digonMClosedColoring`. -/
theorem isTwoMClosed_digonMClosedGraph :
    IsTwoMClosed digonMClosedGraph digonMClosedColoring := by
  rw [isTwoMClosed_iff]
  intro x₁ x₃ p hp hmono hlen
  cases p with
  | nil => simp at hlen
  | cons e₁ h₁ p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | cons e₂ h₂ p₂ =>
      cases p₂ with
      | cons _ _ _ => simp at hlen
      | nil =>
        have hnd := (Walk.isPath_def _).mp hp
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd
        have hx₁₃ : x₁ ≠ x₃ := hnd.1.2
        rw [Walk.isMonochromatic_cons] at hmono
        have hcol : digonEdgeColor e₁ = digonEdgeColor e₂ := by
          simpa using hmono.1 (digonEdgeColor e₂) (by simp)
        by_cases hc₁ : (x₁ = 2 ∨ x₁ = 3) ∧ (x₃ = 4 ∨ x₃ = 5)
        · exact (digon_no_monochromatic_two_three_to_four_five h₁ h₂ hc₁.1 hc₁.2 hcol).elim
        · by_cases hc₂ : (x₁ = 4 ∨ x₁ = 5) ∧ (x₃ = 2 ∨ x₃ = 3)
          · exact (digon_no_monochromatic_two_three_to_four_five h₂.symm h₁.symm
              hc₂.2 hc₂.1 hcol.symm).elim
          · exact ⟨digonWitnessEdge x₁ x₃,
              digon_adj_of_not_two_three_four_five x₁ x₃ hx₁₃ hc₁ hc₂⟩

private lemma isAlternatingCycle_digon {u v : Fin 6} {eb er : Fin 14}
    (hb : digonMClosedGraph.IsLink eb u v) (hr : digonMClosedGraph.IsLink er v u)
    (huv : u ≠ v) (hber : eb ≠ er)
    (hcb : digonEdgeColor eb = .blue) (hcr : digonEdgeColor er = .red) :
    (Walk.cons eb hb (Walk.cons er hr .nil)).IsAlternatingCycle digonMClosedColoring ∧
      (Walk.cons eb hb (Walk.cons er hr .nil)).vertexSet = {u, v} := by
  refine ⟨(Walk.isAlternatingCycle_def _ digonMClosedColoring).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨by simp, ?_, ?_⟩
    · simp [hber]
    · simp [huv.symm]
  · simp [hcb, hcr]
  · intro _
    simp [hcb, hcr]
  · ext w
    simp [or_comm]

/-- `(digonMClosedGraph, digonMClosedColoring)` admits an alternating cycle factor formed by the
three two-colored digons `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
theorem hasAlternatingCycleFactor_digonMClosedGraph :
    digonMClosedGraph.HasAlternatingCycleFactor digonMClosedColoring := by
  rw [hasAlternatingCycleFactor_def]
  have h01 := isAlternatingCycle_digon (u := 0) (v := 1) (eb := 0) (er := 1)
    (by simp [digonEdgeEnds]) (by simp [digonEdgeEnds]) (by decide) (by decide)
    (by decide) (by decide)
  have h23 := isAlternatingCycle_digon (u := 2) (v := 3) (eb := 2) (er := 3)
    (by simp [digonEdgeEnds]) (by simp [digonEdgeEnds]) (by decide) (by decide)
    (by decide) (by decide)
  have h45 := isAlternatingCycle_digon (u := 4) (v := 5) (eb := 4) (er := 5)
    (by simp [digonEdgeEnds]) (by simp [digonEdgeEnds]) (by decide) (by decide)
    (by decide) (by decide)
  let C₀ : digonMClosedGraph.Walk 0 0 :=
    Walk.cons (y := 1) 0 (by simp [digonEdgeEnds])
      (Walk.cons 1 (by simp [digonEdgeEnds]) .nil)
  let C₁ : digonMClosedGraph.Walk 2 2 :=
    Walk.cons (y := 3) 2 (by simp [digonEdgeEnds])
      (Walk.cons 3 (by simp [digonEdgeEnds]) .nil)
  let C₂ : digonMClosedGraph.Walk 4 4 :=
    Walk.cons (y := 5) 4 (by simp [digonEdgeEnds])
      (Walk.cons 5 (by simp [digonEdgeEnds]) .nil)
  let z : Fin 3 → Fin 6 := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 4
  let C : ∀ i : Fin 3, digonMClosedGraph.Walk (z i) (z i) := fun i ↦
    if h0 : i = 0 then
      C₀.copy (by simp [z, h0]) (by simp [z, h0])
    else if h1 : i = 1 then
      C₁.copy (by simp [z, h1]) (by simp [z, h1])
    else
      C₂.copy (by simp [z, h0, h1]) (by simp [z, h0, h1])
  have hv0 : (C 0).vertexSet = {0, 1} := by
    rw [show (C 0).vertexSet = C₀.vertexSet by simp [C]]; exact h01.2
  have hv1 : (C 1).vertexSet = {2, 3} := by
    rw [show (C 1).vertexSet = C₁.vertexSet by simp [C]]; exact h23.2
  have hv2 : (C 2).vertexSet = {4, 5} := by
    rw [show (C 2).vertexSet = C₂.vertexSet by simp [C]]; exact h45.2
  refine ⟨3, z, C, (isAlternatingCycleFactor_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · simpa [C] using h01.1
    · simpa [C] using h23.1
    · simpa [C] using h45.1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint (C 0).vertexSet (C 1).vertexSet
      rw [hv0, hv1, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · change Disjoint (C 0).vertexSet (C 2).vertexSet
      rw [hv0, hv2, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · change Disjoint (C 1).vertexSet (C 0).vertexSet
      rw [hv1, hv0, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · exact (hij rfl).elim
    · change Disjoint (C 1).vertexSet (C 2).vertexSet
      rw [hv1, hv2, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · change Disjoint (C 2).vertexSet (C 0).vertexSet
      rw [hv2, hv0, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · change Disjoint (C 2).vertexSet (C 1).vertexSet
      rw [hv2, hv1, Set.disjoint_iff_inter_eq_empty]; ext w; fin_cases w <;> simp
    · exact (hij rfl).elim
  · ext w
    simp only [Set.mem_iUnion, digonMClosedGraph_vertexSet]
    refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ?_⟩
    fin_cases w
    · exact ⟨0, by simp [hv0]⟩
    · exact ⟨0, by simp [hv0]⟩
    · exact ⟨1, by simp [hv1]⟩
    · exact ⟨1, by simp [hv1]⟩
    · exact ⟨2, by simp [hv2]⟩
    · exact ⟨2, by simp [hv2]⟩

private lemma digon_step1 (e : Fin 14) (x y : Fin 6) (γ : EdgeColor)
    (h : ((x = (digonEdgeEnds e).1 ∧ y = (digonEdgeEnds e).2) ∨
      (x = (digonEdgeEnds e).2 ∧ y = (digonEdgeEnds e).1)) ∧ x ≠ y ∧ digonEdgeColor e = γ) :
    ∃ p : digonMClosedGraph.Walk x y, IsAltPathWithColors digonMClosedColoring p γ γ :=
  have hl : digonMClosedGraph.IsLink e x y := (digonMClosedGraph_isLink e x y).mpr h.1
  ⟨Walk.cons e hl .nil, altPath_single hl h.2.1 h.2.2⟩

private lemma digon_step2 (e₁ e₂ : Fin 14) (x y z : Fin 6) (γ₁ γ₂ : EdgeColor)
    (h : (((x = (digonEdgeEnds e₁).1 ∧ y = (digonEdgeEnds e₁).2) ∨
      (x = (digonEdgeEnds e₁).2 ∧ y = (digonEdgeEnds e₁).1))) ∧
      (((y = (digonEdgeEnds e₂).1 ∧ z = (digonEdgeEnds e₂).2) ∨
      (y = (digonEdgeEnds e₂).2 ∧ z = (digonEdgeEnds e₂).1))) ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ digonEdgeColor e₁ = γ₁ ∧ digonEdgeColor e₂ = γ₂ ∧ γ₁ ≠ γ₂) :
    ∃ p : digonMClosedGraph.Walk x z, IsAltPathWithColors digonMClosedColoring p γ₁ γ₂ := by
  rcases h with ⟨h₁, h₂, hxy, hyz, hxz, hc₁, hc₂, hflip⟩
  have hl₁ := (digonMClosedGraph_isLink e₁ x y).mpr h₁
  have hl₂ := (digonMClosedGraph_isLink e₂ y z).mpr h₂
  exact ⟨Walk.cons e₁ hl₁ (Walk.cons e₂ hl₂ .nil),
    altPath_cons hl₁ (by simp [hxy, hxz]) hc₁ (altPath_single hl₂ hyz hc₂) hflip⟩

private lemma digon_step3 (e₁ e₂ e₃ : Fin 14) (x y w z : Fin 6) (γ₁ γ₂ : EdgeColor)
    (h : (((x = (digonEdgeEnds e₁).1 ∧ y = (digonEdgeEnds e₁).2) ∨
      (x = (digonEdgeEnds e₁).2 ∧ y = (digonEdgeEnds e₁).1))) ∧
      (((y = (digonEdgeEnds e₂).1 ∧ w = (digonEdgeEnds e₂).2) ∨
      (y = (digonEdgeEnds e₂).2 ∧ w = (digonEdgeEnds e₂).1))) ∧
      (((w = (digonEdgeEnds e₃).1 ∧ z = (digonEdgeEnds e₃).2) ∨
      (w = (digonEdgeEnds e₃).2 ∧ z = (digonEdgeEnds e₃).1))) ∧
      x ≠ y ∧ y ≠ w ∧ w ≠ z ∧ x ≠ w ∧ x ≠ z ∧ y ≠ z ∧
      digonEdgeColor e₁ = γ₁ ∧ digonEdgeColor e₂ = γ₂ ∧ digonEdgeColor e₃ = γ₁ ∧ γ₁ ≠ γ₂) :
    ∃ p : digonMClosedGraph.Walk x z, IsAltPathWithColors digonMClosedColoring p γ₁ γ₁ := by
  rcases h with ⟨h₁, h₂, h₃, hxy, hyw, hwz, hxw, hxz, hyz, hc₁, hc₂, hc₃, hflip⟩
  have hl₁ := (digonMClosedGraph_isLink e₁ x y).mpr h₁
  have hl₂ := (digonMClosedGraph_isLink e₂ y w).mpr h₂
  have hl₃ := (digonMClosedGraph_isLink e₃ w z).mpr h₃
  let q : digonMClosedGraph.Walk y z := Walk.cons e₂ hl₂ (Walk.cons e₃ hl₃ .nil)
  have hq : IsAltPathWithColors digonMClosedColoring q γ₂ γ₁ :=
    altPath_cons hl₂ (by simp [hyw, hyz]) hc₂ (altPath_single hl₃ hwz hc₃) hflip.symm
  exact ⟨Walk.cons e₁ hl₁ q, altPath_cons hl₁ (by simp [q, hxy, hxw, hxz]) hc₁ hq hflip⟩

private lemma digon_pair {x y : Fin 6} {γ₁ δ₁ γ₂ δ₂ : EdgeColor}
    (hp : ∃ p : digonMClosedGraph.Walk x y, IsAltPathWithColors digonMClosedColoring p γ₁ δ₁)
    (hq : ∃ q : digonMClosedGraph.Walk x y, IsAltPathWithColors digonMClosedColoring q γ₂ δ₂)
    (hcol : γ₁ ≠ γ₂ ∧ δ₁ ≠ δ₂) :
    ∃ (p q : digonMClosedGraph.Walk x y),
      p.IsAlternatingPath digonMClosedColoring ∧
      q.IsAlternatingPath digonMClosedColoring ∧
      ∀ (hp0 : ¬ p.Nil) (hq0 : ¬ q.Nil),
        p.firstColor digonMClosedColoring hp0 ≠ q.firstColor digonMClosedColoring hq0 ∧
        p.lastColor digonMClosedColoring hp0 ≠ q.lastColor digonMClosedColoring hq0 := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact colorConnectedPair_of_paths hp hq hcol.1 hcol.2

private lemma digon_pair_lt (x y : Fin 6) (hxy : x < y) :
    ∃ (p q : digonMClosedGraph.Walk x y),
      p.IsAlternatingPath digonMClosedColoring ∧
      q.IsAlternatingPath digonMClosedColoring ∧
      ∀ (hp : ¬ p.Nil) (hq : ¬ q.Nil),
        p.firstColor digonMClosedColoring hp ≠ q.firstColor digonMClosedColoring hq ∧
        p.lastColor digonMClosedColoring hp ≠ q.lastColor digonMClosedColoring hq := by
  fin_cases x <;> fin_cases y
  all_goals try (exfalso; revert hxy; decide)
  · exact digon_pair (digon_step1 0 0 1 .blue (by decide))
      (digon_step1 1 0 1 .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 6 0 2 .red (by decide))
      (digon_step3 10 12 8 0 4 1 2 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 7 0 3 .red (by decide))
      (digon_step3 10 12 9 0 4 1 3 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 10 0 4 .blue (by decide))
      (digon_step3 6 8 12 0 2 1 4 .red .blue (by decide)) (by decide)
  · exact digon_pair (digon_step1 11 0 5 .blue (by decide))
      (digon_step3 6 8 13 0 2 1 5 .red .blue (by decide)) (by decide)
  · exact digon_pair (digon_step1 8 1 2 .blue (by decide))
      (digon_step3 12 10 6 1 4 0 2 .red .blue (by decide)) (by decide)
  · exact digon_pair (digon_step1 9 1 3 .blue (by decide))
      (digon_step3 12 10 7 1 4 0 3 .red .blue (by decide)) (by decide)
  · exact digon_pair (digon_step1 12 1 4 .red (by decide))
      (digon_step3 8 6 10 1 2 0 4 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 13 1 5 .red (by decide))
      (digon_step3 8 6 11 1 2 0 5 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 2 2 3 .blue (by decide))
      (digon_step1 3 2 3 .red (by decide)) (by decide)
  · exact digon_pair (digon_step2 6 10 2 0 4 .red .blue (by decide))
      (digon_step2 8 12 2 1 4 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step2 6 11 2 0 5 .red .blue (by decide))
      (digon_step2 8 13 2 1 5 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step2 7 10 3 0 4 .red .blue (by decide))
      (digon_step2 9 12 3 1 4 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step2 7 11 3 0 5 .red .blue (by decide))
      (digon_step2 9 13 3 1 5 .blue .red (by decide)) (by decide)
  · exact digon_pair (digon_step1 4 4 5 .blue (by decide))
      (digon_step1 5 4 5 .red (by decide)) (by decide)

/-- `(digonMClosedGraph, digonMClosedColoring)` is color-connected. -/
theorem isColorConnected_digonMClosedGraph :
    IsColorConnected digonMClosedGraph digonMClosedColoring := by
  rw [isColorConnected_iff]
  refine ⟨⟨0, by simp⟩, fun x _ y _ hxy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact digon_pair_lt x y hlt
  · exact (hxy rfl).elim
  · exact colorConnectedPair_symm (digon_pair_lt y x hgt)

/-- `digonMClosedGraph` is connected. -/
theorem connected_digonMClosedGraph : digonMClosedGraph.Connected :=
  isColorConnected_digonMClosedGraph.connected

private lemma digon_cycVert_one_or_neg_one_eq_three {z : Fin 6} {D : digonMClosedGraph.Walk z z}
    (hD : D.IsAlternatingCycle digonMClosedColoring) (hD_len : D.length = 6)
    (hVD : D.vertexSet = Set.univ) (hD0 : D.cycVert 0 = 2) :
    D.cycVert 1 = 3 ∨ D.cycVert (-1) = 3 := by
  have hD_inj : ∀ i j : ℤ, i % 6 = j % 6 ↔ D.cycVert i = D.cycVert j := fun i j ↦ by
    simpa [hD_len] using (D.cycVert_eq_iff_emod_eq hD.isCycle i j).symm
  by_contra hnot
  push Not at hnot
  obtain ⟨hne1, hnem1⟩ := hnot
  have hl0 := D.isLink_cycEdge hD.isCycle.not_nil 0
  have hlm1 := D.isLink_cycEdge hD.isCycle.not_nil (-1)
  have hv1_01 : D.cycVert 1 = 0 ∨ D.cycVert 1 = 1 := by
    rw [hD0, zero_add] at hl0
    have hn2 : D.cycVert 1 ≠ 2 := fun h ↦ by
      have := (hD_inj 1 0).mpr (h.trans hD0.symm); omega
    rcases digon_neighbors_of_two_or_three hl0 (Or.inl rfl) with ⟨h, _⟩ | ⟨h, _⟩ | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn2 h).elim
    · exact (hne1 h).elim
  have hvm1_01 : D.cycVert (-1) = 0 ∨ D.cycVert (-1) = 1 := by
    have hidx : (-1 : ℤ) + 1 = 0 := by omega
    rw [hidx, hD0] at hlm1
    have hn2 : D.cycVert (-1) ≠ 2 := fun h ↦ by
      have := (hD_inj (-1) 0).mpr (h.trans hD0.symm); omega
    rcases digon_neighbors_of_two_or_three hlm1.symm (Or.inl rfl) with ⟨h, _⟩ | ⟨h, _⟩ | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn2 h).elim
    · exact (hnem1 h).elim
  have h1_ne_m1 : D.cycVert 1 ≠ D.cycVert (-1) := fun h ↦ by
    have := (hD_inj 1 (-1)).mpr h; omega
  have h3_mem : (3 : Fin 6) ∈ Set.range D.cycVert := by
    rw [D.range_cycVert_eq_vertexSet, hVD]; exact Set.mem_univ _
  obtain ⟨j, hj⟩ := h3_mem
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = (j % 6).toNat := ⟨_, rfl⟩
  have hr_lt : r < 6 := by
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < 6 by omega)
    have := Int.emod_nonneg j (show (6 : ℤ) ≠ 0 by omega); omega
  have hr_eq : D.cycVert r = 3 := by
    have hmod : (r : ℤ) % 6 = j % 6 := by
      have hnn := Int.emod_nonneg j (show (6 : ℤ) ≠ 0 by omega)
      have : (r : ℤ) = j % 6 := hr_def ▸ Int.toNat_of_nonneg hnn
      rw [this, Int.emod_emod_of_dvd _ (dvd_refl _)]
    exact ((hD_inj r j).mp hmod).trans hj
  have hmid : ∃ m : ℤ, (m = 2 ∨ m = 3) ∧
      (D.cycVert m = 0 ∨ D.cycVert m = 1 ∨ D.cycVert m = 2) := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rw [Nat.cast_zero, hD0] at hr_eq; revert hr_eq; decide
    · exact (hne1 hr_eq).elim
    · have hl := D.isLink_cycEdge hD.isCycle.not_nil 2
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, hr_eq] at hl
      have hn3 : D.cycVert 3 ≠ 3 := fun h ↦ by
        have := (hD_inj 3 2).mpr (h.trans hr_eq.symm); omega
      rcases digon_neighbors_of_two_or_three hl (Or.inr rfl) with ⟨h, _⟩ | ⟨h, _⟩ | (h | h)
      · exact ⟨3, Or.inr rfl, Or.inl h⟩
      · exact ⟨3, Or.inr rfl, Or.inr (Or.inl h)⟩
      · exact ⟨3, Or.inr rfl, Or.inr (Or.inr h)⟩
      · exact (hn3 h).elim
    · have hl := D.isLink_cycEdge hD.isCycle.not_nil 2
      have hidx : (2 : ℤ) + 1 = (3 : ℕ) := rfl
      rw [hidx, hr_eq] at hl
      have hn3 : D.cycVert 2 ≠ 3 := fun h ↦ by
        have := (hD_inj 2 3).mpr (h.trans hr_eq.symm); omega
      rcases digon_neighbors_of_two_or_three hl.symm (Or.inr rfl) with ⟨h, _⟩ | ⟨h, _⟩ | (h | h)
      · exact ⟨2, Or.inl rfl, Or.inl h⟩
      · exact ⟨2, Or.inl rfl, Or.inr (Or.inl h)⟩
      · exact ⟨2, Or.inl rfl, Or.inr (Or.inr h)⟩
      · exact (hn3 h).elim
    · have hl := D.isLink_cycEdge hD.isCycle.not_nil 3
      have hidx : (3 : ℤ) + 1 = (4 : ℕ) := rfl
      rw [hidx, hr_eq] at hl
      have hn3 : D.cycVert 3 ≠ 3 := fun h ↦ by
        have := (hD_inj 3 4).mpr (h.trans hr_eq.symm); omega
      rcases digon_neighbors_of_two_or_three hl.symm (Or.inr rfl) with ⟨h, _⟩ | ⟨h, _⟩ | (h | h)
      · exact ⟨3, Or.inr rfl, Or.inl h⟩
      · exact ⟨3, Or.inr rfl, Or.inr (Or.inl h)⟩
      · exact ⟨3, Or.inr rfl, Or.inr (Or.inr h)⟩
      · exact (hn3 h).elim
    · have h5 : D.cycVert 5 = D.cycVert (-1) := (hD_inj 5 (-1)).mp (by decide)
      exact (hnem1 (h5.symm.trans hr_eq)).elim
  obtain ⟨m, hm23, hm_val⟩ := hmid
  rcases hm_val with hm0 | hm1 | hm2
  · rcases hv1_01 with h10 | h11
    · have := (hD_inj m 1).mpr (hm0.trans h10.symm); rcases hm23 with rfl | rfl <;> omega
    · have hm1_0 : D.cycVert (-1) = 0 := hvm1_01.resolve_right (h11 ▸ h1_ne_m1.symm)
      have := (hD_inj m (-1)).mpr (hm0.trans hm1_0.symm); rcases hm23 with rfl | rfl <;> omega
  · rcases hv1_01 with h10 | h11
    · have hm1_1 : D.cycVert (-1) = 1 := hvm1_01.resolve_left (h10 ▸ h1_ne_m1.symm)
      have := (hD_inj m (-1)).mpr (hm1.trans hm1_1.symm); rcases hm23 with rfl | rfl <;> omega
    · have := (hD_inj m 1).mpr (hm1.trans h11.symm); rcases hm23 with rfl | rfl <;> omega
  · have := (hD_inj m 0).mpr (hm2.trans hD0.symm); rcases hm23 with rfl | rfl <;> omega

/-- `(digonMClosedGraph, digonMClosedColoring)` has no alternating Hamiltonian cycle. -/
theorem not_hasAlternatingHamiltonianCycle_digonMClosedGraph :
    ¬ digonMClosedGraph.HasAlternatingHamiltonianCycle digonMClosedColoring := by
  rw [hasAlternatingHamiltonianCycle_def]
  rintro ⟨z₀, C₀, hHC₀⟩
  rw [Walk.isAlternatingHamiltonianCycle_def] at hHC₀
  obtain ⟨hC₀, hV₀⟩ := hHC₀
  have hV_univ : C₀.vertexSet = Set.univ := by simpa using hV₀
  have hlen₀ : C₀.length = 6 := by
    have hnc := hC₀.ncard_vertexSet
    rw [hV_univ] at hnc
    have huniv : (Set.univ : Set (Fin 6)).ncard = 6 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hnc.symm.trans huniv
  have h2_mem : (2 : Fin 6) ∈ Set.range C₀.cycVert := by
    rw [C₀.range_cycVert_eq_vertexSet, hV_univ]; exact Set.mem_univ _
  obtain ⟨s₂, hs₂⟩ := h2_mem
  obtain ⟨D, hD, hlenD, hVD, _, _⟩ := hC₀.exists_rotate s₂
  have hD_len : D.length = 6 := hlenD.trans hlen₀
  have hD0 : D.cycVert 0 = 2 := by simpa using hs₂
  have h3_adj := digon_cycVert_one_or_neg_one_eq_three hD hD_len (hVD.trans hV_univ) hD0
  have hex_E : ∃ (z : Fin 6) (E : digonMClosedGraph.Walk z z),
      E.IsAlternatingCycle digonMClosedColoring ∧ E.length = 6 ∧
      E.cycVert 0 = 2 ∧ E.cycVert 1 = 3 := by
    rcases h3_adj with h1 | hm1
    · exact ⟨_, D, hD, hD_len, hD0, h1⟩
    · refine ⟨_, D.reverse, (Walk.isAlternatingCycle_reverse D _).mpr hD,
        by simpa using hD_len, by simpa using hD0, ?_⟩
      rw [D.cycVert_reverse 1]
      exact hm1
  obtain ⟨_, E, hE, hE_len, hE0, hE1⟩ := hex_E
  have hE_inj : ∀ i j : ℤ, i % 6 = j % 6 ↔ E.cycVert i = E.cycVert j := fun i j ↦ by
    simpa [hE_len] using (E.cycVert_eq_iff_emod_eq hE.isCycle i j).symm
  have hcol_eq : digonMClosedColoring ⟨E.cycEdge hE.isCycle.not_nil (-1),
      (E.isLink_cycEdge hE.isCycle.not_nil (-1)).edge_mem⟩ =
      digonMClosedColoring ⟨E.cycEdge hE.isCycle.not_nil 1,
        (E.isLink_cycEdge hE.isCycle.not_nil 1).edge_mem⟩ := by
    rw [E.color_cycEdge hE (-1), E.color_cycEdge hE 1]
    have ho1 : ¬ Even (-1 : ℤ) := by decide
    have ho2 : ¬ Even (1 : ℤ) := by decide
    simp [ho1, ho2]
  simp only [digonMClosedColoring_apply] at hcol_eq
  have hlm1 := E.isLink_cycEdge hE.isCycle.not_nil (-1)
  have hl1 := E.isLink_cycEdge hE.isCycle.not_nil 1
  have hidx_m1 : (-1 : ℤ) + 1 = 0 := by omega
  rw [hidx_m1, hE0] at hlm1
  rw [hE1] at hl1
  have hvm1_ne2 : E.cycVert (-1) ≠ 2 := fun h ↦ by
    have := (hE_inj (-1) 0).mpr (h.trans hE0.symm); omega
  have hvm1_ne3 : E.cycVert (-1) ≠ 3 := fun h ↦ by
    have := (hE_inj (-1) 1).mpr (h.trans hE1.symm); omega
  have hv2_ne2 : E.cycVert 2 ≠ 2 := fun h ↦ by
    have := (hE_inj 2 0).mpr (h.trans hE0.symm); omega
  have hv2_ne3 : E.cycVert 2 ≠ 3 := fun h ↦ by
    have := (hE_inj 2 1).mpr (h.trans hE1.symm); omega
  have hvm1_ne_v2 : E.cycVert (-1) ≠ E.cycVert 2 := fun h ↦ by
    have := (hE_inj (-1) 2).mpr h; omega
  have hcm1 := digon_neighbors_of_two_or_three hlm1.symm (Or.inl rfl)
  have hc1 := digon_neighbors_of_two_or_three hl1 (Or.inr rfl)
  rcases hcm1 with ⟨hu0, hcol_m1⟩ | ⟨hu1, hcol_m1⟩ | (hu2 | hu3)
  · rcases hc1 with ⟨hv0, _⟩ | ⟨_, hcol_1⟩ | (hv2 | hv3)
    · exact hvm1_ne_v2 (hu0.trans hv0.symm)
    · rw [hcol_m1, hcol_1] at hcol_eq; revert hcol_eq; decide
    · exact hv2_ne2 hv2
    · exact hv2_ne3 hv3
  · rcases hc1 with ⟨_, hcol_1⟩ | ⟨hv1, _⟩ | (hv2 | hv3)
    · rw [hcol_m1, hcol_1] at hcol_eq; revert hcol_eq; decide
    · exact hvm1_ne_v2 (hu1.trans hv1.symm)
    · exact hv2_ne2 hv2
    · exact hv2_ne3 hv3
  · exact hvm1_ne2 hu2
  · exact hvm1_ne3 hu3

/-- Counterexample to the multigraph statement of **Theorem 3**
(label: `teo:M-closed-characterization`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:96-99`): there
exists a finite loopless connected `2`-edge-colored multigraph that is `2`-`M`-closed,
color-connected, and admits an alternating cycle factor, yet has no alternating Hamiltonian cycle.
-/
theorem exists_loopless_twoMClosed_counterexample :
    ∃ (V E : Type) (G : Graph V E) (c : G.TwoEdgeColoring),
      G.Loopless ∧ Finite V(G) ∧ Finite E(G) ∧ G.Connected ∧
      IsTwoMClosed G c ∧ IsColorConnected G c ∧
      G.HasAlternatingCycleFactor c ∧ ¬ G.HasAlternatingHamiltonianCycle c :=
  ⟨Fin 6, Fin 14, digonMClosedGraph, digonMClosedColoring,
   loopless_digonMClosedGraph, Set.toFinite _, Set.toFinite _,
   connected_digonMClosedGraph, isTwoMClosed_digonMClosedGraph,
   isColorConnected_digonMClosedGraph, hasAlternatingCycleFactor_digonMClosedGraph,
   not_hasAlternatingHamiltonianCycle_digonMClosedGraph⟩

end Papers.arxiv_1810_04372
