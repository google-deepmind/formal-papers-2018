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

public import PaperLib.Combinatorics.EdgeColoring.AlternatingHamiltonian
public import Papers.arxiv_1810_04372.CycleMergingCases
public import Papers.arxiv_1810_04372.TripleCycleMerge
public import Papers.arxiv_1810_04372.ClosedFamily

import Mathlib.Tactic.FinCases

/-!
# Main Characterization of Alternating Hamiltonian Cycles in `2`-`M`-Closed Graphs

This module completes the formalization of `arXiv:1810.04372` (*Alternating Hamiltonian cycles in
$2$-edge-colored multigraphs*):

1. **Closed-alternating sufficient condition (Theorem 1)**:
   `exists_alternatingHamiltonianCycle_of_closedAlternating`, delegating to `PaperLib`'s
   `Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating` (proved strictly under
   standard Lean axioms) for connected closed-alternating `2`-edge-colored loopless multigraphs
   admitting an alternating cycle factor.
2. **Main characterization for `2`-`M`-closed simple graphs (Theorem 9)**:
   proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
   - `isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle`:
     necessity of color-connectivity and an alternating cycle factor on arbitrary multigraphs;
   - `hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor`:
     sufficiency on simple `2`-`M`-closed graphs by choosing a minimum-size alternating cycle
     factor and ruling out `k = 0` via `IsColorConnected.nonempty` and `k ≥ 2` via
     `merge_or_colorDominates_of_adj_cycles` and `false_of_min_factor_ge_two`;
   - `hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor`:
     full biconditional characterization.
3. **Intended-domain non-vacuity witnesses**:
   - `nonCompleteMClosedGraph` and `exists_nonComplete_twoMClosed_hamiltonian_witness`: a `6`-vertex
     non-complete simple `2`-`M`-closed graph (`K₄ ∪_{K₂} K₄`, missing `4` edges) containing
     monochromatic `2`-paths in both colors, satisfying `IsColorConnected` and
     `HasAlternatingCycleFactor`, and possessing an alternating Hamiltonian `6`-cycle;
   - `exists_two_cycle_factor_twoMClosed_hamiltonian_witness`: an `8`-vertex simple `2`-`M`-closed
     graph admitting a `2`-cycle alternating cycle factor that merges into an alternating
     Hamiltonian `8`-cycle.

## Main declarations

- `exists_alternatingHamiltonianCycle_of_closedAlternating`
- `isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle`
- `hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor`
- `hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor`
- `nonCompleteMClosedSimpleGraph`, `nonCompleteMClosedGraph`, `nonCompleteMClosedColoring`,
  `exists_nonComplete_twoMClosed_hamiltonian_witness`
- `exists_two_cycle_factor_twoMClosed_hamiltonian_witness`

## Source correspondence

- `arXiv:1810.04372`, Introduction (Theorem 1, lines 78–81):
  `exists_alternatingHamiltonianCycle_of_closedAlternating`.
- `arXiv:1810.04372`, Section 2 (Theorem 3, lines 96–99, and Theorem 9, lines 291–390):
  `isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle`,
  `hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor`,
  `hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor`.
- `arXiv:1810.04372`, Abstract (line 61, class strictly larger than complete graphs):
  `nonCompleteMClosedGraph`, `exists_nonComplete_twoMClosed_hamiltonian_witness`.

## Formalization notes

As documented in `Papers.arxiv_1810_04372.DigonCounterexample`, the main characterization
requires `[G.Simple]` (excluding parallel edges, as stated in Theorem 9 on lines 291–293 of
`arXiv:1810.04372`), whereas necessity
(`isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle`) holds for
arbitrary multigraphs without simplicity or `2`-`M`-closure.
-/

public section

namespace Papers.arxiv_1810_04372

open Graph Set

universe u v

/-! ### 1. Closed-alternating sufficient condition -/

/-- **Theorem 1** (label: `ConGalGol2017`, `alternating-hamiltonian-cyclesR3-0-0-0.tex:78-81`):
every connected closed-alternating `2`-edge-colored loopless multigraph admitting an alternating
cycle factor possesses an alternating Hamiltonian cycle. -/
theorem exists_alternatingHamiltonianCycle_of_closedAlternating
    {α : Type u} {β : Type v} {G : Graph α β} [G.Loopless] {c : G.TwoEdgeColoring}
    (hconn : G.Connected) (hclosed : G.IsClosedAlternating c)
    (hfac : G.HasAlternatingCycleFactor c) :
    G.HasAlternatingHamiltonianCycle c :=
  Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating hconn hclosed hfac

/-! ### 2. Main characterization for `2`-`M`-closed simple graphs -/

/-- Necessity direction of **Theorem 9** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:291-293`):
every `2`-edge-colored multigraph possessing an alternating Hamiltonian cycle is color-connected and
admits an alternating cycle factor. -/
theorem isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle
    {α : Type u} {β : Type v} {G : Graph α β} {c : G.TwoEdgeColoring}
    (h : G.HasAlternatingHamiltonianCycle c) :
    IsColorConnected G c ∧ G.HasAlternatingCycleFactor c := by
  refine ⟨?_, h.hasAlternatingCycleFactor⟩
  obtain ⟨z, C, hHC⟩ := (G.hasAlternatingHamiltonianCycle_def c).mp h
  obtain ⟨hC, hV⟩ := (Walk.isAlternatingHamiltonianCycle_def C c).mp hHC
  rw [isColorConnected_iff]
  have hz_mem : z ∈ V(G) := hV ▸ C.start_mem_vertexSet
  refine ⟨⟨z, hz_mem⟩, fun u hu v hv huv ↦ ?_⟩
  exact exists_alternatingPaths_of_mem_cycle hC (hV.symm ▸ hu) (hV.symm ▸ hv) huv

/-- Sufficiency direction of **Theorem 9** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:291-293`):
every simple `2`-`M`-closed `2`-edge-colored graph that is color-connected and admits an alternating
cycle factor possesses an alternating Hamiltonian cycle. -/
theorem hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor
    {α : Type u} {β : Type v} {G : Graph α β} [G.Simple] {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) (hcc : IsColorConnected G c)
    (hfac : G.HasAlternatingCycleFactor c) :
    G.HasAlternatingHamiltonianCycle c := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)),
      G.IsAlternatingCycleFactor c x C
  have hex : ∃ k, P k := (G.hasAlternatingCycleFactor_def c).mp hfac
  obtain ⟨k, ⟨x, C, hC_fac⟩, hk_min_raw⟩ :
      ∃ k : ℕ, P k ∧ ∀ m : ℕ, P m → k ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min' hex hm⟩
  have hk_min : ∀ (k' : ℕ) (x' : Fin k' → α) (C' : ∀ i : Fin k', G.Walk (x' i) (x' i)),
      G.IsAlternatingCycleFactor c x' C' → k ≤ k' :=
    fun k' x' C' hf' ↦ hk_min_raw k' ⟨x', C', hf'⟩
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk0 | hk1 | hk2
  · exfalso
    obtain ⟨_, _, hcov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hC_fac
    obtain ⟨v, hv⟩ := hcc.nonempty
    rw [← hcov, Set.mem_iUnion] at hv
    obtain ⟨i, _⟩ := hv
    exact Fin.elim0 (hk0 ▸ i)
  · subst hk1
    obtain ⟨hC_all, _, hcov⟩ := (G.isAlternatingCycleFactor_def c x C).mp hC_fac
    rw [G.hasAlternatingHamiltonianCycle_def]
    refine ⟨x 0, C 0, (Walk.isAlternatingHamiltonianCycle_def (C 0) c).mpr ⟨hC_all 0, ?_⟩⟩
    have hunion : (⋃ i : Fin 1, (C i).vertexSet) = (C 0).vertexSet := by
      ext u
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ Subsingleton.elim i 0 ▸ hi, fun hu ↦ ⟨0, hu⟩⟩
    exact hunion.symm.trans hcov
  · exfalso
    obtain ⟨hC_all, hdisj_all, _⟩ := (G.isAlternatingCycleFactor_def c x C).mp hC_fac
    refine false_of_min_factor_ge_two hclosed hcc hk2 C hC_fac hk_min ?_
    intro i j hij hadj
    rcases merge_or_colorDominates_of_adj_cycles hclosed (hC_all i) (hC_all j)
        (hdisj_all i j hij) hadj with ⟨z, M, hM, hMV⟩ | hdom
    · obtain ⟨x', C', hf'⟩ := exists_smaller_factor_of_merge_two hC_fac hij hM hMV
      have hle := hk_min (k - 1) x' C' hf'
      omega
    · exact hdom

/-- **Theorem 9** (`alternating-hamiltonian-cyclesR3-0-0-0.tex:291-293`, main characterization;
simple-graph counterpart of Theorem 3): a simple `2`-`M`-closed `2`-edge-colored graph possesses an
alternating Hamiltonian cycle if and only if it is color-connected and admits an alternating cycle
factor. -/
theorem hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor
    {α : Type u} {β : Type v} {G : Graph α β} [G.Simple] {c : G.TwoEdgeColoring}
    (hclosed : IsTwoMClosed G c) :
    G.HasAlternatingHamiltonianCycle c ↔
      IsColorConnected G c ∧ G.HasAlternatingCycleFactor c :=
  ⟨isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle,
   fun ⟨hcc, hfac⟩ ↦
     hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor
       hclosed hcc hfac⟩

/-! ### 3. Intended-domain non-vacuity witnesses -/

/-- Underlying simple graph `K₄ ∪_{K₂} K₄` on `Fin 6` formed by pasting two `4`-cliques
`{0, 1, 2, 3}` and `{2, 3, 4, 5}` along the shared edge `{2, 3}`. -/
def nonCompleteMClosedSimpleGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem nonCompleteMClosedSimpleGraph_adj (u v : Fin 6) :
    nonCompleteMClosedSimpleGraph.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (2 ≤ u.val ∧ 2 ≤ v.val)) := by rfl

/-- Decidability of adjacency in `nonCompleteMClosedSimpleGraph`. -/
local instance instDecidableRelNonCompleteMClosedAdj :
    DecidableRel nonCompleteMClosedSimpleGraph.Adj :=
  fun u v ↦ by rw [nonCompleteMClosedSimpleGraph_adj]; infer_instance

/-- Multigraph view `Graph.ofSimpleGraph nonCompleteMClosedSimpleGraph` on `Fin 6`. -/
def nonCompleteMClosedGraph : Graph (Fin 6) (Sym2 (Fin 6)) :=
  Graph.ofSimpleGraph nonCompleteMClosedSimpleGraph

theorem nonCompleteMClosedGraph_def :
    nonCompleteMClosedGraph = Graph.ofSimpleGraph nonCompleteMClosedSimpleGraph := by rfl

/-- `nonCompleteMClosedGraph` is a simple graph. -/
instance instSimpleNonCompleteMClosedGraph : nonCompleteMClosedGraph.Simple :=
  simple_ofSimpleGraph nonCompleteMClosedSimpleGraph

/-- Symmetric pair-coloring on `Fin 6` assigning blue to `{0, 1}` and `{2, 4}, {2, 5}, {3, 4},
{3, 5}`, and red to all remaining pairs. -/
def nonCompleteMClosedPairColor (u v : Fin 6) : EdgeColor :=
  let a := min u v
  let b := max u v
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨
     (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5) then
    .blue
  else
    .red

theorem nonCompleteMClosedPairColor_def (u v : Fin 6) :
    nonCompleteMClosedPairColor u v =
      let a := min u v
      let b := max u v
      if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨
         (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5) then
        .blue
      else
        .red := by rfl

theorem nonCompleteMClosedPairColor_symm (u v : Fin 6) :
    nonCompleteMClosedPairColor u v = nonCompleteMClosedPairColor v u := by
  simp only [nonCompleteMClosedPairColor, min_comm u v, max_comm u v]

/-- Two-edge-coloring of `nonCompleteMClosedGraph`. -/
def nonCompleteMClosedColoring : nonCompleteMClosedGraph.TwoEdgeColoring :=
  fun e ↦ Sym2.lift ⟨nonCompleteMClosedPairColor, nonCompleteMClosedPairColor_symm⟩ e.1

@[simp, grind =]
theorem nonCompleteMClosedColoring_sym2 {u v : Fin 6}
    (h : s(u, v) ∈ E(nonCompleteMClosedGraph)) :
    nonCompleteMClosedColoring ⟨s(u, v), h⟩ = nonCompleteMClosedPairColor u v := by
  simp [nonCompleteMClosedColoring]

private lemma nonComplete_color_of_isLink {e : Sym2 (Fin 6)} {u v : Fin 6}
    (hl : nonCompleteMClosedGraph.IsLink e u v) :
    nonCompleteMClosedColoring ⟨e, hl.edge_mem⟩ = nonCompleteMClosedPairColor u v := by
  have he : e = s(u, v) := by
    rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_isLink] at hl
    exact hl.1
  subst he
  simp [nonCompleteMClosedColoring]

private lemma nonComplete_adj_of_same_color (x₁ x₂ x₃ : Fin 6) (hx₁₃ : x₁ ≠ x₃)
    (h₁ : nonCompleteMClosedSimpleGraph.Adj x₁ x₂)
    (h₂ : nonCompleteMClosedSimpleGraph.Adj x₂ x₃)
    (hcol : nonCompleteMClosedPairColor x₁ x₂ = nonCompleteMClosedPairColor x₂ x₃) :
    nonCompleteMClosedSimpleGraph.Adj x₁ x₃ := by
  revert x₁ x₂ x₃ hx₁₃ h₁ h₂ hcol
  decide

/-- `nonCompleteMClosedGraph` is `2`-`M`-closed under `nonCompleteMClosedColoring`. -/
theorem isTwoMClosed_nonCompleteMClosedGraph :
    IsTwoMClosed nonCompleteMClosedGraph nonCompleteMClosedColoring := by
  rw [isTwoMClosed_iff]
  intro x₁ x₃ p hp hmono hlen
  cases p with
  | nil => simp at hlen
  | @cons _ x₂ _ e₁ h₁ p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | cons e₂ h₂ p₂ =>
      cases p₂ with
      | cons _ _ _ => simp at hlen
      | nil =>
        have hnd := (Walk.isPath_def _).mp hp
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd
        rw [Walk.isMonochromatic_cons] at hmono
        have hc₁ := nonComplete_color_of_isLink h₁
        have hc₂ := nonComplete_color_of_isLink h₂
        have hcol : nonCompleteMClosedPairColor x₁ x₂ = nonCompleteMClosedPairColor x₂ x₃ := by
          have hm := hmono.1 (nonCompleteMClosedPairColor x₂ x₃) (by simp [hc₂])
          exact hc₁.symm.trans hm
        have hadj₁ : nonCompleteMClosedSimpleGraph.Adj x₁ x₂ := by
          have h₁' := h₁.adj
          rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_adj_iff] at h₁'
          exact h₁'
        have hadj₂ : nonCompleteMClosedSimpleGraph.Adj x₂ x₃ := by
          have h₂' := h₂.adj
          rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_adj_iff] at h₂'
          exact h₂'
        rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_adj_iff]
        exact nonComplete_adj_of_same_color x₁ x₂ x₃ hnd.1.2 hadj₁ hadj₂ hcol

/-- Non-complete intended-domain witness: `nonCompleteMClosedGraph` is a simple `6`-vertex graph
that is not complete (`¬ Adj 0 4`), satisfies `IsTwoMClosed`, contains monochromatic `2`-paths, and
possesses an alternating Hamiltonian cycle (hence also `IsColorConnected` and
`HasAlternatingCycleFactor`). -/
theorem exists_nonComplete_twoMClosed_hamiltonian_witness :
    ∃ (G : Graph (Fin 6) (Sym2 (Fin 6))) (c : G.TwoEdgeColoring),
      G.Simple ∧
      V(G).ncard = 6 ∧
      (¬ G.Adj 0 4) ∧
      (∃ (x y : Fin 6) (p : G.Walk x y),
        p.IsPath ∧ p.IsMonochromatic c ∧ p.length = 2) ∧
      IsTwoMClosed G c ∧
      IsColorConnected G c ∧
      G.HasAlternatingCycleFactor c ∧
      G.HasAlternatingHamiltonianCycle c := by
  have hv_univ : V(nonCompleteMClosedGraph) = Set.univ := by
    rw [nonCompleteMClosedGraph_def]; rfl
  have isLink_mk : ∀ {u v : Fin 6}, nonCompleteMClosedSimpleGraph.Adj u v →
      nonCompleteMClosedGraph.IsLink s(u, v) u v := fun hadj ↦ by
    rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hadj⟩
  have hham : nonCompleteMClosedGraph.HasAlternatingHamiltonianCycle
      nonCompleteMClosedColoring := by
    let v : Fin 6 → Fin 6 := ![0, 1, 2, 4, 5, 3]
    let nextIdx : Fin 6 → Fin 6 := fun i ↦ ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
    let e : Fin 6 → Sym2 (Fin 6) := fun i ↦ s(v i, v (nextIdx i))
    have hv_inj : Function.Injective v := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    have hlink : ∀ i : Fin 6, nonCompleteMClosedGraph.IsLink (e i) (v i) (v (nextIdx i)) := by
      intro i; refine isLink_mk ?_; fin_cases i <;> decide
    have hcol : ∀ i : Fin 6, nonCompleteMClosedColoring ⟨e i, (hlink i).edge_mem⟩ =
        if Even i.val then EdgeColor.blue else EdgeColor.blue.flip := by
      intro i
      rw [nonComplete_color_of_isLink (hlink i), nonCompleteMClosedPairColor_def]
      fin_cases i <;> decide
    obtain ⟨C, hC, _, hvset, _⟩ := exists_isAlternatingCycle_of_fin
      (c := nonCompleteMClosedColoring) (by decide) (by decide) .blue v hv_inj e hlink hcol
    rw [nonCompleteMClosedGraph.hasAlternatingHamiltonianCycle_def]
    refine ⟨v 0, C, (Walk.isAlternatingHamiltonianCycle_def C _).mpr ⟨hC, ?_⟩⟩
    rw [hvset, hv_univ]
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    fin_cases x
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  have hcc_fac :=
    isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle hham
  have hmono_path : ∃ (x y : Fin 6) (p : nonCompleteMClosedGraph.Walk x y),
      p.IsPath ∧ p.IsMonochromatic nonCompleteMClosedColoring ∧ p.length = 2 := by
    have h12 : nonCompleteMClosedGraph.IsLink s(1, 2) 1 2 := isLink_mk (by decide)
    have h23 : nonCompleteMClosedGraph.IsLink s(2, 3) 2 3 := isLink_mk (by decide)
    let p : nonCompleteMClosedGraph.Walk 1 3 := Walk.cons s(1, 2) h12 (Walk.cons s(2, 3) h23 .nil)
    refine ⟨1, 3, p, ?_, ?_, by simp [p]⟩
    · rw [Walk.isPath_def]; simp [p]
    · simp only [p, Walk.isMonochromatic_cons, Walk.colors_cons, Walk.colors_nil,
        Walk.isMonochromatic_nil, List.mem_singleton, forall_eq, and_true]
      rw [nonComplete_color_of_isLink h12, nonComplete_color_of_isLink h23]
      decide
  refine ⟨nonCompleteMClosedGraph, nonCompleteMClosedColoring, inferInstance, ?_, ?_,
    hmono_path, isTwoMClosed_nonCompleteMClosedGraph, hcc_fac.1, hcc_fac.2, hham⟩
  · rw [hv_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [nonCompleteMClosedGraph_def, Graph.ofSimpleGraph_adj_iff]
    decide

/-- Multi-cycle intended-domain witness on `8` vertices: there exists a simple `2`-`M`-closed
`2`-edge-colored graph on `Fin 8` admitting an explicit `2`-cycle alternating cycle factor that is
color-connected and merges into an alternating Hamiltonian `8`-cycle. -/
theorem exists_two_cycle_factor_twoMClosed_hamiltonian_witness :
    ∃ (G : Graph (Fin 8) (Sym2 (Fin 8))) (c : G.TwoEdgeColoring)
      (x : Fin 2 → Fin 8) (C : ∀ i : Fin 2, G.Walk (x i) (x i)),
      G.Simple ∧
      V(G).ncard = 8 ∧
      IsTwoMClosed G c ∧
      G.IsAlternatingCycleFactor c x C ∧
      IsColorConnected G c ∧
      G.HasAlternatingHamiltonianCycle c := by
  let G : Graph (Fin 8) (Sym2 (Fin 8)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 8))
  have hvG : V(G) = Set.univ := rfl
  have hSimple : G.Simple := simple_ofSimpleGraph (⊤ : SimpleGraph (Fin 8))
  let pairCol : Fin 8 → Fin 8 → EdgeColor := fun u v ↦
    if u.val / 2 = v.val / 2 then .blue else .red
  have hsymm : ∀ u v : Fin 8, pairCol u v = pairCol v u := fun u v ↦ by simp [pairCol, eq_comm]
  let c : G.TwoEdgeColoring := fun e ↦ Sym2.lift ⟨pairCol, hsymm⟩ e.1
  have isLink_top : ∀ {u v : Fin 8}, u ≠ v → G.IsLink s(u, v) u v := fun hne ↦ by
    rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hne⟩
  have col_of_isLink : ∀ {e : Sym2 (Fin 8)} {u v : Fin 8} (hl : G.IsLink e u v),
      c ⟨e, hl.edge_mem⟩ = pairCol u v := fun {e u v} hl ↦ by
    have hl' := hl
    rw [Graph.ofSimpleGraph_isLink] at hl'
    have he : e = s(u, v) := hl'.1
    subst he; simp [c]
  have hclosed : IsTwoMClosed G c := by
    rw [isTwoMClosed_iff]
    intro x₁ x₃ p hp _ hlen
    cases p with
    | nil => simp at hlen
    | cons _ _ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons _ _ p₂ =>
        cases p₂ with
        | cons _ _ _ => simp at hlen
        | nil =>
          have hnd := (Walk.isPath_def _).mp hp
          simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hnd
          exact ⟨s(x₁, x₃), isLink_top hnd.1.2⟩
  let vL : Fin 4 → Fin 8 := ![0, 1, 2, 3]
  let vR : Fin 4 → Fin 8 := ![4, 5, 6, 7]
  let next4 : Fin 4 → Fin 4 := fun i ↦ ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  have hL_link : ∀ i : Fin 4, G.IsLink s(vL i, vL (next4 i)) (vL i) (vL (next4 i)) := by
    intro i; refine isLink_top ?_; fin_cases i <;> decide
  have hR_link : ∀ i : Fin 4, G.IsLink s(vR i, vR (next4 i)) (vR i) (vR (next4 i)) := by
    intro i; refine isLink_top ?_; fin_cases i <;> decide
  obtain ⟨CL, hCL, _, hvCL, _⟩ := exists_isAlternatingCycle_of_fin (c := c)
    (by decide) (by decide) .blue vL
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp [vL] at h ⊢)
    (fun i ↦ s(vL i, vL (next4 i))) hL_link
    (by intro i; rw [col_of_isLink (hL_link i)]; fin_cases i <;> decide)
  obtain ⟨CR, hCR, _, hvCR, _⟩ := exists_isAlternatingCycle_of_fin (c := c)
    (by decide) (by decide) .blue vR
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp [vR] at h ⊢)
    (fun i ↦ s(vR i, vR (next4 i))) hR_link
    (by intro i; rw [col_of_isLink (hR_link i)]; fin_cases i <;> decide)
  let x : Fin 2 → Fin 8 := Fin.cases (vL ⟨0, by decide⟩) (fun _ ↦ vR ⟨0, by decide⟩)
  let C : ∀ i : Fin 2, G.Walk (x i) (x i) := Fin.cases CL (fun _ ↦ CR)
  have hfac2 : G.IsAlternatingCycleFactor c x C := by
    rw [G.isAlternatingCycleFactor_def]
    have hv0 : (C 0).vertexSet = Set.range vL := hvCL
    have hv1 : (C 1).vertexSet = Set.range vR := hvCR
    refine ⟨fun i ↦ by fin_cases i; exacts [hCL, hCR], fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change Disjoint (C 0).vertexSet (C 1).vertexSet
        rw [hv0, hv1, Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; fin_cases a <;> fin_cases b <;> cases hb
      · change Disjoint (C 1).vertexSet (C 0).vertexSet
        rw [hv1, hv0, Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; fin_cases a <;> fin_cases b <;> cases hb
      · exact (hij rfl).elim
    · rw [hvG]
      ext w
      simp only [Set.mem_iUnion, Fin.exists_fin_two, hv0, hv1, Set.mem_range,
        Set.mem_univ, iff_true]
      fin_cases w
      exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩, Or.inl ⟨3, rfl⟩,
        Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩, Or.inr ⟨3, rfl⟩]
  let next8 : Fin 8 → Fin 8 := fun i ↦ ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
  have h8_link : ∀ i : Fin 8, G.IsLink s(i, next8 i) i (next8 i) := by
    intro i; refine isLink_top ?_; fin_cases i <;> decide
  obtain ⟨CH, hCH, _, hvCH, _⟩ := exists_isAlternatingCycle_of_fin (c := c)
    (by decide) (by decide) .blue id
    Function.injective_id (fun i ↦ s(i, next8 i)) h8_link
    (by intro i; rw [col_of_isLink (h8_link i)]; fin_cases i <;> decide)
  have hham : G.HasAlternatingHamiltonianCycle c := by
    rw [G.hasAlternatingHamiltonianCycle_def]
    refine ⟨0, CH, (Walk.isAlternatingHamiltonianCycle_def CH c).mpr ⟨hCH, ?_⟩⟩
    rw [hvCH, Set.range_id]; rfl
  have hcc :=
    (isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle hham).1
  refine ⟨G, c, x, C, hSimple, ?_, hclosed, hfac2, hcc, hham⟩
  rw [hvG, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Papers.arxiv_1810_04372
