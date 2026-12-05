module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cliff Liu, Robert E. Tarjan, "Simple
   Concurrent Labeling Algorithms for Connected Components", arXiv:1812.06177,
   https://arxiv.org/abs/1812.06177. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06177.Framework
public import Papers.arxiv_1812_06177.Algorithms
public import Papers.arxiv_1812_06177.FlatAlgorithms
public import Papers.arxiv_1812_06177.DiameterBounds
public import Papers.arxiv_1812_06177.LogSquaredAPaths
public import Papers.arxiv_1812_06177.LogSquaredA
public import Papers.arxiv_1812_06177.LogarithmicRBasic
public import Papers.arxiv_1812_06177.LogarithmicRHeight3
public import Papers.arxiv_1812_06177.LogarithmicR

import Mathlib.Tactic.FinCases

/-!
# Simple Concurrent Labeling Algorithms for Connected Components (`arXiv:1812.06177`)

Lean 4 formalization of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent Labeling Algorithms
for Connected Components* (`arXiv:1812.06177`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module structure

* `Papers.arxiv_1812_06177.Framework`: Section 2 synchronous MPC knowledge model, Theorem 1
  (`lower_bound`), and the min-labeling forest/shortcutting API.
* `Papers.arxiv_1812_06177.Algorithms`: all seven concurrent algorithms (`P`, `E`, `A`, `R`,
  `RA`, `S`, `SA`), Lemmas 3, 6, 7, Theorem 4 (`correctness`), `S = SA` equivalence, Figure 1
  (`A ≠ P`), and the refutation of Theorem 2 (`not_R_RA_same_parent_updates`).
* `Papers.arxiv_1812_06177.FlatAlgorithms`: Theorem 5 (`upper_bound_S`, `upper_bound_SA`) and
  the matching `Ω(lg² n)` lower bound (`sa_lower_bound`, `s_lower_bound`).
* `Papers.arxiv_1812_06177.DiameterBounds`: Theorem 8 (`e_diameter`), Lemma 9 (`A_color`),
  Lemma 10 (literal-typo disproof `A_edge_reduce_literal_false` and repair `A_edge_reduce`), and
  Theorem 11 (`A_diameter`).
* `Papers.arxiv_1812_06177.LogSquaredAPaths`: Lemmas 13–16 and the Remark after Lemma 13
  (`non_green_non_root_fails_R_P_E`).
* `Papers.arxiv_1812_06177.LogSquaredA`: Lemma 17 (`green_reduce_constant`) and Theorem 12
  (`main_result2`).
* `Papers.arxiv_1812_06177.LogarithmicRBasic`: Lemmas 19, 21, 24, 25, Definitions 20, 22, 23,
  and Corollary 26 (`high_tree_case`), proved directly for both `R` and `RA`.
* `Papers.arxiv_1812_06177.LogarithmicRHeight3`: single-active-tree transitions and Lemma 27
  (`height_3`) for both `R` and `RA`.
* `Papers.arxiv_1812_06177.LogarithmicR`: Lemma 28 (`height_2`), Lemma 29 (`main_lemma`), and
  Theorem 18 (`main_result`), proved directly for both `R` and `RA` without relying on the refuted
  Theorem 2.

## Intended-domain non-vacuity witnesses

* `witness_lower_bound_path5`: concrete tight 2-round MPC execution on `path5Graph` (`diam = 4`),
  jointly inhabiting the hypotheses of Theorem 1 (`lower_bound`).
* `witness_active_tree_path5`: concrete non-isolated active tree in round `2` of `R` and `RA` on
  `path5Graph`, jointly inhabiting the hypotheses of Lemma 29 (`main_lemma`).
-/

namespace Papers.arxiv_1812_06177

public section

/-- Intended-domain joint non-vacuity witness for Theorem 1 (`lower_bound`): on the 5-vertex path
`path5Graph` (diameter `4`), a valid 2-round synchronous MPC execution computes the connected
components with label `2`, matching the lower bound `4 ≤ 2 * (2 ^ 2 - 1) = 6`. -/
theorem witness_lower_bound_path5 :
    ComputesConnectedComponentsIn path5Graph 2 (fun _ ↦ (2 : Fin 5)) ∧
      maxComponentDiam path5Graph = 4 := by
  let s0 : KnowledgeState path5Graph := initialKnowledge path5Graph
  let s1 : KnowledgeState path5Graph := {
    knowsV := fun
      | .vertex v => {w | w = v ∨ path5Graph.Adj v w}
      | .edge e => (initialKnowledge path5Graph).knowsV (.edge e)
    knowsE := (initialKnowledge path5Graph).knowsE }
  let s2 : KnowledgeState path5Graph := {
    knowsV := fun
      | .vertex v => insert (2 : Fin 5) (s1.knowsV (.vertex v))
      | .edge e => s1.knowsV (.edge e)
    knowsE := s1.knowsE }
  let trace : Fin 3 → KnowledgeState path5Graph := ![s0, s1, s2]
  have hstep0 : IsValidKnowledgeStep path5Graph s0 s1 := by
    rw [isValidKnowledgeStep_iff]
    refine ⟨fun x w hw ↦ ?_, fun x e he ↦ Or.inl he⟩
    cases x with
    | vertex v =>
      rcases hw with rfl | hadj
      · left; rw [show s0 = initialKnowledge path5Graph from rfl, initialKnowledge_knowsV_vertex]
        rfl
      · right
        refine ⟨.edge ⟨s(v, w), hadj⟩, ?_, ?_⟩
        · rw [entity_knownBy_vertex, show s0 = initialKnowledge path5Graph from rfl,
            initialKnowledge_knowsV_edge]
          exact Sym2.mem_mk_left v w
        · rw [show s0 = initialKnowledge path5Graph from rfl, initialKnowledge_knowsV_edge]
          exact Sym2.mem_mk_right v w
    | edge e => exact Or.inl hw
  have hstep1 : IsValidKnowledgeStep path5Graph s1 s2 := by
    rw [isValidKnowledgeStep_iff]
    refine ⟨fun x w hw ↦ ?_, fun x e he ↦ Or.inl he⟩
    cases x with
    | vertex v =>
      rcases hw with rfl | hw1
      · fin_cases v
        · right
          refine ⟨.vertex 1, ?_, ?_⟩
          · rw [entity_knownBy_vertex]; exact Or.inr (by decide : path5Graph.Adj 1 0)
          · exact Or.inr (by decide : path5Graph.Adj 1 2)
        · left; exact Or.inr (by decide : path5Graph.Adj 1 2)
        · left; exact Or.inl rfl
        · left; exact Or.inr (by decide : path5Graph.Adj 3 2)
        · right
          refine ⟨.vertex 3, ?_, ?_⟩
          · rw [entity_knownBy_vertex]; exact Or.inr (by decide : path5Graph.Adj 3 4)
          · exact Or.inr (by decide : path5Graph.Adj 3 2)
      · exact Or.inl hw1
    | edge e => exact Or.inl hw
  refine ⟨(computesConnectedComponentsIn_iff path5Graph 2 (fun _ ↦ 2)).mpr
      ⟨trace, rfl, fun i ↦ ?_, fun u v ↦ ?_, fun v ↦ path5Graph_valid.1 v 2, fun v ↦ ?_⟩, ?_⟩
  · fin_cases i
    · exact hstep0
    · exact hstep1
  · exact ⟨fun _ ↦ rfl, fun _ ↦ path5Graph_valid.1 u v⟩
  · exact Set.mem_insert 2 _
  · rw [maxComponentDiam_eq_diam path5Graph_valid.1, path5Graph_valid.2.1]

/-- Intended-domain joint non-vacuity witness for Lemma 29 (`main_lemma`) and Section 5.3 active
trees: for every algorithm `alg` (in particular `Algo.R` and `Algo.RA`) on the connected 5-vertex
path `path5Graph`, vertex `0` is the root of an active tree in round `2` whose every vertex has a
neighbor in `path5Graph`. -/
theorem witness_active_tree_path5 (alg : Algo) :
    isActiveTree alg path5Graph 2 0 ∧
      ∀ v ∈ treeVerts (runRounds alg path5Graph 2 true).parent 0,
        ∃ w : Fin 5, path5Graph.Adj v w := by
  have hmin0 : compMin path5Graph 0 = 0 :=
    compMin_eq_of_isMin path5Graph fun w _ ↦ path5Graph_valid.2.2 w
  have hr0 : isRoot (runRounds alg path5Graph 2 true).parent 0 := by
    rw [isRoot_iff, ← hmin0]
    exact parent_runRounds_compMin alg path5Graph 2 true 0
  refine ⟨isActiveTree_two alg path5Graph hr0, fun v _ ↦ ?_⟩
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

end

end Papers.arxiv_1812_06177
