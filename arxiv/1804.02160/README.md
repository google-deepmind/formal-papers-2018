# Enumerating Graph Partitions Without Too Small Connected Components Using ZDDs and TDDs (`arXiv:1804.02160`)

Lean 4 formalization of Yu Nakahata, Jun Kawahara, and Shoji Kasahara, *"Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed Binary and Ternary Decision Diagrams"* (`arXiv:1804.02160`).

All definitions, algorithms, width bounds, counterexamples, sharp repairs, and worked examples are formalized inside `namespace Papers.arxiv_1804_02160` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed Binary and Ternary Decision Diagrams*
- **Author(s)**: Yu Nakahata, Jun Kawahara, Shoji Kasahara
- **Copyright**: Copyright © 2018 Yu Nakahata, Jun Kawahara, Shoji Kasahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.02160 (`arXiv:1804.02160`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv-1804.02160.lean` | Umbrella re-export module for `Papers.arxiv_1804_02160`. |
| `Papers/arxiv-1804.02160/Defs.lean` | Graph partitions, connected components, signed sets, minimal cutsets, edge orders, frontiers, and universe-polymorphic `ZDD` / `TDD` semantics with width/size bounds. |
| `Papers/arxiv-1804.02160/Observations.lean` | Observation 1, minimal cutset uniqueness, Observation 2, single-vertex component characterization, set-theoretic 4-step pipeline correctness, `|𝒮^±| = |𝒮|`, disparity lower bound `P / (r(k - 1) + 1)`, and the induced partition bijection. |
| `Papers/arxiv-1804.02160/FBS.lean` | Generic breadth-first frontier-based search constructors (`fbsBuildZDD`, `fbsBuildTDD`) with automatic node merging, width bounds, leveledness lemmas, and deterministic stepping semantics. |
| `Papers/arxiv-1804.02160/DDOperations.lean` | ZDD `Apply` operations (`zddUnion`, `zddInter`, `zddDiff`, `zddUnionList`), TDD-by-ZDD subsetting (`tddSubsetByZDD`) with leveled width bound, TDD-to-superset ZDD (`tddToSupersetZDD`), linear-size single-vertex ZDD `Z_v` (`size = m`), and Figures 1–2 witnesses. |
| `Papers/arxiv-1804.02160/BellBounds.lean` | Bell-number counting of `Finpartition`s (`card_finpartition_eq_bell`, `card_nonempty_subset_finpartition_eq`) and the unbounded ratio `B_{f+1} / B_f` (`exists_bell_succ_gt_mul`, using `Cslib.SetPartition.pow_le_card_setoid` from `CslibFrontier`). |
| `Papers/arxiv-1804.02160/ForbiddenZDD.lean` | Frontier-based construction of `Z_𝒮` (`forbiddenZDD`), exact correctness (`forbiddenZDD_mem_family_iff`), and repaired Lemma 1 (`width ≤ B_{f+1} * L`). |
| `Papers/arxiv-1804.02160/ForbiddenZDDLowerBound.lean` | Explicit lower-bound graph family proving `(B_{f+1} - 1) * 2^{ℓ-1} ≤ Z.width` for every ZDD representing `𝒮`, refuting the literal `O(B_f * L)` statement of Lemma 1 (`literal_lemma1_false`), plus a concrete non-vacuity witness (`lowerBoundGraph_nonvacuity_witness`). |
| `Papers/arxiv-1804.02160/CutsetTDD.lean` | Algorithm 2 (`cutsetReserve`), repaired order-independent Algorithm 1 (`makeNewNodeRepaired`), `cutsetTDD` exact correctness for Observation 2 (`cutsetTDD_mem_family_iff`), zero frontier leakage, and Lemma 2 (`width ≤ 6^f`). |
| `Papers/arxiv-1804.02160/CutsetCounterexamples.lean` | Concrete counterexamples to the frontier-indexing typo (`main.tex:218`) and to three failure modes of literal Algorithm 1 (`main.tex:800-858`). |
| `Papers/arxiv-1804.02160/Main.lean` | Universe-lifting adapter (`zddULift`), end-to-end 4-step pipeline (`tddSignedForbidden`, `zddForbiddenSuperset`, `lowerBoundPartitionZDD`), combined width bound for `T_{𝒮^±}`, and full verification of the Appendix A `C_4` worked example (`appendixA_c4_worked_example`). |

## Upstream Reuse

The formalization builds directly on `Mathlib` (`SimpleGraph`, `SimpleGraph.ConnectedComponent`, `Sym2`, `Finpartition`, `Nat.bell`, `Finset`, `Fintype`) and reuses `Cslib.SetPartition.pow_le_card_setoid` from `CslibFrontier.Foundations.Combinatorics.SetPartition.Basic` to establish `Papers.arxiv_1804_02160.exists_bell_succ_gt_mul`.

## Main Results and Paper Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1804_02160` | Notes |
| :--- | :--- | :--- |
| Graph partitions, `ZDD`/`TDD`, `|Z| ≤ m W_Z` (`main.tex:85-225`) | `partitionGraph`, `SatisfiesLowerBound`, `SignedSet`, `ZDD`, `TDD`, `ZDD.size_le_mul_width`, `TDD.size_le_mul_width` | Frontier indexing repaired; see Formalization Note 1. |
| Figures 1–2 (`main.tex:159-175`) | `fig1ZDD`, `fig1ZDD_mem_family_iff`, `fig2TDD`, `fig2TDD_mem_family_iff` | Exact verification of both example diagrams. |
| Observation 1 (`main.tex:269-276`) | `observation1_component_iff`, `observation1_matches_signedSubgraph`, `isEdgeComponentIn_iff_exists_connectedComponent` | Bridged to Mathlib `SimpleGraph.ConnectedComponent`. |
| Eqs. (1)–(3) & minimal cutset (`main.tex:278-287`) | `signedSubgraphWithMinCut`, `signedSubgraphWithMinCut_is_min_cutset` | Uniqueness and minimality of `abs(S^-)`. |
| Step 1 (`Z_𝒮`) & Lemma 1 (`main.tex:305-324`) | `forbiddenZDD`, `forbiddenZDD_mem_family_iff`, `forbiddenZDD_width_le`, `lowerBoundGraph_zdd_width_ge`, `literal_lemma1_false`, `lowerBoundGraph_nonvacuity_witness` | Repaired to `B_{f+1} * L` with asymptotic disproof of `O(B_f * L)`; see Formalization Note 2. |
| Observation 2 (`main.tex:333-339`) | `SatisfiesObs2`, `observation2_minimal_cutset_iff` | Exact local characterization of minimal-cutset signed subgraphs. |
| Algorithms 1–2 & Lemma 2 (`main.tex:342-373, 800-878`) | `cutsetReserve`, `makeNewNodeRepaired`, `cutsetTDD`, `cutsetTDD_mem_family_iff`, `cutsetTDD_width_le`, `cutsetTDD_state_outside_frontier` | Repaired leaving-vertex phase; `width ≤ 6^f` with constant 1; see Formalization Note 3. |
| Step 2 (`T_{𝒮^±}`) subsetting (`main.tex:375-378`) | `tddSubsetByZDD`, `tddSignedForbidden`, `tddSignedForbidden_mem_family_iff`, `tddSignedForbidden_width_le` | Combined bound `(B_{f+1} * L + 1) * (6^f + 1)`. |
| Step 3 (`Z_{𝒮^↑}`, Eq. (4), `Z_v`) (`main.tex:381-397`) | `tddToSupersetZDD`, `zddSingleVertexForbidden`, `zddSingleVertexForbidden_size`, `zddForbiddenSuperset`, `zddForbiddenSuperset_mem_family_iff` | Exact `|Z_v| = m` and union characterization. |
| Step 4 (`Z_ℬ = Z_𝒜 \ Z_{𝒮^↑}`) (`main.tex:296-303`) | `lowerBoundPartitionZDD`, `lowerBoundPartitionZDD_mem_family_iff`, `lowerBoundPartitionZDD_edgeSet_family`, `pipeline_set_diff_eq` | End-to-end exact correctness of the 4-step pipeline. |
| Section 4 properties (`main.tex:633-680`) | `inducedPartition_equiv_connectedSetoid`, `disparity_lower_bound`, `natCard_signedForbidden_eq` | Bijection, `P / (r(k - 1) + 1)` bound, and `|𝒮^±| = |𝒮|`. |
| Appendix A `C_4` example (`main.tex:764-780`) | `c4Graph`, `c4EdgeOrder`, `c4Weight`, `c4InputZDD`, `appendixA_c4_worked_example` | Verifies `|𝒜| = 6`, `𝒮 = {{e_0}}`, `𝒮^± = {{+e_0, -e_1, -e_2}}`, `|𝒮^↑| = 8`, `ℬ = {{e_0, e_1}, {e_0, e_2}, {e_1, e_2}}`. |

## Formalization Notes

During formalization of `arXiv:1804.02160` (`main.tex`), three discrepancies in the source text were identified, witnessed by compiling counterexamples under standard Lean axioms, and repaired so that every downstream theorem holds in full generality.

1. **Frontier indexing formula (`main.tex:218` vs. `main.tex:219–220, 346, 355, 816, 835, 843`)**:
   Line 218 of `main.tex` (`arXiv:1804.02160`) defines the $i$-th frontier as
   $F_i = (\bigcup_{j=1}^{i-1} e_j) \cap (\bigcup_{k=i}^{m} e_k)$, which is shifted by one index
   relative to line 219 ($F_0 = F_m = \emptyset$) and every subsequent use (where $F_i$ is the
   frontier *after* processing edge $e_i$ and $n_i.\mathtt{conf}$ stores $F_{i-1}$).
   - *Counterexample*: `Papers.arxiv_1804_02160.literal_frontier_end_nonempty_P3` proves on the
     3-vertex path $P_3$ (`m = 2`) that the literal formula `frontierLiteral p3EdgeOrder 2` equals
     `{1} ≠ ∅`, contradicting $F_m = \emptyset$.
   - *Repair*: `Papers.arxiv_1804_02160.frontier` defines
     $F_k = \mathrm{dom}(E_{<k}) \cap \mathrm{dom}(E_{\ge k})$ (`0 ≤ k ≤ m`), satisfying
     `frontier_zero` ($F_0 = \emptyset$) and `frontier_end` ($F_m = \emptyset$) throughout.

2. **Lemma 1 width bound for `Z_𝒮` (`main.tex:322–324`, Section 3.2)**:
   Lemma 1 of `main.tex` (`arXiv:1804.02160`, lines 322–324) states that the width $W_Z$ of
   $Z_{\mathcal{S}}$ is $\mathcal{O}(B_f L)$, where $B_f$ is the $f$-th Bell number and $f$ is the
   maximum frontier size. Because a frontier vertex $v \in F_k$ need not yet belong to the partial
   forbidden subgraph being constructed, the frontier state records a set partition of an
   *arbitrary subset* $U \subseteq F_k$, whose count is $B_{f+1}$ rather than $B_f$ (with
   $B_{f+1}/B_f \to \infty$ as $f \to \infty$).
   - *Disproof*: `Papers.arxiv_1804_02160.lowerBoundGraph_zdd_width_ge` constructs an explicit
     family of graphs (`lowerBoundGraph f ℓ`) with maximum frontier width `f`, positive integer
     vertex weights (`lbWeight_pos`), and threshold `L = lbThreshold f ℓ ≤ 3 * 2^{ℓ-1}` such that
     *every* ZDD representing $\mathcal{S}$ has width at least $(B_{f+1} - 1) \cdot 2^{\ell-1}$.
     Combined with `Papers.arxiv_1804_02160.exists_bell_succ_gt_mul`,
     `Papers.arxiv_1804_02160.literal_lemma1_false` proves that no constant $C$ satisfies
     $W_Z \le C B_f L$ across all valid instances; `Papers.arxiv_1804_02160.lowerBoundGraph_nonvacuity_witness`
     exhibits the concrete instance `f = 1, ℓ = 3`.
   - *Sharp repair*: `Papers.arxiv_1804_02160.forbiddenZDD_width_le` proves the sharp bound
     `(forbiddenZDD edgeOrder p L).width ≤ Nat.bell (maxFrontierWidth edgeOrder + 1) * L` for all
     positive vertex weights `∀ v, 1 ≤ p v` and `1 ≤ L`, yielding the combined Step-2 width bound
     `Papers.arxiv_1804_02160.tddSignedForbidden_width_le`.

3. **Algorithm 1 leaving-vertex reservation order and target set (`main.tex:800–858`, Appendix B)**:
   In Algorithm 1 of `main.tex` (`arXiv:1804.02160`, lines 834–850), the second `foreach x ∈ {u, v}`
   loop checks `reserved[x]`, calls `Reserve` on $N(E^{\le i}, x) \cap (F_{i-1} \cup F_i)$, and
   clears `colors[x]` and `reserved[x]` inside the same loop. (Additionally, line 361 writes "a ZDD"
   where Lemma 2 refers to the TDD constructed by Algorithms 1 and 2.)
   - *Counterexamples*: Formalizing lines 810–856 verbatim as `makeNewNodeLiteral`, we prove three
     distinct failure modes:
     - `Papers.arxiv_1804_02160.literal_makeNewNode_false_positive_K2`: on $K_2$ with sign `-`,
       `F_0 ∪ F_1 = ∅`, so literal Algorithm 1 accepts `{-e_0}` under both endpoint orders
       `(0, 1)` and `(1, 0)`, violating Observation 2 Condition 2.
     - `Papers.arxiv_1804_02160.literal_makeNewNode_false_positive_P4`: on $P_4$ with signs
       `(+, -, -)` and endpoint order `(2, 3)` at $e_2 = \{2, 3\}$, vertex `2` is checked and
       cleared before vertex `3` reserves `2`, falsely accepting `{+e_0, -e_1, -e_2}`.
     - `Papers.arxiv_1804_02160.literal_makeNewNode_leaks_outside_frontier`: on $P_4 \sqcup K_2$,
       the same step leaves `reserved[2] = true` in a non-terminal level-3 state despite
       `2 ∉ F_3 = ∅`.
   - *Sharp repair*: `Papers.arxiv_1804_02160.makeNewNodeRepaired` executes leaving-vertex
     reservations on $N(E^{\le i}, x) \cap (F_{i-1} \cup e_i)$ for all leaving endpoints before
     checking reservations and clearing leaving endpoints. This symmetric transition is proved sound
     and complete (`Papers.arxiv_1804_02160.cutsetTDD_mem_family_iff`), leak-free outside the
     frontier (`Papers.arxiv_1804_02160.cutsetTDD_state_outside_frontier`), and achieves the
     exact Lemma 2 bound `(cutsetTDD edgeOrder).width ≤ 6 ^ maxFrontierWidth edgeOrder`
     (`Papers.arxiv_1804_02160.cutsetTDD_width_le`).
