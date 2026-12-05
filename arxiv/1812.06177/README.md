# Simple Concurrent Labeling Algorithms for Connected Components (`arXiv:1812.06177`)

Lean 4 (`v4.36.0`) formalization of S. Cliff Liu and Robert E. Tarjan, *Simple Concurrent Labeling
Algorithms for Connected Components* (`arXiv:1812.06177`), verified entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All 31 numbered definitions, remarks, lemmas, corollaries, and theorems (26 numbered theorem-like
statements plus 3 definitions and 2 remarks) and all unnumbered constructions and remarks in
`main.tex` are addressed:
- **Theorem 2** is refuted (`Papers.arxiv_1812_06177.not_R_RA_same_parent_updates`); zero
  downstream theorems are omitted because every Section 5.3 lemma and **Theorem 20** are proved
  directly for both `Algo.R` and `Algo.RA`.
- **Lemma 11** has its literal `d - i` round-count typo refuted
  (`Papers.arxiv_1812_06177.A_edge_reduce_literal_false`) and its intended `i`-round statement
  proved (`Papers.arxiv_1812_06177.A_edge_reduce`), powering Theorem 12 (`A_diameter`).

## Source & Attribution

- **Title**: *Simple Concurrent Labeling Algorithms for Connected Components*
- **Author(s)**: S. Cliff Liu, Robert E. Tarjan
- **Copyright**: Copyright © 2018 S. Cliff Liu, Robert E. Tarjan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.06177 (`arXiv:1812.06177`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2 (`main.tex:209`, `arXiv:1812.06177`)**:
  The paper claims that algorithms `R` and `RA` perform identical parent updates in every step.
  This claim is refuted under all standing assumptions (finite connected simple graph with
  `n = 8 > 1` vertices and `m = 7 > 0` edges) by
  `Papers.arxiv_1812_06177.not_R_RA_same_parent_updates` (standing-hypothesis witness
  `Papers.arxiv_1812_06177.rrCounterexampleGraph_valid` on the 8-vertex path
  `0 - 7 - 2 - 3 - 4 - 5 - 6 - 1`), where `R` and `RA` agree through round 2 and diverge in round 3
  both at the connect/root-update step (at vertex `1`) and after shortcutting (at vertex `6`).
  Downstream results not formalized (depend on refuted Theorem 2): None — every Section 5.3 lemma
  (Lemmas 21, 23, 26, 27, 29–31, and Corollary 28) and Theorem 20 are proved directly and
  unconditionally for both `Algo.R` and `Algo.RA` without invoking Theorem 2.

## Formalization Notes

1. **Theorem 2 (`main.tex:209–226`, `arXiv:1812.06177`)**:
   As noted in `## Refuted Key Results`, `R` and `RA` can diverge starting in round 3
   (`Papers.arxiv_1812_06177.not_R_RA_same_parent_updates` on `rrCounterexampleGraph`, witness
   `Papers.arxiv_1812_06177.rrCounterexampleGraph_valid`). In the proof sketched at
   `main.tex:212–225`, replacing each original edge `(v, w)` by `(p(v), p(w))` after a `shortcut`
   round does not preserve the set of `parent-connect` messages on trees of height `≥ 2`, because
   subsequent `alter` steps map previous parents rather than original endpoints. The paper's
   `O(lg n)` bound (Theorem 20) nevertheless holds for **both** `R` and `RA`; we prove all of
   Section 5.3 (Lemmas 21, 23, 26, 27, 29–31, Corollary 28, and Theorem 20) directly for both
   `Algo.R` and `Algo.RA`.
2. **Lemma 11 (`main.tex:565–571`, `arXiv:1812.06177`)**:
   The statement at `main.tex:566` literally reads "After `d - i` rounds of algorithm `A`, each
   green vertex has a path of at most `d - i` current edges connecting it with `u`." That literal
   phrasing fails for `d = 4, i = 3` on the 5-vertex path `0 - 1 - 2 - 3 - 4`, as proved in
   `Papers.arxiv_1812_06177.A_edge_reduce_literal_false` (witness
   `Papers.arxiv_1812_06177.path5Graph_valid`). The paper's own proof (`main.tex:568–571`) and
   application in Theorem 12 (`main.tex:573–585`) establish and use "After `i` rounds (`0 ≤ i ≤ d`),
   each green vertex has a path of at most `d - i` current edges connecting it with `u`." We
   formalize this repaired statement as `Papers.arxiv_1812_06177.A_edge_reduce` and derive
   Theorem 12 (`Papers.arxiv_1812_06177.A_diameter`) from it.
3. **Loop retention for analysis (`main.tex:296–298`, `main.tex:506–510`)**:
   We formalize both loop-deleting (`keepLoops = false`) and loop-retaining (`keepLoops = true`)
   executions and prove (`Papers.arxiv_1812_06177.runRounds_keepLoops_equiv`,
   `Papers.arxiv_1812_06177.stableRound_keepLoops`) that they produce identical parent pointers
   and termination rounds for all seven algorithms.
4. **Lemma 10(iii) (`main.tex:557–563`)**:
   The exact biconditional characterizing vertices that turn red during `alter` applies to green
   non-roots with no green child *after* `shortcut` (`Papers.arxiv_1812_06177.A_color`, matching
   `main.tex:561`), and having no green child *before* `shortcut` implies turning red
   (`Papers.arxiv_1812_06177.A_color_turns_red_of_no_green_child_before_shortcut`).
5. **Explicit constants in Lemma 19 and Theorem 13**:
   Separating the component minimum `compMin G c` when extracting disjoint green paths handles odd
   green counts cleanly without rounding issues at small `n'`, yielding explicit `O(lg n')`
   halving time `57 * Nat.clog 2 n' + 21` for `n' ≥ 16`
   (`Papers.arxiv_1812_06177.green_reduce_constant`) and overall `O(lg² n)` bound
   `Nat.clog 2 n * (57 * Nat.clog 2 n + 21) + 31` (`Papers.arxiv_1812_06177.main_result2`).
6. **Tight lower bound for `S`/`SA` (`main.tex:332–362`)**:
   The disjoint union `P ⊔ g(P) ⊔ ... ⊔ g^{k-1}(P)` (`saHardGraph k`) has `2^(2k) - 1` vertices
   (`card_saHardVert`) and `k` tree components (`2^(2k) - k - 1` edges; `main.tex:361`
   parenthetically mentions `k - 1` trees and `2^(2k) - k + 1` edges), yielding the stated
   `Ω(lg² n)` lower bound (`sa_lower_bound`, `s_lower_bound`).
7. **Acknowledgements reference (`main.tex:933`)**:
   The acknowledgements note cites Lemma 6 as failing for `P` and `E`;
   Lemma 6 holds unconditionally for all seven algorithms (`Papers.arxiv_1812_06177.connect_green`),
   whereas Lemma 14 fails for `R`, `P`, and `E`
   (`Papers.arxiv_1812_06177.non_green_non_root_fails_R_P_E`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1812_06177` | Umbrella re-export and intended-domain non-vacuity witnesses (`witness_lower_bound_path5`, `witness_active_tree_path5`) |
| `Framework` | Section 2 synchronous MPC model, Theorem 1 (`lower_bound`), min-labeling tree/shortcut API |
| `Algorithms` | Algorithms `P, E, A, R, RA, S, SA`, loop equivalence, `S = SA`, `A ≠ P`, Theorem 2 refutation, Lemmas 3, 6, 8, Remark 7, Theorem 4 |
| `FlatAlgorithms` | Theorem 5 (`upper_bound_S`, `upper_bound_SA`) and matching `Ω(lg² n)` lower bound (`sa_lower_bound`, `s_lower_bound`) |
| `DiameterBounds` | Theorem 9 (`e_diameter`), Lemma 10 (`A_color`), Lemma 11 (disproof + repair), Theorem 12 (`A_diameter`) |
| `LogSquaredAPaths` | Lemma 14 (`non_green_non_root`), Remark 15 (`R, P, E` counterexample), Lemmas 16–18 |
| `LogSquaredA` | Lemma 19 (`green_reduce_constant`) and Theorem 13 (`main_result2`) |
| `LogarithmicRBasic` | Lemmas 21, 23, 26, 27, Definitions 22, 24, 25, Corollary 28 (`high_tree_case`) for both `R` and `RA` |
| `LogarithmicRHeight3` | Single-active-tree transitions and Lemma 29 (`height_3`) for both `R` and `RA` |
| `LogarithmicR` | Lemma 30 (`height_2`), Lemma 31 (`main_lemma`), and Theorem 20 (`main_result`) for both `R` and `RA` |

## Statement Mapping (`main.tex`)

| Source item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_1812_06177` | Status |
| :--- | :--- | :--- |
| Theorem 1 (L117) | `lower_bound` (`Framework`) | Proved |
| Theorem 2 (L209) | `not_R_RA_same_parent_updates`, `rrCounterexampleGraph_valid` (`Algorithms`) | Refuted (Case 2; 0 dependents omitted) |
| Figure 1 remark (L244) | `algoA_ne_algoP` (`Algorithms`) | Proved |
| Lemma 3 (L248) | `path_lemma` (`Algorithms`) | Proved |
| Theorem 4 (L258) | `fixedPoint_characterization`, `exists_stableRound`, `correctness` (`Algorithms`) | Proved |
| `S = SA` equivalence (L311) | `algoS_eq_algoSA` (`Algorithms`) | Proved |
| Theorem 5 (L315) | `upper_bound_S`, `upper_bound_SA` (`FlatAlgorithms`) | Proved |
| Tight `Ω(lg² n)` lower bound (L332–362) | `saHardGraph`, `card_saHardVert`, `sa_lower_bound`, `s_lower_bound` (`FlatAlgorithms`) | Proved |
| Lemma 6 (L513) | `connect_green` (`Algorithms`) | Proved |
| Remark 7 (L524) | `connect_green_strong` (`Algorithms`) | Proved |
| Lemma 8 (L531) | `parent_monotone` (`Algorithms`) | Proved |
| Theorem 9 (L541) | `e_diameter`, `e_diameter_connected` (`DiameterBounds`) | Proved |
| Lemma 10 (L557) | `A_color_invariant`, `A_color`, `A_color_turns_red_of_no_green_child_before_shortcut` (`DiameterBounds`) | Proved |
| Lemma 11 (L565) | `A_edge_reduce_literal_false`, `A_edge_reduce` (`DiameterBounds`) | Typo refuted & repaired (Case 1) |
| Theorem 12 (L573) | `A_diameter`, `A_diameter_connected` (`DiameterBounds`) | Proved |
| Theorem 13 (L589) | `main_result2` (`LogSquaredA`) | Proved |
| Lemma 14 (L602) | `non_green_non_root` (`LogSquaredAPaths`) | Proved |
| Remark 15 (L611) | `non_green_non_root_fails_R_P_E` (`LogSquaredAPaths`) | Proved |
| Lemma 16 (L616) | `long_green_path` (`LogSquaredAPaths`) | Proved |
| Lemma 17 (L623) | `disjoint_green_path` (`LogSquaredAPaths`) | Proved |
| Lemma 18 (L638) | `level_sum_increase_nat`, `level_sum_increase` (`LogSquaredAPaths`) | Proved |
| Lemma 19 (L662) | `green_reduce_constant` (`LogSquaredA`) | Proved |
| Theorem 20 (L687) | `main_result` (`LogarithmicR`) — proved for both `R` and `RA` | Proved |
| Lemma 21 (L700) | `no_singleton`, `treeHeight_pos_of_non_isolated` (`LogarithmicRBasic`) | Proved |
| Definition 22 (L712) | `isPassiveTree`, `isActiveTree`, `isPassiveTree_flat_and_connect` (`LogarithmicRBasic`) | Defined |
| Lemma 23 (L726) | `no_consecutive_passive` (`LogarithmicRBasic`) | Proved |
| Definition 24 (L736) | `treePotential` (`LogarithmicRBasic`) | Defined |
| Definition 25 (L756) | `constituentRoots`, `treePotentialAt` (`LogarithmicRBasic`) | Defined |
| Lemma 26 (L763) | `const_tree` (`LogarithmicRBasic`) | Proved |
| Lemma 27 (L775) | `high_tree` (`LogarithmicRBasic`) | Proved |
| Corollary 28 (L796) | `high_tree_case` (`LogarithmicRBasic`) | Proved |
| Lemma 29 (L806) | `height_3` (`LogarithmicRHeight3`) — proved for both `R` and `RA` | Proved |
| Lemma 30 (L835) | `height_2` (`LogarithmicR`) — proved for both `R` and `RA` | Proved |
| Lemma 31 (L877) | `main_lemma` (`LogarithmicR`) — proved for both `R` and `RA` | Proved |
