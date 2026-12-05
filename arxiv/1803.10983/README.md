# A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs

Lean 4 formalization of Christine Dahn, Nils M. Kriege, and Petra Mutzel,
*"A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs"* (`arXiv:1803.10983`, IWOCA 2018, LNCS 10979, pp. 141–152).

## Source & Attribution

- **Title**: *A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs*
- **Author(s)**: Christine Dahn, Nils M. Kriege, Petra Mutzel
- **Copyright**: Copyright © 2018 Christine Dahn, Nils M. Kriege, Petra Mutzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.10983v1 (`arXiv:1803.10983v1`); DOI: https://doi.org/10.1007/978-3-319-94667-2_12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, algorithm specifications, worked example, and main theorems of `arXiv:1803.10983` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

- **Combinatorial and topological `1`-planarity**: exact equivalence between topological `1`-planar simple drawings (`PaperLib` / `SimpleGraph.IsKPlanarDrawing G 1`) and combinatorial planarization embeddings (`OnePlanarEmbedding`), together with unconditional proofs of the Pach–Tóth (1997) `1`-planar edge and crossing bounds (`m ≤ 4n - 8`, `k ≤ 2n - 4`).
- **Crossing removal (Lemma 1)** and **cut transfer (Lemmas 2–3)**: proof that all 6 local modifications eliminate a crossing and yield a `(k - 1)`-almost-planar graph, cut-weight transfer between modified graphs and `G`, and the sharp nonnegative-weight repair of Lemma 3(iii) accompanied by compiling counterexamples for signed weights.
- **Algorithm 1 and optimality (Theorem 1)**: exact recursive `3`-way branching algorithm `maxCutAlgo` parameterized by any exact planar Max-Cut subroutine, optimality under nonnegative weights (`theorem1_opt`), a choice- and solver-independent counterexample showing unrepaired Algorithm 1 fails on signed `ℤ` weights (`not_theorem1_signed`), and a `3`-branch crossing-vertex gadget repair (`signedMaxCutAlgo`, `theorem1_signed_gadget_opt`) that computes an exact maximum cut for arbitrary signed `ℤ` edge weights.
- **Running time and fixed-parameter tractability (Theorems 2–3)**: exact `≤ 3^k` planar call bound, exact geometric-series expansion of the recurrence `T(k, n) = 3 T(k - 1, n) + O(k + n + m)`, parametric `O(3^k · T_p(n))` and concrete `O(3^k · n^{3/2} log n)` bounds, and a machine-level fixed-parameter tractability theorem in `Cslib.Complexity` (`theorem3_fpt_of_planar_mem_PromiseP`) reducing embedded `1`-planar weighted Max-Cut to planar weighted Max-Cut in `PromiseP`.

## Modules

| Module | Contents |
| :--- | :--- |
| [arxiv-1803.10983.lean](Papers/arxiv_1803_10983/) | Thin umbrella re-exporting all eight submodules |
| [Defs.lean](Papers/arxiv_1803_10983/Defs.lean) | Weighted graphs, cuts (`Cslib.WeightedCut.cutWeight`), contractions, deletions, `IsKAlmostPlanar`, `OnePlanarEmbedding`, `updateCrossings` |
| [CutTransfer.lean](Papers/arxiv_1803_10983/CutTransfer.lean) | Lemma 2, 8-case crossing partition classification, Lemma 3 (with sharp repair), signed-weight counterexamples |
| [Planarization.lean](Papers/arxiv_1803_10983/Planarization.lean) | Equivalence between topological `1`-planar simple drawings and `OnePlanarEmbedding` |
| [CrossingRemoval.lean](Papers/arxiv_1803_10983/CrossingRemoval.lean) | Lemma 1 (all 6 modifications), Pach–Tóth `1`-planar bounds, certified `K₄`/`K₅` embeddings |
| [Algorithm.lean](Papers/arxiv_1803_10983/Algorithm.lean) | Algorithm 1, Theorem 1 (sharp repair), signed counterexample, signed crossing-vertex gadget repair, Example 1, `K₅` non-vacuity witness |
| [RunningTime.lean](Papers/arxiv_1803_10983/RunningTime.lean) | Theorem 2 (`planarCallCount`, `algoWork`, `recurrenceTime`, `O(3^k T_p(n))`, `O(3^k n^{3/2} log n)`), algorithmic FPT corollary |
| [FPTBranching.lean](Papers/arxiv_1803_10983/FPTBranching.lean) | Binary-encoded `OnePlanarMaxCutInstance`, `PlanarMaxCutPromise`/`OnePlanarMaxCutPromise`, computable `branchLeaf`, cut equivalence, leaf planarity via Lemma 1 |
| [FPT.lean](Papers/arxiv_1803_10983/FPT.lean) | Polynomial-time leaf computation, machine-level Theorem 3 (`theorem3_fpt_of_planar_mem_PromiseP`), `K₄` promise non-vacuity witness |

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_1803_10983`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Max-Cut, contractions, edge deletion (§2, lines 344–380) | `WeightedGraph`, `WeightedGraph.cutWeight`, `WeightedGraph.IsMaxCut`, `WeightedGraph.contract`, `WeightedGraph.deleteEdge`, `contractCut`, `splitCut` | Faithful |
| `k`-almost-planar graphs & `1`-planar embeddings (§2, lines 351–367) | `IsKAlmostPlanar`, `OnePlanarEmbedding`, `isKAlmostPlanar_iff_exists_onePlanarEmbedding` | Faithful |
| Lemma 1 (`lem:k-1-al-pl`, lines 396–411) | `lemma1_crossing_removal`, `deleteEdgeEmbedding`, `contractEmbedding` | Faithful |
| Lemma 2 (`lem:cut-transfer-to-G`, lines 438–457) | `lemma2_contraction`, `lemma2_removal_edges`, `lemma2_removal` | Faithful |
| Algorithm 1 (`algo:MaxCutkfpl`, lines 469–496) | `maxCutAlgo`, `updateCrossings`, `PlanarMaxCutSolver`, `IsExactPlanarSolver` | Faithful (see modeling notes) |
| Example 1 (`bsp:bsp5`, lines 519–522) | `exampleGraphH`, `exampleGraphH_embedding`, `example1_maxCut` | Faithful |
| 8 crossing-endpoint partitions `(a)`–`(h)` (lines 527–565) | `CrossingPartition`, `classifyCrossingPartition`, `classifyCrossingPartition_cases` | Faithful |
| Lemma 3(i)–(ii) (`lem:cut-transfer-from-G`, lines 567–574) | `lemma3_contraction_yz`, `lemma3_contraction_wy` | Faithful |
| Lemma 3(iii) (`lem:cut-transfer-from-G_removal_wz`, lines 575–576) | `lemma3_removal_wz_value`, `lemma3_removal_wz`, `not_lemma3_removal_wz_signed_k4`, `not_lemma3_removal_wz_signed_single_neg` | Sharp repair under `0 ≤ G.weight w z` (see notes) |
| Theorem 1 (`theo:opt`, lines 594–609) | `theorem1_opt`, `theorem1_opt_unconditional`, `not_theorem1_signed`, `signedMaxCutAlgo`, `theorem1_signed_gadget_opt`, `theorem1_nonvacuity_k5` | Sharp repair under `G.NonnegWeights` + signed `ℤ` gadget repair (see notes) |
| Pach–Tóth `1`-planar bounds (lines 614–616) | `onePlanarEmbedding_edge_bound`, `onePlanarEmbedding_crossing_bound`, `isKPlanar_one_edge_bound`, `isKPlanarDrawing_one_crossing_bound` | Faithful (unconditionally proved) |
| Theorem 2 (`theo:time_calc_mc_kap`, lines 618–633) | `planarCallCount_le_three_pow`, `recurrenceTime_eq_geom_sum`, `theorem2_work_bound`, `theorem2_parametric_time`, `theorem2_shih_liers_time` | Faithful |
| Theorem 3 (`theo:fpt`, lines 637–640) | `theorem3_fpt_algorithmic`, `theorem3_fpt_of_planar_mem_PromiseP`, `onePlanarMaxCutPromise_nonvacuity_k4` | Faithful |

## Formalization Notes

1. **Signed edge weights in Lemma 3(iii) and Theorem 1 (`main.tex:344, 575–576, 590, 594–597`, `arXiv:1803.10983`):**
   Section 2 (`main.tex:344`) states that the graphs have arbitrary edge weights. However, Lemma 3(iii) (`lem:cut-transfer-from-G_removal_wz`, `main.tex:575–576`) and Theorem 1 (`theo:opt`, `main.tex:594–597`) do not hold without nonnegativity when a crossing edge has negative weight: in the proof of Lemma 3(iii) (`main.tex:590`), a maximum cut of `G - e_{wz}` may separate `w` and `z` (to avoid paying a negative weight `c(e_{wz}) < 0`), in which case Lemma 2(ii) does not preserve its value back in `G`.
   - **Compiling counterexamples (under standard Lean axioms):**
     - `Papers.arxiv_1803_10983.not_lemma3_removal_wz_signed_k4` (on `K₄` with crossing `{{0, 2}, {1, 3}}`) and `Papers.arxiv_1803_10983.not_lemma3_removal_wz_signed_single_neg` (on a `6`-vertex graph `signedCounterexamplePosExceptOne` where only the single deleted edge `e_{wz}` has negative weight) refute literal Lemma 3(iii).
     - `Papers.arxiv_1803_10983.not_theorem1_signed` refutes literal Theorem 1 on a symmetric `ℤ`-weighted `K₄` (`signedCounterexampleK4Sym`): for every choice of crossing orientation and every exact planar Max-Cut subroutine, Algorithm 1 returns a cut of value `-93` whereas the true maximum cut `{0, 2}` has value `+1`.
   - **Sharp repairs:**
     - `Papers.arxiv_1803_10983.lemma3_removal_wz` proves Lemma 3(iii) under the sharp local condition `0 ≤ G.weight w z`, and `Papers.arxiv_1803_10983.theorem1_opt` proves Theorem 1 under `G.NonnegWeights`.
     - For arbitrary signed (`ℤ`) edge weights without nonnegativity, `Papers.arxiv_1803_10983.signedMaxCutAlgo` and `Papers.arxiv_1803_10983.theorem1_signed_gadget_opt` replace the edge-deletion third branch by a `4`-edge crossing-vertex gadget (`crossingGadgetGraph`, `crossingGadgetEmbedding`, `crossingGadgetGraph_spec`) whose planarization is isomorphic to that of `G`, computing an exact maximum cut in at most `3^k` planar calls of size at most `|V| + k` (verified to recover `+1` on `signedCounterexampleK4Sym` in `theorem1_signed_gadget_on_k4_counterexample`).

## Modeling & Implementation Notes

- **Parallel-edge conflict cleanup in `Update(X, w, y)` (`main.tex:488`):**
  The prose description of `Update(X, w, y)` specifies removing crossings whose endpoints contain both `w` and `y`. When `G` also contains a vertex `u` adjacent to both `w` and `y` with `{u, y}` participating in another crossing `χ'`, contracting `w` and `y` merges `{u, y}` in parallel with `{u, w}` in the simple contracted graph, so `χ'` can be rerouted along `{u, w}` without crossing. `survivingCrossings` and `updateCrossings` drop both crossings containing `{w, y}` and crossings with such a parallel conflict (`HasParallelConflict`), preserving `IsOnePlanarCrossingSet` and minor-planarity of the planarization in `contractEmbedding`.
- **Omitted float bodies in staged `main.tex` (`main.tex:413–433, 477–481, 498–518, 535–565, 653–665`):**
  Several figure and algorithm float bodies are left empty in the staged `main.tex`, leaving captions, labels, macros (`main.tex:46–54`), and detailed prose descriptions (`main.tex:483–522, 566–609`). All algorithmic steps, the eight endpoint partitions `(a)`–`(h)`, and Example 1 (`bsp:bsp5`) are formalized directly from the compiled prose and macros.
- **Parametric planar Max-Cut subroutine interface (`main.tex:472, 620, 631`):**
  Theorems 1 and 2 are parameterized by an arbitrary exact planar Max-Cut subroutine (`PlanarMaxCutSolver` / `IsExactPlanarSolver`) and its running-time bound `T_p(n)` (instantiated with `O(n^{3/2} log n)` in `theorem2_shih_liers_time`, and with `exactBruteForceSolver` in `theorem1_opt_unconditional`). Likewise, machine-level Theorem 3 (`theorem3_fpt_of_planar_mem_PromiseP`) establishes fixed-parameter tractability in `Cslib.Complexity.FPT` relative to `PlanarMaxCutPromise ∈ Cslib.Complexity.PromiseP encMaxCut`.
