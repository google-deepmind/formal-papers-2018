# Scalable Katz Ranking Computation in Large Static and Dynamic Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and static/dynamic ranking algorithms in
`arXiv:1807.03847` (*Scalable Katz Ranking Computation in Large Static and Dynamic Graphs*,
ESA 2018). All definitions and theorems live inside `namespace Papers.arxiv_1807_03847` and are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Scalable Katz Ranking Computation in Large Static and Dynamic Graphs*
- **Author(s)**: Alexander van der Grinten, Elisabetta Bergamini, Oded Green, David A. Bader, Henning Meyerhenke
- **Copyright**: \Copyright{Alexander van der Grinten, Elisabetta Bergamini, Oded Green, David A. Bader and Henning Meyerhenke}
- **Source**: https://arxiv.org/abs/1807.03847 (`arXiv:1807.03847v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition, equation, theorem, lemma, and algorithmic correctness/termination
guarantee in Sections 1–4 and Appendix A of `main.tex` is
formalized. Section 5 and Appendices B–C report empirical CPU/GPU benchmarks and contain no
mathematical claims.

Canonical upstream carriers and theorems reused directly:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`, complete Boolean lattice `G \ D`, `(G \ D) ⊔ I`)
- `Mathlib.Combinatorics.SimpleGraph.AdjMatrix` (`SimpleGraph`, `SimpleGraph.adjMatrix`)
- `TauCeti.Combinatorics.Digraph.ArrowWalk` (`Digraph.AdjHom`, `TauCeti.ArrowWalk`)
- `CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree` (`Digraph.adjMatrix`)
- `CslibFrontier.Foundations.Combinatorics.Digraph.Branching` (`Digraph.reverse`)

## Modules & Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1807_03847.*`) | Module |
| :--- | :--- | :--- |
| Eq. (1)  (L128), walk counts `ω_i` | `walkCountTo`, `walkCount`, `partialKatz`, `katzCentrality`, `walkCountTo_eq_adjMatrix_pow`, `summable_katzTerm` | `Defs.lean` |
| Eq. (2)  (L139), linear system | `neumannMatrix`, `isUnit_one_sub_smul_adjMatrix`, `katzCentrality_eq_linearSystem` | `Defs.lean` |
| Sec. 2.1 (L222–246), undirected & inbound reduction | `ofSimpleGraph`, `katzCentrality_ofSimpleGraph_eq_sum_adjMatrix_pow`, `inboundKatzCentrality_eq_katzCentrality_reverse` | `Defs.lean` |
| Sec. 2.2 (L267), Foster et al. recurrence | `fosterIter`, `fosterIter_succ_eq_one_add_partialKatz` | `Defs.lean` |
| Eq. (4)  (L389–395) | `walkCount_succ_eq_sum_outDegree`, `walkCount_succ_eq_sum_reachable_outDegree`, `walkCount_succ_le`, `walkCount_add_le` | `Defs.lean` |
| Eq. (5)  (L458) | `walkCount_succ_eq_sum_outNeighbors` | `Defs.lean` |
| Def. 1  (L324–359) & 4 criteria | `IsSeparated`, `IsEpsSeparated`, `RankingCriterion`, `TopKCriterion`, `ScoreCriterion`, `PairCriterion`, `score_sub_lt_of_isEpsSeparated`, `topKCriterion_card_iff_rankingCriterion`, `eventually_scoreCriterion`, `eventually_rankingCriterion`, `eventually_isSeparated_of_lt` | `Bounds.lean` |
| Sec. 3.1 (L361–369), directed & undirected lower bounds | `lowerBound_le_katzCentrality`, `undirectedLowerBound_le_katzCentrality` | `Bounds.lean` |
| Thm. 1  (L371–406) & `α = 1/(1+deg_max)` | `gamma`, `upperBound`, `katzCentrality_le_upperBound`, `katzCentrality_le_upperBound_of_lt_inv`, `defaultAlpha`, `katzCentrality_le_upperBound_defaultAlpha` | `Bounds.lean` |
| Lem. 2  (L412–416, L998–1015) | `lowerBound_mono`, `undirectedLowerBound_mono`, `upperBound_anti`, `tendsto_lowerBound_katzCentrality`, `tendsto_upperBound_katzCentrality` | `Bounds.lean` |
| Lem. 3 (L443–445, L1017–1029), complete graph sharpness | `upperBound_eq_katzCentrality_of_outRegular`, `katzCentrality_completeGraph`, `upperBound_eq_katzCentrality_completeGraph`, `not_summable_katzTerm_completeGraph_of_one_le` | `Bounds.lean` |
| Alg. 1  (L480–568), static top-`k` | `sortByDesc`, `IsPartialSortDesc`, `kthThreshold`, `deactivateStep`, `convergedCheck`, `staticIter`, `staticIter_deactivated_invariant`, `staticIter_converged_sound`, `staticIter_terminates`, `staticComputeStep_edgeWork` | `StaticAlgorithm.lean` |
| Sec. 4 (L600–603), dynamic locality | `revBfsSet`, `mem_revBfsSet_iff_exists_arrowWalk`, `walkCount_updatedGraph_eq_of_not_mem_revBfsSet`, `exists_arrowWalk_to_affectedSources_of_walkCount_ne` | `DynamicAlgorithm.lean` |
| Alg. 2  (L613–693), dynamic update & reactivation | `dynamicUpdateLevel`, `dynamicRunLevels_walk_eq`, `dynamicRunLevels_partialScore_eq`, `dynamicRecomputeLower_eq`, `dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq`, `katzCentrality_le_dynamicRecomputeUpperLocal_of_maxOutDegree_le`, `dynamicRecomputeUpperAll_eq`, `reactivate_restores_deactivated_invariant`, `dynamic_continue_sound_and_terminates` | `DynamicAlgorithm.lean` |
| Concrete witnesses & note counterexample | `sampleDigraph_katzCentrality`, `sampleDigraph_joint_nonvacuity`, `completeGraph_fin3_witness`, `dynamic_local_upperBound_fails_of_maxOutDegree_increase` | `Witnesses.lean` |

## Formalization Notes

1. **Local vs. global upper-bound recomputation in Algorithm 2 (`main.tex:628-630, 671-676`, `arXiv:1807.03847`)**:
   Algorithm 2's pseudocode (`main.tex:628-630`) recomputes `ℓ_r(w)` and `u_r(w)` only for `w ∈ S`,
   and the accompanying text (`main.tex:673-676`) concludes that the dynamic algorithm reproduces
   the static values of `c_r(x)`, `ℓ_r(x)`, and `u_r(x)` for all `x ∈ V`. While `ω'_i(x)`, `c'_r(x)`,
   and `ℓ'_r(x)` indeed agree with the static values for all `x ∈ V` without changing vertices
   outside `S_r` (`dynamicRunLevels_walk_eq`, `dynamicRunLevels_partialScore_eq`,
   `dynamicRecomputeLower_eq`), the upper bound `u_r(w) = c_r(w) + α^{r+1} ω_r(w) γ` also depends
   globally on `γ = deg_max / (1 - α · deg_max)`:
   - **Counterexample when `deg_max` increases**: In
     `Papers.arxiv_1807_03847.dynamic_local_upperBound_fails_of_maxOutDegree_increase`, on the
     6-vertex DAG `0 → 1 → 2` (`deg_max = 1`) with `α = 1/4`, `r = 1`, and inserted edges
     `{2 → 3, 2 → 4, 2 → 5}` (`deg_max = 3`, still satisfying `α · deg_max = 3/4 < 1`), vertex
     `0 ∉ S_1 = {1, 2}` keeps its pre-update bound `u_1(0) = 1/3`, which strictly underestimates
     its post-update Katz centrality `c_{G'}(0) = 23/64`.
   - **Sharp repairs proved**:
     1. When `deg_max(G') = deg_max(G)`, local recomputation on `S_r` reproduces `upperBound G' α r w`
        identically for all `w ∈ V` (`dynamicRecomputeUpperLocal_eq_of_maxOutDegree_eq`).
     2. When `deg_max(G') ≤ deg_max(G)` (including all pure edge-deletion batches, as evaluated in
        Section 5.2), local recomputation on `S_r` preserves upper-bound validity for all `w ∈ V`
        (`katzCentrality_le_dynamicRecomputeUpperLocal_of_maxOutDegree_le`).
     3. Recomputing `u_r(w)` for all `w ∈ V` with the updated `γ(G')` (following the prose at
        `main.tex:671-672`) reproduces `upperBound G' α r w` unconditionally
        (`dynamicRecomputeUpperAll_eq`), and drives the end-to-end soundness and termination
        theorem `dynamic_continue_sound_and_terminates`.
2. **Clarified standing hypotheses and pseudocode conventions**:
   - The attenuation factor `α` is assumed nonnegative (`0 ≤ α`) with `α · deg_max < 1` (avoiding
     division by zero when `deg_max = 0`; `katzCentrality_le_upperBound_of_lt_inv` also states the
     exact `α < 1 / deg_max` form for `deg_max > 0`).
   - The proof of Lemma 2 (`main.tex:1008`) divides by `γ`; our proof uses the equivalent
     division-free identity `(1 + α · γ) · deg_max = γ` (`one_add_mul_gammaWith_mul_eq`), covering
     `deg_max = 0` as well.
   - The improved undirected lower bound `c_r(v) + α^{r+1} ω_r(v)` (`main.tex:365-369`) requires
     `r ≥ 1` (walks of length `0` have no last edge to reverse), matching Algorithm 1 where `r` is
     incremented before computing `ℓ_r`.
   - In Algorithm 1 (`main.tex:513-515`) and Algorithm 2 (`main.tex:663`), we formalize the intended
     semantics: `deactivateStep` removes `M[i]` for `i ∈ {k+1, ..., |M|}`, and `dynamicUpdateLevel`
     accumulates each level's delta `- α^i ω_i(w) + α^i ω'_i(w)` into the running partial sum
     `c_r(w)`.
