# Formalization of `arXiv:1803.09675`

Lean 4 formalization of *Extra Space during Initialization of Succinct Data Structures and Dynamical Initializable Arrays* by Frank Kammer and Andrej Sajenko (`arXiv:1803.09675`).

All 11 compiled definitions, facts, lemmas, corollaries, and theorems of `main.tex` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All declarations live inside `namespace Papers.arxiv_1803_09675` and are re-exported by [`Papers/arxiv-1803.09675.lean`](Papers/arxiv_1803_09675/).

## Source & Attribution

- **Title**: *Extra Space during Initialization of Succinct Data Structures and Dynamical Initializable Arrays*
- **Author(s)**: Frank Kammer, Andrej Sajenko
- **Copyright**: \Copyright{Frank Kammer and Andrej Sajenko}
- **Source**: https://arxiv.org/abs/1803.09675v1 (`arXiv:1803.09675v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Correspondence to Compiled Source (`main.tex`)

Every numbered definition, fact, lemma, corollary, and theorem in the compiled full version of `main.tex` (`arXiv:1803.09675`) corresponds to verified declarations in `namespace Papers.arxiv_1803_09675`:

| Paper Item | Source Location (`main.tex`) | Primary Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Definition 1** (Initializable array) | L395–405 | `InitArrayOp`, `initArrayStep`, `initArrayValid`, `initArraySpec`, `BlockLayout.initArrayImpl`, `BlockLayout.initArrayBound`, `BlockLayout.katohGoto_initArrayBound`, `generalInitArrayImpl`, `generalInitArrayBound` | `InitializableArray` |
| **Theorem 1** (Extra array in unwritten space) | L559–563 | `theorem2_extra_array_noninterference`, `theorem2_capacity_after_writes`, `theorem2Impl`, `theorem2_coupled_bound`, `section31_cary_extra_space_adequate` | `ExtraBuffer` |
| **Theorem 2** (Dynamic dense graph) | L897–906 | `theorem3_dynamic_dense_graph_impl`, `theorem3_dynamic_dense_graph_bound`, `theorem3_space_bound`, `theorem3_simpleGraph_bridge`, `theorem3_literal_binom_n_m_false` | `SuccinctDenseGraph`, `SuccinctDenseGraphSpace` |
| **Lemma 1** (Fixed-length array in unwritten space) | L944–949 | `lemma4_static_array_read_write`, `lemma4_static_array_advance`, `lemma4_static_array_resize` | `ExtraBuffer` |
| **Lemma 2** (Dynamic multiset/list) | L970–977 | `lemma5_dyn_list_add_remove`, `lemma5_dyn_list_advance` | `ExtraBuffer` |
| **Fact 1** (Space in chained blocks) | L998–1002 | `BlockLayout.chained_rearrangement`, `fact_space_in_chained_block` | `BlockLayout` |
| **Lemma 3** (Parallel extra data structures) | L1011–1017 | `lemma7_lanes_disjoint`, `lemma7_lane_capacity` | `ExtraBuffer` |
| **Corollary 1** (Dynamic family of dynamic sets) | L1027–1032 | `corollary8_multiset_correct`, `corollary8_multiset_capacity`, `corollary8_multiset_advance` | `ExtraBuffer` |
| **Lemma 4** (Version-boundary dictionary) | L1400–1405 | `verDictSpec`, `VerDictState`, `verDictWords`, `lemma9_version_dict_impl`, `lemma9_version_dict_amortized`, `verDictStep_rep`, `verDictStep_amortized`, `verDictRep_minbound_eq` | `VersionDictionary` |
| **Corollary 2** (Valid chain check) | L1456–1463 | `corollary10_valid_chain` | `VersionDictionary` |
| **Theorem 3** (Dynamical initializable array) | L1720–1725 | `DynInitArrayState`, `dynInitArrayExecStep`, `DynInitArrayExec`, `DynInitArrayRep`, `theorem11_empty_rep`, `theorem11_dyn_init_array_impl`, `theorem11_dyn_init_array_worst_case`, `theorem11_dyn_init_array_amortized`, `theorem11_in_place_space` | `DynamicInitializableArray` |

Concrete joint non-vacuity witnesses exercising non-trivial adversarial uninitialized memory and full operation sequences are proved in `initArray_nonvacuity_witness` (`InitializableArray`), `extraBuffer_nonvacuity_witness` (`ExtraBuffer`), `succinctDenseGraph_nonvacuity_witness` (`SuccinctDenseGraph`), `versionDict_nonvacuity_witness` (`VersionDictionary`), and `theorem11_nonvacuity_witness` (`DynamicInitializableArray`).

## Upstream `Cslib` / `CslibFrontier` Declarations Reused

The formalization directly builds on the following upstream `CslibFrontier` / `Cslib` abstractions (alongside `Mathlib`):

- `CslibFrontier.Computability.WordRAM.Defs`: `Cslib.WordRAM.Word`
- `CslibFrontier.DataStructure.StateTransition`: `Cslib.DataStructure.StateTransitionSpec`, `StateTransitionSpec.ofFn`, `Execution`, `StateTransitionImpl`
- `CslibFrontier.DataStructure.StateTransition.Resource`: `Cslib.DataStructure.Bound`
- `CslibFrontier.DataStructure.StateTransition.Amortized`: `Cslib.DataStructure.Amortized`, `Amortized.ofFn`
- `CslibFrontier.DataStructure.FusionTree.WordRAM.MSB`: `Cslib.DataStructure.FusionTree.WordRAM.MSB.widthMSB`, `widthMSB_eq_log2`
- `CslibFrontier.DataStructure.FusionTree.WordRAM.Packed`: `Cslib.DataStructure.FusionTree.WordRAM.Packed.packedDifference`, `packedDifference_guard`
- `CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde`: `Nat.prod_choose_le_choose_sum`

## Module Structure

- **Section 2 — In-Place Initializable Arrays**:
  - `BlockLayout.lean`: block layout (`b`, `cW`, `cU`), chained-block rearrangement, and **Fact 1**.
  - `BlockChaining.lean`: Katoh–Goto block-chaining machine, invariant preservation, and write/read correctness.
  - `InitializableArray.lean`: **Definition 1**, `StateTransitionImpl`, `Bound`, and arbitrary-length tail extension.
- **Section 3 — Extra Space & Succinct Dynamic Dense Graphs**:
  - `ExtraBuffer.lean`: **Theorem 1**, Section 3.1 `c`-ary extra space, **Lemma 1**, **Lemma 2**, **Lemma 3**, and **Corollary 1**.
  - `ChoiceDict.lean`: word-level choice dictionary and constant-time neighbor iteration primitives.
  - `SuccinctDenseGraphSpace.lean`: binomial space analysis (`theorem3_space_bound`) and source-note disproof (`theorem3_literal_binom_n_m_false`).
  - `SuccinctDenseGraph.lean`: **Theorem 2** dynamic dense graph implementation, worst-case `O(1)` time bounds, and `SimpleGraph` bridge.
- **Section 5 — Version Dictionary, Dynamic Fusion Subgroups & Dynamical Initializable Arrays**:
  - `VersionDictionary.lean`: **Lemma 4** (`O(w)`-word version dictionary with Pătraşcu–Thorup bitset predecessor/successor) and **Corollary 2**.
  - `SidonBitGather.lean`, `SidonBitGatherSearch.lean`, `SidonBitGatherOps.lean`: Sidon bit-gathering multipliers and `O(1)` parallel sketch compression.
  - `FusionMaxNode.lean`, `FusionMaxNodeHelpers.lean`, `FusionMaxNodeInsert.lean`, `FusionMaxNodeOps.lean`: Fredman–Willard dynamic fusion max-node operations (`insert`, `delete`, `getMax`) in `O(1)` Word-RAM time.
  - `DynamicFusionSubgroup.lean`: subgroup index supporting `O(1)` insertion, deletion, and maximum extraction over `Θ(w)` chains.
  - `DynamicArrayCore.lean`, `DynamicBlockState.lean`, `DynamicBlockOps.lean`, `DynamicBlockInv.lean`, `DynamicBlockInitInc.lean`: block-aligned and tail-wrapped dynamical initializable array specifications, state/query APIs, operations, potential function, and `init`/`read`/`increase` proofs.
  - `DynamicBlockBitvec.lean`, `DynamicBlockBvWin.lean`, `DynamicBlockSgOps.lean`, `DynamicBlockSgDelCur.lean`, `DynamicBlockSgDel.lean`, `DynamicBlockSweeps.lean`, `DynamicBlockStepT.lean`, `DynamicBlockAcquire.lean`, `DynamicBlockWriteAux.lean`, `DynamicBlockWrite.lean`: bit-vector/chain transitions, subgroup store invariants, amortized sweeps, and `write` proof.
  - `DynamicBlockClean.lean`, `DynamicBlockPurBase.lean`, `DynamicBlockPurDrain.lean`, `DynamicBlockPurRelink.lean`, `DynamicBlockPurLoop.lean`, `DynamicBlockPurify.lean`: invalid-chain cleanup and `purify` proof.
  - `DynamicBlockDrainAll.lean`, `DynamicBlockFullInit.lean`, `DynamicBlockShrinkCases.lean`, `DynamicBlockShrink.lean`: full-initialization fallback and complete `shrink` proof across all cases.
  - `DynamicInitializableArray.lean`: unified **Theorem 3** assembly (`theorem11_dyn_init_array_impl`, `theorem11_dyn_init_array_worst_case`, `theorem11_dyn_init_array_amortized`, `theorem11_in_place_space`), Section 5.3 formalization-note witnesses, and joint non-vacuity witness.

## Formalization Notes

Three minor statement and algorithmic-prose discrepancies in the compiled source `main.tex` (`arXiv:1803.09675`) were identified and documented with compiling public theorems under standard Lean axioms:

1. **Theorem 2 space bound (`main.tex` L898, `arXiv:1803.09675`)**: The theorem statement prints `$\log_2 \binom{n}{m} + O(n^2/\log^{1-\delta} n)$` with $n$ in the top of the binomial coefficient instead of $n^2$, whereas the preceding analysis (`main.tex` L779, L781, L878, L890) uses $\log_2 \binom{n^2}{m}$. Whenever $m > n$ (which holds for all sufficiently large $n$ since $m = n^2 / \log_2^{1-\delta} n$ with $\delta > 1/2$), $\binom{n}{m} = 0$, so the literal bound is not achievable as an information-theoretic upper bound on $\binom{n^2}{m}$ graphs. We prove this unconditionally in `Papers.arxiv_1803_09675.theorem3_literal_binom_n_m_false` (`SuccinctDenseGraphSpace.lean`) and formalize Theorem 2 with the intended $\log_2 \binom{n^2}{m} + O(n^2/\log_2^{1-\delta} n)$ bound in `theorem3_space_bound`, `theorem3_dynamic_dense_graph_impl`, and `theorem3_dynamic_dense_graph_bound`.
2. **Section 5.3 `read(i)` boundary check direction (`main.tex` L1634–1636, `arXiv:1803.09675`)**: The prose for `read(i)` writes "return `initv` if it returned a boundary that is larger than the block position $B$", inverting the validity direction used in `write(i, x)` (`main.tex` L1653: `M.minbound(v) ≥ B`) and Corollary 2 (`main.tex` L1460: `d(B) ≤ M.minbound(v)`). A chain at block position $B$ is valid precisely when $B < M.\mathrm{minbound}(v)$ (for 0-indexed block counts, or $\le$ for 1-indexed) and invalid when $B \ge M.\mathrm{minbound}(v)$. We record a concrete witness showing this distinction in `Papers.arxiv_1803_09675.read_minbound_direction_note` (`DynamicInitializableArray.lean`) and implement `read(i)` with the intended check matching Corollary 2 and `write(i, x)`.
3. **Section 5.3 `purify` version-$v'$ cleaning and boundary refresh (`main.tex` L1680–1690, `arXiv:1803.09675`)**: The prose for `purify` iterates over versions $v' + 1$ through $v$, cleans invalid chains in those versions, and relinks surviving subgroups into version $v'$, without explicitly mentioning (a) cleaning invalid chains already stored under version $v'$ itself or (b) refreshing the version-$v'$ boundary in $M$ to $N_{\mathrm{new}}$. As witnessed by `Papers.arxiv_1803_09675.purify_vprime_boundary_counterexample` (`DynamicInitializableArray.lean`), omitting the boundary refresh invalidates surviving chains from versions $> v'$ whose positions exceed the old $M[v']$, whereas refreshing $M[v']$ without first cleaning version $v'$ resurrects previously invalidated version-$v'$ chains. Our `purifyState` cleans version $v'$ together with versions $v' + 1 \dots v$ and refreshes $M[v'] := N_{\mathrm{new}}$, preserving both exact chain validity and the $O(1)$ amortized bound of Theorem 3.
