# Compressed Multiple Pattern Matching (`arXiv:1811.01248`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Kosolobov and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the explicit `w`-bit Word-RAM semantics of `Cslib.WordRAM` and the canonical Aho–Corasick semantics of `Cslib.Algorithms.Lean.AhoCorasick`.

## Source & Attribution

- **Title**: *Compressed Multiple Pattern Matching*
- **Author(s)**: Dmitry Kosolobov, Nikita Sivukhin
- **Copyright**: \Copyright{Dmitry Kosolobov and Nikita Sivukhin}
- **Source**: https://arxiv.org/abs/1811.01248 (`arXiv:1811.01248v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every definition, lemma, and theorem of the compiled paper (`main.tex`, Sections 1–5; Appendix A is empirical C++ benchmarking) is proved unconditionally under standard Lean axioms in `namespace Papers.arxiv_1811_01248`, exported via `Papers/arxiv_1811_01248.lean`.

Upstream libraries reused directly:
- **`CslibFrontier.Computability.WordRAM.Basis`** & **`Cslib.Foundations.Data.BitString`**: standard `w`-bit Word-RAM ALU basis (`Cslib.WordRAM.BinOp`) and bitstring carrier (`Cslib.BitString`), wrapped with explicit step-counted bit-arena expressions (`RamExpr`, `evalExpr`) and bounded-scratch streaming programs (`RamStmt`, `ExecStmt`) in `WordRAMModel.lean`.
- **`CslibFrontier.Algorithms.Lean.AhoCorasick.Basic`**: canonical Aho–Corasick trie-node (`IsNode`), failure-link (`failure`), output (`output`), longest-node-suffix (`longestNodeSuffix`), and pattern-occurrence (`occurrences`) specifications in `Cslib.Algorithms.Lean.AhoCorasick`.
- **`Mathlib`**: real logarithms (`Real.logb`), binomial/combinatorial bounds, `Finset` cardinality, `Fintype`, and list/order APIs.

## Main Results & Module Map

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1811_01248.*`) | Module |
| :--- | :--- | :--- |
| Empirical entropy `H_0`, `H_k` & monotonicity (`main.tex:97, 106`) | `zeroOrderEntropy`, `kthOrderEntropy`, `zeroOrderEntropy_le_logb_card`, `kthOrderEntropy_antitone` | `Entropy.lean` |
| **Lemma 1** (`lemma:entropies`, `main.tex:99-101`) | `lemma_entropies` | `Entropy.lean` |
| **Lemma 5** (`lemma:fixed_length`, `main.tex:211-215`) | `lemma_fixed_length` | `Entropy.lean` |
| XBW numbering `num`, `istr`, `B`, `B_c` (`main.tex:167-170`) | `num`, `istr`, `bitArrayChar`, `bitArrayB`, `partialRank1_bitArrayB_eq_num`, `select1_bitArrayB_eq_parent_edge` | `TrieXBW.lean` |
| Trie entropy `H_k(T)`, Hon et al. `H_k^*` comparison & refined bound (`main.tex:108, 201-205`) | `trieEntropy`, `trieEntropy_antitone`, `trieEntropy_le_logb`, `honTrieEntropy_gt_logb_witness`, `refined_hon_boosting_bound` | `TrieEntropyAndTrees.lean` |
| Failure & report DFS-numbered trees (`main.tex:178, 185`) | `RootedTreeDFS`, `failureTree`, `reportTree`, `reportTree_internalVertices_card_le` | `TrieEntropyAndTrees.lean` |
| **Lemma 2** (`lemma:rrr`, `main.tex:171-174`) | `lemma_rrr_explicit`, `lemma_rrr`, `rrrSelectExpr`, `rrrPartialRankExpr`, `rrrAccessExpr` | `SuccinctBitVector.lean` (with 15 supporting modules) |
| **Lemma 3** (`lemma:succinct_tree`, `main.tex:180-183`) | `lemma_succinct_tree_explicit`, `lemma_succinct_tree`, `treeParentExpr` | `SuccinctTree.lean` (with 6 supporting modules) |
| **Lemma 4** disproof & sharp constant-2 repair (`lemma:ultra_succinct_tree`, `main.tex:187-190`) | `lemma_ultra_succinct_tree_literal_disproof`, `caterpillarTree_nonvacuous_witness`, `lemma_ultra_succinct_tree_repaired`, `ultraTreeParentExpr` | `SuccinctTreeDisproof.lean`, `InducedSubtree.lean`, `SuccinctTreeUltra.lean` |
| **Lemma 6** (`lemma:compression_boosting`, `main.tex:219-241`) | `lemma_compression_boosting_explicit`, `lemma_compression_boosting`, `cbSelectExpr`, `cbPartialRankExpr` | `CompressionBoosting.lean` (with `CompressionBoosting{Blocks,Math,Enc}.lean`) |
| **Lemma 7** (`lemma:kdense_aho`, `main.tex:252-304`) | `IsTDense`, `exists_tDense_subset`, `kdenseAhoStmt`, `lemma_kdense_aho_explicit`, `lemma_kdense_aho` | `KDenseAhoSpec.lean`, `KDenseAhoStmt.lean`, `KDenseAhoBacktrack.lean`, `KDenseAho.lean` |
| **Lemma 8** (`lemma:tree_compression`, `main.tex:308-311`) | `lemma_tree_compression_explicit`, `lemma_tree_compression`, `treeCompMemExpr`, `treeCompParentExpr` | `TreeCompression.lean` |
| Fuss–Catalan worst-case lower bound (`main.tex:349`) | `trieLowerBound`, `trie_count_lower_bound`, `trie_mpm_space_lower_bound` | `TrieLowerBound.lean` |
| **Theorem 1** (`theorem:compact_tree`, `main.tex:337-344`) | `ahoCompactStmt`, `theorem_compact_tree`, `theorem_compact_tree_of_two_mul_le` | `MainTheoremsEnc.lean`, `MainTheorems.lean` |
| **Theorem 2** (`theorem:main_theorem2`, `main.tex:352-358`) | `ahoOptimalStmt`, `theorem_main_theorem2`, `theorem_main_theorem2_unconditional` | `MainTheoremsEnc.lean`, `MainTheorems.lean` |
| Joint non-vacuity witnesses (`main.tex:160, 337-358`) | `fig1Dict`, `fig1Dict_witness`, `theorem_compact_tree_nonvacuous_witness`, `theorem_main_theorem2_nonvacuous_witness` | `MainTheorems.lean` |

## Formalization Notes

### Lemma 4 (`lemma:ultra_succinct_tree`, `main.tex:187-190`, `arXiv:1811.01248`)

Lemma 4 of `arXiv:1811.01248` (`main.tex:187-190`, citing Jansson–Sadakane–Sung) states that every DFS-numbered rooted ordered tree with $m$ edges and $d$ internal vertices can be encoded in $d \log_2(m / d) + O(d) + o(m)$ bits with $O(1)$-time `parent(v)` queries.

- **Information-theoretic lower bound (`Papers.arxiv_1811_01248.lemma_ultra_succinct_tree_literal_disproof`)**: For every $2 \le d \le m$, distributing $m - d$ leaves across the $2d - 1$ pre-/post-order leaf-attachment slots around a spine of $d$ internal vertices yields an injective family of at least $\binom{m + d - 2}{2d - 2}$ distinct DFS-numbered trees (`Papers.arxiv_1811_01248.card_trees_internal_ge_choose`, witnessed at $m = 10, d = 3$ with $\ge 330$ trees by `Papers.arxiv_1811_01248.caterpillarTree_nonvacuous_witness`). By pigeonhole counting, any injective encoding of all DFS-numbered trees with $m$ edges and $d$ internal vertices requires at least $(2d - 2)\log_2(m / (2d)) = 2d \log_2(m/d) - O(d)$ bits, refuting the literal leading constant `1` unconditionally under standard Lean axioms.
- **Sharp constant-2 repair (`Papers.arxiv_1811_01248.lemma_ultra_succinct_tree_repaired`)**: Using a return-vertex skeleton $S$ of size $d \le |S| \le 2d - 1$ (`ultraSkeleton`), an indicator bitvector encoded via dense RRR, a 1-bit internal-vertex flag array, and the succinct `2|S| + o(|S|)`-bit encoding of `inducedSubtree T S`, every DFS-numbered tree with $m \ge 1$ edges and $d$ internal vertices is encoded in $2d \log_2(m/d) + O(d) + o(m)$ bits with $O(1)$ Word-RAM `parent(v)` queries (`ultraTreeParentExpr`).
- **Downstream impact (none)**: Every downstream use in `arXiv:1811.01248` is unaffected: the report-link tree (`main.tex:185`) still consumes $O(d \log(m/d)) + o(m)$ bits, Lemma 8 (`main.tex:308-311`, `lemma_tree_compression`) achieves the exact stated $2|W| \log_2((m+1)/|W|) + O(|W|) + o(m)$ bits via the direct skeleton construction (`treeCompSkeleton`), and Theorems 1 and 2 hold in full.

## Model & Scope Notes

- **Self-delimiting Word-RAM header width in Lemma 2 & Theorem 2**: Because a single closed Word-RAM program operates uniformly across arbitrary universe lengths $n$ without baking $n$ into the program syntax, `lemma_rrr` carries the standard self-delimiting header term $O(\log_2 \log_2 n)$, which is $o(m)$ whenever $\log_2 \log_2 n = o(m)$ (in particular, whenever $\sigma \le 2^m$ in `theorem_main_theorem2`). For completely unrestricted $\sigma \ge 2$, `theorem_main_theorem2_unconditional` gives the explicit $L(\sigma, m) + \varepsilon m + 120 \log_2(\log_2(\sigma + 16) + 4)$ bound.
- **Algorithm 1 line 11 cursor (`main.tex:286`)**: Inside the backtracking loop `while p ∉ W`, Algorithm 1 writes `parent_edge(v)` where the accompanying proof (`main.tex:295-303`) steps along the cursor `p` (`parent_edge(p)`). The Word-RAM implementation `ahoBacktrackStmt` follows the proof's cursor `p`.
- **Edge guard `d = m` in Theorem 1**: When $d = m$, $\log_2(m / d) = 0$ whereas the pattern flag array still requires $\Omega(d)$ bits. `theorem_compact_tree` states the universally valid $O(d \log_2(2m / d) + d)$ term for all $D$, and `theorem_compact_tree_of_two_mul_le` derives the literal $O(d \log_2(m / d))$ bound whenever $2d \le m$.
