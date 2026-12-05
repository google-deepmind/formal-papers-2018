# Quantum Sketching Protocols for Hamming Distance and Beyond (`arXiv:1810.12808`)

Lean 4 (`v4.36.0`) formalization of João F. Doriguello and Ashley Montanaro, *Quantum sketching protocols for Hamming distance and beyond* (`arXiv:1810.12808`, DOI `10.1103/PhysRevA.99.062331`).

All sound results of the paper — including Theorems 1–4, Theorem 6, Protocols 1–2, Lemmas 1–9 (with Lemma 2 repaired for `d = 1`), the Section 4 total-variation and rescaled-vector corollaries, the Section 4 `Ω(k)` lower bound, and all cited external literature theorems (Yao's estimation bound, Johnson–Lindenstrauss, the Assouad–Deza / Chepoi scale-embedding theorem for `ℓ₁`-graphs, and Zhang's `Q¹(GT_m) = Θ(m)` bound) — are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. The Appendix converse characterization claims (the `ℓ₁`-graph characterization theorem, Lemma 10, and Lemma 11) are formally refuted under standard Lean axioms by `K_{2,3} + (2, 3)` on `Fin 5`; no downstream theorem depends on them.

## Source & Attribution

- **Title**: *Quantum sketching protocols for Hamming distance and beyond*
- **Author(s)**: João F. Doriguello, Ashley Montanaro
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1810.12808 (`arXiv:1810.12808`); DOI: https://doi.org/10.1103/PhysRevA.99.062331
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three Appendix converse characterization claims in `main.tex` (`arXiv:1810.12808`) are false as stated and are formally disproved under standard Lean axioms on genuine `SimpleGraph` carriers satisfying all standing hypotheses (`G` finite and connected), witnessed by `Papers.arxiv_1810_12808.counterexampleGraph` (`K_{2,3} + (2, 3)` on `Fin 5`, with standing-hypothesis non-vacuity verified in `Papers.arxiv_1810_12808.witness_counterexampleGraph_nonvacuous`):

- **`ℓ₁`-graph characterization theorem (`main.tex:314-317, 483`, `arXiv:1810.12808`)** — claims a connected graph `G` is an `ℓ₁`-graph if and only if every edge half-space `G(a | b)` is convex: disproved by `Papers.arxiv_1810_12808.refute_l1Graph_characterization`.
- **Lemma 10 (`main.tex:538-543`, `arXiv:1810.12808`)** — claims that convexity of every edge half-space `G(a | b)` implies convexity of every edge half-space `G^{(k)}(a' | b')` in the `k`-rescaled graph `G^{(k)}`: disproved by `Papers.arxiv_1810_12808.refute_rescaled_closerSet_convex`.
- **Lemma 11 (`main.tex:546-548`, `arXiv:1810.12808`)** — claims that convexity of every edge half-space `G(a | b)` implies `G` is an `ℓ₁`-graph: disproved by `Papers.arxiv_1810_12808.refute_l1Graph_converse`.

Downstream results not formalized (depend on refuted results): None. Theorem 2 depends only on the Assouad–Deza / Chepoi scale-embedding characterization (`Papers.arxiv_1810_12808.isL1Graph_iff_exists_scaleEmbedding_hypercube`), not on the `ℓ₁`-graph characterization theorem, Lemma 10, or Lemma 11.

## Formalization Notes

1. **Lemma 2 (`main.tex:194-215`, `arXiv:1810.12808`) — sparse `𝔽₂`-matrix entry probability at `d = 1`**:
   In the source text, each entry of the random `N × n` matrix `A` over `𝔽₂` is set to `1` independently with probability `p = 1 / (2d)`. For a vector `z` of Hamming weight `w ≥ 1`, the exact parity probability is `Pr[(Az)_i = 1] = (1 - (1 - 2p)^w) / 2 = (1 - (1 - 1/d)^w) / 2` rather than `(1 - (1 - 1/(2d))^w) / 2`. At `d = 1` (`p = 1/2`), `1 - 2p = 0`, so `Pr[(Az)_i = 1] = 1/2` identically for every nonzero `z`, leaving no separation between `|z| = 1` and `|z| ≥ 1 + ε`; this is formalized in `Papers.arxiv_1810_12808.lemma2_literal_counterexample_d_eq_one`. Setting `p = 1 / (4d)` yields `1 - 2p = 1 - 1/(2d)` and recovers the exact `δ₁ = (1 - (1 - 1/(2d))^d) / 2` and `δ₂ = (1 - (1 - 1/(2d))^{(1+ε)d}) / 2` separation formulas for all `d ≥ 1` (`Papers.arxiv_1810_12808.lemma2_upper_tail`, `lemma2_lower_tail`, `exists_sparseF2Matrix`). For `d ≥ 2`, the literal parameter `p = 1 / (2d)` also gives strict separation (`Papers.arxiv_1810_12808.lemma2_literal_prob_d_ge_two`). All downstream results (Protocol 1, Theorems 1, 2, and 4) hold unconditionally with this repair.

2. **Appendix characterization (`ℓ₁`-graph characterization theorem, `main.tex:314-317, 483`; Lemma 10, `main.tex:538-543`; Lemma 11, `main.tex:546-548`, `arXiv:1810.12808`)**:
   The forward direction of the `ℓ₁`-graph characterization theorem (Lemma 6, `Papers.arxiv_1810_12808.lemma6_closerSet_convex_of_isL1Graph`) and the auxiliary rescaling/pendant results (Lemmas 7, 8, and 9) are valid and proved in `AppendixGraphs.lean`. However, convexity of all edge half-spaces `G(a | b)` does not suffice for `G` to be an `ℓ₁`-graph, nor is it preserved by `k`-rescaling: on `K_{2,3} + (2, 3)` (`counterexampleGraph`, whose standing-hypothesis non-vacuity is verified by `Papers.arxiv_1810_12808.witness_counterexampleGraph_nonvacuous`), every half-space `G(a | b)` is a clique and hence convex (`counterexampleGraph_all_closerSet_convex`), yet the graph metric violates the 5-gonal inequality satisfied by all `ℓ₁`-metrics (`7 > 6`, proved via `pentagonal_ineq_real` and `counterexampleGraph_not_isL1Graph`, yielding `Papers.arxiv_1810_12808.refute_l1Graph_characterization` and `Papers.arxiv_1810_12808.refute_l1Graph_converse`), and in its 2-rescaling the half-space of vertex `0` against the midpoint of edge `{0, 2}` contains vertices `3` and `4` but omits vertex `1` on the shortest path `3 - 1 - 4` (`Papers.arxiv_1810_12808.refute_rescaled_closerSet_convex`).

3. **Additional proof details completed during formalization**:
   - **Lemma 4 (`main.tex:331-364`)**: The source proof assumes `⟨u | v⟩ ≥ 0` when writing the multiplicative step; our formalization `Papers.arxiv_1810_12808.lemma4_jl_inner_product` proves the bound `|⟨ũ | ṽ⟩ - ⟨u | v⟩| ≤ 4ε` for arbitrary real unit vectors (including negative inner products) directly from polarization of the Johnson–Lindenstrauss norm bounds.
   - **Lemma 5 (`main.tex:413-432`)**: Because `MOD_ε` returns a real estimate `z₀` while Bob's second query requires an integer vertex index, our reduction `Papers.arxiv_1810_12808.lemma5_gt_le_mod` rounds Bob's second input to `y + ⌊z₀ + 1/2⌋` (embedding `m`-bit inputs into `(m + 2)`-bit inputs so `y + ⌊z₀ + 1/2⌋ < 2^{m+2}`) and boosts error from `1/3` to `1/6` via an explicit 35-copy order-statistic median (`oneWay_boost_to_one_sixth`).
   - **Unconditional proofs of cited results**: Rather than assuming external pillars, Yao's Lemma 1 (`lemma1_yao_hamming_estimation`), Johnson–Lindenstrauss (`lemma3_johnson_lindenstrauss`), the Assouad–Deza / Chepoi scale-embedding theorem (`isL1Graph_iff_exists_scaleEmbedding_hypercube`), and Zhang's `Q¹(GT_m) = Θ(m)` bound (`oneWayQuantumCC_greaterThan_ge`, via Nayak–Holevo binary splitting and Fano's inequality) are proved directly from `Mathlib`, `PaperLib`, and `CslibFrontier`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1810_12808.lean](Papers/arxiv_1810_12808/) | Public umbrella exporting all 9 submodules |
| [Defs.lean](Papers/arxiv_1810_12808/Defs.lean) | `QuantumSMPProtocol`, `OneWayQuantumProtocol`, `oneWayQuantumCC`, problem relations (`HamApprox`, `GraphDistApprox`, `ModApprox`, `GreaterThanRel`, `L1VecApprox`), and graph predicates (`ScaleEmbedding`, `IsPartialCube`, `IsL1Graph`, `IsGraphConvex`, `closerSet`) |
| [SparseCode.lean](Papers/arxiv_1810_12808/SparseCode.lean) | Sparse `𝔽₂` linear codes, `lemma2_literal_counterexample_d_eq_one`, repaired Lemma 2 (`lemma2_upper_tail`, `lemma2_lower_tail`, `exists_sparseF2Matrix`), and `d ≥ 2` companion |
| [SwapTest.lean](Papers/arxiv_1810_12808/SwapTest.lean) | Hamming states (`hammingState`), SWAP-test POVM, iterated SWAP-test SMP protocols, Lemma 1 (`lemma1_yao_hamming_estimation`), Lemmas 3–4 (`lemma3_johnson_lindenstrauss`, `lemma4_jl_inner_product`), equality fingerprinting |
| [HammingProtocol.lean](Papers/arxiv_1810_12808/HammingProtocol.lean) | Geometric threshold grid, Protocol 1 (`hammingThreshold_smp`), Theorem 1 (`thm_main`), unary embedding (`unaryEncodeVec`), Theorem 4 (`thm_l1vectors`), `cor_tv_distance`, `cor_l1vectors_rescaled` |
| [L1Graphs.lean](Papers/arxiv_1810_12808/L1Graphs.lean) | Chepoi / Assouad–Deza theorem (`isL1Graph_iff_exists_scaleEmbedding_hypercube`), Protocol 2 (`l1GraphThreshold_smp`), Theorem 2 (`thm_l1graph`) |
| [AppendixGraphs.lean](Papers/arxiv_1810_12808/AppendixGraphs.lean) | Sound Appendix results: Lemma 6 (`lemma6_closerSet_convex_of_isL1Graph`), `rescaledGraph`, `edgeAddedVertices`, `addPendant`, Lemma 7 (`lemma7_rescaledGraph_isBipartite`), Lemma 8 (`lemma8_isGraphConvex_addPendant`), Lemma 9 (`lemma9_isGraphConvex_iff_rescaled`) |
| [AppendixRefutations.lean](Papers/arxiv_1810_12808/AppendixRefutations.lean) | `counterexampleGraph` (`K_{2,3} + (2, 3)`), `pentagonal_ineq_real`, Appendix refutations (`refute_l1Graph_characterization`, `refute_l1Graph_converse`, `refute_rescaled_closerSet_convex`) |
| [LowerBound.lean](Papers/arxiv_1810_12808/LowerBound.lean) | Adaptive one-way composition, Holevo–Fano proof of `Q¹(GT_m) = Θ(m)`, 35-copy median boosting, Lemma 5 (`lemma5_gt_le_mod`, `lemma5_gt_le_mod_same_size`), Theorems 3 & 6 (`thm_lb`, `thm_lb_smp`), Section 4 `Ω(k)` lower bound (`l1Vec_dim_one_lower_bound`) |
| [Witnesses.lean](Papers/arxiv_1810_12808/Witnesses.lean) | Concrete non-degenerate joint-hypothesis inhabitation witnesses for all headline theorems, lemmas, and Appendix refutations |

## Source-to-Lean Index

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1810_12808.*`) | Status |
| :--- | :--- | :--- |
| Theorem 1 (L86–89) | `thm_main` | Proved |
| Theorem 2 (L103–106) | `thm_l1graph` | Proved |
| Theorem 3 / Theorem 6 (L110–113, 438–443) | `thm_lb`, `thm_lb_smp` | Proved |
| Theorem 4 (L119–122, 448–458) | `thm_l1vectors`, `cor_tv_distance`, `cor_l1vectors_rescaled` | Proved |
| Definition 1 (Hamming state `\|h_x⟩`, L158–164) | `hammingState`, `inner_hammingState` | Proved |
| Lemma 1 (Yao, L166–184) | `lemma1_yao_hamming_estimation` | Proved |
| Lemma 2 (L194–215) | `lemma2_upper_tail`, `lemma2_lower_tail`, `exists_sparseF2Matrix`, `lemma2_literal_counterexample_d_eq_one`, `lemma2_literal_prob_d_ge_two` | Repaired (`p = 1/(4d)`) with counterexample at `d = 1` |
| Protocol 1 (L251–285) | `hammingThreshold_smp`, `gridProtocol_solves` | Proved |
| Definitions 2–3 (`ScaleEmbedding`, `IsPartialCube`, `IsL1Graph`, `IsGraphConvex`, L300–311) | `ScaleEmbedding`, `IsPartialCube`, `IsL1Graph`, `IsGraphConvex`, `closerSet`, `isL1Graph_iff_exists_scaleEmbedding_hypercube` | Proved |
| `ℓ₁`-graph characterization theorem (L314–317, 483) | `refute_l1Graph_characterization` (forward: `lemma6_closerSet_convex_of_isL1Graph`) | Refuted |
| Lemma 3 (Johnson–Lindenstrauss, L321–329) | `lemma3_johnson_lindenstrauss` | Proved |
| Lemma 4 (JL inner product, L331–364) | `lemma4_jl_inner_product`, `perturbed_swapTest_tail` | Proved |
| Protocol 2 (`ℓ₁`-graph SMP protocol, L377–391) | `l1GraphThreshold_smp`, `thm_l1graph` | Proved |
| Lemma 5 (L413–432) | `lemma5_gt_le_mod`, `lemma5_gt_le_mod_same_size`, `oneWayQuantumCC_greaterThan_ge` | Proved |
| Section 4 `Ω(k)` lower bound (L457) | `l1Vec_dim_one_lower_bound` | Proved |
| Lemma 6 (L489–497) | `lemma6_closerSet_convex_of_isL1Graph` | Proved |
| Appendix Definitions (`G^{(k)}`, `G ⊕ (v, v')`, `V^{(k)}(u, v)`, L500–509) | `rescaledGraph`, `addPendant`, `edgeAddedVertices`, `mem_edgeAddedVertices_iff` | Proved |
| Lemma 7 (L512–518) | `lemma7_rescaledGraph_isBipartite` | Proved |
| Lemma 8 (L519–525) | `lemma8_isGraphConvex_addPendant` | Proved |
| Lemma 9 (L526–536) | `lemma9_isGraphConvex_iff_rescaled` | Proved |
| Lemma 10 (L538–543) | `refute_rescaled_closerSet_convex` | Refuted |
| Lemma 11 (L546–548) | `refute_l1Graph_converse` | Refuted |
