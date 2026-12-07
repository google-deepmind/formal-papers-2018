# Round Elimination in Exact Communication Complexity (`arXiv:1812.09290`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all 39 compiled mathematical results in *Round elimination in exact communication complexity* by Jop Briët, Harry Buhrman, Debbie Leung, Teresa Piovesan, and Florian Speelman (`arXiv:1812.09290`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom/megatheorem axioms.

## Source & Attribution

- **Title**: *Round elimination in exact communication complexity*
- **Author(s)**: Jop Briët, Harry Buhrman, Debbie Leung, Teresa Piovesan, Florian Speelman
- **Copyright**: Copyright © 2018 Jop Briët, Harry Buhrman, Debbie Leung, Teresa Piovesan, Florian Speelman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.09290 (`arXiv:1812.09290v1`); DOI: https://doi.org/10.4230/LIPIcs.TQC.2015.206; LIPIcs-Leibniz International Proceedings in Informatics, Volume 44, Schloss Dagstuhl-Leibniz-Zentrum fuer Informatik, 2015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Papers.arxiv_1812_09290.GKOrthogonalRankSuperPolyConjecture` (Conjecture 1.8, $\xi(G_{\mathcal{K}}) \ge n^{\omega(1)}$, assumed explicitly as a binder in `Papers.arxiv_1812_09290.oneRoundQuantumCC_kListFamily_superlog_of_conjecture`).

## Upstream Library Reuse

This formalization builds directly on canonical `Mathlib`, `TauCeti`, `Cslib`, `CslibFrontier`, and `PaperLib` carriers and theorems:

- **Classical & Quantum Communication (`Cslib`, `CslibFrontier`)**: `Cslib.Communication.Protocol`, `Cslib.Quantum.{POVM, IsDensityMatrix, partialTraceLeft, partialTraceRight, pureState, vonNeumannEntropy, holevoInformation, mutualInfo_measureDensity_le_holevoInformation}`, `Cslib.Probability.PMF.{mutualInfo, entropy, uniformOfFinset, entropy_uniformOfFinset, bind_congr_on_support}`.
- **Graph Theory & Complexity (`Mathlib`, `CslibFrontier`)**: `SimpleGraph.{Coloring, Colorable, chromaticNumber, cliqueNum, IsClique}`, `SimpleGraph.lovaszTheta`, `CslibFrontier.Computability.Complexity.Problems.ThreeColoring.ThreeColoring_npHard`, `CslibFrontier.Computability.Complexity.PolyTime.binary_pair`, `Matrix.PosSemidef.trace_mul_nonneg`.
- **Coding Theory & Spectral Analysis (`TauCeti`, `PaperLib`)**: `TauCeti.{hammingBallVolume, hammingSphereVolume, hammingBallVolume_le_rpow_qaryEntropyBase}`, `PaperLib.InformationTheory.Coding.LinearProgrammingBound.{RealKrawtchouk, TridiagonalPerron}`.

## Module Structure

All declarations live in `namespace Papers.arxiv_1812_09290` and are re-exported from `Papers/arxiv_1812_09290/Umbrella.lean`:

| Module | Scope |
| --- | --- |
| `Defs.lean` | Orthogonal rank `ξ(G)`, Hamming distance graph `H(n, d)`, `G_K`, list graphs `G_L`, `K`-list family, binary entropy `H(p)`, classical communication protocols |
| `QuantumDefs.lean` | Interactive two-party exact quantum communication protocols (`QuantumProtocol`, `QuantumProtocol.Scheme`), `oneRoundQuantumCC`, `rRoundQuantumCC`, `quantumCC` |
| `OrthogonalRankHardness.lean` | Appendix A: Peeters' NP-hardness of `ξ(G) ≤ 3` (Lemma A.2) and suspension reduction to `ξ(G) ≤ k` for all `k ≥ 3` (Theorem A.1) |
| `LovaszTheta.lean` | Lovász `ϑ` primal/dual SDP strong duality, Schrijver `ϑ'`, `ϑ(Gᶜ) ≤ ξ(G)` (Lemma 3.4), Hoffman/Lovász ratio bound (Lemma 3.6), `ϑ(H(n,d)ᶜ)` (Lemma 3.5) |
| `QuantumOneRound.lean` | Orthogonality Lemma (Lemma 2.1), exact one-round quantum complexity of Promise Equality (Theorem 3.2) and List (Lemma 4.4) |
| `QuantumProtocols.lean` | Appendix B: Yao–Kremer decomposition (Lemma B.2), Kremer's theorem (Theorem 1.1 / Theorem B.1), interactive Holevo bound & multi-round quantum list lower bound (Lemma 4.5) |
| `BinaryEntropyBounds.lean` | Appendix D: quadratic lower bound on binary entropy (Lemma D.2) and strict sum inequality (Lemma D.1) |
| `KrawtchoukAndEntropy.lean` | Section 3.2: binary Krawtchouk polynomials, orthogonality, Levenshtein's theorem (Theorem 3.8), smallest-root bound (Corollary 3.9), `λ_min(H(n, d))` (Lemma 3.7), linear one-round quantum lower bound (Theorem 3.3) |
| `OrthogonalRankGK.lean` | Appendix E: `ξ(G_K)` upper bound (Proposition E.1), Kleitman's diametric theorem (Theorem E.2 + boundary counterexample), linear lower bound (Proposition E.3), `ϑ'(G_Kᶜ) ≤ 2 n` (Proposition E.4) |
| `PromiseEqualityGroverCore.lean` | Section 3.1, 3.2.2, Appendix C (part 1): classical Promise Equality (Lemma 3.1), distributed exact Grover primitives, two-round protocols for `d = n / 4` (Theorem 3.10) and `n / 4 < d < n / 2` (Theorem C.1) |
| `PromiseEquality.lean` | Section 3.3, Appendix C (part 2), headline separation: multi-round exact Grover for `d < n / 4` (Theorem C.2), near-`n / 2` upper bound (Lemma 3.11), exponential one- vs. two-round separation (Theorem 1.2) |
| `ListProblemClassical.lean` | Section 1.2 & 4.1 (part 1): Orlitsky's lower bound (Theorem 1.3) and two-round protocol (Theorem 1.4), Naor–Orlitsky–Shor four-round protocol (Theorem 1.5) |
| `CoverFreeListLower.lean` | Section 4.1 (part 2) & headline classical list separation: `r`-cover-free families (Definition 4.2), D'yachkov–Rykov lower bound (Theorem 4.3 + counterexample), `k`-subset list lower bound (Theorem 4.1 + counterexample), exponential classical separation (Theorem 1.6) |
| `ListProblemQuantum.lean` | Section 1.2, 4.3, 4.4 (part 1): two-round quantum protocol for `K`-list (Theorem 1.7), `GKOrthogonalRankSuperPolyConjecture` implication (Conjecture 1.8), two-round entanglement-assisted protocol (Lemma 4.6) |
| `ListProblemNonSignaling.lean` | Section 4.4 (part 2): non-signaling correlation boxes and optimal one-round non-signaling list protocol (`⌈log₂ ω(L)⌉` bits, Lemma 4.7) |

## Statement Mapping (All 39 Compiled Source Items)

| Source Item (`RoundChromatic-arXiv.tex`) | Lean Declaration (`Papers.arxiv_1812_09290.*`) |
| --- | --- |
| Theorem 1.1 (Kremer, §1 & Theorem B.1, App. B) | `kremer_theorem` |
| Theorem 1.2 (§1.1) | `theorem_promise_general` |
| Theorem 1.3 (Orlitsky, §1.2) | `classicalCC_list_lower_bound` |
| Theorem 1.4 (Orlitsky, §1.2) | `twoRoundClassicalCC_list_upper_bound` |
| Theorem 1.5 (Naor–Orlitsky–Shor, §1.2) | `fourRoundClassicalCC_list_upper_bound` |
| Theorem 1.6 (§1.2) | `theorem_list_general` |
| Theorem 1.7 (§1.2 & §4.3) | `exists_twoRound_quantum_kListFamily`, `twoRoundQuantumCC_kListFamily_le` |
| Conjecture 1.8 (§1.2) | `GKOrthogonalRankSuperPolyConjecture`, `oneRoundQuantumCC_kListFamily_superlog_of_conjecture` |
| Lemma 2.1 (Orthogonality Lemma, §2) | `orthogonality_lemma`, `orthogonality_lemma_pure` |
| Lemma 3.1 (§3.1) | `classicalCC_promiseEq_eq_oneRound`, `oneRoundClassicalCC_promiseEq` |
| Theorem 3.2 (de Wolf, §3.1) | `oneRoundQuantumCC_promiseEq` |
| Theorem 3.3 (§3.2.1) | `logb_orthogonalRank_hammingDistGraph_ge`, `oneRoundQuantumCC_hammingDistGraph_quarter_linear` |
| Lemma 3.4 (§3.2.1) | `lovaszTheta_compl_le_orthogonalRank` |
| Lemma 3.5 (§3.2.1) | `lovaszTheta_compl_hammingDistGraph` |
| Lemma 3.6 (Lovász, §3.2.1) | `lovaszTheta_compl_of_vertex_edge_transitive` |
| Lemma 3.7 (§3.2.1) | `hammingDistGraph_minAdjEigenvalue_bound` |
| Theorem 3.8 (Levenshtein, §3.2.1) | `levenshtein_krawtchouk_roots` |
| Corollary 3.9 (§3.2.1) | `krawtchouk_smallest_root_mem_Icc` |
| Theorem 3.10 (§3.2.2) | `twoRoundQuantumCC_hammingDistGraph_quarter` |
| Lemma 3.11 (§3.3) | `oneRoundQuantumCC_hammingDistGraph_near_half` |
| Theorem 4.1 (§4.1) | `classicalCC_kSubsetList_lower` (see Formalization Notes) |
| Definition 4.2 (`r`-cover-free, §4.1) | `IsRCoverFree` |
| Theorem 4.3 (D'yachkov–Rykov, §4.1) | `coverFree_groundSet_lower` (see Formalization Notes) |
| Lemma 4.4 (§4.2) | `oneRoundQuantumCC_list` |
| Lemma 4.5 (§4.2) | `quantumCC_list_lower_bound` |
| Lemma 4.6 (§4.4) | `exists_entangled_twoRound_kListFamily` |
| Lemma 4.7 (Non-signaling list, §4.4) | `oneRoundNSCC_list` |
| Theorem A.1 (App. A) | `orthogonalRankLe_npHard` |
| Lemma A.2 (Peeters, App. A) | `orthogonalRankLe_three_npHard` |
| Lemma B.2 (Yao–Kremer, App. B) | `yao_kremer_decomposition` |
| Theorem C.1 (App. C) | `twoRoundQuantumCC_hammingDistGraph_gt_quarter` |
| Theorem C.2 (App. C) | `rRoundQuantumCC_hammingDistGraph_lt_quarter` |
| Lemma D.1 (App. D) | `binEntropyBits_add_gt_one` |
| Lemma D.2 (App. D) | `one_sub_sq_le_binEntropyBits`, `binEntropyBits_eq_one_sub_sq_iff` |
| Proposition E.1 (App. E) | `orthogonalRank_gkGraph_le`, `orthogonalRank_gkGraph_le_two_pow_half` |
| Theorem E.2 (Kleitman, App. E) | `kleitman_diameter_bound`, `kleitman_diameter_bound_general` (see Formalization Notes) |
| Proposition E.3 (App. E) | `orthogonalRank_gkGraph_linear_lower` |
| Proposition E.4 (App. E) | `schrijverTheta_compl_gkGraph_le` |

## Formalization Notes

Three boundary conditions in `arXiv:1812.09290` admit small-parameter counterexamples under the stated hypotheses; in each case we prove both a compiling counterexample on standard Lean axioms and the sharp repaired theorem (together with all downstream results, which all lie well inside the repaired regime):

1. **D'yachkov–Rykov cover-free bound (Theorem 4.3, `RoundChromatic-arXiv.tex:882-891`, `arXiv:1812.09290`)**: The stated condition $N \ge r + 1$ with an absolute constant $c > 0$ fails at the boundary $N = r + 1$: taking all $r + 1$ singletons in a ground set of size $m = r + 1$ yields an $r$-cover-free family where $m / ((r^2 / \log_2 r) \log_2 N) \to 0$ as $r \to \infty$ (proved in `Papers.arxiv_1812_09290.coverFree_boundary_counterexample`). Under the standard regime $N \ge r^2$ (matching the asymptotic regime used for Theorem 1.6), the full bound $m \ge c \cdot (r^2 / \log_2 r) \log_2 N$ holds and is proved in `Papers.arxiv_1812_09290.coverFree_groundSet_lower`.
2. **Classical lower bound for $\binom{[N]}{k}$-LIST (Theorem 4.1, `RoundChromatic-arXiv.tex:862-867`, `arXiv:1812.09290`)**: The stated condition $2 \le k \le N$ fails at $N = k$: when $N = k$, $\binom{[N]}{k}$ has only a single list $[N]$, so Bob already knows $L$ and Alice sends $x$ in $\lceil \log_2 k \rceil$ bits, contradicting $\Omega((k^2 / \log_2 k) \log_2 N)$ as $k \to \infty$ (proved in `Papers.arxiv_1812_09290.list_boundary_counterexample`). Under the repaired hypothesis $k \ge 3$ and $N \ge (k - 1)^2$, the sharp bound holds and is proved in `Papers.arxiv_1812_09290.classicalCC_kSubsetList_lower`, which implies `Papers.arxiv_1812_09290.theorem_list_general` verbatim.
3. **Kleitman's binary diametric theorem (Theorem E.2, `RoundChromatic-arXiv.tex:1575-1582`, `arXiv:1812.09290`)**: The stated boundary $r \le n / 2$ fails when $n$ is even and $r = n / 2$: for $n = 2, r = 1$, the full hypercube $A = \{0,1\}^2$ has diameter $2 = 2r$ and cardinality $4 > 3 = \sum_{k=0}^1 \binom{2}{k}$ (proved in `Papers.arxiv_1812_09290.kleitman_boundary_counterexample`). Under the sharp strict inequality $2r < n$, Kleitman's exact theorem $|A| \le \sum_{k=0}^r \binom{n}{k} \le 2^{n H(r/n)}$ holds and is proved in `Papers.arxiv_1812_09290.kleitman_diameter_bound` (together with the general odd/even diameter version `Papers.arxiv_1812_09290.kleitman_diameter_bound_general`), which yields `Papers.arxiv_1812_09290.orthogonalRank_gkGraph_linear_lower` (Proposition E.3).

Additionally, `Papers.arxiv_1812_09290.schrijverTheta_compl_gkGraph_le` (Proposition E.4) assumes `Even n` in accordance with the standing convention for $\mathcal{K} = \mathcal{L}_{n/2} \cup \cdots \cup \mathcal{L}_n$ (`RoundChromatic-arXiv.tex:376, 1516`).
