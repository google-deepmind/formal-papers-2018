# Minimum Shared-Power Edge Cut (`arXiv:1806.04742v1`)

Lean 4 (`v4.36.0`) formalization of **Minimum Shared-Power Edge Cut** by Sergio Cabello, Kshitij Jain, Anna Lubiw, and Debajyoti Mondal (`arXiv:1806.04742v1`).

## Source & Attribution

- **Title**: *Minimum Shared-Power Edge Cut*
- **Author(s)**: Sergio Cabello, Kshitij Jain, Anna Lubiw, Debajyoti Mondal
- **Copyright**: Copyright © 2018 Sergio Cabello, Kshitij Jain, Anna Lubiw, Debajyoti Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.04742v1 (`arXiv:1806.04742v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
|---|---|
| `Papers.arxiv_1806_04742` | Root re-export of all submodules |
| `Papers.arxiv_1806_04742.Defs` | Core MSPEC & Bottleneck definitions, cut-partition equivalence, compactness attainment |
| `Papers.arxiv_1806_04742.Formulations` | Section 2: Egerváry duality, terminal-split cut-matching minimax, ILP (Eq. 1), integrality gap ≥ 2 |
| `Papers.arxiv_1806_04742.BarrierCoverage` | Section 3: Euclidean sensor-disk barrier coverage in `ℝ²` and exact Minimum Shrinkage → MSPEC reduction |
| `Papers.arxiv_1806_04742.Bottleneck` | Section 4: Claim 1 (tightness) and Theorem 1 (executable binary-search + BFS bottleneck algorithm) |
| `Papers.arxiv_1806_04742.Discretization` | Section 5: Lemma 2, Algorithms 1–2, Claims 2–3, repaired Lemma 3, Lemma 4, `computeMinVertexSep`, literal-copy-count infeasibility counterexample |
| `Papers.arxiv_1806_04742.FPTAS` | Section 5: Even–Tarjan unit-vertex-capacity Dinitz phase bound and Theorem 5 (`O(n^{5.5} m ε^{-2.5})` FPTAS) |
| `Papers.arxiv_1806_04742.Variations` | Sections 6.1–6.2: integral/`{0,1}` optima, uniform-weight min vertex cut, exact bounded-integer solver, polynomial-domain real max-flow/min-cut reduction |
| `Papers.arxiv_1806_04742.VertexCosts` | Section 6.3: multiplicative vertex costs, zero-cost pruning, power-cost bottleneck, and FPTAS |
| `Papers.arxiv_1806_04742.Speedup` | Section 7: Discrete MSPEC, Theorem 6 (2-approx, Eq. 3), literal-copy-count infeasibility counterexample, repaired `O(n³ m ε^{-2.5})` FPTAS, and joint non-vacuity witnesses |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1806_04742.*`) | Status |
|---|---|---|
| §1 MSPEC & residual graph (`main.tex:93–101`) | `IsPowerAssignment`, `residualGraph`, `IsFeasible`, `IsOptimal`, `mspecOpt`, `exists_isOptimal` | Proved |
| §2 Bipartite cut-matching minimax (`main.tex:183–184`) | `exists_nat_egervary`, `exists_real_egervary`, `exists_cut_matching_duality`, `mspecOpt_eq_min_maxCutMatching`, `unsplit_bipartite_matching_counterexample` | Proved (see Formalization Notes) |
| §2 ILP formulation, Eq. (1) (`main.tex:190–206`) | `IsLPFeasible`, `IsILPFeasible`, `ilp_equiv_mspec` | Proved |
| §2 LP integrality gap ≥ 2, Fig. 2(b) (`main.tex:209–221`) | `lpGapGraph`, `ilp_integrality_gap_ge_two` | Proved |
| §3.2–3.3 Minimum Shrinkage → MSPEC (`main.tex:260–305`) | `inter_ball_nonempty_iff_dist_lt`, `inter_ball_verticalLine_nonempty_iff`, `barrierGraph`, `barrierWeight`, `isShrinkageFeasible_iff_mspec`, `minShrinkageOpt_eq_mspecOpt`, `unitDisk_minShrinkageOpt_eq_mspecOpt` | Proved |
| §4 Claim 1 (`main.tex:322–331`) | `claim_tight` | Proved |
| §4 Theorem 1 (`main.tex:333–362`) | `binSearchMin`, `binSearchMin_spec`, `bfsReachable`, `bfsReachable_spec`, `theorem_bottleneck` | Proved |
| §5 Lemma 2 (`main.tex:371–379`) | `lemma_n_approx` | Proved |
| §5 Algorithms 1 & 2 (`main.tex:387–436`) | `DiscretizedVert`, `discretizedGraph`, `approxPowerOfCut`, `computeMinVertexSep`, `computeMinVertexSep_spec` | Proved |
| §5 Claim 2 (`main.tex:443–449`) | `claim_neighbourhoods` | Proved |
| §5 Claim 3 (`main.tex:451–460`) | `mem_of_neighborSet_subset_of_isMinVertexSeparator`, `claim_nested_structure` | Proved |
| §5 Lemma 3 (`main.tex:462–474`) | `lemma_feasible`, `totalPower_approxPowerOfCut`, `algorithm1_literal_infeasible_counterexample` | Sharp repair proved (see Formalization Notes) |
| §5 Lemma 4 (`main.tex:476–494`) | `lemma_vc_bound` | Proved |
| §5 Even–Tarjan Dinitz phase bound (`main.tex:523`) | `isDinitzStep_value_lt`, `dinitz_unit_vertex_cap_phases_le` | Proved |
| §5 Theorem 5 (`main.tex:499–527`) | `fptasCopies`, `mspecFPTAS`, `theorem_fptas` | Proved (with repaired `+ n` copies) |
| §6.1 Integral & `{0,1}` weights (`main.tex:541–557`) | `exists_isOptimal_nat_of_nat_weights`, `exists_isOptimal_zero_one_of_unit_weights`, `mspecOpt_unit_weights_eq_minVertexSeparator`, `mspecOpt_uniform_weights`, `integral_mspec_exact_discretization` | Proved |
| §6.2 Polynomial Domain (`main.tex:561–593`) | `domain_shift_min`, `polyDomainGraph`, `polyDomain_nested_neighborhoods`, `polyDomain_prefix_of_minCost`, `polyDomain_equiv_minCostSep`, `polyDomain_vertexSplit_maxFlow_minCut` | Proved |
| §6.3 MSPEC with Vertex Costs (`main.tex:595–614`) | `exists_isVertexCostOptimal`, `vertexCost_zero_reduction`, `exists_vertexCostBottleneckOpt`, `vertexCost_n_approx`, `mspecVertexCostFPTAS`, `theorem_vertexCost_fptas` | Proved |
| §7 Discrete MSPEC & Theorem 6, Eq. (3) (`main.tex:627–656`) | `discreteDomain`, `sum_card_discreteDomain_le`, `discrete_is_polyDomain`, `exists_isDiscreteOptimal`, `theorem_two_approx` | Proved |
| §7 Faster FPTAS (`main.tex:657–662`) | `fast_fptas_literal_infeasible_counterexample`, `fastFptasCopies`, `mspecFastFPTAS`, `theorem_fast_fptas` | Sharp repair proved (see Formalization Notes) |
| Intended-domain non-vacuity witnesses | `mspec_nontrivial_joint_witness`, `barrier_coverage_nontrivial_witness` | Proved |

## Formalization Notes

1. **Copy-count boundary in Algorithm 1 (`main.tex:387`, `main.tex:443–473`, `arXiv:1806.04742v1`) and Section 7 (`main.tex:659`, `arXiv:1806.04742v1`)**:
   - In Section 5, Algorithm 1 constructs `c = ⌈n² / ε⌉₊` copies `v(0), …, v(c - 1)` of each internal vertex `v ∈ V` with step `α = ε p* / n`. The proof of Lemma 3 lifts any remaining `s`–`t` path `x₁, …, xₗ` in the residual graph to `x₁(k*_{x₁}), …, xₗ(k*_{xₗ})` in `G' - K*`, which requires `k*_v < c` so that the copy `v(k*_v)` exists.
   - However, because Lemma 4 only guarantees `|K*| ≤ ∑_{v ∈ V} ⌈p*_v / α⌉₊ < OPT / α + n ≤ n² / ε + n`, a minimum `s`–`t` vertex separator `K*` can contain all `c` copies of a single vertex (`k*_v = c`). On the 4-vertex graph `literalCopyCounterexampleGraph` (`s = 0, u = 1, v = 2, t = 3`, `n = 2`, weights `w(s, u) = w(u, v) = 100`, `w(u, t) = w(v, t) = 1`, `p* = 1`, `OPT = Z = 2`), for every integer `m ≥ 1` and `ε = 4 / (4m + 1) ∈ (0, 1)`, the literal copy count `c = ⌈n² / ε⌉₊ = 4m + 1` (and likewise the literal Section 7 copy count `c = ⌈2n / ε⌉₊ = 4m + 1`) makes `K_u = {u(0), …, u(c - 1)}` the **unique** minimum `s`–`t` vertex separator of `G'`, and Algorithm 2 outputs `p(u) = 2, p(v) = 0`, which is infeasible (`s – u – v – t` remains connected). Even at `c = c_lit + n - 1 = 4m + 2`, `K_u` remains a minimum separator producing an infeasible power assignment. These are formally certified by `Papers.arxiv_1806_04742.algorithm1_literal_infeasible_counterexample` and `Papers.arxiv_1806_04742.fast_fptas_literal_infeasible_counterexample`.
   - **Sharp repair**: Increasing the number of copies per internal vertex by `n`—to `c = ⌈n² / ε⌉₊ + n` (`fptasCopies`, Sections 5 and 6.3) and `c = ⌈2n / ε⌉₊ + n` (`fastFptasCopies`, Section 7)—ensures `k*_v ≤ |K*| < c` strictly for all `n ≥ 1` and `ε > 0`, making Lemma 3, Theorem 5, Section 6.3, and the Section 7 faster FPTAS unconditionally feasible while preserving the exact asymptotic bounds `O(n^{5.5} m ε^{-2.5})` and `O(n³ m ε^{-2.5})`. (By contrast, the bounded-integer construction in Section 6.1 with `W + 1` copies and `α = 1` needs no adjustment because copy `v(W)` is isolated and never enters a minimum separator.)

2. **Terminal-splitting in Section 2 bipartite matching duality (`main.tex:183–184`, `arXiv:1806.04742v1`)**:
   - Because MSPEC fixes `p_s = p_t = 0`, crossing edges of a partition `(S, T)` incident to `s` or `t` must be covered solely by their internal endpoints. Consequently, the dual maximum-weight matching in the crossing bipartite graph allows unbounded degree at `s` and `t` (equivalently, splitting each edge incident to `s` or `t` onto a dedicated copy of the terminal), while preserving degree at most `1` at every internal vertex.
   - `Papers.arxiv_1806_04742.unsplit_bipartite_matching_counterexample` certifies on the 4-vertex unit-weight diamond `s — {u₁, u₂} — t` that `mspecOpt = 2` while every ordinary (unsplit) matching across `S = {s}` has weight at most `1`. `Papers.arxiv_1806_04742.mspecOpt_eq_min_maxCutMatching` establishes exact minimax duality for the terminal-split matching formulation.
