# Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS (`arXiv:1804.10985`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS"* by Tomáš Brázdil, Krishnendu Chatterjee, Antonín Kučera, Petr Novotný, Dominik Velan, and Florian Zuleger (`arXiv:1804.10985`).

All definitions, structural theorems, upper/lower asymptotic bounds, polynomial-time computability proofs (including an unconditional proof of linear-programming feasibility in `P` via Khachiyan's ellipsoid algorithm), and concrete benchmark verifications are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*
- **Author(s)**: Tomáš Brázdil, Krishnendu Chatterjee, Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger
- **Copyright**: Copyright © 2018 Tomáš Brázdil, Krishnendu Chatterjee, Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.10985 (`arXiv:1804.10985v1`); arXiv:1804.10985
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1804_10985` and are re-exported by the top-level module `Papers/arxiv_1804_10985.lean`.

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_1804_10985.lean` | Public umbrella importing all 15 submodules |
| `Papers/arxiv_1804_10985/Defs.lean` | VASS syntax, paths, valid computations, `termComplexity`, cones, half-spaces, asymptotic bounds, `LinearMapVASS`, QRF/RF |
| `Papers/arxiv_1804_10985/Cycles.lean` | Simple cycles, multicycles, `Decomp(π)`, flow-equation characterization (`lem:solution-is-multcycle`), spanning cycles |
| `Papers/arxiv_1804_10985/SCC.lean` | Strongly connected components (`sccsOf`, `sccs`) and DAG path-length bounds |
| `Papers/arxiv_1804_10985/LinearTermination.lean` | LP `(R)` duality, `lem-no-halfspace`, `thm:precise-complexity`, `lem-SCC`, `thm:onedim_rf`, positive RF equivalence |
| `Papers/arxiv_1804_10985/QRF.lean` | Farkas systems `(A_t)`/`(B_t)` (`lem:constr-to-QRF`, `lem:ranking-or-witness`), LP `(Q)` (`lem:lp-qrf`), `lem:recursive-call-dimension`, `lem:goodQRF` |
| `Papers/arxiv_1804_10985/Algorithm.lean` | Algorithm 1 (`decompose`, `classifyVASS`), recursion-depth bounds, `thm:nonterm`, `thm:O-bound` |
| `Papers/arxiv_1804_10985/Cones.lean` | Carathéodory theorem, quantitative cone bound (`lem-kappa`), compensating cone vector lemma |
| `Papers/arxiv_1804_10985/CompensatingPath.lean` | Cycle-cluster partitioning and bounded-dip compensating path (`lem-compens`) |
| `Papers/arxiv_1804_10985/LowerBound.lean` | Polynomial lower bound (`thm:omega-bound`) and non-strongly connected VASS lemma |
| `Papers/arxiv_1804_10985/KhachiyanGeom.lean` | Fixed-point rounded Khachiyan ellipsoid algorithm, Loewner geometry, perturbed polytope sandwich |
| `Papers/arxiv_1804_10985/KhachiyanMath.lean` | Loop invariants and exact correctness `ellipsoidDecide C = true ↔ C ∈ LPFeasibility` |
| `Papers/arxiv_1804_10985/KhachiyanPolyTime.lean` | Polynomial-time Turing computability of `ellipsoidDecide` and `LPFeasibility ∈ Cslib.Complexity.P` |
| `Papers/arxiv_1804_10985/PolyTimeExec.lean` | Binary VASS encodings, executable LP builders, deciders, and `algoMainExec = classifyVASS` |
| `Papers/arxiv_1804_10985/PolyTime.lean` | Polynomial-time membership for `coro:lin-polytime`, `lem:positive-QRF-check`, and `thm:termination-dimension` |
| `Papers/arxiv_1804_10985/Examples.lean` | Concrete benchmarks `vassProg` (Fig. 1(b)), `vassCS` (Fig. 2(b)), and recursion-depth witness `vassDepthCounterexample` |

## Theorem & Definition Mapping

Every compiled definition, lemma, theorem, corollary, algorithm, and example in `main.tex` maps 1-to-1 to declarations in `namespace Papers.arxiv_1804_10985`:

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition `def-VASS` (`main.tex:523-530`) | `Transition`, `VASS`, `VPath`, `VASS.IsValidComp` | `Defs.lean` |
| Example `A_prog` (`main.tex:350-369, 414-422, 546-565`) | `vassProg`, `vassProgInstance`, `vassProgRF`, `vassProg_classify`, `vassProg_theta_linear` | `Examples.lean` |
| Example `A_CS` (`main.tex:371-410, 424-434`) | `vassCS`, `vassCSPosQRF`, `vassCS_classify`, `vassCS_theta_quadratic` | `Examples.lean` |
| Definition `def-VASS-compl` (`main.tex:610-617`) | `VASS.pathLen`, `VASS.termComplexity`, `VASS.IsTerminating` | `Defs.lean` |
| Theorem `thm:precise-complexity` (`main.tex:660-672`) | `precise_complexity_bounded`, `precise_complexity_unbounded` | `LinearTermination.lean` |
| Lemma `lem-no-halfspace` (`main.tex:772-779`) | `no_halfspace_exists_pos_comb` | `LinearTermination.lean` |
| Lemma `lem-SCC` (`main.tex:838-841`) | `linear_iff_sccs_linear` | `LinearTermination.lean` |
| Corollary `coro:lin-polytime` (`main.tex:843-848`) | `linearVASSLang`, `linearVASSDecide_eq_true_iff`, `linearVASSLang_mem_P` | `PolyTimeExec.lean`, `PolyTime.lean` |
| Linear maps, QRF, RF, positive QRF (`main.tex:859-882`) | `LinearMapVASS`, `IsRanked`, `IsNeutral`, `IsQRF`, `IsRF`, `IsPositive` | `Defs.lean` |
| Theorem `thm:onedim_rf` (`main.tex:887-891`) | `linear_iff_exists_rf`, `linear_iff_forall_scc_exists_rf` | `LinearTermination.lean` |
| Unnumbered positive RF lemma (`main.tex:980-1001`) | `exists_rf_iff_exists_positive_rf` | `LinearTermination.lean` |
| Algorithm `algo:main` (`main.tex:1003-1037`) | `AlgoOutput`, `decompose`, `classifyVASS`, `algoMainExec`, `algoMainExec_eq_classifyVASS` | `Algorithm.lean`, `PolyTimeExec.lean` |
| Theorem `thm:termination-dimension` (`main.tex:1046-1051`) | `computableInPolyTime_algoMainExec`, `decomposeDepth_le_dim`, `decomposeDepth_lt_dim_of_ne_top`, `vassDepthCounterexample_depth_eq_dim` | `Algorithm.lean`, `PolyTime.lean`, `Examples.lean` |
| Theorem `thm:nonterm` (`main.tex:1055-1060`) | `nonterm_of_classify_nonTerminating` | `Algorithm.lean` |
| Theorem `thm:O-bound` (`main.tex:1065-1072`) | `terminating_and_bigO_of_classify_bound`, `decompose_range_of_eq_nat` | `Algorithm.lean` |
| Theorem `thm:omega-bound` (`main.tex:1074-1080`) | `omega_of_classify_bound` | `LowerBound.lean` |
| Lemma `lem:recursive-call-dimension` (`main.tex:1095-1100`) | `recursive_call_coneDim_lt` | `QRF.lean` |
| Lemma `lem:lp-qrf` (`main.tex:1129-1135`) | `lpQFeasible`, `lpQOptimal`, `optimal_lpQ_is_maxRankedQRF`, `exists_lpQOptimal` | `QRF.lean` |
| Lemma `lem:positive-QRF-check` (`main.tex:1141-1144`) | `exists_positive_qrf_iff_posQRFLP_one`, `positiveQRFVASSLang_mem_P` | `QRF.lean`, `PolyTime.lean` |
| Lemma `lem:solution-is-multcycle` (`main.tex:1201-1206`) | `solution_is_multicycle_iff`, `exists_solution_ge_iff_multicycle` | `Cycles.lean` |
| Lemma `lem:constr-to-QRF` (`main.tex:1210-1215`) | `conSysB_iff_exists_qrf_ranked` | `QRF.lean` |
| Lemma `lem:ranking-or-witness` (`main.tex:1220-1224`) | `ranking_or_witness_xor` | `QRF.lean` |
| Lemma `lem:goodQRF` (`main.tex:1292-1296`) | `goodQRF_compensate` | `QRF.lean` |
| Lemma `lem-compens` (`main.tex:1358-1360`) | `exists_compensating_path` | `CompensatingPath.lean` |
| Unnumbered non-strongly connected VASS lemma (`main.tex:1385-1398`) | `maxSCCComplexity`, `nonSC_omega_max_sccs`, `nonSC_bigO_max_sccs_of_positive_qrf` | `LowerBound.lean` |
| Lemma `lem-kappa` (`main.tex:2310-2319`) | `exists_kappa_cone_bound` | `Cones.lean` |
| Unnumbered compensating cone vector lemma (`main.tex:2357-2389`) | `exists_compensating_cone_vec` | `Cones.lean` |

## Formalization Notes

1. **Recursion depth of `Decompose` on non-terminating VASSs (`thm:termination-dimension`, `main.tex:1046-1051, 1102-1105`, `arXiv:1804.10985`)**:
   - The paper states that when `Decompose(A)` is called on a `d`-dimensional strongly connected VASS `A`, the overall recursion depth is `< d` (`≤ d - 1`), deduced from `lem:recursive-call-dimension` (`dim(cone(Inc_{A'})) < dim(cone(Inc_A))`) and `dim(cone(Inc_A)) ≤ d`.
   - For every **terminating** strongly connected VASS (where `Decompose(A) ≠ ⊤`), the leaf recursive call has `rankableTransitions ≠ ∅`, which forces `dim(cone(Inc_{A_leaf})) ≥ 1` (`one_le_coneDim_of_neutral_ne_all`) and yields the strict bound `decomposeDepth A < d` (`Papers.arxiv_1804_10985.decomposeDepth_lt_dim_of_ne_top`) as well as the exact exponent range `1 ≤ k ≤ d` (`decompose_range_of_eq_nat`).
   - For a **non-terminating** strongly connected VASS, however, a recursive call can reach a zero-effect SCC with `dim(cone(Inc_{A'})) = 0` (where all transitions are neutral), allowing recursion depth equal to `d`. This is witnessed under all standing hypotheses of Section 4 (`d = 1 ≥ 1`, strongly connected) by `Papers.arxiv_1804_10985.vassDepthCounterexample_depth_eq_dim` (`Examples.lean`): the 1-dimensional 2-state VASS `vassDepthCounterexample` with transitions `(0, (-1), 1)`, `(1, (0), 0)`, and `(1, (0), 1)` is strongly connected and non-terminating (`classifyVASS = .nonTerminating`), makes one recursive call onto the self-loop SCC `{(1, (0), 1)}`, and therefore has `decomposeDepth vassDepthCounterexample = 1 = d`.
   - The sharp general bound proved unconditionally for all strongly connected VASSs is `decomposeDepth A ≤ d` (`Papers.arxiv_1804_10985.decomposeDepth_le_dim`), and the polynomial-time bound of `thm:termination-dimension` holds in full (`Papers.arxiv_1804_10985.computableInPolyTime_algoMainExec`), running `d + 1` lockstep decomposition rounds.

2. **Standing assumptions, generalizations, and minor textual notes**:
   - Following Section 2 (`main.tex:523-530`, positive dimension `d ∈ ℕ` with non-trivial counter vectors) and Section 4 (`main.tex:853-855`, *"we restrict ourselves to strongly connected VASS"*), results requiring positive dimension carry `[NeZero d]` and Section 4 results carry `A.StronglyConnected` explicitly; `linear_iff_forall_scc_exists_rf` and `nonSC_omega_max_sccs` / `nonSC_bigO_max_sccs_of_positive_qrf` cover arbitrary (not necessarily strongly connected) VASSs.
   - Lemma `lem-kappa` (`Papers.arxiv_1804_10985.exists_kappa_cone_bound`) is proved unconditionally for every finite `X : Finset (Fin d → ℤ)` without needing the half-space hypothesis `X ⊆ closedHalfSpace n`, and with at most `d` generators via Carathéodory's theorem (`caratheodory_cone`).
   - In the introductory discussion of Figure 1(b) (`main.tex:420`), the text prints `w(p₁) = 0` and `w(p₁) = 1` (a typographical repeat of `p₁` for `p₂`); `vassProgRF` uses `w(0) = 0, w(1) = 1` and is verified to be a positive ranking function for `vassProg` (`vassProgRF_isRF_and_positive`).
   - In `PolyTimeExec.lean` and `PolyTime.lean`, the polynomial-time decision procedures and Algorithm 1 (`algoMainExec`) invoke an unconditional, formally verified fixed-point Khachiyan ellipsoid solver (`ellipsoidDecide`, `lpFeasibility_mem_P`) built on `Cslib.Complexity.LPFeasibility`, `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution`, and `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime`. In particular, determining the rankable transitions of each SCC via per-transition feasibility LPs (`rankTransLP`) computes the exact same transition partition as an optimal solution to LP `(Q)` (`optimal_lpQ_is_maxRankedQRF`, `algoMainExec_eq_classifyVASS`).
