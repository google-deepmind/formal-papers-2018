# On the Integrality Gap of the Maximum-Cut SDP Relaxation in Fixed Dimension

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **On the integrality gap of the maximum-cut semidefinite-programming relaxation in fixed dimension** (`arXiv:1808.02346v3`, published in *Discrete Analysis* 2020:10), by Fernando Mário de Oliveira Filho and Frank Vallentin.

## Source & Attribution

- **Title**: *On the integrality gap of the maximum-cut semidefinite-programming relaxation in fixed dimension*
- **Author(s)**: Fernando Mário de Oliveira Filho, Frank Vallentin
- **Copyright**: Copyright © 2018 Fernando Mário de Oliveira Filho, Frank Vallentin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1808.02346 (`arXiv:1808.02346v3`); DOI: https://doi.org/10.19086/da.14164; Discrete Analysis, 2020:10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `Papers/arxiv_1808_02346/` and the supporting prerequisite module `PaperLib/Analysis/MvPolynomial/Schoenberg.lean` are proved completely (`0` `sorry`s) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` or `megatheorem` declarations.

The formalization covers all compiled mathematical definitions, constructions, lemmas, and theorems in `oliveira2020.tex` (`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10):

- **Section 1 (`Defs.lean`)**: Rank-constrained maximum-cut semidefinite programming value $\mathrm{SDP}_n(A)$ (Eq. (1)–(2)), integrality gap $\gamma_n$, reciprocal integrality ratio $\alpha_n = \gamma_n^{-1}$, finite and spherical cut polytopes $\mathrm{CUT}_\square(U)$ and $\mathrm{CUT}_\square(S^{n-1})$, orthogonally invariant kernels, the factor-revealing optimization problem (Eq. (4)), and the upper bound direction of Theorem 1.1 (`main_upper_bound`).
- **Section 2 (`Reynolds.lean`, `GoemansWilliamson.lean`, `Discretization.lean`, `UpperInterval.lean`, `PaperLib/Analysis/MvPolynomial/Schoenberg.lean`)**:
  - Orthogonal group Reynolds averaging operator $R(K)$, continuity preservation, and $\mathrm{CUT}_\square(S^{n-1})$ membership of $R(f \otimes f^*)$ (`Reynolds.lean`).
  - Grothendieck's identity (Eq. (13)), the Goemans–Williamson kernel $K_{\mathrm{GW}}(x, y) = \frac{2}{\pi}\arcsin \langle x, y \rangle$, the Goemans–Williamson constant $\alpha_{\mathrm{GW}}$ and unique minimizer $t_{\mathrm{GW}} \in (-1, 1)$, and $\alpha_{\mathrm{GW}} \le \alpha_n$ (`GoemansWilliamson.lean`).
  - Sphere discretization and the additive-error partition lemma (`additive_error_partition`, Lemma 2.1, Eq. (5)–(7)) together with the truncated-interval bound (`weaker_main_ge_integralityRatio`, `integralityRatio_le_sSup_isWeakMainFeasible`, Lemma 2.2, Eq. (8)–(9)) (`Discretization.lean`).
  - Feldheim–Vilenkin Jacobi integral representation (Eq. (10)–(12)), near-$1$ domination of spherical Gegenbauer polynomials for all $n \ge 3$ (including $n = 3$), Lemma 2.3 (`upper_interval_of_weak_feasible`), and Theorem 1.1 for $n \ge 3$ (`main_theorem_ge_three`) (`UpperInterval.lean`).
  - Schoenberg's positive-definite zonal kernel theorem (`InnerProductSpace.schoenberg_iff`, Theorem 2.4) for all $n \ge 2$ (`PaperLib/Analysis/MvPolynomial/Schoenberg.lean`).
- **Section 3 (`UpperInterval.lean`, `WindmillAndMain.lean`)**:
  - Theorem 3.1 (Eq. (14)–(15), `integralityRatio_gt_alphaGW_iff`) characterizing $\alpha_n > \alpha_{\mathrm{GW}}$ via invariant kernels in $\mathrm{CUT}_\square(S^{n-1})$ and measurable $\{-1, 1\}$-valued partitions.
  - Dimension-$2$ $8$-sector windmill partition (`windmillCutFn`, Figure 1), its exact Reynolds profile $1 - \frac{2}{\pi}\arccos(\cos 4\theta)$, convex combination with $K_{\mathrm{GW}}$, exact value $\alpha_2 = 32 / (25 + 5\sqrt{5})$ (`integralityRatio_two_eq`, Eq. (3)), and full Theorem 1.1 (`main_theorem`) for all $n \ge 2$.
- **Section 4 (`UpperBoundsAndBadInstances.lean`)**:
  - Schoenberg-parameterized primal and dual linear programming relaxations (Eq. (17)–(19)), weak duality (`relaxPrimal_le_relaxDual`, `isMainFeasible_le_relaxDualObj`, `integralityRatio_le_relaxDualObj`), and the asymptotic bad-instance construction along shrinking partitions (`tendsto_sdp_ratio_le_relaxDualObj`, `exists_bad_instance_of_relaxDualFeasible`, Subsection 4.1, Eq. (20)).

Note: Table 1 in Section 4 reports numerical upper bounds computed by external finite-LP solvers and validated via floating-point/interval arithmetic; these empirical table entries are not mathematical theorem statements and are omitted accordingly.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1808_02346/Defs.lean` | $\mathrm{SDP}_n(A)$ (Eq. (1)–(2)), $\gamma_n$, $\alpha_n$, $\mathrm{CUT}_\square(U)$, $\mathrm{CUT}_\square(S^{n-1})$, Eq. (4), `main_upper_bound` |
| `Papers/arxiv_1808_02346/Reynolds.lean` | Reynolds operator $R(K)$, continuity and cut-polytope membership |
| `Papers/arxiv_1808_02346/GoemansWilliamson.lean` | Grothendieck's identity (Eq. (13)), $K_{\mathrm{GW}}$, $\alpha_{\mathrm{GW}}$, $t_{\mathrm{GW}}$, $\alpha_{\mathrm{GW}} \le \alpha_n$ |
| `Papers/arxiv_1808_02346/Discretization.lean` | Lemma 2.1 (`additive_error_partition`, Eq. (5)–(7)) and Lemma 2.2 (`weaker_main_ge_integralityRatio`, `integralityRatio_le_sSup_isWeakMainFeasible`, Eq. (8)–(9)) |
| `Papers/arxiv_1808_02346/UpperInterval.lean` | Feldheim–Vilenkin formula (Eq. (10)–(12)), Lemma 2.3, Theorem 1.1 ($n \ge 3$), Theorem 3.1 (Eq. (14)–(15)) |
| `Papers/arxiv_1808_02346/WindmillAndMain.lean` | $8$-sector windmill partition (Figure 1), $\alpha_2 = 32 / (25 + 5\sqrt{5})$ (Eq. (3)), Theorem 1.1 ($n \ge 2$) |
| `Papers/arxiv_1808_02346/UpperBoundsAndBadInstances.lean` | Section 4 LP relaxations (Eq. (17)–(19)), weak duality (`relaxPrimal_le_relaxDual`, `integralityRatio_le_relaxDualObj`), Subsection 4.1 bad instances (`tendsto_sdp_ratio_le_relaxDualObj`, `exists_bad_instance_of_relaxDualFeasible`, Eq. (20)) |
| `PaperLib/Analysis/MvPolynomial/Schoenberg.lean` | Schoenberg's characterization of continuous PSD zonal kernels on $S^{n-1}$ ($n \ge 2$, Theorem 2.4) |
