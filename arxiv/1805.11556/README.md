# Formalization of `arXiv:1805.11556v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marcos Costa Santos Carreira, *"The pre-commitment best-choice
problem: exact finite-n formulas"* (`arXiv:1805.11556v2`).

## Formalization Notes

All references below are to the compiled text of `PreCommitment.tex` (`arXiv:1805.11556v2`). Under
the paper's standing assumptions (nonincreasing decision thresholds
`k_1 ≥ ... ≥ k_{n-1} ≥ k_n = 0` in `[0, 1]`), two mathematical notes are documented and verified
in Lean 4:

1. **Proposition 1 boundary case at `n = 2` (Section 8, lines 379–405)**
   - **Source statement**: Proposition 1 states strict suboptimality `v_pc(n) < v(n)` for every
     `n ≥ 2`, citing the positive probability of the non-candidate crossing event `{k_1 ≤ a_1, a_1 < a_2}`
     in the coupling argument (Eq. (15)).
   - **Note**: At `n = 2`, the first draw `a_1` is always a running maximum (candidate) and round 2
     forces stopping (`k_2 = 0`), so pre-commitment and adaptive threshold rules coincide on all
     sample paths and attain the same optimal value `v_pc(2) = v(2) = 3 / 4` (uniquely at
     `k_1 = 1 / 2`). Strict suboptimality `v_pc(n) < v(n)` holds for every `n ≥ 3`, where a
     non-final threshold drop yields a positive-probability non-candidate crossing event.
   - **Formalization**: `Papers.arxiv_1805_11556.optPrecommitValue_two_eq_optAdaptiveValue_two`
     verifies `v_pc(2) = v(2) = 3 / 4` and `¬ v_pc(2) < v(2)`;
     `Papers.arxiv_1805_11556.optPrecommitValue_lt_optAdaptiveValue` proves `v_pc(n) < v(n)` for
     all `n ≥ 3`; and `Papers.arxiv_1805_11556.proposition_subopt` packages the complete repaired
     Proposition 1 (`v_pc(n) ≤ v(n)` for `n ≥ 1`, `v_pc(n) < v(n)` for `n ≥ 3`, and
     `limsup v_pc(n) ≤ v_∞`).

2. **Indifference-number indexing convention in Eq. (1) (Section 1, lines 57–68)**
   - **Source statement**: Section 1 writes `i = n - r` before Eq. (1) while listing the 1-based
     decision-number values `d_1 = 0`, `d_2 = 1 / 2`, `d_3 = 0.68990`.
   - **Note**: With 1-based round indices `r ∈ {1, ..., n}`, the values `d_1 = 0, d_2 = 1 / 2, ...`
     correspond to `i = n - r + 1` (equivalently `n - r` for 0-based `r : Fin n`).
   - **Formalization**: `Papers.arxiv_1805_11556.gmIndiffNumber` adopts this 1-based indexing
     directly (`gmIndiffNumber 1 = 0`, `gmIndiffNumber 2 = 1 / 2`,
     `gmIndiffNumber 3 = (1 + √6) / 5`), and `Papers.arxiv_1805_11556.gmDecisionNumbers n r`
     maps 0-based round `r : Fin n` to `gmIndiffNumber (n - r)`.

## Source & Attribution

- **Title**: *The pre-commitment best-choice problem: exact finite-n formulas* (`PreCommitment.tex`,
  `arXiv:1805.11556v2`)
- **Author**: Marcos Costa Santos Carreira (École Polytechnique, CMAP)
- **Copyright**: Copyright © 2018–2026 Marcos Costa Santos Carreira (retained under the source
  license)
- **Source**: <https://arxiv.org/abs/1805.11556> (`arXiv:1805.11556v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source material is provided without warranties of any kind; see
  Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Defs.lean`, `Indifference.lean`,
  `UniformOrder.lean`, `GeneralFormulas.lean`, `GilbertMosteller.lean`, `ConditionedMax.lean`,
  `Optimality.lean`, `Bellman.lean`, `Suboptimality.lean`, `Umbrella.lean`, and `README.md`) is an
  AI-generated formalization adapted from the source preprint. Mathematical statements and proofs
  were translated and proved in Lean 4, with the boundary and indexing notes documented in
  `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

- **Coverage**: Formalizes the full-information pre-commitment best-choice problem on `n` i.i.d.
  `Uniform(0, 1)` draws (both on the canonical product space `stdUniformPi n` over `Fin n → ℝ` and
  on arbitrary probability spaces `(Ω, P)` carrying `iIndepFun` uniform variables), including:
  the 4-outcome round decomposition (Section 2), exact finite-`n` closed-form probability formulas
  (Eqs. (4)–(10)), identical-threshold formulas and digamma reduction (Eqs. (11)–(13)), the
  Gilbert–Mosteller indifference numbers (Eq. (1)) and adaptive vs. pre-commitment comparison,
  optimization on the decreasing threshold simplex and constant-free approximation (Eq. (14)), the
  single-threshold Poisson asymptotic limit (Eq. (3)), the natural filtration and Bellman optimality
  of the adaptive rule, the candidate-completion coupling (Eq. (15)), Proposition 1 (repaired at
  `n = 2`), the Remark 1 scaling-limit consistency check, and the Section 1 conditional expected
  remaining maximum selection effect.
- **Boundary**: Monte Carlo simulation experiments, plots, and empirical Table 1 runs (Sections 3
  and 7) are represented via exact analytical formulas and certified rational enclosures rather than
  stochastic sampling code. The Section 8.1 scaling-limit variational calculus (explicitly marked as
  a heuristic by the author in Remark 2) is formalized at the verified constant-profile consistency
  check (Remark 1).

## Section-to-Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 2, 4, 5, 6 (definitions & algebraic formulas) | `Papers.arxiv_1805_11556.Defs` (`Defs.lean`) | `sampleMax`, `remMax`, 4-outcome round partition (`continueBefore`, `winAt`, `falsePosAt`, `falseNegAt`, `continueAfter`), operational stopping index `precommitStopIdx`, closed-form formulas (`pcFormula`, `pwFormula`, `pfnFormula`, `pfpFormula`, `pwTotalFormula`, `pwIdentical`, `pwIdenticalTotal`), digamma harmonic identity, `kNaive`, `kApp1` |
| Section 1 (Eqs. (1) & (3)) | `Papers.arxiv_1805_11556.Indifference` (`Indifference.lean`) | Gilbert–Mosteller indifference polynomial `gmIndiffPoly`, unique root existence and strict monotonicity (`gmIndiffNumber`, `gmDecisionNumbers`), exact `i = 1..3` values and enclosures (`i = 3..5`), Poisson limit series `gmSingleKAsymp` and `μ = 1.503` enclosure |
| Sections 1–4 (probabilistic foundation) | `Papers.arxiv_1805_11556.UniformOrder` (`UniformOrder.lean`) | Product uniform measure `stdUniformPi`, i.i.d. transfer, Beta law and mean `n / (n + 1)` of `sampleMax`, master Fubini integral identity for `continueBefore` against `remMax`, coordinate permutation symmetry, and Eq. (4) (`PFN`) |
| Sections 4–6 (Eqs. (4)–(13)) | `Papers.arxiv_1805_11556.GeneralFormulas` (`GeneralFormulas.lean`) | Exact closed-form continuation, win, false-negative, and false-positive probabilities (`stdUniformPi` and general `iIndepFun`), operational `precommitStopIdx` win probability, equal first-round error property at `1 - 1 / n`, identical-threshold digamma identity, and small-`n` evaluations |
| Sections 1, 5, 6 (adaptive vs. pre-commitment) | `Papers.arxiv_1805_11556.GilbertMosteller` (`GilbertMosteller.lean`) | Adaptive running-record stopping rule `gmStopIdx`, exact Gilbert–Mosteller win probabilities, `n = 1..3` evaluations, exact `n = 3` and constant-threshold comparisons with pre-commitment, and `kNaive` vs. `gmDecisionNumbers` comparisons |
| Section 1 (conditioning selection effect) | `Papers.arxiv_1805_11556.ConditionedMax` (`ConditionedMax.lean`) | Chebyshev monotone-covariance proof that `E[remMax r | continueBefore k r] > (n - r) / (n - r + 1)` for all `1 ≤ r < n` and positive thresholds, exact `r = 1` closed form, and certified bounds for `n = 3, 5, 10` |
| Sections 1, 5, 6 (optimization & Eq. (3) limit) | `Papers.arxiv_1805_11556.Optimality` (`Optimality.lean`) | Compactness and attainment on `thresholdSimplex n`, exact `n = 2` and `n = 3` optimizations, `n = 4` bounds, and dominated-convergence proof of the single-threshold Poisson limit (Eq. (3)) |
| Section 8 (filtration, Eq. (15), Bellman optimality) | `Papers.arxiv_1805_11556.Bellman` (`Bellman.lean`) | Natural filtration `naturalFiltration`, adapted stopping times `IsAdaptedStoppingTime`, `optPrecommitValue` (`v_pc(n)`), `optAdaptiveValue` (`v(n)`), candidate-completion coupling (Eq. (15)), strict coupling gain, and exact Bellman backward induction proving `v(n) = gmTotalProb n (gmDecisionNumbers n)` |
| Section 8 (Proposition 1 & Remark 1) | `Papers.arxiv_1805_11556.Suboptimality` (`Suboptimality.lean`) | Exact `n = 2` boundary equality `v_pc(2) = v(2) = 3 / 4`, strict suboptimality `v_pc(n) < v(n)` for `n ≥ 3`, monotonicity of `v(n)` and convergence to `v_∞` (`optAdaptiveLimit`), `limsup v_pc(n) ≤ v_∞`, combined Proposition 1 (`proposition_subopt`), and Remark 1 (`scalingFunctionalConst_eq_gmSingleKAsymp`) |
| Paper umbrella | `Papers.arxiv_1805_11556.Umbrella` (`Umbrella.lean`) | Re-exports all modules and proves unified operational optimality (`exists_optimal_precommitStopIdx_winProb`, `existsUnique_optimal_precommitStopIdx_three`) and asymptotic (`tendsto_precommitWin_const_one_sub_div`) theorems |

## Main Formalized Results

- **Exact finite-`n` pre-commitment win probability (Eqs. (4)–(10))**:
  `Papers.arxiv_1805_11556.measureReal_precommitStopIdx_win_eq_pwTotalFormula` and
  `Papers.arxiv_1805_11556.measureReal_precommitStopIdx_win_iid`.
- **Identical-threshold formula and digamma reduction (Eqs. (11)–(13))**:
  `Papers.arxiv_1805_11556.measureReal_precommitWin_const_eq_pwIdenticalTotal` and
  `Papers.arxiv_1805_11556.pwIdenticalTotal_eq_digamma`.
- **Single-threshold Poisson limit (Eq. (3))**:
  `Papers.arxiv_1805_11556.tendsto_precommitWin_const_one_sub_div` and
  `Papers.arxiv_1805_11556.abs_gmSingleKAsymp_sub_1503`.
- **Optimal finite-`n` pre-commitment strategy (Section 6)**:
  `Papers.arxiv_1805_11556.exists_optimal_precommitStopIdx_winProb` and
  `Papers.arxiv_1805_11556.existsUnique_optimal_precommitStopIdx_three`.
- **Candidate-completion coupling (Section 8, Eq. (15))**:
  `Papers.arxiv_1805_11556.coupling_gmStopIdx_sub_precommitStopIdx` and
  `Papers.arxiv_1805_11556.coupling_gmStopIdx_sub_precommitStopIdx_iid`.
- **Bellman optimality of Gilbert–Mosteller's adaptive rule (Section 8)**:
  `Papers.arxiv_1805_11556.optAdaptiveValue_eq_gmTotalProb` and
  `Papers.arxiv_1805_11556.antitone_optAdaptiveValue`.
- **Proposition 1 (Section 8, repaired at `n = 2`)**:
  `Papers.arxiv_1805_11556.proposition_subopt`,
  `Papers.arxiv_1805_11556.optPrecommitValue_two_eq_optAdaptiveValue_two`,
  `Papers.arxiv_1805_11556.optPrecommitValue_lt_optAdaptiveValue`, and
  `Papers.arxiv_1805_11556.limsup_optPrecommitValue_le_optAdaptiveLimit`.
- **Scaling-limit consistency check (Section 8.1, Remark 1)**:
  `Papers.arxiv_1805_11556.scalingFunctionalConst_eq_gmSingleKAsymp`.
- **Conditioned expected remaining maximum selection effect (Section 1)**:
  `Papers.arxiv_1805_11556.condExpRemMax_gt` and `Papers.arxiv_1805_11556.condExpRemMax_iid_gt`.
