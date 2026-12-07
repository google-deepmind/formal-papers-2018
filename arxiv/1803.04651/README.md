# Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding Power

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhaohui Yang, Cunhua Pan, Wei Xu, and Ming Chen, *Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding Power* (`arXiv:1803.04651v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding Power*
- **Author(s)**: Zhaohui Yang, Cunhua Pan, Wei Xu, Ming Chen
- **Copyright**: Copyright © 2018 Zhaohui Yang, Cunhua Pan, Wei Xu, Ming Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.04651 (`arXiv:1803.04651v1`); DOI: https://doi.org/10.1109/LSP.2018.2817181; arXiv cs.IT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, identities, inequalities, algorithmic formulations, and theorems from Sections II–III and Appendices A–B of `arXiv:1803.04651v1` are formalized under standard Lean axioms:

1. **System Model and Problem (10)** (`Papers/arxiv_1803_04651/SystemModel.lean`):
   - Multi-carrier downlink NOMA baseband superposition signal (`txSignal`, Eq. (1)) and received observation (`rxObservation`, Eq. (2)).
   - Successive interference cancellation (SIC) achievable rates (`sicRate`, Eqs. (3)–(4)), multi-subcarrier user rates (`userRate`, Eq. (5)), nonnegativity, and zero-rate characterization (`sicRate_eq_zero_iff`).
   - Base station transmit power (`txPower`, Eq. (6)), user decoded rate (`userDecodedRate`), linear user decoding power (`userDecodingPower`, Eqs. (7)–(8)), total power consumption (`totalPower`, Eq. (9)), and the joint power control and user clustering optimization problem (`IsPowerFeasible`, `IsPowerOptimal`, Problem (10)).

2. **Rate-Domain Transformation and Theorem 1** (`Papers/arxiv_1803_04651/RateTransformation.lean`):
   - Rate-domain transmit power term (`rateTxTerm`), rate-domain decoding power (`rateDecodingPower`), objective (`rateObjective`), and feasible/optimal predicates (`IsRateFeasible`, `IsRateOptimal`, Problem (11)).
   - Appendix A upper-bidiagonal matrix formulation (`upperRateMatrix`, Eq. (24)), nilpotency ($\mathbf{W}_n^M = \mathbf{0}$, Appendix A, line 573), Neumann series inverse $(\mathbf{I} - \mathbf{W}_n)^{-1} = \mathbf{I} + \sum_{l=1}^{M-1} \mathbf{W}_n^l$ (Eqs. (27)–(28)) solving Eqs. (25)–(26), closed-form rate-to-power recovery (`cumPowerFromRates`, Eq. (29); `powerFromRates` from Eqs. (21) and (29)), mutual inversion (`sicRate_powerFromRates`, `powerFromRates_sicRate`), telescoping sum-power identity (`txPower_eq_rateTxTerm_sub_const`, Eq. (30)), and $\ell_0$-support preservation (`subcarrierL0_sicRate_eq`, Eq. (31)).
   - **Theorem 1** (`theorem1_problem_equivalence`): exact bijection of feasible sets and global minimizers between Problem (10) (over $\mathbf{p} \ge \mathbf{0}$) and Problem (11) (over $\mathbf{r} \ge \mathbf{0}$).

3. **Penalty Reformulation, Logarithmic Smoothing, and MM Surrogate** (`Papers/arxiv_1803_04651/MajorizationSurrogate.lean`):
   - Penalty formulation (`penaltyObjective`, Problem (12)) and asymptotic penalty behavior as $K \to \infty$ (`tendsto_penaltyTerm_zero_of_le`, `tendsto_penaltyTerm_atTop_of_gt`).
   - Logarithmic $\ell_0$-approximation (`logL0Approx`) and $\tau \to 0^+$ pointwise limit (`tendsto_logL0Approx_zero`, Eq. (13)), smoothed objective (`smoothedObjective`, Problem (14)), and convexity/compactness/nonemptiness of the linear rate feasible set (`rateLinearFeasibleSet`).
   - Iterative reweighting coefficients (`reweightW`, `reweightAlpha`, Eqs. (16)–(17)), bilinear-quadratic majorizer (`bilinearQuadraticMajorizer`, Eq. (18)), and convex MM surrogate (`mmSurrogateObjective`, Problem (19)).
   - Tight majorization (`smoothedObjective_le_mmSurrogateObjective`, `smoothedObjective_eq_mmSurrogateObjective_iff`, `isMajorizerOn_smoothedObjective`), convexity (`convexOn_mmSurrogateObjective`), strict convexity under strictly ordered channel gains (`strictConvexOn_mmSurrogateObjective`), joint continuity (`continuousOn_mmSurrogateObjective_prod`), and Fréchet derivative tangency at the anchor point (`hasFDerivAt_smoothedObjective_eq_mmSurrogateObjective`).

4. **JPCUC Algorithm, Theorem 2 Convergence, and Complexity** (`Papers/arxiv_1803_04651/Convergence.lean`):
   - Algorithm 1 (`IsJPCUCSequence`, `exists_jpcucSequence`) and constrained first-order variational stationarity (`IsConstrainedStationaryPoint`).
   - **Theorem 2**: monotonic objective descent (`jpcuc_objective_antitone`), monotone convergence of objective values (`jpcuc_objective_tendsto`), existence of feasible cluster points (`jpcuc_exists_clusterPt`), first-order stationarity of every cluster point (`theorem2_clusterPt_isStationaryPoint`), vanishing step sizes under strictly increasing channel gains (`theorem2_tendsto_step_zero`), and full-sequence convergence when the stationary point is unique (`theorem2_full_convergence_of_unique_stationary`).
   - Section III-C interior-point arithmetic complexity (`jpcucVariableDimension`, `jpcucIterationComplexity`, `jpcucTotalComplexity`: $\mathcal{O}(T M^3 N^3)$).
   - Concrete two-user, two-subcarrier non-vacuity and numerical consistency witness (`nonvacuity_noma_system_witness`).

Section IV (`Numerical Results`, Figures 1–2) reports empirical Monte Carlo simulations comparing JPCUC-NOMA against baseline heuristics and contains no mathematical theorems.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_1803_04651/SystemModel.lean` | Baseband model, SIC rates, transmit/decoding power, Problem (10) |
| `Papers/arxiv_1803_04651/RateTransformation.lean` | Appendix A matrix inversion, rate-to-power map, Theorem 1 |
| `Papers/arxiv_1803_04651/MajorizationSurrogate.lean` | Penalty reformulation, log-smoothing, MM surrogate, convexity |
| `Papers/arxiv_1803_04651/Convergence.lean` | Algorithm 1 (`JPCUC`), Theorem 2 convergence, complexity, witness |

## Formalization Notes

- **Theorem 2 convergence scoping (`noma_multiple_carriers_20180311_black.tex:434-441`, `767-780`, and `106-107`)**: Appendix B establishes convergence of Algorithm 1 (`JPCUC`) via the standard majorization-minimization (MM) conditions (continuity, tight majorization, and first-order derivative tangency at the anchor point). In `Convergence.lean`, we record the three corresponding levels of convergence explicitly:
  1. Unconditional objective descent (`jpcuc_objective_antitone`, `jpcuc_objective_tendsto`), existence of feasible cluster points (`jpcuc_exists_clusterPt`), and constrained first-order variational stationarity of every cluster point (`theorem2_clusterPt_isStationaryPoint`) under the standing assumptions `∀ u, 0 ≤ lam u`, `1 ≤ K`, and `0 < τ`.
  2. Vanishing successive step sizes `‖seq (t + 1) - seq t‖ → 0` (`theorem2_tendsto_step_zero`) under strictly increasing channel gains `∀ n, StrictMono (fun m ↦ H m n)`, which slightly strengthens the weak channel sorting $|h_{1n}|^2 \le \dots \le |h_{Mn}|^2$ in Section II-A (`noma_multiple_carriers_20180311_black.tex:106`) so that the MM surrogate (`mmSurrogateObjective`) is strictly convex (`strictConvexOn_mmSurrogateObjective`) even in the degenerate case `λ = 0`, `K = 1`.
  3. Whole-sequence convergence `Tendsto seq atTop (nhds rStar)` (`theorem2_full_convergence_of_unique_stationary`) under stationary-point uniqueness on `rateLinearFeasibleSet rankOn R`. Because symmetric instances of the nonconvex smoothed Problem (14) (e.g., identical subcarriers with `M = 1, N = 2`) can possess multiple distinct constrained stationary points, unconditional convergence of the entire sequence rather than subsequential convergence goes beyond the general MM argument in Appendix B.
- **Standing domain and parameter conventions (`noma_multiple_carriers_20180311_black.tex:99-371`)**: In the source manuscript, physical and algorithmic parameters are tacitly positive or nonnegative. The formalization states these conventions explicitly in theorem signatures: positive bandwidth `0 < B` (`noma_multiple_carriers_20180311_black.tex:134`), noise variance `0 < σ²` (`noma_multiple_carriers_20180311_black.tex:130`), and channel power gains `0 < H m n` (`noma_multiple_carriers_20180311_black.tex:153`); nonnegative decoder efficiencies `0 ≤ λ_u` (`noma_multiple_carriers_20180311_black.tex:176`) and rate demands `0 ≤ R_u` (`noma_multiple_carriers_20180311_black.tex:205`); positive integer penalty exponent `K : ℕ` with `1 ≤ K` (`noma_multiple_carriers_20180311_black.tex:281`); positive regularization parameter `0 < τ` (`noma_multiple_carriers_20180311_black.tex:371`); and the right-hand limit `τ → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`) in `tendsto_logL0Approx_zero` for Eq. (13) (`noma_multiple_carriers_20180311_black.tex:319-321`) required by the real logarithm domain.
