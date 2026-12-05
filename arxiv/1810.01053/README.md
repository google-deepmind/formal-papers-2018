# Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters

Lean 4 formalization of `APM.tex` (`arXiv:1810.01053`, updated 2020-08-18).

## Formalization Notes

Formalization notes for `APM.tex` (`arXiv:1810.01053`, updated 2020-08-18). Each item below identifies a compiled statement or algorithmic step that admits a concrete counterexample under the stated assumptions, gives the Lean 4 witness verifying failure, and records the corresponding amended formulation proved in Lean 4 under standard Lean axioms.

1. **Assumption 2 — Missing Factor of `2` in the Convex Subgradient-Lipschitz Inequality**
   - **Location**: `APM.tex`, Assumption 2 (line 672).
   - **Note**: For a convex $M$-Lipschitz function $h_i$, line 672 states
     $h_i(y) \le h_i(x) + \langle \hat\nabla h_i(x), y - x\rangle + M\|y - x\|$.
     Since $\|\hat\nabla h_i(x)\| \le M$ and $|h_i(y) - h_i(x)| \le M\|y - x\|$, the tight worst-case constant is $2M$, not $M$.
   - **Counterexample**: `abs_subgrad_lipschitz_counterexample` in [Defs.lean](Papers/arxiv_1810_01053/Defs.lean) works directly on `EuclideanSpace ℝ (Fin 1)` with $h_0(u) = \|u\|$ ($M = 1$), $x = 1$, subgradient $q = 1$, and $y = -2$, where $h_0(y) = 2 > 1 = h_0(x) + \langle q, y - x\rangle + M\|y - x\|$.
   - **Formalization**: Proved with the sharp $2M$ bound in `apply_le_add_inner_add_two_mul_lipschitz` and aggregate form `aggNonsmoothObj_le_add_inner_add_two_mul` ([Defs.lean](Papers/arxiv_1810_01053/Defs.lean)).

2. **Assumption 3 — Missing Entrywise Nonnegativity for $\sigma_2(W) < 1$**
   - **Location**: `APM.tex`, Assumption 3 (lines 677–682, and the $\sigma_2(W) < 1$ claim on line 684).
   - **Note**: Assuming only symmetry, support matching graph adjacency plus diagonal, $0 \preceq W \preceq I$, and $W\mathbf{1} = \mathbf{1}$ on a connected undirected graph allows $\sigma_2(W) = 1$ (multiplicity $\ge 2$ at eigenvalue $1$, or even connected graphs with $W \succeq 0$ having negative off-diagonal weights and another unit eigenvector; e.g., $W = I$ is excluded by support on edges, while signed symmetric positive-semidefinite matrices with edge support can still satisfy $W\mathbf{1} = \mathbf{1}$ and $0 \preceq W \preceq I$ with eigenvalue $1$ of multiplicity $2$).
   - **Counterexample**: `exists_connected_networkWeightMatrix_secondSingularValue_eq_one` in [Defs.lean](Papers/arxiv_1810_01053/Defs.lean) constructs an explicit symmetric weight matrix supported on a connected graph of $4$ vertices satisfying all parts of Assumption 3 (`IsNetworkWeightMatrix`) with $\sigma_2(W) = 1$.
   - **Formalization**: Adding entrywise nonnegativity ($0 \le W_{i,j}$ for all $i,j$) to Assumption 3 yields $\sigma_2(W) < 1$ via Perron–Frobenius connectivity (`isGossipWeightMatrix_of_nonneg` in [Defs.lean](Papers/arxiv_1810_01053/Defs.lean), captured in `IsGossipWeightMatrix`).

3. **Smooth Inner Loop Eq. `(17)` — Un-Prefactored Chebyshev Contraction Factor**
   - **Location**: `APM.tex`, Eq. `(17)` (lines 1001–1004).
   - **Note**: With $\eta = \frac{1 - \sqrt{1 - \sigma_2(W)^2}}{1 + \sqrt{1 - \sigma_2(W)^2}} = r^2$ where $r = \frac{\sigma_2(W)}{1 + \sqrt{1 - \sigma_2(W)^2}}$, and initialization $z^{k,0} = z^{k,-1} = z^k$, the two-step Chebyshev recurrence has a repeated characteristic root $r$ at eigenvalue $\mu = \sigma_2(W)$, so the exact modal multiplier is $r^T(1 + (1 - r)T) > r^T$ for $T \ge 1$ and $0 < \sigma_2(W) < 1$. Consequently, Eq. `(17)` without a prefactor fails for small $T_k$.
   - **Counterexample**: `aacIter_eq17_counterexample` in [ConsensusInner.lean](Papers/arxiv_1810_01053/ConsensusInner.lean) on the complete $3$-agent graph with $W = \frac{3}{5}I + \frac{2}{15}\mathbf{1}\mathbf{1}^T$ ($\sigma_2(W) = \frac{3}{5}$, $r = \frac{1}{3}$), $T_k = 1$, and non-consensus eigenvector $z^k$ strictly violates both inequalities in Eq. `(17)`.
   - **Formalization**: Bounding $(2 + (1 - r)T) r^T \le 2 r^{T/2}$ gives valid contraction bounds with prefactor $2$ and exponent $T_k / 2$ (`norm_aacIter_sub_consensusMat_le`, `norm_aacIter_sub_consensusMat_le_one_sub_sqrt`, `norm_aacIter_sub_consensusMat_le_exp` in [ConsensusInner.lean](Papers/arxiv_1810_01053/ConsensusInner.lean)) and inner-loop iteration count `aacInnerSteps` (`consensusProx_suboptimality_aacIter`), preserving the $O(1/\sqrt{1 - \sigma_2(W)})$ scaling in Theorems 1–2.

4. **Nonsmooth Proximal Step Eq. `(12)` — Missing Step-Size Scaling inside $\mathrm{Prox}_h$**
   - **Location**: `APM.tex`, Eq. `(12)` (lines 777–782).
   - **Note**: Line 777 defines $\mathrm{Prox}_h(z) = \arg\min_x \{h(x) + \frac{1}{2}\|x - z\|^2\}$ with unit step size, while Eq. `(12)` (line 780) writes $x^{k+1} = \mathrm{Prox}_h(y^k - (L + \beta_0/\vartheta_k)^{-1} s^k)$ without scaling $h$ by $\tau = (L + \beta_0 / \vartheta_k)^{-1}$.
   - **Counterexample**: `apm_eq12_unscaled_prox_counterexample` in [NonsmoothOuter.lean](Papers/arxiv_1810_01053/NonsmoothOuter.lean) exhibits a 2-agent uniform-network instance ($L = 1$, $\beta_0 = 2$, $\vartheta_k = 1$, $\tau = \frac{1}{3}$, $h_i(u) = \|u\|$, $y = 2$) where the unscaled formula of Eq. `(12)` yields $1$, failing to equal the unique minimizer $\frac{5}{3}$ of `apmProxSubproblemObj`.
   - **Formalization**: Scaling the nonsmooth objective by $\tau = (L + \beta_0 / \vartheta_k)^{-1}$ yields `proximalMap (τ • aggNonsmoothObj h)` and matches the exact unique minimizer characterization `apmProxSubproblemObj_isMinOn_proximalMap` in [NonsmoothOuter.lean](Papers/arxiv_1810_01053/NonsmoothOuter.lean).

5. **Lemma 11 and Algorithm 2 Warm-Start — Un-Doubled Drift Term and Uncoupled Inner Restart**
   - **Location**: `APM.tex`, Lemma 11 (Eq. `(28)`, lines 1303–1312 and 1366–1433) and Algorithm 2 (line 801).
   - **Discrepancy 5a (additive drift constant)**: Applying the un-doubled subgradient-Lipschitz inequality (Note 1) in step $\overset{a}\le$ of Lemma 11's proof yields the additive error term $\frac{m M^2 \eta_k}{2\theta_k}$ instead of the sharp bound $\frac{2 m M^2 \eta_k}{\theta_k}$.
   - **Counterexample 5a**: `apmLyapunov_lemma11_counterexample` in [NonsmoothLyapunov.lean](Papers/arxiv_1810_01053/NonsmoothLyapunov.lean) exhibits a concrete 2-agent uniform-network trajectory at $k = 0$, $T_0 = 1$ (where coupled and uncoupled warm-starts coincide) satisfying all hypotheses of Lemma 11 while strictly violating $\ell_1 \le \ell_0 + \frac{m M^2 \eta_0}{2\theta_0}$.
   - **Discrepancy 5b (warm-start coupling)**: Step $\overset{e}=$ in Lemma 11's proof (line 1430) identifies $\theta_k^{-2}\|z^{k,T_k} - (1 - \theta_k)x^k - \theta_k x^*\|_F^2$ with $\|v^{k+1,0} - x^*\|_F^2$, which requires the coupled sliding-anchor restart $v^{k+1,0} = v^{k,T_k}$, i.e., $z^{k+1,0} = (1 - \theta_{k+1}) x^{k+1} + \theta_{k+1} v^{k,T_k}$. Under the literal Algorithm 2 warm-start $z^{k+1,0} = z^{k,T_k}$ (`IsAPMRawTrajectory`), even the repaired $\frac{2 m M^2 \eta_k}{\theta_k}$ recursion fails.
   - **Counterexample 5b**: `apmLyapunov_raw_warmstart_counterexample` in [NonsmoothLyapunov.lean](Papers/arxiv_1810_01053/NonsmoothLyapunov.lean) exhibits a valid `IsAPMRawTrajectory` ($L = 1$, $M = 10$, $\beta_0 = 10 = \max(M, L)/\sqrt{1 - \sigma_2(W)}$, $T_k = 3$, $\eta_k = \theta_k / 30$) strictly violating even the repaired step bound at $k = 0$ ($\ell_0 + \frac{2 m M^2 \eta_0}{\theta_0} < \ell_1$).
   - **Formalization**: Formalized coupled trajectories `IsAPMTrajectory` (`v^{k+1,0} = v^{k,T_k}`) and proved the sharp single-step recursion `apmLyapunov_step_le` with drift $\frac{2 m M^2 \eta_k}{\theta_k}$ in [NonsmoothLyapunov.lean](Papers/arxiv_1810_01053/NonsmoothLyapunov.lean). Notably, the constant slack in Theorem 3's proof still yields $C_{12} \le 4\beta_0 m S^2$ with $1 + \sqrt{8} \le 4$ and $8 + 16 + 4 = 28 \le 31$, so Theorem 3 holds with the exact stated constants `31`, `8`, and `16` (`apm_fixed_rates`, `apm_fixed_trajectory_rates` in [NonsmoothRates.lean](Papers/arxiv_1810_01053/NonsmoothRates.lean)).

6. **Corollary 1 — Dropped `+ 1` Constant in the Harmonic Bound $\log K + 1$**
   - **Location**: `APM.tex`, Corollary 1 (lines 832–842) vs. proof line 1496.
   - **Note**: Line 1496 correctly bounds $\sum_{k=0}^{K-1} \frac{1}{k+1} \le \log K + 1$, whereas lines 836 and 840 display only $\log K$ in the theorem statement. At $K = 1$, $\log 1 = 0$, causing both stated upper bounds to vanish.
   - **Counterexample**: `apm_corollary1_unrepaired_counterexample` in [NonsmoothRates.lean](Papers/arxiv_1810_01053/NonsmoothRates.lean) constructs a 2-agent uniform-network instance ($\sigma_2(W) = 0$, so $T_k = \frac{1 - \sigma_2(W)}{\theta_k} = k + 1$ is an exact integer with zero rounding) where every valid trajectory (`IsAPMTrajectory` or `IsAPMRawTrajectory`) strictly exceeds the printed $K = 1$ bounds.
   - **Formalization**: Restored the $1 + \log K$ factor for all $K \ge 1$ with the exact constants `31`, `8`, and `16` in `apm_adaptive_rates` and `apm_adaptive_trajectory_rates` ([NonsmoothRates.lean](Papers/arxiv_1810_01053/NonsmoothRates.lean)).

## Source & Attribution

- **Title**: *Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters*
- **Author(s)**: Huan Li, Cong Fang, Wotao Yin, Zhouchen Lin
- **Copyright**: Copyright © 2018–2020 Huan Li, Cong Fang, Wotao Yin, Zhouchen Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.01053 (`arXiv:1810.01053`); arXiv math.OC (submitted 2018-10-01, updated 2020-08-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions, algorithms (`Algorithm 1` APM-C and `Algorithm 2` APM), Lemmas 1–12, Theorems 1–5, and Corollary 1 in `APM.tex` up to `\end{document}`, together with six formal counterexamples and sharp mathematical repairs documented in `## Formalization Notes`. Section 4 numerical experiment plots and Section 5 prose discussion are empirical/commentary sections containing no mathematical theorems to formalize.

Every declaration across all modules builds **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or open-conjecture hypotheses. Non-vacuity of both algorithmic tracks is established via explicit three-agent planar (`m = 3, n = 2`) multi-agent witnesses (`apmc_smooth_three_agent_nonvacuity` and `apm_intended_domain_nonvacuity`).

## Module Map

| Module | Coverage | Main Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_1810_01053/Defs.lean) | Problem `(1)`, operators `(2)`–`(3)`, Assumptions 1–3, Assumption 2 & 3 counterexamples | `aggSmoothObj`, `distAvgObj`, `consensusMat`, `rowAvg`, `gossipSqrt`, `IsSmoothStronglyConvexFamily`, `IsConvexLipschitzFamily`, `abs_subgrad_lipschitz_counterexample`, `IsNetworkWeightMatrix`, `IsGossipWeightMatrix`, `exists_connected_networkWeightMatrix_secondSingularValue_eq_one` |
| [SupportingLemmas.lean](Papers/arxiv_1810_01053/SupportingLemmas.lean) | Lemmas 1–5 and Section II-C.1 fixed-penalty baseline | `two_mul_frobenius_inner_sub_same`, `two_mul_frobenius_inner_sub_four`, `IsMatrixKKTPair`, `exists_isMatrixKKTPair_consensusProj`, `exists_isMatrixKKTPair_gossipSqrt_smooth`, `exists_isMatrixKKTPair_gossipSqrt_total`, `lagrangian_gap_nonneg_of_isMatrixKKTPair`, `norm_consensusProj_mul_le_div_sqrt`, `schmidt_le_roux_bach_bound`, `fixed_penalty_consensus_and_obj_bounds` |
| [ConsensusInner.lean](Papers/arxiv_1810_01053/ConsensusInner.lean) | Proximal subproblem `(6)`, accelerated average consensus `(8)`, Eq. `(17)` counterexample & repair, Lemmas 6–7, Eq. `(18)` | `aacMomentum`, `aacIter`, `aacIter_eq17_counterexample`, `norm_aacIter_sub_consensusMat_le`, `norm_aacIter_sub_consensusMat_le_one_sub_sqrt`, `consensusProx_suboptimality_of_approx`, `consensusProx_exists_inexact_perturbation`, `aacInnerSteps`, `consensusProx_suboptimality_aacIter` |
| [SmoothOuter.lean](Papers/arxiv_1810_01053/SmoothOuter.lean) | Smooth outer procedure `(7a)`–`(7c)`, inexactness `(14)`, Lemmas 8–9, Theorem 4 | `apmcExtrap`, `apmcGradStep`, `apmcAnchor`, `smoothLagGap`, `IsInexactAPMCSeq`, `apmcAnchor_step_eq`, `apmc_lyapunov_succ_le`, `apmc_stronglyConvex_outer_bounds_of_isMinOn` |
| [SmoothScalarSOS.lean](Papers/arxiv_1810_01053/SmoothScalarSOS.lean) | Nesterov momentum recurrence & bounds, scalar SOS certificates for `k = 2` (Theorem 5) | `apmc_theta_eq_inv_nesterovWeight`, `inv_add_one_le_apmc_theta`, `apmc_theta_le_two_div_add_two`, `apmc_nesterovWeight_le_affine`, `ns_step_two_consensus_scalar_le`, `ns_step_two_perp_scalar_le` |
| [SmoothInitialLyapunov.lean](Papers/arxiv_1810_01053/SmoothInitialLyapunov.lean) | Smooth-convex cocoercivity, rescaled Lyapunov energy, base bounds `k = 1, 2` (Theorem 5) | `aggSmoothObj_cocoercive_le`, `nsLyapunov`, `nsLyapunov_one_le`, `nsLyapunov_two_le` |
| [SmoothNonStronglyConvex.lean](Papers/arxiv_1810_01053/SmoothNonStronglyConvex.lean) | Theorem 5 (`O(1 / K^2)` outer non-strongly convex convergence with sharp `C_11` constant `5`) | `apmcNSConst7`–`apmcNSConst11`, `apmc_nonStronglyConvex_lyapunov_le`, `apmc_nonStronglyConvex_outer_bounds` |
| [SmoothComplexity.lean](Papers/arxiv_1810_01053/SmoothComplexity.lean) | Problem `(4)`, Algorithm 1, criterion `(9)`, uniform `‖Π z^k‖` bounds, Theorems 1 & 2, non-vacuity | `isMinOn_distAvgObj_iff_isMinOn_consensusProj_ker`, `apmcClosedLoop`, `apmcTotalComm`, `apmcClosedLoop_stronglyConvex_gradStep_and_inexact`, `apmcClosedLoop_nonStronglyConvex_gradStep_and_inexact`, `apmc_stronglyConvex_closedLoop_rate`, `apmc_stronglyConvex_complexity`, `apmc_nonStronglyConvex_closedLoop_rate`, `apmc_nonStronglyConvex_complexity`, `apmc_smooth_three_agent_nonvacuity` |
| [NonsmoothOuter.lean](Papers/arxiv_1810_01053/NonsmoothOuter.lean) | Problem `(10)`, outer procedure `(11a)`–`(11c)`, Eq. `(12)` counterexample & repair, Algorithm 2 (optimality Eq. `(31)`), Lemmas 10 & 12 | `isMinOn_distAvgObj_iff_isMinOn_gossipSqrt_ker`, `apm_eq12_unscaled_prox_counterexample`, `apmProxSubproblemObj_isMinOn_proximalMap`, `apmInnerStep`, `IsAPMRawTrajectory`, `IsAPMTrajectory`, `apmTrajectory`, `apmAnchor_step_eq`, `nonsmoothLagGap_step_le` |
| [NonsmoothLyapunov.lean](Papers/arxiv_1810_01053/NonsmoothLyapunov.lean) | Potential `ℓ_k`, Lemma 11 (Eqs. `(27)`–`(28)`) & warm-start counterexamples, repaired single-step recursion | `apmLyapunov`, `apmLyapunov_lemma11_counterexample`, `apmLyapunov_raw_warmstart_counterexample`, `apmLyapunov_step_le` |
| [NonsmoothExtraction.lean](Papers/arxiv_1810_01053/NonsmoothExtraction.lean) | Section II-C.4 `h = 0` reduction, row-average transfer, prefix extraction/telescoping, unified rate algebra (Theorem 3) | `apmProxSubproblemObj_zero_isMinOn`, `apmProxSubproblemObj_zero_isMinOn_linear_penalty`, `aggTotalObj_consensusMat_rowAvg_sub_le`, `apmLyapunov_prefix_extract`, `apmLyapunov_prefix_telescope`, `apm_rates_of_lyapunov_factor` |
| [NonsmoothRates.lean](Papers/arxiv_1810_01053/NonsmoothRates.lean) | Theorem 3 (exact `31, 8, 16`), Corollary 1 counterexample & `1 + log K` repair, non-vacuity | `apmFixedInnerSteps`, `apmFixedEta`, `apm_fixed_rates`, `apm_fixed_trajectory_rates`, `apm_fixed_complexity`, `apm_corollary1_unrepaired_counterexample`, `apmAdaptiveInnerSteps`, `apmAdaptiveEta`, `apm_adaptive_rates`, `apm_adaptive_trajectory_rates`, `apm_intended_domain_nonvacuity` |

## Shared Carriers Reused

- Agent vectors and aggregate matrix norm: `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin m) (Fin n) ℝ` with `Matrix.Norms.Frobenius` (`matrixPiLpEquiv`).
- Consensus projection and gossip operator: `Matrix.consensusProjMatrix (Fin m)` (`PaperLib.LinearAlgebra.Matrix.ConsensusProjection`) and `gossipSqrt W := CFC.sqrt (1 - W)` (`TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt`).
- Smoothness, strong convexity, subdifferentials, proximal maps, and duality: `StrongConvexOn`, `HasGradientAt`, `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), `Optimization.hilbertSubdiff` (`PaperLib.Optimization.FirstOrder.BregmanIteration`), `TauCeti.proximalMap` (`PaperLib.Analysis.Variational.MoreauDecomposition`), `TauCeti.fenchel_rockafellar_duality` (`PaperLib.Analysis.Convex.FenchelRockafellar`), and `TauCeti.nesterovWeight` (`PaperLib.Optimization.FirstOrder.AcceleratedProximal`).
