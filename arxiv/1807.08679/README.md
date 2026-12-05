# Event-Triggered Distributed Resource Allocation via Potential Games

Lean 4 formalization of the mathematical definitions, dynamics, stability theorems, Zeno-free inter-event time bounds, and microgrid economic dispatch optimality results from Bansode, Jadhav, Patil, and Singh (`arXiv:1807.08679v1`).

## Formalization Notes

Notes on mathematical adjustments and conventions used while formalizing Bansode, Jadhav, Patil, and Singh, *On a Potential Game-theoretic Approach to Event-triggered Distributed Resource Allocation* (`arXiv:1807.08679v1`, `ieee_temp.tex`).

### 1. Weighted Degree and Disagreement Subspace in Theorem 4.1 (Eqs. (15)–(17))

- **Source (`ieee_temp.tex`, lines 272–315)**:
  1. In the unnumbered Fiedler inequality step (line 292), the proof applies $f^\top L(p) f \ge \lambda_2 f^\top f$ to an arbitrary fitness vector $f \in \mathbb{R}^n$ without projecting onto the disagreement subspace $\mathbf{1}_n^\perp$. Because $L(p)\mathbf{1}_n = 0$, this bound does not hold on nonzero consensus vectors $f = c\mathbf{1}_n$.
  2. In the unnumbered Young-inequality expansion (line 298) and Eqs. (16)–(17) (lines 304–311), the cross-term estimate replaces the state-dependent edge weights $w_{ij}(p) = p_i p_j$ from Eq. (6) (line 199) with unit weights $1$, writing the unweighted node degree $|\mathcal{N}_i|$ in place of the weighted degree $d_i(p) = \sum_{j \in \mathcal{N}_i} p_i p_j$ in the trigger condition $e_i^2 \le \frac{\rho_i a (\lambda_2 - a |\mathcal{N}_i|)}{|\mathcal{N}_i|} f_i^2$.
- **Formalized counterexamples (`Stability.lean`)**:
  - `theorem2_unweighted_counterexample`: On the connected two-node graph $K_2$ (`V = Fin 2`, `G = ⊤`) with $p = (10, 10) \in \Delta_{20}$ (so $d_i(p) = 100$ while $|\mathcal{N}_i| = 1$ and $\lambda_2(L(p)) = 200$), $f = (1, -1) \perp \mathbf{1}_2$, $a = 100$, $\rho = (1/2, 1/2)$, and $e = (-7, 7)$, every hypothesis of Theorem 4.1 and Eq. (17) holds ($e_i^2 = 49 \le 5000 = \frac{\rho_i a (\lambda_2 - a|\mathcal{N}_i|)}{|\mathcal{N}_i|} f_i^2$ and $\lambda_2 - a|\mathcal{N}_i| = 100 > 0$), yet the Lyapunov derivative is $\dot{V}(f) = -(f^\top L(p) f + f^\top L(p) e) = 2400 > 0$.
  - `theorem2_consensus_counterexample`: On the same $K_2$ system with $f = (1, 1) \ne 0$, $f^\top L(p) f = 0 < 400 = \lambda_2 f^\top f$.
- **Formalized statements**: `lyapunov_dissipation_bound`, `lyapunov_dissipation_bound_on_simplex`, and `shifted_lyapunov_dissipation_bound` in `Stability.lean` retain the exact weighted degree $d_i(p) = \sum_{j \in \mathcal{N}_i} p_i p_j$ (bounded uniformly by $P_{\mathrm{tot}}^2 |\mathcal{N}_i|$ on $\Delta$) and assume the spectral gap on the disagreement subspace, yielding $\dot{V}(f) \le \sum_i (\rho_i - 1)(\lambda_2 - a d_i(p)) f_i^2 \le 0$ and time-varying right-derivative exponential decay (`lyapunovCandidate_exp_decay_along_eventTriggered` and `shiftedLyapunovCandidate_exp_decay_along_eventTriggered`).

### 2. Shifted Disagreement Lyapunov Function in Corollary 4.2

- **Source (`ieee_temp.tex`, lines 316–325)**: Corollary 4.2 concludes that $\dot{V}(f) = 0$ implies steady state $\dot{f}_i(p) = 0$ for the uncentered quadratic Lyapunov function $V(f) = \frac{1}{2} f^\top \Pi^{-1} f$ (Eq. (15)) under the uncentered trigger bound on $e_i^2$ in terms of $f_i^2$.
- **Formalized counterexample and repair (`Stability.lean`)**:
  - `cor1_unshifted_counterexample`: On $K_2$ with $p = (1, 1)$, $f = (10, 11)$ (away from consensus), $e = (1/2, -1/2)$, $a = 1$, and $\rho = (1/2, 1/2)$, the uncentered weighted trigger holds ($e_i^2 = 1/4 < 50 \le \frac{\rho_i a (\lambda_2 - a d_i(p))}{d_i(p)} f_i^2$), yet $L(p)(f + e) = 0$ and $\dot{V}(f) = 0$ while $f_0 \ne f_1$.
  - `shiftedLyapunovCandidate`, `shifted_dissipation_eq_zero_iff_consensus`, and `hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff` work in disagreement coordinates $\tilde{f} = f - \bar{f}\mathbf{1}$ with $\tilde{V}(f) = \frac{1}{2} (f - \bar{f}\mathbf{1})^\top \Pi^{-1} (f - \bar{f}\mathbf{1})$, restoring equivalence between zero Lyapunov right-derivative, consensus across active edges, zero measurement error on non-isolated nodes, and zero event-triggered velocity $N(p)(f + e) = 0$.

### 3. Quadratic Potential Scaling Factor (Section 2.2 vs. Eqs. (9) and (13))

- **Source (`ieee_temp.tex`, lines 155, 230, 250)**: Section 2.2 writes $S(p) = -p^\top \Pi p + b^\top p + c$, whereas Eq. (9) ($\nabla(\nabla S(p)) = -\Pi$) and Eq. (13) ($\dot{f}_i(p) = -\pi_{ii}\dot{p}_i$) use the quadratic normalization $S(p) = -\frac{1}{2} p^\top \Pi p + b^\top p + c$.
- **Formalized convention**: `quadraticPotential` and `separableUtility` in `Basic.lean` use $-\frac{1}{2} p^\top \Pi p + b^\top p + c$ (and $-\frac{1}{2}\pi_i p_i^2 + b_i p_i + c_i$) so that $f(p) = \nabla S(p) = -\Pi p + b$ and $\nabla^2 S(p) = -\Pi$ hold consistently across Sections 2–4.

### 4. Explicit Hypotheses and Asynchronous-Reset Gap in Theorem 4.4 (Section 4.2.2, Eq. (22))

- **Source (`ieee_temp.tex`, lines 391–415)**:
  1. Theorem 4.4 existentially quantifies $q_i > 0$ without repeating the unnumbered ratio bound $\frac{|e_i|}{\|e\|}\frac{\|f\|}{|f_i|} \le q_i$ (line 402) from its proof. `decentralized_inter_event_time_ge` in `ZenoFree.lean` includes the explicit sufficient condition $\|f(t_{i,k+1})\| \le q_i |f_i(t_{i,k+1})|$ (which implies line 402 via $|e_i| \le \|e\|$).
  2. Substituting the zero-initial-condition Riccati majorant $\frac{\|e\|}{\|f\|} \le \frac{\|\Pi\|\eta \tau^i}{1 - \|\Pi\|\eta \tau^i}$ into Eq. (22) implicitly assumes synchronous global error resets so that $\|e(t_{i,k})\| = 0$ at agent $i$'s trigger instant. Under asynchronous per-agent resets, resetting only $e_i = 0$ leaves $\|e\| / \|f\| > 0$ when other agents hold nonzero gaps, as witnessed by `decentralized_async_reset_nonzero_norm_example` in `ZenoFree.lean`; accordingly, `decentralized_inter_event_time_ge` takes the Riccati upper bound at $t_{i,k+1}$ as an explicit hypothesis.

### 5. Microgrid Economic Dispatch Parameters (Section 4.3, Table 1, Eqs. (23)–(24))

- **Source (`ieee_temp.tex`, lines 542, 558–564)**: Table 1 lists $\alpha = [0.096, 0.072, 0.105, 0.082]$, $\beta = [1.22, 3.41, 2.53, 4.02]$, and $\gamma = [51, 31, 72, 48]$ with total load $P_D = 140\text{ kW}$. For these Table 1 parameters, the exact KKT optimal dispatch solving $2\alpha_i P^*_i + \beta_i = -f^*$ with $\sum_{i=1}^4 P^*_i = 140$ is $P^* = (\frac{6148215}{152168}, \frac{17650195}{456504}, \frac{1751995}{57063}, \frac{574990}{19021}) \approx (40.4041, 38.6638, 30.7028, 30.2292)\text{ kW}$ with common incremental cost $-f^* = \frac{8538139}{951050} \approx 8.9776\text{ \$/kW}$ (proved globally optimal in `microgrid_optimal_dispatch_isMinOn` in `ZenoFree.lean`). The decimal dispatch values quoted in the prose on line 542 ($P^* \approx (19.2112, 104.0474, 11.3250, 5.4164)\text{ kW}$, $f^* \approx -4.9085\text{ \$/kW}$) correspond to $\alpha_2 = 0.0072$ rather than the printed Table 1 entry $\alpha_2 = 0.072$.

## Source & Attribution

- **Title**: *On a Potential Game-theoretic Approach to Event-triggered Distributed Resource Allocation*
- **Author(s)**: Prashant Bansode, Sharad Jadhav, Mukesh Patil, Navdeep Singh
- **Copyright**: Copyright © 2018 Prashant Bansode, Sharad Jadhav, Mukesh Patil, Navdeep Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.08679v1 (`arXiv:1807.08679v1`); arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem and lemma in `Papers.arxiv_1807_08679` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.
- **Formalized scope**: All mathematical definitions, equations, remarks, theorems, corollaries, and proofs in Sections 2–4 (Eqs. (1)–(24), Remarks 1–2, Theorems 4.1, 4.3, and 4.4, Corollary 4.2) and the exact KKT optimization model of the 4-generator microgrid economic dispatch example in Section 4.3 (Table 1, Eqs. (23)–(24)) are formalized. Time-domain numerical ODE simulation plots (Figs. 1–2) are outside the formal scope.
- **Discrepancies**: See `## Formalization Notes` for details and compiling counterexamples covering Theorem 4.1, Corollary 4.2, the quadratic Hessian scaling factor in Section 2.2, Theorem 4.4's explicit hypotheses and asynchronous-reset gap, and the Table 1 vs. prose parameters in Section 4.3.

## Module Map

- [`Basic.lean`](Papers/arxiv_1807_08679/Basic.lean): Population state simplex (`populationSimplex`), scaling equivalence with `Convexity.StdSimplex`, strictly concave quadratic potential games (`quadraticPotential`, `quadraticFitness`), Fréchet derivative (`hasFDerivAt_quadraticPotential`), strict concavity (`quadraticPotential_strict_concave_bound`), and KKT equal-fitness global optimality (`isMaxOn_quadraticPotential_of_equal_fitness`, `separableUtility`).
- [`Replicator.lean`](Papers/arxiv_1807_08679/Replicator.lean): Centralized and distributed replicator vector fields (`centralizedReplicatorField`, `distributedReplicatorField`), state-dependent interaction graph Laplacian $L(p)$ (`stateLaplacian`), uniform spectral norm and Fréchet derivative bounds on $\Delta$ (`spectralNorm_stateLaplacian_le`, `spectralNorm_stateLaplacianDeriv_le`), integrating-factor mass conservation and simplex invariance (`simplex_invariant_of_replicator`, `simplex_invariant_of_distributedReplicator`), fitness consensus operator $N(p) = \Pi L(p)$ (`fitnessOperator`), steady-state concurrency (`hasDerivAt_coord_relat`, `steady_state_concurrent_iff`), and affine sampled-population recovery (`sampledPopulationOfFitness`).
- [`Stability.lean`](Papers/arxiv_1807_08679/Stability.lean): Event-triggered fitness dynamics (`eventTriggeredFitnessField`), unshifted and shifted disagreement weighted quadratic Lyapunov functions (`lyapunovCandidate`, `shiftedLyapunovCandidate`, `hasDerivWithinAt_lyapunovCandidate`, `hasDerivWithinAt_shiftedLyapunovCandidate`), exact weighted dissipation and time-varying right-derivative exponential decay (`lyapunov_dissipation_bound`, `lyapunov_dissipation_bound_on_simplex`, `shifted_lyapunov_dissipation_bound`, `lyapunovCandidate_exp_decay_along_eventTriggered`, `shiftedLyapunovCandidate_exp_decay_along_eventTriggered`, corresponding to Theorem 4.1), zero-dissipation steady-state characterization (`dissipation_eq_zero_iff_consensus`, `shifted_dissipation_eq_zero_iff_consensus`, `hasDerivWithinAt_shiftedLyapunovCandidate_eq_zero_iff`, corresponding to Corollary 4.2), connected-component Laplacian decomposition (`dotProduct_stateLaplacian_mulVec_eq_sum_components`), isolated-strategy invariance (`stateLaplacian_row_col_zero_of_coord_zero`), and compiling counterexamples (`theorem2_unweighted_counterexample`, `theorem2_consensus_counterexample`, `cor1_unshifted_counterexample`).
- [`ZenoFree.lean`](Papers/arxiv_1807_08679/ZenoFree.lean): Riccati comparison bound (`riccatiMajorant`, `riccati_comparison_bound`), unconditional Euclidean norm-ratio right-derivative inequality (`hasDerivWithinAt_norm_ratio_le`), centralized minimum inter-event time and Zeno exclusion (`centralizedMinInterEventTime`, `centralized_inter_event_time_ge`, `centralized_inter_event_time_ge_of_trajectory`, `centralized_zeno_free`, Theorem 4.3), decentralized per-agent minimum inter-event time, Zeno exclusion, and asynchronous-reset witness (`decentralizedMinInterEventTime`, `decentralized_inter_event_time_ge`, `decentralized_zeno_free`, `decentralized_not_exists_strictMono_events`, `decentralized_async_reset_nonzero_norm_example`, Theorem 4.4), and exact rational KKT optimality for the 4-generator microgrid economic dispatch problem (`microgridOptimalDispatch`, `microgrid_optimal_dispatch_isMinOn`).
