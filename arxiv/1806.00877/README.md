# Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual Optimization

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hoi-To Wai, Zhuoran Yang, Zhaoran Wang, and Mingyi Hong, *Multi-Agent
Reinforcement Learning via Double Averaging Primal-Dual Optimization* (`arXiv:1806.00877v4`).

All theoretical results in the compiled paper—Section 2 (multi-agent MDP policy evaluation,
population and empirical MSPBE, Fenchel duality, and primal-dual saddle-point reformulation),
Section 3 (centralized batch primal-dual gradient descent, the `PD-DistIAG` double-averaging
algorithm, Lemma 1, and Theorem 1 Parts 1 and 2), and Appendix A (spectral analysis of the saddle
block matrix ${\bm G}$, coupled $3 \times 3$ delayed Lyapunov inequality system, Lemma 2, Lemma 3,
and Appendix A.2)—are formally proved under standard Lean axioms. Section 4 and Appendix B report
empirical `mountaincar` numerical experiments and contain no mathematical theorems.

Eight repairable formula, assumption, and statement discrepancies in `arXiv:1806.00877v4` were
identified during formalization; each is accompanied by a verified witness or counterexample and a
sharp repair in [Formalization Notes](#formalization-notes) so that all downstream results and
Theorem 1 hold unconditionally.

## Source & Attribution

- **Title**: *Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual Optimization*
- **Author(s)**: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang, Mingyi Hong
- **Copyright**: Copyright © 2018 Hoi-To Wai, Zhuoran Yang, Zhaoran Wang, Mingyi Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.00877 (`arXiv:1806.00877v4`); arXiv cs.LG (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1806_00877`.

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1806_00877/Defs.lean` | Multi-agent MDP reward aggregation, linear value approximation, population and empirical MSPBE, primal-dual saddle objective, `HasFullRankEmpiricalMatrices`, `dualStepRatio`, and `blockVec`. |
| `Papers/arxiv_1806_00877/Algorithm.lean` | `PD-DistIAG` algorithm (`visitCounter`, `pdDistIAGRun`, `pdPrimal`, `pdDual`, `pdPrimalTracker`, `pdDualTracker`), consensus Lyapunov functions, `consensusRate`, `IsBoundedSampleDelay`, and Lemma 1 (`avgPrimalTracker_eq_double_avg`). |
| `Papers/arxiv_1806_00877/ProblemFormulation.lean` | Bellman equation and uniqueness, population/empirical MSPBE quadratic equivalence and unique minimizers, Fenchel duality, unique primal-dual saddle point, doubly stochastic consensus weight witnesses, and Section 2 discrepancy witnesses (`exists_shiftedPolicyValue_ne_mdpPolicyValue`, `regularization_scaling_discrepancy`). |
| `Papers/arxiv_1806_00877/DelayedSystem.lean` | Appendix A.1 Lemma 2 (`delayed_matrix_ineq_linear_convergence`, `delayed_matrix_ineq_rpow_decay`) and Lemma 3 (`lyapunovDelayMatrix`, primitivity via `Q^4 > 0` / `Q^5 > 0`, `Q^2` counterexample, characteristic polynomial factorization, `perronRoot_lyapunovDelayMatrix_le_sigmaStar`, `exists_stepsize_perronRoot_lt_one`, and `perronRoot_le_one_sub_of_geometric`). |
| `Papers/arxiv_1806_00877/SaddleMatrix.lean` | Block saddle matrix `G`, sample matrices `G_p`, optimality condition (`saddleMatrixG_mulVec_sol_eq`), Appendix A.2 identity (`centralGrad_blockVec_eq_saddleMatrixG_mulVec`), orthogonal consensus/disagreement decomposition (`saddleOrth`), $N$-independent norm bounds, and sharp real eigenvalue bounds (`reducedSaddleMatrixG0_eigenvalue_bounds`). |
| `Papers/arxiv_1806_00877/SaddleSpectrum.lean` | Complex eigenvalue reality (`reducedSaddleMatrixG0_no_nonreal_eigenvalue`), real diagonalizability (`reducedSaddleMatrixG0_isDiagonalizable`), uniform $N$-independent diagonalization bounds for `G` (`saddleMatrixG_isDiagonalizable_uniform`), spectral contraction, Eq. (A.7) factor-of-8 counterexample (`eigen_G_factor_eight_counterexample`), and centralized batch linear convergence (`centralized_batch_linear_convergence`). |
| `Papers/arxiv_1806_00877/LyapunovBounds.lean` | Primal-dual error recursion (`pdIterErrVec_succ_eq`), gradient-difference telescoping (`gradDiff_eq_sum_saddleMatrixGp_add_residual`), transformed error bound (`norm_transformedErrVec_succ_le`), and primal consensus bound (`consensusError_succ_le`). |
| `Papers/arxiv_1806_00877/LyapunovSystem.lean` | Gradient-tracker consensus bound (`gradConsensusError_succ_le`) and the full $3 \times 3$ coupled delayed Lyapunov inequality system (`pdLyapunovVec_succ_le`). |
| `Papers/arxiv_1806_00877/Convergence.lean` | Consensus norm equivalence (`consensusError_le_avg_and_avg_le`), cyclical sample selection (`cyclicalSampleSeq_isBoundedSampleDelay`), Theorem 1 Part 1 (`pdDistIAG_linear_convergence`, asymptotic convergence `pdDistIAG_tendsto_saddlePoint`), Theorem 1 Part 2 (`pdDistIAG_geometric_graph_rate`), and joint multi-agent MDP non-vacuity witness (`pdDistIAG_nonvacuity_witness`). |
| `Papers/arxiv_1806_00877/AppendixAntisymmetric.lean` | Explicit $N = 2$, $M = 1$, $d = 1$ eigen-decomposition and antisymmetric `PD-DistIAG` closed-form trajectory helpers (`errW`, `consensusRate_errW`). |
| `Papers/arxiv_1806_00877/AppendixErrata.lean` | Concrete counterexamples refuting the three Appendix A coefficient discrepancies (`eg_fin_inv_beta_counterexample`, `eg_fin_two_coeff_counterexample`, `defq_Unorm_vs_UinvNorm_counterexample`). |

## Source Correspondence

| Paper Item | Source Location | Formal Declaration (`Papers.arxiv_1806_00877`) |
| --- | --- | --- |
| Bellman equation & uniqueness | `problem.tex:65-74` (Eq. (3)) | `mdpPolicyValue_globalReward_bellman`, `existsUnique_mdpPolicyValue_globalReward_bellman` |
| Population MSPBE quadratic form & uniqueness | `problem.tex:92-120` (Eqs. (4)–(5)) | `populationMSPBE_eq_quadratic`, `existsUnique_min_populationMSPBE` |
| Fenchel duality & primal-dual saddle point | `problem.tex:178-223` (Eqs. (8)–(10)) | `fenchel_duality_local_mspbe`, `primalDualObj_sup_eq_avg_empiricalMSPBE`, `existsUnique_saddlePoint_primalDualObj` |
| Centralized batch primal-dual convergence | `algorithm_betterProof.tex:31-40` (Eq. (11)) | `centralized_batch_linear_convergence` |
| Algorithm 1 (`PD-DistIAG`) | `algorithm_betterProof.tex:64-102` (Algorithm 1, Eqs. (12)–(15)) | `visitCounter`, `pdDistIAGRun`, `pdPrimal`, `pdDual`, `pdPrimalTracker`, `pdDualTracker` |
| Lemma 1 (double-averaging tracking) | `algorithm_betterProof.tex:144-150` (Lemma 1, Eq. (16)) | `avgPrimalTracker_eq_double_avg` |
| Assumption A1 & cyclical sampling | `algorithm_betterProof.tex:269-277` (Assumption A1) | `IsBoundedSampleDelay`, `cyclicalSampleSeq_isBoundedSampleDelay` |
| Assumption A2 (full rank) | `algorithm_betterProof.tex:283-285` (Assumption A2) | `HasFullRankEmpiricalMatrices` |
| Theorem 1 (Part 1 — global linear & asymptotic convergence) | `algorithm_betterProof.tex:290-315` (Theorem 1) | `pdDistIAG_linear_convergence`, `pdDistIAG_tendsto_saddlePoint` |
| Theorem 1 (Part 2 — geometric graph rate) | `algorithm_betterProof.tex:303-306`, `append_betterProof_typo.tex:27-30` (Theorem 1 / Appendix A Theorem) | `pdDistIAG_geometric_graph_rate` |
| Joint MDP non-vacuity witness | Theorem 1 standing hypotheses | `pdDistIAG_nonvacuity_witness` |
| Optimality system & Appendix A.2 identity | `append_betterProof_typo.tex:37-61, 118, 811-844` (Eqs. (A.1), (A.6), Appendix A.2) | `saddleMatrixG_mulVec_sol_eq`, `centralGrad_blockVec_eq_saddleMatrixG_mulVec` |
| Spectral bounds & uniform eigen-decomposition of ${\bm G}$ | `append_betterProof_typo.tex:128-148` (Eqs. (A.7)–(A.8); `saddleMatrixG_isDiagonalizable_uniform` proves uniform $N, M$-independent conditioning bounds `Unorm, UinvNorm` as required by Theorem 1 rather than the explicit closed-form constants printed in Eq. (A.8)) | `reducedSaddleMatrixG0_eigenvalue_bounds`, `saddleMatrixG_isDiagonalizable_uniform` |
| Coupled $3 \times 3$ delayed Lyapunov system | `append_betterProof_typo.tex:269-436` (Eqs. (A.22), (A.24), (A.32)–(A.34)) | `norm_transformedErrVec_succ_le`, `consensusError_succ_le`, `gradConsensusError_succ_le`, `pdLyapunovVec_succ_le` |
| Lemma 2 (delayed vector inequality system) | `append_betterProof_typo.tex:452-474` (Lemma 2, Eq. (A.35)) | `delayed_matrix_ineq_linear_convergence`, `delayed_matrix_ineq_rpow_decay` |
| Lemma 3 (properties & spectral radius of ${\bm Q}$) | `append_betterProof_typo.tex:628-633` (Lemma 3, Eqs. (A.34), (A.43), (A.45)–(A.46)) | `lyapunovDelayMatrix_isPrimitive`, `lyapunovDelayMatrix_isIrreducible`, `exists_stepsize_perronRoot_lt_one`, `perronRoot_le_one_sub_of_geometric` |

## Formalization Notes

This section records eight repairable formula, assumption, and statement discrepancies identified
in Hoi-To Wai, Zhuoran Yang, Zhaoran Wang, and Mingyi Hong, *Multi-Agent Reinforcement Learning
via Double Averaging Primal-Dual Optimization* (`arXiv:1806.00877v4`), together with concrete
Lean-verified witnesses and counterexamples under all standing hypotheses and the sharp repairs
used to complete the formalization of all downstream theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All 8 items below are repairable discrepancies: the main results of the paper (Lemma 1, Lemma 2,
Lemma 3, centralized primal-dual linear convergence, and Theorem 1 Parts 1 and 2) all hold after
applying the sharp repairs documented here.

---

### 1. Discount-exponent shift between the value function series and Bellman equation

- **Source location**: `problem.tex:56-67` (Eq. (2) vs Eq. (3), `arXiv:1806.00877v4`).
- **Issue**: Eq. (2) defines the policy value function as
  $V^{\bm{\pi}}({\bm s}) = \mathbb{E}\bigl[\sum_{p=1}^{\infty} \gamma^p {\cal R}_c^{\bm{\pi}}({\bm s}_p) \mid {\bm s}_1 = {\bm s}, \bm{\pi}\bigr]$,
  starting at $\gamma^1$, whereas Eq. (3) states the unshifted Bellman equation
  ${\bm V}^{\bm{\pi}} = {\bm R}_c^{\bm{\pi}} + \gamma {\bm P}^{\bm{\pi}} {\bm V}^{\bm{\pi}}$
  (which corresponds to $\sum_{p=0}^{\infty} \gamma^p$). Whenever $0 < \gamma < 1$ and
  ${\bm R}_c^{\bm{\pi}} \neq 0$, the shifted series satisfies
  ${\bm V}_{\text{shifted}} = \gamma {\bm V}^{\bm{\pi}} = \gamma({\bm R}_c^{\bm{\pi}} + {\bm P}^{\bm{\pi}} {\bm V}_{\text{shifted}}) \neq {\bm R}_c^{\bm{\pi}} + \gamma {\bm P}^{\bm{\pi}} {\bm V}_{\text{shifted}}$.
- **Verified counterexample**: `Papers.arxiv_1806_00877.shiftedPolicyValue_ne_mdpPolicyValue` and
  `Papers.arxiv_1806_00877.exists_shiftedPolicyValue_ne_mdpPolicyValue` in
  `Papers/arxiv_1806_00877/ProblemFormulation.lean` (single-state, single-agent MDP with
  $\gamma = 1/2$ and unit reward).
- **Repair**: Formalize the unshifted policy value function via canonical
  `ProbabilityTheory.mdpPolicyValue` (which uniquely solves Eq. (3), proved in
  `mdpPolicyValue_globalReward_bellman` and `existsUnique_mdpPolicyValue_globalReward_bellman`),
  while also establishing the exact identity `shiftedPolicyValue_eq_gamma_smul` and shifted
  Bellman equation `shiftedPolicyValue_bellman` for the $\sum_{p=1}^\infty \gamma^p$ series.

---

### 2. Regularization factor $\rho$ vs $\rho/2$ between empirical MSPBE and the primal-dual objective

- **Source location**: `problem.tex:92-108, 147, 182, 196-198` (Eqs. (4), (5), (7), (8), (9)) vs
  `problem.tex:216-219` (Eq. (10), `arXiv:1806.00877v4`).
- **Issue**: Eqs. (4)–(9) include the regularization term $+\rho \|\bm{\theta}\|^2$, whereas
  Eq. (10) defines the saddle objective using $+\frac{\rho}{2}\|\bm{\theta}\|^2$ (whose primal
  gradient is $\rho \bm{\theta} + {\bm A}_p^\top {\bm w}_i$, used consistently throughout Section 3
  and Appendix A). For $\rho > 0$, minimizing the saddle objective Eq. (10) does not yield the same
  optimal parameter $\bm{\theta}^\star$ as minimizing Eq. (7) with regularization
  $\rho \|\bm{\theta}\|^2$; instead it minimizes the empirical MSPBE with regularization
  $(\rho / 2) \|\bm{\theta}\|^2$.
- **Verified counterexample**: `Papers.arxiv_1806_00877.regularization_scaling_discrepancy` in
  `Papers/arxiv_1806_00877/ProblemFormulation.lean` ($d = N = M = 1$, $\hat{\bm A} = \hat{\bm C} = 1$,
  $\hat{\bm b} = 1$, $\rho = 1$: the unique minimizer of Eq. (7) with $+\rho\|\bm{\theta}\|^2$
  is $\theta_1 = 1/3$, while the unique primal saddle component of Eq. (10) is $\theta_2 = 1/2$).
- **Repair**: Prove the exact Fenchel-duality and saddle-point equivalence between
  `primalDualObj` (Eq. (10)) and `empiricalMSPBE` with regularization parameter $\rho / 2$
  (`primalDualObj_sup_eq_avg_empiricalMSPBE`, `centralGrad_zero_iff_isMinOn_empiricalMSPBE`,
  `existsUnique_saddlePoint_primalDualObj`). All algorithmic and convergence results in Section 3
  and Appendix A use the exact primal-dual objective Eq. (10).

---

### 3. Omitted factor of $8$ in the upper eigenvalue bound for ${\bm G}$

- **Source location**: `append_betterProof_typo.tex:134-137` (Eq. (A.7), `arXiv:1806.00877v4`).
- **Issue**: Eq. (A.7) claims
  $\lambda_{\sf max}({\bm G}) \le \bigl|\lambda_{\sf max}(\hat{\bm C}) / \lambda_{\sf min}(\hat{\bm C})\bigr| \lambda_{\sf max}(\rho {\bm I} + \hat{\bm A}^\top \hat{\bm C}^{-1} \hat{\bm A})$,
  omitting the factor of $8$ coming from
  $\beta = 8(\rho + \lambda_{\sf max}(\hat{\bm A}^\top \hat{\bm C}^{-1} \hat{\bm A})) / \lambda_{\sf min}(\hat{\bm C})$
  (`append_betterProof_typo.tex:131`). Because the $(2,2)$ block of ${\bm G}$ is $\beta \hat{\bm C}$,
  eigenvalues of ${\bm G}$ can reach up to $8 (\lambda_{\sf max}(\hat{\bm C})/\lambda_{\sf min}(\hat{\bm C})) (\rho + \lambda_{\sf max}(\hat{\bm A}^\top \hat{\bm C}^{-1} \hat{\bm A}))$.
- **Verified counterexample**: `Papers.arxiv_1806_00877.eigen_G_factor_eight_counterexample` in
  `Papers/arxiv_1806_00877/SaddleSpectrum.lean` ($d = N = 1$, $\hat{\bm A} = \hat{\bm C} = 1$,
  $\rho = 0$, $\beta = 8$: ${\bm G}$ has real eigenvalue $\sigma = 4 + 2\sqrt{2} \approx 6.828 > 1$,
  whereas the stated bound evaluates to $1$).
- **Repair**: Prove the sharp upper bound with the factor of $8$,
  $\lambda_{\sf max}({\bm G}) \le 8 (\lambda_{\sf max}(\hat{\bm C}) / \lambda_{\sf min}(\hat{\bm C})) (\rho + \lambda_{\sf max}(\hat{\bm A}^\top \hat{\bm C}^{-1} \hat{\bm A}))$,
  in `reducedSaddleMatrixG0_eigenvalue_bounds` (`SaddleMatrix.lean`) and
  `saddleMatrixG_isDiagonalizable_uniform` (`SaddleSpectrum.lean`). All downstream contraction and
  Theorem 1 results hold verbatim with step-size cap $\gamma \le 1 / \sigma_{\max}$.

---

### 4. Inverted dual step-size scaling $1/\beta$ vs $\beta$ in the gradient-consensus bound and ${\bm Q}(\gamma)$

- **Source location**: `append_betterProof_typo.tex:345, 348-358, 392-401, 424-437, 653-655`
  (unnumbered telescoping display preceding Eq. (A.29), Eqs. (A.29), (A.32), (A.34), and Lemma 3,
  `arXiv:1806.00877v4`).
- **Issue**: Algorithm 1 (`algorithm_betterProof.tex:96, 293`, Eq. (15)) updates
  ${\bm w}_i^{t+1} = {\bm w}_i^t + \gamma_2 {\bm d}_i^t$ with $\gamma_2 = \beta \gamma$. The
  unnumbered telescoping identity immediately before Eq. (A.29) (`append_betterProof_typo.tex:345`)
  wrote $-\gamma / (\beta M)$ instead of $+\beta \gamma / M$, propagating a factor of $1/\beta$
  instead of $\beta$ into Eq. (A.29) and into the coefficients $a_4, a_5$ of Eqs. (A.32), (A.34),
  and Lemma 3. When $\beta > 1$, the bound with $1/\beta$ can be strictly violated.
- **Verified counterexample**: `Papers.arxiv_1806_00877.eg_fin_inv_beta_counterexample` in
  `Papers/arxiv_1806_00877/AppendixErrata.lean` ($N = 2$, $M = 1$, $d = 1$, complete-graph mixing
  matrix ${\bm W} = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, $\hat{\bm A} = 1$,
  $\hat{\bm C} = \frac{1}{10} {\bm I}$, $\rho = 0$, $\beta = 800$, $\gamma = 10^{-3}$, evaluated at
  $t = 3$).
- **Repair**: Replace $1/\beta$ by $\beta$ in `delayCoeff4`, `delayCoeff5`, and
  `lyapunovDelayMatrix` (`DelayedSystem.lean`), and prove `gradConsensusError_succ_le` and
  `pdLyapunovVec_succ_le` (`LyapunovSystem.lean`). Because $\beta$ is independent of $N$, $M$, and
  $\gamma$, Lemma 3 and Theorem 1 (including the geometric-graph asymptotic rate) hold verbatim.

---

### 5. Constant coefficient $2(1+\lambda)/M$ vs $\rho(1+\lambda)/M$ in the gradient-consensus bound and ${\bm Q}(\gamma)$

- **Source location**: `append_betterProof_typo.tex:361-379, 392-401, 424-437, 655`
  (Eqs. (A.30), (A.31), (A.32), (A.34), and $a_6$ in Lemma 3, `arXiv:1806.00877v4`).
- **Issue**: Eq. (A.30) (`append_betterProof_typo.tex:366-367`) correctly has
  $\frac{\rho}{M}[{\cal E}_c(\tau_{p_{t+1}}^t) + \lambda {\cal E}_c(t) + \gamma {\cal E}_g(t)]$,
  but in the next step Eq. (A.31) (`append_betterProof_typo.tex:374`) the factor $\rho$ was
  replaced by $2$, yielding $2(1+\lambda)/M$ in Eqs. (A.31), (A.32), (A.34), and $a_6$ of Lemma 3.
  Whenever $\rho > 2$, the literal bound with $2(1+\lambda)/M$ fails.
- **Verified counterexample**: `Papers.arxiv_1806_00877.eg_fin_two_coeff_counterexample` in
  `Papers/arxiv_1806_00877/AppendixErrata.lean` ($N = 2$, $M = 1$, $d = 1$, $\lambda = 9/10$,
  $\hat{\bm A} = \hat{\bm C} = 1$, $\rho = 10$, $\beta = 88$, evaluated at $t = 3$).
- **Repair**: Use the exact coefficient $\rho(1+\lambda)/M$ in `delayCoeff6` (`DelayedSystem.lean`),
  `gradConsensusError_succ_le`, and `pdLyapunovVec_succ_le` (`LyapunovSystem.lean`). All Lemma 3
  spectral-radius bounds and Theorem 1 convergence statements hold for all $\rho \ge 0$.

---

### 6. Factor $\|{\bm U}\|$ vs $\|{\bm U}^{-1}\|$ in entry $(0,1)$ of ${\bm Q}(\gamma)$

- **Source location**: `append_betterProof_typo.tex:428, 652` (Eq. (A.34) and $a_2, a_3$ in
  Lemma 3) vs `append_betterProof_typo.tex:269-278` (Eq. (A.22), `arXiv:1806.00877v4`).
- **Issue**: Eq. (A.22) (`append_betterProof_typo.tex:278`) correctly defines
  $C_2(\gamma) = \gamma \|{\bm U}^{-1}\| (1 + \gamma \overline{G} M) \sqrt{N}(\rho + \overline{A}\sqrt{\beta N})$,
  carrying $\|{\bm U}^{-1}\|$. When assembling ${\bm Q}$ in Eq. (A.34)
  (`append_betterProof_typo.tex:428`) and $a_2, a_3$ (`append_betterProof_typo.tex:652`),
  $\|{\bm U}^{-1}\|$ was transcribed as $\|{\bm U}\|$. Because ${\bm U}$ is only determined up to
  positive scalar rescaling, replacing $\|{\bm U}^{-1}\|$ by $\|{\bm U}\|$ fails whenever
  $\|{\bm U}\| \ll \|{\bm U}^{-1}\|$.
- **Verified counterexample**: `Papers.arxiv_1806_00877.defq_Unorm_vs_UinvNorm_counterexample` in
  `Papers/arxiv_1806_00877/AppendixErrata.lean` ($N = 2$, $M = 1$, $d = 1$, $\lambda = 4/5$,
  $\hat{\bm A} = 1$, $\hat{\bm C} = \frac{1}{10}{\bm I}$, $\rho = 0$, $\beta = 800$,
  $\gamma = 10^{-6}$, $\|{\bm U}\| \le 1/25$, $\|{\bm U}^{-1}\| \le 100$, evaluated at $t = 3$).
- **Repair**: Use $\|{\bm U}^{-1}\|$ in `delayCoeff2`, `delayCoeff3`, and `lyapunovDelayMatrix`
  (`DelayedSystem.lean`), matching Eq. (A.22) (`norm_transformedErrVec_succ_le` in
  `LyapunovBounds.lean` and `pdLyapunovVec_succ_le` in `LyapunovSystem.lean`). Because the product
  $a_2 a_4$ and $a_3 a_4$ in the characteristic polynomial now depend only on the scale-invariant
  condition number $\|{\bm U}\|\|{\bm U}^{-1}\|$, Lemma 3 and Theorem 1 hold verbatim.

---

### 7. Entrywise positivity of ${\bm Q}^2$ in the proof of Lemma 3

- **Source location**: `append_betterProof_typo.tex:641` (proof of Lemma 3, `arXiv:1806.00877v4`).
- **Issue**: To establish irreducibility of ${\bm Q}$, the proof asserts that ${\bm Q}^2$ is an
  entrywise positive matrix. However, when $\lambda = 0$ (e.g., complete-graph mixing matrix
  ${\bm W} = N^{-1}\mathbf{1}\mathbf{1}^\top$) and $\rho = 0$, we have
  ${\bm Q}_{1,0} = {\bm Q}_{1,1} = {\bm Q}_{2,2} = 0$, so $({\bm Q}^2)_{1,2} = 0$.
- **Verified counterexample**: `Papers.arxiv_1806_00877.lyapunovDelayMatrix_pow_two_not_pos_of_zero`
  in `Papers/arxiv_1806_00877/DelayedSystem.lean`.
- **Repair**: Prove strict entrywise positivity of ${\bm Q}^4$ (for $\gamma \alpha < 1$,
  `lyapunovDelayMatrix_pow_four_pos`) and ${\bm Q}^5$ (for $\gamma \alpha \le 1$,
  `lyapunovDelayMatrix_pow_five_pos`), which unconditionally establishes both primitivity
  (`lyapunovDelayMatrix_isPrimitive`) and irreducibility (`lyapunovDelayMatrix_isIrreducible`) for
  all $\lambda \ge 0$ and $\rho \ge 0$.

---

### 8. Spectral-norm consensus contraction condition vs $\lambda_{\sf max}({\bm W} - N^{-1}\mathbf{1}\mathbf{1}^\top) < 1$

- **Source location**: `algorithm_betterProof.tex:12` (Section 3) and
  `append_betterProof_typo.tex:293` (Appendix A, immediately preceding Eq. (A.24),
  `arXiv:1806.00877v4`).
- **Issue**: The paper defines the consensus contraction factor for a doubly stochastic matrix
  ${\bm W}$ on a connected undirected graph $G$ as
  $\lambda \coloneqq \lambda_{\sf max}({\bm W} - N^{-1}\mathbf{1}\mathbf{1}^\top) < 1$. Literally
  taking the largest algebraic eigenvalue $\lambda_{\sf max}$ does not rule out negative eigenvalues
  of magnitude $1$ on periodic bipartite graphs: for instance, the symmetric doubly stochastic
  matrix ${\bm W} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on the connected $2$-node graph
  $K_2$ satisfies ${\bm W} - \frac{1}{2}\mathbf{1}\mathbf{1}^\top = \begin{pmatrix} -1/2 & 1/2 \\ 1/2 & -1/2 \end{pmatrix}$,
  whose eigenvalues are $0$ and $-1$. Thus $\lambda_{\sf max}({\bm W} - \frac{1}{2}\mathbf{1}\mathbf{1}^\top) = 0 < 1$,
  yet $\|{\bm W} - \frac{1}{2}\mathbf{1}\mathbf{1}^\top\|_2 = 1$, so the matrix fails to contract
  consensus errors in Eqs. (A.24) and (A.26).
- **Verified witness**: `Papers.arxiv_1806_00877.errW 0` in
  `Papers/arxiv_1806_00877/AppendixAntisymmetric.lean` (`errW_mem_doublyStochastic` and
  `consensusRate_errW` establish `errW 0 ∈ doublyStochastic ℝ (Fin 2)` and
  `consensusRate (errW 0) = 1`).
- **Repair**: Formalize the standard spectral-norm consensus rate
  `consensusRate W = ‖W - Matrix.completeConsensus (Fin N)‖ < 1` (i.e.,
  $\|{\bm W} - N^{-1}\mathbf{1}\mathbf{1}^\top\|_2 < 1$) in `Algorithm.lean`, which matches the
  operator-norm contraction step used in Eqs. (A.24) and (A.26) and supports all Theorem 1
  convergence results.
