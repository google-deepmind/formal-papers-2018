# UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, convex subproblem decomposition, closed-form optimal offloading and CPU-frequency allocation, successive convex approximation (SCA) surrogate lower bound, KKT inheritance, and alternating optimization convergence analysis from Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design* (`arXiv:1802.03906v1`).

## Formalization Notes

The notes below record three typographical discrepancies identified in Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design* (`arXiv:1802.03906v1`, `ICC4.tex`) during Lean 4 formalization, together with their verified repairs.

### 1. Omitted Factor of $K$ in the $C1$ Multiplier Term of Equation (13) and Spurious Factor of $K$ in Equation (8c)

- **Location**: `arXiv:1802.03906v1`, Section III.B Equation (8c) (`ICC4.tex:145`), Equation (13) (`ICC4.tex:196`), and Appendix A Equation (14b) (`ICC4.tex:301`).
- **Source statement**: In Problem $\mathrm{P}_1$, constraint $C1$ (`ICC4.tex:102`) reads
  $$\sum_{n=1}^N \frac{\lambda K f_k[n]}{M} + \sum_{n=1}^{N-1} l_k[n] = R_k, \quad k \in \mathcal{K},$$
  where $\lambda = T/(KN)$ is the per-user TDMA sub-slot duration (`ICC4.tex:75`). In the displayed Lagrangian $L(\Xi_1)$ in Equation (13) (`ICC4.tex:196`), the $\mu_k$ term is printed as
  $$\sum_{k=1}^K \mu_k \left[R_k - \sum_{n=1}^N \frac{\lambda f_k[n]}{M} - \sum_{n=1}^{N-1} l_k[n]\right],$$
  omitting the factor $K$ in $\frac{\lambda K f_k[n]}{M}$. Differentiating with respect to $f_k[n]$ in Appendix A Equation (14b) (`ICC4.tex:301`) then produces Equation (8c) (`ICC4.tex:145`) printed as
  $$f_k^{\mathrm{opt}}[n] = \sqrt{\frac{\mu_k}{3 \gamma_c M K \sum_{j=n}^N \nu_{k,j}}},$$
  which carries an extra factor of $K$ in the denominator whenever $K > 1$.
- **Repair & Lean verification**: Differentiating the true Lagrangian of Problem $\mathrm{P}_2$ (`SystemParams.lagrangianP2` in `OffloadingConvexity.lean`) gives
  $$\frac{\partial L}{\partial f_k[n]} = -\frac{\mu_k \lambda K}{M} + 3 \gamma_c K \lambda \left(\sum_{j=n}^N \nu_{k,j}\right) (f_k[n])^2 = 0 \implies f_k^{\mathrm{opt}}[n] = \sqrt{\frac{\mu_k}{3 \gamma_c M \sum_{j=n}^N \nu_{k,j}}}.$$
  This is formalized in `OffloadingDerivatives.lean` (`SystemParams.hasDerivAt_lagrangianP2_userFreq`) and `OffloadingTheorem1.lean` (`SystemParams.optUserFreq`, `SystemParams.theorem1_stationarity_iff`, `SystemParams.theorem1_isOptimalP2`). The literal printed formulas are preserved for comparison as `SystemParams.printedLagrangianP2` (`OffloadingConvexity.lean`) and `SystemParams.optUserFreqPrinted` (`OffloadingTheorem1.lean`), and `kktWitness_optUserFreqPrinted_ne` (`OffloadingMonotonicity.lean`) proves on a concrete $K = 2, N = 2$ KKT-feasible system (`kktWitnessParams`, `kktWitnessTraj`, `kktWitnessDual`) that `optUserFreq` and `optUserFreqPrinted` disagree strictly (instantiated at user $k = 0$, slot $n = 0$, with the same $1/\sqrt{K}$ factor separating them for every $k, n$).

### 2. Double Summation over Cumulative Harvested Energy $E_k[i]$ in Constraint $C2$ and Equation (13)

- **Location**: `arXiv:1802.03906v1`, Section III.A Constraint $C2$ (`ICC4.tex:103`) and Equation (13) (`ICC4.tex:197`).
- **Source statement**: Section II Equation (2) (`ICC4.tex:71–74`) defines $E_k[n] = \sum_{i=1}^n \frac{T \eta h_k[i] P_u}{N}$ as the cumulative energy harvested by user $k$ over slots $1, \dots, n$, whereas $E_{k,l}[i]$ and $\lambda P_k[i]$ are single-slot consumed energies. In Constraint $C2$ (`ICC4.tex:103`) and the $\nu_{k,n}$ term of Equation (13) (`ICC4.tex:197`), the right-hand side is printed as $\sum_{i=1}^n E_k[i]$ instead of $E_k[n]$, whereas Theorem 2 (`ICC4.tex:170`) and Problem $\mathrm{P}_4$ (`ICC4.tex:189`) use the intended single cumulative sum $E_k[n] = \sum_{i=1}^n \frac{K \lambda \eta P_u \beta_0}{H^2 + \|\mathbf{q}_u[i] - \mathbf{q}_k\|^2}$.
- **Repair & Lean verification**: `SystemParams.harvestedEnergy` (`SystemModel.lean`) models the cumulative harvested energy $E_k[n]$ from Equation (2), `SystemParams.ConstraintC2` (`SystemModel.lean`) uses $E_k[n]$ as the cumulative energy causality bound matching Theorem 2 and $\mathrm{P}_4$ (`TrajectorySurrogate.lean`), and `SystemParams.printedLagrangianP2` (`OffloadingConvexity.lean`) records the literal double-summed expression from Equation (13).

### 3. Vanishing Inner-Loop Termination Test in Algorithm 1 (Table 1)

- **Location**: `arXiv:1802.03906v1`, Section III.C Table 1 (`ICC4.tex:221`).
- **Source statement**: In the inner SCA loop (`Repeat 2`) of Algorithm 1 in Table 1 (`ICC4.tex:221`), the stopping condition is printed as
  $$\sum_{n=1}^N \left\|\mathbf{q}_u^j[n] - \mathbf{q}_u^j[n]\right\| \le \xi,$$
  where both terms carry the same upper iteration index $j$, so the left-hand side vanishes identically for every trajectory $\mathbf{q}_u^j$.
- **Repair & Lean verification**: The intended consecutive-iterate trajectory change $\sum_{n=1}^N \|\mathbf{q}_u^j[n] - \mathbf{q}_u^{j-1}[n]\| \le \xi$ is formalized as `SystemParams.algorithm1InnerStoppingCriterion` in `TrajectoryConvergence.lean`.

## Source & Attribution

- **Title**: *UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design*
- **Author(s)**: Fuhui Zhou, Yongpeng Wu, Haijian Sun, Zheng Chu
- **Copyright**: Copyright © 2018 Fuhui Zhou, Yongpeng Wu, Haijian Sun, Zheng Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.03906 (`arXiv:1802.03906v1`); arXiv eess.SP (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_1802_03906` across seven Lean 4 modules:

- [`Papers/arxiv_1802_03906/SystemModel.lean`](Papers/arxiv_1802_03906/SystemModel.lean): System parameters (`SystemParams`), TDMA slot duration $\lambda = T/(KN)$, line-of-sight channel power gain $h_k[n]$ (Equation (1)), cumulative harvested energy $E_k[n]$ (Equation (2)), user transmit power $P_k[n]$ (Equation (3)), local and UAV computation energies $E_{k,l}[n], E_{u,o}[n]$ (Equations (4a)–(4b)), UAV speed and propulsion energy $v_u[n], E_s[n]$ (Equations (5a)–(5b)), joint energy minimization problem $\mathrm{P}_1$ with constraints $C1$–$C8$ (Equations (6a)–(6i)), Section IV benchmark trajectories (`straightLineTrajectory`, `semicircularTrajectory`), and Table II benchmark feasibility witness.
- [`Papers/arxiv_1802_03906/OffloadingConvexity.lean`](Papers/arxiv_1802_03906/OffloadingConvexity.lean): Resource-allocation subproblem $\mathrm{P}_2$ for fixed UAV trajectory (Equations (7a)–(7b)), equivalence with $\mathrm{P}_1$ at fixed trajectory, convexity of the objective and feasible region on `AllocVec`, Lagrangian $L(\Xi_1)$ (repaired and literal printed Equation (13)), and nonlinear program embedding (`p2NonlinearProgram`).
- [`Papers/arxiv_1802_03906/OffloadingDerivatives.lean`](Papers/arxiv_1802_03906/OffloadingDerivatives.lean): Separable decomposition of `lagrangianP2`, exact Appendix A partial derivatives with respect to $l_k[n]$, $f_k[n]$, and $f_u[n]$ (Equations (14a)–(14b), (15a)–(15b)), and convexity of `lagrangianP2` on nonnegative CPU frequencies when $\nu_{k,n} \ge 0$.
- [`Papers/arxiv_1802_03906/OffloadingTheorem1.lean`](Papers/arxiv_1802_03906/OffloadingTheorem1.lean): Theorem 1 closed-form optimal offloading bits $l_k^{\mathrm{opt}}[n]$ (Equation (8a)), UAV CPU frequency $f_u^{\mathrm{opt}}[n]$ (Equation (8b)), and user CPU frequency $f_k^{\mathrm{opt}}[n]$ (amended Equation (8c) alongside literal printed `optUserFreqPrinted`), stationarity equivalence (`theorem1_stationarity_iff`), and global optimality for $\mathrm{P}_2$ (`theorem1_isOptimalP2`).
- [`Papers/arxiv_1802_03906/OffloadingMonotonicity.lean`](Papers/arxiv_1802_03906/OffloadingMonotonicity.lean): Non-degenerate $K = 2, N = 2$ KKT witness (`kktWitness_isOptimalP2`), strict separation between `optUserFreq` and `optUserFreqPrinted` (`kktWitness_optUserFreqPrinted_ne`), and Remark 1 monotonicity properties (`optUavFreq_monotone`, `cumulativeOffloadBits_monotone`, `optOffloadBits_strictMono_channelGain`, `optOffloadBits_strictAnti_dist`).
- [`Papers/arxiv_1802_03906/TrajectorySurrogate.lean`](Papers/arxiv_1802_03906/TrajectorySurrogate.lean): Trajectory optimization subproblem $\mathrm{P}_3$ (Equations (9a)–(9b)), convexity of `p3Obj` and $C6 \cap C7$, straight-line lower bound (`straightLineTrajectory_p3Obj_le_of_constraintC7`), first-order convexity inequality for $a/(b+z)$ (Equation (11)), Theorem 2 global concave lower bound on cumulative harvested energy (Equations (10a)–(10b)), and convex surrogate problem $\mathrm{P}_4$ (Equations (12a)–(12c)).
- [`Papers/arxiv_1802_03906/TrajectoryConvergence.lean`](Papers/arxiv_1802_03906/TrajectoryConvergence.lean): Smooth nonlinear program representations (`p3NonlinearProgram`, `p4NonlinearProgram`), exact Fréchet derivative matching at the expansion trajectory (`hasFDerivAt_p4_eq_p3_at_self`), KKT inheritance from $\mathrm{P}_4$ to $\mathrm{P}_3$ (`isKKTPoint_p3_of_p4`), inner SCA descent and convergence (`sca_step_descent`, `sca_sequence_antitone_tendsto`), outer alternating optimization convergence for Algorithm 1 (`Algorithm1Iter`, `algorithm1_antitone_and_tendsto`), and non-vacuity witnesses.

## Scope

- All mathematical definitions, lemmas, theorems, remarks, and Appendix A derivations in Sections II, III, IV (benchmark trajectory schemes and parameters), and Appendix A of `arXiv:1802.03906v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section IV numerical simulation plots (Figures 2–4) report empirical simulation curves rather than mathematical claims and are outside the scope of formal proof, while the Section IV benchmark trajectory constructions (`straightLineTrajectory`, `semicircularTrajectory`) and Table II system parameters (`benchmarkSystemParams`) are formalized and verified feasible.
- Three minor typographical discrepancies in `arXiv:1802.03906v1` are documented with verified repairs and counterexamples in `## Formalization Notes`.
