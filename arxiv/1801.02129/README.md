# Placement of EV Charging Stations --- Balancing Benefits among Multiple Entities (`arXiv:1801.02129v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model and theoretical results in Chao Luo, Yih-Fang Huang, and Vijay Gupta, *Placement of EV Charging Stations---Balancing Benefits among Multiple Entities* (`arXiv:1801.02129v1`).

## Formalization Notes

Source: Chao Luo, Yih-Fang Huang, and Vijay Gupta, *Placement of EV Charging Stations---Balancing Benefits among Multiple Entities* (`arXiv:1801.02129v1`, compiled `manuscript.tex`).

- **Electricity purchase cost notation in Eqs. (1)–(2)** (`manuscript.tex`, Section II): Eqs. (1) and (2) write the electricity purchase cost term as $\mathrm{diag}[C_k]\Psi_k^{\mathrm{T}} S_k$, which multiplies the $L \times L$ diagonal matrix $\mathrm{diag}[C_k]$ by the scalar inner product $\Psi_k^{\mathrm{T}} S_k$. As confirmed by the first-order conditions in Eqs. (19)–(21) (where candidate location $j$ enters with margin $(p_k - c_{j,k})\psi_{j,k}s_{j,k}$), the intended scalar quantity is $\Psi_k^{\mathrm{T}} \mathrm{diag}[C_k] S_k = \sum_{j=1}^L c_{j,k}\psi_{j,k}s_{j,k}$. Accordingly, `Papers.arxiv_1801_02129.providerRevenue` and `Papers.arxiv_1801_02129.providerProfit` (`DemandAndGrid.lean`) formalize the scalar purchase cost $\sum_{j=1}^L c_{j,k}\psi_{j,k}s_{j,k}$ (with `providerRevenue_eq_sum` verifying $R_k = \sum_{j=1}^L (p_k - c_{j,k})\psi_{j,k}s_{j,k}$).
- **Bus summation upper index in Eqs. (16)–(17)** (`manuscript.tex`, Section IV): Section IV introduces a power system with $M$ generators and $D$ buses (substations), while Eqs. (16) and (17) write the upper summation limit as $N$ (the EV count from Section II and Table I) rather than $D$. Because the bus voltage magnitudes $|v_k|$, admittance entries $G_{ik}, B_{ik}$, and voltage angles $\phi_{ik}$ are indexed over the $D$ buses, `Papers.arxiv_1801_02129.IsActivePowerBalanced` and `Papers.arxiv_1801_02129.IsReactivePowerBalanced` (`DemandAndGrid.lean`) sum over `k : Fin D`.

## Source & Attribution

- **Title**: *Placement of EV Charging Stations --- Balancing Benefits among Multiple Entities*
- **Author(s)**: Chao Luo, Yih-Fang Huang, Vijay Gupta
- **Copyright**: Copyright © 2018 Chao Luo, Yih-Fang Huang, Vijay Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.02129 (`arXiv:1801.02129v1`); DOI: https://doi.org/10.1109/TSG.2015.2508740; IEEE Transactions on Smart Grid, vol. 8, no. 2, pp. 759 - 768, 2015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **Problem formulation (Section II, Eqs. (1)–(8))**: binary placement policies $S_k \in \{0,1\}^L$, operating revenue $R_k$, total profit $\Pi_k$, grid-disturbance-penalized utility $U_k = \Pi_k - w B_k$, Quality-of-Service averages $(\Upsilon_k, \Xi_k)$, and stage-$T$ constrained expected-utility optimality.
  - **Nested logit charging demand (Section III, Eqs. (9)–(15))**: observable utility decomposition $\overline{U}_{j,k}^n = \overline{W}_k^n + \overline{V}_{j,k}^n$, nested logit choice probabilities $\Phi_{j,k}^n$, normalization $\sum_{k=1}^3 \sum_{j=1}^L \Phi_{j,k}^n = 1$, exact own-price partial derivative $\partial \Phi_{j,k}^n / \partial p_k$, and aggregated charging demand $\psi_{j,k} = \sum_{n=1}^N q_n \Phi_{j,k}^n$.
  - **Power grid integration impact (Section IV, Eqs. (16)–(18))**: steady-state AC active and reactive bus power balance equations and the $L^2$-squared generator deviation metric $B = \|\mathbf{P}_{\mathrm{g}}^{\mathrm{base}} - \mathbf{P}_{\mathrm{g}}^{\mathrm{EV}}\|_2^2 + \|\mathbf{Q}_{\mathrm{g}}^{\mathrm{base}} - \mathbf{Q}_{\mathrm{g}}^{\mathrm{EV}}\|_2^2$ on `EuclideanSpace ℝ (Fin M)`.
  - **Spatial competition and Bayesian game (Section V, Eqs. (19)–(24); Section VI, Algorithm 1)**: derivation of the Bertrand pricing first-order conditions $\partial \Pi_k / \partial p_k = 0$, **Theorem 1 (Strategy Decision Condition)** characterizing optimality of placement strategy $l$ via membership of the type vector $\Theta_k \in \mathbb{R}_+^L$ in the hypervolume $\mathcal{H}(l)$, convexity and pairwise disjointness of $\mathcal{H}(l)$, unilateral best-response optimality, generic uniqueness outside tie hyperplanes, Algorithm 1 step 3(b) optimal deployment selection, and an explicit non-degenerate $L = 2$ ($2^L = 4$ strategies) inhabitation witness.
- **Empirical software & simulation boundary**: Section VI describes the Java/Repast simulator (*EV Virtual City 1.0*) and numerical simulation outputs on the San Pedro District of Los Angeles / IEEE 118-bus system using MATPOWER and 2009 NHTS survey data; those empirical software artifacts and numerical plots contain no mathematical theorem statements beyond Algorithm 1's deployment objective.

## Module Map

- `Papers/arxiv_1801_02129/DemandAndGrid.lean`: nested logit utilities and choice probabilities, charging demand, AC power flow balance, generator $L^2$-squared disturbance metric, and provider profit/utility/QoS definitions.
- `Papers/arxiv_1801_02129/BayesianPlacement.lean`: Bertrand pricing first-order conditions, Theorem 1 (Strategy Decision Condition), decision hypervolume geometry, unilateral best-response characterization, and Algorithm 1 deployment optimality.
