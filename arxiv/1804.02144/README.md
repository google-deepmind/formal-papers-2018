# Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices (`arXiv:1804.02144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of the mathematical definitions, optimization formulations, theorems, and algorithms in Hazim Shakhatreh and Abdallah Khreishah, *Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices* (`arXiv:1804.02144v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Formalized mathematical scope**:
  - **Section II & Section III (Equations (1)–(5), (9)–(10))**: Free-space path loss $L_i = (4\pi d_i f / c)^2$, FDMA Shannon uplink rate $C_i = B_i \log_2(1 + (p_i / L_i)/N)$, minimum required transmit power $p_i = (2^{R|I|/B} - 1) N L_i = K d_i^2$, full 3D optimization problem (4), optimal altitude reduction $Z_u = z_{\min}$, and reduced 2D objective (10) (see `## Formalization Notes` regarding the 2D box constraints (4.d)–(4.e) in Equation (10)).
  - **Theorem 1 & Algorithm 1 (Equations (6)–(8), Figures 2–3)**: 3D upper half-ball representations of constraints (4.a)–(4.c) with radii $d_1 = \sqrt{P_{\max}/K}$, $d_{2,i} = \sqrt{E_i/(\tau_{\mathrm{th}} K)}$, and $d_i = \min\{d_1, d_{2,i}\}$; Algorithm 1 ("The Convex Set Algorithm") constructing $V$; convexity, closedness, and compactness of $V$ and the box-constrained 2D feasible region; and exact equivalence of global optima between Problem (4) and Problem (10).
  - **Theorem 2 (Equations (11)–(19), Figure 4)**: First and second partial derivatives of the single-user inverse-squared-distance kernel, exact Hessian determinant $(-12\Delta x^2 - 12\Delta y^2 + 4 z_{\min}^2) / D^5$, negative semidefiniteness of the Hessian when $z_{\min} > \sqrt{3} d_{\max}$, and concavity (`ConcaveOn ℝ`) of the reduced 2D objective and total lifetime at $z_{\min}$.
  - **Algorithm 2 (Equations (20)–(21))**: Explicit gradient $\nabla F(X_u, Y_u)$, Euclidean orthogonal projection $[q]^+ = \arg\min_{w \in Q} \|w - q\|_2$ via `Optimization.metricProj`, the bounded-iteration Gradient Projection Algorithm, variational fixed-point characterization, global optimality of fixed points under $z_{\min} > \sqrt{3} d_{\max}$ (lifted to Problem (4)), and an explicit $O(\varepsilon)$ approximate optimality guarantee when the stopping criterion $\|p^n - p^{n+1}\| < \varepsilon$ holds.
  - **Section IV (Table I witness)**: Concrete 200-user instantiation (`tableINetwork` and `tableIFeasibleNetwork`); see `## Formalization Notes` for a numerical parameter discrepancy in Table I's $P_{\max} = 0.5\text{ W}$ (and low-end $E_i$) entries.
- **Out-of-scope empirical plots**: Empirical simulation figures (`Figures 4–6`, MATLAB `rand(200,1)` / `fmincon` runtime plots) are numerical illustrations rather than mathematical theorems; the underlying parameter model is instantiated and verified in `GradientProjection.lean` and `MainResults.lean`.

## Module Map

- [`Papers/arxiv_1804_02144/SystemModel.lean`](Papers/arxiv_1804_02144/SystemModel.lean): System model, path loss, Shannon rate, 3D problem (4), altitude reduction to `z_min`, and reduced 2D problem (10).
- [`Papers/arxiv_1804_02144/FeasibleRegion.lean`](Papers/arxiv_1804_02144/FeasibleRegion.lean): Theorem 1, Algorithm 1 (`convexSetAlgorithm`), 3D upper half-balls, convexity/compactness, and 3D-to-2D optimality equivalence.
- [`Papers/arxiv_1804_02144/Concavity.lean`](Papers/arxiv_1804_02144/Concavity.lean): Theorem 2, partial derivatives, Hessian determinant, negative semidefiniteness, and concavity of `reducedObjective` and `lifetimeAtZMin`.
- [`Papers/arxiv_1804_02144/GradientProjection.lean`](Papers/arxiv_1804_02144/GradientProjection.lean): Algorithm 2 (`gradientProjectionAlgorithm`), orthogonal projection characterization, fixed-point global optimality, stopping-criterion approximation bound, and Table I parameter instances.
- [`Papers/arxiv_1804_02144/MainResults.lean`](Papers/arxiv_1804_02144/MainResults.lean): End-to-end optimality theorem combining Theorems 1–2 and Algorithm 2 on `feasibleRegion2D` and `tableIFeasibleNetwork`.
- `## Formalization Notes`: Clarified 2D placement box constraints in Equation (10) and verified numerical parameter thresholds for Section IV Table I with compiling counterexample and feasible repair.

## Formalization Notes

Source paper: Hazim Shakhatreh, Abdallah Khreishah, *Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices*, `arXiv:1804.02144v1` (`bare_conf.tex`).

### 1. Omitted 2D Placement Box Constraints in Equation (10) (`bare_conf.tex`, Section III, Equation (10), lines 213–221)

- **Compiled location**: `bare_conf.tex`, Section III, Equation (10) (`L213–221`), transforming Problem (4) (`L133–147`).
- **Note**: In stating the reduced two-variable optimization problem (10) and asserting its equivalence to Problem (4), Equation (10) constrains $(X_u, Y_u)$ only to Algorithm 1's half-sphere slice $V = \bigcap_{i \in I} \{(X_u, Y_u) \in \mathbb{R}^2 \mid \sqrt{(X_u - x_i)^2 + (Y_u - y_i)^2 + z_{\min}^2} \le d_i\}$, omitting the horizontal placement box constraints (4.d)–(4.e) ($x_{\min} \le X_u \le x_{\max}$ and $y_{\min} \le Y_u \le y_{\max}$). If a user lies outside $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$, a point in $V$ outside the box can achieve a strictly higher reduced objective value than every feasible solution of Problem (4) while failing (4.d)–(4.e). Exact equivalence also uses $0 < z_{\min}$ (so that $d_i > 0$ at $Z_u = z_{\min}$ and lowering $Z_u \in [z_{\min}, z_{\max}]$ to $z_{\min}$ decreases $Z_u^2$) along with positivity of the physical parameters and nonemptiness of the placement intervals.
- **Formalization & repair**:
  - `Papers.arxiv_1804_02144.UAVPlacementNetwork.convexSetAlgorithm` (`FeasibleRegion.lean`) formalizes Algorithm 1's literal intersection $V$, whereas `Papers.arxiv_1804_02144.UAVPlacementNetwork.feasibleRegion2D` intersects $V$ with $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ so that constraints (4.d)–(4.e) are preserved.
  - Under `Papers.arxiv_1804_02144.UAVPlacementNetwork.IsWellPosed` (`SystemModel.lean`, including `zMin_pos : 0 < net.zMin`), `Papers.arxiv_1804_02144.UAVPlacementNetwork.mem_feasibleRegion2D_iff_exists_feasible3D` and `Papers.arxiv_1804_02144.UAVPlacementNetwork.optimal_lifetime_equiv_reducedObjective` (`FeasibleRegion.lean`) establish exact feasibility and global-optimality equivalence between Problem (4) and Problem (10) over `feasibleRegion2D`.

### 2. Empty Feasible Region Under the Literal Section IV Table I Parameter Values (`bare_conf.tex`, Section IV, Table I, lines 342–373)

- **Compiled location**: `bare_conf.tex`, Section IV, Table I (`L342–373`) and Figures 5–6 (`L377–389`).
- **Note**: Table I specifies $|I| = 200$ ground users in $[0, 250] \times [0, 250]$, maximum device transmit power $P_{\max} = 0.5\text{ W}$, device battery energy $E_i \in [4500, 18000]\text{ J}$, target rate $R = 4\text{ Mbps}$, total bandwidth $B = 50\text{ MHz}$, noise power $N = 1 \times 10^{-14}\text{ W}$, carrier frequency $f = 4\text{ GHz}$, minimum transmission duration $\tau_{\mathrm{th}} = 900\text{ s}$, and minimum UAV altitude $z_{\min} = 650\text{ m}$. Substituting these exact constants (with $c = 3 \times 10^8\text{ m/s}$) into Equation (5) gives
  $$K = \left(2^{\frac{R |I|}{B}} - 1\right) N \left(\frac{4\pi f}{c}\right)^2 = \left(2^{16} - 1\right) \cdot 10^{-14} \cdot \left(\frac{160\pi}{3}\right)^2 \approx 1.8398 \times 10^{-5}\text{ W/m}^2.$$
  For any 3D UAV placement $(X_u, Y_u, Z_u)$ with $Z_u \ge z_{\min} = 650\text{ m}$ and every user $i \in I$, the 3D distance satisfies $d_i^2 = (X_u - x_i)^2 + (Y_u - y_i)^2 + Z_u^2 \ge 650^2 = 422{,}500\text{ m}^2$, so the minimum required transmit power in Equation (3) satisfies
  $$p_i = K d_i^2 \ge K \cdot 650^2 \approx 7.77\text{ W} > 0.5\text{ W} = P_{\max}.$$
  Consequently, the maximum-power constraint set (4.a) (and therefore the feasible set $V$ of Problem (4) at $z_{\min} = 650\text{ m}$) is empty under the literal Table I parameter values. More specifically, at $z_{\min} = 650\text{ m}$ over $[0, 250] \times [0, 250]$:
  - **Universal nonemptiness lower bound**: any feasible placement with $Z_u \ge 650\text{ m}$ requires $P_{\max} \ge K \cdot 650^2 \approx 7.77\text{ W}$ for constraint (4.a), and constraints (4.b)–(4.c) with $\tau_{\mathrm{th}} = 900\text{ s}$ independently require $E_i \ge 900 \cdot K \cdot 650^2 \approx 6{,}996\text{ J}$ ($\approx 7{,}000\text{ J}$) for every user $i$ (exceeding the lower end of Table I's $E_i \in [4500, 18000]\text{ J}$ range).
  - **Worst-case box-center feasibility threshold**: ensuring that the box center $(125, 125, 650)$ is feasible for arbitrary ground user placements in $[0, 250]^2$ requires $P_{\max} \ge K(125^2 + 125^2 + 650^2) \approx 8.35\text{ W}$ and $E_i \ge 900 \cdot K(125^2 + 125^2 + 650^2) \approx 7{,}513\text{ J}$.
  - **Full-box corner-to-corner threshold**: ensuring that every point in $[0, 250]^2$ at altitude $z_{\min} = 650\text{ m}$ satisfies (4.a)–(4.c) for all users in $[0, 250]^2$ requires $P_{\max} \ge K(250^2 + 250^2 + 650^2) \approx 10.07\text{ W}$ and $E_i \ge 900 \cdot K(250^2 + 250^2 + 650^2) \approx 9{,}066\text{ J}$.
  (In contrast, the unconstrained objective evaluation in Figure 4 and the reported objective-to-lifetime ratios in Figure 5, $5.19\text{ J/m}^2 \leftrightarrow 282{,}096\text{ s}$, and Figure 6, $5.22\text{ J/m}^2 \leftrightarrow 283{,}727\text{ s}$, confirm the exact same constant $K \approx 1.8398 \times 10^{-5}\text{ W/m}^2$.)
- **Formalization & repair**:
  - `Papers.arxiv_1804_02144.tableINetwork` (`GradientProjection.lean`) encodes the exact literal Table I constants on `Fin 200`, and `Papers.arxiv_1804_02144.tableINetwork_not_isFeasible3D` proves $\forall (u, \tau),\ \neg\,\mathrm{IsFeasible3D}\ \mathrm{tableINetwork}\ u\ \tau$.
  - `Papers.arxiv_1804_02144.tableIFeasibleNetwork` (`GradientProjection.lean`) sets $P_{\max} = 15\text{ W}$ and $E_i = 18{,}000\text{ J}$ (within Table I's $[4500, 18000]\text{ J}$ range and above the center and full-box thresholds above), and `Papers.arxiv_1804_02144.tableIFeasibleNetwork_center_feasible` (`GradientProjection.lean`) and `Papers.arxiv_1804_02144.tableIFeasibleNetwork_end_to_end` (`MainResults.lean`) prove that $(125, 125, 650)$ is feasible and that the full Theorem 1–Theorem 2–Algorithm 2 optimality pipeline holds non-vacuously.

## Source & Attribution

- **Title**: *Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices*
- **Author(s)**: Hazim Shakhatreh, Abdallah Khreishah
- **Copyright**: Copyright © 2018 Hazim Shakhatreh, Abdallah Khreishah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.02144 (`arXiv:1804.02144v1`); arXiv cs.IT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
