# A Dual Construction of the Isotropic Landau--Lifshitz Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Dual Construction of the Isotropic Landau-Lifshitz Model*
- **Author(s)**: Iain Findlay
- **Copyright**: Copyright © 2018 Iain Findlay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.08770 (`arXiv:1811.08770v2`); DOI: https://doi.org/10.1016/j.physd.2019.06.003; *Physica D* **398**, 13–22 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, algebraic identities, differential-geometric compatibility relations, Poisson brackets, Riccati abelianizations, higher-order dual systems, and space-like / time-like open boundary conditions of Sections 1–4 of `arXiv:1811.08770v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_1811_08770` and are built directly on `Mathlib` spin vectors (`Fin 3 → ℂ` with `dotProduct` and `crossProduct`), `2 × 2` complex matrices (`Matrix (Fin 2) (Fin 2) ℂ`), Kronecker tensor products (`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`), and interval integrals / derivatives (`HasDerivAt`, `∫ x in a..b, f x`). General path-ordered monodromy exponentials are modeled via the transport-ODE predicate `IsTransportMatrix`, asymptotic open-boundary limits via diagonal rank-1 projectors, and open-boundary condition equivalences via the boundary STS Lax-matrix sewing limits.

## Module Map

| Paper Section | Lean Module | Key Formalized Contents |
| --- | --- | --- |
| Section 1 | `Papers/arxiv_1811_08770/Basic.lean` | Spin coordinates $S_\pm, S_z$, $\mathfrak{sl}_2(\mathbb{C})$ embedding `spinMat`, Casimir $\vec{S}\cdot\vec{S} = c^2$ (Eq. (2.4)), Lax pair `(laxU, laxV)` (Eq. (1.5)), auxiliary linear problem compatibility (Eq. (1.4)), zero-curvature $\iff$ isotropic Landau--Lifshitz PDEs (Eqs. (1.1), (1.3), (1.6)), and exact smooth non-constant spin-wave solution `spinWaveSol` |
| Subsection 2.1 | `Papers/arxiv_1811_08770/RMatrix.lean`, `Papers/arxiv_1811_08770/PoissonBrackets.lean` | Rational Yangian $r$-matrix (`yangianR`, Eq. (2.2)), classical Yang--Baxter equation (`yangianR_cYBE`, Eq. (2.1)), ultra-local equal-time Poisson brackets (`equalTimeBracket`, Eq. (1.2)), linear $r$-matrix relation (`equalTimeLaxUBracket_eq_linearR`, Eq. (2.3)), Casimir commutativity (Eq. (2.4)), and Hamiltonian equations of motion (Eq. (2.14)) |
| Subsection 2.2 | `Papers/arxiv_1811_08770/RMatrix.lean`, `Papers/arxiv_1811_08770/STSGenerator.lean`, `Papers/arxiv_1811_08770/PeriodicHierarchy.lean` | Monodromy transport ODEs (`IsTransportMatrix`, Eq. (2.5)), Sklyanin quadratic algebra (`monodromyBracketIntegral_eq_sklyanin`, Eq. (2.6)), involutivity of periodic charges (Eqs. (2.7)–(2.8)), Riccati gauge diagonalization (`riccati_gauge_compatibility`, `hasDerivAt_riccatiTransport`, Eqs. (2.9)–(2.10)), standard conserved charges $\mathcal{G}_S^{(0)}, \mathcal{G}_S^{(1)}$ (Eqs. (2.11)–(2.12)), momentum $P_S$, Hamiltonian $H_S$ (Eq. (2.13)), and STS Lax generators $\mathbb{V}^{(0)}, \mathbb{V}^{(1)}, \mathbb{V}^{(2)}$ (Eqs. (2.15)–(2.17)) |
| Subsection 2.3 | `Papers/arxiv_1811_08770/RMatrix.lean`, `Papers/arxiv_1811_08770/STSGenerator.lean`, `Papers/arxiv_1811_08770/OpenBoundary.lean` | Non-dynamical reflection matrix $K(\lambda)$ (`reflectionK_satisfiesClassicalReflection`, Eqs. (2.18)–(2.19)), open transfer commutativity (Eq. (2.20)), open charge $\bar{\mathcal{G}}_S^{(1)}$ (Eq. (2.22)), boundary STS matrices $\bar{\mathbb{V}}_{\mathrm{B}}^{(1)}, \bar{\mathbb{V}}_\pm^{(1)}$ (Eqs. (2.23)–(2.26)), and sewing equivalence with space-like open boundary conditions (Eq. (2.27)) |
| Subsection 3.1 | `Papers/arxiv_1811_08770/PoissonBrackets.lean` | Auxiliary fields $\Sigma_\pm, \Sigma_z$, dual Lax matrix $V(\lambda)$ (Eq. (3.1)), equal-space linear $r$-matrix algebra (`equalSpaceLaxVBracket_eq_linearR`, Eq. (3.2)), equal-space Poisson brackets (`equalSpaceBracket`, `equalSpaceVecBracket`, Eqs. (3.3), (3.5)), two Casimir invariants (Eqs. (3.4), (3.6)), and Darboux canonical coordinates $(\psi_1, \phi_1, \psi_2, \phi_2)$ (Eqs. (3.7)–(3.8)) |
| Subsection 3.2 | `Papers/arxiv_1811_08770/RMatrix.lean`, `Papers/arxiv_1811_08770/STSGenerator.lean`, `Papers/arxiv_1811_08770/PeriodicHierarchy.lean` | Equal-space monodromy quadratic algebra (Eqs. (3.9)–(3.12)), dual Riccati expansion (Eqs. (3.13)–(3.14)), dual conserved charge $\mathcal{G}_T^{(0)}$ (Eq. (3.15)), dual Hamiltonian $H_T$ (Eq. (3.16)), Hamiltonian space-evolution equations ($S' = \Sigma$ and $\Sigma'$, Eqs. (3.17)–(3.18)), and dual STS matrices $\mathbb{U}^{(0)}, \mathbb{U}^{(1)}, \mathbb{U}^{(2)}$ (Eqs. (3.19)–(3.21)) |
| Subsection 3.3 | `Papers/arxiv_1811_08770/HigherHierarchy.lean` | Order-$\mu^2$ dual Lax pair $(U_2, V)$ (Eq. (3.22)), 6-field higher space-evolution system (Eqs. (3.23)–(3.25)), zero-curvature equivalence (`higherU2_zeroCurvature_iff_eom`), base Lax pair and base STS hierarchy (Eqs. (3.26)–(3.27)), and commutativity of the early ($n < 3$) dual hierarchies (`commLax_zeroCurvature_iff`, Eqs. (3.28)–(3.29)) |
| Subsection 3.4 | `Papers/arxiv_1811_08770/RMatrix.lean`, `Papers/arxiv_1811_08770/STSGenerator.lean`, `Papers/arxiv_1811_08770/OpenBoundary.lean` | Time-like open transfer commutativity (`openTransferBracket_eq_zero`, Eqs. (3.30)–(3.31)), boundary factors $\mathbb{W}_\pm(\lambda)$ and $\mathbb{W}_\pm^{(1)}$ (Eqs. (3.32)–(3.34)), open dual charge $\bar{\mathcal{G}}_T^{(0)}$ and Hamiltonian $\bar{H}_T$ (Eqs. (3.35)–(3.36)), boundary STS matrices $\mathbb{U}_{\mathrm{B}}^{(0)}, \mathbb{U}_\pm^{(0)}$ (Eqs. (3.38)–(3.45)), and sewing equivalence with time-like boundary conditions (Eq. (3.37)) |
| Section 4 | `Papers/arxiv_1811_08770/HigherHierarchy.lean` | Space-time coordinate swap invariance (`timeEvoHigher_iff_dualSwap`, `timeEvoDual_iff_dualSwap`, Eqs. (4.1)–(4.2)) |

## Formalization Notes

The following local typographical discrepancies appear in the compiled LaTeX source of Iain Findlay, *A Dual Construction of the Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2` (*Physica D* **398**, 13–22 (2019)):

1. **Missing overall factor of $\frac{1}{2}$ in the reduced periodic STS generator (Subsection 2.2, Eq. (2.16))**:
   - **Source text**: Eq. (2.16) writes
     $$\mathbb{V}(x; \lambda, \mu) = \frac{1}{\mu - \lambda}\big(\mathbb{I} + W_S(x; \mu)\big) e_{11} \big(\mathbb{I} + W_S(x; \mu)\big)^{-1}.$$
   - **Note**: Because the Yangian $r$-matrix is normalized as $r_{ab}(u) = \frac{1}{2u} P_{ab}$ (Eq. (2.2)) and $\mathrm{tr}_a(P_{ab} A_a) = A_b$, reducing Eq. (2.15) produces an overall factor of $\frac{1}{2(\mu - \lambda)}$ rather than $\frac{1}{\mu - \lambda}$ (as used consistently in Eq. (2.17) and Eq. (3.20)).
   - **Formalization**: Proved in `Papers.arxiv_1811_08770.stsPeriodicGen_diag_eq` and witnessed at $W_S = 0$ by `Papers.arxiv_1811_08770.stsPeriodicGen_factor_half_ne` in `Papers/arxiv_1811_08770/STSGenerator.lean`.

2. **Sign of the $\dot{S}_+/S_+$ term in the $(2, 2)$ entry of $Z_T^{(0)}$ (Subsection 3.2, Eq. (3.14))**:
   - **Source text**: Eq. (3.14) prints the $(2, 2)$ entry of the second diagonal matrix in $Z_T^{(0)}$ as $-\frac{\dot{S}_+}{S_+}$, giving
     $$(Z_{22, T}^{(0)})' = \frac{1}{2c}\left(\dot{S}_z - (c - S_z)\frac{\dot{S}_+}{S_+} + \frac{1}{2c^2}(\Sigma_+\Sigma_- + \Sigma_z^2)\right).$$
   - **Note**: Evaluating $(V_{0, A} W_T^{(2)} + V_{1, A} W_T^{(1)})_{22}$ from the dual Riccati system Eq. (3.13) yields $+\frac{\dot{S}_+}{S_+}$ instead of $-\frac{\dot{S}_+}{S_+}$ (so that $\mathrm{tr}(\dot{Z}_T^{(0)}) = \dot{S}_z / (c + S_z) = -\frac{\mathrm{d}}{\mathrm{d}t}\ln\det(\mathbb{I} + W_T^{(0)})$). The $(1, 1)$ entry used for $\mathcal{G}_T^{(0)}$ in Eq. (3.15) is unaffected.
   - **Formalization**: Proved in `Papers.arxiv_1811_08770.dualRiccati_Z0_deriv_11` and witnessed on the sphere at $c = 5$, $S = (3, 0, 4)$, $\dot{S} = (4, 0, -3)$, $\Sigma = (0, 1, 0)$ by `Papers.arxiv_1811_08770.dualRiccati_Z0_deriv_11_source_sign_discrepancy` in `Papers/arxiv_1811_08770/PeriodicHierarchy.lean`.

3. **Integration limits in the dual periodic Hamiltonian (Subsection 3.2, Eq. (3.16))**:
   - **Source text**: Eq. (3.16) is printed with integration limits $\int_{-L}^{L} \cdots \mathrm{d}t$.
   - **Note**: Throughout Subsection 3.2, the time coordinate ranges over $[-\tau, \tau]$ (as in Eqs. (3.14), (3.15), and (3.36)), whereas $[-L, L]$ is the spatial interval of Section 2; thus the limits in Eq. (3.16) are $\int_{-\tau}^{\tau} \cdots \mathrm{d}t$.
   - **Formalization**: Formalized with $[-\tau, \tau]$ in `Papers.arxiv_1811_08770.dualHamiltonian` and `Papers.arxiv_1811_08770.dualHamiltonian_integrand_eq` in `Papers/arxiv_1811_08770/PeriodicHierarchy.lean`.

4. **Coefficient of $(\dot{S})^2 S$ in the base-hierarchy $\mathbb{U}^{(2)}$ (Subsection 3.3, Eq. (3.27))**:
   - **Source text**: Eq. (3.27) writes the last term of $\mathbb{U}^{(2)}$ as $-\frac{1}{8c^5\lambda}(\dot{S})^2 S$.
   - **Note**: Expanding the periodic STS generator for the base Lax matrix $V = \frac{1}{2\lambda} S$ (Eq. (3.26)) is the space-time swap of Eq. (2.17) and produces $-\frac{3}{8c^5\lambda}(\dot{S})^2 S$ rather than $-\frac{1}{8c^5\lambda}(\dot{S})^2 S$. After removing $-\frac{1}{4\lambda^3}\mathbb{I}$ and multiplying by $-2c$ (with $P = \dot{S}$, $\mathbb{P} = \ddot{S}$), the $-\frac{3}{8c^5\lambda}$ coefficient yields the $+\frac{3}{4c^4\lambda} P^2 S$ term printed in Eq. (3.28).
   - **Formalization**: Formalized with $-\frac{3}{8c^5\lambda}$ in `Papers.arxiv_1811_08770.baseDualU2`, derived from the STS expansion in `Papers.arxiv_1811_08770.baseDualU2_eq`, rescaled to Eq. (3.28) in `Papers.arxiv_1811_08770.baseDualU2_to_commLaxU2`, and witnessed against the printed $-\frac{1}{8c^5\lambda}$ coefficient in `Papers.arxiv_1811_08770.baseDualU2_source_coeff_discrepancy` in `Papers/arxiv_1811_08770/HigherHierarchy.lean`.

5. **Omitted scalar identity offset in $\mathbb{U}_{\mathrm{B}}^{(0)} = 2\mathbb{U}^{(0)}$ (Subsection 3.4, Eq. (3.40))**:
   - **Source text**: Eq. (3.40) writes
     $$\mathbb{U}_{\mathrm{B}}^{(0)} = -\frac{1}{2c\lambda} S = 2\mathbb{U}^{(0)}.$$
   - **Note**: By Eq. (3.21), $2\mathbb{U}^{(0)} = -\frac{1}{2\lambda}\mathbb{I} - \frac{1}{2c\lambda} S$, whereas the second term of Eq. (3.39) cancels the scalar $-\frac{1}{2\lambda}\mathbb{I}$ offset when expanding $\bar{\mathbb{U}}_{\mathrm{B}}(\lambda, \mu)$ at order $\mu^0$, producing the traceless matrix $\mathbb{U}_{\mathrm{B}}^{(0)} = -\frac{1}{2c\lambda} S = 2\mathbb{U}^{(0)} + \frac{1}{2\lambda}\mathbb{I}$.
   - **Formalization**: Proved in `Papers.arxiv_1811_08770.openDualBulkU0_eq_two_mul_stsDualU0` and witnessed at $S = (0, 0, 1)$, $c = 1$, $\lambda = 1$ by `Papers.arxiv_1811_08770.openDualBulkU0_ne_two_mul_stsDualU0` in `Papers/arxiv_1811_08770/OpenBoundary.lean`.

6. **Sign of the order-$\lambda^{-1}$ matrix term in $\mathbb{U}_+^{(0)}$ (Subsection 3.4, Eq. (3.44))**:
   - **Source text**: Eq. (3.44) writes a minus sign before $\frac{1}{2\lambda}$:
     $$\mathbb{U}_+^{(0)} = \frac{1}{2c(c + S_z)\mathbb{W}_+^{(1)}}\left[\frac{\alpha_+}{\lambda^2}\begin{pmatrix} S_+(c + S_z) & -(c + S_z)^2 \\ S_+^2 & -S_+(c + S_z) \end{pmatrix} - \frac{1}{2\lambda}\begin{pmatrix} -\beta_+ S_+^2 - \gamma_+(c + S_z)^2 & 2(c + S_z)(\delta_+(c + S_z) + \beta_+ S_+) \\ 2S_+(\delta_+ S_+ - \gamma_+(c + S_z)) & \beta_+ S_+^2 + \gamma_+(c + S_z)^2 \end{pmatrix}\right].$$
   - **Note**: Expanding Eq. (3.42) at order $\mu^0$ yields $+\frac{1}{2\lambda}$ in front of that matrix rather than $-\frac{1}{2\lambda}$ (consistent with Eq. (3.45), where the corresponding matrix entries have opposite signs). With the printed minus sign, imposing Eq. (3.37) ($\alpha_+ = 0$, $\beta_+ S_+ + \gamma_+ S_- + 2\delta_+ S_z = 0$) yields $-\mathbb{U}_{\mathrm{B}}^{(0)}$ rather than $+\mathbb{U}_{\mathrm{B}}^{(0)}$.
   - **Formalization**: Proved in `Papers.arxiv_1811_08770.openDualPlusU0_from_sts`, `Papers.arxiv_1811_08770.openDualBulkU0_eq_plus_iff_bc`, and `Papers.arxiv_1811_08770.openDualPlusU0_source_sign_discrepancy` in `Papers/arxiv_1811_08770/OpenBoundary.lean`.
