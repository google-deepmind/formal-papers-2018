# Ground State of a Bosonic Massive Charged Particle in External Fields in a Gödel-type Spacetime (`arXiv:1807.02838v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing compiled source `Godell_AB_Coulomb.tex` (`arXiv:1807.02838v1`, Edilberto O. Silva, *Eur. Phys. J. Plus* (2018) 133: 530). Every counterexample and refutation theorem below is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Part I: Local / Upstream Discrepancies (Amended in Formalization)

### 1. Metric Determinant Convention (`Godell_AB_Coulomb.tex:67-68`, Eq. `(3)`)
- **Compiled text**: Line 67 writes `$g = \det(g^{\mu\nu})$` while Eq. `(3)` uses `√(-g) = r` for the covariant Klein–Gordon volume density.
- **Note**: For the Som–Raychaudhuri metric `(2)`, `det(g_{μν}) = -r²` (`√(-det(g_{μν})) = r`), whereas `det(g^{μν}) = -(r⁻¹)²`, which differs from `det(g_{μν})` for every `r > 0` with `r ≠ 1`.
- **Lean verification**: `Papers.arxiv_1807_02838.det_somRaychaudhuriMetricMatrix`, `Papers.arxiv_1807_02838.det_somRaychaudhuriInvMetricMatrix`, and `Papers.arxiv_1807_02838.det_somRaychaudhuriInvMetricMatrix_ne_det_metric`. Upstream calculations use the standard covariant determinant `g = det(g_{μν}) = -r²`.

### 2. Covariant Azimuthal Aharonov–Bohm Potential Component (`Godell_AB_Coulomb.tex:68-75`, Eq. `(4)`)
- **Compiled text**: Line 68 writes `e A_φ = -Φ / r`, while Eq. `(4)` evaluates `D_φ = ∂_φ + i Φ`.
- **Note**: Substituting the literal component `e A_φ = -Φ / r` into the covariant Klein–Gordon operator `(3)` fails to match Eq. `(4)` whenever `Φ ≠ 0` and `r > 0` (`Papers.arxiv_1807_02838.literal_aharonovBohm_covDeriv_ne` and `Papers.arxiv_1807_02838.literal_aharonovBohm_ne_cylindricalKGOperator`).
- **Repair & Lean verification**: Using the standard covariant component `e A_φ = Φ` (the physical azimuthal component `A_{\hat{φ}} = Φ / (e r)` carries a metric orthonormal-frame factor `r⁻¹`), `Papers.arxiv_1807_02838.covariantKGOperator_eq_cylindricalKGOperator` proves Eq. `(3)` equals Eq. `(4)` identically for `C²` wavefunctions with `∂_z ψ = 0`.

### 3. Exponential Factor in Schrödinger-to-Heun Reduction (`Godell_AB_Coulomb.tex:99-107`, Eqs. `(9)`, `(10)`)
- **Compiled text**: Eq. `(9)` puts `f(x) = x^{j+1/2} e^{-(1/2) x (x + b')} y(x)` and asserts in Eq. `(10)` that `y(x)` satisfies Ronveaux's biconfluent Heun equation with `β = -b'`.
- **Note**: Substituting `f(x) = x^{j+1/2} e^{-(1/2) x (x + b')} y(x)` into Eq. `(8)` produces an uncancelled residual `(-2 b' x y'(x) + (2 b' x² - (1 + 2 j) b') y(x))` whenever `b' ≠ 0` (`Papers.arxiv_1807_02838.literal_ansatz_schrodingerKGOde_residual`, `Papers.arxiv_1807_02838.not_ronveauxBiconfluentHeun_of_literal_ansatz`, and `Papers.arxiv_1807_02838.literal_ansatz_counterexample`).
- **Repair & Lean verification**: Replacing `x + b'` with `x - b'` gives an exact equivalence with Ronveaux's equation (`Papers.arxiv_1807_02838.schrodingerKGOdeSolOn_iff_ronveauxBiconfluentHeun_of_repaired`), restoring all Frobenius series and polynomial truncation results (`Papers.arxiv_1807_02838.repaired_frobenius_solves_schrodingerKGOde`, `Papers.arxiv_1807_02838.repaired_general_solution_solves_schrodingerKGOde`).

### 4. Polynomial Degree in `δ` of `A_{n+1}` (`Godell_AB_Coulomb.tex:139-140`, Eq. `(17)`)
- **Compiled text**: Lines 139–140 describe `A_{n+1}` as a polynomial of degree `n` in `δ`.
- **Note**: From `A_0 = 1`, `A_1 = (δ + β(1+α))/2`, and Eq. `(13)`, `A_{n+1}` has exact degree `n + 1` in `δ` with leading coefficient `2^{-(n+1)}` over any characteristic-zero field (`Papers.arxiv_1807_02838.biconfluentHeunCoeffPoly_natDegree_eq` and `Papers.arxiv_1807_02838.biconfluentHeunCoeffPoly_natDegree_ne`).

### 5. Sign in Second-Branch Ground-State Vorticity Condition (`Godell_AB_Coulomb.tex:170`, Eq. `(23)`)
- **Compiled text**: Eq. `(23)` states `[Ω_{0m}]_2 = 2 E_{0m} / (2 (-j + m + Φ) - 1)`.
- **Note**: For the second Frobenius solution `α = -2 j` on the positive branch `ω = E Ω > 0`, solving `A_1 = 0` yields `Ω = 2 E / (2 (-j + m + Φ) + 1)` (`Papers.arxiv_1807_02838.coeffOne_second_eq_zero_iff` and `Papers.arxiv_1807_02838.groundVorticityBranch2_ne_second_branch_root`). By contrast, `2 (-j + m + Φ) - 1` arises from `α = 2 j` on the opposite signed branch `ω = -E Ω > 0` (`Papers.arxiv_1807_02838.coeffOne_eq_zero_iff_groundVorticityBranch2_of_neg_branch`), while substituting Eq. `(23)` into the positive-branch quadratic `(20)` still algebraically produces Eq. `(25)` (`Papers.arxiv_1807_02838.energyQuad_zero_groundVorticityBranch2_iff`).

### Part II: Ground-State Claims with Formal Counterexamples

The standing hypotheses of the model (`0 < M`, `ξ ≠ 0`, `0 < kgJ2`, `0 < j`, `j² = kgJ2`, the reality conditions `(26)`–`(27)`, `E ≠ 0`, `Ω ≠ 0`, and Lorentzian signature `(3, 1)`) are jointly consistent and witnessed on `somRaychaudhuriDomain` by `Papers.arxiv_1807_02838.standingHypotheses_nonvacuous`.

Note: `Godell_AB_Coulomb.tex` is a theoretical physics article whose Section 2 (`\section{The Klein-Gordon equation}`) presents results via numbered equations and prose rather than formal LaTeX theorem environments; Section 2's overall ground-state proposition (summarized as Proposition 2 (`Godell_AB_Coulomb.tex:169`)) consists of the four items below (items 6, 7, 9, and 10).

### 6. Branch 1 Ground-State Eigenfunctions and Quantum Condition (`Godell_AB_Coulomb.tex:169,174,180,189`, Eqs. `(22)`, `(24)`, `(26)`, `(29)`)
- **Compiled claim**: Under Eq. `(26)`, Eqs. `(22)` and `(24)` define real ground-state energy levels `[E_{0m}]_1` and vorticities `[Ω_{0m}]_1` with bound-state wavefunction `(29)` coming from `x = √ω r`, `ω = E Ω > 0`.
- **Counterexample and formalization**: Whenever `M ≠ 0` and `(26)` holds, the product `E * Ω = -2 M² / (2 (j + m + Φ) + 3)` is **strictly negative** for both signs `±[E_{0m}]_1` (`Papers.arxiv_1807_02838.branch1_energy_mul_vorticity_neg`). Consequently:
  1. `x = √(E Ω) r` is not real (`ω = E Ω < 0`).
  2. For `j ≥ 0`, the formal radial wavefunction `r^j exp(-(1/2)(E Ω) r² + σ ξ Ω r)` grows to `+∞` as `r → +∞` and is not radially square-integrable (`L²(r dr)`) on `(0, ∞)` for either the literal (`σ = -1`) or repaired (`σ = +1`) linear exponent (`Papers.arxiv_1807_02838.branch1_formal_radial_not_integrable`).
  3. Replacing `E Ω` by `|E Ω| > 0` to enforce decay yields a function that never solves the radial Klein–Gordon ODE `(6)` whenever `M ≠ 0` and `ξ ≠ 0` (`Papers.arxiv_1807_02838.branch1_decaying_not_radialKGOde`, and see `Papers.arxiv_1807_02838.no_normalizable_groundState_n0`).
- **Downstream results not formalized** (depend on Eqs. `(22)`, `(24)`, `(26)`, `(29)`): physical conclusions and plot interpretations (`Figs. 1, 3, 4`) claiming Branch 1 gives normalizable Klein–Gordon bound-state eigenfunctions for `M ≠ 0`, `ξ ≠ 0` (the purely algebraic identities of Eq. `(24)`, `M = 0` vanishing, level non-intersection, and `|ξ| ≤ 1` bound are formalized independently in `SpectrumAndGroundState.lean`).

### 7. Branch 2 Ground-State Eigenfunctions and Quantum Condition (`Godell_AB_Coulomb.tex:170,175,181,189`, Eqs. `(23)`, `(25)`, `(27)`, `(29)`)
- **Compiled claim**: Under Eq. `(27)`, Eqs. `(23)` and `(25)` yield bound-state ground-state solutions `(29)` of the radial Klein–Gordon equation.
- **Counterexample and formalization**: Whenever `M ≠ 0`, `j ≥ 0`, and `(27)` holds, `E * Ω = -2 M² / (2 (3 j + m + Φ) + 5) < 0` strictly (`Papers.arxiv_1807_02838.branch2_energy_mul_vorticity_neg`), the formal radial wavefunction diverges to `+∞` and fails `L²(r dr)` integrability (`Papers.arxiv_1807_02838.branch2_formal_radial_not_integrable`), and the radial ansatz `r^(ε_s j) exp(-(1/2)(ε_μ E Ω) r² + ε_λ ξ Ω r)` fails the radial Klein–Gordon ODE `(6)` for **all sign choices** `ε_s, ε_λ ∈ ℝ`, `ε_μ ∈ {-1, 1}` (`Papers.arxiv_1807_02838.branch2_not_radialKGOde_of_all_signs`, Fig. 3(a) parameter witness `Papers.arxiv_1807_02838.branch2_fig3_counterexample` at `M = 1, ξ = 1, m = -3, Φ = 0`, and `Papers.arxiv_1807_02838.no_normalizable_groundState_n0`).
- **Downstream results not formalized** (depend on Eqs. `(23)`, `(25)`, `(27)`, `(29)`): physical conclusions and plot interpretations (`Figs. 2, 3, 4`) claiming Branch 2 gives normalizable Klein–Gordon bound-state eigenfunctions for `M ≠ 0`, `ξ ≠ 0` (the purely algebraic identities of Eq. `(25)`, `M = 0` vanishing, level non-intersection, and `|ξ| ≤ 1` bound are formalized independently in `SpectrumAndGroundState.lean`).

### 8. Universal Non-Existence of Normalizable `n = 0` Exponential-Gaussian Ground States (`M ≠ 0`, `ξ ≠ 0`)
- **Result**: No alternative `n = 0` quantum condition for `Ω` or sign convention can repair the ground-state construction: for arbitrary `M ≠ 0`, `ξ ≠ 0`, `E, Ω, Φ, s, λ ∈ ℝ`, `m ∈ ℤ`, and `μ > 0`, the radial function `R(r) = r^s exp(-(1/2) μ r² + λ r)` never satisfies the radial Klein–Gordon ODE `(6)` on `(0, ∞)` (`Papers.arxiv_1807_02838.no_normalizable_groundState_n0`), because eliminating the polynomial residual forces `E² + M² + μ = 0`. (A genuine `n = 0` ground state with `M ≠ 0, ξ ≠ 0` therefore cannot be a truncated polynomial-free exponential-Gaussian ansatz and would require an infinite Frobenius series or higher truncation order.)

### 9. Unrestricted Energy Magnitude Bound `|[E_{0m}]_{1,2}| ≤ 1` (`Godell_AB_Coulomb.tex:224,244`)
- **Compiled text**: Lines 224 and 244 state that the ground-state energy is bounded in the finite interval `[E_{0m}]_{1,2} = ±1` without explicitly specifying unit mass `M = 1` or the coupling condition `|ξ| ≤ 1`.
- **Counterexample & Adjusted formulation**: When `M = 1` and `|ξ| > 1`, both branches can exceed `1`: taking `m = -2, Φ = 0` yields `|[E_{0,-2}]_1| = √3 > 1` at `ξ = √(55/16)` (`Papers.arxiv_1807_02838.not_abs_groundEnergyBranch1_le_one_general`) and `|[E_{0,-2}]_2| = √(3/2) > 1` at `ξ = √(15/4)` (`Papers.arxiv_1807_02838.not_abs_groundEnergyBranch2_le_one_general`). Under the sharp additional hypothesis `|ξ| ≤ 1` (with `0 ≤ j`, `j² = kgJ2 m Φ ξ`), both branches satisfy `|[E_{0m}]_{1,2}| ≤ |M|` (`Papers.arxiv_1807_02838.abs_groundEnergyBranch1_le_of_abs_xi_le_one` and `Papers.arxiv_1807_02838.abs_groundEnergyBranch2_le_of_abs_xi_le_one`).
- **Downstream results not formalized**: none; only the unrestricted phrasing omitting `|ξ| ≤ 1` and `M = 1` is affected.

### 10. Negative-Energy Branch in the External-Field-Null Limit (`Godell_AB_Coulomb.tex:234-237`, Eq. `(30)`)
- **Compiled claim**: Setting `ξ = Φ = 0` gives `E_{\bar{n},m} = (2 \bar{n} + |m| + m + 1) Ω ± √(Ω² (2 \bar{n} + |m| + m + 1)² + M²)` for both the positive (`+`) and negative (`-`) energy branches.
- **Discrepancy & Repair**: For `Ω > 0` and `M > 0`, the negative root `E_-` has `E_- * Ω < 0`, violating `ω = E Ω > 0`; at `M = 1, Ω = 1, m = -1, \bar{n} = 0`, `E_- = 1 - √2`, and the decaying radial wavefunction fails the radial Klein–Gordon ODE (`Papers.arxiv_1807_02838.nullField_groundState_minus_not_pos_branch`). Setting `ω = |E Ω| = -E Ω > 0` yields the repaired negative-energy spectrum `-(2 \bar{n} + |m| - m + 1) Ω - √(Ω² (2 \bar{n} + |m| - m + 1)² + M²)` (`Papers.arxiv_1807_02838.nullFieldRepairedNegEnergy`), which solves the radial ODE and is radially square-integrable (`Papers.arxiv_1807_02838.nullField_groundState_repaired_neg_solves_radialKGOde`).
- **Downstream results not formalized** (depend on negative-branch Eq. `(30)` eigenfunctions): the antiparticle level-spacing comparison and negative-branch points in `Fig. 5` (`Energy_Extern_Null.eps`) derived from the uncorrected `(2 n̄ + |m| + m + 1) Ω - √(...)` branch of Eq. `(30)`.

## Source & Attribution

- **Title**: *Ground state of a bosonic massive charged particle in the presence of external fields in a G\"odel-type spacetime*
- **Author(s)**: Edilberto O. Silva
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1807.02838 (`arXiv:1807.02838v1`); DOI: https://doi.org/10.1140/epjp/i2018-12356-7; Eur. Phys. J. Plus (2018) 133: 530
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers compiled TeX file `Godell_AB_Coulomb.tex` (lines 1–252 of `arXiv:1807.02838v1`), checked strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`.

All sound definitions, spacetime geometry, covariant-to-radial ODE reductions (including repairs for the covariant Aharonov–Bohm component `e A_φ = Φ`, the metric determinant convention `det(g_{μν}) = -r²`, the Ronveaux exponential ansatz `e^{-(1/2) x (x - b')}`, and the accessory polynomial degree `n + 1`), the external-field-null limit (`ξ = Φ = 0`, positive branch and repaired negative branch), and the algebraic ground-state relations and `|ξ| ≤ 1` bounds are proved in full.

At the same time, the central `n = 0` ground-state wavefunction and eigenvalue claims of Section 2 (Eqs. `(22)`–`(29)` with nonzero Coulomb and mass parameters `M ≠ 0`, `ξ ≠ 0`) and the unrestricted energy bound `|[E_{0m}]_{1,2}| ≤ 1` are **not valid under the stated hypotheses** under the paper's own standing assumptions (which are jointly non-vacuous as witnessed by `Papers.arxiv_1807_02838.standingHypotheses_nonvacuous`) and are formally refuted under standard Lean axioms (`Papers/arxiv_1807_02838/GroundStateRefutations.lean`). The sharp `|ξ| ≤ 1` bounds (`abs_groundEnergyBranch1_le_of_abs_xi_le_one`, `abs_groundEnergyBranch2_le_of_abs_xi_le_one`) and repaired negative-energy null-field branch (`nullFieldRepairedNegEnergy`, `nullField_groundState_repaired_neg_solves_radialKGOde`) are proved in `Papers/arxiv_1807_02838/SpectrumAndGroundState.lean`. Prose remarks in `Godell_AB_Coulomb.tex:208-245` describing graphical features of Figs. 1–5 contain no further formal theorems beyond the algebraic identities, `ξ = Φ = 0` spectrum, and refutations below.

## Module Inventory

- [`Papers/arxiv_1807_02838.lean`](Papers/arxiv_1807_02838/) — Umbrella re-export module for `Papers.arxiv_1807_02838`.
- [`Papers/arxiv_1807_02838/Spacetime.lean`](Papers/arxiv_1807_02838/Spacetime.lean) — Gödel-type metric limit (Eq. `(1)` → Eq. `(2)`), determinant `-r²`, inverse metric, `C^∞` nondegenerate Lorentzian metric of signature `(3, 1)` on `r > 0`, and causal classification of `∂_t, ∂_r, ∂_φ, ∂_z`.
- [`Papers/arxiv_1807_02838/KleinGordon.lean`](Papers/arxiv_1807_02838/KleinGordon.lean) — Covariant minimal-coupling Klein–Gordon operator (Eqs. `(3)`, `(4)`), separation ansatz (Eq. `(5)`), radial ODE (Eq. `(6)`), Schrödinger reduction (Eq. `(8)`), refutation of literal Eq. `(9)` with sign repair, and biconfluent Heun Frobenius solutions (Eqs. `(10)`, `(11)`, `(18)`, `(19)`).
- [`Papers/arxiv_1807_02838/SpectrumAndGroundState.lean`](Papers/arxiv_1807_02838/SpectrumAndGroundState.lean) — Truncation degree `n + 1`, energy quadratic (Eqs. `(20)`, `(21)`), signed-branch dichotomy, ground-state algebraic identities and reality conditions (Eqs. `(22)`–`(27)`), `M = 0` and non-intersection properties, `|ξ| ≤ 1` magnitude bounds, and the `ξ = Φ = 0` limit (Eq. `(30)`).
- [`Papers/arxiv_1807_02838/GroundStateRefutations.lean`](Papers/arxiv_1807_02838/GroundStateRefutations.lean) — Joint non-vacuity witnesses (`standingHypotheses_nonvacuous`), universal `n = 0` radial non-existence (`no_normalizable_groundState_n0`), Branch 1 and Branch 2 refutations (`branch1_*`, `branch2_*`), and counterexamples to the unrestricted `|E| ≤ 1` bound.
- [Formalization Notes](#formalization-notes) — Detailed discrepancy notes and Lean verification references for `arXiv:1807.02838v1`.
- Shared reusable ODE library module added in `PaperLib/`: [`PaperLib.Analysis.ODE.BiconfluentHeunSeries`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/BiconfluentHeunSeries.lean) (Ronveaux biconfluent Heun ODE, power gauge, entire Frobenius series convergence, termwise differentiation, polynomial truncation, and even/odd parity degeneration under standard Lean axioms).
