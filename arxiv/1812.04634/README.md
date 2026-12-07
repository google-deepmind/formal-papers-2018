# On the Curved Geometry of Accelerated Optimization (`arXiv:1812.04634`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Aaron Defazio, *On the Curved Geometry of
Accelerated Optimization* (`arXiv:1812.04634`, NeurIPS 2019 camera-ready, `curved_geom2019.tex`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_1812_04634`.

## Source & Attribution

- **Title**: *On the Curved Geometry of Accelerated Optimization*
- **Author(s)**: Aaron Defazio
- **Copyright**: Copyright © 2019 Aaron Defazio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.04634 (`arXiv:1812.04634v2`); Advances in Neural Information Processing Systems 32 (NeurIPS 2019), updated 2019-11-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalization notes for Aaron Defazio, *On the Curved Geometry of Accelerated Optimization*
(`curved_geom2019.tex`, `arXiv:1812.04634`, NeurIPS 2019 camera-ready), summarizing statement
discrepancies (Lemma 2 missing condition-number prefactor, Theorems 1 and 3–5 repeated-eigenvalue
diagonalizability boundaries and non-normal Euclidean unit-prefactor failures, Table 1 / Appendix A
index and reciprocal mismatches, and Section 6 discrete-time rate parameter choices) together with
their formal counterexamples and sharp amended theorems. Note that `curved_geom2019.tex` declares
`\newtheorem{lem}[thm]{Lemma}` sharing the theorem counter with Theorem 1, so `lem:ode-exp`
compiles as **Lemma 2** and the three Appendix B–C theorems compile as **Theorems 3, 4, and 5**.
All counterexamples below are proved under standard Lean axioms in
[`ErrataCounterexamples.lean`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean) inside
`namespace Papers.arxiv_1812_04634`.

### 1. Missing Eigenvector Condition Number in Lemma 2 (`lem:ode-exp`, lines 1021–1071)

- **Source statement** (`curved_geom2019.tex:1022–1031`): For a real diagonalizable (not
  necessarily normal) matrix $A$, solutions to $\dot{u} = A(u - u^*)$ satisfy
  $\Vert u(t) - u^* \Vert \le \max_j \exp(t \operatorname{Re}[\lambda_j]) \Vert u(0) - u^* \Vert$.
- **Note**: The matrix conjugation $\exp(t A) = U \exp(t\Lambda) U^{-1}$ introduces the
  condition-number prefactor $\Vert U \Vert \Vert U^{-1} \Vert$ when bounding the spectral norm of
  $\exp(tA)$, which can strictly exceed $1$ for non-normal diagonalizable matrices.
- **Counterexample**: [`erratum_lemma1_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
  exhibits the real diagonalizable $2 \times 2$ matrix
  $A = \begin{pmatrix} -1 & 10 \\ 0 & -2 \end{pmatrix}$ with eigenvalues $-1, -2$ and exact
  solution $u(t) = (10(e^{-t} - e^{-2t}), e^{-2t})$, where $\Vert u(0) \Vert = 1$ and
  $e^{-1} \Vert u(0) \Vert < \Vert u(1) \Vert$.
- **Adjusted formulation formalized**: [`LinearODEDecay.lean`](Papers/arxiv_1812_04634/LinearODEDecay.lean)
  proves both `norm_exp_smul_le_of_conj_diagonal` and `lemma_ode_exp_decay` with the prefactor
  $C = \Vert U \Vert \Vert U^{-1} \Vert \ge 1$ (and unit prefactor in the $U^{-1}$-transformed
  norm).

### 2. Theorem 3 (`thm:prox-ode-linear`, lines 1072–1216) and Theorem 1 (lines 698–705)

- **Discrepancy (diagonalizability boundary)**: The proof of Theorem 3 invokes Lemma 2 assuming
  the system matrix $A = \mathrm{proxODEMatrix}(H, \eta)$ with $\eta = \sqrt{\mu L}$ is
  diagonalizable. However, every eigenvalue $\lambda_i$ of $H$ equal to $\eta$ produces a
  $2 \times 2$ mode block with trace $-2$, determinant $1$, zero discriminant, and nonzero
  off-diagonal $\eta > 0$, forming a nontrivial Jordan block.
  - [`erratum_thm2_not_diagonalizable_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
    witnesses non-diagonalizability at $\mu = L = 1, H = I_1$.
  - [`erratum_thm2_not_diagonalizable_strict_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
    witnesses non-diagonalizability with strict $\mu = 1 < L = 4$ and
    $H = \mathrm{diag}(1, 2, 4)$.
- **Discrepancy (unit prefactor)**: Because $A$ is non-normal, the Euclidean-norm inequality with
  prefactor $1$ fails even when $A$ is diagonalizable with all eigenvalue real parts $\le -\rho$.
  - [`erratum_thm2_unit_prefactor_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
    constructs $\mu = 1 < L = 100$, $H = \mathrm{diag}(1, 100)$, and initial state $u(0)$ with
    $\exp(-t\rho) \Vert u(0) - u^* \Vert < \Vert u(t) - u^* \Vert$ for small $t > 0$.
- **Adjusted formulation formalized**:
  [`proxODEMatrix_isDiagonalizable_iff`](Papers/arxiv_1812_04634/ContinuousTimeODE.lean) gives the
  exact criterion $\forall i,\, \lambda_i(H) \ne \eta$, and
  [`thm_prox_ode_linear`](Papers/arxiv_1812_04634/ContinuousTimeODE.lean) proves the decay bound
  with prefactor $C \ge 1$ for all $0 < \mu \le L$ (including the repeated-eigenvalue Jordan block
  case $\lambda_i = \eta$: when $\lambda_i = \eta = \sqrt{\mu L}$, all eigenvalues of that block
  equal $-1$, whereas $\rho = \frac{\sqrt{\mu}}{\sqrt{\mu} + \sqrt{L}} \le \frac{1}{2} < 1$, giving
  strict spectral slack $1 - \rho \ge \frac{1}{2}$ so the polynomial $t$-growth of the Jordan block
  is absorbed).

### 3. Theorem 4 (lines 1217–1272) and Theorem 1 (lines 698–705)

- **Discrepancy (diagonalizability boundary at $\mu = L, \alpha = 1$)**: At $\mu = L = 1$ and
  $\alpha = 1$, the mode block of `agmODEMatrix` has discriminant $0$ and nonzero off-diagonal
  entry $1$, so it is not diagonalizable over $\mathbb{C}$
  ([`erratum_thm3_not_diagonalizable_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)).
- **Discrepancy (unit prefactor)**: For every $\alpha \in [0, 1]$, the Euclidean-norm decay bound
  with prefactor $1$ fails for $\mu = 1 < L = 100$, $H = \mathrm{diag}(1, 100)$
  ([`erratum_thm3_unit_prefactor_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)).
- **Adjusted formulation formalized**:
  [`thm_agm_ode_linear`](Papers/arxiv_1812_04634/ContinuousTimeODE.lean) proves diagonalizability
  whenever $\mu < L \lor \alpha < 1$ and proves exponential decay at rate
  $\rho_{\mathrm{AGM}} = \frac{1}{2}\sqrt{\mu / L}$ with prefactor $C \ge 1$ across all
  $0 < \mu \le L$ and $\alpha \in [0, 1]$, including the $\mu = L, \alpha = 1$ Jordan case (where
  the eigenvalue is $-1 < -\frac{1}{2} = -\rho_{\mathrm{AGM}}$).

### 4. Theorem 5: Heavy-Ball ODE Unit Prefactor (lines 1302–1351)

- **Source statement** (`curved_geom2019.tex:1317`): $\Vert u(t) - u^* \Vert \le \exp(-t\rho) \Vert u(0) - u^* \Vert$
  for $\beta = \frac{\sqrt{L}-\sqrt{\mu}}{\sqrt{L}+\sqrt{\mu}}$,
  $\gamma = \frac{4}{(\sqrt{L}+\sqrt{\mu})^2}$, and $\rho = \frac{\sqrt{\mu}}{\sqrt{L}+\sqrt{\mu}}$.
- **Note**: Although the heavy-ball ODE matrix is always diagonalizable over $\mathbb{C}$
  with all eigenvalues having real part $-\rho$, it is non-normal when $\mu < L$, so the Euclidean
  norm fails to decay with prefactor $1$.
- **Counterexample**:
  [`erratum_thm4_unit_prefactor_counterexample`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
  exhibits $\mu = 1 < L = 4$, $H = \mathrm{diag}(1, 4)$, and initial state $u(0)$ satisfying
  $\exp(-t\rho) \Vert u(0) - u^* \Vert < \Vert u(t) - u^* \Vert$ for small $t > 0$.
- **Adjusted formulation formalized**:
  [`thm_heavy_ball_ode_linear`](Papers/arxiv_1812_04634/ContinuousTimeODE.lean) establishes
  diagonalizability, exact eigenvalue real parts $-\rho$, and decay with prefactor $C \ge 1$.

### 5. Table 1 (`tab:nes`, lines 298, 312, 314) and Appendix A (lines 988, 1017)

- **Line 298 (`\hat{x}` left-hand side typo)**: Table 1 prints
  $\hat{x}^k = (1-\theta)\hat{x}^k + \theta z^{k+1}$ instead of $\hat{x}^{k+1}$; literally
  reading the printed index forces $\hat{x}^0 = z^1$, refuted by
  [`erratum_table1_xHat_typo`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean). Appendix A
  (line 926) gives the intended $\hat{x}_{\mathrm{AT}}^{k+1}$.
- **Line 314 ($\eta_{\mathrm{Lan}}$ inversion)**: Table 1 prints
  $\eta_{\mathrm{Lan}} = \gamma_{\mathrm{AT}} / \theta_{\mathrm{AT}}$, whereas Appendix A
  (line 1017) derives $1 / \eta_{\mathrm{Lan}} = \gamma_{\mathrm{AT}} / \theta_{\mathrm{AT}}$
  (i.e. $\eta_{\mathrm{Lan}} = \theta_{\mathrm{AT}} / \gamma_{\mathrm{AT}}$).
  [`erratum_table1_lan_eta_mismatch`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean) confirms
  that the literal Table 1 parameter mismatches Auslender–Teboulle at step $1$.
- **Lines 312 and 988 ($x_{\mathrm{Lan}}^k$ index shift)**: Both Table 1 and Appendix A state
  $x_{\mathrm{Lan}}^k = z_{\mathrm{AT}}^k$ alongside $\underline{x}_{\mathrm{Lan}}^k = y_{\mathrm{AT}}^k$.
  With the update conventions $x_{\mathrm{Lan}}^k = x_{\mathrm{Lan}}^{k-1} - \eta_{\mathrm{Lan}}^{-1} \nabla f(\underline{x}_{\mathrm{Lan}}^k)$
  and $z_{\mathrm{AT}}^{k+1} = z_{\mathrm{AT}}^k - (\gamma_{\mathrm{AT}}/\theta_{\mathrm{AT}}) \nabla f(y_{\mathrm{AT}}^k)$,
  [`erratum_table1_appA_lan_at_index_shift`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
  proves no Lan initialization matches $z_{\mathrm{AT}}^k$ at both $k = 0$ and $k = 1$; the exact
  correspondence proved in
  [`auslenderTeboulle_eq_bregmanAGM`](Papers/arxiv_1812_04634/Reformulations.lean) is
  $x_{\mathrm{Lan}}^k = z_{\mathrm{AT}}^{k+1}$ and $x_{\mathrm{Lan}}^{k-1} = z_{\mathrm{AT}}^k$.

### 6. Section 6 Discrete-Time Rate Parameter Choices (Eq. 6, lines 538–549)

- **Source statement** (`curved_geom2019.tex:538–549`): Section 6 states that for $\mu$-strongly
  convex, $L$-smooth $f$, Eq. (6) (`bregmanAGMStep`) achieves geometric convergence rate at least
  $1 - \sqrt{\mu/L}$ with $\eta = \sqrt{\mu L}, \tau = L/\eta, \alpha = \tau/(1+\tau)$
  (line 543), and that the primal-dual proximal point parameters
  $\eta = \sqrt{\mu L}, \tau = 1/\eta, \alpha = 1$ (line 548) also achieve at least that rate.
- **Note**: The parameters in Table 1 / Appendix A that make Eq. (6) algebraically identical
  to Nesterov's AGM with rate $1 - \sqrt{\mu/L}$ are $\eta = \theta/\gamma = L\theta = L(1 - \beta)$,
  $\tau = (1-\theta)/\theta$, $\alpha = 1-\theta$ (matching $\sqrt{\mu L}$ only in scaling of
  $\tau = \frac{1}{2}\sqrt{L/\mu} - \frac{1}{2}$ up to factors of $2$, not literally with
  $\eta = \sqrt{\mu L}, \tau = L/\eta$). With the literal line 543 and line 548 parameters on the
  $1$-strongly convex, $L$-smooth quadratic $f(x) = \frac{1}{2}x^2$:
  - [`erratum_sec6_bregman_agm_rate_unit_cond`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
    shows at $\mu = L = 1$ (where $1 - \sqrt{\mu/L} = 0$) that neither parameter choice reaches the
    unique minimizer $x^* = 0$ in one step (or at any $k$ for line 543 starting from $(1,1)$).
  - [`erratum_sec6_bregman_agm_rate_asymptotic`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean)
    shows at $\mu = 1 < L = 4$ (where $1 - \sqrt{\mu/L} = 1/2$) that the $2 \times 2$ linear step
    matrix of `bregmanAGMStep` with line 543 parameters has determinant $5/9 > (1/2)^2$, so no bound
    of the form $C (1 - \sqrt{\mu/L})^k$ holds for all $k$ and unit initial data.

## Scope

All definitions, constructions, lemmas, theorems, algebraic reformulations, continuous-time decay
bounds, and formalization notes counterexamples across Sections 2–7 and Appendices A–C of
`curved_geom2019.tex` (`arXiv:1812.04634`, NeurIPS 2019 camera-ready) are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 8–9 (*Related Work*
and *Conclusion*) are prose discussion and carry no numbered theorems. Illustrative Figures 1–2
(`geodesic_figure.pdf`, `geodesic_figure_dual.pdf`, `ode_path_figure.pdf`) plot example trajectories
and are not required by theorem statements or proofs.

Where literal statements in `curved_geom2019.tex` require a condition-number prefactor $C \ge 1$ for
non-normal/Jordan ODE systems, corrected indices/reciprocals in Table 1 / Appendix A, or corrected
parameter matching for the discrete rate in Section 6, the sharp amended statements are proved in
the main modules and explicit counterexamples to the literal source statements are proved under
standard Lean axioms in
[`ErrataCounterexamples.lean`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean) and detailed in
[Formalization Notes](#formalization-notes).

## Module Map

- [`HessianGeometry.lean`](Papers/arxiv_1812_04634/HessianGeometry.lean) — Sections 2–4: affine
  geodesics and flat Euclidean connection (`IsAffineGeodesicBetween`, `euclideanConnection`),
  Hessian metric of a Bregman divergence (`hessianMetricBilin_bregmanDivergence`, `hessianMatrix`),
  biorthogonal dual tangent coordinates (Eq. 1), dually flat connection
  $\Gamma^{(D)} = 2\Gamma^{(R)}$ and explicit dual geodesics (Eq. 2), and first-order/geodesic
  characterization of Bregman proximal steps (Eq. 3, `IsBregmanProxStep`).
- [`PrimalDualAcceleration.lean`](Papers/arxiv_1812_04634/PrimalDualAcceleration.lean) — Sections
  5–6: primal, dual, and primal-dual proximal point equivalence (`IsPrimalProxPointStep`,
  `IsDualProxPointStep`, `IsPrimalDualProxPointStep`), dual Bregman proximal step and Bregman AGM
  (Eq. 6, `bregmanAGMStep`), conjugate strong-convexity scaling ($1/L$ vs $1$), Section 6.1
  fixed-point interpretations, Section 6.2 inertial coordinates (Eq. 7, `IsInertialProxPointStep`),
  and Section 6.3 heavy-ball reduction at $\alpha = 0$ and saddle-point alternating gradient
  derivation.
- [`LinearODEDecay.lean`](Papers/arxiv_1812_04634/LinearODEDecay.lean) — Appendix B Lemma 2
  (`lem:ode-exp`) matrix-exponential decay with eigenvector condition-number prefactor
  $\Vert U \Vert \Vert U^{-1} \Vert$, $2 \times 2$ zero-discriminant Jordan-block exponential decay
  (`norm_exp_smul_le_of_disc_zero`), and interleaved block-diagonal conjugation reduction
  (`decay_exists_const_of_block_twoByTwo_general`).
- [`ContinuousTimeODE.lean`](Papers/arxiv_1812_04634/ContinuousTimeODE.lean) — Section 7, Appendix
  B, and Appendix C (Theorems 1, 3, 4, and 5): nonlinear proximal and AGM ODEs (`IsProxODE`,
  `IsAGMODE`), Jacobian inverse coordinate change, implicit Euler correspondence
  (`IsProxODEImplicitEulerStep`, `IsAGMODEImplicitEulerStep`), quadratic bridge (`quadObjCenter`,
  `quadConjCenter`), and spectral decay theorems for the proximal, AGM, and heavy-ball ODEs
  (`thm_prox_ode_linear`, `thm_agm_ode_linear`, `thm_continuous_time_rates`,
  `thm_continuous_time_rates_quad`, `thm_heavy_ball_ode_linear`).
- [`Reformulations.lean`](Papers/arxiv_1812_04634/Reformulations.lean) — Table 1 (`tab:nes`) and
  Appendix A: Nesterov Form I, Nesterov Form II, Sutskever momentum, Modern Momentum,
  Auslender–Teboulle, Lan, and Bregman AGM iterations over arbitrary real vector spaces, together
  with all pairwise algebraic equivalences and master equivalences (`all_agm_forms_equivalent`,
  `all_agm_forms_equivalent_zero_momentum`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_1812_04634/ErrataCounterexamples.lean) —
  counterexample theorems under standard Lean axioms for all mathematical discrepancies listed in
  [Formalization Notes](#formalization-notes).

## Source Correspondence Notes

Purely typographical / notational artifacts in intermediate displays that do not affect theorem
truth are handled in the corresponding main modules without `## Formalization Notes` entries:
- Eq. (2) (`curved_geom2019.tex:352`) prints $H(x^k) v$ with a stray iterate superscript $k$;
  `dualGeodesicEndpoint` uses `fderiv ℝ (gradient φ) x`.
- Section 6.3 (`curved_geom2019.tex:594`) prints an intermediate shifted index in $f'(y^{k-1})$
  before immediately substituting the aligned $f'(y^{k-1})$/$x^k$ step in the elimination to
  Polyak's heavy-ball recurrence (`bregmanAGMY_alpha_zero_eq_heavyBall`).
- Appendix B Lemma 2 (`curved_geom2019.tex:1027`) prints $x^*$ in prose where $u^*$ is meant.
