# Equivalence of the Initialized Riemann–Liouville Derivatives and the Initialized Caputo Derivatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*, `arXiv:1811.11537v1` (2018), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies identified while formalizing Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives* (`arXiv:1811.11537v1`, `main.tex`). Each item below is accompanied by a compiling counterexample on canonical carriers in `Papers/arxiv_1811_11537/ErrataWitnesses.lean` together with the amended statement proved in the main modules.

### 1. Exponent Sign in the Distributed Initial Condition (Lemma 2 and Eqs. (4), (11), (25), (38))

- **Source location (`arXiv:1811.11537v1`)**: `main.tex`, §2.3 Lemma 2 (line 95), §3.1 Eq. (4) (line 111), §3.2 Eq. (11) (line 159), §4.2 Eq. (25) (line 260), and §5.2 Eq. (38) (line 384).
- **Note**: The distributed initial state at $t = 0$ is printed as
  $$z(\omega, 0) = \int_{-a}^0 e^{-\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau.$$
  Because $\tau \in [-a, 0]$ is negative, $-\omega\tau \ge 0$ grows exponentially as $\omega \to +\infty$. Consequently, in the homogeneous evolution $e^{-\omega t} z(\omega, 0)$, the factor $e^{-\omega(t + \tau)}$ has positive exponent $\omega(a - t) > 0$ near $\tau = -a$ whenever $0 < t < a$, so the diffusive integral $\int_0^\infty \mu_\alpha(\omega) z(\omega, t)\,\mathrm{d}\omega$ diverges instead of reproducing $\psi(t) = \frac{1}{\Gamma(\alpha)} \int_{-a}^0 (t - \tau)^{\alpha - 1} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$ (which requires $e^{-\omega(t - \tau)} = e^{-\omega t} e^{\omega\tau}$). Note also that integration by parts of $\int_{-a}^0 e^{\omega\tau} f_{\mathrm{in}}'(\tau)\,\mathrm{d}\tau$ produces the $-\omega z_{RL}(\omega, 0)$ sign used by the authors in Eq. (15) (line 183), confirming that $e^{\omega\tau}$ is the intended kernel.
- **Formal counterexample**: `Papers.arxiv_1811_11537.erratum1_literal_minus_exponent_not_integrable` proves that for every $0 < \alpha < 1$ and $0 < t < a$, with the smooth history $f_{\mathrm{in}}(\tau) = \tau + a$ (satisfying $f_{\mathrm{in}}(-a) = 0$) and $f = 0$, the literal integrand $\omega \mapsto \mu_\alpha(\omega) e^{-\omega t} \int_{-a}^0 e^{-\omega\tau} (\tau + a)\,\mathrm{d}\tau$ is not integrable on $(0, \infty)$.
- **Formalized statement**: `initDiffusiveState0` (`DiffusiveModel.lean`) defines $z(\omega, 0) = \int_{-a}^0 e^{\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$, under which `initFunc_eq_diffusive_integral`, `lemma2_init_diffusive_repr_state`, and `lemma2_init_diffusive_repr` hold for all $t > 0$.

### 2. Unstated Starting-Time Vanishing and Initial-Time Matching Conditions (Eqs. (15), (19), (27), (31), (40), (45))

- **Source location (`arXiv:1811.11537v1`)**: `main.tex`, §3.2 Eqs. (15) and (19) (lines 183–189, 207), §4.2 Eqs. (27) and (31) (lines 270–275, 299), and §5.2 Eqs. (40) and (45) (lines 397–400, 430).
- **Note**: In Eq. (15), the paper evaluates the boundary bracket $\left. e^{\omega\tau} f_{\mathrm{in}}(\tau) \right|_{\tau = -a}^{\tau = 0}$ directly as $f(0)$, silently assuming both $f_{\mathrm{in}}(-a) = 0$ (consistent with continuity of the composite function $v(t)$ of §2.2 across $t = -a$, since $v(t) = 0$ for $t < -a$) and $f_{\mathrm{in}}(0) = f(0)$ (continuity across $t = 0$). Analogously, Eqs. (27) and (40) require $f_{\mathrm{in}}^{(k)}(-a) = 0$ and $f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ for all $0 \le k < n$. Without either family of conditions, the initialized Riemann–Liouville and initialized Caputo derivatives differ by non-zero power-law boundary terms.
- **Formal counterexamples**:
  - `Papers.arxiv_1811_11537.erratum2_nonzero_left_boundary_breaks_equivalence` proves on $f_{\mathrm{in}}(\tau) = 1$, $f(t) = 1$ (smooth, bounded, with $f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ for all $k$, but $f_{\mathrm{in}}(-a) = 1 \neq 0$) that ${}_0^{RL} D_t^\alpha f(t) \neq {}_0^C D_t^\alpha f(t)$ for every $n \ge 1$, $n - 1 < \alpha < n$, $a \ge 0$, and $t > 0$.
  - `Papers.arxiv_1811_11537.erratum2_interface_jump_breaks_equivalence` proves on $f_{\mathrm{in}}(\tau) = 0$ ($f_{\mathrm{in}}(-a) = 0$) and $f(t) = 1$ ($f(0) = 1 \neq f_{\mathrm{in}}(0)$) that ${}_0^{RL} D_t^\alpha f(t) \neq {}_0^C D_t^\alpha f(t)$ for every $0 < \alpha < 1$, $a \ge 0$, and $t > 0$.
- **Amended statements**: `initDiffusiveState0_deriv_ibp` records the exact boundary terms at $0$ and $-a$; `initializedRLDeriv_eq_initializedCaputoDeriv_order01`, `initializedRLDeriv_eq_initializedCaputoDeriv_order12`, and `initializedRLDerivOrder_eq_initializedCaputoDerivOrder` include the explicit hypotheses $f_{\mathrm{in}}^{(k)}(-a) = 0$ and $f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ ($k < n$); and `initializedRLDerivOrder_eq_caputo_add_boundary_defect_same` gives the exact boundary-defect sum at $-a$ when $f_{\mathrm{in}} = f \in C^n(\mathbb{R})$ without assuming vanishing at $-a$.

### 3. Splitting of Combined Convergent Spectral Integrals for $\alpha > 1$ (Eqs. (23), (29), (35), (42))

- **Source location (`arXiv:1811.11537v1`)**: `main.tex`, §4.1 Eq. (23) (lines 243–245), §4.2 Eq. (29) (lines 287–290), §5.1 Eq. (35) (lines 361–362), and §5.2 Eq. (42) (lines 415–416).
- **Note**: For $1 < \alpha < 2$ ($\beta = 2 - \alpha \in (0, 1)$), Eqs. (23) and (29) split the convergent integral
  $$\int_0^\infty \mu_{2-\alpha}(\omega)\left(\frac{\omega^2 z_{RL}(\omega, 0)}{s + \omega} - f(0)\right)\mathrm{d}\omega$$
  into $\int_0^\infty \frac{\omega^2 \mu_{2-\alpha}(\omega) z_{RL}(\omega, 0)}{s + \omega}\,\mathrm{d}\omega - f(0) \int_0^\infty \mu_{2-\alpha}(\omega)\,\mathrm{d}\omega$, and Eqs. (35) and (42) perform the analogous split for $n \ge 2$. Because $\mu_\beta(\omega) = \frac{\sin(\beta\pi)}{\pi} \omega^{-\beta}$ with $0 < \beta < 1$, the standalone integral $\int_0^\infty \mu_\beta(\omega)\,\mathrm{d}\omega$ diverges at $+\infty$ (and under Lebesgue/Bochner integration in Lean evaluates to $0$, which would break the Laplace identity whenever $f(0) \neq 0$). When kept under a single integral sign, integration by parts of $z_{RL}(\omega, 0)$ yields the cancellation $\frac{\omega^2 z_{RL}(\omega, 0)}{s + \omega} - f(0) = O(\omega^{-1})$ as $\omega \to \infty$, which is integrable against $\omega^{-\beta}$.
- **Formal counterexample**: `Papers.arxiv_1811_11537.erratum3_not_integrableOn_diffusiveKernel` proves `¬ IntegrableOn (diffusiveKernel β) (Ioi 0)` for all $0 < \beta < 1$.
- **Amended statements**: `rl_laplace_eq23_combined`, `caputo_laplace_eq29_combined`, `rl_laplace_eq35_combined`, and `caputo_laplace_eq42_combined` keep the integrand combined inside a single convergent integral on $(0, \infty)$.

### 4. Reversed Inequality in Section 5.1 Order Range

- **Source location (`arXiv:1811.11537v1`)**: `main.tex`, §5.1 heading and opening sentence (lines 303–304).
- **Note**: Section 5.1 writes "order between $n$ and $n-1$" as the strict inequality $n < \alpha < n - 1$, which is empty; Section 5.2 (line 373) writes the intended range $n - 1 < \alpha < n$.
- **Formal counterexample**: `Papers.arxiv_1811_11537.erratum4_no_alpha_between_n_and_pred` proves `¬ ((n : ℝ) < α ∧ α < (n : ℝ) - 1)`.
- **Formalized statement**: All theorems in `ArbitraryOrder.lean` use `(n : ℝ) - 1 < α` and `α < (n : ℝ)`.

### 5. Derivative Order Typo in $\partial_t^2 z_{RL}(\omega, t)$ and Typographical Notes

- **Source location (`arXiv:1811.11537v1`)**: `main.tex`, §5.1 line 340 and Eq. (35) line 354.
- **Note**: Differentiating $\partial_t z_{RL}(\omega, t) = -\omega z_{RL}(\omega, t) + f(t)$ once with respect to $t$ gives $\partial_t^2 z_{RL}(\omega, t) = \omega^2 z_{RL}(\omega, t) - \omega f(t) + f'(t)$, whereas lines 340 and 354 print $+ f''(t)$ / $+ f''(0)$. Note that the next line (line 341) for $\partial_t^3 z_{RL}$ and the general $(n-1)$-st derivative formula (lines 344–345) as well as $\Delta_1$ in Eq. (36) (lines 368–369) use the consistent derivative orders $f'(t)$ and $f^{(n-2)}(t)$.
- **Formal counterexample**: `Papers.arxiv_1811_11537.erratum5_second_deriv_zRL_typo_disproof` proves on the smooth quadratic $f(t) = t^2$ at $t = 0$ that $\partial_t^2 z_{RL}(\omega, 0) \neq \omega^2 z_{RL}(\omega, 0) - \omega f(0) + f''(0)$.
- **Formalized statement**: `iteratedDeriv_initDiffusiveState_ode` (`DiffusiveCalculus.lean`) proves the exact general recursion $\partial_t^k z(\omega, t) = (-\omega)^k z(\omega, t) + \sum_{j=0}^{k-1} (-\omega)^{k-1-j} f^{(j)}(t)$.
- **Minor typographical notes in intermediate display equations** (corrected quietly in the corresponding Lean theorems): Eq. (11) (line 158) prints $+f(t)$ instead of $+f'(t)$ in the Caputo ODE (Eq. (12) transforms $+f'(t)$); Eq. (16) (line 194) omits $\omega$ in the numerator (restored in Eq. (17)); Eq. (20) (line 220) and line 225 print $\mu_{1-\alpha}$ instead of $\mu_{2-\alpha}$, and line 326 prints $\mu_{2-\alpha}$ instead of $\mu_{n-\alpha}$; Eq. (22) (line 233) prints $s F(s)$ instead of $s^2 F(s)$; Eq. (35) (line 360) prints $+\int \mu_{n-\alpha}\{\Delta_1\}$ before writing $-\int \mu_{n-\alpha}\{\Delta_1\}$ on line 362; Eq. (39) (line 391) prints $-s^{n-1} f'(0)$ instead of $-s^{n-2} f'(0)$ (corrected in Eq. (41)); Eq. (41) (line 407) prints $Z_{RL}(\omega, 0)$ instead of $z_{RL}(\omega, 0)$; and Eqs. (6), (7), (12), (13), (21), (26), (28), (29), (33), and (42) write $t$ in place of the Laplace variable $s$ in $Z_{RL}(\omega, s)$ or $Z_C(\omega, s)$.

## Source & Attribution

- **Title**: *Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
- **Author(s)**: Jian Yuan, Guozhong Xiu, Bao Shi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1811.11537 (`arXiv:1811.11537v1`); arXiv math.GM (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_1811_11537` and are verified under standard Lean axioms without external megatheorem axioms or open-conjecture hypotheses.

The paper synthesizes the initialization-function formulation of fractional calculus with the frequency-distributed (diffusive) state-space representation of the fractional integrator to compare the initialized Riemann–Liouville fractional derivative ${}_0^{RL} D_t^\alpha f(t)$ and the initialized Caputo fractional derivative ${}_0^C D_t^\alpha f(t)$ for arbitrary non-integer order $n - 1 < \alpha < n$ ($n \ge 1$).

- **Canonical carriers**: Initialized fractional integrals and derivatives are built directly on `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDeriv`, `MeasureTheory.caputoDeriv`, `MeasureTheory.riemannLiouvilleDerivOrder`, and `MeasureTheory.caputoDerivOrder`, with explicit equivalence bridges to left-sided fractional operators anchored at $-a$ on the composite history-plus-signal profile `compositeHistory a f_in f`. Real Laplace transforms are stated on `LaplaceTransform.realLaplaceTransform`, with pointwise inversion deduced via Lerch's uniqueness theorem (`eq_of_laplace_eq_of_continuousOn`).
- **Explicit regularity and boundary conditions**: Unilateral Laplace transform identities require exponential growth bounds $|f^{(k)}(t)| \le C e^{c t}$ ($k \le n$, $t \ge 0$) and $s > \max(c, 0)$. The integration-by-parts steps relating the Caputo and Riemann–Liouville distributed initial states require $C^n$ regularity together with vanishing history derivatives at the starting time ($f_{\mathrm{in}}^{(k)}(-a) = 0$ for $k < n$) and interface matching at the initial time ($f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ for $k < n$). Both the paper's Laplace-transform route (under exponential bounds) and direct pointwise equivalence on $(0, \infty)$ without exponential growth bounds (`*_of_contDiff`) are proved, along with the exact power-law boundary-defect identity (`initializedRLDerivOrder_eq_caputo_add_boundary_defect_same`) when starting-time derivatives at $-a$ are non-zero.
- **Statement discrepancies**: Several sign, boundary-condition, and improper-integral splitting discrepancies in `arXiv:1811.11537v1` are documented with formal counterexamples in `## Formalization Notes` and `Papers/arxiv_1811_11537/ErrataWitnesses.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:1811.11537v1`) | Lean module | Main results |
|:--- |:--- |:--- |
| §2.1–§2.2 Diffusive kernel, composite history, initialized operators (Eqs. (1)–(3)) | `Papers/arxiv_1811_11537/Defs.lean` | `diffusiveKernel`, `integral_diffusiveKernel_div_add`, `integral_diffusiveKernel_mul_exp`, `compositeHistory`, `initFunc`, `initializedRLIntegral`, `initializedRLDeriv`, `initializedCaputoDeriv`, `initializedRLDerivOrder`, `initializedCaputoDerivOrder`, canonical `MeasureTheory` bridges |
| §2.3 Diffusive representation of fractional integrals (Lemmas 1–2) | `Papers/arxiv_1811_11537/DiffusiveModel.lean` | `uninitDiffusiveState`, `initDiffusiveState0`, `initDiffusiveState`, `eq_initDiffusiveState_of_hasDerivAt`, `lemma1_uninit_diffusive_repr`, `lemma2_init_diffusive_repr` |
| §3–§5 Operational Laplace calculus & ODE transforms (Eqs. (6), (12), (26), (39)) | `Papers/arxiv_1811_11537/LaplaceCalculus.lean` | `realLaplaceTransform_iteratedDeriv_of_tendsto`, `eqOn_of_realLaplaceTransform_eq`, `realLaplaceTransform_initDiffusiveState`, `realLaplaceTransform_caputoDiffusiveState` |
| §3–§5 Higher-order ODE recursion, integration by parts & parametric differentiation | `Papers/arxiv_1811_11537/DiffusiveCalculus.lean` | `iteratedDeriv_initDiffusiveState_ode`, `initDiffusiveState0_deriv_ibp`, `initDiffusiveState0_iteratedDeriv_ibp`, `iteratedDeriv_initializedRLIntegral_eq_diffusive`, `tendsto_iteratedDeriv_initializedRLIntegral_zero` |
| §3–§5 Fubini interchange for Laplace–diffusive integrals | `Papers/arxiv_1811_11537/DiffusiveFubini.lean` | `integrableOn_exp_neg_mul_diffusiveIntegral`, `realLaplaceTransform_diffusiveIntegral` |
| §3 Equivalence for order $0 < \alpha < 1$ (Eqs. (4)–(19)) | `Papers/arxiv_1811_11537/OrderZeroOne.lean` | `rl_diffusive_model_order01`, `rl_laplace_eq9`, `caputo_diffusive_model_order01`, `caputo_laplace_eq17`, `laplace_initializedRLDeriv_eq_caputo_order01`, `initializedRLDeriv_eq_initializedCaputoDeriv_order01`, `riemannLiouvilleDeriv_eq_caputoDeriv_composite_order01` |
| §4 Equivalence for order $1 < \alpha < 2$ (Eqs. (20)–(31)) | `Papers/arxiv_1811_11537/OrderOneTwo.lean` | `rl_diffusive_model_order12`, `rl_laplace_eq23_combined`, `caputo_diffusive_model_order12`, `caputo_laplace_eq29_combined`, `laplace_initializedRLDeriv_eq_caputo_order12`, `initializedRLDeriv_eq_initializedCaputoDeriv_order12`, `riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_order12` |
| §5 Equivalence for arbitrary order $n - 1 < \alpha < n$ (Eqs. (32)–(45)) | `Papers/arxiv_1811_11537/ArbitraryOrder.lean` | `deltaOne_eq_deltaTwo`, `rl_diffusive_model_arbitrary`, `rl_laplace_eq35_combined`, `caputo_diffusive_model_arbitrary`, `caputo_laplace_eq42_combined`, `laplace_initializedRLDerivOrder_eq_caputo`, `initializedRLDerivOrder_eq_initializedCaputoDerivOrder`, `initializedRLDerivOrder_eq_caputo_add_boundary_defect_same` |
| Non-vacuity & formalization notes counterexamples | `Papers/arxiv_1811_11537/ErrataWitnesses.lean` | `intended_domain_nonvacuity_arbitrary_order`, `erratum1_literal_minus_exponent_not_integrable`, `erratum2_nonzero_left_boundary_breaks_equivalence`, `erratum2_interface_jump_breaks_equivalence`, `erratum3_not_integrableOn_diffusiveKernel`, `erratum4_no_alpha_between_n_and_pred`, `erratum5_second_deriv_zRL_typo_disproof` |
