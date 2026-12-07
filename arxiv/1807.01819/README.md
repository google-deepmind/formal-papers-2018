# Renewal-Scaled Solutions of the Kolmogorov Forward Equation for Residual Times (`arXiv:1807.01819v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of **Joe Klobusicky** (published as
Joseph Klobusicky in `v3`), *"Renewal-scaled solutions of the Kolmogorov forward equation for
residual times"*, `arXiv:1807.01819v3` (2018; updated 2022), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records two minor repairable discrepancies in Joseph Klobusicky, *"Renewal-scaled
solutions of the Kolmogorov forward equation for residual times"*, `arXiv:1807.01819v3`
(which remain present in `v3`), along with their formal disproofs and adjusted formulations in
`namespace Papers.arxiv_1807_01819`.

---

### Equations `(3.2)`–`(3.4)` (`solutions.tex:134, 138, 142, 146`, `arXiv:1807.01819v3`): Intermediate Sign in the Rescaled Laplace ODE

#### Source Statement
In Section 3 (`solutions.tex:132-147`), when rewriting the Laplace transform ODE `(2.7)`
(`solutions.tex:87`, where the source prints
`\frac{d}{d\tau}\bar{u} - q\bar{u} = (\bar{p}(q) - 1) u(0, s)`) in
measure notation, the intermediate displays write `(1 - \bar{P}(q))` instead of
`(\bar{P}(q) - 1) = -(1 - \bar{P}(q))` (and `(3.2)` writes `- q U` for `- q \bar{U}`):

* `(3.2)` (`solutions.tex:134`):
  $\frac{d}{d\tau}\bar{U} - q U = (1 - \bar{P}(q)) \alpha(\tau)$,
* `solutions.tex:138` and `(3.3)` (`solutions.tex:142`):
  $\frac{d}{dt}(e^{-q\tau(t)} \bar{F}_t) = (1 - \bar{P}(q)) e^{-q\tau(t)}$,
* `(3.4)` (`solutions.tex:146`):
  $\bar{F}_t(q) e^{-q\tau(t)} - \bar{F}_0(q) = (1 - \bar{P}(q)) \int_0^t e^{-q\tau(s)}\,ds$.

Taking $t \to \infty$ in `(3.4)` would yield $-\bar{F}_0(q) = (1 - \bar{P}(q)) \int_0^\infty e^{-q\tau(s)}\,ds$, whereas the subsequent equations `(3.5)` (`solutions.tex:151`) and `(3.6)` (`solutions.tex:155`) restore the correct sign.

#### Lean 4 Disproof and Adjusted Formulation
In `Papers/arxiv_1807_01819/StrongRescaling.lean` (verified under standard Lean axioms):

* **Disproof of literal sign**: `not_literal_rescaled_integral_form` proves that for every
  `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `t > 0`, and `q > 0` (non-vacuous
  by `expDensity_mem_ClassicalDensitySpace`), the literal positive sign in `(3.4)` fails strictly
  (the left-hand side is strictly negative while the literal right-hand side is strictly positive).
* **Formalization**: `hasDerivWithinAt_exp_neg_mul_laplaceTransform_rescaled` and
  `laplaceTransform_rescaled_integral_form` prove `(3.3)` and `(3.4)` with the exact coefficient
  `(\bar{P}(q) - 1) = -(1 - \bar{P}(q))` matching `(2.7)`, from which `(3.5)` and `(3.6)` follow
  directly (`laplaceTransform_initial_eq_integral_rescaled`,
  `laplaceTransform_strongSolution_rescaled`).

---

### Theorem 4(3) (`solutions.tex:198`, `arXiv:1807.01819v3`): Strict Monotonicity of $A(\tau)$ vs. $A^\dagger(t)$

#### Source Statement
In the Theorem in Section 3.2 (`solutions.tex:191-198`, item `(3)` at `solutions.tex:198`), for a
nondefective holding time measure $P \in \mathcal{P}(\mathbb{R}^+)$ ($P(\{0\}) < 1$) and initial
data $F_0 \in \mathcal{P}(\mathbb{R}^+)$, statement `(3)` writes:

> "(3) If $A^\dagger(t)$ is strictly increasing, then for $t > 0$, the map $t \mapsto F_t$ is
> continuous in $\mathcal{P}(\mathbb{R}^+)$ under the weak topology."

By contrast, the author's proof of statement `(3)` (`solutions.tex:257`) and the discussion in
Remark 7 (`solutions.tex:208-209`) state the condition on $A(\tau)$ itself:

> "For part *(3)*, note that if $A(\tau)$ is strictly increasing, then $\tau(t)$ is continuous.
> From (3.6), it is clear that $\bar{F}_t(q)$ is continuous in $t$, which in turn implies that
> $F_t$ evolves continuously under the weak topology in the space of measures."
> (`solutions.tex:257`)

> "One such sufficient condition, for instance, is if $P(x)$ is strictly increasing on an interval
> about the origin. The point here is that jumps in the solution only occur when $A(\tau)$ is
> constant in an interval. As we will see in Section 3.3, point masses arriving at the origin
> (corresponding to jumps in $A(\tau)$) are continuously redistributed in the $t$ time scale."
> (`solutions.tex:208-209`)

#### Analysis and Counterexample to the Literal $A^\dagger$-Hypothesis
For the generalized inverse $\tau(t) = A^\dagger(t) = \inf \{s \in \mathbb{R}^+ \mid A(s) > t\}$ of
the right-continuous nondecreasing cumulative function $A(\tau) = (F_0 * \sum_{i=0}^\infty P^{*(i)})([0, \tau])$:

* Jumps in $A(\tau)$ (atoms of $A$) correspond to intervals on which $A^\dagger(t)$ is *constant*
  (yet continuous inside the interval, as illustrated in Section 3.3 where $A^\dagger(t) = 1$ on
  $(0, 1)$ and $t \mapsto F_t$ is weakly continuous on $(0, \infty)$).
* Flat intervals on which $A(\tau)$ is *constant* at height $t_0 > 0$ correspond to *jump
  discontinuities* of $A^\dagger(t)$ at $t_0$, even when $A(\tau)$ is continuous (so that
  $A^\dagger(t)$ is strictly increasing on $[0, \infty)$).

Concretely, take the uniform initial distribution $F_0 = \mathrm{Unif}([0, 1])$ on $[0, 1]$ and the
nondefective deterministic holding time measure $P = \delta_2$ ($P(\{0\}) = 0 < 1$). Then
$P^{*(i)} = \delta_{2i}$ and $F_0 * P^{*(i)} = \mathrm{Unif}([2i, 2i + 1])$, so $A(\tau)$ increases
linearly on $[2i, 2i + 1]$ and is constant equal to $i + 1$ on each interval $[2i + 1, 2i + 2]$.
Its generalized inverse is explicitly
$$A^\dagger(t) = t + \lfloor t \rfloor \quad \text{for all } t \ge 0,$$
which is strictly increasing on $[0, \infty)$, but has a unit jump at $t = 1 > 0$
($\lim_{t \to 1^-} A^\dagger(t) = 1 \ne 2 = A^\dagger(1)$). Since
$\bar{F}_t(q) = (1 - \bar{P}(q)) e^{q \tau(t)} \int_t^\infty e^{-q \tau(s)} \, ds$ and
$t \mapsto (1 - \bar{P}(q)) \int_t^\infty e^{-q \tau(s)} \, ds$ is continuous and strictly positive
on $[0, \infty)$ for every $q > 0$, $\bar{F}_t(1)$ has a jump discontinuity at $t = 1 > 0$ (jumping
by a factor of $e$), and hence $t \mapsto F_t$ is not weakly continuous at $t = 1 > 0$.

#### Lean 4 Counterexample and Adjusted Formulation
In `Papers/arxiv_1807_01819/ContinuityAndExample.lean` (inside
`namespace Papers.arxiv_1807_01819`), we formalize both the counterexample to the literal
$A^\dagger$-strict-monotonicity wording and the sharp amended theorem under standard Lean axioms:

* **Counterexample and non-vacuity**: `counterexampleF0`, `counterexampleP`,
  `counterexampleP_singleton_zero_lt_one`, `renewalTimeScale_counterexample`,
  `strictMonoOn_renewalTimeScale_counterexample`,
  `not_continuousAt_renewalTimeScale_counterexample_one`,
  `not_continuousAt_renewalScaledLaplace_counterexample_one`, and
  `counterexample_literal_theorem4_part3`.
* **Formalization**: `continuousAt_renewalScaledLaplace_iff`,
  `continuousAt_renewalScaledProbMeasure_iff`,
  `strictMonoOn_delayedRenewalCDF_imp_continuousOn_renewalTimeScale`,
  `continuousOn_renewalScaledProbMeasure_of_strictMonoOn_delayedRenewalCDF`, and
  `continuousOn_renewalScaledProbMeasure_of_strictMono_near_zero`, proving that
  $t \mapsto F_t$ is weakly continuous at $t > 0$ if and only if $A^\dagger$ is continuous at $t$,
  which holds for all $t > 0$ whenever $A(\tau)$ is strictly increasing on
  $\{\tau \ge 0 \mid A(\tau) > 0\}$ (matching the author's proof at `solutions.tex:257` and the
  sufficient condition in Remark 7 at `solutions.tex:208-209`).

## Source & Attribution

- **Title**: *Renewal-scaled solutions of the Kolmogorov forward equation for residual times*
- **Author(s)**: Joe Klobusicky
- **Copyright**: Copyright © 2018 Joe Klobusicky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.01819 (`arXiv:1807.01819v3`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_1807_01819` and are verified solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every compiled definition, asymptotic expansion, Laplace-transform
identity, theorem, remark, and worked example in `arXiv:1807.01819v3`:

1. **Section 1 & Section 2.1 (`intro.tex:1-58`, `solutions.tex:1-65`) — Delayed Renewal Process,
   Dynamical System Representation, and Forward Equation Derivation**:
   - Delayed renewal process `N(τ)` (`TauCeti.Probability.renewalCount` / `renewalCountNat`) and
     residual time `R(τ)` (`TauCeti.Probability.renewalExcess`), renewal density `α(τ)`
     (`renewalDensity`), explicit solution formula `u(x, τ)` (`strongSolution`, Eq. `(1.4)`), and
     expected renewals `A(τ) = E[N(τ)] = ∫₀^τ α(s) ds` (`expectedRenewals`,
     `expectedRenewals_eq_delayedRenewalCDF`, `tsum_probReal_arrival_eq_expectedRenewals`,
     `integral_renewalCountNat_eq_expectedRenewals`, Eq. `(1.6)`) proved in full `L¹(ℝ₊)`
     density generality (`L1DensitySpace`, `intro.tex:23, 53`).
   - Unit-speed drift and origin reassignment identities for `R(τ)` (`renewalExcess_at_arrival_eq`,
     `renewalExcess_drift_on_interval`, Figure 2.1, `onespecpic.eps`).
   - Second-order asymptotic expansions `(2.1)` (`asymptotic_prob_interval`), `(2.2)`
     (`asymptotic_prob_eventA`), and `(2.3)` (`asymptotic_prob_eventB`), and derivation of the
     Kolmogorov forward PDE `∂_τ u(x, τ) - ∂_x u(x, τ) = p(x) u(0, τ)` (`(1.3)`) by equating
     `(Δx)²` coefficients (`kolmogorov_forward_eq_of_asymptotic_balance`, with explicit witness
     `exists_asymptotic_balance_witness`).

2. **Section 2.2 & Section 3 (`solutions.tex:66-157`) — Classical Strong Solutions (Definition 1,
   Theorem 2) and Rescaling by Expected Renewals**:
   - Classical density space `𝒞` (`ClassicalDensitySpace`, Eq. `(2.4)`) and strong solutions
     (`IsStrongSolution`, Definition 1, `solutions.tex:72-75`).
   - Integration along characteristics `(2.5)`, renewal trace identity `u(0, τ) = α(τ)`, Laplace
     transform ODE `(2.7)` and solution `(2.8)`, Laplace renewal identity `(2.9)` and series
     `(2.10)`–`(2.11)`.
   - **Theorem 2 (`solutions.tex:120`)**: existence, uniqueness, explicit formula
     `(1.4)`, and invariance `u(·, τ) ∈ 𝒞` for all `τ > 0` (`existsUnique_strongSolution`).
   - Change of time scale `t = A(τ)` (`solutions.tex:136`, `(3.1)`–`(3.6)`) and derivation of the
     renewal-scaled Laplace formulas `(3.4)` (with sign repair logged in `## Formalization Notes`,
     `not_literal_rescaled_integral_form`), `(3.5)`, and `(3.6)`.

3. **Section 3.1 & Section 3.2 (`solutions.tex:159-258`) — Measure-Valued Renewal-Scaled Solutions
   (Definition 3, Theorem 4, and Remarks 5–7)**:
   - Delayed renewal measure `A = F₀ ∗ ∑_{i≥0} P^{*(i)}` (`delayedRenewalMeasure`, Eq. `(3.7)`),
     cumulative function `A(τ)` (`delayedRenewalCDF`), generalized inverse `f†`
     (`generalizedInverse`, Eq. `(3.9)`), intrinsic time scale `τ(t) = A†(t)`
     (`renewalTimeScale`, Eq. `(3.10)`), and renewal-scaled measure solutions
     (`renewalScaledLaplace`, `complexLaplaceTransform`, `complexRenewalScaledLaplace`,
     `renewalScaledMeasure`, `IsRenewalScaledSolution`, Definition 3, `solutions.tex:184-186`),
     together with analytic continuation and full equivalence on the complex half-plane `Re(q) > 0`
     (`complexLaplaceTransform_renewalScaledMeasure`, `isRenewalScaledSolution_iff_complex`).
   - **Theorem 4(1) (`solutions.tex:194`)**: weak convergence `F_t^n → F_t` in
     `ProbabilityMeasure ℝ≥0` at all continuity points of `A†(t)` whenever `u₀^n → F₀` and
     `p^n → P` weakly (`tendsto_strongSolution_rescaled_of_tendsto`), including Feller's Laplace
     continuity theorem on `ProbabilityMeasure ℝ≥0`, truncation and uniform linear renewal bounds
     `A^n(τ) ≤ aτ + b` and `τ^n(t) ≥ (t - b)/a` (`(3.14)`–`(3.17)`), convergence of generalized
     inverses at continuity points of `A†`, and dominated convergence of `∫_t^∞ e^{-qτ^n(s)} ds`
     (`(3.13)`), with explicit witness `exists_tendsto_strongSolution_rescaled_witness`.
   - **Theorem 4(2) (`solutions.tex:196`)**: for any nondefective `P ∈ 𝒫(ℝ⁺)` (`P({0}) < 1`) and
     `F₀ ∈ 𝒫(ℝ⁺)`, `F_t` is a probability measure on `ℝ⁺` for all `t ≥ 0`
     (`isProbabilityMeasure_renewalScaledMeasure`, `isRenewalScaledSolution_renewalScaledMeasure`,
     `isRenewalScaledSolution_unique`).
   - **Theorem 4(3) (`solutions.tex:198, 257`) & `## Formalization Notes`**: formal counterexample to
     the literal wording `"If A†(t) is strictly increasing"` (`F₀ = Unif([0, 1])`, `P = δ₂`, where
     `A†(t) = t + ⌊t⌋` is strictly increasing on `[0, ∞)` with a jump at `t = 1 > 0` causing
     `t ↦ F_t` to jump at `t = 1`), together with the adjusted formulation matching the paper's
     proof at `solutions.tex:257` (`continuousAt_renewalScaledProbMeasure_iff`,
     `continuousOn_renewalScaledProbMeasure_of_strictMonoOn_delayedRenewalCDF`, weak continuity of
     `t ↦ F_t` at all continuity points of `A†` and on `(0, ∞)` whenever `A(τ)` is strictly
     increasing on `{τ ≥ 0 | A(τ) > 0}`; see `## Formalization Notes`).
   - **Remarks 5, 6, and 7 (`solutions.tex:200-209`)**: weak density of `𝒞` in `𝒫(ℝ⁺)` (Remark 5,
     `exists_seq_classicalDensitySpace_tendsto`), càdlàg generalized inverse `A†` vs. càglàd
     quantile (Remark 6, `leftQuantile`, `continuousWithinAt_leftQuantile_Iic`,
     `leftQuantile_eq_generalizedInverse_of_continuousAt`), and sufficient condition `P(x)` strictly
     increasing on an interval about the origin (Remark 7,
     `continuousOn_renewalScaledProbMeasure_of_strictMono_near_zero`, with explicit witness
     `exists_strictMono_near_zero_witness`).

4. **Section 3.3 (`solutions.tex:259-297`) — Point-Mass Initial Condition
   Example**:
   - Monodisperse initial data `F₀ = δ₁` (`F₀(x) = 1_{[1, ∞)}(x)`) with exponential holding time
     density `p(x) = e^{-x}` (`expDensity`, `expOneMeasure`), Laplace transforms `(3.18)`
     (`laplaceTransform_delayedRenewalMeasure_ptmass`), explicit `A(τ)` (`(3.19)`,
     `delayedRenewalCDF_ptmass`) and `τ(t) = A†(t)` (`(3.20)`, `renewalTimeScale_ptmass`),
     renewal-scaled Laplace transform `F̄_t(q) = t/(q + 1) + (1 - t)` on `(0, 1]`
     (`solutions.tex:283-288`, `renewalScaledLaplace_ptmass_le_one`,
     `renewalScaledLaplace_ptmass_gt_one`), measure representation `F_t = (1 - t)δ₀ + t Exp(1)` for
     `t ∈ (0, 1]` (`renewalScaledMeasure_ptmass_le_one`) and `F_t = Exp(1)` for `t > 1`
     (`renewalScaledMeasure_ptmass_gt_one`), and stationarity of `u(x, τ) = e^{-x}`
     (`stationary_exp_isStrongSolution`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1807_01819/Defs.lean` | Core definitions (`ClassicalDensitySpace`, `ContinuousDensitySpace`, `L1DensitySpace`, `densityMeasure`, `IsStrongSolution`, `renewalDensity`, `strongSolution`, `expectedRenewals`, `delayedRenewalMeasure`, `delayedRenewalCDF`, `generalizedInverse`, `renewalTimeScale`, `renewalScaledLaplace`, `complexLaplaceTransform`, `complexRenewalScaledLaplace`, `renewalScaledMeasure`, `IsRenewalScaledSolution`), dynamical system representation (Section 2.1, Figure 2.1), and asymptotic expansion derivation `(2.1)`–`(2.3)` of `(1.3)`. |
| `Papers/arxiv_1807_01819/RenewalDensity.lean` | Properties of `densityMeasure`, continuity, renewal integral equation, positivity, series expansion, and `C¹` regularity of `α(τ)`, and delayed renewal expectation `A(τ) = E[N(τ)]` (`(1.6)`) for general `L1DensitySpace` densities. |
| `Papers/arxiv_1807_01819/StrongSolutions.lean` | Integration along characteristics `(2.5)`, renewal trace identity `u(0, τ) = α(τ)`, and existence and uniqueness of strong solutions in `𝒞` (Theorem 2). |
| `Papers/arxiv_1807_01819/StrongRescaling.lean` | Laplace transform ODE `(2.7)`–`(2.8)`, Laplace renewal identities `(2.9)`–`(2.11)`, strict monotonicity and `C¹` invertibility of `A(τ)`, and expected-renewal rescaling `(3.1)`–`(3.6)` for classical strong solutions. |
| `Papers/arxiv_1807_01819/MeasureBounds.lean` | Local finiteness, right-continuity, Laplace transform, and divergence of `A` and `A(τ)`, generalized inverse `f†` properties and convergence at continuity points, and integrability of `e^{-q A†(s)}`. |
| `Papers/arxiv_1807_01819/FellerContinuity.lean` | Feller's Laplace continuity theorem on `ProbabilityMeasure ℝ≥0` (tightness, compactness, weak convergence from Laplace transforms) and weak convergence of delayed renewal CDFs. |
| `Papers/arxiv_1807_01819/DensityApproximation.lean` | Weak density of the classical density space `𝒞` in `ProbabilityMeasure ℝ≥0` (Remark 5). |
| `Papers/arxiv_1807_01819/LordenBounds.lean` | Truncation comparison `(3.14)` and Lorden's linear upper bound `(3.15)` for delayed renewal functions. |
| `Papers/arxiv_1807_01819/MeasureSolutions.lean` | Uniform linear renewal bounds `(3.16)`–`(3.17)`, dominated convergence `(3.13)`, weak convergence of renewal-scaled strong solutions at continuity points of `A†` (Theorem 4(1)), probability-measure existence and uniqueness of `F_t` for all `t ≥ 0` (Theorem 4(2)), and complex half-plane `Re(q) > 0` Laplace analyticity and Definition 3 equivalence. |
| `Papers/arxiv_1807_01819/ContinuityAndExample.lean` | Sharp continuity iff characterization and amended Theorem 4(3), counterexample to the literal `A†`-strict-monotonicity hypothesis (`## Formalization Notes`), Remarks 6 and 7 (Section 3.2), the point-mass initial condition example `(3.18)`–`(3.20)` (Section 3.3), and unconditional non-vacuity witnesses. |
