# Wasserstein Metric-Driven Bayesian Inversion with Applications to Signal Processing (`arXiv:1807.09682v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source verified: `Revised_paper.tex` (`arXiv:1807.09682v3`, submitted `2018-12-26`).

Two statement discrepancies appear in the compiled text of `Revised_paper.tex`. Both are accompanied by compiling Lean counterexamples on canonical measure spaces and adjusted formulations in `Papers/arxiv_1807_09682/Errata.lean`.

---

### 1. Gamma Speckle Noise Parameterization (`Section 2.2`, lines 258–264)

- **Source location**: `Revised_paper.tex`, Section 2.2, lines 258–264.
- **Source statement**: Line 258 introduces multiplicative speckle noise "with mean one and variance $1/s$", and line 261 specifies
  $$\varepsilon_i \sim \mathrm{Gamma}(s, 1/s),$$
  under the explicit convention stated at lines 263–264: "Here $\mathrm{Gamma}(a, b)$ is a Gamma distribution with a shape parameter $a > 0$ and a rate parameter $b > 0$."
- **Note**: Under the shape–rate convention $\mathrm{Gamma}(a, b)$ (mean $a / b$ and variance $a / b^2$), the law $\mathrm{Gamma}(s, 1/s)$ has mean $s / (1/s) = s^2$ and variance $s / (1/s)^2 = s^3$ rather than mean $1$ and variance $1/s$ whenever $s \neq 1$. Notice that Sections 5.1.1 ($s = 60$, line 726), 5.2 ($s = 500$, line 1136), and 5.3 ($s = 1000$, line 1294) subsequently write $\mathrm{Gamma}(s, s)$ as intended.
- **Lean counterexample (`Papers/arxiv_1807_09682/Errata.lean`)**:
  - `integral_id_gammaMeasure_inv` and `variance_id_gammaMeasure_inv` prove $\int x\,\mathrm{d}\mathrm{Gamma}(s, 1/s) = s^2$ and $\mathrm{Var}(\mathrm{Gamma}(s, 1/s)) = s^3$ for all $s > 0$.
  - `gammaMeasure_inv_mean_ne_one` and `gammaMeasure_inv_variance_ne_inv` refute unit mean and variance $1/s$ for all $s > 0$ with $s \neq 1$.
  - `erratum1_counterexample_ex1A`, `erratum1_counterexample_ex2`, and `erratum1_counterexample_ex3` instantiate the discrepancy at Section 5 values $s = 60, 500, 1000$ (e.g., for $s = 60$, mean $3600 \neq 1$ and variance $216000 \neq 1/60$).
- **Formalization**: Replace $\mathrm{Gamma}(s, 1/s)$ in line 261 with $\mathrm{Gamma}(s, s)$ (`erratum1_repair`), giving exact mean $1$ and variance $1/s$ for every $s > 0$.

---

### 2. Multi-Receiver Likelihood Normalization Exponents (`Sections 5.1–5.3`, lines 768–770, 794–796, 895–897, 922–924, 1159–1161, 1318–1319)

- **Source location**: `Revised_paper.tex`, Section 5.1.1 (lines 768–770, 794–796; $N_r = 7$, $N = 101$), Section 5.1.2 (lines 895–897, 922–924; $N_r = 7$, $N = 101$), Section 5.2 (lines 1159–1161; $2 N_r = 180$, $N = 641$), and Section 5.3 (lines 1318–1319; $N_s N_r = 1005$, $N = 801$).
- **Source statement**: Across the multi-receiver examples, the joint likelihoods over $M_r > 1$ independent traces of length $N$ write the prefactor exponent $N$ (the per-trace time-step count) rather than the total sample count $M_r N$:
  $$\pi_{\text{exp}}({\bf g} \mid \boldsymbol\theta) = s^N \exp\Bigl(-s \sum_{r=1}^{M_r} d_W({\bf f}_r(\boldsymbol\theta), {\bf g}_r)\Bigr), \qquad \pi_{\text{norm}}({\bf g} \mid \boldsymbol\theta) = \frac{s^{N/2}}{(2\pi)^{N/2}} \exp\Bigl(-\frac{s}{2} \sum_{r=1}^{M_r} d_2({\bf f}_r(\boldsymbol\theta), {\bf g}_r)\Bigr).$$
- **Note**: Under the paper's stated independence product rule (Section 2.1, lines 220–225), multiplying $M_r$ likelihoods of dimension $N$ produces total sample count $M_r N$ ($707$ in §5.1, $115380$ in §5.2, and $805005$ in §5.3).
  1. For the multi-receiver Gaussian likelihood $\pi_{\text{norm}}$, integrating over the full observation space $(\mathbb{R}^N)^{M_r}$ gives $(2\pi / s)^{(M_r - 1) N / 2}$, which fails to equal $1$ whenever $M_r > 1$, $N > 0$, $s > 0$, and $s \neq 2\pi$. (In particular, for fixed $s$, the normalizing factor $(2\pi/s)^{(M_r-1)N/2}$ cancels when $s$ is fixed, whereas when $s$ is a sampled precision/rate hyperparameter its $s$-power shifts from $s^{M_r N / 2}$ to $s^{N/2}$.)
  2. For the Wasserstein exponential likelihood $\pi_{\text{exp}}$ with conjugate prior $s \sim \mathrm{Gamma}(a, b)$, changing the prefactor from $s^{M_r N}$ to $s^N$ changes the conjugate Gamma posterior shape parameter for $s$ from $a + M_r N$ to $a + N$.
- **Lean counterexamples (`Papers/arxiv_1807_09682/Errata.lean`)**:
  - `lintegral_paper_multiReceiverGaussianLikelihood` and `lintegral_paper_multiReceiverGaussianLikelihood_pi` compute the exact Lebesgue integral $\mathrm{ofReal}((2\pi / s)^{(N_r - 1)N / 2})$ over `Fin N_r → Fin N → ℝ`.
  - `paper_multiReceiverGaussianLikelihood_lintegral_ne_one` proves the integral is $\neq 1$ whenever $1 < N_r$, $0 < N$, $0 < s$, and $s \neq 2\pi$.
  - `erratum2_counterexample_ex1B` and `erratum2_ex1B_exact_integral` instantiate Section 5.1.2 ($N_r = 7$, $N = 101$, $\sigma = 0.1$, $s = 100$, ${\bf f}(\boldsymbol\theta^*)$ from d'Alembert's solution), obtaining total mass $(\pi/50)^{303} \neq 1$.
  - `erratum2_wasserstein_conjugate_exponent_repair` and `erratum2_wasserstein_counterexample_ex1`, `_ex2`, `_ex3` prove that `normalizedDensityMeasure (gammaMeasure a b)` under `s^N` vs. `s^(M_r * N)` yields distinct Gamma posteriors (`shape a + N ≠ a + M_r * N`, with distinct expectations).
- **Formalization**: Replace exponent $N$ in the prefactor by the total trace-sample count $M_r N$ (`erratum2_repair_multiReceiverGaussianLikelihood`, `erratum2_wasserstein_conjugate_exponent_repair`), and instantiate the concrete Section 5.1.1 posterior and Algorithm 1 kernel in `Papers/arxiv_1807_09682/MCMC.lean` (`ex1ATotalSamples`, `isProbabilityMeasure_ex1APosterior`, `isMarkovKernel_ex1AKernel`, `invariant_ex1AKernel`, `ex1A_noiseFree_witness`) with $M_r N = 7 \times 101 = 707$ (yielding conditional expectation $(1 + 707) / 0.1 = 7080$ for $s$ at zero misfit).

---

### Clarified Conventions and Editorial Notes

- **Piecewise linear–exponential scaling (`Section 3`, lines 434–438)**: The piecewise scaling $\hat{f}(x) = \exp(cx)$ for $x < 0$ and $\hat{f}(x) = x + 1/c$ for $x \ge 0$ (defined on $c \ne 0$) is positive iff $c > 0$, strictly increasing and injective iff $0 < c \le 1$, and globally continuous iff $c = 1$ (`Preprocessing.lean`). Because line 441 makes no claim about $c > 1$, this parameter range is recorded as an explicit hypothesis in the formalization rather than a statement discrepancy.
- **Metropolis–Hastings proposal ratio orientation (`Section 4`, lines 513–522 and Algorithm 1, lines 597–602)**: The displayed general acceptance ratio prints the proposal factor inverted as $q(\boldsymbol\theta^{(i)}, \tilde{\boldsymbol\theta}) / q(\tilde{\boldsymbol\theta}, \boldsymbol\theta^{(i)})$ instead of the standard Hastings ratio $q(\tilde{\boldsymbol\theta}, \boldsymbol\theta^{(i)}) / q(\boldsymbol\theta^{(i)}, \tilde{\boldsymbol\theta})$. Throughout Sections 4 and 5, however, the paper uses symmetric Gaussian random-walk proposals (Eq. (7)), for which the ratio cancels identically to $1$; the formalization uses the standard Hastings orientation (`mhAcceptProb`) and proves exact cancellation for the symmetric random-walk kernel (`MCMC.lean`).
- **Figure 3 caption (`Section 5.1.1`, lines 825–830)**: The caption of Figure 3 contains a minor typographical slip ("obtained by the Gaussian likelihood function" in place of "Wasserstein-driven exponential likelihood" for the more concentrated histogram); because it is figure caption prose outside any analytical statement, it does not affect the formalized results.

## Source & Attribution

- **Title**: *Wasserstein metric-driven Bayesian inversion with applications to signal processing*
- **Author(s)**: Mohammad Motamed, Daniel Appelo
- **Copyright**: Copyright © 2018 Mohammad Motamed, Daniel Appelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.09682 (`arXiv:1807.09682v3`); arXiv math.NA (submitted 2018-12-26), compiled from `Revised_paper.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization captures the analytical mathematical framework of Motamed and Appelö's preprint *Wasserstein metric-driven Bayesian inversion with applications to signal processing* (`arXiv:1807.09682v3`). All proved theorems rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no custom axioms.

Because the preprint is a computational mathematics and Bayesian inverse problems paper rather than a theorem-proof monograph:

- **In formal scope**: all signal preprocessing maps, discrete CDFs, optimal-transport `W₂²` formulations and quantile representations, shift-translation convexity identities, Gaussian and Wasserstein exponential likelihoods, Gibbs posterior normalization, noise mean/variance models, exact 1D Cauchy wave forward theory, 2D elastodynamic and acoustic PDE operators, Lamé parameter recovery, Gamma–exponential conjugacy, symmetric Gaussian random-walk Metropolis-Hastings simplification, two-block Metropolis-within-Gibbs invariance, time-shift `W²` vs. `L²` convexity witnesses, concrete Section 5.1.1 instantiation, and compiling counterexamples/repairs for source discrepancies.
- **Outside formal scope**: empirical second-order finite-difference schemes, regularized Dirac delta stencils, adaptive proposal covariance tuning heuristics, synthetic random-number draws, and empirical MCMC histogram figures from Section 5.

## Module Organization

| Paper section | Module | Main formalized contents |
|:--- |:--- |:--- |
| §3 (lines 301–444) | `Papers/arxiv_1807_09682/Preprocessing.lean` | Positivity shifts and unit-mass normalization (`normalizeSignal`, `linearShiftNormalize`), discrete CDFs (`discreteCdf`, `cdf_finiteProbMeasure_eq_discreteCdf`), discrete `W₂²` via `TauCeti.wassersteinEDist` (`discreteW2Sq`), quantile rearrangement and piecewise `Ioc` decomposition, exact shift law `W₂(μ, μ + s)² = s²`, all five scalings (including piecewise linear-exponential strict monotonicity and injectivity iff `0 < c ≤ 1`), and an oscillatory `Fin 3` benchmark witness. |
| §2, §3 (lines 182–297, 363–386, §5 noise) | `Papers/arxiv_1807_09682/Likelihoods.lean` | Gaussian likelihoods in standard-deviation and precision forms (`gaussianLikelihood`, `gaussianPrecisionLikelihood`), coordinate product factorization via `gaussianPDFReal`, Wasserstein exponential likelihood (`wassersteinLikelihood`), trace-by-trace summation (`traceByTraceMisfit`, `multiTraceWassersteinLikelihood`), `-log` deterministic cost recovery, `gibbsPosterior` / `normalizedDensityMeasure` well-definedness, and exact expectation/variance identities for additive Gaussian, `Gamma(s, s)` speckle, uniform additive, and combined multiplicative–additive noise. |
| §5.1–§5.2 (lines 644–1200) | `Papers/arxiv_1807_09682/WaveModels.lean` | 1D triple-Gaussian pulse (`ContDiff ℝ 2`) and d'Alembert solution (`wave1DSolution`) with PDE, initial-data, uniqueness, energy conservation, and Ex 1A/1B grids; 2D two-layer elastodynamic domain, Lamé recovery, symmetric Hooke stress tensor, `Elasticity.tensorDiv` residual, planar P/S-wave checks, positive-definite moment tensor, and 90-receiver array. |
| §5.3 (lines 1210–1370) | `Papers/arxiv_1807_09682/AcousticModel.lean` | 2D acoustic domain `[-1, 1] × [-2, 0]`, oscillatory Ricker wavelet and five disjoint square-supported sources, 10-subdomain piecewise velocity field `a(x; θ)`, divergence-form wave operator with interior reduction and plane-wave solutions, 201 injective boundary receivers, and 1,005-trace acquisition geometry. |
| §4 & §5.1.1 (lines 446–621, 702–790) | `Papers/arxiv_1807_09682/MCMC.lean` | Exact Gamma–exponential conjugacy (`normalizedDensityMeasure_wassersteinLikelihood_gammaMeasure`), uniform box priors on `EuclideanSpace ℝ (Fin m)`, symmetric multivariate Gaussian random-walk kernel reversibility and MH cancellation, Algorithm 1 (`alg1Kernel`) Markov property and joint posterior stationarity, global strict log-concavity of shifted `W₂²` likelihood vs. multi-modal / spurious-local-minimum oscillatory `L²` witnesses, and full Section 5.1.1 instantiation (`ex1ATotalSamples = 707`). |
| §2.2, §5.1–§5.3 discrepancies | `Papers/arxiv_1807_09682/Errata.lean` | Genuine measure-space counterexamples and adjusted formulations for (1) `Gamma(s, 1/s)` vs. `Gamma(s, s)` under the shape–rate convention and (2) single-signal exponent `N` vs. total sample count `N_r * N` in multi-receiver likelihoods and Gamma conjugate posteriors. |

## Verification

Build the paper package (`Papers.arxiv_1807_09682.*`) with:

```bash
lake build --no-ansi -q
```
