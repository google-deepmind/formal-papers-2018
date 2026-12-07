# Approximating Hamiltonian dynamics with the Nyström method (`arXiv:1804.02484`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximating Hamiltonian dynamics with the Nyström method*
- **Author(s)**: Alessandro Rudi, Leonard Wossnig, Carlo Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini
- **Copyright**: Copyright © 2018 Alessandro Rudi, Leonard Wossnig, Carlo Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.02484 (`arXiv:1804.02484v4`); DOI: https://doi.org/10.22331/q-2020-02-20-234
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Rudi, Wossnig, Ciliberto, Rocchetto, Pontil, and Severini's paper *Approximating Hamiltonian dynamics with the Nyström method* (`arXiv:1804.02484`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

All results are proved end-to-end, including self-contained proofs of Lieb's concavity theorem, Tropp's master CGF bound, and Tropp's intrinsic-dimension Matrix Bernstein inequalities (building on `CslibFrontier`'s quantum relative entropy), Nakamoto's unitary perturbation inequality, spectral Taylor remainders, and a second-order ODE variation-of-constants proof of sharp operator-Lipschitz bounds on positive semidefinite matrices. Lemma 1, Lemma 2, Theorem 1 (`thm:main_psd`), and Theorem 3 (`thm:sample_based_Ham_sim`) are proved literally as stated; Lemma 3 and Theorem 2 are accompanied by compiling counterexamples to their literal small-scale parameter regimes together with sharp repaired formulations (see `## Formalization Notes`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1804_02484.Defs` | Qubit indices `QubitIdx n`, Frobenius/operator norms, true evolution `trueState`, sampling PMFs, PSD Nyström & Horner recurrences, and general Hermitian estimators. |
| `Papers.arxiv_1804_02484.Sampling` | Section 3 (`sec:sampling`, Algorithm 1 `alg:sampling`) inverse-CDF sampling correctness, query count, and sparsity Remark 1. |
| `Papers.arxiv_1804_02484.MatrixBernstein` | Lieb's concavity theorem, Tropp's master CGF inequality, and one-sided/two-sided intrinsic-dimension Matrix Bernstein inequalities. |
| `Papers.arxiv_1804_02484.PsdAnalytic` | Unitary evolution, Nakamoto perturbation bound, Taylor remainder, Moore–Penrose & Horner identities, Lemma 1, and Lemma 2. |
| `Papers.arxiv_1804_02484.PsdSimulation` | Lemma 3 (counterexample + sharp repairs), Theorem 1 (`thm:main_psd`), Theorem 3 (`thm:sample_based_Ham_sim`), and PSD complexity bounds. |
| `Papers.arxiv_1804_02484.HermitianAnalytic` | Second-order ODE operator-Lipschitz bounds for `l(X)` and `m(X)` on PSD matrices, exact `exp(i H t)` decomposition, Taylor truncation, and Matrix Bernstein concentration for `‖A Aᴴ - H^2‖`. |
| `Papers.arxiv_1804_02484.HermitianSimulation` | Theorem 2 (Repairs A & B + Walsh–Hadamard counterexample), trace-shift minimization & Corollary 1 (`co:maininformal`), complexity bounds, and non-degenerate joint-hypothesis witnesses. |
| `Papers.arxiv_1804_02484` | Root umbrella re-exporting all seven submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1804_02484`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition (`def:Tang`, lines 240–243) | `vectorSamplePMF` | Faithful |
| Definition (`def:our`, lines 251–254) | `hermitianRowSamplePMF`, `psdDiagSamplePMF` | Faithful |
| Definition (`cond:row-search`, Eq. `norm_diag`, lines 353–362) | `QubitIdx`, `prefixSet`, `prefixWeight`, `colNormSq` | Faithful |
| Algorithm 1 (`alg:sampling`, lines 366–394) | `binaryTreeSample`, `volume_binaryTreeSample_eq`, `prob_binaryTreeSample_psd`, `prob_binaryTreeSample_hermitian`, `binaryTreeTotalQueries_eq` | Faithful to prose spec (see Formalization Notes) |
| Remark 1 (lines 395–397) | `invDiagHamiltonian`, `invDiagHamiltonian_posDef`, `invDiagHamiltonian_nnz_eq` | Faithful |
| Algorithm 2 (`alg:Nystrom`, Eq. `eq:algo`, lines 432–471) | `psdNystromH`, `psdApproxOp`, `psdHornerVec`, `psdApproxState`, `psdApproxState_eq_horner`, `conjTranspose_mul_eq_sum_blocks` | Faithful |
| Theorem 1 (`thm:main_psd`, lines 475–488) | `theorem_main_psd`, `psdTimeCost`, `psdMemoryCost`, `psdMemoryCost_le` | Faithful (literal statement) |
| Lemma 1 (`lemma:base-decomposition`, lines 498–519) | `lemma_base_decomposition`, `norm_trueEvolutionOp_sub_le`, `norm_trueEvolutionOp_sub_trunc_le` | Faithful |
| Lemma 2 (`lemma:nystrom-analytic-bound`, lines 525–562) | `lemma_nystrom_analytic_bound`, `psdNystromH_eq_factor_proj`, `norm_psdNystromH_le` | Faithful |
| Lemma 3 (`lemma:nystrom-probabilistic-bound`, lines 564–603) | `lemma3_literal_counterexample`, `lemma_nystrom_probabilistic_bound_repaired`, `lemma_nystrom_probabilistic_bound_of_one_le_trace` | Repaired (see Formalization Notes) |
| Section 5 estimator (Eq. `eq:algo-frob`, lines 652–686) | `hermitianSampleA`, `hermitianFTrunc`, `hermitianGTrunc`, `hermitianZTrunc`, `hermitianZExact`, `hermitianApproxState`, `trueEvolutionOp_eq_hermitianAux` | Faithful |
| Theorem 2 (`thm:main`, informal `th:maininformal`, Eqs. `eq:Mquation`–`eq:Kquation`, lines 198–203, 689–716) | `theorem2_literal_counterexample`, `theorem_main_hermitian_repaired`, `theorem_main_hermitian_of_scale`, `log_frobeniusNormSq_div_opNorm_sq_le`, `hermitianTimeCost`, `hermitianSpaceCost`, `hermitianSpaceCost_le` | Repaired (see Formalization Notes) |
| Trace-shift Corollary 1 (`co:maininformal`, Eq. `eq:new_bound`, lines 206–210, 719–728) | `trace_shift_phase_eq`, `frobeniusNormSq_sub_smul_one_eq`, `frobeniusNormSq_sub_optShift_le`, `corollary_trace_shifted_simulation` | Faithful (built on repaired Theorem 2) |
| Theorem 3 (`thm:sample_based_Ham_sim`, informal `th:sampleinformal`, lines 229–233, 839–850) | `theorem_sample_based_hamiltonian_simulation`, `densityMatrix_memory_and_gram_cost_le` | Faithful (literal statement) |
| Non-vacuity witnesses | `witnessDensityMatrix`, `witnessDensityMatrix_isDensityMatrix`, `witness_psd_and_density_simulation`, `witness_hermitian_indefinite_simulation` | Non-degenerate joint witnesses |

Two background theorems quoted from external literature for context (Theorem 3 of Drineas–Mahoney 2005 on lines 303–308 and the quantum sample-based simulation theorem of Lloyd–Mohseni–Rebentrost 2014 on lines 829–832) are not original claims of this paper.

## Upstream Reuse

This formalization directly reuses canonical library infrastructure across `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Mathlib`**: Spectral operator norm (`Matrix.Norms.L2Operator`), continuous functional calculus (`cfc`, `Matrix.IsHermitian.cfc_eq`, `CFC.sqrt`), matrix exponential (`NormedSpace.exp`, `Matrix.exp_conj`, `Matrix.exp_add_of_commute`), `Matrix.PosSemidef` / `Matrix.PosDef`, `EuclideanSpace`, `PMF`, and Lebesgue `volume`.
- **`TauCeti`**: `TauCeti.Analysis.InnerProductSpace.MoorePenrose` (`LinearMap.moorePenroseInverse`, used to construct `matrixPinv` and `psdNystromH`), `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.re_trace_mul_conjTranspose_self`), `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.l2_opNorm_one_le`, `Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq`), and `TauCeti.Analysis.Matrix.Sqrt` (`Matrix.PosDef.isUnit_det_sqrt`).
- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix` (`CslibFrontier.Foundations.Quantum.DensityMatrix`), `Cslib.Quantum.relativeEntropy` convexity/monotonicity (`CslibFrontier.Foundations.Quantum.RelativeEntropy`, used to prove Lieb's concavity theorem unconditionally), `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Product`), `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl` (`CslibFrontier.Probability.PMF.Event`), and `Matrix.PosSemidef.trace_mul_nonneg` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`).

## Formalization Notes

1. **Lemma 3 (`lemma:nystrom-probabilistic-bound`, `main.tex:564–573`, `arXiv:1804.02484`) — scale-invariance of the sample threshold**:
   The stated sample condition $M \ge \max(405\,\mathrm{Tr}(H),\, 67\,\mathrm{Tr}(H)\log(\mathrm{Tr}(H)/(2\delta)))$ scales linearly with $\mathrm{Tr}(H)$, whereas both the sampling distribution $p(q) = H_{qq}/\mathrm{Tr}(H)$ and the normalized deviation $\beta(\tau)$ at $\tau = (9\,\mathrm{Tr}(H)/M)\log(M/(2\delta))$ are strictly invariant under positive rescaling $H \mapsto c H$. Consequently, when $\mathrm{Tr}(H) < 1/405$, the literal condition permits $M = 1$, for which $\beta(\tau) > 1/2$ deterministically on a $2 \times 2$ scalar matrix.
   - **Counterexample**: `Papers.arxiv_1804_02484.lemma3_literal_counterexample` constructs $H = 10^{-4} I_2$ ($\mathrm{Tr}(H) = 2 \cdot 10^{-4}$), $S = 10^{-2} I_2$, $\delta = 49/100$, and $M = 1$, satisfying all literal hypotheses of Lemma 3 with $\tau > 0$ while $P(\beta(\tau) \le 1/2) = 0 < 1 - \delta$.
   - **Repairs**: `Papers.arxiv_1804_02484.lemma_nystrom_probabilistic_bound_repaired` proves the sharp scale-invariant statement under $M \ge 36 \log(18/\delta)$, and `Papers.arxiv_1804_02484.lemma_nystrom_probabilistic_bound_of_one_le_trace` proves the exact literal hypothesis whenever $1 \le \mathrm{Tr}(H)$.
   - **Downstream impact**: Theorem 1 (`thm:main_psd`) and Theorem 3 (`thm:sample_based_Ham_sim`) are unaffected and are proved **literally as stated** (`Papers.arxiv_1804_02484.theorem_main_psd`, `Papers.arxiv_1804_02484.theorem_sample_based_hamiltonian_simulation`), because in the small-scale regime $t \|H\| \le \varepsilon/2$ the deterministic bound $\|H - \widehat{H}\| \le \|H\|$ suffices directly, while for $t \|H\| > \varepsilon/2$ the second branch of Theorem 1's sample budget already implies $M \ge 36 \log(18/\delta)$.

2. **Theorem 2 (`thm:main`, `main.tex:689–703`, `arXiv:1804.02484`) — omitted linear Bernstein term in Eq. `eq:Mquation` and operator-Lipschitz proof step**:
   In the proof of Theorem 2 (`main.tex:773`), the linear Bernstein term in the concentration bound for $\|A A^* - H^2\|$ was written with an extra factor $\|H\|^2$ (making it dimensionally inhomogeneous in $\|H\|$), which caused the linear sample-complexity term to be absorbed into the variance term in Eq. `eq:Mquation`. In the small-$t\|H\|$, high-rank regime (where $t^2 \|H\|^2 \ll \varepsilon$ while $\|H\|_F^2$ is moderate), literal Eq. `eq:Mquation` allows $M = 1$, causing $A^*A = \|H\|_F^2 \gg 1$ and large polynomial overshoot in $\widehat{Z}_K$.
   - **Counterexample**: `Papers.arxiv_1804_02484.theorem2_literal_counterexample` constructs the nonsingular real-symmetric $n = 32$-qubit scaled Walsh–Hadamard Hamiltonian $H = 2^{-12} W_{32}$ ($\|H\| = 2^{-12}$, $\|H\|_F^2 = 256$, uniform sampling $p(q) = 2^{-32}$), $\psi = e_0$, $t = 1$, $\varepsilon = 1$, $\delta = 1/2$, $M = 1$, $K = 6$. Both literal Eqs. `eq:Mquation` and `eq:Kquation` hold, yet for every sample $s$, $\|\widehat{\psi}_{K,M}(t) - \psi(t)\| > 1 = \varepsilon$ (success probability $0 < 1 - \delta = 1/2$).
   - **Repairs**:
     - Repair A (`Papers.arxiv_1804_02484.theorem_main_hermitian_repaired`) restores the missing linear Bernstein term $4 t^2 (1 + t\|H\|) \|H\|_F^2 / \varepsilon \cdot \log(4\|H\|_F^2 / (\delta \|H\|^2))$ inside a `max` with Eq. `eq:Mquation`, leaving Eq. `eq:Kquation` completely unchanged.
     - Repair B (`Papers.arxiv_1804_02484.theorem_main_hermitian_of_scale`) proves the exact unmodified Eqs. `eq:Mquation` and `eq:Kquation` under the scale condition $\varepsilon / 32 \le t^2 \|H\|^2 (1 + t \|H\|)$ (which holds automatically whenever $t \|H\| \ge 1$).
   - **Operator-Lipschitz proof note**: In `main.tex:754–765`, the proof invokes Theorem 1.4.1 of Aleksandrov–Peller claiming $l, m \in L^\infty(\mathbb{R})$, whereas $l(x) = \cos(\sqrt{x}) - 1$ and $m(x) = \mathrm{sinc}(\sqrt{x}) - 1$ equal $\cosh(\sqrt{|x|}) - 1$ and $\sinh(\sqrt{|x|})/\sqrt{|x|} - 1$ on $x < 0$ and are unbounded on $(-\infty, 0)$. Because the arguments $t^2 A A^*$ and $t^2 H^2$ are positive semidefinite, we bypass Aleksandrov–Peller entirely via a second-order ODE variation-of-constants identity on PSD matrices, proving sharper operator-Lipschitz constants $1/2$ and $1/6$ (`Papers.arxiv_1804_02484.norm_cfc_hermitianAuxL_sub_le`, `Papers.arxiv_1804_02484.norm_cfc_hermitianAuxM_sub_le`, improving the factor $2$ on `main.tex:765` to $1/2$).

3. **Algorithm 1 (`alg:sampling`, `main.tex:378–383`, `arXiv:1804.02484`) — MATLAB listing vs. prose specification**:
   In the MATLAB listing on `main.tex:378–383`, the branch test is written `q >= wS([L 0])` (inverting the left/right subintervals) and the `else` branch mutates `L = [L 1]` before evaluating `q = q - wS([L 0])`. The accompanying prose on `main.tex:390–394` specifies the intended inverse-CDF binary-tree descent finding $L$ with $w(\{0,\dots,L-1\}) \le q \le w(\{0,\dots,L\})$, which is formalized in `Papers.arxiv_1804_02484.binaryTreeSample` and verified in `Papers.arxiv_1804_02484.volume_binaryTreeSample_eq`.
