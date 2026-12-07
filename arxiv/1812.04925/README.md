# On Bohr's Theorem for General Dirichlet Series (`arXiv:1812.04925v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v2`), building on canonical carriers from `Mathlib` and `TauCeti`.

## Source & Attribution

- **Title**: *On Bohr's theorem for general Dirichlet series*
- **Author(s)**: Ingo Schoolmann
- **Copyright**: Copyright © 2018 Ingo Schoolmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.04925 (`arXiv:1812.04925v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Missing factor $(k + 1)$ in Proposition 3.4 / Eq. (10) and proof of Theorem 3.2 (`main.tex:346, 366` in `arXiv:1812.04925v2`)**: Proposition 3.4, Eq. (10) (`main.tex:346`) states
  $$\sup_{x \ge 0} \|R_x^k(D)\|_\infty \le \frac{e}{\pi} \frac{\Gamma(k+1)}{k} \|D\|_\infty,$$
  and the proof of Theorem 3.2 (`main.tex:366`) states the corresponding bound with $3 \frac{e}{\pi}$. When estimating the vertical-line Perron integral, $\int_{-\infty}^\infty (\max(x^{-1}, |y|))^{-(1+k)}\,dy = 2 \frac{k+1}{k} x^k$ rather than $\frac{2}{k} x^k$ because the central interval $[-x^{-1}, x^{-1}]$ contributes $2 x^k$. At $k = 1$, $x = 1$, $\lambda_n = n$, and $D(s) = 1$, the left-hand side is $1$ while $\frac{e}{\pi} \frac{\Gamma(2)}{1} \|D\|_\infty = \frac{e}{\pi} < 1$.
  - `Papers.arxiv_1812_04925.counterexample_stau_constant` and `Papers.arxiv_1812_04925.not_forall_rieszMeanSupNorm_le_unrepaired` verify under standard Lean axioms alone that the unrepaired inequality does not hold in general.
  - `Papers.arxiv_1812_04925.rieszMeanSupNorm_le` proves the sharp bound with factor $\frac{e(k+1)}{\pi}$, `Papers.arxiv_1812_04925.norm_partialSumOp_le` propagates the factor $(k + 1)$ to Theorem 3.2, and `Papers.arxiv_1812_04925.norm_partialSumOp_le_universal` establishes the existential universal-constant form of the Main result / Eq. (5) (`main.tex:160–165`) and Theorem 3.2 (`main.tex:324–329`) verbatim with $C = 6e/\pi$.
- **Index convention**: The formalization indexes sequences from `n = 0` (`ℕ`), whereas `main.tex` uses 1-based indexing `n = 1, 2, ...` (except $\lambda = (0, 1, 2, \dots)$). Accordingly, the ordinary Dirichlet frequency $\lambda_n = \log n$ ($n \ge 1$) is represented as `lamLog n = Real.log ((n : ℝ) + 1)`, and `partialSumOp` up to `N ≥ 1` corresponds to $N + 1 \ge 2$ terms in 1-based indexing.

## Modules

Module root: `Papers.arxiv_1812_04925`.

| Module | Contents |
| --- | --- |
| `Defs.lean` | Frequencies `IsFrequency`, Dirichlet series, abscissas ($\sigma_c, \sigma_a, \sigma_u, \sigma_b, \sigma_b^{ext}, \sigma_u^k$), Bohr exponent $L(\lambda)$, $\mathcal{D}_\infty(\lambda)$, $\mathcal{D}_\infty^{ext}(\lambda)$, gap conditions $(BC)$, $(LC)$, polynomial gap condition, `IsUniformlyAlmostPeriodic` |
| `BohrCahen.lean` | Uniform convergence Bohr–Cahen formula (Proposition 2.4, Corollary 2.5, Eq. (7)) and Remark 3.1 ($L(\lambda) = 0 \implies$ Bohr's theorem) |
| `RieszSummation.lean` | Typical Riesz means $R_x^k(D)$, Abel integral identities (Eqs. (12)–(14)), measurability, and Laplace integrability (Lemma 3.7) |
| `PerronFormula.lean` | Perron–Riesz integral representation (Lemma 3.6, Eq. (11)) for $k > 0$ and $\mathrm{Re}(s) > 0$ |
| `RieszShiftKernel.lean` | Vertical-line Phragmén–Lindelöf estimates, integration-by-parts shift kernels (Eqs. (17)–(18)), and Beta-integral identities (Eqs. (19), (21)–(22)) |
| `RieszBohrCahen.lean` | Bohr–Cahen formula for uniform Riesz summability of order $0 < k \le 1$ (Lemma 3.8, Eq. (15)) |
| `RieszApprox.lean` | Repaired norm bound (Eq. (10)) and uniform Riesz approximation on half-planes (Proposition 3.4) |
| `PerronConvergence.lean` | Convergence of Perron's formula for all $k \ge 0$, including $k = 0$ (Lemma 3.6, Eq. (11)) |
| `DInftySpace.lean` | Almost periodicity on vertical lines, coefficient bounds $|a_n| \le \|D\|_\infty$ (Corollary 3.9), and normed spaces $\mathcal{D}_\infty^{ext}(\lambda)$, $\mathcal{D}_\infty(\lambda)$ |
| `HardyMainTheorem.lean` | Hardy's Riesz-sum inequality (Lemma 3.5), quantitative operator-norm bound (Main result / Eq. (5) and Theorem 3.2), and Remark 3.3 |
| `BohrConditions.lean` | Quantitative and qualitative Bohr theorems under $(LC)$, $(BC)$, polynomial gaps (Theorems 4.2, 4.4, 4.6; Corollary 4.3), and Maestre's equivalence (Eq. (28)) |
| `LinearIndependentFreq.lean` | Kronecker's theorem (Eq. (27)), Theorem 4.7, isometric identifications $\mathcal{D}_\infty(\lambda) \simeq \mathcal{D}_\infty^{ext}(\lambda) \simeq \ell_1$, and Corollary 4.9 for $(\log p_n)$ |
| `FrequencyExamples.lean` | Geometric formula for $L(\lambda)$ (Eq. (25)), ordinary Bohr theorems (Eq. (1)), separating frequencies (Remark 4.1), and $\mathbb{Q}$-linearly independent $\lambda$ with $L(\lambda) = \infty$ |
| `MontelCompleteness.lean` | Montel's theorem (Theorem 4.10), completeness criteria for $\mathcal{D}_\infty(\lambda)$ and $\mathcal{D}_\infty^{ext}(\lambda)$ (Theorem 5.1), and non-necessity witnesses |
| `FejerPolynomial.lean` | Uniform boundedness of Fejér polynomials $F_m(z) = \sum_{j=1}^{2m-1} \frac{1}{m-j} z^j$ on $|z| < 1$ |
| `NederIncompleteness.lean` | Neder's incompleteness theorem for general frequencies (Theorem 5.2, Eq. (29)) |
| `ExamplesAndWitnesses.lean` | Counterexample to unrepaired Proposition 3.4 / Eq. (10) (`main.tex:346`) and unconditional non-degenerate witnesses |

## Claim Correspondence

| Source Claim (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Bohr's theorem, qualitative version (lines 119–120) | `hasBohrProperty_lamLog` |
| Bohr's theorem, quantitative version / Eq. (1) (lines 122–126) | `norm_partialSumOp_lamLog_le` |
| Main result / Eq. (5) (lines 160–165) | `norm_partialSumOp_le_universal` |
| Definitions 2.1–2.3 ($\mathcal{D}_\infty$, $\mathcal{D}_\infty^{ext}$, Bohr's theorem; lines 209–219) | `DInfty`, `DInftyExt`, `HasBohrProperty`, `hasBohrProperty_iff_abscissaBoundedExt_eq_abscissaUnifConv` |
| Eq. (7) (Bohr–Cahen $\sigma_u$ formula; lines 229–232) | `abscissaUnifConv_le_bohrCahenUnifExponent`, `abscissaUnifConv_eq_bohrCahenUnifExponent_of_nonneg` |
| Proposition 2.4 (lines 239–242) | `bohrCahen_uniform_conv` |
| Corollary 2.5 (lines 289–294) | `abscissaUnifConv_le_bohrCahenUnifExponent` |
| Remark 3.1 (lines 317–321) | `hasBohrProperty_of_limsup_partialSumOp_le_zero`, `hasBohrProperty_of_limsup_opNorm_le_zero` |
| Theorem 3.2 (lines 324–329) | `norm_partialSumOp_le`, `norm_partialSumOp_le_universal` |
| Remark 3.3 (lines 330–335) | `hasBohrProperty_of_exists_exponent_seq` |
| Proposition 3.4 & Eq. (10) (lines 339–348) | `rieszMeanSupNorm_le`, `rieszMean_tendstoUniformlyOn`, `counterexample_stau_constant` |
| Lemma 3.5 (lines 352–356) | `norm_partialSum_zero_le_rieszSum_sup` |
| Lemma 3.6 & Eq. (11) (lines 370–375) | `perron_riesz_sum_formula`, `perron_riesz_formula`, `perron_riesz_tendsto` |
| Lemma 3.7 (lines 378–383) | `integrable_exp_neg_mul_rieszSum` |
| Lemma 3.8 & Eq. (15) (lines 425–431) | `abscissaRieszUnif_le_limsup`, `abscissaRieszUnif_eq_limsup_of_nonneg` |
| Corollary 3.9 (lines 532–537) | `isUniformlyAlmostPeriodic_extFun_verticalLine`, `tendsto_mean_extFun_mul_exp`, `norm_coeff_le_norm`, `normedAddCommGroupDInftyExt`, `normedSpaceDInftyExt` |
| Properties of $L(\lambda)$ / Eq. (25) (lines 569–580) | `bohrExponent_nonneg`, `summable_exp_neg_mul_of_bohrExponent_lt`, `abscissaAbsConv_le_bohrExponent_of_bdd_coeff`, `abscissaConv_one_eq_bohrExponent`, `abscissaAbsConv_one_eq_bohrExponent`, `hasBohrProperty_of_bohrExponent_zero` |
| Remark 4.1 (lines 581–597) | `satisfiesLandauCondition_of_satisfiesBohrCondition`, `bohrExponent_lt_top_of_satisfiesBohrCondition`, `lamLCNotBC`, `lamFinNotLC`, `lamSqrtLog` separation lemmas |
| Theorem 4.2 (lines 599–605) & Corollary 4.3 (lines 613–617) | `norm_partialSumOp_le_exp_of_landau`, `hasBohrProperty_of_satisfiesLandauCondition`, `norm_partialSum_le_on_shiftedRightHalfPlane_of_landau` |
| Theorem 4.4 (lines 626–630) | `norm_partialSumOp_le_mul_of_bohr` |
| Theorem 4.6 & Eq. (26) (lines 640–648) | `satisfiesLandauCondition_of_satisfiesPolyGapCondition`, `norm_partialSumOp_le_rpow_of_polyGap` |
| Theorem 4.7 & Eq. (27) (lines 660–687) | `verticalLineSupNorm_eq_sum_abs_of_linearIndependent`, `summable_norm_of_linearIndependent`, `tsum_norm_eq_norm_of_linearIndependent`, `hasBohrProperty_of_linearIndependent`, `iSup_partialSumOp_norm_eq_norm_of_linearIndependent`, `dInftyExtLinearIsometryEquivLpOne`, `dInftyLinearIsometryEquivLpOne` |
| Corollary 4.9 (lines 696–705) | `linearIndependent_log_nthPrime`, `DInftyOneHomog`, `dInftyOneHomogLinearIsometryEquivDInftyLogPrime`, `dInftyOneHomogLinearIsometryEquivLpOne` |
| Theorem 4.10 (lines 708–719) | `montel_theorem` |
| Maestre's condition / Eq. (28) (lines 724–727) | `satisfiesBohrCondition_iff_maestre` |
| Theorem 5.1 (lines 731–753) | `completeSpace_dInftyExt_of_bohrExponent_lt_top`, `completeSpace_dInfty_of_*`, `completeSpace_dInfty_lamLog_and_bohrExponent_ne_zero`, `completeSpace_dInfty_lamLCNotBC_and_not_bohrCondition`, `completeSpace_dInfty_lamFinNotLC_and_not_landauCondition`, `not_linearIndependent_lamLog_and_completeSpace_dInfty`, `exists_completeSpace_dInfty_bohrExponent_eq_top` |
| Theorem 5.2 & Eq. (29) (lines 755–788) | `norm_fejerPoly_le_of_norm_lt_one`, `nederFreq`, `not_completeSpace_dInfty_of_subseq`, `exists_neder_incomplete_of_gap_le_one`, `exists_neder_incomplete` |

## Verification

Build and check under Lean `v4.36.0`:

```bash
lake build --no-ansi -q Papers_arxiv_1812_04925
```
