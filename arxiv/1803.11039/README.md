# Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory (`arXiv:1803.11039v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter
Estimation for fOU Processes via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`;
*Acta Mathematica Scientia* 44, 1609–1638 (2024), DOI `10.1007/s10473-024-0501-8`), matching the
staged manuscript source `fOU_ActaMS.tex`.

## Source & Attribution

- **Title**: *Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory*
- **Author(s)**: Zhongmin Qian, Xingcheng Xu
- **Copyright**: Copyright © 2018 Zhongmin Qian, Xingcheng Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.11039 (`arXiv:1803.11039v3`); DOI: https://doi.org/10.1007/s10473-024-0501-8; *Acta Mathematica Scientia* 44, 1609–1638 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During the formalization of `fOU_ActaMS.tex` (`arXiv:1803.11039v3`), the following source
discrepancies and standing hypotheses were identified and verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Missing scalar volatility factor $\sigma$ in Corollary 4.2 (Equation (4.21))**:
   - **Location**: Section 4.2.1, Corollary 4.2, Equation (4.21) (`fOU_ActaMS.tex:1368–1374`).
   - **Printed statement**:
     $$\widehat{\Gamma}_t^{\mathsf{T}} = \Gamma^{\mathsf{T}} - \left(\int_0^t X_s \otimes X_s\,\mathrm{d}s\right)^{-1} \left(\int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}\right).$$
   - **Discrepancy**: In the preceding chain rule, Lemma 4.1 (Equation (4.13),
     `fOU_ActaMS.tex:1300–1306`), the fOU process
     $X_t = \sigma \int_0^t e^{-\Gamma(t-s)}\,\mathrm{d}B_s^H$ carries the scalar diffusion
     coefficient $\sigma$:
     $$\int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{X} = -\left(\int_0^t X_s \otimes X_s\,\mathrm{d}s\right)\Gamma^{\mathsf{T}} + \sigma \int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}.$$
     When substituting Lemma 4.1 into the continuous rough path estimator definition
     $\widehat{\Gamma}_t^{\mathsf{T}} = -\left(\int_0^t X_s \otimes X_s\,\mathrm{d}s\right)^{-1}\left(\int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{X}\right)$
     (Equation (4.7), `fOU_ActaMS.tex:1255–1257`), the scalar factor $\sigma$ was omitted in
     Equation (4.21). For $\sigma \neq 1$, the printed right-hand side differs from
     $\widehat{\Gamma}_t^{\mathsf{T}}$ by
     $(1 - \sigma) \left(\int_0^t X_s \otimes X_s\,\mathrm{d}s\right)^{-1}\left(\int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}\right)$,
     which vanishes almost surely in the asymptotic limit $t \to \infty$ or when $\sigma = 1$.
   - **Formalized counterexample**: `Papers.arxiv_1803_11039.not_cor_4_2_unscaled` (in
     `Papers/arxiv_1803_11039/EstimatorStability.lean`), proved under standard Lean axioms, constructs
     an explicit probability space and multi-dimensional fractional Brownian motion rough path lift
     with $d = 1$, $H = 1/2$, $\Gamma = 1$, $\sigma = 2$, $x_0 = 0$, and $t = 1$, proving that the
     unscaled Equation (4.21) identity fails to hold almost surely (`¬ ∀ᵐ ω ∂P, ...`).
   - **Repaired formalization**: `Papers.arxiv_1803_11039.roughPathEstimator_transpose_eq_sub_ito`
     and `Papers.arxiv_1803_11039.IsMultiDimTwoSidedFBM.ae_roughPathEstimator_transpose_eq_sub_ito`
     prove the sharp identity
     $$\widehat{\Gamma}_t^{\mathsf{T}} = \Gamma^{\mathsf{T}} - \sigma \left(\int_0^t X_s \otimes X_s\,\mathrm{d}s\right)^{-1} \left(\int_0^t X_s \otimes \mathrm{d}_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}\right)$$
     for all $t > 0$ (and `Papers.arxiv_1803_11039.roughPathEstimator_transpose_eq_sub_ito_unit`
     recovers the exact printed formula when $\sigma = 1$), and all downstream results (Proposition
     4.4, Corollary 4.5, Theorem 4.6, Theorem 4.9, and Theorem 5.1) are proved in full.

2. **Canceling factor-of-2 omissions in the proof of Proposition 4.3**:
   - **Location**: Section 4.2.2, proof of Proposition 4.3 (`fOU_ActaMS.tex:1429–1436`, lines 1430
     and 1435).
   - **Discrepancy**: Line 1430 omits a factor of $1/2$ when writing
     $\mathbb{E}(\overline{X}_0 \otimes \overline{X}_0) = \sigma^2 \Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x$
     (the double integral on line 1429 equals
     $\tfrac{1}{2}\sigma^2 \Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x$), and line 1435
     omits the compensating factor of $2$ in integration by parts, writing
     $\Gamma \int_0^\infty x^{2H} e^{-\Gamma x}\,\mathrm{d}x = H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$
     instead of $2H \int_0^\infty x^{2H-1} e^{-\Gamma x}\,\mathrm{d}x$. Because the two omissions
     cancel, Proposition 4.3 itself ($C_1(H) = \mathbb{E}(\overline{X}_0 \otimes \overline{X}_0)$)
     is sound.
   - **Formalized counterexample & sharp identities**:
     `Papers.arxiv_1803_11039.not_fouLimitingGram_eq_unscaled_integral_rpow` witnesses that the
     unscaled line-1430 identity fails at $d = 1$, $H = 1/2$, $\sigma = 1$, $\Gamma = 1$, while
     `Papers.arxiv_1803_11039.fouLimitingGram_eq_integral_rpow`,
     `Papers.arxiv_1803_11039.mul_integral_rpow_exp_eq`, and
     `Papers.arxiv_1803_11039.fouLimitingGram_eq_expectation_stationary_zero` establish the sharp
     identities.

3. **Standing non-degeneracy hypothesis $\sigma \neq 0$ in Theorem 4.6 and Theorem 5.1**:
   - **Location**: Section 1 (`fOU_ActaMS.tex:149`), Section 4.2.2 Theorem 4.6
     (`fOU_ActaMS.tex:1531–1538`), and Section 5 Theorem 5.1 (`fOU_ActaMS.tex:1627–1644`).
   - **Note**: Section 1 specifies as a standing hypothesis that the volatility matrix $\Sigma$ is
     non-degenerate ($\Sigma = \sigma I$ with $\sigma \neq 0$). When $X_0 = 0$ and $\sigma = 0$, the
     solution path $X_t \equiv 0$ vanishes identically, so $C_1(H) = 0$ and $\mathcal{L}_t(X) = 0$
     is singular. Our formalizations of Theorem 4.6
     (`Papers.arxiv_1803_11039.ae_tendsto_roughPathEstimator_atTop`) and Theorem 5.1
     (`Papers.arxiv_1803_11039.ae_tendsto_discreteRoughPathEstimator_atTop`) explicitly carry the
     standing non-degeneracy hypothesis `hσ : σ ≠ 0`.

## Module Architecture & Section Correspondence

| Paper Section / Result | Source Location (`fOU_ActaMS.tex`) | Lean Module | Key Declarations (`Papers.arxiv_1803_11039.*`) |
| --- | --- | --- | --- |
| Sec. 1: Two-sided fBM & existence | Sec. 1 (L139–179) | `TwoSidedFBM.lean` | `twoSidedFBMCov`, `IsTwoSidedFBM`, `IsMultiDimTwoSidedFBM`, `exists_isMultiDimTwoSidedFBM` |
| Sec. 1: fOU SDE & stationary process | Eqs. (1.1)–(1.2) (L146–179) | `FOUProcess.lean` | `fouProcess`, `fouStationary`, `fouProcess_integral_sde`, `eq_fouProcess_of_integral_sde` |
| Sec. 2.2: Itô area correction & Remark 2.1 | Eqs. (2.5)–(2.6), Remark 2.1 (L268–279) | `ItoCorrection.lean`, `Consistency.lean` | `fouDriftU`, `fouItoCorrection`, `fbmItoStepTwo`, `isPRoughPathOn_fbmItoStepTwo`, `fbmItoStepTwo_half` |
| Sec. 2.3: Joint RDE lift & rough integrals | Eq. (2.7) (L301–331) | `ItoRoughPath.lean` | `fouJointStepTwo`, `fouStepTwo`, `fouRoughIntegralX`, `fouRoughIntegralXDB`, `fouRoughIntegralX_eq_roughIntegral` |
| Sec. 2.4: Zero expectation property | Sec. 2.4 (L349–397) | `Regularity.lean` | `isGaussianRoughProcess_of_isMultiDimTwoSidedFBM`, `integral_fouRoughIntegralXDB_fbmItoStepTwo_eq` |
| Sec. 3.1.1: Stationary fOU covariance | Sec. 3.1.1 (L419–436) | `StationaryKernel.lean` | `fouStationaryCov`, `fouStationaryCov_eq_spectral_integral`, `fouStationaryCov_eq_cosh_integral`, `fouStationaryCov_one_half` |
| Sec. 3.1.1: Lemma 3.1 ($r$ regularity) | Lemma 3.1 (L447–497) | `StationaryKernelAsymptotics.lean` | `holder_fouStationaryCov`, `exists_convex_concave_fouStationaryCov` |
| Sec. 3.1.1: Theorem 3.2, Eq. (3.3), Prop. 3.3, Cor. 3.4 | Theorem 3.2, Eq. (3.3), Prop. 3.3, Cor. 3.4 (L514–644) | `CovarianceVariation.lean` | `integral_fouStationary1D_sub_mul_sub_nonpos`, `integral_fouStationary1D_sub_mul_sub_nonneg`, `integral_sub_sq_fouStationary1D_le`, `twoDimPVar_fouStationary1D_local_le`, `twoDimPVar_fouStationary1D_rpow_le` |
| Sec. 3.1.2: Lemma 3.5 (GRR), Prop. 3.6, Rem. 3.7, Prop. 3.8, Eq. (3.16) | Lemma 3.5, Prop. 3.6, Rem. 3.7, Prop. 3.8, Eq. (3.16) (L652–788) | `SamplePathRegularity.lean`, `LevyAreaOnDiagonal.lean` | `garsia_rodemich_rumsey`, `tendsto_rpow_neg_mul_sup_fouStationary1DCont`, `exists_holder_fouStationary1DCont`, `exists_holder_fouOneSided1D`, `exists_holder_outerProd_fouOneSided1D` |
| Sec. 3.1.3: Lemma 3.9 & canonical lift | Lemma 3.9 (L820–826) | `LevyAreaFourthMoment.lean`, `StationaryLevyArea.lean` | `hypercontractivity_wienerChaos`, `isGaussianRoughProcess_fouStationaryCont_diagonal`, `ae_fouRoughIntegralX_fouStepTwo_eq` |
| Sec. 3.1.3 & 3.2: Prop. 3.10, Eq. (3.23) & second-moment tail | Prop. 3.10, Eq. (3.23) (L830–967, L1079–1085) | `LevyAreaHolder.lean` | `integral_sq_fouRoughIntegralX_stationary_le`, `integral_sq_fouRoughIntegralX_stationary_ge_one_le`, `exists_holder_fouRoughIntegralX_stationary_offDiag` |
| Sec. 3.2: Lemma 3.11, Prop. 3.12, Theorem 3.13 | Lemma 3.11, Prop. 3.12, Theorem 3.13 (L1033–1207) | `LevyAreaOnDiagonal.lean`, `LevyAreaAsymptotics.lean` | `ae_tendsto_inv_smul_fouRoughIntegralX_diag`, `ae_tendsto_inv_nat_mul_fouRoughIntegralX_stationary_offDiag`, `ae_tendsto_inv_smul_fouRoughIntegralX_strat` |
| Sec. 4.1, 4.2.1 & 4.3: Estimator, Lemma 4.1, Cor. 4.2, Theorem 4.9 | Eqs. (4.4)–(4.11), Lemma 4.1, Cor. 4.2, Theorem 4.9 (L1239–1374, L1587–1602) | `ItoRoughPath.lean`, `EstimatorStability.lean` | `roughPathEstimator`, `fou_rough_chain_rule`, `roughPathEstimator_transpose_eq_sub_ito`, `not_cor_4_2_unscaled`, `IsMultiDimTwoSidedFBM.ae_pRoughDist_continuous_roughPathEstimator` |
| Sec. 4.2.2: Proposition 4.3 (Gram ergodic limit) | Prop. 4.3 (L1399–1437) | `StationaryErgodicLimits.lean`, `ErgodicLimits.lean` | `tendsto_inv_smul_fouGramMatrix_fouProcess`, `fouLimitingGram_eq_integral_rpow`, `not_fouLimitingGram_eq_unscaled_integral_rpow` |
| Sec. 4.2.2: Prop. 4.4, Cor. 4.5, Theorem 4.6, Remark 4.7 | Prop. 4.4, Cor. 4.5, Theorem 4.6, Remark 4.7 (L1439–1556) | `Consistency.lean` | `ae_tendsto_inv_smul_fouRoughIntegralXDB_ito`, `ae_tendsto_inv_smul_fouRoughIntegralX_ito`, `ae_tendsto_roughPathEstimator_atTop`, `ae_tendsto_roughPathEstimator_strat_atTop` |
| Sec. 5 & 1D/2D witnesses: Theorem 5.1 & concrete drift models | Theorem 5.1, Eqs. (5.1)–(5.6) (L1627–1715); commented-out numerical study (L1721–2150) | `DiscreteGramApprox.lean`, `DiscreteEstimatorReduction.lean`, `Consistency.lean` | `discreteRoughPathEstimator`, `tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram`, `ae_tendsto_discreteRoughPathEstimator_atTop`, `example2DDrift`, `posDef_example2DDrift`, `nonvacuity_arxiv_1803_11039` |
