# Information Bottleneck Methods for Distributed Learning (`arXiv:1810.11499v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Information Bottleneck Methods for Distributed Learning* (`arXiv:1810.11499v1`) by Parinaz Farajiparvar, Ahmad Beirami, and Matthew Nokleby.

## Source & Attribution

- **Title**: *Information Bottleneck Methods for Distributed Learning*
- **Author(s)**: Parinaz Farajiparvar, Ahmad Beirami, Matthew Nokleby
- **Copyright**: Copyright © 2018 Parinaz Farajiparvar, Ahmad Beirami, Matthew Nokleby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.11499 (`arXiv:1810.11499v1`); arXiv cs.IT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization covers all compiled sections of `Main.tex` (`introduction.tex`, `problem_setting.tex`, `results_batch.tex`, `results_sequantioal.tex`, and `conclusion.tex`), along with the mathematical diagrams `BatchModelAliceBob.pdf` (Figure 1), `R_Dcurve.pdf` (Figure 2), `StreamAliceBob.pdf` (Figure 3), and `CompareStream.pdf` (Figure 4). Uncompiled orphan `.tex` files in the source archive (`batch_data.tex`, `results.tex`, `scaling.tex`, `stream.tex`) are excluded.

Reusable matrix-analytic and Gaussian information bottleneck foundations are placed in `PaperLib/`:

- `PaperLib/Analysis/Matrix/OstrowskiCongruence.lean`: Ostrowski congruence eigenvalue bounds and simultaneous diagonalization of generalized symmetric pencils $(P, Q)$.
- `PaperLib/InformationTheory/Entropy/GaussianBottleneck.lean`: Multivariate Gaussian linear channel rates, relevant information, Frechet derivatives, and IB stationarity equations.
- `PaperLib/InformationTheory/Entropy/GaussianBottleneckOptimality.lean`: Spectral construction `gaussianIBOptProj`, global optimality `gaussianIBObjective_optProj_le`, rank counts, and parametric `(R(\beta), D(\beta))` formulas.

The paper-specific formalization comprises 12 modules under `Papers/arxiv_1810_11499/` (in `namespace Papers.arxiv_1810_11499`):

- `Defs.lean`: Batch Markov chain `X - \Theta - X^k - T`, cross-entropy bridge (`expectedCrossEntropyLoss_eq_featureCondEntropy`), rate-distortion / distortion-rate / IB Lagrangian formulations, distortion range chain, outer bounds, and counterexample to the indirect `H(\Theta) + \log |\mathcal{X}| - D` upper bound.
- `BatchHistogram.lean`: Discrete histogram sufficient statistic `sampleHistogram : (Fin k → X) → Sym X k` and lossless reduction of `batchDistortionRate`, `batchRateDistortion`, and `batchIBLagrangian` to histogram encoders.
- `BatchDiscreteIB.lean`: Discrete histogram iterative IB algorithm (`histogramIBStep`, `histogramIBIter`), Lagrangian monotonicity, Gibbs fixed-point necessity, and counterexample to the unnormalized update equations.
- `BatchDiscreteCard.lean`: Exact and polynomial histogram cardinality bounds, Carathéodory alphabet sufficiency (`|Sym X k|` and `|Sym X k| + 1`), sample-size monotonicity (`batchDistortionRate_succ_le`), and counterexamples to `k^{|\mathcal{X}| - 1}` and `\min\{|\Theta|, k^{|\mathcal{X}| - 1}\}`.
- `BatchGaussian.lean`: Multivariate Gaussian batch model, sample-mean sufficiency (`map_gaussianBatchMeanMap_multivariateGaussian`), conditional entropy chain rule, and reduction of linear Gaussian IB over `X^k` to `\overline{X}_k`.
- `BatchGaussianTradeoff.lean`: Closed-form parametric `(R(\beta), D(\beta))` tradeoff, sample-size `\Omega(\log k)` vs `O(1/k)` scaling (both achievability and converse), corrected iterative Gaussian IB updates, and counterexamples to the literal displays at `results_batch.tex:21, 55-56`.
- `SequentialModel.lean`: Sequential Gaussian model, causal linear encoders `IsCausalLinearMap`, and sample-mean sufficiency along `X - \Theta - \overline{X}_k - T^K`.
- `SequentialConditioning.lean`: Unified conditional Gaussian IB covariances, rates, relevant information, and positive-definite spectral separation.
- `Sequential.lean`: Online sequential Gaussian IB (**Theorem 1**), repaired two-pass **Theorem 2**, and counterexample to literal Theorem 2.
- `SequentialPrefix.lean`: Prefix causal conditional entropies, rates, relevant information, and monotonicity across streaming rounds.
- `SequentialComprehensive.lean`: Comprehensive sequential distortion-rate, total regret Lagrangian, and concrete witness that greedy online optimization is strictly suboptimal.
- `SequentialAlgorithms.lean`: Iterative Online (**Algorithm 1**) and repaired Two-Pass (**Algorithm 2**), two-pass improvement vs strict suboptimality witnesses, and counterexamples to the literal `\Sigma_C` cross-covariance formula and Algorithm 2 forward sweep.

## Paper-to-Lean Mapping

| Source Reference | Mathematical Content | Lean Declaration(s) in `Papers.arxiv_1810_11499` |
|---|---|---|
| `problem_setting.tex:6-13`, Figure 1 | Batch Markov chain `X - \Theta - X^k - T` and direct `X - \Theta - T` | `sampleTestJointPMF`, `testFeatureJointPMF`, `directTestFeatureJointPMF` |
| `problem_setting.tex:15-26` | Expected cross-entropy loss `= H(X \mid T)` and distortion chain | `expectedCrossEntropyLoss_eq_featureCondEntropy`, `batch_distortion_range_chain` |
| `problem_setting.tex:24-30`, `results_batch.tex:6-8` | Batch distortion-rate `D^k_B(R)`, rate-distortion `R^k_B(D)`, IB Lagrangian | `batchDistortionRate`, `batchRateDistortion`, `batchIBLagrangian_eq_rate_add_condEntropy_sub` |
| `problem_setting.tex:37-40`, Figure 2 | Outer bounds `H(X) - D \le R^k_B(D)` and repaired upper bounds | `sub_le_batchRateDistortion`, `directParamRateDistortion_le_paramEntropy_add_log_sub`, `batchRateDistortion_le_sampleEntropy_add_log_sub`, `exists_counterexample_batchRateDistortion_gt_paramEntropy_bound` |
| `results_batch.tex:10-16, 32-39` | Discrete histogram sufficiency and Gibbs iterative IB algorithm | `batchDistortionRate_eq_histogram`, `batchRateDistortion_eq_histogram`, `antitone_histogramIBLagrangian_histogramIBIter`, `histogramIBLagrangian_minimizer_eq_gibbs`, `exists_counterexample_unnormalized_histogramIB_update` |
| `results_batch.tex:41, 51` | Histogram cardinality and Carathéodory alphabet sufficiency | `card_sym_bool`, `card_sym_le_pow_succ`, `exists_histogram_encoder_card_sym_ibLagrangian_le`, `exists_histogram_encoder_card_sym_succ_rate_distortion`, `exists_counterexample_card_sym_gt_pow`, `exists_counterexample_card_two_insufficient_for_min_distortion` |
| `results_batch.tex:17-30` | Batch Gaussian sample-mean sufficiency and closed-form `(R(\beta), D(\beta))` | `gaussianIBObjective_optProj_le_batch`, `gaussianBatchRate_eq_sum`, `gaussianBatchDistortion_eq_sum`, `tendsto_gaussianBatchDistortion_atTop`, `exists_counterexample_batch_eq21_missing_inv` |
| `results_batch.tex:52-58` | Iterative Gaussian IB updates and fixed-point characterization | `gaussianIBNoiseUpdate`, `gaussianIBProjUpdate`, `gaussianBatchIter_fixedPoint_iff`, `exists_counterexample_batch_eq55_eq56_iterative_updates` |
| `results_batch.tex:68-74` | Sample-size `\Omega(\log k)` vs `O(1/k)` rate-distortion scaling | `gaussianBatchSampleGap_le`, `gaussianBatchSampleGap_lower_bound`, `gaussianBatchRate_log_scaling`, `gaussianBatchDistortion_sub_condParamEntropy_le`, `gaussianLinearEncoder_rate_ge_log_of_dist_gap_le_inv` |
| `problem_setting.tex:48-99`, Figure 3, `results_sequantioal.tex:6-18` | Sequential causal model, online/comprehensive distortion-rate, greedy suboptimality | `IsCausalLinearMap`, `seq_gaussian_markov_sufficiency`, `seq_gaussian_data_processing_entropy`, `seqOnlineDistortionRate`, `seqComprehensiveDistortionRate`, `exists_counterexample_greedy_online_strictly_suboptimal` |
| `results_sequantioal.tex:26-69`, Theorem 1 | Optimal online projection `A_k` and critical `\beta_c` characterization | `seqOnlineOptProj`, `seqOnlineObjective_optProj_le`, `seqOnlineOptProj_eigenEquation`, `seqOnlineOptProj_row_eq_zero_iff`, `rank_seqOnlineOptProj`, `seqOnlineRate_optProj`, `seqOnlineRelInfo_optProj` |
| `results_sequantioal.tex:76-94`, Theorem 2 | Repaired two-pass projection `A_{k-1}` and counterexample to literal Theorem 2 | `seqTwoPassOptProj`, `seqTwoPassObjective_optProj_le`, `seqTwoPassOptProj_eigenEquation`, `rank_seqTwoPassOptProj`, `exists_counterexample_seq_theorem2_literal` |
| `results_sequantioal.tex:131-159`, Algorithm 1 | Online sequential Gaussian IB algorithm and sample monotonicity | `seqOnlineAlgo`, `seqOnlineAlgo_objective_le`, `seqOnlineAlgo_eigenEquation`, `seqOnlineAlgo_distortion_antitone`, `exists_counterexample_seq_algo_literal_crossCov` |
| `results_sequantioal.tex:162-208`, Algorithm 2 | Repaired two-pass algorithm, strict improvement vs suboptimality, forward-sweep counterexample | `seqTwoPassBackwardSweep`, `seqTwoPassForwardSweep`, `seqTwoPassIter`, `IsSeqTwoPassFixedPoint`, `exists_twoPass_strictly_improves_finalDistortion_rate`, `exists_counterexample_twoPass_strictly_suboptimal`, `exists_counterexample_seq_algo2_literal_forwardSweep` |

## Formalization Notes

Several printed expressions in `arXiv:1810.11499v1` contain minor omissions or index/normalization slips that have concrete counterexamples alongside sharp repairs proved in Lean:

1. **Indirect outer upper bound (`problem_setting.tex:39`)**: The bound `R^k_B(D) \le H(\Theta) + \log|\mathcal{X}| - D` holds for direct observation of `\Theta` (`directParamRateDistortion_le_paramEntropy_add_log_sub`), whereas for indirect `k`-sample observations `X^k` we prove the counterexample `exists_counterexample_batchRateDistortion_gt_paramEntropy_bound` (`\Theta = \mathcal{X} = \mathrm{Bool}`, `k = 2`) and the sharp bound `R^k_B(D) \le H(X^k) + \log|\mathcal{X}| - D` (`batchRateDistortion_le_sampleEntropy_add_log_sub`).
2. **Discrete histogram IB update (`results_batch.tex:37-38`)**: The printed marginal sum over `\theta` and division by `q^{(n)}(t)` are unnormalized in general (`exists_counterexample_unnormalized_histogramIB_update`). Summing over histograms `H_k` and normalizing by `q^{(n+1)}(t)` yields the monotone Gibbs iteration `histogramIBStep` (`antitone_histogramIBLagrangian_histogramIBIter`, `histogramIBLagrangian_minimizer_eq_gibbs`).
3. **Discrete histogram cardinality (`results_batch.tex:41`)**: The unshifted bound `k^{|\mathcal{X}|-1}` is exceeded by `|\mathrm{Sym}^k(\mathrm{Bool})| = k + 1` (`exists_counterexample_card_sym_gt_pow`), and `\min\{|\Theta|, k^{|\mathcal{X}|-1}\} = 2` is insufficient for `\Theta = \mathcal{X} = \mathrm{Bool}`, `k = 2` (`exists_counterexample_card_two_insufficient_for_min_distortion`). We prove the sharp bound `|\mathrm{Sym}^k(\mathcal{X})| \le (k+1)^{|\mathcal{X}|-1}` (`card_sym_le_pow_succ`) and Carathéodory sufficiency of `|\mathrm{Sym}^k(\mathcal{X})|` for the Lagrangian (`exists_histogram_encoder_card_sym_ibLagrangian_le`) and `|\mathrm{Sym}^k(\mathcal{X})| + 1` for `(I(X^k;T), H(X|T))` (`exists_histogram_encoder_card_sym_succ_rate_distortion`).
4. **Batch Gaussian eigenvalue matrix (`results_batch.tex:21`)**: The displayed unnumbered matrix omits the right factor `\Sigma_{\overline{X}_k}^{-1}` (`exists_counterexample_batch_eq21_missing_inv`); multiplying by `\Sigma_{\overline{X}_k}^{-1}` (equivalently `gaussianIBSymMatrix`) yields eigenvalues in `(0, 1)` and the closed-form `(R(\beta), D(\beta))` curve in `BatchGaussianTradeoff.lean`.
5. **Iterative Gaussian IB updates (`results_batch.tex:55-56`)**: The first displayed update (`results_batch.tex:55`) omits inverses on `\Sigma_{t|x}` and `\Sigma_t`, and the second (`results_batch.tex:56`) substitutes `\Sigma_{x|\overline{X}_k}` for `\Sigma_{\overline{X}_k|x}` (`exists_counterexample_batch_eq55_eq56_iterative_updates`). The corrected updates `gaussianIBNoiseUpdate` and `gaussianIBProjUpdate` satisfy the exact stationary fixed-point equivalence `gaussianBatchIter_fixedPoint_iff`.
6. **Theorems 1–2 piecewise threshold indices (Eqs. `(5)` and `(9)`, `results_sequantioal.tex:28-38, 78-88`)**: The printed piecewise expressions in Theorems 1 and 2 end with `[\alpha_1 v_1^T, \dots, \alpha_k v_k^T]` over `\beta_{c_{k-1}} < \beta < \beta_{c_k}`, conflating the sample/round count `k` with the ambient feature dimension `d = \dim(\mathcal{X})` (`Fintype.card ι`) and omitting the unbounded high-`\beta` regime `\beta_{c_d} < \beta` (alongside normalizing left eigenvectors so `v_i^T \Sigma v_i = 1`). In `seqOnlineOptProj` and `seqTwoPassOptProj`, each row `i : Fin (Fintype.card ι)` activates whenever `\beta_{c_i} < \beta` (including all `d` modes above `\beta_{c_d}`), matching `seqOnlineOptProj_row_eq_zero_iff`, `rank_seqOnlineOptProj`, `seqTwoPassOptProj_row_eq_zero_iff`, and `rank_seqTwoPassOptProj`.
7. **Two-pass Theorem 2 (`results_sequantioal.tex:76-90`)**: The stated matrix `K = \Sigma_{\overline{X}_k|T^{-k}, X} \Sigma_{\overline{X}_k|T^{-k}}^{-1}` repeats the round-`k` online matrices rather than round `k-1` conditioned on `(T^{-(k-1)}, T_k)` (`exists_counterexample_seq_theorem2_literal`). Conditioning on `T^{-l}` (`seqTwoPassOptProj`) yields the exact round-`l` optimality and eigen-equation results in `Sequential.lean`.
8. **Algorithms 1–2 cross-covariance and two-pass forward sweep (`results_sequantioal.tex:139, 168-176`)**: The printed `\Sigma_C` expression (`results_sequantioal.tex:139, 171`) mis-scales the cross-covariance (`exists_counterexample_seq_algo_literal_crossCov`), and the forward loop in Algorithm 2 (`results_sequantioal.tex:168-176`, specifically `:174`) must condition on all other rounds `T^{-l}` (`seqTwoPassForwardSweep`) rather than overwriting with online updates (`exists_counterexample_seq_algo2_literal_forwardSweep`).
