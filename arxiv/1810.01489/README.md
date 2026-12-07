# Submodular Optimization in the MapReduce Model (`arXiv:1810.01489`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Paul Liu** and **Jan Vondrak**, *Submodular Optimization in
the MapReduce Model* (`arXiv:1810.01489`, SOSA 2019).

## Source & Attribution

- **Title**: *Submodular Optimization in the MapReduce Model*
- **Author(s)**: Paul Liu, Jan Vondrak
- **Copyright**: \Copyright{Paul Liu and Jan Vondrak}
- **Source**: https://arxiv.org/abs/1810.01489 (`arXiv:1810.01489v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Complete Formalization Map

Every compiled algorithm, lemma, and theorem in `main.tex` is
formalized under `namespace Papers.arxiv_1810_01489`:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1810_01489.*`) | Module |
|---|---|---|
| Algorithm 1: `ThresholdGreedy` (`alg:threshold-greedy`, `main.tex:128-140`) | `thresholdGreedy` | `Algorithms.lean` |
| Algorithm 2: `ThresholdFilter` (`alg:threshold-filter`, `main.tex:142-150`) | `thresholdFilter` | `Algorithms.lean` |
| Algorithm 3: `PartitionAndSample` (`alg:partition-and-sample`, `main.tex:152-167`) | `sampleProb`, `samplePMF`, `partitionPMF`, `partitionAndSamplePMF` | `MemoryAnalysis.lean` |
| Algorithm 4: 2-round `1/2`-approximation (`main.tex:174-190`) | `twoRoundWithGuess`, `twoRoundHalfAlg` | `Algorithms.lean` |
| Lemma (`lem:half-apx`, `main.tex:192-211`): 2-round `1/2`-approximation | `twoRoundWithGuess_approx_general`, `twoRoundHalfAlg_approx` | `Approximation.lean` |
| Lemma (`lem:memory-use-2-round-with-guess`, `main.tex:213-223`): `2`-round central memory `≤ √(nk)` w.p. `≥ 1 - exp(-k)` | `memory_use_two_round_with_guess`, `one_sub_exp_neg_le_memory_prob`, `memory_use_two_round_total` | `MemoryAnalysis.lean` |
| Algorithm 5: `t`-round `(1 - (1 - 1/(t+1))^t)`-approximation (`alg:t-rounds`, `main.tex:241-246`) | `roundThreshold`, `multiRoundAlgLoop`, `multiRoundAlg` | `Algorithms.lean` |
| Lemma (`main.tex:247-264`): `t`-round approximation factor `1 - (1 - 1/(t+1))^t → 1 - 1/e` | `multiRoundAlg_approx`, `multiRoundFactor_tendsto` | `Approximation.lean` |
| Multi-round memory bound (`main.tex:266`): `≤ √(nk)` per stage w.p. `≥ 1 - t exp(-(2 - log 2)k)` | `memory_use_multi_round` | `MemoryAnalysis.lean` |
| Section 3 Adversarial Instance (`main.tex:322-324`) | `thresholdGreedyRounds`, `advObj`, `advObj_monotone`, `advObj_isSubmodular`, `advObj_optVal` | `Optimality.lean` |
| Theorem (`main.tex:311-335`): optimality of the `t`-round threshold schedule | `threshold_optimality_finite`, `threshold_optimality` | `Optimality.lean` |
| Dense / Sparse classification (`main.tex:226, 232`) | `largeElems`, `IsDenseInput`, `IsSparseInput`, `isDenseInput_or_isSparseInput` | `DenseUnknownOpt.lean` |
| Algorithm 6: 2-round dense algorithm (`alg:one-half-two-round-dense-class`, `main.tex:347-376`) | `numGuesses`, `guessThreshold`, `denseTwoRoundAlg`, `denseTwoRoundSentCard` | `DenseUnknownOpt.lean` |
| Lemma (`lem:close-guess`, `main.tex:378-384`): dense `(1/2 - ε)`-approximation w.p. `≥ 1 - exp(-4k)` | `denseTwoRoundAlg_approx_of_v_bounds`, `denseTwoRoundAlg_approx_prob` | `DenseUnknownOpt.lean` |
| Lemma (`main.tex:386-391`): dense central memory `≤ 3 L √(nk)` w.p. `≥ 1 - exp(-4k) - L exp(-(2 - log 2)k)` | `denseTwoRoundAlg_memory_prob` | `DenseUnknownOpt.lean` |
| Algorithm 7: 2-round sparse algorithm (`alg:one-half-two-round-sparse-class`, `main.tex:394-415`) | `sparseCentralInput`, `sparseTwoRoundAlg` | `SparseUnknownOpt.lean` |
| Lemma (`main.tex:419-430`): sparse memory `≤ 4mk`, balls-and-bins, and `(1/2 - ε)`-approximation w.p. `≥ 1 - k exp(-9k/5)` | `sparseTwoRoundSentCard_le`, `sparseTwoRound_allLarge_prob`, `sparseTwoRoundAlg_approx_prob` | `SparseUnknownOpt.lean` |
| Theorem (`main.tex:432-434`): combined 2-round `(1/2 - ε)`-approximation without knowing `OPT` w.p. `≥ 1 - exp(-4k/5)` | `combinedTwoRoundAlg`, `combinedTwoRoundAlg_approx_prob` | `SparseUnknownOpt.lean` |
| Theorem (`thm:chernoff`, `main.tex:437-444`): Chernoff upper tail bound | `chernoff_upper_tail` | `Auxiliary.lean` |
| Theorem (`thm:azuma`, `main.tex:446-452`): Azuma's submartingale lower tail inequality | `azuma_submartingale_lower_tail` | `Auxiliary.lean` |
| Non-degenerate joint-hypothesis non-vacuity witnesses | `witness_dense_main_theorems`, `witness_sparse_main_theorems`, `witness_threshold_optimality`, `witness_chernoff_two_coins`, `witness_azuma_submartingale` | `Witnesses.lean` |

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers and lemmas:

- **Submodularity (`CslibFrontier`)**: `Cslib.Algorithms.Lean.Submodular.IsSubmodular`,
  `marginalGain`, `marginalGain_of_mem`, `marginalGain_empty_of_map_empty`,
  `marginalGain_nonneg_of_monotone`, `isSubmodular_iff_marginalGain_le`,
  `IsSubmodular.marginalGain_le`, and `IsSubmodular.sub_le_sum_marginalGain_of_monotone` from
  `CslibFrontier.Algorithms.Lean.Submodular.Basic`.
- **Discrete Product Distributions & Chernoff (`Cslib`, `CslibFrontier`)**:
  `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.uniformOfFintype`,
  `pi_sum_ge_one_add_mul`, `pi_sum_ge_one_add_mul_of_le_one`, `toOuterMeasure_apply_toReal`,
  `toOuterMeasure_toReal_add_compl`, `toOuterMeasure_toReal_le_one`, and `sum_toReal` from
  `Cslib.Probability.PMF` and `CslibFrontier.Probability.{Product,Chernoff,PMF,PMF.Event,PMF.ToReal}`.
- **Submartingale & Concentration Inequalities (`Mathlib`, `TauCeti`)**:
  `MeasureTheory.Submartingale`, `ProbabilityTheory.iIndepFun`,
  `TauCeti.Probability.chord_le_exp`, `Real.exp_mul_le_add_mul`, and
  `TauCeti.MeasureTheory.integral_mul_le_of_condExp_le`.

## Mathematical Modeling Notes

- **Exact finite-`k` Section 3 construction (`Optimality.lean`)**: Rather than dropping integer
  rounding errors in the decoy block sizes `n_ℓ` (`main.tex:326` footnote), we construct exact
  integer counts `n_ℓ` that strictly push the marginal value of optimal elements below each
  active threshold `α_ℓ` while maintaining total decoy weight `≤ k v*`, plus `k` zero-weight
  elements before `O` to absorb any non-positive thresholds. This yields the explicit finite-`k`
  bound `(1 - (1 - 1/(t+1))^t + t/k) * OPT` for every `k ≥ 1`, and hence the asymptotic
  optimality theorem for every `ε > 0`.
- **Exact multiplicative martingale (`MemoryAnalysis.lean`)**: For
  `lem:memory-use-2-round-with-guess`, an exact multiplicative exponential martingale over the
  exact i.i.d. `Bernoulli(p)` `PartitionAndSample` process proves
  `Pr[|⋃_i R_i| ≤ √(nk)] ≥ 1 - exp(-(2 - log 2)k) ≥ 1 - exp(-k)` directly, and we also prove
  the combined bound `|S| + |⋃_i R_i| ≤ 6 √(nk)` with probability at least
  `1 - exp(-(2 - log 2)k) - exp(-k/12)`.
- **Stopping-time conditioning (`DenseUnknownOpt.lean`)**: Because `v = max_{e ∈ S} f({e})` in
  Algorithm 6 depends on the random sample `S`, we sort the ground set in non-increasing order
  of `f({e})` and condition on the first sampled index `r < ⌈√(nk)⌉`. Conditioned on `r`,
  `v = f({order[r]})` and all thresholds `τ_j` are deterministic while the suffix
  `order.drop (r + 1)` remains i.i.d. `Bernoulli(p)`, yielding total filtered cardinality
  `≤ 3 L √(nk)` with probability at least `1 - exp(-4k) - L exp(-(2 - log 2)k)`.
