# Fast Random Integer Generation in an Interval (`arXiv:1805.10941`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Lemire, *Fast Random Integer Generation in an Interval* (`arXiv:1805.10941`, ACM TOMACS, DOI `10.1145/3230636`).

## Source & Attribution

- **Title**: *Fast Random Integer Generation in an Interval*
- **Author(s)**: Daniel Lemire
- **Copyright**: Copyright © 2018 Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1805.10941v4 (`arXiv:1805.10941v4`); DOI: https://doi.org/10.1145/3230636
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every mathematical lemma, algorithm correctness theorem, trial-count distribution, non-power-of-two remainder complexity result (Table 1), and unsigned machine-word identity (Appendix A) in `main.tex` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Empirical hardware benchmark measurements in Section 5 (CPU wall-clock timings and Linux `perf` cache-miss counts in Figures 2–5) are experimental measurements rather than mathematical claims and are outside formal scope; the algorithmic claim in Section 5 (Algorithm 6, buffered Fisher-Yates equivalence and identical draw count) is formalized in full.

## Module Structure

- `Papers/arxiv_1805_10941.lean`: root umbrella importing all four submodules.
- `Papers/arxiv_1805_10941/ModularCounting.lean`: Section 2 (`sec:math`) — Lemma 1 (`lemma:tech1`), modular remainder counts and bias of naive modulo reduction, power-of-two division, bit-shift / bitwise-AND / unsigned-negation threshold identities, the universal `< 2` expected-word bound, and the 1-based geometric distribution mean `1 / p`.
- `Papers/arxiv_1805_10941/ExistingAlgorithms.lean`: Section 3 (`sec:existing`) — OpenBSD Algorithm 3 (`algo:arc4`), its upper-tail variant, Java Algorithm 4 (`algo:java`), compiling counterexample and sharp repair for the inline comment on `main.tex:433`, Appendix A `BitVec` equivalence, and remainder-count asymptotics and worst-case unboundedness.
- `Papers/arxiv_1805_10941/Divisionless.lean`: Section 4 (`sec:avoiding`) — Lemma 2 (`lemma:ouralgo`), bias of naive multiply-and-shift, Algorithm 5 (`algo:divisionless`), exact fast-path guard faithfulness, exact probability `(2^L - s) / 2^L` of zero divisions and expectation `s / 2^L` (max `1`), Table 1 comparison, and Appendix A `2 * L`-bit full-width multiplication equivalence.
- `Papers/arxiv_1805_10941/ShufflingAndSampling.lean`: Section 1 & Section 5 — Fisher-Yates random shuffle (Algorithm 1, `algo:knuthshuffle`), buffered Fisher-Yates shuffle (Algorithm 6, `algo:bufferedknuthshuffle`), and reservoir sampling (Algorithm 2, `algo:reservoirsampling`).

## Statement Correspondence

All public declarations live in namespace `Papers.arxiv_1805_10941`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Algorithm 1 (`algo:knuthshuffle`, L154–163): Fisher-Yates shuffle | `fisherYatesPMF`, `fisherYatesArrayPMF`, `fisherYatesPMF_eq_uniform`, `fisherYatesPMF_apply`, `fisherYatesArrayPMF_apply_of_injective` |
| Algorithm 2 (`algo:reservoirsampling`, L166–183): Reservoir sampling | `reservoirIndicesPMF`, `reservoirArrayPMF`, `reservoirIndicesPMF_support_valid`, `reservoirIndicesPMF_map_image`, `reservoirIndicesPMF_subset_prob`, `reservoirArrayPMF_map_image_of_injective` |
| Naive modulo bias (L188, L230–233) & power-of-two division (L299) | `card_fin_mod_eq`, `naiveMod_unbiased_iff`, `powerOfTwo_div_unbiased` |
| Multiply-and-shift range & bias (L203–205, L468–469) | `mul_div_two_pow_lt`, `naiveMulShift_unbiased_iff` |
| Lemma 1 (`lemma:tech1`, L242–243): Remainders & multiples in `[a, b)` | `card_mod_eq_Ico_int`, `card_multiples_Ico_int`, `card_mod_eq_Ico_nat`, `card_multiples_Ico_nat` |
| Geometric distribution & mean `1 / p` (L290) | `geomOneBasedPMF`, `geomOneBasedPMF_apply_succ`, `geomOneBased_expectation_eq_inv` |
| Threshold identity `(2^L - s) mod s = 2^L mod s` (L352, L509, L718, L742) | `two_pow_sub_mod_eq`, `bitVec_neg_umod_eq` |
| Algorithm 3 (`algo:arc4`, L314–371): OpenBSD & upper-tail variant | `openbsdSpec`, `openbsdSpec_generates`, `openbsdSpec_acceptProb`, `openbsdSpec_stopping_eq_geom`, `openbsdSpec_expectedWords_lt_two`, `openbsdRun_remainders_eq_two`, `openbsdUpperSpec_generates` |
| Algorithm 4 (`algo:java`, L397–445, L729): Java approach | `java_comment_counterexample`, `java_accept_iff`, `java_reject_iff`, `java_bitVec_reject_iff`, `javaSpec`, `javaSpec_generates`, `javaSpec_stopping_eq_geom`, `javaSpec_expectedWords_lt_two`, `javaRun_remainders_eq_trials`, `java_expectedRemainders_tendsto_one`, `java_remainders_unbounded_of_not_dvd`, `java_remainders_one_of_dvd` |
| Bit-shift and bitwise-AND identities (L452) | `bitShift_eq_div_two_pow`, `bitAnd_eq_mod_two_pow` |
| Lemma 2 (`lemma:ouralgo`, L481–484) | `card_mul_div_mod_ge`, `card_fin_mul_div_mod_ge` |
| Algorithm 5 (`algo:divisionless`, L501–559): Nearly-divisionless sampler & Table 1 | `divisionlessSpec`, `divisionlessSpec_generates`, `divisionlessSpec_acceptProb`, `divisionlessSpec_stopping_eq_geom`, `divisionlessSpec_same_trial_law`, `divisionlessSpec_expectedWords_lt_two`, `divisionlessRun`, `divisionlessRun_fst_eq_decodeTrials`, `divisionlessRun_remainders_eq`, `divisionlessRun_remainders_le_one`, `card_mul_mod_lt`, `divisionless_prob_zero_remainders`, `divisionless_prob_one_remainder`, `divisionless_expected_remainders`, `divisionless_expected_remainders_tendsto_zero`, `table1_expected_remainders_comparison` |
| Appendix A (`appendix:codesamples`, L737–750): `2 * L`-bit unsigned product | `nearlydivisionless_bitVec_mul` |
| Algorithm 6 (`algo:bufferedknuthshuffle`, L625–655): Buffered Fisher-Yates | `bufferedFisherYatesPMF`, `bufferedFisherYatesPMF_eq_fisherYatesPMF`, `bufferedFisherYatesPMF_eq_uniform`, `bufferedFisherYatesRandomCount_eq` |

## Formalization Notes

- **Reversed inequality in the inline comment of Algorithm 4 (`main.tex:433`, `arXiv:1805.10941`)**: Line 2 of Algorithm 4 carries the inline comment `$x - r > 2^L - s \Leftrightarrow x \in [0, 2^L - (2^L \bmod s))$`. Under all standing and local hypotheses (`0 < L`, `0 < s < 2^L`, `x < 2^L`), the two sides are negations of each other rather than equivalent (for instance, at `L = 3`, `s = 3`, `x = 0`, `r = 0`, the inequality `0 > 5` is false while `0 ∈ [0, 6)` is true). The `while` loop itself (`main.tex:434`, rejecting when `x - r > 2^L - s`) is mathematically sound. The formalization records a compiling counterexample to the literal comment (`Papers.arxiv_1805_10941.java_comment_counterexample`) and proves the repaired equivalences `x - x % s ≤ 2^L - s ↔ x < 2^L - 2^L % s` (`Papers.arxiv_1805_10941.java_accept_iff`) and `x - x % s > 2^L - s ↔ 2^L - 2^L % s ≤ x` (`Papers.arxiv_1805_10941.java_reject_iff`), from which the unbiasedness of Algorithm 4 (`Papers.arxiv_1805_10941.javaSpec_generates`) follows.
- **Natural domain generality**: Lemma 1 (`main.tex:242-243`) is proved for arbitrary integers `a ≤ b` (including `a = 0`, as used in Sections 3.2 and 4) and `0 < s`, `r < s`. Algorithms 3, 4, and 5 are formalized for all `0 < L` and `1 ≤ s ≤ 2^L` (matching Section 3, `main.tex:297`), with the Appendix A `BitVec L` machine-word identities stated for `0 < s.toNat` (i.e., `1 ≤ s < 2^L`).
- **Empirical benchmarks**: Section 5 hardware wall-clock measurements and cache-miss counts (Figures 2–5) are empirical benchmarks and are not formalized; Algorithm 6 and its exact equivalence to Algorithm 1 are formalized in `ShufflingAndSampling.lean`.
