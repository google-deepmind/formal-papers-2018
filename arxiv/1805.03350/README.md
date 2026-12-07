# Optimally Sorting Evolving Data (`arXiv:1805.03350`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimally Sorting Evolving Data* by Juan Jose Besa, William E. Devanny, David Eppstein, Michael T. Goodrich, and Timothy Johnson (`arXiv:1805.03350`, ICALP 2018). Every algorithm, invariant, lemma, and theorem compiled in `main.tex`—including a self-contained proof of the evolving-data randomized quicksort bounds of Anagnostopoulos et al. (2011) used in Theorem 2—is proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_1805_03350`.

## Source & Attribution

- **Title**: *Optimally Sorting Evolving Data*
- **Author(s)**: Juan Jose Besa, William E. Devanny, David Eppstein, Michael T. Goodrich, Timothy Johnson
- **Copyright**: Copyright (c) 2018 Juan Besa, William Devanny, David Eppstein, Michael Goodrich, and Timothy Johnson (`\Copyright{Juan Besa and William Devanny and David Eppstein and Michael Goodrich and Timothy Johnson}`)
- **Source**: https://arxiv.org/abs/1805.03350 (`arXiv:1805.03350v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules

All formalization modules live in `Papers/arxiv_1805_03350/` and are re-exported by `Papers/arxiv_1805_03350.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Evolving-data sorting model, Kendall tau distance (linked to `Cslib.DataStructure.ListUpdate.inversions`), **Algorithm 1** (`InsState`), telescoping inversion identity, `swapSpacePMF` (via `Cslib.Probability.PMF.uniformOfFintype`), `insDist`, `swapProb`, non-vacuity witness. |
| `InsertionBasics.lean` | **Lemma 3** (`lem:ins-basics`), round potential, round decomposition (`exists_epoch_round_decomposition`), and short-circuit counterexample (`short_circuit_step_counterexample`). |
| `Probability.lean` | **Lemma 1** (`thm:pois`, Poisson approximation), **Lemma 2** (`thm:hoeffding`, Hoeffding's inequality), balls-and-bins and i.i.d. Poisson product measure API. |
| `GoodSwaps.lean` | Untouchable 4-tuples, epoch Poisson-Chernoff bound, grid reduction, and **Lemma 4** (`lem:swap-prob`, Appendix A). |
| `FrozenState.lean` | Simulated final state, frozen-state permutation $\hat{\sigma}_t$, bad inversions $B_t$, and **Lemma 6** (`lem:est-bound`). |
| `FrozenTransition.lean` | Complete 3-case structural classification (`eq`, `forwardHop`, `backwardHop`) of how a single random adjacent swap in $l'$ transforms the simulated final list. |
| `BallsAndBins.lean` | **Theorem 3** (`thm:balls-bins-squared`), integer majorization, Abel summation, and adaptive forbidden-bin + label-exchange stochastic domination (`adaptive_forbidden_bin_stoch_dom`). |
| `Counters.lean` | Extended Cartesian tree, degree-3 leaf pairing $P(a)$, **Invariant 1**, **Invariant 2**, and **Lemma 7** (`lem:counter-sums`). |
| `CounterEqBarrier.lean` | Invariant 2 preservation in the `eq` frozen-transition case when the swapped pair lies strictly below the local barrier. |
| `CounterEqCase.lean` | Full 8-case Invariant 2 preservation analysis for the `eq` frozen-transition case (Appendix B). |
| `CounterHopCase.lean` | Open-vs.-closed Cartesian-tree pairing bijection (`open_closed_cartPair_structure`) for active-element horizontal hops (Appendix B). |
| `CounterMaintenance.lean` | **Lemma 8** (`incdeccounterlemma`: full Invariant 2 maintenance across all transitions) and adaptive balls-and-bins tail bound on $B_t$ (`badInvCount_round_tail_prob`). |
| `MainTheorem.lean` | **Lemma 5** (`lem:many-invs`) and **Theorem 1** (`thm:ins-sort`) in both `swapProb` and `insDist` forms. |
| `QuicksortDefs.lean` | Evolving-data randomized quicksort (`partitionJointPMF`, `quicksortJointPMF`), swap-touch counters, `ℝ≥0∞` expectation calculus, support invariants, and deterministic inversion bound. |
| `QuicksortEvolving.lean` | Self-contained proof of Anagnostopoulos et al. (2011) `O(n log n)` runtime and Kendall tau distance bounds for evolving-data quicksort (`quicksort_evolving_time_and_inversions_whp`). |
| `QuicksortConvergence.lean` | **Algorithm 2** (`alg:quick-ins-sort`, `quickThenInsertionSortDist`) and **Theorem 2** (`thm:faster-conv`) in both explicit-rate and asymptotic w.h.p. forms. |

## Formalized Results (1:1 Source Mapping)

| Paper item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_1805_03350`) |
| :--- | :--- |
| Kendall tau distance (`main.tex:307-314`) | `kendallTau`, `kendallTau_eq_listUpdate_inversions` |
| Algorithm 1 (`alg:rep-ins-sort`, `main.tex:275-291`) | `InsState`, `InsState.compStep`, `InsState.step`, `InsState.run`, `insDist` |
| Lemma 1 (`thm:pois`, `main.tex:347-354`) | `poisson_approximation` |
| Lemma 2 (`thm:hoeffding`, `main.tex:356-361`) | `hoeffding_inequality`, `hoeffding_inequality_lower` |
| Lemma 3 (`lem:ins-basics`, `main.tex:367-380`) | `InsState.round_steps_le_fixed_add`, `InsState.round_steps_ge_pred`, `InsState.round_steps_lt_sq_div_two`, `InsState.inversions_sub_lt_within_round` (see Formalization Notes) |
| Lemma 4 (`lem:swap-prob`, `main.tex:408-415, 775-818`) | `good_swaps_round_whp` |
| Lemma 5 (`lem:many-invs`, `main.tex:417-425, 567-752`) | `round_steps_ge_of_many_inversions`, `round_steps_ge_of_many_inversions_at` |
| Theorem 1 (`thm:ins-sort`, `main.tex:221-226, 431-515`) | `repeated_insertion_sort_optimal_kendall_tau`, `repeated_insertion_sort_optimal_kendall_tau_dist` |
| Algorithm 2 (`alg:quick-ins-sort`, `main.tex:531-547`) | `quicksortJointPMF`, `quickThenInsertionSortDist` |
| Theorem 2 (`thm:faster-conv`, `main.tex:550-565`) | `quicksort_evolving_time_and_inversions_whp`, `quick_then_insertion_sort_faster_convergence`, `quick_then_insertion_sort_faster_convergence_whp` |
| Lemma 6 (`lem:est-bound`, `main.tex:626-630`) | `remaining_steps_ge_sub_bad`, `inversions_start_le_two_mul_steps_add_bad` |
| Invariant 1 & Lemma 7 (`lem:counter-sums`, `main.tex:649-666`) | `Invariant1`, `badInvCount_le_four_mul_of_counters`, `badInvCount_le_two_mul_sum_sq` |
| Invariant 2 & Lemma 8 (`incdeccounterlemma`, `main.tex:669-671, 844-948`) | `Invariant2`, `invariant2_implies_invariant1`, `roundCount_invariant2`, `exists_counter_maintenance_strategy` |
| Theorem 3 (`thm:balls-bins-squared`, `main.tex:689-738`) | `balls_bins_sum_sq_whp`, `balls_bins_pred_sum_sq_whp` |

## Formalization Notes

- **Lemma 3(1) vs. Lemma 3(2) short-circuit step counting (`main.tex:370-376`, `arXiv:1805.03350`)**: In Lemma 3 (`lem:ins-basics`), item (1) states the exact equality $t_e - t_s = F + n - 1$ (noting in the proof that a failing comparison may short-circuit when $j \le 0$), whereas item (2) states the strict upper bound $t_e - t_s < n^2 / 2$ (citing at most $n(n - 1)/2$ comparisons). These two statements cannot hold simultaneously under a single step-counting convention:
  1. Under the element-comparison semantics formalized in `InsState.step` (where each step performs one comparison of adjacent elements $l[j]$ and $l[j - 1]$ followed by one random adjacent swap in $l'$, and the inner `while`-loop exits immediately when $j = 0$ without consuming an extra comparison), item (2) holds strictly ($t_e - t_s \le n(n - 1)/2 < n^2 / 2$), while item (1) holds as the two-sided inequality $n - 1 \le t_e - t_s \le F + n - 1$ rather than literal equality. On $n = 2$ with $l = [1, 0]$ and $l' = [0, 1]$, the round takes $t_e - t_s = 1$ step and fixes $F = 1$ inversion, so $1 \ne F + (2 - 1) = 2$.
  2. Conversely, if every short-circuited $j = 0$ check were counted as an extra step so that $t_e - t_s = F + n - 1$ held identically, then a reverse-sorted list with $F = n(n - 1)/2$ would take $n(n - 1)/2 + (n - 1) \ge n^2 / 2$ steps for every $n \ge 2$, violating item (2).

  Both parts of this trade-off are proved under standard Lean axioms in `Papers.arxiv_1805_03350.short_circuit_step_counterexample` (`Papers/arxiv_1805_03350/InsertionBasics.lean`). Formalizing Algorithm 1 under the element-comparison semantics preserves both the exact bounds of Lemma 3(1) needed in Theorem 1 and Theorem 2 (`round_steps_le_fixed_add` and `round_steps_ge_pred`) and the strict bound of Lemma 3(2) (`round_steps_lt_sq_div_two`), as well as Lemma 3(3) (`inversions_sub_lt_within_round`).
