# Making Change in 2048 (`arXiv:1804.07396`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Eppstein's *"Making Change in 2048"* (`arXiv:1804.07396`), covering
the abstract generalized 2048 game $\mathrm{AGG}(n, A, a)$, its simulation of 2D sliding-tile
games, the complete characterization of reachable positions and maximum single-tile/total scores,
the min-max equality $\mathrm{Total}(n, A) = \mathrm{GreedyCoins}(n, A)$ with greedy
change-making, the constant-space streaming algorithm (Table 1), the Magazine--Nemhauser--Trotter
one-shot test for totally greedy coinage systems, and all nine specific tile-value sequences in
Section 5.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Making Change in 2048*
- **Author(s)**: David Eppstein
- **Copyright**: David Eppstein
- **Source**: https://arxiv.org/abs/1804.07396 (`arXiv:1804.07396v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_1804_07396` and are re-exported by
`Papers/arxiv_1804_07396.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1804_07396/Defs.lean` | Core game model (`Position`, `MergeOp`, `Step`, `Play`, `Reachable`, `ReachableSingle`, `single`, `total`, `nextElem`, `gap`, `minGapExceeding`). |
| `Papers/arxiv_1804_07396/PlayOps.lean` | Multiset/sorted-value equivalence, cell permutations, merge composition/redirection, subgame embedding, and last-step merge composition. |
| `Papers/arxiv_1804_07396/EagerAndSingleFirst.lean` | Observation `obs:eager` (all sequences can be made eager) and Lemma `lem:stf` (single-tile-first strategy). |
| `Papers/arxiv_1804_07396/OptimalStrategy.lean` | Lemma `lem:step-by-step`, threshold Corollary, Observation `obs:monsgg`, Theorem `thm:xreach`, Theorem `thm:2048-recur`, and termination Corollary. |
| `Papers/arxiv_1804_07396/SlidingSimulation.lean` | Concrete 2D sliding-tile grid game (`GridPosition`, `tiltBoard`, `SlidingStep`, `SlidingPlay`), simulation Observation, rules for 2048/Threes/Fives/987, and a `4 × 4` non-vacuity witness. |
| `Papers/arxiv_1804_07396/MakingChange.lean` | Greedy change-making (`largestCoin`, `greedyCoinList`, `greedyCount`, `greedyCoins`), Lemma `lem:ggg-recur`, Theorem `Total = GreedyCoins`, `IsGreedyOptimal`/`IsTotallyGreedy`, greedy position reachability, repaired recursive-strategy Corollary, and `A000040` counterexample. |
| `Papers/arxiv_1804_07396/StreamingAndClosedForms.lean` | Table 1 streaming algorithm (`streamTotalPrefix`, `streamTotalPrefix_correct`), Magazine--Nemhauser--Trotter one-shot test, and closed-form proofs for `A000079`, `A000045`, `A000225`/`A000325`, `A029744`, and Fives (`A052549`). |
| `Papers/arxiv_1804_07396/EvenOddBits.lean` | `A126684` (`evenOddBitsSet`), 2-coin bound, non-greedy witness at `13`, and exact `A302757` recurrence. |
| `Papers/arxiv_1804_07396/NumberTheoreticSequences.lean` | `A000040` (`primesWithOne` / Pillai's `A066352`), `A003586` (`Nat.smoothNumbers 4` / `A296840`), `A005153` (`IsPractical` / `practicalSet`), and a `recursiveStrategyPlay` non-vacuity witness. |

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1804_07396` |
| :--- | :--- |
| Definition: abstract generalized 2048 (`main.tex:125-133`) | `Position`, `MergeOp`, `Step`, `Play`, `Reachable`, `ReachableSingle` |
| Observation: simulation by abstract games (`main.tex:139-144`) | `slidingStep_simulates_agg`, `slidingPlay_simulates_agg`, `slidingPlay_length_le_total`, `slidingPlay_tile_le_single` |
| Definition: maximum single tile and total value (`main.tex:149-151`) | `single`, `total` |
| Observation `obs:eager`: all sequences can be made eager (`main.tex:157-159`) | `exists_eager_play_of_play`, `all_sequences_can_be_made_eager` |
| Lemma `lem:stf`: the single-tile-first strategy (`main.tex:166-168`) | `single_tile_first_strategy` |
| Lemma `lem:step-by-step`: step-by-step reachability (`main.tex:186-195`) | `step_by_step_reachability` |
| Corollary: threshold of single-tile reachability (`main.tex:216-219`) | `reachableSingle_iff_le_single`, `single_mem_or_top`, `single_threshold` |
| Observation `obs:monsgg`: monotonicity of thresholds (`main.tex:221-224`) | `single_mono`, `single_ge_pred` |
| Theorem `thm:xreach`: reachable positions (`main.tex:230-233`) | `reachable_iff_sortedValues_le_single` |
| Corollary: how to play to reach any single position (`main.tex:249-256`) | `recursive_strategy_multi_tile`, `recursive_strategy_single_tile`, `recursiveStrategyPlay`, `counterexample_two_cell_single_tile_strategy` (see Formalization Notes) |
| Theorem `thm:2048-recur`: recurrences for `Single` and `Total` (`main.tex:262-275`) | `single_zero`, `total_zero`, `single_recurrence`, `total_recurrence`, `total_eq_sum_single` |
| Corollary: termination iff gaps are unbounded (`main.tex:285-287`) | `finite_iff_unbounded_gaps`, `finite_iff_unbounded_consecutive_gaps`, `play_length_bounded_iff_unbounded_gaps` |
| US nickel-less coinage & MNT one-shot test (`main.tex:297, 302-304`) | `us_no_nickel_not_greedyOptimal`, `IsGreedyOptimal`, `IsTotallyGreedy`, `isGreedyOptimal_insert_oneShot`, `isTotallyGreedy_range_of_oneShot` |
| Definition: `GreedyCoins(n, A)` (`main.tex:308-310`) | `largestCoin`, `greedyCoinList`, `greedyCount`, `greedyCoins` |
| Lemma `lem:ggg-recur`: recurrence for `GreedyCoins` (`main.tex:314-321`) | `greedyCoins_zero`, `greedyCoins_recurrence` |
| Theorem: equality of 2048 and greedy change-making (`main.tex:329-333`) | `total_eq_greedyCoins`, `total_eq_optimalCoins_of_isGreedyOptimal`, `total_eq_optimalCoins_of_isTotallyGreedy` |
| Table 1: constant-space streaming generator (`main.tex:344-356`) | `streamTotalWhile`, `streamTotalStep`, `streamTotalGo`, `streamTotalPrefix`, `streamTotalPrefix_correct` |
| Section 5 `A000040` (primes + 1 → Pillai `A066352`, `main.tex:362-366`) | `primesWithOne`, `total_primesWithOne_values`, `primesWithOne_not_greedyOptimal`, `primesWithOne_not_totallyGreedy`, `primesWithOne_terminates` |
| Section 5 `A000045` (Fibonacci → `A027941`, `main.tex:368-370`) | `fibSet`, `total_fibSet`, `single_fibSet`, `isTotallyGreedy_fibSet` |
| Section 5 `A000079` (powers of two → `A000225`, `main.tex:373-375`) | `powersOfTwo`, `total_powersOfTwo`, `single_powersOfTwo`, `isTotallyGreedy_powersOfTwo`, `powersOfTwo_literal_formula_counterexample` |
| Section 5 `A000225` (Mersenne → `A000325`, `main.tex:378-380`) | `mersenneSet`, `total_mersenneSet`, `single_mersenneSet`, `mersenne_one_shot_identity`, `isTotallyGreedy_mersenneSet`, `a000325_not_greedyOptimal` |
| Section 5 `A005153` (practical numbers, `main.tex:99, 383-387`) | `IsPractical`, `practicalSet`, `isPractical_iff_bool`, `total_practicalSet_values`, `practicalSet_not_greedyOptimal`, `practicalSet_not_totallyGreedy`, `practicalSet_terminates` |
| Section 5 `A003586` (`3`-smooth → `A296840`, `main.tex:96, 390-391`) | `smooth3Set` (`Nat.smoothNumbers 4`), `mem_smooth3Set_iff`, `total_smooth3Set_values`, `smooth3Set_not_greedyOptimal`, `smooth3Set_not_totallyGreedy`, `smooth3Set_terminates` |
| Section 5 `A029744` (Threes → `A002450`, `main.tex:394-395, 416`) | `threesSet`, `total_threesSet`, `single_threesSet`, `isTotallyGreedy_threesSet`, `threesSet_literal_formula_counterexample` |
| Section 5 `A126684` (even/odd bits → `A302757`, `main.tex:398-403`) | `evenOddBitsSet`, `optimalCount_evenOddBitsSet_le_two`, `evenOddBitsSet_thirteen_nonGreedy`, `a302757`, `total_evenOddBitsSet`, `single_evenOddBitsSet` |
| Section 5 Fives (`A052549`, `main.tex:96, 407`) | `fivesSet`, `total_fivesSet`, `total_fivesSet_ge_two`, `isTotallyGreedy_fivesSet` |

*Computational scope note for Pillai's sequence `A066352` (`main.tex:364`)*: `total_primesWithOne_values` verifies the first four terms $1, 4, 27, 1354$ directly in the Lean kernel and `primesWithOne_terminates` proves finiteness for every $n$; the fifth term $401429925999155061$ requires primality verification across gaps up to $\approx 4.014 \times 10^{17}$ and is outside kernel-scale evaluation.

## Formalization Notes

During formalization of `arXiv:1804.07396`, three minor discrepancies in the compiled source
(`main.tex`) were identified and resolved with explicit
counterexamples and sharp repairs under standard Lean axioms:

1. **Single-tile recursive strategy clause (Corollary, `main.tex:249-256`, `arXiv:1804.07396`)**:
   The second bullet (which also prints "less than $v$" for "less than $x$" and omits the base
   case $x = 1$) instructs that, to reach a single tile of value $x$ with largest predecessor
   $y \in A$, one should recursively reach a position with *two* nonempty cells of values $y$ and
   $x - y$, then merge them on the final step. However, $x - y$ need not lie in $A$, so no valid
   two-cell position with values $y$ and $x - y$ exists in general.
   - *Counterexample*: `Papers.arxiv_1804_07396.counterexample_two_cell_single_tile_strategy`
     exhibits $A = \{1\} \cup \{p \text{ prime}\}$ (OEIS `A000040`, used in Section 5), $n = 3$,
     and $x = 11$: $P_{11}$ is reachable in $\mathrm{AGG}(3, A)$ and $y = 7$ is the largest member
     of $A$ less than $11$, yet $11 - 7 = 4 \notin A$.
   - *Repair*: Reach $y$ in the target cell and the reachable greedy-change position
     `greedyPosition (n - 1) A (x - y)` (of total value $x - y$, which reduces to the single tile
     $x - y$ whenever $x - y \in A$ by `greedyPosition_eq_singleTile_of_mem`) on the remaining
     $n - 1$ cells, then merge all tiles into $x$ in the final step
     (`Papers.arxiv_1804_07396.recursive_strategy_single_tile` and
     `Papers.arxiv_1804_07396.recursiveStrategyPlay`).

2. **Exponent offset in `A000079` formula (Section 5, `main.tex:375`, `arXiv:1804.07396`)**:
   The source writes "$2^{n-1} - 1 = 1, 3, 7, 15, \dots$" for $\mathrm{Total}(n, A)$ when $A$ is
   the powers of two. For $n = 1, 2, 3, 4$, $2^{n-1} - 1$ yields $0, 1, 3, 7$ rather than the
   listed values $1, 3, 7, 15$.
   - *Counterexample*: `Papers.arxiv_1804_07396.powersOfTwo_literal_formula_counterexample`
     (verifying `total 1 powersOfTwo = 1 ≠ 2 ^ (1 - 1) - 1 = 0`).
   - *Repair*: `Papers.arxiv_1804_07396.total_powersOfTwo` proves the exact formula
     $\mathrm{Total}(n, A) = 2^n - 1$ for all $n \ge 0$.

3. **Exponent offset in `A029744` formula (Section 5, `main.tex:395`, and Section 6, `main.tex:416`, `arXiv:1804.07396`)**:
   The source writes "$(4^{n+1} - 1) / 3 = 1, 5, 21, 85, 341, \dots$" for $\mathrm{Total}(n, A)$
   when $A$ is the Threes tile set. For $n = 1, 2, 3, 4$, $(4^{n+1} - 1)/3$ yields
   $5, 21, 85, 341$ rather than the listed values $1, 5, 21, 85, 341$.
   - *Counterexample*: `Papers.arxiv_1804_07396.threesSet_literal_formula_counterexample`
     (verifying `total 1 threesSet = 1 ≠ (4 ^ (1 + 1) - 1) / 3 = 5`).
   - *Repair*: `Papers.arxiv_1804_07396.total_threesSet` proves the exact formula
     $\mathrm{Total}(n, A) = (4^n - 1) / 3$ for all $n \ge 0$.
