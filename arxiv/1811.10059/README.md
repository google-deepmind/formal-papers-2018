# Formalization of `arXiv:1811.10059v1` — *Non-paradoxical action of automata groups on infinite words*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **Victoriia Korchemna**, *Non-paradoxical action of automata groups on infinite words* (`arXiv:1811.10059v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional megatheorem or open-conjecture assumptions.

## Formalization Notes

- **Figure-specified automata (Section 1.3, Remark 1, Section 3)**: The source preprint (`ActionOfAutomataGroups.tex`, `arXiv:1811.10059v1`) illustrates the adding machine (`addingM`), the infinite non-polynomial automaton in Remark 1 (`automaton1inf`), and the Section 3 involution example (`moorInv`) via external `.eps` Moore diagrams not embedded in the TeX source. In this formalization, `Papers.arxiv_1811_10059.finOdometerAutomaton` (with `TreeAut.Fin2.odometer`), `Papers.arxiv_1811_10059.infNonPolyAutomaton`, and `Papers.arxiv_1811_10059.constPermAut` instantiate these automata directly from the paper's prose specifications and verify every stated property.

## Source & Attribution

- **Title**: *Non-paradoxical action of automata groups on infinite words*
- **Author**: Victoriia Korchemna
- **Source**: [https://arxiv.org/abs/1811.10059](https://arxiv.org/abs/1811.10059) (formalized version: `arXiv:1811.10059v1`, dated 28 October 2018 / posted November 2018; `ActionOfAutomataGroups.tex`)
- **Public-Domain Dedication / License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`), [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: As set forth in Section 4(b) of the CC0 1.0 Universal legal code, the source work is provided "as is", without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1811_10059/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:1811.10059v1`. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope & Highlights

Every definition, proposition, lemma, theorem, and example in the compiled TeX source `ActionOfAutomataGroups.tex` (`arXiv:1811.10059v1`) is formalized on canonical mathematical carriers (`TreeAut X`, `TreeAut.MealyAutomaton Q X`, `ℕ → X`, and `TauCeti.Paradoxical`), with all paper-specific declarations scoped inside `namespace Papers.arxiv_1811_10059`:

1. **Rooted Word Tree, Boundary Action on $X^\omega$, Adding Machines, and Paradoxicality (`PaperLib.GroupTheory.GroupAction.RootedTree.Boundary`, `Defs.lean`)**:
   - Models the regular rooted word tree `wordTreeGraph X` as a connected acyclic `SimpleGraph (List X)` (`isTree_wordTreeGraph`), proves that child-edge-preserving permutations of `List X` automatically fix the empty root `[]` and coincide isomorphically with `TreeAut X` (`wordTreeAutMulEquiv`), and equips `ℕ → X` with the faithful left action of `TreeAut X` (`TreeAut.instMulActionInfWord`, `TreeAut.instFaithfulSMulInfWord`) together with `TreeAut.MealyAutomaton` infinite-word transduction (`evalInf`, `stepInf`), inversion (`inv`), and sequential composition (`seqComp`).
   - Proves the modulo-$m^l$ and modulo-$2^l$ least-significant-digit-first arithmetic characterization of the $m$-ary and binary adding machines (`lsbDigitVal_finOdometer`, `lsbDigitVal_odometer`) and spherical transitivity of `alphabetOdometer X`.
   - Proves equivalence between `TauCeti.Paradoxical`, Section 1.5's union-covering definition (`HasParadoxicalCover`), and the two-coins partition property (`HasTwoCoinPartition`), and establishes finite escape coin-counting criteria ruling out paradoxical decompositions.
2. **Automata Almost Always Moving to the Trivial State (`AlmostTrivial.lean`)**:
   - Formalizes $\mathbf{S}(g, l)$, $\mathbf{NS}(g, l)$, and $NS(g, l)$ (`nonTrivialCount`), proving Proposition 1 (`nonTrivialCount_inv` and `nonTrivialCount_mul_le`) and constructing the subgroup $G_0 \le \mathrm{Aut}(X^*)$ (`almostTrivialSubgroup X`) where $NS(g, l) = o(\lvert X \rvert^l)$.
   - Proves that all bounded- and polynomial-activity tree automorphisms belong to $G_0$ (`HasPolynomialActivity.mem_almostTrivialSubgroup`), instantiated on `TreeAut.Fin2.odometer` and on the entire infinite non-abelian torsion $2$-group `TreeAut.Fin2.grigorchukGroup` (`grigorchukGroup_le_almostTrivialSubgroup`).
   - Formalizes the consecutive-word blocks $F \subseteq F'$ along `alphabetOdometer X` (`consecutiveWords`) and proves **Theorem 1** (`not_paradoxical_almostTrivialSubgroup` and `isAmenable_almostTrivialSubgroup`): for any finite alphabet $X$ with $\lvert X \rvert > 1$, $X^\omega$ is not $G_0$-paradoxical.
   - Formalizes **Remark 1** (`infNonPolyAutomaton`, `infNonPolyState`): an infinite-state, non-polynomial automaton over `Fin 4` whose states $q_i$ ($i \ge 1$) have infinitely many distinct sections and satisfy $2^l \le NS(q_i, l) \le 3^l$, hence lie in $G_0$ without having polynomial activity.
3. **Unconditional Cycles, Almost Periodic Words, and Subgroup $G_1$ (`UnconditionalCycles.lean`, `AlmostPeriodic.lean`)**:
   - Formalizes unconditional cycles (**Definition 1**) both on `TreeAut.MealyAutomaton` (`Mealy.IsUnconditionalCycle`, `Mealy.MovesToUCInSteps`) and intrinsically on `TreeAut X` (`IsUnconditionalCycleOfLength`, `IsUnconditionalCycle`, minimal period `ucLength`), proving exact finite-cycle Mealy realization (`isUnconditionalCycleOfLength_iff_exists_mealyAutomaton`) and **Proposition 2** (`Mealy.isUnconditionalCycle_seqComp_lcm`, `Mealy.movesToUCInSteps_seqComp_lcm`, `isUnconditionalCycleOfLength_seq_mul_lcm`).
   - Formalizes $NC(g, l)$ (`nonCyclicCount`) and $\mathbb{NC}(g, l)$ (`nonCyclicInfWords`), proves **Proposition 3** (`nonCyclicCount_inv`, `nonCyclicCount_mul_le`), and constructs the subgroup $G_1 \le \mathrm{Aut}(X^*)$ (`almostCyclicSubgroup X`).
   - Formalizes $l$-almost periodic words (`IsAlmostPeriodic`), minimal repeating period words (`almostPeriodWord`, verified on the paper's `123010101...` offset-$3$ and offset-$4$ benchmark `exampleWord12301`), **Lemma 1** (`isAlmostPeriodic_smul_and_dvd_lcm`, `isAlmostPeriodic_smul_and_dvd_lcm_of_steps`), factorial-period sets $P_n^l$ (`almostPeriodicFactSet`), maximal UC length $n(l)$ (`maxUcLength`), **Lemma 2** (`image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset`), the primitive-period fiber decomposition $P_N^l = \bigsqcup_{T \in \mathbb{T}_N} P_{(T)}^l$, and **Theorem 2** (`not_paradoxical_almostCyclicSubgroup`, `isAmenable_almostCyclicSubgroup`).
   - Establishes the strict inclusion $G_0 < G_1$ (`almostTrivialSubgroup_lt_almostCyclicSubgroup`) via constant-permutation automata `constPermAut` (`moorInv`), and verifies Theorem 2 on the infinite non-abelian group `extendedGrigorchukGroup` lying strictly in $G_1 \setminus G_0$.

## Source-to-Lean Correspondence

All paper-specific declarations below live in `namespace Papers.arxiv_1811_10059` unless prefixed with `TreeAut.`.

| Paper Item (`ActionOfAutomataGroups.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1, Rooted word tree & automorphisms (lines 26–33) | `Defs.lean`, `Boundary.lean` | `wordTreeGraph`, `isTree_wordTreeGraph`, `PreservesChildEdge`, `IsWordTreeEnd`, `wordTreeAutMulEquiv`, `TreeAut.wordPrefix`, `TreeAut.instMulActionInfWord`, `TreeAut.instFaithfulSMulInfWord` |
| Sec. 1.2–1.4, Automata, adding machine, $A^{-1}$, $A * B$ (lines 34–75) | `Boundary.lean`, `Defs.lean` | `TreeAut.MealyAutomaton.stepInf`, `TreeAut.MealyAutomaton.evalInf`, `TreeAut.MealyAutomaton.inv`, `TreeAut.MealyAutomaton.seqComp`, `Mealy.IsTrivialState`, `lsbDigitVal_odometer`, `finOdometer`, `alphabetOdometer` |
| Sec. 1.5, Paradoxical group actions & 2-coins property (lines 76–78, 112–114, 207–209) | `Defs.lean` | `HasParadoxicalCover`, `hasParadoxicalCover_iff_paradoxical`, `HasTwoCoinPartition`, `hasTwoCoinPartition_iff_paradoxical_univ`, `not_paradoxical_univ_of_forall_superset_escape`, `not_paradoxical_univ_of_forall_escape` |
| Sec. 2, Proposition 1 (lines 85–101) | `AlmostTrivial.lean` | `trivialSectionSet`, `nonTrivialSectionSet`, `nonTrivialCount`, `natCard_trivialSectionSet`, `nonTrivialCount_inv`, `nonTrivialCount_mul_le`, `nonTrivialCount_seq_mul_le` |
| Abstract & Sec. 2, Subgroup $G_0$ & polynomial automata (lines 21, 103–105) | `AlmostTrivial.lean` | `IsAlmostTrivial`, `almostTrivialSubgroup`, `HasPolynomialActivity`, `HasPolynomialActivity.mem_almostTrivialSubgroup`, `grigorchukGroup_le_almostTrivialSubgroup` |
| Sec. 2, Theorem 1 (lines 107–121) | `AlmostTrivial.lean` | `consecutiveWords`, `natCard_escape_consecutiveWords_le`, `not_paradoxical_almostTrivialSubgroup`, `isAmenable_almostTrivialSubgroup` |
| Sec. 2, Remark 1 (lines 123–131) | `AlmostTrivial.lean` | `infNonPolyAutomaton`, `infNonPolyState`, `infinite_range_restrict_infNonPolyState`, `two_pow_le_nonTrivialCount_infNonPolyState`, `nonTrivialCount_infNonPolyState_le_three_pow`, `not_hasPolynomialActivity_infNonPolyState`, `infNonPolyState_mem_almostTrivialSubgroup` |
| Sec. 3, Involution example & $G_0 < G_1$ (lines 136–140) | `UnconditionalCycles.lean`, `AlmostPeriodic.lean` | `constPermAut`, `constPermAut_mem_almostCyclicSubgroup`, `constPermAut_notMem_almostTrivialSubgroup`, `almostTrivialSubgroup_lt_almostCyclicSubgroup` |
| Sec. 3, Definition 1 (lines 142–146) | `UnconditionalCycles.lean` | `Mealy.IsUnconditionalCycle`, `Mealy.MovesToUCInSteps`, `IsUnconditionalCycleOfLength`, `isUnconditionalCycleOfLength_iff_exists_mealyAutomaton`, `IsUnconditionalCycle`, `ucLength` |
| Sec. 3, Proposition 2 (lines 148–154) | `UnconditionalCycles.lean` | `Mealy.isUnconditionalCycle_seqComp_lcm`, `Mealy.movesToUCInSteps_seqComp_lcm`, `isUnconditionalCycleOfLength_seq_mul_lcm`, `isUnconditionalCycleOfLength_mul_lcm` |
| Sec. 3, Proposition 3 & Subgroup $G_1$ (lines 156–174) | `UnconditionalCycles.lean` | `nonCyclicSectionSet`, `nonCyclicCount`, `nonCyclicInfWords`, `nonCyclicCount_inv`, `nonCyclicCount_mul_le`, `nonCyclicCount_seq_mul_le`, `almostCyclicSubgroup` |
| Sec. 3, $l$-Almost periodic words & Lemma 1 (lines 179–192) | `AlmostPeriodic.lean` | `IsAlmostPeriodic`, `almostPeriodLength`, `almostPeriodWord`, `exampleWord12301`, `isAlmostPeriodic_smul_and_dvd_lcm`, `isAlmostPeriodic_smul_and_dvd_lcm_of_steps` |
| Sec. 3, Set $P_n^l$, $n(l)$, & Lemma 2 (lines 194–203) | `AlmostPeriodic.lean` | `almostPeriodicFactSet`, `maxUcLength`, `image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset` |
| Sec. 3, Theorem 2 & fiber census (lines 175–177, 205–218) | `AlmostPeriodic.lean` | `primitivePeriodsDvdFact`, `almostPeriodicWithPeriod`, `biUnion_almostPeriodicWithPeriod_eq`, `natCard_almostPeriodicFactSet`, `natCard_almostPeriodicFactSet_inter_nonCyclicInfWords`, `not_paradoxical_almostCyclicSubgroup`, `isAmenable_almostCyclicSubgroup`, `not_paradoxical_extendedGrigorchukGroup` |

## Module Summary

| Module | Description | Lines |
|:--- |:--- | ---: |
| `PaperLib/GroupTheory/GroupAction/RootedTree/Boundary.lean` | Reusable tree-boundary action on `ℕ → X` and Mealy automaton operations | 643 |
| `Papers/arxiv_1811_10059/Defs.lean` | Rooted word tree, $m$-ary/binary adding machines, paradoxicality & coin-counting | 1,114 |
| `Papers/arxiv_1811_10059/AlmostTrivial.lean` | Section 2: $NS(g, l)$, Proposition 1, $G_0$, polynomial automata, Theorem 1, Remark 1 | 1,434 |
| `Papers/arxiv_1811_10059/UnconditionalCycles.lean` | Section 3 Part 1: unconditional cycles, Proposition 2, $NC(g, l)$, Proposition 3, $G_1$ | 991 |
| `Papers/arxiv_1811_10059/AlmostPeriodic.lean` | Section 3 Part 2: almost periodic words, Lemma 1, Lemma 2, Theorem 2, $G_0 < G_1$ | 1,047 |
