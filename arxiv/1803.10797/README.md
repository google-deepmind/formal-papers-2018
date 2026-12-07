# Using Symbolic Computation to Prove Nonexistence of Distance-Regular Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Janoš Vidali, *Using symbolic computation to prove nonexistence of distance-regular graphs* (`arXiv:1803.10797v2`).

## Source & Attribution

- **Title**: *Using symbolic computation to prove nonexistence of distance-regular graphs*
- **Author(s)**: Janoš Vidali
- **Copyright**: Copyright © 2018 Janoš Vidali
- **Source**: https://arxiv.org/abs/1803.10797 (`arXiv:1803.10797v2`); J. Vidali, *Using symbolic computation to prove nonexistence of distance-regular graphs*, *Electron. J. Combin.* 25(4), #P4.21, 2018 (http://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i4p21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in the compiled main body of `arXiv:1803.10797v2` (Sections 2–6: Theorem 1, Lemma 2, Theorem 3, Theorem 4, Theorem 5, Lemma 6, and Theorem 7) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The appendix of the preprint (`nonex-appendix.tex`) is a software usage guide for the `sage-drg` package containing no mathematical theorems.

## Module Overview

| Paper Reference | Formalized Declarations | Module |
|:--- |:--- |:--- |
| Section 2, Theorem 1 (`thm:krein0`) | `SimpleGraph.IsBoseMesnerBasis.kreinParam_eq_zero_iff` | `PaperLib.Combinatorics.SimpleGraph.KreinTriple` |
| Section 2, triple intersection identities | `tripleCount`, `sum_tripleCount_left`, `sum_tripleCount_mid`, `sum_tripleCount_right`, `kreinTripleConstraint_rat`, `eigenvalues_eq_of_prod_eq_zero` | `Papers.arxiv_1803_10797.Preliminaries` |
| Section 3, Equation (4) (`eqn:fameven`) | `twoParamArray`, eigenvalue & Krein vanishing analysis | `Papers.arxiv_1803_10797.TwoParamFamily` |
| Section 3, Lemma 2 (`lem:2param:333`) & Theorem 3 (`thm:2param:nonex`) | `tripleIntersectionCount_three_three_three_eq_one`, `isDistanceRegular_twoParamArray_false`, `not_exists_isDistanceRegular_twoParamArray` | `Papers.arxiv_1803_10797.TwoParamNonexistence` |
| Section 4, Theorem 4 (`thm:135:nonex`) | `array135`, `isDistanceRegular_array135_false`, `not_exists_isDistanceRegular_array135` | `Papers.arxiv_1803_10797.Array135` |
| Section 5, Theorem 5 (`thm:234:nonex`) | `array234`, `isDistanceRegular_array234_false`, `not_exists_isDistanceRegular_array234` | `Papers.arxiv_1803_10797.Array234` |
| Section 6, Figure 1 (`fig:dp22`), Lemma 6 (`lem:5554:222`) & Theorem 7 (`thm:5554:nonex`) | `array5554`, `tripleIntersectionCount_one_one_one_le_one`, `isDistanceRegular_array5554_false`, `not_exists_isDistanceRegular_array5554` | `Papers.arxiv_1803_10797.Array5554` |
