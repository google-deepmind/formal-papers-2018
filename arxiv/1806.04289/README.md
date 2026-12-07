# Trees, Parking Functions, and Standard Monomials of Skeleton Ideals (`arXiv:1806.04289v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Anton Dochtermann and Westin King, *Trees,
parking functions, and standard monomials of skeleton ideals* (`arXiv:1806.04289v4`, *Australasian
Journal of Combinatorics* 81(1) (2021), pp. 126–151).

## Formalization Notes

The notes below record two minor boundary-condition and summation-index details clarified during
formalization of `Parking.tex` (`arXiv:1806.04289v4`).

### 1. Explicit $n \geq 2$ domain condition in Section 3 (Lemma 3.2, Theorem 3.7, Corollary 3.9, Theorem 3.12, and Corollary 3.15)

- **Source location**: Section 3 of `Parking.tex` (`arXiv:1806.04289v4`): Lemma 3.2, Theorem 3.7
  ("For any $n \geq 1$ and $2 \leq s \leq n$"), Corollary 3.9, Theorem 3.12, and Corollary 3.15
  (whose opening line writes "For any integer $n \geq 1$" before clarifying "where $n > 1$ is an
  integer and $k_1, k_2, \dots, k_{n-2}$ are nonnegative integers").
- **Note**: At $n = 1$, the codimension-one skeleton ideal $M_1^{(-1)}$ in $S = \mathbb{K}[x_1]$
  has no proper nonempty subset generators, so $M_1^{(-1)} = 0$ and the quotient
  $S / M_1^{(-1)} = \mathbb{K}[x_1]$ is infinite-dimensional rather than of dimension
  $2^0 + 0^0 = 2$. Likewise, the index tuple $(k_1, \dots, k_{n-2})$ in Corollary 3.15 has length
  $n - 2$ and requires $n \geq 2$, and the parameter range $2 \leq s \leq n$ in Theorem 3.7 is
  empty when $n = 1$.
- **Witness in Lean**: `Papers.arxiv_1806_04289.codimOneSkeletonIdeal_one_eq_bot` and
  `Papers.arxiv_1806_04289.not_finite_standardMonomialExponents_codimOneSkeletonIdeal_one` in
  [Examples.lean](Papers/arxiv_1806_04289/Examples.lean) prove that over any nontrivial commutative semiring `R`,
  `codimOneSkeletonIdeal R 1 = ⊥` and its set of standard monomials is infinite.
- **Formalized statements**: Lemma 3.2 (`isSphericalParkingFunction_iff_comp_sort`,
  `sphericalParkingEquivStandardMonomialDiff`), Theorem 3.7
  (`card_sphericalParkingFunctions_degreeOneCount*`), Corollary 3.9
  (`natCard_standardMonomialExponents_codimOneSkeletonIdeal`,
  `finrank_quotient_codimOneSkeletonIdeal`, `card_sphericalParkingFunctions`), Theorem 3.12
  (`card_sphericalParkingFunctions_degree_eq_surfaceInversions`), and Corollary 3.15
  (`sum_fallingChooseProduct_eq_pow`, `sum_benjaminJuhnke_eq_pow`) carry the explicit hypothesis
  `2 ≤ n`.

### 2. Upper summation limit in Proposition 3.6

- **Source location**: Section 3.2, Proposition 3.6 of `Parking.tex` (`arXiv:1806.04289v4`).
- **Note**: The displayed summation in Proposition 3.6 writes
  $(n - 1)^{n - 1} = \sum_{s=1}^{n-1} \binom{n}{s}(s - 1)(n - 1)^{n - s - 1}$, where stopping at
  $s = n - 1$ omits the $s = n$ term $\binom{n}{n}(n - 1)(n - 1)^{-1} = 1$ (which counts the
  unique uprooted star tree on $[n]$ rooted at $n$ of root degree $n - 1$). Including $s = n$
  restores $(n - 1)^{n - 1}$: for instance, at $n = 4$, summing $s = 1, 2, 3$ gives
  $0 + 18 + 8 = 26 \neq 27 = 3^3$, whereas summing $s = 1, 2, 3, 4$ gives $0 + 18 + 8 + 1 = 27$.
- **Witness in Lean**: `Papers.arxiv_1806_04289.prop_3_6_upper_limit_witness_four` in
  [Examples.lean](Papers/arxiv_1806_04289/Examples.lean) verifies both the $\mathbb{N}$ (`takacsForestCount`) and
  $\mathbb{Q}$ sums at $n = 4$ (`26` vs. `27`).
- **Formalized statement**: `Papers.arxiv_1806_04289.sum_choose_mul_takacsForestCount` and
  `Papers.arxiv_1806_04289.natCard_uprootedTrees` in [UprootedTrees.lean](Papers/arxiv_1806_04289/UprootedTrees.lean) sum
  over $1 \leq s \leq n$ (using `takacsForestCount` for exact $\mathbb{N}$ arithmetic at $s = n$,
  matching the rational formula via `takacsForestCount_cast_rat`).

## Source & Attribution

- **Title**: Trees, parking functions, and standard monomials of skeleton ideals
- **Author(s)**: Anton Dochtermann, Westin King
- **Venue**: *Australasian Journal of Combinatorics* 81(1) (2021), pp. 126–151
- **Copyright**: Copyright © 2018–2021 Anton Dochtermann and Westin King (retained under the Creative
  Commons license below).
- **Source**: [https://arxiv.org/abs/1806.04289](https://arxiv.org/abs/1806.04289)
  (`arXiv:1806.04289v4`, submitted 2018-06-11, updated 2021-08-26; LaTeX source `Parking.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is offered under CC BY 4.0 without warranties
  (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated
  formalization adapted from `arXiv:1806.04289v4`, translating its definitions, theorems, proofs,
  and examples into machine-checked Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Mathematical Scope & Theorem Correspondence

This formalization covers all 13 formalizable theorems, propositions, lemmas, and corollaries in
`Parking.tex` (`arXiv:1806.04289v4`), together with concrete verifications of Examples 1.2, 1.3,
2.3, 3.13, 4.1, and 5.1:

- **Canonical carriers**:
  - Monomial ideals $M_n$, $M_n^{(k)}$, and $M_n^{(n-2)}$ are constructed directly as ideals in
    `MvPolynomial (Fin n) R` over any commutative semiring `R` (and field `K`), with a canonical
    `R`-basis `standardMonomialBasis` for `MvPolynomial σ R ⧸ I` and `Module.finrank K` over any
    field `K`.
  - Symmetric-group orbits of $\operatorname{stan}_n^k$ use Mathlib's `MulAction.orbitRel.Quotient`
    for `Equiv.Perm (Fin n)`.
  - Spanning trees, rooted forests, uprooted trees, and rooted spanning TU-subgraphs are modeled
    directly on `SimpleGraph V` and `SimpleGraph (Fin n)`.
  - Reduced signless Laplacians `reducedSignlessLapMatrix G R r` are constructed directly as
    principal submatrices of `G.signlessLapMatrix R`.
- **Axiom profile**: Every theorem is proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

| Source Result | Lean Declaration(s) (`Papers.arxiv_1806_04289.*`) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 | `standardMonomialExponentsSkeletonEquivVectorParking`, `sum_skeletonWeightVector_le` | [Defs.lean](Papers/arxiv_1806_04289/Defs.lean) |
| Corollary 2.2 | `natCard_standardMonomialExponents_skeletonParkingIdeal`, `natCard_standardMonomialExponents_skeletonParkingIdeal_cast_rat`, `finrank_quotient_skeletonParkingIdeal`, `natCard_vectorParking_skeletonWeightVector`, `natCard_vectorParking_skeletonWeightVector_cast_rat` | [SkeletonFormula.lean](Papers/arxiv_1806_04289/SkeletonFormula.lean) |
| Theorem 2.4 | `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal`, `natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal_cast_rat`, `natCard_orbitQuotient_vectorParking_skeletonWeightVector`, `natCard_orbitQuotient_codimOneSkeletonIdeal` | [Orbits.lean](Papers/arxiv_1806_04289/Orbits.lean) |
| Lemma 3.2 | `isSphericalParkingFunction_iff_comp_sort`, `sphericalParkingEquivStandardMonomialDiff` | [Defs.lean](Papers/arxiv_1806_04289/Defs.lean) |
| Lemma 3.5 (Algorithm 2) | `bfsBurnGraph`, `bfsBurnGraph_isTree_iff`, `bfsBurnEquiv`, `bfsBurnGraph_adj_zero_iff` | [BfsBurning.lean](Papers/arxiv_1806_04289/BfsBurning.lean) |
| Proposition 3.6 | `natCard_uprootedTrees_rootDegree`, `sum_choose_mul_takacsForestCount`, `natCard_uprootedTrees` | [UprootedTrees.lean](Papers/arxiv_1806_04289/UprootedTrees.lean) |
| Theorem 3.7 | `sphericalBfsUprootedEquiv`, `sphericalBfsUprootedEquiv_rootDegree`, `card_sphericalParkingFunctions_degreeOneCount_eq_uprooted`, `card_sphericalParkingFunctions_degreeOneCount`, `card_sphericalParkingFunctions_degreeOneCount_of_lt`, `card_sphericalParkingFunctions_degreeOneCount_cast_rat` | [RootDegree.lean](Papers/arxiv_1806_04289/RootDegree.lean) |
| Corollary 3.9 | `natCard_standardMonomialExponents_codimOneSkeletonIdeal`, `finrank_quotient_codimOneSkeletonIdeal`, `card_sphericalParkingFunctions`, `sum_yan_skeleton_sub_two_eq`, `sum_yan_skeleton_sub_two_cast_rat` | [MainTheorem.lean](Papers/arxiv_1806_04289/MainTheorem.lean), [SkeletonFormula.lean](Papers/arxiv_1806_04289/SkeletonFormula.lean) |
| Theorem 3.12 (Algorithm 1) | `dfsBurnGraph`, `dfsBurnInv`, `dfsBurnEquiv`, `sum_dfsBurnInv_add_surfaceInversionCount`, `sphericalDfsUprootedEquiv`, `sphericalDfsUprootedEquiv_degree_add_inversions`, `card_sphericalParkingFunctions_degree_eq_surfaceInversions`, `card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions` | [DfsBurning.lean](Papers/arxiv_1806_04289/DfsBurning.lean), [Inversions.lean](Papers/arxiv_1806_04289/Inversions.lean) |
| Corollary 3.15 (Eqs. (2)–(3)) | `sum_fallingChooseProduct_eq_pow`, `card_subdiagonalCountTuples`, `sum_benjaminJuhnke_eq_pow`, `benjaminJuhnkeTerm_cast_rat` | [Identities.lean](Papers/arxiv_1806_04289/Identities.lean) |
| Proposition 4.2 | `natCard_standardMonomialExponents_oneSkeleton`, `finrank_quotient_oneSkeleton` | [SignlessLaplacian.lean](Papers/arxiv_1806_04289/SignlessLaplacian.lean) |
| Definition 4.3 & Proposition 4.4 | `reducedSignlessLapMatrix`, `reducedSignlessLapMatrixFin`, `det_reducedSignlessLapMatrix_top`, `natCard_standardMonomialExponents_oneSkeleton_eq_det_reducedSignlessLapMatrix`, `finrank_quotient_oneSkeleton_eq_det_reducedSignlessLapMatrix` | [SignlessLaplacian.lean](Papers/arxiv_1806_04289/SignlessLaplacian.lean) |
| Proposition 4.5 (Bapat, Thm. 7.8) | `IsOddUnicyclic`, `IsRootedSpanningTUSubgraph`, `numUnicyclicComponents`, `spanningTUSubgraphs`, `det_reducedSignlessLapMatrix_eq_sum_tuSubgraphs` | [SignlessLaplacian.lean](Papers/arxiv_1806_04289/SignlessLaplacian.lean), [TuSubgraphs.lean](Papers/arxiv_1806_04289/TuSubgraphs.lean), [BapatTheorem.lean](Papers/arxiv_1806_04289/BapatTheorem.lean) |

## Module Structure

All modules live under namespace `Papers.arxiv_1806_04289`.

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_1806_04289.Defs`](Papers/arxiv_1806_04289/Defs.lean) | Sections 1, 2, 3 (Eq. (1), Def. 1.1, Lem. 2.1, Def. 3.1, Lem. 3.2) | Monomial-ideal standard monomial `R`-basis, `parkingFunctionIdeal`, `skeletonParkingIdeal`, `codimOneSkeletonIdeal`, `IsSphericalParkingFunction`, `sphericalDegree`, `IsVectorParkingFunction`, and Lemma 2.1 & Lemma 3.2 bijections. |
| [`Papers.arxiv_1806_04289.UprootedTrees`](Papers/arxiv_1806_04289/UprootedTrees.lean) | Section 3 (Prop. 3.6, Def. 3.11) | Takács's forest formula, `takacsForestCount`, uprooted trees `IsUprootedTree`, root-degree & total enumeration `(n - 1)^(n - 1)` (Proposition 3.6), and surface inversions `surfaceInversionCount`. |
| [`Papers.arxiv_1806_04289.MainTheorem`](Papers/arxiv_1806_04289/MainTheorem.lean) | Section 3.2 (Cor. 3.9) | Raised-coordinate recursion `sphericalRaisedCount`, identification with `takacsForestCount`, and Corollary 3.9 (`card_sphericalParkingFunctions`, `natCard_standardMonomialExponents_codimOneSkeletonIdeal`, `finrank_quotient_codimOneSkeletonIdeal`). |
| [`Papers.arxiv_1806_04289.Identities`](Papers/arxiv_1806_04289/Identities.lean) | Section 3.4 (Cor. 3.15, Eqs. (2)–(3)) | Subdiagonal count tuples `subdiagonalCountTuples`, Catalan count `card_subdiagonalCountTuples`, Corollary 3.15 (`sum_fallingChooseProduct_eq_pow`), and Benjamin–Juhnke identity (`sum_benjaminJuhnke_eq_pow`, Equation (3)). |
| [`Papers.arxiv_1806_04289.SkeletonFormula`](Papers/arxiv_1806_04289/SkeletonFormula.lean) | Sections 2 & 3.2 (Cor. 2.2, Cor. 3.9) | Raney circular-shift enumeration, Corollary 2.2 (Yan's formula for `stan_n^k` and `PF(u_{n,k})`), and its `k = n - 2` reduction. |
| [`Papers.arxiv_1806_04289.Orbits`](Papers/arxiv_1806_04289/Orbits.lean) | Section 2.1 (Thm. 2.4) | Cycle-lemma enumeration of monotone parking functions by zero count (`Nat.catalanTriangle`), orbit decomposition, Theorem 2.4 (`S_n`-orbits of `stan_n^k`), and `k = n - 2` Catalan sum `C_n + C_{n-1}`. |
| [`Papers.arxiv_1806_04289.BfsBurning`](Papers/arxiv_1806_04289/BfsBurning.lean) | Section 3.1 (Alg. 2, Lem. 3.5) | Algorithm 2 (BFS-burning on `K_{n+1}`), tree characterization, inverse `bfsBurnInv`, bijection `bfsBurnEquiv` (Lemma 3.5), and root-neighbor characterization. |
| [`Papers.arxiv_1806_04289.RootDegree`](Papers/arxiv_1806_04289/RootDegree.lean) | Section 3.2 (Thm. 3.7) | Prime-parking deletion bijection `sphericalEquivLastOneParking`, BFS-burning bijection `sphericalBfsUprootedEquiv` onto uprooted trees, and Theorem 3.7 (`O(n, s)`). |
| [`Papers.arxiv_1806_04289.DfsBurning`](Papers/arxiv_1806_04289/DfsBurning.lean) | Sections 3.1 & 3.3 (Alg. 1) | Algorithm 1 (DFS-burning on `K_{m+1}`), wet-edge inverse `dfsBurnInv`, parking-function validity, and Perkinson–Yang–Yu Theorem 3 (`sum_dfsBurnInv_add_surfaceInversionCount`). |
| [`Papers.arxiv_1806_04289.Inversions`](Papers/arxiv_1806_04289/Inversions.lean) | Sections 3.1 & 3.3 (Alg. 1, Thm. 3.12) | Full DFS-burning simulation and bijection `dfsBurnEquiv`, `sphericalDfsUprootedEquiv`, and Theorem 3.12 (`D(n, d)` equals uprooted trees with `C(n, 2) - d + 1` surface inversions). |
| [`Papers.arxiv_1806_04289.SignlessLaplacian`](Papers/arxiv_1806_04289/SignlessLaplacian.lean) | Section 4 (Prop. 4.2, Def. 4.3, Prop. 4.4, Prop. 4.5 defs) | Proposition 4.2 (`|stan_n^1| = (2n - 1)(n - 1)^{n-1}`), reduced signless Laplacian `reducedSignlessLapMatrix`, Proposition 4.4 (`det Q̃(K_{n+1})`), and rooted spanning TU-subgraph definitions. |
| [`Papers.arxiv_1806_04289.TuSubgraphs`](Papers/arxiv_1806_04289/TuSubgraphs.lean) | Section 4 (Prop. 4.5 helpers) | Cycle incidence matrix determinant (`4` for odd cycles, `0` for even), TU-subgraph edge count, leaf-deletion invariance, and 2-regular component cycle decomposition. |
| [`Papers.arxiv_1806_04289.BapatTheorem`](Papers/arxiv_1806_04289/BapatTheorem.lean) | Section 4 (Prop. 4.5, Bapat Thm. 7.8) | Cauchy–Binet expansion of `det Q̃(G)` and complete proof of Proposition 4.5 (`det_reducedSignlessLapMatrix_eq_sum_tuSubgraphs`) for every finite simple graph `G` and root `r`. |
| [`Papers.arxiv_1806_04289.Examples`](Papers/arxiv_1806_04289/Examples.lean) | Sections 1–5 (Exs. 1.2, 1.3, 2.3, 3.13, 4.1, 5.1) | Boundary witnesses (`n = 1` and Proposition 3.6 upper limit) and concrete verifications of Examples 1.2, 1.3, 2.3, 3.13, 4.1, and 5.1. |
