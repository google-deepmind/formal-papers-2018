# Stable Cluster Variables (`arXiv:1810.03699v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`), developed in `namespace Papers.arxiv_1810_03699` across `Papers/arxiv_1810_03699/*.lean`.

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`, compiled TeX in `stable_cluster_variables_arxiv.tex`), together with compiling counterexample witnesses and the corresponding amended statements proved in `namespace Papers.arxiv_1810_03699` under standard Lean axioms.

### 1. Section 2.1 (`line 98`): Exchange Relation Formula

- **Compiled source**: `stable_cluster_variables_arxiv.tex`, Section 2.1, `line 98`:
  $$\ell_k' \ell_k = \prod_{j : B_{jk} > 0} B_{jk} \ell_j + \prod_{j : B_{kj} > 0} B_{kj} \ell_j$$
- **Note**: The displayed formula multiplies each adjacent label $\ell_j$ by the scalar integer $B_{jk}$ (respectively $B_{kj}$) rather than raising $\ell_j$ to the power $B_{jk}$ (respectively $B_{kj}$). Step 1 of the algorithmic description immediately below (`line 102`) gives the standard exponentiated product $\prod_{\text{incoming } v_j \to v_k} \ell_j + \prod_{\text{outgoing } v_k \to v_j} \ell_j$, which is the exchange rule used throughout Sections 3–5.
- **Counterexample witness (`FramedSeed.lean`)**:
  - `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker` and `Papers.arxiv_1810_03699.linearCoeffExchangeFormula_ne_mutate_kronecker_rat` evaluate `linearCoeffExchangeFormula` on the initial framed Kronecker quiver seed `initialFramedSeed kroneckerQuiverMatrix` at mutable vertex `Sum.inl 0` (where $B_{1,0} = 2$), obtaining `frozenY 0 + 2`, whereas Fomin–Zelevinsky mutation produces `frozenY 0 + 1`.
- **Amended formalization (`Defs.lean`)**:
  - `Papers.arxiv_1810_03699.mutateMultigraphLabels_eq_clusterTupleMutation` proves equivalence between the four-step multigraph mutation algorithm (`lines 101–106`) and `TauCeti.clusterTupleMutation` using exponentiated products.

### 2. Section 3 (Figure 3, `lines 238–239`): Polynomial Entries $F_3$ and $F_4$

- **Compiled source**: `stable_cluster_variables_arxiv.tex`, Section 3, Figure 3 (`lines 238–239`):
  - Row `k = 3` (`line 238`) prints $F_3 = y_0^2 y_1^2 + 2 y_0^3 y_1 + y_0^3 + 2 y_0^2 y_1 + 3 y_0^2 + 3 y_0 + 1$.
  - Row `k = 4` (`line 239`) prints $F_4 = \ldots + 6 y_0^2 y_1 + 4 y_0^3 + 3 y_0^2 y_1 + 6 y_0^2 + 4 y_0 + 1$.
- **Note**:
  - In $F_3$, the leading monomial $y_0^3 y_1^2$ is printed with exponent $2$ on $y_0$ as $y_0^2 y_1^2$ (under $C_3^{-1} = \begin{bmatrix} 3 & -4 \\ 2 & -3 \end{bmatrix}$, the true term $y_0^3 y_1^2$ transforms to $y_0$ in $\tilde{F}_3$, whereas $y_0^3$ transforms to $y_0^9 y_1^6$, and the misprinted $y_0^2 y_1^2$ would yield negative exponents $y_0^{-2} y_1^{-2}$).
  - In $F_4$, the term $6 y_0^3 y_1$ is printed as $6 y_0^2 y_1$, duplicating $y_0^2 y_1$ alongside $3 y_0^2 y_1$.
- **Counterexample witnesses (`Kronecker.lean`)**:
  - `Papers.arxiv_1810_03699.table1_k3_erratum_witness` proves `(kroneckerFPoly R 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 2) = 0` while the `y₀^3 y₁^2` coefficient is `1`.
  - `Papers.arxiv_1810_03699.table1_k4_erratum_witness` proves `(kroneckerFPoly R 4).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 3` while the `y₀^3 y₁` coefficient is `6`.
- **Amended expansions (`Kronecker.lean`)**:
  - `Papers.arxiv_1810_03699.kroneckerFPoly_three` and `Papers.arxiv_1810_03699.kroneckerFPoly_four` prove the exact expanded polynomials for $F_3$ and $F_4$.

### 3. Sections 3, 4, and 5 (`lines 264–281, 368–373, 455–458, 511–519, 687–689, 842–845, 901, 926–947, 1029–1031, 1104–1107`): Parity Fluctuation Under Literal $C_k^{-1}$

- **Compiled source**: `stable_cluster_variables_arxiv.tex`:
  - Section 3 (`lines 264–281`, Theorem 3.9 `lines 368–373`, Proposition 3.14 `lines 455–458`);
  - Section 4 (`lines 511–519` Lemma 4.1, Theorem 4.6 `lines 687–689`, Proposition 4.11 `lines 842–845`);
  - Section 5 (`lines 901, 926–947`, Theorem 5.3 `lines 1029–1031`, Proposition 5.5 `lines 1104–1107`).
- **Note**: Although the surrounding prose notes that variables swap by step parity and selects the odd-step form of $C_k^{-1}$, Lemma 4.1 (`line 514`) states $C_k = C_k^{-1} = \begin{bmatrix} k & -(k+1) \\ k-1 & -k \end{bmatrix}$ without restricting $k$ to be odd, and Theorems 3.9, 4.6, 5.3 and Propositions 3.14, 4.11, 5.5 write $\lim_{k \to \infty} \tilde{F}_k$ without encoding the odd-step restriction or uniform matrix convention. Under the literal inverse $C$-matrices defined in Section 2.3 (`kroneckerCMatrixInv k`, `f0CMatrixInv (2 * m)`), even-step transformations permute variables (`Equiv.swap 0 1` for Kronecker and Conifold; `f0ParitySwap` swapping `0 ↔ 2` and `1 ↔ 3` on $k = 4q$ vs. $k = 4q + 2$ for the even-indexed $F_0$ variables), so the un-subsequenced sequences diverge coefficientwise.
- **Counterexample witnesses (`Kronecker.lean`, `Conifold.lean`, `F0Quiver.lean`)**:
  - `Papers.arxiv_1810_03699.not_tendstoCoeffwise_kroneckerCMatrixInv` and `not_tendstoCoeffwise_kroneckerCMatrixInv_succ` (Kronecker, at $y_0^1$).
  - `Papers.arxiv_1810_03699.not_tendstoCoeffwise_conifoldCMatrixInv` and `not_tendstoCoeffwise_conifoldCMatrixInv_succ` (Conifold, at $y_0^1$).
  - `Papers.arxiv_1810_03699.not_tendstoCoeffwise_f0CMatrixInv_even` (even-indexed $F_0$ sequence under literal $C_{2m}^{-1}$, at $y_1^1$).
- **Amended formalizations (`Kronecker.lean`, `Conifold.lean`, `F0Quiver.lean`)**:
  - **Uniform odd-convention matrices (`oddCMatrix`, `f0EvenOddCMatrix`)**: full-sequence stabilization in `tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly`, `tendstoCoeffwise_oddCMatrix_kroneckerFPoly_limitS`, `tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT`, and `tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit`.
  - **Exact parity-split convergence under literal $C_k^{-1}$**: odd-subsequence convergence to the unswapped limit (`tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_odd`, `tendstoCoeffwise_kroneckerCMatrixInv_odd_conifoldFPoly_limitT`, `tendstoCoeffwise_f0CMatrixInv_even_odd_limit`) and even-subsequence convergence to the variable-swapped limit (`tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_even`, `tendstoCoeffwise_kroneckerCMatrixInv_even_conifoldFPoly_limitT`, `tendstoCoeffwise_f0CMatrixInv_even_even_limit`).

### 4. Sections 3.3 and 4.3 (`lines 426, 833–834`): Remaining White vs. Black Stone Equality on General Infinite Partitions

- **Compiled source**: `stable_cluster_variables_arxiv.tex`:
  - Section 3.3 (`line 426`, within the definitions for general partitions of $R_\infty$): states that for a partition $P$ of $R_\infty$, *"the number of non-removed white stones or black stones is actually the same"*.
  - Section 4.3 (`lines 833–834`, within the definitions for general partitions of $AD_\infty$): writes for any partition $P$ of $AD_\infty$ that $x(P) = \sum_{\text{altered } r} (\#\text{non-removed white stones in } r) = \sum_{\text{altered } r} (\#\text{non-removed black stones in } r)$.
- **Note**: Downward stability guarantees only that every remaining white stone lies on top of remaining black stones (`remainingWhite ≤ remainingBlack`). A black stone whose two supporting white stones have both been removed may remain unremoved ("exposed"), in which case strictly more black stones than white stones remain. Equality of remaining white and black stone counts in `InfRowPyramidPartition` and across altered rows in `InfAztecPyramidPartition` holds **if and only if** the partition is simple (so no exposed black stones remain).
- **Counterexample witnesses (`InfiniteRowPyramid.lean`, `InfiniteAztecPyramid.lean`)**:
  - `Papers.arxiv_1810_03699.nonSimpleInfRowExposed` and `nonSimpleInfRowExposed_properties`: removes all white stones and all black stones except `(false, 0)`, yielding a valid non-simple partition of $R_\infty$ with `remainingWhite = 0 ≠ 1 = remainingBlack`.
  - `Papers.arxiv_1810_03699.nonSimpleInfAztecExposed` and `nonSimpleInfAztecExposed_properties`: alters only the top row `⟨0, 0⟩` via `nonSimpleInfRowExposed`, yielding a valid non-simple partition of $AD_\infty$ with `remainingWhiteInAltered = 0 ≠ 1 = remainingBlackInAltered`.
- **Amended characterizations (`InfiniteRowPyramid.lean`, `InfiniteAztecPyramid.lean`)**:
  - `Papers.arxiv_1810_03699.InfRowPyramidPartition.remainingWhite_eq_remainingBlack_iff` (`P.remainingWhite = P.remainingBlack ↔ P.IsSimple`).
  - `Papers.arxiv_1810_03699.InfAztecPyramidPartition.remainingWhiteInAltered_eq_remainingBlackInAltered_iff` (`P.remainingWhiteInAltered = P.remainingBlackInAltered ↔ P.IsSimple`) and `InfAztecPyramidPartition.remaining_eq_of_isSimple` (establishing white/black and yellow/blue count equality for simple partitions of $AD_\infty$ and $AD_\infty^{(4)}$).

## Source & Attribution

- **Title**: *Stable Cluster Variables*
- **Author(s)**: Grace Zhang
- **Copyright**: Copyright © 2018 Grace Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1810.03699 (`arXiv:1810.03699v1`, math.CO, 2018-10-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1810_03699/*.lean` and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, constructions, statements, and proofs from the preprint into Lean 4. No endorsement by or affiliation with Grace Zhang is implied.

## Scope

- All results in `Papers.arxiv_1810_03699` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- The formalization covers all compiled mathematical definitions, constructions, lemmas, propositions, theorems, remarks, and worked examples in Sections 2–5 of `stable_cluster_variables_arxiv.tex` (`lines 82–1112`). Section 6 (`lines 1113–1128`, "Open Questions" and "Acknowledgments") poses open research problems and acknowledgments rather than mathematical claims.
- Statement discrepancies identified against the paper's standing conventions are documented in [Formalization Notes](#formalization-notes), accompanied by compiling counterexample witnesses on the intended mathematical objects together with sharp amended theorems.

## Module Map

### Paper Modules (`namespace Papers.arxiv_1810_03699`)

| Module | Source Scope | Main Mathematical Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1810_03699/Defs.lean) | Sec. 2.1, Sec. 4 (`lines 86–108, 486`) | `IsSkewSymmetric`, 4-step quiver multigraph mutation bijection, `MultigraphSeed` with mutable 2-cycles |
| [`FramedSeed.lean`](Papers/arxiv_1810_03699/FramedSeed.lean) | Sec. 2.1–2.3, Sec. 4 (`lines 98, 110–120`) | `CoeffField`, framed quiver seeds, $F$-variables, $C$-matrices, Sec. 2.1 exchange-formula discrepancy witness |
| [`Transform.lean`](Papers/arxiv_1810_03699/Transform.lean) | Sec. 2.3, Sec. 3–5 (`lines 122–128`) | $C$-matrix monomial/Laurent/polynomial transformation, `TendstoCoeffwise` in `MvPowerSeries`, `partitionGenSeries` |
| [`InfiniteRowPyramid.lean`](Papers/arxiv_1810_03699/InfiniteRowPyramid.lean) | Sec. 3.3 (`lines 398–458`) | Two-ended infinite row pyramid `InfRowPyramidPartition` ($R_\infty$), `simpleEquiv`, limit series `kroneckerLimitS` ($S$), Example 3.12, `line 426` witness |
| [`InfiniteAztecPyramid.lean`](Papers/arxiv_1810_03699/InfiniteAztecPyramid.lean) | Sec. 4.3, Sec. 5.2 (`lines 766–861, 1036–1101`) | Infinite Aztec pyramids `InfAztecPyramidPartition` ($AD_\infty$, $AD_\infty^{(4)}$), parity-refined heights/counts, `topRowSimpleEquiv`, `lines 833–834` witness |
| [`InfinitePyramids.lean`](Papers/arxiv_1810_03699/InfinitePyramids.lean) | Sec. 4.3, Sec. 5.2 (`lines 766–861, 1104–1111`) | Truncation equivalence `truncEquiv`, `conifoldLimitT` ($T$), `f0LimitSeries`, `rename_f0LimitSeries`, Remarks 4.12–4.13 embedding of `1 + kroneckerLimitS` |
| [`Kronecker.lean`](Papers/arxiv_1810_03699/Kronecker.lean) | Sec. 3 (`lines 129–462`) | Alternating Kronecker $C$-matrices, `kroneckerFPoly` / `kroneckerFVar` identity (Prop. 3.5), Prop. 3.6 rational formula, Thm. 3.9, Prop. 3.14, Figure 3 & parity witnesses |
| [`Conifold.lean`](Papers/arxiv_1810_03699/Conifold.lean) | Sec. 4 (`lines 464–862`) | 2-cycle Conifold quiver evolution, Lemma 4.1, EKLP 2-color Thm. 4.5, Thm. 4.6, Prop. 4.11, explicit step bijection `conifoldStepFiberEquiv` ($\phi$), Examples 4.4 & 4.7 |
| [`F0Quiver.lean`](Papers/arxiv_1810_03699/F0Quiver.lean) | Sec. 5 (`lines 863–1112`) | $F_0$ period-4 blocks and `modFourMutSeq`, EKLP 4-color Thm. 5.2, Thm. 5.3, Prop. 5.5, parity-fork witness, folding `f0Fold` to `conifoldFPoly` and `conifoldLimitT` |

### Supporting Upstream Modules Reused

- **Cluster algebras**: `PaperLib.Algebra.ClusterAlgebra.Seed` and `PaperLib.Algebra.ClusterAlgebra.Subalgebra` (`TauCeti.ClusterSeed`, `TauCeti.matrixMutation`, `TauCeti.clusterTupleMutation`, `TauCeti.ClusterSeed.clusterVariables`, `TauCeti.ClusterSeed.clusterAlgebra`).
- **Pyramid partitions and EKLP octahedron recurrences**: `PaperLib.Combinatorics.BoardTiling.AztecDiamond.{RowPyramid, RowGeneratingFunction, Pyramid, PyramidStatistics, SchroederSequence, HankelRecurrence, SchroederNetwork, SchroederColumnProfile, OctahedronRecurrence}` (`RowPyramidPartition`, `AztecPyramidPartition`, `aztecGenFun2`, `aztecGenFun4`, `aztecGenFun4_fold`, `aztecGenFun2_octahedron`, `aztecGenFun4_octahedron`).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:1810.03699v1`) | Lean Declarations (`Papers.arxiv_1810_03699.*`) |
|:--- |:--- |
| Sec. 2.1: Quiver mutation & 4-step algorithm (`lines 86–108`) | `IsSkewSymmetric`, `matrixMutation_refl_apply_piecewise`, `quiverMultigraphEquivSkewSymmetric`, `signedAdjacency_mutateQuiverMultigraph`, `mutateMultigraphLabels_eq_clusterTupleMutation` |
| Sec. 2.2: Framed quivers, $F$-polynomials (`lines 110–115`) | `framedQuiverMatrix`, `initialFramedSeed`, `framedSeedAt`, `framedFVar`, `framedFVar_mem_clusterAlgebra` |
| Sec. 2.3: $C$-matrices & transformation (`lines 116–128`) | `framedCMatrixAt`, `transformExp`, `laurentMatrixTransform`, `polyMatrixTransform`, `coeff_polyMatrixTransform` |
| Sec. 3.1–3.2: Kronecker recurrence, Lemma 3.1, Prop. 3.5 (`lines 129–336`) | `framedQuiverMatrixAt_kronecker`, `framedCMatrixAt_kronecker`, `polyToCoeffField_kroneckerFPoly`, `kroneckerFVar_mul_sub_two_eq`, `exampleRowPyramid34_properties` |
| Sec. 3: Figure 3 (`lines 229–245`) | `kroneckerFPoly_two`, `kroneckerFPoly_three`, `kroneckerFPoly_four`, `polyMatrixTransform_kronecker_{one,two,three}`, `table1_k3_erratum_witness`, `table1_k4_erratum_witness` |
| Sec. 3.2: Prop. 3.6 & Theorem 3.9 (`lines 342–392`) | `algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly`, `kroneckerExplicitSeries`, `tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly`, `exampleRowPyramid38_properties` |
| Sec. 3.3: $R_\infty$, Def. 3.13, Prop. 3.14 (`lines 398–458`) | `InfRowPyramidPartition`, `InfRowPyramidPartition.simpleEquiv`, `exampleInfRow12_weight`, `kroneckerLimitS`, `tendstoCoeffwise_oddCMatrix_kroneckerFPoly_limitS` |
| Sec. 4: Conifold multigraph & Lemma 4.1 (`lines 464–519`) | `MultigraphSeed`, `mutateMultigraphWithTwoCycles`, `framedMultigraphEdgesAt_conifold`, `framedMultigraphCMatrixAt_conifold`, `polyMatrixTransform_conifold_{one,two,three}` |
| Sec. 4.1: EKLP 2-color Theorem 4.5, Example 4.4 (`lines 525–628`) | `ad2_stone_counts`, `ad3_stone_counts`, `polyToCoeffField_conifoldFPoly`, `conifoldFVar_mul_sub_two_eq`, `exampleConifold45_properties` |
| Sec. 4.2: Theorem 4.6, step map $\phi$, Example 4.7 (`lines 687–762`) | `tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT`, `conifoldStep`, `conifoldStep_stats`, `conifoldStepFiberEquiv`, `exampleConifold49_properties`, `conifoldStep_exampleConifold49` |
| Sec. 4.3: $AD_\infty$, Def. 4.10, Prop. 4.11, Remarks 4.12–4.13 (`lines 766–861`) | `InfAztecPyramidPartition`, `InfAztecPyramidPartition.truncEquiv`, `conifoldLimitT`, `heightZero_partitionGenSeries_eq_one_add_kroneckerLimitS`, `coeff_one_add_kroneckerLimitS_le_conifoldLimitT` |
| Sec. 5.1: $F_0$ quiver, $C$-matrices, EKLP Theorem 5.2 (`lines 863–1026`) | `f0QuiverMatrix`, `modFourMutSeq`, `framedQuiverMatrixAt_f0`, `framedCMatrixAt_f0`, `polyToCoeffField_f0FPoly`, `polyToCoeffField_f0OddFPoly`, `polyMatrixTransform_f0_{one,two,three,four}` |
| Sec. 5.2: Theorem 5.3, Prop. 5.5, Conifold folding (`lines 949, 1029–1111`) | `f0LimitSeries`, `tendstoCoeffwise_f0EvenOddCMatrix_f0FPoly_limit`, `f0Fold`, `rename_f0FPoly_eq_conifoldFPoly`, `rename_polyMatrixTransform_f0EvenOddCMatrix_conifold`, `rename_f0LimitSeries_eq`, `tendstoCoeffwise_folded_f0EvenOddCMatrix_conifoldLimitT` |
