# Minimum Supports of Functions on the Hamming Graphs with Spectral Constraints

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Alexandr Valyuzhenich, Konstantin Vorob'ev
- **Source**: `arXiv:1807.09139v3` (submitted `2018-07-24`, updated `2021-11-25`; DOI `10.1016/j.disc.2019.01.015`; LaTeX source `MSV2.tex`, 614 lines)
- **Lean module root**: `Papers.arxiv_1807_09139` (`Constructions`, `Reduction`, `SmallRangeBase`, `SmallRange`, `LargeRange`, `Examples`)

## Source & Attribution

- **Title**: *Minimum supports of functions on the Hamming graphs with spectral constraints*
- **Author(s)**: Alexandr Valyuzhenich, Konstantin Vorob'ev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1807.09139 (`arXiv:1807.09139v3`, submitted `2018-07-24`, updated `2021-11-25`); DOI: https://doi.org/10.1016/j.disc.2019.01.015; Published in *Discrete Mathematics* (math.CO, DOI 10.1016/j.disc.2019.01.015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record three minor statement adjustments made during formalization of Alexandr Valyuzhenich and Konstantin Vorob'ev, *Minimum supports of functions on the Hamming graphs with spectral constraints* (`arXiv:1807.09139v3`, submitted `2018-07-24`, updated `2021-11-25`, DOI `10.1016/j.disc.2019.01.015`, LaTeX source `MSV2.tex`). All three reflect the authors' intended statements and match the paper's proofs.

---

### 1. Nonzero scalar condition in $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$ (Section 3, Lemma 2)

- **Source location**: Section 3, definitions of $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$ (`MSV2.tex`, lines 171 and 173) and Lemma 2 (`MSV2.tex`, lines 174–183) in `arXiv:1807.09139v3`.
- **Source statement**: Lines 171 and 173 define $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$ as scalar multiples $c \cdot \prod \cdots$ *"where $c$ is a constant"*, without explicitly writing $c \ne 0$, and Lemma 2 states that $|f| = 2^i (q - 1)^i q^{n - i - j}$ for $f \in F_1(n, q, i, j)$ ($i + j \le n$) and $|f| = 2^i (q - 1)^{n - j}$ for $f \in F_2(n, q, i, j)$ ($i + j > n$).
- **Note**: Allowing $c = 0$ would place the identically zero function in $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$ with support cardinality $|0| = 0$, contradicting both support formulas whenever $q \ge 2$ (where $2^i (q - 1)^i q^{n - i - j} > 0$ and $2^i (q - 1)^{n - j} > 0$), as well as the nonzero extremal characterizations in Theorem 1 and Theorem 3.
- **Lean witness** (`Examples.lean`):
  - `Papers.arxiv_1807_09139.constructions_literal_c_zero_counterexample`: for any $q \ge 2$ and $i \le j$, taking $c = 0$ in either product expression gives the zero function in $U_{[i, j]}(n, q)$ with support $0$, violating both Lemma 2 formulas.
- **Formalization** (`Constructions.lean`):
  - `Papers.arxiv_1807_09139.funcClassF1` and `Papers.arxiv_1807_09139.funcClassF2` require `c ≠ 0`, under which Lemma 2 (`constructions_of_eigenfunctions`, `constructions_of_eigenfunctions_one`, `constructions_of_eigenfunctions_two`) and the characterizations in Theorem 1, Corollary 2, Theorem 3, and Corollary 3 hold as stated.

---

### 2. Codomain dimension index and alphabet-size guard in Lemma 5 (Section 4)

- **Source location**: Section 4, Lemma 5 (`MSV2.tex`, line 232; proof at line 235) in `arXiv:1807.09139v3`.
- **Source statement**: For $f : \Sigma_q^n \to \mathbb{R}$ with $f \in U_{[i, j]}(n, q)$, $r \in \{1, 2, \ldots, n\}$, and $m \in \Sigma_q$, assuming $f_k^r \equiv 0$ for all $k \in \Sigma_q \setminus \{m\}$, line 232 prints the conclusion *"then $f_m^r \in U_{[i, j - 1]}(n, q)$."*
- **Note**: Because $f_m^r$ is a coordinate slice of a function on $\Sigma_q^n$ obtained by fixing coordinate $r$ to $m$, its domain is $\Sigma_q^{n - 1}$ (`Fin (n - 1) → Fin q`, or `Fin n → Fin q` when $f$ is defined on `Fin (n + 1) → Fin q`), and the intended ambient space is $U_{[i, j - 1]}(n - 1, q)$ rather than $U_{[i, j - 1]}(n, q)$. The paper's own proof at line 235 (and all downstream applications in `MSV2.tex` at lines 314, 339, 380, 391, and 416) applies Lemma 4(1) and Lemma 4(2) in dimension $n - 1$ to conclude $f_m^r \in U_{[i, j - 1]}(n - 1, q)$. In addition, the proof at line 235 chooses $k \in \Sigma_q$ with $k \ne m$, which implicitly requires $q \ge 2$; at $q = 1$, the off-slice vanishing hypothesis holds vacuously while the constant function $f \equiv 1 \in U_{[0, 0]}(1, 1)$ has slice $f_0^1 \equiv 1 \notin U_{[0, -1]}(0, 1) = \{0\}$. For $q \ge 2$ and any nontrivial slice $f_m^r$, the vertex sets $\Sigma_q^{n - 1}$ and $\Sigma_q^n$ have distinct cardinalities ($q^{n - 1} \ne q^n$), the $i$-th Hamming eigenvalues differ ($\lambda_i(n - 1, q) \ne \lambda_i(n, q)$), and $f$ itself need not belong to $U_{[i, j - 1]}(n, q)$.
- **Lean witness** (`Reduction.lean`):
  - `Papers.arxiv_1807_09139.reduction_3_literal_counterexample`: for $n = 2$ (written `n + 1 = 2`), $q = 3$, $i = 1$, $j = 2$, $r = 1$, $m = 2$, and $f = a_2(0, 1) \cdot a_4(2) : \Sigma_3^2 \to \mathbb{R}$, proves $f \in U_{[1, 2]}(2, 3)$, $f_k^1 = 0$ for all $k \ne 2$, and $f_2^1 = a_2(0, 1) \ne 0$, while $f_2^1 \in U_{[1, 1]}(1, 3)$, $|\Sigma_3^1| = 3 \ne 9 = |\Sigma_3^2|$, $\lambda_1(1, 3) \ne \lambda_1(2, 3)$, and $f \notin U_{[1, 1]}(2, 3)$.
- **Amended theorem** (`Reduction.lean`):
  - `Papers.arxiv_1807_09139.lemma_reduction_3`: for `2 ≤ q`, `f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j`, `r : Fin (n + 1)`, and `m : Fin q` with `∀ k ≠ m, SimpleGraph.uniformHammingSlice f r k = 0`, proves `SimpleGraph.uniformHammingSlice f r m ∈ SimpleGraph.uniformHammingEigenspaceSum n q i (j - 1)`.

---

### 3. Alphabet-size guard in Lemma 6 (Section 4)

- **Source location**: Section 4, Lemma 6 (`MSV2.tex`, line 240; proof at line 243) in `arXiv:1807.09139v3`.
- **Source statement**: For $f : \Sigma_q^n \to \mathbb{R}$ and $r \in \{1, 2, \ldots, n\}$ with $f_0^r = f_1^r = \cdots = f_{q-2}^r$, Lemma 6 states $|f| \ge (q - 2)|f_0^r| + |f_{q-2}^r - f_{q-1}^r|$.
- **Note**: Both the hypothesis $f_0^r = \cdots = f_{q-2}^r$ and the proof's sum splitting $\sum_{k=0}^{q-1} |f_k^r| = (q - 2)|f_0^r| + |f_{q-2}^r| + |f_{q-1}^r|$ (`MSV2.tex`, line 243) use distinct slice indices $0, \ldots, q - 2, q - 1 \in \Sigma_q$, which implicitly requires $q \ge 2$.
- **Formalization** (`Reduction.lean`):
  - `Papers.arxiv_1807_09139.lemma_nizhnya_ocenka` makes the implicit guard `2 ≤ q` explicit.

## Scope

This formalization covers all definitions, elementary constructions, slice-reduction lemmas, support lower bounds, equality characterizations, and discussion examples in Sections 2–7 of `MSV2.tex` (`arXiv:1807.09139v3`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- Spectral theory of uniform $q$-ary Hamming graphs $H(n, q)$ (`SimpleGraph.uniformHammingGraph n q`), Cartesian box-product tensor eigenfunctions (Lemma 1 `eigenvectors_of_product` and Corollary 1 `product_of_functions`, backed by `SimpleGraph.boxProdTensorFun_mem_eigenspace` and `SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace`), eigenvalue band subspaces $U_{[i, j]}(n, q)$, mutual orthogonality, spectral completeness, band intersections, and coordinate-slice reduction identities in `PaperLib.Combinatorics.SpectralGraph.HammingSpectrum`.
- Elementary eigenfunction families $A_1, A_2, A_3, A_4$ (defined directly from their explicit piecewise rules in Section 3, alongside the paper's schematic figures `A1.pdf`, `A2.pdf`, `A4.pdf`), constructed classes $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$, and exact support formulas (Lemma 2: `constructions_of_eigenfunctions`).
- Coordinate-slice uniformity (`IsUniform`), reduction lemmas (Lemma 3 `lemma_reduction_1`, Lemma 4 `lemma_reduction_2`, Lemma 5 `lemma_reduction_3`), and slice support lower bound (Lemma 6 `lemma_nizhnya_ocenka`).
- Sharp support lower bounds and $F_1$ characterization in Section 5 (Case $i + j \le n$, $q \ge 3$: Theorem 1 `theorem_1_1`, Lemma 7 `lemma_1_1`, Lemma 8 `lemma_o_ravnomernosti_1`, Lemma 9 `lemma_o_tom_cto_mozno_induction_delat_1`, Corollary 2 `corollary_1_1`), including a self-contained elementary proof of the $n = 2, i = j = 1$ base case (`base_case_two_one_one`) cited from Valyuzhenich (2017).
- Section 6 (Case $i + j > n$): uniform lower bound for $i + j \ge n$, $q \ge 3$ (Theorem 2 `theorem_for_uniform`, Lemma 10 `lemma_case_n_eq_j`), general support lower bound for $i + j > n$, $q \ge 4$ and $F_2(n, q, i, i)$ characterization for $i = j$, $q \ge 5$ (Theorem 3 `theorem_2_1`, Lemma 11 `lemma_o_ravnomernosti_2`, Corollary 3 `corollary_2_1`).
- Discussion boundary counterexamples $g, h, v$ (Section 7, Remarks 1–3) showing non-uniqueness for $i < j$, non-uniqueness at $q = 4$, and failure of the bound at $q = 3$.

## Mathematical Carriers

All constructions operate on genuine graph-theoretic and linear-algebraic carriers rather than abstract surrogates:

- **Hamming graphs and vertices**: $H(n, q)$ is `SimpleGraph.uniformHammingGraph n q` on vertex type `Fin n → Fin q`.
- **Eigenspaces and band subspaces**: $U_i(n, q)$ (`SimpleGraph.uniformHammingEigenspace n q i`) is `(SimpleGraph.uniformHammingGraph n q).eigenspace (SimpleGraph.uniformHammingEigenvalue n q i)` for $0 \le i \le n$ (and `⊥` otherwise), and $U_{[i, j]}(n, q)$ (`SimpleGraph.uniformHammingEigenspaceSum n q i j`) is the submodule supremum $\bigsqcup_{k \in [i, j]} U_k(n, q)$ inside `(Fin n → Fin q) → ℝ`, proven linearly independent (`SimpleGraph.iSupIndep_uniformHammingEigenspace`) and spanning for $q \ge 1$ (`SimpleGraph.iSup_uniformHammingEigenspace_eq_top`).
- **Tensor products, slices, and permutations**: `SimpleGraph.uniformHammingTensorFun`, `SimpleGraph.uniformHammingSlice`, and `SimpleGraph.uniformHammingPerm` on `Equiv.Perm (Fin n)`, with support sizes measured via `(Function.support f).ncard`.

## Module Organization and Source Mapping

| Module | Manuscript Sections & Results (`MSV2.tex`) | Principal Formalized Content |
|:--- |:--- |:--- |
| `PaperLib.Combinatorics.SpectralGraph.HammingSpectrum` | Sec. 2–4 (Lemma 1, Corollary 1, slice-reduction identities) | Hamming eigenvalues $\lambda_i(n, q)$, eigenspaces $U_i(n, q)$ and $U_{[i, j]}(n, q)$, box-product Kronecker eigenvectors, spectral completeness & orthogonality, band intersection formula, coordinate-slice reduction |
| `Papers.arxiv_1807_09139.Constructions` | Sec. 3 (Lemma 1, Corollary 1, $A_1$–$A_4$, $F_1$, $F_2$, Lemma 2) | Recalls `eigenvectors_of_product` and `product_of_functions`, elementary functions `elemA1`–`elemA4`, sets `setA1`–`setA4`, iterated tensor products, classes `funcClassF1` and `funcClassF2`, spectral membership and exact support size (`constructions_of_eigenfunctions`), inductive append/split closure lemmas |
| `Papers.arxiv_1807_09139.Reduction` | Sec. 2 (uniform functions), Sec. 4 (Lemma 3, Lemma 4, Lemma 5, Lemma 6) | Coordinate-slice uniformity `IsUniform`, slice swaps `coordSwap`, reduction lemmas `lemma_reduction_1`–`lemma_reduction_3`, literal dimension-typo witness `reduction_3_literal_counterexample`, slice lower bound `lemma_nizhnya_ocenka` |
| `Papers.arxiv_1807_09139.SmallRangeBase` | Sec. 5, Case $i + j \le n$ (base case $n = 2, i = j = 1$, Lemma 7) | Coordinate-slice normalization and `liftLastPerm`, self-contained proof of `base_case_two_one_one`, `lemma_1_1` ($i = 0$ bound and $F_1(n, q, 0, j)$ characterization) |
| `Papers.arxiv_1807_09139.SmallRange` | Sec. 5, Case $i + j \le n$ (Theorem 1, Lemma 8, Lemma 9, Corollary 2) | Small-range minimum support bound $|f| \ge 2^i (q - 1)^i q^{n - i - j}$ and $F_1(n, q, i, j)$ characterization (`theorem_1_1`), non-uniformity strict bound (`lemma_o_ravnomernosti_1`), inductive-step strict bound (`lemma_o_tom_cto_mozno_induction_delat_1`), single-eigenspace `corollary_1_1` |
| `Papers.arxiv_1807_09139.LargeRange` | Sec. 6, Case $i + j > n$ (Theorem 2, Lemma 10, Theorem 3, Lemma 11, Corollary 3) | Boundary case $j = n$ (`lemma_case_n_eq_j`), uniform lower bound (`theorem_for_uniform`), large-range minimum support bound $|f| \ge 2^i (q - 1)^{n - j}$ and $i = j, q \ge 5$ characterization (`theorem_2_1`), slice-nonvanishing bound (`lemma_o_ravnomernosti_2`), single-eigenspace `corollary_2_1` |
| `Papers.arxiv_1807_09139.Examples` | Sec. 7, Discussion (Remarks 1–3) | Explicit constructions `exampleG` ($U_{[1, 2]}(2, q)$), `exampleH` ($U_2(3, 4)$), and `exampleV` ($U_2(3, 3)$), spectral membership, exact support counts, non-membership of permutations in `funcClassF2`, `< 8` counterexample for $q = 3$, literal-$c=0$ counterexample `constructions_literal_c_zero_counterexample` |

## Verification

From the package root:

```bash
lake build
```
