# A Mathematical Characterization of the Performance of the "Multi-Slice" Projector

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Hilbert-space performance analysis of the multi-slice projector.

## Formalization Notes

The notes below record compiled-source statement discrepancies identified while formalizing C. Herzet, M. Diallo, and P. Héas, *"A Mathematical Characterization of the Performance of the 'Multi-Slice' Projector"* (`CRM_MSROM.tex`, `arXiv:1805.03910v1`, submitted `2018-05-10`, strictly before `\end{document}` at line 597). Each entry cites the source location, states the discrepancy, gives a compiling Lean counterexample satisfying all standing assumptions of the paper, and points to the repaired formal theorem.

---

### 1. Theorem 1 (Eq. (9), `CRM_MSROM.tex:101–105`)

#### Discrepancy A: Error-bound constant $\sigma_1 / \sigma_n$

* **Compiled source statement**: Theorem 1 (`CRM_MSROM.tex:101–105`, Eq. (9)) states that under $\sigma_n > 0$ (with orthonormal bases $\{v_j\}_{j=1}^n$ of $V_n$ and $\{z_j\}_{j=1}^m$ of $Z_m$, and $m \ge n$),
  $$\|h^\star - h_{\mathrm{PG}}\| \le \frac{\sigma_1}{\sigma_n}\,\mathrm{dist}(h^\star, V_n).$$
* **Explanation**: The largest Gram singular value $\sigma_1$ equals the operator norm of the restricted form $a|_{V_n \times Z_m}$, which does not control $a$ on $V_n^\perp \times Z_m$ even when $a$ is coercive on $H$ and the Riesz representers $\{a_j\}_{j=1}^m$ are orthonormal.
* **Compiling counterexample**: `Papers.arxiv_1805_03910.exists_not_petrovGalerkin_bound_sigma_ratio` in `Papers/arxiv_1805_03910/Babuska.lean`. On $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $n = m = 1$, $v_0 = z_0 = e_0$, the coercive bilinear form $a(x, y) = (\frac{1}{2} x_0 + \frac{\sqrt{3}}{2} x_1) y_0 + x_1 y_1$ ($\frac{1}{4}\|x\|^2 \le a(x,x)$), and $h^\star = e_1$, the Riesz representer $a_0 = \frac{1}{2} e_0 + \frac{\sqrt{3}}{2} e_1$ has unit norm, $\sigma_1 = \sigma_n = \frac{1}{2} > 0$, $h_{\mathrm{PG}} = \sqrt{3}\,e_0$, and
  $$\frac{\sigma_1}{\sigma_n}\,\mathrm{dist}(h^\star, V_1) = 1 < 2 = \|h^\star - h_{\mathrm{PG}}\|.$$
* **Amended statements** (`Papers/arxiv_1805_03910/Babuska.lean`):
  * `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_testSpaceNorm_div`: sharp Xu–Zikatanov bound $\|h^\star - h_{\mathrm{PG}}\| \le (\|a|_{H \times Z_m}\| / \sigma_n)\,\mathrm{dist}(h^\star, V_n)$.
  * `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_opNorm_div`: $\|h^\star - h_{\mathrm{PG}}\| \le (\|a\| / \sigma_n)\,\mathrm{dist}(h^\star, V_n)$.
  * `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`: $\|h^\star - h_{\mathrm{PG}}\| \le \sigma_n^{-1}\,\mathrm{dist}(h^\star, V_n)$ when $\{z_j\}$ and $\{a_j\}$ are orthonormal (matching lines 208 and 267 of `CRM_MSROM.tex`, Eqs. (18) and (24)).
  * `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_sqrt_gammaConst`: $\|h^\star - h_{\mathrm{PG}}\| \le \sqrt{1 + (\gamma / \sigma_n)^2}\,\mathrm{dist}(h^\star, V_n)$.

#### Discrepancy B: Existence of Petrov–Galerkin solutions when $m > n$

* **Compiled source statement**: Under the standing assumption $m \ge n$ (`CRM_MSROM.tex:50`), Theorem 1 states that $\sigma_n > 0$ implies the solution of Eq. (2) is unique (and implicitly exists for Eq. (9)).
* **Explanation**: Positivity $\sigma_n > 0$ guarantees $n \le m$ (`Papers.arxiv_1805_03910.le_card_of_gramSingularValue_pos`) and uniqueness of any solution (`Papers.arxiv_1805_03910.petrovGalerkinSol_unique_of_gramSingularValue_pos`), but when $m > n$ the linear system of $m$ test equations in $n$ unknowns is overdetermined and need not admit a solution.
* **Compiling counterexample**: `Papers.arxiv_1805_03910.exists_not_petrovGalerkinSol_of_lt` in `Papers/arxiv_1805_03910/Babuska.lean`. On $H = \mathbb{R}^2$ with $n = 1$, $m = 2$, $a = \langle \cdot, \cdot \rangle$ (coercive), $v_0 = e_0$, $z = (e_0, e_1)$, and $h^\star = e_1$, we have $\sigma_1 = 1 > 0$ yet no $h_{\mathrm{PG}} \in V_1$ satisfies $a(h_{\mathrm{PG}}, e_1) = a(e_1, e_1) = 1$.
* **Amended statement** (`Papers/arxiv_1805_03910/Babuska.lean`): `Papers.arxiv_1805_03910.existsUnique_petrovGalerkinSol_of_finrank_eq` establishes unique existence when $m = n$, while the uniqueness and error-bound theorems hold for any existing solution when $m \ge n$.

---

### 2. Theorem 2 & Section 3.2 Non-Strict Cutoff (Eqs. (13)–(15) and (47)–(49), `CRM_MSROM.tex:141–162, 559–575`)

* **Compiled source statement**: In both Theorem 2 (Eqs. (13)–(15)) and Section 3.2 (Eqs. (47)–(49)), whenever $\sum_{j=1}^n \sigma_j^2 \delta_j^2 \ge C$ (with $C = 4\gamma^2 \varepsilon_n^2$), the cutoff index $\ell$ is defined as the largest index satisfying $\sum_{j=\ell}^n \sigma_j^2 \delta_j^2 \ge C$, and $\rho \in [0, 1]$ solves $\rho \sigma_\ell^2 \delta_\ell^2 + \sum_{j=\ell+1}^n \sigma_j^2 \delta_j^2 = C$.
* **Explanation**: When $C = 0$ and the trailing singular value vanishes ($\sigma_n = 0$), the largest index satisfying $\sum_{j=\ell}^n \sigma_j^2 \delta_j^2 \ge 0$ is $\ell = n$. That choice leaves $\rho \in [0, 1]$ unconstrained ($\rho \cdot 0 = 0$) and omits earlier zero-weight coordinates $j < n$ where $\sigma_j = 0$ and $\delta_j > 0$. Section 3.2 also relies tacitly on $0 \le \sigma_j$, antitone monotonicity of $\sigma$, and $0 \le \delta_j$ (inherited from Gram singular values and `deltaBound`), and the adapted box half-widths $\delta_j$ depend on the choice of right singular matrix $X = D.V$ when singular values repeat.
* **Compiling counterexamples**:
  * Abstract ellipsoid-box problem (`Papers.arxiv_1805_03910.boxEllipsoidMax_fin3_zero_cutoff_counterexample`, `Papers/arxiv_1805_03910/Knapsack.lean`): for $n = 3$, $\sigma = (2, 0, 0)$, $\delta = (2, 2, 2)$, and $C = 0$, the feasible point $\beta = (0, 2, 2)$ achieves $\sum \beta_j^2 = 8$, whereas $\ell' = 2$ (`0`-based) gives $\rho' \delta_2^2 = 4\rho' \le 4 < 8$ for every $\rho' \in [0, 1]$.
  * Full Hilbert-space multi-slice instance (`Papers.arxiv_1805_03910.exists_not_multiSlice_ge_cutoff_bound`, `Papers/arxiv_1805_03910/MultiSlice.lean`): on $H = \mathbb{R}^4$ (`n = 2, m = 2`) with invertible $a(x,y) = x_2 y_0 + x_3 y_1 + x_0 y_2 + x_1 y_3$, orthonormal $v = z = (e_0, e_1)$, orthonormal Riesz representers $(e_2, e_3)$, $h^\star = e_0$, $\hat{\varepsilon} = \varepsilon = (1, 0, 0)$, $h_{\mathrm{MS}} = -e_0$, and full SVD $D = (I_2, 0, I_2)$, we have $C = 0$ and $\ell' = 1$ (`0`-based), giving bound $0 < 2 = \|h^\star - h_{\mathrm{MS}}\|$ for all $\rho' \in [0, 1]$.
* **Amended statements**:
  * Use strict inequality $C < \sum_{j=1}^n \sigma_j^2 \delta_j^2$ for the active cutoff branch and $\ell = \max \{j \mid C < \sum_{i=j}^n \sigma_i^2 \delta_i^2\}$ (`Papers.arxiv_1805_03910.knapsackCutoffIndex`, `Papers.arxiv_1805_03910.boxEllipsoidMax`, `Papers.arxiv_1805_03910.isGreatest_boxEllipsoidMax` in `Knapsack.lean`; `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_of_isFullSVD` and `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le` in `MultiSlice.lean`), holding unconditionally for any full SVD $D$ and all $m, n \in \mathbb{N}$.
  * Under $0 < n$ and $0 < C \lor \forall j,\, 0 < \sigma_j$, the strict cutoff agrees with the paper's $\ge$-cutoff formula (`Papers.arxiv_1805_03910.boxEllipsoidMax_eq_ge_cutoff`, `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_ge_cutoff`).

---

### 3. Example 2 Non-Orthogonal Matrix $X$ and Cutoff Direction in Examples 1–2 (`CRM_MSROM.tex:215, 237, 281`)

#### Discrepancy A: $X = n^{-1/2} \mathbf{1}_{n \times n}$ is not orthogonal (`CRM_MSROM.tex:237`)

* **Compiled source statement**: Example 2 (`CRM_MSROM.tex:237`) sets $X = n^{-1/2} \mathbf{1}_{n \times n}$ (all-ones matrix scaled by $n^{-1/2}$) as the right singular matrix of $G = U \Lambda X^\top$, with $\varepsilon_k = \frac{1}{2(n-1)}$ for $k = 1, \dots, n-1$.
* **Explanation**: For $n = 1$, $\frac{1}{2(n-1)}$ divides by zero; for every $n \ge 2$, $X = n^{-1/2} \mathbf{1}_{n \times n}$ has rank $1$ and $(X^\top X)_{0,1} = 1 \ne 0$, so $X \notin O(n)$.
* **Compiling counterexample**: `Papers.arxiv_1805_03910.not_mem_orthogonalGroup_const_matrix` in `Papers/arxiv_1805_03910/ExampleTwo.lean` proves $n^{-1/2} \mathbf{1}_{n \times n} \notin O(n)$ for all $n \ge 2$.
* **Amended statements** (`Papers/arxiv_1805_03910/ExampleTwo.lean`): assume $n \ge 2$ and any orthogonal matrix $X \in O(n)$ satisfying $|X_{ij}| = n^{-1/2}$ (such as a normalized Hadamard matrix). All parametric Example 2 bounds (`Papers.arxiv_1805_03910.ex2_deltaBound_eq`, `Papers.arxiv_1805_03910.ex2_petrovGalerkin_error_le`, `Papers.arxiv_1805_03910.ex2_multiSlice_error_le`, `Papers.arxiv_1805_03910.ex2_multiSlice_error_le_three_div_sqrt`) hold in this generality, and `Papers.arxiv_1805_03910.ex2_hadamard_realization_fin_four` constructs an explicit $n = 4$ Hilbert-space realization on `EuclideanSpace ℝ (Fin 8)` via the normalized $4 \times 4$ Walsh–Hadamard matrix `Papers.arxiv_1805_03910.hadamardFour`.

#### Discrepancy B: Cutoff inequality direction in Examples 1 and 2 (`CRM_MSROM.tex:215, 281`)

* **Compiled source statement**: At lines 215 (Example 1) and 281 (Example 2), the text infers $\ell \le n - 1$ from $\sigma_{n-1}^2 \delta_{n-1}^2 + \sigma_n^2 \delta_n^2 \ge 4 \gamma^2 \varepsilon^2$.
* **Explanation**: By definition $\ell$ is the *largest* index whose tail weight $\sum_{j=\ell}^n \sigma_j^2 \delta_j^2$ reaches the budget threshold, so the lower bound at $n - 1$ implies $\ell \ge n - 1$ (which is also the direction required so the active tail $\{\ell, \dots, n\}$ is contained in $\{n - 1, n\}$). Equality $\ell = n - 1$ additionally requires the last term $\sigma_n^2 \delta_n^2$ to stay below $4 \gamma^2 \varepsilon^2$ (and in Example 2, strict-`>` cutoff requires $\gamma < 1$, which holds automatically when $m = n$ and $\{a_j\}$ is orthonormal).
* **Amended statements**: in `Papers/arxiv_1805_03910/Examples.lean`, `Papers.arxiv_1805_03910.ex1_cutoffIndex_ge` and `Papers.arxiv_1805_03910.ex1_cutoffIndex_eq` (using `Papers.arxiv_1805_03910.gammaConst_ge_sqrt_one_sub_sq_gramSingularValue` for $n \le m$, $0 < \varepsilon \le 1/2$); in `Papers/arxiv_1805_03910/ExampleTwo.lean`, `Papers.arxiv_1805_03910.ex2_cutoffIndex_ge`, `Papers.arxiv_1805_03910.ex2_cutoffIndex_eq`, `Papers.arxiv_1805_03910.ex2_cutoffIndex_eq_of_finrank_eq`, and `Papers.arxiv_1805_03910.ex2_geCutoff_eq`.

## Source & Attribution

- **Title**: A Mathematical Characterization of the Performance of the "Multi-Slice" Projector
- **Authors**: C. Herzet, M. Diallo, P. Héas
- **Copyright**: Copyright © 2018 C. Herzet, M. Diallo, P. Héas (retained under the source license; no separate copyright statement is supplied in `CRM_MSROM.tex`)
- **Source**: `arXiv:1805.03910v1` (submitted `2018-05-10`), <https://arxiv.org/abs/1805.03910>, `arXiv math.NA (2018)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties (see Section 5 of the CC BY 4.0 license at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This package (`Papers/arxiv_1805_03910/*.lean` and `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, statements, and proofs have been translated into Lean 4, with documented repairs and counterexamples for three compiled-source discrepancies. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all compiled sections of `CRM_MSROM.tex` (`arXiv:1805.03910v1`, lines 1–597, stopping at `\end{document}`), including Sections 1–3, Theorems 1 and 2, Examples 1 and 2, and the Section 3.2 ellipsoid-box maximization problem, proved under standard Lean axioms.
- **Statement discrepancies**: Three statement discrepancies found in the compiled preprint are documented in `## Formalization Notes`, each accompanied by compiling Hilbert-space/matrix counterexamples and proved amended theorems.

## Module Mapping

| Source section / results | Lean module | Main formalizations |
|:--- |:--- |:--- |
| Sec. 1–2, 3.1 (Eqs. (1)–(8), (10)–(12), (29)–(32), (38)) | [`Papers/arxiv_1805_03910/Defs.lean`](Papers/arxiv_1805_03910/Defs.lean) | `IsVariationalSol`, `IsPetrovGalerkinSol`, `nestedSubspace`, `slice`, `IsMultiSliceFeasible`, `msCost`, `IsMultiSliceSol`, `rieszRep`, `gramMatrix`, `gramSingularValue`, `adaptedBasisV`, `adaptedRiesz`, `gammaConst`, `trueDist`, `deltaBound`, `exists_multiSlice_setup_fin_two` |
| Sec. 3.2 (Eqs. (45)–(49)) | [`Papers/arxiv_1805_03910/Knapsack.lean`](Papers/arxiv_1805_03910/Knapsack.lean) | `IsBoxEllipsoidFeasible`, `knapsackCutoffIndex`, `knapsackCutoffCoeff`, `boxEllipsoidMax`, `isGreatest_boxEllipsoidMax`, `boxEllipsoidMax_le_sum_tail_of_lt`, `boxEllipsoidMax_le_sum_tail_of_le`, `boxEllipsoidMax_eq_ge_cutoff`, `boxEllipsoidMax_fin3_zero_cutoff_counterexample` |
| Sec. 2 (Theorem 1, Eq. (9)) | [`Papers/arxiv_1805_03910/Babuska.lean`](Papers/arxiv_1805_03910/Babuska.lean) | `testSpaceNorm`, `gramSingularValue_le_one_of_orthonormal`, `satisfiesInfSupWith_bilinearComp_of_gramSingularValue_pos`, `petrovGalerkinSol_unique_of_gramSingularValue_pos`, `existsUnique_petrovGalerkinSol_of_finrank_eq`, `norm_sub_petrovGalerkinSol_le_testSpaceNorm_div`, `norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`, `norm_sub_petrovGalerkinSol_le_sqrt_gammaConst`, `exists_not_petrovGalerkin_bound_sigma_ratio`, `exists_not_petrovGalerkinSol_of_lt` |
| Sec. 2 (Theorem 2, Eqs. (13)–(15)) & Sec. 3 (Eqs. (28), (35), (39), (43)–(44)) | [`Papers/arxiv_1805_03910/MultiSlice.lean`](Papers/arxiv_1805_03910/MultiSlice.lean) | `exists_isMultiSliceSol_of_forall_mem_slice`, `isMultiSliceSol_unique_of_gramSingularValue_pos`, `norm_sub_sq_eq_starProjection_add_trueDist_sq`, `msCost_starProjection_le`, `msCost_eq_sum_sq_adapted`, `sum_gramSingularValue_sq_inner_sub_sq_le`, `isBoxEllipsoidFeasible_sub_starProjection`, `isMultiSliceSol_norm_sub_le_of_isFullSVD`, `isMultiSliceSol_norm_sub_le`, `isMultiSliceSol_norm_sub_le_ge_cutoff`, `exists_not_multiSlice_ge_cutoff_bound` |
| Sec. 2 Riesz-ONB lower bound & Example 1 (Eqs. (16)–(21)) | [`Papers/arxiv_1805_03910/Examples.lean`](Papers/arxiv_1805_03910/Examples.lean) | `gammaConst_ge_sqrt_one_sub_sq_gramSingularValue`, `gammaConst_eq_sqrt_one_sub_sq_gramSingularValue`, `trueDist_eq_of_euclidean_profile`, `orthonormal_z_and_isFullSVD_of_euclidean_profile`, `petrovGalerkin_of_euclidean_profile`, `ex1_petrovGalerkin_error_le`, `ex1_cutoffIndex_ge`, `ex1_cutoffIndex_eq`, `ex1_multiSlice_error_le`, `ex1_hilbert_realization` |
| Sec. 2 Example 2 (Eqs. (22)–(27)) | [`Papers/arxiv_1805_03910/ExampleTwo.lean`](Papers/arxiv_1805_03910/ExampleTwo.lean) | `not_mem_orthogonalGroup_const_matrix`, `ex2_deltaBound_eq`, `ex2_petrovGalerkin_error_le`, `ex2_cutoffIndex_ge`, `ex2_cutoffIndex_eq`, `ex2_cutoffIndex_eq_of_finrank_eq`, `ex2_geCutoff_eq`, `ex2_multiSlice_error_le`, `ex2_multiSlice_error_le_three_div_sqrt`, `hadamardFour`, `ex2_hadamard_realization_fin_four` |

## Verification

From the package root:

```bash
lake build --no-ansi -q Papers_arxiv_1805_03910
```
