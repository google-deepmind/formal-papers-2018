# Symbolic Algorithm for Solving SLAEs with Heptadiagonal Coefficient Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Milena Veneva and Alexander Ayriyan, *"Symbolic Algorithm for Solving SLAEs with Heptadiagonal Coefficient Matrices"*, [`arXiv:1812.06720v1`](https://arxiv.org/abs/1812.06720) (staged from `main.tex`, corresponding to *Mathematical Modelling and Geometry* **6**(3), 22–29, 2018, DOI [`10.26456/mmg/2018-633`](https://doi.org/10.26456/mmg/2018-633)).

## Source & Attribution

- **Title**: Symbolic Algorithm for Solving SLAEs with Heptadiagonal Coefficient Matrices
- **Author(s)**: Milena Veneva, Alexander Ayriyan
- **Copyright**: Copyright © 2018 Milena Veneva and Alexander Ayriyan (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1812.06720 (`arXiv:1812.06720v1`; *Mathematical Modelling and Geometry*, Vol. 6, No. 3, pp. 22–29, 2018; DOI: `10.26456/mmg/2018-633`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adapted formalization are provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1812_06720/*.lean`) and `README.md` are an AI-generated adaptation translating, verifying, and formally repairing the definitions, symbolic algorithm, and stability theorems of the source preprint (`arXiv:1812.06720v1`) in Lean 4. No endorsement by or affiliation with the original authors or publisher is implied.

## Formalization Notes

All source citations below refer strictly to the compiled text of `main.tex` (`arXiv:1812.06720v1`, Milena Veneva and Alexander Ayriyan, *"Symbolic Algorithm for Solving SLAEs with Heptadiagonal Coefficient Matrices"*, *Mathematical Modelling and Geometry* **6**(3), 22–29, 2018). All Lean declarations live in namespace `Papers.arxiv_1812_06720`.

### 1. Single-Replacement `flag` Guard in Algorithm 1

- **Source location**: Section 2, Algorithm 1 (lines 169–220) and Remark (lines 234–239) of `main.tex`.
- **Note**: Algorithm 1 initializes `flag = False`, sets `flag = True` when the first zero/small pivot $\mu_i$ is replaced by $\mathrm{symb}$, and skips all subsequent pivot checks behind `if !flag`. The Remark justifies this by stating that *"any further $\mu$ is going to be a symbolic expression"*. However, a subsequent pivot expression $\mu_k$ ($k > i$) can vanish identically in the rational function field $K(\mathrm{symb})$ even after an earlier replacement has occurred, causing division by identically zero $\mu_k = 0$ and making $\prod_{i=0}^{N-1} \mu_i = 0 \neq \det(A)$.
- **Compiling counterexample**: [`Papers.arxiv_1812_06720.counterexample_algo1_flag_bug_fin_seven`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) exhibits the invertible $7 \times 7$ heptadiagonal permutation matrix $A = (\mathrm{swap}(0, 2)\,\mathrm{swap}(1, 3))$ over $\mathbb{R}$ (`IsHeptadiagonal A`, `A.det = 1`). Under the literal `if !flag` rule (`heptaAlgoFlagAt`), $\mu_0 = 0$ sets `flag = true` at step `0`, after which $\mu_1 = 0$ identically in `RatFunc ℝ`, giving $\prod_{i=0}^{6} \mu_i = 0 \neq 1 = \det(A)$.
- **Amended formalization**: [`Papers.arxiv_1812_06720.heptaLUAt`](Papers/arxiv_1812_06720/SymbolicLU.lean) removes the `flag` guard and tests exact equality `μRaw = 0` in `RatFunc K` at every step `i`, guaranteeing `heptaMu ... i ≠ 0` for all `i` ([`heptaMu_ne_zero`](Papers/arxiv_1812_06720/SymbolicLU.lean)) and restoring Equation (1) ([`eval_zero_prod_heptaMu_eq_det`](Papers/arxiv_1812_06720/Stability.lean)) and Theorem 1 ([`isUnit_det_iff_forall_mulVec_heptaMatrixSolve`](Papers/arxiv_1812_06720/Stability.lean)) unconditionally. Conditional agreement with the literal `if !flag` algorithm when no raw pivot at indices `j : Fin N` vanishes is proved in [`heptaAlgoFlag_eq_heptaMu_of_flag_free`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean).

### 2. Positive Numerical Threshold `|μ_i| < ε` in Exact Arithmetic

- **Source location**: Section 2, Algorithm 1 (lines 166, 171, 174, 180, 192, 203, 212, 220; Remark, lines 234–239) and Section 3, Theorem 1 (lines 354–361) of `main.tex`.
- **Note**: Algorithm 1 replaces $\mu_i$ outright by the pure indeterminate $\mathrm{symb}$ (rather than $\mu_i + \mathrm{symb}$) whenever $|\mu_i| < \varepsilon$, and at termination substitutes $\mathrm{symb} := 0$. For any $\varepsilon > 0$ over $\mathbb{R}$, whenever a genuinely nonzero pivot satisfies $0 < |\mu_i| < \varepsilon$, replacing $\mu_i$ by $\mathrm{symb}$ and then evaluating $\mathrm{symb} := 0$ effectively forces that nonzero pivot to $0$, falsifying both Equation (1) and Theorem 1 for nonsingular matrices.
- **Compiling counterexample**: [`Papers.arxiv_1812_06720.counterexample_algo1_eps_pos_fin_seven`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) shows that for every $\varepsilon > 0$, the invertible $7 \times 7$ diagonal (hence heptadiagonal) matrix $A = \mathrm{diag}(\varepsilon / 2, 1, \dots, 1)$ over $\mathbb{R}$ has $\det(A) = \varepsilon / 2 \neq 0$, yet under the literal threshold rule (`heptaAlgoEpsAt` / `heptaAlgoEpsX`), $|\mu_0| = \varepsilon / 2 < \varepsilon$ replaces $\mu_0$ by `RatFunc.X`, yielding $\bigl(\prod_{i=0}^{6} \mu_i\bigr)\big|_{\mathrm{symb}=0} = 0 \neq \varepsilon / 2 = \det(A)$ and producing a denominator pole at $\mathrm{symb} = 0$ in `x_0` for `y = Pi.single 0 1`.
- **Amended formalization**: Testing exact vanishing $\tilde{\mu}_i = 0$ in `RatFunc K` (corresponding to exact arithmetic without positive truncation threshold $\varepsilon$) guarantees that every nonzero pivot is preserved verbatim and every zero pivot receives an additive `RatFunc.X` shift in `heptaPerturbed`.

### 3. Unperturbed Leading Principal Minors in Equation (2)

- **Source location**: Section 3, proof of Theorem 1, Equation (2) (lines 375–399) of `main.tex`.
- **Note**: The proof of Theorem 1 writes $\det(A) = \prod_{i=0}^{N-1} \mu_i = \frac{\prod_{i=0}^{N-1} M_i}{\prod_{i=0}^{N-2} M_i} = M_{N-1}$ with $\mu_0 = M_0$ and $\mu_k = M_k / (\mu_0 \cdots \mu_{k-1})$, identifying $M_i$ as the $i$-th leading principal minor of $A$. When $A$ is nonsingular yet has a vanishing leading principal minor $M_k = 0$ ($0 \le k \le N-2$) — in particular whenever symbolic replacement is actually needed because $M_0 = d_0 = 0$ — the unperturbed denominator $\prod_{i=0}^{N-2} M_i$ vanishes and $\mu_0 = \mathrm{symb} \neq 0 = M_0$.
- **Compiling counterexample**: [`Papers.arxiv_1812_06720.counterexample_unperturbed_minor_fin_seven`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) verifies on $A = (\mathrm{swap}(0, 2)\,\mathrm{swap}(1, 3))$ over $\mathbb{R}$ (`IsHeptadiagonal A`, `A.det = 1`) that `leadingPrincipalMinor A 0 = 0` and $\prod_{i=0}^{5} M_i = 0$.
- **Amended formalization**: Replacing the unperturbed minors $M_k$ of $A$ by the leading principal minors of the symbolically perturbed matrix [`heptaPerturbed`](Papers/arxiv_1812_06720/SymbolicLU.lean) over `RatFunc K` makes every minor $M_k$ nonzero ([`leadingPrincipalMinor_heptaPerturbed_ne_zero`](Papers/arxiv_1812_06720/Stability.lean)), and yields the exact telescoping identity Equation (2) in [`prod_heptaMu_eq_prod_leadingPrincipalMinors_div`](Papers/arxiv_1812_06720/Stability.lean).

### 4. Routine Typographical & Indexing Conventions

- **Line 226 subscript**: The compiled pseudocode writes $\gamma_j x_{x+3}$ in the backward sweep loop; [`heptaX_of_add_three_lt`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) uses the intended index $x_{j+3}$.
- **Line 187 initialization**: Algorithm 1 initializes $\xi_2 := 0.0$ on line 187, though step `(2)` (line 186) directly uses $b_2^*$ and never reads $\xi_2$. [`heptaXi`](Papers/arxiv_1812_06720/SymbolicLU.lean) sets $\xi_2 = b_2^*$, giving a uniform formula for `heptaL` and `heptaZ`.
- **Matrix size $N$**: The unrolled trailing steps `(N-3)`, `(N-2)`, `(N-1)` in lines 199–221 reference indices back to $N - 6$ and thus implicitly assume $N \ge 6$. The unified recurrence in [`SymbolicLU.lean`](Papers/arxiv_1812_06720/SymbolicLU.lean) is defined for all $N : \mathbb{N}$ and shown in [`hepta_unrolled_eq_of_six_le`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) to agree with the unrolled pseudocode whenever $N \ge 6$.

## Scope

- **Coverage**: All compiled mathematical content in `main.tex` (Sections 2 and 3) is formalized over an arbitrary field `K` and arbitrary matrix size `N : ℕ` inside `namespace Papers.arxiv_1812_06720`:
  - Heptadiagonal matrix predicate (`IsHeptadiagonal`), constructor (`heptadiag`), and exact equivalence (`isHeptadiagonal_iff_exists_heptadiag`).
  - Symbolic $LU$ factorization over `RatFunc K` (modeling $\mathrm{symb}$ as `RatFunc.X`), forward sweep $Lz = y$ (`heptaZ`), backward sweep $Ux = z$ (`heptaX`), reduced cancellation and evaluation at $\mathrm{symb} = 0$ (`heptaSolve`, `heptaMatrixSolve`), and exact equality with Algorithm 1's unrolled steps (`N ≥ 6`, using `x_{j+3}` for the line-226 typographical subscript `x_{x+3}`).
  - Determinant product identity Equation (1) (`eval_zero_prod_heptaMu_eq_det`), perturbed leading-principal-minor identity Equation (2) (`prod_heptaMu_eq_prod_leadingPrincipalMinors_div`), Cramer denominator divisibility over $K[X]$ (`denom_heptaX_dvd_det_heptaPolyMatrix`), and the repaired stability theorem equating algorithm correctness for all right-hand sides $y$ with matrix nonsingularity (`isUnit_det_iff_forall_mulVec_heptaMatrixSolve`).
- **Repair Boundary**: Three edge-case discrepancies in the compiled source (the single-replacement `flag` guard in Algorithm 1, positive numerical threshold testing `|μ_i| < ε`, and unperturbed leading principal minors in Equation (2)) are documented with compiling $7 \times 7$ counterexamples and amended formulations in `## Formalization Notes`. Commented-out draft text in `main.tex` is excluded from scope.

## Source-to-Module Mapping

| Source Section (`main.tex`) | Module | Main Contents |
|:--- |:--- |:--- |
| Section 2 (lines 97–138), Section 3 (minors) | [`Defs.lean`](Papers/arxiv_1812_06720/Defs.lean) | `IsHeptadiagonal`, `heptadiag`, `heptaSupVec`, `heptaSubVec`, `isHeptadiagonal_iff_exists_heptadiag`, `leadingPrincipalSubmatrix`, `leadingPrincipalMinor`, triangular minor factorization |
| Section 2 (Algorithm 1, lines 140–239) | [`SymbolicLU.lean`](Papers/arxiv_1812_06720/SymbolicLU.lean) | Symbolic $LU$ over `RatFunc K` (`heptaDelta`, `heptaXi`, `heptaMu`, `heptaAlpha`, `heptaBeta`, `heptaGamma`), sweeps (`heptaZ`, `heptaX`), `heptaSolve`, `heptaMatrixSolve`, `heptaL`, `heptaU`, `heptaPerturbed`, `heptaL_mul_heptaU`, `heptaPerturbed_mulVec_heptaX` |
| Section 3 (Equation (1), Equation (2), Theorem 1, lines 353–403) | [`Stability.lean`](Papers/arxiv_1812_06720/Stability.lean) | `heptaPolyMatrix`, Equation (1) (`eval_zero_prod_heptaMu_eq_det`), Equation (2) on `heptaPerturbed` (`prod_heptaMu_eq_prod_leadingPrincipalMinors_div`), Cramer pole-freeness (`denom_heptaX_dvd_det_heptaPolyMatrix`), amended Theorem 1 (`mulVec_heptaMatrixSolve_of_det_ne_zero`, `isUnit_det_iff_forall_mulVec_heptaMatrixSolve`) |
| Section 2 (Algorithm 1, lines 163–239) & Section 3 (lines 353–403) | [`AlgorithmAndErrata.lean`](Papers/arxiv_1812_06720/AlgorithmAndErrata.lean) | Unrolled equivalence (`hepta_unrolled_eq_of_six_le`), literal `flag`/`ε` models, conditional agreement (`heptaAlgoFlag_eq_heptaMu_of_flag_free`), three $7 \times 7$ counterexamples, and non-degenerate $7 \times 7$ intended-domain witness |
