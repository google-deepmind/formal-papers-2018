# Classes of Operators Related to $m$-Isometric Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Salah Mecheri and Sid Ahmed Ould Ahmed Mahmoud**, *Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`).

## Source & Attribution

- **Title**: *Classes of operators related to m-isometric operators*
- **Author(s)**: Salah Mecheri, Sid Ahmed Ould Ahmed Mahmoud
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1812.05722 (`arXiv:1812.05722v1`); arXiv math.FA (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every definition, lemma, proposition, theorem, corollary, remark, and concrete matrix example in `main.tex` (`arXiv:1812.05722`, lines 1–539) for bounded linear operators on complex Hilbert spaces, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. All numbered citations below follow the compiled shared section-based counter of `main.tex` (Theorem 2.1 through Example 2.20):

- **Operator classes and algebraic identities**: $m$-isometries, $n$-quasi-$m$-isometries, $(m, C)$-isometries, and $n$-quasi-$(m, C)$-isometries with respect to an antiunitary conjugation $C$, including the operator polynomial $\Lambda_m(T) = \sum_{k=0}^m (-1)^k \binom{m}{k} T^{*m-k} C T^{m-k} C$, endomorphism recursion $\Lambda_{m+1}(T) = T^* \Lambda_m(T)(CTC) - \Lambda_m(T)$, symmetric conjugate-bilinear polarization, and proper inclusion of $(m, C)$-isometries inside $n$-quasi-$(m, C)$-isometries.
- **Orthogonal block structure, spectrum, powers, and monotonicity**: orthogonal decomposition $\mathcal{H} = \overline{\mathcal{R}(T^n)} \oplus \mathcal{N}(T^{*n})$, upper-triangular block form $T = \begin{pmatrix} T_1 & T_2 \\ 0 & T_3 \end{pmatrix}$ with $T_3^n = 0$, spectral identity $\sigma(T) = \sigma(T_1) \cup \{0\}$ when $\mathcal{R}(T^n)$ is not dense (Theorem 2.1, generalized to arbitrary antiunitary equivalences $C_1, C_2$), dense-range collapse (Corollary 2.2), invariance under positive powers (Theorem 2.3), non-converse example (Remark 2.4 and Example 2.5), order monotonicity (Proposition 2.6 and Lemma 2.7), and reduction of power-bounded $n$-quasi-$(m, C)$-isometries to $n$-quasi-$(1, C)$-isometries (Theorem 2.8, strengthened to omit the redundant normaloid assumption on $T_1 C_1 T_1 C_1 - I$).
- **Forward-difference calculus and GCD reduction**: Bézout polynomial reduction for sequences annihilated by two forward-difference operators (Lemma 2.9, generalized to all orders $m, l \in \mathbb{N}$), greatest-common-divisor reduction for powers of $(m, C)$-isometries (Theorem 2.10), and coprime-exponent corollaries (Corollary 2.11).
- **Products, completed Hilbert tensor products, and nilpotent perturbations**: product calculus for doubly commuting $n$-quasi-$(m, C)$-isometries (Theorem 2.12, Corollary 2.13 generalized to all positive powers $q \ge 1$, and Proposition 2.14), stability under completed Hilbert tensor products $T \overline{\otimes} S$ with respect to $C \overline{\otimes} D$ (Lemma 2.15 requiring conjugation only on the opposite factor, Theorem 2.16 holding on arbitrary complete complex Hilbert spaces without nonzero-factor assumptions), trinomial expansion of $\Lambda_m(T + Q)$ (Lemma 2.17), nilpotent perturbations (Theorem 2.18 and Theorem 2.19), and explicit matrix examples (Example 2.5 and Example 2.20).
- **Repaired source statements**: Minor typographical discrepancies in the printed statements of Example 2.5, Lemma 2.9, Theorem 2.12, Corollary 2.13, and Theorem 2.16 are documented in [Formalization Notes](#formalization-notes), accompanied by formal counterexamples to the literal misprints and proofs of the intended statements.

## Module Structure

All declarations live inside `namespace Papers.arxiv_1812_05722` across five modules under `Papers/arxiv_1812_05722/`:

- [`Papers/arxiv_1812_05722/Defs.lean`](Papers/arxiv_1812_05722/Defs.lean): Operator conjugation `conjOp`, $m$-isometries (`mIsometryOp`, `IsMIsometry`, `isMIsometry_iff_norm_sq`), $n$-quasi-$m$-isometries (`IsNQuasiMIsometry`), $(m, C)$-isometries (`mcIsometryOp`, `IsMCIsometry`), $n$-quasi-$(m, C)$-isometries (`IsNQuasiMCIsometry`), endomorphism recursion (`mcDeltaEnd`, `mcIsometryOp_succ`), and symmetric bilinear polarization (`isMCIsometry_iff_inner`).
- [`Papers/arxiv_1812_05722/ForwardDiff.lean`](Papers/arxiv_1812_05722/ForwardDiff.lean): Forward-difference endomorphism `stepFwdDiff`, shift polynomial evaluation `aeval_one_sub_X_pow_shiftEnd`, Bézout GCD sequence reduction (`lemma2_2_repaired`, Lemma 2.9), power-GCD theorem (`theorem2_4`, Theorem 2.10), coprime-exponent corollaries (`corollary2_2_part1`–`corollary2_2_part3`, Corollary 2.11), and unconditional proofs of power invariance (`IsMCIsometry.pow`, generalized to all $k \in \mathbb{N}$) and power-bounded rigidity (`IsMCIsometry.isOneCIsometry_of_powerBounded`).
- [`Papers/arxiv_1812_05722/Structure.lean`](Papers/arxiv_1812_05722/Structure.lean): Closed range decomposition `rangeClosure`, split conjugation `rangeClosureSplitConj`, upper-triangular block form `unitaryConj_rangeClosure_eq_blockOp` and `subspaceBlock22_rangeClosure_pow_eq_zero`, unitary spectral invariance `spectrum_unitaryConj`, spectral theorem `spectrum_blockOp_upperTriang_of_nilpotent`, `theorem2_1_block_iff` and `theorem2_1` (Theorem 2.1), `corollary2_1` (Corollary 2.2), `theorem2_2` and `theorem2_2_of_one_le_order` (Theorem 2.3), `proposition2_1` (Proposition 2.6), `lemma2_1` (Lemma 2.7), normaloid spectral-radius characterization `isNormaloid_iff_ofReal_norm_eq_spectralRadius` (for `ContinuousLinearMap.IsNormaloid`), `theorem2_3` (Theorem 2.8), and proper-inclusion witness `exists_isNQuasiMCIsometry_not_isMCIsometry`.
- [`Papers/arxiv_1812_05722/ProductsAndTensor.lean`](Papers/arxiv_1812_05722/ProductsAndTensor.lean): Product expansion `mcIsometryOp_mul`, `theorem2_5` (Theorem 2.12), `corollary2_3` (Corollary 2.13), `proposition2_5` (Proposition 2.14), completed Hilbert tensor product conjugation `hilbertTensorConj` on `HilbertTensor ℂ H K` (with `conjOp_hilbertTensor_mapL` for `HilbertTensor.mapL`), `lemma2_3_left` and `lemma2_3_right` (Lemma 2.15), and `theorem2_6` (Theorem 2.16).
- [`Papers/arxiv_1812_05722/PerturbationAndExamples.lean`](Papers/arxiv_1812_05722/PerturbationAndExamples.lean): Trinomial expansion `lemma2_4` (Lemma 2.17), nilpotent perturbation theorems `theorem2_7` (Theorem 2.18) and `theorem2_8` (Theorem 2.19), matrix example `example2_2` (Example 2.20), repaired Example 2.5 (`example2_1_pow_three` / `example2_1_not_self`), and formal counterexamples `example2_1_not_conjugation` (Example 2.5), `lemma2_2_literal_counterexample` (Lemma 2.9), and `theorem2_5_hypothesis_counterexample` (Theorem 2.12).

## Statement Correspondence

Declaration names preserve the manuscript's original LaTeX label stems; the Source column lists the exact compiled theorem numbers under the shared `[theorem]` counter in `main.tex`.

| Source (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Equations `(1.1)`–`(1.5)` (lines 71–113) | `IsMIsometry`, `isMIsometry_iff_norm_sq`, `IsNQuasiMIsometry`, `IsMCIsometry`, `IsNQuasiMCIsometry` | `Defs.lean` |
| Proper inclusion (line 112) | `exists_isNQuasiMCIsometry_not_isMCIsometry` | `Structure.lean` |
| Theorem 2.1 (lines 129–139) | `theorem2_1_block_iff`, `theorem2_1` | `Structure.lean` |
| Corollary 2.2 (lines 215–217) | `corollary2_1` | `Structure.lean` |
| Theorem 2.3 (lines 220–224) | `theorem2_2`, `theorem2_2_of_one_le_order` | `Structure.lean` |
| Remark 2.4 & Example 2.5 (lines 235–249) | `example2_1_not_conjugation`, `example2_1_pow_three`, `example2_1_not_self` | `PerturbationAndExamples.lean` |
| Proposition 2.6 (lines 253–257) | `proposition2_1` | `Structure.lean` |
| Lemma 2.7 (lines 271–273) | `lemma2_1` | `Structure.lean` |
| Theorem 2.8 (lines 280–286) | `ContinuousLinearMap.IsNormaloid`, `isNormaloid_iff_ofReal_norm_eq_spectralRadius`, `theorem2_3` | `Structure.lean` |
| Lemma 2.9 (lines 297–312) | `lemma2_2_repaired`, `lemma2_2_literal_counterexample` | `ForwardDiff.lean`, `PerturbationAndExamples.lean` |
| Theorem 2.10 (lines 315–318) | `theorem2_4` | `ForwardDiff.lean` |
| Corollary 2.11 (lines 339–351) | `corollary2_2_part1`, `corollary2_2_part2`, `corollary2_2_part3` | `ForwardDiff.lean` |
| Theorem 2.12 (lines 353–355) | `theorem2_5`, `theorem2_5_hypothesis_counterexample` | `ProductsAndTensor.lean`, `PerturbationAndExamples.lean` |
| Corollary 2.13 (lines 375–377) | `corollary2_3` | `ProductsAndTensor.lean` |
| Proposition 2.14 (lines 382–386) | `proposition2_5` | `ProductsAndTensor.lean` |
| Lemma 2.15 (lines 404–408) | `lemma2_3_left`, `lemma2_3_right` | `ProductsAndTensor.lean` |
| Theorem 2.16 (lines 418–421) | `theorem2_6` | `ProductsAndTensor.lean` |
| Lemma 2.17 (lines 433–437) | `lemma2_4` | `PerturbationAndExamples.lean` |
| Theorem 2.18 (lines 447–450) | `theorem2_7` | `PerturbationAndExamples.lean` |
| Theorem 2.19 (lines 460–463) | `theorem2_8` | `PerturbationAndExamples.lean` |
| Example 2.20 (lines 485–495) | `example2_2` | `PerturbationAndExamples.lean` |

## Formalization Notes

This section documents minor typographical discrepancies identified while formalizing Salah Mecheri and Sid Ahmed Ould Ahmed Mahmoud, *Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`, `main.tex`), together with the corresponding repairs and machine-checked counterexamples in `Papers/arxiv_1812_05722/`.

### 1. Example 2.5 (`main.tex`, lines 239–249)

- **Printed statement**: The map $C : \mathbb{C}^2 \to \mathbb{C}^2$ is defined by $C(x_1, x_2) = (\overline{x_2}, -\overline{x_1})$.
- **Discrepancy**: With the minus sign on the second coordinate, $C(C(x_1, x_2)) = (-x_1, -x_2) = -(x_1, x_2)$, so $C^2 = -I \neq I$ and $C$ is not an involution (hence not a conjugation).
- **Counterexample & repair**:
  - `example2_1_not_conjugation` (`PerturbationAndExamples.lean`) proves `¬ IsConjugation example2_1PaperMap`.
  - Replacing $C$ with the anti-diagonal swap conjugation $C_{\mathrm{swap}}(x_1, x_2) = (\overline{x_2}, \overline{x_1})$ (`swapConj2`, `isConjugation_swapConj2`) restores every claim of Remark 2.4 and Example 2.5 for $T = \begin{pmatrix} -1 & -1 \\ 3 & 2 \end{pmatrix}$ (`example2_1Op`): `example2_1_pow_three` proves that $T^3 = -I$ is a $1$-quasi-$(1, C_{\mathrm{swap}})$-isometry, and `example2_1_not_self` proves that $T$ itself is not a $1$-quasi-$(1, C_{\mathrm{swap}})$-isometry.

### 2. Lemma 2.9 (`main.tex`, lines 297–312, equation `(2.3)`)

- **Printed statement**: Given a sequence $(a_j)_{j \ge 0}$ of complex numbers and positive integers $r, s, m, l$ satisfying
  $$\sum_{0 \le k \le m} (-1)^k \binom{m}{k} a_{rk + j} = 0 \quad \text{and} \quad \sum_{0 \le k \le l} (-1)^k \binom{l}{k} a_{sk + j} = 0 \quad (\forall j \ge 0),$$
  equation `(2.3)` prints
  $$\sum_{0 \le k \le q} (-1)^k \binom{q}{k} a_{pk} = 0,$$
  where $q = \gcd(r, s)$ and $p = \min(m, l)$ (and repeats the same index swap in the proof of Theorem 2.10 at line 331).
- **Discrepancy**: The difference order $p = \min(m, l)$ and step size $q = \gcd(r, s)$ are transposed in the summation upper limit and step multiple.
- **Counterexample & repair**:
  - `lemma2_2_literal_counterexample` (`PerturbationAndExamples.lean`) verifies that for $a_j = j$ and $(r, s, m, l) = (2, 3, 2, 2)$, both hypotheses hold for all $j \ge 0$, whereas the printed sum $\sum_{k=0}^{\gcd(2,3)} (-1)^k \binom{\gcd(2,3)}{k} a_{\min(2,2)k} = a_0 - a_2 = -2 \neq 0$.
  - `lemma2_2_repaired` (`ForwardDiff.lean`) proves the intended conclusion $\sum_{k=0}^{\min(m, l)} (-1)^k \binom{\min(m, l)}{k} a_{\gcd(r, s) k + j} = 0$ for all $j \ge 0$.

### 3. Theorem 2.12, Corollary 2.13, and Theorem 2.16 (`main.tex`, lines 353, 375–376, and 419–420)

- **Printed statements**:
  1. Theorem 2.12 (`main.tex`, line 353) prints the hypothesis $T(CSC) = S(CTC)$ instead of $T(CSC) = (CSC)T$, and both Theorem 2.12 (`main.tex`, line 353) and Corollary 2.13 (`main.tex`, line 375) write the decomposition subspaces with an unbound index $n$ ($\overline{\mathcal{R}(S^n)} \oplus \mathcal{N}(S^{*n})$) in place of $n_2$. In addition, Corollary 2.13 (`main.tex`, line 376) concludes "for some positive integer $q$", although its proof applies to every positive integer $q \ge 1$.
  2. Theorem 2.16 (`main.tex`, line 419) describes $S$ as an "$n_2$-$(k, D)$-isometric operator", omitting the prefix "quasi-", and (`main.tex`, line 420) prints $S(DSD) = (DSD)$ with the trailing $S$ omitted.
- **Discrepancy**:
  1. In the proof of Theorem 2.12 (`main.tex`, line 365) and in Corollary 2.13 (`main.tex`, line 375), the argument uses $[T, CSC] = 0$, i.e., $T(CSC) = (CSC)T$, with decomposition along $\overline{\mathcal{R}(S^{n_2})} \oplus \mathcal{N}(S^{*n_2})$.
  2. In Theorem 2.16 (`main.tex`, lines 420 and 424), the proof invokes Lemma 2.15 for $I \otimes S$ as an $n_2$-quasi-$(k, C \otimes D)$-isometry under $S(DSD) = (DSD)S$ and concludes that $T \otimes S$ is a $\max(n_1, n_2)$-quasi-$(m + k - 1, C \otimes D)$-isometry.
- **Counterexample & repairs**:
  - `theorem2_5_hypothesis_counterexample` (`PerturbationAndExamples.lean`) constructs $T = \mathrm{diag}(2, 1/2)$ (`theorem2_5DiagOp`) and $S = I$ on $\mathbb{C}^2$ with `swapConj2`, showing that all hypotheses of Theorem 2.12 hold with $T(CSC) = (CSC)T$, while $T(CSC) \neq S(CTC)$.
  - `theorem2_5` (`ProductsAndTensor.lean`) formalizes Theorem 2.12 under $T(CSC) = (CSC)T$ on `rangeClosure n₂ S`, `corollary2_3` (`ProductsAndTensor.lean`) proves Corollary 2.13 for all $q \ge 1$ on `rangeClosure n₂ S`, and `theorem2_6` (`ProductsAndTensor.lean`) formalizes Theorem 2.16 with $S$ an $n_2$-quasi-$(k, D)$-isometry satisfying $S(DSD) = (DSD)S$.
