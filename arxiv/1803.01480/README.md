# Formalization of `arXiv:1803.01480v1`: A doubling construction for Williamson matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the discrepancy identified while formalizing Curtis Bright, *"A doubling construction for Williamson matrices"* (`arXiv:1803.01480v1`, `williamson-doubling.tex`).

### 1. Odd-order shift offset in Section 2.2 and Theorem 1

- **Source location**: Section 2.2 (lines 102–103) and Theorem 1 (Section 3, lines 114–119) of `williamson-doubling.tex`.
- **Source statement**: For odd $n$, Section 2.2 defines $A'$ to be the cyclic left shift of $A$ by an offset of $(n - 1) / 2$:
  $$A' \coloneqq (a_{(n-1)/2}, \dots, a_{n-1}, a_0, a_1, \dots, a_{(n-3)/2}).$$
  In the proof of Theorem 1 (Section 3, lines 125–127), the sequences $Y = B'$ and $Y = D'$ appearing on the right of $\shuffle$ are required to satisfy the reversal symmetry condition
  $$y_k = y_{n - k - 1} \qquad \text{for } k = 0, \dots, n - 1.$$
- **Note**: Shifting a symmetric sequence $Y = (y_0, \dots, y_{n-1})$ of odd order $n = 2m + 1$ **left** by $(n - 1) / 2 = m$ moves $y_0$ to index $m + 1$ rather than the center index $m$, and pairs $y_{(k + m) \bmod n}$ with $y_{(2m - k + m) \bmod n} = y_{(-(k + m + 2)) \bmod n}$ (since $(2m - k + m) + (k + m + 2) = 4m + 2 = 2n \equiv 0 \pmod{n}$) rather than $y_{(-(k + m)) \bmod n}$. As a result, a literal left shift by $(n - 1) / 2$ satisfies $y'_k = y'_{n - k - 1}$ for all $k$ if and only if the symmetric sequence $Y$ is constant (`isReversedSymm_literalOddShift_iff_const`).
  - **Concrete order-$3$ counterexample (`literalOddShift_counterexample_order_three`)**: Take $n = 3$, $A = (1, 1, 1)$, and $B = C = D = (1, -1, -1)$, which satisfy `IsWilliamsonSeq A B C D` (producing a $12 \times 12$ Hadamard matrix). Under the literal left shift by $(3 - 1) / 2 = 1$, we have $B' = (-1, -1, 1)$ and
    $$A \shuffle B' = (1, -1, 1, -1, 1, 1),$$
    whose entries at indices $1$ and $5 = 6 - 1$ are $-1 \neq 1$, so $A \shuffle B'$ is not symmetric and the resulting quadruple fails `IsWilliamsonSeq`.
- **Formalization**: Replace the cyclic left shift by $(n - 1) / 2$ (`literalOddShift`) with a cyclic left shift by $(n + 1) / 2$ (`oddShift`), which equivalently shifts $A$ **right** by $(n - 1) / 2$ positions (`oddShift_apply_eq_sub`):
  $$A' = \mathrm{cycShift}(A, (n + 1) / 2) = (a_{(n+1)/2}, \dots, a_{n-1}, a_0, a_1, \dots, a_{(n-1)/2}).$$
  For $n = 2m + 1$, this places $a_0$ at center index $m = (n - 1) / 2$ and yields
  $$(k + m + 1) + ((2m - k) + m + 1) = 4m + 2 = 2n \equiv 0 \pmod{n},$$
  so symmetry of $A$ ($a_{-u \bmod n} = a_u$) gives $A'_k = A'_{n - k - 1}$ (`isReversedSymm_oddShift`), and Theorem 1 (`isWilliamsonSeq_doubling`, `isWilliamson_doubling`) holds for all Williamson quadruples of odd order $n$.
  - On the order-$3$ witness above, `oddShift B = (-1, 1, -1)` gives $A \shuffle B' = (1, -1, 1, 1, 1, -1)$, which is symmetric and yields an order-$6$ Williamson quadruple (`exists_williamson_six_and_hadamard_twentyFour`).
- **Lean references** (`Papers.arxiv_1803_01480`):
  - Literal definition & counterexample: `Basic.literalOddShift`, `Doubling.literalOddShift_counterexample_order_three`, `Doubling.isReversedSymm_literalOddShift_iff_const`.
  - Amended definition & theorems: `Basic.oddShift`, `Basic.oddShift_apply_eq_sub`, `Basic.isReversedSymm_oddShift`, `Doubling.isWilliamsonSeq_doubling`, `Doubling.isWilliamson_doubling`.

## Source & Attribution

- **Title**: *A doubling construction for Williamson matrices*
- **Author(s)**: Curtis Bright
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.01480 (`arXiv:1803.01480v1`, submitted 2018-03-04); arXiv math.CO (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Status

This formalization covers all definitions, periodic correlation identities, the main doubling theorem (Theorem 1), and the even-order non-iterability remark in Curtis Bright's preprint `arXiv:1803.01480v1` (`williamson-doubling.tex`). All results are proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Canonical carriers**: built directly on `Matrix.IsHadamard` (`Mathlib`), `Matrix.circulant` (`Mathlib`), `Matrix.IsPmOne` / `Matrix.williamsonArray` / `Matrix.williamsonMatrix` / `Matrix.IsWilliamsonType` (`PaperLib.Combinatorics.HadamardMatrix.PlugIn`), `Matrix.IsRowCirculant` (`PaperLib.Combinatorics.HadamardMatrix.BackCirculant`), `Combinatorics.IsBinarySeq` / `Combinatorics.IsSymmetricSeq` / `Combinatorics.periodicCrossCorr` / `Combinatorics.periodicAutocorr` (`PaperLib.Combinatorics.LegendrePair.Defs`), and `PaperLib.LinearAlgebra.HadamardMatrix.Williamson` (`Matrix.IsCirculant`, `Matrix.IsWilliamson`, `Combinatorics.periodicCrossCorrNat`, `Combinatorics.periodicAutoCorrNat`, `Combinatorics.IsWilliamsonSeq`, `Matrix.isWilliamson_circulant_iff`).
- **Source statement discrepancy (disclosed upfront)**: Section 2.2 (lines 102–103) of `arXiv:1803.01480v1` defines the odd-order shifted sequence `A'` by a cyclic left shift of `(n - 1) / 2` positions (`literalOddShift`), which fails reversal symmetry (`y_k = y_{n - 1 - k}`) for every non-constant symmetric sequence of odd order `n ≥ 3` (verified by an explicit `n = 3` Williamson counterexample and full odd-order characterization). Theorem 1 (`isWilliamsonSeq_doubling`, `isWilliamson_doubling`) is proved using the repaired odd-order shift `oddShift` (cyclic left shift by `(n + 1) / 2`, equivalently cyclic right shift by `(n - 1) / 2`). See `## Formalization Notes` for full details.

## Module & Declaration Map

| Source section / label (`williamson-doubling.tex`) | Lean module / declarations (`Papers.arxiv_1803_01480`) | Mathematical content |
|:--- |:--- |:--- |
| Section 1 (lines 45–58) & Section 2.1 (lines 76–87) | `PaperLib.LinearAlgebra.HadamardMatrix.Williamson` (`Matrix.IsWilliamson`, `Matrix.IsWilliamson.isWilliamsonType`, `Matrix.IsWilliamson.isHadamard_williamsonMatrix`, `Combinatorics.periodicCrossCorrNat`, `Combinatorics.periodicAutoCorrNat`, `Combinatorics.IsWilliamsonSeq`, `Matrix.isWilliamson_circulant_iff`) | Williamson matrices, $4 \times 4$ block Hadamard plug-in construction, $\mathrm{PCF}/\mathrm{PAF}$, and the circulant–sequence characterization |
| Section 2.2 (lines 89–108) | [`Basic.lean`](Papers/arxiv_1803_01480/Basic.lean): `cycShift`, `interleave`, `oddShift`, `literalOddShift`, `oddShift_apply_eq_sub`, `interleave_isBinarySeq`, `oddShift_isBinarySeq` | Negation, cyclic shift, perfect-shuffle interleaving `A ⧰ B`, repaired odd-order shift `oddShift`, and literal shift `literalOddShift` |
| Section 2.2 correlation equations (lines 104–108) | [`Basic.lean`](Papers/arxiv_1803_01480/Basic.lean): `periodicAutoCorrNat_cycShift`, `periodicAutoCorrNat_oddShift`, `periodicAutoCorrNat_interleave_even`, `periodicAutoCorrNat_interleave_odd`, `periodicAutoCorrNat_interleave_eq` | Shift invariance of $\mathrm{PAF}$ and even/odd shift formulas for $\mathrm{PAF}_{A \shuffle B}(s)$ |
| Section 3 proof ingredients (lines 123–137) | [`Basic.lean`](Papers/arxiv_1803_01480/Basic.lean): `IsReversedSymm`, `isSymmetricSeq_interleave_iff`, `isReversedSymm_oddShift`, `periodicAutoCorrNat_interleave_neg_left_of_odd` | Reversal-symmetry characterization of `interleave X Y`, reversal symmetry of `oddShift Y` for odd `n`, and odd-shift sign flip under negation of the left factor |
| Theorem 1 (Section 3, lines 114–138) | [`Doubling.lean`](Papers/arxiv_1803_01480/Doubling.lean): `isWilliamsonSeq_doubling`, `isWilliamson_doubling`, `exists_isHadamard_int_eight_mul_of_isWilliamson`, `exists_isHadamard_real_eight_mul_of_isWilliamson`, `exists_isHadamard_int_eight_mul_of_isWilliamsonSeq`, `exists_isHadamard_real_eight_mul_of_isWilliamsonSeq` | Main doubling construction sending odd-order Williamson sequences/matrices of order `n` to order `2n` and Hadamard matrices of order `8n` |
| Section 3 Remark (lines 140–145) | [`Doubling.lean`](Papers/arxiv_1803_01480/Doubling.lean): `not_exists_cycShift_isReversedSymm_of_even`, `orderTwo_doubled_no_shift_witness` | Obstruction showing that for every positive even `n` (over any ring with `1 ≠ -1`), symmetric binary sequences—including the doubled order-`2` output `(-1, 1)`—need not admit any reversal-symmetric cyclic shift |
| Formalization note counterexample & concrete witnesses | [`Doubling.lean`](Papers/arxiv_1803_01480/Doubling.lean): `literalOddShift_counterexample_order_three`, `isReversedSymm_literalOddShift_iff_const`, `isWilliamsonSeq_fin_five_witness`, `exists_williamson_six_and_hadamard_twentyFour`, `exists_williamson_ten_and_hadamard_forty` | Order-`3` counterexample to the literal `(n - 1) / 2` shift, exact characterization of when `literalOddShift` satisfies reversal symmetry, and concrete doubled Williamson/Hadamard witnesses at orders `6`/`24` and `10`/`40` |

## Verification

- Lean modules: [`Papers/arxiv_1803_01480/Basic.lean`](Papers/arxiv_1803_01480/Basic.lean) (`Papers.arxiv_1803_01480.Basic`), [`Papers/arxiv_1803_01480/Doubling.lean`](Papers/arxiv_1803_01480/Doubling.lean) (`Papers.arxiv_1803_01480.Doubling`)
- Axiom status: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), verified across `Papers.arxiv_1803_01480.Basic`, `Papers.arxiv_1803_01480.Doubling`, and `PaperLib.LinearAlgebra.HadamardMatrix.Williamson`.
