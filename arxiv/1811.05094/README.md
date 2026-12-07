# A SAT+CAS Approach to Finding Good Matrices: New Examples and Counterexamples (`arXiv:1811.05094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Curtis Bright, Dragomir Ž. Đoković, Ilias Kotsireas, and Vijay Ganesh,
*"A SAT+CAS Approach to Finding Good Matrices: New Examples and Counterexamples"*
(`arXiv:1811.05094v1`, 2018-11-13; AAAI 2019, DOI `10.1609/aaai.v33i01.33011435`), from `good.tex`.

## Source & Attribution

- **Title**: *A SAT+CAS Approach to Finding Good Matrices: New Examples and Counterexamples*
- **Author(s)**: Curtis Bright, Dragomir Z. Djokovic, Ilias Kotsireas, Vijay Ganesh
- **Copyright**: Copyright © 2018 Curtis Bright, Dragomir Z. Djokovic, Ilias Kotsireas, Vijay Ganesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.05094v1 (`arXiv:1811.05094v1`, 2018-11-13); DOI: https://doi.org/10.1609/aaai.v33i01.33011435; Published (cs.LO, DOI 10.1609/aaai.v33i01.33011435)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from `arXiv:1811.05094v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, structural bridges, theorems, corollaries, SAT+CAS encodings,
witnesses, and counterexamples are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

- **Formalized in Lean**:
  - Definition 1 (good matrices), Theorem 1 (Wallis's skew-Hadamard block array construction), and
    the circulant condition `(a')` with row reversal (`reverseRows` / `backCirculant`).
  - Defining-row symmetries, odd-order parity obstruction, normalized search-space count
    `2^(4⌊n/2⌋) = 4^(n-1)`, and periodic autocorrelation (`seqPAF`) characterization.
  - Spectral filtering Theorem 2 (PSD characterization), Corollary 3 (PSD subset bound),
    Corollary 4 (three-squares Diophantine equation), Lemma 5 (row-sum congruence modulo `4`), and
    Section 4 (Optimizations) half-range frequency symmetry (`0 < k < n/2`).
  - `3`-compression (`{-3, -1, 1, 3}` values, skew/symmetry preservation), Theorem 6 (compression
    PSD preservation), and Section 4 (Optimizations) compressed PAF characterization on the sharp
    range `0 < k < n/3`.
  - Product Theorem 7 via the Awyzio–Seberry positive-entry incidence identity and Corollary 8
    (parity constraints in `ℤ₂`, including the repaired `n = 3m` identity `b_m c_m d_m = 1`).
  - Equivalence operations 1–3, `GoodEquiv`, canonical representative `M_{A,B,C,D}` and `Pi.Lex`
    minimum (`1 < -1`), and Section 4 (Optimizations) lifting of `ReorderAutEquiv` equivalence
    classes under `3`-compression.
  - Programmatic SAT `4n`- and `2(n+1)`-variable encodings, callback Steps 3–6 soundness, pipeline
    Steps 1–3 completeness, Section 4 (Optimizations) pair-matching characterizations,
    `3`-compression CNF, and parity CNF clauses.
  - Concrete results: exact class counts `#G_1 = 1` and `#G_3 = 1` (plus non-goodness of unreversed
    order-3 circulants), Figure 1 new good matrices of order `27` (`108 × 108` skew Hadamard,
    `1 ≤ #G_{27}`) and order `57` (`228 × 228` skew Hadamard, `1 ≤ #G_{57}`), and the Step 1
    order-`69` three-squares classification.
  - Formal counterexamples, universal disproofs, and sharp repairs for three compiled-source
    statement discrepancies (see [Formalization Notes](#formalization-notes)).
- **Computational search scope note**: The multi-core exhaustive cluster enumeration counts in
  Table 1 (`#G_n` for `9 ≤ n ≤ 69`, including nonexistence in orders `51`, `63`, and `69`, obtained
  via `nsoks`/`C++`/`MapleSAT`/`FFTW` over ~84,000 CPU hours) are backed by formal soundness and
  completeness theorems for each pipeline stage and explicit kernel verification of the Figure 1
  witnesses (`n = 27, 57`), rather than re-running the full solver search inside Lean.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1811_05094/MatrixDefs.lean](Papers/arxiv_1811_05094/MatrixDefs.lean) | Skew-type matrices, Definition 1 (`IsGoodQuadruple`), Theorem 1 (Wallis array), `IsCirculantGood`, row reversal |
| [Papers/arxiv_1811_05094/DefiningRows.lean](Papers/arxiv_1811_05094/DefiningRows.lean) | `IsGoodDefiningRows`, odd parity obstruction, search-space count `4^(n-1)`, `seqPAF` bridge |
| [Papers/arxiv_1811_05094/PosIndicator.lean](Papers/arxiv_1811_05094/PosIndicator.lean) | Positive-entry indicator `(X + J)/2`, Awyzio–Seberry identity, mod-2 circulant squaring |
| [Papers/arxiv_1811_05094/ProductTheorem.lean](Papers/arxiv_1811_05094/ProductTheorem.lean) | `barZMod2`, Theorem 7 (entry product), Corollary 8 (parity relations) and `n = 3m` repair |
| [Papers/arxiv_1811_05094/SpectralFiltering.lean](Papers/arxiv_1811_05094/SpectralFiltering.lean) | `seqPSD`, Fourier bridges, Theorem 2, Corollaries 3–4, Lemma 5, frequency symmetry |
| [Papers/arxiv_1811_05094/Compression.lean](Papers/arxiv_1811_05094/Compression.lean) | `compressSeq`, `threeCompress`, Theorem 6 (compression PSD), compressed PAF characterization |
| [Papers/arxiv_1811_05094/Equivalence.lean](Papers/arxiv_1811_05094/Equivalence.lean) | Equivalence operations 1–3, `GoodEquiv`, canonical `Pi.Lex` representative, lifting under `3`-compression |
| [Papers/arxiv_1811_05094/SatEncoding.lean](Papers/arxiv_1811_05094/SatEncoding.lean) | Boolean encodings, callback Steps 3–6, pipeline Steps 1–3, uncompression & parity CNFs |
| [Papers/arxiv_1811_05094/Witnesses.lean](Papers/arxiv_1811_05094/Witnesses.lean) | `#G_1 = #G_3 = 1`, Fig. 1 `n = 27` & `n = 57` witnesses, `n = 69` Step 1, discrepancy counterexamples |

## Formalization Notes

Formalization notes and statement discrepancies identified against `good.tex` in
`arXiv:1811.05094v1` (2018-11-13, Curtis Bright, Dragomir Ž. Đoković, Ilias Kotsireas, and Vijay
Ganesh, *A SAT+CAS Approach to Finding Good Matrices: New Examples and Counterexamples*). All
counterexample, disproof, and repair theorems below are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Corollary 8 (`n = 3m` clause) and Section 4 (Step 4) length-3 parity prose

- **Location**: `good.tex` lines 400 and 1079–1087 (Corollary 8), and line 756 (Section 4, Step 4
  prose).
- **Compiled statement**: Assuming odd order `n = 3m` and normalized defining rows `(a, b, c, d)`
  of good matrices with `b_0 = c_0 = d_0 = 1`, Corollary 8 states `\bar{b}_m + \bar{c}_m +
  \bar{d}_m = 1` in `\mathbb{Z}_2` (and line 756 writes that an *even* number of `{b_m, c_m,
  d_m}` are `true`, even though the four CNF clauses displayed on lines 759–762 actually encode
  that an *odd* number are `true`, i.e., `\bar{b}_m + \bar{c}_m + \bar{d}_m = 0`).
- **Discrepancy**: In the Appendix proof (line 1086), setting `k = m = n / 3` uses `a_{2m} =
  a_{n - m} = -a_m` from skew symmetry of `a`. Under the homomorphism `\bar{x} = (1 - x) / 2`
  into `\mathbb{Z}_2`, negation sends `\bar{-x} = 1 + \bar{x}` rather than `-\bar{x}`. Hence
  `\bar{a}_m + \bar{a}_{2m} = \bar{a}_m + (1 + \bar{a}_m) = 1` in `\mathbb{Z}_2`, canceling the
  right-hand side `1` in `\bar{a}_m + \bar{a}_{2m} + \bar{b}_m + \bar{c}_m + \bar{d}_m = 1` and
  yielding `\bar{b}_m + \bar{c}_m + \bar{d}_m = 0` (equivalently `b_m c_m d_m = 1`, so an odd
  number of `{b_m, c_m, d_m}` equal `1`).
- **Formalization**:
  - Repaired identities: `Papers.arxiv_1811_05094.IsGoodDefiningRows.barZMod2_sum_third_eq_zero`,
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.mul_third_eq_one`,
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.barZMod2_sum_third_ne_one`, and
    `Papers.arxiv_1811_05094.parity3Clauses_odd_true_iff`.
  - Disproofs and concrete witnesses: `Papers.arxiv_1811_05094.not_forall_cor_parity_third`,
    `Papers.arxiv_1811_05094.not_forall_line756_even_true`,
    `Papers.arxiv_1811_05094.erratum1_counterexample_n3`, and
    `Papers.arxiv_1811_05094.erratum1_counterexample_n27`.

### 2. Section 4 (Step 4) length-5 parity CNF clause polarity

- **Location**: `good.tex` lines 768–769 (Section 4, Step 4).
- **Compiled statement**: Under the encoding `true ↔ 1`, `false ↔ -1` (where `\bar{1} = 0` and
  `\bar{-1} = 1`), the text describes the 5-variable XOR constraint `\bar{a}_k + \bar{a}_{2k} +
  \bar{b}_k + \bar{c}_k + \bar{d}_k = 1` in `\mathbb{Z}_2` as "the sixteen clauses with an even
  number of negated literals, i.e., `a_k ∨ a_{2k} ∨ b_k ∨ c_k ∨ d_k, ..., a_k ∨ ¬a_{2k} ∨ ¬b_k ∨
  ¬c_k ∨ ¬d_k`."
- **Discrepancy**: A 5-literal disjunctive clause with `e` negated literals (and `5 - e` positive
  literals) rules out the single assignment where the `e` negated variables are `true` (contributing
  `0`) and the `5 - e` positive variables are `false` (contributing `1`). For even `e`, `5 - e` is
  odd, so the 16 even-negated clauses rule out all assignments with parity sum `1` and encode
  `\bar{a}_k + \bar{a}_{2k} + \bar{b}_k + \bar{c}_k + \bar{d}_k = 0` instead. Encoding parity sum
  `1` requires the 16 clauses with an *odd* number of negated literals.
- **Formalization**:
  - Repaired encoding and soundness: `Papers.arxiv_1811_05094.parity5ClausesOddNeg`,
    `Papers.arxiv_1811_05094.parity5ClausesOddNeg_iff`, and
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.satisfies_parity5ClausesOddNeg`.
  - Universal disproofs and concrete witnesses:
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.not_satisfies_parity5ClausesEvenNeg`,
    `Papers.arxiv_1811_05094.not_forall_parity5ClausesEvenNeg`,
    `Papers.arxiv_1811_05094.not_forall_parity5ClausesEvenNeg_off_third`,
    `Papers.arxiv_1811_05094.erratum2_witness_order3`, and
    `Papers.arxiv_1811_05094.erratum2_counterexample_n27`.

### 3. Section 4 (Optimizations) compressed PAF lag range

- **Location**: `good.tex` lines 836–838 (Section 4, Optimizations).
- **Compiled statement**: Applying the inverse DFT to Theorem 6 for the `3`-compressed sequences
  `A', B', C', D'` of length `m = n / 3`, the text states `\mathrm{PAF}_{A'}(k) +
  \mathrm{PAF}_{B'}(k) + \mathrm{PAF}_{C'}(k) + \mathrm{PAF}_{D'}(k) = 0` "for `0 < k < n`."
- **Discrepancy**: Each `3`-compressed sequence `X'` has length `m = n / 3`, so
  `\mathrm{PAF}_{X'}(k)` is periodic modulo `m` rather than `n`. In particular, lags `k = m` and
  `k = 2m` satisfy `0 < k < n` (`m ≥ 1`) while evaluating to the `\mathrm{PAF}(0)` sum `4n ≠ 0`
  (`12` at `n = 3, k = 1`, and `108` at `n = 27, k ∈ {9, 18}`). The sharp vanishing range is
  `0 < k < m` (equivalently `m ∤ k`).
- **Formalization**:
  - Sharp characterization and multiple-of-`m` formula:
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.sum_seqPAF_threeCompress_eq`,
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.sum_seqPAF_threeCompress_eq_zero_of_lt`, and
    `Papers.arxiv_1811_05094.IsGoodDefiningRows.sum_seqPAF_threeCompress_mul_eq`.
  - Counterexamples and universal disproof:
    `Papers.arxiv_1811_05094.erratum3_counterexample_n3`,
    `Papers.arxiv_1811_05094.erratum3_counterexample_n27`, and
    `Papers.arxiv_1811_05094.not_forall_compressed_paf_zero_lt_n`.
