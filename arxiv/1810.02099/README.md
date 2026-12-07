# Longest Property-Preserved Common Factor (`arXiv:1810.02099`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lorraine A. K Ayad, Giulia Bernardini, Roberto Grossi, Costas S. Iliopoulos,
Nadia Pisanti, Solon P. Pissis, and Giovanna Rosone, *"Longest Property-Preserved Common Factor"*
(`arXiv:1810.02099`).

## Overview

This package formalizes 100% of the compiled definitions, observations, facts, examples, and
linear-time Word-RAM algorithmic theorems in `main.tex` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
custom or megatheorem axioms:

1. **Square-Free-Preserved Matching Statistics (Section 2, Theorem 1)**: both the combinatorial
   theory (`Observation 1`, `Fact 1`, arrays `C`, `S`, `L_x`, `SQMS_y`, and `Example 1`) and a pair
   of uniform, width-blind standard-basis Word-RAM programs (`Program .standard r`, `¬ReadsWidth`)
   that preprocess a string `x` over `{1, …, σ}` in `O((|x| + 1) * (σ + 1))` steps (`O(|x| + 1)`
   time and space for constant alphabet `σ = O(1)`) into a flat data structure `DS(x)` (`L_x` +
   explicit `σ`-ary suffix tree `ST(x)`) and answer online `SQMS_y` queries in `O(|y| + 1)` steps
   (completely independent of `|x|` and `σ`).
2. **Longest Periodic-Preserved Common Factor (Section 3, Theorem 2)**: both the combinatorial
   theory (`Observation 2`, the Bannai–I–Inenaga–Nakashima–Takeda–Tsuruta Runs Theorem `#runs < n`,
   correctness of both Algorithm 1 and Algorithm 2, and `Examples 2–3`) and a uniform, width-blind
   standard-basis Word-RAM program implementing the linear-time `O(N)` algorithm on polynomial
   integer alphabets `{1, …, N ^ c}` (via polynomial-alphabet radix compression, DC3 suffix array,
   Kasai LCP array, Farach–Colton/Bender `O(1)`-query RMQ, monotone-stack LCP Cartesian tree,
   Hui's `O(N)` subtree color counting, and Bannai et al. Lyndon-run extraction).
3. **Longest Palindromic-Preserved Common Factor (Section 4, Theorem 3)**: both the combinatorial
   theory (`Observation 3`, odd/even/general reductions, and `Example 4`) and a uniform,
   width-blind standard-basis Word-RAM program implementing `lPalcf` in `O(|x| + |y|)` time on
   polynomial integer alphabets `{1, …, (|x| + |y|) ^ c}` (via Manacher's algorithm, alphabet
   compression, DC3, Kasai, LCP Cartesian tree, and bottom-up DP).

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1.1 (`main.tex:120-149`): squares, square-free, period, `per(x)`, periodic, runs, palindromes, matching statistics | `Papers.arxiv_1810_02099.IsSquare`, `IsSquareFree`, `IsPeriod`, `minPeriod`, `IsPeriodic`, `Run`, `IsRun`, `IsMatchingStats`, `sqms`, `longestCommonSqFreeLen`, `lpcf`, `lpalcf` | `Papers/arxiv_1810_02099/Defs.lean` |
| Section 1.1 (`main.tex:135`): Runs Theorem (`#runs < n`) | `Papers.arxiv_1810_02099.card_runs_lt_length` | `Papers/arxiv_1810_02099/Periodic.lean` |
| Observation 1 (`obs:sq`, `main.tex:172-176`) | `Papers.arxiv_1810_02099.observation_sq`, `longestSqFreeAt_eq_sub_of_squareFree` | `Papers/arxiv_1810_02099/SquareFree.lean` |
| Section 2 (`main.tex:181-194`): arrays `C`, `S`, `L_x` | `Papers.arxiv_1810_02099.arrayC`, `arrayS`, `arrayL`, `arrayL_eq_longestSqFreeAt` | `Papers/arxiv_1810_02099/SquareFree.lean` |
| Fact 1 (`fct:sqf`, `main.tex:198-201`) | `Papers.arxiv_1810_02099.IsSquareFree.of_isInfix` | `Papers/arxiv_1810_02099/SquareFree.lean` |
| Theorem 1 (`th:sqms`, `main.tex:207-209`) | `Papers.arxiv_1810_02099.sqmsAt_eq_min_matchingStats`, `sqms_eq_of_isMatchingStats`, `longestCommonSqFreeLen_eq_max_sqms`, `theorem_sqms`, `theorem_sqms_const_alphabet` | `Papers/arxiv_1810_02099/SquareFree.lean`, `Papers/arxiv_1810_02099/WordRAM/Theorem1SquareFree.lean` |
| Example 1 (`main.tex:231-246`) | `Papers.arxiv_1810_02099.example1_sqms` | `Papers/arxiv_1810_02099/SquareFree.lean` |
| Observation 2 (`obs:run-of-a-period`, `main.tex:265-268`) | `Papers.arxiv_1810_02099.observation_run_of_a_period` | `Papers/arxiv_1810_02099/Periodic.lean` |
| Theorem 2 (`the:LCPF`, `main.tex:259-261, 288-322`) | `Papers.arxiv_1810_02099.lpcf_eq_alg1`, `lpcf_eq_alg2`, `theorem_lpcf`, `theorem_lpcf_fixed_exp` | `Papers/arxiv_1810_02099/Periodic.lean`, `Papers/arxiv_1810_02099/WordRAM/Theorem2Periodic.lean` |
| Example 2 (`main.tex:277-279`) | `Papers.arxiv_1810_02099.example2_lpcf` | `Papers/arxiv_1810_02099/Periodic.lean` |
| Example 3 (`main.tex:325-331`) | `Papers.arxiv_1810_02099.example3_lpcf` | `Papers/arxiv_1810_02099/Periodic.lean` |
| Observation 3 (`obs:pal`, `main.tex:354-356`) | `Papers.arxiv_1810_02099.observation_pal` | `Papers/arxiv_1810_02099/Palindromic.lean` |
| Theorem 3 (`main.tex:347-363`) | `Papers.arxiv_1810_02099.lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one`, `lpalcfEven_eq_two_mul_maxCrossLcp`, `lpalcf_eq_alg`, `theorem_lpalcf`, `theorem_lpalcf_fixed_exp` | `Papers/arxiv_1810_02099/Palindromic.lean`, `Papers/arxiv_1810_02099/WordRAM/Theorem3Palindromic.lean` |
| Example 4 (`main.tex:367-385`) | `Papers.arxiv_1810_02099.example4_lpalcf` | `Papers/arxiv_1810_02099/Palindromic.lean` |
| Non-degenerate Word-RAM witnesses (Theorems 1–3) | `Papers.arxiv_1810_02099.theorem_sqms_witness`, `theorem_lpcf_witness`, `theorem_lpalcf_witness` | `Papers/arxiv_1810_02099.lean` |

## Module Structure

- **Root & Combinatorial Layer**:
  - `Papers/arxiv_1810_02099.lean`: package entrypoint and non-degenerate joint-hypothesis witnesses for Theorems 1–3.
  - `Papers/arxiv_1810_02099/Defs.lean`: core string-combinatorial definitions and properties.
  - `Papers/arxiv_1810_02099/SquareFree.lean`: Section 2 combinatorial theory (`Observation 1`, `Fact 1`, `C`/`S`/`L_x`, `SQMS_y`, `Example 1`).
  - `Papers/arxiv_1810_02099/Periodic.lean`: Section 3 combinatorial theory (`Observation 2`, Lyndon-root Runs Theorem `#runs < n`, Algorithm 1 & Algorithm 2 correctness, `Examples 2–3`).
  - `Papers/arxiv_1810_02099/Palindromic.lean`: Section 4 combinatorial theory (`Observation 3`, odd/even/general `lPalcf` correctness, `Example 4`).
- **Word-RAM Subroutines & Linear-Time Theorem Liftings (`Papers/arxiv_1810_02099/WordRAM/`)**:
  - Core primitives & alphabet compression: `Primitives.lean`, `Compress.lean`, `StringProgs.lean` (Manacher, Kasai).
  - Suffix arrays & LCP Cartesian trees: `DC3Math.lean`, `DC3Down.lean`, `DC3Up.lean`, `DC3.lean`, `LCPTree.lean`.
  - Linear-time `O(1)`-query RMQ (Method of Four Russians): `RMQ.lean`, `RMQBlock.lean`, `RMQTables.lean`, `RMQBuild.lean`.
  - Linear-time runs extraction (Bannai et al.): `RunsMath.lean`, `NSV.lean`, `RunsEmit.lean`, `Runs.lean`.
  - Linear-time subtree color counting (Hui 1992) & Theorem 2: `ColorCountMath.lean`, `ColorCountPasses.lean`, `ColorCount.lean`, `PeriodicBridge.lean`, `PeriodicHelpers.lean`, `Theorem2Periodic.lean`.
  - Deterministic `O(n)` Gabow–Tarjan micro-macro DSU interval painting & `L_x`: `DSUMath.lean`, `DSUOps.lean`, `DSUPaintOne.lean`, `DSUPaint.lean`, `IntervalPaint.lean`.
  - Explicit `σ`-ary suffix tree construction, Chang–Lawler online `SQMS_y` query engine & Theorem 1: `SuffixTreeMath.lean`, `SuffixTreeBuildPasses.lean`, `SuffixTreeBuildSlink.lean`, `SuffixTreeBuildEdges.lean`, `SuffixTreeBuild.lean`, `SuffixTreeQuery.lean`, `Theorem1SquareFree.lean`.
  - Palindromic DP & Theorem 3: `PalDP.lean`, `Theorem3Palindromic.lean`.

## Source & Attribution

- **Title**: *Longest Property-Preserved Common Factor*
- **Author(s)**: Lorraine A. K Ayad, Giulia Bernardini, Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone
- **Copyright**: Copyright © 2018 Lorraine A. K Ayad, Giulia Bernardini, Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.02099 (`arXiv:1810.02099v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
