# Faster quantum simulation by randomization (`arXiv:1805.08385`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew M. Childs, Aaron Ostrander, and Yuan Su,
*"Faster quantum simulation by randomization"* (`arXiv:1805.08385`).

All theoretical definitions, lemmas, corollaries, theorems, and Section 5 complexity analyses in
`main.tex` are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1805_08385`.
Section 6 (`sec:numerics`) consists of empirical numerical simulations and plots for the
one-dimensional Heisenberg chain and is not formalized.

## Source & Attribution

- **Title**: *Faster quantum simulation by randomization*
- **Author(s)**: Andrew M. Childs, Aaron Ostrander, Yuan Su
- **Copyright**: Copyright © 2018 Andrew M. Childs, Aaron Ostrander, Yuan Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1805.08385 (`arXiv:1805.08385v2`); DOI: https://doi.org/10.22331/q-2019-09-02-182
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds on canonical upstream matrix, operator-norm, and quantum-channel
definitions from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- Spectral (`ℓ²` operator) norm on finite-dimensional complex matrices via
  `Matrix.Norms.L2Operator` (`Mathlib.Analysis.CStarAlgebra.Matrix`) and `Matrix.l2_opNorm_one_le`
  (`TauCeti.Analysis.Matrix.L2OpNorm`).
- Matrix trace norm (`Matrix.traceNorm`), polar decomposition (`Matrix.exists_unitary_polar`),
  variational characterization (`Matrix.traceNorm_eq_max_re_trace`), and norm inequalities from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition` and
  `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`.
- Unitary conjugation channels `unitaryChannel` as a transparent `public noncomputable abbrev`
  referencing `Cslib.Quantum.densityConj`
  (`CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry`).
- Matrix exponential (`NormedSpace.exp`) and matrix exponential identities from
  `Mathlib.Analysis.Normed.Algebra.MatrixExponential`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1805_08385/MixingLemma.lean` | Diamond norm (`diamondNorm`), subadditivity, Berry et al. Lemma 7, and **Lemma 1** (`mixing_lemma`). |
| `Papers/arxiv_1805_08385/ProductFormula.lean` | Exponential tail bound (**Lemma 5**, `exp_tail_bound`), ideal/Suzuki product formulas, Taylor series, and **Theorem 1** (`randomized_first_order_error_bound`). |
| `Papers/arxiv_1805_08385/MultiIndex.lean` | Multi-index Taylor expansion of stage-ordered exponential products and exact nondegenerate/degenerate partitions. |
| `Papers/arxiv_1805_08385/RandomizationLemma.lean` | Combinatorial counting bijections and **Lemma 2** (`randomization_lemma`). |
| `Papers/arxiv_1805_08385/SuzukiStages.lean` | Recursive Suzuki stage weights/permutations, palindromic symmetry, and **Corollary 1** (`randomized_product_formula_nondeg`). |
| `Papers/arxiv_1805_08385/SuzukiOrder.lean` | Suzuki `(2k)`th-order accuracy (`permutedSuzuki_taylorTerm_eq_ideal`), **Lemma 4** (`idealDegTerm_norm_le`, `avgDegTerm_norm_le`), and **Lemma 3** (`avg_suzuki_fixed_order_error_bound`). |
| `Papers/arxiv_1805_08385/MainBounds.lean` | **Theorem 2** (`randomized_higher_order_error_bound`), single-segment bound (`randomized_higher_order_one_segment_bound`), Section 5 deterministic/complexity comparisons, and non-commuting Pauli joint-hypothesis witnesses. |

## Paper-to-Lean Result Map

All declarations live in `namespace Papers.arxiv_1805_08385`:

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Lemma 1 (`lem:mix`, lines 260–271) | `mixing_lemma` | Generalizes to arbitrary `U_j` and nonnegative `p_j` summing to `1`. |
| Theorem 1 (`thm:frst`, lines 291–315) | `randomized_first_order_error_bound` | Exact Eq. (`eq:randpf1error`) for `0 < r` and Hermitian `H_j`. |
| First-order segment scaling (line 317) | `first_order_segments_sufficient` | Explicit `O((Λ \|t\| L)^{3/2} / ε^{1/2})` segment bound achieving error `≤ ε`. |
| Lemma 2 (`lem:randlemma`, lines 358–365) | `randomization_lemma` | Generalizes to arbitrary `s : ℕ` and arbitrary matrices `H_j`. |
| Corollary 1 (`cor:randpf`, lines 406–413) | `randomized_product_formula_nondeg` | Exact Eq. (`eq:nondegpf`) for all `k, s : ℕ`. |
| Lemma 3 (`lem:bterm`, lines 430–445) | `avg_suzuki_fixed_order_error_bound`, `avg_suzuki_fixed_order_error_bound_stronger` | Exact Eq. (`eq:rand_fix`) and stronger Eq. (`eq:stronger`) for `1 ≤ k`. |
| Lemma 4 (`lem:degbound`, lines 449–462) | `idealDegTerm_norm_le`, `avgDegTerm_norm_le` | Exact Eqs. (`eq:degideal`) and (`eq:degavg`). |
| Lemma 5 (`lem:tail`, lines 541–547) | `exp_tail_bound`, `real_exp_tail_bound` | Exact complex exponential tail bound for all `x : ℂ`, `κ : ℕ`. |
| Theorem 2 (`thm:main`, lines 551–574) | `randomized_higher_order_error_bound`, `randomized_higher_order_one_segment_bound` | Exact Eqs. (568)–(571) and (`eq:oneseg`) for `1 ≤ k`, `0 < r`, Hermitian `H_j`. |
| Deterministic diamond-norm bound (Eq. 663) | `deterministic_higher_order_error_bound` | Exact non-asymptotic diamond-norm bound for deterministic `S_{2k}^σ`. |
| Higher-order segment scaling & crossover (Section 5, lines 632–703) | `higher_order_segments_sufficient`, `rand_segments_branch1_eq`, `rand_segments_branch2_eq`, `complexity_crossover_iff`, `randomized_strictly_improves_exponent` | Explicit segment count achieving error `≤ ε`, Eq. (643) identities, `t/ε ≤ L^{2k}` crossover, and strict exponent improvement `1/(4k+1) < 1/(2k+1) < 1/(2k)`. |
| Non-vacuity witnesses | `nonvacuity_witness_mixing_lemma`, `nonvacuity_witness_first_order`, `nonvacuity_witness_higher_order`, `pauliX_mul_pauliZ_ne` | Concrete instantiation on non-commuting `2 × 2` Pauli matrices `X, Z`. |

## Scope & Conventions

- Positive-integer parameters `k ∈ ℕ` (for `S_{2k}`) and `r ∈ ℕ` (segment count in `V(-it)`
  divided into `r` steps of size `-it/r`) are written with explicit `1 ≤ k` and `0 < r`
  hypotheses, matching the paper's convention `ℕ = {1, 2, …}` for orders and segment counts.
- In `mixing_lemma`, `randomization_lemma`, `randomized_product_formula_nondeg`,
  `idealDegTerm_norm_le`, `avgDegTerm_norm_le`, and `avg_suzuki_fixed_order_error_bound`,
  hypotheses unused by the algebraic/combinatorial proof (such as unitarity of `U_j` in Lemma 1 or
  Hermiticity of `H_j` in Lemmas 2–4) are omitted so the theorems hold in full generality while
  directly specializing to the Hermitian/unitary setting of Theorems 1 and 2.
- Section 6 (`sec:numerics`) reports numerical experiments and plots for the Heisenberg spin chain
  and is outside the formalization scope.
