# Product Decomposition of Periodic Functions in Quantum Signal Processing (`arXiv:1806.10236`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 formalization of the mathematical definitions, theorems, error bounds, and
applications in Jeongwan Haah, *Product Decomposition of Periodic Functions in Quantum Signal
Processing* (`arXiv:1806.10236`, *Quantum* 3, 190 (2019)), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Product Decomposition of Periodic Functions in Quantum Signal Processing*
- **Author(s)**: Jeongwan Haah
- **Copyright**: Copyright © 2018 Jeongwan Haah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.10236 (`arXiv:1806.10236`); DOI: https://doi.org/10.22331/q-2019-10-07-190
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, numerical error bound, and
application in Sections 1–6 and Appendix A of `main.tex` is
formalized and proved unconditionally under standard Lean axioms in namespace
`Papers.arxiv_1806_10236`.

Two non-theorem sections are outside formalization scope:

- Section 4.3 (`main.tex:990–1039`) gives an informal bit-operation RAM runtime commentary citing
  external root-finding and multiplication algorithms (Pan 1996, Harvey–van der Hoeven 2018); all
  underlying mathematical stability bounds and the bit-precision budget
  $R = O(N \log(N/\varepsilon))$ (`eq:Rest`) are formally proved in `RootSeparation.lean` and
  `AlgorithmAnalysis.lean`.
- Figure 1 (`main.tex:1168–1184`) is an empirical Wolfram Mathematica timing plot.

## Module Structure

| Module | Source Coverage | Key Formalized Contents |
| :--- | :--- | :--- |
| [Laurent.lean](Papers/arxiv_1806_10236/Laurent.lean) | Sec. 3.2, Def. 3 (`main.tex:409–435`) | Real, reciprocal, anti-reciprocal, real-on-circle, and pure Laurent polynomials; $f_\pm$ splitting; two-of-three theorem |
| [Defs.lean](Papers/arxiv_1806_10236/Defs.lean) | Sec. 1–2, Def. 1 (`main.tex:176–261`) | Pauli matrices, $|+\rangle$ amplitude, rank-1 projectors, matrix Laurent polynomials, $\mathcal{P}_n$, $\mathcal{E}_n$, $E_P(t)$, Eq. (1) |
| [Composition.lean](Papers/arxiv_1806_10236/Composition.lean) | Sec. 3, Thm. 2 (`main.tex:268–333`) | Existence & uniqueness of $F(t) = E_0 E_{P_1}(t)\cdots E_{P_n}(t)$, leading-coefficient projector formula, $t \mapsto t^2$ embedding |
| [Parity.lean](Papers/arxiv_1806_10236/Parity.lean) | Sec. 3.1 (`main.tex:335–403`) | Pauli parametrization of $SU(2)$ and $\mathcal{P}_n$; parity-constrained $Z$-rotation factorization |
| [Complementing.lean](Papers/arxiv_1806_10236/Complementing.lean) | Sec. 3.2, Lem. 4 (`main.tex:441–509`) & Sec. 5 (`main.tex:1145–1156`) | Fejér–Riesz factorization, complementing polynomials $c, d$, and even-exponent Fejér–Riesz reduction |
| [RootSeparation.lean](Papers/arxiv_1806_10236/RootSeparation.lean) | Sec. 4, Lem. 5 & Steps 1–3 (`main.tex:594–830`) | Discrete Fourier coefficient bound, root separation `m / (4 M d^2)`, dyadic approximation, root modulus bound, linear-factor perturbation |
| [AlgorithmAnalysis.lean](Papers/arxiv_1806_10236/AlgorithmAnalysis.lean) | Sec. 4, Steps 4–6 (`main.tex:619–647, 832–988`) | Matrix DFT recovery & perturbation, peeling-loop stability (exact constants $3, 6, 36, 76$), telescoping bound, $30\varepsilon$ end-to-end guarantee, `eq:Rest` bit precision |
| [JacobiAnger.lean](Papers/arxiv_1806_10236/JacobiAnger.lean) | Sec. 5 (`main.tex:1073–1136`) | Jacobi–Anger expansion `eq:JacobiAnger`, Bessel symmetries & decay `eq:JAbound`, pure partial sums, truncation bound |
| [MatrixInversion.lean](Papers/arxiv_1806_10236/MatrixInversion.lean) | Sec. 6, Lem. 6 (`main.tex:1216–1293`) | Pure anti-reciprocal Laurent polynomial `approxInverseLaurent`, binomial tail `eq:binomial`, error `eq:ckspoly`, uniform bound $2b'/\kappa$ |
| [Jordan.lean](Papers/arxiv_1806_10236/Jordan.lean) | App. A, Lem. 7 (`main.tex:1340–1405`) | Jordan's lemma for projectors and reflections, canonical 2D reflection block, block-encoding eigenvalue relation |
| [Witnesses.lean](Papers/arxiv_1806_10236/Witnesses.lean) | Non-vacuity witnesses | Concrete non-degenerate intended-domain joint-hypothesis witnesses for all headline theorems |

## Source-to-Lean Declaration Map

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1806_10236.*`) |
| :--- | :--- |
| Eq. (1) alternating QSP (`main.tex:209–226`) | `primitiveMatrix`, `alternating_control_eq_primitive_mul` |
| Definition 1: $\mathcal{P}_n$, $\mathcal{E}_n$ (`main.tex:235–261`) | `HasMatLaurentDegreeLe`, `HasMatLaurentDegree`, `memP`, `memE` |
| Theorem 2 (, `main.tex:268–333`) | `prodPrimitive_memE`, `composition_decomposition`, `projOfRankOne`, `last_projector_eq_projOfRankOne`, `substSq_memE` |
| Section 3.1 Parity constraints (, `main.tex:335–403`) | `existsUnique_pauli_of_mem_su2`, `su2FromPauli_memP`, `existsUnique_pauli_of_memP`, `parity_constraint_Z_eq`, `parity_constraint_decomposition` |
| Definition 3 (`main.tex:409–435`) | `IsRealLaurent`, `IsReciprocal`, `IsAntiReciprocal`, `IsRealOnCircle`, `IsPureLaurent`, `laurentPlus`, `laurentMinus`, `isRealOnCircle_iff_plus_minus_real`, `isRealLaurent_iff_isReciprocal_of_isRealOnCircle`, `isRealOnCircle_of_isReal_of_isReciprocal` |
| Lemma 4 (, `main.tex:441–509`) | `fejer_riesz_factorization`, `exists_complementing_polynomials`, `exists_complementing_polynomials_of_isPure` |
| Lemma 5 (, `main.tex:789–830`) | `discrete_fourier_coeff_eq`, `norm_coeff_le_of_bound_on_circle`, `root_separation` |
| Section 4 Steps 1–3 (`main.tex:594–786`) | `step1_rational_approx`, `step2_root_modulus_bound`, `step3_linear_product_perturbation`, `step3_eval_perturbation` |
| Section 4 Steps 4–6 (`main.tex:619–647, 832–988`) | `step4_dft_exact`, `step4_dft_perturbation`, `step5_leading_norm_ge`, `step5_projector_error`, `step5_coeff_recursion`, `step5_iterated_error`, `step6_product_telescoping`, `step6_end_to_end_accuracy`, `exists_bit_precision_bound` |
| Section 5 Jacobi–Anger (`main.tex:1073–1156`) | `besselJ_nat_eq_tsum`, `jacobiAnger_expansion`, `besselJ_symm_neg_arg`, `besselJ_symm_neg_index`, `besselJ_decay_bound`, `jacobiAngerPartialA_properties`, `jacobiAngerPartialB_properties`, `jacobiAnger_truncation_bound`, `even_exponent_fejer_riesz` |
| Section 6 Lemma 6 (, `main.tex:1216–1293`) | `approxInverseLaurent`, `approxInverseLaurent_properties`, `evalC_approxInverseLaurent_eq`, `binomial_truncation_bound`, `approx_inverse_error`, `approx_inverse_uniform_bound` |
| Appendix A Lemma 7 & block encoding (`main.tex:1340–1405`) | `IsOrthoProj`, `IsReflection`, `jordans_lemma`, `jordans_lemma_reflections`, `irreducible_two_dim_reflection_block`, `block_encoding_eigenvalue_relation` |

## Upstream Libraries Reused

- **Mathlib**: `LaurentPolynomial`, `Polynomial.roots`, `Matrix.unitaryGroup`,
  `Matrix.specialUnitaryGroup`, `Matrix.toEuclideanCLM` (C\*-algebra operator norm),
  `Complex.besselJ`, `LinearMap.IsSymmetric.eigenvectorBasis`.
- **TauCeti**: `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, `pauliCoord`,
  `pauli_mul_pauli`, `trace_pauli_mul_pauli`), `TauCeti.Algebra.Quaternion.ComplexMatrix`
  (`Quaternion.toComplexMatrix`, `exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup`),
  `TauCeti.Algebra.Polynomial.Laurent.Basic` and `.Coeff` (`TauCeti.laurentEval`).
- **CslibFrontier**: `CslibFrontier.Foundations.Combinatorics.BinomialTail`
  (`Cslib.sum_filter_le_abs_sub_choose_mul_pow_le`, used directly to prove `eq:binomial` in
  Lemma 6).
