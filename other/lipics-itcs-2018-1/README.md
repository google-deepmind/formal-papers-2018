# Barriers for Rank Methods in Arithmetic Complexity

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2018.1`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Klim Efremenko, Ankit Garg, Rafael Oliveira, and Avi Wigderson, *Barriers for Rank Methods in Arithmetic Complexity* (LIPIcs ITCS 2018, Article No. 1, DOI: `10.4230/LIPIcs.ITCS.2018.1`).

## Source & Attribution

- **Title**: *Barriers for Rank Methods in Arithmetic Complexity*
- **Author(s)**: Klim Efremenko, Ankit Garg, Rafael Oliveira, Avi Wigderson
- **Copyright**: Copyright © Klim Efremenko, Ankit Garg, Rafael Oliveira, Avi Wigderson (retained under CC BY 3.0).
- **Source**: `lipics-itcs-2018-1`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2018.1; LIPIcs ITCS 2018
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves every numbered definition, lemma, proposition, theorem, and corollary in the paper — including both the tensor rank barrier (Theorems 1 and 3, Corollary 4) and a complete self-contained proof of the Waring rank barrier (Theorem 2) — inside `namespace Papers.lipics_itcs_2018_1` with zero `sorry`s under standard Lean axioms.

### Module Structure

- [`Papers/lipics_itcs_2018_1/Defs.lean`](Papers/lipics_itcs_2018_1/Defs.lean): Core definitions and semantic API covering sub-additive measures, `S`-complexity, rank methods (Section 1.1), `Ten_{n,d}(F)` built directly on `Matrix.outerProd` / `Matrix.cpRank` from `PaperLib.LinearAlgebra.TensorProduct.Rank`, `poly_{n,d}(F)` built on `MvPolynomial.restrictTotalDegree`, homogeneous and set-multilinear components (Definitions 5 and 6), matrix-set and symbolic rank (Definition 8), coefficient spaces (Definition 12), and set-multilinear rank (Definition 15).
- [`Papers/lipics_itcs_2018_1/MatrixSpaces.lean`](Papers/lipics_itcs_2018_1/MatrixSpaces.lean): Schwartz–Zippel–DeMillo–Lipton (Lemma 7, proved via `PaperLib.Algebra.MvPolynomial.MultiplicitySchwartzZippel`), minor characterization of matrix rank, symbolic rank of matrix subspaces (Proposition 9), rank upper bound on polynomial matrices (Lemma 10), and `rank(span(U ⊗ V)) = min(dim U, dim V)` (Proposition 11).
- [`Papers/lipics_itcs_2018_1/CoeffSpaces.lean`](Papers/lipics_itcs_2018_1/CoeffSpaces.lean): Coefficient-space subadditivity and outer-product containment, dimension bound `dim 𝒞(f) ≤ n^d` for homogeneous set-multilinear vectors (Proposition 13), outer-product coefficient-space rank bound `rank 𝒞(f ⊗ g) ≤ min(n^{d_f}, n^{d_g})` (Corollary 14), and the homogeneous degree-`k` dimension bound `dim 𝒞(f) ≤ (n + k).choose k`.
- [`Papers/lipics_itcs_2018_1/SymbolicDecomp.lean`](Papers/lipics_itcs_2018_1/SymbolicDecomp.lean): Purely algebraic multivariate-polynomial proof of the Symbolic Matrix Decomposition Lemma (Lemma 16) over any infinite field, homogeneous complementary-degree rank-1 decomposition, bipartition decomposition of `H_{[d]}^{SM}[p ⋅ q]`, and the set-multilinear rank upper bound `sm-rank(M) ≤ r ⋅ 2^d` (Lemma 17).
- [`Papers/lipics_itcs_2018_1/RankBarriers.lean`](Papers/lipics_itcs_2018_1/RankBarriers.lean): Abstract sub-additive and CP-rank lower bounds (Section 1.1), tensor rank upper bounds (Theorem 3), barrier ratios (Corollary 4, Theorem 1, and the `d = 3` `8n` specialization), Waring rank upper bounds and barrier (Theorem 2), and non-degenerate unconditional witnesses over `ℚ`.

## Statement-by-Statement Alignment

| Source Label | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Sub-additive measure & lower bound | `paper.md:73-109` | `Papers.lipics_itcs_2018_1.IsSubadditiveMeasure`, `isSubadditiveMeasure_rankMeasure`, `measure_le_sComplexity_mul_setMeasure`, `div_setMeasure_le_sComplexity`, `rankMeasure_le_cpRank_mul_setMeasure` | `Defs.lean`, `RankBarriers.lean` | Proved | Standard Lean axioms | Includes `Matrix.cpRank` specialization |
| Theorem 1 (Tensor rank barrier) | `paper.md:132` | `Papers.lipics_itcs_2018_1.theorem_1_tensor_rank_barrier`, `tensor_rank_barrier_three` | `RankBarriers.lean` | Proved | Standard Lean axioms | Proved over any infinite field `F` |
| Theorem 2 (Waring rank barrier) | `paper.md:154` | `Papers.lipics_itcs_2018_1.waring_rank_upper_bound`, `theorem_2_waring_rank_barrier` | `RankBarriers.lean` | Proved | Standard Lean axioms | Complete proof over any field of char. 0; see Formalization Notes for OCR typo in `paper.md:154` |
| Theorem 3 (Tensor rank upper bounds) | `paper.md:200-258` | `Papers.lipics_itcs_2018_1.tensor_rank_upper_bound` | `RankBarriers.lean` | Proved | Standard Lean axioms | Holds for all `m, n, d : ℕ` over any infinite field `F` |
| Corollary 4 (Flattening barrier) | `paper.md:261-267` | `Papers.lipics_itcs_2018_1.corollary_4_tensor_rank_barrier`, `tensor_rank_barrier_mul` | `RankBarriers.lean` | Proved | Standard Lean axioms | Both multiplicative and ratio forms |
| Definition 5 (Homogeneous components) | `paper.md:296-302` | `Papers.lipics_itcs_2018_1.homogeneousLe`, `matrixHomogeneous`, `matrixHomogeneousLe` | `Defs.lean` | Defined | Standard Lean axioms | Built on `MvPolynomial.homogeneousComponent` |
| Definition 6 (Homogeneous set-multilinear components) | `paper.md:304` | `Papers.lipics_itcs_2018_1.IsSetMultilinearMonomial`, `IsSetMultilinear`, `setMultilinearComponent`, `matrixSetMultilinearComponent` | `Defs.lean` | Defined | Standard Lean axioms | For variable partition `Fin d × Fin n` |
| Lemma 7 (Schwartz–Zippel–DeMillo–Lipton) | `paper.md:308-312` | `Papers.lipics_itcs_2018_1.schwartz_zippel_card`, `schwartz_zippel`, `schwartz_zippel_prob`, `exists_eval_ne_zero_of_infinite` | `MatrixSpaces.lean` | Proved | Standard Lean axioms | Derived via `PaperLib.Algebra.MvPolynomial.MultiplicitySchwartzZippel` |
| Definition 8 (Rank of a set of matrices) | `paper.md:324-330` | `Papers.lipics_itcs_2018_1.matrixSetRank`, `symbolicRank` | `Defs.lean` | Defined | Standard Lean axioms | Defined via `sSup (Matrix.rank '' ℳ)` |
| Proposition 9 (Symbolic rank of a matrix space) | `paper.md:333-337` | `Papers.lipics_itcs_2018_1.symbolicRank_basis_eq_matrixSetRank`, `symbolicRank_span_eq_matrixSetRank` | `MatrixSpaces.lean` | Proved | Standard Lean axioms | Basis indexed by arbitrary finite `ι` (correcting the reused `m` index typo in `paper.md:333`) |
| Lemma 10 (Rank upper bound on polynomial matrices) | `paper.md:341` | `Papers.lipics_itcs_2018_1.symbolicRank_le_of_forall_eval_rank_le`, `symbolicRank_eq_matrixSetRank_range_eval` | `MatrixSpaces.lean` | Proved | Standard Lean axioms | Proved over any infinite field `F` |
| Proposition 11 (`rank(span(U ⊗ V)) = min(r, s)`) | `paper.md:345-349` | `Papers.lipics_itcs_2018_1.matrixSetRank_outerProdSpan`, `matrixSetRank_outerProdSpan_le` | `MatrixSpaces.lean` | Proved | Standard Lean axioms | Proved for rectangular `m × k` over any field `F` |
| Definition 12 (Coefficient space) | `paper.md:355-361` | `Papers.lipics_itcs_2018_1.coeffMatrix`, `coeffSpace`, `vecCoeff`, `vecCoeffSpace` | `Defs.lean` | Defined | Standard Lean axioms | Spanned over `F` by monomial coefficient matrices/vectors |
| Proposition 13 (`dim 𝒞(f) ≤ n^d`) | `paper.md:364-368` | `Papers.lipics_itcs_2018_1.finrank_vecCoeffSpace_setMultilinear_univ_le`, `finrank_vecCoeffSpace_setMultilinear_le` | `CoeffSpaces.lean` | Proved | Standard Lean axioms | Generalized to arbitrary subpartition `S ⊆ Fin d` |
| Corollary 14 (`rank 𝒞(f ⊗ g) ≤ min(n^{d_f}, n^{d_g})`) | `paper.md:372-376` | `Papers.lipics_itcs_2018_1.matrixSetRank_coeffSpace_vecMulVec_setMultilinear_le` | `CoeffSpaces.lean` | Proved | Standard Lean axioms | Follows from `matrixSetRank_coeffSpace_vecMulVec_le` and Proposition 13 |
| Definition 15 (Set-multilinear rank) | `paper.md:386-399` | `Papers.lipics_itcs_2018_1.HasSetMultilinearDecomp`, `smRank` | `Defs.lean` | Defined | Standard Lean axioms | Defined via `sInf {r | HasSetMultilinearDecomp M r}` |
| Lemma 16 (Symbolic matrix decomposition) | `paper.md:401-443` | `Papers.lipics_itcs_2018_1.symbolic_matrix_decomp`, `symbolic_matrix_decomp_eq`, `homogeneous_matrix_decomp` | `SymbolicDecomp.lean` | Proved | Standard Lean axioms | Proved over any infinite field `F` via pure polynomial truncation |
| Lemma 17 (Set-multilinear rank bound) | `paper.md:446-463` | `Papers.lipics_itcs_2018_1.smRank_le_of_symbolicRank_le`, `hasSetMultilinearDecomp_of_symbolicRank_le` | `SymbolicDecomp.lean` | Proved | Standard Lean axioms | Proved over any infinite field `F` |
| Non-degenerate witnesses | — | `Papers.lipics_itcs_2018_1.tensor_rank_barrier_witness`, `waring_rank_barrier_witness` | `RankBarriers.lean` | Proved | Standard Lean axioms | Concrete witnesses over `ℚ` verifying joint hypotheses |

## Formalization Notes

- **Field hypotheses**: Section A.1 (`paper.md:285`) adopts algebraically closed characteristic-zero fields for exposition while noting that the results hold over arbitrary infinite fields. All tensor-rank and matrix-space results (Proposition 9, Lemma 10, Lemma 16, Lemma 17, Theorem 3, Corollary 4, Theorem 1) are proved in Lean over any infinite field `[Field F] [Infinite F]` (and Propositions 11, 13, and Corollary 14 over any `[Field F]`). Theorem 2 (Waring rank barrier) is proved over any field of characteristic zero `[Field F] [CharZero F]`, where the multinomial coefficients appearing in the expansion of `(a₀ + ∑ aᵢ Xᵢ)^d` are nonzero.
- **Minor notation and transcription notes**:
  - In Proposition 9 (`paper.md:333`), the basis length is denoted `m`, colliding with the matrix dimension `m`; the formalization indexes a basis of `ℳ ⊆ Mat_m(F)` by an arbitrary finite type `ι` (`b : Module.Basis ι F ℳ`).
  - In Theorem 2 (`paper.md:154`), the OCR transcription omits the lower index of the binomial coefficient, printing `(d+1) · (^{n+⌊d/2⌋})`. The mathematically intended bound from the published ITCS 2018 paper (and matching the degree-`≤ ⌊d/2⌋` monomial count in `n + 1` affine parameters) is `(d + 1) · (n + ⌊d/2⌋).choose ⌊d/2⌋`, which is proved in full in `waring_rank_upper_bound` and `theorem_2_waring_rank_barrier`.
  - In Section 1.1 prose (`paper.md:103`), the scale-invariance property of a rank method is printed as `L(bg) = L(g)`; since `L` is linear (`L(bg) = b · L(g)`), it is the rank measure `μ_L(bg) = rank(L(bg)) = μ_L(g)` that is scale-invariant for `b ≠ 0`, formalized as `rankMeasure_smul`.
