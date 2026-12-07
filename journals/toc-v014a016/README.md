# On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree

> This formalization is of the published version of the paper (DOI `10.4086/toc.2018.v014a016`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Neeraj Kayal, Chandan Saha, and Sébastien Tavenas (2018),
*On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree*,
Theory of Computing 14(16), pp. 1–47.

All definitions, intermediate lemmas, and headline theorems live in
`namespace Papers.toc_v014a016` and are proved completely (`0` `sorry`s) under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms.

## Source & Attribution

- **Title**: *On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree*
- **Author(s)**: Neeraj Kayal, Chandan Saha, Sébastien Tavenas
- **Copyright**: Copyright © Neeraj Kayal, Chandan Saha, Sébastien Tavenas (retained under CC BY 3.0).
- **Source**: `toc-v014a016`; DOI: https://doi.org/10.4086/toc.2018.v014a016; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

This formalization builds directly on canonical polynomial, formula, determinant, and iterated
matrix multiplication carriers from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.Circuits.Arithmetic.SPFormula` (`SPFormula`, `SPFormula.polynomial`, `SPFormula.size`)
- `CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial` (`immPoly`)
- `CslibFrontier.Computability.Circuit.Arithmetic.Determinant` (`genericMatrix`,
  `genericMatrix_eq_map_rename`)
- `Mathlib.RingTheory.MvPolynomial.Homogeneous`, `Mathlib.RingTheory.MvPolynomial.PDeriv`,
  `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`,
  `Mathlib.Combinatorics.SetFamily.LYM` (Sperner's theorem via `IsAntichain.card_le_choose`)

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/toc_v014a016.lean` | Umbrella module re-exporting all submodules |
| `Papers/toc_v014a016/Defs.lean` | Proposition 3.1 estimates, `Z`-degree & `Z`-support (§3.1), multi-`r`-ic certified formulas (Defs 1.1, 3.2, 3.3, Prop 3.4) |
| `Papers/toc_v014a016/Circuits.lean` | Multi-`r`-ic `ΣΠΣ` (`DepthThreeCircuit`), `ΣΠΣΠ` (`DepthFourCircuit`), `ΠΣΠ` (`PiSigmaPiCircuit`), `MultiRABP`, restrictions |
| `Papers/toc_v014a016/FormulaExtract.lean` | `HasForm`, uniform homogeneity, binarization, node extraction (Proposition 4.3) |
| `Papers/toc_v014a016/HomogeneousDecomp.lean` | Log-product decomposition for homogeneous multi-`r`-ic formulas (Lemma 4.2, Corollary 4.4) |
| `Papers/toc_v014a016/ConstDepthDecomp.lean` | Constant-product-depth balanced decomposition (Def 5.2, Lemmas 5.1, 5.3, 5.5, Claims 5.4, 5.6) |
| `Papers/toc_v014a016/HomogeneousLowerBound.lean` | Extremal monomials (Def 4.5), Sperner (Thm 4.7), Lemmas 4.6, 4.8, 4.9, Claim 4.10, Prop 4.11, **Theorems 1.2 & 1.3** |
| `Papers/toc_v014a016/IMMProjection.lean` | `IMM` restriction monotonicity and injective projection of `IMM` from `Det` |
| `Papers/toc_v014a016/DepthThree.lean` | Skewed partial derivatives (Prop 6.1, Lemma 6.2), Lemma 6.3, Theorem 6.4, **Theorem 1.7**, **Corollary 1.8** |
| `Papers/toc_v014a016/ShiftedSkewedPartials.lean` | Shifted skewed partials (Def 7.2, Prop 7.3, Lemma 7.4) and `ΠΣΠ` hard polynomial `P_{n, α, k, r}` |
| `Papers/toc_v014a016/LowSupportBounds.lean` | Hamming packing (Claim 7.10), Lemmas 7.5 & 7.9, Claim 7.7, Theorems 7.6 & 7.8, **Theorem 1.9** |
| `Papers/toc_v014a016/RandomRestrictions.lean` | Permutation-restriction support reduction (Claim 8.4, Lemmas 8.1 & 8.2), `IMMP` restriction onto `P_{n, α, k, r}` |
| `Papers/toc_v014a016/DepthFourABP.lean` | Explicit `O(N * r)` multi-`r`-ic ABP `immPowABP` computing `IMMP` |
| `Papers/toc_v014a016/DepthFour.lean` | **Theorem 1.4**, **Corollary 1.5**, **Theorem 1.6**, and joint non-vacuity witnesses over `ℚ` |

## Paper-to-Lean Correspondence

| Paper item | Lean declaration(s) in `Papers.toc_v014a016` |
| :--- | :--- |
| Definition 1.1 (Multi-`r`-ic formulas & circuits) | `IsMultiRFormula`, `IsMultiScalarFormula`, `DepthThreeCircuit.IsMultiR`, `DepthFourCircuit.IsMultiR`, `MultiRABP.IsMultiR` |
| **Theorem 1.2** (Homogeneous multi-`r`-ic formula lower bound) | `theorem_1_2_lower_bound`, `theorem_1_2` |
| **Theorem 1.3** & Remark 5.7 (Constant product-depth lower bound) | `theorem_1_3_explicit`, `theorem_1_3` |
| **Theorem 1.4** (Multi-`r`-ic `ΣΠΣΠ` lower bound for `IMM_{n, d}`) | `theorem_1_4`, `theorem_1_4_asymptotic` |
| **Corollary 1.5** (Multi-`r`-ic `ΣΠΣΠ` lower bound for `Det_n`) | `corollary_1_5` |
| **Theorem 1.6** (Multi-`r`-ic ABP vs. `ΣΠΣΠ` separation) | `immPowABP`, `immPowABP_size`, `immPowABP_isMultiR`, `immPowABP_polynomial`, `theorem_1_6` |
| **Theorem 1.7** (Multi-`r`-ic `ΣΠΣ` lower bound for `IMM_{n, d}`) | `theorem_1_7` |
| **Corollary 1.8** (Multi-`r`-ic `ΣΠΣ` lower bound for `Det_n`) | `corollary_1_8` |
| **Theorem 1.9** (Multi-`r`-ic low-support `ΣΠΣΠ` vs. `ΠΣΠ` separation) | `theorem_1_9` |
| Proposition 3.1 (Binomial and exponential bounds) | `div_pow_le_choose`, `choose_le_exp_mul_div_pow`, `centralBinom_lower_bound`, `centralBinom_upper_bound`, `choose_half_le_two_pow_div_sqrt`, `choose_half_ge_two_pow_div_two_sqrt`, `one_add_le_exp`, `exp_le_one_add_two_mul` |
| Section 3.1 (`Z`-degree, `Z`-support, projections) | `zDegree`, `monomialZSupp`, `polyZSuppSize`, `zDegree_le_mul_polyZSuppSize`, `IsIsomorphicPoly`, `zeroOut` |
| Definitions 3.2, 3.3 & Proposition 3.4 | `IsMultiRPoly`, `IsMultiRFormula`, `CertifiedFormula`, `exists_certifiedFormula` |
| Lemma 4.2, Proposition 4.3, Corollary 4.4 | `CertifiedFormula.extractNode`, `log_product_decomp`, `log_product_decomp_cor` |
| Definition 4.5, Lemma 4.6, Theorem 4.7, Lemmas 4.8–4.9, Claim 4.10, Proposition 4.11 | `IsExtremalMonomial`, `extremalMonomials`, `sperner_theorem`, `lemma_4_8`, `claim_4_10`, `lemma_4_9`, `lemma_4_6`, `targetPolyP`, `targetPolyP_depthThree_upper_bound` |
| Lemma 5.1, Definition 5.2, Lemma 5.3, Claim 5.4, Lemma 5.5, Claim 5.6 | `IsBalanced`, `exists_balanced_product_node`, `balanced_decomp`, `greedy_fresh_step`, `hasForm_of_isBalanced`, `const_depth_decomp` |
| Proposition 6.1, Lemma 6.2, Lemma 6.3, Theorem 6.4 | `skpSpace`, `skpComplexity`, `skpComplexity_add_le`, `skpComplexity_depthThree_le`, `depthThreeHardPoly`, `lemma_6_3`, `theorem_6_4_strong`, `theorem_6_4` |
| Definition 7.2, Proposition 7.3, Lemma 7.4 | `sspSpace`, `sspComplexity`, `sspComplexity_add_le`, `sspComplexity_depthFour_le`, `sspHardPoly`, `sspHardPoly_piSigmaPi` |
| Lemma 7.5, Theorem 7.6, Claim 7.7, Theorem 7.8, Lemma 7.9, Claim 7.10 | `exists_hamming_packing`, `sspComplexity_sspHardPoly_ge_strong`, `sspComplexity_sspHardPoly_ge`, `claim_7_7`, `theorem_7_6`, `theorem_7_8` |
| Lemmas 8.1–8.2, Claim 8.4, Eq. (8.7) | `claim_8_4_factorial`, `claim_8_4_perm`, `immPow`, `immRestriction`, `projection_immPow_immRestriction`, `lemma_8_1`, `exists_low_support_restriction` |
| Joint non-vacuity witnesses over `ℚ` | `witness_theorem_1_2`, `witness_det_depthThree_and_depthFour` |
