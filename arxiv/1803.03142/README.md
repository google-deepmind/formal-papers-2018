# Local Automorphisms on Finite-Dimensional Lie and Leibniz Algebras (`arXiv:1803.03142v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shavkat Ayupov and Karimbergen Kudaybergenov, *"Local automorphisms on finite-dimensional Lie and Leibniz algebras"* (`arXiv:1803.03142v2`).

## Scope

All formalizations are `sorry`-free and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external theorem axioms, including the Šemrl square-zero preserver classification `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl` (`PaperLib/Algebra/Lie/SpecialLinear/SquareZeroPreserver.lean`), used in Sections 2 and 3.

All Section 4 results (`Filiform.lean`), the shared definitions and `sl`-simplicity/Killing infrastructure (`Defs.lean`), the semidirect product, triangular block decomposition, highest-weight, Taylor exponential lift, polynomial-rigidity, and Lieization Levi-splitting modules (`Semidirect.lean`, `LeibnizBlocks.lean`, `SlHighestWeight.lean`, `LeibnizModules.lean`, `LeibnizPolynomialRigidity.lean`, `LeibnizLieization.lean`), and all concrete non-vacuity witnesses (`isFiliform_heisenberg`, `three_le_finrank_heisenberg`, `heisenberg_exists_isProperLocalAutomorphism`, `isSimpleRightLeibniz_sl2_adjoint`, `lieization_sl2_adjoint_equiv`) also rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local automorphisms on finite-dimensional Lie and Leibniz algebras*
- **Author(s)**: Shavkat Ayupov, Karimbergen Kudaybergenov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.03142v2 (`arXiv:1803.03142v2`, submitted 2018-03-07, revised 2018-03-10); arXiv math.RA (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Defs.lean`](Papers/arxiv_1803_03142/Defs.lean): `IsLocalAssocAut`, `IsAssocAntiAut`, `IsLieAntiAut`, matrix transpose similarity (`matrix_isSimilar_transpose`), `sl_isKilling`, `sl_isSimple`, and `IsStronglyRegular` / `stronglyRegularElement` (`IsStronglyRegular.centralizer_eq_diagonalCartan`, `centralizer_stronglyRegularElement_eq_diagonalCartan`).
- [`SpecialLinear.lean`](Papers/arxiv_1803_03142/SpecialLinear.lean): Section 2 characterization of local associative automorphisms of `Matrix (Fin n) (Fin n) K`, square-zero preservers on `sl (Fin n) K`, Lie automorphisms of `sl (Fin n) K` via Jordan normal form, and local Lie automorphisms of `sl (Fin n) K`.
- [`Semidirect.lean`](Papers/arxiv_1803_03142/Semidirect.lean): right Leibniz semidirect products `RightLeibnizSemidirect G V`, two-sided ideals `IsRightLeibnizIdeal`, simplicity `IsSimpleRightLeibniz`, and `isSimpleRightLeibniz_rightLeibnizSemidirect_iff`.
- [`LeibnizBlocks.lean`](Papers/arxiv_1803_03142/LeibnizBlocks.lean): kernel invariance and triangular block decomposition (`blockS`, `blockV`, `blockSV`, `localBlockS`, `localBlockV`, `localBlockSV`, `rightLeibnizEquivOfBlock`) on `RightLeibnizSemidirect G V`.
- [`SlHighestWeight.lean`](Papers/arxiv_1803_03142/SlHighestWeight.lean): elementary `diagonalCartan` highest-weight and `sl₂`-chain theory for finite-dimensional irreducible nontrivial `sl (Fin n) K`-modules.
- [`LeibnizModules.lean`](Papers/arxiv_1803_03142/LeibnizModules.lean): Taylor exponential `rightLeibnizExpDeriv` of locally nilpotent right Leibniz derivations and lifts of transvections (`liftTransvectionSemidirect`) and `GL_n(K)` conjugations (`liftGLSemidirect`) to `RightLeibnizSemidirect (sl (Fin n) K) V`.
- [`LeibnizAutomorphisms.lean`](Papers/arxiv_1803_03142/LeibnizAutomorphisms.lean): Section 3 reduction lemmata `lm0_pos`, `lm0` (Lemma 3.2), `spi` (Lemma 3.3), `lm1` (Lemma 3.4), and `lm2` (Lemma 3.5).
- [`LeibnizPolynomialRigidity.lean`](Papers/arxiv_1803_03142/LeibnizPolynomialRigidity.lean): `sl_lie_self_eq_zero_linear_eq_smul_id`, `polynomial_linear_ratio_eq_const`, `sl_lieModuleHom_bijective_of_ne_zero`, transvection polynomial expansion `blockV_liftTransvectionSemidirect_eq_sum`, and `submodule_invariant_of_forall_single_mem`.
- [`LeibnizRigidity.lean`](Papers/arxiv_1803_03142/LeibnizRigidity.lean): Section 3 identity-block and negative-transpose-block rigidity lemmata `lm3` (Lemma 3.6) and `lm4` (Lemma 3.7).
- [`LeibnizLieization.lean`](Papers/arxiv_1803_03142/LeibnizLieization.lean): Lieization quotient `RightLeibnizLieization R A`, simplicity transfer `IsSimpleRightLeibniz.of_equiv`, and Levi splitting `exists_rightLeibnizSemidirect_equiv_of_lieization_sl`.
- [`LeibnizLocal.lean`](Papers/arxiv_1803_03142/LeibnizLocal.lean): Theorem 3.1 on `RightLeibnizSemidirect (sl (Fin n) K) V` (`isLocalAutomorphism_rightLeibnizSemidirect_sl_iff`), Theorem 3.1 for general finite-dimensional simple right Leibniz algebras with Lieization isomorphic to `sl (Fin n) K` (`isLocalAutomorphism_simpleRightLeibniz_of_lieization_sl`), and the joint non-vacuity witnesses `isSimpleRightLeibniz_sl2_adjoint` and `lieization_sl2_adjoint_equiv`.
- [`Filiform.lean`](Papers/arxiv_1803_03142/Filiform.lean): Section 4 definition `IsFiliform`, self-contained proof of Vergne's adapted basis theorem (`exists_vergneBasis_of_isFiliform`), `filiformOp_isLieAutomorphism_iff` (Lemma 4.2), `filiformOp_zero_isProperLocalAutomorphism` (Lemma 4.3), `exists_isProperLocalAutomorphism_of_isFiliform` (Theorem 4.1), and the Heisenberg non-vacuity witnesses `isFiliform_heisenberg`, `three_le_finrank_heisenberg`, and `heisenberg_exists_isProperLocalAutomorphism`.

## Source Correspondence

| Source Reference (`arXiv:1803.03142v2`) | Lean 4 Declaration (`Papers.arxiv_1803_03142`) | Module |
| :--- | :--- | :--- |
| Section 2, Theorem 2.1 | `localAssocAut_matrix_iff_exists_gl`, `localAssocAut_matrix_iff` | `SpecialLinear.lean` |
| Section 2, Theorem 2.2 | `squareZeroPreserver_sl_iff` (via `semrl_squareZero_preserver_sl`) | `SpecialLinear.lean` |
| Section 2, Theorem 2.3 | `isLocalAutomorphism_sl_iff`, `isLocalAutomorphism_sl_iff_lieEquiv_or_isLieAntiAut` | `SpecialLinear.lean` |
| Section 3, Semidirect & simplicity defs | `RightLeibnizSemidirect`, `IsSimpleRightLeibniz`, `isSimpleRightLeibniz_rightLeibnizSemidirect_iff` | `Semidirect.lean` |
| Section 3, Lieization & Levi splitting | `RightLeibnizLieization`, `exists_rightLeibnizSemidirect_equiv_of_lieization_sl` | `LeibnizLieization.lean` |
| Section 3, Theorem 3.1 | `isLocalAutomorphism_rightLeibnizSemidirect_sl_iff`, `isLocalAutomorphism_simpleRightLeibniz_of_lieization_sl` | `LeibnizLocal.lean` |
| Section 3, Lemma 3.2 | `lm0`, `lm0_pos`, `lm0_diagonalCartan`, `lm0_single` | `LeibnizAutomorphisms.lean` |
| Section 3, Lemma 3.3 | `spi`, `spi_blockV` | `LeibnizAutomorphisms.lean` |
| Section 3, Lemma 3.4 | `lm1` | `LeibnizAutomorphisms.lean` |
| Section 3, Lemma 3.5 | `lm2` | `LeibnizAutomorphisms.lean` |
| Section 3, Lemma 3.6 | `lm3` | `LeibnizRigidity.lean` |
| Section 3, Lemma 3.7 | `lm4` | `LeibnizRigidity.lean` |
| Section 3, Simple Leibniz non-vacuity | `isSimpleRightLeibniz_sl2_adjoint`, `lieization_sl2_adjoint_equiv` | `LeibnizLocal.lean` |
| Section 4, Vergne basis & eq. (10) | `exists_vergneBasis_of_isFiliform`, `vergneBasis_lie_penultimate_eq_zero` | `Filiform.lean` |
| Section 4, Theorem 4.1 | `exists_isProperLocalAutomorphism_of_isFiliform` | `Filiform.lean` |
| Section 4, Lemma 4.2 | `filiformOp_isLieAutomorphism_iff` | `Filiform.lean` |
| Section 4, Lemma 4.3 | `filiformOp_zero_isProperLocalAutomorphism` | `Filiform.lean` |
| Section 4, Filiform non-vacuity | `isFiliform_heisenberg`, `three_le_finrank_heisenberg`, `heisenberg_exists_isProperLocalAutomorphism` | `Filiform.lean` |

## Formalization Notes

No mathematical discrepancies or statement adjustments were required relative to `arXiv:1803.03142v2`; all 13 compiled theorems and lemmas are formalized directly (and in several cases generalized beyond `ℂ` to arbitrary algebraically closed fields of characteristic zero or fields with `2 ≠ 0`).
