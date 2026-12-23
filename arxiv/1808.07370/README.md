# The UP-Isomorphism Theorems for UP-algebras (`arXiv:1808.07370v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled definitions, examples, propositions, lemmas, and theorems in
`main.tex` (`arXiv:1808.07370v1`) formalize verbatim without
statement modifications or formalization notes.

## Source & Attribution

- **Title**: *The UP-Isomorphism Theorems for UP-algebras*
- **Author(s)**: Aiyared Iampan
- **Copyright**: Copyright © 2018 Aiyared Iampan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1808.07370 (`arXiv:1808.07370v1`); arXiv math.GM (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, example, proposition, lemma, and theorem in
`main.tex` (`arXiv:1808.07370v1`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero external axioms or `sorry`s.

- Reusable foundational definitions and cited preliminaries from Iampan (2017) (Section 1 of the
  paper) are formalized in `Papers/arxiv_1808_07370/Prerequisites/Logic/NonClassical/UPAlgebra/{Basic,Ideal,Hom}.lean` inside
  `namespace Papers.arxiv_1808_07370`.
- All original results of Section 2 (Main Results) and the finite Cayley-table examples of
  Section 1 are formalized inside `namespace Papers.arxiv_1808_07370` in
  `Papers/arxiv_1808_07370/{IsomorphismTheorems,Examples}.lean`.

## Module & Theorem Map

### Section 1: Introduction and Preliminaries

| Source item | Lean module & declaration(s) |
|:--- |:--- |
| Definition 1.1 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Papers.arxiv_1808_07370.UPAlgebra` |
| Example 1.2 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Papers.arxiv_1808_07370.UPAlgebra.powerType1` |
| Example 1.3 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Papers.arxiv_1808_07370.UPAlgebra.powerType2` |
| Example 1.4 (Eq. (1.1)) | `Papers.arxiv_1808_07370.Examples`: `FourElemUP`, `FourElemUP.instUPAlgebra` |
| Proposition 1.5 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `upOp_self`, `upOp_trans_zero`, `upOp_left_zero_of_eq_zero`, `upOp_right_zero_of_eq_zero`, `upOp_self_right`, `upOp_right_eq_zero_iff`, `upOp_upOp_self` |
| Theorem 1.6 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `ofThreeAxioms`, `threeAxioms_iff` |
| Definition 1.7 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Papers.arxiv_1808_07370.UPAlgebra.Ideal` |
| Example 1.8 (Eq. (1.2)) | `Papers.arxiv_1808_07370.Examples`: `FiveElemUP`, `FiveElemUP.instUPAlgebra`, `FiveElemUP.idealAB`, `FiveElemUP.idealAC` |
| Theorem 1.9 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.mem_of_upOp_mem`, `Ideal.subset_of_image_upOp_subset`, `Ideal.upOp_mem_right`, `Ideal.image_upOp_subset`, `Ideal.upOp_double_mem` |
| Theorem 1.10 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.instCompleteLattice`, `Ideal.mem_iInf`, `Ideal.span` |
| Definition 1.11 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Papers.arxiv_1808_07370.UPAlgebra.Subalgebra` |
| Proposition 1.12 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Subalgebra.ofNonemptyClosed`, `Subalgebra.exists_subalgebra_eq_iff_closed` |
| Theorem 1.13 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `Subalgebra.instCompleteLattice`, `Subalgebra.mem_iInf` |
| Theorem 1.14 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.image2_upOp_subset`, `Ideal.toSubalgebra` |
| Theorem 1.15 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.ofDoubleMem`, `Subalgebra.idealOfDoubleMem` |
| Definition 1.16 (Eq. (1.3)) | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.rel` |
| Definition 1.17 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Papers.arxiv_1808_07370.UPAlgebra.Con` |
| Proposition 1.18 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.toCon` |
| Theorem 1.19 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Con.zeroClassIdeal`, `Con.zeroClassSubalgebra`, `Con.exists_ideal_eq_classOf_iff`, `Con.exists_subalgebra_eq_classOf_iff` |
| Theorem 1.20 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Ideal`: `Ideal.zeroClass_toCon_eq`, `Ideal.exists_ideal_eq_classOf_toCon_iff`, `Ideal.exists_subalgebra_eq_classOf_toCon_iff`, `Ideal.Quotient`, `Ideal.Quotient.instUPAlgebra` |
| Definition 1.21 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom`: `Papers.arxiv_1808_07370.UPAlgebra.Hom`, `Papers.arxiv_1808_07370.UPAlgebra.Equiv`, `Hom.range`, `Hom.ker` |
| Theorem 1.22 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom`: `Equiv.refl`, `Equiv.symm`, `Equiv.trans` |
| Theorem 1.23 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom`: `Ideal.mkHom`, `Ideal.mkHom_surjective` |
| Proposition 1.24 (Eq. (1.4)) | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Basic`: `UPAlgebra.upLe`, `UPAlgebra.toPartialOrder`, `UPAlgebra.toOrderTop` |
| Theorem 1.25 | `Papers.arxiv_1808_07370.Prerequisites.Logic.NonClassical.UPAlgebra.Hom`: `Hom.map_upZero`, `Hom.map_upLe`, `Subalgebra.map`, `Hom.range`, `Subalgebra.comap`, `Hom.kerSubalgebra`, `Ideal.mapRange`, `Ideal.mapOfSurjective`, `Ideal.comap`, `Hom.ker`, `Hom.ker_eq_bot_iff_injective` |

### Section 2: Main Results (`Papers.arxiv_1808_07370.IsomorphismTheorems`)

| Source item | Lean declaration(s) |
|:--- |:--- |
| Theorem 2.1 (Eq. (2.1)) | `fundamentalHom`, `fundamentalHom_unique_fun`, `fundamental_theorem_of_up_homomorphisms`, `fundamentalEquivOfSurjective` |
| Theorem 2.2 | `firstIsomorphismEquiv`, `first_up_isomorphism_theorem` |
| Lemma 2.3 | `satCarrier`, `satSubalgebra` |
| Theorem 2.4 (Eq. (2.2)) | `quotSatSubalgebra`, `secondIsoHom`, `secondIsomorphismEquiv`, `second_up_isomorphism_theorem` |
| Theorem 2.5 (Eq. (2.3)) | `quotIdeal`, `thirdIsoHom`, `thirdIsomorphismEquiv`, `third_up_isomorphism_theorem` |
| Theorem 2.6 (Eq. (2.4)) | `fourthIsomorphismOrderIso`, `fourthIsomorphismQuotEquiv`, `fourth_up_isomorphism_theorem` |
