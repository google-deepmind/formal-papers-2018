# Reduction of Wide Subcategories and Recollements (`arXiv:1801.04410v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yingying Zhang, *Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Reduction of wide subcategories and recollements*
- **Author(s)**: Yingying Zhang
- **Copyright**: Copyright © 2022 Yingying Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.04410 (`arXiv:1801.04410v3`); arXiv math.RT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This development formalizes all definitions, examples, lemmas, propositions, theorems, and Example 3.9 / Table 1 of `main.tex` (`arXiv:1801.04410v3`) inside `namespace Papers.arxiv_1801_04410`, built on canonical shared carriers (`CategoryTheory.ObjectProperty.IsWeakSerreClass`, `ModuleCat.finDimProp`, `CategoryTheory.Abelian.Recollement`, `HomotopyCategory.twoTerm`, `TauCeti.QuiverRep`, `TauCeti.pathAlgebra`, and `IsIdempotentElem.Corner`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- A minor discrepancy in Example 2.2(1) (`main.tex:303`), where the empty subcategory is listed among wide subcategories despite lacking a zero object required by Definition 2.1 and Proposition 3.3, is explicitly witnessed under standard Lean axioms and repaired by restricting Example 2.2(1) to the `0` subcategory (`IsZero`) and the full category (`⊤`); see [Formalization Notes](#formalization-notes).
- `arXiv:1801.04410v3` omits the brief two-term presilting complex item previously listed as Example 2.2(4) in earlier drafts. The corresponding declarations (`twoTermOrthProp`, `twoTermOrthProp_iff_homotopyCategory`, `isWeakSerreClass_twoTermOrthProp`) are retained in [Preliminaries.lean](Papers/arxiv_1801_04410/Preliminaries.lean) as supporting machinery used by [QuiverA2Wide.lean](Papers/arxiv_1801_04410/QuiverA2Wide.lean) to prove wideness of `fdQ2WideProj`.

## Module Map

### General Infrastructure (`PaperLib`)

- `PaperLib/CategoryTheory/Abelian/Recollement/LocalizationSequences.lean`: Proves Psaroudakis–Vitória's four-term localization exact sequences (`[PV, Proposition 2.8]`, referenced in Remark 2.5(3)) for an arbitrary abelian recollement without assuming exactness of $i^*$ or $i^!$:
  - `CategoryTheory.Abelian.Recollement.epi_iStar_unit`, `mono_iShriek_counit`
  - `CategoryTheory.Abelian.Recollement.exact_jShriek_counit_iStar_unit`, `exact_iShriek_counit_jStar_unit`
  - `CategoryTheory.Abelian.Recollement.exists_exact_jShriek_jStar_iStar`, `exists_exact_iShriek_jStar_jLowerStar`
  - `CategoryTheory.Abelian.Recollement.exists_nonzero_kernel_arrow_moduleCat_rat` (non-good separation witness on `Fin 2 ⥤ ModuleCat.{0} ℚ`)

### Paper Formalization (`Papers.arxiv_1801_04410`)

- [Preliminaries.lean](Papers/arxiv_1801_04410/Preliminaries.lean) — Section 2 (`main.tex:296-335`):
  - **Definition 2.1**: `WideSubcategory`, `WideSubcategoryContaining`, `isWide_iff_abelian_and_extensions`, `fullSubcategoryAbelian`, `isWeakSerreClass_op`, `isWeakSerreClass_unop`, `exists_shortExact_lift`.
  - **Example 2.2(1)–(3)**: `isWeakSerreClass_isZero_moduleCat` and `isWeakSerreClass_top_moduleCat` (with empty-subcategory counterexamples `not_containsZero_bot_moduleCat`, `not_isWeakSerreClass_bot_moduleCat`, `isEmpty_bot_fullSubcategory_moduleCat`, `not_abelian_bot_moduleCat`, `bot_vacuously_closed_moduleCat`, `not_map_iLowerStar_le_inverseImage_bot`); `isWeakSerreClass_cardLeProp` ($\kappa$-bounded $R$-modules); `isWeakSerreClass_finDimRatProp` (finite-dimensional $\mathbb{Q}$-vector spaces in `AddCommGrpCat`).
  - **Two-term orthogonal machinery** (supporting [QuiverA2Wide.lean](Papers/arxiv_1801_04410/QuiverA2Wide.lean)): `twoTermOrthProp`, `twoTermOrthProp_iff_homotopyCategory`, `isWeakSerreClass_twoTermOrthProp`.
  - **Definitions 2.3–2.4 & Remark 2.5**: `iLowerStar_preservesFiniteLimits`, `iLowerStar_preservesFiniteColimits`, `jStar_preservesFiniteLimits`, `jStar_preservesFiniteColimits`, `recollementComparisonIsos`, `remark25_localization_sequences`.
- [WideBijection.lean](Papers/arxiv_1801_04410/WideBijection.lean) — Section 3 & Theorem 1.1 (`main.tex:273-280, 347-443`):
  - **Lemma 3.1(1)–(2)**: `iLowerStar_iStar_mem_of_wide`, `iLowerStar_iShriek_mem_of_wide`, `jLowerStar_jStar_mem_of_wide`, `jShriek_jStar_mem_of_wide`, `map_iLowerStar_map_iStar_le`, `map_iLowerStar_map_iShriek_le`, `map_jLowerStar_map_jStar_le`, `map_jShriek_map_jStar_le`, `mem_of_jStar_mem_map_jStar`, `lemma31`.
  - **Proposition 3.2**: `isWeakSerreClass_map_jStar`.
  - **Proposition 3.3**: `isWeakSerreClass_inverseImage_jStar`, `map_iLowerStar_le_inverseImage_jStar`, `proposition33`.
  - **Theorem 3.4 / Theorem 1.1(1)**: `inverseImage_jStar_map_jStar_eq`, `map_jStar_inverseImage_jStar_eq`, `wideSubcategoryContainingEquiv`.
  - **Theorem 3.5 / Theorem 1.1(2) & summary**: `isWeakSerreClass_map_iStar`, `isWeakSerreClass_map_iShriek`, `theorem11`.
- [WideRecollement.lean](Papers/arxiv_1801_04410/WideRecollement.lean) — Section 3 & Theorem 1.2 (`main.tex:283-286, 447-483`):
  - **Proposition 3.6 (primal & dual)**: `restrictAdjunction`, `restrictAdjunction_strictMap`, `restrictAdjunction_map`, `restrictLeftFromImageStrict`, `restrictRightToSubStrict`, `restrictAdjunctionDual_strictMap`, `restrictLeftFromImage`, `restrictRightToSub`, `restrictAdjunctionDual_map`.
  - **Lemma 3.7**: `map_iStar_eq_top`, `map_iShriek_eq_top`, `lemma37`.
  - **Theorem 3.8 / Theorem 1.2**: `restrictedIStar`, `restrictedILowerStar`, `restrictedIShriek`, `restrictedJShriek`, `restrictedJStar`, `restrictedJLowerStar`, `inducedRecollement`, `theorem12`.
- [QuiverA3Basic.lean](Papers/arxiv_1801_04410/QuiverA3Basic.lean) — Quivers `Q1Vertex` ($A_1$), `Q3Vertex` ($A_3$: $1 \leftarrow 2 \to 3$), and `Q2` ($A_2$: $2 \to 3$ via `TauCeti.Quiver.Kronecker Unit`), path classifications (`isAcyclic_q3Vertex`, `q3TotalPathEquivFin5`), and representation/morphism constructors.
- [QuiverA3Algebra.lean](Papers/arxiv_1801_04410/QuiverA3Algebra.lean) — Path algebra $\Lambda = KQ_3$ (`a3PathAlgebra`), idempotent $e = e_2 + e_3$ (`idempE`), two-sided ideal $\Lambda e\Lambda$ (`a3QuotientIdeal`), algebra isomorphism $\Lambda/\Lambda e\Lambda \simeq K$ (`a3QuotientAlgEquiv`), module isomorphism $\Lambda/\Lambda e\Lambda \cong S_1$ (`a3QuotientModuleIsoSimple1`), and corner algebra isomorphism $e\Lambda e \simeq KQ_2$ (`cornerAlgEquivQ2`).
- [QuiverA3Recollement.lean](Papers/arxiv_1801_04410/QuiverA3Recollement.lean) — The abelian recollements `quiverA3Recollement` on $(\mathrm{Rep}(Q_1), \mathrm{Rep}(Q_3), \mathrm{Rep}(Q_2))$, `moduleA3Recollement` on $(\mathrm{Mod}(\Lambda/\Lambda e\Lambda), \mathrm{Mod}(\Lambda), \mathrm{Mod}(e\Lambda e))$, and `fdQuiverA3Recollement` on pointwise finite-dimensional representations $(\mathrm{mod}(Q_1), \mathrm{mod}(Q_3), \mathrm{mod}(Q_2))$.
- [QuiverA3Indecomposables.lean](Papers/arxiv_1801_04410/QuiverA3Indecomposables.lean) — Retract and finite-biproduct closure of wide subcategories (`prop_of_retract_of_isWeakSerreClass`, `prop_biproduct_of_isWeakSerreClass`, `mem_of_ambient_biproduct`, `mem_ambient_biproduct`), the six finite-dimensional indecomposable representations of $Q_3$ (`q3Indec`: `q3S1`, `q3S3`, `q3P2`, `q3M23`, `q3M21`, `q3S2`), and pairwise non-isomorphism (`not_nonempty_q3Indec_iso`).
- [QuiverA3Classification.lean](Papers/arxiv_1801_04410/QuiverA3Classification.lean) — Exhaustive classification of finite-dimensional indecomposable representations of $Q_3$ up to isomorphism (`exists_q3Indec_iso_of_indecomposable`).
- [QuiverA3Sequences.lean](Papers/arxiv_1801_04410/QuiverA3Sequences.lean) — Connecting short exact sequences between the six indecomposables (`sesS1M21S2`, `sesS3M23S2`, `sesS1P2M23`, `sesS3P2M21`, `sesP2BiprodS2`) and characterization of the essential image of $i_*$ (`essImage_fdQ3ILowerStar_iff`).
- [QuiverA2Wide.lean](Papers/arxiv_1801_04410/QuiverA2Wide.lean) — Classification of the three indecomposables of $Q_2$ (`q2Indec`, `not_nonempty_q2Indec_iso`, `exists_q2Indec_iso_of_indecomposable`) and the five wide subcategories of $\mathrm{mod}(Q_2)$ (`fdQ2WideRow`, `q2WideEquivFin5`).
- [QuiverA3WideTable.lean](Papers/arxiv_1801_04410/QuiverA3WideTable.lean) — Finite-dimensional module-category recollement `fdModuleA3Recollement`, explicit definitions of the five Table 1 wide subcategories `fdQ3WideRow` (`fdQ3WideTop`, `fdQ3WideBetaIso`, `fdQ3WideV2Zero`, `fdQ3WideV3Zero`, `fdQ3WideOnlyS1`), verification of all $6 \times 5$ and $3 \times 5$ entries of Table 1 (`fdQ3WideRow_mem_fdQ3Indec_iff`, `fdQ2WideRow_mem_fdQ2Indec_iff`), Krull–Schmidt `add(...)` and smallest-wide-subcategory characterizations (`mem_fdQ3WideRow_iff_biproduct_q3Indec`, `fdQ3WideRow_eq_iInf`), Table 1 completeness (`q3WideContainingEquivFin5`, `exists_unique_fdQ3WideRow_eq`, `moduleA3WideContainingEquivFin5`), and induced recollements with non-vacuity (`inducedRecollement_fdQ3WideRow`, `nonvacuous_inducedRecollement_row1`).

## Verification

Verified on a single frozen commit with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `module-system`, and module-mode `#print axioms` / `#check` elaboration on `Papers.arxiv_1801_04410.*`.

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `main.tex` (`arXiv:1801.04410v3`, Yingying Zhang, *Reduction of wide subcategories and recollements*). All witnesses and repaired results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 2.2(1): Empty Subcategory (`main.tex:303`)

- **Location**: `main.tex:303` (Example 2.2(1), `arXiv:1801.04410v3`).
- **Source statement**: For a ring $R$, Example 2.2(1) lists *"The empty subcategory, the zero subcategory and the entire category of $R$-modules"* among wide subcategories of $\mathrm{Mod}(R)$.
- **Discrepancy**: Definition 2.1 (`main.tex:296-299`) defines a full subcategory $\mathcal{C}$ of an abelian category $\mathcal{A}$ to be wide if it is abelian and closed under extensions. Every abelian category admits a zero object, whereas the empty full subcategory $\bot$ of $\mathrm{Mod}(R)$ contains no objects and therefore is not abelian. While $\bot$ is vacuously closed under kernels, cokernels, and extensions, it also falsifies Proposition 3.3 (`main.tex:401-412`): for any abelian recollement $(\mathcal{A}', \mathcal{A}, \mathcal{A}'')$, $0 \in i_*(\mathcal{A}')$ whereas $j^*(0) \cong 0 \notin \bot$, so $i_*(\mathcal{A}') \not\subseteq \{M \in \mathcal{A} \mid j^*(M) \in \bot\}$.
- **Formalized counterexamples** (in [Preliminaries.lean](Papers/arxiv_1801_04410/Preliminaries.lean), under standard Lean axioms):
  - `Papers.arxiv_1801_04410.not_containsZero_bot_moduleCat`: `¬ (⊥ : ObjectProperty (ModuleCat.{v} R)).ContainsZero`
  - `Papers.arxiv_1801_04410.not_isWeakSerreClass_bot_moduleCat`: `¬ (⊥ : ObjectProperty (ModuleCat.{v} R)).IsWeakSerreClass`
  - `Papers.arxiv_1801_04410.isEmpty_bot_fullSubcategory_moduleCat`: `IsEmpty (⊥ : ObjectProperty (ModuleCat.{v} R)).FullSubcategory`
  - `Papers.arxiv_1801_04410.not_abelian_bot_moduleCat`: `IsEmpty (HasZeroObject (⊥ : ObjectProperty (ModuleCat.{v} R)).FullSubcategory)`
  - `Papers.arxiv_1801_04410.bot_vacuously_closed_moduleCat`: records that `(⊥ : ObjectProperty (ModuleCat.{v} R))` is vacuously closed under kernels, cokernels, and extensions.
  - `Papers.arxiv_1801_04410.not_map_iLowerStar_le_inverseImage_bot`: shows that Proposition 3.3 fails when $\mathcal{W} = \bot$ in any abelian recollement.
- **Repair**: Omit the empty subcategory from Example 2.2(1), retaining the zero subcategory (`IsZero`) and the entire category (`⊤`) of $R$-modules (`isWeakSerreClass_isZero_moduleCat` and `isWeakSerreClass_top_moduleCat` in [Preliminaries.lean](Papers/arxiv_1801_04410/Preliminaries.lean)). With wide subcategories requiring a zero object (matching `CategoryTheory.ObjectProperty.IsWeakSerreClass`), Proposition 3.3 and all subsequent results in Section 3 (Theorem 1.1, Lemma 3.1, Propositions 3.2–3.3 and 3.6, Theorems 3.4–3.5 and 3.8, Theorem 1.2, and Example 3.9 / Table 1) hold without modification.
