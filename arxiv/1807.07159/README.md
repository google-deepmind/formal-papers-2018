# Circuits via Topoi (`arXiv:1807.07159`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arnaud Spiwack, *Circuits via topoi* (`arXiv:1807.07159`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Circuits via topoi*
- **Author(s)**: Arnaud Spiwack
- **Copyright**: Copyright © 2018 Arnaud Spiwack (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.07159 (`arXiv:1807.07159v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper constructs a traced Cartesian monoidal category of sequential circuits by working internally in the presheaf topos of *causal sets* (`ℕᵒᵖ ⥤ Type u`), transferring the constructive theory of bounded-height domains from ordinary sets to causal sets via Kripke–Joyal semantics and Hasegawa's equivalence between traced Cartesian categories and Conway parameterized fixed-point operators.

All declarations live in `namespace Papers.arxiv_1807_07159` and are re-exported by `Papers/arxiv_1807_07159.lean`:

- **`Papers/arxiv_1807_07159/BoundedHeight.lean`** (Section 1.1): Bounded-height domains (`HasHeightBound`), the constructive fixed-point theorem (`isLeast_fixedPoints_iterate_heightBound`), flat and lifted domains (`Flat`, `WithBot`), parallel OR (`por`) and its feedback fixed point, Remark 1 on `ω`-cpo obstructions (`WLPO`, `LPO`, `MarkovPrinciple`), and Cartesian products (`hasHeightBound_prod`).
- **`Papers/arxiv_1807_07159/TracedCategory.lean`** (Section 1.2 foundation): Joyal–Street–Verity `TracedMonoidalCategory`, `ConwayFixedPointCategory`, and the full bidirectional proof of Hasegawa's Theorem 3.1 (`hasegawaEquiv`).
- **`Papers/arxiv_1807_07159/CombinationalCircuits.lean`** (Section 1.2): Parameterized fixed points (`localFix`), left and right naturality, Bekič's lemma, the traced Cartesian category `BHDom` of bounded-height domains with bottom, and a concrete parallel-OR feedback trace witness (`porFeedbackTrace_witness`).
- **`Papers/arxiv_1807_07159/CausalSets.lean`** (Section 2.1): The presheaf topos `CausalSet := ℕᵒᵖ ⥤ Type u` (Cartesian closed with Mathlib's subobject classifier `Presheaf.classifier`), step-restriction constructor `CausalSet.ofStep` / `CausalSet.homEquivStep`, stream causal sets `streamCausalSet` (`𝕊_A`), Kripke–Joyal semantics (`Forces`, `Valid`, `impPred`, `eqPred`, `forallPred`, `existsPred`), global-section lifting (`existsUnique_globalSection_of_forall_existsUnique`), and causal lists `CausalSet.listObj` as initial algebra.
- **`Papers/arxiv_1807_07159/CausalDomains.lean`** (Sections 2.2–2.3): Internal partial orders (`InternalPartialOrder`), internal bounded-height domains (`ForcesHeightBoundAt`, `CausalBHDom`), Lemma 6 (`streamLiftedFlat_forcesHeightBoundAt` with bound `2^n`), Kripke–Joyal characterizations of internal monotonicity and fixed points, Cartesian monoidal structure on `CausalBHDom`, global-section lifting of `localFix`, and the traced Cartesian category `CausalBHDom.instTracedMonoidalCategory`.
- **`Papers/arxiv_1807_07159/TotalCircuits.lean`** (Introduction & Conclusion): Natural causal inclusion `eta` (`η_A : 𝕊_A ⟶ 𝕊_{A_⊥}`), total circuits (`IsTotalCircuit`, `IsTotalCircuit2`), closure under composition, delay-free trace counterexample (`trace_not_total_counterexample`), contractivity (`IsContractiveInRight`) and the Safe Trace Theorem (`trace_isTotalCircuit_of_contractive`), `unitDelay`, Faust's time-varying delay gate `faustDelay` (`s @ d`), and an alternating-stream sequential feedback witness (`toggleFeedbackTrace_witness`).

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1807_07159` |
| :--- | :--- |
| Definition 1: Bounded height domain (`main.tex:104-106`) | `HasHeightBound`, `hasHeightBound_iff`, `hasHeightBound_iff_forall_eq_between`, `hasHeightBound_iff_exists_adj_eq` |
| Theorem 1: Fixed-point property (`main.tex:118-127`) | `isFixedPt_iterate_heightBound`, `isLeast_preFixedPoints_iterate_heightBound`, `isLeast_fixedPoints_iterate_heightBound`, `exists_isLeast_fixedPoints`, `iterate_heightBound_eq_of_hasHeightBound` |
| Definition 2: Flat domains (`main.tex:139-141`) | `Flat`, `Flat.instPartialOrder`, `hasHeightBound_flat` |
| Definition 3: Lifted domains (`main.tex:153-155`) | `hasHeightBound_withBot`, `hasHeightBound_withBot_flat` |
| Parallel OR & Figure 1 feedback loop (`main.tex:166-188`) | `liftedFlat_apply_eq_apply_bot`, `liftedFlat_apply_bot_eq_bot_of_two_fixedPoints`, `por`, `por_feedback_true_isLeast`, `porFeedbackTrace_witness` |
| Remark 1: Constructive `ω`-cpo obstruction (`main.tex:190-192`) | `WLPO`, `LPO`, `MarkovPrinciple`, `wlpo_of_omegaSup_withBot_flat_punit`, `lpo_of_markov_of_omegaSup_withBot_flat_punit`, `omegaCompletePartialOrder_withBot_flat_punit_of_lpo` |
| Lemma 1: Cartesian product of domains (`main.tex:200-209`) | `hasHeightBound_prod`, `hasHeightBound_fin_fun` |
| Hasegawa's Theorem 3.1 (`main.tex:220-226`) | `TracedMonoidalCategory`, `ConwayFixedPointCategory`, `TracedMonoidalCategory.ofConwayFixedPoint`, `ConwayFixedPointCategory.ofTracedMonoidal`, `hasegawaEquiv` |
| Lemma 2: Local fixed-point property (`main.tex:229-239`) | `localFix`, `localFix_isLeast_fixedPoints`, `localFix_isLeast_preFixedPoints`, `localFix_eq`, `localFix_le_of_le` |
| Lemma 3: Naturality in `A` (`main.tex:247-252`) | `localFix_natural_left` |
| Lemma 4: Naturality in `X` (`main.tex:256-269`) | `localFix_natural_right` |
| Lemma 5: Bekič (`main.tex:273-306`) | `localFix_bekic` |
| Traced category of combinational circuits (`main.tex:217-306`) | `BHDom`, `BHDom.instCartesianMonoidalCategory`, `BHDom.instConwayFixedPointCategory`, `BHDom.instTracedMonoidalCategory` |
| Definition 4: Causal sets & presheaf topos (`main.tex:331-351`) | `CausalSet`, `causalSetCartesianMonoidal`, `causalSetMonoidalClosed`, `causalSetHasSubobjectClassifier`, `CausalSet.ofStep`, `CausalSet.homEquivStep`, `streamCausalSet`, `streamCausalSet_hom_snoc` |
| Kripke–Joyal semantics & internal `List` (`main.tex:353-375`, `394-413`) | `CausalSet.Forces`, `CausalSet.Valid`, `CausalSet.valid_impPred_iff`, `CausalSet.valid_eqPred_iff`, `CausalSet.existsUnique_globalSection_of_forall_existsUnique`, `CausalSet.listObj`, `CausalSet.listFold`, `CausalSet.listFold_unique` |
| Internal partial orders & bounded-height domains (`main.tex:357-375`) | `hasHeightBound_iff_list_isChain`, `InternalPartialOrder`, `internalPartialOrderEquiv`, `ForcesHeightBoundAt`, `internalBoundedHeight_iff_forall_exists_hasHeightBound`, `CausalBHDom` |
| Lemma 6: `𝕊_{A_⊥}` has height bound `2^n` (`main.tex:377-382`) | `streamLiftedFlat_forcesHeightBoundAt`, `streamLiftedFlat` |
| Section 2.3: Lifting monotonicity, fixed points & trace (`main.tex:394-413`) | `internallyMonotone_iff_forall_monotone`, `internalFixedPoint_iff_forall_fixedPoint`, `CausalBHDom.existsUnique_localFix_globalSection`, `CausalBHDom.instConwayFixedPointCategory`, `CausalBHDom.instTracedMonoidalCategory`, `CausalBHDom.trace_hom_app` |
| Introduction & Conclusion: Total circuits, contractivity & delay gates (`main.tex:54-62`, `427-431`) | `etaNatTrans`, `eta`, `IsTotalCircuit`, `IsTotalCircuit2`, `isTotalCircuit_comp`, `trace_not_total_counterexample`, `IsContractiveInRight`, `trace_isTotalCircuit_of_contractive`, `unitDelay`, `unitDelay_isTotalCircuit`, `unitDelay_isContractive`, `faustDelay`, `faustDelay_isTotalCircuit2`, `toggleFeedbackTrace_witness` |

## Upstream Dependencies

This formalization builds directly on Mathlib's canonical order-theoretic and topos-theoretic carriers, including `WithBot`, `OrderHom`, `OmegaCompletePartialOrder`, `CategoryTheory.CartesianMonoidalCategory`, `CategoryTheory.Monoidal.Cartesian.FunctorCategory`, `CategoryTheory.Monoidal.Closed.FunctorToTypes`, `CategoryTheory.Subfunctor`, `CategoryTheory.Topos.Sheaf` (`Presheaf.classifier`), and `CategoryTheory.Category.Preorder`.

## Related formalizations

- **BoundedHeightDomain.coq (Coq formalization by Arnaud Spiwack)** ([https://gist.github.com/aspiwack/628761dab886728bf4db](https://gist.github.com/aspiwack/628761dab886728bf4db)) — Author's original Coq formalization of Section 1 (bounded height domains, least fixed points, naturality, and Bekic's lemma) accompanying arXiv:1807.07159 (2018); this Lean 4 package is an independent AI-generated formalization from the paper.
