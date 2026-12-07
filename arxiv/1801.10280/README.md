# Dugundji Systems and a Retract Characterization of Effective Zero-Dimensionality

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Robert Kenny, *"Dugundji systems and a retract characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`, 2021; submitted 2018), proved under standard Lean axioms.

## Namespace & Entrypoint

All declarations live in `namespace Papers.arxiv_1801_10280` across the modules under `Papers/arxiv_1801_10280/`.

## Paper Results and Lean Correspondence

Source text: `short5crev2.tex` (`arXiv:1801.10280v5`, 3,150 lines).

### Section 2: Notation, Representations, and Function Spaces
- **Definition 1** (`short5crev2.tex:479–498`): `IsFormalInclusion`, `FormalInclAx1`, `FormalInclAx2`, `FormalInclAx3`, `IsRefinedInclusion`, `ComputableTopSpace` (`Defs.lean`).
- **Lemma 1** (`short5crev2.tex:551–582`): `repLe_openSetRep_of_isRefinedInclusion`, `repLe_closedSetRep_of_isRefinedInclusion`, plus counterexamples `exists_not_repLe_openSetRep_of_isRefinedInclusion` and `exists_not_repLe_closedSetRep_of_isRefinedInclusion` for the reversed inequality printed in the source (`BasisReducibility.lean`; see [Formalization Notes](#formalization-notes)).
- **Effective separability and Lemma 2** (`short5crev2.tex:584–626`): `ComputableMetricSpace.computablyEquiv_cauchyRep_stdUnpaddedRep`, `ComputableMetricSpace.isCERel_stdBallFormalIncl`, `subspaceComputableMetricSpace`, `subspaceFormalIncl₀`, `subspaceFormalIncl₁`, `computablyEquiv_openSetRep_subspace` (`MetricSubspace.lean`).
- **Canonical representation `η`, `utm`, `smn`** (`short5crev2.tex:628–635`, `687–710`): `IsBaireContGDelta`, `BaireContGDelta`, `isBaireContGDelta_iff_isType2Continuous` (`BaireContGDelta.lean`); `eta`, `eta_surjective`, `exists_utm_eta`, `exists_smn_eta` (`CanonicalRep.lean`).
- **Closed-set representations and effective $T_4$ separation `t_4`** (`short5crev2.tex:636–685`): `rangeRep`, `erealLowerRep`, `realLowerRep`, `coverRep`, `minCoverRep` (`Defs.lean`); `distGreaterRep`, `rangeDistRep` (`RelContSpace.lean`); `t4Problem`, `isComputableProblem_t4Problem` (`SeparationT4.lean`).
- **Lemma 3 (variance lemma)** (`short5crev2.tex:712–830`): `RelCont`, `relContRep`, `TotCont`, `totContRep`, `RelCont.mono`, `isComputableMap_relCont_mono` (`RelContSpace.lean`).
- **Lemma 4** (`short5crev2.tex:839–868`): `relContEval`, `isComputableMap_relContEval` (`RelContSpace.lean`).
- **Lemma 5 and Corollary 1 (`a_Z`)** (`short5crev2.tex:870–979`): `preimgProblem`, `isComputableProblem_preimgProblem`, `closedPreimgProblem`, `isComputableProblem_closedPreimgProblem` (`PreimageOps.lean`).

### Section 3: Local Finiteness and Dugundji Systems
- **Definition 2 and locally finite family representations `δ_0, δ_1, δ_2 = δ_{Γ,α}`** (`short5crev2.tex:1001–1061`): `IsLFInUnion`, `LF`, `LF'`, `lfRep0`, `lfRep1`, `lfRep2`, `BasisNumbering.shift` (`LocallyFinite.lean`); `computablyEquiv_lfRep2_shift`, `computablyEquiv_openSetRep_shift` (`BasisShiftEquiv.lean`).
- **Definition 3 (Dugundji systems)** (`short5crev2.tex:1063–1126`): `IsDugundjiSystem`, `DugundjiSys`, `dugundjiProj`, `dugundjiSysRep` (`LocallyFinite.lean`).
- **Lemma 6 (Effective countable paracompactness)** (`short5crev2.tex:1140–1221`): repaired theorem `isComputableProblem_effParac` (`EffParacompactness.lean`) and Cantor-space halting counterexample `not_isComputableProblem_effParac_ax1` (`ParacompactnessCounterexample.lean`, `ParacompactnessCounterexampleBasis.lean`; see [Formalization Notes](#formalization-notes)).
- **Proposition 1 and Corollary 2** (`short5crev2.tex:1227–1381`): `lfShrinkExtendedOp`, `isComputableProblem_lfShrinkExtendedOp`, `lfShrinkOp`, `isComputableProblem_lfShrinkOp` (`LFShrink.lean`).
- **Lemma 7 and Lemma 8** (`short5crev2.tex:1427–1478`): `reorderOp`, `isComputableProblem_reorderOp`, `iUnion_apply_denseSeq_eq_iUnion`, `isComputableMap_totCont_evalDenseSeq`, `isComputableMap_totCont_iUnion` (`DugundjiSystem.lean`).
- **Proposition 2 and Remark 1 / Eq. (3)** (`short5crev2.tex:1493–1727`): `dugundjiHelperOp`, `isComputableProblem_dugundjiHelperOp`, `dugundjiConstFnOp`, `isComputableProblem_dugundjiConstFnOp`, `dugundjiSystemOp`, `isComputableProblem_dugundjiSystemOp`, `eq_dugundji_bound`, `dugundjiSystemOneOp`, `isComputableProblem_dugundjiSystemOneOp` (`DugundjiConstruction.lean`).
- **Remark 2 and Lemma 9** (`short5crev2.tex:1729–1787`): `dugundjiBallFn`, `isContinuousMap_dugundjiBallFn`, `dugundjiBallSeq`, `isComputableMap_dugundjiBallSeq` (`DugundjiBallComp.lean`).
- **Proposition 3 and nowhere-dense equivalence** (`short5crev2.tex:1789–1821`): `dugundjiClosedRep`, `isComputableProblem_dugundjiProjInv`, `repLe_rangeDistRep_dugundjiClosedRep`, `repLe_dugundjiClosedRep_boundaryRangeRep`, `computablyEquiv_boundaryRangeRep_nowhereDense`, `closed_real_nowhereDense_tfae` (`DugundjiClosedMeasure.lean`).

### Section 4: Dugundji Systems and Retracts for Zero-Dimensional Sets
- **Definition 4 (`D(X, A)`, `E`, `F`, `π'`, `δ_5`, `δ_6`)** (`short5crev2.tex:1843–1865`): `IsRelDugundjiSys`, `RelDugundjiSys`, `RelDugundjiSysPair`, `ClosedSubpair`, `relDugundjiProj`, `relDugundjiPairRep`, `relDugundjiSysRep` (`ZeroDimRetracts.lean`).
- **Proposition 4** (`short5crev2.tex:1866–1886`, proof `1907–1997`): `zdRelDugundjiOp`, `isComputableProblem_zdRelDugundjiOp` (`ZeroDimRetracts.lean`).
- **Remark 3** (`short5crev2.tex:1887–1906`): `UniformlyEffectivelyZeroDim`, `uniformlyEffectivelyZeroDim_iff_isComputableProblem_zdShrinkOp` (`ZeroDimSubsets.lean`).
- **Theorem 1** (`short5crev2.tex:2029–2151`): `retractSubspaceOp`, `retractSubspaceOp_dom`, `isComputableProblem_retractSubspaceOp` (`ZeroDimRetracts.lean`).
- **Remarks 4, 5, and 6** (`short5crev2.tex:2154–2326`): `isComputableProblem_clopenDisjointUnionOp`, `isComputableProblem_clopenDugundjiSystemOneOp`, `isComputableProblem_dugundjiSystemFullOp_of_shrinkEmpty`, `isComputableProblem_openDisjointShrinkEmptyOp_of_effectiveCovering`, `isComputableProblem_dugundjiSystemFullOp_of_effectiveCovering` (`ZeroDimRemarks.lean`).
- **Proposition 5** (`short5crev2.tex:2344–2443`): `isComputableProblem_zdMinSepOp_of_retractSubspaceOp` (`ZeroDimRetractConverse.lean`), supported by compact hyperspace maps (`CompactHyperspace.lean`), ball/union hyperspace maps (`BallHyperspaceMaps.lean`), and constructive bilocated annulus computation (`BilocatedAnnulus.lean`).
- **Corollary 3** (`short5crev2.tex:2446–2453`): `isComputableProblem_retractSubspaceOp_iff_uniformlyEffectivelyZeroDim` (`ZeroDimRetractConverse.lean`).

### Section 5: Nonarchimedean Retractions
- **Proposition 6 (Computability of `ℚ_[p]` field operations, `ι`, and `‖·‖`)** (`short5crev2.tex:2501–2574`): `padicComputableMetricSpace`, `isComputableMap_padic_add`, `isComputableMap_padic_sub`, `isComputableMap_padic_neg`, `isComputableMap_padic_mul`, `isComputableMap_padic_inv`, `isComputableMap_padic_norm`, `isComputableMap_padic_natCast` (`PadicComputability.lean`).
- **Lemma 10** (`short5crev2.tex:2520–2527`): `isComputableMap_of_approx_two_pow` (`PadicComputability.lean`).
- **Ultrametric intervals, Lemma 11, and Lemma 12 (Schikhof Prop. 24.2(i), (iv))** (`short5crev2.tex:2576–2647`): `ultraSegment`, `mem_ultraSegment_iff_exists_norm_le_one`, `IsUltrametricallyConvex`, `CvxN`, `cvxN_iff_exists_edist_ball`, `cvxN_iff_exists_metric_ball_or_univ` (`PadicComputability.lean`).
- **Definition 5, Eq. (6), and Remark 7 (Nonarchimedean partitions of unity and Cantor schemes)** (`short5crev2.tex:2649–2673`, `2701–2722`): `IsNonarchimedeanPOU`, `continuous_nonarchimedeanRetract`, `CantorScheme`, `isComputableMap_cantorSchemeHomeoRel`, `isComputableMap_pairwiseDisjointSubCoverPOU` (`NonarchimedeanRetractBase.lean`).
- **Theorem 2** (`short5crev2.tex:2675–2700`, proof `2723–2912`): `IsNonarchRetractInput`, `nonarchimedeanRetractOp`, `nonarchimedeanRetractFun`, `isComputableProblem_nonarchimedeanRetractOp` (`NonarchimedeanRetract.lean`, `NonarchimedeanRetractMain.lean`).

### Section 6: Zero-Dimensional Subsets
- **Operations `N, N_0, M, B, S̃, S`** (`short5crev2.tex:2914–2945`, `2996–3000`): `zdNormalityOp`, `zdRelNormalityOp`, `zdMinSepOp`, `zdClopenBasisOp`, `zdCoverShrinkOp`, `zdShrinkOp` (`ZeroDimSubsets.lean`).
- **Proposition 7, Proposition 8, and full computability equivalence** (`short5crev2.tex:2946–3015`): `zdNormality_weihrauchLe_zdRelNormality`, `zdRelNormality_strongWeihrauchLe_zdNormality`, `zdNormality_weihrauchEquiv_zdRelNormality`, `zdRelNormality_strongWeihrauchLe_zdShrink`, `zdShrink_strongWeihrauchLe_zdCoverShrink`, `zdMinSep_strongWeihrauchLe_zdNormality`, `isComputableProblem_zdClopenBasis_of_zdMinSep`, `isComputableProblem_zdCoverShrink_of_zdClopenBasis`, `zeroDimSubsets_computable_tfae` (`ZeroDimSubsetsEquiv.lean`).

### Section 7: Concluding Remarks
- **Theorem 3** (`short5crev2.tex:3036–3039`): `exists_isometry_into_complete_separable_nonarchimedean_field`, `exists_isometry_into_separable_nonarchimedean_field` (`UltrametricEmbedding.lean`).
- **Characteristic/step functions and computable finite measures** (`short5crev2.tex:3070–3135`): `isContinuousMap_indicator_realLowerRep`, `isComputableMap_indicator_basis_realLowerRep`, `isComputableMap_stepFnOp`, `isLocallyConstant_stepFnOp`, `isContinuousMap_openMeasureFn`, `computable_listUnion_measure_iff_computable_openMeasure` (`DugundjiClosedMeasure.lean`).

### Non-Vacuity Witnesses (`NonVacuity.lean`)
Unconditional, non-degenerate joint-hypothesis witnesses on `ℚ_[2]` (`padicComputableMetricSpace 2`) for Theorem 2 (`nonvacuity_thm_b_padic2`), the Section 6 equivalence (`nonvacuity_zeroDimSubsets_tfae_padic2`), Proposition 4 and Theorem 1 (`nonvacuity_thm_a_padic2`), Lemma 6, Proposition 1, and Corollary 2 (`nonvacuity_effParac_lfShrink_padic2`), Proposition 2 (`nonvacuity_dugundji_padic2`), and Proposition 5 / Corollary 3 (`nonvacuity_prn_aconverse_padic2`).

## Formalization Notes

Two local statement discrepancies in `short5crev2.tex` (`arXiv:1801.10280v5`) were identified during formalization; for each, both an explicit counterexample to the literal printed statement and the sharp repaired theorem (together with all downstream results) are proved under standard Lean axioms:

1. **Direction of reducibility in Lemma 1 (`short5crev2.tex:551–559`, `arXiv:1801.10280v5`)**:
   - The printed statement concludes $\delta \le \delta'$ (`RepLe (openSetRep α) (openSetRep β)`), whereas the proof (`short5crev2.tex:560–582`) translates a $\beta$-name $p$ to an $\alpha$-name $F(p)$, establishing the opposite reducibility $\delta' \le \delta$ (`RepLe (openSetRep β) (openSetRep α)`).
   - Counterexamples to the printed direction on $X = \mathbb{N}$ with nonempty basis elements are proved in `Papers.arxiv_1801_10280.exists_not_repLe_openSetRep_of_isRefinedInclusion` and `Papers.arxiv_1801_10280.exists_not_repLe_closedSetRep_of_isRefinedInclusion` (`BasisReducibility.lean`).
   - The repaired direction $\delta' \le \delta$ for both open and closed sets is proved in `Papers.arxiv_1801_10280.repLe_openSetRep_of_isRefinedInclusion` and `Papers.arxiv_1801_10280.repLe_closedSetRep_of_isRefinedInclusion` (`BasisReducibility.lean`), and used consistently downstream (e.g., `MetricSubspace.lean`).

2. **Formal-inclusion hypothesis in Lemma 6 (`short5crev2.tex:1140–1164`, `arXiv:1801.10280v5`)**:
   - The printed statement of Lemma 6 assumes only Axiom (1) (`IsRefinedInclusion`) for the c.e. formal inclusion $\sqsubset$, whereas the proof (`short5crev2.tex:1168`, `1212–1215`) relies on Axiom (3) (`FormalInclAx3`) to uniformly cover intersections by formally included basic open sets.
   - A halting-set counterexample on Cantor space $\mathbb{N} \to \mathrm{Bool}$ showing that the Axiom-(1)-only statement fails in general is proved in `Papers.arxiv_1801_10280.not_isComputableProblem_effParac_ax1` (`ParacompactnessCounterexample.lean`, using `ParacompactnessCounterexampleBasis.lean`).
   - The sharp repaired theorem under `FormalInclAx3` is proved in `Papers.arxiv_1801_10280.isComputableProblem_effParac` (`EffParacompactness.lean`), and every downstream application (`LFShrink.lean`, `DugundjiConstruction.lean`, `ZeroDimRetracts.lean`, `NonarchimedeanRetractMain.lean`) holds with all hypotheses satisfied (standard balls in a computable metric space satisfy `FormalInclAx3` by `ComputableMetricSpace.formalInclAx3_stdBall`).

## Source & Attribution

- **Title**: *Dugundji systems and a retract characterization of effective zero-dimensionality*
- **Author(s)**: Robert Kenny
- **Copyright**: Copyright © 2018–2021 Robert Kenny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.10280 (`arXiv:1801.10280v5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
