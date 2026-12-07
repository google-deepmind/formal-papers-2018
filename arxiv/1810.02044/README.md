# Convergence of a Solution Algorithm in Indefinite Quadratic Programming (`arXiv:1810.02044`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence of a Solution Algorithm in Indefinite Quadratic Programming*
- **Author(s)**: Tran Hung Cuong, Yongdo Lim, Nguyen Dong Yen
- **Copyright**: Copyright © 2018 Tran Hung Cuong, Yongdo Lim, Nguyen Dong Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.02044 (`arXiv:1810.02044v1`); arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, and theorems in **Sections 2–4** of Cuong, Lim, and Yen (`arXiv:1810.02044`). All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized**: all problem geometry, tangent/normal cone characterizations, KKT and affine variational-inequality equivalences, general DCA properties (Theorem 2.2, Remark 2.3), Algorithm A and Algorithm B specifications, the $2^m$ restart value bound, the Hoffman and Luo–Tseng KKT local error bounds (Lemma 3.1), the finite polyhedral connected-component decomposition and uniform separation of the KKT set (Lemma 3.2), the $R$-linear convergence theorem for Algorithm B (Theorem 3.3), quadratic growth near locally unique solutions (Lemma 4.2), KKT segment constancy (Lemma 4.3), and asymptotic stability near locally unique solutions for $\rho > \|Q\|$ both on the feasible polyhedron and on the full ambient space $\mathbb{R}^n$ (Definition 4.1, Theorem 4.4), together with non-degenerate indefinite IQP witnesses and unbounded-below sharpness counterexamples.
- **Outside formal scope**: Section 5 (random test-instance C++/CPLEX computational tables and empirical running-time comparisons).

## Section-to-Module Map

| Paper section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2 Preliminaries: IQP, cones, pseudo-faces, KKT/VI, Algorithms A & B | `Defs.lean` | `iqpObj`, `iqpConstraintSet`, `iqpTangentCone`, `iqpNormalCone`, `IsIQPKKTPoint`, `IsStationaryPoint`, `iqpKKTSet`, `algAStep`, `algASeq`, `algBStep`, `algBSeq`, `algBSeq_eq_iterate`, `isDiscreteLocallyAsymptoticallyStable_algBStep_iff_ball` |
| §2 Theorem 2.2, Remark 2.3, $2^m$ restart bound; §4 Lemmas 4.2–4.3 | `BasicProperties.lean` | `dcSeq_descent_of_pos`, `dcSeq_descent_of_mem`, `dcSeq_obj_tendsto_ereal`, `dcSeq_clusterPt_isStationaryPoint`, `algBSeq_descent_of_pos`, `ncard_iqpObj_image_iqpKKTSet_le`, `exists_sq_growth_of_isLocallyUniqueSolution`, `iqpObj_eqOn_segment_of_subset_iqpKKTSet` |
| §3 Hoffman error bound & Lemma 3.1 (Luo–Tseng local error bound) | `ErrorBound.lean` | `hoffman_polyhedron_errorBound`, `luoTseng_kkt_errorBound` |
| §3 Lemma 3.2 (KKT connected components, polyhedrality, separation, constancy) | `KKTComponents.lean` | `exists_iqpKKTSet_connected_components` |
| §3 Algorithm B fixed point & Theorem 3.3 ($R$-linear convergence) | `Convergence.lean` | `eq_algBStep_iff_eq_iqpProj_fixedPoint`, `algBSeq_convergesRLinearlyTo_kkt`, `algBSeq_limsup_rpow_lt_one_kkt` |
| §4 Theorem 4.4 (Lyapunov stability, attractiveness, asymptotic stability) | `Stability.lean` | `algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution`, `algBSeq_feasible_attractive_of_isLocallyUniqueSolution`, `algBSeq_feasible_asymptoticallyStable_of_isLocallyUniqueSolution`, `isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution`, `isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution`, `isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution`, `algBSeq_attractive_of_isLocallyUniqueSolution`, `isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution` |
| §2–4 Non-vacuity & sharpness witnesses | `Witnesses.lean` | `witnessSol_isGlobalSolution`, `witnessSol_isLocallyUniqueSolution`, `witnessSol_strict_complementarity_fails`, `zero_not_isLocalSolution_witness`, `not_posDef_algBQ1_witnessQ_at_one`, `algBSeq_unbounded_obj_tendsto_bot`, `not_convergesRLinearlyTo_algBSeq_unbounded` |
| Umbrella module | `../arxiv-1810.02044.lean` | Re-exports all seven modules (`Papers.arxiv_1810_02044`) |
